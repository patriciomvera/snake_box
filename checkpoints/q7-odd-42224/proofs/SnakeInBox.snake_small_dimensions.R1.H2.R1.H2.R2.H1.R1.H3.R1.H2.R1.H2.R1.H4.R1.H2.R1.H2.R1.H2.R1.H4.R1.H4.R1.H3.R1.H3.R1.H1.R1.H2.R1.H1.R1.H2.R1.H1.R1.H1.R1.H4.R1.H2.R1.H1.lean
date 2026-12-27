import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362706006) (lf 155653) (lf 155653)) (lf 99517413499043) (lf 1794255) (lf 13429788191944845590604)) (node (node (lf 385041) (lf 15034081376) (lf 385041) (lf 385041)) (lf 4228259887) (lf 52232641470487) (lf 16980599019)) (node (lf 17044108140563) (lf 4228276247) (lf 9371950412022486253726) (lf 3211535)) (node (lf 3468267126628559306774) (lf 565315) (lf 131407277777123) (lf 3309933))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 15906480325) (lf 69826572574767)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 123709622395033) (lf 140754468946156)) (node (lf 17593863946260) (lf 137451705614490) (lf 141302345474257) (lf 3309861)) (node (lf 53328528793625) (lf 6778560517) (lf 7584161895) (lf 13422878792))) (node (node (node (lf 7231862348606289805445) (lf 13422362691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372964) (lf 53331750395977) (lf 508967238281003056)) (node (lf 1204243) (lf 97318390276241) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 7969714099905612644488) (lf 11732696719620923834398) (lf 106993846205060452603936802) (lf 3244351)) (node (lf 123705863905425) (lf 1646665) (lf 128108608659657) (lf 109961363914776))) (node (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 163834346455083) (lf 712787) (lf 2056371)) (node (lf 3556941843) (lf 1482805) (lf 69825364451359) (lf 3227907)) (node (lf 4093812749) (lf 35738289045536) (lf 486445941139210276) (lf 3342667)) (node (lf 15235080355) (lf 8560262138234951729288) (lf 16040960235) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 1409136) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 1925339) (lf 139104127590605)) (node (node (lf 647215) (lf 15436734566) (lf 647215) (lf 647215)) (lf 7449468967) (lf 51682885648406) (lf 17114816731)) (node (lf 2080563219) (lf 4161159190) (lf 53332622835744) (lf 3326223)) (node (lf 14966595743) (lf 1614019) (lf 131407143526599) (lf 3309935))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 6912532515) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 1794139) (lf 2089087)) (node (lf 84122774184073) (lf 68723839311925) (lf 9445746397716005191888) (lf 3195179)) (node (lf 6509830169) (lf 125907571875973) (lf 7047274537) (lf 15033491552))) (node (node (node (lf 1630343) (lf 1597519) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 62127843418129) (lf 1007699)) (node (lf 10134659219) (lf 864788446912512144) (lf 123160135155916) (lf 9408965512754617893054)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 15772475619) (lf 3178821)) (node (lf 1008911880453079184) (lf 44535120437257) (lf 128108541542600) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 13422420040) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 5839151123) (lf 1126035161941164210)) (node (lf 29138736029701) (lf 32988906012692) (lf 105785658223678075989245982) (lf 3293443)) (node (lf 32987496529932) (lf 141300197744825) (lf 1062977070778040484) (lf 3293521)) (node (lf 29139809902627) (lf 630851) (lf 16040943787) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 7315529805) (lf 1135037413930598604)) (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 8191327264458147414166) (lf 2072701)) (node (lf 118207768879251) (lf 106115288703129) (lf 141302345490653) (lf 3326231)) (node (lf 12819095703) (lf 1613893) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 10000343173) (lf 13893107776) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 647239) (lf 140203773452463)) (node (node (lf 5436219409) (lf 138553766936676) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 6107586587) (lf 69826438225983)) (node (lf 101715094462601) (lf 1564735) (lf 9445746397715736690848) (lf 3211569)) (node (lf 35736342700049) (lf 56630687899719) (lf 62129454227497) (lf 16912539772))) (node (node (node (lf 40134925950981) (lf 15033172035) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 62128917192721) (lf 679987)) (node (lf 10403111059) (lf 3557187603) (lf 1826911) (lf 141304224555201)) (node (lf 14698143899) (lf 1144019871287591070) (lf 59930162520133) (lf 3211591)) (node (lf 6644080675) (lf 468418346611146760) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 792728653582860428) (lf 981902380672499858) (lf 139654554501334)) (node (lf 172037) (lf 101716973740181) (lf 140202833862871) (lf 3211529)) (node (lf 4228128799) (lf 141300197630113) (lf 1062977070777794724) (lf 3244383)) (node (lf 55528894308389) (lf 876623) (lf 68727060930667) (lf 139649252048936)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 14832771277) (lf 69826572574827)) (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 9076798001593970114710) (lf 8389492796)) (node (lf 1253401) (lf 101716906541208) (lf 123710025113761) (lf 3326235)) (node (lf 2214846489) (lf 4899512325) (lf 62129454243941) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1695943) (lf 62129856946225)) (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 16846135515) (lf 69826371108926)) (node (lf 119309428007061) (lf 69823350956079) (lf 7181475939) (lf 3195197)) (node (lf 106113677910169) (lf 127008023060679) (lf 7584161865) (lf 98966247473176))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 123709085524113) (lf 2023635)) (node (lf 29138736029715) (lf 12148170915) (lf 69825498701911) (lf 141304157438144)) (node (lf 4093911067) (lf 35738356162593) (lf 59930162274341) (lf 3195211)) (node (lf 11208532131) (lf 128107668906121) (lf 7449960547) (lf 105564391079976))) (node (node (node (lf 95117487743109) (lf 139651399532616) (lf 95117487743109) (lf 95117487743109)) (lf 1062944631225090188) (lf 5503483924) (lf 8389615707)) (node (lf 99516071190661) (lf 828761849185206420) (lf 140202699579551) (lf 3195149)) (node (lf 6375596059) (lf 1153027620231053472) (lf 495453140528414790) (lf 3342687)) (node (lf 10773348921001831055364) (lf 1695949) (lf 68727060930637) (lf 1597612))))) (node (node (node (node (node (lf 286725) (lf 15033794656) (lf 286725) (lf 286725)) (lf 125905692565667) (lf 1925327) (lf 139104127639781)) (node (node (lf 647185) (lf 15301640271) (lf 647185) (lf 647185)) (lf 7449485359) (lf 47834326425623) (lf 16980599003)) (node (lf 1677910035) (lf 3422871575) (lf 1843297) (lf 3244303)) (node (lf 10805829787) (lf 581699) (lf 128108608643271) (lf 3342701))) (node (node (node (lf 4630585349) (lf 12080513076) (lf 4630585349) (lf 4630585349)) (lf 3154452519) (lf 13758931085) (lf 69826438324327)) (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 123159866687688) (lf 140754468946140)) (node (lf 13745371906056) (lf 137451705548954) (lf 141302345474209) (lf 3211559)) (node (lf 53330676293663) (lf 97926681079912863791333380) (lf 62129454243913) (lf 1105999))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 468396903785332744) (lf 62127843418185) (lf 508967238012370992)) (node (lf 1543675923) (lf 106114751766673) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 7969822190145161576596) (lf 12953575599) (lf 15504023779) (lf 3277119)) (node (lf 123708011454617) (lf 44535120453701) (lf 128108608659625) (lf 10201194520))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 11745468587) (lf 745555) (lf 1859795)) (node (lf 1677893637) (lf 33538661834789) (lf 69825364418591) (lf 3252619)) (node (lf 270233571573268492) (lf 35738154827808) (lf 130307497681093) (lf 3178833)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 15906726115) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 16912842876) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 1216014783430770704) (lf 917583) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449600047) (lf 47834259308566) (lf 2089211)) (node (lf 5838659603) (lf 3355754518) (lf 6510329888) (lf 3211543)) (node (lf 10671579287) (lf 1630403) (lf 127008828350631) (lf 3342703))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 6912598055) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 6376087635) (lf 69827243663455)) (node (lf 101715094462613) (lf 8389140541) (lf 8302034753247350751392) (lf 3244331)) (node (lf 4362346513) (lf 918844288368394372) (lf 57731273269289) (lf 15301927012))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 62128917192777) (lf 1007667)) (node (lf 10403094675) (lf 1466419) (lf 138553499295962) (lf 141304359002337)) (node (lf 1269787) (lf 140200686117023) (lf 15504007331) (lf 3227973)) (node (lf 1335331) (lf 468418346611163204) (lf 128108541542568) (lf 125354526933016))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 97318390292645) (lf 14698602707) (lf 17114783975)) (node (lf 1677893637) (lf 29140413874196) (lf 123710025195735) (lf 3326211)) (node (lf 32987496480780) (lf 141300197744817) (lf 8707908163813707907236) (lf 3342673)) (node (lf 55528088969251) (lf 745549) (lf 15772442795) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 7315497029) (lf 1067481769849749676)) (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 9076798002144061571222) (lf 8389607532)) (node (lf 118208171548823) (lf 101716973658265) (lf 123710025212065) (lf 3195163)) (node (lf 14966579351) (lf 5167980613) (lf 9076870068535266164902) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 783718705347707014) (lf 778319) (lf 1076488969238724782)) (node (node (lf 2951695242168969035784) (lf 139653278580836) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11215908654132681310224) (lf 549490837693284378) (lf 69827176546398)) (node (lf 88520954912905) (lf 4362592303) (lf 9445746396616225063072) (lf 3244337)) (node (lf 53328528744465) (lf 12027664488512367419458) (lf 7047258185) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 101553310987325458780586000) (lf 67076786634802)) (node (lf 12013723795) (lf 417827) (lf 53332690034775) (lf 141304291885280)) (node (lf 14698111123) (lf 1581121) (lf 59930162520101) (lf 3227975)) (node (lf 6644097059) (lf 114912455614661) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062946280693907620) (lf 5570600981) (lf 2056315)) (node (lf 434197) (lf 101716973625493) (lf 140202833862815) (lf 3227913)) (node (lf 6375612447) (lf 869299194036617376) (lf 1892455) (lf 3277151)) (node (lf 55528088969221) (lf 876611) (lf 68726792478821) (lf 12081004596)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 15906513101) (lf 62129856929839)) (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 123709622509769) (lf 139105067180253)) (node (lf 18143619768341) (lf 105565532782744) (lf 141302345490593) (lf 3178789)) (node (lf 4362346527) (lf 55530236715013) (lf 7047274597) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 12885819456) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 1827023) (lf 62129856716849)) (node (node (lf 11879587985) (lf 16912449648) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 14832853147) (lf 141304358953151)) (node (lf 119307817394313) (lf 69823350956063) (lf 6778806307) (lf 3244349)) (node (lf 123705863954585) (lf 7896134315035445444742) (lf 7584161833) (lf 105563317338136))) (node (node (node (lf 9740061028098951421956) (lf 15436636262) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8560118009301034107016) (lf 941365585509941392) (lf 2023603)) (node (lf 1677893651) (lf 12148170899) (lf 53332690001951) (lf 3162371)) (node (lf 4093861909) (lf 35738221944865) (lf 486445941139456068) (lf 3244363)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 8255299691) (lf 11274838056))) (node (node (node (lf 112711552868493) (lf 14362001487) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693858444) (lf 5503483924) (lf 8523833451)) (node (lf 83572884127876) (lf 99517749035156) (lf 8265145767599913156766) (lf 3244301)) (node (lf 4228112407) (lf 9445602264933327044768) (lf 495453140528414758) (lf 3342691)) (node (lf 10773348927598900822020) (lf 1679555) (lf 68726792429645) (lf 13423181896))))) (node (node (node (node (node (lf 1161964990027153412) (lf 15302230116) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125906229436579) (lf 1794243) (lf 130307900350637)) (node (node (lf 385055) (lf 15302516836) (lf 385055) (lf 385055)) (lf 4228243499) (lf 52232641372183) (lf 2072827)) (node (lf 2080579607) (lf 4228177943) (lf 53332689952801) (lf 3260687)) (node (lf 10805829783) (lf 680003) (lf 131407277777095) (lf 3211631))) (node (node (node (lf 1409392645) (lf 138550545711156) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 15906611405) (lf 69826438324271)) (node (node (lf 5435957261) (lf 126458870415456) (lf 5435957261) (lf 5435957261)) (lf 35737416622121) (lf 123159866687640) (lf 139105000063196)) (node (lf 17593863946248) (lf 137450900242586) (lf 141302345441489) (lf 3309863)) (node (lf 2214797329) (lf 125907840344261) (lf 62129454243881) (lf 1695879))) (node (node (node (lf 1237127) (lf 647235) (lf 1237127) (lf 1237127)) (lf 468400752277372936) (lf 62128917192781) (lf 508966138500743216)) (node (lf 3422724115) (lf 106114751733905) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 7969822186296669536392) (lf 12953575583) (lf 15772459235) (lf 3326271)) (node (lf 123708011454609) (lf 40136939708425) (lf 128108608430249) (lf 13892780056))) (node (node (node (lf 110511187370117) (lf 17046683715) (lf 110511187370117) (lf 110511187370117)) (lf 11611234467) (lf 679955) (lf 1859763)) (node (lf 3556974613) (lf 33538661720085) (lf 105784551419033653416149022) (lf 3260675)) (node (lf 17593931038732) (lf 106115691389105) (lf 130307766132933) (lf 3211601)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 15906726059) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 17047060606) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1679437) (lf 130307497500845)) (node (node (lf 1187975) (lf 1695856) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 51682885550102) (lf 2056427)) (node (lf 5838725143) (lf 4161060886) (lf 53332622835744) (lf 3227927)) (node (lf 12819095707) (lf 1728707) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (lf 10847144907794660253730) (lf 1695823) (lf 140203773485287)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (lf 62126769446953) (lf 8255168603) (lf 69827243663423)) (node (lf 88520954929289) (lf 8389107765) (lf 9445746397716005191840) (lf 3309867)) (node (lf 6509830161) (lf 1026932878448541828) (lf 7584161893) (lf 15436144742))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 128105521225897) (lf 53331750363153) (lf 811091)) (node (lf 12013707411) (lf 434227) (lf 138553297944780) (lf 141304359002305)) (node (lf 1270064574955216914) (lf 17114325167) (lf 8634112179769926238370) (lf 3260741)) (node (lf 2617548835) (lf 468414498119122952) (lf 128108541313192) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 117661166649416) (lf 110512261177481) (lf 110512261177481)) (lf 130304007577771) (lf 14430134419) (lf 17114783959)) (node (lf 3556974613) (lf 32988905898004) (lf 140202833862875) (lf 3350935)) (node (lf 1302559) (lf 141300197695665) (lf 1044961022799544484) (lf 3162463)) (node (lf 55528894275619) (lf 876621) (lf 1941613) (lf 11275206696)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 486432745389064204) (lf 1957999)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 711652314142883974) (lf 106115288604825) (lf 141302345490649) (lf 3244315)) (node (lf 14966841503) (lf 55530505183301) (lf 9076870067985174806694) (lf 11275395112))) (node (node (node (lf 10000375941) (lf 123158187999296) (lf 10000375941) (lf 10000375941)) (lf 1035923583082487942) (lf 909391) (lf 1144045712696787118)) (node (node (lf 9731940489) (lf 15435956326) (lf 9731940489) (lf 9731940489)) (lf 11216124826914795094032) (lf 14967087323) (lf 69827176546366)) (node (lf 101715631349909) (lf 4362592287) (lf 1859683) (lf 3309873)) (node (lf 53330676293657) (lf 12027736546106405347394) (lf 7047258153) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 2056439)) (node (lf 14161240211) (lf 417811) (lf 69825498701915) (lf 141304291885248)) (node (lf 119857371898002) (lf 35738356260913) (lf 55531981545509) (lf 3342663)) (node (lf 3422904355) (lf 128107668906183) (lf 8255283307) (lf 11544100904))) (node (node (node (lf 1155085) (lf 13422690376) (lf 1155085) (lf 1155085)) (lf 8707655931444491223180) (lf 671812) (lf 8523849851)) (node (lf 3556941829) (lf 101167217918116) (lf 140202699612375) (lf 3326217)) (node (lf 2080595991) (lf 1153027620231119024) (lf 61029808365639) (lf 3293535)) (node (lf 55528894275589) (lf 876635) (lf 68727060930661) (lf 12886310976)))) (node (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 14027432077) (lf 69826572574823)) (node (node (lf 1695919) (lf 14362214486) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 123709622509721) (lf 141304224653533)) (node (lf 13745439023113) (lf 104465551409306) (lf 141302345474265) (lf 3195173)) (node (lf 6509830175) (lf 6778626117) (lf 57731273498697) (lf 1105987))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 1958095) (lf 62129722499121)) (node (node (lf 14027202705) (lf 17046683760) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 14967070875) (lf 141304358887647)) (node (lf 119309428007049) (lf 8523341871) (lf 7181492323) (lf 3309885)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 62129453998121) (lf 10201096216))) (node (node (node (lf 9740205143287027277828) (lf 917571) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1400875) (lf 1008921229322190992) (lf 2056419)) (node (lf 3556941843) (lf 1466531) (lf 69825498701855) (lf 3187075)) (node (lf 2214764557) (lf 35738289143856) (lf 486445941139456036) (lf 3260747)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 7449960491) (lf 13087604776))) (node (node (node (lf 112711552835717) (lf 14362992726) (lf 112711552835717) (lf 112711552835717)) (lf 1433647) (lf 557076) (lf 8523833435)) (node (lf 98966046916740) (lf 101167217803412) (lf 9371954918371161129118) (lf 3326221)) (node (lf 6375596055) (lf 1153027619828400288) (lf 468430992672604198) (lf 3178861)) (node (lf 95119098552483) (lf 1794253) (lf 13429734148749317144652) (lf 1409103))))) (node (node (node (node (node (lf 1106053) (lf 15436447846) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1925315) (lf 139104127639725)) (node (node (lf 647199) (lf 15435874383) (lf 647199) (lf 647199)) (lf 4228243495) (lf 51682885648454) (lf 17114816747)) (node (lf 5838675991) (lf 4161159206) (lf 6510329936) (lf 3293455)) (node (lf 12819112095) (lf 811075) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 2483134469) (lf 139650057355316) (lf 2483134469) (lf 2483134469)) (lf 6912548903) (lf 14832738445) (lf 69826438291503)) (node (node (lf 2214731785) (lf 15033303136) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 123159866572952) (lf 140754468831452)) (node (lf 17593863929864) (lf 4362575925) (lf 141302345375905) (lf 3326247)) (node (lf 4362346521) (lf 112713432342661) (lf 7047274569) (lf 14362402902))) (node (node (node (lf 1368199) (lf 1695811) (lf 1368199) (lf 1368199)) (lf 468400752277356552) (lf 53331750395921) (lf 1007715)) (node (lf 3025491222364862709779) (lf 797232803100295312) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 7969822190145161576584) (lf 17114341567) (lf 15369789603) (lf 3350935)) (node (lf 1008894837821472912) (lf 44535120453641) (lf 128108474212521) (lf 117657945423896))) (node (node (node (lf 110512261111941) (lf 17047249022) (lf 110512261111941) (lf 110512261111941)) (lf 15772000427) (lf 6107619411) (lf 1728691)) (node (lf 204821) (lf 32988906012708) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 32987496529940) (lf 106115691389089) (lf 1062977070778040516) (lf 3244369)) (node (lf 1351717) (lf 647245) (lf 16040943843) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 5436448837) (lf 139104127393965)) (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 9076798002144061571270) (lf 2056411)) (node (lf 10256777031044749778962) (lf 106115288703145) (lf 6510215200) (lf 3277079)) (node (lf 14966579355) (lf 1859779) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 4630814725) (lf 12885549120) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 663631) (lf 140203773485231)) (node (node (lf 5436088337) (lf 15301738596) (lf 5436088337) (lf 5436088337)) (lf 62125695639569) (lf 6376087579) (lf 69827243532351)) (node (lf 119307817394327) (lf 1423205656265465908) (lf 9445746397716005126304) (lf 3178801)) (node (lf 6510092321) (lf 1630279) (lf 62129454227529) (lf 1106032))) (node (node (node (lf 40133852209157) (lf 14362894422) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289417) (lf 62127843385361) (lf 811059)) (node (lf 14161191059) (lf 3557187619) (lf 138553499295948) (lf 141304358772929)) (node (lf 10671579283) (lf 17114325151) (lf 1876069) (lf 3342661)) (node (lf 3422855203) (lf 468418346611163144) (lf 128108407095464) (lf 10201464856))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125925) (lf 14698569875) (lf 16577781975)) (node (lf 3556941829) (lf 101716973740197) (lf 123710025195679) (lf 3178761)) (node (lf 2214846487) (lf 141300197695649) (lf 1062975421309026468) (lf 3211615)) (node (lf 29139809902597) (lf 745551) (lf 62129722712165) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 125905692565637) (lf 14027432133) (lf 62129856929895)) (node (node (lf 1433735) (lf 123159664394326) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 9076798002144061472918) (lf 8389607484)) (node (lf 963857191810515078) (lf 105565532881064) (lf 141302345490641) (lf 3277083)) (node (lf 1318945) (lf 6778593349) (lf 1908841) (lf 1409159))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (lf 1035923583015338118) (lf 1712335) (lf 62129856946257)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 11216124835161333678096) (lf 14832853203) (lf 69827176415294)) (node (lf 101715094446217) (lf 8523358271) (lf 6913040483) (lf 3326257)) (node (lf 53330676293649) (lf 12027736550504854511682) (lf 57731139051561) (lf 11543969816))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 123709085556881) (lf 2023651)) (node (lf 1220629) (lf 1482931) (lf 53332690034719) (lf 141304291655872)) (node (lf 2214813717) (lf 35738356260897) (lf 57731139018789) (lf 3162443)) (node (lf 3615787041520735256611) (lf 128107132035269) (lf 7315742763) (lf 98967321215016))) (node (node (node (lf 1207006482650996740) (lf 138551887888456) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693907596) (lf 671764) (lf 8389615723)) (node (lf 99516071190675) (lf 101167217918100) (lf 122610245099679) (lf 3178765)) (node (lf 4228112411) (lf 1153027620231119008) (lf 61029808136231) (lf 3318163)) (node (lf 10773132748219717271556) (lf 12175328519692063703106) (lf 62129722662989) (lf 1409091)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 2751782947) (lf 14832738501) (lf 62129856897071)) (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 119311441666201) (lf 1153060609606910172)) (node (lf 18143619751945) (lf 137451705614506) (lf 123709890961569) (lf 3227941)) (node (lf 35736342749209) (lf 5167947781) (lf 57731273498665) (lf 1597575))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 1712209) (lf 508967238281003088)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 6789122479188201341064) (lf 8523341855) (lf 6913024035) (lf 3211583)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 7047028777) (lf 13087473688))) (node (node (node (lf 9740205152083120300036) (lf 1597552) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 163830319898658) (lf 1728595) (lf 2056403)) (node (lf 172051) (lf 1466515) (lf 69825364451415) (lf 3195139)) (node (lf 4093911061) (lf 35738289143840) (lf 468429893160960036) (lf 3293515)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 4501501009324950700074) (lf 109962437656616))) (node (node (node (lf 112159850864772) (lf 15033172047) (lf 112159850864772) (lf 112159850864772)) (lf 3288719399) (lf 1761367) (lf 17114833147)) (node (lf 1237015) (lf 4228276263) (lf 9371954918370892693662) (lf 3162383)) (node (lf 6375858207) (lf 1597507) (lf 495453140528185382) (lf 3195245)) (node (lf 99517145063587) (lf 1925325) (lf 13429788193594314408012) (lf 1695916))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a55bc0ed11c92ad60f888ae95671a342f085e50d82196c18f4ab181da239a549ca93048d2abe27184df12452ab62b88aa30b992aae53884749553141c1e18486954f1e9c2688490954b19b43644aa38a8619bc2ca4aa1843e075a54fc62d0d812a7621d84370a612a6e113861d0afd125e1c889f68923124432c84969533193423b4a9781fa050238ec7910e392a5633783b9092d2a4e02581409523087411389d1100d2a3e2e08566951b0a9c15789bd868226f404547058f0e1c12191c4850af90c76191866106392a2e0f8880494f329e423e4a89859a23da543c4b909760c82542c2cd060d0eb61c483ac9507065c1bc4a8181da11da53fc0ed140129f62a1856894f703fc1854a79872215c253bc2cd14eb0cb41744a738c921a4a538c64d08e6157a537c111092529b62f6857094d7082c2a1856c8ad7082c2a1856a94d312dc25a848e94cf10f421d87e311121b1419888f694cb03cc5004957858a255a363c4590a611b1636386550d89298e34b8a618c9211d252fc3af14bb11842454a5b88961912267c99305cd132e26783fd099526ee03389ba94b319d434b4a5781fe124a52ac0ff09a2124a529c5e904d129461cb85b913dd293e0fe826504e1293613281e49497264c1744a4988ce134c2434a478cea1ada522c78f0db600123a5c78d0e95290e13f864094830cb434c425980de096251fc44b0c8528f61c884748de71e343794a3b8cd6152c33449c58cbe0e3435186a1096e271251cc495092e11ac27e4a37857e0dd251ac0f311cd28ce18782fc94630ca441f47618ec20fda517c1f10b62091a516c2cd061528ae22683ce94530b5c17d4a278cc61652512c0ed024d288e03783e09443168c1cc8a210afa15e4114861711bd288629e853f11bd287e3248476943b041408186e2943707c447249f5872e27d250cc44b07a1285e1c885ed0add285626884989427041c1844a11876215f2507c2c30576027a46bc2b311ae022a506c1a90a1d282e08381208e031c040454a098a6e15e2503c2c706f1281604587630f1e1bfa501c1af06c52806230847693ff083c18782f493fb085417d49fb884615ba4fcc0e713d123ce225850e8eb71d6c1fb475787ee23cc3ab49f788c211d24fac5370ab527ce213827a93e303cc4f549ef8abe193423c49ed872e252a4f5c39708f927a60d489e493cf0e4423e49e580b2049a4f1c2bf04f5278607684788ebb03b417546e787ee1b9c3ae49df80b2048a4eec3a90ad9276e07f812093b3190c1e58615075e16524ebc26704f1275610882570ad215b42108033075524260dd890893a716f422583ce93a3150c33783b90b8216424e7c67512f527362cf89cb844e09024e4c31f063a1a3c0c58154938f089c2d58242938b10942f2840a9387032c4e0c4bb02a926fe188890c839f0b340e781fa937b1c143c387429377084412b49b9831202ec04f49b7868e1b024dac4eb08d6123a4d9c33706b926c61c8894a935f02ec149809e8dbb1b743ab83f6935b187426c86b8935714dc2ae49a98562114432249a78cea1a524d2c3b912d2198c2c849a3866e18742d288d0934302a40538360933f174c2ec855a933b063c25e84fc93371184244499985d2194423c49978c961ada4b1c1c312c5265622f84929327192c34b49918c3a18fa4c7c6cd123d26361dc849893171d641fb4989840e243246ec34d11b9261e342868b0da52616365898389e219b4361498186620cdc190897f8d0a1a2c45f497d86a20c824adc34312b525ee26c86b692eb060c1908325030e25d24bcc3490696027a4bbc26504e525d614b809e92e7080417d4971842a25be305856892db080417a496b8842107c34f4969877219bc24a49678caa0c824b2c20705e9258e368837c92c300644afc38907160f824aec27104e610a403f495b868a027a4acc291030e027a4abc2bd013d25560ff82f492a70d1c190495185b20bd24a7c3470d8525361f183e1082e0eb24a5c46108f1252633684928e271e44389494785b6251607b82f692870afc103830f04a1250640482bf107524fe30586a0927b082c2e382548e531e44394493b862a0afc1284939874a15ba49bc207100924d61898315101d24ce3658834926320dc0e188a2925f0c4418987d8925b171c189820f04ad24ae33686be925319942b64927831e0552492c61f0c2e248e04583f70e0224863c88758923f19fc350491d835e142a48dc6850cd124660c580d10229245e26c850a922b134435949138bda1a82488c2270af5243e107890d85ae0bd2485c5ed0d3124260e0809e920f022c02f86ff0f1e1bba482c57b0c9e0c2a481c32b0d2d240618982fc8e131d54376c08b0dda1c2247fc1df046d23f616688fb865a236a47cc1bd038a027a47bc227060d23d61c8847891e71b743be85fe91e306bc1af48ef861e0dd2476c46f0cd123ae004801304351b8e002808b0dbe1e4438046e1800a1b8c37048e988d61262473c2cd05d1239616682ea91c7035c17d48e1873a237e00283f70dc21e343ad48dd869e027a46dc0f305d1236604582b511af1bfc3c7872e91ab0e5c23a48d383b609a4203c40700312346113857b119f193c18348cd820e122a465c22b0c3e15ea464c10d09b60cd4463c4890ca20c22462c4450a1d230e269850a9183230445685a1115d23062d6859b1169) (ReplayFast.packedGroup 6 0x2ebe1538287051609042ac8640975b10bc219850c9757104c23e4ba991261b344174ba78da2229a5d2c2b704812e8e5b684e49743228c10a8802973f0e145cec38108f12d4633785c116a12e6e41d8b998d9a22f25cbc8270d9a203a5cac60b0d492e4e3b784e497230aac0d88360971f067c0be8120971b118c26a84b297171c0459a86de971305c40b986b6970f10d421986b2970b188435a4b8396de15841ce875e96f31f8c5bc4b818d021a925bfc21305f92df606b82f696f717dc3ad4b79801a005c00a877e96ef08ec2af4b758cce12625b9c61d0d652dc6286863b0d712dbe2f785390ab92db6231847696d7190c28286b896d318642f78640951f0e945474b678d02180c3524b6596c2226a593c831164d2d8e2ca888896c311845ac4b5f86720cec3744b5d88aa1b743b14b3190322cc25adc5e10c652d66073847696af004c00580fa96ab085417a4b538b1a164414e863496a30ee42a189d10b1a0a7431a82330bc207642b44b4f872e157a5a6c44d08822cf25a5c3af07952d260d7850e968f1ba43a983b484eb02e413a4b43844e167c5a14b45844e2d0e29b857c968316dc59fc39713dd2cf626a84dd12452cee02981b3024d289e51384989673049c090805314392cde2328103018d2c960068b24966b119423b4b31802e005400687dc964f005c00a800d0ff1212635186830d4e183c3038831164e005c42446bd8922125435e8b3096670b644094b318cc61632597c44512452cb62488493009211ac236801707192cae2688b29875e1242593c6a30d4e1a04341860f00192c9600a80170ef52c8e0f382f49643198c2474b1f855a0d8258ec1e711c52c6e00b80150f7d274e02c89d2962f088c58b4b1989a2142a58bc21f14392c561cc847c962710c438483b6962315b42b4842107552c3e04782c6961b19ac316858c9617228c2da87e696131f843ed86e2960f062c0688116960b214443f86e296070aa42f8892296031bb43bc4abd857e0c541b94a8d85be2af400a498b8d1e054c27584c292cf1244249866f0779257e16f82dd0809254e16782d10dc123fe34788570641219e345831e90c71a2c4a9485f8cb6259a2c9c4bb0d1e164c16e832490b70b3418445938d1e101442b82df0649163e2c786570b25215e0a9840490a7098c1328775013d213e01c807e90972914370871b0eb617ec0fc4849802a1fe2415c09512bd00663d780188f531ea441548138f62204a3dfc7930f7d1fe63cd87f88fbb1e643ee47918f4e1e423c7c7ad0f1d1e363d5878c8f0f1ecc3c3477f8f2a1dfa3bdc7970ef51dde3d08776908700f41d5440b8f4a102a3a3c7a30e8d0e2e024838a86ff1e741bf479f808e23fa1dfc439077d0eee21c83ba877b10e41de47758f4a1dd21dbc431076d0ed621883b4876710c41d943b787060eda1dac38307690ece1c183b288171e7c2054017802e102a006c00d0815005600a840a8033217c00c482b90a60062409c86300311efe3df80188ff320ac00c47dd902600623c8c84f00311e3e42d80188f1b215c00c478790ce00623bfc7dd00311dee3fc80188eef210c00c4775909600623a3c84900311016202801887170e2c00c437f86fe00621c6c38d00310fee1fd801887130e2400c438f871e0062375c7470dd51d163a387448e6f1d1c39b47278e8e1c9a38cc7470e311c463a387108dfb1d1c37e46f58e8e1bd21fbc77707ed022e3bb808a800b1ddc00247698eee1da23b6c7770ee91b963c386e48e9b1e1c3a6471f8f1a1c7a386c78d0e191d4e3c687528ebf1e444c546df8f221b7a39cc7910efd1c1e3c887388df31e4437c46ff8f1e1bfa381c78f0ed915063bd854087ef1d7c1fb408b8e0e022a37fc6ff01151ba6381808a800b1ba400246e58dca0012375c6eb000928861c98a2094a30ab454649d5801a27524bac0ed14a11d6621a875892bf026c4ba494d92be25324d2c66f134915ae2e1856a93af181c4eb49ab8b3626aa4b9c2d912e524b6037892c8a830e1c2a04455885e11521d1c381074518a621a86288c5710d431544e9886613a2272c43309c9139e21984e688a710bc22949af887a26ba4dcc43b137125b616c896c87570e241d54073808601ca038c04300e1116e21b845a88bb10dc22e4117808a045a08ac045022923fe14a88fe846b011c11a4633887a18ca119c047046508de023823689fb10ec27e4471871a11c231ac43d0c6915361c7854c8a0310ec28044fb887613ea27fc43b09fd0efe1c583be87770e2c1dd43bd87160ef2529c29914a5267621d899c9233011448c4aff8c3a2bf629b857a95f7126443e4af9943e1a5a57bc32d14b12bd633783b90b192bce23081070911288e1dc8a228e0b1c140454af18d161b22577c4650ca52bb6083830a95d71264574c6570add0a8611882a092430fdc490876e8dbf1b7c0024ae78c8218fc05888d695cb187435a4ae3844e090a570c61d12212b7e2e583e495bb16d42dd88ae95b702ac1234ad98c7e191430c82af12452b5e30a857a95ab13443644ad3872e0f2a568c3970ac1256605d8958959f151c0f24acd8c9e1572565c0ed14ed1b6e00281f90db61e3c38d4ac98aba193c1754ac784ca0c7a562c68d063d1d661fb86290eb21e443c24ac3897212d43614ac1884a109c13b4abf80de052255ec68d1577099c18f4ab98cea)) (q (ReplayFast.packedGroup 6 0x14dc2cc857a9abb01b412d4d5b965e18ec2ef4d59865a0c9c41e4d57916621e44f888269aab0b5c1904d5386520ab41ae4d51876213642bc86470d65353e60d8d4a85371a143478bee83cb0a5c14d81e4981f182c4c749fb8d1219b46074429885227ea4a8c20512a1251616d83111289353623780cb09853436686830a9a97287c34940d983e20b4406c82ea9a9319dc2f986949a8f11e4326855a9a8b15645fa846308f1350e26a850a9a8308741284d3f8896141a622c539188934f630e857a9a7717d434c4d318cd634c269cc315057e258a69bc15f0a1d34d626a85069a67134c55444cf865a133a698c63106921b02697c327146934b60a48185028934ae141827f0af5236e19388da9a4b07b40fa89531a4934a606e82e89a4f07b43704d2585d2348e06e86de93db03cc4f64d218a8627446368af492eb039c47281ed059a32342d689751a3a291437286ef0ec61c5c23b847d08c60e742ac8d21035206940cc8453179a18fa690c1270242017c08280a3029a059268fc0a90156191268ec0e71669328625a8ac319421afa0e8c10b07621b840e8857c9a3702ac053850c9a33089c2bf4d178762121a68ac2cd05cd344e1d8848c9a2306cc0924d0f8446087c3714d0d847a048a685c1930229342607f83af0929340e08383b11a05341e278848f0922197c236811503221b0a35ec3b90d79341663d87009a070c2c328848a9a0317cc0f588de99ff041c1d88a5c99fb048c67dc0db01d61b7a67cc0db024533de207892299e70b34679835c99eb19e434b4cf3860e08ec1734cf186ba0d8c64b8333036e248a677c2ab036e0d8a676c4db09a6248a675c3b1091533a6669855a99cf16c40f8824099af169466b4ce58be23392581c2a91606248c672c6770d29338e310861912453386018803b04ad337e22585a3132133760d4850a99b7117c23b4cd98b46335e30f864299ab168c1d883ce9413166430e8a0895ff166457f4cd38c8e1a4a668c3dd0722156a642c1e705f525d62dc839712ea07b44f0864d08c63212667c44b0a19333624a848f0326332e064811499930c9c1af4cc7883e0eb2662cae50c8e15e2661c63b165e19ec35a4cc186c21ae44bd81a30c42186433e8b2f0a0d32fe1d8857e994f329c2b34cb98cf632e265ec461090d32ee19c82a906c12dee2f78b7a997319f44914cb7872a0f2a65ac0ff092132ce3268578996315243344caf8cfa1aca597c451165d32b607289e8995708fc0934ca98ca23012653c03f0755329622585bd0c85328e0da836099430d243194c9f8c9231c2576c22715d932764658a1c9937080c10b84069933150c2c844af841e28ca012c4af02d2059c0128076992f0cd40d1835e992b0c2c18386e502f61c3c0874c9388c211942be8c918dbe323e3a883b299170a546454c8d83ea0baa563c2dd158d322e0ef826899130b3419b8308990f064408a4c8597ea156a37cc0770df21c02641c3b319031d4c3ad47098af615e41128709076531fe069811681c70134071812698fb192c35a4c7b85a60b5436f4c79820e0c3263bc6930cee19e43b04c75844e0912639c3370d6d31c626c86b298df11f45b68393124531b614e823298d70e5c2db8c698ab6193423a4c6781ce069c4f24c6584321dea631c4510366143a492c6450c82114422289248237118426c84770912046c2854c6188de0b6c3344c3590fe30d262fc86f0772225a62ec8af10ea22d410a8c1898b7119423c4c5986ee0df4161897898af05bc0be850a98ab01340914c5385120a0c1204c5183f6090a627c2150add31363158642989714e42ad4c498c9a15f2601ca4518052fde1538bf6988f10d421885350a8615e44434c458eb614ec3704b858ebe2f5c5c289229887104c2fe4c41854a0ce41ae4c3f83ce158261ec3a103e627ba2fec5fd07ee1e0261dc2fb05b60b6400c4c3988c611d2312c6250d6930de4328922986b21444914c33834204140924c3180b20f32617c6190d6930b602c83ce985717e43494c29885e309e2198506984b0c2c611c11d048530861c2838108e9307e4f2812708fa01341d14c1d885e10d431f4bd58a762f5260dc5ed13ce15ba60cc5430b8215a260bcb9f124530563fe87f71245304e06b88f49823220c42a8922981f11ac3344c0d8d0a1a8a605c055024d2636337898c9813185c2bc4c078e5e0ada602c307162e0c22601c71b03f530060d886e897ff151c2b74bfd809a07cc1234bfb848e07341224bf9835204825fbc61b0c812e0e5b78b830bee1d7a080c0db020204825fac5f70bde15643b086eb08ca036c23c4bf38c8219141448bf1940a114a5f7c891002e003400a881296371a0c34087c5001a2c6a5f6c6810d062c9a5f5c053034a049a5f4c60f17c92f9e3048be5911a005c006801500312f8e5db880897c31a043418b3097bf0a8c1bc484990921fd25eec1b506c52f6e3f9860f0c0e2cc25ecc2ad0fe92f5e19f833d0e012f560f5855c97a705ec0904bc180a62f0258dc7c50d021a0c58d4bd1835a143a5e7c241004209125e6c6df0dc21c0430d875a979701641214bc98a7e15f25e3c4d70a152f1622a850e97870c6c17e4bc18362049a5dfc6cd0da222aa499c933107d2ef645e86cb114d2eee21784350c852ee6207847c976f182c4574bb58e960e8a5d9c1b517592ec61c6838f0cd1) (ReplayFast.packedGroup 6 0x1f1471e887c859322441648819111a0ab42dd84010136299c4408d631cc62bc432d866b0cda222443e822713020c2c08387c50482079c17d80f702a9398e4488a6711022234730c1af163d358e44682ad0b76211c21c842d087a193c16a8d6303ce0904123821d044e0bfc4448361134219ac0d185951a1e150c011855f1109358e164881908020b2c1a98239111a026c17d82f5063603dc0aa81af13022c7a533c88d055a10ec21e86cb1ac61b14336833110fa213e1b0835d02be2802164c89104720b341648881109e2254365867f14cd213e44682ad064e26ca164c88d059a0ab4423842d0592225419b8e23198221f2164c8911cc2221444685bb012608e404e835305920ab47318af10cae19ac44482270482079c3ff860b04f6213c2b74e63859a10e421e8a89060e222410e85430cd61652730c88d055a211c21681f11436339c51789cd003e222473188950cd62bc458f8e6110b5398e4468a1b055a28bc00f8ce7108e10b419b8c8906c239864d080c30346343a72fc64916e5397626c891c9cb7270c71f4e5981f20bf272bc53b03ad395621c809d087a199416e82330b29394e0ef82329ca3388c509887c95e310ec21e8af09c9f387c3ff4e4d90a60c92725c6470af5392634286a09c8f387c5144e4588020fe42644e4385ae027404d8403063e0c8413489c303b60bea706c05d0de61ba2533ce0d14cd39060f38a289c7f08545144e3d887210ec21e849d092203fc186821d044e22243378e3b9642165271cca59112938de0db86ec9c6b089c1864e338cea240a718c0d7145138be1048e2d806a09ea715c207146538a636f8bd719052d8e32a865d087210f410e822716c5389e058850e9c4b211c216830b061a344419e833f1ace341463d82430056048a241c4830af9133e0f884ce9c4710e421d843d11ee0c1c1848889043a03fc5134e218c461d7a70fc20104261dd26b1c68b1ac5341e3368d069c3b17b455c4a9d83862a7270dc1f1048538664aa82369c2f0c3c4864e1581860c2a578c33115e1384e3498e118c922d62707c2d502060c2a706c66b1ac5289e3378a269c17198c24c4e09868e381e36686c49c0b0c3c4aa4e03889618fa700cadd0fd937fe14782349bfb089c6d84dfb8bea22b26fcc64b060d37de45681f11041377e2d881f30742377a6fac4611199295652a86b69be730846914df1948a1bba5b5cb6b06c137be36f876508a507f611781fc9bdb079c2ae4deb91ca1f5a55ac7ed156a208a6f4c823055a1f5a6f3c7e7055a229a6f2c60f0c0e005a6f1c82315ca20826f0c59f0b6222d26efc5f50ac1377635084250d4528ae02b8a2a9bb70b5c17b4dd981de254a6a2c0ed191a35141754abb85ae2aea6ebc0eb1879375615782a71679374e31b86210a1e141c0d98b3c9ba319f426a86b31b9f18dc2834dcd99a6352c2ae80d703ce0bf2433c34710cd2b6e0588ada9b9716cc6e4c3971a8d371e35b828b0d6537161318270958b17945624a6f88da29ba6e1c3371165370632582e69b7f07bc0f486e09b7b13c424e852c949b265c47b41fd85ba152c0fe8a4c9b770b34113830a9b73198c2b34db78b5a190a6c0c31105ed330e2178cc29a23014c6884c93870a324a6adc055145532863448ca0986f0e0c61b49f581b627d247fc00f11fd34ce21c843d0b1d330626c8cc096070ac45814b8b973e2e2a5c2cb8717092b6660e8ad89a4310bc6ad4c6f973e31ba5f9cbbb17e524965dd892494430e045104c938c9a324a5e6c435179933b62338d3294070c9c5014baf8b622eba671c3811b012d362198b4c994310246504cd7886a338a597c42f165d32a62198cec99070e146544aaf88662aba59ec433167930de2198c828d7b19ac35e49d5912630da4ddc9bb13a92fa61538cd6966f170469049f585aa2cda47fc68f11fd16762ce89f4971b19f45c64a8f8a862a3a4c5c46d131520ae047882a97cf181c5f44bbf8c062f9a499cbbf12652c362a48b0c964b1ffc592429b8d1a0a6a427c423109d0efe02483be877b01241de4db58cae00e401b856e9b671a6453185ed07222ba26cfc895001a367a604c46308ca1bac3aa8761076630226d8c5a5055a0902682c053009a34126d7c657162136b607c820d05f136ae13383249b53181c3504da7820e2fe22d1c44b0b460f2a6d2c44b0795368e10d82fa9b43089c6814d9f912a005c00a87869ab718f46ad4d6986860c940ed826891ff054c16f80130012102447f8d69064932ce2d183b11966122a6cec6570ad135761628d5c9b37182c13d4d99854619126cbc49907aa124a641c4d909aa320a4ddc5c7137536562e385669933170c64c4d938c061a8247ac5350c9a23d42b64d4583da35121ddc0490775364626c8cce9b1f199c2474d8d858a018412d4d518b4618746a84d8b801600c4670803d04b615b41478543046d362607389ea9b0f11340db850e9b0b11342864a118b3a14dc5084d83889a0f426c0c3950736237a6bfc4d912f619242434d7d8cea1aca6b8c3ff1ae135ee0ff820d07193126624848a9af3084412d441b883611726bbc67515c935d60ff820d0f0d35ce3c8895585b225526b8c409099135be3428d549adb10841d64d6b87720f826b4c29704d1359e5eb870109ba1ada2ccc5370b3215726b2c5f50d25358e21e843b0d7d358664f84889abf))) (q (q (ReplayFast.packedGroup 6 0x30c0b78233839a1b8a08bc88d06ba0d8c199833515e219ac44485a11a2a079c08b80af0c8a17d46d98884822f22346728847085a1bb467a8ccb0ec10366446809b047216ec06c8aa3086e20c4156823310320c5c1948d5306c6239c4d9819701ae22544b18af10f8a19ac3368889022e089c660813e846710dc41880d90656223421b8831055a08cc1ae89b3066222543458d54886f1ffc224881915461e9404d80931c3e1204429854101f210dc3e24541954611247238818886f2a8c22488191c3e120406c888d04660b5c43188950cea30ac3d280930136214c00d8847085a035c5f5843708ee17c42318c83067e2e12240c44910320b5c119843908760c7419283310cbe19545b182f5061a0c4407f87c50932041c43e4449859a03644468aa304661e9421c809b012610f43ff8aeb15f60cc41a388f7060e388c42d8895111221f408686750d6e1ad408584df090218643298535089208742ca801b0cb63932224c21f01b222342dd8847085a1b843758d0f0eb60abc2a085fb0892191257dc0d9111a08cc2dd8239087210ec190885f0cce39547098889112a089c30e867506161acc2bf80ff090a2bea575c2cd111a08cc2dd82390872027421d843d0cba197c32a867316c61a2c1858a85112a03fc1988499063a21f47298595111218745b984850afd2a8e06c8dd5065a036444684390876206455180d70192033c72785ed0bea280444287ff08fa21f410a839115d52a8e40c80c1154631dc4424aa385b62a8a63bc88d01b216ec423842d0bea2f546ef86930dd6191c63b8e51873a156a727c0f7086e1f126eac0d90466375441882df10c638e26eac0d9111a0ab41ae833104660b7c19086730d2d332e2fc86988467100404d815505be032c665881904662a8c442423381b2332c40c809b080205541198dd5065625144184e13887610f434583470d9137564468d3b01b1332e04d840102aa030444680d9108e10b41968ce519ea0b341738dbf0d3217e43ad4cc180960912551c9fd0ffd258e3458962846708cc40c8aed15460b3440c4aed81da1f12551ca7501b1258e21d843d059a394419886c90cda19ac43e8aed111108ce3e2823312c622342dd868b112a195432f8847087210b4200809b0876055406880cb093228a443e81e7020e2d8c185830d04860cfc19e8d0492c70b5c44680d90802027404d8403063e055400980cb04d238fc44285f5086f384c06c42338f8a0cc41198831198222321b3c1a706c108ce3e28919068e225416b8233121a0bdc0658e4e8467223419880d90cea16ec35a8621148e3944423842d013610dc21d836906ce08cc43e89cf09c62204682852f13862ae417d81e70c72091a119c88d01b219d457288891ca2194411c809d144e08cc0ec82fb0593035c23b40d9911a08e404e843b087a2244164883101b220644b188811c121a1416b88951546375472187c51ca2192c572897b111221f46658919144e08cc72981d9063e0da44864ccb9c860b5c04e809b06420c941b48e5305ee332c5134e4385ae100404d84030622251448681551c3e38966b483209bab036440c840105ae224434282c91062026c19883211baa1f144a281549bab027411c80d910320b5c448868506620c7c7298321059220c421e843b1c12225444685bb023224646ea8e430616389408386470d5a21f42bd8a271111390e06c881905ae224434283310642046448c809d04720c7c72982c9106210f421d8e09112a0cf419f888d0b76258c4408847085a089c18288891a22289c374887d0ea61364244848d076a11a4225805913be0f440168d0e9c4b036440c82d711221a1419883210232246404e8239063e394c1648831087a10ec7048895111a16ec4b1888101363894083887d144e222454e88850ffe1a1472d8b94944f10e421d843d144d37561648831112210f421d8e09112a22342dd89631102192c17f83011c492a8e4488e6512c7224406c8819059220c43688aa30d4610ec11c843905ae37544b181970a3e1f140738a01024232d443e4dd59122036440c82c910621b4455186a30d4208e416b89630f8a039c500847710fa375432883311c45375616b8e4306f22ff6136831e92c702740498311128a0bd44b18e1f058d2a8e342889081b32244164883101b21b44440888d0b7610f421d8e09112a0b344238aa31112089c47b861d067e0cf42bd86470c9a14f45b984d5165e26443218dd5082611d2551c8910d0a2ff43ff860b059220c406c86d11102223421e843b1c122254166823908720274733886b0896141c26c887d1c462a8c1988ac70465399e04e8c190b82080c1198d3297fb398c4424a9d844e2bfa517c15f0a15036644685bb059220c4448843d0876382444a8685059a0b8411c8847085a02740498a9d0f8a0c647288331067e0dd415182c7127e221406c8ce717fa28bc0298d0e953b2a744488e6588020fe434284c90d45398e0798a1a953b0b244188a9d093a299443e4dd9835a14320efc439087a078c0ef859485db37641764cc1834e2c7a533c15f08ed0e7e342809b0d461a8472189c304de28a2164c2c9112a299c4408337111a0ab42dd8847085a2c7c0db81a316d63304310861910fa1c047118651132e31ec23a839f1679299e19b888d055a0d8453389b29c7b19846b1c13905e9299e0af81a71402) (ReplayFast.packedGroup 6 0x1c44e2451f80e22422240c07111f110f6038895a813f01c404f443b916e0ca441c443980ce0e9c6b5442d946222fa201c5ef124510062a18b6716a50fe614c8634862f00e421483aa822f16c42ae40d987520e2204ecbe31175026e44c860b100101c60388317103210f408b88910902100404e809b07f20a6c16b86a50d4617b420183130ffe081c5ca8a29110a035c06c83510642032c0aa40d9911a16b43e28831022e224406c8439085a10ec3658881036a26a4093812101fe041c082887d0a3e124419884a706c20f046a382a90046241a201c2d70902100c1fc898905ea083c309443d80e20c5c40c81171122120404e809b08760fe421e829b05ae1ffc10385c914521a7406b89c314020c8443e892b06a1172608b889107f20a6c35082d70902100404e809b040e28a426489c30d9625f218bc0711062045c1fc829b14ca21f418b83310a3e0cdc44a451f887610f455243178a3e2234038883106ba0aa41588d15062e239a28fc071064e20c21ecc1b706d70ac41b041df8156190a08dc1b705620d8a038c117112210ec21e80711c122252049c45117a101c608d81df10fa147c40c888d0662045c1fc829b10b62a1407f821d144e22242d0861d15ca08ac11486b90c8e12b433d817d06d6195403881e711ca2bb406188470232043c38580f50dbd01c644680ff144e222430e843b08721244240884707f2094412983d90b9201c424e806311020eac59789910bda15bc5748e0a80e321ac025888d108e10b404987c500e2040c00d8c9d0dd6113c3b0863f08260f4232ac11711220fe414d835301b2223421683690d4217b4573436b822e224444682a306d6244c320451f822e120420183f9061e381414d82d7121a262417b820d1ad2032c3ba41df82360cc428f87c5020e216c57881df1031147e4878aea873f2cbc28341df89020c3c17b812f81ae280208dc11b0cb612040978819061e25943ff412f825e1f1408d888d022e224432a80d9108e10b40ef87ff172a25d444241df823604bc0ef811711221b4472241df8f8a22340ef88950caa196c08b88910d421a8c2f6839f10321f8c33788890b42187432082a306f2026c04981c7032e1f1421c843b0a3e03cc4ed8490873f120420183f9061e27fc4b28612825f077c097889483bf045c448843b087a381a097c11b0caa196c200809d0136100c18f832110a6120408b88910802026c55e8d39032e22040aa80d1025e245c43e412f911a10e421d8491093e23cc435411b822e10e404e840308760fe421e87a51c260a6c44a811b025e077c190831d0cca199c16e8595093209a444486e310f9077e08b83f90536100404d89a7111a045c4488481013a100c1cf887d135a34cc2e281df10d609a455e8d39032e364444049ad8802027404d840311121b8c429c26900260552371c88d0c3a045c4488481108e2af469c8197110226b426c8c711a860cfc19e850d0cf62cba1cfc4390802026c21d86e2825f100404d812f01a20552097c11707f20a6c2408439013a026c201843b06420c7433382dd18fe123c134812f1579046e08b83f90536026c08d8919022a034c190411b9c26225408b889107f20a6c3d28439087a214c4448a270b2a21f4332831f0642046c368839f15d5046e43e87c502362202429ce13112a2a8c3e2888d0b421874482822b10a621f46598afb110213646b04afb9c26225408b889107f20a6c06c842d0da22bc418f8321073e206442d80e5067e23940918121014e00844834af185ae2bae532881895471f14083885310f9258e37587549217083472c47a592162a8c3cf87a5110a243c40c82cd043a10e421d8a85061603fc4b18491093e27c44354aa3822e0fe414d8401013626ce18e89a7863e0b7c0aa496390fa045c448843d0876382444a833d067e22341a9848101b2211c21684030f3e322c3d28abd1a7222140cb88810b5a13646a1850d08a22cbc46b8b68921f045c1fc829b1c85242e10e81170902100c1fc87c50536214c43e810706160b2c166831f1032322c187896490a7214c08b8439013610ec1fc829b0642199c16f81150931214e21c8401013610ec48c86e3893211b40aa41178dc6225408b88311c261b8c44a811710621954336887d08c211dc42987c501e6390c40c48538dc6225433687e396c221f23d2c481087210f43d246e38dc619d408b883109021a4c2f687ff057e23f440c830f13fe12bc4aa82db1c5e1dd23d2c5430b861632371c885111a15062fa8ab888930b5c5aa44378be22e12126c30f121d07de002872103ed045e195844906561ffc3718481022e0c4c3e2820f086e195c514824d0a8217b434a89a70f4a192444a83910cd619b42b6888910fa171c0838ceb10d5093632a865b054609341ae8d9d06622ff23d2ca2901ae269c44a866d129621f2371c4811312045a21bc32b0902045c10784370dc60a8c3ff890b0a811b8e4d9835d15e222522a0c48101260fe413d8e2f00fd120606c87e2886f10dc224c8851a76223221bc1171c7e1ffa0e8c20f05e9045e40c8e39111a045c3ff82a905620a8c1668847085a3454473802b062e0cd457887010dd219ac336888910fa16840e8830b039a348a0e8c889005603643f18847013a0c14061810703a21b7c3e2886b039607b40378237127a221218bc02b108e10b41af885b150a)) (q (ReplayFast.packedGroup 6 0x39fc452866f100635ac40e89cf11462c761cb847508fa117c06b8ea2939f39b410a8e3d1d4117662ec87d9105220bc58e883d0cea29643498af70fea203c4e7833f067a33cc41b8a47105a127c7264a478bf617cc2df8a4709aa33ac3ad4a479afa35fc51785d318dd273e33a869314b220a441789cf148e1ad441984d509ba174c24f882d162a36fc0d68a670ca211946b34dbf8b7e143c47984410eb633ac2fe4b1d905220bc58e833f067a36fc416849f1066136423089f71a46142c2838477081e06b40ab8cb917ae2d1c5c68e210d6536fe58e833d067e20a441785bf1c6e06b43748ceb1b7e20dc4078cf30fe9320607988e5190211da6dfca3501e6299c4728c8188ca36fa58ec829105e2bc424f883309b211844fb850b132e11dc01681ad033a3a5a578c829105a16fc58e880f162a393c0d68e850a0a2bc441b839718fe11d41e88651047a0c1a578c82f105220b42df8e85190220e42a186d710762bc43fa82151d421a9c2b780f9083e0eaa742c6b7149a265c35c85071a7e19ec33e830708823a2a727c82d1c6f23cc41d4b1581e22c526b3cd0f060d320611388f711a2393c63d86271acd2c7641689f1106e1a1473687f48bb317646978c810fae1f7c16b87d519e61fa42d989eb163a31fa703c1a31c6d358e19b81af11e22c7c19588ba99e70b5c71f82151ac5176619b8e07066e17640d78b1f1139176624f8337035e2eb458f836105560a942ec8841123a143c26e86ed0e021dac22a8bb901e2037c6878e948bb30cdc67981af1d0a2c7c2df85d9027203dc07c8b4d92da00622ecc33719e638fc0d78361054a0aac5d68a2903ce143c2858c2109ba11045a68cb90d6a17642e9855d115d3a1619b81af163e2022679c33719e6381e23f84a307823a12679ce07093e341c19b832719e5320619b83c1093e1f947438c8092c7258c1da4e859d0a3202752cd8718ae1c043748e8f0e1a00040874aaf9452079c5574c6d873a27da557c337060e265c19b8307119e09043258acd0abe0aac15286b50ba60e7455741d98b2216340ec8c6c8647089c2d48a4d1c6a233c1914ea385ae246c17d853503ce157a74cce990f513a864fe86611cd9246e16b891a9cff0cdc11388f7149a38d446882d305aa05f4313810f0e161c3c73f86de9d3f181c00a800d0eed3a763058e489cd702b47354e9b969a0f2a74cc21305f53a5e18383090216343a685c615043a163a640c47f1a16348c2188c809d2b31ec1834e938742157a748c39707960f342828361047e31fa747cc210dbe31ec2328309018611da746c805072e1fea745c2230eb13a2632986ad0af53a1e26c833718e6192c1838d230aee1ae2742c4d914993a062d483371d013a0e10c82050efd37566ea82fa9d03089c47b8e3511a2233c2be82d5132e10d4313838309ba043c385870f18f639fe38282ab179d39f606b8cda9cf715ec3238b729693112c5a44e5f9cbe122273cc5ed1c9139de02181449ceb00341d54e139c2620d2739c17b091139c668d82449cdf12fc2384e6d8dae24fa6b0c2d11ac139ae058850c9cd31d541d94e679a5e20fa732c3271035396e17e81ff041a1ea272ac7350569393e32386ab0af52df65be84769c9b20cc26c84611c8f299c2854b4f8a6e2d3a722c3570a15390e68d82469c730e0c1c2884d09b2121a711ca651065387e63885750ca5384e43f88510fce35ae19382d11ac231046b54e0b9a5e2082703cd2f103501ae021806a9c07182c5ff4de5864e1fca6eac20504321fe26dec0f701f21fe26d9c2011b3b084c3d44d91865623c26c2c9eb106d35fe0d68d849ad735a41b1835f05562d7a6b4c19b03561ba26b0cdbf05d90b461688d289aa72e544014d338a72174c2ae4d2389b232f25a3c431168d342e1c18d7f1099320626c897b1afe27dc283867b0cfa0ed42078c8085db0bb41734d07902a06bc479882299d727ac63f80df01e207ac3704cc18dd22d7c1528360993b1b5c3514c7f872e2aac4f54c77873211d262cc1a30a152ff66e387590d652d8e3408cb0965b07b436f4ae795ce1b0a595c4d112392bee01e856c9547003400b8aa29293057c479451f89e228c431684f10d962524248846b0092147c6de84c7001a1f12578c5ed0c162f643224aed832e23ca575c6cb127d280e1568a02953f1a1c54f4ae789f2027a552c2170add25be0df81b9013d1af6105896e81b3170c24f83b900de274435e83e1045e044406c4aa3802a1efa546c33305520d72545c00d002a005c3c64a759006181c495406b80d6027a51cc2ad1949256624d8958946319fc36586be944f18b42a48594941f16e470149db864e20e24e2c41f0d4d270e13e8906935b03fc59549a78c0615ba4bec5b90b5a21c24bcc46d0cd125d6367868b1305256e0728a7492b30ee46834957801a005400b87909257005400680170f51243e49f88029213115428348f9802a005c006878e91d31b2c45d48dd8b7e16ec43a48cd8c0e203244ac877127e1fea448c17b0249223627a88e891132a2c3ea488585be1ea2440c77909d121f6685848e90d7233427448538bda15a2423c2ad06c501c60388956906301c46f2481980e23162006c0710019005603880148fff01c454647e380e2283a3e2c0711659005e03880168f4b01c44ac477580e22372371c07112f119560388a388b93) (ReplayFast.packedGroup 6 0xb243f882c9119a22f2758c0f701f21e1a757c9eb18fe3ab606b8e40919b0b2441f88ab0d0a399c41386910dae1a8c3508ddd119a367c25d81af163e0b5c4c04c4d8f0a3132755c0571a1d3a9e03783a7008108ce1ae835f150a02b413f82329ccf0b247334e99865622a2557caaf100533160cd8cc88dcb187466242c98dca0b24753881d06263a62753c6e51d4b0b3446d883485f30b6c07b82f89d47251c3d449a78a8a269a74cc2d712aa251c6d687a892170c4c4854d258c0e099c4eb8273058201fa664c7010dd2349417646e58dca3324164418d958e0c940f2818d06a13326664883d11fa359a664ce99066e06bc66482391c6638f441286510626081c5becb7d08ed3a66719880a96fb035c17e4aaf840e0bf2372c2c916fa359c5328b7d155e0cf41668829105e0b2411c81190fea03cc6be88e508fa2db423b802f0c921934754883703da0e742ac86e50dd61b8436f830b0ec21cac391825f045a188c2ef4e9188be123a73fc5b318fd2abe5328aae9cdb07341164aaf90b62a144148119155e03cc6be88e508fa00bc3724aaf859a07345574b7d9cda0b2411c8b7d1c7b0cdc4e48c211c7939b61648d2f102e204419b823918b238f432589970d6a13540d78cc29c7b0cdc62c8307035e350c1b08e3d0a1d316626e8c5899870d842878283198538f613f8cc29b8b06dc71383609b3b03d46464d67926a203c485c955128e242c3fc4c5b8fe60c4c4aa890d041a0b5c17b80f70ef52df618982cb0ca22df20e8c31303a12c760708c5a8dcb1b943878b0b98ae043a557c0f305d5272621a84330d71271615c8dc48bb3367417e42c9939220d41648e3311510b264e4811910fe21443f38835064622942ec82c9155e20744e288a316162c744e487e7106a225c73683c11c7a138c6b34e6d912e21bc6c7c39713ed2c7641a83371b1e19bc58e886e938b150c2a78e6d10062e8434186810c1615bc49586d71389384e07988e4955f272470942c988be0b245574e6d9cda200a557c9c91d22207432f866710fe21443f38835066e39fc4518b0b1d32225c64e8aaf096e088c10f89f708e20e8406086e11bce35a41b04e998cce11b440189731d3139fe4fe880286470cdc2d483231cfd3a464e487e7106a3a444518e9583e20c9c68a4e919392200c32f8e6c9d1f136469f4a5594aa216a5a2c46709651d6618f8b450649111e59786290eb21e2c22386ec9d1708ec7474d8f92d20ee46c74e7b88221d5a723c3a90ae138de30e8e7a8b5f16bc5694dbf99ae32e435a4d878d721adc33e8cd69b0b1184232810e9afb038459a4cf792da361c17a4ceb81ee2dfe07c8018968b06340aa4b1581f22dfa578c1130921291e16f88ec9393176458a882f10521f643cd8af106620cfc19e8b4509a2135426c86b10d5e20cc052880f05ae32d441c866f14de33dc41b8ceb107a296434985f3148e17ec3fa8923105a028454a81131392098c04f4ceb996a20e43378a6f19ee20dc6b78ceb105a0ee46c28a9499d716d4414882f1c6e33ac0d686e899ef0b5c2a18cf7107a3a543fa4cf785ae246c73e8dd4996b089c2d4857f120a1c561d78cb4814b03cc64084770e2a1ba423281ad029a143c0528164968b2bc419e833f066220a4417850b0a0e06b404586ff0dda1ba43c487630eaa32044078cf7106e16d46758e4707662d146df8d6f107a19d43498d7d0be618dc3144dbf933a36fa723cd2313ee0ed41ce8a9d08a936fe416883307662d1441c866f152a0ee45378d858226123c235815499ef20a4417850b035a1ba4640880f0a0e153c67b883d0cea29643498d7d1c8e18dc20885d308c617f267bc2d70d0a0c8464e84bb09921b5c6ee4af1905220bc67b84d109aa13644198e8b1d2220e43378e4f14de20b4578883d0cea29643498af70d6a203c3fa85d31b7e3a540af8d849d2b150c6ea821501ae353a748c2270b5238d44678ea299ef1adc4cb850b0a0e192433d867d060e06b40ce8475044633da57ec22715f93a0616b8dd4962b06bc58a87e10fb60cdc1b0891d1a86143c26e8cc31cab09fc1418d6398fa0c1a661c0b10116330c72a4c7785ae182c4fe897701ee03e43bf4977840225da58acd630bb20cdc0d78119163e38841b0891d175a143c15284d109ba13643768e810ed62c4c7538e91115a2c547278898962b06bc58f8e21123a143c5d68361054a1bb43b58b131d221c04610887118ee2c5474a4e918b6a3a447524ea98d0a39b2753c691066e06bc58f854f013a1a1436b86a09d4b11541ce841118d13a2e32d8e8a9d4703fc24883af0af93a864a6803f07c13a4e0f98e929d1f192c32782d305aa2b3435a855f0ba6338a745c2cb0cce295c1844e87848a3a165e7805c98ef308463b4c65840a3192727c3b9152a363e07f8d8e9b0f084c3c74c778866088c10f8d871d4a1c041848c7b0ca231da726c20504321e3a71dc289060d363e337830d0612087432589970d6a134430a8e3a9423196c6c749cf844e28422ecc5d9106a1f9c19b885110fe35ac40e88031c6622a44e783c1093e225c19188a51ace138c4b888a3161638f641a887f10a235ac40e8a01066e388406b80f101be343c5574e21855606ac1b049718b82150c4b84d67866e0c8c2308997090e0c1c1da821f0ea23a3c0788a00939f128c08c883510a221fc23f886f0b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x3bee1ce8d469d8b3b144864ef98f861ef435285ed0c1e181c3208645154618842548bb91b7d2e762dd824496bf0c9c07982e90ca22d7c5ce87db05da11ea5cec0f3173a35aa77bc6410c8610442294ed5898e3b5277ac2b112a706ac1b142ed85da254c1744ef39c660d9c45d888f066e3bba778cc7b06113bbe0d8842d0a06069c07387151976041c0828eed8e0a1dcc5d18ee9943e1ada763cb61113d322607f8715834e039c09043679c660d4c1b388251ab20cdc447886119120d7c4738ec71a290d9e1b38e3311760cdc3e8842d1dd218742d086e50d6a1ae432584d10612121444f849d0e2935a63a98d689dd72b9435c86e50c9619f4184848509c93ba645b880b040e0c4c0fe82fd1dcf03e407b881294fb170c53e4ee38a7607da1b5cb8f16da305a0d8c1b106d50d9e71987ef11760ab4771833706cd3b8e71987ef11760ab435483530daa0cdc1ae83611dc63b963248a669dc70ab41b0835d0fa210b435a86b7171218842688197111e140c0af8e2114021bb444f8779093a1394296853109521064266477d8efa1802476c68f0f321f744af88ec9dc318343028b309dbf15a4588860d0c0a003276ec5e30a991c56372871506113b6e3af8723045933161ae835f05620aa4662476d8eda08b26d1c6130bca0b5c19287590012004c0658da29da718245924e9f8d0a3b4a418c7fb10623a7a76cc6850d461a846ee84c51516181c4024ed7898e183c3534ed5898a2a8a769c6a10d46377430184c51649268e3e789a30f9930063f986851c9230346ee8607098a2cc20cfc19f180115562aa847a9613079c0ff855d0ac2030429d83a116113b461c083870ab53b3e08f8bb917e13b2e02c824492a700bc4a94bf180a601645f84ec782de08ca4b5c96b07593b164a381fe9d0719d435a46c789421b1a655c68512361d6425f8324994703dc3bf4c73873a11d2621c78d12da20125e1c205043200625b8c383070e15e25b5c91b121a376c067803b071912c61078e82841b12c4232814c83ff2dac10381ff041a1dea5b5c7d5042608043bf4a3f85062362216c3530d520b242168c730f9110b63548353147e0b2421687b916d60cdc5b84b6b86a61aa41648a3f085a310c3dc442d866e2dac2168b7181ce06d450f8b70885b10b419b8b6b06a61aa416481e704722f0c06b81b51956328a5b5c3371d8a0d4c35482c9085a079c51f81af16e22dac06b8a1e9d8b0d4c35482c9066e06bc58f87ce9d8700bc23e4ebf80720eaa75bc1e7121910b6354835308592dc635b84d5086630845b84ea980b216fc1234cc38be61a4a62cc5fb0d252dc662c8cc28edb1db4392442d96e210b4639c1a701ce0484093887f08ee287c500865108c60cdc0828c73060e268435a84e505122c0272ec20d03fe006271ec2db0ef5330616b831e96e30cdc21681b51a862724610850f198211145b84cc1836a350c4e48c2118b2143c6e280e708fa2ee409383c91981374e2db8c7e998311543b287630ebe1bfc33d862498cf11f4014c0291d912dc61b082b116e1310e0da881701ce2d646338beb1cba2474090847d18b2143c22f88151982206c26880ff081e1d2c3a9898d183e0ecc5a18820885b0b243e78a3f05921f2419b842c94e32c6c30787b6885b1ef46e28a7116da11dc23e864908c21ad45728eb70f8e18543e6839d08260e4c3e5842d0f82150c3da85c515e929c66e28c590f7a035c62187cb0b5a29c45b78475073a361c26a8b3d19ae3afa621c7b9188608e45e182150f6d310e3dc87b5041e2dae3dc82fb059638f2216cc590b760ab41208b6b06ba19141448619085a2cba51fcd2f107634bc16487bb106a3aa47618c43107a03b451f4d2999ae18fa51fc1e70cea20a441786930bda17c42fc85f51ba620dc6e8847d18c63b143ad8391005e248c3a5857105020e8c2cb8a3e988720f40768d290cea20a441786930d6a2db423e85d30ab2310a762c4dd02e2142a754cd2f1d5220ea143c2870af53aa66978ec51d8e1b5c7658ea89d9b183c5934ea985921eec41a80ed105e11dc23e8a0108be00bc41981a90242049c28788f30a161fd407f817b08a220b426886b11d522634483883710720a1c6af4ecb83e220dc74e87f49d8f34bc763883a9d9311f4287812701562ee41e4845500be1dae37a876a91c307b44704ec79a5e20d416487bb1d8a34a60768b6d105220bc23b8a0108be192441986b70d6a2b9426884dd0c42186441c84470a1e06cc6378d29105a048c07f898c9d8b34bc761c2c9156e1eea75bc6b51d6e1ada760c4451799049668d81249d7f0aa45b54ebb8d46377475d4ebd8c0e099c1394d29804203b423b847d0c92118c35a862119ae34a41c989069d772a1c2644eb9873a11f25b8ccbb06c236fc26e8b709d6f137466b4eb58a8a15a2759ccb91246335c29c85de9c8b183c3524d29804203b402981e91715330e66186b493c319f426a86b6919b0e141c089e10f7910b633e84d51c8a1ada119c02b10b6030c11942c9859220fc45588cd117e10b4413889310ca35d43f8832b0d2e298c6778c970d3219dc33c841319e20a944ea442d907e22fc4498865085a0b3469488e71a2a1a5c5318c970d3203d433b8679082608cc3af8cf106660d6471387009ccf03e410c82fc919b0b247338827119a35d61898955128e35d472c8786919b) (ReplayFast.packedGroup 6 0x49c1b5c08506c208fc15289ef073a0dac323867b0cfa1d5c2ae436b8b6a27bc1ce8bc10d6a1adc699836a947f2e3c51f4d01987231142af8d010ab533ae3468daa994f0214620c32710450fce19583f296ef3bcc2a7842d010a0464193882316ee1fb41078be3101228a476d8d25098e13145bfc00d002a03ea5bbc239010a0d4c08c8809063611224ccc4231d7d0d9e78180850646153c1b3899910ba222c6b58823066e0d741518be3101238fc4bb8cea933f329c2b449999e0602143f68a350f01138e271880885db03cc176899887d30cac3e84323810a22bc19b83231e0602141f483270fda1e066d6882287d30cdc191808507d117fe07c8dda89c70c4c103896d128e2dfc17e43f3864e20921f4c9c906ba0d7c0d5819b1caa2362191c42d1e060d9c34885b5139202142818e2106460fcc35a86b90c96191c33d867d06120c1c749817d04461c1404587730f02139474b83e90bfe3b421f9c3f30b6a38844e480850c96191c33d8309060e3a4c111821f0c521e2c3c486ed033604241b0800504760e042af43f3933e021428186b709a20fcc42e84e3116a3bac44e84a11c9d138e2da86b71c422724042846109c6299c1b082a501161c043c486290a723a4c63d865287e716d471089c9010a31041af819b0e0a022c38087730f1218a41f983f50a7213947498f0486470c8c1c18b42933f16d47108085072e3bfc152899f0c96191c5bb8306933f16d44e486b50d6e267c314878b0dda05f427083091d160c32782cc7b1d2d3c0e04287ce9e030e5c2d98ad105ca351a77fc35d06c2057c23e4efd90120bd477dc213128e3bb25fec00f000e1efa5c9cb870ebe2e4c5fe4ef9860e0c24115822914393bbe103831a9ddb006410088089dd7021443a4ee98c0e368a6f6c5351bd9342e29e85789613041c5848d0b06193b6e34286a49dab1a145ca4eab8556254a01fc03f071139be0288eaa9ca317ec2ad4d8787020e1c42a85ad0abd32ee24d8a948bd717ac0f1854c810b021419b89c91ddd31f6500880098ef1dc4379805e9763081c5144b0998fa284a4d1c49b0779035606a8e6e9243003400b8bb08b5f2bec588447b80d60f72136c16f1712192c184418d8c42088c6b1417582f205d44cb8308810b34bc19b8085031a0d840d5826c831b3bcc21686a906a60a8c15482ad0b5e268c584892101ae037c078818d102211ec4cb86b70d720c1c32386390aba30fe0e681f688f705f423d83090bee0e74327855a831b0b5c0c682fb0bee0e7461f4921885a3bcc15182ad161224842d74b098d0a2c246d68efd0fe524861a986a91de60ab44d182a91d3e0634408847b1dd1063634286a91b5a1f6c3ea847b0d6e1ae4323861d0c721fac2ae81e7031911ee4e484e102fa0c24186864b05a61ad457286191db509b60428e51085a140c19b8ef30d520d4c1b0815f033611ec4d18a011242188413649a38b4216b44d18c770fad24863548a0104da187449089a30fae1fcc41086bd103d268e3428dad0faa1fac3f482150319248650089c91d3e268c6d688111241268e74f89c90fb624863768d870ef22e8a23dc19b066e272421685030b76280413686211dd909b64e486b90d6a190432186490cf619f4208847b09ca0e0449040859ca23bcc342842d0f721edc1368081010a0aa465d862102be268c3da82071452349476a8b950d4a1f2c2f685ad0c8109b677987b90f6e1a1419b842d04da0a8c15882ad0f6a3bec103816d14523af406b8ed5172a1a943e585ed0c1e16b45518dc90f823bac3e384e3021a266a775c98b09d611ac24d811512d212443e683af0dc909b677987b905ae39443db8685066e10b4354835306c2057c0cd81ab13461ed477d8207057228a46928ed50d4a183c1368aa3064a0c7c0a883509a4b275c01a8d2493473bcc16b8685066e10b41a98239134616ec18d8a011bb624344b687c7007619bc3df8ef908da2d8c76a4e9f873a17dc6a34e51866e0d741af82a305620aa4156819b0b5e3bea63bce9f0fe52c263eb87d518ee1fa22d7cef305520ac42168b091b5a1fcc74f88111392140c37687791dd6208435e881f0b5e1adc35c8d870c8e18e472845af9022140c77f85af0cfa18ec35a45af89a2140c4e486ed0ef23bac41088111dfe137c40d8b13093a393c2d788149dff272437687791b7e31b42724dad85ae0c4c6d68989128e25543bd4b0993923bcc15682a905620a8c342842d0a061aa41a987d70fb61f5438086ed18ee1de43f485ad1dd61fac0c681e716122e0c31c867d0d69063616b8a2901ee03e43bf82650a960632775c61d1dd53bee7798685066e10b43de87b90f6a1edc16b820705f63af406b8ed5172a1a943e585ed0c1e16b455184a91df636fa35ec5c30d793a7e2cb85a10b5a3bfa119c2e5046530262308c08998b0c9c6624df381ea37ca5f8c42f17e1147e337851e95a316cc5684a238b8a288a701c2031c0536fe4e48dbe9903308464042ed87020bb2223c435088d32ae16b8caa8a3f127428f4e7b9d3a3a7a6c5c42f1cf534961ff8d24988b0e1c6224afd8422362a2cfc59f15f9288e24f8a228873171421c4e5383e22732363c1c10d8d36b61898dac94d7170c5354a9f8cd62a7a513c66b144d02762a7809c852b0a547294eff903e208435ec5430d793bf640f8b950416131c2628ebd1661)) (q (ReplayFast.packedGroup 6 0x1c5409382a3055203fc0828103020e012c380889f0cda13c45f989a318f61b7c4838c67060e073459f88b09347039c027802310ee11e465d89a298cf21844478c7b060e3be410e8c67116d3c164d088ba98cf170c12a4bf38b4216e463388b68ecb19146e58d4717721d925c8c01d172230123b2cbf30742114c1838c7b0ec93bfe6eb8c8308ed3bae22f8a149d7f0d3418f82990d9135ee1038ebf1af5035606a86689d7f003c00380110ef5393e5f388089b9303b46a28d469b5708a40fb4d9799a6157264ec46b09ea124a644c5ed1a95018615489068083018410480409313262440648318ff6183c4184c67997621da5e0c4991b2e0ef20b3c1a702cd268e22f8bc11346124a5e0c45f1912126255dcbbf115d2816050805e8df30b5416988de85db07fc17a416786be007617682b518ce059c1ab8355056a268417688bf1782007434e85ed0d0a1ecc449833106a6039c4068d6f05ae0c7c5628b95193a183c13188b30a0622f46cf85ad02a2048404f817b0142351c6e486450c820e74229828b1409007617682b5003a209c19382ed056a393c00ec2b506620bb44d088bf0d0a059c55d85030d4a0bb415a8357134222fc449833106660cd46b782d7150e052c26480e702ca103409380a3003a1be255dc6a5115613142638d9f157620320b3c2ed056a268445f83311ade052c0d3816697830ad417689a1117e1a141988bc11b56209c19382b505da0cc44d088bf0d0a2f046d58e4f9562209a6d5c2d71d752f0617682b5134222fc19886851782319e413832715612f0616b86a31bba1a842628ac51b3d2c062d0857a958710c42198cbc85db0bb41938ab105db2d8417648e995861a8a423c61515a90bb6423833105da23a415a86851036261440e881706ae0ccc19a80e71c9d211e16b833105da23a415a89a11b560d5c6b7814b108e21ec5808896908f0bb447482b5066226846d583551ade319c1ab814b108e2eec3368333066a2f0472b86ed0ef2039c48e8b6d09d12f066b7814b13ea2eec342831f06a6046440180e7024e3afc18d87e705ee032c5e04ebf863e098c1338bbb1ade08e410382fb019603ec493801b0d92185431986430d7a02ac45189eb120d211e15a86850662211c4458b0186660cd45ac80e7123a118c093816509d2028c5804c678cda0cc43428d6f02960c7c1ab81190b2e319c2d085bb0b7216b47458ebf04ce098c1038333066a2ecc17d80d7019603ec493801b0d92049c31989070d7a02ac28788a29d7f1fec4038805077227442a18b5f0b19319e342884701ce202462e8c6702c93a2e2d085bb0b7216b43f587df0fd225c43ea4c5d8b7e16a42da8bb718b9395e228850e97830b5c1a981190472038c18d82f7121a035c01d81e703b62e7c5e080191a1e16ec1204dab8d0a26146d548e996c21a2c4744939842a24e2727ce57024d23a617689a1113e202c198882505ae0c7c13182670642039c447835706aa0ad408c891906660cd40938e4f11d222a472bcb6d123a143c27480ab160123a644f866d0d92185441282d711d218cc65d88770b72190c1e4847908be19a42c484989c9f1344278891d115138466ee86a10bc224826fcc5e9053218ca690c4c50d452486205892085db2d841764ac3930a19b46ee8ac30991248600a8920908f261445342ed85da0cc44d0868b104a206c4c2881d036a37e44238817056a0ccc19a83630562039c001c08b0e5a1c143b986e90de6049c5b68d2109d2097c667800300bd0bb66fc82ed05ae1a2c1988e11112e0ccc19a831f04ba06d443d82b5108e0d8c3f282b11002081c17d80d71a4138460d38df91c220cc46b7814b02cd3486382877316da049c5cf84e90a1a333c483802308f219243268d209c230bb434589a1115206d416b8331063e22a43d8866d06a61b6442386c30d820d8c3f784d109ea13e42f4829905462fbc04f8633101601ec1038ccf0a1a09ec43b843f0842171403683b907bd0bb64d0868b06620bb46d5c2d7113e1b2c6ee86a10d460c7c2f28daa85db039c198868b13061b2c0d3833506662684447836305620bb20b3c0e702cd37e619889a111d20ccc19a88a701ce06d41b1888b056a049c5b680a90e0a1dcc274850a91d31a2c4748983113936ae26289569ad710cc6994bd382e22f4a51fca3f0ca52dde43d8b769a6710c4653ccbd10f52ece5d9887e924f12f44934c8b84320bea5bbc84d12452d7e2f48c8a947f074c18549a19c22240a3abccf51a921d5c49148d984c2395a3abc39d14c50dae5c38675111d0cee622855e867319d45c342b586d6069c073835f06760ad4719888f06720d8c09380a905db1c1438b8477041a059a15ac757134208e41b58085034e039c1af8363024e0cec19c80a9056a236439982ed102d26863ab836b034e039c1af8363024e02a4042888b16be208a3abc36b034e039c1af83311ade052c0b3436b810a069c073871506d608e4093888b066e04141b089a111b228fc13f8df886d7329c3ab8b77085a021416b8685115e222c40487ed1c020dac1988d331ade0c7c563821304de00643528153098e1ffa1b5c0e7173e069c093832b06d534ce08c8353194e2e3e18d890c8eaf1d5c195888f01ce069c093808504720cdc1b089a1143e28fe35a8a3f0d6d1d5e19587ef066e2ddc19588b10b6a223c0738b9f034e) (ReplayFast.packedGroup 6 0x4cc45a478f820a04845e98173118d04ce01883110f9a2d94018830f0fd60c443e6885902660f2445c86930bea17c42fc8807115a38fc06b8beb0b5e2db45c245af820a066409043c9868e25d2099c6730cea06ac45c86cf130500c61e488ad19ee04cc19880310cb627fc2d74031879222b467b8133066200c42d7c7eb01ce2544443885917d616bc17a82cb05b6301400d878e8b5f0854403419585fa0bd433285ae80630f24456895119ee04cc19887ad13fe083c25782cb0cce0b6c3c78afd0062171c1de8a1306120c1c44d80ff043a1264128819500e11d5e13f8b128e93229436887359dae189435187038d42131430388f88c4b1a0c34088f88a4f221c42c812708fa11dc287804b004619440558307180a08744a187ea879333dc0998331110e039c29387eb0b6a0f240508efe8a4f33dc073813306620f2423b847d0ca20e5c1838873043a01b44a1880687931eb421e41ab8cea0d1c45c4133826622b40d587cd128a39320d5c133115a261c0cb888710b206ac4528b6508fe08060738127024211f45b68a1f0a1628341e480ab020a008c20783a30e921c0c37f86dd09d20cf431241ab8f5a120410086d10d9e22dc45c86750356201a100c3750576201a099c2011db2201c4c382010a4e04cc3e680e7032e049c0258e191285149e1ba8133130e024404c81c70da21b3c45b88b50a8222e2099c201130e1eb44b782bd100e06fc1038e2b01f204cc4ae879f1285080640385270f9a25144b682010ead149e3f585b51bae153c4c3819706a6221c42c80e7024e2fac09089e50096041c58b887311363adc4f7824107220e7415183750e6a229424d852715bd1cd65ac850f0c9a320c2ae82810c7a1cd415b4e299bae091c1208053043e38a2777c66d0d81261e1b9898705ae0c7c403826b12193b6615f880699ef1f344a2880705ae33da726ce4d12a21d5a6c8c19d0a15261e33082f705ea1a346c8801301960c74146837306ea1eb440382630902261a146c26b051a09a26c8c6611b2125ae07c896b07b93aae71f88069b2333dc4034d49840e201a0dac1b51b212f1617a89470402201a3b4c8210626081c17c89550eaf0bf407c878e8403084c100878e8dfb1a3c34688f883571a5c1968449104105de45681770356066c195888710b21d5c152c2a506660d720bbc32b115a33d46a485b5110e216448186990c8e17ec3b086fd1d560d8c1af8e93050201dc491817702d11cd639787350dfe1da40d08bc49d9b06cc029850f0162091a765c33110b5095e03785c504ad26d6235848f136a13d41644e478b8e391a211c03908460eb275fc2a7055e1c12088c46d0222125275ac37d06ea06fc21e4e7b90123bec17e4e778d9a3032736c30b060e05ec0874b03951a332c4a983351759254e6728cf51996248c5818952993b32743fa4dc1847a39b2693c61f044a15fa692c0571a170abc1224cc3872e20b265dc60d0c0a2c9a658c0e51b4d32763038ecc98cf16ac76546ad8d5a194a620c2271c6a167c185828b1a093056065832098030abc153892297e719dc6614bdd89b212325d9c6171a152eb667a835d06be066c5814b918c122a8a5bfc0e71b4d18e631c89cc8d2b370434a4b3f8bda3b6a4f9c3fd0812184a4b1c4611336121c085896293471224243810d168d268630e85a5044e2412435c6b30d720a0465c40c5818a194a0dac1b5065629645ee828119ea1a6434b8cdd0a1e2eb420886490cee05fc05889230e0a0e0c3b9886a9317011473b48918cd607623b2c219040a0e3238ac6871961168e34484c289cf05f442d44ab8762169c2be43d982e222421eac107113d0ad63028eb48563082c4d341b184521b820d3c383070221042d1885882cf33d43ad40618916123425584e680070ad4030816700060c9c413401d83ea349a001c1b1056a018445581a7003a0d8407388651126000c093847d16b2008c32882b08363018415a8167101a007419588bf117a069c58f87f1040e039c449835302322684692836103621c5409382a30552041c08289f31142367c262898b1db63b5407d85ed1166006c6e5890683c321443528b950bda1d944514061834e059c00e81e100c20f541b080e7064e000c40e43d582ce078462042b197223b22030c1e100c2059c36583271801078600e836102320d4c4d18b3f07b2268406b82a303c2000e15882a9003a2c7c15a8bb3000604820f0c11906a601844d18b3f07b2268406b801d163e0b5c34287e7040e3af438a812701fe041c02588970cda27cc49584f513f611ac64e8ebf0932129c1dc83d504aa078411b49f38c1e27cc76d43d9803a2c7c15a88030ffa039c1ec836105521c54001cda7020a000a59fc9a3003a0d4c08c8b7f1342035c4458b3f114d2dfe00e88030ffa039c59fc12716b211f46e2802319063b224d1c0610d0a00741a981190d9639ec76c86a30d4237742628e4f0b5a2cfc1b082a90562268a59fc9a10c0e2dfa4d1cb2501ce1c542e88e9f08ee04142318c148ecb16b43b249a19bb63bbc514406182ce0d4c6ac89a11016039c412888f003a0464030831b0fde112445885b51bae2fac6418b5880c3268407381a7111e007411c89a311520d8438a812708fa3714287810500460f240308ec89347059c1a98d591342209440582070472039c0d38861111e007478281b106c2))) (q (q (ReplayFast.packedGroup 6 0x12442688cdc8cc303a464646258816181c3cb46138022132c5fe8007001e2dfc3d44527820a068409044cb800e003c021804509962a5c008800f000e132c3cc87a9032e03cc29344cb8022003c00387a9008601142658311028e262c0cb80d70a4f01240228a01154e142a265c011001e001c3d48049008601143fc84cb0282035c48e84d1140212443d344cb812a02340e444b992861e5a1b3c6610d4506ae001836682ef02143d7403182ee20e401881aa858b0c5475a8377058a10f221dc68b0d821b0c21d8a53063e0c7416f89268877004c16e89270641097e35a82810bbe1cac12f42e391ca11f45b68d7d03ea2382018c8070e9200c429340758a06132a018c031104201d419688b680eb189445a80311042221c42c87ad05c601d4213842501e6201c472898f03ce22e45b6827b057e1f8c3f5816d031a029203ac2e300ea1f343128685006220843d68807087623e425d84b701e623940f38a6508fa287c44d839109720c5415f8eb50d3a09cc131879f12de094455e8069087912e60f3803110421fac6fb8c0f0c1615c4574856f11721734332849f06420cc452a443b8c4a100e2818d7085c700c44ed8820827b19e43ad40759182189409e88ad035600c44108ab715be11f401781e70d3a22d40d48a0d118a201c22882e30296059403a807704f61bec15f8c810fd50b8e09e88ad035600c44108adf143e1b3445c88b5141a11445b681a9118a21640908c5719ae1ad41988ab705c62804443831d04ba080419e8d451d6506ae01881ab104104f60188821027a06ac31288ad0062208455b81e70e06109c403827b1d3a0afc48b413d915a00c4410813d035723f445b413d8c4a109409e88f9096a12e40188821116a221c56f81a9141a2adc512880711e604842288021127e100c62b8df7138504f6460843b035604f221dc0311042184c21d4ae788a20abc3224adf806203b441048c180622ac441048ad800620e2201ce9d118222b434286a116b6382420188b88c4b2b9c46088ad0062208459688b71a5e20e420188b90d9a18924c1c6e915be248a201c031104203cc45a847d07423a7c5b68a1f1afa221c42c8bc5033a06b44c18cd70a0a190c35a863f0502100a5e2c031104222d444388590a1e142c22884dd19ae2b5435a4b658d9a1a8a596c8b5006220842fa8a4095cf201c0188821146a0cb45734b0380de0c5412d4ae79daa22da56fc01d16dd2b564728b2d17ad260e66b8a1f0d6524e600e875a8e6b0df41bb82c30879189635186a70e6a189248bcdf70fd5229633686e315cd21ce18a8eb48ed3018c6bc47038c4a1a82293c031146a20820bbc0311c1504f630988b6806300c441c8527114a05dc45b868505c20b5c3d680030f9a04f476d88b5100e1da430786070fd623e415681af06c20cc44c08ac7063e215c13786fd81f20bea09ec13d100d1be637a878a827b05dc45b8685006220e4293842d11720b8445a80030f9a1da43f582ad114a0b5c6b881af178a24741b088f30a1e13441988873087e3aec543831f0d3a23e46fc841f0d92195c3368939077e172c1ef813d07b5149e0bb88b70d0a00c441c8807116a021445c86cb181a37743814177806220e4195817701ae2be20bbc0311072149c3f58eab02ed149e01888390656000c3e6831315f2035c6a482fc86df0cac58141338bea352a018c8b50dfa00c4293836906221f3409988a5061e1fac443885906de22dc36688b9031a1be42f682d71db62a1c6e888f9081a06a45bf80e704022cec2d785ef182d1be6018830f0fd6149c18887cd026622941b788b70d9a22e40c68369110e216416b8685063e09740d488c51a86143c285891708a21374759820086df0dbc40344298cf21a4a1b7c527026600c434886d306221f3445286fd06da0da41b784a90cf223e434985ed0bea22b410a827304f637e42148cdd0cae197456a436f956600c409988a5061e1fac2dd888710b20dbc11182a7179e260c3228641088a0a2c37c83069307149c09980310d221b4c18787eb06221f3445285bb05ae218c0a582a7044609040f3836d0bda17d413d88ad00ea38fc0d480d702c90dbe5598527026600c434886d30d520c443e688a5061e1fac2dd888710b22b7c0d0810506de048421f80d7130638fc6fd4adf965e260c2fc875f18023132559c6770be21a4a1b7c6fd0062149c1b7836d06d20c443e68133114a1eb40b68c3300960b5c345831f10c62b1c131809f017e01ec03c885711f1260e31f86450c560abc3c586ed0342143a0c6c33d03191bf601883ff0a4e0da416b86fd15be0c7a293c03106221f3409988a510b2149c45b89830352337428784d105ae2d9467b88b909aa2aca67bc867068e17a43624b65914a1f3437e8cdd09a223e42548cf711720d1c361866d16c933de45287cd0352143c66e885915672ae426e841115652b7e13388069307103401883110f9a04cc4528527116e21640d48cdd0a1e0b5c4c188b91572350c26e8ab3916a10de33a8451086d261e0488099038d260e2688867068e37e4362497585ae219a0d5c5ed0d262ae40d58ab31171184e30388068a4f04cc452803106221f3434286a30d4237744ba854f05ae06a475d8d7101ce0cc4293861292eb06a4443885916fe080239ac60f100d04ce09988b70da21cd440340618e0a2d1c3b980608267) (ReplayFast.packedGroup 6 0x2daa06cc00701b1245e003896e80e3001c03848f9800e326a40cc0071031215e003885691c3001c4af47e3800e1f8a1c4c00707110e3e003838e880b001c20248d5800e2582203c007080d0e36003838c8b27001c2c943fb800e0fea469c00712cd1e9600387a48eeb001c3ba46e3800e1b8a460c007135d22e600389b88903001c240443d800e10f204fc007013d1d2600388d2887720ec1a3868b0876208c16b8ac50e922d942128a8717c91d2645d89750bda202413786930c92352c5ac80d70f9e0c4417e443b90760d1c0798a35065a22ec4048be30d9a10ec44e8a1b0fda22e451b443b8d9a0d1c3368749087613d45f348b9862a22de5b087ce916b001c27889850d8e1b8a456c3b31791226e26e8b890a1522460728bf8910f021400c487d80061efa42cc87d092920e62fa8a7311a917ae1a3868b0d861b1432d8821063d15ce2b985ea904315cc6fc4031912200c2403ca7d0061095e12b80308e2b1c5401847eb8ae62d6a3e6c5731781069e2b981a68f672c2401847b18ae63b7235ec6bd006107660ec80308f5f25c401847ab96c600c206cc0d900611e9e4ac80308a3f147c01847a3953e00c23d0ca2700611e7e53580308f3b288c018479b8ae637fa21cc43900611e6654a80308803100401847978ae637823cac98d00611e4e2b98de283fb07f40184757993200c2338cd31006119be2b98ca08cd72bd4018463396a600c2318cb37006118b662f80308c4b2a3c01845cd983200c22e5cb0d006117165a8803085430a84018456b8ad600c22e1ca3b006117064ec80308b2b2694018459193a200c22c7c969006108c611880308b0f161c018422f845e00c21dcc3b90061163631880308b1718b401845898b1200c22a5c54b006116162c280308b0719ac01845818cde00c22a6c5c3006115262e280308a87170401844cb8ae61e7a11ac573046912c62b98632846f15cc11b44a58b2a00c221bc58f0061102e2c88030877f163401843bd8b0600c2164c58b006105de2c0803082df15cc2a640978a9200c204ac543006102362b983be808f15cc2e540438ae60ef2010c5730b9900462b98670801f0b5c4314007800e010c6978798800f010c3cc8021011a0044003800f0f36011c079832d11ca1ec43bd81e70da21a1476b807f13ae3484205404986f20ddc15f8318808f010c51a8798808b05bc1af40438042012402280470f4e010c0018793093a124427881770f65010e3cd8021008e1e9c008804317fa001c16b83c90f66003c07d80e7012a126c3d085af05ee0bec18781e709621e545f589df020601643ce87a30eae090c1e683991a1d02560248045001e1244268892705ee0c3c3ca809519b6125204ac66f10be00c41988a4c8087010c022849d03860c440a340478022001c00780470ff205dc04a87b10022003c00380210f0e1a1436586a10d4637742628624812b00440078007008e1fe43ce87a306de1eba023cb610f2600840e18043008a0c44097813e804302543f583910022003c00380210232132c04b8049008e0b243cc82cd01e629946be8a7716da23943d387b103ce00bc24f877b086e1e843ca89f1072612943d585d1181e182c31a8aac85930b5c04a802109960b2406b8a010f4e127c3d089eb0f5626fc10a8796894b1e743d186e711be1c3c10f8e6c859302546c08020812b004400780070ff234bc3cc82d70f461fac008800f000e1ea43fc80210592247426887cd08ee00b40d7850f081e132c697879901ae025404681c90086011409f83130f2a1dec40387a709a6037c4fe87ab188a0e4421f804909460f7c2cb83c102321e7417d81e7094a15745bd87ae900f0124022849f0cda1e8424c83970cce27f43d547cd8092011422f84610f9a1e9a3f5c011001e001c3d48021009201143f587f9059227dc3d3866d08ea3bac48e47eb8022003c00387a900420124021804513ee1e9c23e847501ae03cc22f879906220bdc09f865b032e2c6424c470386d20c7a25cc2410152090a252c79d0de61b8410f8241048602a402e4437808e010c49d40eb8622376a010c011004219445ac8bfc804312943d3801117fa132c003800f0f521c0c25380eb0f3203b4512812111ca008421b850b09a203b402480430f3a1e8c022850f150211f421f80ab08be19341c8898d07be00c42cb8ef90d620c142bd443781da2c643d38011000e003c3c3866d0092011466d849881d70044003800f0f522ff4001879b0996129c38184a50f4e0124021879d0f46011425c87b10a16143c68e84d1087e10dc3c3866d0932199c22f847708ea035c075839105f60bdc1ef81e7061e165c3ca8ecd180a05fc3f544378f3a2ae426a84dd082210dc3d744b98022001c00787a917fa000c3cd84cb094e1c0c25287a70a16143c26887490f661ebc22888c509711d26342866d0d9a253a25cc7a70e92134468e82d700061e6c3ce87a309aa137466b84b901ae03ac17d8ddb03ce0c3c3ca87eb9a1e309225cc3c10f4e1e8c02284b908ee1e5422f864d131a1c2401847cd8cda12623d6c05915c512c600785bf0b6612c43d5475780b23aa44e38757048512e6021804709711d2602385ad0b421eac4e887ac8e070044003800f0f5206a45fe44a5899611fc252412583660492309c9ab005e156a265c01109962ff4003800f0f52012402286130f4e)) (q (ReplayFast.packedGroup 6 0x25b412f41c9839222a40f088a316ce24ac3418d5283c30724454841b0d061a942f688a9025a207412587e700c220d40f088030392106c34186a30952100420e896d085a251412fc25f0bb110b6200824b0fce16ec5ea87c91bae039c428887f031a2ce40c285af1d9e2b6220ec85110fe0c441b487c905ae0c7c073818d04ba2fac2d78eb2883722a44958a751701100612587e70b760e7463441c991520724307880283c3018441a88a91cee22aa0e4cedb1151066e52984a480c3066c030824b0fce21bc2df8803025a207471f8a291146079c1cb8aab168101861e0812d103a22a4401824b0fce000c3e4842d0d0a229c6f385bb0392127c44b846105ae0784198831f04c601841198ac70f5108ce10986fc80c304b440e82d713020cd443f80f71452079c1208dfd04460c14030814f046507861b08a6706b90726096881d1006066c4b980030f9210b445588a704961f9c51481e7042637f43d48583039204461dc81108393092c3f388a9025a2074001842d0d0a229c2dd8de7033628a40f3824700961f2412082231bfa0b5c1e0887f112e07240a080ff160e29744c083b51ad20d820e4c22306a621fc0cb882b03922c7c0508335060a01820cdc80300061f2412588a9025a20743428de7114e1f9c06b80f901ee1ea416c8265158e257c198859306c238840cd81e085c703e4645424b849604b440e831312aa251c12f8e5a8497092c41a80030f91095e154833306c1092e096881d061e3814125825f04ae229a12fc12d103a03e47514257825a2074187824b0f92095c45189ff0cb6199c16d80fb15fa15342e3886f094e010c42c8cff112d095e096881d04960c3c12b85ed10060afc4b28e2f05b603ea12bc12d103a0c3c2d6824b01ae24340f38a990ab9092e096881d061e2aba124c33d0c42290c5424185824e048c0d28a1c8277221442b8320825b3a9412480ed11ca092c3f3812d027622a208ac115032206141bc424f887a0c82125c249025a22a4453824f068e092a127c8ab0d0a214443f824f121e228a127ca810c9a03b450f8d7d11ca0b342d68d4503da0b8c00e861904be2da2125c0ed0496280444b424b81da239c33f8239023219b436184f900e2092c4c38378849719fc16680ed10a221fc1bc81971006303c4518d4511ca367451281211e0207b40838103112e1b7c45286f11409092609687c904921f9c4b48872849304b44548e13027707c44518e9d100504b6454812d0276384c42881e703e207a40f788a31006182c53280f3059a35f423e86df07221c2c2b78e6d044e025209dc8a91a5e24cc0968835174e214443f80ed059a063447281e903de34345f58a1c825b1f9c09687c901da22a46978835174e24cc1668ab111ca079c124804b0246289408281071dca095c19e830508021684125824f027510060768ab11dca21fc20086b317461dcc0d28704880303b4454885110fe186440186bd05c6228a12bcae50d6a1adc1838621174607343b6424b8c3a2bfc2bd88f5114509263f3812d0f920b344548d2f106a2e9c4998257043a0c1c185833101fe041c44b86850492168430e84cb1c6e15fc18f84d1075e196c5ba4249825a1f24166821d0616041c44b810301fe0c1c19888a91a5e20d45d386cd1266214443f82490802092c6a2896e8803225c2c080ed11ca079c1668ba70d9a214443f886f0c5a0f0c45185ad1b3a372456a8391100602841ef841b08ba10744f143c38b9a1a74200424b956222a4780896e8493160412582490a92161c1b984a70922062432a42578f9203b447281e7059a1f9c41a8ba71266214443f896904aa04ec2a68549114621bc6a28dca82771f2407688e503ce0b343f3885110fe200c09d85ed1a8a09ec45185c71daa21bc02184a7084e33fc23b847d0992225c22f8391096a2ba4247413b8c3a165c16680ed0fce214443f86410c7e02c409d88a30a6e36744658ef9067e235a09dc87f0b8e21bc6be8b6d08fa0f0c510412d915234bc41a8ba70d9a24cc0968685027625a441a831504ae01a4031843d110a0dcc18f891704c6200a09dc2cd043a132c57f830711460cc409d831e92d30afc401425784ae20d24a1c0ff10b504ee333865b059618742d082dd05be1ea409d821d1c6e0c2c2bf84d1090a03fc1d78499112d04ee10880630cca0c544dd82510b8e0a8c1b880710c8217b42b7803d027e052408984a2825b04b41658835128608741188307122e04ea4a1c8031286018c442c2dd1109250e41a82bf04af0c544c58250825b20d4096821d0462245c542813b86622af4401412d92e225a44518835062a262c12b886f0d0a200c15f8251027601a4096894282770e5c18a8251009601a41e6843d075e0dcc190813b133a12444f688969317079c70949718b5a25be45189698d7a200a119c0a1013d011602282328f2f0b842a78ab5156e0b842a78ab511ca1fb43cb82e10a9e2ad45a780f50fda1e5c170854f156a222c11382cd06162a240bd89cd1c360a040548e0c92cf0ebc1dc8df5113924ee39a893b03721f8a4b0c0f9128a00624afc01304ca1d624acc9590d0a0c844048e4f158e215a4acc2dd05be00624a7c42509762f924a1c43d15790b1621e809f10560dca003c00705891cd6003873490e7001c43948a5800e22923b2c0070ec900fe003803e9277001c75a4927800e) (q (ReplayFast.packedGroup 6 0x1204117888b0bd61b663f082ad1b6e220a098c329105e000c3e1889307e20fbc1f38089010e020c36c813105b60b643a3806515862ddc1dc848f0b960f8427a83a7090104c644986d9065220bc00187c30cfe0fc41f783e70112021c04187150cd2170c17b8ac316ee0ee42c78111091e04c41c784f507c60f8420b800c8db30ca441780030f860fc41f783e70112021c041866715862ddc1dc846b0b96120444585eb110610d421786950fc21ff41898964865310cc19486fd0db21a143518ddd098a120236cc6fd0d021a842f6888b183a1b6440b83f107de0f9c0448087010616ec2d687e1182227fc1078e05012a0b6c12f87468e370fc41f783e70112021c0418c1d0b7616b43f0824d18211b6636c86fd98521b1a36cc19f0fc219cc3fe893f1cc6220a136c32b175908060d4820082e305c413645ab8b561eb236bc5a51a4d1b4e2de8d24883b0d3c20e4111893e0442281c5030da5128e28184a2894f140c25341c78a06071a264c50309911b4628186d68a63140c36c445d8a06117227ec50309f913ee28184fa89ff140c27f40618a620182295c52b00c114be29780608a5b14b403045298a520182299c53300c107060e08060838b071403041bb837601820dec1bd00c113ae2758060898b131403045238a4601820e1c1c300c1127624e80608937126c03044a189420182290c52100c1115e22b80608a33146403045258a4a018222cc45900c1144e28980608a37146c03045178a2e0182279c4f300c113be277806089db13b403044f189e20182288c51100c1131e26380608a2b1454030451d8a3a0182365c6cb00c11b3e36780608d8f1b440304695855a36da339c433086a19cc33f86b3112517ae3048624833f03740cf851f8d7a1ff2240c017002a00343a3419f833e17ac27c826b10d210cc21884810936329a240c26b10d2147c24086d101ba152417087fd057e012421e806d08b202fc21183e489031b4434881bd038a12043fe82631dae0a6c21e831f063a3034338c2df138119562d6863e8c5b16041dc840a8bd710cc21885eb194e09ac434882f00061f0c44986cb0cfe13c44c286c70ee917ae135886911261b2c33f80dd086619c42f587a71a6517ae24088930d9619fc18a84a100de22d40a4812f10f5147e69c87fc84d7222c2dc826b0fc2037460e85ed0a3e1ff22c3c20b100d147e218842f07960e441cb856b110513e620d882e879316e460e4329885e141a135c5bf085e10c40fc87c31ad609ac613806084d710d4217826b11160ca4042882f0c7e1b4473c432981ba1604449868509e226145188331053e250c28f426b86d6224c1e4882f04d6222a0fcc5bf1859037606e819f9852018206ec88b09f2224c0cf8537110614fc3278587105e0b043fe80dd0652223c3458aea81bb211417382e9005607e438d80dd1489161e27c8893033e14dc441864f0b0e1f0c3fe8c0f12b6223a2efc8e705ce00ac0fc45878b4210d42188587062a177a2c3c1c309f2224c367858706960dda2efcd190fc1161e0cf864f0b0e0cc447b87e100e20df22c3c37b0fc61ff227cc19f0c8e2e1a0cfc88b0b42067a0d5c3270355106e19b89c8858316a421884351a3109ae21a842f055a190a0cfc431086a15e209ec4410a1d04ee49c85fc81eb02b4399819f056d018645380f5106a018443f885106dd03d616088ab0d16229c07a87e71006018443f8851068e2b1c13588850f5204ec43180c10ffe032c206841b103a38fc45185bb0bea2f546ef8bf30d261b8409e426b858222ac030826b10ce25d416588fb103909ae0308803114e09ac2c3821309f2352c2f685f504f6228c01a8e3e8bb30c4458a44f981ae039c17e83110f911076345841c84d7200c13584f90b0f106c40e44f990061f8c16088ab068e1a2c007818f09f217ac2c186c289f3229c030880306da0bf422480d70266228a160c2c100c219d445380f50fce30ac04288351006296455c832d0bea17c440e88a3062238fc3e480d717d606342d78b6d18690b0603088a7100623f455c881d0bea112445142b985820ae404f442d857e23ba07ac0f5106a200c20d881d040e385a20ec1891056196c361441b91fa018207ac41b103a10b42f6885100c2229c20d881d06520b4443f8ce519ea332c3ad841d11461c343a580031006292c34b899301ea191c17388df039a39b44fb8391074612ac2b5442d9482018220ec5f5003a1a5220dc061114e000c3e488030d220c4c74c84491a76228a022c2cd1a2a0ba402283088803099c302827884bf171c4ee4259837e1b8a125c41f08320f920f0c547071d072618a8258825b02543344061914e092c3f381e10f9216ec454812d103a018441a88030392030416d840105f6035c23e84770722193412f88a3181e182c2b788ab15c2025212fc5bb08ee19343288a1f16da16bc5f5885110fe097c6eb8e9f03d62fd46028b05179a237c14285de88030724060824b0fce07843e4812d103a214443f81e71742097e2dd80e713de0e741d08beb0b5e2db45b78d0f180209020e4c803025a20746d9880304be0784096881d03921ea407d89728393200c00d824b0fce07843e48061106a04b440e81c9115221fc0738beb08ee320c19882d70d0a3aec514869d06da38b212fc12d103a25b43d4821312190786096881d00c220d418889451006) (ReplayFast.packedGroup 6 0xc5c2b740b784f609cc05b8187052d0ff61fe84090c2121ee2c083b914d121be0de81c5013d21ae04a820f0a9a24b44dd8b1090d30adc1234297852e027a433c66d09e21b0a431c06d04a9214639a8375038a10f2425ca870991211626284c7077520d625e84fc905f03cc23e481d816a094240bc3b108963354245848d009e11a426d83bf8dc2115a0b3c615077d00c60188166827700c409d40f5806203d2022c031008906160188184900700c4714436f80620dba100c03104011ff601889828fcf00c475f47e180622dea3e4c03118011f0e018886a8f5b00c45ae47a98062254a136c03104d91e9e0188d008f1f00c446f433b80620cea3b6c0311df11d860188cc48ebf00c4737475b806233223a3c03119711cce0188c448e3700c474b47158062381a052c03101491c260188c088e0b00c46a247018062341237fc03111ad1bf60188ce28ddb00c468746e98062320a373c03119e11b7601889bc8db300c463746d580621c22339c03117e919560188c048bfb00c45c545cb80622f5a2e0c031124516f601885fc8a6700c45c1452f8062305a1fbc03107ed14a601886dc8a3f00c4373450180621d7a27cc0310ec113de01886ec89df00c438244c180621c02045c031011512fe01886fe895f00c458b448180621d6a22bc0310dd110d60188b38886700c4425443180622942217c031143910b601889068837023c22b852f0a66127428043f18b721f7a0cfc6c7033d0fbe22583cb07a2015c58943e78d8e1a9a1e9c44b0b810f2604c8b0e87772c9c00a8017001a221a181c64f060615f219cc64f060612aa194c4ef0a550b0601881070f1e3104091426b897e1304334425b89ee130a098c7b700061fd206ec20f126d0226274808780621dc43b787530ebe0ecc5d94083861e1b344c7837506ee0af445c87eb0d8900c661484330862329c0988339006212bc434403184d60fc41f783e70112021c0418435086219cc608842f058220bc20d889304d6037440b80030f861f84189806f0776126c0188131041e171c496825b051e08dc16c854713f615b41d283d3099a14a2160c49b006204c41e482c10fc210b4371832885830b04135442f8b523462216c03104d6037440b842d0ff90f2622c81c500c10eee24d813107920eec24743c98936198c22f888b04d616841f883ef07ce02240438083086a0f246088cb508ea30743f083910bda3652135c26b0ce6220a1b5c3b909360f6a135c42f10d212043f085bf04d6205c1b5851f1852224c3e185831ad612742788a6f09f216f444544f9843213e2240c42f10d209ac40b820f0db2222a217c42f0fc2150c1f883ef07ce0224043808315862ddc2c083b90b2208bc614849b06d6224c2e584f1091e11ac236838d08721202217c13106520fc40418089010e0f9c1f78ac316ee0ee42c08543086a10bc2e5888b0b7630a431f849b09e217b42478db908d60e9424040d9841e0be2018c131185200c4367832880630fc4041808907ce0fbc0438c2911160f2460884af10d204c441786d500061f0c2508ac316ee13c406c881701ba00c206cc82f026212bc4348c2911161b541f880830112021c1f383ef15862ddc27880030f8612841e48c11086a10c401885a1196a15fc3f0821d125900c633683b901b2150c04a85cb091e00c431885690ada11ac2108016895f09ac40b83f107de0f9c0448087010612bc608888b0caa1b662dc85bc8ce7222c1e4c131111e10d421783c88673223c27883391125195610a87fc8b7b10d4218842f188e0f2c50b863e86d704c41b5451f886210bc0fc44f9840a1d1a1e4c5f50ca90eee336832986d6224a098c88b026230a46b58329112619fc33686cb09e21b0c35f829f0fd61a82194c329010a20ba194cc290262037440b86c70776222a0cfc4c70d4d04c60cf813110d20fc41f783e70112021c04184af18220f241948ba8879304c4434819f112619fc35085ed0792222a0cfc19f026221a4257c5b3086210bc56943bb8e3617b433986a0833f0fc4041808907ce0fbc0438c110a3e1f841dd813110d2222c2de83c90bda12bc0cf882e895f1a0c37e86a087770fc4041808907ce0fbc0438c11012a04c4434826b102e0eec3f0854d041e15b440384210c0612021ddc13107e2020c04483e707de021c60884af07761604434826b102e10c421786d9105e13e444583110b7a1c5236cc13107e2020c04483e707de021c60888690b7e067c44544f9812a04c4434826b102e254449344af8d5204c4434826b102e13e4417888b095e1f842de813110d209ac40b86a9095e1f84218842f0db20c4438acc2d0f851b66098886904d6205c22487fc895f025418789ff095e1534702865b05b62bf4203863289f304c44348329911616e40cfcbbb055a147c3f0413187e20fbc1f38089010e020c194882f0262205c0cf800315862ddc27c86a90b8a0c8a27cc329105e000c3e183f10106022404383e707de2b0c5bb849f0b020ee44da889309f230442a185eb0b96120227cc329105e04c440b819f0fc210d42178695111504c6194882f086a10bc27c81310a92150c36c888a89f30ca441785830836224a098c131065213e2098c329105e000c3e187150262127c6b54715865220bc00187c3112619fc07b80f90e8e0b642e18d6b0a960ca44178435085e0ee4235862d0b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c015824292570b5470a49278622244607387b691bf13943ea87f501ba1fdc1b7832b01e2037c4818cf50d32298c33b84130b7a16d40ea44e58fee13943fa836f1011139618780dd01ae376a06ec0dd1a9510ce32088df0c7d08ee0838a2c821b1c2c157823b098239b4086830a81bb139440485f50be217e440280dd0faa2db43fb84810e1a280423b847d100219442328e6d1522087c3fd83990f1d037640485f90be217d427287b70fee08e44958b6d09021c3406e87f3059a2394500847d1afa00bc7368229086503763fb80dd137e0dbc3fa490f8b52244246bc2d515dd147e2a7892689cb243c5b6880912721f5446b86750fee2eac28f87730a0217d44958d7716e60cfc2e58b6118c6139249cc8d70cea1fdc5d5851f0ee612043a98501101217d44028b6112721ad44918b3b0b9524e640082390d52187431b83b70b8a07e43fd49378b96195246bc809101a1fdc08c81310bea0d1c3458b610402235a495c8050bda153449587f311ca079c53c492b81ba201a493ce8d08f9248e35986b5067e1392487c5f1101124262df8bca89fb125423584fc920f00ec064877a91eb1a1409648ef882610441e848df81621bfa46bc8010d9e219a45cc32d19960cb467a8d6119ca120245ac54909190bb64a382ec90d3169454d4847872229b20c9c19309f91e263018ed28ec7112c65288470a0d0096012850a823f047c406475f8b4218747258ae48e0f195c383472f80de12840a3472589b238da389c0691a811c1e57d8dae8d5b12d427d41c193d621d20ddc1c10376027a314c4c7098a2f922bbc1c108b201822bac0030f9d12362a5822f0c59121e590862d0f320874241c0ff1459111e2508abe8883087c29d86ad060d103e26c8447060211fc71c833d067e118465e848308ea02bc2838575081e1d1c329415981aa20944088487102a19d46388447067e0cf433a84d90a1629646bf8ab90a0e05642e98441168a170215ec2bd122d121e06a8825078219d4223833d067e136423083011a46387c65e80af168d035622380d5067a1364241c0af08c211d455489a288cf250458140cd819a30521cfc90d04bf24bc3dd830f0f69058e108825e815f235c285402781aa111c19e833f09b2009c2dd85bf015e12fc04589a30ec61e243248c710c520fb448440af89b2058c057850a82c713646ec402781aa111c19e833f09b2009c0b182b788a237620b1c4d908fe38e47478b471346292464f81258c320e7a013c48309b211fc71c812501aa1a44223833f066e0adc45c8305043e1224246846908ce009c3a88d7f0769009e38987070dbe0534015802703de0cbc6ec80af02c50ade26c833d067e0cdc25f872f0aee11842448487060a0adc12283c70a0d15de19f833d097e1cbc3778337168e2f7418282b71d0d120e223833d067e0cdc2bb84bf0e5e2e94223833d067e13642bb847f1c7203541828489091a11a42418b468aef136445a8e428907111c19e833f066e1d7c12388b503a312fc603412581aa111c19e833f066e136423f81071c720c04244848d024a0c2c3248469075e2d1c25f821d18e21cbc30a84370b2e074402c86ed13be34fc015886883a31364083848d075e111c180830b043a0354244864918e2185421b833d067e049404587890e4a2d1c326822d039a3a3c2cb86290ba61574457854d0fd9035622384d901aa041c1808489091a0c2c324857718e1035622384d901aa089c2d4848303a20c063288301091107460e8830a890713643268575090d07462418e8881ab237c354847f0022111c19b833114ca208c16b87ed01aa07444ff87ba8aeb191c2ba8c7091bf111c26c8e5f0b420c1471b40d58d0a0b5c6b7831f0ae60352223c4d908fe38e4463897b0d72265c08686490cfa19ec1838487051215dc223850691af02bc28348b989b239c445ac4d91cd50aae1558c74915b147c3b948ab85b625e2074c1ef01d22392396c107020a115c217875311590fde63d8ef1060e040c10f86de850b0b7c127814f013d07565f988a50bf60fdc240878f0e5a229c0ea821f04c20a1418348a981e230f2453c6e10e6607ac1698aa0914b2fcc5ea86930c8e156c749839d0f1d2076161807904f50b162b788070cca132c40e82c49147286c3f844af88fa0e4404a8c890add047e4a38b1512da1e1a08ec5b11bae047c12081eb1c1e1b8445184af08ae22942318b6d023a11d45d7830c914b19cc3228ec10c81047e45185b1054e08fc5b7811f16da3ae429387c8823f047408f830b061a142c0bf8700914716c42578dd71866228c12281eb054e10bc67e84c0895f014c685423d843e16ec6eb84af114a0fd41f68b6f0bde08ec11e86411866048c06d8bcc914b087c68e86ed0342142c46284d70f1d228e619824704860a9c157821f085e33e437648978cce0b6c42c489388061a92447cda70401222e2628d9e851f0a3c11b48879aea1f4c001883f061e2622442c43f0c6e3342441c5b310ff0e5c63440d98626036209dc2d119ea1a5c5318699132619dc209813b05cd0a9664b8cef054a115a20bc3e3082e0f82415c8e302451a7e050876c8d1b14b420c80608c23131c34f428d861e0b5c1ba837700e220ac0c1868d063a24344aa828c838b0d2c3718071038a0df218bc30f06ea0ddc0de8070817702ec0e34297842a17320c3c0950b9a) (ReplayFast.packedGroup 6 0x1b34406840f0fee08021fbc54702061fdc0738e49111e151c08180e70a3e0f043fb85ed0df205ae0d480e708fa0e741d0812702d634745ac80a300ee193437d855d0de61b840f5805e8207176c40285dd0bda040c44187fa820700ac3fa85dd0bda176c40286c70782040c30d83f701fe041c400849b0b1e27cc32f8ddd1b450fde01587f50bb620142ee85ed0c361f542da8bd51bae1b1c1e081030fee0fdc1988c0d084a131468e8b250dbe1e8c0738beb0b9620321fbc5b507ee0c24186872305962b3411181e71b8220aa30dc02b0fea1b1c2ed88050bba17b41e08103061e0c5c198861b0d5a1be62d688088d5b0c241658b231599186e01587f5061e046407f81071002126c2c083b90b1e225c2368d7b05e9040e170802b0fea1fdc2cd85370b3a1f541878317066226ac2ad81e7005e0bd41658309060e040c6d545dd80561fd4363819f0d4e1a8426286811649176e01587f50d8e2634724459d8b521fdc6eb859f095a18540838af31c6a134419886b10d8a20322a3c02b0fea1edc4a284fb03ce07fc63288050a8e035c07c877b039616d43fb847d07422db423b864d08ca157437087e11011151e3db802b01d61fd229cc02b0fea251427d8c65100a07fc0f387fb0b7e3a34282caab13dd13ee01587f506220bf417a80f9122112f60d488f2860331e4180830a895b16d4113859f1686383c1d9875107ee1b7c63d828b03d60c2c25c872c86b706f44608374831312f40c784fa810739dc33f80991dde020c36286ad011e06244b7409981320d2477786ad0d890aa630e890e83a719140d6819d0dfd04c636f8936805700ac063c0dd101500ae1a981311012021440680c700561e2447f87610fe60b5c1718c6505f61dec06b854713f631f2070c5a1124900ae4ce80c70bda20240428003100a16b44d480e115a2372c2ce8a5b072e112c01582ad0552312c1e8863f0c561be402d40e18a0a10344ce80c70bda202440285ad13520d4c09887f701c20fd429c8c4b0742074c32089a50bb6186c2ee845711ae229c3fe8c5b0fa9074e40288090b5a031c2f680e118960e845b787fb133a26a41a981310fee0ab415487d51b5a1fcc16681ed03a61b7c16883550612042c084898509ee39a45d941d390120ab43ea82a901c21fec0638505084226742f688050b5a26a41a981310ea21304464880107662ecc3ce40e1818e1414206899d0bda202440285ad13520d4c09887f706b60ab415487d51b5a1fcc1668d9d008a038439484c081c30b34280850b08c62db425680e11be6194c0e9862486b71414206899d018e17b440488050b5a26a404287f70c821e843f982cd1b3a26944d784c109ee0d6c3aa878b130e18aa4d7c3331c7526960d1833506c10d6e14482cd0a022db43948df309ee0d6a3d0c809100a16b406385ed0c821414206899d135202141a9813100061fdc16b8dad0faa1e8411382890c561e143c5850109ee1c545e347a18482260c0f386f105f6140406b8b6c8a0b202440280c713e626742f68085101a0d4c09887f7164a17442f285e10bc626942c1850510021e8410e89af0ff619ac08885490faa0ab46738cab0fe526be2d689a915a2372c52d8397005624ac15682a90ab6189477145059b1e27dc23085ad13520e741d089a304ae0ccc15486410c8a0a24282830705a6258a4d1cca9134526962e8899d018e17b440485ad13521fdc2ce88d90a6e184c2ad839d134a2004654891c934b202446c899d018e17b44d487f708fe26942be83b30ea21d5463d84f7066a0c1a4d2c3530262089c3ea8dad135d1e8640285ad0f420ebc1dc87fb1d1a36924cec0c7101202144068353026226744d289af9a5e1fca4d2c6cb131a27cc3428dad1b4526764048085101a1b2c3428ddc931b1e244c4c4c51819031e3b080c6930f14dc516857d1abe0ecc30b810b0c49261658e810b07221e74400497b9afa1b7c6f98ec311c92366465822b0666233a394cc57066a0c22312c2cd145a2a140bd84c108ae1ca436f801d11b1031e4bd8809010a203434287f30d421b2c31280c712f306dc72b40c7900a20241a981311b5a1f541568e8b05ae0f0400187f7018e09045e7898303ce07ac37882fb0dbe035c59a40c7900a20241a981311b5a3a2c3ea82d70d221fdc15681af11520d8419a898105fe0c14376814b08ca037c063462590120d4c09887f31b5a1f54042880d0d0a1a8436582ad1db63a2c16b897b0782000c0d7850f06c2095c2288331066a12fc3778983150e25e431284c893073a145ce497b9012021440686850ff61a845a486ca86b71e2c114862a808b0d6c1ac80448ec30b846f28a348eb704140ba84dd03010c9e19387611dea2a3419a875a92f30874113892d0fa925d600183229287250c09f4971900a286c3ea496f8dc6281a41ace3709a232d237ec18f106916ce1a38376809f16cc2078b3d067a135435a84810512189c3a98e0f060e0edc16986e10dfa013c1e6496997e61a4c2fd84f8924f151c16e866892230b6471e4565820e344a2b1c76505f5059e2f685650ac6059c31f44e589a2345a06ec0dd09ca03cc3f948df8e1a39b2272c4e51c620372272c0dd11be13944028c65128a2442272c8df01ba035c27281e7124e0bf24adc6770cf212024a9c64d08ca24e2272c4e50faa16d46cb85f5101124e672887a6803f)) (q (ReplayFast.packedGroup 6 0x2e6420786c6852f0a5c00346738406001a338c017001a00541c5462580061f2a30dc0030f8d161610580068497107c125858507b9179e597863e8bbb136c73940a7889614042e08751076e0f3c053850e8bb72db44568ba28b931acc2838bb919ae11522e2cdc7015e1302110c53f044234f22dbcaa5000d14e6376830d0a720c2a2cec5b7072e375c4a984748b2b1a2c4db422b8762356c6818107045208ac40b45578bf217022a5c0030f71151e1a6831e8a7331ec2e5451f8b4a089c4d08e370e4a21a407f84d11652206a27ec6930cf2229227dc31103861b1c1bb42bf8a6e0e5c1ce870884b31b3418a8007057e28dc12c837c89a71b1c248c37d091b0afc00344878ea61f820dbc4d5195d068e0d181b70981117627b8880887311d423284630f1d0a1e1458286884b168417d81e7041e1f645ec89ca87ff10241ff8b6702061324499441791ca079c6a5884708f90f0e47c80068613182c003423d9a3e016a0d6c7d302d7103c3e34159903605645cb41038d02364a06ec40f1035031e382802b81da372a003c0c70fee037440580070fe614e43db830901ce040c28f8200800f031c3fd80dd101600ac3fa87f701e605ac3db8007047a1b3440688090b72112c479847d033a06b45b68a1f0726335c35a8643067a029437f423d818e1fec06e880b01e605ac3db80070a3e201434287f70d4230346ee83c30bda1e245f1880d095216e422588f308fa06740d683931a51001e06e880b00561fd436385db0386001c4b8416b818e1fec079816b097a20220b5c0c70ff6037440585db13d62012063c0c702d6200411e8a650fe50f262698962878700ac3fa84c9097612d41a3885f0d8508f60b5880100561fd411e83110f6e0c265bf8102847b08f46ed424f84720c3c51982f705b607fa11ec0d702d631f20cdc6ed061505ae0b5849f0f6e126c23f83c10fee039c0d4819b101a08041fb8121024e2d6423e850b0a1e03fc011845f0ca213440558795095a10b419e876c83370374405802b0fea1b3433f834711d1062e0d480ed059a080455b83f7143619840f6847d16da3474764850f0ce61b842ab84510492115a0b5c0c702d61edc0738cdb031639242f6868508fe062c0b587b70336093c29b859b0aba079c2ad83a1073a08f43ea80e706121fcc0f6847707821fdc38488088613039c01587f5061e040c3518ddd05ea06a4264865b024212d452b424f847a1f5423f818b02d61edc0cd854f00561fd42c083b90a921a1415b858f10b2246400482df049e01b44a642b78d0a199c235846d0b921d6211ec47f031605ac3db819b01ce0f0450d859d0fe6040c0d48b590242117c30d419b8fee201410085da82d7066c0c5802b0fea0af440486850d22062c23f83c102d600ac3fa87d5047a3034350878910f61ab4406866d0cdd08f63ea8685100a398c3f986a11bba27cc6d1419b8336062c15b823c857b21cc15e8006856f1a14198802b0fea1a846ee8b25099217940e1837706f20c54562831d079219c211ec18b1819066e0c58809181a1a0c198818b005621ec2d086a111d217b4406833f067a18740ee843283271a0c351418b80561fd40c5880d0d9a031a0c5c8090d5210943fb819b03161f5415b87f303261edc0ee83f70b8a201408e821d047a165407f8d10832700ac3fa84fb128a064a15bc18b0faa16ec0cd86a9084a140c0ee858107721714402888916de121c50d83b9031a16ec354802b0fea1fdc37e8685056e087421b862d0bce18d4332834306410ade673892b003e0abc31241dd8b7618742a341938faa00ac3fa831118ca201454e85810772076433186650a96163c48382f68317066c35484250a061a140c58581077212340c9877b03ba08441e141938772160423688ff0b1e064c24741dd884a077424683b90b0200ac3fa877b10b210e403386630cce0f8c750862d0cd611745af87031ab9077624683b90b0200ac3fa879d022201bc18a877b007e105c1f18d8d08b9062e0c581c98b4207720c5c5a10c3a1aa421285030d0a08e40cd847f078200ac3fa87f706620cfc19e8309100a07242bc83af0766062c3aa84d1056e13da0e4c5a10c3a193429a802b086617b451e856683172844248831f064224640c584cb03910c262d0861d061228220cdc42508fe0f0401587f70b2e066c11c85c70a92201430e853711960774504833f06130ecc21987530bde17dc3f08c370cfa2dca0eec61d15ca192c3728309135a1ae20cdc6a9084a140c348847f078205ac01587d50bba1ab4354854307721604212850300561fd40cd8369068a0d0c0ee885b01fe13f43cc41dd8fe6376c48688eb00761dec3a481dd19551ab6544832f0e761d4c1d988688bbb1f5435484250a060cc4342819b0bba0c8437e86ad09220ebc43446ad81fe26822eec65b0cce0b5c3f98dbb1a1221a20cdc4250a061a142c083b90bba199433382d705ba28442c787f30dfa03fc516831d043a066a2eec31f06421bf42ee83f98bd20fe230dc0ff0b1d17762c0848f1422198c32f84a5052a0c7a2a3c2271069072603881c8884b00ac3fa86c7018d08c611881c882d705ac51a87f282d705ac06343f783420cfc3ad416b884a151c08183f700561fd440486cd101a1fdc2d680e7035212f450688c51a8616bc50f816b08a217bc5c244258a8e040c1fb802b0fea) (ReplayFast.packedGroup 6 0x1c10a8759071215ba0acc139121e14f429a85a911a2089c482817b16e2020c11c88250d0a208c184898f0d42209c0ac81b7044a147c24f864300421f24206899e8273243c323859f027222c434b859f043220dc09c88b10b522344487864d044e020c15481ad04d212e2154c83705020904134c1e7065a207c1888b7c835b0864487853f0c9a193c2d488d1044e24140bd857f16e2020c27b84ef0eaa1d0c08c8341081e06b41d942198b3e04e445881e3921e191c481413982721aa42cf86910b522344113890f0a7a24140bd8083023222bc21881db994a09143208643015610444c186010e721bc209cc59f0272207c2d488d1044e24140bd8b71116606dc19e80a4827316a446883310b3e020c09c8dc3106e1a1418882d7128a24346ed831f03b600ec3c641398b52234419882270afe0ebc2cf80830472026441b82d7115e011c1568a391b620914321887103ce012c21f890d05f604e41f140998cfe1b3473b831106ee0dd448b81b911820262041c083121e19345ac41c58366113428740bb98ce2f3c64840838176020c3dc82cd11f61f4205dc78b01061ee405d8a030f9d02ee04187b9059a23dc113830b02f60cc43c5823906321eec05d87d3067a06dc3c587bd014902ee3c586cd06ee0dd420e80ba810708e4041831b0b3e1f2c096c449000d020e11385a901061f442cf890f0afe16a432782270a7e19343de812d035b16a411383b108ee007c0c0c92b192904b632687bd08ee11d400f892b0dd61d3c1d1841319a5025e33a89151969020e02d865b012e020c3e5812d0fa6263c33685ed0f8e26ac0f38175825e0bea041c61501061f4c096c61d0f9d020e3c586cd181e0d1c04140978b3e1f2c04b86e50fa5025e113805b0b5223442bf859f0f96243c323853d012e24140bd83310cb61a143c587bd036e0cf442f831f025a17b42f387ce825b1a1435284bb154604561338006812f1e2c3de840d0c12263c3e986b30f9e0cf461b86d31679016e342878b00b604540c0812d0c12107c4c787d30f9e06b40ba85350cca02544ff809682eb15bc455820504321efa096c05b15461a1402d81810a8a1e2c301898f035a22ac16b891b08be1d942b18c13134d045602d86850d4a05d43e586031721016e342878b00b639dc0ba87d30f961f3c0d6846b05ae246c4ff812d0a6a025e15487b480b712ec25b84090d0a0b5c543891b001e0c941a181e30fa609a402d8115012e1f2a02dc2d706d21f3c5aa805b0f9505d673b817483031f2c0c086cd02e9060616b86851c2216540bac7d3012f1f3c02dc09700b5057616b891b0ae60c9208ac78b0d0a1a842f68ddd0d460d4c3de81031d3a1f3c55184bb02ba1f4c08a85a11322089416b8e25073d04563c5815d035a1a143518ddd02062a8c25b84b50d421f3c2f68095025a318416c87bf0eda1f0425385b90896124c6cc811482bb1a143518ddd02062a8c25b84b50f161a843e785ed0cde1afc2bc80950c2a0b6c16c87bf0eda283c3e041098d9e071204bc3c11e061eec18b86a90f1604240d687b50a921a141dc85811e061eec354809702ba199433382d7081619ac31987b9043a17a4516831d01fe1bf424c4097877216043548331068605d433180970c6a10dc10e830d060e03fc50a899682eb0ee42c0840b0cd6087430a8d6282bb0ee42c08321063e246437e87950cc619ac2f48632821308e478187bb0d5216b43c587bd035a16041dc868502120574190831f12321bf414a87950cc60fe4252415d85ae398c3dc4109866210f40508109088a17dc1ce8eb9118a057420a410993c206346df84dd02ea05c435b86b9132e060432386490cf611040848e930f1d0c5e54e85ad0f1603541a987bd024b14dc30e8a09119606dc1d987550ea61cdc3f0863f0c821144159405b8b5a1e2c1a987bd0f82112c02d8a9d0c3a14dc66f81b70c86232c2f785f70a021cc415980a9815a143a02dc78b0f82112c2d680d50a9e1ef402d8239031a173c05484dd02e21432054c44b015204941f685ef15b104962258317089628ac15787490c8902a61f583f5036e1ebc30a8a2b0da60ebc10e843680b71e2c22585ad01aa1ef402d833f067a34d422580a90d62049202dc78b089616b406a87bd13c21884323867b01521aac02d83cb0ab60e5624383b680b70e541cd85010ea21bc41db8dd900b60f3a054c63f0c861f843a986f3076e0f2c1e7839b0152016a310c78b13c2112c2d680d50f7a1adc35a84dd0c420e5c1e583d1076e2c4c2438d1e8f6f28dc00347af889634d42e04317962613dc65b84f8838b071418b478b8f161b2c36387d30f473c0c3dd47a189d614b23c5c78b0d4e1e2c53886a28f17131c3c58b1b0f31181e30380068f3336a4003478b898a131c55147898bda1c8c2b7477b92ca001a3b6c2190a8627723b0c213000d1d6e1ce8a6118b1183e30780068e8f25b400346d7972a001a2d2c6bd000d082e2e3820b160515e62c1867f025908962d2861d0896114422281b70dae38dc35c86b3044a191c324867b0e8e15e428085dd191d1b5e2d2861d0896114422284d909ba1b5429e8b3d186e1b5a3acc2170ade00e46cd4749876e2c4c3a8805711de140239dc4dd067e315c0ba817103011c962628a8a8e47085400347038f5e001a37cc311128a25445e1896105f91b9660780068d5b))) (q (q (ReplayFast.packedGroup 6 0x81c0034225800620ea10ccbb1000d08264118d2f10750816131800680c703dc715403584e20c545428a2d066203fc55e81bf12ba018c01a814484070a241458a8483f705fc27341e38412001a0abc4d5171a2db40ab850a83bb187400041438a521df209cc67b185d02f671f80068173251440940998622047a04bca0116da11dc6c2870f0e1a13bc3b884e9015d022e1c183870af901162318d850e2213e2000c0010c9e243a000c097008a077428d84d1017a167c09c80b90106000424e8227061603fc0bd808b121e191c35988b303c620fc18889511d62050a045c097008a0774288800109d6134405e859f0272020c08c82270b52243c2bf86470d6622fc499809901150776041804503ba000205ec083008a000424e80bc812f0114000809709e2020c0eec49d1969040e18885b2812f020c0228001093a07740fd81390b3e0cdc41b8103012e20f2081cc0d020621120fdc1dd107e020c08c82270b5204e419a857f013222f20eec08301720c4402281c30002127411385a902720cc41bd82a3048a012c0a380ff120906066ee888a817302e40c0880f03ba020c02281c30172000424e8139066207ec41384f110ce14b403086870d12106459841fb81060114000849d121e32d4323891483bb02e4041804500021274367882303ba209a0c0c0b901060114000849d02720cdc41380bd89e232d205cc0b901060114000849d121e32d432384d109e21acc45e40b98106046411385a9017204e419a80990afd02e604180450002127423f8119044e16a4003859f03ba2dc44878cb50a7e13c40c0883f065a02e436388be817312740e180b9117e22c433684f114de14b4030866f08322fbc302868711f2219c35f86e3104202f413a40b98d0a3a7445988670cda206427886e306920d9435f8061017220843f5827683bf3a74003410b8c9e14fc64a40c3828e03240a44001808a00042cf82030b52089c0618245055a042c04d40c3840601140418119044e16a4061857f03be190c1e389830ed63bda061c04b0b3e0004101808d008a020c15680070136030c0fd883d106e20b4305868509421a843528521092e0f720fdc083008a070c000859f04060ab404d82a302720cc411385a906f20dcc36386cf062222fc41288691b76121471b409b913e20cc04d86850d8e1a82061c2270b5232fa000c203008a020c08c82270b5204e4487857f120a193c326817b040a000410c87e70e1e08941d88e6d018607ea112c139044e16a4482817b03be15fc0418119008a086415384bf0dde13dc3aa823f0546070c198805d0766007c24288e51c6e0de41b986cf0622209a10cc1df0c82190c2fc83c708a61dac4c141df855e077a0fdc3c508f1000604185a9044e04641018139120a05ec487853f0c9e167c1218245055e1f9c15384570e1e1c7c10c8e6d000223f40fd42198b52089c101824502170a9c09c890502f60abc22b8243121e14fc5b8810b0dc2007c017894a840b16a411380830232080c09c857f120a05ec04c890f0a7e191c5b88045106632fc08584850d6608142188244840b10c43208643179e17e40558dee81330ccc1568643048a02ac1e380991305080e102820303c620ea102c89d040a020c02281c30b52089c65f887510461284188890f0c9e0c2c07f812f0285081647e820283030b3417388e703de0602101c8bb0406208c102883b008a243c3278537115e23dc1988337177a35bc6068e490206253a102c82301061be42cf88ae8407011411c8d2f10761b1c3cb88af181a076e0818628827316a446840d5855a190c5e7824508a2017404cc6f308ad022e3428abb0d49011611385a9120a2dc4487857f11a205ec29f809906660114085848501160d64285408b979e09143708d1b08ad01162d488d10132243c29f864f044e24140bd857f0b3e2dc4041811901160ccc0bd82270b52011406a84ef09ee1c3c3aa850f1cda0ecc06183c711ce0d541224045808a0d5c5e782a505d224ac370408b8666089c0458359034609045e7871d03f5022e11380d509de022c27b870f0e421d542878e6d076600041e38c5081ab0aac055850e813304e4487864f0b522344113890502f6020c08c80070132079c10a8203042e09040d687e70e1e035473680c1018623943ee40d582f6103c2184099813204e4487853f0c9a14d42d488d1044e24140bd857f0b3e2dc4041811903b60814207810b086209045e780d5180508162d48239040a0a0415784f70eaa0ecc1e0844b0042214c31f40d5921e14f432385a911a2089c482817b0afe167c5b8808302320354085820505020abc11f84f704321d543c183b3089618fc4778600843330ac21881b70f9108166528643076611443aa86f5130503560f7890f0a7a14fc32785a911a2089c2cf8b710106046436f832d01a9076e11385a9035a20ec4df882305ca11da0d6c2410972056614081d0813328d404c40d583b60a0408640998272243c323864f0b522344113890502f6020c34b8099107a203c18480d500260b641028bff1baa0e4406b847c81ab1a143508119044e16a46de8e8101820b6c4fe82fb084a079c5cd84b901aa0cf446f8456813304e42d488d10662243c29a822701060564188894512a20264733881281330264184831112a225145b886f9035a090432181e7044a3ac417e41ad8546) (ReplayFast.packedGroup 6 0x1b442c180f50032030416d80f713fa30ec45781e718fe21d4088889d08c228044fb8c6d005a06bc461850f0e6615746c585d50bae194c453876708aa371417f84b8819700ec01387cf00221fb42f6800718ba182c5db8be70d0602ec41d8975117a160c065801901eb084c07c8a2880333bb400c8c3b05b239f42e140cb85b603dc6308ded05f502ee18889450bb22d32036c03b0d22009c3e7806d107602ec45e8975013a1a143528629000e08540c3840081771b2c19b406d8d8e070c08184fb06221b1c0e1837d05220a2437c801100da1a8c6ee8629098a3ba2036c0110d021a0c34d8be517ce106c163403b807601b419b403b80da00ec29b854f00221fb42d48027017e20ec4ba88bd1d2602ec48f8a0105ae17b406b8c85135502fe3e78311017e0b644b08e7a817f1f3c1888efc80db009c3e7806d10760c4416b8efc80db00ec2a7806d06a61b4400887ed0b5214dc7498047004e1f3c5a183af000e0b5c11980bb139e21d405f8e35090a247205fc0070d0a1a44198898112b20c7c56386a504ce098c00c8857198e2f940a7841900d60f7a05dc7cf05ae001c119868500221fb442e889d0cda02ec198831f158e15cc4558018817723dc71a82d518f61c2c585406d8d8e2ef44ba883a8077009c3e788af05ae0b8c00389fd01ae03dc23e80190722380a013c06d1176009c05f803b115e000c41d885d000e24fc36386ad040100ee00887ed0b52000c41d85371bae00ec0f381eb01760ba445e40bb80221fb41138e0f10ba1b845a180010b52189c51480d7058210d407a80ba817f01b434288ba804f01b445d868516b2217400887ed00da22ec001883b017e1a84363802715ba263c45e88af1bae0fdc68e80cb01fe1ab444e811908be1924326803b03d61b7c2e284d10f2a129c46940bf80221fb403688bb004e2b744578dd710ba17b45ea8b5908be1944324864d08c21194231855d0ab62274370839708e6393c2c0876710ea34344b380ff020a223424a8499117a126c2688b3b0b9100ee00887ed1bae000c41d885d0aba17b44c786a1007622f4363865108ca0fdc76680bf100500ee001883b00221fb442e898f0d4222f436383f71a3a11dc76686ed1846032a013c06d1176000c41d80950d0a009c01d8bc31156318444e8bbf0d5a1a8201dc003107601b445d8027007604645148b570d0a02542a782f10cd2033c0ae8018807701b445d80031076046401d854f012a009c08482fd05ea0b6c07d815d807a2f8c2b7410992a208545e182db02120bda013c68500221fb42c18581117a227401386ad03b61a8a01dc03b05fa0bdc16d82d90ec2006201dc747121a00443f680d715ba2fac2d788af1bae000c42e81e70076006406086ed035a1ba45ac41598d0a0c7a084c03b0022006410d80cf11e901b600180110fda217403685a9044e00040038109078201642d58c670042079c141859d115e05640e8810507b238d20acc059015a02c44f283d101ae0e4449489fc8213217400887ed044e16a47078001021223dc467830d05a615f40838105076602ec3a8828302ba1b7a084c85d00221fb400382270b5200041458159020e04140ae84ad0e5a22bc0298245015a0424093415d8006038c5e780ad03a105661138e0f06160b4c0ac8cfb18aa1b7a0acc28b0e7e1d44001864f0afa0ecc57986b102fe0d02084c0d71c7d032e6888538817f056432a406d81ce352c5b68d1d08fa17b41c8800700da0254627406d80221fb442e88af15ba0e840ea401190ba00441ab87cf00da22ec06580bf1076039c53b88231a960b5c18785af14022eac5b68a1f13fe042445788bd17e62e4a065c06d11760d5c3e780cb036a20ea065c06d11760d5c3e78acb0686208a036c0cb104602fc1ab87cf00da03946d3885d03160572065c06d002202fc41d868505ae0c3c4b2890d049e057472e840f0196033c44e8e250b021eaa036c0bf10761a1400886c7054a22742c082b700da0b5c35187ab0c5101b605f883b0d8e0a9444e82b706ae1f3c00880e7104601b4472812103ce03fc00389410d7a3af445786290d4e17b4727802b09d61e5443a406d832e0d5c3e78011017e20ec07386c710460b3423e800712821af402488af066210f41cb806d10e90a961ab88b6817f0d5c2ba406d86ae1f3c008854900da116405f842306d60a921abc78106ae23f445d43579a5e20ec00882bd0d5a03cc44e847d000e0e4435e879d038222ba008c0110f9e1e046978941000e0d5c45d80110f9e20ec1ac83150d0a03cc472847d08ee079c1c8802f06ca21d44f888af17c6366c139826305890d960f38d2f1282001c00887cf10760c541e0806f04160944457821d03da324a1accd2f107600443e785970b4e21d407988e503ce119a1abc0110f9e23f43c04011802208941a1c30f062f081c4864011802222ec565882284eb25dc00340118022000c0aec31711790046001801110ba20ec187834310450046342800310760d5c4118ddb05ae27fc4b2890d062e397406580cf02ba0c9471280110bca11fc72482750d8d0d5e001883b10ba0c5c45e834385ca1b1c19bc289181a1314727431790760ba621d898e85cb103c0c542ab893a14b2154c56b000d0a96509889c85131a8435386810c5109d611c885d01ce06a4100847d07423b22138c29f096109a63a68772840f)) (q (ReplayFast.packedGroup 6 0xa2162c0030f690ade20787e484db212426384c517da3274350417183f605c466741b3819e0d6439286a2830321dc6a8889e82372a3466587a9066a09b2068c5af04060614063cd1f0859020e08d87d3056e000c04189330d0a1e640c086a28107046c3e988bd018e16b445985a10b761fc42cb8083104e03b420b85a5117d031e041882702361f4c45e80d1058a219465882010a4e0b341758661018e1c140f68203036610bc2168122836706cc68f8a24865306cc68f812685e707a410f88e5184628b2162c11b0fa6020c413886504d303b45008a1b0401046e0418827059a219408c811b0fe209a445f82c511660c246be80f314ca20bc1758391005e079c0f4856f0dbe025438582271cd90b16041882701e6046c45142bf898a1e8208dc11b056f22fc134c08311fa209a08fc3a90f39046e11c82ef023e22cc041882710ca0c9c08d883f12660af208fc309023e3b6a09dc49f0b020f4208fc11b0106209c26284c71b3e34bc1ff411b8106209c08d8391105d046e08d88bf023e22cc3428083104e03cc69788e5107e079c18a848d061203d408182050589047e0418827059a08e41778d9d0b5a153c43280f314ca11f46ab88e508ee22841c881ed057e1e7208dc083104e0cb4432813b0d22140c08d82bd107d046e0418827065a33d408d8a8d192e339466589d481a3020c0798826813303cc5b6408381a222fc041883f10ca0dbc45e4083910e1fc406888bf023e02643e988bd04d2039c2d78a1f1a962fac2578b6d185617c4041861f0a5d09a6391811e81a3034415b811f0da2077a068c887056e20fc3f888bd0b760ab4134811f0d0a0a9414180d0856f0264134c11f0a9e221c3f887d3117a0adc17986c70352039c28588c516da04845008c1f04d20e2a179c39f0fa50ade0ef811e83cb39e4635411f823e21e444387f1116616d475741378a0a11d40f98952823f22cc08f883f026e1a444bf82d701321f4c45e88870fe216d443280e71bae16bc5f581e502b235bc08a814b13ea1bb408e83590d8e26246cf41e586621ba423b4137917e221c3f885b510ca22f409ac1d507e9047e45e88870fe20d4c432836f117e1a1416b811f0da206bc58f8c0d1bba0cc4425411f9166000c3e988870fe222f4432836f055a22fc08f82d704661a141a985b509420d641d680d10d4a17b430386451b3e10fc15b8135026e3ac4179832907ca0f7413b8351008e0ef40f242b785ae085c5148857036a0c92068c35905ae08cc44387f1098a0ba46cf8eb10f0e0adc0678a2901a2148c0f38a9286b3131c1ac43fb835a164a1fcc5f51b990fd62fa84fc87db0d4c18a892f0fad080e101864104fe0a04542424984921bfc322416787222d2c0b343eb866235da1f1c4f70ef10f66336866884df0b7c18f8321040a054c0a7809f04de0ae403d80f48417123410543d18a9201bc45a811111a90a8610282a087930f243c743cf87221e720cfc60f033d0b9e36486c30fd612c444986ca859f07a416782e6878f000431c89aa878b0a7c0dd43bb861e1dea1cfc003107d0e3e5308692871705f4274417982f205a21bfc0030fa10bbe00887ec801b005c00641d588ca037c23b410d821a1dda097c21701d61fe416b8232822f25e45b782571951043609787230f1a045c40981ff0b6a04341bf8ddb062202ec3fc412f821a28a2094c723061215ba08bc10d080a101c1fd81171452376c0f383fb080e10141c6838f06220bbc3fc83bb0d0a1e1c33485831bfa3bb208bcb7903fe2402086c3fb080e0e241bf840507160e341e080d7099204bc3c8849f073e1e341e381d5102604345bc81ff0626138c3ce82f51422134448e83fb080a13241bf87f9024a39dc758410d893e035c1e0811908fa0e841ce8b6d08ee194432684651db617b47278bd5022e1c243c786df0b1e2fdc08681290c82221432241d586fe2be41e281e703fe352c2828c3d143e2db42a888d703a90f1e2da859b0f3a2de21e2c32b137e1fe21cfc389071e1c8c2b783091a9e204a1cdc217128e17fc3c6438787420afa00acb6f0ac2157c2fb853b0871003600a800d10f90dee3e8889f1b4221da1b5c625106d033e340879880c7198c0678afb0719001e0318006806b00d4003420b8416001a1b4cee1000d0d966cd800686b33914003435790a2001a19bc81d000d02de05b8006861b100400342f79276001a119c233000d0bc62ec800685d3257c00342b98572001a171c587000d0b1e3cf800683fb07f400340498092001a161c735000d0b0665d80068083010400342bb938a001a158c2b1000d0ad615a8006856f33ac00342a59daa001a144cedf000d0a0e679800684f7380c00342799c5e001a13bcac7000d09ce5aa800684df1ffc0034267957a001a132c7e3000d098e5608006848b293c003421b93ae001a10bc973000d085649e800680f301e400342138576001a0edc605000d06d61378006835b0994003418b84f2001a0aec277000d01f603e800680f701ec00341098c1a001a081c273000d03d613d80068077085c00340278586001a00cc027003200ea065c8f71c6a03fc5948302807722ec05f883b0196001c01d8e3e819700443f6885d115e2b7405dc32b11522be406f8cf503a900ee06b8a1f12050066036803b004e1f3c06580070d2200443f6885d18ba02ec41d86850d42) (ReplayFast.packedGroup 6 0x20a0d1c6cd0105064e2c1808283231a2404141778cda020a0bac67f010505be5cf85da82d31934384415d8b76260a0a9cc210871054616685de829f0cf472a414d8b722862022c3850089051e20c824a822b196c44b4111862621aa06ac68f148d02de16e82e8814302543b64091894215da047c7a5016d006e262801a80fb1604088407b8422391a03cc0111c0101b6083830080cb01b441140418d461a846ee860707a100e65988175073d00de2768082804b1b2c041401b8d8e064a004cd2f0011004e29f8b00801300dc40f891d035e07540d1882510220d4c01280a1041216b446280650bda183c3038b31095200243eb8de9163e22a45ea864102fe2f32004c1a3104a0194303860f166212a42f680030f7200e4012808f06a61a1448e84d1006e0c8c04182091692205403581af118a207c2d6850f087e0754408823904ae004c470801b10ae1f744c080090c760d8200dc2390b5a072c0fe85370b32184c0fb40138472000c00d80790e6615742ad81f707220b4c0e680410e520c2c06b80968013181c3078b310bda207c408800900260b7c23781531ada168c34e807b0cae160c1248d5f0b320e846d5407b8cd21afc3d8809080cb000c3dc8039004a023c1a981a3104a1a1448e80370646020c1048b49102a01ac0d788c5103e16b428781d510221a8476d840300ca2cc403d807d054637a431e80f5008e09140f387dd022e26ac40d8583022101f65a48815035e231440f85ad0142247426881d500061ee4408836106c60cc40bf827700fa1f7412b84bf0dde02343eb826f03ce045c732866d016b127c537408d8b5a22a4376898280fb023c05081af1022002400d804713821f5c42f86c90c2a095c37680d480cb028440f8811095212ec0328361066205fc190831d11c2097400d804704ae1f5c453845680cb000c1918083103e10fc1518de90c7a011c4708cc70b262a1c0d686bb11da14d40b7855d0a92079c43182c907bd011e04782b900f2078c07a4025834620943428003006e0c8c041877504ee00e404f881f035e143c21f891d09a21ee44088353041216b45a488c5102a00940ac8321022a053c0a887dd1662019403e860f074e10ac05a866d0b06206c046811714020f7c0f380d71d4e011a05ac6c905ce092c24f84710cd202462c4817707bd00960d78353041223144bc8037103e16b40d188250d0a000c19180830eea09dc01c809f02da247426881d510221994165865b05be0b9c36487dd0c2a006c12b84ef097e115c260870f0e2e1bdc3708077004a0c1c73688c3195205342f7816906aa1902012cb49102a06bc46289790b5a2474408821d043e07343eb8533022e1524012862d1cc900e60d18825000600dc1918083103e247426881d50d0a20441a9827d069a051c13b82cb0cb60b7c39486c90fba082430a858d003625e46af81b108ad00de48e84d10346209434283530072081418486d703be024401b829305221b44364865b02b100de0ae8263020600dc03f40398346209448e84d1035e1a141a983090dae077c05a803b05f2132425d84b7007203d4151836106620c8433283a9102a2d2410440398076134401c80791b6a15bc2b8809f0cca025419083310eea064447880830f9a136473240b5923a13440d781a3104a1a1418486d703be09ac17c84c911c22a1c2c98331035a0d843ee82a304b203d42d2807f046e02d410a8d0685f31a1436b8309035e0d4c20f84270ade2ba407a809505460d84368833105cd09ae0d188250d0a1b5c201835303ce19cc2c287dd0fae09645988209169220546fe85ea84b30b7c0d78a87066237a41b042518c2e187c597424993ee11d440d845f07b1068e19586970cee308467a869914c6104c27c81a3192e0ccc37387151c4e13da0d1c69719ea1a64531864b0cee0e04209835f06ba1404183827f034508fe135841682971a2c0414147840a151a0a1c313040e0be2060c1e7047e0302039c4f1010500c65318ce5199600c40168bb4806b207c03988e711ca00d40418259065a22c201ac54903ce01bc18a840f1132127c2468251043a132c01a4073903e01bc18a8353126212840a380ff1d96099a034c7cb08960f044be885500d21fa4283850f02e601cc19883470106103c09c818d03ba1ebc58983931d3501ce3e5844b0a1e065c28381730fd20f040a184571902207c18882f106e60a8c13280270c8a190c03985d30db2035c696814b027d050e225818d054e2fa404185830d161d8a034c44b078225f42468873062a08e442a83530a0e143c0b9819706e60cc41a3843d0106140c034815702721a446d6881f0492250c0a180d71755105e0d68324882b0c443a34411881e227a104c01904111036102886f00910ea61d485b686ff0dfc41e42ab89d60aaa200cb610f150ffe26f84b287a313141e843e596c20e7a1e8c39f14ca2cc21dec4c5098e2c9a1d6c61b10650e7e26284c712ad0d46356889c8297044c251404f901e00a647e883c801f1fbc3da800f0106052c3f4802905ae1fa433a87db035233745068d4315722fcc2fa85fb009e1eb405580c191c6049a014c1ff0182020c33a87db035233746a184dd12d21c640a68028809f113402742c580061f620a5c7b50a9e1f6c66e84d90401003e3f782c50fb21ed4007814b005306a43ed80e716c20594100847d0266)))) (q (q (q (ReplayFast.packedGroup 6 0x227c156884f066211842d88d8f10ee0b5c0a58259063e355413b84a103762c1c0da81410c2a20843208695087e14ac54384cd028e11d40258559048d06d658381410106064c1198dfd1026079c07b82fa828306ec2508291006e01ac0a0815480730d3c0b68361041200d401c849d02960964124403983ca0ab417083a702ea0d6435086a30c0e13141cf884f05ae0cc401c81b5063d0e9e250889f109e0b5c0a5825906620bfc0dd8d5509a20a4401b899b02aa01ac07f814181ee05020f2c03503ca21dc1cdc1750d421a8c262883083cb363c0f2889e86c300d41b0816c86d70cac69d434f806a05b41cd802506d600941f9834e873700d40b6839b02ee01cc24e83a71d2a20940ba806505960b2414f8249837609221d3c36100690e6e0b6803506c23a54412837582ea01021b5ce9510490d86195834f9a7608220b6c34b006a05b43dd80e7026620ea16ec12108ee03fc4ca416d806a0cd4414883b0bea0d3c41680df05ba10fc22c85f50b6a20a412c8ce90d262fcc322809f073a19e40b687c881bf16d450080df07e90b76419882d094216d441482d7042e33a43498391073a256c3a983b316860ee416e847a869b16d41fa43359cc6203a192c02502ea01cc165852d078a0b2215ec78b0fa109260398061059610fc30a8694841b19342328e93127106ce14f824b013d066e2838771033a13a2075c48d06ad00d6075881f006a23f4458410586fa0ddc124826480d30a441324035806a20dc0758009006a20dc4ba8175004a06ca01ac1050d8e00d4075881f034621541724035820a1b1c0cd87e9115e12343e580eb103e03cc47281e7012601a443880351605066e08280eb115e068c363881f10aa06340ab82aa8217178c2f0866a820b04143e5820d0335041615e80eb103e1fa456e8e4902160c940768be30bda0b3407488e503d23434082819b1676080c2fe43259c92181c3078a8b17c603ac40f85ed0f9605941018e490c0e183c54584a901d6207c42a82ab814a067e0fd8d9082cb13140e182aa821703ac40f8a65113103ae07588b1021620dc0b286c70337006c067819f151505960b2820d0f9505960858837062225141788c4281d705943e580eb01f203dc3c6810b082a20da075c1650f96042c075883682cb059408588370362066a0e8c14f03a1066e42a840303350bfe0a58293063e0b2441081928337042c41b88af10aa066c43780a304b30b5c10b419b821620dc0cd88af06f2099442a80a316c20a4444c814b074d066e0cd820d90aa100a0cdc10b041a20da029c0530e02066a11dc21f0f1d08361378165915e2154051c67501ce2ae42f885f90b5e2db423b8b8509f2069438c8127041a028c0b2421386ea0ddc109886e8217042c45742178296096411d410b821621541b7410b86a622c44ba8175115e042c1b580f901ee1e343a383130fd20ab405b81ad04ee0d341988025035e0d82085c35306d622c44ba88af07360c4c3f482ad1d16085c0ba810b05ae28a411981e70f1a090411182ff0c1e181c0da8a8b10ae0c9217fc8b112ea22bc0ba86a1004a06bc5a48361012621c419a830500fa2d1c52e8898821722bc7208dfc803f16a4113892b003e0bfc1d9810b0af90bfe3a8875518f61c4473642dd893a0a44578428f85b62cca129c0730591093616f82dd0fb908b643b822d169220f2116c877097a1f4411688768477081418f422d862a123417b82f903622bb41b9400b80163384147876881b31fbc43b88b101b208b44968252845b02543f788770b8e18b444f87d108c2041c11d8af314ba0ebc1da840b0eaa064c39387b3067a1abc11682ff147d036645887ef10ee0874126889f082e08bc06c8418882f1f44083823b84760dfa126c8b110c2047c3e8824d0806126a126c11f012a08bc211821d0b1e0dfc07f823b945a0934412420f8b5a16842dd85b9116202543f78877082e106c3e8820f043a08bc20e88250476227c24d84230906163a211c46d02c60e3220ec5a10b761fbc20d820f045e16e443b85ad116202841bf8813061e0b6c139441b8b7221dc2dd87ef0b5a22c42d0841b125a08bc06c441b8b7221dc2d688b10b761fbc129c825059a082c46d883c823f047c09d420f8b4216b445880950b2e16e443b862d113e16ec3f787d1041e29fc412420f841e0dfc187848d04a5105e2dc88770b761fbc2d688b10b4202542cb84170c5a227c20d87d1081e041c0c98a5f0ead106e04a862d113e24b420cca651049105e2dc88770b761fbc2d688b10b4208bc20b80d90012082c41e40d981b2028440944178fa216b4430840396fe0802118c231122d100676387d087b323f41e8c81b16c21ee2165c07302ee0b2a1d3c17705910d8e0c982b886bf000412f435d80021fba10ac249042a027a006c00d164d0d560d882b8869f20e441b434d8b2630321a5c83d126609b21a4c1190a3a144420080e7106611dc2c083b91d210d1e30a8292844308840b4433382960b22138c2cb04e20b22191c3af077237d441940d181ca0342180c6a90da10be6354850285d31aa427f42e78d5218d2041c6c901050b2e35f808285931b0c04142b98d82020a149c6c501050a46279808284df1b3c041426b8b16020a131c62f010509661a6808284970d3c04142498696020a10ac3490105084627a8082839b163404141b1868e) (ReplayFast.packedGroup 6 0x25ec09385af013200a2011c8251cc620943f7848d004606c41338917039a0a82011c0f310c2166c02e4005800a009c01a80230b6a30840ea88a91cc61ee441180e717d616bc376811c8047009c00a8175034600d401181930362012416481971631008e0ba81a30a6e166c61081d502921ee407381a916c2049c6c48b590b5e11f45b6881b00461944014817702661b7c15c822915ad05262cd8c2101e60176472847d08ee07b41c382ee800b00540ba81a306a6009c01a8119029216d40a688111152075441180051046204408c891300b9053601a8e63029300540a38027006a1f5c3ed80f300f20bbc23e839d1bd6156404c8d7d0126080c0cf87fc828f0c540d184910f6e06fc10a413386621a7c10a40f98e661572038c06f0a9201c40a440ab82960d52038cd2d00e208c202fc94506220bf417a80f905b21012014c6f10ede017c27480ab0a11005600a80110052009c0d7801504ae045e0048207123a024c51480d714022db423b86510e521172044c19308d608441dc84988053005400880350b5a009c4148029035236240738da716b216bc4628cdd16da20b4090883308be0224268832301fe05dc24c4029804e00d400a87bb121600a440740b598ae136c4cd40298b5a20a401480f308ee11f409988e4805308e441487bb059a3674014882d14ca03cc23e83cf106500a62d683971cfe2c7461c814d03da007452287e10dde08f200ac015058a005417780350b5a00543ec80270f6a1f6c0148175001206bc5a488c5123a07543ef84d1028e1a940ae80f71452079c08b87e502ee02d20aec2d704661dfc1fd81b2828f0b5c11982e10fb617b40258c6909520e84399855d03ce07dc51481cb1945012e307804a802b00541128015000620a400a8027006a16d40d488c501ce27e45b08b5916da0484416883319ba117c07f8c5709a202360448794802b005401380350b6a082415681af123a07545a48b1f12f222a4610817f0dda09040ae81eb1be101de5ea86410dbe0a2c26040158052009c01a814710760b842da88290d2207544548015000b07ac00286df0dc21cf437880770ab230e43f040778df616d404988a903aa220c634839d00ee05b422b82a7011905b60ce8d91065e05e200ac83b0b6a024c45481d50f7620a40ba805d0bda1a942da8829002a374c4168b6f078e05b4419849f00fa21ec0d9c2d7046602dc086416d873a11841e489a305a6087c5d7830680bb16d445481d5002a0e745b78dd301262f5436f878f0de2017412186ed09ae36420a3c335006905160d4850f17e6039c4fc806b0eb62db45f587ac826707b41c34029826600a204bcc57012d04ce29880268083002402740298052006401a80270052010409987db06de1fba099c041020b398419882d716560bfa020c8290fb220f40ea834d003100a601380290012203a014c027001200a201cc1cd06c5009e0208027007205140ba826f06ee041414985130d4503ae46585c08083009c01c826f02ea051401b80410f161a8c06783e48083051401c83110386009c0ba803904de0de41328291059205dc0204079806a16b403c40cb84de03aa01bc17704a5009e0a28027007209bc075826f051a0c540a5826f081a012418f81bd0cb600dc065410586b60dda065c26f029610344d94027804e032c01c826f020a06c4149861506ba05b2082c11909a20a440398265113e041c46383310265032e013810505de00e401a81450bea16b408c80cb026504160138105007209bc0a2814705261854000816d83260cca0a3cacb003201cc5b0881a826709bc1bc886f04b20c641ab40cb84de032a082c03500d6009e01c8035004e1fbc15e80df1cc62092013c03900d2009a06fc26f03860c440824027804e011e47e87d6804f00e401a8145004e133c41140278b6a09bc2fa82131da20c640e18379008e009c09980df103505160d88038828306c41bc826505220cca065c2a304ca19041488346813f052c660406984de06c416b825910de0de403482fe812309bc0d88048808f09bc0a581b106f22f7c1328e530522064c16440398072050404f803500061e2c0658d2f004a12740398175059605dc164829f0376018421f8615002216b431f85ed0122009424e807302ea0b2c0bb82c9053e06ec0308325098e1314537845b1b5a02dc02387dc819700d401c809f0282000c3c58d2f028a00940ba82391b1e051c250806f02da0c4c2ff894712aa0bb406588d5080e196c138854882db05040128374828f00941cd414590360c4c2ff89471ae5050601a80390282027a048c091026505060a080030f7a0af41b78010828305040088861064e36b44124141865634ec008413380e605dc0a582cb03660b22065c46100de12842688cbd09120ebc07f872f028a14644b5409f813e0d2a01bc037059102ee1fe8102813f20ec47e880f007200d448587bb00d7039c09940398072027c3f78175004a1a841ac806b0d45027e01c87d90fb60dbc177406b898a012e3038b78807305b401a800300720af42da80030f7a02ea01cc34f02da00e40128035009605dc039849d14de00641b585b102820b5c0a5821700d609dc119881280d706ec24e807302ee0cc412580cb013e01ac1dc8459091e0f74295846b083e13320a0c03506d621dc44185f70bde0e5c6e981f303d6054a025c01906d6)) (q (ReplayFast.packedGroup 6 0x208a00ec01d0032012400e8019004e0af40738035005616d4068402b81f6009c15e80e70056007401a89eb00ca01f4363801b0096033c2638a01073e2de4338849b061e04543bd407d85de00743f7820700560c3c01a8027057a039c4f580650b5a11f41d0807d0119019643b87df0d8e006c418806480971b1c00d83e706ce0eec025408d8fde12341e0800512ea16bc06380e306e615246ae843c80fb0074103802b091a0c3c12785ed04f20232032c207091a0c3c146808f06f9007603e8027006a0af4073801d01f2286c03240f9806a009c15e801d0b6a039c068c47d073a2db450f8d1d173e375c05fc00517d600d42da810b0b5e2e142f78bd4803b0bbc01a8027057a039c23e83a10b5a3a7c5b68b9f0056040406886c714020f042d7801d1036126c05f84c5098e2f6c5f086a0817f1b1c1f380bf17b6031c15f401d806a34742d6801d156d034601382bd006a039c5cf85ad02020f0441280f901a1031e0cb886f024e09f40634101804e0af407380350382009c15e80e7006a16b468e8b9f08fa2db474f83a1072e205400e88e4817f17b41f38824804f009c00c80490056009c02e83110d8e0bda013c02700fb012447e882280cb01944124027806a01f42da802b000a22a40808825102201940ee818d025e04c42308c7303aa009c39580bf0a7607ac169821f16de09840eb40bf800a077401a85b5017e042a013c461000a00d43a986e1076a14ec169821f004e32f2098c6c7103605945ed8e48825f00d42da88a9072e220c0ea8c390bee0cec0f5810a820300d4731807d80fa03ee02482ee80fb00ac002897500fa00ac07981c311ca29940f380b10fde1f94363816500963922058c315091a099c198843d0e262a1203ec1c30fae209449a84d2805700ac0028975105200d403e80fb101e03cc41d85ad059a23946468e9f016235f400e40b1800a00d433e84630aaa194a00ec03503da001400e86df0f1e1f8430c813916d218fc05885ca81f7242c3ec407d800a25d401a8335005600144ba8019000a00d42da8049107a04040ee882901f6220c41688a918d207541ce810b00fa2db2085c005006a1e3c36f813916d20abc2e540fb800a00d42da8049107a04040ee85f70bde22a40ea80fa820300d40e5853b03d60b4c10f8dbd03ae0c1c097825d06620b6c0ac40fb9052001401a81530f1e0e5c5b6882d00fb035c097807d106602fe26f8962809300142a08034805700144ba8829006a1e8c0738049101e20ec2d680bf01f200ac068cac903ea07b406840f98e0a194454040bf83e22ada024c0050f46039c4ba8035009220ec41e85ad04da02fc3ec85af01f2147429285150d0a3b6c10c85ed193a35344418d4701c603ec41683910a920c8c03383de81f3039c002803512ea16bc13685ad105203e41de851114022db450f847d1d3e17444198b85072e14040d2875105ba0ecc504858081f3039c002803512ea16bc07c882d167e220a07cc00512ea1f6401a826d0b5a1a1476d82190bda32746a3839101c615240fe832307c20f6c03385171a9a1fe2071c005006a14dc30e88cb086502fe00287a3006a25d4024883b107a09b42d680e71bae02fc23b847d1d3e330c41483c104420d2205fc0050f4600d44ba80491076039c5f585ad1bae20f44148edb0bda32745ea8d4709520e7405f8cd70c7e06345f88184817f039c0cc8bd3020204e43c74049800a1e8c0248034811b0a3c17a4071926a1e7424f813b007a01c203cc66b021618b414e82e680d702340d08434804f194c3578306802b0b3417980e90261001601a8005004e0054024c06b0031003e187800e802b00540138035000a01e405f87bd00921f3a05fc5b506220fe405f40e1836209da03cc005004e00d400a835304be01e41fc82ee81770c5c3da40b9872e04da013c0050172009c01a806b104502e60138acb0009009e0138035000a133c4088049104501de11388f7061605ec21880e0809316d409a4027800a00d402480270f7101260028691002a00d401387d7091a06c413389170372085c102824d05be0c740f180bb02a9009e1968d3b05dd001e0d88266800b009c01a80050092001c03b81a901c621840738d1d0b5e2cec376811d1175023659d8eb916da14bc2178d0d16dd01de00a80050092017e3e8805d85e20c443a380b8800f00140248015004e00d43f7824f01ae001c3e888bb00f2362443b81a910c204845b08cdd01fe05f444f84d116b23ae45b6845f0119008e0d8828c800f00140248015049e035c103848d006a218417880071026072c4f588bb00f221dc011847d07420e740b48476809300540138035034605d435086a31bba017403c8049035217b4264801901ce2d842548cdd0242038c1c5817d0ee61f9c1948d1d16b2308403b86e8809301e402e8015004e00d40d181750d461a842f68ddd099200642548049062231a402d87bd115207545ea839d03261e3c30b800080bb0054013803500f201740d481a305de05d435085ed19ba024c47981a901ce2d846348b6d0242049c1d08c77071501761a9825f0e8e017402d87b50cb61dea02ec14705e225143bf40498bda13242548c6903aa0e841ce80f903ce017c014c2f50cb6016a011c5491605001600a8035000a209401187d11cc6009c01a8861059a367453f81a901e611f43ae839703da) (ReplayFast.packedGroup 6 0x1a1435286a1012a06d40948165083e210c0b6836d1bb5002e01f81b9007e002c0d9840f0066037415b8e39113a16ec0c6873b007603d4436403b931604ea019c1b301b200ec4c586850d421a9404a808f1332107c1d5884302da00cc1b6837101aa099201dc015102a1f5c411818d0b02103c04a873b07de0e44047810b00761f7423682df02d1002e01f81b3081e002c06e82b702d6227407485bb031a0bcc07683f7167617f2005c03f0366076425381cf059a07642c0800b03ce066401d875d0f821efc3e78d3f08da13440b480d30925002e6be88cd002a02540478391133211f4005816d031603b4151829507a61f0207ac44b012a024c22b8b131ac20f2c69b839103c2239201fc03f01ea044e779883c81eb010433a86930bda05540208a59012a06d477980190202252441640d5822604fa02fc747128a1dfc0ff8e58807f00fc02f80d50821017e01f80f500be051e430847f02710426103814681b303640ec40f5807e035604a8075836a014e080804981ae019201fc03f01aa01d4029809d01ea218441287ef1c2602640f482ab12f6020402440f595ee19d404e88110fae1a4c44d882302ae17c40c680930aad03562f68ab903c902760e5848d01ea06ba029c1a103b100fe02985ed007e0be404e8ab90821027603c84a905ee0c5470e8861104a027443b87ef02e20634052405380a601d606e8af70821014e25480d500a62bdc43087ef117606341554053881203540c1847f0952209440887d7102a19d455c85bf1136208c6158052807f01d4084868f007d04260b581ed01b901e604a813700f100fe2358581007e0be404a866902ea23840a88135094e071c1d781f115ee03cc3e887ef13d204220a8c09502fa00440a88391105e059a0f8c7b9102a1f5c4e98822807f1a3c01f41ed95ee0f5444840f5933203d20c1c095026e19ac099829d0305073e3dc881513f21f5a0c1c095026e0b9c33540d5881202540a481cb091a06bc07a8103133219ac14c82e6807f02540d0818302d60adc06e80d5039e04ec01f81990cb2215c42f84c3068a0ba206acaf7195a21da01fc095026e04ec05e819901aa00fa0c1c1a1063202542c0846b0cd20be40c141c7892a034c42c418388d60b0c470803b066e071c0c1825a83b3160404a81370772076409d41eb860205620f2c0bf01a22fba0f1c1c3028309bc0a041df87020e0c0ef884083c3079c04741db889616e40ed41a3834605620edc149012a076a0b3c815081e16e4225881b0b02059a0efc5bf1861005646e801505dd076e0a38167018d005646e83f080170bbc43a87cf00b2360c00a40058016001208fc1e10009036608f8004806b00d406c41d7806a100a0e7c3a9000900c601a803082cf059c002412982520012031c063000900ee01d8004839b0ac400241cb8b0a00120e0c20b0009026e01a809a837f0f0c00241bd8e0600120dcc309000906d639180048367169400241af855200120d0c2e30009067e1418004833319cc00241958f1200120c3c2a500090616139800482fb0b1c00240a1814200120bcc369000905d6493800482db0d94002416991ea00120b2c1870009058e01a86da82bb1c1c002415983be00120aac29700090446088800482a70c34002415182c600120a6c03502a105262a68004828f201c0024095812a00120a2c195000904ee2e68004827300d410041378a86001209ac631000904ce2c8800482632b3c002412f8582001203dc07b000904b615a8004824b267c00241238512001208ec9a70009042e13d800482132254002409d813a0012080cd4f000903ee57e800481f3306c00240e3806a16f206dc035039d03460ed8004818f15b400240c5806a0e8a05fc109000902f62b38004817315a4002408f8ade0012046c571000901f62a2800480e30e94002406d8b8e0012029c18d0be2029a026c10713be048c1da804d00a611a4245406b89a201b2032c0bd00090146007804b825a001201ac54f000900ae633890905ae0302014c0510799001600282ef011a009a00ec70d00961b82002c00500520e145ac40058052001400e81a901ce024c50f88c51136007400280350b5a055c66b86b5005625d45c2833d0dfe2da2015c02b00ca361c7568b9e80cb001401a801d0b5a00a46eb815703aa06a407388c5143e02fa015c08d000a00d400e85ad0052375c408815707ee063408e821f0056036c16a806a8057087c00e80350dda1b843f08ae68053023c015800512ea019403887d10f461ed43dc820704be00a2038c065011e00144ba80711ace1f62038c08f00ca0fb4002801d1842103c03e8ec500e101f600e8005006a30840ab808f03aa112c4f5807d1cfe03c429b861d187e2c02032c01d000a00d42d68c2102ae22a404981d5081e019439d818d077d023e01a85ad003a00140798a1f11363ae404c80931842075466b87fd067a1ad2046ce63006901f601a85ad072e21fc1ca83ca80e3001400e840f006a16b44ba81250fae206c038881480cb16b402581eb0a661c2a025c21f05a639b2024c5cb04462a12015c0fb003a00d46108145003a001407d803503aa16d445486751136308455c85fb0be61a5c6b280b900560124022cc2116da11dc328804504760c2a024c01d000a28bc69b84d515b61eb2015c5b503e6154c2ac820d0f4e031423c40278032))) (q (q (ReplayFast.packedGroup 6 0x17c403a835f009501d60738b6102dd0176023805d001b09bc47e87b916c206c4006405d8cea01d402e804708fe002c33a8d77157217c42fc8b7314b205fc19687b901ce05ba03ac697065a0f4202ecaf7004d011e040804700ba011c03a809a808f02041e0809d00ea0f04023800b0b520d4c0538001044e022c04a832d1036118423b80b514ce009c69b88c304a102560058227000216a44c98697012a23dc18586470c920a2c2ee857d0dba12140574047808e070404040a791fa037203ac08100ea028602e800b104a0f0407981c10fde16a41138e1303de07a4649847680eb020403a809f8782027618889450e8e0bc4086407582320704005847f07820d4c023807502ee02541968811004e00040a581b10c2a007c0418d4b09a2373a04ac00b0b521a5c4c986470016089c47b830b0afa0a1c0bd83b306821d143aa4075801619d457b8693102207740008623003e2db403a40818102100404a8081013a027c3e389f7072201c204fc1a90a1e2dfc04f407180160b5c3da87bd02d600040a581b10c2a0c840c480830cae1f3c0ca8070813f002c42687e50002027c44e863700e301c4349409f8016077444e409d8686025604080950137106444f409581020f62044c8fd1022075c3dc40818102051c3e8408181020f04044800b08fe02543de87b50002007c11381d5143e1a4c23e84770ba62db4209865111be120204ac00b19ba134404781770362052c04f88210105023e16b8cdd035219d444d818500ca003c06b8127001616a400082270d62189c045870111ed02261a1808188fe23f4408807982721ee203bc00b1176077403440759756038a038c4290c9601da033c17b0db90166005806d091a072c02a824505760a6c11b825510c6019c142881280af132c4314055839601b405f8070809b021402640538fbe34fc177402987220472006c81b029600da005c00b001a00a40de8685012a06e40da8129030e0d640b28153098a39d2014c00b001a00a4026c02502b100fe342860f0c2100a60058029001900ee06180fc805302540dc80170412021440780f311ca079c0c3813b011e21144cc821a802f1b1c0ac400d802e00a40068193012a00d60da814b05ae28a4334823301ee0e3411f80b6805b20cc426836e801b003400b800b005201a418d804a801b005c04a8149040e031c03a800b002e00a401681090292025410380c708420e444fb83ad006a03440064035812a064c0c8846b05ae19a2016c26f004500a600b800b005a00d4089805d0fde218415e80e70032083c0c68beb0b5e13dc3aa8779009a227c1db8ba3007621dc02c89df03f200a4217844317f618ec3e14035806a005a01cc1b5137d00d60da80951572012407c402d802e00d40168112806b005c70e8108802f002c0298017146a064c6ac826f0071005e029800b035600d447e88610fde03cc02a88771176015c16680f305d607bc23f8b6d143e320423e81d50ee20e4c00b803e80ab23f407981ab11ca079c02a807900af280404d4055826e076404689b1013500d6029800b00ae06ac41e803510ee218411c81cb002216e404e85ed03ca080c25480550fa2070c05840558b7203cc2d784330c3211f450f8393170a01540d28a24806b08e41e0803480af2bdc029c00b102220940298057101e0dbc104405784de064c01cc14b036200e4437814080a72094408867500a61f5c040881514b22ae40ea8823031a17c42fc80a300ae11844fb8a010732056c1ff803f8a0200fc3c740578cea0224078815f02c2056c00e848108c612cc270845700ae0abc22780b281132db423e848107320072040c137012a2ae42f681d9103627dc1c880bc80a72094719880f00a62ae42f6809c80a720440e087b90146004201fc2d3043e1b4c2e5830680530e6401440318a96203a00bc6191245002e005803f012a04a40de8187083e210c032400b802e00c401f800b012a0824610805306de02043f74053836a014c41e40818a6204141044031807e005c0a482070062052404a8207018e01d61898111028608bc1c480a1028900c604a803106fd00fe00b80950012203c01f80f30372239423e81e70722023a01fc041002f002c0d18017012a308403a805d03ae1f42018c0c701720e442f6838e805b052404a8207018e0c3c1dd824f0e8e0b6c07d8388802f002c0d1803f001600b401887ef002e21dc45d844b14ca320404c819b11e5005e01680d5026e025409a866b02660664135821d145a03fc04481e5002e01c6038808c8063002c01f88fd005b20943eb88111046029c2dd8ab3103628044fb80b5005a00c440a8ced0726140424087c90f0a1c7c652862b0102314c14580db0e3500c64fb8a01005a11845598811078200c469b8a67088a230c240874b0189029e41187d71022064c23f80d3102a16fc479844b1566141c26881730126052c0d880830c2a329431f82a70bf2029c36c815f19e9034e09a814b01c100fe005803f01a623f406aca65113d034e40d89f7072205f201fc23906a600fc069809d0bda004447e8035041e23cc225820303a5034e11c83c111fa00d201fc1cb0326209401f881503b6004201fc133043a06842f681790d2602243258a7a8017002c0f5803e80670b3407683f701d2239459d81e90bfa0cf432a400b807e00cc005403b80f20762019c1b9037a) (ReplayFast.packedGroup 6 0xee0058007000a010c3ef886d00730eec019c4a7022900ae00587d1035200aa013c3430fdd003600c800d0102001a00cc019000d007600383110686017a006c017001a00740058675000e226c55c800500260004311802700ca035c23e81d517560e6402240278016188c31381a9038a04f46a185c0803b004400bc039000d0046003869100a100360038039000a1f04348808f000f002c003800d0386004413780050086007400b8021004e01cc0bb849d091e284434686630cbe11ac49081250bc20b2a013c26f000a068c005887706ba1fbc44f8615044e005200bc0070022005c006401d800e003400888fd001609bc0028815002e1f5c11380010362052c30a8037002a206a00bc3150195005600585a707623124181830709560cc432684e505250036003800d057a00440d1803a801b001c0068011800e004400e800b002e005200ec0110016007430e85a9004e2dc445c4027803a08e4013401d95ee208a00bc61d0472005c1ae4015802e22ea009c1df0f790046003801d0026070c00b8011002a017400585a10c3a001433a80550fbe0ec45728cb3060a15fa00ac00b0fae014c4124011802e005400880328027002c002801d05de001c00b861d00260af402388768027002c00e82ef0b42015c30e8b710cea2dcc26f832d19ca332c240871f00160534114801280af002c30e8005102a1ee4023c10719650076003801d05de011c0e1805700b21f9202ec7ef00b3072c05840578016005c24e81c311fa1fbc133833103910156005805387d6099a023c007002e0bbc00e800501e62bdc43b87d10b5e011c50f800b0c3a1acc5728ba3067a0f8a023c1a5181500ce47e87ee803b002c00380150fae005c4128675003a070c3c9833104cd00760038017104a01d43dc401580221f5a003c0150346011c00a800506a6001c00e803300aa015c00581a70b420cb445c8ccb19ca33d434b80530126191c0fd80ea80af002c1ae87ef0c3e015c0054055800a21dc42088b90fbd00ce00280330016069c22585a1045a0cb46658ce519ea1a5c049850f0c8e06742e08d2b19b100ce0028877039612341968699036217b402c8266803b002c0038047002a00141a981a700660154225805d195a007202ec00b0f6a2fa402bc2271b762a24369806680ab00143e082690fbd00ce002800b0b42069c116832d0066332c34b8ce519ea024c4798647033a03aa003c00b008e00540028353102a112c02a8119000e1f5c5f482270da6143c0ce84ef0dba1c3c47b8e3505aa0ce40874007800a2054225850f032e001a02ac057008f011c00a81a2808f0054411800b06a622ec177885d065a29dc0008dbb15120b3c16880ef02f60a2c3708741068100ce43b8acb0f8100763f78acb0f6900560198015003a011c1a981b900ba002c2d0861d00a90176005800503ba1f7c24681cb016201660818205122d011e0058015003a18742d08b7106a6011c02ac44b11e6190c05680690015011e00282e50f81007600e87b9001618742d08005102a112c3218d3f0a1e13740cb80ad00160d4c01381dd04ce1bfc198827f0ebd007600284bd1029005601988231afa011c08c800b02b20bbc0088005002a217443a835306a211fc0008a890e7600743588d7e8067002c019861d0b422dc402c805d00aa0d7202ec00b006618742d08b7115ee0166005861d036e16840028353104a205433a8c2b1d062acc225889b0a02190c287873105021f2405682b2806700cc005805900222bdc430835d0fde2a24313833f0132029202cc825000a205408c83530022002c3eb86750b4e226c408840f03aa00742268bd0803b002c0008627044e074422b8bcf0039015600280548067002c0028353006618742d081a700b201742258643015201a60ee8171029e1bfa02cc00b0c3a06dc41287b90cea30ac6318ab307ee2e12019c05900222bdc46687d100661fba02ec00515ee21da02cc0891049015e0028815097a1ee202acaf704590016002801700aa027c02a80050346002c02b861d0b42070401380f30126239423e8a1f08ee00bc572889b0c9a0a1c2fe82291601015e0058119000a0f040ac835110460bbc42e847f0002189c00f8b6d055501560028017000a068c02a800b000a006402b805b0cb607741dd87b480af002c00c85a10c3a2dc40eb4055800a068c02b805516c205aa02bc47f00ab011c005861d078216845b8805501e611f44728a1f08ee0754049802f1136193436a8163045215ea02ac00b0c3a16845b88078808f0bbc3e7882310ba00ca013c0690015001600280a1004e0014023805500ee1fba02ac343004f001402380270fa200ee41280e504de052c0d88037113e1f4404881971415009e00580050fa2209445d861d06ba002c00285a10c3a002c036823901ca0d4c02a848d039601642d780270bda01ec081805700fd009e1018432800b011c02e800501be0174002800b00320c440e081dd00bd001602e80270016011c13781c3000a23f43eb800103c606c430a885f06f20a4c0c78264800b002c02381c3094201b418a8004804f01740458026800b01bc22380050075022e0e0800b11fa01a60ee87d6804f23f4013405d80ba022c0238068811701740238081003101d6005867515ca2dcc55c817f0be217e403a40818016187433a83531aee2dcc0bf8c2b1572)) (q (ReplayFast.packedGroup 5 0xa00fc19f0005007600180051b79006e1198002801708d40054019800a04ba00bc79b001500561898002802703dc001400f8256000a006c0051079001e000800d00210006002880f1c46004c00080170022000c005849d0d0a001c012807302ee0b2c537827104c606fc0dd811d025a01841eb8020800f001400581dd0fb100060058005002e1f6440788290022003c0798e1314ca11f40f381b9002a0e4404680210782002c00380011b76007c30f8096802f0014009880f002e072c0dc800501e61a1435283bd005211f200bc0050016001c00880130472203c41485a1002a03cc23e847711ca35f4017864d02c6232c11480971459005600281ea802700140274011800a0822007c005008100361f9881102362092003c1190007002c002800d0006004415e8007001e06d43e785a111b2045c5c74011801a000c34883e9001e012457c400f800a00340018009006223f415e400d800a0034003834b000a002c3dd80e7001e06d4006800716c2040423e8d4b075a195c32e866300fa0e442f6806504b201cc04684b10f9a020c0648c86801f0014407800d000e23f41a5400d800a002c00685a10f7620a400381a901ce2d8446288f316da0484043838b19b90036002883a800f00143d18003000a001c3ec80050016077441d4007800a20ec3d180e7001a001c1bf400d800a20a4051400782b2061c180884508fa0e440e64005802e002c008800d001e0af413780130002185400286850d46033c16583e4800b002c002801304720034008800f0042000430a826f000e0dec165865d032206d40914013801a006c007c00b00220034007822703460014003802b10ed003e0088007001e1f443da805b0cb60eea007c00d0346002c17780050b42004400981a70456001c007889f0016001c002804300660612009c0051082009a008c00b001a004400082270c2a004c1378019002a007200cc26f000e00143e082d70362052c17f82cb0045004e0058019001a004400282390042001c0218013036a12f40d8814b00ca09dc06680630f7e129c0ae803d199a01c2009c0050022004c013c1d70f810046008801b800e0d4c00d825f0175006e137801b001609bc00382d7068606c40a582ff006e13442b287e48037001c002801a803b0074005826f044e16ac63382a3000e0b5c0d88a830181008e035886c803b1f1c0bb80aa8037008c3ef400d8016006430e8001003a002c00c800d000e077401c80270d8e00fc00d80cf06862de2013c00b03ba009c0034039801600640ee840f007600e402284bd0f69011600383bb0cb612f402d40398016001c00c800d000a010c3f780390301) (q (ReplayFast.packedGroup 2 0xc0bb8005004206b4098400594020012004c011000e00040da800d05ae0194486801f0012006c06b800f0bda006405f80d11402001455c821102ee1f12004c1b505ae019400e8275035a005c0984007800200540254001800e0004004804d0021001e0008d2f000d0016002802c800700d400140219dce) (ReplayFast.packedGroup 1 0x2000c16b80650036035c009811f13ce04a2001c011001202140038001036a0b5c03282590036035c009800b023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h3 h14 h22 h27 h28 h42 h44 h46 h58 h60 h64 h93 h94 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4009 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z895,(R u101 Z1895 101),(R Z2778 u22 22)⟩,⟨⟨(R u7 Z305 7),Z4119,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),Z2183,(R u121 Z3136 121)⟩,⟨Z494,(R u27 Z1353 27),Z2434,Z3384⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1666 1) 37),Z2621,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4029,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u101 Z1937 101),Z2815⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,Z1177,Z2267,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u93 Z1496 93) u94 94),Z2475,Z3495⟩,⟨Z765,(R u42 Z1732 42),(R u60 Z2652 60),Z3916⟩⟩,⟨⟨⟨Z87,Z4079,Z87,Z87⟩,(R (R Z992 u28 28) u148 148),Z2022,(R (R Z2881 u64 64) u184 184)⟩,⟨Z387,Z1220,(R u101 Z2322 101),Z3259⟩,⟨Z594,(R Z1577 u29 29),Z2511,Z3609⟩,⟨Z802,Z1818,Z2676,Z3948⟩⟩,⟨⟨⟨Z179,Z4099,Z179,Z179⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 (R u42 Z2067 42) 57),(R u121 Z2941 121)⟩,⟨(R u42 Z450 42),Z1288,Z2398,Z3321⟩,⟨(R u14 Z669 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨(R u65 Z853 65),Z1868,(R u101 Z2729 101),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4013 u22 22) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,(R u101 Z1901 101),Z2796⟩,⟨⟨(R u7 Z316 7),Z4123,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u27 Z505 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3390⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2632,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z932 27),(R u101 Z1941 101),Z2829⟩,⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2276,Z3211⟩,⟨Z574,Z1513,Z2482,Z3519⟩,⟨(R u14 Z771 14),Z1754,(R u60 Z2656 60),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z2027,(R u57 Z2924 57)⟩,⟨(R u65 Z415 65),(R Z1233 u120 120),(R (R Z2377 u78 78) u106 106),Z3263⟩,⟨Z598,Z1588,(R u121 Z2525 121),Z3632⟩,⟨(R Z808 u78 78),Z1831,(R (R Z2694 u120 120) u124 124),Z3953⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z454,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2408,Z3325⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),Z1639,(R Z2589 u122 122),Z3694⟩,⟨Z866,(R u37 Z1874 37),(R u101 Z2742 101),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u37 Z1908 37),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2218,Z3158⟩,⟨Z523,Z1432,Z2464,Z3430⟩,⟨(R u71 Z748 71),Z1712,Z2644,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4069,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨(R u7 Z344 7),Z4156,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1202,(R u37 Z2294 37),Z3231⟩,⟨Z580,Z1553,Z2486,Z3546⟩,⟨Z775,Z1773,Z2660,Z3936⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,Z1017,Z2031,(R u57 Z2928 57)⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),Z2382,Z3306⟩,⟨(R u93 Z641 93),(R Z1604 u91 91),Z2547,Z3644⟩,⟨(R u1 Z821 1),(R (R Z1844 u44 44) u164 164),Z2700,Z3958⟩⟩,⟨⟨⟨Z189,Z4108,Z189,Z189⟩,(R Z1123 u94 94),(R Z2112 u106 106),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u42 (R u14 Z458 14) 42),Z1317,Z2414,Z3352⟩,⟨(R u7 Z713 7),Z1652,(R Z2593 u122 122),Z3753⟩,⟨Z879,(R u37 Z1880 37),Z2755,Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z910,(R u101 Z1933 101),Z2808⟩,⟨⟨(R u71 Z330 71),Z4141,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2222,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z546,(R (R Z1444 u91 91) u124 124),Z2470,Z3449⟩,⟨(R u14 Z759 14),(R u42 Z1727 42),Z2648,Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z2863⟩,⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z588,Z1562,(R u57 Z2493 57),Z3599⟩,⟨Z790,Z1799,(R u60 Z2664 60),Z3942⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,Z1021,Z2055,(R u121 Z2937 121)⟩,⟨Z443,(R u121 Z1270 121),Z2388,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u14 Z655 14),Z1614,Z2560,Z3663⟩,⟨(R u65 Z840 65),Z1864,(R u37 Z2712 37),Z3984⟩⟩,⟨⟨⟨Z285,Z4113,Z285,Z285⟩,(R Z1127 u94 94),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z480,(R Z1338 u122 122),Z2427,Z3373⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),(R (R Z2615 u59 59) u179 179),Z3757⟩,⟨(R Z887 u22 22),(R u101 Z1889 101),Z2767,(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,(R u101 Z1896 101),Z2784⟩,⟨⟨(R u7 Z306 7),Z4120,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),Z2185,(R u121 Z3137 121)⟩,⟨(R u27 Z496 27),(R u27 Z1355 27),Z2435,Z3385⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2623,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z922 27),(R u101 Z1938 101),Z2817⟩,⟨⟨(R u7 Z335 7),Z4147,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R (R Z2270 u106 106) u124 124),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u93 Z1497 93) u94 94),Z2477,Z3500⟩,⟨Z768,Z1735,Z2653,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z2023,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z389 1),Z1222,Z2325,Z3260⟩,⟨Z595,(R u93 Z1581 93),(R u121 Z2516 121),Z3610⟩,⟨Z803,Z1819,Z2677,Z3949⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,(R u93 Z1051 93),(R u57 (R u42 Z2070 42) 57),(R u121 Z2942 121)⟩,⟨(R u14 Z451 14),Z1293,Z2401,Z3322⟩,⟨(R (R u14 Z673 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2573,Z3689⟩,⟨(R u65 Z856 65),Z1869,(R u101 Z2732 101),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4015 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4124 u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1149 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u27 Z509 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3424⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2636,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z935 27),Z1957,Z2832⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,(R u37 Z2287 37),Z3225⟩,⟨Z575,(R u14 Z1516 14),Z2483,Z3521⟩,⟨(R u14 Z772 14),(R Z1760 u106 106),Z2657,Z3928⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1005,Z2028,(R u57 Z2925 57)⟩,⟨(R u65 Z418 65),Z1235,(R (R Z2378 u78 78) u106 106),Z3293⟩,⟨Z599,Z1589,(R u121 Z2529 121),Z3635⟩,⟨Z811,(R (R Z1839 u44 44) u164 164),(R (R Z2695 u120 120) u124 124),Z3954⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,Z1103,(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨(R u42 Z455 42),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2409,Z3327⟩,⟨(R (R (R u14 Z678 14) u46 46) u142 142),Z1641,Z2590,Z3696⟩,⟨Z868,(R u37 Z1875 37),(R u101 Z2745 101),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),Z2219,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z526,Z1434,Z2465,Z3443⟩,⟨(R u71 Z749 71),(R u42 Z1723 42),Z2645,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z964 u91 91),(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120)⟩,⟨⟨(R Z360 u136 136),Z4157,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1203 u22 22),(R (R Z2299 u46 46) u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z583,(R u27 Z1558 27),Z2487,Z3547⟩,⟨Z776,(R Z1787 u3 3),(R u60 Z2661 60),Z3938⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z1018,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z427 65),(R u57 (R u27 Z1250 27) 57),Z2383,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u93 Z644 93),Z1606,Z2548,Z3645⟩,⟨(R u1 Z827 1),Z1845,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,(R Z1124 u94 94),(R u42 Z2126 42),Z3105⟩,⟨(R u42 (R u14 Z459 14) 42),Z1328,Z2418,Z3353⟩,⟨(R u7 Z714 7),(R Z1653 u94 94),Z2594,Z3754⟩,⟨Z880,(R u37 Z1883 37),Z2758,(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z913,(R u101 Z1934 101),Z2810⟩,⟨⟨(R u71 Z331 71),Z4142,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),Z2254,Z3192⟩,⟨Z547,(R (R Z1445 u91 91) u124 124),Z2471,Z3488⟩,⟨(R u14 Z761 14),Z1728,(R u60 Z2649 60),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4075 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R u101 (R u71 Z1999 71) 101),Z2869⟩,⟨⟨(R u71 Z368 71),(R Z4163 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u101 Z2311 101),Z3244⟩,⟨Z590,Z1563,(R u57 Z2497 57),Z3601⟩,⟨Z791,Z1813,(R u60 Z2665 60),Z3945⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4094,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1022,(R Z2060 u120 120),(R u121 Z2938 121)⟩,⟨(R u42 Z444 42),(R u121 Z1271 121),Z2389,Z3317⟩,⟨(R u14 Z658 14),Z1620,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R u65 Z843 65),Z1865,(R u37 Z2714 37),Z3985⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,(R Z1128 u94 94),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R (R Z488 u78 78) u106 106),(R (R Z1339 u94 94) u122 122),Z2430,Z3375⟩,⟨(R u7 Z722 7),Z1657,(R (R Z2616 u59 59) u179 179),Z3774⟩,⟨(R Z889 u22 22),(R u101 Z1890 101),Z2770,(R Z4005 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4011 u22 22),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z899,(R u101 Z1898 101),Z2786⟩,⟨⟨(R u7 Z314 7),Z4121,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),Z2188,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u27 Z499 27),(R u27 Z1358 27),Z2444,Z3386⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2626,Z3820⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4032,(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,(R u101 Z1939 101),Z2821⟩,⟨⟨(R u7 Z338 7),Z4148,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1187,(R (R Z2272 u106 106) u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R u93 Z1498 93) u94 94),Z2478,Z3505⟩,⟨(R u14 Z769 14),Z1750,Z2654,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z2025,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z395 1),Z1225,Z2358,Z3261⟩,⟨Z596,(R u93 Z1582 93),(R u121 Z2519 121),Z3612⟩,⟨Z804,Z1822,Z2683,Z3950⟩⟩,⟨⟨⟨Z182,Z4101,Z182,Z182⟩,(R u93 Z1054 93),(R u57 (R u42 Z2074 42) 57),(R u121 Z2943 121)⟩,⟨(R u14 Z452 14),Z1305,Z2404,Z3323⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),Z1637,Z2579,Z3690⟩,⟨Z859,Z1870,(R u101 Z2736 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,Z1905,Z2798⟩,⟨⟨(R u71 Z319 71),(R Z4125 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2641,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u3 3),Z1958,Z2843⟩,⟨⟨(R u7 Z342 7),Z4153,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1200,(R u37 Z2290 37),Z3226⟩,⟨Z577,(R u14 Z1519 14),Z2484,Z3524⟩,⟨(R u14 Z773 14),(R Z1763 u106 106),(R u60 Z2658 60),Z3930⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,Z1014,Z2029,(R u57 Z2926 57)⟩,⟨(R u65 Z421 65),(R u57 (R u27 Z1239 27) 57),(R (R Z2380 u78 78) u106 106),Z3294⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1594 93),Z2537,Z3637⟩,⟨(R u1 Z814 1),(R (R Z1842 u44 44) u164 164),(R (R Z2698 u120 120) u124 124),Z3955⟩⟩,⟨⟨⟨Z186,Z4106,Z186,Z186⟩,Z1106,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨(R u42 Z456 42),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2411,Z3328⟩,⟨Z705,Z1650,(R Z2591 u122 122),Z3750⟩,⟨Z873,(R u37 Z1876 37),Z2753,(R Z3995 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,(R (R Z1931 u46 46) u166 166),Z2806⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z540 u91 91),Z1437,Z2467,Z3445⟩,⟨(R u71 Z751 71),Z1724,Z2646,Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z968 u91 91),(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z361 71),(R Z4158 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1205 u22 22),(R u101 Z2304 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z584,(R u27 Z1559 27),Z2488,Z3550⟩,⟨Z777,(R Z1788 u3 3),(R u60 Z2662 60),Z3940⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1019,Z2034,(R u121 Z2935 121)⟩,⟨(R u65 Z431 65),(R u57 (R u27 Z1251 27) 57),Z2385,(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z647 u69 69) u78 78),Z1608,Z2551,Z3651⟩,⟨(R u1 Z828 1),Z1852,(R u37 Z2708 37),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z247,(R Z4110 u120 120),Z247,Z247⟩,Z1125,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u42 Z460 42),(R (R Z1336 u94 94) u122 122),Z2420,Z3359⟩,⟨(R u7 Z716 7),(R Z1654 u94 94),Z2606,Z3755⟩,⟨Z884,(R u37 Z1885 37),Z2764,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,(R u101 Z1935 101),Z2811⟩,⟨⟨(R u71 Z332 71),(R Z4143 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2256,Z3198⟩,⟨Z548,(R (R u93 Z1494 93) u94 94),Z2473,Z3489⟩,⟨(R u14 Z762 14),(R u42 Z1729 42),Z2650,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4077,(R u65 Z70 65),(R u65 Z70 65)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2875⟩,⟨⟨(R u71 Z370 71),(R Z4164 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R u101 Z2317 101),Z3245⟩,⟨Z592,(R u27 Z1571 27),(R u57 Z2499 57),Z3603⟩,⟨Z794,Z1814,Z2666,Z3946⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4095 u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1023,(R Z2061 u120 120),(R u121 Z2939 121)⟩,⟨(R u14 Z446 14),(R u121 (R u93 Z1279 93) 121),Z2392,Z3318⟩,⟨(R u14 Z663 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨(R u65 Z847 65),Z1866,(R u37 Z2716 37),Z3986⟩⟩,⟨⟨⟨Z292,Z4117,Z292,Z292⟩,Z1129,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R (R Z491 u78 78) u106 106),(R (R Z1340 u94 94) u122 122),Z2432,Z3380⟩,⟨(R u7 Z723 7),(R Z1658 u94 94),(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨Z891,(R u101 Z1891 101),(R Z2776 u22 22),(R Z4006 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u101 Z1899 101),Z2788⟩,⟨⟨(R u7 Z315 7),Z4122,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3388⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z2630,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4033,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z926 27),(R u101 Z1940 101),Z2824⟩,⟨⟨(R u7 Z339 7),(R Z4149 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,(R (R Z2275 u106 106) u124 124),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u14 Z1512 14),Z2481,Z3506⟩,⟨(R u14 Z770 14),Z1751,(R u60 Z2655 60),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u28 28) u148 148),Z2026,(R u57 Z2923 57)⟩,⟨(R Z410 u137 137),(R Z1231 u120 120),Z2369,Z3262⟩,⟨Z597,(R u93 Z1583 93),(R u121 Z2523 121),Z3613⟩,⟨(R Z806 u78 78),Z1825,Z2689,Z3952⟩⟩,⟨⟨⟨Z183,Z4102,Z183,Z183⟩,(R u93 Z1058 93),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u42 (R u14 Z453 14) 42),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2406,Z3324⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),Z1638,(R Z2588 u122 122),Z3691⟩,⟨Z864,(R u37 Z1873 37),(R u101 Z2738 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,Z905,(R u37 Z1906 37),Z2799⟩,⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2217,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z515 u3 3),Z1431,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3427⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),Z2643,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R u37 (R u7 Z1962 7) 37),Z2847⟩,⟨⟨(R u7 Z343 7),(R Z4154 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1201,(R u37 Z2291 37),Z3227⟩,⟨Z579,(R (R Z1522 u22 22) u29 29),Z2485,Z3545⟩,⟨(R u14 Z774 14),Z1765,Z2659,(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,Z1015,Z2030,(R u57 Z2927 57)⟩,⟨(R u65 Z422 65),(R u57 Z1244 57),(R (R Z2381 u78 78) u106 106),Z3300⟩,⟨(R u93 Z637 93),(R u93 Z1595 93),Z2541,Z3641⟩,⟨(R u1 Z819 1),(R (R Z1843 u44 44) u164 164),(R (R Z2699 u120 120) u124 124),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z187,Z4107,Z187,Z187⟩,Z1109,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R u14 Z457 14),Z1316,Z2412,Z3351⟩,⟨(R u7 Z710 7),Z1651,(R Z2592 u122 122),Z3752⟩,⟨Z878,(R u37 Z1879 37),Z2754,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,(R u101 Z1932 101),Z2807⟩,⟨⟨(R u71 Z328 71),Z4140,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),Z2221,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z545 u91 91),(R (R Z1442 u91 91) u124 124),Z2469,Z3446⟩,⟨Z758,(R u42 Z1726 42),Z2647,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z969 u91 91),(R u101 (R u71 Z1988 71) 101),Z2862⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1206 u22 22),(R u101 Z2307 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z586,(R u27 Z1560 27),(R u57 Z2490 57),Z3551⟩,⟨Z778,(R Z1791 u3 3),Z2663,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,Z1020,Z2052,(R u121 Z2936 121)⟩,⟨Z440,(R u121 (R u93 Z1268 93) 121),Z2386,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u14 Z653 14),Z1609,Z2557,Z3661⟩,⟨(R Z833 u145 145),Z1856,(R u37 Z2710 37),Z3981⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4112,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1126 u94 94),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z469,(R (R Z1337 u94 94) u122 122),Z2421,Z3372⟩,⟨(R u7 Z719 7),(R Z1655 u94 94),Z2613,Z3756⟩,⟨(R Z885 u22 22),(R u37 (R Z1888 u5 5) 37),Z2765,(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z919 27),(R u101 Z1936 101),Z2813⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),Z2258,(R Z3205 u122 122)⟩,⟨Z557,(R (R u93 Z1495 93) u94 94),Z2474,Z3491⟩,⟨Z764,(R u42 Z1730 42),Z2651,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z2011,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z386,Z4167,Z386,Z386⟩,Z1219,(R u101 Z2320 101),Z3258⟩,⟨Z593,(R u27 Z1572 27),(R u57 Z2503 57),Z3608⟩,⟨Z801,Z1817,(R u60 Z2667 60),Z3947⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4096 u120 120),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2064,(R u121 Z2940 121)⟩,⟨(R u42 (R u14 Z447 14) 42),(R u121 (R u93 Z1280 93) 121),Z2394,Z3319⟩,⟨(R u14 Z664 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨(R u65 Z849 65),Z1867,(R Z2722 u181 181),Z3987⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4118,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1135 7),Z2170,(R u121 Z3132 121)⟩,⟨Z493,(R u27 Z1352 27),Z2433,Z3382⟩,⟨(R u7 Z725 7),Z1659,(R (R Z2619 u59 59) u179 179),Z3811⟩,⟨Z892,(R u101 Z1892 101),(R Z2777 u22 22),(R Z4007 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
