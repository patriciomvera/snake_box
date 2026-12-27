import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2482207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080971816) (lf 155653) (lf 155653)) (lf 10773096719422698307588) (lf 40136872591368) (lf 128108608430249)) (node (node (lf 385041) (lf 14228676692) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 123709085524113) (lf 1126035161941164210)) (node (lf 1237015) (lf 106114751733905) (lf 14832853203) (lf 3227913)) (node (lf 2080595991) (lf 106115691405487) (lf 436900847076114464) (lf 3318163))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 876623) (lf 16040943787)) (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 270242368941539340) (lf 14698569875) (lf 17114816699)) (node (lf 18143619768329) (lf 12148170917) (lf 53332555767837) (lf 3178785)) (node (lf 1318945) (lf 141300197695649) (lf 6913040483) (lf 1474695))) (node (node (node (lf 40133852209157) (lf 14362771542) (lf 40133852209157) (lf 40133852209157)) (lf 783718705347707014) (lf 6241755205) (lf 7449960551)) (node (node (lf 14027202705) (lf 125358687682646) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 52232641372183) (lf 140754468831452)) (node (lf 50031738707987) (lf 105565532881048) (lf 139103322218709) (lf 3309885)) (node (lf 106113677893777) (lf 46734143692805) (lf 6778798116) (lf 94568200896536))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160329) (lf 778319) (lf 1007699)) (node (lf 14295474323) (lf 16040583343) (lf 119311441666201) (lf 141304358772929)) (node (lf 414364153214640154) (lf 1126004372998078634) (lf 12913153249393756454942) (lf 3244363)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 60480052543558) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 110514274869385) (lf 128108541313192)) (node (node (lf 1187975) (lf 15436636262) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 1728595) (lf 2056315)) (node (lf 2080579607) (lf 483379) (lf 14698569883) (lf 3326221)) (node (lf 6375858207) (lf 140200686117023) (lf 123710025212121) (lf 3211631))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 25841275035683) (lf 1679555) (lf 130307900350637)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 50583239802948) (lf 68727731888189)) (node (lf 2147688456) (lf 3422871575) (lf 68725718556749) (lf 3227941)) (node (lf 18143888220177) (lf 1153027620231119008) (lf 6913024035) (lf 13422878792))) (node (node (node (lf 40134926016521) (lf 16912908412) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 14832771277) (lf 140203773485287)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 51682885550102) (lf 140204578693311)) (node (lf 120409073885339) (lf 34638710399019) (lf 139103322218653) (lf 3326271)) (node (lf 123705863905425) (lf 55531042021381) (lf 130307766132933) (lf 13087473688))) (node (node (node (lf 24740957888517) (lf 1572943) (lf 24740957888517) (lf 24740957888517)) (lf 8560118005452542083208) (lf 1827023) (lf 679987)) (node (lf 14295474329) (lf 3288719401) (lf 123709622395033) (lf 3187075)) (node (lf 10805813403) (lf 33539064438813) (lf 140202833862871) (lf 3178833)) (node (lf 12013854883) (lf 56630687899719) (lf 131407277777123) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 128107668971721) (lf 8255299691)) (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 6107619411) (lf 8255266875)) (node (lf 5838725143) (lf 3959840787) (lf 53332555817045) (lf 3260687)) (node (lf 14966595743) (lf 1144019871287591070) (lf 141302345375905) (lf 3342703))) (node (node (node (lf 1613957) (lf 138550008840236) (lf 1613957) (lf 1613957)) (lf 56628003282983) (lf 1925327) (lf 130307497500845)) (node (node (lf 10805715085) (lf 2080975) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 14295916741) (lf 68727664771132)) (node (lf 14563942553) (lf 3355754518) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 10625473221738958618640) (lf 1614019) (lf 15772459235) (lf 14362402902))) (node (node (node (lf 9740205152083120300036) (lf 109963645616186) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26391030841380) (lf 15906480325) (lf 1144045712696787118)) (node (node (lf 1466515) (lf 126459138850916) (lf 1466515) (lf 1466515)) (lf 11879702695) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 981886983818403986) (lf 2287666513556575436826) (lf 139103053652125) (lf 3227973)) (node (lf 8264866511433774596240) (lf 117111747322053) (lf 8707908163813707907236) (lf 116558433779736))) (node (node (node (lf 95117487743109) (lf 15033958496) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 5436448841) (lf 2023635)) (node (lf 12147990661) (lf 3288670225) (lf 1008925627905540248) (lf 3252619)) (node (lf 14832378013) (lf 1423171021246398492) (lf 140202699579551) (lf 3342673)) (node (lf 1351717) (lf 127008023060679) (lf 9076870068535266394310) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 17047027752) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 1695919) (lf 138551887888456) (lf 1695919) (lf 1695919)) (lf 26941055131685) (lf 14698586323) (lf 16980599003)) (node (lf 711652314142883974) (lf 12550824099) (lf 51133398294557) (lf 3277079)) (node (lf 12819095703) (lf 141300197744825) (lf 9445746397716005126304) (lf 10201653272))) (node (node (node (lf 1368199) (lf 1597620) (lf 1368199) (lf 1368199)) (lf 10847144907794660253730) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 990910679573217476) (lf 1153060609606910172)) (node (lf 17044376608787) (lf 106115288703129) (lf 139103053766869) (lf 3178801)) (node (lf 123705863954589) (lf 1613893) (lf 15772442787) (lf 16912539772))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 15906480269) (lf 7382630448)) (node (node (lf 10537345171) (lf 17047535718) (lf 10537345171) (lf 10537345171)) (lf 12819226795) (lf 119311441764553) (lf 9445881518900173848766)) (node (lf 51131384569883) (lf 4501275802401721630746) (lf 1826911) (lf 3227975)) (node (lf 6644080675) (lf 117111478853765) (lf 1892455) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 2080960) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 5436416017) (lf 2056371)) (node (lf 810733705035399300) (lf 106114751783081) (lf 6241869907) (lf 3326211)) (node (lf 2214846491) (lf 1564735) (lf 1843297) (lf 3162463)) (node (lf 24741763391493) (lf 1646665) (lf 9076870068535266164902) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 102265856147496) (lf 286739) (lf 286739)) (lf 10773348923200854310916) (lf 43985364631560) (lf 128108474212521)) (node (node (lf 385055) (lf 14362894422) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 1008921229322191048) (lf 17114783975)) (node (lf 17044108140563) (lf 797232803100295312) (lf 16846135515) (lf 3326217)) (node (lf 6375596059) (lf 106115691405471) (lf 53332622934048) (lf 3342687))) (node (node (node (lf 306264566675865605) (lf 109962706092076) (lf 306264566675865605) (lf 306264566675865605)) (lf 125906229436549) (lf 876635) (lf 15772442795)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 270242368941490188) (lf 8043744303020015894674) (lf 16846250171)) (node (lf 2147688470) (lf 12416622757) (lf 68725987057741) (lf 3211553)) (node (lf 18144022470681) (lf 141300197630113) (lf 7181475939) (lf 12483354682))) (node (node (node (lf 40134925950981) (lf 15033860192) (lf 40134925950981) (lf 40134925950981)) (lf 1035923583082487942) (lf 5167947789) (lf 7449960495)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 51682885648454) (lf 141304358985967)) (node (lf 10404368998033204142098) (lf 101716906541208) (lf 123709890928797) (lf 3326269)) (node (lf 123705863938193) (lf 55530236715013) (lf 55531914428452) (lf 12080840728))) (node (node (node (lf 7379382255801213173892) (lf 17047175226) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 909391) (lf 1007667)) (node (lf 14295670931) (lf 1450033) (lf 123709622493385) (lf 141304224555201)) (node (lf 3394471143134332141580) (lf 1126004372998078618) (lf 12913148743045081579550) (lf 3260747)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 60480052543526) (lf 12080873500)))) (node (node (node (node (lf 1597573) (lf 13892911144) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 128107668906183) (lf 128108407095464)) (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 5839167571) (lf 8389615723)) (node (lf 47830836387863) (lf 417827) (lf 16846119067) (lf 3162383)) (node (lf 10805829787) (lf 140200551866543) (lf 123710025212113) (lf 3244399))) (node (node (node (lf 1155205) (lf 123156845821996) (lf 1155205) (lf 1155205)) (lf 2751782947) (lf 1794253) (lf 139104127639725)) (node (node (lf 5436219409) (lf 16912449615) (lf 5436219409) (lf 5436219409)) (lf 130303739125901) (lf 6174711890) (lf 8389607516)) (node (lf 10805780631) (lf 4228177943) (lf 51132995575837) (lf 3309861)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 7181459491) (lf 1105999))) (node (node (node (lf 40134926082057) (lf 2080948) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 15906513101) (lf 140203773485231)) (node (node (lf 369322658980085779) (lf 126458870415456) (lf 369322658980085779) (lf 369322658980085779)) (lf 7449468967) (lf 9076798002144061571270) (lf 140204310388959)) (node (lf 120409073868947) (lf 34638710399003) (lf 139103053717709) (lf 3350935)) (node (lf 123708011454617) (lf 11953868503918762827780) (lf 130307497435301) (lf 109961363914776))) (node (node (node (lf 42334217805837) (lf 1695936) (lf 42334217805837) (lf 42334217805837)) (lf 8560118009301034123400) (lf 1958095) (lf 67076786634802)) (node (lf 12147957893) (lf 26941055115281) (lf 1008925627905638600) (lf 3195139)) (node (lf 10537361549) (lf 68723570860077) (lf 140202833862815) (lf 3211601)) (node (lf 15235080355) (lf 1468220762757857351) (lf 128108608413863) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 1433735) (lf 123158724870216) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 5839151123) (lf 8255135803)) (node (lf 10256777031044749778962) (lf 12550840499) (lf 68725987057755) (lf 3326223)) (node (lf 10671579287) (lf 1144019321196232862) (lf 9445746397716005191888) (lf 3252619))) (node (node (node (lf 13221798021) (lf 17047060524) (lf 13221798021) (lf 13221798021)) (lf 6912548903) (lf 1794243) (lf 139104127393965)) (node (node (lf 11879456909) (lf 117661971955796) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907620) (lf 14832836821) (lf 8389361724)) (node (lf 14564139161) (lf 4161060886) (lf 123709890978005) (lf 3326247)) (node (lf 87046200935750735069642768) (lf 1630403) (lf 15369789603) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 12482895930) (lf 92918464454789) (lf 92918464454789)) (lf 22542538801160) (lf 13758931085) (lf 7449747505)) (node (node (lf 1728659) (lf 138553766936676) (lf 1728659) (lf 1728659)) (lf 12819243183) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 981886983952621714) (lf 4501284810151336230954) (lf 9298167940976811344076) (lf 3260741)) (node (lf 1335331) (lf 125907840344261) (lf 1044961022799544484) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 15302393956) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 6510223437) (lf 2023603)) (node (lf 14295474309) (lf 11215841098488869093392) (lf 1008925627771322520) (lf 3260675)) (node (lf 14832345229) (lf 1423205656064114732) (lf 8265145767599913156766) (lf 3227987)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 12081004588) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 927837191354318982) (lf 17047289928) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538393350181) (lf 14295916691) (lf 16980598971)) (node (lf 963853893275631750) (lf 12550824083) (lf 68725718605853) (lf 3195163)) (node (lf 14966579351) (lf 141300197744801) (lf 9445746397715736690848) (lf 10470088732))) (node (node (node (lf 1630343) (lf 13423247432) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 14026940553) (lf 138552693194836) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 1761367) (lf 140754468946156)) (node (lf 32437673631771) (lf 101716973658265) (lf 121510733455517) (lf 3178813)) (node (lf 106113677910169) (lf 46734412161093) (lf 1876069) (lf 2080903))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160359) (lf 8707854109071898083468) (lf 7382630448)) (node (node (lf 12147957907) (lf 17047715964) (lf 12147957907) (lf 12147957907)) (lf 16040452267) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 51129505521677) (lf 4501284809600976371738) (lf 53332690034775) (lf 3342663)) (node (lf 2886000675) (lf 125907571875973) (lf 61029808365639) (lf 138548666662936))) (node (node (node (lf 774704907479523460) (lf 13423370312) (lf 774704907479523460) (lf 774704907479523460)) (lf 10994736881380318601250) (lf 6510223377) (lf 1859795)) (node (lf 954848893111255172) (lf 106114751766697) (lf 6376087635) (lf 3350935)) (node (lf 2214846487) (lf 4228341807) (lf 53332690051105) (lf 3211615)) (node (lf 55528357437477) (lf 40136939708425) (lf 9076870067985174806694) (lf 138548935098396))))) (node (node (node (node (node (lf 141839281831940) (lf 12886278184) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 43985364615176) (lf 128108541542600)) (node (node (lf 647199) (lf 15033983072) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 941365585509941392) (lf 17114783959)) (node (lf 1677910035) (lf 864788446912512144) (lf 14832853147) (lf 3178765)) (node (lf 4228112407) (lf 140200686117051) (lf 53332622835744) (lf 3228003))) (node (node (node (lf 1122437) (lf 13892943916) (lf 1122437) (lf 1122437)) (lf 8412490009117514285188) (lf 1486246157188972620) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 1744981) (lf 16846119099)) (node (lf 1677901832) (lf 101167217918116) (lf 53332555702301) (lf 3277089)) (node (lf 53328528793629) (lf 869299194036617376) (lf 6778806307) (lf 1572999))) (node (node (node (lf 22541666230281) (lf 15302295652) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583015338118) (lf 414375151351136268) (lf 7449927727)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 51682885648406) (lf 141304358887647)) (node (lf 102815008792731) (lf 105565532782744) (lf 139103322218701) (lf 3211583)) (node (lf 123708011454621) (lf 55531042086981) (lf 6778552356) (lf 102264782405656))) (node (node (node (lf 1155085) (lf 1597632) (lf 1155085) (lf 1155085)) (lf 8560118009301034123428) (lf 1712335) (lf 811091)) (node (lf 10537345157) (lf 26941189365801) (lf 123709622493337) (lf 141304291885280)) (node (lf 414364153013288972) (lf 1126004372998013082) (lf 123710025195735) (lf 3293515)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 56631426072614) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 128106595147913) (lf 1925227)) (node (node (lf 1433745) (lf 2080963) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 6107603027) (lf 8389615707)) (node (lf 5838675991) (lf 417811) (lf 9224371956933029675162) (lf 3211535)) (node (lf 10805829783) (lf 140200551866527) (lf 123710025212065) (lf 3285391))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 1925325) (lf 139104127590605)) (node (node (lf 2951695242168969035784) (lf 16913129596) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130304007577765) (lf 5704925252) (lf 8389607484)) (node (lf 12416393367) (lf 4161159206) (lf 68725718556701) (lf 3326245)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 13060772241828668530722) (lf 1695879))) (node (node (node (lf 9740061028098951421956) (lf 12886425658) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 26940786663433) (lf 14027432077) (lf 140203773452463)) (node (node (lf 1237139) (lf 138553498501216) (lf 1237139) (lf 1237139)) (lf 7449600047) (lf 8191327264458147414166) (lf 140204310257855)) (node (lf 837756402579759250) (lf 34638576050203) (lf 121510330736797) (lf 3178821)) (node (lf 123708011454609) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 10201194520))) (node (node (node (lf 9887797112474236461060) (lf 14228652116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034107016) (lf 1712209) (lf 2056439)) (node (lf 14295441541) (lf 3288703017) (lf 1008925627905638552) (lf 3219847)) (node (lf 14832345243) (lf 68723570860061) (lf 140202699612375) (lf 3244369)) (node (lf 15235113123) (lf 1468229558850879559) (lf 131407143526599) (lf 10469629980)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 125905692598437) (lf 7969930299079227113608) (lf 7181459499)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 17114833147)) (node (lf 118207768879251) (lf 12148170915) (lf 53332555816989) (lf 3211543)) (node (lf 12819095707) (lf 106115691389105) (lf 8302034753247350751392) (lf 3187075))) (node (node (node (lf 1122439) (lf 12483723322) (lf 1122439) (lf 1122439)) (lf 6912532515) (lf 1925315) (lf 1135037413930598604)) (node (node (lf 14026940557) (lf 123159530176596) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 14564368581) (lf 141304224768237)) (node (lf 7969822190145161576584) (lf 34088216215574) (lf 139103322218715) (lf 3244331)) (node (lf 10625756950164884652048) (lf 1728707) (lf 15772475619) (lf 15301927012))) (node (node (node (lf 92919001325701) (lf 13893058618) (lf 92919001325701) (lf 92919001325701)) (lf 26391030841352) (lf 15906611405) (lf 901200)) (node (node (lf 10403111059) (lf 17047519332) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 1286173) (lf 4501284810151336230938) (lf 8265136760400524181660) (lf 3342661)) (node (lf 2617548835) (lf 112713432342661) (lf 1062975421309026468) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 15436611686) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 6510223433) (lf 2056419)) (node (lf 14295670941) (lf 97318524526761) (lf 1794139) (lf 3285391)) (node (lf 990879889489084556) (lf 1423205656064114716) (lf 9371954918371161129118) (lf 3342675)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 1187857) (lf 14227767375) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 14698602707) (lf 17114816747)) (node (lf 963857191810515078) (lf 837768498751226002) (lf 53332555767885) (lf 3277083)) (node (lf 14966841503) (lf 106115288670369) (lf 9445746396616225063072) (lf 11275395112))) (node (node (node (lf 1122313) (lf 1695924) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 5436448837) (lf 1135037413527748780)) (node (node (lf 11879587985) (lf 17047388244) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 52232641470535) (lf 140754468946140)) (node (lf 32437539397651) (lf 106115288604825) (lf 139103053766813) (lf 3244349)) (node (lf 123708011454623) (lf 55530505183301) (lf 55531981545509) (lf 85772107743256))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 101716168319113) (lf 663631) (lf 655408)) (node (lf 14295441555) (lf 12819226791) (lf 123709622509769) (lf 141304359002337)) (node (lf 51131384602653) (lf 105015911211163) (lf 53332690034719) (lf 3162443)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 56631493189671) (lf 17046896664))) (node (node (node (lf 918820095555379332) (lf 1597519) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 101553310987325458780586000) (lf 1859763)) (node (lf 954862087250788484) (lf 97318390276241) (lf 4501428942933745877018) (lf 3178761)) (node (lf 4228128799) (lf 4228341791) (lf 53332555735073) (lf 3244383)) (node (lf 55528088969221) (lf 44535120437257) (lf 128108608659657) (lf 17046929436))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 119310502125765) (lf 128108541542568)) (node (node (lf 1216014783430770704) (lf 15302418532) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129205167038635) (lf 1008921229322190992) (lf 16577781975)) (node (lf 47830433718291) (lf 1466419) (lf 14967070875) (lf 3244301)) (node (lf 6375596055) (lf 140200686117039) (lf 53332488618016) (lf 3162479))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1695949) (lf 139104127639781)) (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 51132995625029) (lf 2072701)) (node (lf 17593863946248) (lf 4228276247) (lf 68725987057693) (lf 3178789)) (node (lf 53328528793625) (lf 1153027620231119024) (lf 7181492323) (lf 1597575))) (node (node (node (lf 40133852274697) (lf 15436513382) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 14027432133) (lf 13503516619794991923246)) (node (node (lf 1812127763) (lf 17047404630) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 47834259308566) (lf 141304358756543)) (node (lf 102814874558611) (lf 1531963) (lf 123709890863261) (lf 3277119)) (node (lf 106113677861009) (lf 46734412128261) (lf 130307497681093) (lf 12886147096))) (node (node (node (lf 24740957921293) (lf 13423345736) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 1695943) (lf 811059)) (node (lf 12147990681) (lf 3288719405) (lf 119311307448473) (lf 3162371)) (node (lf 414364153214640140) (lf 1126002723126591642) (lf 140202833862875) (lf 3342667)) (node (lf 11476983971) (lf 1630279) (lf 60480052314150) (lf 12886179868)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 119311039013061) (lf 7449960547)) (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 5704933395) (lf 8389615675)) (node (lf 5838659603) (lf 3959840803) (lf 1810525) (lf 3244303)) (node (lf 12819112095) (lf 864796144299262110) (lf 123709890961617) (lf 3309935))) (node (node (node (lf 1351813) (lf 126455380754476) (lf 1351813) (lf 1351813)) (lf 3154452519) (lf 1794255) (lf 139104127590573)) (node (node (lf 9731940489) (lf 2080847) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 6174711876) (lf 68727664771132)) (node (lf 10805780617) (lf 4161159190) (lf 68725718491165) (lf 3211559)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 15504023779) (lf 14228185172))) (node (node (node (lf 9740205143287027277828) (lf 13087752250) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786647049) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 1269907) (lf 17047486560) (lf 1269907) (lf 1269907)) (lf 11879702699) (lf 9076798002144061571222) (lf 140203773386943)) (node (lf 981871590655615122) (lf 67624193450011) (lf 139103053717661) (lf 3195205)) (node (lf 7084274890716363292816) (lf 11953940565911115702276) (lf 1062977070778040484) (lf 13892780056))) (node (node (node (lf 9887797121270329483268) (lf 14362869846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 53331750395977) (lf 2023651)) (node (lf 14295670937) (lf 3288702993) (lf 977398781112287384) (lf 3227907)) (node (lf 10805813389) (lf 68723570745373) (lf 140202699612319) (lf 3260753)) (node (lf 8338730055520019054755) (lf 1468229559387799623) (lf 131407143526567) (lf 13892812828)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 8560226109437932765320) (lf 549499634860179498)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 14430150867) (lf 16980599019)) (node (lf 118208171548823) (lf 12148170899) (lf 68725718605909) (lf 3227927)) (node (lf 14966579355) (lf 106115691389089) (lf 9445746397716005191840) (lf 3219847))) (node (node (node (lf 1237127) (lf 1573044) (lf 1237127) (lf 1237127)) (lf 6912598055) (lf 1925339) (lf 1135037413930598572)) (node (node (lf 10805715081) (lf 125358553464916) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 14832804037) (lf 141304224653533)) (node (lf 1269787) (lf 106115288703145) (lf 123709890977949) (lf 3326251)) (node (lf 106113677910173) (lf 1859779) (lf 15504007331) (lf 15436144742))) (node (node (node (lf 110511187370117) (lf 116560715481146) (lf 110511187370117) (lf 110511187370117)) (lf 26391030824968) (lf 14832738445) (lf 901168)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 123709622509781) (lf 9445881521099197104318)) (node (lf 51129505521691) (lf 4501284810151336165402) (lf 9298167940976811278492) (lf 3211591)) (node (lf 2885984291) (lf 125908377215173) (lf 1062977070777794724) (lf 125354526933016))) (node (node (node (lf 95118293049477) (lf 16913006716) (lf 95118293049477) (lf 95118293049477)) (lf 58827831861283) (lf 53331750363153) (lf 2056403)) (node (lf 14295670917) (lf 106114751783085) (lf 6376104027) (lf 3293443)) (node (lf 1302559) (lf 1423205656064000028) (lf 9371950412022486253726) (lf 3277149)) (node (lf 55528357404707) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 125354795368476)))) (node (node (node (node (lf 2483134469) (lf 12886310956) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 876621) (lf 16040943843)) (node (node (lf 1140957193) (lf 14228774996) (lf 1140957193) (lf 1140957193)) (lf 270242368941539364) (lf 14430134419) (lf 17114816731)) (node (lf 1253401) (lf 101716973740197) (lf 68725987057749) (lf 3326235)) (node (lf 8191210140627843104918) (lf 141300197695665) (lf 1859683) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 14228553812) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 6241787981) (lf 1957999)) (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 52232641470487) (lf 139105000063196)) (node (lf 50031738724379) (lf 864792845361676440) (lf 123709890928845) (lf 3277117)) (node (lf 106113677893785) (lf 55531042054213) (lf 6778798148) (lf 92369177608216))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 128105521225897) (lf 647239) (lf 1007715)) (node (lf 12147990675) (lf 16040452263) (lf 123709622509721) (lf 141304359002305)) (node (lf 270233571774644236) (lf 855786745484361882) (lf 53332690001951) (lf 3195211)) (node (lf 11208532131) (lf 125908377182341) (lf 61029808136231) (lf 92369446043676))) (node (node (node (lf 918828892453707908) (lf 1695939) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 123709085556937) (lf 1728691)) (node (lf 954862087519223940) (lf 106114751766673) (lf 14967087323) (lf 3211529)) (node (lf 6375612447) (lf 1432179320012783646) (lf 53332622934096) (lf 3277151)) (node (lf 55528357404677) (lf 43985364631620) (lf 128108608659625) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p2482207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9440a08a2b0dc6233c50983c90fba011401781f10f7622344578309045e08ac4fc832f02460df40d580870ffa1c2c38680df0dd21bb400b87050dd6082c03680051066123c065834b0545050645783390fba0c24117822b008a00fc4fc832f06fa021c38686ed0dd61d7c002848f0196050433585a3084928ae34a888d1162262c51881f104a2089c12b803d11d2226c3dd86970cea19b45168a2f08a2105c20e8a3714560fdc09885f3075e0b543284a3787e2276446c4a2f8d2a2234458898b146223a444d86c10a1e113c20b8a33118e0fc45174a31889611243604a2d940e1a540f889bb04a2089c474889b111a22c44c58697146223ec07388cf0ffa14845168a35918e28ce24584aa945b1a5412388b1145928c634a82271376091c474889b116228b45154a2f84662362516c6970d2a19d4336860707e217ec32882d505c20e9a515c6950fba07c44dd88d5118e1704333810d02460cbc0d08379075126ee503869511d2226c44688b1131619d431683d30b9a17542fe81f1043e2364419894f85da2762474c8e90d2a2234458898b137623543168a070f7621e437188cf08ea28a440c8a2b03e2087c41982ed04ae012c3ee8339129d28ae51488190cf219d42ea832507720ce4202804b0fb928a633c8a27843225ba512c4530ba923a634a888d1162262c4dd88d50c5a281c34b86750d82279c474844f119e1ff42ea82191032289450687dd067221e2512c7bb111a253c50687dc929f19e44a74a2388ea161a4ddc695077e1a6c43183090d1212b4257866513751d863b0842494430cdc43c4a1f891612a250ec5a10b7d286e2bd812294330efc2e24a17844e094250ac5211421284e2e18665095928461df84ae941f23a43604a0d83562822505c3b9095d28260258128940f1a54425498d8bfe173a47dc8fb039613a44c64a058c661b02501c6e310f1270e34a888d1162262c34b8677138528061ee85d493ff07e412b47638eee1bd621286f50ec527f641989fb80f20ae24fcc309020a042400286eb0dda1c3404389f7845e0dec19649f5911a22c44c581290096226c09181010cee19b443c810d118e27d428785450a96233c4fb88bc93eb2234458898b0cee19b436086e3119e27d445e852113ef12ac2c186650ab213541f383f111b208cc2f249f58cee0f4426c84b893e70b5c0f3829493e3012c09249ef87b6174a358c6b113db197c2e049eb850e0ada4f4c4750805279e36086bb0d2e23ea4f2c5af0d0e0fc42fe85f693c708cc19649e1821a231a4efc5ff04c927762e089db8cbe1ab24ecc23304a1275e119825293ab033c282814e93a70ce44e8c313064906ce054825104ae0b24043870b0dd21c843b481b3009611f23a3c7110f1a1d1a4e7c191139b02f404d49cb87ba12e24e4c5af07ae17f42e949c784360f7c2e949c5893212e202bc05707b210624e1c8ff07a212e24e0c0bd05aa026a4dfc6ab137b1984255475d8dd21d7421249bb8cd6129c2df49b98b4217024dbc47b0cb926d624584c49367100405283fe9363122426749af85ba09aa4b6c33712d926b61eb85cc93571b7c49449a987e213524d3c5b30b9d26963af8424934718541ad49a187160e3404d499f8d361a84372499d8dba266e2b486850da9266633b84ce932f147c257499585060d9a4c9c69b0d42236a37dc6fb0ecd25961c089649323062c4c0c36306ce063c4c0498f85ea026a478c32501be23c24c6c47f0b39262e34b8699087126261c383890135261e13581df04d9261628f858693070a0c159498185b2026a4bfc5af0b9925f610f897b8c5e173a4bcc20b064925de228844f0d7125d61f8868709a125ce34786ae92e319b41b1496f866e0c924b6c2fb042209b24b5c3d70ba525a611d826292cf005c1d883b3083125961c1809a92c70b4c0c7809a92c3149c4afc36f0d65257617c809a92b70294051865c91bb0cec46e4959840e0c924abc38506c525561b7836910c1254e18a832492a31aec360869711fd24f62d9893c929f0c9406d8922929b1a14267471b8f2e1c6a4a5c2fb04220cdc1314949906e03bc4364947891212b24a2c62f0d75250e29084ae92830cec19e88369103220400b493f8f5e227c04d493d81ba005a49dc48b0959213e42787a3002d24e636e8870926f0ce419d8804926b180c19d821904d124ce33e85d29263065c0a7492f8c8a1904496c087084a1c343cb875e9257153c35e49298d2a1aea493c49709a1249619280e311e1064e2d785ff0be503560c980d50231248e1078223002d248624b84ce923f08cc2f1491d892e132a48dc52d0d5d246601e8126922f021c028870b0f2a1bf248ac5e30cce0cc2489c073057124463ad8713810e1bec389490f8a4e160a486c1e70489242e0de81cd013524261dc84ac920f0ae415a81e10529241619b83a69207059c0b08069027a04ec378c005010e1bac3cb870c8ddf001437886ee9203127426a48ff8a72152c21c48fd89aa040419748fb8a6a151421c48f9811602341c748f7800a109437787930ec123d634786ac91e7044419747398e161e5439c48f1840e085c00b4435886a005a477c70d11db1bb4375822b000923ae08684c691d314f42a8843891cf08dc32285e291cb1314334832e91c711cc292858691c314542ad858291bf0f5c25c48dd864a036c0758207002d) (ReplayFast.packedGroup 6 0x11a42bb457388d215ca1fbc3b307ed0fce1d983f287eb0ecc1fa411b806e046a527c2db149d1ad634a86b4946f00d451b49d582da275206ac03701a929f64c486e10ad61b5c53e8598958f16842f14ac5937a1aba561c6e10ad2165a560c68707e217c255fc48b157b04342624a1d87e22872388c711010d2aee01082529573123c3354ab7821a0cc2531c5ff14c52ad62de84ac8dd71bac0024ab3877e1002558c60708392abe14282b2955b05fc2bf4aab8c7e178a399c51f0d551bee11c84250df61cca372c5790dc92aa63478aa692c702f44b14aa78a3e1aba552c5b303dd2a8e33385c09543122c5014a9f8896030a54ec101044e0cc254dc28306c12a663518360952f1a2c3554151819e054254ac50309fe1b523d1c8550f452a4e35186190c3a2a4c36941eb83d607a43404a938ce60d82548c3850dad2a3e24684aa91df23bc0434a8d8b661752545c63f0ca91c86390808695131ec42ac84cc950f08ac0ee41b1810e06c4390c70b0f2a1c82542c08d01160e4a541c95110b109861308414950319243694a7f86f20cba53ec46d0c7e196a269c46908ca166a266c4cd0ce2134a53dc227065929e62fe85cc94ef0ba4178874786fe1d1c04347118f1a1c421b2c34307490d7e1b2867906bd29d622a855294e7140c282836287cb0ec41f24a7186f20eaa537c385075529b60d083aa94d70cf41d74a699312026c17b83aa93331a142b484dd13321b52533c50f137d299610a8a638b5e174a2e8c2150b5e1742530c50109fe132a52fc37913c5297633b86d092bb0c044ae4a5b87d2295a36cc05901851b5e36c866d0dad296633084a894af122c2634a5588ea1972529c101099d1e8e3d1809a94a304042ac84ce949f18841484a4d840a0a0c1584a4b850607ba524c4910ab6130a373c7950dce00123a8c7930ea1291e0d08586948b04340924a4380be09aa520c4750cb528fe28f89be947b041409247018f261c0251dc6830b6e1a022bac4d109a612742ba4a3985f60e9a51bc0b7004a04bc0314a358d1e28be29386ae8ecf1d9c2124a2d8ce212e2515c5390a1911de23b8402944304040914a1d80be1062507c3c1140e17942f082350c8223da503c5a70b5223da501c51f0955262e01e898a93fb042408286f093eb0efc50e49e78096270e23a84049377156426a498b844e09524a8c10d065d23fe1f485e48e730bfc17b809a85e70bcc39c808691e306ac2c346b5828222f450380ef0fba03d43fe833f0d6a226c47888ff103123c63dd888d11e11ad60a088bd067e1ad444687bb1386138c46781ab13ea2064478c8f110f124960d58923821a048a47fca0d1406233a474c33f0d6a1a54458888d028222f44c587bb0cea0f742ea884b01c6248a386c70d010d0cfe34a884b11d21f7419f888d028222f434d88630f76038c07b801703a621e44788819115e04a401f88fa91e319e419b892491d31a544258695028203bc45e433f8d2a050445e833f0fba1d7e077884a867f1a5443c86950d2e1a6434d888d1162262c0a088bd11fe0cfc47488cf12a21a5444688b11316050445e869711fe06843af84d7067e1a6422583a90b3206742bb48e9834222c444681ab0ffa21e450783a908b205d40ca88dd819e054a19fc695067e2064510884a8ebf19dc3af433f848e1a544588697111a050445e88ff13160cfc3ee88dd08a2254246ec677026612e23afc59d088e12e219fc11f03421a544588697111a050445e88ff13161a6c34c867712a228c422c863308a212e43af87fd01ea03840ba833f02a6022c04a81950dd11d7e0d088b1035621e446784d70b3215dc0458095033a1ba618183aa82831a540a088788877065c0a94259810e1da43ca870a82831a54474889b140e19e40a08819066e28a419288d503e20964300875e84b31a5434d8a070282206433c8337064a28a446a888d0f7623c43fe81f10dd2096445886970cea19b421d82f90ca217cc3afc9b911b110ee34a869b140e050440c8679066e0c9451488d5111a1eec47887fd03e223743ee86e904b209ac1d7803d034204a212cc25908751ba63718705119d10ee19b83af120a063c16e8392869b14842554141940e1a544dd88d5111a22c44c5843b0d36218c45786970d1219e4374832506721f741a6814103f607f441986330ebe07d43fe88fb0356233c37189e691f704a4091804513f11d7e31989fb073e283a0a0c257028209421a6ca070d2a26ec46a86790dd20c9419c87dd111a22c44c5869b10c622bc34b82e30ebe233c1a687fd145e1ad417689fc869b06ac4a181290792093c1a6475f91622234371875e8dd3281c19186e88ebf28b44f3434d861206ac2908129024612ac12680a313f2199419681dd06920d340b046e9940e1a544dd88d50dd207c43dd888d0cf200bc47d86e3119e0bb44198979002e037c3af48fb8d2a23a444d89bb0dd20b8c12384a5111a22c44c5869b0d321a5c33b866d074e0ebc0c78a2f0ffa28ac47d812b0262233c2ba84cf0a4228d2517c8b1111a283c516c63305da20ca515c02f01f6004411286330d82279c22b81d1011a241a374c1f10d2a26ec46a8a07111a22c44c5843b0d36218c344825704a2050451586e3119e1ba4073875f8ffa1c1629086ed895619942e046e98d2a26ec46a81f1140e1a2434d8863111a22c44c5843b04ae)) (q (ReplayFast.packedGroup 6 0xd641748003950e000c3b981d788e61972001c2e90006198c32b82cd05960cb2001c77b05d22ce4001848b091e158c1148b53007e2ce43b3875d0e9a075a114c22f04a9075e3a1871f16721be4114825504a2012c0fa83cd1286050c0eb400385d22ce42568b5100062aec2d6866b061e1bbc3b08a878c86195a2d6c2e9150e16b255dc03f0042095a543c2290b7b0764128400385d2000c188866b0b5b16b430786568b5b0ba43b0865705d2191416585ad0b7a094238dc8af0dbe21a21accb390e1a0d6433086910c2b2d443b943598e221dfc38680870e9a1cec5a38b4306122d1c38d8b390c2a1994245856316a61dcc543803f024a04a40d5814306b209d430983770caa0d542be832b157612ba1acc35906b60ddc19582ed04a92a1e38d8b390dd609dc5438a0d079a250a543c14303ae2a1a5a9c4730a3a15fa30ac71b16720d343358b5102861dcc307861506b2195c17683769687000c000831116852d46255844109592d3e0228129169b02a4053865c8a33123409f8519169213f258ec6870bfa2c725a5c62f0d7d2d0e59c870d0dee2d143758759009627c423a84050806123c08383bb07de2d0c3354b49891a13dc2554b4796722ad2056c1af0159075e18781f303ae0ddc1ac4b45810e1c343a686eb091e12ac256844107991c8639081b49687169c3b940ad808a0bc423d80ac956b2ad4334830f062212b41e486ea956b2d040fa81fd0dd6123c55a866a96832cec2e283c50ee52cfe405800b002a004c3c24b3d819e03f259dc5a30b812ce62468511095529e61e98a78966f1704128859f044e17ca59ac6970c4e1afa43ec00b10f92cce59588c2966314642554b2f867e1af2572c86b15c92cb62fd88a89657122c1a64ad980162b62594c62d0c4e2bce41e8af2964f07ec2e04b258c32193a591c22313dd2c8610f8324963f17c42fb82df0ca12c761f885af13ca17c416f8651048218640ef85ce96370bb452a4b1985aa193a58bc5110a3a1d9a58ac63f0cad2c4e236859896230f9c1ff4b0f8dee1d641f64b0d84662c2e2d085e49613043455f8a1b09552b6e0058ada960f11b432e4b05808a06bc0944b038096095a580c129024601144fe4aff84e616a40ee4afd807e094a57dc48f15f304140654af785d6019c1514ae180162b8257ac48f09552bce00a801300161fa2572c0150026002c40348658d7a1a6436086330c5621ac572801510c92bc655f885895bb215456e4aef862a208256ecae515b92bb61e0840495d701140944ae988e624b2573c4cd099e00ec24e849f002a0ed2572c6bd0d821a5c34c863300152b8e0ba80df02a52b8600980150f012b7e0f8832495bb1af436086970d3218cc56dc0150026213a56cc01500261e4a56bc04b13d121f600a887c95ab01a41e0804303f2008a569c22f045627f2568c3c1095d2b3e176865c959b27f411782e504a92b2e11581f304a5244622f891107dd2b262e985cf08a20f82515c08b06051bc645186f08e971d2c37849eb85f60cf41d249a585062a6400a49918d4a14324b8c4cd099e1a1c1fa490d86360c64219488d8d420d82445c6a112ad220e17b82ff110522262d1866a910f19cc4b848858b4a19aa441c965013605141af48818d661ab428d852f0d161d822fcc5050d4a17e443fc31906cd17e6352843310fe0c6c1b345f58bea19bc2fc487f829610ca43ec0130f3521ee13f82830eea026a03ec02d00f921960098806836705f40d947b38122264200bc7b3002d20863dc88208f931e643e448078f4a201a3f4c7a10fd11e6e3d788808f2f1ec43cb47958f6e1e523c9c79b0f251e363da878c8f0f1eec3c347858f3a1e123c0c79f0f011de63d4877890731a644f544398f5a10e23a5c7ab0e950ece01d83b28f4f00e448643f788ce0fda1f9c46707e50fd623383f48eeb1eb43ba43ef88be0fba1f6c45f07d90fae22f83ea88731e9c21c4015802a10e2005c00b0871004e0098438802f221400b48219116005a3e4c7c9002d201e43280168fd320e400b47979106005a3cac889002d1e4e3f480168f1b221c00b4787911a005a3c2c807002d1e0641080168ef321ec00b477590fe005a3a5c87d002d10ce219801687670ecc00b43b5876a005a214c429002d0ec61d88016876f0edc00b46f98e961be23a4c74b0e911d0e3a587428e6f1d2c39b472d8e961cb238fc74b0e3d1c263a587088e071d2c38144258f021092002c78100091bce3c686f28edf1e343b747538f1a1d4a2d6c7930b5912563c984948e631e4c39847298f261ca238bc7930e2d1d663c987588ee71e5c4d246eb8f2e1baa3a7c7970e9d021e3ca80868ecb1e543c3470f8f2a1de22d6c7850b5912563b984948e171dd424a44258eca1092043c70b010d1bde3878086800b1bdc00246f38de6001237cc6f90009283e1dd8a0e836711740d9490386d2240a4c8c097132124f61db893c8ba317fc2e849eb893228aa02bc4e700ad273e31589ea926b017c49a464788c6191a2b1c4610ac51586230856088fb117423e49c188d627024bcc469139d121618a897887c30ec41f04061806a0182031c03500c511962328484890f1194243448388ca120a08ec0370239046601b8118921b0b5c48642438072090a327c46b0c9d090601c8240848b00e412244a3876a128a1f1c3b107c5194623586508aef) (ReplayFast.packedGroup 6 0x2e541d58109020a04341bc86f70e22125438e8143110916ae582865d0afa16aa5dac2e9172a04243904bb3820621b25cfc0f11707037c3cd4103968607740818b8295730c4455c4b9185960b04128491b8d1e0db448d4a7185c629c2543c5a30b7d27de18489f6884327c40bd8a0882f31084543410382f22e5c34786ab0a52145c28f86ad06da040c3b9875d173e2e443ab87230ed61e243a681b5010605fc0bd89b513e204941f5847d007e195432e83cd0c8e09342568baf8cca17925d3c25711571b9c4554a8786120df453e476985d22a1a0bccb970d1e1aac29485170a3e1ab41b68103172205e417182e907561c841bc876897271d842d286ee97072d0c0ee868f0d5a1aac29485170a3e21c41b687e710d2040c5c880df01e2201c0e98b9305d21c840bd817f10f227c44da886710de15a45c141dd83ba215c5a18baf174d2ec60848122975f26fc28f885b0dc2218a5d3c1dd10992d9e1928317062a2d9a0eecb4303ba1f445d387c6975b0f240fe8a12975716cc5b04ba983a62d825d3c68f0d56147c3ea86e10fb907765a181dd107e20dc34786ab0a3e2e9642186e110951c2e18489e283bb2d0c0ee870a97470c5c18a879a97430b8c32b4b9b834e0424093422985d208a2385c86d113a1a3c355870b17422e3e34786ab06122c142918513171e2e6c094470b8e162e8645a86e111791c2e2118309113a2c142d581a70afa195432e86430c1e1c4c3358b95020a04343854b95824a093419845ab88460c2444e812302522e54082810d021200fc2d58a7d0cd60dec389870a8ec71d8c2984b9b834e15f449682e90cb92e56094803f17292e661278a3c972b227447d41dd8d1e07743564b8f808a00fc53e837d06f624b25c2c7f501be03c400b4b5b8096100a081c68f0d56145c5cb8b7d171e040a4fcc30914fa0df437789f883bb1a3c5be8b951732077413b8b5a96fb14a43554b5b86da1a3c3558b970a2e2e445ad8b7d0cba2e4c3b98b850ed6012c23e4b9185e202a432e4b7d972e2d6c0bccb970cae2e4c5c88613061e05f40bc835a96b70ba4390817d0ed305ec092824d066509de347873283bb1a3c355851f0a2e14a45cb85bb020704a4022803f1412040c21287730eba1e3c3ab876b0e9a11f41e686550cba12b449d82e9049a19941f585e50c8d040e094804502462824081830f0b5609dc30b86430302021c3b4847d0cba093c12681dc830306140c0835a820704a4022803f0246282408182e9168a2df40c281810dce1d343b483cd08fa12b432a866916b52e665cd8b9906da1a3c355851f0a2e14a45cb8b9f93462e4c17482f10e4205ec0bc89f1024a00fc12785c116761714333866501961c6a5ceca09025212bc01f83cc97372e3c5ccc68f0d56147c46486e111a92e3e34786ab0a3e145c2948b8f172f11742318654971f2e3c4d1c5a513452e4e32e865701522e440bd817913e2049423e803f17252e561b5881f06da1f9c06f80f1100e0c54105834506492e4e3b686ef0622123c0654b91836a1c8439186430ee52e3e5048123025200fc022810305d2093c2e08b3b0b8a19944968b7d0e35040e32e865708fa1db43b587690dde1dcc0818643010d2e362d785fd0b9d2d0e0018b42970713742cb4b6b893a1a025a1cb43102e2dac4064b43902e201436f881893531a1c4d440858c821782001cb83010a000c4304aed95861bbc4ffc03f13fd2b0e0f9822b04a129f61968ad3065d22ae393820280071f6c5c0800286b30c2419740038fb622ec00182f105d20b8c43b88db11560d641d588cd06f20c241968951065e09344628ad3158615a426e8599113211b4576400391761f6c46d8003119a21dc3ed88ab11760c2453e89f7168529f63dc88ad013a011453e8989024a026c1d5810d05aa23142b486d696872d0c04387690cba11b423e85990b3a0fe42b484ee94d329f453440039672000a5c5c5690b312b8e2b58567013601cc5714b89807e07f412b4b878cc21a443498b510ecd2e1612b81d504a927e618486f713f208bc1984b83810a1f6c45d88611702236c43b88ab0dc2233459c8b8305d2000e455800317072c141ac4b8182120c245bfc37d065d2df6081812296f71e2432342598cae1974165825908f92de645680150016004c4104085810a2cbc5bbcb77117921f644f887c96ef1b7c4364085810a2daa5bac6970d322b925b9c2eb04ad2dc602281a902512dbe17183aa90cb219440f4b6d86860eba5b5c1410d792da6176881e810b021442686df10c52d9e078884e96c706140914085810a2d8a0d6c1ad0b0d2d9610589fb00292d8e3ee86df0f8d006e128801b04a92d8606f80f10f912d7e37586ef0e1a190c3b04b5d9056087c4644b5b8c260d6a5acc04b04a52d5e2d485e496ab15742c14085810a2c1449c4085810a24e649c8b538dbe1b8c4674939927221e25a3c45d08c6196a5a1c65d0b5b10fc21e84ae84e70ed41db8680810b2ce42d68085034e28240918129030a061c0818181007e160c290851d04e6197c3308691095a1d9c3ae86f90e9a0f344d1c1f50b8109ce4d1866906b60d54139876704ea09dc1bb80050e8109ce3a186f904e60dda4d1c4ad0e36221418786ef0dce1cf43a683cd167607ec1bb8357049e184c32b4885934619aa38dc7670eba1be43a6830f110a0f322d6cb390e36))) (q (q (ReplayFast.packedGroup 6 0x22be457892c8fdb1fb449649a58632269251ac36d14692e7e1748bdc96cf0dac5b34aff8bfa3052187c30f15fd2bee1868afa955f18a45574933863224ca53cc5af14f11ece04587b296c303d45cf4ae181ce2d82412c82515c12b6e42a8ada987300e461c4bf986262fe203ec45300f90fde01d83f687eb00ec1fa4aaf841a2aba634c8b1001631a2042c48d091e1be43ad876707d602125fac045007e2fd263bc6930cd531d61438366817702ec0304c738c561aea638c47507fd31be1198bfa98db022c02c8c6b823a04d2634c8b1002a004c3c34c6787020d9c0f0829098cb0fa45e1cbc3098d30ee1808c3a8817135420584ce8b9b180c2e64c6385ce195a070c0f301c21fa2589c5ff1625318631386ba87e700ec1f94c339866018c13440538602014c1364c5f874e0ea417c8c1698bb00240128be1006209b42e982d10b5e091262dc5b7047a17ca62cc5a111fd315e1de83c311ed315601883e098a7040452b4c458fee03c46224c518c8209d430b4c4f875e0e9c1c38c16988f10b46234c4d840e085c1da4c4b8356149c2c34baf975e131a624c21b04d9256618a8958988f10dc2aa4c458f1a037c3fb4c318d3630c2621c50f0d79310660b83a4987f12e407183b0987b11ac23486d0987701741364c398bd60fd261bc02907c930d62968a329867099405c826898630c4c1b14ad98fde2b624e6c18b139930be431836d0ff90b7616c82dd03dd30b631789aa96d71a7c3428b6a94bb119c234846b0d0a297426a4a2588b22892615c20f12a530a64f189510fb124062198797076600dc3428900984f005461344a18942033c2864c278026002c21c831d04e530966008330984712b433285be9727168c5c94c1f8d06307a5f6c51b17d93086373874d0795307e32683870da5099e1138266983b0b0415e85e2982f070460b4c1b877224ea60cc6610989305e0db809a982b16bc4f2876f15812d9e1b788350fca0cdc10c8b6682af055c0914c138342048a5dbc4ff152a2edc3684c11814a02842c24c0f975e130a606c9e30466199c2f14c0b8cc62542604c1a10759301e1f484c8980b1dec2b04c03835e049a477c22f11dd3006125812497ff066c08c4bfd83e2174a5fdc10d07d22fca5fcc315062e213a5fbc51f0b052fd6489870c97e70cc45f8c669098d296e0868a5a97df244c1984bed8d1a1aba5f5c55f0ab624b25f4c65f0b7d2f9e5eb85be97cb143c2554be38d161ab25f0c025005e09a2487c1ab121d2f7e28789f897bb191432d4bdb87d2100a5ecc50f0d5d2f5e32f86aa97ab11d42c24bd389a2132c0cd8bd1819a04625e7c3e90bcd2f361088324806700cc2e64bcb8916130a5e4c255007a04d25e3c497097129462e1803d14a12f1608084cc978719942f04bc18b6a1a02574c47b15d12efe08689510cd213125dec3e709912eee3348a7c806700cc1f04bb98d3214e435e4add95ba20725dbc3870c9d2ed60e08bb386020eba5d5c233156d2ea61768b02972b038c07b884e971f239c4fe4b8b889e175a5a7c8550c4e18b456d4b138b5e17da578c2dd05be1b4a571c48b091e1794562c6eb0eae0faa54dc31915352ad618d814706c529a60cc811894bf08444e84a51877210524fcc12314a2160a0c6c18d02310f8e25c803107c5261601f8128929f124424988f692670a3c0f7492f83f6253a489c30b061a1baa44ec3cb0e9e1bfa429c10d06651f3633b84ca8f5f192c3694799895e2ce41dd892c8eef012c11989d715960cc412a81f905d627f23b7c2df04811cde2df871f8cca12a238ec21f12662c82354c2230f01183e3f080df0f0106063fc80f1030116f63f580f10ef116ae23d81af130914c6307866a89f31b845c544238cba195c23d8473125d10861be837b0ded093625083170d01077628b876683031fe406f87948207040c3e281dd16860604126441f8a5a2b12126c24d10ad09be17f8912849b214c35686b30cc61a2c34688630a3e14a442d8425049a1e3c2cc846d0caa197431f82e90dae297c32341818206215c0ee8b430302198435484aa83031f1442b818104de207213cc5a3164d09be17686ab0cba147c236885b0b32218c126c5590ad22bc20c0c7c510ae06043f2852d0d55060614b815506e21cfc3a0876f0e662df442986ab0a2e10943b48b4f0e221084084847d024a048c32e824d02fa0cca081cb43020623d20a1c3a9075e0bfc4c44103968607740818837107a1e841b5881b06860ea41d782ff1312212a081cb4303ba040c3e388f502861f420bcc17b030e160a0a1c68f06d61f045be89f706120db43de87cd0d562ea439985170faa05e4197832d044e09bc3b3871f0e6e09e41ad8181028509be3e7879902f20c2420f826f013a0bc453487dc883f0c240c081110c261f743e986550ad22c4a137c7bd0f9a1c44386871d156a1f5c10f8bab16c20c540f7826f06b6050e063814282f31f3c3cc837907561f7417182ff14d1040e0ee8b4302062ecc44f87af0d1e1ab41b5882717020c241b687f10d5622742d588b5169e05e420f865d08da10fc2cc876309f219ac211872105762b8c45e44238252048c01f810513f22b4c2de441f85c62ed41d5812906f200fc53e4179969e108c20f87690a621ddc38881790212221601f81248b571a3c356830906da1aac44e8513160a2e3c3b485ab05c6) (ReplayFast.packedGroup 6 0x33360058013002a1e32665c647000a1e3a5a3c7df168e1ffa664c3790c7e156436b405b80b6026a663c00d000e003c4034cc58c4e1752661c54b1971330665b85d2997f152c65ec53918d132ee24f86808f2f002c00980150f2d32e6009800b002a005a013c9e500720fc42fe85af093a127c1da887d07b629e422585d3004e105a65bc3df07ba32d621c8cb3802600541d84cb1802600540058794995f1b7c4954c998b661a0264ac3dd0c62175a638c5410d79319e00a877898bf24442004c4f806e00ec2684c41867e24aa613c8b50a921fc260bc8cf0a921ff25ffc6bd0c5614f443e4b6589fe1b425a3c53d0c562cfa573c185024d2a460ef824094bb152c5724a4d8ab22f52500cbff099527362c384f70ac5202e24b880a811f023c52642af811e0aba0eec08f03b92576047895c9343023c64a42dd811e0b724cac08f189d263e0478c409313023c4e64981811e317a4b7c08f184d25960478c168287023c0a14963811e2d92005c08f0015004e04780128e73023c39c490b811e2b9a441c08f1105005604780149163023c4b148ad811e2682452c08f131115d604785749143023c485489f811e2602435c08f12c9026e047809a90ab00c425c483d85c609b2405c4d911bd1fbe05b80608f9f153c29c854b15b1023e047886a8eeb0fa4638446b8772105a047c775011e22c2234c48b012f2f9435e408f86f2025c456846b08d2280442a83090d2a263c34288a112a2023a0d6c47b0359023e04787ce8eeb22c404b88ad08d211ac4ca472b8df21d6a047c83d011e21fc06d80eb0ee9134e08c84d4812f202c26988a50e56227c458886b011e1fbc51a8855012e19cc41e833713a2038c64c888c90171cac44f80f51079134e395889f116221ac370880b0f9e1394269480b916221ac5488855061211a423586d706f2254419788a102022972395c8b110d6202c458886b0d0a2284245872b10aa2a443708a031149202e04b872b90d6246c3f7883d011e0cdc06f80f112b21dd2233c313164110c6189896e885f00143958200811f023c405406380c6098a213c3e90985023e435808f107a109c189888b1161109e41e8467048e10bc218842710aa1a3c633836d15b21aac28780f5113e1ccc5a388a498cf215447a8466968f0714073810291bb14bc3594097886210bc2138adb08d211ac5a383850db5023e217809711ba023c41e487b821a27c23d6c8ef0661023e1a3842718ce023c5a388b0811f10bc04b808f019e053a04cc52d137d023e435831306c2119c12387ad0132025c0478ab501ea227c078816910f60c0c1d589bf0a3e229437088b09933026421881e119320a42633c86b070a22c2233c42f086211a4213846b115a21ac2338adb140222c261ec39913a122a6633836288cf22b44358309195e278c19688a911621b7c2338c3c995f11a42358379132a22c2656c50f146532ae0d58582995304cc1924ca58d361afa650c701009d079e0f38240993708cc1994b2d842600ac15c44678cda19d4233846b044e08cc5964bf597ea049264cc20b043a1dd2269c1cb09a52a46234846b1521324e1868105066130f63418c3c949b154429e801494030e144cac6df0dad263e36f8c3c90ff0cdc4ac42af976a259462f420588ea19520eec1dd194a292c18c8c99195107760078009132a0a0c1578a0103ba220c15881f10416324a0eec1dd001e0a0c1578cab10fe29344b18c9b040a263c15b814519412936526880490ff32ac14182af06be051443f4cab848e326e18c88371933082c434c86906492696168824290ff263c40241dd855e0a0c0078009132a005443f8145131e07746528804860b07c44dc41dd855e0a0c0078ca904160ac444183190506003c0048995002a16e4654820b03de089c4d282af05620b8c43f8145131e04dc1bc860d1402326464d81d310e621b4182809d04a207f40ee486981ce0d120eec86901ce1f1c57d89bf17761be45a881dc9953329441b4ca787921712182c2b103de0b441824ca586320a0c157800f11060ac4105888d1095288651084d4994708bc3234ca188aa05d264fc48b11d53276333832c8ca30b543284c9b9936003c004899505060abc43b8c95056e082c41b4c9b801e00244ca8283055e220c15a82b1041632544244c9985060c6407a884b111a20da157c00f0012265403c82af1349292e11e8a4a931f003c52682fd131d325e15881f10b81324e42389b91089280610682dd056d0e46106863114010b763148c92855f0a0c0078009132a0c6403c8073002a25944d085b910fe1a8c0ca839105ba0b841578624992b18cc3158014992718c400a4c918d76115435e4477809211da647c62f0d321afa4cac1490d4a24344ca4c8d8742040a583c3b9160e116a446c38511190e061c0835e991712242554c8986d61ab2643c3030749321613e82b099070fd426a4c81851e21fa63fc3bf184531f60228126851b0e04146836090ff1a8c43f4c7b84fe0ac263cc6a502920d8a60ac6d70d0a15ca54cc61d15312fae29186b294970c642db820514952f7624b8bd2976f01146014b5f808e11da574c69f15d124ce2dc8932968f1a8434e869f15b518f601c803b0be918de31b842d0c7909665a3825888472d1c2114ae38cca2b8a231c46316bd2ba621b8bb688bb1174574446188c22faa28cc6930a31)) (q (ReplayFast.packedGroup 6 0xa3c1b04dd38d821af434c89a0994b329441b4453819e03442294ca5805e07c425280ef0642038c07a8dd30f8e201c3f38805041e082c0f08873103e2da46528ddb0c2621326edc50f0fce1e942fc8d0d0d121a6c43b8dd786de1aba652c02f01c6201c10581f10642083c0f0881f10e603d46eb884d1bb621dc652869b1a1a377621584370c71376e3f3836f13b9375e0f880ef1ba603d43f3802f01c6201c107820b103e20145b48873094a375a309c3690c25375e1b488050f8e184e4dc8b030cba0a7c151827100d2195c3098dd70b89376649c86bc9baf10f43b2c3cb0e9a1d943234dd58d4634326e9c0e319e5374624589b50986043c3954dcf898a130c088845e861f0bb41874dcd90e6207c0fd88049b97088c10783b49b9307ec5814dc79392083c11183b29b8b21dc40f8dc3909a2b9e1b588f482fb05f45734dc189ee13125ffcd2917fe1aea6dfc10d118934ae3148d2a9b7b09fc3274dbb8ab213224ddc9bb17a9273e22a863a844307746478221139e1e1a6dcc0f101be1e1a6dbc90700e6026a307c0f10c1d36d612f817284b3197463f8c230b5a09626d9c2dd0ba936c6334832c84b309641e4847d065a244c3b54daf975a2eec25547838f0615826d6c235085d36ae5eb85c09b532e4c3b081070eb20fb452b4da7916202dc135440b89aa102c1fa451d8a3a34ba6abcd57164d0e3e0c7838e9b4b15bc36a4da3861a0c2c47b446b807a11aa4bfc9770c5a25fa6d0c99d0d79367e244834c9ad71b4c35e8a951907324435d861916c50b6e31082db0c9d2d8e21c8b62933b26743428c91152a15525b1c0131ad50c3e0fd8250845b07cc116830e956b1fec2a388cc933307c4581401f858a007a498c17d16c5128e2b4866d0cee266464142a18a0e24c2036c6a118f22ad436983610946293c0f68680803f0a8414f801f00d9367616686569b1f14a43594d4d8d1a353211dc23b03dd31d63518d8e88a71a8c63a402d88a600b2019c0330b9d366e42383f11081366600680070f91365e196832f046e08d44fe4d9587ae180c10c85d30cde19d42d98ce69b27177c1994cb590aa12e41e88cb49b2319ec2db8d7a818f031c0914d8f8c3a0d9a6c6c62b1ab9362e18489509b131fcc63787f89b0f14e45794d8589ea32da6c1c0f701c6005a6c0c6a5196d17862d385e097e304345f84d7f83ba2d826bec0e301ee20825f8cbf112a135ee42a8c3e9af303dc3c94d7789ee12442614d75878610026b9c325062a2d8268fc6031a3e25aa6b8c9a10d7d35be07b80e30f9135b606d87929aa3085c6a84cfb8efa1c0402840d781ae33ea6b5c00b002a09ca671cce31591337602d8414878f0f1c257452b8bfe14aa042c48b0109009e24b8026943b180450e4caf8d2a32ba011c3c3004532361238c8c98a31a446284c5d84363172081c24702052d1e22a8b46943b138450e4a658bfe2992647c53d191d0e462d98390961f039c5874cc38a82330a669c68519b92a063428cd292f71a0c54041e785ae079a295c5af12f50596295806b02c935a6489832e9acf03ac6b2c0db1041358e318862915e535862e78ac90c6218a400546fb8b7e2a1c2d286fb1939357e14b8d5d8c7218741898367019e34326adc62d1049319e009800b18cd28162a28a049ab3152469b4d498ff6037c6a44d578cce29f20edc1db0471355608688289aa7012c12a49cf939e1a8c00943e592ee0f92011c06903fe01040114b0f81b22c3a6a8c2071041353e24584269a9b145c3574d01843234026a5cd4b0422081c10b87809a971ffc10e820b0f09269e0b68c8082e7083c4d3408f82e614f404789a1050a0ada6a4cd490ff500b601683e09a9303c44104d398aa234e26a3c485170935163ef87ff03ba037c07887849a870c5c3c04d41922629f269fc31306c12b7635e869b15b934f63a187669a7718cc5724d398c5a1afa69bc69b0d7934d623984629a671d441e54d318d7a324453985549a5f0f142574d2d8a3a11cc2c34d2b8b62173a694c5511a4f18cc35f47838df21e0a692c4410b89348e19d89591a43036c07587869a3f03b449e4d1d81b6005a662c5b11989344e19d8d129a370db43564d1983aa08e268bc33b12b2345606d80eb0f3525064a088371a2725646764c0f87d2303a688c0ef106d34361b08d0d06cd343e245848f022534360ca814e822f045c26649cf8636051c63a801284431a6c5a5853d0aa201dc11089cf00152f1611985e7122a0f9c5e24ac784662b1a4c1c20b1305170e0fe85c29a17006c0274d09841e088c3ca4cc38a72330a4bec5fd0b5e25f2654c313043e32a2683c1a117a91cae39583ec83bf17dc2f881df0edd33e60538cf89a0b0cb4197810f11dd170e1e485c29a0720b41df88229a03088c107878499ff16c43124a5d8a72297267ec185098933ee28484a299f302ac2c24cf7840e085c00b4cf581ca036400b4cf3840e085c4034cf18446083c00b4cef8aa231a202dc03500b533b606d80eb100d33ae105821d002d2c3e07287e888bf117c5874ce98d361aea5e0c6971781339e07180f704e533962a58cce99c700c42e94ccf801600546674ce18c52175266fc5710da92a0634e8a8099bb1a7c2b686da99b71a8455a4cd987be335e11085d499ab071c0dd809a99a71a7c2b686d092f708544bd4cd187a6174a667c0130f91) (ReplayFast.packedGroup 6 0x1a544ae86bd18e2205428788b904b307ec376406790be0da44658379072605dc0ce870f0a1e150445c825900ce06a40b3470f8dc61af42cc86990d2e28c4658419591ae1b8c09781c51ab215241d786bd0d820b4c34c86970d2a0e4c658819508b205d2246c12f091a22e4363882f0e1e0dbc44bc0f50ff11c3e3a686ac8d8f038c2428e20891b0a94097848d0d8e129c61146c78a2e14a43a68379114e1b1c335832f0b4a168c08288f7079212b2363c3090e1d12364b487f9025e2bd41bc87b7146612ac25788c3091219a424683c5077e0f24197832d112e0404113899d102a23641c48685114a25745da805d0d8e102c135499d86f219a419688a704562a5c47b4969854a04bc1bc88a70a5a267440a8969013a36ba4cec52d025e0de44b484ab095e19a41df832d112e089c02e894b1c5525a63db886b1236217a3a6c68f0e1f217c1d1c38511b10a9615287d88173022c05c8c6a854b0a94558882f01b61c3c40a81fb025e0de41d188cb039603bc45c8a13077e225c4cf84e9075e0b8c12b803d026a0404551832e8747036c3878815156220bc15280ef074622e2387c9591c390e8e45381fb04f203ac3ca81d301ce2ce45098bad0ff20f142908af511ed0a961d188d0825f04bc46882a50fb20e8e06d8dd6854b04bc7168e2f11720a940d083a311962ccc25d85918a4204a409189431672160c47883fd0212007421e83cd0e9a1c3c2b143a383421edc450899f0576229c1d382e305f20bdc40a882f130a2b0c580416b8626289a097c5910f6e0a9409783a313021fe471788b912ba06f4465852102d62ccc4df88d70d7a267446c412f9c5e22e415287b7074e25a44b288a10ff2232c290812f105e257c718ce2711ad04be152859112d204bc3ec81a1025200f44a58959048925a61d38e31025e0a944b481551c3538c60978591054a085c103879501be25a604a808d133e0742097c591054a1edc66a82f9025e085c10380db0f2904be07580db025e25a43ca45919c6220bc2c887d91563036c2428e1c8b2338c44178e171c5e22e440a8bad0b760a940d088a702522dc40918a09007a04345698897118638cc509825107720b8c1d38705119613742c88ab09c672eb40d088a703e207d447d89d110bd38c640a8e2f11720a940d088a70f6e38c43ec8e331196228415d81fb14260f2471bc9a3160138ce40a8e310fb207ec14b8e2f11720a940b58e33074e02f418182d511b238d436b88c30ab22afa719ce2f1172389c46b851f1b5538c615287b719aa06fc3fc81cb119605ac7188e33074e0b5446c8e358d0a1b4a719ce2712c2235a718ce2f1172230c24582a5037e1fe40e5834d119538be69e881501c612940b580f701ea03bc3ca87f90fb20c546158485064a234441781e106c2217c0f882ed0c250a960b583a505c60a942528d3d102a38bc18a8c2b090a0c9407a88d1105e03bc0f881e10ff21f641b0861310bd38be0718e209a7b038c4ac8e20854b0ea445c82a511a234f4716c8d10ff2386c06f8d089a7b389c46b852d1236257c42f8467105d0a9645c83a9074a389c46b816b1a7a14b448d885f06260d844af882f054a2742715c95f105d34f61d483a51c4e235c0b588b91a7a267c4654e2981ce040a69ec7f9114e1edc28f87330d1e217c1898363028a257469e88149c4f1b7c46c4dd798563872643c1a50b0523c629088f082d719e40b5885f064a1a246438e19105e1ad464488d6990f004407181811172246c0a088d6933f1b8446c416b8cf20c94351816b0022038c067818106be2c1c1d283a70d36235c45c86890f6e321c13f88a1133d321e2968dd7105d2c1e15282cf052105ae34d86a51c2619e4192802f03e2342470c879511a2081c0f0835f190e05a40b5816d074a0b8c31b8b070b89321e0a780950116062c6434c718dc631c2712cc89105d388e3478d1a9c4303dc3ca4e1f81d60f9420a4db3893212c46d94e1d81d61e5270dc325062a060270cc21d04161e5270bc48503010e061c081749c2b1a7c34e8cb09c271a943518cb09c2312345984acd95962b32707c2dd151936ce33d849b1b660ed2395c1fb13b9130e26284c3020e1caa664c3e9199134f65eb86610d161a342548b270d660f1469e83709c1b21dc7028e0b947e21b2704c51f1421381e650878a9c0b03d441b4c0f8466244223bc23307d2303c47f8a490bce157c33385a90b4e327419882cd021e11da701cdf50ba9380602f860104d126362d7898c9bff07cc0fc88f69b53168c2d08da88877141c21d4cb385d20bc43884115893e0454268447788ee24b4386846f0dd6010c20143d9875e0e9c0e3886a84c30cc419681850225063613084128237033408d412b825603340c643d187b20f4465947af8d3a1eba6fec84906da1f8a6fdc6191a3137e669d881e9a3310e400a800b00260ec41da84b888870a8c22185c48497092c68c42318c8a08c42f34049809237de17882549beb18c43148ae49807011c6014d3b8c5634ea6f9c10d0916131c55f833112a208cc117818908be37c602281249bdf0c245c087ac999304345f88bc3199213226f6c0cf06c536063518d809bd70bc4174892c9bd31d443b64de78d420d8416d86d29bcb2d843f84de38d0e125c34083151af5378635e8ce58a7233926efc0f50f79178632085e08703259413f83809bb7)))) (q (q (q (ReplayFast.packedGroup 6 0x65615a819d00ce0ce43ec88cb066e20544538195063f069c5d8419588ba065215ac19d11961a2c39186aa854b1a3428986aa832b195432e864705e21e243c887730e26148c0d3858683030bb44ff414b80ce0ce40ce88cb032a235c0a587f9146a217c1898180851b22341c286210dad060646587d90ff228d442f874d121d052e152814b1c26060465886ed11b106060c082a50296384c18987b7051a25941d183aa83030a940a58e1306260554033839518f20d84658828f0301052e152806706721f640ce88cb032a235c19b8815114e1edc42f868f170227dc644882f11b238540a582b507560b8c39c831f0c1a117c461868519bd117e0868bb70e261e443238a410cb6117c524845c863f32c458c856f0dad0ad60a5806706721f6446c82a50f6e06844b282b51186043451842b59c2a1a143d786d50ada32c20a5c2a500ce0ce43ec819511ae217c46c8e150d1e3224417830902961edc1bc839512a2230c45288970d0a01cc13782b5063e38643118cba912f217c34787b7072a0e241c38db71c490a9646c8897085606740ca88d71142217c152868f1c490a960ce842b112e2364450842d0296019c03c82a5072a0e1c48342a5829610b444b80791172236415286d691730b6c58c82b4854b0a940338337102a0ce43ec819d1196065446b842b112e2364450885f13ee2e040a587b70ab215c439c83ab13f606840f8821f0b061614468851316761172152c06706721f6444b88d9085a230c0868a3103420eac58c86d70ab22afc15248a1862622341c2888b1bce0b6c0a28c14912f019c19c87d9033a232c0ca88d70ff228d4487885f06261d3646c8559111a0e1416d86d68297019c19c87d9033a232c0ca88d7029610b446c88970d561acc347874d10be0c4c44688a10ff2243c1b78559105e36f436b48a191ae225c07a89bf1171225e0ce889711951c8e39987228297065446b819d1196052c4ab87f91142147c152496986262232450c6ab0d1e22824abc527146a1aac450c85f0e9a2a4c46c414b9962065446b819d1196052c44bc51f0e47149c44b46ed862605244ab414b833a232c0ca88d70d561acc34486610d1e1d3442f831318f20d8c3fc814b06de0d3441788b9153638820cac06706721f6419b8815067e1af435d8c910a1e0654495853d117232c457a860d0c4e18ac468882f05da0c3c5768657045e1e2c323419580ce0ce43ec819d11960cfc35e86bb19220cdc40a87f90e4616ec376885f032a14e46c68cb0832b0674465806706721f6419f86bd0d76324419b88150ff21c8c2dd86ed10be0c4c0d5850f117234c46238379032a18e2391c1ab11a2189c658853911722cac2c846ed8356229c4fb89850dda20bc4a28e3711a11bb60d588a70e461bb44684723835626145c0850f114e189c65882ed0a722b0c2c388b908f61b1a376c98513ee38da0cec067066e20540ce88d70dc625a4417872311a207ec19f8c710d7a22e428786ec8e47067446b86e30e461af4360862d11411c8e2a285351142318465846c793ee1bdc37784a3827a2bea152c0f51171067603383390fb21c8c080810d118606741bc88d90d0a1b842b484a30da906760ce806706721f64391810d11860cdc40a8579054a26744c28aeb114e1b1c53e499d80ce0ce43ec8337102a229c0908b4d04521c82391c2a500ce0cdc40a83390fb2229c4cf8a310e4626744a84a3180ce0ce409187d88e470a940ce8067066e20542bc83390fb2229c3914897912e22e2502c2ed04a11c8e5188331140a020417481b50036244c3914a31859228124cfc2a5033a019c19b88150af20ce43ec88a71186267c36383310592048c502cdf10e411b1e18486c6933f229c197899d866608bc5fa42a580ce0ce43ec8b8110be267415288c2933b019c19c87d913370424091893102fe23920cec067066e205419c87d9114e06743ca88c28f5b06a463e4795821a2dc40d189f1024a00fc3ca84c70cd2124c3d6479587da117c3ab822f17dd06760ce86c790be0a9609788d8834704240d18122833b019c19b881506721f64453836d170227dc5f188dd17da2dc4496412f870a1a84370899a80cf019c4688e2d054a04bc1bc819d0ce6289c363419d80ce38b446882a5025e0de40ce86c7902a30ac4538b710d8e0c94183831714fa00643ca46c796e2229c0f88d09043e031441782ed158627fc128822f11de068c580448d864a19f4671419d80ce234461582a5025e0de43db8a2704320c1c33f83170f2a3174012860307ea2544197832d1186040411384d504c606744ae42bd857a24421c9c2ed13fe355a033c2a5025e0de424688d700ce20bc70b86c711720e4c46586e312d3281445086bd0d7614d43158cb091431a6434b8cb0872706ac2908195914e04a425784ab0b0e00f400e8669014a0cb453e822712962052033c067091a235c597848d1c61019e24688d71c4e123446b833f0a1e0a94033848d11ae04bc1bc8c91032a10dc1c987f91c36153c0f886ed11711c3e33284aa8727143c2bc88a702aa06ac2aa85871a7a11ec40a89851aad065624688d7052e1aec64885bb0c71019e24688d7025e232c371806706261a6c1c18d3719d232444ea853518ea32c2033c8cb025e1edc03388a1070e2362033c48d119606543fc88d70dc60a9409787b7075e0b8c16980670712) (ReplayFast.packedGroup 6 0xc4c44540378d2a1af201ac3ab07520bec1a1400f8a2e2a3a003c0070f41003634c86bc800f02240498091006e24fc07e87a5000e1ee4371833f18e1001e3d280890126024401b893f01ea003c3dd8007001a1e4c1dd830909f21a3c01d87b10112024c0488037127e00e401a87ab001e001c0068c890f02252c097879c89f303f4370803b0f6202240498091006e24fc00784f90aea03bc1d48d990c7b0de44a84575801e0ce419b8d9917561e7227cc0fd00761ec400781a10396248c6cc43bb800e003407e86e10126024404487a317f21a841c2896911160a8436a81318dae1a0c16d412f81de1e546cc403b8112024c0488037127e03f424b84d7118500de3d28007001a003c1dd879301fa071409887b10122022401d80370f0e15a409784cd1196240426e84ab02a6143c0ba829109f10eee07e81310f620eec00384a5001a11360aa80fa877700d401b84df03960ce409a4131801e001c0068131100d0a4622684648263122c25d84a501fa003c003800d02621e4c0e288a71b32043455f84c70ab232b43c386e10b2e16642778411157e1564086800f000e00343c386e10b3211b432a863f0c7a1b5c03383791b2504c62458c3511ae12aa07ec7a1198e003c0068007112e005c46c815501fa19cc33f8bf9146a1ee414881310f610a46007800d000e1e6c01d803709aa1e1c46889ab0ada11542aa413191b2003c003800d002e225c595879a81fb003c003800d002e331c07e833912ae225c3cd88d90a42047c2ba8291109e0c2451a87b9064a04c459c8a33095626f43d8848f09c21ea450a83bb07821ed4680821f133a1e7c13a836906a60de445c83a88523003c003800d002e331c4ab88970f36236429080fd023e15d40498b39146612ac3d88669091e13843d48a1507760f043da89d31a02087c4ce860d052225a43dd499d8f561bd447b871904560982465c03b006e122424588cb0f61255e007800d000e225c3cd801712862362493c51f152d2366003800d001e1e4c07e88a7801e2c3a051c2510146094a44bc7a101de03f60078007001a005c0498091011200ec01b8d99112e1ec407e83070cd20c243d087a30f0e1a1446c893f092e13542ac89270f72243c4534927801e001c0068807111632bc15048d98956280c3d288d78a1e23443dc48a781ea1e4a07ec00f000e003400b88a70f3603f444b87b1007600dc46b87b90a3e2fdc2ac87870d0a322c26a48d7801e001c0068017114e1e6c3d280fd112e235c28788d091af1e942c185590f6200ec0078007006e00343c381410d0a1b7c48084d50da219fc64148d1801e001c0068787074705041d148cb8d0a1352453c7a1001e001c0068807112e1ec42ba84d90f5203f40078d99114e232c3398325066e28243ce48cb892e003c003800d002e00ec01b89ba914f003c003800d002e366444b87b10aea13643d48497007600dc4dd81f1001a1a1c03387b71a0226e43da47b78096275a15ec04b1606275c15e825281fb003c6cc8575000e003400b81ab0f261e8407e80f509e5185634786aa860b087c2d88ce081fb1e840078d9901fa04840828007001a005c3d281a7035e225c3d8857500721eac1fc84d90f362ce4182879d114e18543db89e50f6a2eb40fa88ef14fa27f415f82548c2b1eac4f1823304aa0afc389870d0eb60fac2f286650b4e1852453c0390f56094c1198ad30f6e2eb44f287b4860b00e401a8337114e098c13582190c021ed41828066914f00d401c833716721eac17188a704d207c410c87b51426170432e843d07922e4a453c6010846019a450c021138510e6152842281fb003c6cc8575065e0cc407e84f30f42001c006800f002e06ac3c9800f094a2d8207ec00f000e003400b8d9906f206ac3c987a50342225c3d8857509b21e6c45087b9001e0034003879b0f0e050436f83ab075203f436f809301120cdc21c8302914306bc3d581a70f4a00e401a800f000e003428f8af511422aa41b587a10f02252c3ce888511dd22860d387ab035e0b243a34897801e36642ba8007001a005c25d84ed094a24944504875937200842df45758aea003c43a8d99000e003400b87a111961ec4453803b001e001c01b800d124e225c5e948cb801e001c006892514662d843c9489799161e6a2bac00f10ea3664003800d002e15d444b87b091731b7c3c345758a1e003c003800d002e22e43cd851f0f4a1ee42ba88c3914e313a45cc03b006e249c453c6850f75225e0078007001a249444b88a18f262d843d04575812200ec01b86710cee0e8c2ba4897957e043450d48758f42003c006800710ea1e6c00b8035006e331c19c8135034206fc3c98521007600dc5198a890b0521d607787a0887334a435e8c730a7a10e2423c015052910ee067843a80cf019c42343d9867a0f641d4830110d5217e35086d30daa20bc527836106be0c6c150482f80220c641508362902b2544086833106f608e23fcc4a70cd51f6605084028e9b11ec178865c8e472e0458289f712222b5a311c6950745144e1528be30d66148c3b98b7a88bf017c19e826c87471b7c35e43958a42321a15ac51f0d6506761d783a905fe21aa0cac33d07b1015602a8c4880cf019c43a414b8e061e42033c14b1c62067446582a5056a019c0ce88cb066e20544538195045e0ba400d865d0cae11cc1668da30659)) (q (ReplayFast.packedGroup 6 0x6ce07d8b85108503ee07d88930022210c0d9881119ee233443841b383a620ac37887d5159e11e41768657009609541658b0303f2228c4fe89f081f7210c18a801104ea20ac07d8cf119ee078446488110e560dac42d8871111a233a07dc3f901f6277c40886f10faa210c3fa88a304ea20ac07a88b505da195c56789ff03a616b400781b31602048c0408083020a118a0d9c9ff015211f43b6876b15da35044898105184a06ca4efc0fb0fea210c18a8a4313be232451388709487210c415827506d6216c218887093bf09d442181d30de21f5445186ad119e197c347868b0d1a216c2df85c10d6603d40108441116a23dc4388039026e2bea4a9c6ad0cbe16fc2e086b311ba2204010852d1a6503ee07d88c9105609d41b7884304ea20ac438872b1022233619b895281f720ac13a836f07f21bc43ea88a301f6180c40886ad0d161a3446e8acf0ee61dac45fcb7108f903ee2d9815500120044378896b01f51bc6421827501de22d407387f50a5a1bc435948158c0627ba39ac2d115211bc6421882b04ea0dbc07387f48c27017c4ef8209043603744b343a38a1e1aca1bac5b3076d0b1619e8a42853f0eec340427b81c6240213ac613116a09d440888a30746143c40a87d5058a0bb413d87f5146622fc5b889ff159a12aa13dc3a3119a154429e8cb90c1a055413a8811058a0bb440a87d50c2622d428788a3158627fc57a86ef0e6a1cf413d81f103f623245058cc484f727fc561825104ae08bc0228ad31bde0dd413d829e858b09d440888150faa184c45a83a30a1e2334421887110562bac06280df0fea0b144648c2d119d0b1625586650cd226f454781a316e2228c57f8bad1a5e07d453e86f108c623dc162861695ff284c1e283c916e2068c5478b3b11de37ac1284aeb9056210c675882b102a0e8c30988cd15d6005c04780fa95d7210c078801904ea204440a87d50c2622d41d1850f11461fd45198b71095622fc566cbbb06f2184c45a88cd119e050449c8da0902b210c4388339159a20ac2428814959b21c456688cd10860e8c30988b5052e233c0a089391356324431c80e7188d2ba66158b84959b210c19c8c2b10290e8e30988b510e223341d188ce8c27184c4668695119d184e25288cd108609d440880f501de1fd43ea8acd10562ba435e86bb1922330c29c862705da23246ae81fb0c26216a574c93911992b364218d83119a24e46398cc31ba504561f8811484eb09d44384ac189b2181a13ac84310fe09d440ac84301d6347213ac843066e21fc6c188b5170a05543ea82751192289c339867f062e03ec62e85fb0c06224c279809112ea296c45f42759086233419b887f0faa360c45a8b8502aa091c4518c23078a0f2456089d1064a216c1838679062e146407d80250056128c5c985c104ea07dc415894b05f60ae431589f3056109d645a87d50946055446688a30dd61be447b842f0e5e2e1c13a8c5106d220541a988cf127222fc1bc8da09583308c1e483c5114607c467b8b3b0b82031433285a5166223da558c8a51b4a026a554ccc319692a4e1048cc4951304a409281a913f929e62fe83f117a52996435836294c70a6c32b4a4b88f2244251dc46d159d08ee18c828904751b6618086d89463004414181dd1a19287624b83d98bfa1a02003c00707b10676003819c832b001c0ca4a1b800e36ca1c0c007070128060038dca927f001c49f43d1800e0f424fdc0071b4d27960038d949197001c46549df800e347a4e9c0071af527260038cd49383001c67342af800e0aba4aec00712b926560038994931f001c4c74989800e26224c0c007130126ee0038c4c9353001c61f4965800e25920a1c007028509ce0038272921b001c4864739800e1ce21d8c00707610ede00383b68867001c2194967800e259a21ac00708690ed600383b48bf3001c2fc4883800e220a214c007085125c600389709163001c45848ad800e22b2452c0071149269600389c092f3001c4bc489f800e227a435c00710d524f6003893c8137001c04d499f83f628624cec3eb16ad26365b8804b159a04924bfc23d0bd125f626c84ca92f70bb432b4975940213424abc337075d17662ec8b1885b7176416d4067931a019a49fcde300cd248e70080669203371c03348d98bb22c92205c5d90815235e4bf806691a317646c448cb9b22019a461cc5b00cd14ae29580669173298c03341df83be019a453c97d00cd225e5e080668327064c0334027804e019a445c97b00cd1eee53280668f73287403347b58bb226923d8c9a900cd1eae52580668f532c4c03347a7983e019a3d2c5d918511e8e2ec8ae88f432b04033479f963e019a3cecaff00cd1e5653c80668dc72e340334687966e019a341cb1d00cd17462e880668c9f28ec033464d9392019a324c9df00cd18264f280668c0f25d4033423f847e019a2f5c5eb00cd08f611e806687e30fc403346058c9a019a300c64900cd17b62f680668b6f16dc03345ff8d06019a2fec68700cd17ee2ff80668bef180403345f58bfa019a2f9c5d90f4d090e2ec82428be3176432742458bb209122f7c5fb00cd17a62fa80668b6b17cc03345af8bee019a2bac5f100cd13e62f4806687ef17bc03343f58b6a019a1ddc5af00cd04be2ec83f681fb176430340938bb21812048c5d907e902262ec860880770e143508e348073) (ReplayFast.packedGroup 6 0x10ae21584370c6929862fe83f114c12cce45e8b3306262cc4098c6a10daa04c41b04b33966621b259bc1bd039a026a599cb33007222f2599c507032e033c6bf814e96630e144364945867e2512592c123021a22ca584c6950dba1af46488b08963f08cc02587b71aa62b2c0fc82e505d6240a58ec33901b603ac615879a963307141d542d985b2026a58bc6850ad21b52589c19d074e073443545798af21af2587c5350a8a2b92584c53510f92c0e35186a510f92c0624c853311bd2bfe29f853318d12bae296891b12be218c233883291530c4c34d8c75115230f41b145938bfa125c2c9493f87961d463a88760913b227402848cb919624fa3a7c74f0795269e41f887d134e2d82574c3e908ea2f6c26384c90082124c2af8ad38dde1bda566c63f0ae92ae605087208b5b2e5c2d64953972e254a544cb971511144e5cb8512931b2e5c4c646c7972e1b1a1c9cb97072511de5cb847695632e5c6594aaf972e37aa554cb971bdd2a7e5cb8dfe91ef2e5c47b4a7d972e365a37dcb970df529de5cb8d4094eb2e5c5c94a67972e34120d8cb97036102165cb808485e72e5c1794a43972e315a515cb97162d23be5cb88ee941f2e5c5dd494f972e253a3a3cb970e8d1e665cb8798940f2e5c5c74777972e1dda210cb9708411c865cb872093fb2e5c53e49df972e2d1238dcb970e351d8e5cb8762935b2e5c5a0492d972e24b2212cb9708491d765cb875c8deb2e5c37a4773972e1dca3b3cb970ecd1c4e5cb87128e232e5c388470d972e1c32043cb97010d263e5cb8ad28ec32e5c3b046f7972e1bda4becb97160122065cb888092c72e5c53b4917972e281a482cb97141d240e5cb89fc91f72e5c47d48cf972e245a464cb971205210e5a98842916b025451540f982aa03e2194c66706521792434c667065223fa396c481082905be4b282f702dd023e06f80f1103e201c1058315011e21a2285c4a514ce040a284c5090a161a022eecaaf12c5097e2858152811f039c3e3881f01be03c440381dd109a0c5404788770d1e1cb443985b3061221e412f8b6b10de24ec2ee83b90f75097e61582dd116a05cc12f8aae8bbb122c086866b098e177419848b598560b746da89628e5b21dc0ee884d0d1e091c0e9872d10ee077442681d30b6e08f45cb868f048e003c6118c7f16fa0f2443385f7070221bc6d48ab9085e1702396c5a11372308c55c8021085d023e07387c7103e037c0788807062a082c0478dd310f207744268309048e074c34a86dd169621cc63f88670e5a17dc2db823d0c9e0e042448b0910dd1cb65cb8c23078a0f242d089b9010a19ac100872d170d228e32282e70cb522362b18883972e1df43bd87590ee60fac2f04871866e1b7c4d583a707520be44bc88d90dad106624081cd002d09ee1f884dd0825053634f84990a66165c4e980bf0a1a004418a80ef01ea062c0a681cf01360a2444640bb8bea138c13d83d70c9a10642098219044603bc05d485b8bea0eec4d6459387e225f205fc597017e164a421c5450d8120462b486d08b37166c3fac5410d791f5627481cb0b3916460d5859080db01b442f46ed857e3672309c4e70c25045627081148db3071c36c459b89c61bb22bcc541184d13ae2bc84ea89e715e427944ed8af213b20e8c57903a1155e2bc85568aab15e42aa45538af2154a278c57909e1121e2bc8486890715e424145738af215ca00bc59b002d16562ca80168b33166400b45978b2e005a2c9c593002d16762ce80168393072400b41cd839a005a0dcc1b9002d06f60de80168acb159400b45378a6e005a29ac535002d14ce29980168397072c00b44d789ae005a26fc4df002d137626e801689d313a400b458f8b1e005a240c481002d16362c680168b17162c00b456b8ad6005a2b3c567002d15a62b480168a7f14fc00b45478a8e005a2a2c545002d11fe23f80168a87150c00b41c38386005a2a4c549002d16262c4801689cb139400b45418a82005a36ec6dd002d1b863708016838b071400b44e389c6005a3cac45517151db631687948e57125c53c46ed8cee1a5c34c8aa8870317f41f885ae85fb085403342a786f228e213ac10d099109be23785230b0d03ee64886bd0c5632f200bc275002e216c347884304de03d468d87f4802f210c13780f7054e21c442180fb002e0a0c4b488ce854f210c071826f90e209d445a826f01321fd2137c2fd10b6233c35080fb070a2a6c66d801700ee1db4408827f054e09bc04d81450072210a153c2fd10b603ec46786a1070a2a6c66d801700ee1db4408827f050e1f5439582750d4e0a9c4c7838114ea1bb467a83429023220c15847d5836e259439c8c7a8edb0bf442d88cf0d4203ec1c28a9b19b61db21c0c0fb00ee0e0401281450292026c54f8cb88edb00bc00b42fd908609d445a891b0fea039c13a88b50e56204407d8871052e228c3ea82fd11922d7407d8275116a246c57487f50d1e0d1c3958811170a1db408188cd8a1e1aaa3b6c39d02dd0bf63478347175a268c355850f0206068447d42f585fa0bd404d472b84ea1cac3fa876d1c46216a449c2fb120920ae34f8ab08edb21c407d8843066e297a395c0fb10e2055442183371a8d05be4b2816f19091bc61438629056d16b65768255008a1bda0d9c43d079637a423e40fb905609d40d980fb1086257c2968d831169))) (q (q (ReplayFast.packedGroup 6 0x68c59c88c70252160c236888d07e200f42fb8416881321e419d80990ff9074654281d0880f10243fe84af0a1e14b4290840688130cec43c440791b605046ec433b866e25646dc413f8a821ae2036c251044e16d2032c86d005300a409f8065104e01b445d88e90d7a324435d850f0c4e2d1443e84f506761fc458e87d10356101c19b880d05da08cc2c1842302f206241994407827e01b445d88e90d7a324435d862710fa13fc0148407074e176436b88bc880f04fc03688bb11d21af435d8627168a324443e833b0fe22c743e881ab005210241d7818f03a202342f884071179102645e806d117604fc47486bb0c4e00a42ec86bd168a324443e833b0fe22c743e881ab080f2a04592406d827e0194413806d101a086419b89d10c9101b6032882705da00a409f8ae70466095400d8ac30cae2c744ad86450fa2240c19989310e8d00a609f80650052101c204879f00da21b40e280e71452203408186a111791e7e45d88270a8e14dc4d3864880db01b445e45cb809615e6481812488b3070c04d406d90da17fc09f8029080e102445d8065104e2b9c42b8313070a2c5c036440982aa23a42bc4407805204fc45e8409117621b420389aa881322f42ff87f100ca209c1b786ad0d1e215c598885e880f189c584439d91d21af2014c86d027e01944138029101a0e7445d8b1b111e17d417683bb15ce215c18986570c7e22f43d085ff070a01b21cec45900522034032882705da0e7409f88e90d7a324435d887d06761fc44368b83077617d432e865708da18fc3cf8409083a172c1ed8ba3080e0ce41924409807a10245fe82568f3f17a44c5841a88b304fc22c88bb0ca323a463044598c1a00a44068065104e04fc27684588c932b9c42b445985da0eec3e889ff054a197432b847508e618fc44787730bea1d5c3d083ed11662b0c4a788ea80530e74014813e880f1f442808406867714f435e40298052223c22c82190776205419d85fb0ba6019c3cf826908121ea42f485ff0c321944324479f8fa208f43cd8b6101a61fc4203ca7903562c92014c219077617ec2e983f908ea2b24014886d066e20f432e439d827e0e7420383f109e613b658e886c880f0eec1f984ed0bea101c2e9820f04460b5a1cec13f162a20341ce84ed067613aa1cec13f162a203410c8067077617ec2e984510bfa15d430c879f10fa2dac1ce8d1709e52c5609f8065104e0bb45bd8b1509c22e0e52a888e96f704fc4368b1d09d92c561dd84f30bea2c543d04b5d8a1e16625abc86b06c1248e47486ba86770eec10c833b102a248c06d823d0f352d362cf85ee968b14d42a2887c94a3294412b4a7d813a29f2599c5970892005a583c5450d71265611383e70bdd1d960bb895c827f22dc09f88570eca22f20c5c33706260e9c1d4895d0f66062c351835f13a2256458347658eca2034189886d00720e1419b8131074e065c4ae4965870a0ff23b2c065104e0e4e49782ed03f606cc32e865704ae2e4413c85c508ea11cc00e8764827f22dc1c9886d12ca04fc4068337117a23ee1c488a512ba07341d7413f916e0e4c47d413d827a04fc47b496587fa203447dc0650366209a1fec337074e0ea40de895c836707ec17682570b8a19744ad801d07fa06ca1c9c86d0726019441380e715ce22f403288fb11750e4e45b8065104e1f444b287f110da2b9c45d8995117a0cfc31189ab1922143c31c85830b0e18642ac847b0dae22940e08392932b019441389650fe21f444368ae7117606bc0d088b700ca22f419f86231356324429e86390c320e4c44583ab0dae38d443888b50ae50e4e032882706f20e241c9880d12ba255a4b2c86d02aa01944138ae7117622f447dc33f0c4626ac64886998c7210dc2aa4633843e1b8a16cc36d17d90ab60de81cd0e7222941d3427d8ad2132a032c06510d902b615c82b301620b62032c2ad11762ccc42b868f02de1ab41b687f100ca2034108833711260bec5da82b305b20eba032cb3310ae0ab445d868f0d5a0db43f886ab0a1e05bc4fb86330d3207140df82a50a461f445c08065132a22f2032c7f1037e1f440e2896500ca0c8c15c40658fe2019403b80ad125a23ec159827d170523ee0f8821f167622da34cc3af0672040a319c2f712ca38a216cc18f05b10ab60b7833f0d7505be599885702de22ec31786330c5622dc43e84f50d321af45ff850f0a6a1fc447d87d10356288c47185870b0611ec5a28b3b150e0ab4010889d02512d165c0830908ba1bd41bd877f12a2158a47dc86d0672121468a42ad934607f447d416f855a087c59988570d1e2d1440686ad06da21b43f886ab01ce143c0b78102968b1a3c356836d10da1fc419b8d7288b30cdc436439d8cfa0c5c18a88150f3505be0b78b6085af036c3cd42ad90da22f415687d10672050c4e4838705ee0e9a156c8bd116e21b4353842b1666215c347811f05ae07c410882ad101a36ac4dc850f0d5a040c1b687f1132a25940e281b7072e0a942918b45044e09445c08b3b155d0b5e59988570d1e0b5c68d87f085af047c45e886d1666215c5c082d7028626540db873885af2ccc42b868f0d56143c43688bd116e1a9c2158337101a040c4b281c5073a06dc1cb82a50a462d344458b450c6a0b5c22c82b0969b2b1c2118641155d2d162ff87a70c0a19d436b85b50bde15cc5a0c3f10c15) (ReplayFast.packedGroup 6 0x158608686630cc21582569cc5f106225943e08041105a2f8c35686630cbe198434685bf07720ef4629877310521dec086856192a213140c48560959b057409140419066206c5de80f5008220744188e230fc126ce18989c08f1f16cc18c8680808301043c78c4c932303d440d478f903e25943e0881b0626289c3ff8a0d13e2314c6aa44a18932135c2b2897101aa2642020ccb7008220ca1efc3151a85010624c83df077225943e0869f096a0104250868101a21e0418a881a894312644b287c107f20eec2d980910f022f4c25088290ab217260868c06808317fc3428829021a0fa45fd8235046e266c26381251366124c0208ad2884b191c212878e8b8f17242e38acd0ca931c62ff857498bf20cc5dec6950d7a1b7c40f4bb58b7e2a1c2d08646953b1564213496581de206a3b0c53f0a66209239dccc910511ca6345868d0ec1142e4b9881c840328fc285881f0402206c41986e7866e1b844b283fd103a22941b68bb50fc1107e32b8c5f0ca909a6301805f177a2a7413442019036107c285881f066e353412387e101be03c43c081d3185620b45f18d8f0d5a308c3b089ed07921ca4100450b8ffe26fc28f852d0fc231c43e0881f038a142c1a38c7517c61da41b8873f0e7631e40848931024a0cbc01f830b061a1b9a63ccab10e2219744ad80a9025131d64df852d0a3e14a400784250e820d1c40d837106261ab44198689070a1b840988b170ab22afc4144c71937e14b43f08c6b81ce206a630c8e9053d072624584e9011a24240e44c5f81560bca62dcb530fe9315e34a87f498a7135c5e34c4f8dba1fd2626c81b189303d43f046a9841e1aa25c7c5f7171d311e2d9833a987f25443e04c3d86122072614c0e301ee1e02613c8e90d761af429e8c1f8c4e356a602c3e91aee131c2138773021630124e2c2490cad245e5d78a490bca043c48b44958a722712064c0c9021a125260accf905e5303e20e84d9025d300626b88ca97ff14242864bfd8c5a189c0094bf78a6a16625fac3f30bdd072604d805b03921cb409a83e718a52d265a88b4906af1dcc602435186a2198c1ab4bef96a61ae42a28535002515de2bb8594978310d421984290aae34625dec05f09d204d25ddc4ff0ae509f626b84970d0a09f25d8c49b07692eae240809a974707245cbc481002d2e4e34285690b2e02fc368818f0c96026a5c7c5b7047a0e025c6c0db0fbe21fc0758792971730ac0758d6c970f124c08784c4970b17a40d885829707092c0924b7b8ff6039c3ed4b6b9c1a1f9a5b0cddf0fa12cc63fd80f511752c9607788ba962b1f7c07a880c96130be44e44afd81a237b255cc9370f8e0cdc3df4815843620522f4cab90b050cae113832b177a17a2575c3bb0b9d2aee0778b1c864f19a419384c4957302a42bf4a85890a27a2540c1bd12ba0e9a514c2ad028528860918ab902491bd637a877e93d3038c6bc498b8eba1bf23fcc3171975076608681091452212c44d804b05d20bc448887130e1a27a43aa89031226094c0ec81f511aa262c51084010806236c238868f0d561fe41e749e99452226c4f488eb11a928a644d804b048e08cc04487b71aa620f40f882e905da20cc092810914521c4c00c81fd004223542028d2b08e2194c2f1859f0b4e174c5648d850ecd28a6080889b18de231c1238089012208cc42582e912061edc17688330b52074c02581f103ea235469585e30ca610141dc85d30bae19bc33d862f0c62135446d8c690ab236e42b2890f0ff91966323865893d30434463803f021228a41178c0f080227a41dc8abb07820bb445e88331096125c26b830515fe12e2514c03f0036094c174802118bd267608681090dee240c3ac899c9443231c13d88190d06226c025825505d20bb4488883313d224e44a249a7985636e2057c0b5015e105a476c9131ad20cb408288ec93171c343a38a768e3f0f2438f85c292eb2a5c4d186ab0cbe16fc2e186f1878a23da03ec2870c5216c437882b30baa0bfc03e40fb867e03ec35d494f845e0ba412848eb83fa2bf2459c0db01d612143c3479f91d218bc35f8cbf096e0c122bccbad0af209440fa8c93107a2ce432e8d350cad15e62bc824f16762ce428e831f155d15e641e8bad0f3e09540fa82e90af120f60228df6891f2eb44c7848f18022cea247c22f0456123c47786f9034e28ac2c18d2d0aba23da247c48f16a22ce418f892c8f3f095c12982e905e208ac2bc46498cfe0c5c4ba44078a7a33ba0eec1dd1b72212a19dc60312d509ee13d88bd10f20cdc071895901ee1e1a13dcd230fba21e419b827b11aa086419d89d10ffa218c20388791236236c5a98409924a1642203cd230fba21e419d87fd066e23541578aeb11b50abe46a88e90d761af464886270a1e31a4153ca330b2214d213dc40904f6236c43c8337013228fc3fe81c5055e0ebc43182fb15ce20ca13dc8790812050435e850f080e0efc44d83c9078a0cdc57a8a8f095629d4334827b0bee170404281f703aa20cc153832c84f7348c3ee88790282102420383bf11361af4287833b0ffa28cc46384ab0912324443f83b9066e129413d89b903e20c940688787004a2f8413682d185a2091213dc5fd07e2192426e827b0b16132a324c555035613fc5104409880e0efc44d83c50772348c3ee88790812236c5a9833b0ffa249429081ab11e2)) (q (ReplayFast.packedGroup 6 0x1f843108041011620741b68831103630fc419408b81161a84419408b903e206c04580391065022e045881f0c42027c419408b892e207c07780d50c0e1f043f0862109760fe40b083370ffe0a2c41688df13aa025404587b307061ba2310c041103e20cc34286df1062080441386210fc20db440e881b12d21a841898c7b03da2702310c81f10661b7c22088308c3f3054211460f8202181a162c95d05890106020881a813f13742b48b1708322292020c041104e027c2a8c2011061027e40f809f02cf1b7c419411b835e256c094409f8082046c1ef882708b61f842048041104e046c1ef845b0fc215441fc85210356250c1e283c90252059c57a834d013e01bc33287070b821c0437781f500a115462dd8d031285116e1ef8827184e20b462f850f0a7a1544412845b1422208a22dc81f184e20b434b86bb0c3618641fc860f08b6187c3ff8bad0c420de431b461f866e26041bc861e8c1f207c613882d02aa04743ff887f0c1d116e0868829021217f41f887a10bde17dc11385790ffd0f7e41382d3105a0f7c63f882287bf207c169882d16a6209c1fc845b07be0404086882909ba0fc4266850b8ad220ca1efc81f05a620b41ef850b0ffe2eb45a983f908b618841bc8c5f08aa14d44128637911620ca310c8ed065e0ccc3978aa3045e2e0a285c81f16a60b4c41683f908b60cdc1fe83790a16187e197830715be2a8a285c81f066e047c080810d105213742fe83f10c0e192424f89bb0649116e40f85a1023a1ffc19b83fd06f226e42df81f100420c94183832f065a04146d643df903e2d4c42186c10d7614d434b882485a7207c5a98c07124504765d68ac7033e18fc0868abf193615641bc86d71065046e02088270f82036c03081f10d5220b407387e10e0a209c40f80db00c2352c354882d067207c403d81cb16a60ea41d782e305a60de4274825713b200f409a810103320cbc04d811d0cce12041f88a5080f7036c03086a9105a07c46818a1280c3207c19c832501d60f7a020c81b00c2208c020807b1062116c287854f0fc2046c283c1ab1445116e03d8c5f106101ee0308823008211d440d80ef0f82312c624404180c2208c40d881f0082116c418807b0a1e1abc344868f106620741c2850b023501ee40f881b00c2208c020845b106225943e0850710661b84285807b1052135c5c9450b903e1b844458b170e75141e34486ac88b72d4c2a086970d79010640f876100810a861198c9b0ab20a82193c85305430c9c198428b835626140cfc233158e2c3464983eb0eae23b43758913059a07d419880a31339058663c80ef0f8206ac24b80f701c60c943c086a91a9629e40f881d3105a08cc2d08251123e0b040a8c98512f90186419881b00c2046e07787c080c3018408d881c80c3207c03086df10621b8440d899100721f8409b85270356058208dc81f00c21b7c41886e1146a313203dc81f06f20e1461e895080c3206c40f8c3f106201841c2881d0d1e01ec40d8c3f1062207c0308385103a1a3c1c384e317b22eaa030c81b187e20c403086770d3e1a7441283d10236138c0a6c53f0971046e344807b945e3132030c81b187e20c4030868509b238d463d86d50c3e15b41e883a3178d018640d8c3f1062207c030850700f605342878543023619c424d86d5054200e4285411b903e141c40d806100f60a2c3258b370c3e18840a68543086e138c07b83df0d021b2c20c809b01de038c08d819f1baa0542145c81f10360184283807b029a143c4148c3f10621b5c2ac89650f82043460c86ae829b138c5d587af0c9619bc33886250516274a03dc4e300f6159c0a6408d837a26941d3407b89c6207c41283d10a7e11fc5d5845b011a03d407b807a8a0f206c61f8831103e313451a881d062600e4098844b8a0e065c2b94061903630fc418881f0c6e31f44e7863b0896018440d86b30a4e3122030c3d709c602ec25c8bab025e19fc04680ef01ee10544f2806098fb206c61f863707ae20c421b86190da61b5c63e84e3074628b263ec81f0ae6065c01c88f5103930fe40f862313561a543fa8c910a72209430d861918f630fc569888a98f71a1424b868118f303dc1ef4c3f903e0de44d586230a721a5464888250c3a25a440e8309105203bc61f4ad38c461a545f48e3510e21b5c5dd808b03222b4a5f4c095070e38d45dd86d697572cdc2cb859d0ad62eaa2cdcb530b352c065f486ac8c23138c58045318c2214c263ac4611b9d301e60f853507392f762f088f6974318fc5d04bbd9a1609525ccc1d312050f2e1e5801d02512d562a486bc95a7229437447638caa0b0417945618fc211061008991104d07560d38b548083075462f883112ca1f04020882d08ea0a9452a8655058211043ff804b13460bc45cd84050e261c341e183bd0ece1bac5cc8b3a8883317c41881d5066e091c07a80e30fc2352c51a89d11039075640d8c5f106225943e08041105a129456981d50cce19942d085a317ae110441484d718a6232c2fe83b90cf22f742e283e703e21004192804b103e0cdc3ff4441821a25443b18331098a06242b082c9087e34942208405008e092c566c7310ded07564b287c1008220b42e085bf07720f0c6298829021a2b343348493066207544f8842e959b131c1fd81248ec71a342488dc10d55158608687730ef615843558acd0ec5) (q (ReplayFast.packedGroup 6 0x18fc3ee80390ffe1b7c616868515a61f4c1bc83850f4a0c243e240af958e1f5c3ee8c2d00e325ec020403980720474057862d00e102be01c811d199e189c038c9ab0fb900e64148843007214e43e8850109fe10dc41286bb053e1f5c41987dd152a1b443d38ddd114a0bfc63f87cb015e0c5c18a87c9052a087403882b0815f1a04327859f09f217b414a85bf192e0ee405740398a0a00e43ee48298c461f7208ec7d7108620946488ccf18e6010435d86190ffe1f7408e882910fe1efc0fd82ed125e0944113873490871b7c3ee4829904a32446678c7300821ffc5708831094a20a41c987be9067209435e87a30fb90a7e3ee88250d7a32443288ccf0a0213fc3ff87a30da20a7c1dd863f062e0c543e487d9040a1f2a418c6bd19221552413c6e1104d20b63df882990fe35ba412c6950fb9208e6398de0903b0fc45a647ff8ffe0104411833f0fba1f0c40e86bd0fea1f5c28787d10f8e20943df8ab9104f23ec1fe4825933e1f2c04f8a330fa51ffe411833f0fba24a431587ff0d79208e5a987c6903f2cdc5b7481d873a19443ff481b843233423ffc5350a8a333a3f0c21f00811f6611185f513dd1f061e28a5916f91ebe27188de890b12140204305860a01023c0cb4b00811d861ce865119c91d2665283248e7727443e242c18cba0b0432a42158c06085422f429f8bfe1a5414f473587ea17f430c85ef168216d21e3c22f03462a3c57a88ef078e24b2395c6970c321aea1e8c535199905362718ccd07a2053218ec0d106391c2629b86e88e0b136439546338c660102106c20d00811c0600a800b00260eca2fcc23311d620f44d1890305d2191432b4457842a0102122c98704890ade07b80e309662f0414185f90aae115422b82b68dd31ba42a28ab48dd32de42a48ad88dcf2b9c42446cb8b4e3142360c1cb0dc20eb200fc2a517c61ab435986610a461d9c38487490d820dfc04082bf003d1b062af8cfc815302a43ec46af8a5a24c451046a98a461aaa351ccd700811a66119891f122a16a4481446187d22d7c5fd810d046a08dc574445987d2178460e846108b119c653b870c8c6f012c5598a4b080912465da865681c303843f143f78eb21bda190c6ab0d1a25d2139c51f15ea0a944ba417194462242029c1710bfe014a0b8c6df092221fc43888a5070e09144fd405380a60c9410b86df0922188c0b886951356115443f8d6b138209cc452838701a607344fd82450d0215541fb8b6480a71b7c24886950ce218dc33983210d32014c5f08025114a2bc413689790da91a6618b86231356115443f84350c7119c643f8219144e19f418b8c5d0762174a31bc6df092228e44b68a3700ba2292310c76703a61be2307c33903962d4c1d4456192b227a22a8c5a1077e0f1404244f789ee1fec34785511bfa1ab22a8c3370d1e1ab41b58041150a1fc439987fd0dc228a2285cae7008113de18487fd0d2a1b7c3f1887f0c4626ac64889e9066e124427b83a706f2229419681cd016e089c2aa894b1bb913de17d895d1bba15540de449187520ebc1c4895c88b71af463987ce879f1d441e74403808e100c054812682231bbc08886f688b30fa421384c90922042c496444189ae24721efc5310ee50e0e2c384f70b090b4e14d89b8854306e422c428d85de26da100c209188d025e1c988188053025c4368b77005106565d083aa805300a441f4097812e38120b3c1fb1751025e65780f51095016e34d88e910b901060ca805b0082207c40d809702ce116a0cac04118d61f0204bc991008101ee5af82f280b7016c41840618d460c646ed405b888201063f080411046016c41382011062206c03d87c107be1484283405b8fc2207c40d805b0ffe0cdc4ac8c2880b70104411881b01de1f04506804b024a04040868829092e135c28589708083206c02d88290082065441380ef0f8224946264041808220cc40d881f032a209c27186e1175601844188097103a0e144b484410512217c33889d2808301844188097103a0654413805b1052010440f876110360c4c07787c1021a20cc37083850dce0a3444582a10ffd06560308550823b1b4436983890ae5022e2ad8dd080c3206c02d8829103e20cc36f86230a1e30fc519882680b7016c26c882709c21f0403082011062206c22d8167103d0186419805b09b2209c27087c10fc2080441884dd0976207c36f86951356188c0308c910b761a6202dc08b104e016c2a8409780820db42b0405b8116209c310805b091219dc04b405b8c420cfc0458827097618841c187e100b61f0403081950b4217040f8811d0ffe206c3f0881f066e0f7c35e8c91064a06ac2aa8673024613fc5294195823a1ffc02d881f10360fc42fe83370c920c946a5849f14f1047625d86210116209c1c187e100b61f0403083f9023a206c1ef81ab069a048c244860e80c320b42c882d280b7206c40f83390c42016c1d783a7038e2294419405b8c6e207440d80db00c2352c3548247061206540458621116a278c2fe83f10c961cd42f782d50136016c19f80c11c3d192e33a83f50d76324431c46378d360e0c310881f0c6e0e7435d8c1f14c220cc34287a28c6f1a6c40d86bb192237746ae41958706022c3108636800f065458480068c6f0cfc1bc8da110650e0e310808b1036039c22d87c0811726440458c79103505860d589f88117) (ReplayFast.packedGroup 6 0xd3c0b2830913c60de4102863f0d2a1b7c71a86d70ab202bc0d585830a1e188a057c247015e1af41a18bbb03220ea21a7c1650612278c1be8233066227dc10287dd055f06ac4c281ab0466190441e88e3133a24b423a838282cb0c244f1837d06f208cc19889f7068e081431f82470a160594298834f0bf21f7446d8b53067e212c35e87f51922143c29a806518d218345b88519095e0abc1e288ae8bf30c24198873f0dae15a42fc85670ad20c2419889f70ffe1a54649810d13561af4648858d0f2e0eac31582e30b5a0102298c3790f8e21e443b810d0e7e1a5458b886e869f0d3c39f86d70ad2193c29885f99b7e1f6a298c1c50a9232bc5a1434f91b61ff45a9833f182e07144958b4282cb142c18489e306f2059401b834f0a160594360803689f31a64020403790f21f9c43b873f0a9200da0b2c50b0612278c1bc816510f20d3e46d860f10950596285823306120cc44f18379040a18fc39f86d70ab217e42b486c110ee21bc34a810f091613e42988bcb0082176c1b4866b0d260d3c176825102ca2a7a360c30913c60de4102863f0466142c39f86d70ad20cc408085f90ab2072c37888c51092353c19c88990d8213a41718bc88de308cc18483310a16278c1bc82050c7e1cfc36b85670bf215a42ac86950c1e2104087848b0a622f2c2ed866b0d261aec5948845137221d40fa86f10b7d1cfe49c86e110ed17e62fc886d10ee1a5462745f98dc20f940778c571091142e347850b0bf21c2c68d873f0e071c0c41b473f8dc20f94393c0e90e2b03bc3f1470b8ebe22f22fcc50b0612278c1be8233066227dc1a382050e161f7445e85f90ffa30bc16c8be3107a237445745f9821a231c11985430bf2235440581d91aa6226a385c23306120cc44f1837d06f227dc31f82330c822b9c020870b0f8e1f4437086e70dae0db416c88dd0ad22abc3e9801b0f86043c47b81d31add1c2e57380410202043441e870b0dce0db416c870f91ba24b2385c86d10de125c26b86850ad2133a285c68f0612278c1be837904660cc44fb82050c7e246c2858b7d15ce010438586e70fce023c41b470b840a190411987dd107a003c45746e78dc21b5c2b4856b0e722c64327c7bd021a1fca285c30913c60de4102863f0c9e1b9c38581cb0dc213f4285470b840a18fc18489e306f2193c373891b0e07039c3f346e7906e072c37086d70ad61a6435386e700811a6639c83aa8c9f246c3fe85e781ce212a102c205158e179c00088d507ee21e2102c001040a087c26f8569178917b61bc870b10c1179e41b85e7000208140e5821f09be30341bc884b0ad22c5c2cb80170d3a1a7c2248af28bcf08145d245a98fea21b22d3c0cd026914e64308309066113f619c814289f324a435e85351a75087e10f8c0d0002081432b82e303960de41d583a50dc20ce4425447d88fa2c7441f447d87ae18442ea80ef1ac5087e1198c0d122a061448f85a90b3e2b1c102886f10e62f3c0878867043e094c12a81f105e22da44b184210dde008423e421f90ce195c1788b6912c610843778837003a087c23ec93b10da0f5c3088e02887f03b449e43e580ca20fa1eace0f00810dde00d82550dde304437b42bf939a1612102c97b07aa247c2d385a90cca197c6068233122a06142f38ac70002047c102810f09820afc128801b11550afe15f82f11562258c39f834b07ca117415284fd0a2a0dda1f2c57f0b0a05740d8420587ca0afc17887130eb608141f543e59482196c1f5847b0eb61c0c5de43d58406247c32f800107aa0f9443b883711d201c435f850f19da083c54683b901de12bc43643e5840630341bc800107ca0ce406d8c2b087e03ac410443f81560fde19c8c2b1a410f96101884900e226ac42540718c5e01c21eac6a7154e28bc5b58abb04fb20fc07487e284072b1c10188d3123e1994000884501de280c45b426187aa0f92101cac7108a2b1c46a8c0d06f22b1c00080ab10e504761898d3719221aec5398a99199902ae34a86df0c460ce41d483a7139206ec4d28be8800300040558233021a2452055c001046620f408e82470156247c48a83f90096354c3db859f0b4e042458f808905d207c402086990032008420284711592174c6958d85125902ae119883d1926247c2f389150b5202ac1f5810905d20fda08ec001023a08cc1018c93122a247c2f3883d021a04242d480ab05d21bdc34c8759007e0fac450825284072b1c4698873123e08cc2f385a90cce08cc6498331021a02ac1198667066232741bc85a916a60b8c17482f112060eac0d08984823b0004119811d1926247c48a85e7107a16a4086810901560ba455886f712061c943ac803f07d6094c5048021138606d40ae8bd6823b276c48f40ab9aa6006c56240018f861f1c11980af0fb62b1c48f866713c60cc42f3818507ce047400087d101561f2c1f487d304fa1f72055c3f917ae195432b843f01560afc23e87130ee1000633389e304660cc40c285a70b52199400084f90f95000625583e913c608cc19881850a2e14a43b9875d0e2a1c9c1308001095a0fec4eb825504060afc175892c89f3199c19883f90e1e145c29487730eae0fac08788f7053f2abc00d411d815e1f6c48f8665023a2f5c2938dde823b280c3e840af80722094057811d0fae1f7436f86230d0a143c3e9892f0082208c51987d0823b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8428885d483a303bc073879b0f26074441080e7085210cc0778555100e188c69041d18a4226fa0c7c18f1b7207422a8c3c90aa122162ed8a5c90e319dc07b87ab1761215642a87da90bf03bc6b74855918a31bc44c475f8d2e1d7a421c53f15c920ce1f8886e811f246c04787e68c6f0efc31b46e785ba173a020c6e7008113f627e804088fb11f402048239046010210ac21500810ade15b80409063358c0204297852e3772325c2970c95116e22d8040855b0ab402041dd83ba0102414c29711512096693804090232c4c02047ed950a010203ec07d00811f3645980408f933364020416f82de010207dc0fb00811e7e3cf8040815b02b402047bb852e22d23d5ca3100810bd617a80408f4b224c02042fd85fa01023d1c7bb008117462e880408f2b286c02047718f5601023afcc7300811d764538040806b00d4020419d833a01023a9c29710bd114e22980408e8b37d4020473f9ae2010239cc2971b891c7614b8dcc8e2f34ac02042218442010238acd61008114ae295804088cf119c020470b99520102378cc9500811b9659680408d83268402042dd85ba010234cca9b00810e461c880408d2728e4020463b985a010231ccbcd0081050e0a180408c63297c020462f8e3a0102315cb21008118a614b8b688c2727ac02045e98e7201022f3c297149d17964a5804080e701cc020428185020102155c2ab00810bde17b804080ff0a5c03f4287850e0102142c2850081177614b863a8bb718ac02045ad8c520102154c2a9008115ee14b863880ef01dc02042838506010217dc2fb0081089614b822486070a5c1814293852e0a4a2a9c907008101e603c80408a6318c402042b38566010215cc2b90081144631780408427084c020420b8416010210ec21d00810846108804085ff0bfc02044c1813e1a0a25fc98b009d102e342881086ff2d4c5aa40a98096291450483ef01510bae507834c85cb1a6c1b041f3808a2dca0bec23319260cc418582e5110a1baa051c233192608140be81f304a6028c5c8803f133a326c198891305c907ce1198c9303f207cc375875705d6327419985e5021a0faa175c1f30466324c0fc86eb059a0b94198810912060bac2d642e5859a1d143ab8667061217941f58abf03120dfa0bec23300961edc58f8d53159607e464d82eb05ca1bbc0be86f6813f1b8404f43ed821a37cc52b830b061a0fb43ab8a45007e1baa04fc5ff0ad213741f887cd013d0f7e4c1804086ef137c2cb436585c217c21a7c6df0d7a1e8c41842b18ea61dfa157c4d70ad2165a14fc945008109de26d827684ff09fc0204277892e2f1c06e8855076106c6131826500be024a0c8c6030c2503a6158804080af17f408a83f100be17dc5c7805712cd028618489f713c60de41be8165015e064405580a1036203a40ec80e704ee21220ecc2770ff506c608f82050c7e1a5436f86d70ab2310c5c240e9815e02ac07481218e2a1fc2074c0e701d220fa050c191015605945b586950fce08cc4fb830913c60df4057811f01420de419882050c7e06c42ac86db0d0a21bc25f812101d234b443641b18156059411989f70612278c1be80af023e02841028b850b0a0abc288864108b902ae057811f0466059418489e306fa0cc44fb81b1032202bc0b2830913c60de40ec8695053e0abc05586df107e31cc6488d870d790abe4a480ae853f059405781d9008225240c88695015e08cc0b2830913c60de419889f7040a18fc05586df0dae38d42ac8841021e28141be81f903e61bbc1bb82eb0841076651a8b2510910646057870b046606443fe830913c602bc08f816506fa0cc44fb81b18a4228cc59c84ab1a1e1c6438b87110efa158c2f441918bce02ba090c64104660c244f1837d066227dc0908a49053e245a090c6410bb6130433585850d261172057c23302ca0c244f1837d06f20cc44fb8205015e1f7443c819111b604840d880c9821a0afc2c383830efa1dec291851f01920f7a090c2330342048412a82e30dca0eaa0c8c165046602bc3ee8309066204340c887fd13c60df44fb8205107a1c443bf81b1057e048412a82e303b20bb41fc80411096267400c88eb01be23543c3862f191e17720d8c233107a194c23a82ae815f06440b2830913c60de4102863f069e1f1c0d887db0d2a1b7c36b8e35015d06c634780a70e661f42053c7bd01ea1f0a050c1b10142029c12a434f832208cc0b2830913c60df41bc833113ee0d1c102863f048e102c36b8559069e068409082550ca60d942bf86a70d2a143c5a18e351882193a205c16504660c24198810d0202278c1be837913ee0d1c102863f0a62156434c868519a61b6c33b8695129a135420583e70122179458683f909b219942a98129008a00fc4ce4553834204842bd81030956094c2a988b703e21e5234cc86f0dbe2314320883d0d1e1c3435482a50ee514c60b2823303220c244f1837d06f20cc44fb8347040a14c41a7836596d6081411981a1035e048412a82e3048e1904329857f0a1e040c2fc80f506c917e63fd82a50a461fb2298c37d0466091c36f83450fce190441e8713069e048412a82530ca607c42bf8837145635ca1a7c233107a16145ea8653055f006c4ce419182ca0c244f1837d04660cc44fb820503220abc3e3419182ca28d418489e306fa08cc19889f7040a064415787da8323) (ReplayFast.packedGroup 6 0x1bbc062879285031f9c3f1801f0fee09243fd803b07261fc43f683390f7a09dc4c7822f0d1e0c245c086ab0bf2309459d42778fce1f8c00f87f704921fec01d83930fe21fb419c87bd1346324c475883d0dde1cf41408371068e108445342498ffa00ec3f887e3003e1fdc3f3827704920e4c3ef42778d2a1b7c22d426f85be098a124c7e7007607643f8421f8fce0de41c283590fc9076619b856082430ee458885c6803f007c3fd803b0fe204843e787e70b860e72090c7e7003e1fec31389ab0ff9007e090801f04dd0486124821f0d4e1f9c01d87f1003e1f946fe87ed066e02843ef401f803e1f9c09086e10ff904863fe8249003e1f9c3508385162e1a643f381d9024200d43de864f1825092600f87e715ce1f943f183130ffa1b843508385026220bc0ec421f8ffa092400f803b0fe21f9c10f87e50fc609dc1b582ad0d3e1a7465b83d503b10ab63f3801f0492087c3f1803b0fe21f9413b836b055a14c42d68ad9093208540ec42ad80761fc407187e10776092407b85d50f2612c410a4277803e1f9c124821f04df23d43f2421f8dc218ec35087a70861007e3fe821f0fd6007c1a784750caa18fc52a827700761f9c27b807d0a622b6415282ad0fbe16ec1c28cd30fe60fcc13785fb077631c2137c4750caa0b04320877517b600744ad83cf05e6148c556826e855b13dc13b801f00761fc43f3833305de0ab2199c21f0fd609dc00f87e709ee01f42988ad908ea195431f83330ffa0e1466984770fe50cce00f821f0fd6295417884f704ee00ec3f887e700fa14c456c86a509320d1c12483bb0d020c1c486801906661ef402589fd1736258a27bc21f0fd6007c353803b0fe21f9c3f2868f069e14c42d686ab0d5a2b642878dfd08ea295424c87ed05820ce419b87bd0fbe012c5c08ad705e202844e18911077212ec27884b8869f09dc10f87eb003e00ec3f887e7069e1f8c3f680e301ee0ce43c987bd151a012c1dc89c2869f007c3f3803b0fe21f7c3f183370fd90cce01d80ed0fe10bbe5468283063236045ab82ff056509de00f8276843f007c10f803b0fe20f5c3f187e1151a076213bc7e10fc5087e3f3803b0fe214c42d68ad9043e143c27f85050a0609da10fc03b0fe204843de880b0fe60ab42d9820d067619343ef8b050c9e02bc10f823313360ccc3228746855b07643f142778d561ff434787e5070a221c1af86db05520b6c32641218076048200fc03b0fe21f9c00f836b0fca1f8c0b580ef0fbe1ef41768acf054a195c52a84730fd618fc176803b0fe209dc1288c9303e22a7c320864c84ef089c1198249077617d42da4215862a326200fc03b0fe2007c3f9849717c62b9c35686b30fca1ff4344850f0d0a202c3c787eb04ee1ef43f38ae70fca0e14353847514aa0b0432a82ef0c7e17e436d81a71499007e573803b0fe21f8c07787bd0d5a007c60541d9807627a43f8419d8b0e160c21e855b127d05f624c8870813f06742634053892e2b02020c2fb042900ee3fe87e700a61fec34d87e50d1e1aac28787e302fa07640a187bd0076129402084f70fbe040c0d08a090fd6027c1848df30fe5050e37081cb09f901063f180410f7a0ce45c540418fc605f434d87e503b21b8401d84a5023e0104081834f0285010608f86e103422cdc15683970c0a010409141d980a6076234dc17d007617fc3f180530ff625a413f8a3f08630e1435086e1166e1b542188a6e82fb014c3fd803b15ce1f943f3817d0ffa17fc31dc3850dc21d4a0bec05302f904562fb805f171e04544b344318ad617a2124c5ff0ff9014e02987e28117022c47b40538492014c34d86a700761294189863b1a6e3244218850f0aaa284428084ff14e61fac1bc8a3309561fcc33485fd07e223f231dc5c30fcd188e2bc8b05091d09263fe87f7049218ec3f34249807617fc02987e70dbe0e143a941c98d222222029c7e50fce1ff434a86df13561af4648803b0dbe1a543d386a700a614d437486510c32176c44587f709ee102c1bc83890fbe1fcc184899f12a21fac3de81c906721f8a029c50f00761b7c34a87a70bfe12942aa84f5105613fc54a809d0da20de431f830900a60cb44fb88930cae01c43868249135a1fda029c03b0fbe13dc2fd87e3066e014a01dc03b0fcd10c63fd8d370d76324429a86e90ca236320e4c1c9013506760c38356831f0dc43a1876682fb28fc3fd403b831e1fec3fe8a3f007505960d3892c80771f8c0c787fb0dc2059419b83390fbe1ef4285820501461f9431f838500760104468817d193505963f18165104e1f7a0b2c4310f7a1b840b280a30fca0ab40ce44318dc2063c3fd81cb02862b9c3f2838507510d3e19b87de831f1f8c31187e5086223a425285c3073a1944648850f15b213d429a80a111261f7c5c68423144e0cdc43f82e30ce6255c1d3834f031d188e21887e30b860c4c4748d370ca2324456c8a73070a1ff22e1c6df0ff910c63fb85c30fbe13dc4dc87df0fca07c421887e28b871fdc2d082330ffa170c4dc81f50c46143c4fa8ae30955229e3f2830913f90f5610683d4914b09ec40c88ef04a9067e0c385628307067c11988ea82c7060c0b14107820e048a2dcc1dd10c512d625a85d285031ab45f5872884d70a0404d4245848a09aa142c5b9050a1892450c6bd1922194429a8ae491270c240bc8b7e8853)) (q (ReplayFast.packedGroup 6 0x886209841b04c230da10fc52d12bd07760738a330a42007a0ecc40d0bdd06d643285450a6a2dd46fc86ba82cf18fc461415d8ebe087c1e886bc82b30b3c04d414180b2169c636411585f60eba085c95b119d0006000884a81f7233c09240a991d21e0204bc3db0f7101f627085fd022900a62a1801e800710ec2cc400190f202a400188db0002026445e40018006236c05480011c46218a000c27b103200a400188db0152025c3ee80fb01c6042c0aa8001062601f407b817d15fe1e1c3d782ef05ba226c25089e113e1042e1b782ed11ba2f8c5f688810cae1dcc5768789192608cc65140fb84f6206404b87dd0006236c05480290fc2083c111836f05da1e1c44080c515d902a6014801f015221e419c89a6815321e413d88190fba000c46d801f000203d46dc88bd03a603ec085889b009627c45048a3d021202a4568850f04ee06040ee40a98df21bcc3ad8725015206d2085c27b1032000401483f90982042a07dc00311b6000413d88190a16028c2dc40018006236c000801f01ea03ea000c1410fba09ec40c8b05005206ac5068925130a048c44d88c7131e1a0c00086451339050604b887881f728fc45e400390f2000c04bc3f70051000e01485bb04f620643ee809710f22d4c07d8003003e14840d5858311c62ce40918a33173a0ac40cf400381f61f7401488e904f6206469c80030146028411088628007000c44d80fb04f620643ee80290d06042e1f688c6800703ec252809704f620643ee887916a600a447486a7009628344e1801f0772269c69c83a1064633142038c690f02000c35f8149105103ee04b827b103221e45a98029117a1e7c17680fb14aa226a07dc27b103200a43cf82ed012e0f5c07d86b7197e216c66281f113b103ee01488790f3e03d400f87dd012e09ec40c8b530356238c17689ff11d21afc40580710cba231c07b847b020e238407181230f0e042c0e98462812f1f7401488e90b761af40ec86510a1e101c65f8c69003e0a9c45e406994661642014c27b10322354014889b00d221e404b83bf028203ec15687dd009605643af86bd1922101c634801f141a14d20acc9c316a503ee13d881911aa07ec04b80291432226a04bc87911aa22f407d87dd012e0ab207dc0291136235413d881902ce09ec40c8029113601a443c80fb16a62834055c0f5003d01a60348029113622f463f88d480d303bc46d827b103200a444d88d50fba01a45f38b0101ea28240ae801e80d3235413d88190052226c02589a3078603d44f88a09003e042408281a915120ba445240298052235404b80aa805300a400f827b1032235405581fb125e0bb41878ac304f2171411783c900d214844bd8af5199501a646a8879015600a400f815911b605045a986bd0d76324429a80690af5056613d881903f60dbc29686b0805323540558029012f09ec04b402984f6206405583f90052236c593865f0cce07ec2e289a307921ccc07387dd03e6253c35589fd12061aba014c27b103207ec43c802902820dfc49782ed04a208bc567897b04ae09e42e2847b0c8e00742478e06815721e40ac82ad0fba02ac00f81dd10c6092407a88bc849309ec40c814106fe04de5c08622815721e409b8863055a1f7413d8819015622f45d689f717022dc428c86c70e1a07d44d640ab90f204dc4318159055a1f7413d88190b3606ac0558705118e261408681070f5a2aa209bc1590d4e264c1248137117a03ec07b839918621a640678786826f0924353899306260d1c15687dd04f620645d681a316e20a041728c31050e04dc57d88ef0af2087c5a98c690a6a2b72140c3790732283c5f28adc84931a9c4c9831304f6206415687dd13a2121410e878701c62bf422980cf117a0de44358367013a0aa45d682eb17dd056646d824902b20a04156c3390f990a0645e827b103209cc13b81dd003e050e296814284ef22f413d881910c6040c48d81c5838a007a0acc24911b6056407b827682b3129413d881907f2074c07a831501de007c3ee8953185e0a04271817d09720ee42e28be70b7e2a1c0fe852f0a360564333866515f223da140c527189606ac5f382a5152e11cc4c2893e84ef038c3c342498a1e236c1fc8249003e1aac4a98dab0d1230bc0f8831304ee22f407b82b701c61e1c29987aa84ef007c287827b1032050e57a81428493077430a8862843f151441240698ca2235419f86bb0bb609ec40c86bd0a1e01a46208259117901a619f86bb0bb6194446a827b10321af4287860d085a007c6af886306d224bc17681fb0726286432b8af705462e443238069061e095c3c583c7194107664748c90828714b419040af90060cdc41a403f867a24dc400403b86da25ca00fc03b0fe21f9c00f87f70fc61ff412487fb03b21f7c01f86e10726050c3f681310fca1a3c05786ab0a1e09dc140821f072e0abc32742818dc21b5c31f8605103e195a13bc1d90fbe1f9c3f187fd007e007c3fb803b072604c43f289f702861ef45c085690c9e2882098c6e1062625a41c2813104fe15ac59b84f883b300ec3f887e303b21f9a01fc01f0fee09243fd82a50fc61f9c01d87f107261fb419c87bd04ee08cc117803f055a1d3414042ad93ba144c4e2403f83fa2e2401f8b3b1b5634945cd8aae85031f9c00f87f700760e4c4d187fd0fc61fc414087e506e225a407b873d0506) (ReplayFast.packedGroup 6 0x1ab434486228f03038c19280f7062a1e32336c1cd1765078643981e10ac21e04460422590e62b9c1c2885c83c319cc192802f0cda21cc1fe83a70752089405e8ae703c22d5c42e478186f20e146c5885c8eb70c043694217852e0552103c217040e1e3223ec55b071a11f2168c55b07160b423a9c6bb0d7a32442ed839d199911f60a2836284eb09d43e1443f907e10fc308847d041a20c43e4874381ba1fa2379c5650c4911be33e8b230579045e26f856b022d0af618b8aee8307205c0c1804b057a07f4424898f04aa093c0d580aa857b012c0828109021a094c15e8d7511dd060e08688c5092e040444c8183158101163888bb7008a0414379822b03ea094a035c46f00d51cf62b5895c8e6b102c31246b78d6e03a2392c31b06321fa2303c5690c0215941e385ee87030eec2b48aeb0bba18042b28575077a0fca168c27f06c101560048be105a2015204bc8171132234c04b8381126a21221c0c3bb102e22643018381118a1f6c39288bb021a295c1f385690b5d025e46988171132089c04b88c50c0e08f439e46078fb604343a98876812f08f446980970fb6181c26c84dd1176102439a4607877608f43a182270c0e21dc080875386620c24424816b10c11d0e24f88150769025e04b807c8e7b212406d84f710411cd66a488488e4b193410c88488e3725646be47098a9e1af2382c43d127d1ba625b8c54884f004c380840b0ac2132c26a84df14d218521dec40b0ac218ea04fc6610d161a341f483bd013e109a220c40b0ac21102373c313070a2a62370c5610c491b7e51988c48dbb15a431146db840a205a36bc0590da51b560e283ae8da70e241c3809a85eb0bd41f246d18e020fcc2808970888b159c2b28ccc80d7149403583bd08891b3e19e81bf075d1b361de892c8ccf31fc439442f92a2198c333830b061a2a8c35685bf004210bc1b780aa8d93125c26b85610816150c4b844e189c204ba363c073003d1b162ac81010f611b0e1f484008d6f187415c4367850613e40a483668d63291443746a38a1e141c2a746a1912e297234fc63f0ab218ea34ec865110a1aea34dc63f0c29035e34080d706c51a5e1fa86010c7617bc20583f28d2b15b41b2468580ba120403980c28d071204061466b81e2037c403465f82aa1ae21b2c63b06ca1892327c3e707e2327c437464987d2178460245578ab2102c6a7886e8aab165c05f81b9013505560aa8554839f05542ab417582aa073a07fc15501fd01fe0aa807e829f05540a7401f82ea007a0dcc1b9003d070e0e1801e8a93152400f45478a8e007a29bc537003d06de0db801e80e701cc00f407780ee007a0b6c16d003d0396072801e81e703cc00f40f181e2007a0b4c169003d07060e0801e837f06fc00f454f8a9e007a06cc0d9003d037e06f801e80eb01d400f407980f2007a2a6c54d003d05260a4801e828b051400f4147828e007a000c6db000118ee36880008c4b1b5400046238da6000230ac6d7000115ae2b580008c0b1b8400046018c0200022b7c56f00010e2e1c58000871b0e340004389871200021c3c387000115b62b680008ae315c400045ff8c0a00021c2c385000117e636680008bcb1b2400045c78d9e00022e1c6c5000116e636180008aef1b7c00045698bfe00022b3c69f0001159634e80008ac31a14000455b8d4200022a1c4d91241021633280848a83168443a440d881a167229ec8e9114114ee31387348a5314a43e040b9817a02e209fc8e9027d146610686e68a17007444e44fd8ce61922203c211080d13e618c87aa89ef0eec3ec44c189d22e8a056c8b1015912865d889a887a31a5c25042c38b620f42006c535001905f6189817c83b70b0c0ed4291816a0a4225fc603103512e61dd80bb17e90c9e08683268563150415844a18c4e33fa247c6bd0fea1aec2ed82b085430a8400f44778ace000222dc54b104900365a9800c88a711442ee4443848e074c3b885a1137221d421744318e3e23bc5de44218c82191422e441b915a00021fbc50907ed066e0cd8134849f093c0944413887a1712205c5690001015e273805681cf039c00f433f867a03ac06d89590f1905764398b53067e316c45b8b5302ba1af435d8c910a1e15ec30c8001081628cc460440d8dba15da203c2fb01d10fde141836687db303c20b43db8b66083c4b543d18b5a1f221e3c1e70c490e7629e801e85530aa400f421d8a76007a015c21d004a00ac1bfc5e505f627cc07442b79076225406d82b7101221fc0758778856f036c19c811f01d61de424282ed03f60da413c8af704ae110c5d68519097d04fe09f862d0c4e0ada1bbc53f13950dc613f8b3700690d661ed86a2869f212447a883486670ce41d443218aca0dda17cc83f05eb211463f883a84c319ac2e0802309260982177c23d03dd0bae461897f0bfa0fca172c1cb14d50b761df83c507921c6a167c2e318110ade2a084e51a310ac62878b4514660abe29a85450f2d0ab619e82f907490aa60aa8708854f0bd410980e885031aac3568e230a4e0dbc13dc803100204c6098800081eb00043df881704f61a1440780f5124a007a07ac80f01ea2a84406427b902e201413b827b10061a3c140873310190a06402827b100628d4055427b862625a43508283147e27044064277902e258400f80f5147e2032130c1f70ddd09261eb861107a9))) (q (q (ReplayFast.packedGroup 6 0x3dc071880708861a64186810514fd16a66898036899b20dc05582dc869710ac15942dd90da0264007886d106e039c3e383d9099a145c225884d0d1e0c243568c23094e072416e8afb020a0d2c197408f8cd6023c17b884c899b156c2e54037806e20120dac5db167d06662b5801682eb00ec297892c822f11fc2bd4037801e00dc08b88770d6a24e42d48939036a07ec35a86970ffe286449788670ad21abc437840b077a0fc426e86250c021334587819902e91abe0fd8aa3143237ca34bc939036a18a408f865983f62864497825704f2171400e80811c2226b2040c6ff0f12013c04080a50cb105d62cb80bf02e9045e01b8117013221b441b8e23109a0c4c333c3450e91196e09184ab020226c208bc83701de045a2c1c36d1099045e0078037106e21b42968dab0cce1c744338c35022e11b4240852d123621341d08be70d562a5c32e809b078a1a340bb8aae822f21bc43384e90a5a246c426831305a22f9c35583b9078a1ca43ac83eb161a0fc408b8cdc806f201401b87030f8e003c2c1862903e706cc0fd86571b562a8c5d681f304a22e444fe898f0d5d18c63ff87da8b0707942c18876898726e44d184c28b071c0c00788370b06186e055886c8b0720dc25283d90a1e160c0dc81c301360e842e5c08f1099160e081855b0897075433543d9831e1aca19fc9390fe90c8643b893903690c662b485650d2d0bde2ad81d4831f2f9c3558a97078a1a34347818e854f18fc1de429585c20e3404d400f801e2112144c1c50c0a0e141d44169838206dc04d827f02d20d7a118c3af040f1e4c1d442038c4a0eac2b585e883cb152449c8b2e83b3186c30c87a083ab0c641b3400980120a54153415d870a188a0a6c53503960c8208ec6d30c4902f65a9833700d30ff4015c66d0da5003e00788d30056057202dc5490d7900ae01580691026039c0558c450fae22dc0e9831f160a016c08e81810179016e0158069102627dc02d411d8b96277a05ec873001e234c2bb86b50ea501a6439887f1889016e00788d300b621744398577070a0472015c0690056204c05e87d70356102445b878b130a074c0a8812305d208bc08288ab04a102f605e8872805721cc00788d3066e0cfc108863105f618e43c08317089a1b942ed802a80d307640a688b703aa01a43eb41d583b2053445b8873001e234c19c80db067e204c17680eb03ba12ac3c688c109120c5419281f104a21ad40f2823307b105360a681d910e60ce419b87d7102606ac28382ed130a2b0c0ea8105024507560d585830ab2225447181ad0dde1bac3ab820303aa238437b88c107d608c42c942038ab223dc4bd84630c82157c14441d990e614842928515116e076419c83370fae204c1768ac3035626145048b050246249418f88950202041446084630406014a0ecc521116e0536071878103e2081c40982ed01de1f5c0d5898504a207cc4c78122817b03ac19c80db0f6501864b080e6801f018400787d701de22dc29680eb01b61e34439833912be1212030c00f01ce1f5a007c873017a003c1bc838510ba0c244a888c10da60274030833710262e044fb832f13fa040436488b712361c844c24061801e0de443980bd066e204c1c286d310ba0274347830901422e044fb8951065e244435482f71182040456b88b700a62252007c1d9001e01840a68a35121e21742ac844586260892144c593118108962ad861506c2189416d8568829b21cc007806105122cdc0a688b712360e8442e414d90e602f419b88130742217405085690bfe188c30a86770ace1594205814d04490e8618982d0851321cc0078061017a0cdc40983ab05c617a414488b70ad6185431f82050cb615a423686250b3214fc2224289923614b4519856b10ba23042ad86e0801f018443980bd066e204c08f81d9001e07141d585e9015607b42b5885d0206185405085370a8e1804666400f90e6076403081ed001e21720f6c31305a211f42f4809b03820eaa0ecc06110e602f419b881305da2b9c42e831303da07643d541ed90e602f419b881305da195c31f8ae710ba01842ad8615077a188c2ac88c10ad208cc19341d98cae18fc03ac55b0c2a188c2b0844a80c321cc05e833710260e7c1d087bb0f7a25841768ae7159e25ec58d82a510ba11b431f88950626156c1b183610292079c6228061051207b4666814500ea030c01e8b9b084615a40ec85b48f7b003c42e855b0d32311420488b70f1703dc071878c85ef249c17b400f90e602f419b88130d1e1aa44fb8b81146a02ac58288b7124e003a2d5c83d05e208ac5d340bd817a1ef42d5820b12c202ac3c547c1870a0d822d5c5ab13a221723dec0bd0f7a1e046228409116d1ef605e8c45005e24943c6859101c622da3ddc60510e505165328145013502f6439860501791ece242878c8b5721cc05e8605146a1a3c0558733116d0bde2d5800f801e24b2112c8c1021a27c444a41e186f213245e181598ab21a6a05ec1e110e608941d383a9017a2b9c42e83130ab61ecc0ac8b5683c3078443982f7070a1b4c42e82ff146a07041d742f790e60e9c1d482f70bd226240db8a3510ba0c4c3d5c55b06c51e9e0e0809a8f1728fc45b41e190e607843c3878b0f3f0ebc3c9c2ff0da51e2e4398387166d1e1e1d383a905ee2cda0f0c87303c208941fe83a707521eec0e289a506de) (ReplayFast.packedGroup 6 0x76c0f9ce23015d076e01b8081066e17942fc84770da607341c4895d070a106c03981a90b16151c061825d0d6e25ba0d4c43b0d8d04ae26b853f0255023604683a8833318142ad86250ce6089209dc35306aa09c40ed813b1599045e302855b06e20d841af831b029d02d619e8140810300dc04080b50352003c08b88170c0a066430a863f0db615a41c585ff05da189459b8dc90ace22645bc847f1666166427184dd0a1e1b7c45d41a9822e020405a8817001e156420588c503f60bb40c08dc90b8219942614117810202d440b800f006e18140a881990c2a18fc36d8569071617fc3128b370cea156c2b383ab10c22de417185e9061205dc4fb8b891666003c05a8817010215a40d4810d156e089c115811707ce16bc30583f909c637cc45d41a9918a137426b88990c6e22ea0ccc379070a1b4c430809d0612254446289fd065e07f465381010d9222ea0a8c817023e18142ac856b081617a4462810d11ca2e1c1bc818f075606643d681a110c2261455440b5810202d40a880370c0a06a44008ae710060e1422241a98ab2102c407810d157e200440684c50cc20a040554151801e02d404082ed03e502d604080b5006e06a408f860502a2063c0cc81ed9c46200a0d4c00f006e07b43028379070a1b4c40183090d1e1ab44a8836d101e06a41f28c7f1012137420c41ed8c0a15642b5840b0bd2203c0f6818f1c4609ea0f6c379177d066630283ab166e0e841a1881082a318141a040b5801e020401b8605016a095c04c83e50c0a06644d18e2302a2185431f8657158e0b8c2ff81ec82a304c430285590ad6102c2f4885907560c9c0d0822f02a1095e01b86050682063a05ac081023e00dc30283890da617a40e68b6d006e0e242f486d3070a0de408f860504ae388c217809900ca02d426b84e310b221ec42840b5839a0ebc00b8597089202d429983230d6e2b6a217c55908162efc42c4257801e00dc36981cd070a18140d483e50206143c1ec418f838a0eaa040c0810c62063c0d9c0ef1091063e0408817001e063c17686310366196445d41b381ce2122040c18f006e181404087bf0396200407381c306de029e47a8802810302040c7800f006e029c25281b2814f07ec30283e50a5a36aa040c00f031e00dc2178493014e07140fd86050fa2267c1d582e313b207ec6d58517135a095c13c8bad0101124e0738727001e00dc30283e5133e20ec0fd8dab08fb143c51d87d4885f00dc1c2842f15ce1f12217c037070a039c20dcae71069063e01b818f0c6208c4424438b8ad21594300862286af159c2b28b78840f04cc2cb418f806e063c10381310462388c3e242318c0a072c19c8230840f081c0c78037033318147118835070a1e1c1a181cb09ca2dbc1d5865d0bd211b40cc4207831e00dc1ab8605040e1e1c1a181cb07560bfc1f28295186a21021abc0370c0a0e1410342e189021f52103c3e5123620d20c7c0370c0a003c0e281a905c2063c55c82070da9063e098860500ca07141ab818f0f0d0d5e098860500ca07141c485e90daa063e19c87c50d1e1ab4081850f031d0b8640080370352003c0e2860505c20eac1a0c2e30bd20cce32b856b0d350b860e2860506f20e141c486d3070e17a404e83af068620fc1ec82e10a1e102c26f855485c32eb441a8841061223cc53342dd8c0a156c18986250d020d8c2b584770936053a137c55b1a7d08e626b812b88161b24095859683db2cdc1d541c3870a0cca0dccb49157d06a601b81c50156181439383430f3e00d20c6c38503d9051e30283850069045e26384c909f6124c3c1410988ee166204fc47d05a2026a01bc6af0f8e0b7401b8247001e042408b81471272027a0a3c1470d6a1fd40844147822e042435787c705ba00dc123800f013f21dc1b7895316021ab446e86b3106e0ee433189ed0e52143c62981f70e6221bc217809f156e1bb411c41178212042e0558836821321b40848939106e045c1c54109801e0b744368c7f10ee1a5c00782dd021200dc35787c710da31fc4338ae7109a20dc4df850f1846129c0a3886f021a2afc4cd8b49021628820a3c3130ab6158420584dd083616540d081b90386227c094809b028e00f4679826e821321b416e800f0212063443b81179272003c35787c705ba308c1e483c503461ad463f8867035221bc086848b157e28cc09185591692143c0d0860d0d72045c2cc41a98d6a158420584dd077a189417081a91a6e0e3c2cb41a9881615840d1850f161e2bd4547865b0c1a180453a81a911ce24b20c6cc7f0d2d04263578341001e00dc16e87c710da31fc1c5893910ee14a439c838d0a1e145c61183b907920424437810d157e266c51083570217190c631410990ce091c20584dd083616540c681a10c9e048c09485a111ce0424085441b881615842ad846d0902195431f841b00010e362948af50e6e36ac54b86ab079207dc34688f687170e2c02dc6b500b50e2e00782dd0d5e1f1c4368c7f10ce21dc370886f15ce2afc4268559062608941bc838b071a254404d8663038612045ae86aa8dc3102c26e86e1052a370a370c1c3172d09be2ad838b00020b541374295881615842ad83bd052a1892357c941006d1a5e1b789528b531ad424742dd85ba0c82266c4770c490b762668037106e0b7400785a90b961f1a2edc0e3100d172e711884d0ab6)) (q (ReplayFast.packedGroup 6 0x193c080856109a9011e41b86b5048e112c42683091702011c55f810d12a22adc2ac8a5706f20dec11085df083d088635a8569000218fc20f4047906e1ad4225884d1702091c02385a111ce27d459c851d111a187a023c86f008e219c5c7866a808f0efc23a89c307fe011c1608910842f005c0fac9410f8d07ce0bc855f1369062e23a8bd500ef1a7c32a406385720acc03980770be6018a0abc877001e000c00b8157031620dc2e580aa83b70a945f38dab152e008449f80af08e606bc0d381b58ec619720ccc475054a161c5f38a97035e069c366418b9c16000a0abc7c71292042e51f8876802f005c40240c188b61aec5dc81b480df1aec5a386bc802f000c007801703f6030200bc06f0006003c00b86b502ae042c0d5818b10de15840cc850f0d7e37e42b681db0b4216fc1dc849509b2282443341db90de164c433804b08ea2b5c5ea81270cba0b040c382f11221066624b81ab1446219c26c89f8831706ac4718985094a23840838a75134616fc5048c2082af01bc001886d02ae06ac4718a0d165614841a68b390246219c4378cab091204040bc855902c722343d8415780de047c1a28837090a19aa07ecc910d76085c35e40b39346195c37582cd0e1901be03780b30726003a059c00f000602cc037871d009d01be05987c7002e000c007883701de21b4353852115ea1c7c027800583ea001437586ef0e821bfc3838521035a1c7c57a8c7f0e6e0f1403780fd0dee0ba421840fd8a420694449839506e6058a027c5210e3e2bd450983c5167628440d689a30dd623dc37f804f04a623bc2ae839481830e4c567892f14322c9c20985690b3e19944338279061e2b3c4bd8227045e11ec31f8c75106617ba059c7030f8d005e00b8876815f0a942c38a970e0a2f9a040c2a51b5617142e085230b461d441e54017802e047c0018b6b106e28d442683130132199c4364017802e34443e340378c7e25ea00bc003001e21b45b58805028621da001c037010202bc00186050cda1b4c00b408d8bfe1b72001c0af01021ad401b8605001e1fd400b86d30006073435e8065075e143c17f8133077a28cc0c540178d6a18141d4808d0c2a163435e4003806e181404083850da6073405783af018202cc001883506f21ad43fa815701fa102c00b84dd05f1055e01b82ff001e0b8c30283e50cb22002001c5490006007a061c95d0ad61892057c0370c0a020435a80af02a6030c19b87f5107e11a442040bf8c0a066439e818e815f00dc1c2837901860cdc04086b50c0a02fc19e87ff048e02bc07e8133077903f66c58840817f020401b80c3066e1ad430287f502ae102c0a986d301fa02fc26e82f4837b2cf436340fd8c0a1ad40ab8153070a158419b853501f9055e35a8605091d03f62a281bc8187020435a80370c0a030c0ab80fd0c2a04ce35d8c9103e503f60ab8081006e181435a80c302a604cc00781db0ad20d0c07e812f0d7a1fd428785890b160194110892f142220220edc157010200dc30286b50186188c35e854503e61aea0abc081006e181435a80c302a6123a099c081018600dc0e581570d6a181400781db026618920edc1db0ad107ce30c857a8267020401b80c30d6a181431184770ad600dc19c80c30102072c0ab86b50c0a003c3fa83ab05aa0c0c060813303e620d40ed838b05620b841f282b7133e20020f9c72b19d232442bd41338a9204cc206415781021ad401b8605075617a42b586250ac2123a061c0810d6a00dc302800f07121fd40618343001a1aec35e80651922143c51981570af618641de818b84b2203a0abc6050ebe1b0438082af0016004c2b0840b076a134a061c0810d6a00dc3028397001e0ce40ab80c30316053426f83bd1666076c3008af2831700dc3698605018613041f980810c16055c19c838506f2003c0ed85690c9615d431f818b1069030e0ab80370672020435a86050fea0e141bc800f0ab2102c2fc85c703b60f9432580c283b724bc01f4157806e0ce404086b50c0a0e5c1c281570b5205342b084df166606f63af896e83170fcc184832d044e200410285ae82af1ad4205848e818720d41848841065a2f2c11383e71002278c2f74081806e0204061860502ae0ff4424415782ae00dc04086050055055e061803701020cdc42441538ac21cd2065c2fb031d030e0618081006e181400781f30196076c54080c3010200dc08bc60502a60eb2065c1f30c0a062c065811706de055c1d681cb166e07343e182bb052a1acc4a986ad11ba210428d86630cc21a2c3b9864913da291455b872f0495055e3028152822f0bec40840cb8c0a062c0f9833d022e0dbc3e1895f0d5a2c044ee88810cc6198401081f70dde04140ab80ca822f156c3028371006a0d840de8673099a045a0f9c605031e054e171833312b9030e06180370da60e14040860502a5076e12381f282a719b41238337015e0db41a740c3806e1b4c04083850c0a030c33683370835030e01b860501020e141c486d3070e076c0a985610cda07344ae8257018611b42c786550d8e18fc067825f0c75030e03985990186151c12e82b901d2187431a42578aaa005c287846d0d56195434482a682a719b419b895d05ca07341bc807312ba1f0c12b86ab0a1e1b1c0678153086e10ac2a942578cc61a3c54141db806e1b4c30280810cda00dc0408385048e) (ReplayFast.packedGroup 6 0x11cc0ae81ff14c62c045f1893e82bb36ac2be8080828b0e142ad856902ba023431f865705c60eac0db87a6827b20040df803f02732b9c41a855b070a0ab41d28301028a0394392408b8046005c001800f0aee192c0458b1b107607ec2b4897b159e0a3418782790b8218fc5c88473044e19942f78c751b35022e2bb86b50e120f9440080470f8602d40fb81ff18fe0a34400883b0bee03ec1608c6308e618fc16586430f42324c0458840816b0a3450c85c1194e169407d8c6305960b3464e40a58ab60572049c18113f901ae2d28cca80af1b4c0db815e807b1ad42bb856900be015c05a86d3011a18944e4819b0135008e007892f001e06c40498139002e000c01e89610fb6205c0d580a5066e26e423a802303e207dc03589d117aa0e0c14686550cba0b044aa88610c820a6409e892d03120d4201ec003001e005c09c809303620a044dc8ae703e207dc0ff828d001e000c14a8217007a2c5214aca3f16c10a0640b833704f725646a44271866e0704180895d04cf1b4c0db83a883830e9c0e083ae8363003c49786b5002e024c2bb8c910d76003c00181390af61af428781b101fa20b40d58a23014906c62bb86b50d761b9c12e87bf100626e40fb828d036107060e086d284bb21fc093c0df01e210d2049c1390006003c12e87c3109226e457381f103f607dc0ff8801051a00f600785a10b7e000c00b88e7140e085c1328177034e2e6c4ae8127007a0fe41fd809304ce2c2a132c7471ad21c32093c0af024e148c28542178b42382410b425d801e24bc35a80170aee003c09c85a1000609743e181ab014a11d4035818b051a19742b084591081097e375805084bb1ad42bb85a10f8626e4146854103ee1c241f289f5042d06c62a085a111ce1ad45c0870d0dd61af4287854f15ea0f9209cc00f04be06c4001813913ea097407341398006097c0d8813900c2226212fc25f036304e400b8003001e06c441d884914aa2b9c497896105c620d401f81bf03e906c60078139002e000c2bb86b5012620ec23a892f1372200401f81f10cba0b8c132826d044e016462c86d3036221020fac385074904e6007892f000604e4138881712c2039c0fa427183ea097e00180170aee1ad407380ef01f9092e06d8339064a03ac18a843283eb04e4007892f1001057e2bb83a882730fe40078017000604e40af81f5049609764b08b2484a70404082424b8b4214844dc81f703fe1cdc4738af5078a06b437587570e1a0e540f9855d07d62f720fac017000615dc35a86bb0d7a21fc22a80eb01fa038c21a857a82bf003c00180170272057c0f5c961109106c62b08017067a003c2d086230c4a18fc2b885e312ba089c0d8415f802e003c001813900be16842bb86b5000e20d4184815f107e139c0fa81f103d604bc2df83b9082a11b432a863f016a1b4c24386230a9628b205ac1c7016907ae35a8017067a158424b80ed044206c40f587428443158435a857706022574369824a83eb26e4007415f8b4214844dc81f703fe1cdc365855115ea0f1463b88f682730cf40df80470e4e039c424883f0a3e1ccc4dc8ae70d661a3441a829b070a108c3b283a4808f06fc19e857707521d6c36740178006003c00b8047044207d4433813904a61ad44a088370f8e285443681ab0ad211d412385070a2a14942c2828d0caa0b042ac863f00020de437d83c301c603dc0918b99100d04e64338475001e16844dc81f700d616fc4fa828d0caa1974160886d0c820b4c14e8d110f8e06ac1c18a43125a04e40af41f58442011c00b8003001e07d4129c96110ed07d60fa85690d6a25043e3825d10da20dc129849709b20fc446584fd0d4109764a087c703ea14840d58b2b1956048c43785590202367c3d841f587f2091c0fa80a58b4206ac4dc81f70b7e238c14680a50a1604a2052c5510699014637f877b00a2158c052858084af0ee450f424b8ae21892122c41d09c2105a117c9af0489088641b861b106e08bc3e38047002e000c00782210ad20a3412581f703fe31fc146824710ce193c12b80fb920603ea12bc5f718c618fc4bf866a84972a8c50c85c1194e219c2cf85a50bee193c2d78575044e18fc1988c63120508863e382470b4217044fa81f703fe0a3410bc8e7140e03ee18f80fa829712440a5805082af147c1c64105844e0cd203dc5690b6e1a02023c221001e000c10b81ab008e21b40ab8017106e041442682530d6a091c2b0849700f6219c26c80f701c6048c4fc88070202143c39f856d0a85041641b80f701c6201c0918105088508860078003042e08842d08157008e21b435a8017048e153c35f8df909ea046c473831f05e6108a110c003042e092c1108253924a21ba110c003042e092c437811f02ae011c43686b5002e153c22d86bf1bf2126412b85f70d6a1a741238253109a0c245c08d8b156e0de41bd82210ab2170c195425789e20f8a129c6b5089620da125c003042e011c4368157002e092c0d584970ad2047c35a8247106e094c426807b10ce136453c407b892e288c5ea850f0ab21afc6fc807b1071094e3b889b28497125c2b486b5048e153c35f8df90ada20e42c9814910ce213403dc475023e035426a83e717021974160807a845f250400b4047801e000c0ab8017042e011c0d58521142a24941a681a31a5a32ac5478867024621bc244888d0ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c05b8a35106a156c1c28699022902de05b80c0822b050c41f80dd81ba03b43f440fd8ad20e142ad808d014a27240ca40fb8466278c198818512c6108a060c3d904f902de28f827c807b00f43e180050d4e008c00b880105f602dc41a83850c2627240dd82d104fe1c9418d835f04260d2c0a740b7800a28d400140b3875a0de4369805904c6094c09a403d807a09f43e14045870a01141d240b1901a215c042c3850c2501161c28168807b003c00280230006147c1ec40058046000c0078005008a00f404280b1035602cc45d8247160a060c09140b3835626142908af501f902c65988137015b218417b8d48810b008c0028045002e1f6c02bc0eb067212146b2403d800a011400b8003001e205c19b871b117600f43ed8057142a226429081ab02462cac6558101030e23142ac834d0a3a2ce4244816280df084417d83370f4a0ebc1c286d3015a02c405b84070c3a0dfa02bc005008a205c0118017066e12146a4403d8006008c0028045002e0cdc38d88bb04220bec00780e701d6036c290882103a6285444c803d12860f241e280850955011600b80230006003c2bb86b50d761d7c35e8c910a1e01bc02b8045035602cc2528bb9002a002c0098cab14461de42ac80c10ad2164c5b186250f2e0c1c31e40c18356261451185a1040a0a2c2df8641033902ce0d5850f02de055459584f51956048c4c2819f030e1dfc558811b15ea0d340598a0e808b15dc35a86bd0a1e1aec648875f0a9e06341ce816f15b60054005801306122eb44fb8b8115ea28444d180450e9637cc3bf81af08f60afa02bc02300de005c001800f00ae1ad400b8577004603bc411405780ae15dc35a86bd0a1e1aec648816f02aa13d409983390e6e00e438f8af513460f142b488f70c82081202bc6b50aee324435e875f00ae0e7419c8cce80df008c00b8003001e03ec03781ab0aee1d7c35a86bd0a1e1aec6488cab035a288c2c3846d025205bc5dc80c1002a002c009870118ce0cdc08a869307621b4c25980b7082904a60d58b2b0e6e2ce40918129079233ec0cf406f8d6a15dc138806e81f72ae424280fb00721efc339863881f703ec09dc0eb01b61e12099c50f02de055427a873715ea0f241e2813303e2092c1928673007104ce53a85c0807b17dc22f4005800a00f442440518ad20fd430085b4807b008c00b85770d6a1d7c22d8bb915e50016424883f007a00140018521001e014457a871f0f8603f65b881a311de15e2028c83f0006148400b800f00a21f0c0d58a33142a0d346558123108220ec24486c480a3148435a85770b422bd43e181ab146604a450a834d0346250c59c8841003a19a40288561016a1bac31182351555013e27f8364800b008c01e8003001e047c07e883f0a421c7c57a8005107e047c02740fd802e008c40080fb867a15dc08a8693038e1b4a01ec03d109102d61bc8a7d0da5022e17d86ce80af15dc0e082ff00ae17a201ec017004615dc35a875f192200de35e839d15e5008e001800f007a052c01e800f006e008c001803d001e022c09d88ba8117005c2bb808a804700f40078023006f12941c94023800600f401b806b007a091c305800f05da07ec0118569002e15dc35a81330d0d01ae58d8898806f003c01e802302ca00dc00b857700d500de1fc82ed03f615a445d87db154609446f98227006e231440e85c08117000c35a80fc81071ad4384406b802e00f4176800f03f6091c011856900061ad435d8c9102660a5c2bd86230c760e242b98a170a7500f601e8003011609dc007808b0106005c011803d000603ec4b083370fb606ac471828d016a226423a8bd507060b0432a806b13a221841848b810e221bdc496877f0b461a441308562816b06ac1fc80b51176048c029c101021a014c46240b5835614845198af5016a2ce418f812903ee07fc12f40fb8106008c01e800f0116000c4b080fb01de345a035c1f11aa2171459d85c1018a0f0c03540fb8a42284439b889907721ee40ee88c48107008c01e800f011615a4001816501f60a54152808308ea295416086550332144c291829b1676109207dc7db166203ec63f889881f717dc1fc80b5051a07dc0ff80fb1a92059c631416581ce00f2045c03d004615a400b80030aee1ad435d86bd08aa192c099857b0c46029431d837907122eec3fc808b01fa287418a80f70869022e12e88030a760c2453d403d8116003c001803d072604ee2908258807b022c00181eb1002022c0118569002e000c00785770d6a00f43e181ab031620ec2fb813b107e057e0918157820204340298840827706ac29088f116561cdc094846d1b3611aa01ec6b50aee20042b4803f000e20d41848369051a00f423a818b0caa0b040d2863f0e26188c3c883790c8e0cb4348813a807b20ec0ab883f09ce00f20abc83b0a421cdc1dc87b9027b28cc420408b8006003c0458849027a052e0fd8dab0a3e0e4a09ec003011621240078023027a005a09cc1bf027104f62b4813d0f862b9c152828d106a156c1c2808308ea295432a82c10c7e066428980010a460a6c2ac8b3b02ca2f52041c157051a0a94573815f033607dc0ff81b105361974239814b01060b2c649846282971974239890304ca2e6c285814a83632c045f18beb127d066e0ab828d054a27b459d808102ba1aa43b981a705821c320afc2a50caa) (ReplayFast.packedGroup 6 0xc2b483bb00da1f1471180aa80db000c189817d0d02217c6c086a507a9004e02987c3106e004c036860515ce03f441a406d800615a41dd807b10020bb452a883b0c9a17d432b81f10c7e01b203dc961067a04e2009c07b017613940e58605018a1c9c00980ed0e4a388c41a4013800615a41dd813310621f2407a820d17621fa434083770aca004a07ac003077617545758cb70c0e30e418c40c5800617ec22b82fb067a09b436b83ac817701ec41d856908ea02ec3938679146a149c41a857f070a156454580008177000c2b483bb0e4e28d441a855b070a1a0434c84990251029e2b3856515e501ee001864d041a0372029c07b10ee000c424811f01ea02ac062881705da014c05d88991332029c07b82bc814f000c1dd8569026e218418480bb0c0a04cc07b80e3104204d45bc812b118a04341988227014d04d600183bb0aca0c641c58a1d044e0de442988c48267159c23b853309322ffa029c0030ad20eec09285f507b613dc2378bb100a61a042ad8860818b000c1dd85fb138e086419b85d30c9a30cc1ee84b5047a12c437489d280a7000c0c0812509ee014c4108bb7018a2aa2092c00305da0eec44c865700962b5c31f899504a903d6001884907761f84071856901ee1e5441082bd0d020e441ab407b80f620dc0558133024a258400180bb10ce012c09a80f50d6104961b78143100a000c05d83bb0bf6271c10c81250ba60fcc1ee80e30dd20ec460082390b720baa0a1c5270d6504ce001811f02660d1423381358b0623d4426413380061f842b483bb0bf6271c3d186f10e2e2b942b38499049a08541d84125800615a41dd85fb0432019c2e9857507ba18042ee40f38356149c5118866814f12e40f785ff052501ee05380f30156049400183bb0ad204dc05d813316e2068c03d836d05b227dc5f1870e80f7000c3f080f70f2a2e545fc839100f6159c2b2801482672b9c0c0898d10a1049600181ab0a4e288c4b08a350fc21934428892501ea2242083c559064d03d600183bb0626156c50e40f3826603cc07a883b10f6210402586c90202049207ac0030ad2091c1dd864d0bea03d40f881df05da0dbc4af88811b360a8c576815b020d03ce293850701e620ea099c11f048e0d0c09982890c0a20d457380b6826703cc41d811b80962b5c23a8b9b0452291408d41299062126c3e487e882370fbc4888759035e1df415f40f3800615a408f8247077619342fa815703be2edc15283e71b3609d45f88bf3098e157c16482270cc219943a387130b6a1aa435687670c7e0d2430b40a780060eec079856902361814094813306de04d40538137870a0b7209ac00301760eec2fd82190ba60f741c041338c0a01bc09881ec8253000c3028569077620042fd89c71c4620d42ad83850e4a054c3128681108215642448abc8237047c08d80b112c2045208dc0030a4e2004283883b07ae25843d141158006119c6158a35172903ce079802915ce02ac088c801106a02fe1c280be805318140148239038a02ac302811f028e00d4420883506f2362a079c0030ad20eec25280f315ce03842fd89c7015620d42ad83850e4a0d8c340836102922ec41478209198103ce00180ab100203cc1eb87a281eb000c308885b017620c2079c003100220ec17e87a308ea0482070cb15100103262dd8002818f03dc40340c19aa6093c5ac404380861002057c0ab01c1008e4008841004620ea040cde500fb0f9441f886d04160a0c0ea8b0313a201e41cf80e8808b11942cc403d821e0442018c0f70941008e3dc803100f9005e43f80e301ee1de2007c3370e3500166768b390c41000e0078003000a011400b80230a4e06ac0574023808a000c00b800f000a008c01e80ab01be03c418f8a3f0f360bdc42b80a10102012c5228722813f15842b3856d0c49005e0228023000a000c007809f0006005c00286a7007a011408f80b1004628fc05580df01e212143cd40b1866e03d2022c017004600f400780050006011429380b1018200ec3e2855b070a1a640a1885f0fa1030629380eb147e00ec07788570ab60e1434c82d68163001400180450a4e008c01e8017157202c43df82110d660db439d40b18a4e28fc01d80ef0162215c1d089c8808b000c002803d147e039c5b0403d801e0014001803d008a149c0d580c1015f261404c8a23015d03060028003008a00f4011800f013f06ac2938a23137e076a022c003000a00f40078023002e011406440818d1e1aac354874d054a268c139808103fa030404f82e90ed2195c47b82c7059a0c44063835a818306bc2be82c1013f24b4386874f150d011615289a3008a1a3c050830913ee2e0407986a914aa279c23a8ad705e22abc1e186551222072423184bd170d0116123811f068620d402282e305fe17a45c486570cba027c0bb847b060e27f416680c081e720ec139883f0d1e02841848b810d52055c61280808193003c00180170046001401e80c9106a03cc08a847505820662079c2f7070a156c28f883f15fa03cc3f4411587b2076a064c68f06122e0435581150236295423a82c10caa032460182f282372e0434786ab022a1ccc41f86a9054a20ec0af85a111ce15042df841f0c8224fa08ac1af0afa06d2040c2a50102057459d81af058224b2060c90304c902de0e082ff04ce17a201ec0050046005c001800f007a)) (q (ReplayFast.packedGroup 6 0x219a085c56901ce07b4009886d068a1f1c0c1864f03d501f6062806702ae04d435a80d10416344c57288670f8e0934009886d04ca193c403823d03f501ae0098023021621b2013c837004715a4009820b0046009c35a82d70aee04fc03286bd04523244287806b02aa093428084ff042a1894219838904ca03ac08c803909e61b4426881ab165605c2035c129073a2cfc58d8c66804f008c0da807d004e076408d812500d6205a092c36f0569046e51f805705861f6a013c569004e148411c895f05861f6c19c826503da082c09980db03060ecc0ef4027802609942b4820b117628d442b8bf90ab60e141b089610d02035c1418287004d01f60da80230ad201f40ec811b147e205c0928b7a8237076451f8057102e226408d87da83b3004c406888f0446046c3e8407d8ad2082c0f6826500fa08e451f81330286077c0ed882107ce231452b80db021a1f6a099c1ed041604cc0a783b908a2177449d81d9118908e60f6856904160a6410b814f0772265c16482ad0ace251c340407d802609940f68569041622ec406807d15ce25ec42b8bf90c7e156c1c287a101ad01f6009822307ca09940f6856904160a6410b81b1026e21f42b3824d0f3601f424282150a0232320dac13f0045065657382b510ad064e19b815f03060c5c0be83b08253083c0f686b504521af41ce8701002a07aa011c193002620fc2bb80370a420b5c35a8569004620041768129107611d4520869f0afd04a64008013107e04f403bc1ed04161e8404f80718c7e01c201bc6b5192200da011c013107e15dc35a8569041a07fc01b852105861f0c011883b08ea01dc2bf4023848e004c41f83f91466008a01bc6b5045200da05dc0bb0251064e009883f02cb28fc4244097848e025a0aec5690bfe064a09dc29b053a1ad435f820b02760a8a09fc20d066e057c43f80c5062e05f41d881c08277113c37440ed830604ea033c0c500cd00b6009829f05f60a3c01682b8813f17f410581ed07e2077c0fe409b8d6a065202ac20b02ae181a023c6b50d7e059409a8b62802701540778837002601542bb804709ca072c11c813e808f0154077809f008e004c2b4823f036a0b52023c0130aee15a411f86b500aa082c0778191041a0574003804707e607fc2d7807f0aea120c16f86d90c021b4c04d896f0ade189204fc05501da004c0778569047e06d441d8475013e2b3c400409f8aee1ad4106804703fe01fc24186d90da6027c1c58af2847f004c11f820b05a620da11fc2d70025064e11f819285b30c640f68050855b04dc0ad8b788557072c101423988ee14cc2cb42038c0a156c1c2820283d7082c2d7876f0ae9065609a815716c504860f785090556007a02ac0130d6a0cfc02a85690f8600e43e340d188ea048202ac2d90ad206d40688055032a20140f1cb1b10cd065635a8577010608a46488bb90356062c63340558d6a082c106815d018a019c0e08157032a1264126805481a315a40da82d9107611d416a8569041608340ae812102962ec43f480d104a506d610581ed03d6078c13282ad018a2ec40ef8253062e06d20f1c1eb0472058c24c8253005e078c392831c85b30a6c11c82d710ce1a8c05442d78aee0a52169c2d305450486106820b02410b5641d8b1b10010b4e14d86b5096e1afa168c8010f86279c41d412180ce04840a74055842a0ec2001c0550005032606485aa85970dd400142c988de000a163c43f0005025e06480968587032420442c18702000a15ec377000504fe09f800285770b0c00142b786b2000a157c3d100050ab61ed800282430484001416b82d6000a153c53d000509261248002842b085400142a38852000a14fc45700050106020800280e301c4001429d8eba000a14dc51100050a663f08002852f14ac0014295853e000a147c5d100050a2e3788002850312fc001427f88ce000a13cc70b000509de28c800284e70c14001426d8f5e000a054c0a9000509a6315800284cf1d84001426589ee000a130c8310005097e5fe800284bb1e3c00142018402000a12cc2690005094e63080028473216c001423581920f3a114c6510005088e27680028437184400142198676000a10bc6330005084e40a800284232a4c00141918322000a107c76d000508362fd80028327064c001406780ce000a105c3bb00050826246800283ff235c00141fd8dc6000a0fdc7a9000507de064859083db17d400141eb8c9a000a0edc79d0005009e013800283ab182400141d3954a000a0e4c3d50005070645c80028377280400141b78e8a000a0dac901000506ce546800283631c5c00141af93ca000a019c0330005068e38a8002833b338c001419b9a02000a0b9c173000506665648002832b32dc001418d9016000a0c3c5cd000506165128002830730ac001417d98ba000a0b7cb67000505a6317800282cf2d3c0014165966a000a0b1cb290005057e513800282bb271c001415b8b5a000a0abc6270005053e2e980028297082400141498436000a0a3c2230005050e1078002827303241e641378a62000a09ac62d000504ce2e780028257175400141298bae000a07ec5b3000503d62d88002818b086400140bb87a6000a03dc3d70005014e30180028027014c00981b30fb5004e03d801300a603bc3e3407b8026014c07780030ad20eec03d8ae70f8a02ac4b0813680f7) (ReplayFast.packedGroup 6 0x15e424801300ae01de1238343051200ca02bc0131002015c05f841a80af20040e280768027004c073801302ca09f202ac0530589004e0098055001228fc3ed807d00ae014c164815e80fb002402e8817014202b2038c053018a064c0af867d029d01ae152866301f5019e06f80fd01e20eda02ec05303260cdc0b440578146205a02ac849147e004a028c2e303e9004e00988bb00a2015402b885706d6065202bc00900aa215c050880d0162014c0c9816880ab1f4445d816b01c2020418f82ed08720022028c013107d011614f8053026e02ea009c0ab002602bc011818d0a9a08740b68015190200ce0048801014220d2011c0090f86200442080a1046608140868327176e326c2af82cd0e8d004e10080ae8013008c0048033002601142b480571272015416c85eb00a1015e49c80b7100a015c57240518c0201440f382ae80af24e435a853508ee1ae4038863a808b008c004803300261ad41058297018a019c0e0813502ae15a449c815d00ae0a4c02e806b07620994005853508ee189447c838f008901ae35a824d04bd0176062820b062a0bba02bc3131a6e14d404d401380261ad43538b53027e04ec013800d00ca1aec35e80b704521c0400a850f167e0bb42b48057013607ac56d830703da319c56a89f715862bd44c686310c1e0de4369832f065a0274477817b119100ce41b8023001201ac02e8939016e01f4369809d06f200cc01382d70d4e004c41f8801107620d4176830901262b543188ac300fd02de35a8135160d01fe41a8033100227dc18489390ad21ad403e83790da60cbc196809d007a089c42082d9029a25ba035c023001200cc49c856903da083c02e807d0da60e1c0e6848100d6090454881e903fa026c29a810880d701f449c85690d6a082c16c85b512de171c5fb405d92721ad41c28d370452054c1584033804e0b5c49c85690d6a004c105820d02ba07fc59b806b00fa0e24369895d00ba00cc0ab896f0a6a1af202ec21300fe0174341407d927215a435a8625071611dc4b7406b92721ad41c280c30755016e2d380fe806b2d4c6748d370a6a058a013cb5300b500465a982948013008c0048027002221dc01a808d0fb500d605b8817030201ac4c68035113101ae05b88170302181417685690416071401a8899009628f412a822700ae21845c088ef013a11e43698b5b07560f9c18185ff0bdd015e30285690026082c2ad8313070a054c06b4035802622ec2b4820b03da04cc03581df118a0f9c64f4011804e21dc0138023001202dc40b80131176181402b81310c6221841848b8113ee01f400884a316e22264504804b10f60684488803513fa23bc1bc8b6f04a901f60138023001202dc40b813110c2004c45d80570c6227dc5c081510c0a01f40e282a901ca1664045889908da13bc0258b5b097628f420289110782032205bc0b710ed009e00980090046009c068886d020614b44af80230012009c0688103002621b42b4820b0216246c426410b8ab60c4c34080eb01b60ed41fb84f882070024073802681a3004c302823100ca087c073402781a2004c0048023004e21b41a281030a5a257c009886d0a5a09fc2c186b28207008c00480d1004e03661a281830cd5009e01380130c0a026403240118026099406c80110899009e0098605038a009c0858ae7028a214440187c502062b3c021804b0302143c2388a3d0dde1ca4355410b802618140e28569041604c403e810b062a046c0818118823714dc2a386e9039104660e28605012e1664148801f0a1207242238b3e821704c40e280130216040c28785370a8e1aac3478ada8217037c0788784804f0714009860500ca0994072806b15ce2fe4013880310b232b408140e583da071430285690416036418a82770a12159c23b85370d8e047206cc217026e07b41058299029e06c4132856903d60ec43808567049903460098023001202dc436820d041603140a783b901a214b425740d1816e019c106820b018a053c228856901a2177430088c3024d03460ae82a100ce083410580c5029e11442b481b115ca159c29b824d01a203c421940d180ce03141058315047a048205bc067041a082c062814f08a2181419b806f058230ec05b85dc811b0ce40c18d66801300240118849106e18142b48013107e14b448d88350ab60e144af808d166e080a05bc6d3071501f610586010aca056c03e408b838a181404b859680130024424808b106d027e17b80e501b21fa2045c0230c0a022c57381451069022e01181c50c0a15a410180b70686022c1038097838a18142b581a90bd21b4c0c7408b841614dc2a38261014e2bcc300807d878e0b62021c30b04562b0c538832c806b0f040214009906e008c1238605001200d40454009804601f41238009006b2124016cae70221002601180bf0c0a0574150801305f60a7c01a802d07121b4c09b815b00e603a400488470a6e06f203ec8370046057415083f9012e02fc20d80778c0a0bec06586850da501ae0f6820b03b61e8404f81430c02114c0a740278ad2004c105855b070a1f0406b81e703a9008e0358027004601f42b480d1027620140f1856901a22014009886d05861f1c03b81dd10dd034606281c10772004c43685210d6a03442548489042a094c18b83b104ca219a03ec5690046009c035807d100a04ec314810b14aa))) (q (q (ReplayFast.packedGroup 6 0x4600487c3000620ec23a88a30836195414682a5070a156c31f8641000215645ea857f034e148c496400b80121584001883b08ea0244005813704c21954053849d0ada18fc00084cb09aa0e6c36984f301aa0874363400b80120bec14f85610006018c15c82b3073201cc03c82db014e00042b6857104d62bca001c0090006002c0118b5309d2072c05b8011001a0ce4075860f01b608a41d78183076a176421380b90da50046004800300460044023807f07f200d441f8841106a122c184802704660bb4116801b0662043c37c8755095a2d4409c40278046000c01a88350612002c0e584e9008e009c01f880104b2017c0a4805a8047002c036800b0006020401180258aee1ad40198025070a34dc2828887009d008e00480030aee001c02f833d00a6008c16b86b5107e20d429086cb00aa024c35c8097009e05544bb84490489025e3378561030e095c4204055861205dc1be8179020a0152027c009086e013a049c00902c613d421182e305ce08bc22e8a4707590206005800300f6064427384950aee00960b18ce90065002e00186b5004a009c5a980b7008e003435d822904be002c226407f80062d4c35a84dd0816054c20c86d2808f166c00140258012000c01286b50aee0b5c35e8c910452143c023806500ba055427a84ff06ca19cc2b0815f05861efc3e982ed03e6108a02ec0090aee08a435a8c910d7a0b5c138839d167e028c66740478012000c2bb82290d6a324416b804317722cfc00a80a100ea2b6a01ec2d301c603dc165402f8152019c2878a0b054500963e1800300460094161883e804b000c2bb8267004a000c4928022804b000c01181ab1082125c0c6856109b22f7a011c577006d004e28780468007000c009808d0049004e00180230fb6009401788bb00fe00240128337000605ac430805d005e004c01186cb00a61f6c45d817d1702113406980cd007a231424581b8807b13742058561099d00be0048023004a000c3ed807b043600f4021812f118a205c017853f16f203d407b80e31042050c09586e70466043429c407f80fe205a012c849000700940018023046203bc0098605043e0192001c0250102002401186050396004c001883f0a5a257c4008033040a0aac1c2863f110e0eac30a81970bd1000e0048023039613a40098053067a000a040c023094a181404082c70046004c23e895e81030644400400380be000c02d4025804a0204011860500ca0264009408b84fe1f12040c023004a004c41f807d8a5a181401d8835186a0e142ad8153108100960048023002601ec10d807d025e0094017853f07460dbc1b6813104e62b6a017c6050086138c10d807b04da28b4018867b0cfe19dc24d81bb01ee06cc017808108fe0052040c4150fde1672017c0090c3a18640f78623070e090a012c00900fa04bc011821b00260094287853f15e6029c01d895f106a0aec1c28725050e0d82012c0230c0a138c10d807b002609b4516867b0cee126c07c8025005e1cb420a812b0da611fc6fd862280fb008c01e4071840a002201ec4e3092e0af410d86050882102c2b084190e021b4c3794023804600f40468849007b008c036803c80830ce40758bf904d100f6009803d004601040388841154220fa038c2470a4e1acc1b780330ab60e1434c80dc808320040098041004500f6011803d00af0234424403d804600f402b806d8672036c0c180eb03a1015e0098527137e20fa020c52712be010201ec0ef092e06442b080dd0066156c12e4023807a015c01e806d0046004c29380710fa2246c0354071802628d44928070804701b4011803d00f901d6189855b070a0d841b185e700e901f6009852700fa00ec035c00900d61efa03ec0130356149c51a8587121e01c4470855f12c201f40048421040901f6058811480e30024293880f00d701ac355406d804601c4021c201008619bc33a867d1381008e01e802300af1f6c46289250025008e01e8023002600f402b883f0a4e04f202bc053002600f43e1800900f606ac625884108da043448c83ec807b004c01e87db1092015c45d82c30025015e03d8497031a03dc0718821028606cc22a81cf0a06158410a403d807a004c02b852700da1f444de873280db0024036890f0ab215841c2855b04de0b6c000407182d6004c293806d00761f12036ca350586215a02bc03d0026002407b80e30596010c29380570f7e02843e2895f0ac201b202bc4d9092e149c0d5856113f1010e0628218807b004c25d803d0f8607dc41f403d8026136424b85610a4e05843e1402d8a1e06f2009c05701ce2124009805700e209f4016800905da181412381c50066081411983850ab618fc32281530c2a21040218255003615644ad803c80e3004c02b802d048e027c019402d805a010440040578026015c055807100fa1f6c45d807f8012091c36d80a30c7e18140a881310bda185203ec00900e202ac03e82ed15ce195c31f86450c0a019403f87c504662b0c18980a5070a089400d82550ac215644ad87d3007b00f44da407f8146002203ec07100ce037c14c813100fa151c29b8009040a028431f8adb02b6159409582b7050a0ec2038c071102e01fc05580710f7e20345738803062618141c282250ab2102c55f880e80ff0a6402e80671a8a200c34788cd00fb18140e2809701161664208840f029d) (ReplayFast.packedGroup 6 0x20141a280a10e920c4c4264011800600444b08877106e0024001804310ce1ad4230886f0ac2125c07b82150bb500460018837007a21dc00880f30402031a00bc0ab0015004600180e3106d003e03d821b09c6092413988430061003600188768017000c41b40078a661432001c00f001600340048247002e181400381cb03860ce400180db0306022410481470142213a007c009001a001c0058339001e1ad42bb82d701d61aec06d8183086601d40508166801f003c02b800a801f0024006800b000e02840308040801b001c005833901da006c0058007067203b406280e7001a004400786b50d7a324412580ef02a9003e003833901da01bc073816b000622640078860802f03bc0034011801a002c00385770119003e004847501de345c29086cb035a15fc2c388a302fe1e62006c00b000e0ce407680e702d6149c012816f0d65002e004800f0c0a002c102863f001a1ad435e8229077a0ac2006c0090006002c1238011001e18c404482050c7e1814003809110aa11041de80650cea159c05182990345002e007860500161ad41148c91001a006c59f400b8012004400780170c62000c30280070122205c062816b10c20c2400584410816158400e802102a60d9405a80f5085a186400c83e10255008600485610006024433b856509aa17c404a8bd0803b00242b0840b0c0a000c04883bd0c2a19dc1c48bd109a9002e004800702d6218400188c507d204346c58379003a18fc005401d8c0a36ec30a401b800e0cdc3028068802f001c0018899017a2022007c0090022001c001800f0466028400b86b50aee0b5c35e822919220bb432e847510a2319c189838514e5005e001800711321f6c43080271aa60c4c2ad82ed06ce3522007c011000e003c3ed87bf007219cc0af400f802e001c00786b50aee1af4287850700ba020c138880c801f0024008801708ea11840038817016223140b588611702003c365801b03560e0c47186f5057d006e13d8006801f002400380030122003c0148268802f001c00188090f96007400b82c3111d004600480030022091c10282330142022431f80210c0a008c00d80350012181431f823300961edc6a981f10ca600ec202885907720ef433a814e8047181400380030f96214418983850ab608941de8036804300240088003048e0224050800700422c6c01187c5070a156c34c885f0fa2147c0354023853211d44f38c4b0772019c0a740218012000c00882050c82028411980070f96214464983850ab6008c010869905862bf43bc80f7111d008e1768acf054a09442398a9e8023002400380030122008c302802b00222b9c14c806f0f7e022401981b1101e1104205856106ca19d40ce40118046001c0088ab90f7e1f1406289d080230024302802b000e000c048802d100609c4037816f12be1ab446e852d0cc201943248010805b00243028007062605ac1c2855b044a054c2ac85c9101d00ae0038003101200ac573806e80471a9c00380b1005a11d401f868f146a008a01fc0070d4e02c401f8c4b12c2022a01fc00701be060c0cd89d101e2213a01dc2e3070a29b41274037820e224201ac7c50fa61584052403380120fa46c5810d03c100b600e8a350057001c001880902d62142014c4f309f9009e3ed81ab01810076001801d1011009600380ef0082246c1114023800e060c05587331bc900860018007015628fc447401d800e000c19b895901be16f2005c009113231944624007800e002c0048605000620ec00e8801006608cc10283850ab618fc0a9801b10810076302833d00560cf40e58116803700241f48baf06520cb447f83790cca2a7430a400b8012006c003800b0c62000c41d8849006a20d4184801d100227dc3bb401d801200d441a83090c0a02dc35a80031076024400e8379016a0cbc4a8801902022104364840b0ac20f8426a8365093e08441da401d8012054c42083e9021a09d40ac8c648037002c16b88488023110442c400b8012000c0038605012220ec3e1801100fa20fc220884107d204345f8827500163192008c0090f86000c41d80070c0a071403b880102222b9c18480cb00521b4c05a883f003200b4568400b86f20562003c00b004a00240058577000620ec01b8011000e20d419e811f08ea091c16b86cb1146006c1c486d3070e02740e3802110820504275877517b60fa4252801d1492013411a86fd11c606940434021801215dc0038835061200dc35a8561004220fc290857f0ab218ec1b288d9085a10dc32f402192ba0cf426d80dd029602ca00dc009000620ec23a8577006e006c420877517b60fa400e8a49004208d42908af51209008623a88e3059e197200dc5770d6a15841108625075a1564683401180121ad43e181ab08c221042b0818a801700240018849107611d4005811f002200cc400834716362e7c1198049013e149c2c381a50e221d1c38c89e319360c3443481128023000c41d8475067a0044573896114aa20d40df805080230044293803b0b0e20d40d080848023002417d829f067a06fc30986d300b201cc13185f301d1002e0048003107611d43e18c4b08c221042b08011001600cc40082d1068e2e7c025823300921edc5cd82550042258c338400b8012158414f82fb0016006c09b826102b6029c34a401b80120ae4159807300f20b6c36980a70c45)) (q (ReplayFast.packedGroup 4 0xc0488867088219244374007800600441908003000e21b404c8000800f000c004800b053200443e384a5002a2014007809110ce0224220804b03620a2c43786c317b62b941f483b9087a13d42b3849908ee001c2f0814f046a033c00c82ca801f000c00740158012000c005803d10ee000400887c7002a0244433844110de0fa42f0800907d204345fd8bf10806131c264823709f606240ba8746802b000c022807b043609cc57240138006004a000c0030002036400540018006002400887c7001603140f2887700362b9c42683130ab602ac192886d0cd603c44df80fd0476143c150801d10ce06642ab8a5b04b621bc49981ef0ac217c410a8001093a0d7400a8185003d007607e80c50626014c1408173029e17741dc8a99126612b41bc82271b61006e00181e510ee02ac047886c802f21dc009c939054d004600180090f8e0044436801303562cac471852114462ce40918883033e32aa009c0090006004443687c7002620145b5800b014600ba009c0090006004443687c7001628fc43b801710ce0244279846110de158427e8bd30912127400984aa802f000c008886d00160314029866b002e03f42b0814f183621ba00bc003002221b400580c5147e21dc35a866b01fa08540a784891211004600187c7002e004441b80090006) (q (ReplayFast.packedGroup 3 0x642b685611215001e14c831300560f7c141802303a50016012800a800700c40054001800e000c00280008067000c314403181ce0002017caf5000d00260508008805b09e4000402b8002000c676402981d60002013c003036d00960018d130001008e3da8008804328cc003401f8a42001a00ec6410011006e09680008033000c43740178466002200ac52d000d0046001884c801f000c4024007800e000c4364007800203bc0054001800600440008007001e21b410f8016801f000c003800b000200443e3801310ee0dbc35686b30cc21a2c346868f0a5e21343b983130ed6003c1fc81af100a22fc567400f8012) (ReplayFast.packedGroup 2 0xe004c0048071003a005c00280330006002c00f825103f200bc0eb80008013002c012800e800f0014005800d006200544af4005800e001400780090021001e0058019053600140034019800a000c0058299001a0054711801113a200b400380290036009c09b815b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482207 : (runProg 6 (evenMask 217) (s2482207,get4 s2482207 0) p2482207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2482207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3981 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z885 u26 26),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨(R u7 Z305 7),Z4086,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,Z2055,(R (R u121 Z2945 121) u122 122)⟩,⟨Z493,Z1225,(R u101 Z2307 101),Z3353⟩,⟨(R u7 Z716 7),Z1581,(R (R Z2457 u44 44) u176 176),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,(R u37 Z1880 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1100 u54 54) u150 150),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z551,(R u74 Z1322 74),Z2342,Z3469⟩,⟨Z758,Z1651,(R u57 Z2490 57),(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z156,(R Z4026 u26 26),Z156,Z156⟩,(R Z964 u91 91),(R u37 Z1910 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z370 71),Z4141,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),Z2188,(R (R Z3210 u94 94) u122 122)⟩,⟨Z618,(R (R Z1443 u91 91) u124 124),Z2367,Z3603⟩,⟨Z798,Z1727,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨Z188,Z4063,Z188,Z188⟩,Z1016,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨(R u74 Z473 74),(R u71 Z1175 71),Z2258,Z3300⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1495 u94 94),(R Z2406 u63 63),Z3665⟩,⟨(R u65 Z843 65),Z1760,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1848,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,Z2064,Z3105⟩,⟨(R u27 Z499 27),(R u57 (R u27 Z1248 27) 57),(R u101 Z2320 101),Z3380⟩,⟨(R u7 Z725 7),Z1589,Z2462,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z918,(R u101 Z1890 101),Z2786⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3168⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u27 Z1355 27),Z2346,Z3491⟩,⟨Z769,(R Z1655 u94 94),(R u57 Z2503 57),Z3916⟩⟩,⟨⟨⟨Z160,(R Z4032 u26 26),Z160,Z160⟩,Z971,(R u101 Z1933 101),Z2843⟩,⟨⟨(R u1 Z402 1),Z4147,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1146 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3253⟩,⟨Z635,Z1449,Z2371,Z3612⟩,⟨Z802,Z1732,Z2579,Z3947⟩⟩,⟨⟨⟨Z264,(R Z4068 u32 32),Z264,Z264⟩,Z1020,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨(R u74 Z479 74),(R u56 Z1189 56),Z2267,Z3318⟩,⟨(R u74 Z679 74),Z1508,Z2414,Z3689⟩,⟨(R u65 Z851 65),Z1773,Z2621,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,Z1861,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z327 71),Z4106,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨(R u27 Z512 27),(R u57 Z1254 57),Z2330,Z3386⟩,⟨(R u71 Z740 71),(R Z1604 u91 91),Z2481,Z3825⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4015,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z924,(R u101 Z1896 101),Z2798⟩,⟨⟨(R u71 Z362 71),(R Z4131 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),(R u74 Z2152 74),(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨(R u74 Z585 74),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2351,Z3501⟩,⟨(R Z779 u32 32),(R u101 (R u65 Z1692 65) 101),(R u121 Z2519 121),Z3924⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4053,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R Z2856 u120 120)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4153,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u71 Z1161 71),Z2220,Z3258⟩,⟨(R Z650 u69 69),(R Z1468 u157 157),Z2375,Z3635⟩,⟨Z806,Z1749,Z2590,Z3951⟩⟩,⟨⟨⟨Z285,(R Z4072 u32 32),Z285,Z285⟩,Z1025,(R u56 Z2023 56),(R u121 Z2937 121)⟩,⟨(R u74 Z483 74),(R u56 Z1201 56),(R Z2274 u124 124),Z3322⟩,⟨(R u74 Z691 74),(R (R Z1521 u26 26) u32 32),Z2427,Z3696⟩,⟨Z864,Z1799,Z2641,Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3998 u63 63),Z35,Z35⟩,Z905,Z1868,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),Z4112,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1077,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R Z540 u91 91),(R u121 Z1279 121),Z2336,Z3427⟩,⟨(R u71 Z748 71),Z1639,Z2485,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4021 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u3 3),(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4135,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),(R Z2164 u122 122),(R Z3205 u122 122)⟩,⟨Z600,Z1432,Z2361,Z3545⟩,⟨Z788,Z1712,(R u121 Z2532 121),Z3936⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,Z997,(R u101 Z1941 101),(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184)⟩,⟨⟨(R u74 Z467 74),(R Z4161 u63 63),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u71 Z1169 71),Z2251,Z3262⟩,⟨Z662,(R Z1472 u157 157),Z2382,Z3645⟩,⟨(R u1 Z821 1),Z1753,Z2594,Z3955⟩⟩,⟨⟨⟨Z293,(R (R Z4078 u32 32) u63 63),Z293,Z293⟩,(R Z1046 u5 5),(R u56 Z2030 56),(R u121 Z2941 121)⟩,⟨(R u74 Z487 74),Z1213,(R u37 Z2281 37),Z3327⟩,⟨(R u7 Z707 7),Z1553,Z2435,Z3750⟩,⟨Z876,Z1818,Z2645,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z889 u26 26),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689⟩,⟨⟨(R u7 Z314 7),Z4088,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1054,(R Z2058 u120 120),(R u121 Z3036 121)⟩,⟨Z494,(R Z1231 u120 120),(R u101 Z2310 101),Z3359⟩,⟨(R u7 Z720 7),Z1582,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4005,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z910,(R u37 Z1885 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1102 u54 54) u150 150),Z2112,(R u121 Z3149 121)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u74 Z1328 74),Z2343,Z3470⟩,⟨Z759,Z1652,(R u57 Z2493 57),Z3908⟩⟩,⟨⟨⟨Z157,(R Z4027 u26 26),Z157,Z157⟩,(R Z968 u91 91),(R u37 Z1912 37),(R u56 Z2810 56)⟩,⟨⟨Z386,Z4142,Z386,Z386⟩,(R u7 Z1141 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3239⟩,⟨(R Z621 u5 5),(R (R Z1444 u91 91) u124 124),Z2368,Z3604⟩,⟨Z799,Z1728,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z189,(R Z4064 u63 63),Z189,Z189⟩,Z1017,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨(R u74 Z476 74),Z1182,Z2260,Z3306⟩,⟨(R Z676 u142 142),(R Z1496 u94 94),(R Z2408 u63 63),Z3666⟩,⟨(R u65 Z845 65),Z1761,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3962 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,Z1852,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1062,(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨Z500,(R u57 (R u27 Z1250 27) 57),(R u101 Z2322 101),Z3382⟩,⟨(R u71 Z733 71),Z1594,Z2463,Z3821⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4010,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u27 Z919 27),(R u101 Z1891 101),Z2788⟩,⟨⟨(R u7 Z344 7),Z4128,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1112,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z573 74),(R u27 Z1358 27),Z2347,Z3495⟩,⟨Z771,(R Z1656 u94 94),(R u57 Z2506 57),Z3919⟩⟩,⟨⟨⟨Z161,(R (R Z4033 u26 26) u63 63),Z161,Z161⟩,Z973,(R u101 Z1934 101),Z2847⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4148,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u7 Z1148 7),Z2217,Z3254⟩,⟨Z644,Z1450,Z2372,Z3613⟩,⟨Z803,(R Z1734 u33 33),Z2586,Z3948⟩⟩,⟨⟨⟨Z267,(R Z4069 u32 32),Z267,Z267⟩,Z1021,(R u101 (R u71 Z2000 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u74 Z480 74),Z1194,(R Z2270 u124 124),Z3319⟩,⟨(R u74 Z683 74),Z1509,Z2418,Z3690⟩,⟨(R u65 Z853 65),(R (R Z1787 u3 3) u33 33),Z2630,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,Z1865,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z328 71),Z4107,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1073 u69 69),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨(R Z515 u3 3),(R u121 Z1268 121),Z2332,Z3390⟩,⟨(R u71 Z742 71),(R Z1605 u91 91),Z2482,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z926 27),(R u101 Z1898 101),Z2799⟩,⟨⟨(R u71 Z363 71),Z4132,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1124 u94 94),(R u74 Z2156 74),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z588 74),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2356,Z3506⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),(R u121 Z2523 121),Z3926⟩⟩,⟨⟨⟨Z179,Z4054,Z179,Z179⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u56 Z2869 56)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4156,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u71 Z1163 71),Z2221,Z3259⟩,⟨(R Z651 u69 69),(R Z1469 u157 157),Z2376,Z3637⟩,⟨Z811,Z1750,(R Z2591 u122 122),Z3952⟩⟩,⟨⟨⟨Z287,(R Z4073 u32 32),Z287,Z287⟩,Z1028,(R u56 Z2025 56),(R u121 Z2938 121)⟩,⟨(R u74 Z484 74),(R Z1203 u32 32),(R Z2275 u124 124),Z3323⟩,⟨(R u74 Z696 74),(R (R Z1522 u26 26) u32 32),Z2430,Z3701⟩,⟨Z865,Z1813,Z2642,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3999 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1869,(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4113 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1087,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R Z543 u91 91),(R u121 Z1280 121),Z2339,Z3443⟩,⟨(R u71 Z749 71),Z1642,Z2486,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,Z1905,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z367 71),Z4138,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,Z2170,(R (R Z3206 u94 94) u122 122)⟩,⟨Z602,Z1434,Z2362,Z3598⟩,⟨Z790,Z1723,Z2541,(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,Z1005,Z1957,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u74 Z469 74),(R Z4167 u63 63),(R u74 Z469 74),(R u74 Z469 74)⟩,(R u71 Z1171 71),Z2253,Z3263⟩,⟨Z667,(R Z1473 u157 157),Z2383,Z3651⟩,⟨(R u1 Z823 1),Z1754,Z2606,Z3958⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1049 u5 5),(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨(R u74 Z488 74),Z1219,(R u37 Z2287 37),Z3328⟩,⟨(R u7 Z710 7),(R u27 Z1564 27),Z2439,Z3752⟩,⟨Z877,Z1822,Z2646,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3984 u32 32),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z315 7),Z4090,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1056,(R Z2060 u120 120),(R u121 Z3037 121)⟩,⟨(R u27 Z496 27),(R Z1233 u120 120),(R u101 Z2311 101),Z3372⟩,⟨(R u7 Z722 7),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4007,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z913,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2748⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z2117,(R u121 Z3150 121)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z1336 u94 94) u122 122),Z2344,Z3472⟩,⟨Z762,(R Z1653 u94 94),(R u57 Z2497 57),(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z158,(R Z4028 u26 26),Z158,Z158⟩,(R Z969 u91 91),(R (R Z1931 u54 54) u166 166),(R u56 Z2813 56)⟩,⟨⟨Z387,Z4145,Z387,Z387⟩,(R u7 Z1143 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3245⟩,⟨Z628,(R (R Z1445 u91 91) u124 124),Z2369,Z3608⟩,⟨Z800,Z1729,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨Z247,(R Z4066 u32 32),Z247,Z247⟩,Z1018,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨(R u74 Z477 74),Z1183,Z2262,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z677 u10 10) u142 142),(R Z1497 u94 94),Z2409,Z3668⟩,⟨(R u65 Z847 65),Z1763,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1854,Z2700⟩,⟨⟨(R u71 Z321 71),(R Z4102 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨(R u27 Z503 27),(R u57 (R u27 Z1251 27) 57),Z2325,Z3384⟩,⟨(R u71 Z736 71),Z1595,Z2465,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1892 101),Z2796⟩,⟨⟨(R Z360 u136 136),Z4129,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1115,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z575 74),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2348,Z3496⟩,⟨Z773,Z1657,(R Z2511 u33 33),Z3920⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4050 u32 32),(R Z162 u3 3),(R Z162 u3 3)⟩,Z976,(R u101 Z1935 101),Z2850⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4151,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u7 Z1149 7),Z2218,Z3256⟩,⟨(R Z646 u69 69),Z1461,Z2373,Z3632⟩,⟨Z804,(R Z1735 u33 33),(R Z2588 u122 122),Z3949⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4070 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1022,Z2011,(R u121 Z2935 121)⟩,⟨(R u74 Z481 74),(R u56 Z1195 56),(R Z2272 u124 124),Z3320⟩,⟨(R u74 Z685 74),Z1510,Z2420,Z3691⟩,⟨(R u65 Z856 65),(R (R Z1788 u3 3) u33 33),Z2632,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3994,(R u65 Z33 65),(R u65 Z33 65)⟩,Z903,Z1866,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R Z2086 u33 33),(R u121 Z3132 121)⟩,⟨Z523,(R u121 Z1270 121),Z2333,Z3424⟩,⟨(R u71 Z745 71),Z1637,Z2483,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z932 27),(R u101 Z1899 101),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z364 71),Z4133,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),(R u74 Z2158 74),Z3186⟩,⟨Z597,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2358,Z3521⟩,⟨(R Z782 u32 32),(R u101 (R u65 Z1703 65) 101),(R u121 Z2525 121),Z3928⟩⟩,⟨⟨⟨Z181,Z4055,Z181,Z181⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),(R Z4157 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2222,Z3260⟩,⟨Z652,(R Z1470 u157 157),Z2377,Z3641⟩,⟨(R u1 Z814 1),Z1751,(R Z2592 u122 122),Z3953⟩⟩,⟨⟨⟨Z288,(R Z4074 u32 32),Z288,Z288⟩,Z1032,(R u56 Z2028 56),(R u121 Z2939 121)⟩,⟨(R u74 Z485 74),Z1209,Z2276,Z3324⟩,⟨(R Z702 u94 94),(R (R Z1523 u26 26) u32 32),Z2432,Z3706⟩,⟨Z868,Z1814,Z2643,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,Z1870,(R u101 Z2736 101)⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,Z1088,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨(R Z545 u91 91),(R Z1282 u91 91),Z2340,Z3446⟩,⟨(R u71 Z751 71),Z1649,Z2487,Z3900⟩⟩,⟨⟨⟨Z141,(R Z4024 u26 26),Z141,Z141⟩,Z947,(R u37 Z1906 37),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z4139 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),Z2181,(R (R Z3207 u94 94) u122 122)⟩,⟨Z605,Z1437,Z2365,Z3601⟩,⟨Z794,Z1724,Z2551,Z3939⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z1010,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u74 Z470 74),(R u71 Z1172 71),Z2254,Z3293⟩,⟨Z668,Z1487,Z2386,Z3661⟩,⟨(R Z833 u145 145),Z1755,Z2610,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4083,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z2033,(R u121 Z2943 121)⟩,⟨(R u74 Z490 74),Z1220,(R Z2299 u173 173),Z3351⟩,⟨(R u7 Z713 7),(R u27 Z1565 27),Z2450,Z3753⟩,⟨Z880,Z1831,Z2676,(R Z3979 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1846,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4092,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1058,(R Z2061 u120 120),(R u121 Z3039 121)⟩,⟨Z497,Z1235,(R u101 Z2317 101),Z3375⟩,⟨(R u7 Z723 7),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R u101 Z1889 101),Z2784⟩,⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,Z2122,Z3158⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1353 27),Z2345,Z3488⟩,⟨Z765,(R Z1654 u94 94),(R u57 Z2499 57),Z3914⟩⟩,⟨⟨⟨Z159,(R Z4029 u26 26),Z159,Z159⟩,Z970,(R u101 Z1932 101),(R Z2832 u63 63)⟩,⟨⟨(R u1 Z398 1),(R Z4146 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨Z631,Z1447,Z2370,Z3610⟩,⟨Z801,Z1730,Z2573,(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z261,(R Z4067 u32 32),Z261,Z261⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨(R u74 Z478 74),(R u56 Z1186 56),Z2264,Z3317⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1498 u94 94),Z2411,Z3670⟩,⟨(R u65 Z849 65),Z1765,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3965 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,Z1855,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z322 71),Z4105,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨(R u27 Z509 27),(R u57 Z1253 57),Z2329,Z3385⟩,⟨(R u71 Z739 71),(R Z1600 u91 91),Z2472,Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4012,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u27 Z922 27),(R u101 Z1895 101),Z2797⟩,⟨⟨(R u71 Z361 71),(R Z4130 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z583 74),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2349,Z3500⟩,⟨Z776,(R Z1658 u94 94),(R u121 Z2516 121),Z3922⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4052,(R Z163 u3 3),(R Z163 u3 3)⟩,Z982,(R u101 Z1936 101),(R Z2855 u120 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4152 u63 63),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z1158 71),Z2219,Z3257⟩,⟨(R Z647 u69 69),Z1463,Z2374,Z3633⟩,⟨Z805,(R Z1737 u33 33),(R Z2589 u122 122),Z3950⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4071 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,Z2022,(R u121 Z2936 121)⟩,⟨(R u74 Z482 74),(R u56 Z1198 56),(R Z2273 u124 124),Z3321⟩,⟨(R u74 Z689 74),Z1520,Z2424,Z3692⟩,⟨Z859,(R (R Z1791 u3 3) u33 33),Z2633,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z904,Z1867,(R (R Z2722 u54 54) u181 181)⟩,⟨⟨(R u71 Z331 71),Z4109,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨Z526,(R u121 Z1271 121),Z2335,Z3425⟩,⟨(R u71 Z746 71),Z1638,Z2484,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4019 u26 26) u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z935 27),(R u101 Z1901 101),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z365 71),Z4134,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),(R u74 Z2161 74),Z3198⟩,⟨Z599,Z1431,Z2359,Z3525⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),(R u121 Z2529 121),Z3930⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z4160,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),Z2250,Z3261⟩,⟨Z656,(R Z1471 u157 157),Z2379,Z3644⟩,⟨(R u1 Z817 1),Z1752,(R Z2593 u122 122),Z3954⟩⟩,⟨⟨⟨Z290,(R Z4077 u32 32),Z290,Z290⟩,Z1041,Z2029,(R u121 Z2940 121)⟩,⟨(R u74 Z486 74),Z1210,(R u37 Z2278 37),Z3325⟩,⟨Z705,(R (R Z1526 u26 26) u32 32),Z2434,Z3746⟩,⟨Z871,Z1817,Z2644,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4002 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,(R u37 Z1876 37),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z335 7),Z4115,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1098 u54 54) u150 150),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z546,Z1316,Z2341,Z3449⟩,⟨Z754,Z1650,Z2488,Z3902⟩⟩,⟨⟨⟨Z155,(R Z4025 u26 26),Z155,Z155⟩,Z950,(R u37 Z1907 37),Z2806⟩,⟨⟨(R u71 Z369 71),Z4140,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),Z2183,(R (R Z3209 u94 94) u122 122)⟩,⟨Z609,(R Z1441 u91 91),Z2366,Z3602⟩,⟨Z796,Z1726,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,Z1014,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨(R u74 Z472 74),(R u71 Z1174 71),Z2256,Z3294⟩,⟨(R (R Z673 u10 10) u142 142),(R Z1494 u94 94),Z2389,Z3663⟩,⟨(R u65 Z840 65),Z1758,Z2613,Z3960⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4084,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,Z2048,(R u121 Z2944 121)⟩,⟨(R u74 Z491 74),Z1222,(R u101 Z2304 101),Z3352⟩,⟨(R u7 Z714 7),(R (R Z1577 u32 32) u63 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2677,Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482207 ok2482207)
