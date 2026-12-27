import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (lf 15503581351) (lf 14027432077) (lf 8855504637150434525356)) (node (node (lf 10805715085) (lf 1597519) (lf 10805715085) (lf 10805715085)) (lf 132503030849709) (lf 9076798002144061571270) (lf 8255266875)) (node (node (lf 7896026205551422750854) (lf 136354743648356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 532539) (lf 14832803997) (lf 3309861)) (node (lf 6375596055) (lf 55531042086981) (lf 495452590436827174) (lf 1409031))) (node (node (node (lf 73735) (lf 16107536496) (lf 73735) (lf 73735)) (lf 127554490237064) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (lf 417811) (lf 123709622493385) (lf 2089209)) (node (lf 972865490711134356) (lf 69823216705567) (lf 53332690051153) (lf 3277119)) (node (lf 35736342749209) (lf 12027736546106338197510) (lf 66528037642341) (lf 14227767303))) (node (node (node (lf 900803498022609030) (lf 136351656640566) (lf 900803498022609030) (lf 900803498022609030)) (lf 130304007577741) (lf 6107586579) (lf 16175177905)) (node (node (lf 1677893637) (lf 15033172047) (lf 1677893637) (lf 1677893637)) (lf 279253966913945622) (lf 4501428942933745877018) (lf 3195139)) (node (lf 102815008776339) (lf 140200551833775) (lf 6913024035) (lf 3211601)) (node (lf 106113677910173) (lf 119310502125705) (lf 16175145161) (lf 85772107743256))) (node (node (node (lf 1695889) (lf 12885450816) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 414377900465750036) (lf 16712130791)) (node (node (lf 30238247673875) (lf 131955623329876) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 12839366271999406604316) (lf 3260687)) (node (lf 121506840682645) (lf 106115624206496) (lf 130307497681093) (lf 3342687)) (node (lf 2886000675) (lf 1794255) (lf 1941613) (lf 136349643374616)))) (node (node (node (node (lf 548899) (lf 12483657786) (lf 548899) (lf 548899)) (lf 11879637157) (lf 15906611405) (lf 62129856929839)) (node (node (lf 14026940553) (lf 1753155) (lf 14026940553) (lf 14026940553)) (lf 11879686289) (lf 9076798002144061472918) (lf 1933532)) (node (node (lf 252219172996694036) (lf 139653412798566) (lf 252219172996694036) (lf 252219172996694036)) (lf 173727132631068) (lf 69825498701915) (lf 3326247)) (node (lf 10805829783) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 12482723847))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 1342104577880973346) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 136903762026649) (lf 17114734817)) (node (lf 1269787) (lf 106115691405495) (lf 53332622934096) (lf 3227973)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 132506789404901) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 13087752250) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 14295916691) (lf 811091)) (node (node (lf 5704491029) (lf 15435874383) (lf 5704491029) (lf 5704491029)) (lf 100617327796375) (lf 14967070931) (lf 3285391)) (node (lf 1286173) (lf 9371806279240076607646) (lf 15772475619) (lf 3277139)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 121510599237829) (lf 17114783959)) (node (node (lf 10256632915856606773254) (lf 15302574180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8120639513) (lf 123709890977949) (lf 3227927)) (node (lf 990879889489084564) (lf 680003) (lf 1062977070778040484) (lf 3285391)) (node (lf 6778298403) (lf 1925339) (lf 132507057873125) (lf 102265050841116)))) (node (node (node (node (lf 13020315782) (lf 13423181896) (lf 13020315782) (lf 13020315782)) (lf 15637815463) (lf 663631) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 15301640259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 136903762043093) (lf 69826438225983)) (node (lf 88520954929301) (lf 35738356211759) (lf 123710025195735) (lf 3178801)) (node (lf 12819095707) (lf 125908377215173) (lf 9076870067985174806694) (lf 1597447))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 508967238281003088)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 9150593986187843240136) (lf 2040001)) (node (lf 10404369013426501156891) (lf 106115691372719) (lf 53332488618016) (lf 3342663)) (node (lf 35736342700049) (lf 44535120437257) (lf 16175145191) (lf 15435874311))) (node (node (node (lf 253969) (lf 116560715481146) (lf 253969) (lf 253969)) (lf 1433647) (lf 1744981) (lf 2023651)) (node (node (lf 117108525670547) (lf 16643981391) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220161190) (lf 1810525) (lf 3178761)) (node (lf 6241361947) (lf 4362592289) (lf 55531981545509) (lf 3277149)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 7449960491) (lf 10201194520))) (node (node (node (lf 1140957193) (lf 125357211287616) (lf 1140957193) (lf 1140957193)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 16577650871)) (node (node (lf 100615985504407) (lf 17047404670) (lf 100615985504407) (lf 100615985504407)) (lf 8254906427) (lf 123709890928845) (lf 3244315)) (node (lf 1302559) (lf 1728707) (lf 1062977070777794724) (lf 3187075)) (node (lf 15302230181) (lf 6241787981) (lf 15906726061) (lf 109961632350236)))) (node (node (node (node (lf 2483200005) (lf 1753260) (lf 2483200005) (lf 2483200005)) (lf 15637815433) (lf 1712335) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 123709622509721) (lf 69826371108926)) (node (lf 119307280490633) (lf 69823350956063) (lf 8265145767599913156766) (lf 3244349)) (node (lf 14966841503) (lf 1026937276696404162) (lf 57731273498697) (lf 13422878792))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130304007577771) (lf 8855446076609906966672) (lf 16175194349)) (node (node (lf 46731190509587) (lf 14227767375) (lf 46731190509587) (lf 46731190509587)) (lf 30789681315860) (lf 6376104027) (lf 16175079617)) (node (lf 120407194837147) (lf 105015911309471) (lf 6913040483) (lf 3260747)) (node (lf 87045020344130017658339344) (lf 468418346611163144) (lf 132506789388489) (lf 16643981319))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 51132995510293) (lf 1859763)) (node (node (lf 116558702747794) (lf 14363033684) (lf 116558702747794) (lf 116558702747794)) (lf 9076653868811560468630) (lf 53332555767885) (lf 3178765)) (node (lf 3394345040695296950284) (lf 292768064398032928) (lf 486445941139456036) (lf 3244383)) (node (lf 8264866511433774596240) (lf 1695949) (lf 15906726059) (lf 123155503644696))) (node (node (node (lf 3288604689) (lf 139650862661696) (lf 3288604689) (lf 3288604689)) (lf 1369129474381430800) (lf 990910679573102740) (lf 136905708339416)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 104466155454618) (lf 123709890863261) (lf 3211553)) (node (lf 6375612447) (lf 55530505183301) (lf 495453140528414790) (lf 10200743943)) (node (lf 56628540203047) (lf 7315497029) (lf 132507057627309) (lf 14362574876))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (lf 15503646887) (lf 14832738501) (lf 1957999)) (node (node (lf 11879456909) (lf 1695939) (lf 11879456909) (lf 11879456909)) (lf 12953460911) (lf 8191327264458147414166) (lf 8255135803)) (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 4362559517) (lf 14832738461) (lf 3211559)) (node (lf 6375858207) (lf 46734412128261) (lf 128108608413863) (lf 1409159))) (node (node (node (lf 188423) (lf 16644407416) (lf 188423) (lf 188423)) (lf 127555161342088) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 123709622493337) (lf 2089201)) (node (lf 972861642219094152) (lf 69823216672815) (lf 53332690051105) (lf 3350935)) (node (lf 53328528793625) (lf 127008023060679) (lf 62129454227529) (lf 14228185172))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (lf 130303739076749) (lf 12470404363979179180050) (lf 1007715)) (node (node (lf 46730922074117) (lf 15034081376) (lf 46730922074117) (lf 46730922074117)) (lf 252231819058266134) (lf 14967087323) (lf 3227907)) (node (lf 120409073868947) (lf 140200551833759) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 123705863954589) (lf 128107668906181) (lf 16712016073) (lf 11543969816))) (node (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 50583239688212) (lf 16712130775)) (node (node (lf 30238650343447) (lf 136353669906516) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 12839352759550854397980) (lf 3293455)) (node (lf 121506840682637) (lf 1597507) (lf 125909316706469) (lf 3228003)) (node (lf 6644097059) (lf 1925327) (lf 62129722712165) (lf 139648178307096)))) (node (node (node (node (lf 9518817198302440767492) (lf 12886310976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532105) (lf 14832738445) (lf 69826572574823)) (node (node (lf 11879587985) (lf 1753283) (lf 11879587985) (lf 11879587985)) (lf 16174686381) (lf 9076798001593970114710) (lf 2089087)) (node (node (lf 252215324504653832) (lf 136355548954736) (lf 252215324504653832) (lf 252215324504653832)) (lf 1564735) (lf 69825498701855) (lf 3195179)) (node (lf 12819112095) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 12483354682))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (lf 1342130966160039970) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 12013756563) (lf 14362935368) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 123709622395033) (lf 17114734785)) (node (lf 50031738707987) (lf 106115691405487) (lf 53332622934048) (lf 3211591)) (node (lf 53328528777241) (lf 1646665) (lf 136904835916005) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 14698602707) (lf 811059)) (node (node (lf 5704425477) (lf 15436734566) (lf 5704425477) (lf 5704425477)) (lf 105015642742935) (lf 14967070875) (lf 3293443)) (node (lf 18143888236565) (lf 1581121) (lf 1053968771944571074) (lf 3178845)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 8255283307) (lf 10201096216))) (node (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 121510599237781) (lf 17114783927)) (node (node (lf 87421443301523) (lf 15436791910) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023577) (lf 14832853205) (lf 3277079)) (node (lf 990879889489084556) (lf 811075) (lf 8707908163813707907236) (lf 3309935)) (node (lf 6778298373) (lf 1053962173398220994) (lf 16175177963) (lf 105563585773596)))) (node (node (node (node (lf 872488965) (lf 1409103) (lf 872488965) (lf 872488965)) (lf 15637733513) (lf 647239) (lf 69826438324271)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 119311441764505) (lf 69827176546398)) (node (lf 88520954929289) (lf 35738356211743) (lf 140202699612375) (lf 3309873)) (node (lf 14966579355) (lf 125908377247941) (lf 1908841) (lf 1105987))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 101553901283135817486237712) (lf 508967238281003056)) (node (node (lf 1677893651) (lf 131954818023496) (lf 1677893651) (lf 1677893651)) (lf 417829) (lf 9150593986187843141784) (lf 1974497)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 15101321433) (lf 3162443)) (node (lf 53328528744465) (lf 468418346611163204) (lf 136904835915977) (lf 15436144742))) (node (node (node (lf 385041) (lf 14362820666) (lf 385041) (lf 385041)) (lf 3288719399) (lf 51132995625029) (lf 2023635)) (node (node (lf 117108525703317) (lf 16644694136) (lf 117108525703317) (lf 117108525703317)) (lf 1107989974220161174) (lf 53332555817045) (lf 3211529)) (node (lf 2214830101) (lf 35738356162593) (lf 57731139018789) (lf 3342685)) (node (lf 106113677861009) (lf 745549) (lf 4501501009324950700074) (lf 13892780056))) (node (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 990910679573217428) (lf 9372063017957162926262)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 8254873627) (lf 15101305045) (lf 3277083)) (node (lf 2214846491) (lf 1859779) (lf 1892455) (lf 3219847)) (node (lf 1368103) (lf 7315529805) (lf 16175177957) (lf 10469629980)))) (node (node (node (node (lf 4630683653) (lf 15033794656) (lf 4630683653) (lf 4630683653)) (lf 96768164659336) (lf 1695943) (lf 132507192090855)) (node (node (lf 3025491222364862709779) (lf 16107724912) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 450611) (lf 136903762043081) (lf 17114783935)) (node (lf 119307817394313) (lf 34638576148511) (lf 9371954918371161129118) (lf 3277117)) (node (lf 1318945) (lf 1026937276964839618) (lf 66528037642343) (lf 1695751))) (node (node (node (lf 10268844169) (lf 125356540198966) (lf 10268844169) (lf 10268844169)) (lf 95119232770189) (lf 1728595) (lf 16175194321)) (node (node (lf 5704425491) (lf 14228774996) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 8255152219) (lf 1144050660901912768)) (node (lf 102814874558611) (lf 140200551866551) (lf 7181475939) (lf 3293515)) (node (lf 87046200935750735069642768) (lf 468418346611146760) (lf 16175145189) (lf 16644104312))) (node (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 50583239802948) (lf 1728691)) (node (node (lf 116558702772373) (lf 123159530176596) (lf 116558702772373) (lf 116558702772373)) (lf 4362543159) (lf 53332555767837) (lf 3162383)) (node (lf 88521223397525) (lf 12953575601) (lf 468429893160960036) (lf 3277151)) (node (lf 8265006124671624773776) (lf 1679555) (lf 16040943787) (lf 125354526933016))) (node (node (node (lf 5436088337) (lf 13422362691) (lf 5436088337) (lf 5436088337)) (lf 1369155862660497424) (lf 122610110881991) (lf 8523833451)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 104466155389082) (lf 15101304989) (lf 3277089)) (node (lf 2080595991) (lf 55531042054213) (lf 495453140528414758) (lf 10201653272)) (node (lf 10846928735012479320070) (lf 7315628109) (lf 15906676941) (lf 123155772080156))))) (node (node (node (node (node (lf 286727) (lf 139648446742556) (lf 286727) (lf 286727)) (lf 127005875364007) (lf 15906480325) (lf 62129856929895)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 16174686383) (lf 9076798002144061571222) (lf 13946306040904549089338)) (node (node (lf 18143619768341) (lf 131956831289446) (lf 18143619768341) (lf 18143619768341)) (lf 483357) (lf 8265136760400524181660) (lf 3227943)) (node (lf 3468267126628559306774) (lf 55531042021381) (lf 131407143526599) (lf 12214255623))) (node (node (node (lf 319495) (lf 17047060606) (lf 319495) (lf 319495)) (lf 127555161325704) (lf 62128917192781) (lf 9372026984762097385646)) (node (node (lf 10403111059) (lf 13422420040) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 136903762026697) (lf 2089185)) (node (lf 972865490711134344) (lf 69823216672799) (lf 53332689952801) (lf 3178821)) (node (lf 53330676293663) (lf 7896134315035445444742) (lf 66527500738633) (lf 1753095))) (node (node (node (lf 1207006482650996740) (lf 105565599039546) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 792728653582860428) (lf 14430150867) (lf 1007699)) (node (node (lf 5704458261) (lf 15301640271) (lf 5704458261) (lf 5704458261)) (lf 279253966913847318) (lf 14832853203) (lf 3252619)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 15504023779) (lf 3342673)) (node (lf 106113677910169) (lf 128107668906121) (lf 9150666052579048063176) (lf 100065759117336))) (node (node (node (lf 1433735) (lf 109964048269376) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 121510599237843) (lf 16712130743)) (node (node (lf 30238650327059) (lf 139652204838996) (lf 30238650327059) (lf 30238650327059)) (lf 4362543129) (lf 123709890978005) (lf 3326223)) (node (lf 121506572181645) (lf 565315) (lf 130307497435301) (lf 3178861)) (node (lf 3615787041520735256611) (lf 1794243) (lf 62129722662989) (lf 11544002588)))) (node (node (node (node (lf 1204359) (lf 1409091) (lf 1204359) (lf 1204359)) (lf 15637733541) (lf 15906480269) (lf 62129856897071)) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 123709622509781) (lf 69827243663455)) (node (node (lf 252219172996694024) (lf 139654083887216) (lf 252219172996694024) (lf 252219172996694024)) (lf 35738356244535) (lf 12913153249393756454942) (lf 3244331)) (node (lf 14966595743) (lf 117111747322053) (lf 9076843046387410583718) (lf 12885426183))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 1342130966965370923) (lf 62127843385361) (lf 62129856716849)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 136904298930329) (lf 2040049)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 436900847076114464) (lf 3227975)) (node (lf 53328528777233) (lf 44535120453701) (lf 128108608659657) (lf 15301640199))) (node (node (node (lf 112160656195725) (lf 12482895930) (lf 112160656195725) (lf 112160656195725)) (lf 1062944631225090188) (lf 14430134419) (lf 679987)) (node (node (lf 86321931657363) (lf 16107044943) (lf 86321931657363) (lf 86321931657363)) (lf 135802505322663) (lf 14698569883) (lf 3326211)) (node (lf 51129505521691) (lf 4362592313) (lf 1876069) (lf 3195229)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 7449960547) (lf 13087473688))) (node (node (node (lf 927837191354318982) (lf 14362869824) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 119311307415701) (lf 16577781975)) (node (node (lf 100615582834835) (lf 16107880560) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 121510733455517) (lf 3326231)) (node (lf 990878240020267148) (lf 1614019) (lf 1044961022799544484) (lf 3342703)) (node (lf 1315106069256880132) (lf 1679437) (lf 132507057873069) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 1695916) (lf 2483101701) (lf 2483101701)) (lf 11879620745) (lf 778319) (lf 69826438291503)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 123709622509769) (lf 69827176546366)) (node (lf 119307817394327) (lf 69823350956087) (lf 122610245099679) (lf 3326257)) (node (lf 12819095703) (lf 954875284611965122) (lf 62129454243941) (lf 1597575))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 128654538801323) (lf 132506252353737) (lf 508967238012370992)) (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 417813) (lf 9150593986187708924056) (lf 1974465)) (node (lf 87421711769747) (lf 140200686117047) (lf 15101272225) (lf 3195211)) (node (lf 53330676293657) (lf 360328107062231048) (lf 16712016103) (lf 16107044871))) (node (node (node (lf 253959) (lf 123157785346106) (lf 253959) (lf 253959)) (lf 4228259887) (lf 51132995624981) (lf 2023603)) (node (node (lf 85772108734610) (lf 17046683727) (lf 85772108734610) (lf 85772108734610)) (lf 1107986125593821334) (lf 53332555816989) (lf 3227913)) (node (lf 6241394717) (lf 4362543153) (lf 59930162274341) (lf 3162463)) (node (lf 123705863905425) (lf 876621) (lf 16040960235) (lf 116558433779736))) (node (node (node (lf 3288473609) (lf 131954281152576) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 972894631594852500) (lf 2039929)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 4501284809600976371738) (lf 123709890928797) (lf 3326235)) (node (lf 2214846487) (lf 1613893) (lf 61029942616103) (lf 3244411)) (node (lf 30239724199971) (lf 5436448781) (lf 16175177933) (lf 13892812828)))) (node (node (node (node (lf 4630814725) (lf 15302230116) (lf 4630814725) (lf 4630814725)) (lf 127555161342116) (lf 1827023) (lf 140203773485287)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 119311441666201) (lf 17114718399)) (node (lf 720660063086346376) (lf 69823216705591) (lf 9371954918370892693662) (lf 3309885)) (node (lf 18144022470681) (lf 1630279) (lf 62129454243913) (lf 1105999))) (node (node (node (lf 13490069641) (lf 126456051843126) (lf 13490069641) (lf 13490069641)) (lf 130303739125925) (lf 6107603027) (lf 16175194289)) (node (node (lf 1946361877) (lf 1753167) (lf 1946361877) (lf 1946361877)) (lf 34638307581975) (lf 8255168603) (lf 3162371)) (node (lf 120407060603027) (lf 140200551866543) (lf 6778806307) (lf 3342667)) (node (lf 87046201075363972919820304) (lf 119310502125765) (lf 16712016101) (lf 17046683655))) (node (node (node (lf 1302673) (lf 136351925076026) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 50583239802900) (lf 135255098540210)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 53332555702301) (lf 3211535)) (node (lf 121506840682651) (lf 12953575585) (lf 486445941139210276) (lf 3293535)) (node (lf 8265006124671624741008) (lf 1794253) (lf 15772442795) (lf 126454038577176))) (node (node (node (lf 5436219409) (lf 13423370312) (lf 5436219409) (lf 5436219409)) (lf 11879702701) (lf 135804653084887) (lf 8523833435)) (node (node (lf 6715326495144419672198) (lf 126459138850916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 102816283967642) (lf 14832804045) (lf 3326241)) (node (lf 6375596059) (lf 46734143692805) (lf 468430992672604198) (lf 10469212167)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 15906676909) (lf 125354795368476))))) (node (node (node (node (node (lf 286739) (lf 12215222326) (lf 286739) (lf 286739)) (lf 1035927981531652230) (lf 13758931085) (lf 69826572574827)) (node (node (lf 11879456905) (lf 14228676692) (lf 11879456905) (lf 11879456905)) (lf 12953460909) (lf 9076770979996205891734) (lf 1941725)) (node (node (lf 18143619768329) (lf 136354877866086) (lf 18143619768329) (lf 18143619768329)) (lf 532509) (lf 1826911) (lf 3309863)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 12214919222))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 1400875) (lf 53331750395921) (lf 1974385)) (node (node (lf 12013723795) (lf 13893173320) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 119311307448473) (lf 2089153)) (node (lf 972865490711117960) (lf 96111964126363120197550110) (lf 53332555735073) (lf 3195205)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 66528037642313) (lf 1753223))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 14698586323) (lf 1007667)) (node (node (lf 1946329093) (lf 15302516836) (lf 1946329093) (lf 1946329093)) (lf 105015642841255) (lf 14832853147) (lf 3260675)) (node (lf 981886983952621714) (lf 9371810785588483047582) (lf 15772459235) (lf 3227987)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 121510330785989) (lf 17114783975)) (node (node (lf 10256524826167014998022) (lf 15034138720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8120705081) (lf 15101305051) (lf 3211543)) (node (lf 720662262378037388) (lf 581699) (lf 1062977070778040516) (lf 3211631)) (node (lf 1351717) (lf 1925315) (lf 1639370194860933196) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 1597612) (lf 1597587) (lf 1597587)) (lf 11879637129) (lf 1695823) (lf 69826572574767)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 119311441764553) (lf 69827243532351)) (node (node (lf 252219172996677640) (lf 139654620758136) (lf 252219172996677640) (lf 252219172996677640)) (lf 69823350956091) (lf 12913288357382577569822) (lf 3309867)) (node (lf 10671579287) (lf 125907840344261) (lf 9076870068535266164902) (lf 12886007872))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 136903761928345) (lf 2040033)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 53332622835744) (lf 3260743)) (node (lf 53330676293661) (lf 40136939708425) (lf 15638257893) (lf 15301927012))) (node (node (node (lf 112161729937549) (lf 13893058618) (lf 112161729937549) (lf 112161729937549)) (lf 1062946280693858444) (lf 14698569875) (lf 67076786634802)) (node (node (lf 117108257235091) (lf 16107823216) (lf 117108257235091) (lf 117108257235091)) (lf 855784546461073558) (lf 999920078253867162) (lf 3350935)) (node (lf 1946378261) (lf 4362592305) (lf 59930162520101) (lf 3244381)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 8255299691) (lf 109961363914776))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 121510330671253) (lf 16577781943)) (node (node (lf 118207768879251) (lf 16644751480) (lf 118207768879251) (lf 118207768879251)) (lf 4228341803) (lf 14832853149) (lf 3195163)) (node (lf 990879889489035404) (lf 1630403) (lf 1062975421309026468) (lf 3252619)) (node (lf 15369347237) (lf 5436448837) (lf 15906726117) (lf 13087506460)))) (node (node (node (node (lf 4630585349) (lf 14228488276) (lf 4630585349) (lf 4630585349)) (lf 15637717129) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 136904298930391) (lf 69827176415294)) (node (lf 119307280507017) (lf 69823350956079) (lf 140202699612319) (lf 3195197)) (node (lf 14966579351) (lf 1026932878649893058) (lf 66527500755045) (lf 13422362631))) (node (node (node (lf 9739988966106397196292) (lf 14362787894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128655344124075) (lf 132505178546321) (lf 508966138500743216)) (node (node (lf 1946329107) (lf 139651399532616) (lf 1946329107) (lf 1946329107)) (lf 303125) (lf 1794139) (lf 1843393)) (node (lf 102815008792731) (lf 105015911309487) (lf 1859683) (lf 3244363)) (node (lf 53330676293649) (lf 468414498119122952) (lf 15638257865) (lf 16107233392))) (node (node (node (lf 385055) (lf 125356808634426) (lf 385055) (lf 385055)) (lf 7449485359) (lf 46734814781461) (lf 1859795)) (node (node (lf 116558434312338) (lf 17047347326) (lf 116558434312338) (lf 116558434312338)) (lf 1107989974220062870) (lf 51133398294557) (lf 3326217)) (node (lf 6241361941) (lf 4362477601) (lf 486445941139456068) (lf 3211615)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 15906726115) (lf 14362542104))) (node (node (node (lf 5435957257) (lf 136352327729216) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 990909030104334484) (lf 16712016089)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (lf 104466155454634) (lf 15101305037) (lf 3178785)) (node (lf 4228128799) (lf 46734412161093) (lf 61029808136231) (lf 3277179)) (node (lf 56628540137507) (lf 6241755205) (lf 16175177901) (lf 116558702215196)))) (node (node (node (node (lf 1105927) (lf 15436447846) (lf 1105927) (lf 1105927)) (lf 1044931881714614408) (lf 1958095) (lf 140203773452463)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 417827) (lf 136903762043033) (lf 1148553160883421374)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 1843297) (lf 3326269)) (node (lf 53328528793629) (lf 12027628456416746422278) (lf 66527500755017) (lf 1695879))) (node (node (node (lf 13490135177) (lf 131953610063926) (lf 13490135177) (lf 13490135177)) (lf 130303739125901) (lf 5704933395) (lf 16175177961)) (node (node (lf 46731190542357) (lf 1753295) (lf 46731190542357) (lf 46731190542357)) (lf 279253966913945638) (lf 6376087579) (lf 3187075)) (node (lf 120409073885339) (lf 140200551866527) (lf 7181492323) (lf 3178833)) (node (lf 88521357631641) (lf 128107668906183) (lf 15638241481) (lf 17046757502))) (node (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 46734747664404) (lf 17114800375)) (node (node (lf 17044108140563) (lf 126458065109076) (lf 17044108140563) (lf 17044108140563)) (lf 8120639543) (lf 51132995575837) (lf 3244303)) (node (lf 121506572230797) (lf 12953460897) (lf 130307766132963) (lf 3318163)) (node (lf 2617548835) (lf 1925325) (lf 1071986469458690218) (lf 131951596797976))) (node (node (node (lf 9731940489) (lf 1695811) (lf 9731940489) (lf 9731940489)) (lf 106114751783085) (lf 119311441649815) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 131956697071716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855786745484361882) (lf 121510330736797) (lf 3178789)) (node (lf 4228112407) (lf 55530236715013) (lf 495453140528185382) (lf 10470088732)) (node (lf 12282355879) (lf 15906513101) (lf 15906480301) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4bdc5070d3d022e045897a8dff03e416946bd801607b435e87710dfd2b462ac864b05710a06147828100d92b3e1ba845a8ecf0a2403646c3825e002c36186f08e6b0f5c30b87350ee61d9a566c50709012b2e33880fb05a52b26015802d0f7e19ac16c4ac781ea120a545c84f15152b161568ac384620bda560c1e7048d2afe0628a48957b00ec08e4abb828a0be255cc45708b52ade28385288d9f0f5c36786fc8def1bdc02c4ab58cd21a7a559c05903721bde36d87710ded2ac60f78570955f017c02e83488913182c42c44838906194c2444aad8cda0e8c24447218e420162370c7690dc12aae26382f89553011c0b34aa785be0ba43e249d3805600a43bf89d30ef52a961d1848088af192422b855a954703bc242456b83de15142b54aa181ea121254fc41f0836163a4cfc2d305a203c44cf4a9d83fe0b4254dc30b1533180c34a44c5898a130c2404a9781ea127401f8124952b0ccc198806c92e700b4017858e86870a444b9434186820d0c0364a9381ea0492048c03b01212a4615682f8951f08441b04a8d885218da545c78b00d92a2606e850709092a1e1bd85a712c92a1601e82229507011c0e4816e95031dc435e800a8e531dbc3944a7f84a618ca53ec2df105129ee06280c9037129e601f822294ef038408546d58ede1b5253ac4870912112c28d4a7388160132538c50108ee11e422284b28e7b1cf41eb4a6f89a229b62f0868894d70a6c1614a69894a2912533c65308e1299624789b694c714042394a61888a123c2394a5f89d6133a52ec4f5094211e252dc42b077125e616a82d304d625e252cc6570b21295e17480c5021d29561bd845e94a700fc1e6437d8b3a0df4529857d0af207dc302892494a714fc2a0892494a3191422e4a4f81c603844954a4d85360ae2517c37b145d292e21483ba94930ae4326845c948f126c522c5c30cf109fe146827f00d9248613c892100b1290e0d5853094830b9443c46dd8dba016251fc5390af128f602c873f0ee21b6a51dc0ef015d28e62ff8a0a946f080c1684a358d5e23ea519c4290a6128c607c82d48e6f1cdc1eb4a2f8a72155a516c0f5090d28ae257867894530dec2d1855c944f06d40844a258192288a4b2c9650ab5288e26d8a2186f6118a50fc37508c5287606e82d2943702c40f382b894330c0442f4a17818a117a50ac30510bd284e07a82d294230c144024a0f84e60d82506c11304351ce6143824e8d930f5c36487389417012c127493584ca08da126c2310499071e0e38934941310a41dc4a0781ea0b52502c5450cda0e8c2d6858c940716bc10e4a018046009416149f989d627e24ffc60b0c6927f6156832905f127ee26381448e431b843b4872093f3111c23b49f78a8a0e442d6856c8a231444225848093eb03c403649f3888e11c2142c28500d927c632a80ae8bd317a4399c5470acd1afe35f873307ad27be29c855893db1dcc36049eb84ee10bc31b49e9875216dc1d249e78baa188c137826905ed27961d189910cae16324f1c07500e60d622e4c5c90b9a155a4f0c1930996146a4efc3b700ee0eca4eec5390af5276e323869693b3072c0e6886e93af09b4131822293ab0c7416049d3895626d24e8c9c3136201b24e1c22f1385273e1358222939b0e442b349cb8c1618c24e4c3a30915271e35887c8938b1cd41eb49c3866e0bda4e0c6a10fc526fe33582d2937b0cf419f806c93770c2c17c49b981a626de280844508e526d60e6811e93670ab44d8c13706720be2367c6cf0e7925fe195897e935f061c4cdc2f905fa062c4cd49ad86760b4a4d5c1ff066e0b3a4d4c6af10dd269e1808808934b1ac443249a386520b4a4d0c5c31339267e0ff806c933b199433c499b84ce01b24c7c02f131d26662a28566932f17f42b449958a8a15b24c9c5f30ad11cbe3b4872e93230e8c3368486931f19e4330866307512636328856893170e442b6498985360b7c15c49878a72165c2ad49858d4e1efa4c1c01113030db41b783cc881b0914123840d009925fe196806c92ef07fc4bb833112fb195416b497b84c225e60c5806c92ef0cc41674975850607fc1114973850601b24b8c1f1044925be19782f892db111c239439b879e0f341fe839a92d70e8c2c64969860a21124b3c6e70ddf1dcc37749658c92117a4b1c963050e0a2c43a496390160a4c4104961850e257e0f785bf043d257625380cf0245256e26d84628e171dcc3854959850e086a443c8870021255e21a83ce92ab12bc25388e292a71e8c45d806c909321243c5801092a31a94437494f895e1274477494d832605124a5c31d0d2d18363068605129301641eb86dd0ee61cd24a3c2d105aa065407f494586ea11d24a1c445090d250626d81af0a5524fe2a285af0b1124f60c780a501f924ee2808688927311142404937819e1124239493583aa01b2499c05900721b6c3b886d09263011c127492f8e621b9602c86cf0dc924b61ba845e9257002c02c86c10ee61b72362c00b0d871b14361492981ba0b02493c381124b002c1eb86c30ede1cda366c00b0d9e1b32491c05904f6248636d87710e21247e0e881c300d924762d8820304450f9e1f38010923707e4306857a89bb109426e8530923320f42cd883e922f0e442384915922a23f42cd88fe922b16842cb8904922720ec2d0883e92231e1c3c782e10f75) (ReplayFast.packedGroup 6 0x17ec5d6c8cf001e0042586c8ff118e17d45864b918bee2e425d5c8210be620725d4c32506461b725d3c1a3174b05fc0844ba3835a14c258cc637163210bc36e4ba196c211745cfcb831701182636086c50dba182439b4b9d96aa0a8c4154b9b89a614aa5ccc023004204325cbc6a70d6e23ea4a8c95110f12e5620884170c692e4e1f883ef08c52e462fe88fe971f0dc41b9865c8e3b002c38e4b8d8e7a1afc366872517170aa444d83889713104420a852e970f0fe42314b85884a13642944b8388ba0fdc22f4b818d921d442704b7f96c21b843ad850c96fb1b043814b7b8d6e1ad447b4b7982aa11725bbcb610a192dd61b4836508bd2dce46086b311992dc65b788790d4621d25b7c6a70d6a24325b6c82512062dae2fe868896d31b045b3c7570a192d9633f8b59166e04225b1c1a1030204225b0c43d097211725afc43d09a62d7628484c096b710fc4f6c9ed01d12cde33f8181166d2d660bb81790d2d06f637b81bc96af105c20a869296ab0da41b5864e96a719fc2858b36963318dc319842516312d4633f831f169f183c34a4b4d967a15741c087489697180c2c44b498bca1cda5a3c30f0d2d2d161878b1e9687196c2454b418c161a4a59fc52f0c5a1a6259ec5e30a76156259dc43d09a6117259cc6070bc618ca59bc3210d2d2cd62f78688905b21a44164b33804600840854b27964e121a598c31706321b2a597c5e50c6d2cb62ea862096570b4416a8195013a03fa0d4c1b503521fea594c833001e1e42593c0fb164b146c2404b23817e136c22e4b218a8a16ac2b44b1f8cfe2c52136c5870b1a09b43114b1d8d9a2c6e26984d90e79108e215842316252c663038748962f151431b86350bc2180c2b3858706ea0e741d94b158c161a52589c5090a16252252cca5909152c4621f80e101352c3e40a88210bea2c02586c00f0edd2c2e21f845c96131a8443c4b07884a2522582c507073a120a581c00b0e1e08aa580c00f0ec5259e04c812f12ce039a57fc65709012bf6007884895f7003c3b84af9897e1b0a57bc00f0f4526a635889a8925f104c49783a086071f94181880895eb063c052810095e71b943b04af18c3a15242ef4aef86c61d544954aed850e0d82575c2b11586003a574c483090a19b41d34ae78a8e1972572c2b107c928ee0678a3a95c704fc4fe4a87853e0a8436249e98812101423b49c5910e0be24c7c2ad06760bda4c0c53b0c9d228e32a82f8913f142439e86c90dbe1b3444dc53d0c9d03ae158844901d6050405748978cb611da449c29b0581223e14d82be91170ac417e458b8b1619442c7488782860f92441c8bb04622206007877e90fb0db423b486390d208c4416c00f0eed203e03189808fdf106c4c740118f6e00423e6c7ab101d1dee3bd87cc8f471eec3f747918f0e1e423bbc78f0eed1dfe3d188868eeb1e9c3ba47738f661dca3b8c77f0ee11dbe3d7876e8ed31efc3b447638f061d8a3afc7990ebd1e7e20d89e887d71e7c1f547558f3a1d52391c01f0e450dbe017836e86c71e4c1b1479584de2a1a103c02d040d0ea620d83a8874b106c1d243a788360e9a3aec79f0eb90e8620983a0873f104c1cf43a186ce0e821cfc367073d0fae3ca83ea801f003c1f5401191360042407c88f00211f363e680108fdf227c0084791905a00423bbc86300211dd644580108ee7225c00847718fde00423b7c89300211da645180108ec7203c008475f90fa00423aec88300211d5644080108e471e4400843e587ca00421b7c36f00210d8e1b1801086e30dc400843db87b600421b6c36d00210dce1b980108e3f1c8c38f47158e461c52384c7230e111bf639186fc8deb1c8c37a46ed8e461bb236bc7230dad0f5e3af83d680b31d7c02c400b8ebe002a3a6c75f0eb91b1e3b486c68a871dbc2a144438ede110a382c76f0e091ba63b786e88e5b1dbc39647498ee62712360c7730d811d1e3b9874c8e4f1dcc39347178ee61c5a36dc7710db51cee3b887548d0b1ddc34246e38eea1a122a1c7630a85110e3a384428dbf1d2422143d78e760f5a02cc6e300b11b6e36d80588d971b7c02c400b8d96002a363c6c700152a1e34e85d50c72188a1bec37706f9293e0118a4e93a30ab44e849e7818a2a1a39ac4170e6926be20f89e6930301a44d7439b93020e6a499c0211265279633689e4931f0dbc4c7456b8b5e15aa52fc44714bd09362f8824c93df165c4f749e986de27a24e1c2ad138526ae15689aa93ab0a8c4ea41fb804a07ea0fec02503f9110e1b484428a870dac2a14433882210ca1c4c3650711185e20b86168c33105c30c450f882a143a286c4150a190e2e1b2838a870f0d941c34039804200e201bc021006d0e8601383a0873f009c1cf4431882210c2074c02301d1039e01180e695c30cec390439586da0e52020c029008110e620c843881ff00ac07f41018056040207ec02b01f9081e13282068c43107c3104adf805a081a28dc41d0a350e5e1b6839687330db41cc4623883e188a312c41f0c49152e1b9854a8a33107428c451d883a14721d4c36f07510e961b783a4874f0dbc1d349e1883a278249ec02b12792b7630589dc95b721642cf884a95b319b41d1858694a70e8c5294ad78dd61b86370805893db002c4f686e68e4319ac34f43278e420c9a4cac5af13292b56328856e95a715142b446c18d82)) (q (ReplayFast.packedGroup 6 0x282a181c85b17d6102c2818303051618ec1274beb90b2212c42d884f060e1fa42778afd0c36320a31dc85b0d46134431d88510a0230b231dc85f10b2212c42d8beb08b60dd4429866d07462b642c6863b184f082c1e54beb8c8a214c33683a315b2163430182030d2a0c544134adb93ce24a442e8adb10b6169c2cd884b10b2269c2fe81ef17952b6e2f9884f060e269c3f481ef0516282c4c986890a8e309a4f3c92910ba21144f388590b362faa4f3c84513ce08046408857188e15142c9892910ba264c2b48adb0bde1a9c3118c8395b2214a640c8451252320442e49e7908a1ad442d89e710a532062d08beb8d6a216a4f3c92910ba169c2d08bea8e7f0704036460982d2059c205804e829b02fc171898903d20a6c60485a113ce053454086c70da21cfc3798c8108ba118c21e83810aaa320c0d581a7033a10c430486309907043c084803901c601c4099c13302b1320605f815509ae043c5da803918ff01d403b8636829b0b8c05f843f01c22c4422e814d021131f62818afc98f701dc039852e827304e42674c79807a0f2a63bc4910cf131d622284910cc6303c4a18c4f032e11cc261851a98e703745744c718b1a07cc4474c6f81a611e2636c663148d31ae62b885a98d3194c23a4c6783360d822d5c6610b5619e2632c37b1095318e543864e98c3080c42c4c5f8c1e181c4a44c5d885216744e54237848a176411b4c5b8b6a163a62cc665095a312a62bc5950c1628fa56ec59515b931562de867898a70dd42ab4c05872a17ec201868893cf169c1bd89e703d2285c324843d1809313e2438481032e313604e80fc987f149431a4c2f962a190c2bc4b218c5a2c1c33d86949563005408749298d6221144948b2112521ac44228ab10d5e1ac442286a11252313461f8c4f10a61e2c1d38677109e314407a8c2e98a3120c2438a750cb606645654c4f8b8630fe49486b1108a30fc33c4c4d92521ac44228c4b187f0b9461f4c4b8b6a19e2624c4290a5d30be17287c696431994558c2db104d24a64948c2f15621ab442d85a30b3a215c42c88090bfa2c82623c1ef101131160da8c3d84ee0d62558c9290d5e1ac442286ad10b621545588c3d036a30fe3e3849f10a530f62978429185f212c24d8852983f19ec61e4b49844608940f9820303de30fc42c4ab1925219dc429849f093612443e3884b10a230bc1bd885706ea213442387890d5e2154356885b0d42217c3588845036a2d2460f84290c6217845588808985f213442387890d5e2154356885b0d42217c49488530936212c24888510d62211424f87c7036a19dc5a48c1f0852142428583bb0c6a00c41398275044a202436e81e703de2d3442b4b2183de2c82612c317184309d41ac4c1f8852183c3038b1309b214c25a4c429036a09dc31a869106b124a661786791252307a4ffc5e3169124a6617867918420eac350885f0d6221144ff830b1252209c35786ad185e19e42c9885b10aa1e2c2b9860b074e309428388530902196c16881f30b7a30fe4ee8856984b182c21483170632164c3c48847109a1a4c33d867d188a252461f8c24988b06dc29749ff8d421abc35888450d5a30bc33c859310be216c42a8789108e21342da85c30b7a2164425885713fe09dc13a8c3f1881310e22284709883182c58a86990cf62c4a61fc4290bca272a4ffc84b085227fa61ec67d129130ee1bc83b2925330bc33c85b5185e19e42e186ad10b61a8442f88590d6221143c583a71252214a61cc0dd090524a63058315162a1a6432385071252120a61bc03104e6086a61ac5490cb930ce2758472986319f43494b07885e2c1a617c66310a530b618387e8985702fc5114c298e3a0c22613c4ef15f930962de8856984717fc2f88afc984316d442c4c1f8b86212a60ec91b149d304e42784eb1825306e0d581089833100c2b84c178a8a163260ac0dd0a0e2ba256dc84b0b4e2b6c42d85451325304e27e8afc8acb11dc2b28688932716ec4c94c1196aa280416182bf0d8e05fc37580e6981f198c2488938981b10fc2be86c10e560e7a605c265046930260f582b8852b0ac409d82f8850b0a541424c0785360c5416049a3855a268a602cbb50aad300e2f28c018bc624925ffc39708e10406053810097fb191c34a49f5952a0b44169820513e92fee157836c854b0a9415386c097f30e1c39386d297ef118c59d837712912fd62ab864908b52fce062845c97e303e422689908b9b1734327460d8c6e18cc21784250c192fbe45683a311cd0a36146893097db10fc22f4beb90ae2814425489b82ea060429542a98552226a155c2ab17d310fc3274be78aa2193a5f2c53b0aad2eee15180e317752f8e39b853d0d892f863be87ed12912d3e3a48ba9169e25225efc73717bb1cb41cf4bbf977e0d825edc2a317ad2f6618e869497af0c7417a46138c261a525eac6070d2926fe19a89be97a7104420a852897a30da41b2845a979f28043c24bcd8822105c3184bcb8a8a16b42b44bc996662dd44a44bc7889619725e2c1b3178700d408749c98cda27225e0c6050af12efe4988a94977b1914340868317061cf25ddc31b05812d3659e8b4d177317943a44bb7816a037c0844bb58bca178c2aa873d0d9a10fc05a845e947b18cc31b825d147a10c25d9c5070d2d220645d8880961b2ebc5864bb18bee17fc5d64baf8be6) (ReplayFast.packedGroup 6 0x28c43d1496b840616dc663896a99cf14245ef4cc78cb2194410185b7198d3316104836099330e44399c5bf0e65305e2d78c16992f17843184b27964e32443328ce714621ac464b4b278d62040c64c8c910d16147c66283ab005a339c5938203074e07fc2148665192e0abc07c8cd9089a0b4c28389e10332146c29780af00da0d141f484c30336036c17e816b008e08d2496c5370c9224b42b6478b83d21e2a675c65b0592122a674c65919c9339e17286b110d90e9601783a499cb2a54565806c99c70ab40ff833705a13386268868899bf196c2404cc58206326c3588cc4964f199463b8445092216f42da83a7181e2c9c1ee84c317fd32466488cdd85ba0ba44204c9182061ac46484c778cc631da66dc39708ed336622680f9091511fe332847f0cf1335e21581b70a61335609d816c99a710ac1dd4cd186f20dfc492419585aa06541684ca18332122a64ccc990fa532466488ca099830f7c6604ccf855e03fa650cca10f89333623a847308060e5a665c02b005a0b5214bc21d010e0a5a662c2e510c9326e66286b118da326a664c04702d51d9e0528766998f32ac1688223007a2a5265bc2ad06520b4c16881ff196e0a44036818f13f9331663687d68c2b0c5c30a869499870abc3bd43ff87fe10e2660c3e90a0932fe03b8932997b1a844864cbb8d5a238265cc6a1104932de39f8360996b0abc3bb4cb38d621ab443a4cb18d6221aa657c31d163d32b61338234995700a4016822299530b944354ca797521b74652c50b0d2d328e29c85950ab1328616d87c8993f17f42b84c9d85ca21d264dc2e510d9312e1578a9518953266172886899230b946484c9785ca1dda625cc4b00d932466488828992714e42ca857a99230b743e44c4b81ee0b4a54fc03f0449275e1b4836508c125ce01e82248c5b2c1c31685d2928f19c44774767831e03fa31ec0c10066043a0f8c583074d021e10e8087044102a610185b513ae02a40f882d10cb2324a2c2c0c9017a1f520f8c5b50cf207c4101826f19260f0610185b50b0a325c625863d044507c610185b518b616244b983a50cb212bc4a340a993ae16d433c8203153e003415782d505a206540548c5b0b120f042a28221044607c413087668153080c35682af05a209bc16a80a9192e19724ebc20313ae28c61578a3093af16d433c847f0406324411189d70c7a080c6498c978cb21524168869d0c4511fe10185b518b6162423f865905a932562a28c9386de1632648c36f1895323648188b7144a2392625c029040616d42c68659171d0f061e083a495f71fd457d497d8cc2312a167c97d059d322e18a86968b1f19b42db83a30b1d320e21d86451766133a5e3c669178d31ce227809f099d31ae00780d498c310fc6144c2388be304e32485568f1715545da843d08bd0ebe3258558829f320c42a8307108a24a442e8789108e21340a787c705d202f40d58109075e209c14d898901c2302435386b503d21b1c362885f10b6053426e86df0e6e14ec24446df89aa142429544898e6e1b7c33d864e875f24a442e814f0f8e0ba46418855035602f4087803102120374183884510120a1c2a684890f160ebc0f382250d6a17121d7c307108a2024143892910ba053c3e382e9017a320c42a81ab0212037408780310f162164244884b0d4e217c4c386b5075e31aa3c5c2030cde086c16a81e705320ae2244c92910ba0c1c42288090d4e217c0a787c705d2320c42a81ab017a0c0c0878031050e1e2442383ab0d6a216c26e84890b6e216429c878b0c16079c2bd8b4983e6086a3c5c0bd05d2261c15c80170c9a0a7c1508b2318f9053e183884510120a1c0a7878b007e304c61186b510b612242db88590a723182244c2231692080c2444c618c1615ec0f98849055e03b416a867110a5308e353885e982724a442e85930b2e3184111478b860e21146418855029e212c3c58a2510a11e2e425880910aa1e2c35a885b0852304c26881551846322c624850710a603d45744c1390aa322c294850710a619c42228aa0829f0c1c4228809050e320c42a892910ba1e2c41382df053632444288c8d0d6a134442d8c8b029e212c5198429033614a41b0850710a60c2c2228c730581053e64188271922214418388450d4e1ad442d8c8d09a224a442e85a11916304c2e3885f0d0e202414388550f12211c42683ab007e324c0f3898902a613740a74c93848e086c11285b7040d324614d892910ba0b7c1838845020620241438c8310aa032426d895b13120dec1c281e703d2212c22e803f0c8a10fc10d81f31821308e427844718461a22647c4290a513236404884f0d1217fc2f88afd088e322c23980cf1091322e249885297c714ec5f142d785220a0c54a806d01e20b5a644c0ed12b9321e07a86710926250a642c6b310b5320e18386b7108932060a981570a6127d626a85090a51130633789f4829f02c405b814f018e0ad464086430c9214f444f86c509821cda640c55b06ea0e1c23a872508761afc33e864e98fb2a043928386988f049c0c4812297d70954298852b00fa060c3654adb84ae094c2bd499983d21b122d4c5a9133117d628185f50d111cfe0e7873e93cf186c2a485888607164c494885d13ce2b6c42b85a10b4a165c42d83030bee269a181c859060615243448c2d1417213c2778c7c86070c0c344463b8516))) (q (q (ReplayFast.packedGroup 6 0x2fcc0a4801d0c8a192458a857b1a9e07dc63041018d4e235c07e81010ce222fa1f1c0dd059d040641982df01fa233c080884f1a9e356c4ea8b1f03e603746aa41018caa01ac1f182f705f208d41f0806915da1adc0cd81cb11861fd40a280a5117e233c20d841d0906124c24e88bb114e136c51940fd883610746a48a8f1a6e213c6a888d701fa04043ae82f90cb6122c45f475d95ea0bdc158875c95eb22fc20d83e100d601a41f1841d091611340a281cb15da08d2080c3e100d601a41f1810115ea02940a286b70396230c576836104e6350411a82f69a83233c20d841d083e196432d85910902232c24e859b0c16229c21486348203106c035806907c6107417c82fb0cb604042408235022a2bb207ecd37109e35240348d41127a03f405382f89aab232c52c88be9a83106c20e88bf091611343ae4d37951e352441988cf083a107c1518d4f1a6e1f4c17182c1117e037452c88cb0d3e2c7c46b4d37860a1fd440a8ad983962bb2547cd49106607cc547884f05be356a547cd4910660b7c6a48ad907c62a3c6058aed03961fd435b88c3040e34dc4638833053607cc20d841d0586037445f8d41090622ec24e8a25114d2a3e20d83e100d601a420f82fb05ee19641588adf028a161c0e58a8e95b307cc41986750fa60b8c6ad884f117e106c20e841f1aaa356449e8d57091616dc32b8ad89ab70a8c6a782be9ab3106c034841d05f2196c15880fd0915355e20d841d127a120c24584450d6e12d26aac06b15bd34de20d841f0a8a16bc2c34c4d890631342394c27883610642df8d3697ef0c2c45149f78b5e2fdc20d84190722309c4fb4d53840616d45fb4d5187c60f841ec8afd083a107c197869e94b3106c20e841f14b1353e18e8d4d8d4e235a676c2d119da0b3a5bcc1cb06c1054e0a98b788e43107420f8720958f106c20e849f158d352e29e81e49a8719c450948cf87b20f841f18d43119e0c1c57d8d49069601ac03486a3068e0c0457e82950eb9352620d841d117e351e5d8875c9a77106c20e848d1a752bfe57f85909a8b06dc3724d43919e1ad44344d1b8546346a6a0c41b083a19b469fc493127134f61bd855c9a7719c449c4d3985b60a6c18a82be9a6f0e441e34d35854e03841614d3384062fda52cc66d14b134c632b848a9a5f13442808bf3117534b62778b549a5703145104d298d42235a693c8dd018a1f6a692c37b105d348e32582be959b315c5a0839d15992a26544869684c7098c3114d2197a202ec3604d1f95021b421c6c38d09fe11c2257c49f095e0e9268ec16902da02040274d1b863a0afa68cc4eb09fa2ca268bc4a5122d34565a88b53163224840d98075021d1e2e0628c090f160ae2689c0b516153446314860f0a6214a40d98b1286570cac17d4d0f88761172686cc950af1342e2d28d0986f6308a683c13f02d533ae34b825f0d2508ce195823305ed0916117824499cf04fc17c45d98bb20bda551c44d15451bde37b81ba969707cc5a5461b827e05b22f6c2310bda186c2ef4b55827e133a44fcb55113d2c862088b20947b009451e4ba196ea2e82606c369181933461b38cd0992b0d9c64a4b5b86d22d6a23fc5b508fd2c4605a8b10828700340a140a98cde02a25fbc41b083e162a44fc415113d2e361b28b8c969f2d5c5a7462d882218b24ebc9d717ed28f65ca8a3c96ff10545bf460d972a18325d0c41517410df61b2837c981b19246064cd1882a2f7a5f5cb8917d530161b28cd0884710542114399980a0e6262fc41718bd2c1e2088b0699b30b744494aef8e462bba589c4151625325620a8ce6989700346254c7d86ca31f25adc02316b52f863f98be092f3332c4bc463b8b5e32522fcc5f90c752c461538b10945f195467545998b3228ba516c6711459316e3308c5a96bf19f45af492f804e24ba51dc44d14752c3e5d78b0e901f01744074a318ce228c25d8c67119b116a62f985a8975f17c45d84b978bde2eba4a8cb9712a12eae5c88baa960320545804afd909e2bf257bc8d315ed03ae06780ea9a0b101c026479f805e1e7a1d4c02f07510e9e01783a690bb24a442e4d038252057c17a8227049533fe0b48cfd82761da267dc43d087e1b345e0c7310e7a0e7c5e04ce9818a0ae232fc65f0cc623c24a2c0b11289331e11882fc995b03443b441af835e28ca648c42907652c9e1bf81eb0ab518be46b800f0ed118b6317862c938b238c22288ee92e70664264851a8287050c15883e9138a32b417e43bf865608d20f8cc91164e0b94174887703e2217419482ad077e19c44a3c2d301f21e8a1dfcb2705d223ba0f8cb2705d207c447743bd840619bc60b41f183e219fc59382e9192219c467f8b41120d0b26148897283e32c9c1748c9119d224040f881ef104507c65938c9105d20b9443b8ce91202251c4778cff198e07fc28388d30f7607c467286590cb633ac1648485074e0ef41df856c83e3324459382e90a0e251c4778ce912020b9443b829119fe331c67e82250b7e1eec0f88cfa99fb1eec01e8cfc9a0317f41274cff8406331a67ec3a719f733643d14cf9920e080c3378cc711dd33de0628a5499eb0ca415682d099e70b54678c2af0f4533a61748ce899df0c144014ced8ce21d9a4b5c5b70cde080c4b54ce9928e23bc6768cc692d70e8c4b5858d05220a0c6744ced83e6080c56e8906998f) (ReplayFast.packedGroup 6 0x26b615689ac989b2dac4054c4b855a1972613c30708361d7260ec02b005e121a608c02b005a0b3a601c8db19ee23ca5efc8db09f61fda5e0c8fb09f620125dfc375077528d63508a34974713f441644678cae119c2b74af585621f32575c7610a1d2b3e2988ac78972143a4b5c5010d1211c42ff839689eb13d43e9c4450fa50186030896a868701841a14ab580c22efa16bc06105ad2a560308c6a94eb018465b4a7180c2312a52cc06119c9284e0308c508e7f018439f44c180c21302142c0610509003e030800e93ef0184575427f80c209fa4e8c0611529022e030808a868301841a049bd80c226f24cfc061133d0a06030828092f301844bc499b80c229d20e3c061038d25fe030899a923f01844e8491780c225fa036c06100d9235e030891e91a717c431748cf93c21212465c0611556003c1f58b8e918f01845758b8e9187140420c82310fc922fe06282e5144d22ee31386ba914f01841a1835b01f60b3a43fc4eb09fa2bda434c30110b9213e2f189489067151459a826c902b1ab4482408f8d6221ca044c089011e088a3fac0a10f2117b62a485ec8fa7123c48b479b88962d523aecb6b10451c8618387f88b3b0c1c3ff45658d5a200220fc8350a021f9a20ec81716d6237220dc8e30a02200a1f8c52b07e214ba20cc50109d613f457d440f9046242c2fb868887b30ab416a43498b6a16c435d41af99c214aa07ec2ad05ed018620d841f00c2234c07e88cb1aa6316c0f986b1106634a469c886881fb233c03088d31a52182c43f879b0836103c20e80fd10660d2446188bf181e31b445d88a70b3a10a431a86b110d20c540d7827704ea1a5434c8523188219141bb845a8693018435788d281fb018446980fd158e22fa07ec06111a634a446786b110d2199430587d30d5e230c0da80fd0cf206bc453849b117d06be467859d085218c40a6ca6f0a6103f60da8d29119e21fc3cd85930b7a170c46388a70852312431a863104ee09d42f1806b8bca2c4a030c06110d201ac0a6850101f90536035814d069206bc3444349919e166c2d088cb13ee231a0d7c5e1035e230c0a683ab07b201ac228806110d2233c4f583490c6618dc12f84250832231c2fe881488331784434830b119e19d4313879b081e107420f86bb0e421a7c41986670626232c36e89ef0a721c9c0f583870aad0d261a78868835f05341ec806b00c221a4467879b081e128461388c70d4a168446b8315062e20cc1a488cb13de182c0f48c930c6607ec13b870516610536453806110d201ac467814d0bc20f843fa868909a213cc0d788c287c31404536414d919e229c2d383d900d60184434814d118610a41a78636829b1a9446b8315029a20ca1ecc06b00c221a4173867507b220cc14d82c101ba22fc4678627083610742418445091a122c33486ba87b3233c030886900d60c0442786750c4e107420f8ae1029a1aea1a4c5b71a65053669d88be80d722ec030886905ce01ac42788bf029a0c2c1a488d7062a20cc33882ad056a1f4c0628351143a04221a4c41d083e2ad215ac671055a284a0a6c06110d20b9c40a88bf117601ac42786750836107420f83070fea0ad44638b6b0bfa05340f784d115c219a4419829b05820374245865708762b3c2b742b580c221a445d82e7119e21fc3cd840f0b420ad41a4845f0c9a192421e843f057230242ab81e918050d2645d82b5119e168445f806b109e018443482e710fe103c20e841f06f60e041c288a706920acc2a881e90aaa0f6432783e1119610644198ae111ae19ec33e8bdf18ad1066467887f0836103c20e82c101ba120c24e84950fa6230c4f58c1c87c3107c2c781f30406223c41943d9914e22fc467887f0f36103c20e841f087633ec465858f139207cc10180dd058a20ca1a4c8bb070a0e0446785a100c221a4173887f0f36103c20e841f149a0ae459e88330c8e2a1c570873711ae2d8434b42b5917e106c20c80c5019602ec15b82b50fa60d241ba837b114e127401f83c88693233c2d088bf00c221a4173841b083e261c2ad88cb0a6e190c29e866d0b2207cc1018c1110650536467862716d613ec35d40fd860e1fd2035c061060221a2030c0611a9901a62178ba280c303f420d806b00d2107434588bf00c2351c1a4406181fa22fc467830b0cea106c20e83d9065220cc16f8893111e03740f98a590906232c2cd860b162a07e40fb86990c8a12f433d818106b6053403081e7149a0f843e980bd018a1fd445d86b71a5e11142478a710aca0e5a1f0c095117e107420d80dd090621fc3cd81030926039c45d86e701961b02030c8cf01ba2964465841d0836120c313887f0f360f6410d821d078a171403084990926230c1ca8b07139617842b78ad51a6101860308040829b0ca441980b11312079c030821b043a0f1408c80408203032422e40fd917e04043e980fd0ce220cc17188cf0d4e235c33688cb0b361adc4618653069621fc3cd840f07c21a242f089cb084a10a4453875d1176031459d88151a2a2dac4638539029a2f04547c71f06111d7620d8069083a123c62643e182021f4c07e867110660b8c35b88c3119e106c20e84d107c214043fa81ab017a28cc08488a701ba123c24143e181fa040426887d30ce220cc17188cf0d4e235c33688cb0c16166c35b834b10fe1e6c1f083d9117614140628463157e)) (q (ReplayFast.packedGroup 6 0x1fda6e9cb6b10ad36a66d4852e973714245cd41958cb632dc51641178602215a080c195020221e408b88f09b5b0abc3b4463f860e2012135c0cd0ed1045e24e83a701ea0c1c4028dd70ce203d461681168203040424f826b0c7e21b26d3c7ff1ae303343b94d698d5a004231fc49f0cea36bc6e9426b8c7e09ac08049718712116a135c0ed04d518fe080849f10da040431f89710cea374a4b8c665055e0b4c16a81ff001a328403683391ad518fe080826b893e1dd2130c18b1ae20d1208bc1171ab506fe0ff821a822f328415689ab04c20ce4665806c820304044378195078209ac4b887ab0c7e00fc08e830110aa26ac08b8ca1037d18fe258863f022d32d6360870303f518fe3d5863f168f0c0442a426b893a0e9c1358971822e190606687cc84d70c0442a82ad04d6045e18387fa8203065408b878f0202141c436867101ea12741d3848b17620dc2080c117020203d44364101822e0404435849310d9040608b886d0ce204041858cb505a506fe0df806c8203065424e83a70ce21a5c5d9867f108a19043f584db0201190633882ad199626ac15a833900da35a4650463f81a632844d58261067201b2130cca1136634a208bc261168e03d407681170c7e129c3bf463f89621c842808dcd0d121aec2fb86410c7e25c25a3c261168e127425388d8968f09846ef8b470a0e06541d382611b4e19c4249848b0cb636b41354b4784c22d1c6efc7210926377618387f6968f06541d38261168e369e25880d31942369c6cd487d86e221f26d3c501135626cc34486bb00da32ae320863f1955328601d81c902392d1e2498dad04d60ab45a38850985b0abc6d34261985a09840768ca084c330b424e82610e41376e2688dc29b5301f41ac4261985a12740ca88eb185a00fc130811d019a328624e877484c33284616803f093a07240df8d29059a376c6d482609bb726ac0368dd9801a1dd2650cc2d1bb632826d9c2af1ab536a62e08853168b2d144764d29982234a41674261868a09841114ca1893a00fc3908ccb1b5236cc08e4c2d88a212c407a8671032a32846ee80b11bbe0ab46ec830f1859377e22881951942377405884b101ea19c4169830b1bb30e9c6ec8bb308ba117c26884db06f637343fe4bb3887619145d9848a9bbb06546508ddd055a357a6eec451096206541d38da7194237226ecc3070fe1328622884b101ea0e9c6508dd7819a37643388ccb05a60dc41f28d5b09160ce428d4ca188a212c41d38dd6968f19fc5a3426b81ea19c466582d305aa36a46d3826b023a00ec1b88ca100d9375e6eb8ddb855e37661568d5a9baf03d43388ccb05a60b546d48da704d6047401d8d5b136601b26eac0b11a1e122a6e9c3071006127c3fc4dd18462177a6e7c3510a55373634485f30d75372e281862e9553003409d8aa900d937261838770850317f4140824e9b8f0c1c3f244af89de05a2140c2810d7506560ca886d040628c43bb43c181da1f32142c14f10ad098e101866f060e35541ec80ed0ee106561808dc7078219d41318dc9094e0e940ca89a70d760d24257828b19550656101866f055a0f646658195022e0a1435d4dc9840619bc6ac83d901da1dfa131c2030cea19bc22884b1007e16dc40c8223051609f41448263005e32dc0ca806c9b8f080c33780f514620f644244dc58bfe1a22232c4eb09fa119461a865d07d6003c1b94dc38d1237062fb86ba9b7f034c6d64dbd8a36122a55cc37b157228826ddc1a50a5536e61ca85a8895f080c33785b10b1a196416a8195022e0a121e0c3c1040619bc25780f519e512be1e088ee84c716342c5854904c50f06101866f095e16d41e04db78cde0ab46dacccb123d36a608a8da89b630ab4337891f1b6236ce0668b8e9b63011c0e4816702762e3a6d7c0cd0ee936b6066877e9b57111c5aa42058cde081419b82d89b5307244bc4da7889a03e405789e11761233e157844d01f2233c0574da5860221626d1c1e90d81368609d80ae9b3f0c0442d4d9d86de321a6cdc30110a5366635387c89b2f0c043e34d958f9e0dec5254d9389fa35fa463c3eb118d36461018c17196e0b526c7c20305ad363610182d70445362e058811c9b13080c1674d8783a607140364d8581ea268a6c1cd4f1005265e0f789969b03124c4dc4d7f801e1dea6bec121024e03cc01d806c9af7003c3b74af184622bc26bcc1c9023a35de06687a2850b0a1448e4d758c3e1e7a637c50118dd35ce2fe856e8d9f1b3c0dd434199960d044cf4d7180be076a6b7c0f5142626746b6c5b50b860e9a6b5c30112510f062c6858b0cb20b5416880ed04de0f026b4c0cd0eed359e541891e99e317fc2818688928f33c44a3479f8b221e7c2c44d658b4e0eca6b1c0d10f4535862f88af69aab35546afc30706021fa26aec5ff0469356e18088489ab321ac6abc30110a1355642283050fd5354e14a87a2960b03745824d5185f608e43444d4f89de140c57b4a7594ea00b467a4d4d8bde15ba6a4c659040632dc2c64d4783561faa6a0c4fd18c134ee69888ff0b4a22ca69bc4d1146534ce19d82ad05b134c62d385a1115d34be1018cb7182d34a60ff806c810305a40b681890102077268ac6230b210e36222848f0719339627e84eb0c5d32de157836e952b2a5423a4c6b801e1dd2630c00f0f990e4e1c983eb001e0db2628c00f0ee5) (ReplayFast.packedGroup 6 0x2c742ad458b8bfa07bc34484ef0a06162c41647018bea21a2005c00b069202343908d9b0c73059c3ba400b80160d2404683070602200c42e85f582ce1e8a2c5c54713261aea005c49d1c2a0d240468103060e11ec2c5811700160c0431c400b85b634e4603810303da002c04980bb087e117c1bd876e83db0adc5ba411783d6158c2fa81168017077c18a872f1bfa09ec00585a50e0207b22c5c31505b61cbc69c8c07060e127414d83010572032c05d858b0c711cbe20b84150d3118e63f8884b02ce1d7a2c5c1030b16169418185630beb059c3b7458b84f60d941b5855b112109ee18a8dfd0b16015c028850b034a226c6458c4906b219ec13d87151635162e07386e70dd61ba4360872f03ea07dc1d086cb13c6296a23dc2db1a72301c18a85fd08f6077c6fe82b70d121344585889b08c6039c00e8ccb0dcd11ee69c82db180e0c546fe829b0572032c05d868909a22f4c5e8889b1a1a039c28486e70dd634840fa86e1036e0d6438985308693205c70a810310321274408880b062a0b6c4118d39103207cc18387e510261e0440683011012301c4f3881d168a36c40f48de70bea207c1ee83e9089613bc5aa868908f618041a486390b15279e408880b060e1f9416d88130f02203469c8c071a1a373428584d10a062c2c66b80e70dd61b8435d81f91b72207a2fac1f310261e044058de7103e19b435d85f50b62279c5804de783f216645378de69b6316946d84e178cc6113407786791ada121a70ac08d10520c1c3f388070602209c709c1670f21091613e82449c23033c3bb4a899512224a60acc150d2d383e32d84470892380c46182310d1217fc57d4e0385ee380c17e4c6f96022cd440e473598de1404344840514c6111c39a876d8be20faa39aca6302ce0dc230bc0cf0ee1109e58386170e6a1db421386e4858b26441d182c49197196446542138c16084a706cc5f183e1a52705c6990d2e19f462f4e0983e634e2703c43f01cd2c2e05d8b0a9c0b0a6c3278d3903f2307a701c1910289380635688fe945716cc5154167819a0ac409d829505fa08c41178def02ce05a402584ef001d37fe35688209a8b13bc61cc2b10276331c0074bfd873a30e2590c25304ae2ff415f471380fa0164590871304f5343618a8dfd0d32105c6a2468d8cf61a346864d45862a1a5c4ed86990c8a19ec33e82bf1b9a097426885290a56116c1f78d450e790b1606e82c495ff097415f42c58cda0b1416081f30c8e276c34a85070c062bfa556caad132225ce4f0865b12e5337e32a8cde9beb03346fa4d4189d635026a2c1a51a8937f60118025058937ee09b8168963b14f429d8b1c9b63261c6d84df5856203bc0804def83160d1a6f3ccd711361b743658ccb0dd2000407343fb87f61572257c13f095d1bde03d86f69bcb003c3af4ddf80f2377a6f1c423076536c61bd855d1572156c1fd84d30c8614ec29e8d230e6e1a5412e8da18e0a07f2665cbd10d820a9421f82c1012a11725a2c81d06f62042522c5770d31284e18a830f104d06561bd8986820311346d0408d811a21e418388050202065447842138af6190c5a0408d820202341098665148a25f46f34213820202344be82131996239a109c101011a284c01f83a71bca343c3328775055e0b541098678942704045a28a131a1e36c26f0c307100136c60918d9d819e1dd25a2c08d0cca040462a8ccb07522d142e1839a968b0234332810118aa2d146658d6f91d21fe446c8a251155332e3328d6e968b332c01d8101032a023433283451b3a03c40368ce312521ab45a288ea9b3b19946d7812112f20abc3ba4ccb820206546654261855e1f32046c08d04c21fec183886e942737840678d9c84c304040ca808d11cd06563388dee811b04040468877032a37d4436419590da21cc08086711bc2284c6f783a70ce203d4080803f024a09840f98a13073a06546f18870811b36c4131808c9bf3080c337863a9b630404046866f068a37d46d84df7855e21226d8cd9b1b6220626fac2030cde284c518836e9bdf37840668dee92bb00fc1c885bf079902364ae808d0ce21c826f8c0290245298e0698a6292bb257404649ab89a237324aec67112ba366c01d80290ce219544d8806d1356343e076877492bb19c40808cca811b37c43908df101ea04044ae803f024a09840f9808d14260e746f08df5100600fc07a83d111c6136c05889410a0e343c2424df58b3a378e29c85970af909861ec8261059d332e6f6877492bb04041d38a1319961c82046c345020237c46fa895d0752158c01f85bf079e0f344c18bfb01da0494046897892bb04046f081950ac70c1c3fe43d181ea25746ce4195807e03d40928345032a09841e8895d1bc5065607a819505a50f462df803f01ea049415682b512f2022c046822507a203642b180a30cb937d608083a714261c826f9c307100537c60808ccb007e37b43ba8def86de284a1a2c02b005a018c0328c1107b20d126f6c0ed019a048a665c101074e284c6658d9a9bd716ec35d4ccb855a338c66589b100da00ec0e4812501da2e3a6f4c44717fd379e1d38de510d937462a48dd09bcb1994509c0f514252e8e2758ba29b83370449d497392e60be26f0c67101ea284c65b8de09bc70ab43388ccb171d16e61c885b9078d378633880f50246048404289789bbf01f42974dd78832)))) (q (q (q (ReplayFast.packedGroup 6 0x171c6a78dc2811b014400587e1011a238a2b1c7130d29023606282e51491014602888db1036376c0464281821e30dc1ac427b8ff60c0442a80c50f561ea444688c1149a0ae441c86470c9a247c5c18a1700de0e14543874f1662138425c8696811b002c3ec82e70602215406287a9111a344c55f8bf308c6191421e801d011a20e469c8c0701c6322c0ef8b68811b079c40d83070ff61eac3d4888d1182002c3ec82ad1362247c0378047050223cc0f486c50eb22cc434b8b630a19014600582e71a9a30bc183808d0f821fdc3f987e5036a295c45f80c5173609ec26884d916d6158c0288315053634e44c4835913c61ccc0ef8253149d09ee17387f7117e037406281b514ae1fcc4f38abf17e614c42958463002a10ec32280770762141c39087f11266272430a859c811b002c6a68c2f011a134413d8dc3102d09ee173868d062a34e4603872f04f606d452b80c506b2278c4c48253002a077c527468d89a2373426984d904f601446e1881c80a30b9c0da8b89018a22fc52b80510e660ae40f4899306322d6c50b868d0aa231ec347864e93270b9c06282b903d21ccc0da8b89117e295c4f1868d0c8a32945ad468d99ee285c01c85510da6193c33d874880a3193414f82a119ee285c1c286c10da61b9c01c805101d109ee268800b1b861f0a046c30100160b9c6a68c2f13ce02346d483151a72301c1a4868d036a1f54585827b13261f1a346c9e717a61a3213dc29b17a61f6c399827a9b53002c17389e7060236a43e38851036a295c45f80c51a26373a6d4c00b05ce279c6d487c5106a06d452b88bf157e2fcc4c9801516b607a441d4da9855a26c46d488171386254c14480471b8636ee28184ef1102220c2f8824a9b530b9c4f3800b1616264c6d48dbb036a295c45f80c51b9f2afc5f98531002a118c5ad8b9301d20ec40f486e70e4e0e226ddc00b1b62370a6dccaa90ef536c628184ef18721dea6d4c2e70f8620740da8a57117e2afc5f980151b3707a45ad49939b9a140c27789930bfa30e435d877b0b7607bc0628a1f0ae1264e17387c316022afc35d854703ce264a6b5c67d0a121a5a6a6c36906ca221450b87ca87f70fdc1fd475d860221743ae850309de30ce61c87a2985f008c3d088bf0ef1023633e85091b9e1a5a005c00b10f20234183880510f20c04412885f02ce1da24dcc60b185d002e046800b10de0c1c18087fb103621540b387cc8953151c6a6400b8952002c43647ef888e30ca2e4c5a50b91002e0058493181e12a40058e11011a12a400584931372111423984eb09fa1fba686c5f104620934123828900991fbe4168d551016218c2f886bb0516092c0268d6b0eed1cd617388408953002c04687ef0952303c39a4c558be231aa39ac4a90602206449487350e41303e23d866318da303c4a18c55032e146c1ee84eb072e310a3f7cd0d001602341838d9b13721fba6cdc7e51aaa370c27584fd118610642f886bb0516092c53987711ad7017c02e834713ed343600584930fdd25ce6e188228fdf1c846e0881888f735b43f7411790da31b4432400b88f6045c436811700163854356897d10e621d44b98caf108911ee08b800b093e21b208bc3070016023423d800b1a1a1fe46b5808d022d34360058d6b0016385433186791ada0b6c18a8639164b037444949738cc619e46b6863901e600ac70b837107ca2c9231cc48712e6120a23dc47b1ad50e662de85fd03de0e642b8447b893e1fe408bc6391031002e005886b11b20c0442883070fee37d43bf400b822e3854005847b063a2114191830b10ee0b7c14d878d10c2219c081880b15ae136c0648b0b1312256c59d845d03ce00743228649199621c40f483810aaa343436686c50d820b0c39e870d0e0608a40fe8b1d8c22174a56bc7eb155b0a543bb45698a8e17bc2b44a3f8b2e28fa23dc87705be224c06e888f0f1a2184433810310da202c23d8aad09b60324585898912b600746864aad901621dc16f829b0f1a218443387eb0b1621c43998d0d017610fc5858bed13121544327867f0cf60c2438f8b1a88f707cc43b82df0536077c0fb8b1d10e611ec432468d86b21a3429847018c161a6208bc117060e200c04687011045279e2858dba8e270d6429882570e251a36129871288f716dc4f2427b9a1a039c0fa8ad6822f023408b8d9b103218e439041179c2a0b6c046810304f611ec08b8ddb062a1cbc69c8c071bfa2f44585889b01ce343437581f50dc20d260db835900fa14c208bc0cb022e262213dce1505b6301c06e83150e5e34e46fe83070536002c081827b07560d2440e880d06022024556881f0b2e14e40fb87331a1a02ec21f80e51706381432781b70d1a36a2399c0cb18110d2669c81f3062a1cbc16d8c071bfa281440687e5103e07dc6e6868709a213bc2818b0b1602343439980cb143d09ee18a82db0e5e34e460389e7103a2d1440688110b4a2fb46d881eb04f5002e0468349001621ac1808851060e1fdc0b3877e80170d2470a800b10da21dc16f878d10c2219c14d808d020612744328b1d03ce332c438837b144a07a40f587eb17da34344ea884502ce1dda5f6c0bb17d9343636686c70d821bac073805700a2226c653867b1635332e2fe858b0fd603244ad83751bd615c258ec8770f1a218443382b90192032c05d87eb0b1621c42d2837b1572) (ReplayFast.packedGroup 6 0x11fe14e878d10c2202c1848b6b0e3221c41c28a8687331a5458a886d0c0611fc439428f88ba10ec322886d0d2e2c5424d8507154a21ca0eec0c50f1a218443b8abf05722934326829f0542276c50b850b0a46295c084801713d9021648f828f126101ae018821e80a301440458cbb0116377404580510ac601ac1858315061e20d41aa892880d7022c6ac808b11b2002c028808b0ac6021467887d51952198c2b2827300d622a424d83990c721a242f88881027e112c267851503ba313c1ce83a318ae237a0eec13f095e05b402381dc8c7313bc61c877e8733237420e85fd03de13bc441824680d70144045800b0faa32a42b18085106a236c2b2827704ea22e444287a107560e6446e806b19b229340f481eb149d01ae13b8275056e030405985a300d61a5c34a8ca70a12181c31586c10e9214f41bc855680d7168c214864300d618ac2ac406b8cf61a6403586308acb236c0da8358810b01442b18cf1011619941568355138626c44a98047051236ec34485f1110204fc0b882fd010a08f4112821b1ada19dc165863911b1158e0458816811b10f421f812e81170234028808b06160c54187883912520c1c3fd8355103509ee3d58c6118720f9a080c5f10462091a045c051011a206c18383011252002c3ec808b10720b9466c80c5149a1fec67887a9111a037407088e7020213443448b6b0be223cc63081e9096e04fc6418b8309c207ac36687528203117432286970f9a141c1588c39020213bc639408b80a20234005808b0fb105c62778d068117206c18387fb0f560c04494891f008e0d5467880c505ca05c4268868916d617c44798c6104f604fc0f38c8302d6300c0458085167e22b20b8ca4908ba079c21d8645049a1a5c63085071a5902a65b48736811b023418a830b00a20c044948307015215940b886ad107d05c61aa8dfe815302341838315061601440b883011252031417280a90fce0ab43328a1d144d02a6046831506160144180892901521e141aa8780815301440b883011252023418582950016353418a80a9085e158c3464b698c0e174a346c8070cca0ab417b868d09a21a242ec88c798160b42346c1b50a6102a6180892906160a5418b8319062a02a42b1c79106ab33c433282ad158a0be409f88c681530c044948295018a204c40386e50cca0ab417b89b119c60b4c11a80ff0b8e31b458d89d7102102360288171060e02340da86ad10021fb43be82e501521f9c61e8562815320040da82e5187a031459d88010fda1fcc3be81b505ca02a43ff860b162a1a64322867b0a162e0c6108948811b01440b8868d011a031417281b513c6043a14bc253124502361808929052e301c70086ad119a22643da80c505ca2da459d81e703d207ac1aa883f19b2038452786c50d9a023439b8b1b102b0e042314355980e38043568665068a247c0238289049e0d542f08baf102a13bc09f859902d622cc0428b3e980f33c46b48d4516d52da652482b909a2276c3448507175e1e6c476468d82e206d45b482e5187a301c389868c980f008c66c87848e2703145ba456399b2038c0628b3b0e5e06d41728c250e26158a346c0c516761cbc0da82e5184a158c26c8e0d0a161a322b1c72f0ac52da60288171060224a414b800b185e2da4156866500de36d25b4c0c516ea2da25cdc4d9084a14c25b4c0c50e5e06d41808929055a199414b82e516d2079c1a2891f008e0a24498824d0bfa0d542a5865d0876285c5c18c0711fa0dec4588c6d11d50d562da820304390a5e6ff8297100e206433180c5036a336406e82e51032038c4098781101a2cec1aa84d9187a3084706435590261e0422e864517662c5434a881f0c1e181c1d18811188a275a14bc6270f0220341808929018a0b9433282ad13620d14671806d00de2e6c0f38297103e204c3c0880d036a0d5426c8c06852f16d41018296980f3084620435588ba191440c8b150d2a0d5440f4b9b818a0b945b4cb3b0572292432389db09b21a542858c5e93272cec492488b8a0613bc6bf43558c0611fa0b8c05100160c1c18087c1125205c41858239852a1dea0b8c05100160c1c3e087c3060224a467883550d5a1f7c11c82b71b621a240c5875d0be2056c6bf84b703ce222c26c817113252cfe2e182249663307c4a48c5f0a76174a0b8c27504ee09cc3bc87cb0fa231043ee85b51c1a05c40ee80850449264e0cd83589117320c22e4355860e1f043e183011252186c3ed86ad0fbe326c1aa8db10f9e1a2421485a30bc218da3aec6890bfe17c46bf813f02d608fc445877a847308e4028461b9b622daa11cc00b060224a411c87c50c362932389c4d91c19186e3e183070f8202c46d8818b8d1217fc2f88d7f027e12bc0b68047047e07740c582fa8473002c3e1830112520c1c3e082ad0cca26c430d84d10d1217fc2f88d7f027e0be417e823d047208fc0b581dd010a086c11282cb1ada19dc31c87d68c37292418387c10f8602c46d889c3055a26c43448db90bfe17c40ee8d7f008e186a347c66f040624fa2b1c0c5167606d41728bf313ce19142b1408d8cf60c54309405180a2023426889728d1b06d41728b3f06b1037e01c80df1a3d1856326829f054233dc36086d30071023602888e3060e200c411875d120202340f581e900161f8447c80c50f7222744688b3b1a26118c36283810e6e)) (q (ReplayFast.packedGroup 6 0x2ab460387c313862dac3ed8ca90fba080c65986430cf619f414780b1056e289c2ad88d706f6274c3cc428f8f961f441474cb38f821a54301862b196602c415b8a271452235c4e987ce996734243e7858f0fad32a63058539162a26e434c867b0cfa0a3c15b8559032a17946684ca781963482652c66f1b19327e2d28d3c993b19bc6c84abf85d22afa1a0c66b0681294e2db8a52993719c46c24c6d8e5e383262cc6071a2118560108614884f105c21346f788221bda626c3df1a19303e2488c0e97c70dac5f14c458cde363a620c6551a91294e24e8a5281ef0abc07b4c3d8caa34ba61bc66b189530be2778b6a957b074c55e4c2989e63502102c2ad040930863358d32935b19ac4d647f5855a1fd2609c407072d301e3e081c70f860ed43aec4fb06b2066c3ae4c03980613ec5b58c07123e2a0c066876e980f00343b74c0393860ab45a587fd09ee139c2fe8afb0462151c17e8e030bbe02b4312866f0cb92ff63dd891f1aee2a0a5e4c545132d2ab6185830f062a0c1c5568827173f1f9c14a8790955b2ab418787c71bee0c2c6a18852955b0c1c5564b698ffe0a543b9468f855a1f0434784fb135e1a22556c30b076a2d8c11c82b518222e7c5b4830b15592e7e15a87f8847308e43e04b69923e36bc5414b6389f613dc27387e5158a2bea5b0cc6f011a20725a5c7fd16d61f9207dc02b01f601b250eca210d2e2d8c50e4b3f818a2b5e1a8810895a70a94160450d8d3219f42864abb8b5e2b4a347c7dd0d1e1f6a556c7c3056a2062552cb6316c22f2251bc1b11879289e6fd8db8944319ec33e828e943b1a5434b860f16fd0a3e322828e940f033400849d78ce2281a4d8c5d70a9526ae1bd85a31846155c05a80c317c526364dc8bfd05810c7e18f81fc8bf717ec58049478bfe2ca2230c55108c1249e0b487ab827600423a9c1e103f91cd609d8169026b13a427c8c3881ef03dc09a80ae8d8719c44a341c785ca071a31ccc1308c1071e0e3874d05b61cd20e3c2e7038d0d3601d8126838f1d4c0e383b518b219bc1018cf301ea18e20e3c753069a0ed449386af0f76241c45a81c70ce20ea43d5867f10ba208c4e186c28f5712ac01f87ab162a242a0e3c03f076a12ac48387bb038e03d41d487ab12162c5433f885d19c61b0a0e3c7bb19e604940ff81c6924f1d4c1d583a70e9a26344938638931b1d4c1da84990c71255e359890a924f1eec516844d06e1233e5418db6919719442ef47ab8b82255a3cdc36706d615e23a9c74d05ce1f823a6c6af07691b0e0e384ab007e049c092809d0d851d1604f82f885ff027c17f46d785ce2172361c2e70f4518e617388ee8b17302c2b1c3e91575113e3378a368807346c5a58694810304ec0408cd5015e012c2278c38876b1a2c1a5845100a10e6611f82fa86430074231431f8e9a1c1a046c50301190a3e5cf8a5083bb0ed41dd859f074103a6277879a815319c44674085827e2b9417c405180a202a4659828f010a002c028886f093621ac3e480c50f1a218443381dd108a355433f831d063e0c84405858b10e207a40f589d70d821b9c36e81b301d204220eec05110de21ac005849b01520a3c042830b0f92077426d8ad683bb21bc0628b3b08c6344c00e863908660e646a3411784b615ea054c28f010a002c028886f1176100c6aa88450f9221ac3c6886110ce0774438811709a2136426986890bc20bbc0f581e90cfe275c3628be30151045e0628116880721bc24d87c910d61e34430886705da158c3f584db080621c40f481eb0566031459d845d08c6344c3c586450c920e04362870d0e6e181c2e982590451100e0f3830b189a1eac2de880b136217f44cb8403131a232a2b1c30b155911fe2ff882c87330bb43c688610292158c3a9428f80a221ac005886f09361f240628abf09a2136c15c864d08fe285a08bca21022d077640581ef16d61eac2b1408d8bf61a22042c051051e32cc028886f10d6002c24d81dd051e023426d87c9018a2cec43a81e70f1a21841598085108a19fc5a986971016258c29185f71996091c0878871044e00540f489d70d860bd2042c86f09b61fac0f3878f0f1a218400587c905da26ac43881e903d6202c18485f7010a1c6441486c501c2224a046c00b0f9221bc062849b167621d40f3878d10c211742318d130566191400e86970a1610cc0d587eb0732211440589630bee332c1238871044e07a417a86c50de20232219c4630a62043c03b8b93076210cc01c86d70e890e66176801d0f1a21840a483990ea737343a943998c72158a147c8bb00a221bc005849b03ba21ac3e4828f09a2249c422867f10162dac43881e903d60e624ebc2ab0aa22fb21ccc78d10c2219c34a83990c0e20a458d8cd901c21b32493c86f051e136c26984d909a20acc3c6886110ce0bb4344892710e207a40f583090e321c6c36286c9087e19ec4c049b18b7a327a493c5ef16d617ec41681430eed1eae2de8568851f002c3e4886f018a0a3a3a9c87103d230a2346c719061118e600e837503ce1e3443088670b8e12a4438856583d2249a2b1c50309de20b224dc7c905d207c464e86ad10ed0776028800b0f9221bc43581dd093632ca147cb3b0f1a2184433845d0c8a21b434b86950cc6142c3078607051e2c1c43285310366275a24dc00b0f9221bc0ee80c50572293432383991051) (ReplayFast.packedGroup 6 0x309a136c18b04da1a2c1da830f081e0d56183841a861f0d2c45d426d90d2062c13688e309e61a2441184ad0be217fc2998af714be04fc6f9426d8116062e345875d0ece1d740c588690d5a0e94187868b06aa16d43308837060e1fe428086890f2a17544d7865904d91e567048c5a86ab1984156820312fa113c2328c5b0f2a1a22187c8ed11d6182c18388190ff233c428086890be21a6463585071b55062e0c5830f10ba1a2c1aa875d0ecf1abc6074355862a0c2c081875d060e1fe41aa88368ebb1a2c1a586af00a10d563328355055a140417c868905ee1d9c2ec8c0b05b11d1e245893d099d13fe39a87a284cf1d1c27f804b04cd1d1e1568ac519ce2bda133c7a301a2335209ac13504cd14fe29f85788df3142409746f783e62b72315c62b08e51b5e013802107711b3e06887cc8c7319fc60a89d48c5711c4068836c8493304c1cb84050491186e06787a2895b17fc2f88de915ed062e0c587e1095a1a2c1a5800b09e6128c49b87a2895b062c471805312161a2c1a587e10d66002a255c03703d2347a0c5c18b06961a2c357800a863312b4005418b86961d343ea86af06020c1c3e387c30f8236c40c54317860e1f020c5c18b051f03443bd4081810213fc2768c3882cf009c012857c8117255c029c05301160314147830702cd0a3e147886881170a3c029868b08a20d2c1858319062e0c3c50986d710ba211c3c4884d018a022c1838b3f0a3e269c1a783510606037452b8a210956216446785f510ae0a64399862a851f014c183828f0c3603140b3461b851e014c17583b5060e040c228830b062a0c6418b80c51a9a2ccc1a783510212295c06e861b173d18ae3c586371a1232fa30dc51f0c4e0ab45b185f50c362dac48a8b95144212ac5b4461b9026207c510859b095517d6337820305b112ae3058b410c6a01dc5bf428f860e014c081868b08a20d2c1da874d1006208c27d828f04ce1e8a1a2c13702d5099e3dd82b102760a5417e82670462235c1a3816b0e6a06640258c7315ed0a3e27d87bb123e0744023816b02de04ec06b41bb86ca0dac44885a10ab5059e02982eb16662dd402982eb146e1cbc1da851f1439015e2ee854a80a7059c029830109562022029c1c7155a0ed428f830702ce357c27d872f134e2dac147805300ae09d45a88c250c1e06ec42388570d2a18cc37c8b39144d0a3e0e383b5155a059c30d828f0a3e0a6c44986391abe269c27d8b6b1a7207cc3978dfd0602216442b85f504ee0d140c086970d32214c32186030c56163c63285568beb071c1da8aad02ce0a3c28f83071bfa357c27d85f48c73182c58f86990a0e214c24c898c851f0a3c0b38301104d186e3a687e10f86186c2cd85a10fba233c3ed461b82ce1f1c14787c5038e2ab41da851f060e357c3bc84fb1a3627545a88b37179209dc2fac6f706b1059e30d868b076a1d3414783070bea0d2c36784fb02ce168431c86fd96c21a3e0a1876282cf1b3c1da84fb0c361a3c34581c7155a0a3c28f834b1bfa1cbc37e827704ea224c69c81f30e8e059c5b5876f068a060434b86990eea190c301860b0c56155c3b9837b0b1e1d7a3a3c1f311261d1c0c086970d32206432186030c1618ac40f866d0b1e24fc5a2855710391d1e449872f1bfa0d1237ec1c7155a0ed428f83070d1e1b3c397835902ea1d74029860f03761a5431986350df21bf433d867d07e61d1c39e84e117a11d7655683b50a3e0c1c0e3868f1bfa13ec37bca6d13a51b3e345874d051e0c1c2fa87e50d9e166c2d087ff119e1ff2367c68f038e0ed455683071a72224c3f2851f0d9e09cc13b82750dee2d2c3fe84f709ce07bc0808afa8def07cc3be87f3068a060434b86990ff2190c301860b0c561ffc2ab858f06f61fc2367c68f038e0ed455683070fca1fb43f9851f06b205d436787ff119e1ff459c8bb90a3e1b3c3ff81750efa274c37b85e10c6a180c34484f709ce374457d461b860e1f04347868b038e0ed43a68aad051e17d428f87c30c361f6c2d088931a7207cc3ae827704ea2f240c086970d321f5c32186030c1618ac3ee85570b1e0dec3e74bc98fa21de41a2c0590dca1b8438387610dd60d140fe800701cd1d760e383b5155a0c1c3e0875d0f852ee6029860f03761a5431986f9144f19f45dc49d382ea1bdc31b468f8d160a3c183834b0fce1f1470988068beb0d2c3f088030bea208a31cc16716d61dba0bac17516b2191c16043838706118a0bec17d02f6276c160450d8702179431c43458c16143458a428f851e0c1c1da851f155a0d2c6aa89a7060213ec255868f0689233e2d78bc88d1f211c42e884d1952374a255c85d0b26166c2d088591792215a1a2c85910a6080c5188d5a851f0ed43a68627155a0a3c183868f0d160d2c2558bfd13a6270c13184fb1366289c3378203119e0d14066837306de0f9c68a42638696098c3ff4bfd8e5e147c313868b0c162c543cd86990c8a19ec6548c03103a1f9404681cd09f631bc5d080b1095d12ae313859b0b42169c601881d10221f9440f84ab007e37b46fc4a278f6601b46b88a8293a70ab440f866f04060b5407a88188d9f1cbc3058b150c6a18cc3cd86990cf619f41f9807b02f21b3a347c80309f62ff4411428f9b2e1d343f08627076a1a2c183828f0b361684347428f860e1f041da84fb0e9a1f843e587d10a3e))) (q (q (ReplayFast.packedGroup 6 0xd5e1008d748637062407f42ff86a22aca175c31b058b060444941d583aa361c00542a5888a123c16240818562020214bc2b105fd0a0615786fe835307bc25441a18bfe35820a6c48f074d037e1a582eb0352290417581a90602217c4128307100a1efc0d0891f050206d417581a9060e2094180885f100a1efc0d0891f05020a5c48788bf051201bc06288a111aa1ef40a6835914ae0a9449885e10bfa17dc481890d0b42308c685827515a218b41c280de854b031445081e703de0ae4481864d0c2a005c50b4281900a011c47d8bc103a206c667e816a834306a41758297121e0c1c06288a111aa1ef40a6884305360a040d081b1036a0d5c47d8bc10d662db4152890c85030bac0d48843018a053414042e583d6266214bc2eb03520c1c40288250602217c172884311e20a5c07c8768852f197c1ec820319e20a5c493876885cb06a417586af11f606d40a6835903520bac1838805104a0c0442f8cf1052e240c356890d114223543de827712990a5e61781af98721da20d4c2e50352357c0d48297035225f43a086a5060206ba09cc517027106be4d38855029a0c0c1ac82751736031459d8a57146e042442688470f120bac0d78a0b0d122dac2f0885713562b44316801501bf07a406f4741860206a4351885a852f06d43528b46835f2e242e385f1154a06ba0d4c74103521d040da8297055a0bac19d8ac919ce1a9440d8ac5131a31823a0c297135a17e606e80c502110a5e14b85f903531a940d445f9852e25f435285f9060e05341ac8275146e1e543f345f9852e1a8c6f0429792fa053414b81a1036206d41ab86a51072223446087a9018a0a6c526881b11ce079c3f9827b011a17e447988f7054b1e2c2d082a4852f05341758359052e28dc13a8741125603144dd49d3802a00e24ddc10905da1a9467888391376226c41b84d10fe61a242f88b28937720c4316cb990c5924ae4be86a50f2b2e640a6845102061e540628cd914ae223c5268d4d01c603840ef801512551d060a68807018a0a0214bc97d173205341ac86a50e821e5466c8a57111e038c4f182968e831a8c41f45b589b2134c22c85b489f3078c0ef8558854b18dc6858c2317260a92140c88f149a07cc0f3828089d313e427483ea854b28f41c28431057e0a943a045eb975e2c3c2f5882092fb1a844be498d852a0f6a4bec30110ba208c183880319e230cc3f988ee92f703143c58c22929b03140a68cd901c2038c14d82750d9629343998998924f0ac409d844d198e249a40ac4d1143d1eae26c88148e8f112c28987468e432e5c58685eb11fd05360a682eb06160c1c180880510be0a543b4414d8d420532134c59b0af505361a8814d06021c84429830b052a1dd20a6c0c505ca0c2c33483070602053408480dd04d2209c6d982d284d3042406e8269135a1f9a134c30b0212037414a89ad0f2105364be82e517320c04183834f06160bac3528669018a1144081831106261e544c6897b01ba262452b8b3b002a1a8c3d589bb0fe609a432d89d3129a24cc2178c7b029a14c428385a109a212142458b6116d612d41d1891493a720842198baf19c126ee181885b12ae2534217893284d30c4c188830b04d226ea3d5c801129a24cc217853112ae13442d08b4a84d30bdc67381370f562534499806f085e31ec29889570a0e13442d0869f16c209a45b587af00d92636180885d060e200c1858d5292fb0c2c352830706021fec42a82950f9925366248035129925ee06282e515ad25ce217853092af18d4297860312f50536217814d13d52536579850e924f152c32e491999e221a22edc5db04d21882434c3eb10d1244e21e845c91af2464467891290d3003c5c747f38a2603a2316c0590e1e1b843ad86cb0daa043c59d862d0a1e08a46248003007118b6370875b1676043c5ba850f0a5e3124499801708be1914324862c8f2b23043b3c1b517111d760bb8ba48e9f132c4a643838c062b82061c0c3070508b61168d4a8e6b01d452b45b597c6156a29dc72f16ea28845bf869689c305b40b4804712fd0bae18383b500a60bac1808c8485d71cd404582eb076a147c0298451020603146a68b330d6623fc46688011042288427d853b175e04fc270830b062a0be4156883e8a7716d440044e1896e040c2288d4d018a1a5c6418a1717e62e0c5d0838509c214ec631874e8e9b1a5434b825d16fd1cd62a683b500a61acc1838801175616d627d8688881f101c1ca4135826a0d2c20787d5060e1fdc0e68d59102e36fc39a877e89ff001c0fe440f826a1acc20744ad86f6169464f841b856e308a207c13500a60d541838801039a13ec180885b140e249a1aac13500a61acc3ef4267801a1dea09ac68b0696002c1da87d48117103c045845106aa04d20c5c2bf058207e40fb8a4e826b103c345834b12e6103c133808b03161a2c1a583071006208c09a886884cf022c228840f0d160d2c183841b12e6022c20783071006208c13388688117103c04541358f76358c52e813506d9099e3dd8267066e358c46b84fe881f103c3318a470315103e0c5840f094a1c842808819095a14042238cf118aa1a22256cdd90c55103e3a688d8861f207c61c877284db201c61c879081171a2c1a588e30116014204cc0b3013204220c5c26d03161a2c1a5830f076a0d546e6430f831609b4359890b00a6) (ReplayFast.packedGroup 6 0x147c345805103ce257447e881f050e28e43098915011e241446488950f661ec41bd85550aa222c434485f118a2266442c87350fba2a8447547358cfe2d445a982ab109e2c640d987349543072c01f849d024d2a5e30989051676114428f868b00a225941c08a9711d525be309895d11fa24543a887ff08a2021428f868b00a2023c46487b1018a02ec06587dd039605a40948b5f056e115c2da845b07022f8c13fca6d0ab1021648486a712121d443ff808f04fe021466a87728ea3184c4ae891511fa25bc46f830710e61d443538908909f1b2c58789488ea3032426d8613120a117421d895b070a289445888eb0a1a2cec5288b0b119222543d88aa50fba1274550819f035a1d4462f85250c6a1a543188255109d2a863098905119222543d885310a5610bc283850b18be1a54584883d0ce22a82552c0c909b611743268a51161606ac55f899305ca2ce43038beb0d2925be047895d11fa184c48a890511921ec455287dd05d202f40d58109060a137442c830710e629b4568868903d61a9c40f89090be217fc4b786df18a22f8c62989f8954b023c39d88ea94eb07bc6b9495d96d6207a08acd87022a25da4a5c4a712b90fc633880f5157a25dc5388772811f023c483861307e2207c5b5891487e3252c48483f10ffe0c1c53a43f1929624241f888df15ae037c53ac6a710e5252e1f888df011e241c0588613120a2cec40f851f119222543d8868b00a22a944758af31736252c29884db0ffe2dac47e8b3f14ea20f414d8ad716d3043c3c586370c622d8e03a8c5e94eb147c1da80b11676184c48288c9112a1ec43388a7510b20a745a88d710fba043c3c58b1900ea248259fc2e915af35c43ee4a97919222543d88989167a259441e873706f60e144588a8705720ba43ee81cb152d252e1f8851f0d16014440f808f120e184c48288df154a2bcc5cd8ad711d60ed40588b3b119222543d8842f0a42317c528846316161a544a5885916a22c1c3658b0f16d623f2587c2e51679252e46f80b1119222543d882ed16d623f41c28b09107a326c4a54b099312368c5d4494b91be22543d887dd01b62afc0a4894a95e70fc446f808f120e2b5c2918af3157e06ac585851f076a207c44a87b116120bb45b5830911fa2c36172871896132bcc0d983f111be184c48280b115ae148c2318525154a147c1da8b3b119222543d8885916a2248458c863507f23162579c7dd1b4e0fc446f80b115ae148c2318a5103362a9428f868b00a22cec40f81ad0a3e0ed43098905119222543d88aed06161a543078c5f12420fe458c4ad7954a0fc446f80b10c26241459d88c9112a1ec45c28ad70ea206cc3ee8d71035a1ffa3a8cc5f0d261d4452885270c692b5e309890507e2237c55280b11676232444a87b10a5e10bc5368ad6954b0fc446f808f120e02c430989051676207c46488950f62142c5c28aa50ffe35c43ee82e903462e9c5db869713b62dac33d82b911fa0b9439b4aa589b62a92570c1fd111d2b5e5c28ac998be1d443194a93893a2a4a563c15b0655023e28f8a4107e2237c3ee80df011d29063588a4095731f743098ac712090fc61f88859060a2ae2563c1f10d4224221f8c3f1103d2ae655987fe87e30fc43b9496f81ba0384475883d0ce2268a1f8c3f110e62acc2ce43f195661ffc06787dd0356027c15880b10c26241444a87b30f6225bc3ca890903e21a244fe82f90bfe20f4185891718a201bc0848a5f01c6141c1f88e0a956703443b94aad826e0be24a5c2e50d19184e30986b510e51cee222849308e5184e28f83070ffe207c2fb893b11be0ed43518908810b207c3d9804700960c3c4de80848b7319fc4a54435886a12842dc419d81c6067408443b18be231421c4c4db05c602fc087810912b62cec528852b14860ec403b80e3002e0fbc1c487250e761b6c35f850f0646184a552c19f0a55290e26d8a42829b0dd42ae40a9985a05340544a959212022c439427f90b20c04439423784fe01b4023823705192a4609f830e94bb0cac0b54a478d621abc520c6a1001528ae01883ba944f034c0b74a1d89ca2a52509c6671869278e01f85b70441264e2d082e9018a2afc0f581e912f60e04585899287a300fc1e84511889612042888513001526ee14e867f0c9d26ae2d88c41089d267622680ef090d266609f8ae509c116f623f880a8b570fac007836d06e211c224bc68b092e21b224dc49b161111e62de84790d4226742d586af133111e623c86570a8e2e8c68b4479872227344c585ef047a2e8c23c499980160e9c63a886c8c730c7431c498d8cfe2f624a6c6af0d4224c224bc491092e24c223fc5f108fd24c602888789257198451547438e521d0a493c08b0cea0d543458307124e1f021aac3550fa9249e1a58dc10f8523ee1e584210c6922fe2758d928a7f181429f432b8e7e08bc195484d8116239406f87e28fe7031405e886b0a021faa11ec23d10151d063a087ea847b1ddc04f80a101a2355417e823d0d1213ac27e88628f2b027c0508cc68f13123462147518d261a6412a8c1e8e8303443bb408181a2020237fcc49158e28ca356c8170a0205240da8813101a0c0440486890bd612dc223813f16aa141c29583f109c61d44364867b19161a5c403830b152118b604588230d62202a30ac37b0b4a259405d80cb0b6a2ae228bc02b1be1)) (q (ReplayFast.packedGroup 6 0x66c016802908fa0f741f8821f050e1e0a1f8c159111e077c3c9879d003e164c1f887af1812062c36687b30e6216c41d08a090f6d0fc62c98159005e00b43c9879d182e010c0c5801d077616ec21487b687bb02140ac8267131203843c7800d07ba0c8c1f843dd8616079c0ac806500c6016c3c9879d003e1b2c2ce82e50f7e1db44f0851b0f5e0c74235846d07ba2a2c0b582f905f6013c32c823f0add1dce00687cd04ce06ac0da81a303660564171879d003e0b04161825b0dc21c6c2ce87bf13aa0c223a8c65505b5056e2d0863481af27bc00e8556810b1e1c042815b04ce003406b87510f4e19a43b9475182b2056c13382e300c600bc01587a70906146c26187508f0f02140ad8267001a1f34031802f00561e9c24185070a56066c0d587710ee619a43b64773805e00ac0068943090e1dfc21d8bf28edb278428d84c302d11d3e0608c08810b056c133815905c61e9c017802b0906141c268800d02b20194031805b0ea21dfc06f878f0e9e307433487bf13c21ad42dc87b715162fdc0424751805e00ac241850702b20194031805b1286310c336866906ea010c3df89e10b722a2c5fb808513b61a5c34c87b7057e190c34485750bc217cc2ab87ae8e9f018c017802b0ca61a9c4cd470185c6038c0d181088a2f164c1ba83970aae16dc29c804282b700a4015812502b6145a309c7930f3a007c1bd8d0b17da0b944ff415b83360564006861305be00b401480b101b226240b0815b0396079c3bb8d5b0ec6086c139835906163542309c61300161c0405885168e030564312c02d005200344c481e712b21d8a309c00d0c4a184c3b84625801a034c53187ef0ec6196c32987348c270c1c2cec6a70f1d1596021859b0f6d0c3e180877682b31e1c0ac86710f4d05660ac8985061d0fc6353876882b305641878787005e00b4015867f05aa0b3c32c830b0d6a1edc58a87b3153216421dac2e50f5d0c3e006877702b20bb46ad41598f0e0194031805b005a00ac54583d90f0e00ac016806300b601945458c210cde1994187830b06521efc00687770086194c1f8877102b20fb427d86b312761edc30586990a0e1d8c5aa8cf10ed905663df800d0eee0194031805b076a254c280815887e30034183877687db00341d8c77f06a7037c09a430f98221e1a16dc06512760bdc67385d91aba0faa0accdc30f050216336866900861c043df4043808623d4042815885670bdc17d82b10e9d02166d2859d103e021402188f5039a13ec6b8816f02d2012c54842279492118c4898b0b03d61592042c08510e63694113808510e6207c2ce804311ea13cc34485ff0be231443d98ab31331089e3ee804311ea237c06f81598d6e21ca042c0430d6e23d203ac55108a6193a021c04300ea1f7455c82e9120d01d60218075107a0b6c43982df0d62241a03ac085120e1ecc02182e710e601d445888eb011f00fc07a8a9312ee361a03ac043010a241c17388730c26241403a84d1075610a41d385290a0e23ac64380f507e219c46ea88de808701d4268808f0086140c27e840b08121ffc46f80c9103e29240f387388087023c02187dd00ea13443d9815902920c1440f8859044e314426384eb13fa237c0648a4903ce0a1c3438247045e081c6c3821b15da00ec48b422780ea147c66082310be20a1c1258a730ee6074c01d80cf056204740528cc682b3023c02187dd00ea1ffc2778c5102b2216414e881f0be2089c18582870ee61a9c06689090cfe1a5c68188eb0a0e2a8422680ef074e27c424542278ffe207c02187dd15b2023a0acc7ff11d6010c3ee8df50ee5023e03a8873060e0c043ff885909de140c18740858a3e2902021c07509a2184c48288c9112a1ec404780850d62241c1a988df157e118c0f382b306ea010c3ff84ef0a0631442e384a9132623f2021c07509a2023c358890706a6237c55f808503ce1a1c0d5881f044e04a40ac80430e71089e03a808f0d62241c268808506a6237c52886a712121ec43098905148610bc59d81ab09ba2254084889b18be1a54185830510b22afc15988c913fa0bec41e822707120c8c3c58b3086a701d404786a71212021434384d10c26241444a87b10a0213f427587ff18a20c140d586df0b8e207c42c8a33021214c429582311162037444d850711d62c1c222848f04a2121431288ca81fb0ca407e4085817a0314042408f90e6037c183808591be14043ff407580ea241c35886a1152901d63a887ff011e1ecc03a89090d4e21cc1808859103e26643448cf1076101d604288df07da184c4ae89150ea21ffc47e808f06a601d41ba8477088a23aa39ac91907c317c449d43538ea20f843ff40758c26241446488950f622f942ab86430e6a10a41dd86370c6201d412b8b1318921a5c5ac835312411cd64588a6511d50fb604288df0c2624144ae89150ea21ffc47e808f11921ecc3d883ed084a179431b863104ae1cd41fb881f127617c462889990fde216418088730d4e24245a9892100ea0eec458848f11d51cd64ae88fd0c2624142f28915084a18dc3188257010a237c3a887ff011e14a4298817900f223ac4978445136e11dc2478375076622c2042c613120a257448a88fd12de021426c850c810b257447e8613122a1d443ff8905010a25bc54b81e903d62cec46488950f621cd46118bed18011cd63a887ff08a2) (ReplayFast.packedGroup 6 0x2e3a3dbc00d110d1ece0068ae486db00341b64373801a0dca1f2c00d07c91ec6006898287cf00341f34371801a0dc21edc00d07b51ebe0068ae88f4f00344e8479f801a26f23cec00d133d1e66006897e8f27003448f478f801a245a036c00d00d90d0e00683428f1327a45d647878d4e21d23c1c02313d91dce2858b590a551db624784808ea302f460d45ab801a11441f38771083236fc43e43b1801a1bfc3bd834b07b60f941f3868b001616ac1d846ff801a0f6c1f283e70ea21bfc57b47518cea022c4be87688dff0d2c2ed45ab8a3e128c61485aa8bb71ddc6ad8777060e00343bb80df0efe0db41f384190bb61f343c487748bb70034174877701be1dfc3b883e708321a241b8862b0bb619d41b9872306c60f9428f81b502121d8c2f58dc316d61a2c61b876f0f22293407180e10eea0b9424787590dfe1d7a2edc00d07ce02c405e841910f915ce3388a2d01ea12646de44378b8210dc63c40a98ae602a202bc57300ad0d5e2b985da80870d5c02142a5854a010a339c92b008519be55d80428cdb284c021466793c6010a330c9ab008518ee2b98b2c8807100c02145f58bea010a312c5731361113e2278042877b0ef40214621919e010a30fc9950085119623280428c3b37e40214205840a010a309cc35008517b662280428b8b24fc02145b7987a010a2d9caf1008516c662080428b5f362402145ad94a6010a2d4cca50085167664e80428b231e7c021458f9066010a030c061008516362f680428b13272402145878b1e010a2c1c63b008515ae63880428acb16a402144c18982010a2a5cbf1008515265f780428a8b2f2c0214525962e010a274c56b008511f6501804288d7279402143f19322010a100c20100850fb62c1804287470e8c02143eb8c3e010a1f0c61d0085080e1018042876b199c02143a98cda010a1d3c66100850e662d88042861f16bc021430d8b6e010a16dc66f0085099e2d98042840f16b402141dd8ae6081a0edc5730c41057e2b98ade82bb164402141598b12010a083c58d008504162c38042810b15cc48a40778ae6152a032c5490085018e2a28042805f15cc1d4402d8ae61712015c573074d00a648e8042803f15cc339400d8052007c3dd800d0eee022c35087688053007c35887ba803f056400f82df00ee00ac042810509d200343b186b316d61ebc35287b70696056414d82bb00ca018c017802d0f261e743df83470c460c541f6802905b6099c32c86550e9e28dc2c8818b00850416042802b001a04143df83ed07c21d8a082c6a5003d0216015800d1b9100a625180d3005101de03b802b80561e3a03bc00d1ab500ae35b801e805300a401589b480b70ddc0ee401f80b60034082877f003e056406480851311016e00681050efe1f3400f84db029201dc031805b005200ac3bb800b03b6250428381071b161172083c02f005610ec1da87a6810b079c1f88762803f00343b8846b003e003403b81590f9a02c43b1898903ce04143bf8b3b010a002c35187b702be2dac3d78613061d007e235800d0ee21e0c083819b02b20aec33a8911001a1ddc016802902ba0d64139821b03ce07bc00f87ae82bb041c0ac800d0eee0194031805b06160c340ae8a8a803f0034082877f0f9a01dc042879d003e1854187c799093a1e9a0aeccf102ba0fac277813f0d120e640b6415d8be208c4344815d05f5041e083807682bf0194031805b09de140c1f585f1061e2a2c126823102be331c17d86590d3a177a187c00d061d11ae006877100ee05640e5802900560474058862487e300b40148958820f00a4015811c820b021403b84930f4d01de0ac829b0f4e056413382e3010a00343e68675020a041c3bf84b5018a295c084898901c20054235847d07e2141c0628159005e00a43c9879d005614c45f98463084201dc21d864906ea27241e580430b26062c34882bd0af50fc60ac82e3018a262408480e108fa038c59d80df0f1e00b401487930f3a007c00684d90a421d8c35a87b707e22da44b087ae88fb037c0ac852b0b72134426d87830f26007c5b58309161a1eba235c0df130a1e3a083c7a7010a123c3cc8445020a00343e6846b0bc2041c65587b688d71e9c042848f0f3211140ac800d0f9a0aec032806300b600bc01583dd0f6e1a2426884eb0a0214ac3b881450a0e0c142458a8b0cd2228c35a834687bb338451943b58cd2122a083c02f00563124283848b0cda19a40218c5d0f7d04161338773020a00343e681b50f1e068c0d9815905c6021433a802d005226240f381070efe12d41da822102b21e4c3ce85b70b7e010c3d7873303150ed60ac8267131203843d3879d003e003415e83b507ba1b2c191876907e21aac3db43f1805a16842cd87af140a1eca1eec59303ce00b40148793003e0b943d7821f140a0a4c2b243b582b226243d3802d0f261e7400f86a70f7e0f7419187b30d9628141da43dd8756079c0ac87930f3a007c3df83230dca1b2c39882e5073e1ebc2be85bf1259041e0ac826705c61dcc0828989020e00343e681ab0ee21e9c042806500c6016c017802b088a123c3cc83dd091619b433480430f7e167c1f8830b063a1d4454543f1836605643c9879d111e062c00e83bb076e149452243dd8f4e0214247879902b2099c1718773020a26240f3810701c200343e681ab0ee206d43c781a30366))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c16d821b043a1974367862b078a0e5c44b43ed9a3627540fe80e116f90f062ac83c10ab909fe46788f9014e0df41138c2910de1ad447b81e703de23cc3e685a1089209fc3fd86cf07a311dc1ba8a6d0ab909fe05e82e90572192c13f422790de0a1c47c83df0be224ec3fd82270462040407e824b03ce20e457a87cd009a0bf43ca8989014a02f455e87d8844f17c449d82270ff50f2e1e8802b190d0f061ba864b13f202c415c437d814e0c1c3fd8b4710360c7e49d850119e217c4367887318c109ee4c78057186d089e182885484331e3c17c418d8cc200ec3d3411b853a032c06480bb16062be417a40a78c8221bc5bd895111b6029c08d883910de233c47c87d905d203140c681090216066c1be807316b2086442a832913fa0ab41b08ced089e082410881f30b3609ea10cc7a911820c145a881bc831b03143d480dd12ee063442a830516a22cdc3fd881b0e7e0a1c1b0830b0f4e01bc29d418d81ba268c33888e68237233c47c80a70fb20ba446d80c50c8221bc5bd8951053626240f3818d0062042c52b80e301c20df418f831d06460af4113859b04f6086408d4227919e23e4062837d13121ea446082270d262ddc3ad86e1034e0f02113c0c5119e23e417489890f522234460860710360f043108155044e23ca1e0c7a9111a206c18486210e320b94479431f962a1a5434b82bf0c1e2ddc0ef831e86fb2234460864502a6288213dc60b15ba15ec49688f2831b233c47c80a70fb20ba414d82bb0c8221bc5bd895104f607cc15f82c31a360c2c06e885511ce06342cd860b03ba084c2bf82f70a0e0e7432a8b42831b029c3ec829b119e23e417488db03e60b0c47380e101ba0afc185864110de2dec35389510f522234460818d07820df43c588ea8783239c1d480c505d226240f3829b16f61ad435387a9111a23044568549078223cc2d0873312f62c241ba881b00de0f2c1ff843908021ce21e0c5450d0e163a1bec8cf11f212b4475418d8752084418683ed06c212d4241818d133509ee46d87d9018a23e4174898903ce0a6c4378b7b12a21ea444688c1085a087c08d830f061a23cc456878b1a15046e46d87d9018a23e4174898903ce0a6c3d4888d118232bc42a881b023617843c5824f11e616fc5b5827b005612d4268840b08ba118c28288e708760dd42618ad50901046e40d860b0b260a6c06287a9111a2304319863100fa046c47985390e66246c10bc18b064a248208dc7a9118216fc5b588ad09a22c2c4898463075a0df2053c64110de2dec353895111b6233c47c80a70c16085c41c82df131a215408d842d10de0f0401d878f15ea0d8417b883d045e206a08dc60b11f220e44c6885505360b7c0f981dd057e0c2c08d82f6885b0a1c40d43c190de086c0f38a4d016203243fd89d906c204741858b24842f233c320886f12a22dec35380a7042e239a175c35b0686098607882ce842f326c00680f510aa00ac33f8b1f16820c2c2838d43145e0b3a08dc60b05d5029e46d88f902361954130883905be029c10b85c50c060bae4c683c0842f07cc41c8d1b0781029e16f829910de029c0f98201057e20f421640a785be085c01f80a71035085e16f88f30b42195432c886f115a206c1bd80a700620edc1ce8107042e0bac1e0caf510a9029e43782870436079c52687cd0162032405387fb13b2047208dc8f902360b7c41c82db04060f0208dc86f023607cc1018201107220f4447842d86162bb440d411b91ea237c479886f11b623f441c86290cce22b41bd82eb10aa206c143821b023600ec089889482370dec10d803100760edc3c7839d06c20be408d89e10906239a175cb510b72206c1758287043600c41db83bb085a24ba314c86f03ce293405880c90ff6276448380dd023a2af4018803f042a22b41b0837b095a1e3c1dd88550c522632483c9d511262154185890586c20be409b834291fb0b6c1e0c3c105a923d62d088eb91e6237e310881a8c83236c40d8b4701be1f6418387fb19e219043e6813b056230e427784e084f733c4617827a919f19d451a808b1351232e54d82d08f132fb40658be28e4300d452d44918cc6124463b8d6d128502461488090877f0d0c1b042a590b621d446586b112160a9416f883f13fa0044056878913fa0b7c41f42a590b621d43c388cb121a233c390854d0cae14dc40786b1121622c42f0801100ee024c3c482fd13fa0be441f830b11da28ec3ef82a5111e22cc69d8557077e23343da8baf047e12dc52f887d0a0e200405e8697149a077c33d8c048f1300443db809f0f111c865c8872102860042467c85b10ea232c5d588cf0fbe22c4466889911be0c2c3c7832900de20fc14d874f11da062c46448cf901e1ac448588b10bc2233c47648df91620be43db85ea919f111432e854d09260ea453380850a72314a465c3e90bd5232622283a90cb922c61588010914f2de467648958f1e2bb2407c4fd09d62eb2047c78f00da203c1b0400d801a023a08ac00d0229221e0068ac6846f003411b487d801a29720eac00d03a921ce0068998865700341954639801a18e2270c00d09c118ae006862a8bdb00342f64859801a359a41ec00d1b0d20ce0068d7c8b5300342d4481f801a229a030c00d00c11ffe0068ab485af003416b47dd801a296239fc00d0e7d1efe0068bfa8983003426047bb801a) (ReplayFast.packedGroup 6 0x1ace0058cfa8d5f002c3c546ad80162482244c00b09111aae0058b1a8d53002c5de46a580162ed233cc00b163106f600581bc8cdb002c5d4466780162522330c00b171919060058b4c87af002c1eb463f80161afa312c00b0d91185600587488bd3002c39e45c580161b922e0c00b0dc116ee00586dc80b3002c02c45b380161b6a2c0c00b0e6d159600586ca8a6b002c5274533801624ca1decd43066615ca1d2c3bd040628c41d2451f8406171228ec6b11299146e3f380c9106914660298d9e8a0b20b400783b08993132432e44cd899a197227dc7c301be202a27bc00b0eb21d5c396874909eb0e7c29f4267874e099a200c4450cda018c20044f387461db21c4cbcd15910bfe0d5838882ef05dc17f40ad815a18520bac17702e913c60128cb484c70c1c13144ed8a022daa274c1cb144d09362e0824c878312741e0409183a60242273c4ed1b55075602f81d489cb100c5ef40518d6a0142258c51f096112d628f84b483b3147c0ec44b38a3e1412251c51f0965128628f86ba8873147c21c449b8a3e146a0e1c51f0a31029e0e180a68933139c053449789ca029a0ebc1d7014d123624680a6892b14d4053447f8932029a23cc495014d10d627b80a6839b073405341d183a2029a216c4fb014d105e29980a6882b1ae405344118946029a201c4f3014d0d1e35980a6847b1a9405340d58942029a040c4091831014635186b30101002e00580510c42204a028c31511a20354053823d00a2231420b84110d4623342d086310bc210542088346847b100c06a80a7062a23444628415082e10442d0852914de18c206ac00b015a229406a86b710ce08f441888bd092a152c3aa441387520e8c08343498d6e029a056c31511a20d242d380ad014e002c5e685e11026104c45c84f30d11107e0f7866e8827104c20883b306ea0dec27488c486932dcc056c31511a2147c056868b01020d24201c6b511990d2620a8411069217841a3cce10a5102b618a88d1082610441a38375015a359446643498b4e2f321a3c8d5069222e435388670ece1f441a388bc86930c54468841308220d2446285a506f60eca1a4c31511a2002c1878063082e10442b28567119a17842d38630868f124c62184d117a50c5635783148017002c46888cf0016234428f83158d621a8404040ad8d462352005c0ad014e002c29c88c517a613445b588128517129c21640ad815a035635288d4815b002c3218b568017002c46285970159002e00588cd0b3602b2005c5bb082e104c05685810b3e07cc452828b0d160354359824d001503563e886b510ce0354040428b91aa1aa4053828b0fa21d9c43386ab11a90a2e18a828b10250c5601f895f102509361498a78847b0c5439740d581be22e406a8391086a12842788c43005d03561c88435094217a401784450fa613d450e40ad8826105c2bc40a98be216ca041c93b19e2234a040c0510016020c426808b121e0c041838cb910ba20140408768813f0c74201408390f2014443b89310106140404f8447092e18aa04fc9310b7a24ea041c80b1262014443b88790016355404185fd0bfe11fc2758447092e1fbc23887b301aa0e5c639809f05fa0be41178199068e1474332854b0c4a1972041c93100a221dc43c868909fa13ac5d1849710c611e40418101049608f4026805f00ba02a415887768153331c17b8e03015a0d1c4d08ccc8107014443b8931014e002c34484eb09fa218c5d187c90fd602f424d80830572293414c882905ee0ce42d4408383ce0934041804c80a3002c33a862900a21f24498834909fa14042758ba30fe63554405886310da1aec2c680a9105229340f3828b02010d2602886751b86202a028c6610c7e19840538641036a002c3148b891732037c33a80511b8e0c1c6aa8dc309a213ac20c88c313ce1fe435d86270b1a02a420f8d39062a07e41ac8349124502a61568e03198e027c05446618c82037c33a866111ca14046e188248cc3014428086751b86029c32080df0cea22ec35646418016249c3f1462985d20b9c3e445a9851209f4036418d907a07fc506897680530634014458f87520e8c627458b81da26b22a4c5c1153d10c616d8cf487df0fbc1c3874308611516301815c869b074c1a6453b8b1603f2256c30d007e16a2133c2670cf110b61c8803f129600bc3d88445019e11d2200cbc707250ffe031865c878b19640ae43c1874626721bec27506220d62161c48f07e1029e053881a84ff17bc64c42278f4e1e7210bc83d0249029e1be80a7119e085c1138c290d122dac2ff8c61088e1f3449b80cf094e336a10bc0a7119e0df41138c2910de1ad447b88f90fb22dac479895104fe1fec10b8839060a2154156832913fa113c37b8cec842f1f6405e886f0d6a23dc1748c290f522234460829b0586166c305898916d61a2447985e103d60c7c319863100fa085a161c29b0fb202f41748c290f522234460862111e616844c481eb03d21a242f0831f034e067463f8a4f0d963684161431f8646183c53f888e834f043c08581a7149d09fe46788f9014e0df443786b511ee09fc113828714723184617893b11e617842d0831f0aae0dd436789f8863f233c053837d044e21bc35a828704fe28e46308c2f11e623e4174893b0bc223dc2d083c103d207ac2238c290f52223429b8539063e21545a883ed1072)) (q (ReplayFast.packedGroup 6 0x34436830110a6162c3ba40ed81da1fe4478800d10da040c09a80d306022064429850110b103b6006830710d9028e19c806c805f0abc4eb844d03fe03da014c27d037d0036017800d042a082c0898114801b00a407882610146003407a867113ae28c40158217059e196c245847f066a0f9424d40a38146343c10b40a3841203c43ba80ed059e0ca418582af137e028c014420981e20834228820f0cea0934258841481e300bc0ff8209107a03c40ff883d03e6083c10684510cea00a4149812505960c2c3d38335058e0b34066826b06da0dbc1f383e507b60dc40c683bd175a105421b84b0859b0ca418581f3041e00a4166818d0d6a0baa166c329066a285440242cb805e07fc41e8cc4841b08344ba883d05961dfc0768293019a1fdc1a082cd059d0d06194830510a10b36662802e84c30ccc13042cb859600a41e58774841b083400682cd19121dd2175c85b060a2002166c20d001a2362106c02f041a0b343bf8a3111b10b3616580290056321c3ba42cb81da033c149421792ee085a149c977107a0472107c20f01ea326c4bb820b10ba20f4092811d093e35dc67742258d6a242a107c20f01da1ac43d1420f91de083c105c02f041600ec3d382ce841f25dc41e811d0cca268c42e8daf060a1fe20c6c59b0223182c58a86430af503c61658360805f00bc0c681ff107a03c4092803b041e0442078c18d03fe20f407882cb077d0636175818d0436045601d81118f4e0d82017c02f02221e9c194835b0076217410d8225059619dc6bc8cee8223045408880f1077d04460888d43005e0b4c33288ee842300ec5a4402f805e0d22051c8ed11e22c7c429402f8cea04540888029005e028c1a1829105d603c430e820f023a084425840a38d6a00a4017802b0cea045408883610f4e0ccc19a803b0436089416582cd005a04743dd80a30cba157c34480cf096210742b942118056321c6ce402f805e0a4c2a4402f8052003401784a7007e045408884c104e60d0c14882eb01e20d04108811d016223b447888d91b5e166c30587f911f6136c50f44c1801a00fc014811506c22a7c10d83350b7e07cc256c8ed11e22b7447441d7916622bc56e88b6822304440eb821b031a0b1c1b042d78c36238a0ebc6a703ad0b5651188b2844f202418287e483af195416b821103e60a4414982af0cb200a43df8011044e15b43058c930edd044632a8111041e0b5a088c03b0f4e06341b040298406075c4eb844f066a0b6c16a80ed0222017c2f6802907ce0dcc311859083af044402e865b055e075c07a85af066a32dc1f2857283af0abc32c811100be17b4014820305b616440eb833507ce188a0ebc11103a617b41b041118bda13043d3865b055e16bc1b6836101ea167425681d70396044408a84751add1e5603285d5119216420acc65702b11e2e1cb89f887e70fe41f983b28f130cec67345eb99e230bc61c80108bb70c0442d8821060e20042ed88e101be1f7c09a890d0eda00422edc34b127614042f5887301a603442ed828e8edb033414a879f067a0cfc0e48aa88e9711241b8457583e6164c301857507521d2a042c593051602123b3ca8f0bd11d5e2088403126d1d560288800851f0a3c3e047538e5a16023a2c6750e8512fe35a84d1097e200426d88e10de30a9434440a181421d1203dc07b0a5512fe0e58361116212fa36ec6b50fbd19be01f84a7024d101e06784490a02072c53184e908ee05a42538407027a1b741cb462f80622efa2f9c5f30d1101ee03d852888630144378432b8cfe1fe434b85090d2a180c5a9877d0fda2c541018b510c0e31b449784270b0e30ec3f841a78212069c08541b1840610c2047c56f0cde19640ee807f011d06be0d883df07d206ba0d8c7490656221c0d8862f027e21f402387b3043106c602581b086571d2467f8cfd06551d2e03181588e9313bc6e5474380a2128239ecce516d51ce619488a713f91bc65b584a108050b8634483df05c1187633887a7153a1f7225fc343052204dc10c43fd952603d40ea8978803316941bd85571a1215745f286490a7a006405c845b0d9a135c26f85e881ef03b40668ca101ee01b2113cdad044d0f3e1e783fd079904be33f82a316061b145eb86f1097e0c14097459d8b3a03b430e44e183a201b2261c06f0315107633884990986112c262848b01ea12d21acc6a111c50b861f484b2833308ac38687050ea5059609f8ce702c3205c6ab87390e921d0c66382fd09c208bc0b0873d02ca011c025877f00da220c0cc8c7282c302c441a87d50e860bf4117829b05c20c2c1a5888503361e640b08def00de10743518cd911c20d644c48275181207a429a473d82e21cf40b547499b7e13843a1c2b10efd138666384e109de1cf628188808e73355c19c82ad06760cdc663806d0cea0d2c39c44e389c618fc3a54739808e239467880510a0a12840e88170843f00f410f451f85b6147a39bc499086a1412397c0f309351b96265849a8dc303244ad46dd966a0234007407f80fe086a279c3a9088a13ca36dc7290b010fd625389370f2106f65fc8038808b17c44a3401380260fd402241a780e606f2005c00b034d1b3e005878885ff002c17f46cb8016213a364c00b13fd05de00581768d7f002c5c045b5801616d235dc00b1249062e005818a8d73002c51046b780162f8a193c00b064d) (ReplayFast.packedGroup 6 0x34c40b80b1069201443538821104a224c15f8989066e07cc0f388110436169c214803100760eec3c78375168a2024657861e8673064c372433781ba072c01f8125093a206219ac63104ae1ab218dc0a50536201a13ec6b70911055e382856482ab055c0aa810884cb0c2c1df421580662074344805110421804202821502b2206210ac2a70f860294403829b041a0b8c3a785e10b4a20343c084290c6218dc12b8819088a27a405889890e0207a41028bc50d59081617181b513d614d4084412f84ba16942e4842307760ecc01a8577125d02ae1718d1b04ba275407082a30e9e2eec4c481df025e18441f64033814a201c10680330156202410288251032111423b80b1131a17cc4c4882103ce182c30f40ab81562094102c2051b8e0cda102c033103211141028476815702ac3f2854d0df902ae13e82a70f8602f40528807041a0b8c40687810be61a2441085e1042a0d242d384b7085206ac38086310c6e043c26e8b6280670e4c01980ab104a0994347880884cb0294403831d0cfe20641d48b1504c900ce0558825088e0dd415387c3006619742b0868880670a643d98809014a201c18e88190cfe0834171880d0582346c34a869701ba15d412e8507099e122c094839d17ae277c1db81e1006614d2055c447015611b418d83350cba1ecc4048301066f1a9c4054335888e029415383ab00c600ac6278818863719a440c40ab92da08f422380a5041a0a9c1d586750946144c33484cf0e8e00ac20080ab0ec50a9e153881885b31a9c41242cd8aae2f9429c8618854f124c49b876284cb17cc41042138c660b64318407580ea308a07fc2a717d103e6052880705be0832052c213014a03fc19a832910121e9c037830b0d6a209433f80f9014a0d2c406878110422c5434b869516a22d4c284860318be17045cd86fb14f61eac28f881c84270d2405240ff81fe0b34140881881ff03fc3f280a5103219c41828809055a33d4565853a841703f4156835f0e7e099439c40ff814a082c07c80ff0f86031410982cf01ba04240cd8361103e2062109c1f3041a0294353882500a220840ff82030e7e166c305821306c215fc283881906860e745178aca81ff003405240f981fe03e418d8811104a08d4052830b0652202433f8b1506920c2c0528329101219fc10686950c0e1a5c5a885a70f4e01bc1a5880d0f022d4c5898509125e16cc1f9871104f219e218dc825014a0ca4404867f061603dc58a83198d6a208207bc203061a03da07cc0f904690b6603e86ac85970b6c10185b705a103e640b80ff05960c640f380f9088e0854233868881f320941668763041a0abc32e83ff0a6e166c305857b03e60b6407c881886330b3418d87e5060a202415682f706322cd4463431b8a9a02941058501127602345b0844715c6202414e82b9016211dc2b087bf099a3472165c0ff0596209218cc2ad014a0bdc4fe84fd09d62c042ee865d0892158c0c782d285970b2c166c67110310b2e40e8227055e1d8a113c44f0dee0b4207fc6a70149035e0f989dd0405029601787c3014a2074106880b01ae20442d284fb102e089c15686751b8e24ec28085e100a2208407f8825094226bc16585390c16315c2ab83ad0c610b2e16d82030f2a180420281590b22195c4f4820581a21d8a0acc48d188503fe11e81b5189210a428383830c61035e01784fb102e089c156880b1b8e24ec4d980d7104a0cec14a8789131e17645808c0b071a03fc61040d7805e13ec40b822710161f0c052881d041a371c028882105ce24ec2d083ab0bc20b2c51b82ad0cea1a2c25089af01aa056429c860b0aae035c1f7863082b30b6c101830d02b20812165c5e113660ab4185834f19ce176414a82f70c662c04605838d01fe17d4610860b10490b1e2bc857d04ba07ea052c051005e13ec40b880b014a111c18387e5042a24ea052c80b005e13ec40b80a5060e1f9414bc5ef12750296410880b014a1a2c2a6802f09f6205c113829706160cdc311851f0c161a6428383071b8e10645aa8b60852f00bc27d8817044e0ab417c82f70a9a202c1838dc7011a230c09f8c6e814b089c412833b0cd60ab414b8ae70ec60bdc6058c21014a0be215ac35705ed0a5e01784fb102e0a4e2248762846b01444104227934e202a10bc20d1616171c4068781018a2afc59d846303ce0dd4254881d0f560b942c0420b841a0ba4105420585b6099c10287e509fa13ac5808613055a085a102c2670fca0b6c23984710f7e1d8c309809d044e081411a8297065209f6183880a84cf14043154261894a099a126c1970935085e1828808842b17bc2fd420f89d627ca106c8230d4218b4412420b801a1f0a0eacddf0d59044e0288cf901e2044c0ea42098cb6194c224844506360b4a0eac6c311dd01fe0f7807f1a0106fe2e386ba82270ca442e81131215045628081cf1991044e1858335163e243a078c0f110ed03de19987a706862a1207ac0650bbd03c6045897d121d03b60f38b48805f03b4078867101ea00340178845055a0ad44d68ce307b20ce4185887903e6080c03683cb0076075443583fd023a0494015886501620c6443b818d10ea2ecc52a845d10e213442f9402f81e200341768d55005e1dda078c30101e2357c017884881e319c407a82b50672338c036803b135a00340ea812506321d0c23f40ed81da))) (q (q (ReplayFast.packedGroup 6 0x27f4074810115560d840c3800f02890bce1b286db0715099e133853085b3142461842a799ae10ac133c4b90a5d08d62e28aea842f134c22d421588b610fc21e86ba822f097c08b420d885a2daa053c0a709c1082e63f803683ab097429a41ad801a20ba098c2a5127503e623b88970ca611243dd40e984160ca41568904814b337455387e0809f044c4204033879604c4408820d009e03e4019826710160294403878101d2205c28086a7042a20941ef83e9052631bc11a893b035a169421485e1064618c431b869103a903a6133880b06320294403829b02622044106804f01f200cc4068781042e03a45b0827d8d5e081a074c81904ce202c22582d90262083402780f9014a201c40c86750206114425a80330c7203a210bc04f01f200cc26884ef0a06085c580404f809e03e4019826710161f0c0e58a0f041a099c40587c306921a9c41288190262204435a88210852169c31a860b075209f4187852484fb099c40586a7104a1ad44108131102208342d380f900660cdc40b80a5100e0d2421486350c0e18dc14d880d0f0220745a280ad0e6617945f682b703d206fe59d86ba809f03e40198267101606fc3e1835b009d06fe0df83ca840f031468541bf82620834081830b01f2099c40580a5100e19d40d68817096a06fc40e86a70d6a0d6c41288211032100414d888f19d207cc0f3847c837f083407c80a5100e06b440b80330292099c405880d0f020fbc16c41ad81f200cc098881104ce202c10680a5100e1e0428086a7042a20941ef83e918de08d434488190b4a10a42f085d50bae0a4c18d86310c6e317415f825d075207cc0ae839d0e421ab20cfc0350d5900ce09888110066205c10687e504ce202c0528807101a1e0406483cb09b61a9c35a88251042169c2148a3312b6067c0d68b3b14a20ddc62f86950c6a0c8c35640338fca04c4408826710160834052880705360d2411a85a7085206fc64082b900661f0c15384d11466066c40c8445092611d43178126837f08343f280a5100e02c44c48033040e1f0a019c13110220294403826710160d2411a880d0f0206ac1df80330ea2137431e84d109aa2074070821503d206fa103c0cf0ec5050e3ac81ab053613741df8c4909aa09f4287403382622044133880b07961ad441083bf09a22cd401941319032050c2478817093a1f0c23c826710160294403820d101a1e0409887e505b205ce0d584db018a0a6c17182ff157e0a4c3a781e912b62cec68984330a621a943628553085e0c7c2b241318286123c40b80a5100e083424e87c305c611e4133880b101a1e040a486a70d6a20944108131103a03a418e8caf07520e8c03182070ad503a63c0880d041a02944038267029204c440e808d018a2cec40483090e3e05cc2f486ab170a085c28380e9160105ce2e3867b0c0e2c04349850701d104c60628b3b05c60a4c14d83ef0262168435787ab06460c24109871b0c0e1892098c31d07dd026635d85e916221bd4179809902e604c21f7c0c505be0a6c160874f05721eac59d80e103d20b9435d87190cf60c2434b80ab0d29093616f8a888287099c40582d904ce202c18c820d014a201c16f814310120ff40a188090cfe107405288070752027c4ea865707e5050e34583cb07de1d8c1d183a9089a050c1f8824d09010fbe0528807041a0fbc200c59b08010fbe106859b0c160f2c176841d0756099c40580a5100e20343c0830b064a0c8c20a881d086e15e4109839d073e17841f7872b0e621a2428387170b8a1344184842f035a14b221bc20d0b36182c324853704ce1e0410985e10d1213442b389cd06ea116c40b43ef99be120c17b82f9127a063c0ee83ee882b166c305841518ad10761e583ab04ce0294403880d0f02164c2df830d103a182c29c80f91236100462b8325082b0e7c109872d0bc617943648c950cfa2d02200c60b162a191c4dc82c1160a1a621fec0a5195e201a1f9c0dd07e10fbe1a18a7887b3080453c429383460c9414943cb84ce0d2440543bf835628ca1dec375025d070e265819303850ede0d6819f0d590eb622283a915110e4e2cd860c871b173c2e6438386222bfa133c81904ce0c04404834b09f60c1c3f28df50ec509de0378277036e10bc3cf895686432c2c3608ca7064226220fcc91b03f20c44691422d91360c4c160417f853629ac447817f0b76159438586c105ca08b214bc1b712e5099e13382348527038c0be850b0309099e40b8267060e1f942808297006620443e9881884cf189c40b83830d0e099c300821510220c1c3f2838d1031099e180880904ce0ac43b14267860220241c183070fca175c2ec826705261972133c20d069619d4329869b0e86099c2468818870724ec6e3435789a22ada04ace070a4e117404a80e686830f8434f426584ca224a027c20d014a201c0e5830b06820dc40278149066e0c2c0818357101200ec3c7437185be2c9408e4357902e02ec06580a5100e083416f829b101a1e041ab86e706921a9c3778ad30d82223c41281e10cfe16e459b86f905e90d5e0528807041a0b7c3538893104a2cdc073404f809e205c19bc501054d013e0528807041a0b7c1a0830b03960d2402886a71042224c4c480dd066e079c08e88110062169c21483bb06ea2d14254808d160213bc257816f155e013a1a0c30b014a201c10682df0536) (ReplayFast.packedGroup 6 0x8cc1a6847500ce1e3c138803f024603bc1b64233805e124c05880cf08de1e441b78373046634fc3978942846700bc32a83a91c0607744c481e7006615bc1438436838b124c228835f0d6221fc0e28655046620f416b8832838b0d7c358849309d6100c22882d700ce126c69f8aa306dd019e03381c5106509c6249849b04e201b21afc35f01160fd618a890e86bf124c275840310ee1244331847b01e6126c69f427180ce11143d780ef13f6228c1b78d3e82fb0fd416f829b107a09441ae835f0396066c1a486a70d6a0bb41a58a0102fa226445988ed097e2dbc22d852b0a62203c2e3842282fb0b7c14d8a0102fa22dc51984d108b623c20bec17d0ff21fc469b845a82fb094436f827109a213f42758a330a6205f443d8b070b8e3792138c6890bc2116c455842904e1116e249846684e3169c62e86310402180c1388449845e00ca1fac83d04a2072c0cd83490d4e1ad4176800d069620fc42187e708921b7c22d83f5105e10a4298883709a2119e621893706d9116e3f384dd0dbe20ac3c288350a36136c52885310ee610bc1938c6c87eb20ac3c283f509a2346429585310b8e142c5834449889220d424988368893136c41b849d146620ba21dc88f06162b6457681d30819075e33a80330d6a075c0f38989130e1d2c4a241d78d4e00bc2a6843703e6077425681d7048e111454f85e10bfe1a1c28b8470886f086c10e803f00590b16182814e84bf097412f888e8307060c162428b8b7e0a2a195c0cf18d226720a5c3a9078200fc18687b0825b19c40c44097805e20a200dc43d0a1219f41e986930c1e2d7c3b9832b1676085c647807b0a56159439386ef0036052c04b86c5171604b2219c63f0eca179a20ec67b17a90f1659d845d1c0e1bac37485c10eb2143c03d4337887a381c37685e8813b049404e8126854723744748d810ff909e6567852e849b0c842dd42398a72182c62b891b05b20e7c398872d0e2a1b243188633085e09e2113c31703121f143eb86750ef21f2c33f82a3063a089c22884450d6a1f7c2d082390f9e10a458a85b916a21a546b585070c0e0294449888f01ba122c1ce83b306f20dfc30a889f0e0613fa11cc1890f8a1f5c222831d0cfe123c126422783120c5c35a87df0f8a0c7433f86950c0e180c5a98b510b722c543ea87d70cea1de43e580a51126223c06e81f3044e195c21d815d05520e8c08d8a550f9d089e2dc8507063a19fc58a8675049a162425a41d99a361a540f98544837310743e4418983121f844e081890fc210744e34189862e1de43e582390f9206243ea81d90fbe015c3e381b9044e112421987e30cfe2d445a983370fb60f1418587a71ad601bc32085ba878b330c227422784720f143e441b984721f2402b87c703b21f7c0c487d50372089c3ea80e90373015c3e383170372112433f84368893169c2d087cf05961f6a21bc20303ce0cdc3ed8033050e087410d830d006236520ecc2390d6a1f220c4c2390f9206240ec831b078b1b7411c87c900ae1f1c35387e3044f19fc3eb8b1506160a043bd41d984fe22fc3e987d683731a9c3f1418984721f2402b87c70fb610cc3f1867f03121f3c0ec81b90db9076603087d683732c5418582270fae196c2478acc831308e43e486dd08661f8c18b82390f92015c3e387db0b4a2d4c3bc87cb16a200cc1e285e10bca178c0dc806f031207cc56e8202837310a42e08b130cce1bec62489f50371062614387a7059e0d840c4893b03b10f162148c5d042618dc10186030d5a01bc63f87a70772089c1ce83c48867366411cc3010f8e10743f1833b060e08e2215c2a30c9d0c5e11e83490fc60c5c3e442cb81ee0b2a20ec317082b022c33a868b06ab0d2c3a1431786aa0f2c18b87db07fb17f401943179b2e0d541a58033079617c42018dc50a0a0c5c3e780d50fde0c1c147431786aa15341d58317072e083a18bc41706aa139c18b43f396d600ca1f7c403079637142f085f10a0a155c1ba820e874f195432883a7119223ba1e5c4030d11095e31b82570c6107be2df81ef153d0616068876e82fb142c192889b02fa05d40c243bf985e00ca1d2c00f06dd0e2e06f87da86ef07bc01943378a3e0b6c10185b711950cae675807b0b750c6e1d282030b050b1e19e82f6825f04bc3588802855f14e41bd83810d650a1617482df0f8200343f3412f8ffa04bc0ccc6a7100904be1a482850fce0c7433f82a3025e0b7c65789d5111e16e45a98b51131a1424303896705ea07840cc412f8ff20c7433f82a30fda1df41718b150526275415f85b9131a03840f986030c0e161c3f8812f06f60dfc1bc889e850b1a9c1a488050cfe0b1c142844f055e1dc2163c5a106161e9c037832a850b315c5a0839d0a0e1fe45d8877081fb0c1414240e980a21a9c02b885f14221a9c486805710be0a7445087bd001a1f8c1a482bb0d62044c174859b02c6240c41285390e9e03a415c81e901fa239459d827d0f561acc32786a90d02061e384858117ba0b1a0b1c033050e07bc2fe8b6b1a02058c3ff40fd8d4e240c49d85e10aae020c1ba8cad13f103a606282b711ca13b4280890314da328a02bc057030e00ca02bc00d06520ab44fe8ced03e603f435381b10d6a015c07484ac8633203c37840e986520ab44fe80e90ce22b2c14084cd0289061e5b5828703de340420582ad0652)) (q (ReplayFast.packedGroup 6 0x932024c14100d61fac028880100a6201422887f9016a017c33481db0a261dc415882eb089a0f7c024818f0cba04c41bb807682830acc0c9806b0fd601444008053100a1e7c228806d03b6228c0a0877083b71a7c31d81db05c208f2159c06b0fd601444008053100a1e7c22483e905ed020604089ee832701ac3f580511002014c402879f032601b422482b28327064c22fc2f907d30ac43b840818a7213ec401859700d61fac173891b05361ccc3f6877d056e07a404083810aaa0abc327845d09760d6c1c9889307d2039436086bb0e5613d21f4c77d0aca2f8439684f487270d3c189839314790d6e48d857b111e18141898666850b07cc0ee888f06160bda040c5390b2e308c22f85e50d6501ae08880810fd201ac228824706ee1a9c1fe83f30d6a04c40b1880506922004205867f195e2c5425987e706160fa40068361126a1f040cd85f9059d044627d82851005020603584fb10061ad4400859b01021a9c185835b0f1e201408881f300fd020627d880300d6015c3f382df0a9a11443538349100a13fc3f887f90a1202045a54509853613ec40181e719d226243b887c1016203bc01f849d024502062df808109661ecc55544ff8d6a200430584fb1006166c2148c5d0c6a1784139868909a2319c519406b80d6065635a880080d701ac09787e880d71ff4353880509f6200c2cb834915ba07cc313834b0fda015c3f3823907560dec0ca8429005a079c1dd824700d513ee35886750fd6022c350880483030604287415f82be088a276c7790f0a00343c644e790f200343f140b9887e02e422e44e18936122a26ac829106a037c3e2438b87162372266c385055d132e59e855d12ca156c2f285b50a7a0852261c00f08771bfc3bd44098e9611ca1c5c38b10e11016202840908e100ce21d803287df0fbc01941ef83de00ca08ac115006501fe03f8032805300a401944c19a0200ca106c20d006506be0d78032808b011401944bf8eda00ca258cdc5006512be39e8032886310c401940a9815200ca041c083006512b62d48032883f107c01944a5958600ca24fc735006512462c68032891328e4019448394ea00ca23dc873006511be56c8032848b091401941a1834200ca0d4c1a9006511b648c803288cf235c019444f998e00ca124c2490065108e3108032881b33c40194101820200ca1ebcc4d00650ef6707803286bf265c019433392d600ca198c7ff00650a3614680328633220c01942eb93ee00ca16bcaed00650b565628032854b2a0c0194289938600ca143c7930065093e2068032808f011c019423f847e00ca11dc23b006509061208032846308c40194243848600ca125c5f10065091e14380328467092c019404b809600ca024c0490065063e2ff803282c7091c0194131849e00ca090c5f7006502d61448032810b02d453b405b80b620040b18085031e21d40d88233121604c43ef883f024202f401989631312079c08082ed11321ed416b817306322382117c33b089d04c6119890b0bb621d4042805b100208bc4708349019223b44ad803306ea18842d682d511fd0216119890b02621f7c04285db05be21d4006883e810b04c43ef82331216176c117808511c108be43a816311da1a9c17682a5038a1a22042c2331216176c4b1803302c621d4042834900ae20fc02d88010192136c4c4895b08ba079c1ba801d05d622cc51288ff17563404123822f011d0bae0f382331216176c4b1803302621f7c3da83ab007e07bc10d88ff03e607a460640858466242c2ed887502621f7c1a4805b1002164c2cf80851166238406484db1492079c4b18a9e85af1e1c48642658616130c3c74131826223840b1818f10ea015c41f805b100208cc48588990f6a1e1c4868173069104c6119890b02c6063c43a8057107e0b8c176805b10020a94344880f053602f40198963057208c456040858466242c0428130846f0e1435d416380b60baa098c59f116502ae0188a5680b708cc48582710692016c3ef823312160ba41a580ab10b6015c41f829b0262238406282b9015600cc42d834b029222643da85eb061223fc38c82e501260042055c05b0fbe08cc48582e904ca24341a588990f6a2d4c0b1883f1a3626342dc81f3046e079c15b803312c602ac10d821d11fe16fc03f8040846f23b41748d1b11321ed452680b1018a00cc47084ed0a02111453288ff08ee0ef44594163853a016c3ef823312160ba40b188ff046e0ae405880c511c2140416b835d041211dc1ba89870f7e113a11bc34b00b61f7c119890b05d2258c01982ed03ce0adc1af836106660cc411b435f83361cfc08480dd12ed0b5e1a5803312c60d840b780470f4d0996119890b0d4e09c204cc0c50c8a19ec22f8b83003a026212ec6b90e99016e503805a81e703740798264824308cc48585db069221d202dc18f10ea0d24119890b031e21d4006883f02420b7c353890d11da2a84459849311c20a6c0e58103029222643da803315b20c2c1b88893111e35ac018803b0f1e216c33f898d16a616e412e896705ea07842e8842304561c34387872d00b60f5a0c7c2330bb6242a090c2331216176c43a81cb069a0484119890b0bb621d4006883f05be03740e5889306162b641b08609031e0d0a138c5db10e908ce35888750cea022c65e41c58a0213ac20186b50d621a1c0e284450926) (ReplayFast.packedGroup 6 0x5f4214836119020c2c3c78989111e00ec07640e98cea1d0c12380c30756129c0eb803f048e0c3453c8769040220f404e40e38aaa0652061c843025e030c07482db04060c3407b85b105a1030e07187e3025e030c43c80df11ca1d0c32f8a6883170c1c024412f908606640978903116e030c42188a10f7a19d40c58203036a0d2c02b800d09ce217c02882e9053a016c07e827d009223940e184a314621da20e1c333088e020a0dac7450185062e33a80c301d21d0a097c12f108603a40c58199862a044a0c5c8790cea0c1c04f804881d303a4421412f90860b6c18d40e3805e210a061c84301861f8c00688791432038c47287570ed1038e421805710f2037c01787e28187210c1a488790602037c183885f11ca0124143808303a2011c0b840b58a020fca04fc7430419024e0648b3a81030834024c09301021f040618801016a04bc3f480490fee1a9c3fc81c508b502060618801012602d409787e90ffa027c040874f0536015c3f34081812602040c5834881030204071418b89f6200c0618801012602d409787e90ffa168404f834b00921fdc3f6877d06160cbc194878f100a1f9c0378293083a35ac14d8265111e224c3fc80dd01c2111416187f1085205642f2866703ea1aea071c0c31002024c05a812f08be1fa2040c0c31002024c05a812f0fd2015c04080c31002024c05a812f01c502063f380c31002024c05a812f0fd201243fb818b01020bdc118819908321a2435385e1100a13ec40180c3100202d43fe85a101260d2c3f68c5d0471062e0c581998692024a0c5c093031606620cac25f0c66094c12a888e810b1ab42d98059042618dc392876b084a02120c5c103127a1f9c0618801012602d427d88030ffa168404f834b00921fdc3be868b05260ce43fc8445091612141ce848f18ae1fc4214872102b21784232868882b30c7c08cc6ad0c6d04460e182f881871ad404940b580921fdc04983f30832151c27d88030d4e201435a880106920ff41a5877d06ee091c05a8483083e09fc09887e90c16166c3f88d0516a62d44214806f0d5a18d204fc11101270144049823d02b1024e04987e700921fdc061809f09f635541de827b0e85024e3aa80490fee04643f5862706021fa41de8159047a1fe40c5877d013e13ec40180c30ffa165c3f587ed06021fa417381f9053601243fb866914c2123c13b84d108ea08b41ba85650ee2261c04982e483171a2c3be809f09f6200c06187fd0b2e1fac3f683010fd20b9c0fc829b00921fdc29c87f100562c9c21487f90cd209dc0c587c10e760d5c69f418b885206d40c58c4904ce0c4c11a41938b8a1d8208cc4fb10061fac17380c30ffa027c29c859700921fdc3f680b106021fa402883bd1002056411e827b0fce29340f381e903d60f5c20c86890962178457d855706ea11c40a087c10232129c3d9802d050a08820acc0490fee13ec40180c30ffa027c29c8597100a12841f7848d0ff1030e3f58d5f016b0ddc02487f707e60f5c20c409f88461ff427d88030fd60b9c04f83010fd2020402487f7016a0ef440085a101860ae405883d109ca375c05484a081870a6432586130ab21064536409f813e13ec40187eb00921fdc18087e9018602d43fe85a11001027e04f87eb0602038e1f487e8813f020427d88030fd60b9c02487f70fda027c3f38d5f056e014421183bd10021ff4309865d03d207ac20c85370d1212c42f08afb0aae0dd44fc80e3047a050430b87c0828306d41be820481c713ec02487f70e8605643fc409f8406020427d87eb00921fdc21187fd1abe098c1de86130cba106429b86890962178457d855706ea27e4238809f0e861234595409f8676027a061c0490fee13ec21883f30152375a05ac121092210643444085870e0b32039c4450585018e12381ee8093012403180730fce021403180730fce0ab402480b5045e201205ac0530ea902160d887ea81030ea43fc4073809201cc21187fc80e70144040807300c601242288353100a02a414d8733100202143fc409f8cb21edc17c408784ea30fc1be4085809211441a98805076a037c03187c1069613ec40187ed0efa02143f8837b17da08f41bd85a101be09dc21480ad09560eea042c30d007e12741d18511079e2bea039c4fb1006020403180490fda1df43f5829b010e01cc35a880106921fe404282b9019602ec04f87fd0b4202b426587f106ea16b204fc3a90ee20ac422683fe810b018c0f3824705ae074c41e8449049d01ce3f5819500c60a6c27d880301021f0406282b905da1fb43be809f0ffa1ccc13e83090e321b5417280e1010a04240398038813f012421140878536018c040830b0f1e223c449829103e6037404f82b903ce021a04cc89301c6223c0ef841d04ba35ac04c8b4f0d2a136406181d4810f13ec40180490fda1df423e808704361ff41cc830d007620043f8827d0f81027e05880c5157a1f02040c4fb1006020416f87e68103018c156804900ae08bc3f581c7100901ae340898080c7357c3f581950fd2357c3f586a70092018c3f382db025e0b2c18d4063900a012427d88030ff20ea433f82df025e018c187809e809301ac6aa806b0fd613ec40187ed0efa0b9c02888010b36014c402814100de0124185833b0fce07e444781f700be17841fe87fd0b32020202fc29b05ce1a2411e84d1045a)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc0048087052e27ac22c85551311021e2dd85c106421d6c269850e8013097c043400583ae0122001c29f001200140798301060e01241a5868b0d46016c0bf81df03c60ae4046818303ee07d40c9864f03b60f542e785cb0846000c2d081d10605000e001800503b227ac31885650a4210a43948970832710f422a850f052e064a0edc009000a12f434285c10c4a136414b41d9853e001c0018009000a04bc59e85b508ae0e0414b864f097a199a046c467011a156c59e84570702193c25e86250d0905fe1a5830700921a8c02d830102fe075e41384d5097e1e420bfc68b053e001c00480f30602141c183804901be0d2c0c1888f14d60d441a78311173605fc1da8541038e181419b80e70c9e1ba425e86e282ff223c185869f0c06071c1a0817f03aa13bc4458a0b002211b20eac3f303a905fe0038003001200142d081e902b62cf4217817e83ab215c0e8c38b097e1dba0e3c54104d1023641d8827077e0234136418b80da1e7c556415782ae07f20bdc449058d05860bd896681e703cc041816106b1059611e808282c3355c18380490efe0a5409d816081e7062c0e38851082a10b40ea80f30096122412284ad014e0d12079c1c710a203cc0b2831903a105960e3885102ca022a079c415038e214415880f283ab0ec41588307009204ec17e84490476029c0b541d185fa0c1c024813b076103d611880f4839b112c62541c786960bb46ac414b894e052a019c5c31202003441d89890b862404006883b05be0c340f3803f048e086c0f981dd00650616353808282f3215c3ed8429075634c43d688910696003441d817909a6136426d804908de1a9c18582df010610740ba843302b105e6006883b048e1eb4448834b0a5214c40bc819b06c20c2c197878f010600ec00d841d05be05641b8843301622e1a08ac06f0f1e11bc02484db00d1010621482e30c62095c3d6834b0526181c0ac811918fe06cc6698a330c7a0fdc1794029915e10a431387db05d20d2c3d680570d4e215c07e8083038e0a745a88b5300920ae40f380290bc2046446e8185022900a61238331051a1cfc0208028823302d408c41158d4e04520e3c8af1a7623fc02b80fd009202c469381158a02045419c81c70cb6194c223849e838f10a433a847708e60dd425183b3073a2ec41b641158a0204540b681690f4e304c10484768037134c00d41c5801a20ea0e1c4470822125c23941b799ce01220b7c16f009106d62778048835f194c32b867f03b106b616f81ac828f051c1a9820710c9051e438835311b9041e1bd8381070a198202fc499086a20b2008c2b10022017c04180f387b60f9c1f283490a09017e11e80118562004452387a280230ac40a480110b561dfa008c2b1055a1e4416f83db07ce0f9400880830eea1414158836f07ca0ab43c8865b0caa072c23780f3065a1382008c2b1055a1e4432d86550532196416f872306c60db41b782ed0d46120c35380110ede1ddc2d0812f07020dec3af8277007e051c08380070176017c15c8b3b0bc215440d7835b07260b0406e8775093a121a0d7c36d0b5a1dd2083c3630e4604bc1bd875f070a168416f836f01c60ae459e8459045a2bbc0bf81f703e60c340834147870607e413a830d11f5038e1c2837b01c6051a029c829106a014c41f41998b5a20da0bec08b0a3905d60c18175189105360e680488187034c024408381060fd2047c24b0985002e0ce81950016021663f85328107023c3f1808301be02144a84083810a23942018951060e0c04024885f0106111c5aa84170c550216028890d010a1684481859b08450216061829b011e1f8c028890d029a0b7c15c81e711421ef40428049060a0c1c42f8879048e04040a1890305fe12bc472414385be0a6c15c81ab021e00543a880e10e0207a40cc82e50d821b1c3ac81430da609e42178038810b19d41aa80c3011e1f8c028890d029a22843de80850332240c0be881507e5066638082df05360ae4085c74f04fa1abc0f48195016a14d4299810a816b06cc63f8a56810b030c14d808f0fc60144486814d05be1c043de88e5016a24ec48185e10e9e06540428191836631fc0874085810a1ab4546414d856e023c3f180c511ca02f402480b1016a240c49d80830bc205344fc408f811e0644180885f060e01245e081cd04d633fa0c8c08f12a103a624e814a811f023c47280c301d2240c33a82bb0862108c1fe8377016a091c1f9813102c6077403f8a72811f03a4481867508a2023c1ba86e10092027c206824703de0e52047c0e91206023c024817d87e606a43a4408f81d2240c06182bb01920c1c4c48879060a079c42f824707fa04c40b18449011d03a633a80e90e85051e0f4829b05ca1b3436085650e621c0c189822d111e1aac1cf853f03f904be16f829b0e6616845f684cb03d21b3420d85e30bca1aac10a40ed8b420dec0568a4b17da07a417286c10da600dc0db82a70d9227aa074c0ed0092014402d85a101d223940a388b706f6292c018812e828f03b4024803f025f072c061846f061609ac1b840ed81d2239406182df0536014402d87330b42153445087bd0192136c4ad8c8d13121174478837503d20abc2d640e98cea1d0c2a680e90092140420380d3039611bc0d784e902d219bc0c88c1313f2051a074c6750e862dbc12380c305be0c1442f80e9116e) (ReplayFast.packedGroup 6 0x16e45a88d6b083a0ea41d680dd084e141c247848b115e34ec1ce87211bc631b41fc81588233064c3448011049635ec09f80e7809206f43d9879881331ac44808349030a00ec16f86b511fe22443d680c5149a039c42b831d1a36275404c81df01c206cc55886bc81cf1ac448082df0692061401d80c5149a079c14988e90d6a23fc1a582ed06121c6436a82470202012c6bd844b036a04fc26786890a0e1784024811903360eac0878c7b13a5012e0c7804a80771ac448082df05361ad447f87db0546039c01d885681cf0d240c2867f063a346c01189d516a62d446b5841d02c20bd40f0822b0e1a1ba42a182ab01cd00ee1a486b112020b7c3ed82a3034a23a435a88ff05da0b5c08a830b0f1e05e4449803b115e037424e8124809304fc0ed80490f1e08ee11f82fa82330ba43d688af1a7610a40ca8118838b0b7c0e24235860a215a069c0d316b20422119c13b0edd08561f1810c827306f40364137827204da0a0c141042904de09b82f88463011c036422f80f618a2116c04d046508860d5852a842f34ec02d89010b4622d210ac44905ed08361ec883c840b064c344417f802205fa04fc1d109e6027c1d487b306e61322100c47708e6304c24a816e82ff092c282415d891e052c0bf400f874a003c1b9815c83f30b9c53e41f5898620b20f7c48f02fd074603981d109e507b60e287da83c71b3c2ab41db808e01220ecc39110e20dd418a88770d12178402888750b42155c2de85370a721ecc464886c832f141c06e8588810703cc15a8082807b0f341e3803d0871020e079808282ff111403984f30b1e065c3f7817e83af064c53641d5890e07460cb817e8393062c0e441cf8276113a0e5c53511261d74069413182761dda025c04b026107260da882c82d703343bb400b817a002a0a4c149096503660a480d8809b052402641458292051206dc14901b501260b5804882db05b4024416982d201220e1c42d009107060e08048808f011c02441bd839e01220d3c1c9009106960e580488327140402440cd819a0122068c0d10091012e02580488317140c024413f827e012209bc137009104f609e8048827704ec02441838d16128200fc68b003d05fe345849a82f71a2c31140838d3e020a0b8c3e10105050619e808282730cfc04141358a26020a097c3eb0105048634e808281e70cec04140ed8cd2020a071c66b0105037e32486b281a72ccc0d3405d89d60172063c323164101fe123807e816f169c52540a986d20cda053c43d042d005e00b81bc80f70b9c03d407189260caa009c0710025027e1d483c0812b19c4140408f81e632c2046c35301e5021e079886a80f70b7c04b4059868e016a021c0a70091004627e84b080070c1c02480110086020c04586750006140402c893b00f6103404740598086020c04580110cea000c18380490696027c02c8743081a130c04387ef01aa1e2a021c011060e012418080430496063c26184ef0d42000c03d885d060e0124008830100860ff4125818f098613bc350800300f6215c423805d088e08f409085e105ce176c181808d08ee0dd42ae855703d20adc0f585370a7205041da88270f7e1972046c307009200443508003010f034421d407b88f603441f2405d80921f1c147847a800703cc06f831700061f82021c93b01e6037c18b80030d421f82008c30700920c04008805d008e010c03d8231049612b4119407b860e012400881c9008e0c040218171069601ec180830700920044021808d0832034c043408d86020c1c0248011008612fc35087a3000608f2021c10310ba016450582a501a6000c09a81648023040c183804906020d2c008885d125201640218083026a034c3a181c31276063c57e404386020c1c024801110ba016450586a307e6216c42b85a1047a000c6c080d3127610342f08afd088e27e409c837500da155c29b8539076a010a02cc24b127603cc00183470a320592008c103060e01240088059094a092c3cf893b026a020a02cc307009200441a58059027e04dc036817b00f7020c206850480b30c1c024801102060be417e879f0892020c036813501d616aa012c0c7016e1aea011c6a7195e020a002c023004a29ac3c2400380f60234079867506aa000c17383070696025402c80a906020012054c52b034a0a6c5e780df056e0d4422e888f1126381c0ef83210dcd0166173808d00f602540798307009219d41aa80df0696134426984d90d46016c180800503aa0a6c0f481eb0b422f3c076812f0aaa154422989eb032a038c054888f112603942e280590cce1cc4383838d073e15e40fe40a9869e0c4c319838d0ccd02560f680f280f70234079867506aa000c17383070092037c1a58301000a0a6c5268bcf016201ec5e8884709a21f2c043c011010d01ee07980bb0536037c054852b00f614a41168351111e224c04a83210dce039a04ac1f50aca1ba404a40a981e619d41aa830700920d2c26884590d460754097805a8013014402d400381e6037c33a83550012000a046c0f30cea0d5406f80098cd600bc0c4400381e619d41aa82e706020c1c02480df0696000c028805b000a0a6c5e780090f962dd45e88847002202c4268808782f60a940c5400981e6060c33a83550d160c1c024834b010e0754268850309de0a5c19085bb0012166c18180a9084635ea043c1830b42)) (q (ReplayFast.packedGroup 6 0xa43f0802311de0e8c16e814080cf008c03b805b011a00ec01487e1009e238c3dc889d048e005406c80bf0b2a0b7452681e900cd03663f08113009e02940628a4d11de079c025809d10ba04046c1806d95ee04fc22584cf0d12145402481bd06ba01b422482fa80cf136c59184cd08c500a60478315002a019c011808d00761ad402d8a250046023401d88ef08520eac35a8217002a0dec515802881432fb4011867f002a046c3d5896503d61aea014c1a50052047407787a2811f023c471409d995e008a03bc023011a1ad401d4067804602340d3806702060582033c023011a069c4a78a470046023401d8247025e189c00a88ef00ce079c37b843680cf00fc011808d007601dc09781270bc20c1442e809d00ce0d34091806d0f1e03bc22482fb0d12131c0a2409d81b202841ae809c824f328c00a40778076003412381a505ae069c01f812700ee170c01441a7934a22d20cbc5bb0aca1b0438281fd1a69019618684130b0e0194137817a82af346c5a8815680830ba4020415d906a057441b418788a223bc4e280f482ef008c045834900750496247854b024904f6477813d14c1020e3f081a501050586186816102ed05e639587310c2a171433d850b168105de33988ee82c30e8c0b08171862a1f820b0c94f007e0e6a0afc67f0855050e1d18141863a16e44ea81af032d04f647188ef138a123c2c74139834606cc2938140826f0c3454f41358212038429a86c5032210bc13386c8825f1ad402d4121853a2a1c3464111800a042a07dc1b5110103d62498ccc81e70c34337883d05060832075c1c10271038e0068834819b00fc18689550cde311c1a1820c8047061401140a789b602fc05c81be8107030c3374077939e057a00bc0170aad01ae1f382b1039d00ce1bd80a717ea136401940238006008a014c0cd0f45008e5b881650c4e00a4043806b020603ac07980f51052038c07e8023010600440fa8077039903d607980150076059407a806a81e7005401d80eb0a7200a404385a103261a242f085bd0aae0dd43a089f881d721b401d816500d600a4043801501d606ac07d882905d202f408480dd01fa0ab407985f481f700ec07580f590c21e342d080bd028503ae0c986890b7a04d452f813d0eed020e07182ad01e60444041406b8f9201ac014808710da03d44b480150052021c7088493088a00ec39d847517460dd44c3877703ce03ac256810081eb1f24436896901ea2e8c22d406b8052021c0c980c300221a242de89f90fde129c1cb4029802a0594035802881ef16841bd8429014e02dc1d98035074224bc39686c904ad01ae01d88610f1a0ba4062810b00d6037e26d875112b62afc689889b070a07a43c1406b8f1a218401d810b105203143d58b3b05d2040c2d080fb0a72047c07b8845053a33a413e81e901be2fcc03581870d5503de15680f301ee008c09b40fb8f1a218401d810b10520ba408185a102c2211414e8ce90d5e09f40f3886510da0c3410180e30b0e104c301812f0cb218cc139821f024203ec1694161855a03cc07b80f5026f0be40b081f48217031417485a105362624380810a8053059400a87c90052025a08fc38503d6261a014c03b0b4221843c681710052136c064845d08c604dc4c440298f9205ac0b887c90f1a218401d82df05361ccc0568865007e00a4422803b05be0a6c39981a70076168429c891b10ca1f24430878d10da12740bc819b023e037416082f102ee193c2178079165e037a0d3c539053607a40fb81e505de0afa0bccb9b0a72246c06f806b0c9e1a0c17884f70d760b040728b0704f100a63bb82b1039e00a20b8c78d10c200ec3e482df05361ccc056886501d221b2056c5a106f602b45f680a7016e07a41728a810d921b4410540f5849603d20b0c13b07b5050619a863681ef03cc0db40f582e203d2014c1c901ee00a209bc1e9099903de0d380f68233226c1e2411585a2333c167409981320052086c40517fd03de09b814100d902662d0805a80830ebc674403b862a21da019c37b0b4a078c6854029826e0504118816e804703cc16a4015802a000c438401580461ac448086b511fe0d240c288910f5a00a417481ab017a0c1442b8751021e037402b883b02e6293407088e911ba005435e81df006601cc30581c6806706143d68349112200a401186b112020c1442b8057107605cc46e8011048e0ba405e8a4d03ce04046bd84eb0d1217840d586df0d6a23fc4578d3b008100a60118235030a1ac448083490fb6003441d88e9038a008c35a88ff0f5a00a446e8493002200cc0a583a908b622bc2688c8f0a0e2a8c3b74033848e0d2c2cd860b08020c2c192832305ae084c0e9883d0bc21124116402985da091c3ed81c50192136c52481e7022a05e44578033153d008e011883b0d62240435a88ff030a00ec08182e90132215c08c88dd0326091c01480f706c2066c0de81c1041201b469481ff01ba042408680b1006211dc23983c3044504961f281d082331ac4480818500761ad447f809910ae0ba4081802310760314123802901ee0d840cd81bd0382042406e8d2881ef0c2c58f80f68053008c41d86b112021ad447f83491a7600a204cc023107608cc4fe403b83da008e0c286b112020d2447482df0d6a23fc1a588910f5a00ec149809911ba111408c88570cfe0c7401189d5131a) (ReplayFast.packedGroup 6 0x54005807500ce014c3c240758e260062033c0190086005400582e9018a042c06f80150032002c021810b048e008c2d080c50f560ba400d8451011a021405a80411846079c2a8804b104e19fc5a88b5305561b2a025c04b02022ca40da813f01ce1a22029c2e3022100660118043002a002c2d0801909b601a45e880b908a2023404980c90f56117452886490ee6014c15d84ed18be1b2c34a8b51022e053c0d8806680a7010c00a85a10032002c01184db019229443b9846306ea117432487ab144a024c0348bd101721144046807518be1b2c34a811706461f140cc882e8033006415d802308a202340298067812e06e2029c01900a601660c486710fad014e00680198046010c00a800b0b42189c228808d00ea006443081b900a607e414d873310da02b4432823901d100660118451011a010c00a800b0b4201d402c867f16a22d4c5ce801b0136028c0f381e900ce1f140d282d706162c7c20e86970032349405040a3804611440468043002a168403a80590cfe2e7404d829d1312259415c87c506ea0dec0d282d7035a0c2c58f81988137002c02180150b42008c00d867f0176032c15b8b3d08ae041c265405980461144046804300ea016404d81e700ce209c123810100962ca40da813f0f8a069416b81db0f1d019e00a81eb0016010c01185a116761eac5ba8451011a01f40338bed0aa203fa04dc0150016010c01185a116761eac5ba8451011a2cf43b3405980461144046804300ea0adc02c4077834a01ea03ac4ed05be001202cc0cb0176002c0218023002a16840dd801b167a114404684cb07021d9a021c00b08a200a2017c06f18d9002e0bb80d500160d24043400b869208bc1a4802301aa023403a8829001600bc18b400b8692008c06a808d00ea20a400581c300b2010c03b8845055a0a2409881db01460be2042c0150d5e193450b8385024101de01180d5011a0d2406280150b42002c43086b90f1a0a745a88b650e6633a435780d303d2308c5ad8be68087008c06a808d0692031403a882900b200542d0800b0f1a21840cd804314ae09441448845053a2d9439986af04fa021203ac02301aa02341a480590016070c3c68861015601d418b8077108a275404d802301aa02341a48059063a107459b85b916a219fc00a85a10f1a218400580e517ea0e0405482a902362e82072c02301aa02341a48059063a10742dc80150b42218400584b90d7e0e0420d83fa80ef05ac03b409b802a178c2f280230cfe275418e8b510b722cdc05482a902be046c2a7898880eb008c00a85a101aa02341a4829b0e661e3443080c50d5e308c03a83811226026a055c023002a168406a808d06920a6c399878d10c2002c0cd814d008606e412880c519d21abc52b81e918fe072a03ac00b00460054062804105361ae403a409b802a344c2d0807d157d01ee12382d706161e3c108888e80170d240054019848e04da005c01900f6002a00cc00b00460354046878d10c2021c00a80c900b21684055829b1312302400c850d01362c2c03e409b8046005433e843d08c2193a00cc02301aa023400a8087001601642d080c901560c1414d8c0913121e3443084d709be0544086807d087e026c06e80e510da11fc1d4811d003206544328213061a0fc41d186030cae041208ec0150aaa2fb203ec01503d2008c17286c10d761b24303841d167218c403e866c821b0a6c00a85a100460354046878d10c2021c29c860b15ba246c086843f01fe026c33d80e5057a18545b38698821b005429c81e900460b9435d870d0d9219ec1148b1c8157008c06a808d012d002e01180d5011a1e344308087002a06e405f862900b2189c2d08305108a0434103814715a2308c0f581e90702002c41482890156080c091811d023d048e3c688611616244c35d886d0b8e05ec2c3411f804603540468015010e21843c681b90c5201642d0810d040e02fc56881eb03d2002c41480ab0406051c186815501ba11ac43640ab802a03540438023011a21843c681b90c5201642d0810d040e02fc56881eb03d2002c0a380ab023b11e4436410d8bca178c357864d053e0a845f98a1709ae08da055c0150046168405f860b15ba315c08f839d021a33a435781e9184618c426683750842054c05583c8821b191c14f82a1162a096c27840fb8046005429c860b1236084a077c75d176e107435d40d9811600ea06ac0d90692000c20180d501de03f434485bd0e821fba077c40301aa1a242de81d9041d036600183490806036407e87410796080422385bc81b3100c011868902fe111c08684170f6e133a068c0d10f4501de098816880db13140ea848080cf008c33d867f0ecd00a6014817d0045013e0c580fa8053008c046803b048e00a400a889d0f72238c02781130fc2019c35a805b00ee30ac05280c511de036426884d309b203bc42e806d03ce0472036c04b020201b208ec01514520c242f1871f0d5503be5a9898d0b72317c2918bc281b334ac00a4077916a008c046803b0d6a016c47180290fc2013c3dc889d002a0b74062829b11de01dc0a1873301b207a43d580ef0c0e029a077c02305b200540f482dd0536136c39980c516461eac05c8a510d4a192405382e50d2a174c38683230451036606282dd149901de011808d007601dc42e87a302760ac40e782191b0606f40ed4077809e))) (q (q (ReplayFast.packedGroup 6 0x1a24019872d0daa13441d0806907660dfc01b4013801610a4011863100420562000caa7000e002c0288099035602f40878109060a001400a801900b6137401780010026064429c8016805f002c00381ab0046137436f8429189228cc01a850b09a2317c64b86888027002c00381ab00a2016c04c80bd021e04241828005002a0004568804700b100060058023000e137436f80150bc2178c36486890c4a18fc36a84d10de61b640348531113600e40098001026500b62d084dd00f900863038020800f008c00380d9000e009e00580230cea003e0288182800f001c007801b8d622272007c019000e22141b58365002a064c35a809914da155a003c01b000e1ac408940078032003c3d0800b0046005400d82bb069600242d0805710a22d4c5a880270a722b7430589bb05b2084c36487050886001c0fd40278012008c00c800f0036015c4288015004e002c5a88b530f42040c01885e514da00bc027802d012a0f9a018c01b001e006410180090046015c4288015004e002c2d08b5116a607c43d081030696084c02186030d5a19e431b83d3085200bc45485870059003e0118015004e002c35a80990696006400480310cfe2d445a9800f0a72182c51f8b4102ce0b6410985e50bc6325458984e3036628ca016c2db048e080c016402198fe00ca007c031040a092c0c785e100360b6c011802700161ad404c8b5300122d440f8834b0406010c497800f00421e940928a090f2d003e005802304261ab43018679096e003a021c06f036631fc3d38214805f002c011830b0f4e35ac01740318012064c01880230016182c16c86b50132005429c816704d228fc34485e118ba272c319839f084a10bc12981788063006c102824b031e17840048023004e002c35a809906960104092804508521b5c31886370086181c13981e700ae2bf410184b7043600c4019404580ae212a020c05710a5006e020801b0d62210200dc04100360114004809d00920c543dc40498082006c0228023004e002400581f10092092c0c78193020600641d3804b00a6002c011831d0cfe2eec68d89d516a216e44c6841d03e603842838603001e297c0948bdb03c22c0c0ab80c11789014e1a581a68097098409e40498082081400d40458326217418a868903420344024813f06ba08ec0b64041804e002c01180150696006400485a100821e8441a82e305260a6c3a7804501f606540258d1b09f20fb2025c023002a009c00580090b420064020883505c601140ca834b05261e8407d829b0e9e010c02981e90366065a022c027002a0064171802300160a6c3a787a10bc217942f1804510a219fc2dc89d501c2227a022c0190d1201ac027404180460054013800b001216841a5819300820ba400281d7009619fc14e8b5116a61d3c109860b008a07a41f68055036616ec35686c10cf204ac2208b5c80ab002c5198058808b00541748023053a1d3c0028ad10ab21574058853d06ea0fb44fc80450d11012e00481d7002a009c00585a105d200141a5804300a6079c0f481eb0366068c025819501f6065a020c023002a009c00580090b420d2c0eb82e9000a04e4029867f053a2d445a982130c16181c02a804700b210a413380410c6d01660058023003205744174055802a0ba4011800b0b421d3c00c8ad107f615642ae80b3113e14f46248c7c80a7008c00a8027001600242d082e9000a0d2c02181e700960a4c07d80468097091c0258826808f00540f581e905d2008c00585a10526065409a8197042602cc21786c10a5e1c0c3488ae080870ba400a83af15a215643a78309016614f438e4041833e00ca016c36103820452013c027001a0162013c0410032008c01387d50f8a064c00886b50d121f7c1258d7f195e0172013c041002a009c2cb800b004619d41a58019034a010c41a800915ba1ad416b8caf047207cc42883ab0f1e00b402380890121010602082db001a0622020c023002a009c020819300860044344824b0fae35fc1d4822700b9010e0c981a5018605bc0218c1301f1010e0618193094e1022020c6b5004e0264005802300321f5441a88e1034a236414d82df048e0b5c185841d1ad6223c0f98065115200cc01883711436086a019c00b085200541dc80b707420de43a9402782e2006c0c981a50186291c0b78689034208fc121824113f2020c124401b811e0066004800b0086008c00a801900a60aec0f880c50036136c591895b0ea22afc1c2889b1b35006e00a80230086002c2d0801908a2040c0298d4d004e023406287ab03e21e3400d8627010a02d40208147184601d40f481eb0aa22114033828918be0e24318821301ae18cc2908adb0245009e02980190046010c00a800b0066009c02a87a518ae018407b87968067014c15d80190046010c00a800b0b421144046801b0066136c0d580bf1646256c0348a5109ba19341c2877300ea317c34a832704b6095412c8b390c66029c2aa8d4a80eb008c0218015001616845a98b510036114404686ad1672199a019c00b008600542d080230036014c00c8451011a0ba406280850f5602d40208c2303d207ac2a8805700ce317c0198b510425019e00a802300161eac00d8019034603ba019c0150016010c01185a10066212c00d805308a2023462f82130c66214c56d806080a7008c021800b0c4e19d40c180190086) (ReplayFast.packedGroup 6 0x28cc01f8864801f2dc4006c00501b201440068675037202f400780870066060c26887370023118c1ba8046801f001406c80510cea00dc0c183ca801b014400280d90cea060c00040058d620d240c28011000a003c0068451002600d40198037048e010c01781630816006a007c005002204bc3f0800f116a10a42288a43002700cc0078d83048e010c023840f005d00160978005069600dc01984d1002a00340094015806a166c3058429191e1b5c31a85310a1601e4356803504a609540c64013806a003c41781ad195e212c123804300f6058c224883c800b00440978005002610a400a8a43025a007a00ac451002a04b400c4013801e1f3c00a83050089001601a803309a20044097860b0b361e6c1a580a5000a00842148a330c6a01e400987c503560052010c00f0f9e20bc0b98014802705d406386ac8023004415d801301c600d40078013002200ac25a88d9006619c4036844d0efd004e008800d002200d402b812f002631742f08205004619c40c481ab07b9004e0078045060a0122008c013004200444714021806a04bc305800f0696004445487a1106a167c16f8429195e18d442880330086031c2688077076e28ca008c035006e01240088247008600bc0b1801b809a077401840138026006c3f081ab025e003c45a8d370065006e0528013001e006c45487d5035600cc69b812e803700d4007812f003620bc3e28c5d035629bc519401b806a04bc0028caf006a166c305800f069600cc008824700861344275801b085228cc31a80c7076d006e6f281011095004e09780130092238a009c0350c160294007834b0b36001402488a9106a12d43ea88d9085231740ba84010c6a1784191868909a228cc0d986ac801f1ac401c8349030a006c0078013003f0c14020401b809e004a00cc8d9002a1f5a007c0130ce20624007812f009e036c0f88019009d004e00f8035001600dc00982470086012c017401980161d4406e80250066004c32b865906e6052426380ae802b031401b803309a206d40c58abf08c6079c1ba80190036005200fc00b004a00cc0098651036a0052007c6b5001e008400f4023860a214a00fc035003e002c0198011004a13ac00a400f807e002c0078023091e13ac27e83a50079012e0b1804b0099013e00582470086087416481ff0f4e03ac16b404b83ba087a009c0430016063c00940158cb2005443440218016091c021821d00420b241b981ff0ca229c200bc375004d004e00980168093064c019400181020002023c1a90001010e1bb8000807f09fc000403980c6000201bc3fd000100d6211800080670fcc000403180fe0002017c4c10001001e00386bc805b0a2c00040298ad20002013c4a9000100961af800080471f4c00040219316000200dcad5000100662b78000802f15c400040158a8e0002009c38f0001003e1c88000801716fc00040078a9a0006011800101b2006c0038001001e044a003c001001600a400b8007001f008c00086b101b1001e0008019000e1f8400789c511de124c30d8ccc801f000400387e100a2004c011800101b20eac11280150046182c005800101b2091c62b8add05b20e7c0f9872d086e1b240f38126800f0054009802300020364112859511de00b442e8007001e22d2003c00100460364123848f088a001c00080bd05ba005401180d9044a165429c8a4d03ce040443f868908e2178462940138026005e00083151081004e18a80230002036400c80130fc2186c06681868027000447780010016040c01180d90d6a07bc0298217001f002c011800101b2089400381ab0f7228cc26886890bc2002c2148007017a0b740d580230002022c087819d006a0562000c00300022184007836b06d2008c4dd8057108d003e001800110c20d9c0118015001e315c35a8898801f000c000882b001e1f2c00c888511120b7c010400f80060004011800b1056222400c888506ca0d9c00a800705c61d4406e80511132026462b8073192221ea000c0190002003c04380e30032003c3d080870002002c01180150cea001c009859700122b74313860b0472091c0f981f705b2317421b85e30bca079c01289888027002c00c800f010e000435a88e10046236400b88a908520b7c00a80990f42001c0ba89f500261b2439683a1076615546408988802f127401f83a3061a0e6a007c027001e0034000400f8cea005c005800f0045005e0008023002a19d400b82df005d005e0008023002a19d400b802f848e1ad402d802f15ba315c0f9839d086e079c3c8898706ea01c441b402f802a001c41b82c5088a0ea40a5845b01ea34643fa8612802f002c0118015000e005c29c8597000a0144017805a802f001400b402d860a001a00bc001002a008c00586b50132008402d8103000e36740798017115500860058023088a124c1d4802101ea033c1b7806d08b500860058023000e005404f8143029d000600380190002021c3ea8585060a214401080571069008600580070356008c36f82e90ea200643d08015053626240708c09005a0022000c6750016008c000800f000e015c07e40018016008c00a800100a21f7c04c87c50ef2001c0108539005f182c11c891b085231740ad85e1076e0f72010c00b154e008c00a800100a21f7c04c87c50fae1de400381ef0f9e005e214817513ea004c2f085e30d92)) (q (ReplayFast.packedGroup 3 0x29245858097003a1924003891b03ee0464535400b801e001402180370d1207240c580270052002c1ca4015800a19d40c14013801e0014043400f801e100c019400f800a0c540788003002a003401a8005005a00ac18a80130852189c01984d11746060c29480470a0e11a4007886c802b00140288270802700140068035005a2192008c1030019003e0768938801b000c002831510ee18a4007800d02c9003e0028035062a21dc007859b0f9221840068013010e00440d580bf09ba136c5198b3b021213dc0c082208023001400980870f920014062803309a200440e44013800a1f240078049000a06ac01984d11746) (q (ReplayFast.packedGroup 1 0x60038001008600dc002801301921a24268805f002e118a003c005045e0014006803500260044004878d10c2166c31380150016032426d895b08ba) (ReplayFast.packedGroup 0 0x1800500060002002c0050075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h26 h30 h43 h44 h58 h59 h64 h66 h81 h84 h92 h122 h125 h126 h128 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3976,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z950 84),(R u101 Z1935 101),Z2802⟩,⟨⟨(R u71 Z362 71),Z4083,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1212,Z2217,(R u57 Z3123 57)⟩,⟨⟨Z545,Z4155,Z545,Z545⟩,(R u30 (R u26 Z1501 26) 30),(R u126 Z2374 126),Z3495⟩,⟨(R u7 Z723 7),Z1729,(R (R Z2620 u59 59) u179 179),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4013 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1020 84) u92 92),Z2011,Z2855⟩,⟨⟨(R u65 Z421 65),Z4101,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 (R u26 Z1245 26) 57),Z2260,(R u128 (R u126 Z3291 126) 128)⟩,⟨(R Z595 u92 92),Z1569,Z2437,Z3610⟩,⟨Z764,(R Z1791 u43 43),Z2658,Z3921⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4047,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1118,(R u57 Z2083 57),(R u128 Z2900 128)⟩,⟨⟨(R u26 Z454 26),Z4118,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1364 u59 59) u155 155),(R Z2299 u173 173),Z3319⟩,⟨Z637,Z1597,(R u57 Z2503 57),Z3690⟩,⟨Z787,Z1853,(R u84 Z2692 84),Z3939⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4065,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,Z1401,(R Z2353 u62 62),Z3386⟩,⟨Z691,(R (R Z1653 u92 92) u94 94),Z2573,Z3757⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2753,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4001 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z997 84),(R u101 Z1939 101),Z2810⟩,⟨⟨(R u71 Z367 71),(R Z4087 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1220 84),Z2221,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4161,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,(R (R u30 (R Z1524 u22 22) 30) u62 62),Z2385,Z3506⟩,⟨(R u71 Z736 71),Z1735,Z2642,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1044 u5 5) u22 22),Z2028,Z2862⟩,⟨⟨(R u65 Z428 65),Z4105,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1253 57),Z2265,(R u128 Z3298 128)⟩,⟨Z599,Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨Z770,Z1817,Z2674,Z3925⟩⟩,⟨⟨⟨Z289,Z4052,Z289,Z289⟩,Z1125,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u26 Z459 26),Z4122,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1381,(R u101 Z2313 101),Z3324⟩,⟨Z652,Z1605,(R u121 Z2525 121),Z3703⟩,⟨Z795,Z1866,(R u37 Z2703 37),Z3945⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),Z2154,(R u121 Z3037 121)⟩,⟨⟨(R Z519 u43 43),(R Z4141 u43 43),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u26 Z1410 26),Z2359,Z3425⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3823⟩,⟨(R u26 Z873 26),(R u101 Z1901 101),Z2780,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z4005 u22 22),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨Z386,Z4091,Z386,Z386⟩,(R u84 Z1225 84),Z2252,Z3231⟩,⟨Z573,Z1558,Z2409,Z3545⟩,⟨(R u71 Z745 71),Z1752,Z2646,Z3912⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1058,Z2033,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z440,Z4109,Z440,Z440⟩,(R u121 Z1280 121),Z2270,(R u128 (R u126 Z3303 126) 128)⟩,⟨(R Z623 u5 5),Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z775,Z1831,(R u84 Z2680 84),Z3929⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4056,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,Z2117,(R u121 Z2936 121)⟩,⟨⟨Z473,Z4126,Z473,Z473⟩,(R Z1389 u92 92),Z2329,Z3351⟩,⟨(R u30 Z662 30),(R u30 Z1609 30),Z2551,Z3746⟩,⟨Z799,Z1870,(R u37 Z2716 37),Z3949⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4073,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1177,(R Z2164 u122 122),(R u121 Z3041 121)⟩,⟨⟨Z525,(R Z4146 u43 43),Z525,Z525⟩,(R u30 Z1451 30),Z2366,Z3445⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3866⟩,⟨(R (R (R Z915 u66 66) u81 81) u90 90),(R u37 Z1907 37),(R u126 Z2788 126),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4009 u22 22) u43 43),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1015 84),(R u101 (R u71 Z1988 71) 101),Z2832⟩,⟨⟨(R u1 Z398 1),Z4095,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2256,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z587,Z1563,Z2430,Z3601⟩,⟨(R u71 Z751 71),(R Z1762 u66 66),Z2650,Z3916⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4043,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1106,Z2061,(R u128 Z2887 128)⟩,⟨⟨Z447,Z4114,Z447,Z447⟩,(R (R (R u26 Z1312 26) u58 58) u154 154),(R u37 Z2278 37),(R u128 Z3310 128)⟩,⟨Z629,Z1591,(R u57 Z2490 57),Z3666⟩,⟨Z779,(R (R Z1843 u44 44) u164 164),Z2685,Z3933⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),Z2135,(R u121 Z2943 121)⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4132 u43 43),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,Z1393,Z2340,Z3372⟩,⟨(R Z674 u142 142),(R (R Z1631 u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3753⟩,⟨Z806,(R u101 Z1889 101),(R u101 Z2736 101),Z3953⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4078,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1203 u20 20) u22 22),(R Z2169 u122 122),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z535,Z4150,Z535,Z535⟩,(R (R Z1496 u94 94) u125 125),Z2370,Z3470⟩,⟨(R u7 Z714 7),Z1724,(R (R Z2615 u59 59) u179 179),Z3895⟩,⟨Z935,(R u37 Z1911 37),Z2795,(R Z3972 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3977,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z952 84),(R u101 Z1936 101),Z2806⟩,⟨⟨(R u71 Z363 71),Z4084,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1213 84),Z2218,(R u57 Z3124 57)⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R u30 Z1503 30),(R u126 Z2375 126),Z3500⟩,⟨(R u7 Z725 7),Z1730,Z2630,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4014 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1021 84) u92 92),Z2022,Z2856⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1248 57),Z2262,(R u128 (R u126 Z3292 126) 128)⟩,⟨(R Z596 u92 92),Z1571,Z2439,Z3613⟩,⟨Z765,Z1799,Z2659,Z3922⟩⟩,⟨⟨⟨Z247,Z4049,Z247,Z247⟩,Z1121,(R Z2086 u43 43),(R u57 Z2923 57)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R (R Z1365 u59 59) u155 155),(R u101 Z2304 101),Z3321⟩,⟨Z644,Z1598,Z2511,Z3691⟩,⟨Z788,Z1858,(R u84 Z2693 84),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨Z499,Z4137,Z499,Z499⟩,Z1404,(R Z2354 u62 62),Z3388⟩,⟨Z693,Z1659,Z2577,Z3769⟩,⟨(R u1 Z827 1),(R u101 Z1896 101),Z2754,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4002 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z999 84),(R u101 Z1940 101),Z2811⟩,⟨⟨(R u71 Z368 71),(R Z4088 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1221 84),Z2222,Z3211⟩,⟨⟨(R (R Z570 u44 44) u140 140),Z4162,(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1553,Z2392,Z3519⟩,⟨(R u71 Z739 71),Z1737,Z2643,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1046 u5 5) u22 22),Z2029,Z2863⟩,⟨⟨(R u65 Z430 65),(R Z4106 u43 43),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1254 57),Z2267,(R u128 Z3299 128)⟩,⟨Z618,Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨Z771,Z1818,Z2675,Z3926⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z460 26),Z4123,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1384,(R u101 Z2317 101),Z3325⟩,⟨Z653,Z1606,(R Z2537 u81 81),Z3742⟩,⟨Z796,Z1867,(R u37 Z2708 37),Z3946⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4070,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),Z2156,(R u121 Z3038 121)⟩,⟨⟨Z520,(R Z4142 u43 43),Z520,Z520⟩,Z1413,(R u126 Z2361 126),Z3427⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),Z2590,Z3824⟩,⟨(R u26 Z884 26),(R u101 (R Z1904 u69 69) 101),(R u126 Z2781 126),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4006 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z387,Z4092,Z387,Z387⟩,(R u84 Z1226 84),Z2253,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z577,Z1559,Z2420,Z3550⟩,⟨(R u71 Z746 71),Z1755,Z2647,Z3913⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z1064,Z2034,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u26 Z443 26),Z4110,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2274,(R u128 (R u126 Z3304 126) 128)⟩,⟨(R Z625 u5 5),Z1585,(R u128 Z2467 128),Z3661⟩,⟨Z776,(R (R Z1839 u44 44) u164 164),Z2681,Z3930⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4057 u43 43),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2122,(R u121 Z2937 121)⟩,⟨⟨Z479,Z4127,Z479,Z479⟩,(R Z1390 u92 92),Z2330,Z3352⟩,⟨(R u30 Z664 30),Z1614,Z2557,Z3749⟩,⟨Z801,(R u37 Z1875 37),(R Z2722 u181 181),Z3950⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4074,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R Z2166 u122 122),Z3050⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,(R u30 Z1457 30),(R u126 Z2367 126),Z3446⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1704 65) 101),Z2594,Z3868⟩,⟨Z917,(R u37 Z1908 37),(R u126 Z2790 126),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4010 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2833⟩,⟨⟨(R Z410 u137 137),Z4096,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u26 Z1239 26) 57),Z2257,(R u128 Z3244 128)⟩,⟨Z590,Z1565,Z2432,Z3602⟩,⟨Z758,(R Z1763 u66 66),Z2652,Z3918⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4044,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1108,Z2064,(R u128 Z2893 128)⟩,⟨⟨(R u26 Z450 26),Z4115,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1341,(R u37 Z2284 37),(R u128 Z3315 128)⟩,⟨Z631,Z1592,(R u57 Z2493 57),Z3668⟩,⟨Z780,(R (R Z1844 u44 44) u164 164),(R u84 Z2686 84),Z3934⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4061,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4133,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,(R u26 Z1395 26),Z2342,Z3382⟩,⟨Z679,(R u128 Z1641 128),(R (R Z2565 u58 58) u178 178),Z3754⟩,⟨Z808,(R u101 Z1890 101),(R u101 Z2742 101),Z3954⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4079,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1205 u20 20) u22 22),Z2201,(R u57 Z3116 57)⟩,⟨⟨Z538,Z4152,Z538,Z538⟩,(R (R Z1497 u94 94) u125 125),(R u126 Z2371 126),Z3472⟩,⟨(R u7 Z716 7),Z1726,(R (R Z2616 u59 59) u179 179),Z3896⟩,⟨(R Z938 u20 20),(R u37 Z1913 37),(R u126 Z2796 126),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3979,(R u1 Z10 1),(R u1 Z10 1)⟩,Z961,(R u101 Z1937 101),Z2807⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1215 84),Z2219,(R Z3129 u62 62)⟩,⟨⟨Z547,Z4158,Z547,Z547⟩,(R u30 (R u26 Z1506 26) 30),Z2377,Z3501⟩,⟨(R Z728 u143 143),Z1732,Z2632,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4016 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1022 84) u92 92),Z2025,Z2857⟩,⟨⟨(R u65 Z424 65),Z4103,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),Z2263,(R u128 (R u126 Z3293 126) 128)⟩,⟨(R Z597 u92 92),Z1572,Z2444,Z3632⟩,⟨Z768,Z1813,Z2661,(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4050,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1123 u94 94),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R u26 Z456 26),Z4120,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1366 u59 59) u155 155),(R u101 Z2307 101),Z3322⟩,⟨(R Z647 u69 69),Z1603,(R u121 Z2516 121),Z3696⟩,⟨Z790,Z1864,Z2694,Z3943⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2144,(R u121 Z3029 121)⟩,⟨⟨Z505,Z4139,Z505,Z505⟩,(R u26 Z1406 26),Z2356,Z3390⟩,⟨Z696,(R u37 (R u1 Z1666 1) 37),Z2586,Z3810⟩,⟨(R Z833 u145 145),(R u101 Z1898 101),Z2765,(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4003 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1000 84),(R u101 Z1941 101),Z2813⟩,⟨⟨(R u71 Z369 71),Z4089,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,Z2250,Z3225⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4164,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1554,(R Z2404 u43 43),Z3521⟩,⟨(R u71 Z740 71),Z1749,Z2644,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1047 u5 5) u22 22),Z2030,Z2869⟩,⟨⟨(R u65 Z431 65),Z4107,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1274 121),Z2268,(R u128 (R u126 Z3301 126) 128)⟩,⟨(R Z620 u5 5),Z1582,(R (R Z2459 u64 64) u176 176),Z3645⟩,⟨Z773,Z1819,Z2676,Z3927⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4054,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z467,Z4124,Z467,Z467⟩,Z1385,(R u101 Z2320 101),Z3327⟩,⟨Z656,(R u30 Z1607 30),Z2541,Z3743⟩,⟨Z797,Z1868,(R u37 Z2712 37),Z3947⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4071 u43 43),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),Z2158,(R u121 Z3039 121)⟩,⟨⟨Z522,(R Z4143 u43 43),Z522,Z522⟩,Z1447,Z2362,Z3430⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3825⟩,⟨(R (R Z887 u20 20) u22 22),Z1905,Z2783,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4007 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1008 84),(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u1 Z389 1),Z4093,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1227 84),Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z579,Z1560,Z2421,Z3551⟩,⟨(R u71 Z748 71),(R Z1760 u66 66),Z2648,Z3914⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,(R (R Z1072 u69 69) u81 81),Z2054,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z444,Z4111,Z444,Z444⟩,(R u30 (R u26 Z1294 26) 30),Z2275,(R u128 (R u126 Z3305 126) 128)⟩,⟨Z626,Z1586,(R u128 Z2480 128),Z3663⟩,⟨Z777,(R (R Z1840 u44 44) u164 164),(R u84 Z2682 84),Z3931⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4058,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1137 7),Z2124,(R u121 Z2938 121)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4130,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,(R Z1391 u92 92),Z2333,Z3353⟩,⟨(R u30 Z668 30),(R u30 Z1617 30),Z2560,Z3750⟩,⟨Z802,(R u37 Z1876 37),(R u101 Z2729 101),Z3951⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4075,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R Z2167 u122 122),Z3052⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R Z1473 u157 157),Z2368,Z3449⟩,⟨(R u7 Z710 7),Z1712,Z2601,Z3869⟩,⟨Z928,(R u37 Z1909 37),(R u126 Z2793 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4011 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨(R u65 Z415 65),Z4097,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2258,(R u128 Z3246 128)⟩,⟨(R Z593 u92 92),Z1566,Z2433,Z3603⟩,⟨Z759,Z1765,Z2653,Z3919⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4045,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1109,(R u57 Z2070 57),(R u128 Z2894 128)⟩,⟨⟨(R u26 Z452 26),(R Z4116 u43 43),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1358,(R u37 Z2290 37),Z3317⟩,⟨Z632,Z1594,(R u57 Z2497 57),Z3670⟩,⟨Z782,Z1846,(R u84 Z2688 84),Z3937⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4062,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,(R u26 Z1397 26),Z2344,Z3384⟩,⟨Z682,(R u128 Z1642 128),(R (R Z2567 u58 58) u178 178),Z3755⟩,⟨Z809,(R u101 Z1891 101),(R u101 Z2745 101),Z3955⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4080,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1209 84),Z2202,(R u57 Z3117 57)⟩,⟨⟨Z540,Z4153,Z540,Z540⟩,(R (R Z1498 u94 94) u125 125),(R u126 Z2372 126),Z3475⟩,⟨(R u7 Z720 7),Z1727,(R (R Z2618 u59 59) u179 179),Z3897⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),(R u126 Z2797 126),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4000 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z969 u81 81),(R u101 Z1938 101),Z2808⟩,⟨⟨(R u71 Z366 71),Z4086,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1219 84),Z2220,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,(R u30 (R u26 Z1512 26) 30),Z2382,Z3505⟩,⟨(R u71 Z733 71),Z1734,Z2641,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z2026,Z2859⟩,⟨⟨(R u65 Z427 65),Z4104,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1251 57),Z2264,(R u128 (R u126 Z3294 126) 128)⟩,⟨(R Z598 u92 92),Z1574,Z2450,Z3633⟩,⟨Z769,Z1814,Z2664,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R u26 Z457 26),Z4121,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1378,(R u101 Z2311 101),Z3323⟩,⟨(R Z651 u69 69),Z1604,(R u121 Z2519 121),Z3701⟩,⟨Z791,Z1865,Z2700,Z3944⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2148,(R u121 Z3036 121)⟩,⟨⟨(R Z515 u43 43),(R Z4140 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u26 Z1407 26),(R u126 Z2358 126),Z3424⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3820⟩,⟨Z864,(R u101 Z1899 101),(R (R Z2778 u22 22) u62 62),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4004 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1002 84),Z1958,Z2815⟩,⟨⟨(R u71 Z370 71),Z4090,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,Z2251,Z3227⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4166,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,Z1557,(R Z2408 u43 43),Z3524⟩,⟨(R u71 Z742 71),Z1750,Z2645,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4038,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2031,Z2875⟩,⟨⟨Z436,Z4108,Z436,Z436⟩,(R u121 Z1277 121),Z2269,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R Z621 u5 5),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨Z774,Z1822,(R u84 Z2677 84),Z3928⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4055,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,(R Z1388 u92 92),(R Z2325 u125 125),Z3328⟩,⟨(R u30 Z658 30),(R u30 Z1608 30),Z2548,Z3745⟩,⟨Z798,Z1869,(R u37 Z2714 37),Z3948⟩⟩,⟨⟨⟨Z334,Z4072,Z334,Z334⟩,(R u71 Z1175 71),Z2161,(R u121 Z3040 121)⟩,⟨⟨Z523,(R Z4144 u43 43),Z523,Z523⟩,(R u30 Z1449 30),(R u126 Z2365 126),Z3443⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3854⟩,⟨(R u84 Z903 84),(R u37 Z1906 37),(R u126 Z2784 126),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4008 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1012 84),(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨(R u1 Z392 1),Z4094,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1232,Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z581,Z1562,Z2424,Z3599⟩,⟨(R u71 Z749 71),(R Z1761 u66 66),Z2649,Z3915⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4042 u43 43),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1075 u69 69) u81 81),Z2056,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u26 Z446 26),Z4113,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2276,(R u128 (R u126 Z3306 126) 128)⟩,⟨Z628,Z1590,Z2488,Z3665⟩,⟨Z778,(R (R Z1842 u44 44) u164 164),(R u84 Z2683 84),Z3932⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),Z2126,(R u121 Z2942 121)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4131,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,(R Z1392 u92 92),Z2336,Z3359⟩,⟨(R u30 Z671 30),(R u30 Z1620 30),(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),(R Z3952 u43 43)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4076,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,(R Z2168 u122 122),(R u128 Z3095 128)⟩,⟨⟨Z531,Z4149,Z531,Z531⟩,(R (R Z1495 u94 94) u125 125),(R u126 Z2369 126),Z3469⟩,⟨(R u7 Z713 7),Z1723,Z2613,Z3870⟩,⟨Z932,(R u37 Z1910 37),(R u126 Z2794 126),Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4012 u22 22),Z88,Z88⟩,(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),Z2850⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2259,(R Z3263 u125 125)⟩,⟨Z594,Z1568,Z2435,Z3604⟩,⟨Z762,(R Z1787 u43 43),Z2655,Z3920⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4046,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1112,(R u57 Z2074 57),(R u128 Z2896 128)⟩,⟨⟨Z453,(R Z4117 u43 43),Z453,Z453⟩,(R (R Z1363 u59 59) u155 155),(R u37 Z2291 37),Z3318⟩,⟨Z635,Z1595,(R u57 Z2499 57),Z3689⟩,⟨Z785,Z1852,(R u84 Z2689 84),Z3938⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨Z494,Z4135,Z494,Z494⟩,(R u26 Z1398 26),Z2347,Z3385⟩,⟨Z687,(R u128 Z1652 128),Z2568,Z3756⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R Z2748 u125 125),Z3956⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4082,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1210,Z2205,(R u57 Z3118 57)⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,(R Z1499 u125 125),Z2373,Z3488⟩,⟨(R u7 Z722 7),Z1728,(R (R Z2619 u59 59) u179 179),Z3898⟩,⟨(R u84 Z948 84),(R u101 Z1934 101),(R u126 Z2799 126),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
