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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107233392) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 745549) (lf 16040960235)) (node (node (lf 5436088337) (lf 131953610063926) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 745555) (lf 8892402629997261095088)) (node (node (lf 819742003801809030) (lf 16107823216) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524816023607) (lf 53332555767885) (lf 16712081601)) (node (lf 4228112407) (lf 4362592289) (lf 486445941139456068) (lf 3227975))) (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (lf 15637717129) (lf 6241787981) (lf 15906726117)) (node (node (lf 3025491222364862709779) (lf 12885450816) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686289) (lf 121510599237843) (lf 16712130791)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816283967642) (lf 15101304989) (lf 3227913)) (node (lf 35736342749209) (lf 1728707) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 13490069641) (lf 123155772080156) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 663631) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 6308905030) (lf 13946306040904549089338)) (node (lf 120409073885339) (lf 69823350956079) (lf 1008928926708908190) (lf 3195163)) (node (lf 106113677910173) (lf 125908377247941) (lf 57731273498697) (lf 3219847))) (node (node (node (lf 1187975) (lf 125355869110316) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 62128917192721) (lf 62129856946281)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 252231819058266134) (lf 1117015867454455960) (lf 17114587327)) (node (lf 121506572230805) (lf 106115691372719) (lf 8302034753247350751392) (lf 3309873)) (node (lf 6644080675) (lf 360328107062231048) (lf 15638257865) (lf 1105987)))) (node (node (node (node (lf 548899) (lf 17046757502) (lf 548899) (lf 548899)) (lf 15503581351) (lf 1695949) (lf 15772442795)) (node (node (lf 10805715085) (lf 12482797626) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 14295916691) (lf 811091)) (node (node (lf 252219172996694036) (lf 17047347326) (lf 252219172996694036) (lf 252219172996694036)) (lf 8120639513) (lf 12839366271999406604316) (lf 3162371)) (node (lf 10805829787) (lf 292768064398032928) (lf 486445941139210276) (lf 3195211))) (node (node (node (lf 1122439) (lf 136349643374616) (lf 1122439) (lf 1122439)) (lf 127554490237064) (lf 5167947789) (lf 132507057823917)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 16174817457) (lf 121510599237829) (lf 16577781943)) (node (node (lf 972865490711117960) (lf 131956831289446) (lf 972865490711117960) (lf 972865490711117960)) (lf 483373) (lf 14832738461) (lf 3326221)) (node (lf 35736342732825) (lf 55530505183301) (lf 495453140528185382) (lf 3195235))) (node (node (node (lf 9887797121270329483268) (lf 136349911810076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3984712917445207425036) (lf 1712335) (lf 69826438291503)) (node (node (lf 1946329093) (lf 15301640259) (lf 1946329093) (lf 1946329093)) (lf 3825623061) (lf 123709622493385) (lf 69827243663455)) (node (lf 981871590655615122) (lf 69823216705591) (lf 53332690051153) (lf 3211553)) (node (lf 88521223381137) (lf 1630279) (lf 66528037642341) (lf 10201653272))) (node (node (node (lf 1433735) (lf 139649520484396) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 132505178579145) (lf 62129856913457)) (node (node (lf 30238650343447) (lf 131954818023496) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 8255168603) (lf 2089185)) (node (lf 121506572181645) (lf 105015911309471) (lf 6778806307) (lf 3277117)) (node (lf 1351717) (lf 119310502125765) (lf 15638241481) (lf 1695751)))) (node (node (node (node (lf 13020315782) (lf 102264782405656) (lf 13020315782) (lf 13020315782)) (lf 11879637157) (lf 1794255) (lf 62129722712109)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681342992) (lf 51132995625029) (lf 2023651)) (node (node (lf 88520954929301) (lf 131955623329876) (lf 88520954929301) (lf 88520954929301)) (lf 4228341787) (lf 123709890977949) (lf 3252619)) (node (lf 10671579287) (lf 106115624206496) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 15906513101) (lf 15906676941)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 450611) (lf 990910679573217428) (lf 16712130777)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 368669) (lf 69825498701915) (lf 3260687)) (node (lf 35736342700049) (lf 55530236715013) (lf 9076870068535266394278) (lf 3195245))) (node (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 1712209) (lf 132507192090855)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 466965) (lf 119311307448473) (lf 69827176546398)) (node (lf 1946378261) (lf 69823216672799) (lf 53332622934096) (lf 3211559)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 13282160193960349040712) (lf 11543830572))) (node (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 132505178546321) (lf 508967238281003056)) (node (node (lf 3691175955) (lf 14228774996) (lf 3691175955) (lf 3691175955)) (lf 1107989974220161190) (lf 14832853147) (lf 17114734817)) (node (lf 990878240020267148) (lf 140200551833775) (lf 15504023779) (lf 3277119)) (node (lf 6778363941) (lf 128107668971721) (lf 9150666052579048063176) (lf 14228185172)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 15637815463) (lf 1925339) (lf 62129722466349)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 50583239802900) (lf 1859763)) (node (node (lf 119307817394327) (lf 126458870415456) (lf 119307817394327) (lf 119307817394327)) (lf 4501284809600976371738) (lf 15101305045) (lf 3326211)) (node (lf 14966841503) (lf 680003) (lf 1062977070777794724) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 109961632350236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816082665643) (lf 15906611405) (lf 1957999)) (node (node (lf 1946329107) (lf 13423370312) (lf 1946329107) (lf 1946329107)) (lf 3959873587) (lf 6376022087) (lf 8523833435)) (node (lf 102815008792731) (lf 69823350956091) (lf 8523604059) (lf 3211543)) (node (lf 87045020344130017658339344) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 385041) (lf 11543371820) (lf 385041) (lf 385041)) (lf 1062946280693907620) (lf 53331750395921) (lf 8855513644349823500462)) (node (node (lf 85772108734610) (lf 17046683715) (lf 85772108734610) (lf 85772108734610)) (lf 34638307680279) (lf 136904298930329) (lf 17114783967)) (node (lf 6241361941) (lf 106115691405495) (lf 15101321433) (lf 3195179)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 15638257893) (lf 12483354682))) (node (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 1728595) (lf 16175194349)) (node (node (lf 100615582834835) (lf 15302516836) (lf 100615582834835) (lf 100615582834835)) (lf 9076653868811560468630) (lf 1810525) (lf 2040001)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 1876069) (lf 3195205)) (node (lf 15302230181) (lf 8560226109437932765320) (lf 7449960547) (lf 15301927012))))) (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (lf 10846928735012479320070) (lf 876621) (lf 15906726115)) (node (node (lf 5436219409) (lf 136351656640566) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 679955) (lf 1007715)) (node (node (lf 819742003734659206) (lf 16643981391) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279136281) (lf 53332555767837) (lf 16711950529)) (node (lf 6375596055) (lf 35738356162593) (lf 486445941139456036) (lf 3293511))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 96768164659336) (lf 7315529805) (lf 130307900350637)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 119311307530437) (lf 16712130743)) (node (node (lf 972865490711134356) (lf 131956697071716) (lf 972865490711134356) (lf 972865490711134356)) (lf 855786745484361882) (lf 14832804045) (lf 3326217)) (node (lf 53328528793625) (lf 1859779) (lf 495453140528414790) (lf 3342685))) (node (node (node (lf 13490135177) (lf 125354795368476) (lf 13490135177) (lf 13490135177)) (lf 3288703013) (lf 647239) (lf 62129856897071)) (node (node (lf 1677893637) (lf 14228676692) (lf 1677893637) (lf 1677893637)) (lf 12550856883) (lf 6308904982) (lf 1941725)) (node (lf 102815008776339) (lf 69823350956063) (lf 1144037465621381278) (lf 3244315)) (node (lf 123705863954589) (lf 954875284611965122) (lf 66528037642343) (lf 3277179))) (node (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 17044108140563) (lf 123158724870216) (lf 17044108140563) (lf 17044108140563)) (lf 279253966913847318) (lf 1794139) (lf 1148553160883421374)) (node (lf 121506572230797) (lf 106115691372703) (lf 1859683) (lf 3326257)) (node (lf 6644097059) (lf 468414498119122952) (lf 132506789388489) (lf 1597575)))) (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503646887) (lf 1679555) (lf 1071986469458690218)) (node (node (lf 11879456909) (lf 13087752250) (lf 11879456909) (lf 11879456909)) (lf 62126769446957) (lf 14698569875) (lf 811059)) (node (node (lf 252215324504653832) (lf 123159530176596) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524816023577) (lf 12839352759550854397980) (lf 3187075)) (node (lf 10805829783) (lf 12953575601) (lf 130307497681093) (lf 3244363))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 127555161342088) (lf 7315628109) (lf 16175177933)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (lf 16174686353) (lf 121510599237781) (lf 1144050661371723958)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 483357) (lf 8265136760400524181660) (lf 3162383)) (node (lf 53328528777241) (lf 42336097181701) (lf 495452590436827174) (lf 3211625))) (node (node (node (lf 9887797121271134789636) (lf 139648446742556) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 130304007577771) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 5704491029) (lf 15302418532) (lf 5704491029) (lf 5704491029)) (lf 417829) (lf 136904298930389) (lf 69827243663423)) (node (lf 981886983952621714) (lf 69823216705583) (lf 53332690051105) (lf 3277089)) (node (lf 106113677893785) (lf 6912811079) (lf 62129454227529) (lf 10469212167))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 114912724066449) (lf 62129856716849)) (node (node (lf 2080579607) (lf 136352864600136) (lf 2080579607) (lf 2080579607)) (lf 135802505322663) (lf 6376087579) (lf 2089153)) (node (lf 720662262378037388) (lf 140200551866551) (lf 7181492323) (lf 3309885)) (node (lf 3020202019) (lf 128107668906183) (lf 16712081641) (lf 1105999)))) (node (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (lf 11208532105) (lf 1925327) (lf 59930565189677)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 11216124826914795126800) (lf 46734814781461) (lf 2023635)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 8254906427) (lf 14832853205) (lf 3260675)) (node (lf 12819095707) (lf 1597507) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 14832738501) (lf 15906676909)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 483379) (lf 972894631594852500) (lf 16712016089)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1423172670513840156) (lf 8523620447) (lf 3293455)) (node (lf 53328528744465) (lf 55531042086981) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 112160656195725) (lf 11543273516) (lf 112160656195725) (lf 112160656195725)) (lf 130304007577741) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 303125) (lf 136903762026649) (lf 69827176546366)) (node (lf 6241361947) (lf 96111964126363120197550110) (lf 53332622934048) (lf 3227943)) (node (lf 106113677861009) (lf 1035941177349128326) (lf 132506789404901) (lf 12214255623))) (node (node (node (lf 1140957193) (lf 109963377180726) (lf 1140957193) (lf 1140957193)) (lf 11879702695) (lf 8855446076609906966728) (lf 508967238280806448)) (node (node (lf 3691241495) (lf 15033172047) (lf 3691241495) (lf 3691241495)) (lf 1107989974220161174) (lf 14967070875) (lf 17114734785)) (node (lf 990879889489035404) (lf 140200551833759) (lf 15772459235) (lf 3326271)) (node (lf 6778298373) (lf 128107668906121) (lf 1925227) (lf 15033171975)))) (node (node (node (node (lf 4630683653) (lf 10201194520) (lf 4630683653) (lf 4630683653)) (lf 15637733513) (lf 1053962173398220994) (lf 13429734148749317144652)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 46734747664404) (lf 1728691)) (node (node (lf 119307280507017) (lf 131956428636256) (lf 119307280507017) (lf 119307280507017)) (lf 104466155454634) (lf 123709890928797) (lf 3350935)) (node (lf 1318945) (lf 811075) (lf 1892455) (lf 3178845))) (node (node (node (lf 9740205143286557491204) (lf 10469629980) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 129205167038635) (lf 14832738445) (lf 62129856929895)) (node (node (lf 46731190509587) (lf 1695811) (lf 46731190509587) (lf 46731190509587)) (lf 3691405347) (lf 6376022039) (lf 8523833403)) (node (lf 120407194837147) (lf 35738356211759) (lf 8523603999) (lf 3227927)) (node (lf 87046200935750735069642768) (lf 117111747322053) (lf 1908841) (lf 3342703))) (node (node (node (lf 253959) (lf 13892943916) (lf 253959) (lf 253959)) (lf 8707655931444491223180) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 116558434312338) (lf 17047249022) (lf 116558434312338) (lf 116558434312338)) (lf 34638307581975) (lf 136903761928345) (lf 17114783935)) (node (lf 3394345040695296950284) (lf 106115691405487) (lf 15101305041) (lf 3244331)) (node (lf 8265006124671624773776) (lf 57729796874311) (lf 16175145191) (lf 12885426183))) (node (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 696403) (lf 16175194289)) (node (node (lf 100615985504407) (lf 15435874383) (lf 100615985504407) (lf 100615985504407)) (lf 4362543159) (lf 53332555817045) (lf 1974497)) (node (lf 6375612447) (lf 1581121) (lf 59930162520133) (lf 3227973)) (node (lf 1368103) (lf 8560262138234951729288) (lf 8255299691) (lf 15435874311))))) (node (node (node (node (node (lf 286727) (lf 16644104312) (lf 286727) (lf 286727)) (lf 10847144907794593103878) (lf 876635) (lf 15906726059)) (node (node (lf 2951695242168969035784) (lf 139650191573046) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450033) (lf 6107586579) (lf 1007699)) (node (node (lf 1253401) (lf 16644694136) (lf 1253401) (lf 1253401)) (lf 4362543129) (lf 53332555702301) (lf 16175079617)) (node (lf 6375858207) (lf 4362543153) (lf 468429893160960036) (lf 3342663))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 127555161342116) (lf 5436448781) (lf 15906726061)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 121510330785989) (lf 17114783975)) (node (node (lf 972861642219094152) (lf 136354743648356) (lf 972861642219094152) (lf 972861642219094152)) (lf 532539) (lf 121510330736797) (lf 3178765)) (node (lf 53330676293663) (lf 1613893) (lf 495453140528414758) (lf 3211615))) (node (node (node (lf 900803498022609030) (lf 126454307012636) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315267629) (lf 778319) (lf 69826572574767)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 5503500310) (lf 1933532)) (node (lf 120407194820755) (lf 34638576148527) (lf 1144036915530023070) (lf 3277083)) (node (lf 106113677910169) (lf 1026932878649893058) (lf 62129454243913) (lf 3309947))) (node (node (node (lf 1433745) (lf 131952938975276) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 279253416822489110) (lf 6376104027) (lf 2089209)) (node (lf 121506840682645) (lf 140200686117047) (lf 6913040483) (lf 3178813)) (node (lf 6644129827) (lf 468418346611163144) (lf 16175145189) (lf 13422362631)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 1794253) (lf 1941613)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 62125695672337) (lf 981901281160872082) (lf 679987)) (node (node (lf 252219172996694024) (lf 125358553464916) (lf 252219172996694024) (lf 252219172996694024)) (lf 1531963) (lf 123709890978005) (lf 3195139)) (node (lf 12819112095) (lf 12953575585) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (lf 127555161325704) (lf 14027432133) (lf 16175177901)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 119311307415701) (lf 2039929)) (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 532525) (lf 1826911) (lf 3211535)) (node (lf 53328528777233) (lf 55531042054213) (lf 131407143526599) (lf 3228009))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 5704425477) (lf 15435874371) (lf 5704425477) (lf 5704425477)) (lf 417813) (lf 123709622493337) (lf 69827243532351)) (node (lf 1286173) (lf 69823216705567) (lf 53332689952801) (lf 3326241)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 66527500738633) (lf 10470088732))) (node (node (node (lf 1695919) (lf 105565330604086) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 3691192343) (lf 139651399532616) (lf 3691192343) (lf 3691192343)) (lf 135801968320663) (lf 4501428942933745877018) (lf 17114800369)) (node (lf 990879889489084564) (lf 140200551866543) (lf 6913024035) (lf 3326269)) (node (lf 6778298403) (lf 119310502125705) (lf 16175145161) (lf 1695879)))) (node (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 15637733541) (lf 1794243) (lf 62129722662989)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 11216124835161333678096) (lf 51132995510293) (lf 2023603)) (node (node (lf 119307280507029) (lf 139652204838996) (lf 119307280507029) (lf 119307280507029)) (lf 8254873643) (lf 121510733455517) (lf 3285391)) (node (lf 14966579355) (lf 565315) (lf 1044961022799544484) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609451) (lf 15906480325) (lf 15906480301)) (node (node (lf 1677893651) (lf 136352327729216) (lf 1677893651) (lf 1677893651)) (lf 417827) (lf 990909030104334484) (lf 136905708339416)) (node (lf 10404369013426501148690) (lf 1564735) (lf 6510338079) (lf 3326223)) (node (lf 53330676293657) (lf 55531042021381) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 112161729937549) (lf 13087637548) (lf 112161729937549) (lf 112161729937549)) (lf 130303739076749) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 117108525670547) (lf 16643981379) (lf 117108525670547) (lf 117108525670547)) (lf 30789681315860) (lf 136904298930377) (lf 69827176415294)) (node (lf 2214830101) (lf 96114251527134608856825886) (lf 53332622835744) (lf 3309863)) (node (lf 123705863905425) (lf 1646665) (lf 136904835916005) (lf 12214919222))) (node (node (node (lf 2214731789) (lf 12214460470) (lf 2214731789) (lf 2214731789)) (lf 12819243183) (lf 8855378520966094717072) (lf 508967238012370992)) (node (node (lf 84022336846697872777953286) (lf 15034081376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107986125593821334) (lf 14698569883) (lf 2040049)) (node (lf 1302559) (lf 9371810785588751483038) (lf 15772475619) (lf 3350935)) (node (lf 10773348923200854310916) (lf 8560262142083443769540) (lf 7449976939) (lf 15033491552)))) (node (node (node (node (lf 4630814725) (lf 13892780056) (lf 4630814725) (lf 4630814725)) (lf 11879620745) (lf 1679437) (lf 16175177963)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 414377900465750036) (lf 135255098540210)) (node (node (lf 119307280490633) (lf 136354475212896) (lf 119307280490633) (lf 119307280490633)) (lf 104466155454618) (lf 15101305037) (lf 3178761)) (node (lf 18144022470681) (lf 1614019) (lf 57731273252903) (lf 3195229))) (node (node (node (lf 10268844169) (lf 13892812828) (lf 10268844169) (lf 10268844169)) (lf 128654538801323) (lf 15906480269) (lf 69826572574827)) (node (node (lf 5704425491) (lf 1597519) (lf 5704425491) (lf 5704425491)) (lf 3691405331) (lf 5570617367) (lf 8255266875)) (node (lf 102814874558611) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 87046201075363972919820304) (lf 125907840344261) (lf 62129454243941) (lf 3252619))) (node (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 53331750363153) (lf 9372026984762097385646)) (node (node (lf 116558702747794) (lf 13422420040) (lf 116558702747794) (lf 116558702747794)) (lf 279253966913945638) (lf 1117015867454554312) (lf 17114718431)) (node (lf 88521223397525) (lf 106115691405471) (lf 15101272225) (lf 3309867)) (node (lf 8265006124671624741008) (lf 44535120437257) (lf 136904835915977) (lf 12886007872))) (node (node (node (lf 5435957257) (lf 125356540198966) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 6107603027) (lf 16175177961)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 3825655833) (lf 53332555816989) (lf 1974465)) (node (lf 2080595991) (lf 4362592313) (lf 55531981545509) (lf 3162439)) (node (lf 30239724199971) (lf 8560262142083443769480) (lf 7449960491) (lf 15436144742))))) (node (node (node (node (node (lf 286739) (lf 17046683655) (lf 286739) (lf 286739)) (lf 12282355879) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 9731940489) (lf 105565599039546) (lf 9731940489) (lf 9731940489)) (lf 62125695688749) (lf 14698586323) (lf 1007667)) (node (node (lf 18143619751945) (lf 17046683727) (lf 18143619751945) (lf 18143619751945)) (lf 8120705081) (lf 51132995575837) (lf 1144050660901912768)) (node (lf 3468267126628559306774) (lf 4362477601) (lf 486444291670442020) (lf 3162443))) (node (node (node (lf 581639) (lf 131951596797976) (lf 581639) (lf 581639)) (lf 1044931881714614408) (lf 6241755205) (lf 16175177957)) (node (node (lf 12013707411) (lf 12885549120) (lf 12013707411) (lf 12013707411)) (lf 12953460881) (lf 121510330785941) (lf 17114783927)) (node (node (lf 972865490711134344) (lf 139653278580836) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362559517) (lf 14832803997) (lf 3244301)) (node (lf 18143888220177) (lf 46734412161093) (lf 468430992672604198) (lf 3318163))) (node (node (node (lf 9887797112474236461060) (lf 131951865233436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7315234853) (lf 909391) (lf 69826438324271)) (node (node (lf 5704458261) (lf 15033983072) (lf 5704458261) (lf 5704458261)) (lf 12550824083) (lf 6308806678) (lf 2089087)) (node (lf 120409073868947) (lf 34638576148511) (lf 1843297) (lf 3178785)) (node (lf 123705863954585) (lf 1026937276964839618) (lf 66527500755017) (lf 10200743943))) (node (node (node (lf 1302663) (lf 136350985551916) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 123709085556937) (lf 62129856913489)) (node (node (lf 1677910035) (lf 126457259802696) (lf 1677910035) (lf 1677910035)) (lf 105015642841255) (lf 8255152219) (lf 2089201)) (node (lf 121506840682637) (lf 105015911309487) (lf 7181475939) (lf 3244349)) (node (lf 3615787041520735256611) (lf 468418346611146760) (lf 16712016101) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 1035927981531652230) (lf 1925325) (lf 62129722712165)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 1744981) (lf 67076786634802)) (node (node (lf 252219172996677640) (lf 126458065109076) (lf 252219172996677640) (lf 252219172996677640)) (lf 4228341803) (lf 15101305051) (lf 3227907)) (node (lf 14966595743) (lf 12953460897) (lf 1062977070778040516) (lf 3293515))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 14832771277) (lf 132507057627309)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 990910679573217476) (lf 16712130793)) (node (node (lf 10404224882845128286226) (lf 136355548954736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 532509) (lf 6510338139) (lf 3244303)) (node (lf 53330676293661) (lf 46734143692805) (lf 9076870068535266394310) (lf 3178861))) (node (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 130303739125925) (lf 1958095) (lf 110621361574202983892762670)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 466981) (lf 136903762026697) (lf 69826438225983)) (node (lf 18143888236565) (lf 69823216672815) (lf 53332555735073) (lf 3178789)) (node (lf 106113677893777) (lf 927851487757353094) (lf 66528037642313) (lf 11543085063))) (node (node (node (lf 927837191354318982) (lf 12214362166) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 123709085524113) (lf 508967238281003088)) (node (node (lf 2080563219) (lf 14227767375) (lf 2080563219) (lf 2080563219)) (lf 855784546461073558) (lf 14967087323) (lf 17114800321)) (node (lf 990879889489084556) (lf 140200551866527) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 3020201989) (lf 128107668906181) (lf 16712016073) (lf 14227767303)))) (node (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 11879637129) (lf 1925315) (lf 62129722662957)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 11879702701) (lf 50583239802948) (lf 1859795)) (node (node (lf 88520954929289) (lf 125359358771296) (lf 88520954929289) (lf 88520954929289)) (lf 8254873627) (lf 14832853149) (lf 3293443)) (node (lf 12819095703) (lf 581699) (lf 1062975421309026468) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 13087506460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318601250) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 139650862661696) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 990910679573102740) (lf 8523833451)) (node (lf 87421711769747) (lf 35738356244535) (lf 69825498701855) (lf 3178773)) (node (lf 53330676293649) (lf 97926090784102505085681668) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 253969) (lf 109962706092076) (lf 253969) (lf 253969)) (lf 792728653582860428) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 123709622395033) (lf 69826371108926)) (node (lf 6241394717) (lf 96114251522628260181950494) (lf 53332488618016) (lf 3326247)) (node (lf 123708011454617) (lf 44535120453701) (lf 128108608659657) (lf 12482723847))) (node (node (node (lf 5435957261) (lf 13893025846) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 8855446076609906966672) (lf 508966138500743216)) (node (node (lf 87421443301523) (lf 15301640271) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220062870) (lf 999920078253867162) (lf 2040033)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 1053968771944571074) (lf 3178821)) (node (lf 15369347237) (lf 7969930299079227113608) (lf 8255283307) (lf 15301640199)))) (node (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 15637815461) (lf 5436448837) (lf 132507057873069)) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 50583239688212) (lf 17114800375)) (node (node (lf 720660063086346376) (lf 139653010145376) (lf 720660063086346376) (lf 720660063086346376)) (lf 104466155389082) (lf 123709890863261) (lf 3211529)) (node (lf 53328528793629) (lf 1630403) (lf 61029808365639) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 128655344124075) (lf 1695823) (lf 62129856929839)) (node (node (lf 1946361877) (lf 1695939) (lf 1946361877) (lf 1946361877)) (lf 3959840803) (lf 6375923735) (lf 8255135803)) (node (lf 120407060603027) (lf 69823350956087) (lf 140202699612319) (lf 3326231)) (node (lf 88521357631641) (lf 125908377215173) (lf 66527500755045) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 123156845821996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 62127843385361) (lf 1974385)) (node (node (lf 116558702772373) (lf 13893173320) (lf 116558702772373) (lf 116558702772373)) (lf 279253966913945622) (lf 1117015867454554264) (lf 17114718399)) (node (lf 121506840682651) (lf 140200686117051) (lf 15101206689) (lf 3178801)) (node (lf 2617548835) (lf 468418346611163204) (lf 16712016103) (lf 1597447))) (node (node (node (lf 3288604689) (lf 126456051843126) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 5704933395) (lf 16175177905)) (node (node (lf 711652314142883974) (lf 16107044943) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639543) (lf 51133398294557) (lf 1843393)) (node (lf 6375596059) (lf 4362592305) (lf 59930162274341) (lf 3211591)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 4501501009324950700074) (lf 16107044871))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf408f4b1782920c7258ac53b0a7225ea589c493092d1c6e203871b0e991d1e3a3805e962315441eb84c0961f017c0dc87478e561efc3a34b0d83ee16621bcc06500c60de2585c64111310d561aa87718ee2017a398c7b70e612c26278831c960f2254299889e92c311c44b04af3809a05aa1ffc2ff0612203a1e3caf3078e0ffa582c02b00521f3450e87c889271a2424985848b2707dc2b885929607113c22585b693bf0bcc17880fb13bd2c06070811e95ff170c2e788e695fb0cd457dc6390da52be6021812895ef0d8c1b0806e95eb00b401785b695e70e741cf83f4934f0a9c4d3437386e20dcc0374af1807a0262577c5730b212bb6161831c95d708641c84ae988f61312573c45b0ced2b963ec806e95c711ec53142c98d1a0b2424d4ae18c0e08f256fc04104552b76240852f09812b6e02681c902e52b663df870900151dee3de877a95af09943384ad585fe21b2569c0c7019606e2568c04304551c863de8720959f10ec0294acd875a249a565c4e1096d1e463c88406959313e4563c60d0d892b1615882e09587133c54f4ac1865a21a255fc693095d2af629384b09577144c27b4ab98a36132425b49af85ea0bcc13f89ae956f0c24063810e956b07a41114ab3875a126a558c4db0bde010c1fd4aaf8b8a0ebc55685a70b4607fc31d8952955b15ac2b6895295571a1424c4aa981d203944ac4aa785620b52552c3ad14f92a8e22d83e695430b543468498953f17bc35a4a9d81da0b7a54dc3cb0b4d2a66152829900dd253e148894f00bd2a5e0d58556952b0c1445b472d8e5a017a549c3cb152315942d14a8f80be1e4c3df872a951b18d452d4a8b84160bc2544c47b09312a1e2e98590950b0cd41794a838dee247a540c45b0aad1e2e3c5840694ff11ec24b4a7d8aca160253dc5ef14f3136c35a4a77875a172c2c44a75836a0422537c0cb14dd29ce2f788ec933326642c24a71875a2672537c50314db0eb424f4a6b874a127a534c0e105e5299e0e5817294cb0c9444f4a63818e126a530c32b113d297e21e817294bb045c111478d853e098238ac4070e2a1e3252dc05104c1097e11d825e92cf071c4b34a598bb2089252bc023004a0b82526c51314992956320867494a70b0c1ac831c94a313c40a44a4f80be0d5c3b8c7310f6e1dc239bc18f012601ba067c00b019e1c243df8736949b121c25a4a4b8ae20efc2eb8594949303ec0374a47890e12ba14ec29d00dd29162b9858e8f0f0e944ce470b8e161e1c2034a438c8214cc36b4a418aca160a51fc2df05ba03c410081ff12b128f63e0870c94770a3c51cc4610ced28de1e985e1079d28d618e84f30dc528ce300865b050609f418d4a3180f601e41c44a2f8bea17e42c04a2d88f6130a515c3e300fa0f7a514c1fb041624ac513c5650b49289634386d49447072c0e688ac94430a0413b822a943f0d2416f4a1d89ae27ea50dca0d13ee01ba506c2391419286614d8391142f09fc1154a15877e163a509c6410cdd284637c8812941f1e242034a0d86ce0c6a505c6e51055282617d89dd101d281e2f088b0940b1a9c1794a0390d60ca44264a0186da0dbc03749ff915e189c45949fd866a0c724fdc1cd024127e616189f782720da418e49f58e7e101c38dc71b0f2126d61ad89b493e714cc36a49f18312276618e8321031a27624f7c36b05e527b6103836705dd27ae37b88ac93d31a5c2584311862204ba4f3c32d064a213a4f2c6f91149278e1ac82f293c317bc4ee49df840e01ba4eec6a30d69276e15181f70459276613d806e93af0cb443349cb805e272a4eac5710b1d274e319859093a3189c2c849cf854608b24e6c9a907f60ff41de847693971ad44e4c6a107a5270e4e1899e938f1a442c849c5877e16524e1c3fd07f60eec23b49c185620bfc16a49bf8aca16fc2c249bd8dd620224ddc363072126e600889b7873a0e7c1fd49b586ba01ba4d6c207135a0d844d9c69505ed26c613a89af831a01ba4d6c36105dd26ae14d8207045526a6224844b07f9269e14d806e934b07e411649a386be0c724d0c4870961267e1fe83fb085a0f1a4c3c697130e12ca4cec47b0935266e19588868e831f043a049998d12126a4cbc997053e0a8c459499790a20aa4432499583ee17a4113499389a2034c09249918a06127a3acc7c10eb1263e14f82229187230c008498d88da0ff24c5c4db09a2244a4c4c7f111e201ba4c3c0d30021261624480b09117222c3ec801093071ba44564981832a05224bfc3490da925f6321863b12f7017c203872d0f821e224bcc2f105ea065c07f497789a61ad24bac50312e706bc2a949718ae217642d8496f8a66154a4b6c5270d8925ae243869c92d3034c24484b092cf0754037496580be00e439587bf0e39258e02682608e6b017c38d873492c3013404c495f874a126a4aec2ab007a08aa4adc48b0d392566005805f0e1a1f04396471180161c3e388870e92af0c9444649558766254e00584070e1e1ef43c5471980161c6c38c495180be0a4c4a7c72b0f7e1d7a4a6c1d1038601ba4a5c5db041608aa20bc4170021252607684c4928f080432185a4928b03cc29a833d1287130c34682de9283115c2828556927f13f42978552927b21fc2e1888092770efc2574939927224842e18922927317242df8928926f21f42e48880926b1f543ee83011009) (ReplayFast.packedGroup 6 0x1b9c48d4be18882111c33a4bdf8842107c24f4bdd8c66248a3b5c3a107461a72005c00b0ed52f6e3c8870b0e321ddc5ecc2bf141e0ee25ebc441088a15525eac9070dd6229a5e9c4570a0215425e8c499084e126a5e7c7150f4214223cdcbb70e561e6c23d899d0932109c2844bcd8e1a1d425e5c6ff0dfa246a5e4c15709312f1e1cc839509352f1647986fb11fd2f0e5e088b70dce22ca5e0c6eb0dfa24c25dfc869124e2ef631986c497771aec5d78b8f02112ee60d0818302112ede23e84e509312ed623e84fb176714c42764b8f8d76060c5c74bb18e561cb43bb870d08fe126424d842707712ebe0bc817b0da906f63a381bc975b111c22286d097570e641cd868e975318f43684ba78d7614dc5c74b6d8cee19c422b8b6c974b1aec1a586450da52e8e5ca858907661e725d0c6390b612e7e30a878a973b0ce436a4b9b8d762e625c5cb8b08c92e6632086d0972f155433586d6972b183c2b38582972711f427d8498972318f43078670971f0d3436a4b8d877a175c2c74b8b8e7e1e625c4c6210d8922e645488b8970f1a7c3518884970b008c010810a97070f2431c85ae97030d041a1871696ff1aec19c89f296fb180432c4b7b85e20bd40cb80a301fd06a60da81a910812de643b800f0fbd2dde060850309312dd635d89f296e70fa42c74b718d762daa140c5af0b6a0a0432d4b6f89f614043c84b6d8c7a1e725b5c6410da52da638b878107992d9e298853712f52d9642d88650c562d5a5b1c00f0f7d2d8623f849896bf1be45aec6e5116d2d6e30b8a7696b3017c3dc864a8ebb115c4bd423380161d741194b57801e1eda5aac00f111513ae00787c0826313ac0984b53801e1fc24f5c6f913d52d462ca8591086a0f0a5a7c1910152040a5a6c6550aea182a5a5c3930f4e256258ec2a1052e2c725a4c0d301f2273408f8b33007a01ba5a3c359168b0a7c1c84b43858e2c7c0074b418ae61a7259fc2c708292cf60a08a5296770ad415b8710967310dc25a4b37887210d425a4b35919e0c724e5c2c306d60c6a14cc299054a272a557c5670d1d28de34a831c941f15a434749f1858e26124e6c2c7091203dc0a180b0939726d40378139063d2726081811e936f1a6c25a48db85620b7a46bc2b105b9234e16383208b6716cc34885b6919f051c20a48cb91e208ec463c00f0f99230e34d88bf873a12d245ec8a9047622e600787c4914727344db487180ce27c242ac44b139500464008010906f1fd442a48178f92205a3f8c805106d1f7e3ea87de8f8b1f743e247cd8fe2230a3e1c7fd0f851f063e687c08f7f1fe43df47bd90121ef23dbc7d10f6d1ec63f387b08fdb112c51b441b8fda106a3d3c7eb0f4d1dd600f8774873f00bc1cf43938fc20e4a33cc2830cf11f8e22589c8841f00b410743d388960f4a1e7c44b079d0f4622583d08f5b1fb43d643cd88860e5c1e6441b8fc6106a007c00f08350046469801090ab231c0084817902e004241bc8d700211f7e43880108f8b228c00847c3919e00423e0c83700211efe46580108f7b236c00847b790aa00423d8c8b900211eb645f80108f4f22f400847758fbe004220ac41500210e7e1cf801087270e4c00843a187420042205c40b00210e761ce801087470e8c00847738eea1dca3b6c7750ed91d8e3ba87628eaf1dd43ab474d8eea1d3239fc7750e7d1ca63ba87288e471dd439144078f4e101a02fc7a700bd002e3d3800a8f071e9c3c147138f6e1c4a3d4c7bd0f591d4e3de87528e771ef439d47818f7a1e022b7c7c10add1e763e08a0e8e1b1f04386478f8f821ec23bec7c10f391de63e087788e571efc39547338f7e1df2360c7c50d811cbe3e186c08adf1ea42b744078f1e101a02fc73300bd1cae395805e8e2f1cbc02f400b8e2e002a389c713001519e636f86010cf2196a4e1c3a7155d26de4db89c29553008c5544a1b8586286a3c4c4470f112ab61cd8aac9467113c51949f180d627c24c3c3a3130d267e4db899e92cb00844b249cb873e272a2c9c5d90b252aee2438aba84bf189412f4a418b7e290251bc39f146d28361618a0c96670b0c4f64a1f8572287a4edc5e513b5080e012820281eb008c07a4205804a08122b7c39b0add1936223864c88cb110423243b9872a0ee2325c4470c95193e223864e8a7b111429e43b7872a0eda01cc021007100ee010803a806f008401b43cd804e0f32231c44108c52cc61b58b288e6f113439b49c9873e27221e1c39d07850116014804488eb112423a4477889211da239c44908e503fe01580fe820700ac081410180560402107c279041d19662278658965f00b4107448d874212321e2c39d0789196e227865a8cbb113c32e4577874615da2a2c44d0a89150622685408a8711342a143d3873e0f4a1e7c39f079d0f461cf83d095c309f45704b2d8c82289a595c8990b8e223251ec47b01da130a398c73100bd1ce60058a3d0e712ca635386e28ee31dc41a94b278d22165a4d8c5710b211c36386800a8e9f14b43714093812626c2384c043114907d600581f50e121efc3a749618b061a2c16a4743807e2582387c2a100dd04c6098800b0e1e1d0a592c46f0ac11e26203864b0f121f043d94b23805600b440486a705f12c76572806f05862c72572c89115c92c861618b1f84760c6a58ec02b005a0bba58dc0c7154118a631485989633)) (q (ReplayFast.packedGroup 6 0x2c1c2a98551098206dc23283cd0e661e4a61ec21307f11f6607b8a55113a1f6444d85cf0b86223444c89e70c6607dc60b47d98c4e224419789e7106207dc1518a5b13a21b142b98c7681ef295444e888701ee22642e18cfa81ef221c07b81fb0412082c43588d7066a30f444b87d903ee08444278391066220c40e081cf15c91f662b885bb14aa22742c88c670b2a18cc3188c6b14960e94427889311160cc424588310a2e04fc37f86eb09ee150c4ce806303821f6261ec88714aa33f444e40f7910e33e44278331106203dc2dd8a55113a1bf444d85cf0b92223444b85711496305c2ca88930c621b0c1d2822504522674047838f0fb302cc61e40f78b76295444e88910fb207a437f86eb0dfa225444f889b0b9e2234583888b19fe08ac14d82a7071e0e2c0378d0110d6270467480b3102203dc08f4d018d5203f417b4cff91221f640218041102233a443586a915ee0b141784ce981da33a434284c299f3221c52a889d19f207dc44b8cfd8b9233ee37e889a99f3221c14f85bb0449056e0e0806e826b04d40ad4cf780f601f433b4cf58a522d52679c07d00f21552678cc2f098133be09d84f699db01041fc4ceb8c7a19ca674c4c3098e311434683c90c720b840fd85a10b6622623d2c3cb098d14f63d2853c99cf03b41e584c50d1a0b82672c5630b01338e07683cb15d133860fd88d699bf035c25b4cdd9976226a66dc6411135336634984b299af02743864cd58d42175435a4cd38336047a668c5350a5e25ea667c0e105e9333659d868e999714e45cc4cc984162262663c6450c7a25ea662c45b0b8a284a11fc2570c0a08fa2dbc5df0b6d330e0fd85a899831a8c26c8ca0997f027407a4cbd8b8a0f2c1f24cbb8b7a19045484b2d8b7a2cb2549c641152532e62f386b4996f0f3456e4cb5874a1602659c32d109d32c62a68674995f2dac34185a2995b19ac3ae86b70da532ae1c486d713e606940db86450c7a1ae44bd8b6d0eba10ac2a84ca985e20cd436b4ca78786163a652c1f114ed328e3958725008d32862ef86b4993f223464ec45b0aa931d6147838894ab295437b86f9110e1bd4372889f113622543eb8889111e31d464e81a5036a06dc40884db09a62234449845b17a6327c3968ca119461e7264fc341193d328e27d855099431adc31e8c44993b155422d888d099e224c26d881108ae11843eb8889111e327451680eb19420f343208a43188a0d0464ac6b7192932863c287810e6a2e0464fc6450dad32762678893193711ec2604c97944a0b72643c22b045a07ec10581f7192e226263ac6f70dca2c1a638c34118df0a241c44a558dee1be444386f50dca321c35a8a5518dd2e7e3078b9e94ab1b9437b86f9110e1bd464386b518e21b9444f86f9110e295437b86f5190e1ad444d8895160e31d264bca27112d31d6320845b06820d0c2dd87d71112223c36886b70d72326c4bd8c9718e9326e0db855494ab1b9437b86f9110e1bd464386b50b76227c44d88950fae222444785df0bde179c44c888d112e29541478289192e32663208b6b0dae1adc5b34c9788b618545094a55911a116c52a4c958d7225ea649c03119230a141114c8f8d12168a646c5750d39322e28984b099131ae4368475d88c21d72643c89f0d461a844358899067e2254521889a990b03b454e868d0985320e1e484c699030cbc4184c7f8c2e19c263ec685188931ee005833298f3140c5444c778a2e2d5263ac5e7112d31ce31a862516a931c62ef889898df17bc4464c639122144c6314c6d83560422635c8910c4218c45aa4c698ae216d2633c88d0b9e2cac44d857113a1319634d84b098c7148c5aa49d18bca2742630c4d10965317e13c823c98bb07cc16a42ab858e04f418e429d85560a7262dc3cb0b453166158833f05bd278e16189e298af1e043c54c558c1e254a629c3c5095d31460558102989f1a1c3694a4995ee0bc4179820d14913136240848312a5312e162839c98930aec15e870c988f0edc3bc871e988b14cc3684b8389822e0c36843a7893e2e4c1d3897a9887031c24c4c418bf21a3a4bec6770ce2118422b897c987f0d245ba4c3d80aa05ca152c2a512c530ee23f849a987305dc0c18552857f0afc50742c1858230de23f868e986b15f43474c338ace1602618c2b901d20d1a617c6890b4d30b63c585690e2130ae3e5883512f530a629d897a982330441c84c2786921b4a2bdc57b0d1d309623e84968c8f191c3694c23850a19c2610c63d0da528161b28a04983f11042228550983b0e641ca84969837295c3e94c198882111c3374c178ae2175c2c84c15970a2f1c4bd4c138166257a608c96315ed303e2f183c2981b1a1435e86bf17a21e421a3c34705bd2e8e5ca8ba3181718543ce4c09816e038c0844c078f66193a602c6150c1e15fc3c8871908fe02dc24d4a8f8ce219dc1378a8f08c5300e29686d4918f23c44634b6397fa2d8a600c8b90c5622ca5ffc62d0c6a2fea5fec6270c622fee480800f00212d8e49188f90c562d8a5eec62d17b92fe6432862710c12fde423862710852fd61a8834f0e592fce0d18bf18302042211bc7110eb608da5f7c1ad0aad2db633b8b6d08c21cb25f6cbb709322fae5e88bce97572eac15c886e97d313ec2a94be7804600840864be58dd61bfc48f4983930622da5f1cbe312621bec48f4be38dd2) (ReplayFast.packedGroup 6 0x2a1452a82c315ea0fb46a788b104161b44178863906d20d9c2d981f900dd2bd62998af51abe2822542c6a30a660c1469885ef150a22bc57a8b9b14112bd6105857117421b42542c2b30d462b0c69d847b0a660c142f7868f0ac615945c188b08f9302a468647038e061a8c3e44a09860a22c2381c2731a7e1c0c69247c984e61f2418286f911591f262f78d2c87db0c1445742738bde09cc41084d50e06282440942738dca20ac13988230dea209c69b86a307da1aec52a82c31a9e1c3c41243ed904e357c412820b0d4620743e485ef0d6a0fb429986d10c7216c457a85b30d3207e417a82f101fa09d4037427384e61bd441342738bde347c4078d5d0dca20ac54286a304e61ad42998ca9041620946afc64118893576162881699531f2465482f10c822dcc41242738d462b0c40f85ef0d6a1f2435d8a550df21bd4161827304162dcc1784273904e0b0c23d85330f9220941e986411952084410b82731abe35842cc83a5102e357424b4d618c66162c156809707f1357e40e869d0b2a16441de8621102e122c0074a85950a1a8c69b4d5d89f2140c405813d0d8a2e24190863304792a16561881f0dca20ac2998d1f145a203c07086f90dea204c41383ed16fe209452a8a4305862a1268fc2fb0df2347a218c43108ed356e20c852a9ab301f44b24d578dca24c26aac6390b65354e37a89109aa31b944344d4f8a662cb432081fb19513536457828b10c1352e0ad839099ff0c145af83050d462b0c6a2865f0df227ac1f688b10f8a33fc16285330d460bcc6a4c0e11459342616287c487db17bc35186b5041608ac1f685b31a263422698c6f90dea22ca376cd31116e1bb44594d478df234926a2c6f91155350e1a48b709a8309ec11e4d3f85fa21ea69ec029005a08aa69dc305115534de69b880e9a7315942de85829a6f1be469ac2fb102534ce31985989a631bbc38089309a5f0c144594d2d89aa1ad268ec2c515ee3472695c305115134961828d249a530c143e24d1d9a3a01ba693c2fd170d349668f886c9a4731f42614d218aca16f42d24d1f85fa204a68ec0fd05e5346e021822c9a330e641ca849c9a2f01041164d118d4e14cc4994d0d832203fa1f5c5b107d616e2650c0d709a212da5b9c5710b6a16c433c8b73079d2c0e2da85b30cf63442047c225011e08a20fcc02f194208a411582a103f11c3e10585df0e1e2c0c17886991a19345606580bf103d2c0e2ef86b515ea082c1418d0d0b5b082c2ef85ad1a22342433d822a95eb082c2ef85b70b622bd41e7869909b625e2387c5df0d6a082c581800d058a0bd417881971a2a16dc2d88ca10ae208a411581f904ea1c3a68ac20b0dea344e16282f105060bd4056869d1a231a642ba82f10dbe196a687c5711a1b0e7c2da4d0b924e23b453789149a1300a410585df0b6a1a643b54ca187da0f3a275c83d09d526ce3508ca085df26cc1774d078d0a1b42682c3cb0a66168c34186d09a070cfc36a4cf5920a18843188b52980711e43428c0309ed337624580a509ed332624d8c878d121602602c57f180a11f424d4b0b8d16160a05cccf5112a295444e80b910220c2405f81ab02122c2c076886a89fb13f429885529617295444e80b910220c2467a8895035602fc08780310212038419788870662213c14f85791616321c66481e9045a1bf42f84cc9865e221c198884f053e295444e80b910220c2405f8cf5112a06ac08480e1021e00c4643889916162234375889f137e1bf41ec8cdc990f082c354822305ea07a4631c2af05a92c2e52a889d065e221c198884f0dd6227c05c8811061233d444a81ab017e03dc0878031053e1f5c44483d50dfa226c4a08b0b0bc222642b28c630c8207a42d28c7383f6088a631c0bf061226fc16a80190d1a0ad415b8b7719d102e619788870662213c14f8cf5112a02e4631804318e6332437e889b1616178444c85651a052c2e1158c8704162c2a681c6410b4a07ec44582c501f20bbc67fc33514853326375889e98e7295444e85bb0b7e33241154c63865e221c67a888d112a1bac37e889b08b6318c0ab8b071939318e631889481730cbc4438cf5112a33fc4498c730dd61bf427c889b0172340a631cb070aa102e667a886b19fe224c19788870dd61bf444d8c7309f2295444e85c91a0a318c2f9889f0d860cc4427829f112a1f5c444888f07aa010c68381e9138205544a080b89a0f0964111822d0bc2083a67fccf5112a327e0658c7898e70cc44278cf5065e221c37586fd1136327c6828cff1122121c63986c49a0b22542688d03960e2234680c45b0aa1327e19788870dfa226c3758331109e33d444881570d8a18d43128b55090e327c67fc4b101a6222a64fc89509a22c1c64f4c2d8ace30b217bc2a705362bdc03780fb05ed33f607c899299f31bec44d4cf5865e1bfc4434a4982aa05642ab44ed89fa14c42a841518d52292205cc0b30172054406482cd19ea1a0c34485690a661c44276878a99eb16141d283b709661ddc23c870b0d721a3a674cad90eee0eda640c0fb024d31de094818b024931ae3a9871698cf07b438847d98ba62752399c0cb14e1056e0e7815a81ef295444e80f70fb2225c2e485cd0b7e226c399862d13cd296e448851719e91cce39986c48f270a8c52d473391361b9c37d84f90e66224c2938c808e67225423d84970766))) (q (q (ReplayFast.packedGroup 6 0x30aa6e4c449089a15840e680ed1039371e6a388ae9b8b1be44544dc38a2e332a6e0c32d10b536fe19f8da69a8324846a089169b7b1b944844dbb865a218a6dcc32d109936de6548d6300dd36d648680c7104536ce1d688729b6311ec4a44daf8d160b7213bc2770cb536b660e80bd0e1936ae56c871c9b53031c4144739819a02f439c8cbe8a37146c2b04da785622a726d2c8ad1166229445b8da39a0a22c26d0c4db1ac9367e0b68171011201526cec34905b9366e289852316f13666267893a950b031c62e8a8505a9365e05b8b609b232e24362863116f136061ad831e9acf1734693c3ad1991347e0a0816e9a3b0aa41c84d198daa09c43684d1180be1ee2607c5970b2210cc60742578472095a687c141063933a6302831a8e8f1d1c0dd4cd18da618f45f64651828205c230fc23b0c3e19443054ccb828213da663c6970b1d32b62208cac951f00945474bed978e2fb25ffc39717fd32ae3508d66969300345a44147801a051a387c6a90e1d3136016802f0b6530ae225844f0b6530a62998caa97b70e545ed4bb1978e2ec21d3cd19074d2a3e5f08a8e8f3711143cd497d97c225f25f6c44517d9270e1ca89c297ff11146144bfd872a347a5fcc447198d1d76220875c97cb0bf446d4bdd888a334258ac44516292d2e3ba8b4a96cf11145b34bbf801a34725dac39519d12e3635c8cca970f0e646264a93907630aa4d7c2ad135d1e4e2ec8d0e8b7b16f4549462f8c5e1e4a461c2c711852a962e08aa495eb1a9c57a4a878ae22a1a2dbc6a10b6d2dce35c8bb496cb15c45c64b5796a62d92438c06310e12d563518d108fb3189c3ec4b538c4a2ffa595c62117f9260e5f2898295c72f745fc4acd90b62d5a560c89116a9276e4828b52939b2cac44e48a381a627323f6c02f0fd90f4e01783d287a300bc1e8489d94aa2272376c16d0d6304f43de46af865a2efa34fc69f0d62245435780c70d5e349c3768aa7170d1f8e06382d48ddb1abc34f86b1122a1bb457185ef0bce2b3447646ed8d5e2e1c17e82b103d203b4170869f0d5e1ac448a80c7170e0bf407681fb045200c408546af8d3e20ac35888090fc61a8c3578d8111da2a0c2a38ab109b6010c1fe842d0dda2dcc32f8477012a040a376c4db00860ff4484899f1146197c4ed8ac10dd9228e558842d0086136c23b88a3012a028c0934d818d5e1a7c35883d51b2e249c6c881f71b01365e34f86b1122a1a8449683ad07961bd437b89311b0a247a6cac19b0245364e2b285c1075a16126c8c69116a1363e11d83209b0321a41968b5e8d631ac46c0869f1b1b03543de46b18d6236043498abc9b031a7c6c0884a914717bc0218129114602541fe4d8b835e2a026c4c0ed18d9361622d85c507bd36061978b5e8207018c01e8103024d35d61d881f30b0935ae484800f0f79350668288e4991f03b453a4b738dea24c259ac5650b82160a514c35b047a0c820a3c147058e106459a8d41064128262e283cb086119ce040807f0ce510c664784c4879f2dcc50483091b0a227418288b51452249440285470cbe0f3c6ba83d30bd20d640828d891b161fc46c68d810d22363c6b584df08620fd26c7c7f11b021a442f48359142a10c41fc821305de1f2451b4d8d854e01041fc809507213616504830916e628a44928305116a1aec29983cf1aea36126c5c3a5077e2b8c4894d898bd2345c6c48d810fe1362634889c50b2a244c1d28ae29b0320144828af71b02081c68e43cf900a23ac1e78d051256361e10586a918d136165cc892a9a2f0a9c68b4d8383ee0ca44334d7f8c660982514c53314520c2418288b51afe22746028d7f113a1aec5cc892b0d52082c6c0cd7905e12ace0638ab29aff294c05487f09afb0d6416182f0945328a41848d051256082c3548d7b85ea35e616287f094530c2418288b5020a23ac2998d75125619042de8a289aef0cac4244a2994521b4436b86bb066a227417787c914a535d64828805041617846ba8af700820a9c1154d758d520bc434c82c30b62227431c8d738d7631126b8c5e10b6135be1778d6d84220e426b5c5e90b1d35a61df8a458bd22912634c5d918d1344e306866e980b0cd45ba495f8ac61a244af8594950b07b46024a09950a0f545b9865f020a28246b28d1294132a1437c8d051411344e35185df041616d42d986991a2625e615689789acf15c42d78281081e18046534d65805e0f3a6b1c2c3040e0d9c1784d6189f21b126adc53319392a1608281f90df22a126a3c1f10c2e34e25b9cb731a7f0bf4184888296e7041437c8b729a0b17143208d048cf7082c2d9867b044934de1e284b49a6b122425a4d2d88ba06dc2ab4d2b88ba1552692c13d02e12a6e2e085651535347e1d483b112a5343629989f319ff1a142604ca985ea065c1784b739a4a2dca5d0c0e115d12e6e2078d5a97070b1407f4b739a6a203a581c4b3096210cc1e242ad805600b417a408f844a023c1564af5840e0dc41784a85860a2292139cc2f098907e613981f90df21b9454a43ed88e20fe20fcc273060a0fb40fc89ea87db351c13941f984e60fb435d8a55060a17bc35186f91a561f7435a8d310e060cd41b4836700de2a1457a820b16062dcc0fc4af594862822542c30519fe34c2381c2c305e61f2418e43ed84e6351c13987030df21a8c69585ef060a1f7469886b50a66) (ReplayFast.packedGroup 6 0x116c1bf867688271ba4484833f067221dc209889088931024247806b11520c1c480832d10b60cbc41e85270d8a2ef430688f90b92112443b82b105be03b4079881d0e26237c28d88f5099a3722389c52709a232844d483a50bc21c4a28dc9010b9228ec3f4843f08b619dc1c3828915023274396852f097e1df41ef83a90a151126480806b11520c1c196885b08120cbc41e8527064a22445de88f90b921b1430686ad0cbe1fa4224844d089e2cc448487070826132428d819b071231c4147849b11fa2dac3208cbb0aca1adc35c86d70cde160420f8bfe893717846e54413889e113459889090a4e2ef447c86c50c1a240422588df0b7a23f410586a90b72158c34b8581074a375c25a440991e201ac454890111761fa421f847b0826126c06680bd0812125c27c832d10b62ef447c85c905a62e542c285890d0615a421587190e221e2c5b784e511ea1b5437489088e2729f447e4409893612541d280cb107a031c40e80cd01661024448806b11520c1c356890108961124226844f065a0b3442d871310ee2cc44848a1d11f20eb446f804307f20fdc2f084d711fa290c47a4a1d9202197c5de85210e0d1c4e1d2806b115222ec3f4843f05be03cc38988f903ee2ef431985210b32164c47a85e911fa237c6968a3e8e270b7c07980e1074a240445d87e9089610fc22483ad11be010c1fc8a1d0bc223d447e8a3f036e31d224dc47b0812224403588a9060e240445d87e9089610fc224844d089e12645e8849b09f20e94196832f10b62ef447c85c9075a0ed446f8b8b12122cc443b82b113820b7c54e857d03da15fc07980f1103a1a3c389804309ce1e841fc85090bc228ec51f88fc971711ec5e8849912022e2c36a89f319a12e2e48088bb087e1adc35c879d0e2a1dfc3d0850914860f34686441388122244035841311512bae197883c88270cd41978b8b107910260358325115101ae0358dec86bf11845f7406b8dfe2404035833511761fa447a8b7513e614cc52188910d061a1435b86b90dae23f41ac84c30c8a21dc07980f10eba154427c82ff11ae07ec61585bb0bb2178447c88df158e1fa421f85830b0207b45fe406b8d5a24041af86930dd62424035881d0dfe23d41e7841310ee1aac07682b105c207ec61585d90bc21022209c6eb12121aa420988fc8f5b1db4199406b8dd624241af806b0d5223f437f8413920219042e188f50a66311434186850b4a130c208c1fb00db0384177406b90ee0d7c03588911bde1aec6ff86d480d71a54036841306360c7411e8901082201ac5a286ff0336072c47a883d029202a42998c9d0aa6237c28180431bd10d7e6fe887715d6380c448835f1212348c6fc831b058e1eb26fcc90100da104c6fc8c2b0bc2237c11e8b450dfe066c6ad88f49bf301b420988fd047a240432088bb0fd22d1437f819b039623d441e8a430a66311427e8351069e155435b875c9a4737f443b8e0306be242457586ad0896113c69188fd1bf230ac2dc85e10d2e1bfc204c8df103a240420488f509c2116c2998551147a13e462988f09a4737f4701835f1212382448086410dfe23d42998d229c13207407688769c0f1c643c24e039bfa21dc15c8def1c062074702c3031539380e1958329107a216c700c1cb16892bae6fe887703f62bac44882ff1c012bae6fe887705fe37f47018aeb10ee07ec70288d695d7112c208806d00d6113c18f831b0d320b1c59781490b5e072c5754e058dd6242443b834f06a224041bd88bb0fd210fc209820f18be37e41208b450dfe23e40cd81cb11ea172441e853309fa1554230875d129e2e42701c1fb10ee207418180ed1589380615c8def05b937f64808de1121237f447e86410b8638040fd85a50d062e646ffc5331bfd380617882c50f5937fe37f88f49bfb112c227820b05e21a642dc4dfb816a030c38c4df98896113c2b885d90b5d374622584490bd2374261ec5d91856112c22483bf187a292a6fbc3cb098137d610585df185537ce25f85a886bf104c208840915821134227835f0dc537c6078870c945328a418e4def869237b637589089bd705640aa85529bd3264c4784de7835a15526f2c7c905dd378e0e58390979305545e44de1889a113c5944ddd8d0a2e62607c56903cd27d607084c6920327d448085eb181d373e07c82f4981f373c4808449089e1a0437e82a31b8222a24fac9f50df624024fac4090822104c6ee890512020cbc27589f506f601b403586e706ee0c945608b8b85561eb24fac9f5120223d4373890905ae14cc6078553036a2e2a607cdcf1ac12e2e47a85330826104420483070aa606dc0d781a509d62e2c34283810da92e2e2a881e91b9e130c362852711e22a8453f8cbf083e2c445c549f588261044204890111ea1b9c4848307064a2b0416182d70822104c20489f5065e13aa4facdcf0a66240445d843f0f5a04f4155833513e61b5c34286b70d72130c0708de1103a03444c280b111e21a5c36284f9181e126424b8c3911f232fc1d989f49bc322ec3f4843f036a03ac1c485530aaa09a4210808312f5377e385875f0525377648086fd1151367615c8d9c9bb70eb42c44dcf88222d4c6e74dd988f212d26ebc0d50f59375604e82e09b9f240442d86fd1b9d26a602189a89ba70bec158833f05b937461df83f49b9f0cb44544dcd857a03941704dcb8416)) (q (ReplayFast.packedGroup 6 0x1ab474c8e9d09a2359472189e70e0e112474082a31a79390e1058ca98d520b0c22582ad1952046c72187069d3b082c3548e2708963a6e07c87cc9d33082c35686a90b360b5c082848f09ba0f5402185e10e7e08ac1518297054209dc0178df9195201ba695c1ad1a551e8e3d187bb0a1610143254e978a4e05b438386c502823a5632f8c008f071e0c3aa4e938aa6108427d879c9d2314cc64d4b6988862da2747c6350d893a361cb8d0c9d17008c0138ae898af14cc4f98d0d14fe154435b86b9079a107c62b473f865a214c42c853308f628b426083cd0efe1e143c0873f1d16154c21084fb0f3a1adc62289f30bf20d0c34782b701e93a2e23d81a5070232fc4f98b9317a21adc3c54e8996fe20c2743c5130a461284646869d0836003c1d14e858d8a3a0e31687069627035c7394a6d875a2c4c5364e7f834a154a141c283100a22d473f84d11aca1c1c740c20b0d52176c2da869905ea32a408d8e429cff0a0c499891d1cfe21242998e709cff0a0c489891d100a082c26e80430bc208ac73f8e4301f606fc7254e7f850611ec499853304161aa413b83c9098109de2da85b30aea09da141c20b0d5236842ef82829cfb20e4655c53312e917562ea8caa9cf71aa41618e79855a286a73bc1191cd939d6068876a9ce703443e64e7192ea244a737c48719950836354820d06ce0be2736c1c9135d39ae19288989cd30c9444d4e678dd6204a732c3251021398e40c83ad1545287620d8a1c9cc3082c6348df905e9397e10582f695d701345754e5d84160bdc1154e5b80862c0a72cc0b3023d395e10582ee838b074c0e2806e9cab387442449d383ee274a729c00f102d39460e4806e9c9f003c3df4b4d84762d32726c1c91c97047c724c0d10fe1391e5d1872c9c8b02cc5384e43853a252a720c6570fd9337e2938cde8e8707243a14e3f8c66165a38dc71b03750dce156837313bd38ee01f8e3a9c7b00fc0374e3b839204a21e8c5df0bde0f422d6c32514a90a0e2da85b30d320bd417880f9050616b26aac1fb0792355271cc809116e0cbc1968325109621a444f80d70a4e38de56d8a1a9c6b18d429486c48fdb16e43f685b09c67173c1ef4e3181aa1fc2717c62513b5388e7118e2d865e0c944184e2b8c6a08f2714c3251115389e4558e25864a224a711c887065620ca710c2ab0fe1387e18f824b0d89387628b852913b5386e19888629c3318842cb4e178d32082c6fc85b487d312c41f484b49c2b06ac4194e138ae2382434e4e118a4637d2705ce0b124617344744e0f89f22a02706c36b05860be2705c5cf0b922392704c20b1bf231a2701c20700dd37fe0b68171031602240ee4dfd8a46144c6b54df9858a0e7a6fac00f106d37be1e0841b1bdb003c1ce4de9801e1f0a6f0c331109127be16189ee9baf2ef44284dd185861a72600c8b30c3a30026e5c32f103a22a26e4c02b005a0bba6e2c90b1566245a6e0c90b0a4220fa6dec91f0a42212a6dbc1810219352e0fd8d23866a0bba668c3a507cd2a0e3728a82987b148c45c44a58d2e12942cb4c2b858e20da608c5270d8a12bc31a83c480d701ac6db49a780d6269a5fec06b18212fbe0358d4a85ef01ac17b4bbf80d62efa0adc06b02b505460358150853b01ac14e400f80d6003a5a1c06b16852d260358b48953301ac54c4b1d80d62c7214cc06b05312bde0358af6812701ac049437380d60dca500c06b1401277e03589de935f01ac4d7496780d6259a4ecc06b13b1286e0358a1a936b01ac4da406f80d601ba4a6c06b12992e2e3128d6a95d705ac0b984f1029529f60358b09001e106c3b54a7b8652227250ec06b16861daa4d4c5270fd208ec4164909874a12da482c0c7060a29d2480c65f0e0d23f6289852313b523e6192889c91770c9445d48f58dea24a2478c6f91161024604880970455237e05387de8c3f15d430f48bb85862272454c32d177a219a448c32f108921de37a884690b721e4293882e907b21745de890c903b244c29388488843154c21085548fd3149c289852309d5126e433892f0c5a1b12227cae30d891136070844b85860bd2224c5df0bb61c1a21fc5df0d4225da209cd610aa51026161831a80d7112c227806b120a102447e8df50b6e07ec37c88771b7a374c454440980d624146de8901082623d4204887714860cfc6e2441380d61bdc482440980d6241435184090dee36f448088f51a0a29ec46f440980d624146de89010df222a4351864111761fa440e86f711ea06d420488df158607e44788c710a6631145218a2d0aaa1adc35c81810eb9102648085c508b619bc564855680d701ac45484090826149c57544138812104c224843f0d89112648085c30b9223f461e88f8887f183424d88f508260f542248409091e01ac4548901147620f4338867704e2115c21f88f90c66370221fc60d11520cd448086ad0cbe1fa421f844d089e1c1c6f086e310ee1a9419e88fd0e5a29042b2877903e60edc2c0483d86fe22a224dc4130892102403588a912021fa421f84c91ba223e437485c912120cfc1a08877093623f4520864103da34843388203051e1d4c5c0441391be01ac45484091202104c3068713107a1b1427c85191b1623d2389c527158d104e03588a90e2620f42098dc08e2701ac19788a88a370f2c6c244139202237c2e78449081201ac454841311ea) (q (ReplayFast.packedGroup 6 0xa0e738884882c314c45f4413785060584496873b116e0cbc4258e7709b623b41e584d3122a2e8409b4d858bce17ac4938931075a361209bc6a309b623b42698809160e390c3de82c505ea07ec1038213043601bc09b80b10d2e2d4454d89269c871a8c08f8e6d1c070b143de473b82c222dc39d8e431c063b2e197884a9c0724544048e0314c91cee0b088b7091e0cbc26e884b0e7639de06887bc934b24c46a389268e7f24c46a388688e7722dc0218e431012047c33e8b3314c9058639d88ad134a058439d8283123222b47658e770e7d3b2e26d88e30796134c5d0890a9cef0584269873b09b6238c3fa828312321a8c5838ecb058a39dc17a811f03f6081c10d821300de04dc058869716a22a6c48b4ecb8e7620da43bc5e70bd6245c2de891a8e77058426984db05061cec43b88b111563b1c64f883290ef134c43b890f0a6625d44228ec981a21f0a43bc4d309b61ab443b8ec781a21ec46828ec38dea004275ec5eb1d7a39f62998e7d12ea3414423473b8e7603840b084d305063b0c226890e9d8b14cc2614ec38e7603840b084d309b614cc13a8ec18f4a23821dcc3b9092d3a9e19688648e77058426d82830e7622c44528d051a611cee0b082830e763a9c26986ad10ed3af64708d05122121de1978877107d3a9e35182c505e60bd4103800d160e01bc1b485ac8e770584269873b19571f3465587c08e770584351873b1c513a2668280109a8335044914d4b840e088a39dcb0705862ccc39d8369055a01ba0b0c161115a3a844d28d4a9ce70cb442f4d4b8fea352c021811f064a2254599873f0cfb2c1c33e4d4b89ba352c39f4e4b8e1a1d441014d4b8fea380c678c3251129269639f897381a220da39fc32f108105862998161050622c439f80e1145a22ac26887a511491cfe0b088b5050622c439f8833193e22ac26888a50b8e0f2c3a1c4c10d0a1a2436a8d4b0b4d1cfe0b087dd116a0a0c458873f1156134470188a5110e171c1e58b75066a0bbc0fd8cf08e7f058414188b1091e13740218743066a0bbc10387dd0f8a034439f474380861f745ba86d71486221c31c88b3166617b44fc829d00de1d0c4d284710c4e1a0233ec1bf00dd058614181610cfa24ac4c588eb079614cc4fa89729c07035c5838b330e760da40374973922625cc1978ebc92e725cc47c473b960e27e466d467d82c20a0c39d80e101f2046c33e84d10f9919f626e867d0a6634f6263867f865e3aba33ec5271d661b14383862d0cfe19f44d2473b82c21cec2688b7f112639d459989f9131239cc583473b8a660584141873b121e2e74448897381ae2c1c69e473b9c0613747168b3301ea25cc255873b066a0bbc3d881fb0796171c678473b8dae1904196832f0d8a211c316882c81eb3ad416b8105001a026c5a488a3033601bc5eb80710aaa10846ef834306823aac64a873517022e643cc873b08ca03d43d24ddf865e377a4b9ce4b066a372445f87c109f225ca725ce4b0f6139d6197883e9c07137406b8527160e34f470182c5130a04dc66d83350daa1aec725888c9c07035c5838e03023e06fc1928cdb111a0cd4725c3cb1a19380e01488bf874222fa69ec527166627e4362870700de19fc33e8d3c960f00f40e4811e8e7f047c13fc1bf1ca105860b0827581c211320b0cec30086123c13f816116aa39c44248e4b100a07240df806f16662dfc44e416185060b5c0828161112209d41c086498a66154c75483ed89f23a1213ac47b0a6609d40d281b7035e20d43e5883b09861b5436b86491d4d09d629985530aaa140c6ef830701060e220b0c27f1d86010c13a833506720584583847b065a213c74284f90932154c0598cd282c30bbc4fc82ab19b607240b0811e84eb3b0c1ea828305ae041413a88cd11f6315c27c8e850e7d09d6761804304ea047c0688e291d86010c13a811f01a202cc13f81610a660fb20b0c695005a0bac20b831b063a317c0b08e8487db0c1c51282d503d208a42f6870684eb09fc7618043033607240df8cdb05d622ec1f6827491772ccc037800d0a66154c27c8e85065a1eda13fcec30086123c13f85331ce2212445d8e771c9509fe1418ec104fd0fb629983ec99b7372470182ee84eb0dd413a822a87db17b436a86d70d76336a13fc3d300860ab417982f5066a09fc73a88910a663b1408f80b312ea3a241b4806f1486267442383a50bda0fb2762c2f3066a14cc0cd89af0aa601c42818ddf8a6620d441d830714861b5436b838908420cb435b86b90c92377a73ac2ad1cee39d408f4ec3891e13725cec8990d762e72760c2c5058638a275fc3cb1d213af642484d3107d21de1978849108a136c73e8d0510ed3aee11d860a9d7302045874eb78702154a75ac397073214cc2604eb38d8a189c3834eb18a5235aa757c8451d5b0f2c41c4eab8046009c2634ea9865e0cb44164ea7992a1cc45e8873d197d38f60148e3c95e7003409e8af300dd3a9619787c09d470cbc4164ca98a2e05b2226c53314591126299820b0d523a0434286bb098611344434283889222b445b8283110e1aec74042838506082c3568ca88893112410586a9064a22542258ea181f220da74fc0b9112d3a7610586a9065e388c2258e9981f21f02740c53304161aa44f986d1066a18e417886990fd9112610586a9064a112444f844b1c8703e43de44498506) (ReplayFast.packedGroup 6 0x273e011802505c526be09c816c932733942d745d58dea17524bbc5531d7215424bace07079922ee0c6837690ef0ecc53f8747885616223a1c14119511cf604087468cff003c3d8467d80fe39c233dc3ad0b1229b42c2842b09f61a0c2b385691b5e1e2c369826f0c5f1d4c10245eb9d1a3a444f98443079a1adc35c8c570efe14043ce45c19a06289436b86b71836111c5ac4137867e0ce443540f581ea38e409b80f5122a170435185eb14e61ad22f5c0f5122a04dc2e089b3123e24b435183cb1b0a1ad22e0c0f51266247c48388d9100e17ac354820b0b8200c402188ed1aca31a449385cd075a29c453f83e7017a033428084fb08b630b449885850bb607a433d45eb81ea22dc48f8933065e212c4048907100e04dc16b8105125a11ec2e08031008623b42e383cb09822ba41f2853501c2152422e8499016632fc091873d0cfa098c39845c181ea04dc45b832f10963b943de42839c8a04a210dc5a50d062e6207ac13701ea1a8c65c89b3043622c445785eb11560a0c01880430b8222922f5c9b30d4625dc56185eb1b490a0e3518a9f136622ac3518cb9115e22c46d288a51b2607a40f8828310a117061e585c1075a0f8a10dc13701ea26cc10d86a30c5e2a7c471462f93661a8c48c88770d690a0e2f589ce843703d43518ee7026e32e43178043050625dc2f5821b0cfe03e408983a1160519fe17a82c50cfd0a0e09b80f50c5e0a0c3a180f919551d0e3518cab058a0bd410d86b48c5f0a0c07a86a3026e18bc4bb8ac30bd61d0c07c8891117634143d848bb865e211a3a1c12501a619fe3d88e890f8518be07a86a3026e32e41e9862f0bde267a317c0f50d4604dc14186b50a663af4487897510890a0e141803d008604dc07a86a31dce19fc07d862f00dd19fe351867f024626bc16289dd0f861ec42f58e888cff03443a14283826e03d43518a9f026e03d43518ee7050603ec772867f00de072409487439d8e1f0a33fc6a30c5f358c5bf8a5485073b941e981250f860e745588ec681eb03d4141820b1d421aa417a8629858a20da141c0f50506210419788ac88933774261428381ea22b41418e831ce50a0e09b80f5123222b414187f5064a0cb444a885f143625cc71d4283826e03d448e890b08f6238c2e383cb098a0384141803107c60eb448b88ad065a1c1c314885e850725cc09240f581ea22d422487dd026e22c42998ee1114a18bc4198c9f11560a0c02189930f890a0e07080f909860a0c3428b99116518be2998ee1114a010c77287c487f7082c354879281eb03d410586a90a663a045bf86850986038417a844b04eb0b1444540f581ea09d44fa42838086377a13ac28301ea04dc13a88910a6616fc3a183cb065e20e402183fb01c200ac07c84c30d0a2e6476e43fb8086264c3e0428381ea0a0c4fa42ed80860bb2141c0f507a604dc13a8283008634f4176c3bf0bd20fea141c8910a660cbc41c8eaf0b8e1d0a13ac0f5026e18bc0218ea501f2049c0cd864881eb03d43498137157a22ec1418043026e0bb44878325089a226407087fd04e90bb61418043026e14cc5bf82ed112632cc5168e8501c213e409280b315110bb629980430d2a19fc4fb80e100560bb451684c30d0a2e6448885ed053a08aa141c283125623ac5aa85c11dbd0a0e09b8283121e239c19283ad089a22644ce80e113f202cc76689cd80520492141c5bf0a660a0c5bf874301c20f2c44689cd0cfd22ee07a88bb026e1a4c55e8d4e9ca3201449285e9073a0fea6a7cb7f0d22353c44b85e9065a274c4274d4f8a6604dc0218ee50cfe03840158a2d1dd2243245dc13701ea1a4c45d8abd81ae2af245dc0f51176243c49088e70a663b3c4f6c4f91d6522ee45d89cd16fe224c75f888c939b00f4014869513ee01bc59980e10a660a0a45dc1370a662dfc14180e1024a049c0b2867f1d66225a33fc137024e07240cd869513ee22ea141ca2d1d8109d634a89f7024e27b472840f5826e09d433f8043139a0a0c77389f51122010c299832f1c5a0b0c6b18d4f01ea3b764238ddf8bda26e2141c533050614cc448832f107e38b451682c301c2049c4d782f3033601c419a8dde939b19fc09b80431dca2dfc44580431dca178a33fc67f026e3b9c4e64b9d8b820f2c2998742939b3b742998b7f173a22344e68ede9dbb0b0c6b18edc84eb3b9c09b82750cfe0f4c69e8eeb808617a41fe83fb1372312c07c8127012a26ba69ec32f108519fe71682c30cfd27d619788488cff14cc69e80e105e60cd433f8d0c8c5f0cbc4fa42759dce04dc31780431dd60c9444b82c31ac627dc0378e3b0392035c093827512193bae0218ee51dd317a44dc4ee7805600b403380691b92112c1ba4ee581f20344092462f8c5e249449088e51dc714cc770c5c71dbf0f2c3a1462f9dbe3a0c383862983ee179431783c30c513b7e09b8edf19672dfc6594ed39da6218a76fc2c31ac60ab476ec9f700de00f40e4812701f21daa4fac83f1d5e3a423a1c9f50e853b6e2438c529db311e42604ebb8aea3aea76bc8451dab211c68288388bc70b0c2f14ed390ae34144324c3d8a2630f2741ce8312d93b460c084c2891b13d42464ecf88f62c4453f493f884224fc4bd45e3855a1daa1fac3bf0bc60fd2766c2c3024a048c4f6808d00dd39c604185549cdb1fa441f4e438336048239dcbbd112d))))) (q (q (q (ReplayFast.packedGroup 6 0x14045de8c971a7917ae454883e81eb0cb4048873707a203d427c85eb1d0a21722f5c4f91d6613ec280832d0bd6325c7428860992f0c1c0da8bd7018e2adc64b8ef905aa353c23d8a631a1a15f467986cd0d1d353e18380c705aa3be40da8bd7156e28c423d8d0d9566298c01c857d0e3e1a3c657c6b70f39325e34682b5056e2acc53183b50e1a1c7c01c89938a6633ca2f5c4f9065a0244742880c81eb0cb404883070e6e0f4407a899305ae0cfc6e98c97036a17ac40f4c979cfe307c64b499381220c944c988111152224a4c9c0911326203c454887893270cb416189f7132621745068989054201347428c8b8a52145c46388cb185f189412e4993865a02444c988a901222ac47424c2995e6205a558c5290a2e2d6440b4993901a22a623d8c428e8f1ae429886d48e6f0e641ca88c114c6205221fc4270e8d10b6192889d115214a428b8b590fe10f4601187ef120a1f1a07ac6b90a623adc36a4091812222dc07a832f109622dc196832510d2227c65487bc835f1904657409181ea0244456832f065a0c94420885f112a32a441b40958ae63862048c3d1012a03d421684d3087e1bd40d780911b4910b61e8809501ea3afc39b842d127f121c645442d885a3a544c94737985202542688d6507a2229445a80f510da0bfc29987dd0fb62284453893f0336154c64e84210aaa13e4459845108ba12d41d28c2f06920d441a78ab1110e1cd464a88b10f7631142ed864b0c7232ac2f985b3115e27fc6f782090d02233c39b84f6995717345174c2f8a66235c46d89f30dae03cc1378c94927f0f4407a893f01292ac62e383cb098e130416d8c2e927f21b449f8349110e3a5c419833110a22ac4742493f916a0bfc29987db1142229c46b88db16ea27cc36b80f3110e1a1435b86b904de3a5c2608833079634ac49f845902ae1542614c09507a203d424384a1085b1b1474a87070c5610b2558c5131327148c21648558c4a08ec12f82590542014a216c8b910660cc47118851117a189438382a304ba014c21687c48cf70c1c44143d1812a03d41e884d3087e1bd40d7809109a60cbc19683251da6295471c8ed68bab21fc2e0c8811a0a21ca048c4d3008617bc55883fd07760242216c06500c60ddc5a143d1812a0f4407a848f065e0cb4216881d0b5b3a14433442d8a660cfc15882fb14ae3a346e98eed1c0e251468686d7036e0e1c2d0826f0b822da42e78c2887a303d404a848f065e0cb442d8e85109906be1e88854812b02540d780f5115639d44558ee91dee16b204ac5d5012a06bc07a86f513660f4c6d280430bde2ac41fe842d012311dc0328b2f0121175604a81af1d9a03d426d8da1114a14cc37a88b31b4a116c2ef86a10baa22bc2a884f90d8a183433d8349110e329428188511dea20ca33dc533075a172c36b8639132502561978ecd035e03d465581af0dea26cc76680950cf616b204ac3d305f60cfc42288db1cfa038402185ef1562049c1fe8095085a11da33dc1af0dea26cc1e98ecd01ea19ec02185ef15620ff42168edd08ed19ee1968d65067e374c0fd867b19521ec42998e910dae0f2c31c8d4e9aab038446d4cab8b5a0bec26d833f0a660cb46aa86f51cfa21142ef8caa9aab368426d867b19520cfc2998da11ba63a4436b81fb0c7216846a7c5b70f8519ee19f88571aaa14cc74886d7079618e42db8862835f3b3433d88ab122623bc46087ef01ea381c19281af112620fc1968ef710b919ee6a78ecd0cf60cd41a48887193e3b7e4198a9185561f12503c5730c4216424bbc5bf152119ee45a82ff0fb62284453810511ae236c2998c9f1d2227cc07986d7140e3b7c2d086b704de22942dd88b112ee17645b788af0eae19ec0ef8204992f0e2477e85568bd70cfc29985eb192d353e6a7832f109203d41968ef310cd39fe29b8e7e85270e242ab826905253bf613282929a9f3b3417d833f01ea374c74685eb867e3bb44e785331c0e17ac4a28e910dae06dc1e5826f1a9e170277dc1b70712020c2ab4ef9819a31722f5c33f0a6617ac74886d7144a168416e4ef799521f3277acca90f8930ee05e8c3a93a318cc0fb86c50a2e14a44e888b89de723e4778cca90fe1316617d8c5893a315cc4e887069ddf0b4c5e34eed888e111436b4ee991563b86196885c940f14cc46b86d71dbe16845034edf8a66235c36b8cab0b4222c276ec1c91c7603440814ecd81ea21b41978ec1105e2134192886b1d8f32a43ef4257852e095a760c32d10d93afe06987c49d7b0b1c34e4eb98a66340274ac5270d8a3a543834ea189120e82740c69b090e122465989a904761b1431a84ea99670c6c65983209ce32b345c488609c73337c29386c5086a2af42438e391c8b189420d4e39957a32a41d04e1181a61f02703c53306020cfc68186870d0a1adc35c82dd128a130436b855504de168422cc75d0c961e243dd84590e69377e34c8a7c8437190410d4ddd97f232543694d858dae1b5435c8bf89aab07ec6e94d4f8dae1b543228bd3192932fe64a868e96c302f45b04cb3832605224adc2c712b532b637a892294f3177453c4cab91ae3a446aa86d699530344163813d05560c8411d8239117605ac0b680510a2e003a62bc6f510c92dfe28b8b59858e04f46c7800e8ec309941348c4f05b90a4e041805f195a1d841494a9f84de0b72539c5131c21) (ReplayFast.packedGroup 6 0x22b46378813018e1f743ed88a1114e2c6c27c85030a0213ec41982d5154e0abc343868b0d1a0acc4368a63110e315c4f6831b063a27dc457822f02820a741da83ad18022cec452878b0bda17cc30988b90bfe11a431c868098f702344558091115a31bc63d89010a0620cc27c8767066a204c0638d1f110e0acc16a4d1f9026031c36282d5154e0abc436831b19d21a8c1e88d63047931ee0468091115a31bc4558b1b10251e665488887065221440fb8bbd140e322a232c6310d890f7624f8557021e01f45ef83dd08ca00e43918798943b3acc63d4767811a22b40488c6f143a22ac3b38b75110d1da6160857d18751d9e4568d1f0a0613ec28084f905961f6c45088a7061a1b1469788af03da07cc0f883330ece1da4388871508fe1adc5574d338bce34ca697c621177a18c445c81470f89281e2f38a069a3f0244454881298f722bc0f681f118f532b63b3833292ab00741d281e90fb6228445385f3012a22bc0f68954991714a428b88b898df204c18483cf1a5e1bd445a4a1d811a024440988ad143a22aa62bc2b30fb622844288333177a1d9c4578ab3876a2cea50ec0c7156503d6679810c811b03d40478d53011e39d404780f5143a023419a833f067221e41e88a54811b023c713808f0122207c69d808d1b4e21e2046c0f5143a38d4047890b058628344fb8989009a0a8464586c50c4a231c0a08a6906420234127822d1b4217bc4878d0511c12876770808f811e03d450e8335067e0ce443d8a55065e0cb442083d110bd2e063fa8df516b2105a5bfc6250476096250ec08f0122208450e887b14eb03b45f24a1d81ea023c0488a1d104129a628b8d1e943b0cb442f832f10821fd41928a55143601341e88e35018e0c1450e84f90d8a2ef431289171bea2e040a081e9180605bc6e28093011a353c4714a1d954212640f484790d0a097c36a8df50a5a370a149ca1d0f15092e12586f51101092e1e88c56811f023c196832f067e0cd407a824b064a29540638305052620bc16186a314d229d2149c0f5011e02441494a1d8c7a17fa47acc5f05e10a4e1928a55066a0aac19f82930fbe0f4671a86a305862c8418e814114390a4e1928a550556213435182c313ee03fc179408f81ea092c197832d011e06d437a8847106a1f2c18283d1105e31d414943d1908e06d41828c75018e2e4c423883510761f2c0da83050e1e21143208b6b0dae1a1435b853717a231bc4bd408f81ea092c1e8808f018e0c140da8a31021d0fb61328950811f0c9452a808f16fe32b437a88ff11a21ffc063830515662e4c0f481ed03e623d44408be501ca2aa4388871907da1e2c5b78d0d8766127a47acb7f195a1bd43518ee71436013415082611b4218345a988f50a2e0504552816f11d202346a74b7f9c6a3b0c5bf8bbc95670b5434389f287a3092c0da83d1060a31d46868b97156534360118be50fa52e5e0638bc695670cb4559429397ca03a40638b931dda06d41828c71172e0a4a559c0c717263bb40da830518e20a4c2808ddd0a6e2aca149ceed05250f4607a824b064a2954047809107a2343416186a300e239e2686c0c7178e343269ec50108ae155a686c0c717263bb40da832514aa0b0c351808f060a34340f48ee714360134150896304be18cc6d085770d3a11e45e88d3d01d629d26d0c5df04160892047c32d18ae0cb4182808f1b4e213269ecc6f1bb9023e32f87cf10a60c9452a80c7060a1a8c16189f71dce358c03780711a7a07a4047886310b21f3c42981b5151214046d0408f8bbe082c0474da198de326269ec0c7060a34365c982d515421a1c51285010da614dc5fc4c978a52145c729424b81ea02441978325101629541258335070b0aac40b424b81ea0244197880b065a20341928a551c6a0e1437a882704960b4c55886c5031a234c312815d1ca6138c0f48c970a0234f46864d4f8bde08b269ec289051e0a143e388151036326441285df1bba05d40ee808d045934360cd8388992f300c24c4385865e202c196880d064a295432888230dea209c0fc838515622064362845b0b96183433b48d38d8a18d43128e53028205bc12888d3102d092e12580f48ca32ac45de424b81220c9452a824b101e19445534b978a023772328c32d101a0cbc40580b31562063636286350c4a394c0a0874302e2013412881dd031a0c7a125c091065a20341928a550dea209c197880b058627dc32884f9177a1b1441186350c4a394c0a08321049e092c128816f03ba0234111822d041617bc41285bd10311946550832f10160cb440680b31562283416189f70d8a30a431a862503ba394c02686508c8f1aa410589708527031c5c981b5060a310c73f868505250fb635b833f0c8d03d607a83ed09f216b619685ac956706d41828b970711038e01c80e31b5517ae34682b5056e2acc216c70d0e3e00e21f6c0f512260cbc196884910ce10b449283ed03e607b40488829123a031c40188d512062e4c6cb849f0e220ecc3c585f31c3a3a121f6c0f5012220a41f6891285270a4c36943ed818e0c1455040f581ea242c196885f07da17aa649c10f19260e225c0c841064a225406387f50fe623144798aa705aa21ec343868d14362f445318071076a2cec3cf8b810a12139436a45eb812222a441040f581221cdc1e8832f065a03d4405883f105a06d40b085eb09f2)) (q (ReplayFast.packedGroup 6 0xf43c9822310c228b429d81e90a72391a32eceed0a8e197c363864116d6281c36b86850d6e2ffc32e8861105a0f740e685211ce22fb405987428ccb1b1c2ff834d065e0a744c981230c8e0cb44d7837b0cca0e224d7c65f0b8617242e7865d10c2215c416886309ae010c77283fa8ccb151c32f86c71dda1c6c332852113f226bc5068a1d94ee1aa41058a1d1dce03441d184170cb61fb253bc7fd00de3b2456d49af8586218c42986a904160bd403580e101f201c41fd886108f628b429d8b910a722fb40dd82d317461d2238dceed0c822dac33a8671140e1b5c35b86b9084602040bd871a8ccb0b0c42286a904163a6417a46479092148462b89d6869b39944c988290cbe17fc363832f069a170c2e48646869b0cbc40585ff0a42151c0918c87051e0a24145880d141a2ef441186650d061adc35c834d01660b4c4d78585129a0eb458287e6869b205440d834c8ccb202c2a386d30daa19946e280b305a626bc53b894d160a20626e2c7c70a761e6a5ffc6410aca2dac0d786d70d6e1ae41a682d30b0618545ff4dad819a36b26e1c6a91cb936962e68dda9b431aa4730406b858601aa58dc30916350dce35383729af73bb46ee45eb804217aa51fc9cf147d116622384589aa72f5c7494bff804e2ffa39ec4410e7921562078854985b0e6c61642ad8d52384a035c2ad00d5353e3548e5e9a771a5470b4b69804e2da2699c6951c1134be3538dd09a3f145c5de4b1983a62c62539c51914e50836161820c99831a9c70649ef8d4e27ba46fc2c311bd322e21b83c4990f202c14e832d101a17fc469c5210712066c469465d8cba14845de8c8714362b6c06887be990f00343df465d941a0b0c52888430a3a143c31984eb047615cc1908cb30c1602bc32e86a90d39315e4028a1b1c922b6a4b3c57113a5255601e822282470cd419c833f065e048c4358411905e0aac3ef4123865e259c19c8335024610442e185c91132315c44b44118672204441885ff039a14841a1834106fe09d43eb8889111e0cd43ad88990c8219d4208895508a22e64446852d09ae1582091c32f12ce0cd416181230b861d6c58ec84513ef0aac3e146478586202c323852114661b12091c33506720b0c2ff854706fe0cb45dc83851b921d6c09182ab13ee322c58e8c8699170b0c19a8d0f0eb62c944318b9108f615942088b990d1e0b345f6412385861d6c6e48bb9105a21145288cbb1d5e135c0914385870a202a643c1cd177a286c01e804d013211bc3e187bf0b7a1ec25dcc5210a3a143c4168b2109d52c9673883dd10c129464218bbd1059259e19c8335132622741978e211091048e02182c3141a0c744b38123190202940a4806f14a213cc5924a91961a1b545dc8a9098f7031c1c0810898eb0e944e846cd8dae06bc34384bf05bd104632083350d061b342d28411089126c62ec89b098af1aa4704875a8c8f2094323882298532ee45db8c1497d706c463a4b178d520bc24d7c9af18512c3635b86b906992a4636986d50c8a1e6a1a6c68506992886068801093a313e453f40c58c0615da05bc3ad0b9633242c080b7018a30b226ac4d513c126363188acc8ed318d45bc449d8afa127233dc16d027a00421fec395073616021e3c13d02da0df6288851f16b10a76182829c8593321c24e429d853a264c17d867a853b0c1c14e40939cae024c093429d93a20df42ff86c7091e0dec1fe86a904163b9c66082c911d6135c2f080431af608ac07c80fb0f260a743b48a210cb601bc207846f078d1da610586a907461fb2164c3d50bfe3304354820b1aca11ec6c38925075a0b2435d889d0896157e07c87f085931b4c31c87ed0ac60b2434743fd93a20df42ff8a910dee201449588eb09ae010c1e9898d125e0ff42af86bb113a351c4338a0d0ed1157e26b8043131a2dac49743fd8086135c4928e510bd203e41fe855f024d2a462ff899312562c341be8a910bfd2c3649585c515152a461e581af15171bec4974a1d95b639ea091c4d712ce048c09480fb1c7926362f6898c940f0e5c1cd85a293db11ec6fb49d193260c1c41449938dee17fa4aac3cb0c8217145c686750ce2168c211845f0ad625ea3b4c96709ae010c094812701461da2191c0a506451e66183889c8ed30c1c3f8476788322c5a3adc6a91515184e09e8dff1a4a02c4028848b16b117fe363837b091e0232234c251063d119600e849e87bb14a4232434d97d62aaa1a5c5e70c662c32118c141167e0c72046c08d046234c42348767012202344568c6f1156204c06387db1142229c1ee88871c461aec1a5834d065221444e888af03da07cc3b4870d0e5a06cc4c9810e87bb023445688ab012231bc11884690ece0cd440983dd0a063b7a1eec8ad018e2e4c24f8d97003a25541ee86131c290a4e13685a4846311a43b38091011a22b448082311c46221c40988ab0fb6228445385ff115e22a427c850109f61b14306830f03e607b435d87690e2230b414945ff866a1e62118c8ad18de204c45587db1142229c18689ed1066140c50388af03da07cc0f882cb018e2e4c24c849f1b2e2a14342868907661c443ad878b0c7a17fc1358230940f07a419a83311bae281c2f3833110a234cc31989d30866271c6ef49ed866a2a42340c6351171184e18687db114205346458a1c88d31d9c19a808d115631ec69888b30122) (ReplayFast.packedGroup 6 0x23e4062818f12261464362832d10ce1b3431286350ab2276c55d814113e9063e09b80c59516092c0c680c50dee23e437a818f060a0d2c2b88da711a50d2e53a83d0831f179c6b28d8713ba1bd40c7832d1521063e1a584a917790316545824b031a1bdc47c86f5060a359406285b70bc6063c33ccda71101178e6d38872831f177c350818f036a356a0c7c6c7065e210419685271192217c3628e350c4a0a046fa869719961d0c0c785428b6f1a84161820b13661d6c74385b70cf21b12062c305018a369c1e840c59a820314474891b173a24a2062c6a3020a1b1c1bd8ee705863504381832f1dae0cb42938ed30d8a38d431280c512d6003c2f1470385860dec48c8d4710be0cbc42085271192184c45f45d58c0a0c821e8c5d510f50ce64c9890a8497063419c889d067e0cd4082824b10e61a8c381424b867e0cd40828a8b07020cb419786f70e1e0f441258d5b10f51c3e37a870e95233b4c42f470f905e21043878ed695171b1c1bd86f701190f4635183d10586149c18e86c506361f246748a1d98be0be24d7c3c70fe10df64c3852500a20df2193c3271091261e1618b211a1e276a1bec7f101aa349213dc37d04f5259e2b585a291a71a843ef84891d791e660fd8b2c804f1e642584021804e00841f248c981aa20da3ccc4af01aa0e7212dcc8b078a10d412d474981a61fc239ec98713891b3631a86251db6276a0c6c18d10521b34363837b0122146426689690fe11c6e32085c50b451b360c68913011e24bc363837b10521bec0484665806e07b46d5418d831a0dec36386f7012106361bd8993103e1bdc192832d065e2044406880b15620632328c32f101506360c6848d81aa205a208c6130a4a14545ac4343804e00942d341379516023e035808f018e04dc197848c826f104447c408f882201ac363848f06f60cd41a18341067204dc3cc889d11121f5c44780c7011e0cbc63d854713ce0dfc1c080f701c22adc586866511321cec3648897055e3be438d441180d60cbc3288411018e1232208c65100d60c2c2ff832f020a123c19a833f06860d040638737170a0cb41bf838102122adc07086cd08211c6e54286771a4e3562366c5470cbe0b0c5dc86c90d9a2ef449c8be1161a199458e46cd90b2218c58685c30cc91b26354820b05f119963208b990cea01f43cd4651865e01ac08286c7091e0dec2ff89931092275c290865104f61fc232ec13902dd09ee40282c7027a0aac190827b047625341bb816f078e06640288cdd13b51946290880514360744026816f02e604f406d4577872a0e6c46485c90b091236035830b170a2f1c035830b17d63bb42ff85471521108e30485768377313c54e4123815e1232035c4230ca201ac192865d109d01ae14e81230bfe151c19784231c5a148477689e7177a01ac02c805d05122e9463886450376222444b86d30ce21d245c889ae80d70a742ff8123084601ac15888db1c5a279c2908bbd1ba63bb44e783251112225c332828f0e79199614e85ff0246108c0358547065e273c71685210cc901ae0358423064a21aa332c9670711194612089e68847194436385ff132601ac19786c906f61c6c29084230b920cb43328647964a051c3db44238e3617fc2908651039a1b34363829d1326048c035832f0d92151c1bd89cf1dda234c211828f05120ac446d8dd30c8e32a45de83930e7a1efa323c8db01e6214c1588eed139e017c5828755164a191c3a1820501661d360ef89c088470a7409185ff0a8e0cbc366871b1dda0e240bf8a1d00b219140dd86d30ce219d43a4874d0d6e1ae4211877d0f22142460e4a1d824617fc2a3832f053a1b344e7852112cf2b1c4b348d3939e0a2c1c48ac712ce1914338471b8d8e264c035832f0d920cb4416871b0b861724422873b10851c6e366829d0bfe048c197832d1ba6236c158882d0e360a14147828911a62944421851d0a1e07dc5bf84ea91a720d43e5883b0e7b03cc582471b8d9a0a742ff8123065e0cb441688351076151c1c4817f0e36211439d8843172228742a3871b108a05fc3e589670e7a183433a86390d8a14742878ebb09d51946197880b0d9a1b1c14e8993024601ac364832d101a194441182b111b6374c469828f051203cc2e4881510361f1c582c05f0eaa191c23d820503be078c43b8cbe91a70a742ff8123065e202c19688d31019287602c864503761b4c3388749135f1ae4605496782fe1cf433b46cd8d8e01ac197837b105e203c1968ec710991b261bd882910923bc44eb466599522ef43df417f82ee2ebc34382de82fb05fc0be8a2505bd0b261d986150591191e32086cd16d501ae035832f0bfe151c091837b1c46279c19285210fae223c444865d0c8e0a3c14486c91132199429d85390e5a1e6c1698ba3112e1cee2ec89668d9322244478bff0e75197644e85bb0b86172444c8967112d191e14e8123071201ac1928889111e1f5c2ff837b1c46148419785470e362264332853b0a72191c02c8645037619d433886d30e92108c65746478cba191a332c20b0d521b5c31c87ed145a1a64667465d82f61b2439e86748c8f2ebc39e834d958e19da035c5ff1326197c091834d065e191c363837b065a26bc7768665051e0a2432e806b141a29dc29089f9143929de1bd8e9d108901ae14282c310c61f3c42986a904160bd403580e101f2))) (q (q (ReplayFast.packedGroup 6 0x25aa0d4c62315dd068616383228203068405b837b020a201448986e90a3e02cc05f8849103a1b14125848706e204046bc81a9157204fc3f841a983ba01bc0b687c90351040605b8913100a041408088f9028227c420a451f8dd224740d086e7016e244c0828c8f110623e41b586a705862834590831d11fa1f24362879f0496196451a430b83ee0252125c6351c5d068637289d681c707c459a40b786f60c2c05b8a95061602dc192889f065a21a4197884b1012068450d851f036a0c2c05b832f065a21a4192889f109620240d08a1b0a3e14fc4998905054201c406388d9120e201c1258389156e17ac4b1860d0c6618b449389310b9233246b3828912c225641da80e28bd7031c46c81e903ee0b54493868d0bd60064531451f9096013448f8dbd03a20fb6358816e834302dc185853f12660cbc06388d9120e201c12588850562147c0d081b1036a0e1c48f8dbd0df61abc1f689308a3f0c2c05b8885018e092c28f461383e6319a29fc30b016e0dec197884b065a21a4192889f018e14fc44289f9058638d437b81050a862a2427c86c50c4a1ef46b58cdd0c2514fe05b830b0dee247c0da824b071202dc185832f10960cb44348325113e38d429f89270dea24c446c8907100e0a3c558453f9a3e03ae5ac87bc816f0c140758e2d01d61e54075898713ba1ba419280b686e314fc67741a98d4e081c1b882f8816f279c44a824b01ee0e241448d3d018e2e4c55b8beb0212223c44487d70352296c3628bbd0c1a225c05b896112b2005c071c1ed01c5277619280eb0dce226a3cac1b50dd233c2209c2b91c0906a65eb85f30c4a30a420940eb8f2a06a43ca81b501d60b0c185836b1646343c374832d10be2c8453a8df4929b02a4179479581d627bc07080c7021106a637481a881d7092c07581b50dd2369c43d43ed950a17243ca40eb930e092c1c483ed17d60a24518894d018e03ac55b495997262f9c395872d0e3a2e8c5388017007103ae08486e910f603ac5c98d3d10ea21bc5f3872b0e3a27744ce860d0c66006443e80b7007125364c386e917ce092c2478105129a031c5f28ab711ae2a9c39b80e901ca077c00b89589463092c6dc80c70a3d0fb65a98241130e2f9c12583890dd22c744a68be5156e235c0748a3107d92d4e3738ea696570cb430e4b1d8dce22022d6c50109f612542d64b0583c6077c2c147958cee359c6648bdf0f29147e46b8aa703f607a464945118a3e144420d4795951e0ed423182dd18921e5255cc171011205b230ecb5316ae187443249878dca261a53ac2ab0815261e192889d065a219c1978849049638d453a888306d6261a558c0c704962f9407280e905620a2438b8aa71df2319a548c4f914d52a2e42f88e3194a245a52fc5011a19293e5958b630c3a248a510c36b05e127d66748c5e93bb1b143cdc4f91511092e125830b066a0cbc192884b113e0aac3de424b8dca0e0412543578b861692125c0c7060a11ec3cd8e8b06160cd4247810506fe0cbc192824b156e042439b8a89133a038407684f9003227744f789e701ee223c5de86e7112e226c3748357112927760638305133a006454484f9020a123c39b8325065a0dfc23d879b1d160c2c43a884d177a21f43738881127a1ba443d835786ae016413885eb150a19c2125c305020a212444e82ab13ba092c4f749dd818e220c076810893671ba42a049af818231e23b9c4610aad1d3e33a85550c721d3a1abc381149e0d5c2308a3b0ee6155c3078b6e9327297c36246079c6a25aa13ec60704fa19624b5c41b12d5260623e8498927b24f439d893692d7003c3b5494d91e6234e0da8bd68f3f0b0c364479b830a3b42387c17917e11c0e27989808d9b18e4598467b8c0e317a11ac235181d16b661685848a133bb45e38b0d0f361b521e3c17102da01344ec430b865e17fc047830b064a33e2185c5ad018a0c2c2ff8547011e123c08280c7065a1cdc5c286fb124623fc4238865161a14841e38b530282142419a833f063a0b0c44043c7878e211a2f1c4f903d22c6a284c4e3020a123c39b80c70daa300c5318c4317a22fb41da85090ace33343cf45ad8af217fc04786fb065e0cb44238ae3078f1484362434b886e0f0a09bc13706f60d2c40f832f107e07341968e2710ba2c4c1e387cc869704dc37d834a89ab0eb42e68da507a30b4c664434b826e023c19c832f108e073429083251136288433d4339826e023c37d8826831b003440b41378d8e0dec04885ff103d03160c68137091e0d2c062427b85ba0b7c10081ff155103160c686c706f616b40c68339026e0314363837b065e2124196886704f623e219cc137091e0634363837b065e20742d68137031a0cbc424832d10ce0ce447c4137831a04da1bec3bf100a38c469a88be84f720147188ab904f60e7219cc80506fa0d9c718894d135d063e00e899c831b063c19f80c5031a04140fc8da6831f063c3ea80c50672133c4c9832f105e216c1e84339831e264c062818d020a07e443c833f0dee0ce42998c84831f03143518ac309aa063a2dbc86316b21f0a24dc84d16b21f7a1e8cea1004d092e4fc80fe831f1b1c1bd808c826f1b1c1bd8913026e0232062c18f018a1b1c1bd824b0bfe0d2c759424b818a063c37d892f011e372a0c7c0c5031e1b1c2ff824b065a126c1a5c32f1039092e1bd8900831f) (ReplayFast.packedGroup 6 0x25ea657c8f1134624844bf8939125223ec3fd8caf104a0c2405f81ab0212250419788b1158e258436281f103e61bac431892d0c4a18d407384fd1bd230b465a8a4c995f23c44d1897f127224a447d88cd0ff60cc4197886311621bac362892d0c4a18d44c38de911ce134449f498788b613b475c85330a0a1554695819f17f2261c33a4bf383ee38fa4d1c8f1177a218c4d1884517120f746f48d9f028233e208cc1c5023226b2176c4d105d92ea60a08d9e93472ef470d48f191e224ac4bf89a317522ef449c49a397e624b44d18845065e335a4d1cbf3125a268c4878caf016e335e37588b097e714cc5f94ccd80f62fe2657cec9104931c63098b9497e72fcc4d1890f016625fc4948b9311f623343fd8bd318e232bc0d988251d9206b44224caf97f21b444c38aab0a9e19d2638c97f1252268c4878bf301662e4c47d88cd0ff615542308ac719992fce4d1890f11e224ac059897f12522e4c5d488fb119a1fec29b8bd318e2211476488250612068c5f98c090daa28945de86b705aa2484309878a98e3140c6384ba99346243c478892b12fe24a405988fb119a218c6778b93195e226466b86eb125a2b1c6818d110a6e2f4c69a879d0d6e2ea269ac77f079a3a42693c20511ad34463fd88cd11f625fc4948b9300b214cc666cbd31a19016602c8ccc9a1b2fe44c386709a0725fc494845b172623ec46687fb0cee19bc1428287051a340c29b8c9d033605e41c8835910fe0bfc0bf4d038c7a0e9c2808bf899df218c6778cf986522262677c8f1125625fc4948aff1272268c4318b890d8a18c46f481470662211405680da99af218c66ac32d116133361468b6c997f057458e4caf8652218a478c547184e268c4878825016e23c2613c6f9184d32a6412897f195e24a24d1c9a311320cac6544caf879e1b9449649a39346218c1988ca9994621124d1c7c3134622c465188909347328c42280d3104a06ac05282c7016625fc49488cd0ffa1fec4d18a31125a0f3c3628a53063a18d443f8335136a37a40388109157603a429684211b09328e06a87c2992726d40378c8f82720c724bfc97f0dfa22c2643c3591bc5321602689b513ed1cf61df84d10e7925fe2a3832f065a2114431862d12da243c2ff86e7125908c643187fd009a01442db8a01046111b635d897e87eb11b426483f498f703a4084870f02f6250a0cec0e9033a042263cc6251bd131c60cf8552952f140c54b4c6f874a1622635c92d018a22c2633c899064a22c254cc0f9058a2c1c1b9423f953201bc026823f0549318e0a085b6989f2c740b740ad815a313a62bc3bf0a4e3282627cc5707ba37a428b87c301a204fc6cf40ad80861ab43fe86210ae629141ce8c4f01a2072c375811f01f202ac05686ab0d39313e32f89390b7622c46318573189d318e458832f108a197c49c8dbb18af347c71a8de8989f274c6dd4c298df21bdc613c6e50121302e06b817292eb130c26080e712e9149629283bb1941300e02185e10451172e2e685cb1a6222d25f3c2b30d761a3a5a9c5db1a761d6a558c141167e0f1a54ac3bb1bd912b6340885089530a2c33b44a38836003c1ce83a1095d09de2a386c716ae133c4528d311a0a22c43508d650cbe1f743598277115e15c414086210946275464684a9095a312c4618b53110d09de2a386c716ae133c6b286b3114a34c468288b10d42204c5ae8277180618343628e871562318a13bcd311a0a22c43638b5d1026197c3ed88a703d207b413b886d0562369c0768351069e0b845f38a9484ef1a8410582770449300e6988d05116214cc60185cb0d06160a601c5cb0da218e42d785630b052d766378b5c8bcf179c60586e519aa1bdc6014c0b98161a5c2b98c3d1b31302e1df8a15138a18841278c3d096d300e45288b7115a368c6984bff8d76309a5f8c6f70dca2d5a5f3c035036604325efc0bf1b111a063128680977307a40f8899704592e760ca831c96c70ca44434b57811a22da188c97b0e622dcc3a2831096a730fc4364a798d4229e23cbc77b0f2d2cd629984c6962f031435683390d8e0cbc58b880a86730ce440f4b1786f60cb4741880c94430b0c58b49678d4e2882393c3f908a219d2214c63b12cd011e4e0801b05620cc4023828d050e10a410288d705c2335c5fa44298ea21d54386805f013a0d4446d4047849219c433b84290c8a01dc0238ca30e4e0d443a982051b5d2c8e4da8ce8853308ec14c825c963b056c11c8d8095df1a946b84aed818a245405b882a9563031c05f88ab0a4e20ca54acc6b0409093e1278a7590a20cc4536c9631065093e3e280a5014e03547118321049e1b142898523117928c605280a71b1d27c620684190c6d277623d89d70a721e2c4a9878101e20f3426249d788f628b426080f112e9273626184c101e62da24c3c6d10dae099c64a496381aa1f12208c0d50821256642e8527029a06d442c8853064a213c362861d09c6121c0a08ccb0a5a154c210850b0f421c5435b8d030daa213419a8aec920b031443386f910a123e61d685cd133202f406685ad14d9223e01589cc903b082472047d78f8616fc3df479f89de12d23cac18b01fd1bd60c188da8c9b07540e280908c470f2c2e385a68bd705e46db43ab80660eac1f3453f884e160228fc4471a221932080c6e50201128e2518cc688230b1c2084323890e)) (q (ReplayFast.packedGroup 6 0x66c0ee810d001a20dc0b586eb10121bf42998b3506a20d3c4008cf3089232745b4470382d60c0c00680ed18f6042c08480790a96130c4a1868d09060b8413689c1002e077c5a54375860603a40d18108824300a401581270242223a0aec7e10fd6007c1d68d671876184c5cf4121833605ac006812105fe00b401480b301ba27040b2815d039607a43e28e29065a1edc111828507120cd470f4121801a00a4015837501221c0c3e080d703960482381c44b0166223a225c16b005a00a400689c1066207a44c787b686eb003422583750f81112e014802b001a035c09081cb0f8a0cb455e893f0f6e1a6c3498cf886eb0cbc14cc6eb0fb905ae3ea806902d60c3414c86a700ce112c1ba8dc88b6f0c943e2444b8faa0a64354805902d61a9c40486bb005600b4177833516d620044f987050fe90a6622589bd053112ae37587bc889705ac14c87d5005e00b401586bb05ea0bbc34c83350dfa20045b587fd15f616e214cc00d0f8a05ac1868e2882d71f54034806700c200b40158ae508961f54015802d00ce01840348ae519821aa43518299066a0d64404800d0f8a016434984ab0f8205ac1c185210df625b440086410dae0cb429687b7199638d4722416b901200343e2806900ce01842ff89890a4e05aa255c00d065e1f121c1c00d06231f3417dc0b7026d0a666e487d4846301a44b6831b1a1e33a4715841a82d73a140b0c32d0fa1016602c891902c205aa0bdc31b063e0b1c38141619cd60cb4448886302c2016448c81cd0a423b240b9816d00a2318a0b0c161116239ac0bd8161116208c4431889100b2246428c86c50c6a18946f487fd19462ac2118c16119a905ee41280591232243c05b816b8dfe22c20b0c0590dfe246204ec57d09221a3a02cc059013a209465483091255027602c809d10fe0bec45882ff0df224aa04ec0590e2624ac18388b1196a0584473897f1252027427c88cd0ff614cc0b580e1145a243c29385230a2621146f485f3098615442a986850902067c68c875c82d71ff402c871312560c1c4588043013a13e44d681c5023e049c05984ab1512243a0b0c0590e2624ac18388b112fe24a404e84f908b615443758533125902b65a38a0d0389016604e84f90b6e01642948523087610e4422890f0662032c4318aa103d21e3202cc5b70706209404e84f90ffa01640a683310656218c44c80ad1bd213c42898a53121e032c55081e9053e1b0c12c8239041e07141118b45007a26d2056c09d0a8e2e6c11d8625053e097456787c303a600f406982c7023e02a46c740598b6e027442285171bd2016444c80ad066a1bac5ba892c815b027442285171bd2016444c832910c60e0c4128e010b6d01661c18825013a21142db805902c605a44fb8a5310fe072c3fe8335136a236c0438b0080b316dc422823110c60274293890f07062094389892b09f225fc4948b610be6072c1bd88fb119a1fec375892d02d602b402c817b0d7214c40b085510daa34645d78461062105ee3fd88cd11f625fc494838306f6016404e84f91d72233447d879d1a6901662008058815b25fc49480ad15fd016669e8bd308ae18640bd867700b20a1c587416b92fe24a447d87fb124224e40f886170b0633bc2c480b3019a0ecc0b58c2d02562dca118c7fd0c4a08c414c45b7813a22c4196832f064a211444c85170a5216da389c547184d0e0e04e83830e261e6c4874713813a1c4c375892d09f2149c42289a3835625ba478c1f112c110261ac8408870702fc06383828e2722c405b832f0707243c293884484631ff4642409d813a24ac37c86e518d5027604e82310e26243a04ec231121e0e0c4bf89a3127232bc422892111e223343fd8c550b12160c1d2801b0d061a242b48a4d136e12d4349896d19f2218c194832d113222c4375892d13e614cc19a84c3063633a4070809d18be033c17c80ed10fd31561698383995e211447887fd070624b437588b1064a0cb444c886315621b1471a8c78870708c44878c5512fe268c49c8caf108a248435688f10a8e1b1c3898383074a29344db84b508f21a4c29984c301c233e4431832903e222644e0887f13c61c1a67cc60719af18944b64713995e1c4c422438392fe24a447d88cd0ff61624619858103e207cc0f686830d12218c66b845b07ce19dc337807b04d22d9c64e86d5175e0e0c4a74cd78d8e151c46687fb0a6627cc4ba8335104a38040484c558462243c4bf8929134624e46578845124223c447d87fd0ff6107422b86150cee19bc1348c55087e07c4431896d0c4a37a45588899064a22c4375892d174e253c33ec5330cf931564d1892112fe24a430a893908ae19dc3378269080623ec3fd85510aae05ec03f87350f7614cc327423192fe24a44d189391242335c1188501059108c64d1892112fe24e4494823119ae33bc0f681f3172623ec46687fb19f2332461d8c5499f332bc422848f0a8e1b1c04681e9134624840f88863053e2a3447887fd0afa1b143128de91562226423d8be699df25fc4948b9311f623344cc8ba3075a34d266bc97f1346248449c8caf108a123c11885470d8e023447888fb0ff6031c05e80cd104a072c0b6812b16e60b4c24985ad092e0ecc6168c67958e160a118c92d0dd622c4496832d195e21144788c67046234943e14caf995e327c4874cb58dd624b2638c71718e2) (q (ReplayFast.packedGroup 6 0x1622efcc8d00b117766a780588bb725c402c45d99a6601622ebcb4d00b1174e69d80588b73395c02c42ad855a01622dbcdc300b116d66d080588b671fb402c45b18c3e01621f5c3eb00b116be63480588b3b1e4c02c4281850201622c9c9d500b115d654380588ae31f6402c415182a20162288cb6500b1137e60b80588953164c02c446994960162225ca5900b1082610480588863195c02c442d8caa0162105c20b00b1106e352805887a71a8402c43838bb6016219bc5d900b10a662ef80588463178402c420f8d5201620edc5dd00b106362eb805882d7166c10741638b3619620b0c59b165d057e2dc805882bb16cc02c41218b620162034c5b500b1019e2d7805880c3166c49c402f8aea0162016c57100b100ae2cd83d28053166c2f8401f9296016200ac59b0d55003600f8015100a00343e280c50dca1ef200fc0150df2201200ac16b002a0bfc015802900c20484288800d065a1edc37d8bbd0ff21ba4400837b02d60ac416b806900ce00bc01687e10fd620241bb865b067e0e0c00f8231031a1a6434a870317d616e413d805882430184014800d02422024196838319ae1eda090c6e900290186014800d1d49007e26680d7003d00ae015802980521f72015c00d1c5100a637f8014803f00a401589fa802b005400682990f9a007c0b580cb13820cc40904015801a0a643e68837003e140c0a6801500ce0184014802b03b611ec72c8498824307a421887b6803f00343e0812102be02cc00f800d0f8a20dc0b582d70d5a24d400a8091138207a419687b702c206940db82b105321f345c9802d0fc21fac373880102c62ef43fc8ef902ba1f9c6018a3f00b10586016802919220e2200fc00d0f8a00540b5883701660cb43db89c103d20a643e68b93012200b43f0801f067a0dfc373880102c62ef43fc85c902ba1f9c6018059133a15fc4be415f824200343e287c102c210b40cd816b05ae1ab449a800d106e1f1414c87cd005a00a43f5801f0482057c46d88d7071209941428223045607a40fb85bb13821fe406680bd0b5a106c77d8c3912a1057e216816b001a1f14034806700c20cd419b815f15c9106e2e4816b05ae1ab449a82b1001a0a643e688371df234f43f087eb003e27045ca80bd0b5a155c2a9846117b9057e71a815f0836145c0a086c508d205c20afc62504761b140af831e885b10b400a416380d2019c03085170a52106c312844b15ca097c11d81631b1e0c7c34c86df0c15112e00685b68243005400687c1039605ac014802b024207a472c89c082430484218c02d0052263a090c16b0532048435684dd005a00a43e88431016627040f481f1045217a43fc4431801a1f0400a81cb085b00a4015811e85330a641bd8121002a13443f3800d106e10b43e0844b1bd62924299845b178510b60b5806900ce018406b81cb0dd6149c6058809187e2b944b687430f190a6600a816b012200343e2812109a21f9c41b802d00520a6436286e70c1a200422d85cf0cee12a414287b7177a189431a841b078a29340598ab513810a6600685271d4907761238676802b05ac0c683030242003441b86ad01da13840ee87bd002a02cc14c8108802b00340b58837031a0c0c356812109c2077407680150bd6043200ac16b031a0c0c00a8da6802f0f343c18204802b003441b816b031a0c0c07686ad0242138426f8015098614bc296894903ba1ef424783d5066a10b43fe83cd0d4a1dfc3c086e30ef218e4329880107aa00bc01687e10fd6178463485b50ff2158c2e48b9f002e1604337841f076d10b6006883702d6063418180ed0d5a048427084df002a130c29a894903ba1ef42168017158a0f543f5826d0b42259403d807d0cea1c4a216c16b06061674562401582d6003441b830303ba1ef41ea80ed08f21a3470282e1066a10b429a84b90eae06cc084810d002a01ec03e855709f2174c02c81ff08621f5c1df84b4886313e434484790fd6007c21884b5074a0efc3fc8a2f0b0210ac5c345d3824200bc01686a50ba631a431c86530ff220043cdc5c90ce91d5e136816b06061fac00f872b0e3a17ac084810d002a00e22f5c00d0f7a0a660da8298885b05ac181868d1c0a03b4170826d0902120c3448479001a20dc0ee87bd07aa131c3ab81ff01ea10b45a580170186042a00bc16b002a005c4e0442d8fc2007c38785eb002a10b207ac1b301e91e16520801d0b011d5e136833507aa0484017802d0fc21fac3fe83cd0d4a1e143c087570ba6194c400820518d2077c3fc85c9173e160a2e9c6a500ce1b8c626854107de1e7a0eec16b01da14cc59a84c30d1a1a141708c450b4218e43fe85e1189904860ee816b02420634181800d106e03b42e981b512de04342ab807d02d603b418181b50212043400a800d0f7a25143f58da70676259454087138dce20022e9c121031a077400688370fba174c2554703818631722e9c16b0606369c07682b105c209b43f0801f0a662cd41a8896f0aa2130c0d986850902311431c85a10ffa11645b48c4d0c7a0f5c65588010ba61fe20eec16b0242063418181dd1b4e05aa0eec00d106e04840c6816b0e0602cc27c81dd13421f3405b8a3d0fba14cc25541dd801a20dc090818d0e0602cc27c806103ba1c4c0b986c50f1b10f420d862500a91c4e00680bf0f8107760b58121031a0c0c03380ed00c2) (ReplayFast.packedGroup 6 0x20143c4487f915a088c0f48aa70166032c4208a230722047c19a8d548ad71ffc48e85ff115a260c5e580ab121611ec26a88e3008615ac431822b0bd2245c2b28d4717ce217c006889490c70e2c39d862981f60bba2b5c7ff123a1354471804308f619042e181fb040e2cb42d2821b038a245c2b186830ad617a45b589d3066a217c314833117d918a605980cb023e210407d873b1bc5135632085c30796330c0d742838c821352055c90b123a0a0c34a862910f60bfc05588630bb618e426acbff09a9218e0fd887b1b3a1352055c2ff055e22b448b85c9015607ec10482dd05c2071419a80e107222d1410b885f023e185c1f1c1f101662582055c2ff122e172434a869907c6010c11880ab0456048442f82850c7231fa1f1c2ff122e172434a8699115a238c45f83ad015600c41f183c900d2088445884d598562252055c8ad053e088c0f48aa7106e02cc06580ab1082288c08f4283915a242c48e84d505fe21ec0a881d3007a16dc19b823109ba245c14188e289ab22b426a81fb0416082443d81c51b3a235c44a833507220c745a2873b02721cce3c4885e89ab21fc4318917115a242c448887b09aa195c47183ad1162225445f829f0e6522fe48b885f0c2e2a2a399c223007a1d5c1c881cb0e662102458c32908da287c42f829f044600c425f83e289ab22b40f48aa70166032c4208a231162038408f8b190062010c10e88e307220eb426a875707ce22543318bfe9163287c46d8895066a22661c8831d02721cea448c90b0fe623140a8820f0bba01c401e82f51afa088c070889503d22e945ca8877162a28b2431c8ad121600b42f0833710c622445a881e9106e226443d80f90b69226642f8aa701960ca44208895027a0c846b28ae102b922462f081fb0416082443d81c51b3a235c44a833507220c6c1088c5f0c421a82431c5e110be0cdc45680430b6e0ca4198886310f521fe45685bb0b9e17244718917008617842db885f10f60bfc194833110c722544208a2314322014153839104560cd467045ff9216218c2ff8c2b19e117fe2ff832d10be0cbc420891f083602dc4108cf110fe1b0c28b85d70c0d21fe4b98adb078e1e4c09c831b047201ba431c90b0bfe2f8c43189171a8e217c43f8cf0911f2a6457a837304fe018c575487f816e208419788411c6a25cc41b813d058e2d6428b83c690c739cc197884119e238d468f8b808fff1ab454180c513d51e2619888408e272bf4178467998760334616461d854e2bc21aec73b0721016644d88b30d92218c37c892f00b20bfc4408a53002202bc1ae8a5305fe22021aec0110fae029438940598d9224c444d88b310c620744388a3300b22b8c5278bcb0a8e0cc44238d0f1cde0d742a1405980b2209c43887890482187419a83590cf11e2640e86f9125e2f2c41385790c1a219431b81f1086a2904299878911020d645298409041e1f2450e4789954e03b40598dd9098514fe10782f880b3207437c892f1796183429f888106b21024006861d18be07c452080588a7f15e4306853f066a187412081f10c6e2a9c198843d0166299c423461d90e20c743eb861c8a7f1ffc468853311b603cc46b89f30dae07ec34186850d721adc13784c1079216840ae84590f1216ec29f855090c721c4498860d08321814204888119d21ff419a8071149e18745e5886305fe07c4520853311ae27cc36b86830d0a09bc2c185cd139921c6163801090c71be449748459bc63792412c1c515e21d5c5a2481d8a46144c5fd40ad8eae01bc4388390801b00340564119801a0462404c00d197d20160068c928e7b003439e423f801a08fa400c00d189d1936006864c8ffb003459147fb801a2ac23fcc00d16391fd60068a9484ff003413f43c7801a0f1a013c00d004d024e00680928fdb003477547eb801a22fa2eec00d0bb91f9e0068e36838b00340e245b7801a16da3f0c00d17f91f760068bee85ef003417b415b801a056a3ecc00d1895054600681508ed700343b547d7801a233a3eac00d167d1f4600688c2873b00341ce43a3801a0e8a20ac00d08291f0e00689b8882f003420b43a1801a0e82205c00d08151e7e0068af68f270034500478d801a277a3c1c00d13b11d6e0068a1a8eaf00344da406f801a01ba39dc00d134d1c4e59b8bfa8d931bac45946ab8662211a2cdc537175e154a238c0bf18d90eae006848f082e1f043f48b13117d0c460068455102e0dec2058415082e1b1c04883ab06211156006840b082a105c238845513b511c623886ad018a04043de447186f634a222ac37b04050eae2a384cd14e6128a101c7c51c521f14197800d0f8a02dc3e6830907420e8c3d387750726105c3e087e9004e22fc1d588370df61ba426480110f7a1ec42e78dbf0fbe237c34e8203041d0eae00683090f8a02dc3e684170fd20e841d586ad0746151c0da8109065a1edc7428d2f01da1f7a1d5c00d082e02cc05f87e9117d0d062f6847119d906be1e585c70c8228240708d23035d080e1e581af0c822e3438d8429068228242d4856d01ce080c3a8879d0e1a11541d544238b36108a13ec59b04f9016651080588d53207402c46a594f20162350c9b100b1196657780588caf300c02c465596a60162329c59b16f9024e04980588c3f1b2402c45f18eb601622f5cd8700b1178639d805887f70fec02c420d841a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241c37880470546206c46988a70de6241a151c5e50a86229c32482a30bad192602189950baf0cb442c454385522b421fac0b711de00ac1fa44118886111c2d142778c4a175a12fc96d1c6a2e2a057c08d012202bc57680c512660cb4192832f1aa2227442584110f79093e5b48adc815f023445a8091008e2d5c45b80af066220cc2938277004e12243e240af808e22dc04688b516ae02440578527049e121c13b8026849f2d5c256896c815f21445ab808d116a22dc04880471c4602bc340851304ee24fc3ea80d919ba029418e81990a8502be5ab808d116a22dc04880470d8a148c2898c3d04ee22f42f3825f16fe0974127805300ca018c057862b858e1f12057cd8f063632cc057837713c22c0a12fc08d116a2d5c02380910d8a144c29188bd187a204c41980bf16ba097c16a8aa7055e21b418d836910bd097e0f4825f0116014a046c091008e023440988b716ae18ac27c8527134620ca315c649011a1ab474286c510a21c1c19483310cbe18ac443883317523002324c08d0d5a2d5c7428a74811b0234765808d008e22540da86ad0c91023644a80b70d5a023448a8527065a3a14434408d811a149c356832d1d0a011c44a80b70d5a24044ac489581222c5c415487b86120c1c409485f85420a5c0374509838a081c52e89ac803f142400f484195721e0c0b6483781f227ba410c5ed1a351fce1628dce8f2f083c6be4463883e0edc3cb84628d6b08c402185b683b7076c35a478980560bb2399c02d0d39067634c815e81570a2419d8388808f02ac0ce804710be0cc41948841112a23240d3c513081a2ea2023c19d10be230c05587ff034e1ccc43d891d115a260c5e5804714e637d420e87f3122e0f04318882111921e22410c4b5159617a466347f39042123c48e87f303e2172432a861713820e9400d80b3016a2b2c2c183d5046f15a45da404790f60ac441083090fe6231447985f3106e2334467891703e2172432a861706521c0c16a88bf0b0602d42b48237008d233e31083370b2520de6a388368e6722b4399885f06522254161835914a610244b689f51bc9069e0ce88c301561ffc42f88ad123a069c1d288cf1bde245c32a8bca919f069c42f88cd12391676244859c919b22b437e891b074a195441bc9170c420cc4466465583e2172430b8588834f217c0d385270f1118be3108d6887e71e7c3c641a7834e122441b41a7834e12d213dc1c5024d067646180ab0ffe067432a8a730d8a2ef431a8df5090e20dc4b480d309a234da0d3c0d3106d067605587ff1186195453988ad0dfa246c48e8821177a245c4c183f31082067443d832b112a0b0c1ac8a530be21e646f2419d904202fc45686fd12360c2453982410fe6231447982b1033a170c32089c1177a1b1448b860d03e622fc338866f010609ea0cec2b1104202fc1848a730fe6231447985e1122e17244e081f303da1b1430688bf034e067467b8aa90e2e18bc17048bf869e191456b88d6834f043c08581a715510fce3ff891d0156230c45686fd1236234432a829f151a37d468f896d122e18342e483f30b020e944648a4c87e71ffc05588c30caa22b437e829f11a22a346fa8d1f122e2474184896d0c1a246c2e488cf03da07cc2438a730fe623142b18565117e22545d288e310f6082c1078223044a1a74464802707e60f144db48e39b3a287c10280e51799233e2c188cf0b1123463ff891d0156230c32a8a73115a1bf448d81e903ee245c41b85c90912234442088c911bf12d41d28ac70b11234605f830905aa1a2c6334655915a0a7c48e840f0c4a25b4420865504762dfc204825d03d221ec615883700a60c8451889c1015202fc58c88208cab18944b686551081233e1d2868b149a02cc16a48cd92da2102461c0ab065e21046788e73117f25b42938e350c4a23243fd8df491630fa41d28ce500d122464e584231a5d195619588948bff1d5c18e45098caa00f43cf428383f6057a098c2b3019a032c05e823302620c62055c5ff115a2f2c4c1890b01560a0c43d88ad0ffe24744108309018e1424084810b033622c403c8baf117e22541ac8a5305860e446f285f1042208640fd85c3112122fe3f988f306562e940de45098ffe247406387f301c226b445f889506562e941948b8f1082217c0ad829f07220cd43cf80710a1122fe070835905860bbc2f881fb0b8619046f9821a85071ffc48e80ab10420c2448580c7050600c4076810a91632314479868517922c32448c641165a16944af891685071ffc48e80ab10420c2415885ff050607ec43fc0ed05c10a0e4858821018e247418489c103d20ac44568bcb13061fcc46288f30506089c43f83370462245c4718a851acd21fe2dd890b1042031c48e830913820ac43f988c511e619042b5887f150a245c2f48ce311c521fe42f86410b760ac406387f3118a23cc338866f010621fc48b85651df2251c13dc27b06a2253a43fc7f311e617a45de88e309f22d844c0849f07ae270a2b5c247048619c2141c1e9050a0a7c42f822903e2091c2dd89170ce2190419b40ab8bfe22b45e5898312161ffc48e80ab0c8215ac43d82ff17fe22541418891115a21fc01e875718560e4418d81cb038a210411c833110bd0a0e320891d10f62ffc44a82b105fe07ec0b582dd066a0a0c18d4891979619045ff8895053e0a9c14d885f0506) (ReplayFast.packedGroup 6 0x106407543ed92de1ac440483ed1ad60504400804d0faa17fa1f6c05107d91ac64b786ed0d621fe24b7c5171d612596057855892bf08ec617484586b2211452942458cea091433749598bd22712331cbbd0ab213221e3c6c5081e0f1a2d1c73b054e04e42ff451f879615941d689ed15d22a6c2d18aa514560f7c0c1826f145e198c28f43f39c060fca2dac69f088a32e21fdc5b501f20fea4a9c5c718b525460e8806e91770d8c07e82ee907b1b9448943c7883214aa0cccd6500cd05a60a08d0f1dc20596712895112be25646c78321078e08e40b2895302d2013402887cd00de232c0cc8cdc82cb02cc43c881f12b20c8411c82b10602090419a837b1182066c3c18165117601c441e86e717ca24441c489c1051231740f688a692a729a44a9816e92bf2c4c1e38959858e1f321e3cd8f078e145c4a9c529118d2546712836905860dac1b38d8f00de1ab41bd804d122a38d405786f70ab20744534494f8082089a4a5cb9d0dc5206e107881a927318643ce48418282210249bc50f0a321bda49ac4870a1a24ea496c0cb132124ae6cf8b3902e124865c483dd001d216e198882f01aa1f7a0d3c0870445024612089210cbe24dc43e86ad034e34fc0488960834f07c443e4091820a02cc356848f017e20bc42d809103e221f41ee8b8916f2293449f83bf09c1024605f882f091e216c05982410122351c43e83dd17122de40d38a02812302fc196886d0dd62214247885b0166090432f8533125a21cc048887d126e2484495890992121622496c10501661ab41ea85cf08b63274270810719a212da495c1050cbe24dc43e824112421ab43e9886f09c20f5419681f1018621b42c186eb0d1215a4442853312e924a61db877b0f1502460168469077e0634223809116f2366c2438a4d095e02cc26881e904820cb41ff886d05aa280c19882af14520504417476989a225a43ef4425988e00e2024c6250ed1004e009842500912486426861710f9247e3888716923b18e4033491b80f206f248cc2ff107621b233cc0af0ab20732046c08d0cf1245e0468986921f0234638490b811a2772483c08d173d240e0468bce8b5b02342d64901811a254a47fc08d161923ee0468c9491f302346164771811a1dc247bc08d161d23ce0468a8491df02344a748e7811a2dba46ec08d1931234e0468b8686ab02341aa43a7811a0e9a468c08d1819233e0468b6c837b02340de48cd811a2ec2464c08d17e92316046897a918702345ed48bf811a2e8a45ec08d1829101e04684068e1702343854715811a1c523cec08d0f391e4604687908e6b023439a4731811a1cc2396c08d0e59017e046805e8e570234395478b811a1e2a38bc08d0e2d22b60468aac914f02345544895811a28fa43ac08d12c921666d48912907735942f5481b8416176a3d3c32910211c1e37c8bf08e0b116c3208cc5048a19d237fc82f019621e237dc08f1cd11bde45c800f062103660a680d88de311bc1fb44f589ea1a72374c80d016e21421e9c643050e19d20edc3d303b5193660c8d0c85170a2c47c417f82f205fa0d3c5ab034d19260128e4a86fb133c1be461d865e29da2ebc2411d0116ae2938bbc85fb0bf45ef45718396302a2b0c6171949150e2f685428abb074c30e45158a2a39ba2adc0650c99151e2648dc0815f1bf405744dd8a8e13720ecc54703b114ae2a3852a89c3151c27045598a8e1c1a23bc54708ed11ce2a384728a83151c2a040478ac2011a0eac1d5008d070e0e18046838f071c023450f8a1e011a286c50d008d075e0eb80468a43157402344d789ae011a28ec55b008d11be23780468a331474023446788ce011a0e6c1cd008d07460e880468a23148402344d98ab2011a266c705008d132e266804689931464023444589b2011a221c6fb008d1106374804687eb132c02342ad8992011a057c6e70df602ba048c6211429023614588dd0546240c048808d088e11045c483f5088623bc23483bf090e07a452682ad0166270443a4443888a110c64d4441888213e437f8c1f008d111e31885108883229c048808d0bc2175a1fac00f0f4d0236151890307ea011c2d5808d11ee111c22086e711fe1724337860d088a11042b845ab8c920fd402382a3120623dc2228447088217242a88ac90cdd104616185f087eb111422183f519fe2eb2145c28b114e1044254c6ff008d0a2e15189030b56173c2088047012230645f0860d0516216425488ef0a321b12340c1f70d4112a6221844107be0e941d684a911ed16ae5e284118546240c2a384110d8e02bc2d586498dfa23fa2d5c445088216ac30685719ac21542208c2a31206110c2208571074a104471988fe8b57173c60c4571888a241c2b888ef08861bac45388d31036130423c85aa8ae30a8c4818443088215c447b85cd075a0f7a2b8c2a31206024419b802d088e11042b8858f11fe18342e7866e8b571114220855117ae13e40ab84b501ae20ea151c6f70545024604889030ffe0244481854705471be437280ae8123024447f82a308231b9c48340918822011c15180910aca23dc22384410b86307c33a84f9177a21641458bd488230a8c1fac6e9120d0a8e04886831759024604888f70b7e1042048c09111fe170c20840918bca111c22184110b56171c0fd88dd05461b1c1fa86fb0a8602421fac81b0dfa229c1fa80ae8547)) (q (ReplayFast.packedGroup 6 0x17242e185cf108620e41df82ad096633642ce40798846202c07683030f96236c1a8834f00ae31641698800803b03b4181847b14c6031c57489c10216042400e83d900f221d2227c4cb099225a2215c4d715f1108e2118427815e211a211c057084620fc2a384cb12d20eaa211c10500ae01ac254883287d3120c07884c287070e0c1e68c450efe1adc3ce43838d961a3c2cf838287c30f2476c83e887b7123440543838bf20f3416cc7810f15092664d862716d103d6268893a80af1b1c02b80758d5a259202bc057066a0cfc1a4842301ea01d4124834f06a2129c2998eab1d6a1bf416c85510c4e017c3dc834d12220164362881d0be6192c622868511f6114c4e6434d8c4e11ec24b8b1113990b6637e84f90e9a211c2818911052b016436242498942204a03ac07501ea108c02b834f06a20cfc29984c70cfa189c23084f90699079634780f111f101d602b834905fe03dc02b80f5067e01d40f485331d563ad42dd842304920b640f282950b9a1c245dc42d98a66015c19f842300ea0bfc75a80f5069207a41248eab0b761bf416c838307aa382c01685950b2218c402c83c2870707a42dd88e90086195c68d8bb903f6265c2e88ac503de07ac6f887aa85b314cc02b833f084601d417f8eb501ea092475585bb0b9e172416c81e911ca010c32b8d1b03f6082414f8ac5038a2184070812703de07ac26889d712190b662e7842300ea07a42dd802d0bc216542c88631074a183431082d907060b846f74383918e0b860a3841485b33ad402b834f0a6611ec64d8bd314fe27341e684fb0cfa11843bf8ceb0f390a5645988af13fe15d20f2c1e90b76173c2e488a5115e178439e885103ca22aa124ceab03d2204c37e88270b9e172440c88230bc211a4406881f03cb07bc0f589d680eb0bfc07a842300ae0d3c1a88349067e0cd42998eb51d56079462286830d0a1ae435b84c1052a19f403a862704920f343bf879d0842109c21585050ce6161c16c84a68493189c27c80751a5617342e784a705b21c2c3d7861b04910b6627c842b0493113c124822f0d8a0c7c5fb8141149d0a565b488fb07b6142a0f2c53300ae0b647558eb50b7603d4211834f06a20cfc31c86cb05b60b842fe81e50b9e0a545b48add0b410a5602b834901ee14cc02b833f06a20d3c21182d90d9616ec31c82db05c217f40f286670aaa06b403a80710aa213e433086690b92197c19a8295045e0c6c34c8695058e0e0a14ac057084616ec19a86c70d5a092452882ab0ab20a5434c869507070e7c03342958636343c4028239164907962998eab1d6a0a5432587b50f661eec3c087a90f1e1df439a80750c4e13e422c87550b9a0e0c25e868f0ade079422782490856186a1c1c62719e6326c56e83e1084e0e0a3aac6270ba20f3464d84c115ba0e0c344842b084e161a22cc7bb0e6a1ed43c0845908ba32da313c94d0aa517f602b85331d5603d41a78351067e17f42a9855101021d5447b45fd80ae0cfc1a8834f0a663aac31e86cb05b217e4347847b0bfa108c2fa840306921d7c3aa86268ebf0d3c1a880750e6a1d543d142958cfa1cac3af82948eab37ac55346278f461db439a867d04920cca16dc1fb05b6320c0ae4591805a1642263c5331d563ad42638b69139a2b7463e85a18c7a2fe43ae850b8842154428288f6898f14cc7558eb5122e23dc64e43838aa215540d6850a81eb14cc07684c707920c0c02b82d905c207ec21184c30d0a311431c815d0b760d3c1a88eab01ea017c3dc875516d212043448eb5040a077c1c18c9d1236041c4e043838b76192c2fa8583066e0e0c491442380ae14cc211830301da0b6426184c705c21a142d08c4485b31a3416c84c28b3f14cc344859f0981108e21186270d8e1ab402b8349067e0cd464f84a712ca1bf441388470e9b072c1c888710b45167e341859f1889189e02b85330c4d108e16b805706920cfc19a85330846189e22485c305b6086a211c423094f33ec44344238d8e1ab400a802b0a66108c253896509421bf4488805905da1b14474881d1bee11e45a044a7858e129c3e244238d8e00544b28423094f1bf443844238846128637e882688471bf418d831d122201642118b4f0d8a1a7427c84a7094236542a9405785fe015a21bc04309a204a21d7c0d30912149c0e58abd0ae212d40b684d1086e04fc49083c480ef189c36240579b4e14cc4e78eb5128627cc36b8a2501e61a1435c86b70c720b7426081fb04de0f242d0815d08b216ec2a880570e56017c4e688fb0e3a1d5421383e7006e000c10240578a6627cc35c89cf1d6a1b5c35b894301e6289416e826f0d0a13042d084590aa215540fd8639079205742dd80f100ae33cc0d683e7084e1c543c587a10a1612541d7874d0e2101d603a80770aa92536040855080af015c2998eb513e61b5c33e86850d721adc2608459079a15443bf87810f3a1ed421586770c95246e22d8d0117f2109c1f3480989f234b42644663815e198a400c1091236042a3cbc20b0f2d1fe616385ff028601ba358c3b312011a86350835916421ac451b87d71d1e35aa358c359058e253452946a18d4224546fe823b081222141bd8b5f126603ac425829f16fe257c0f487bd159e0b1c51889c11b1e02fc0548b1910551a86075884b06f6327c4c143ed8b2e1a8434c816b034e02b2075c3ed081e) (ReplayFast.packedGroup 6 0x23b2023c00d114a20dc4ab401f852e352a006c047001a0874109811705d50036006811504f6038407c82e9008e04540eb812904f603e400f802b01f6085439d800d03d20e7406e87bf1b261ec41fb846f04590376006804701f203ec10a873b091e07dc06e87b7190e0ca444541158952046407d811501f20bbc1ac8335089603441628a05001a123c00f846714860b9a08cc0fb001a123c1c586ad0a8613742664115823203ec006801f02a2038408a8ae907961ec421582e9889a12aa0a8c01f05de0cd41b283590f7a222c5ba8b71099a004207dc047040e08440e280fb040e07140fd838b001a123c356801f0896049c0a883350f3e0d9417480d11cee0e741cf8417082a102c17b8bfb099a0d0426e42e986b20cd40fd838b003e0ba417b86fd08cd0ba61ac836514c2212a0a8c047040e07146b6400d801a26ac0e281510f9a03e422580d1107e11d417482ee88eb0d64195889285d335b4023421586c618a20a8c04702a208444314151842a0ba426589ab038a08ac0fd89bb08ea007c20a84170f620e2c2a0821701c2112c0a886f306ca1a9c0b186e285d3085423a801f135607141c5827b1902038439d822b0f6207ec10b421588ea13443e1400d803e129c2f6800d09a233f410a827b01c20ba437580110f7a128e299844888cf226c195884685d3007c01584d107ee33f4233851d082e1054251421599fa0e72006c047094e17b42f4821512222434174838b008e07a400f8a410c2e217400688930f9a1bac07c8915180a0bba174c4a703ae3a6c17444a7808e085425384b30f9a0e2c00f82c501f20bbc502833506b224544498ee30d7613345b58910896711d425584a708ea007c0238215071612cc26681af002112ce1c58ee3003d129e47087b108eb03e4069844a84f726b413d438b8df20e2c3f8444b935a071408f438b871623ac02180f9135a071408f80d1014a21241958a531139111637e892e87170e2c07c86f90fe10e2e4d681c50426049c02389ad038a35bc1c58445008e35e45028933003e0d6444e84cd125e16f46c18924888b0e2c4d681c50426047c1ea874909b90e2e109838b0889084e0238213007a1e7c177438b935a071408f87010dde1a8c4f1889d003e0f541c5832b06b90e2e73b80d11d110d7676a884a85ef170c3208b6b0d061692174c04309ae049a139c5330435085e1e585c704e503ee1748390808f011c17b8207038a03ec093803d042e08b207dc2f7040e071407d82e906b90bde431850904460bae01e822d8f3e0e42023c2eb008e262c26d84d7008604642af811f1c92327c424404785d6011c3cf8359071600f444e8223045a0ba43598e4d1aed011e08c804701f60d72023c04709520bac08c801f05e62814351893311d6341468e892e85eb00f463942eb89521ab408c8047003e0bd4175873b054e218c07d8373042e047c0a884dc85d70bd43568119008e0e443cf803d04460ba4175811f0ed6034c26e42f585ea0aa441042f589a2010c08c804705ea1cec1538863071603ec1b9878d03f6086408f86910166007c17b85c300c224441f9c7870b290bde17382990a66034410d801085eb1344021801f02320dec1c88223066a1e7c1b2835905d22c641738a4316ea129a173c9151cee327c42542998a66086c4888c9f108d054606987b11dc61ef208dc4ef0a81044634e86e3090e1502023c0470222088c28482e70721044637581108227213c195882c82231a5417b821903f60a9c15482c50d32007c3ec801107e616543208d210f7d011e34a8047042e0bda023c03d0f3e14241c8401f8d6a083c10585dd003e0444111844b0a1200f40a8879f0d321a6c16285b90f7e1ec420a840b01c203ec089811b08ea01bc72d86a90f9a0fcc2a283ad08f6125c22680468223044401e82210ba60542088c20b053217c41b2820f05ea03e408880650bba007c20b83a30cb616ca14cc2c50d32044403285dd003e082c10785b305320d9420b865a853304440e985dd072104460f485dd041e05443cf86990d360b142dc839d01f601bc354839101c216dc14c85bb07f6177400f86b503ae072c08881190966141428585770ade342c425456f889a1fbc41f891711c1142e499884911d6244c29985031a011416107820b0f2e226c28285f105ea0cd41b280f912621aec3698639074616ca282c2c50021131e01786010b65116634b812088470f1452641c783aa071c03743d980560fea023c4f9008d080e1968080837b25ac2948992820f0dac6874081864a226c432832f108e020448880b7104e04dc498807d002102061bd896d0a4e2cac3fd80d701aa080c1ed407d81a20aac3c9836d06de0724579407b89120e8203cc2b11c09007602b8423101603b462c8833099a108c40580ed06060204086805718b2236c1a887cb069e200405a80c300f202cc00e883f158a07ec19a8a1f106220d4363884707b201ec43a8717020e0f5438888431aca07fc19b85af02ba1a54519831b0d022b8203dc07b00fa00d433a88390c721b3c320823105b5041e38b872b0e221d940f185830c2e0cca040c0570846202c076830318b220cc46d83510f960d3c40080b3003a20fc56281fb143e20d408381bd00fe0204266884707b219dc33a86390d9e19042fa84c305b6120411883371072210c1f383a90c2e114e3d6879087b3))) (q (q (ReplayFast.packedGroup 6 0x19bc14487170e5a017c39087b9043608b41d283b1096a312401b8479197a193c2fd8aae845b160461985650c9d084e07e81a110ca173c1ea8d65008e213402b84cb0b7a12a44288301067e084c10dc0d71d51084e023884d13d212dc49f84b10d8a0e9421a86930c1a16045668daf0c020a0a0d0c047109a03f4373844300ae21a208cc2bd1ba903fe33881a10cdd027604e8cc880d70af461b403f88f6135c032803f0232304c09440478426011c07f836506b2213c3cf8071066a1bf443486bb00d6011c1bd88530f9e21945b586d50da62e945d385310c722fe43988d3d0e962b4c52f881b10c1084e2548046842310241c7815b04f2211207fc0470dd621a403580ff05de038422684a881ff07ec07e80470dd621a405784a910ca082c2e1827280d703fc0358869008e12a419a804706b22dd4427420d841608c4109406b80d608520d0c08311dd02b6107820b0bb20bc2035c85d01fe21a403580ad03d206842438151094a1b120d0c04710d212a40d087b701fa0b1434e87330ac6170c32085a503f60be407084a28343068402340ad808e02b40d0c20f0c82084407e85c3008e0dec16b88530f9e064427c84c90a6609cc52185530c4e09b40bc8770832319042e186c50c1a12a450986710a66290c622808308ae099c224818111f502b6056882d0656213c161831b03222e2447a40ad8af2011c056852712da0f745928487167a213c15982d5016612d42c587d909ea367a035c0ff00d621a20c8c2c3008e0c6c52985230a262b34304869d09121d9c0c882f280d703f402388610b920684107864100d60bbc07084490a6612a20d0c86102260b143db41138be21e6417840ff8dd6011a035c1fb144e082a023c047101a01ac43080fd10a203fc42b85cd0dd221740d082c31d5225b430680af10ca044c4348a33041a15943208cbb0b020f5c337420d841e082c26386370b661a5c59b80d50f6d044e22081b5193a116c29686cd0cdd03fe02386e910ba068416188511d5225b44fc811310d20dac15589cb19d2317c07f8cc08227011c374885d03422144406806b10c203f475480af10ca0c1c4b685c907aa18341068beb05861ab4363855914660ab408985650c8216043c284630cdd044e107820b04621164089420d8c1a27e4161833506fe33a4155831b0ce2317c07f861f1982190443441af90ba03f418381af1d5225b430680af10ca1724338864504e221a41c481b5088106be144821480d702bc02386e910ba21440358487065e20b40a8896c80d7214402386e910ba01ac197882d015318844b6406b90ca214403586c70af2011c374885d034202a419a83670cb6206c32086d70a5a0cbc75487e919962c92054c0470dd221740d082c3063a0c6c2bc8851065e3aa41ee89a9028239c2035c1a110d20dac35382c300d62d043db831b18be3304054831c820f09f418d406b808e1ba442e84890f6d011e05781af03f6041c43083fb0056041442880fd10ca170c106886900d6190410d885d0b5212fc1768046841b068441b87b6835f0684083886107f60b0c07e896710d208342f485e510ae06bc432420d8342083411680f90f6d08b659980dd05dd08360d082c312ce21a408288510ab6257443287b700d62d2442e4107841a215c0d082c310a23aa44fc822d13960dac4b381070cf626cc594422d90a23aa408280fd0d5a21a409b80d70cf210da106c1a105862144754820d0aca2a6c1e581fb12ce21a438d8215815e2192106c1050586083c1058d6312ce09fc43481370a4e035c4b684c7108206f20d0c9e710a102b607e83090159044e1078219022620b42918513159a177c161821482270864416820f096212bc3ec87b70bbe028c089820d047a06841ac821d865e214210cc527004d076e26781da842f035420542158656213a0a8c621131905162898a4681fb219c372890510d102b6006880c8113085437580af126605440ea80fd042a0514044891303f624bc05684a91a0a23ac1168633177a35a447e41018d361a4c244879505e502b610381010fba37844334089815e20a4063848f040e07ec4978217113a0d6416187dd09521bac1c880ad0812212449980890a060f3c10c823d043a35fc116cb2d124908760f48aa084330d64161840f083233a429586c4842f1bac49789330c82084635d8c450951069e0fb81a71afd051610a81d5028a35e417782f101c21a9c49986fd095224bc5aa8448828b02bc080c359113a24bc19a836516e224ca07ec1511052040410b88eb03aa0544154829f0e760a6c153892f10ce087410882191a8e24946bc87f1177e03f43488693138e25643188cf50c4201540a280b101be38740e0816e843b1cec45d87f0842f075410a82a9125e1bac4998d05095108560a88101105107560a8882903aa040608088b484270d8c3cf873b15bd075e017860a83ab1e5c105820f1af20bc41b28335113a24cc35d89f3095104060628305020224ca0a8c38b116a031449987f1058a03e441b8373113a00f47268326823301bc71e81d50de2049c1e48ba081df14d40778a2c808f085c023411783d231ca08acbd1176e1e7429e40fb99a6154a06ec36900dd011e3d8800d114a011c06980dd11da20dc54c8e2c81bb0b1406980f9130a003445286c7064a22345a4855b02862ccc0374047801a22940828047026e) (ReplayFast.packedGroup 6 0x67e5c98900831f031c6b341518a5e275a019c0330342214207ec20915a101de0d1835100ed02a6279808d832a150203cc1ad033e23ba023c2ad126900ce0c780a9011a05442718621006603f41548047109a0c04192884f0c1a01e4047886910a61f3c197882d02820a6c4a282e3005a106c2d986df05750b8e2e1897c831f02a4046862102a200cc07e82a9008e21341808325109e01e4047886910a60a3c158832f105a145c0a0894505360dfc15d86df0db61e4c2ed8ab9112a02cc0c789c085771f54687429b83f6317c46b8335063d03a62fd8c40811b023420e82a90152183403c80fd10c2172451d8047109a00cc42987cf01d210142b3829b0ce20aec2fd863f00d6243a14dc861006603f403c85c9015218340748c33076a2e54023884d0602214c3e782b103da0a6c386837f05c303c416f429b80f20a2405482a90c1a03f443085c91476011c42683010f9e0b82074c0a9011a1074154860d00f203f443085c9147600cc023884d06020c9442987cf01d20a241588ef9070e0a6c170c9450e590a6e158879d1aa611f45c984fb09d202f46d6868f03c606ba074c08d083a0aa4054860d00f203f443085c9147600cc0478325008e213418088530f9e19c41588ef905760af4396873501d21eec14d864e857b0cec54f42bb8602069419e838881d309bc158879d172613ec11a8dad0e6a03a2046c0fd00f2218432f80a913e200cc1548047109a183442987cf159a17cc15e85c914760c044a2808d15ce0eb41448a7f0e6a239a046c5c9057629fc2c0808d19910aee23d85c914760c041d983b505c202ac19d82890ce219dc137854d05ba0aec4eb42e197ba273215ec5f3055202a4306807901fa172451d8033008e213418088530f9e09e452085650b020ecc4a28bdd0e2e0fa430942a9806601e4047844110d102a60198079011e21a422080a90d890a6e5628d210c7603c40d7427b8c72308a124c071051e06dc23087930e9d02a60198047109a03f4197882d01520f5403c808f10d213e428b8529159a09ec017842d05360c04158823511ae0cec124429b83f61962124c41b11ae0cd4124852d043509ee023884d01fa0c04158803309f208d4197882d00f203d4192884f0f9e170c13c872d04f60cd415587b685072d843868dad08ca270213dc8d703fe36b45444279928e080419d8dae846b30e410ac33d05bd06be1588ac511ae060439687170eb21c34309823481eb06dc3b940a9806601e4047886901fa011c42687cf10ae02a443086c5088213e46c5882d07ba145c56685f306022a040d28d2d08b6173c04783870cea0e0446b826f0e5a1cd41d38dad01d31eec0ff864e815303f401980790b9e023c43487cf075a02a46b385810d12125c220808d8a0213ec04640a980f218543078033075a011c42680fd0602023c43488530f9e0ac477c8c3b08820a2c0f687191202239c612407990ca00cc24780b7026e1b9c43440338066085203bc0e902fa14dc0c3403390ba01dc1978579064a213c023884d01fa20b42938b25015200cc0a0848710ae03d440687d513fa01e203bc65f10ba011c42680fd060221842e482790c1a1b0c13d863700ee10d442b82b1065e20b4650880d153a03b40d78703067e0cf443483810882043451d887484f70c94427827b058e1eda13dc853008e213407e830110c20c944278279065e20b4158860d0b9233a419a88db11ae07ec13d84c70aca1e142c08a9d01e60e94406889519be28ec265427b866a03f41bd86ad0d261b6c4b28219008e213407e84cb00f2203213cc96d1d4508f62a7854d0699087619a8078843710b437141bb85fe355408f41a18952011c42680fd00ae08f20abc66f04d223ba088c15902ae042203bc1a10066218403b884f0d8a02bc4328637022211040dd8868822310d40d080fd0c1a17341ea845b0cde18e40884213860606d451d88a7021104464068047109a03f435684e100ae01e455f84af10d20cd434b869b129604420ddc047109a203407680fd0606214c3e780570952110c42888650c6e0cfc5f5841d128606ec17185390a7609bc6bd407781fa06844068047109a0c0c15c832510a21bac4348349153900ce023884d0342203403b884f057200cc109886880ef01dc4348033806603f40d0880d07aa1ab410d84af09c2110210dc4790d2603f4023884d01da0f546b28303158a13140fd83cb0b5d01de03b882d0af2191a03bc21d0342203405f8047109a03f418188530f9e01dc36288650c1a054425485cf09c6116c0d583750cde19dc0878941199900ce6f7803310d2086c170884e843706844068047109a0ae4109c349008e213470280fc8067121c1d281a1101a084c059803304361a743ea884f064a1bac428421b808e21340d0880d005a1edc66e852d01da1e92019c047109a03f418188530f9e106c2e380ed0796339c0ff820118f613140858a2b090600cc48f42139342110407e81a107aa1ab427041a1842621840d08047109a03f43628151149a09e410d805710a208f637588688343084c43080fd034221942e783d51aca011c42683a5078239c4362827900ae116c43483df0796106c11e4279899612a449f821b10a108f6306858d0b1624743374213842621a407e81a110ca173c0828047109a214c3e786c508821bac306845b10a20c044a28a3b15ce)) (q (ReplayFast.packedGroup 6 0x249a0c4c6fd001a0d645298de503f61bac37c8797011201842548211061a0dec5908189053209cc40e829483131a843de4149977a0a7c0fb8d7f08760b0c1ac8a5304222dfc58483910312003c0a441d589021a3c2748df6835b06b42ab41c38a6232220decd2d08ba06b62728554832306940db872c831b13ec24b415f892e11fc23e8900823309c414940cf8a222ef2061c1c312a1019e67b8036808f07540438033008e229403384a88123003443940678dd623b4194888d0422016602b8872808f07540ee852700660164254844312da22cc02388af0b92183415681f112c62422023c4a90a4e011c0d6405983aa1ab40ee8059015e259403383bf12c60baa033c8b303ba030c4b6860d03aa22843ed814d006622bc31b85c903e2180c300860501220bfc6a389c1083608c432c806703f608742c183c90232006c34485691292033a048c8af12da183443689cb0d4e076c06b819080b3030c0ea81dd00661bf40de818d00b225b431b82ed0a4e25b430286010c06183437582810d361a4c0af84090ffa024440784d11c75057e29386eb03b6249c43e88970d7614cc1f08b990416057a0edc527043a351c1d28ca1096e076c10583ea85d30a3451c4281896a12c41d284d103b610243ec869d041e08744938897046f19046b9421d8b920a1a0edc091101d0166019818d10b600cc37e805901ae25b430686370c0a10240c8c0b303220c243d341918652076c44b4059865201644b6418d8dfa25b417683bf05d6149c5c486fd0dd6216c0c8820f031a00b41408df906461cca0c8cc57077e0bac11b885b01aa02cc2938b890dd6170c10e832905aa1a2c1a182e91ad60e4c0c842e98dd6149c59e889f1112064211bc3090919087606a86eb043906f637e81dd0dd6075401981bd077e0bac4b680b301aa0ca402c89c103d211a410ec5c30ad619043de41bd83aa077406181bc842f12d44db869309121daa0fcc56b138106f616b86fd0dd6149c01980571786249c0f885c90c2e0ca44e082f3016625b41438637074a181465089b70636087402b882a818707540ee8087006614940de881306121f6c20e80af116625b41ee860d115e17240ed81f1050e02d406182370b0506f629284a9077600cc0fc82170dfa1bac207840d0a4e12d44db8693091206f44b683dd03820e3421e810102e2052c18680591a8e249c173c05710f907e637e86eb0776103c2068527042e12dc25a89b70d2e1a4c24481bd12da07041c6843d02e2052c519831b18be0faa0edc5c911e107560ee8087006607e40ed88b511d60b9c17481d5077e38c417541d5806624940f8882909521bac05789330a4e075444e82f912da103c1dd8301060a0c6c18e8a3318be0c9c3e480b30a7e2a9c4414327877612dc59b86970d260faa182ce31136d0c0619a83591b4e220a17cc52712da18dc302840911060be419a8da683ab30fc0ea888285f30c6c71887d085d325b447580af125e149c6a38925077e33d41be8a4683b7077404380330df2229469881db099e179c6e341f9810e0b9c0fc8089043107e60fc89e485cf30a40ee80d70a4e021c45a88eb0ae2262c2928e3b00a9077601988ab0df2244c375891509520ca4449821101c7015c43c40878066021c4558d451226038c43c84a90dd61bf448a89110b9e0772108c21106b20b0c44c41dd86521c143cb889281c7244c37584a900ae2452045c2e703b9021e04380e309521be4375852707aa022c10c8089061220ac04483d509c23b8c24680270416083c632848912f1086669f83ff1051022e29385710396035c006816d169e2c6402a808b12d9038e043852707aa00cc10c80e305d2035c66f8d65096a26dc26584d30d2e11e4349845b116a173c17f886d05f222dc1b98b0701c213141e585eb041616cc45786390c2e19ba17cc4d51d8a082c66742e9902621ec45a86e5116e0f3c4b183f5096d038e2938033074a1f1406a84890962038c409887b116a1b941fa83cf116d038e06a8527091212c41ea844f09a622d417f80e3123221b46828a99116d038e07188ae843302bc45940e38b96185c14340878432038c174896d07aa1be4293808b010e2e246cf82eb1bde04fc3f542f3913a227c02b886a85db0ca402c42eb8a4e293425a89210741022e2938435087a12dc2b884e0810f0f5437e89f10df2149c17584b5096e12242708571039605b402a80630116021c0a58c8713910bae1ea83c485d3086437c80d501ae038c29383d50742138401342e78486270215dc089110508664b180e30a4e00cc10c83a5057625b430680af054622cc45a845b0b9e19dc1438d4d171237bc495813f0f890aee1d285270066121c4b681ad0c1a22bc2e5828783e2162210cc8a10fb6149c1ea814d149a12d425b86970d2625b43068c010546116c45a84e10b9e041433b866f051a0a1c31c81ad115e07c452089610b12160c5ca85b307520ec42b4820b17ba033c1f4886c835b0f745c488b881c7149c01984a912da11043ff8443116a22cc2e781ad171222bc30681f10652038c2c18589110e1a2c1d282d5016612d44db869319d217542638193041608241bb41ad888622cc3ff88b50b9e25b43068527006608641ee81ad07c622ba10cc0331172121c10c84d90a2a2d8a154c45f0ced06b621a843d096e14840b941a1865200ca0c7c8f3031d) (q (ReplayFast.packedGroup 6 0xca22ec88f0065097e12f803288b3217c019444b904a00ca21ecb1f0065106667c8032881f16c4019440d951a00ca204cbf300650fd63fd803287d73804019425784ae00ca125c24b00650c2e1858032835306a401943e58c0e00ca1f1c93d00650f866c7803284b7096c01943df8bc200ca1ebce3500650f065bf80328763215401943a78bae00ca1c7c7e700650e2e4e98032870b304401943838fc200ca0a3c241028d0a96152803286fb232c0194377968600ca1b9cb4500650da6590803286cb2b6c0194363941a00ca1b0c75b00650136026803284a30944019424d849a00ca129c25300650a5e14b8032847708ec019425584aa00ca1aac62500650a7e14f803280ab090402a425d84ba00ca028c0510065013e0278032860b18d4019425984b200ca130c26100650a863168032852718cc0194239854200ca101c36b0be1059e0b38203116601844408239125e1b241808930847f0ed4480416788ce08e4497826f095208e449783051262059c44d8061047d059e11c892f060a24c40b3823f80ae22020b3c2b30526209c11c892f0612059c4918329047e0b5405980c71222149c1aa838d020212d41d289bf0fb217c211fc37b0526209c11c892f06120ca44cb8033061a07a4169836507220d8c1b0823e86cb066c0ad810901c226b21aac37b0066265c1c88173009a1e7a182c239125e1bac1374293840622cc2548239125e080c459800d11021bac02b8930840708e4101892e84df080c45942398df222cc35680c51aad088e1518932830b06140e281cb033612a4375837b060a0bfc1588a5704c60c3402b88d9109623b44a085cf08b6327454081ad013e13e4362860d0cde088c07484b909760f9446d8cf706a9088e337879d118a1ecc67b8cbd0c9d084611c8032830b071413181cb033612a437c86eb0dfa0c34006837b0fa621bc4408885110620bc27e8211030a21cc2e78916842320bc4a084fd10de1f4c43c86ff0a062aac2ab859b08c21dc46bd418590de1f4c3b484f91b36154c2ab85f30a6e1d720a7c223044a010c01440b9865602e2097c26f04e2235a04fc1850de9006e23e85310d721004368864516e6166c1088b93031a340431385530e2e1de43a0801b029e027c3888bd9025d09f635b8c20824f03b440540a3824e028c09441d985061cb20cec31d063609f4046ca35011a1b8a020c20f0081062e1ae8812822701044148a0b008220a41ae8a1080830ce43e3881506d2204c020881f033a209c03088110226062c0ec837310561aec5d28ba70526208c1b283350f3e1d1c03888bf0e590d966ae85f08373018411b881082270da4409806110220ce40ce88270082207c0898237103e0524089c06110220ce408981d90d7606e20ecc5cf0b92206405688228373082c0f48293104607c4019829f044a088c11880311cc506761b486fd102501061b4881309420da44098041033a1bac1b2882a833b204c0308811067202b437e8827046e044e375882a80830da4409806110220ce41b9882b0d7601043cf81131abe1282089c20b0be21a6429985b30c721b42020c11310320da440982a70082062c10582310455062e1b4881306e61bf44138061102220ac35d8d5f0671044e1b4881309420dcc415833906d2204c0308811104617345d3848f0f8e20545d283770066044c30686150c1e0674038818b03f62cb4105419d88b61cc45b388c50e96327427681b883170a7c3cf82ef0722062c4b681d88227116c66280ff0cee082c31c88ef00e233dc3cf83e502260f240ce437786721f1c40a8241008e245c40543739cce0da6192881106ba20ac1b5832f07090ce622084a910560ce440943678562172477c8b9510ee29042c18569121502b610680ac86cb20646b284d50bd50aa614682a886bb0ce41acc0c50d5a1b1c1a8c37b12c90ce619c832306a2208c319832d00650d461968e6506720dec01983230c4a132474786f706a22064156893f065e0f6a1a8c3390af20f541a883c502890d4626c83390a2a19421a6cbbd00650d0626483231d1e183431286f70b020e940a2433f868a07f446b4327865a22da191c4c90d8909a633b82690cdd07de2f481f71a35061e06a87be82fb14dc1a88c3902fa05fc0c3430597820c0602b84a885f302cc05842f39a3e00ca176c00f073d0bae05b8822858b14cc51e429983ee00ca14ac75d0cdd0a4e40d820f0416176438942818a6a3b4210ec533188a070c36b86870d0a0e0c26042119a32189c39641db86da0c6a0d0c1a10df221220d0c1a10dd6212a0d0c1a1003a20ba0d0c6eb0952212c35d8c051abe17c416287c083130cac74f4149815e05220b3c1a1053e07dc0b341498dd624c4030889f05660034415814910961be40448309065200cc14f818905aa07a40ed81678c662ef46bf81670fc1076e375814910961be4044800d105624c4030889f05660c242e183290066062416a88d9100e249c2b2870303da076c48a847b0d1e234418b871903bb039c05041db8dd6249c4b6860d0b02097c1d28d8d1499062606382d3122a16ac2938927158e34e20a4c6eb14c2018625486eb001a0d643cb86fd0812294c1088de500c205240198c5f081e10643108b890a5635a4198835c80c300341ac8a531bca07ec37c808904221bac3cb86fd095201840c4803303b609cc35541db8e7e) (ReplayFast.packedGroup 6 0x155c2a9841f0a5e24a200ec0af003a1104019401d805220bc027883f013600742408e23074e22444b24029884e013c41f80291066197c1928831074e00cc2208143101603cc1ea801d0902212404d88430b7e20cc1838279106a1f2c093811d03622b140848461147606b40ff8dfb0c2a183c3c841438052013c41f801d0902212404d884310660c9441883a70cbe00cc22080f318c213441d283bb127e26fc27581e907610476240884910660c1c15882150136210c4058127036a1c0c43a810c81e712044248833060e0ac424088491072007404d88430b7e20cc13c804f107e159410a8ead03aa146c21483a5075212d44048a92805312044248833060e026c421801d0aca16fc027883f106a02cc1928831015e0e9c4238033088222444178aa703d207b40f983b10fd21b14231860d09d616041d284af0156202c08e84d10faa00a425382288067211c027883f0902212404d8843003a15942df884b0ab200cc65d82ad1d59026e0fa88331c5a0a64027883f069a0ec43f4401d90660cb41ef884309022124419830701e60c94418801d009e20fc04d83a7108e17240a182d50166237c2a38e6d04ee15620a1c2af0d16177c2c187e9158d03ce0a18481109220cc027883f064a20c4079809b108617244234143828620cc192833d1061050e00e8481109220cc183804f107e20d40a1882f1c5a0b4c05783df074e211c42185df0d3a07b40f987e90ac61b14231860d09d616041d28a4d095e054422080ab1c22202a055c1b50156084a0a8c4811066013c41f884b12ca316426581268287082c00e8833009e20fc1ef88431c5a18741d385df0d3a1fa42b186c508c618342758581074a2dec526401d841e0072079c04f107e120422f834d04ee39b204dc2a1081e1fa4362401d803a20ba04cc3b70459019614f81f6809f0194079804f105e0264079804f105e0b0c032809b0406212a04dc08f084d02663cb8832803b1204424841b003902360a88900809f01940ce804f10860cb41ef404f815e12044248195033a03cc186832d00ca123c17d884b08360ac477c88350f96211c2e4821503421104124804f03f6235c14e833b049d013e0ce80b710160654079832d05623be4032848f05f6212c0d08839008608c40278793047208aa027c19d01e6019424782fb10960be4220841b063a02342408849032a067405b80f310160cb4032848f05f6212c13b822f09d6107442385c90836110412482b11df2068441c8043046211ec41a87cb08621f0404d814308b201bc113804f08d607a404c82d5172a066c2d680ab08dd0be619e80f2845f1204424819501e6067442385c9091e0bec42580650836110412480b710160c3419682b11df2068441c80430462085441a87cb09c60a740fd822f07922ba407082f90fae11d217cc065083603cc0ca87930dbe08e42d982270d2e1a640f487c10fae0be416a422f883601a40ae86df045d0a7646b8ac5067603c44878403035d08be34c87d7063907661448cb1015506860798065091e0bec42588470902212420d88350f9629c405e8441075a172405b824908b60a2c33283e6833b120442484a3106506562408849032a0bfc417419581e60b0c0328061040620cc14e884a82f71af455741638d061afc358858481e738b4419848d106238b40d08832815b02b441d40658942388c25088330902212441a87cb065a0c1c05788470b86023c425817b00e2019419a836b105e09e446b81ff023618341498843154a03ca08dc2b1060e1b1422084f9046a0762032c17b00ca01c42508833015e211c047884b090221242e18307091e20d43e584410236058c34a86a7063620bc11782b104f2251439681950d8a13e4544828305a615b40ff81e6832b1284419832d015e211c047884b091e05ec032811b02c61a9c4178071090221242e187cb0c1a1b0c528851f01e5046e2408849094220cc19680af108e023c425817b08f614b46fb806300e2110436c811b033a1b1452882c30c1a03cc417417b832a05ec2508833015e211c047884b0f26123c0378163146e050c3e041638dc6194c0b183c7088106562508833065a02bc423808f10961e4c108833d063503ce0798a4082f71284419832d015e211c047884b0f260654037821102f506560ca831d067b0b1c3e040f38aca120442485bf094220cc18382b11df220d43e582d3133a0ecc2bf847b0d1e126427384ab05c6236c079883511290b8e1bf833d05c62a3a255c9470b4a235c31d833d1189129e0fd816b11ae0cd418d44a58a5e2fa201fc03f00dd128e375801d803a212a250c483091b1bf442344838906068441844838dd6212c24088490952018402b882e89031be43568833018a1b9442541f5865a20ca0f0c1e111f207d223ac7d5063911be5ee8c9b098630e45b4421581e608520b0c1610455119e3e387d3001a1f6a22ac8b7001a20aa1a3c2b918720d1a05dc47f0176126221cc86d10f202dc40742eb85d6243221acb950b1226642c286150b5a15a40af400f801e0d0622a881680f701ec25842eb85d622ba120c435087212ba019c341006507de0fb8032834f069c01940478482011a043c241010d0a6e120829a803f007c01944659afe00ca067c0cf006503ae075803280930124019407d80fa00ca231ce8f006505960b2803288bf198c019427784ee))))) (q (q (q (ReplayFast.packedGroup 6 0x197c411830906f61fdc03086eb112e0624013818505662e945d3801d010e0b540f480450c1a026c48681870115011614f8383054a056c022801e8137033c04d4185904623947058923010e01840c4801d016636d4045c52701161a6c34984870831022e35684e10961021e22d837b010e0ca444b806110fa022c4e04087817e031c043801c803713ec00d4183801a21f20bfc4870996143425841739a1e00720afc1730039056628b801c82ab0bfc0484151875a0ecc1da88c282372c2c3f1804680d3143c28c88b880230b1c0088069004e04562058417082a12a437b406988820046163801118521fc2008c2c7029a00441d587cc80230b1c16187df0022015c013401182a20b1c16187df0d2a0abc34c82ff0eea0e4c1ce839f061a1b9c20486eb00221efc3e285c901920ecc1d683b50f620924021811502aa001c05e811b05aa2e4c306857d00d212ac17182e080d3172417f877507260e7c1188069042a07ec14e415587261dd406483ad0f620ed42e482ff073e03ac16a8b95092a08d45a581af03fe07ec1188068822b0af413c828904621c9a075c11501d505461638151004e1bac19687c482a30b1c16180570fbd052e1cb8c9a829321b443c808f1101050e06288b4827703143834103813e05fc64e40a3839a007201ec03d0146040a079cb4f06420c7c0cb8c5080eb035c00e4027804e088a02fc355001d00a667b8874804f00a44158027016e017c4c1402780be245402384c913060cbc192801d113e097c2438ccb09b2009a02fc0af1262017c2e485c30b9e249c4768075122a11a4023829880eb00a441580af1262017c2e489270b8600b42dd80f305fe0ac406382d503d20fca02fc029105603cc057893105fe0ac4403807505aa0dd402f81f103d6011c045824703de118422d80991199017e07980291056017c17e801c80bf1ab41a880f3005220ac057893100ea2364403805f0276249c0a18a91069904ee1ba82ff05620b54085c703031e23cc0f68099019e229c43a810a819f06cc67b8ab680bf03cc1588029105602bc498807505fe0dd44038915019e25b4493860d0e06026402f8117836633dc087405f80be23bc573407585a600a441580c7122a02fc00e80b3008e033c493896d04be18346378a4c808f0cb40234029805201d4192889f065e00746de81cd1cee1bb203ac9830053045c014807506f6011a08ec391066a1d5c01e81ba8053045c48a80f30052249c35682d708be0f7c1498299019e0a7c1a6826104b205ac0d38ace822f00a449386ad091e045c1d2892d003a047405483d7053e07dc1e1411d8052249c08b83a5125a007419688b7027627445c441178052249c08e801d02860c9c0148927028603cc0e5813b0c4239dc08b413b8052249c1ee81cb01e60b5c4b78d6b029202cc0b681730e8604ec39d839106f201520a4c029124e0f746b580f305fe270419481e9113e05043ea829b0bfe168c4aa4143869a0c2c4b7411d8052249c07982d701960cbc4e088b706560cc40f4889f053e0a4c130825904220fb208bc573012a163c10f822107220cd40dd40298d5a00a44b240eb8c26251438b40c985fe0ac477c85c9187610d40f6871907a2183c30a88e702bd00de2e483ad05162a8c61d81ed0c261c3438f8037036e06f44838a3a8053032400e80af02ce17240148915022e23b41d68561154600c4075411781920074014891501e60bfc15880af02ce3be42e4857911b2201c1ea804301d607c44d28617050e0b545ca8583076602f42b4808c81d7072c07983eb066a39dc0dd40c98052327c48a4029891e1ab44b2837b0052011e1988047003900a635689650af200a400e8527075e035c0e583eb01d615c40b684370326322c526814a80531ab44b28bc1053e03cc17f832b113e00a4476818508b60e4452483350eae270446b803d022d00a6195889f0d5a25945e085c90dfa0a7c247857901e60bfc15888d907aa134408e8143029e07a416a8b95137e056406481550051050e08e80f305fe0b5c25382c70f790476021829f04622b443de8209038a028a08ac57f013103ce442811501e60474107820b046208342e982f081e7050c415811501e622dc05b891512ca1a7c561414398522214006896501e5049e197801c822b22140a18115124e23b4079888511b2201c356812706f601840068455113e02bc18482b30652059c0c4818f003a24542708385090e097a093c07501e5045608a8885023a049c0a1c2a30111049e45b86ad065e007419680a8823b0524442411590762212079c0f3023a20aa079c1270af2221400688b707f62f8c079891509921aba079c885024e003445b811511da17a40798691065a0e2a08ac885024e16d4499847b001a22dc2e1857911b20f2c6fb8ae90852060c08a80cb1b7a1aba093c927110a0474415800d116e29940938915089e1ef2093c127110a0d8c03088b7016e20ac0e3814314e223b401fc4d70086320401f41438166032c00e8dbd0dd9049e4428329113e0184193411d910a12a445b8325016e0cbc196889f122a00741b0825f03a2013453440f389ae0f643f640cf8a4e0d32054c965019d00ce067801d8066211c241801c813304bc338826504ce235a02fc8ef0e56017c07f86770eee1ee422b8098813723bc33b404f81520c72019c6fd003b20cc196801c8053) (ReplayFast.packedGroup 6 0x74003832500460a4c1aa8305001e145c372802500ba225c4448037090e1104150860d060e020407b807d096a0e942c4858103da0b4c0f985630aca02ac20d886b0fb21a7203ec32f003a001c372802500c703541a0405d87ea035420a4037803a20441ed83f4804b022c05b8339000620a2011c96d011602dc19c80030dca20a2003c32f003a0c94196800700c60134012802304760d5422c825c80470cbc00e800703920cb40268325004a29a41bd8023065a0c94197801d000e009401b87e901ae017201bc32d064a0cbc00e8007004a01f437287f100061102012c105113a004452d836501ae000c09b8126800f0414197801d064a0cb41bd8007113a29540088025004e04dc06b896502fe25b41828ac0804b0c94197801d000e0cb444e801114b61b9c1a6889b112e1724220800301ae25b41eb860d1582121c5268371074a01bc2c085630aca106c354401186aa25b4045800308861bec0934007820a0cbc00e832d0022001c21e83550f2625b409b8026800f0cbc00e8011065a0dec0038141027201bc0b28023804e0f5c37b4007865e0074008832d020a0c7419087930422009c037813711460eaa001c32d000500160118025158a1f4a001c0370116000c1698a8880070c1c0018007006e027c045832f003a1ab41a8837b09f21b9c0b38325000a067415885c9183603242bf8a3b07d203aa04fceef011500de003808b0d5a0d440018307065e007405b837b064a0cb400282b1154e306c0598037183a222427c881500bb004404f40378116033401b85530aa20e0446b805d050606441008ecf13ad01760fe81ff047900de04586ad06a20cbc00e837b09f21254373819d0192059a003c08b0d5a0d440018307065e007405b86a7022600dc192800709f22a840598a2d01c22a644f7888a800f022c197801d065a1ab41a880b70d4e044c192800706f61b9c0ce81670b922f4c7458b95051628b407089ef111a010c02d80b3019a02f42d680fa80b72e4c16a899915661e2a01bc3070006016c196808b016e1ab41a886a702260b5c197801d1d5628b40a580e113de00dc27c8a890166061c39c403781c20c941bd808b0d5a0d44197801d0dce059c05b86a7022627bc0f4819d03e600dc4468043003e09fc08f80d11115016e196808b016e1ab41a886a702260b5c197801d06f6016c02e81a50aa610842aa84f909f61b9c0b38c9d01ea0c94003819d03da07cc23d8c9b01de0a04386864903c20e243bf866b06ae0f3207ac1a501160dec19686ad06a20cbc00e855309f21b9c0b3834d09f60c942bb819d0b9222fc3bf81a5193a155423d8c9b05020f341c4866d1a71000e00180e9815e059a001c08b1d160cb4045832f003a1ab41a880030d4e0c1c192837b01d203d40ce852902660b0c1b5836914f904ce44b8a5b04ea1a9c5a08479092e0e9418540f5860e0c9400180e9011603d434682cd093103d60458307064a1ab41a88003016e1a9c089832f003a03a40b484570a9a17245b080f5000e14b477c853502660a241c4833504e209b437186711a421834216841114b61b12099c90f080a04ca0b4c5c901ea0cbc00e80070a5a155c0d283870f3619dc31c85f50c2a2cc40b488c508fa2e4c274818d059a15ea0b4c6a70c86082c3f9888a82671cb4462870d08fa13a450740e981160cbc00e86ad06a202dc3538113000e0dec27c84fb0a02152c2a4819d0b9211ec29a813305120a3c5ee890f0c1e0adc074866e82670e2419a874e800f2f1c60e8889016613e41c7400381161ab41a88307064a0cbc00e80b706f6000c0578167065a00141588c1b000e20545e38c1d1112004405984f9013f05941b28168800f022c04f86ad06a20cbc00e837b0266067427c85290a2e03d4141872d000e170c07b827707be393a099c2b1013e0cbc2e480c91df2001c09980f5147612542bf89c082670ac438b872d0e221d04141847f017a13ec099800981e20282003c12f03b100160d0801c80070ad4004808b064a0cbc00e837b0d8e0cb43738167032a077c0f182d50326027c0ff81fd08f61a3c0d784030bf617dc1ef80030b92065c07b4003800600140038a3b0cde1c5c2a4845b0ef60ee20d7c009000a13a439787310e2a140407a4007856a001c0018009000a03245ca85ad09260ecc07a868f09d223120c9c3e3032616145ca849307661a3c27487150e5d06561bd832f003a0cb43738167064a06540d0c86b087201f43ef4195865a022c192852d065e007405b837b11ae2b141bf833b032a106c2e1856d097e169a0cac8d7066a1b8c31c8195043606840ce8517192e296c00883e4833b0d340ce41a1800e000c00480050b9207b43cd8b9508c206ba0cec897032f0bac03e87be832b15b41ab419390fa21ac17983dd0935061e0f68a9908ba1a643df834d18ea10220c2c63b0c861d720b4c06f0f26323a045c32d0115059610881da82b71b9c0134115885e11ca045c08b004e045441e41278882009a08ace25065e00743e682ab027a0592045c32d024e022c44983590a22061408a8051081a095c22c80c30cb904560458893022a05a41be815a82d3022c4498169018904561ac808b11260b1c08a418586220b1c197801d027a0c84108824d018605ba0adc321065e007409e8310813708ec0eb408b86f60c3471340878dd6009a022c8e508b6)) (q (ReplayFast.packedGroup 6 0x20413486770cde33dc32782910ec61eea00bc00f00be061c03a80110d8a12b4526893f09a20f12007c031024e003c00b40278fb603bc013863902ca03fc0d28ac6801f327c3ed88a1021a01cc43680c714be2e4c1848105010a1594050800f110e0acc3f181ed08f605ec3478901062e0772007c2c301ea07d4022800e810b1f6c450810d00e621b40638a5f17260c2408285c9010a221c15987e30e0623cc0c781ed019e11ec54480c902f6152429a82691179021616180f503ea026c007c31d027a003a039c0c70612172415889c106ea042a00bc127021a00c445087db1026005c43680eb08f6327c01d88a50086019c0ef8887010a01ca050c3b503e626fa042c2d1059e2a245648a4080e705bc018810d0b920acc0188ef90aca1a3c0bd88a10fb60c5418b808500e607b40f3804b83f6012a042c0bd01420b5407081e9023e007c037c191032e01ba039c6bf00e5019e105804b8fe61f1201dca71019a019a00bcc9f102605bc00b88130076221c2b2810d05fe17241588ef911421f6c025847b02f61a3c35f831305be03c4039c90102c60b4c52f404b8aca0ac40f681ff03ce0c3c16e403b8f8a0b1c0da8136802f327c4098101110e1f6c450810d0b920bfc1588ef900ce22941188043002e00ec0258227050a11640ba847b02f601cc097833f0cea15344eb40738b9223dc230879b0cee18e4327861502ba1ecc1e48add0f39012e3ed88a1021a172417f82b11df2019c0f489c1172a124c05e85ad068e21dc04682bf067e1afc47b875d117e01fc603879a80771f6c450810d0b920bfc1588ef900ce07ec56282dd02ee0d1418988f708f603c4230807f02f60afc33b86150119005e3ed88a1021a172440982ff05623be403388a51a7a005c03981e913822e5405e85ad068e155c252808d067e1d7200bc7db1142043417f82b11df2019c142845902ea00ec16f8ac5068a0c4c23d8ae9057e005a01dc10d1a7a1f6c45082ff05623be4033847b094a03c40bd808d0f220cfc39487230e6a1d74025803b010901ce0868d3d0462010c17f82b11df21f6c11381fb158a0b74189847b094a0792033c5c9075a0a2c61d8073010207b43098ad9120e1c74033410182de026c0d2862b0201026e1aa809a827b04f4205415782ae19da0fac0f502e5026e0b2809a83bf0b0c022816f026f0694080c101032204da0edc2f117060bba0e3c8a91225064e0c9803082970904629403f838e00fa09bc137029601ba0ebc87b0271064e2e481668307028c0b7816c82732c2c3f1410d854622d2080c1370296075c0af404581ea0da2018c031000e22ba018c0310df2249425480870656225c03082e6806307d443e803100c2077a018c1f510fa1be449286fd1246021c09c81050612060c44b81f7121a061c14f804503b60e440cd8193032a04040378cdb040e0384084810d016600c425a84b107de08aa0fbc6f9124a021c09c86fd1246060c44b8309020a07d443e80c7053e01140ed83910336064c0ca810901c2336a0edc33516e20832022c1f510fa1be449286fd124612a47058044830707d443e81db14a504e60fa8182823b06340b681390e7604720fac0870df20c0449241e3803a064c3ea878280a30c14028401d828206f400e875703c3094418f41df8652225a061c0c3175e04220edc13d0f7d0766181887e80db01b408641cd832601ba09bc13703b1052e0a581cc83b304e418e41d7809a01ba0e8c05304b9073e467872d0c3218443ce41cd84220c6a0e5c2c7027a0c7207ec0fd038902de00880b6839312d42588c8b0a42057a05bc3550ded022e1ae80b7011507061838ad4801f003c45c41bf891e011a06dc141028e17fc0c980db02d9060e0c1882281f7123c36280fb1576011c25641bd809a00720ddc0a7077e22bc1d285d50fea0f540dd881309a23afc49f40a78fa2029c3e241bb854622d445086c50c1a02bc45985c9050e16242c084ad03e607b43448565157614b4064410781ea041c07a802681db03b429981bb098618e468341bb81da14cc6d382db158906de0c38ac6834b05fc0d241b5827a0f82091c1230d3906c60a0816c8247048c18e41af914e236c38780c2834f04f43e2405180a209820d2c159117106861e48db082df03443e2414d829a14aa029c14d00a5037e0a680de803b05bc00e417182e200720b6c16d00390676288801c832f06fc00e419583820072026c04d0039064e0e7801c8323072400e418d839600720c3c52700390346068801c81ab035400e405180a200720bfc529003905060a0801c827304e400e413f827e007209ec13d003905a63638558802b1b1c00a40278dc6009a0b2c42d004d052e1b68026826f0dbc01341338862009a07dc6e1004d03de36e802681eb0dac01340ef8836009a075c6a7004d035e17f836681933aac4ba40c3970a200201bc513006d02ae1a7876081530a7c225409f853e069a040c5cf154501ce23e818c80330064212401380e6004a03ec08b1a89018e17d808a80bf022c455405d8886059a011c0c3003900462918462800f0cb4197801d000e008c01380c50d5a0094293801112da01741eb805e80230cb40118027018a001c3568025065e00741bd80a9002225941eb800f00c624fc15684228047001c197801d064a0cb40118355060a003c28b86e5004a017444e832d065e) (q (ReplayFast.packedGroup 6 0x1f6c450800900b611ec15f813117d902a60b780a8813b003c01885c9014a018c25482b11df21f6c45080c711e6332404e83b313020362073c00f00621724052806309520ac477c87db114200240cd80a30046062c13180c70fc623cc55b81ed19ee06ba04ec009001e00c40638139056223fc04e40d98062365c2e480831635035e14f8373066a1d5c17a88d6801312a4004403f853e03da004c00f00120364052805f0062018c0e080cb14e2229401f832b0f8a221c07c8b328013036400780a500c61f6c450805f0062032c02e85c9003e0ac44e08c5d00120b2406b8b610105035e00780310d7211f424e868e8013003c05280630062017c06c805d0b92032c00f82b118ba27043ed88a109fe141c0a98009010700c40f6800f0c261c3448089070c7a09f45c8866f01062322004c47f0011007e0078031014a018c450805f00b621b4538899d114a0ed4021803f052e081c00f822b03d208c416a80d71659036600780a500be062c0608a89001e0294031803100be22843ed818b10f601742e480d9018225840f981ed19920ecc2be84ff09220b2c088868f0d6e039c48040d98c2a183c479868d056a0adc6218a6309fe08fa06bc687056a0adc5b5826d0c91035602d800f00621594320894701fd03163878c0904fa2402052c0a50952001c22787c4816f031408640a5816e12a400384c9055a016c05281890d8a12b4536893e814b132415686c5095a24fc0a281bb034e029406c40b7800e12a4264805b016e062453683230392121c25640b78992003c02d86c5016e121c0a584d90fae13da068c0d50fe102a60d3816c814f0dcc3cf888b009a03540af409380b6003c35b86bb08a5005e00b813b001d012e0bf80a6802f005c489800f10520b1415d401780fa0a8c018804b14de003c1ea8063021a1bf402d829f031a0e4419a801716ea227200bc18d0eae0d6c00b804d015204540af40919876003c35d805b006204c452f899903e6240203ec07d1225012e00780630122016c049804b001e018c086829f008608c43528ad101fa0aec0fd87f105620e4419a82e501c2047c64f80d0812730a4489404b801e018c048800f00c60434006805b053e03d402180930a66327c5cc818d0d760e4444e804b0eae0fc407d4093801e018c64f810d001a016c14f818d06e602440218129009617bc00b409193ca23aa040c72d0e2e1c343a982051b99016e02d803101d207c45ad804680b7011c02d80d7006207c400380e90cbe02040c9861702720ce404980911149024e01880e90c2e020432f819303e204e419c8157026e00340494139861204e2049c03103e203a432f80810326003c30b809303ae062a049c2310416123c26b8043133e08ac1e48ba10125055e2548ec081af011c01880e90cbe02040c981f10c2e003c17f83fd0562295c06b405b82ae011c018808101d2185c0f88a41000e197c0c983fd0b062e54345815b00b6083c089815d86121f8a02dc7d307fe016c407415b806203a432f8081032607c430b800f07fa29040828467003622fc69a4157810204f602b800e81030a8c0df8080825f003c06284a902190206489808111d603a42b0803081030cc400780c5021a12a40df8080809f20a40c6804e810304bc1518031020a07c40448080825f046c00780c5021a04bc09bc0311a8e03a2097c6a5031a010c48985330243005c6a4811e82370a8c414405b818e297c063805a82171e744644101834606cc2a7815681f701342ae40f78462346a072c10901ca229c388811708c206b4483402f81de00bc0b2812081eb1bf40b340f185662cec65640bb800a01ca053c159118d02360218231011a04a2050c1950399026e0068878812f010c118898b086e023663b873b01f9003e043800e810b140c06080bb033d020615d821910b22a9a01ec00d03a600f2027c075086d00ae01583f88097285c0b0400f809e02040258813001e00c40f8830902b622cc0c986170235020600781bf0062003c02581f111421f6c027812700be056c45981930c2e2d6c45280431a8e19545ca858301de08c41d983b50ac615a4040886d041608ac13d81208103270405e808c809f0434025c32d001d011600c8580804f105c16381b4801f001c007401781a21fc2007cbc3024e197c013800f002e21b40278188802f003c09382fd002d003e018810d004e1594007805f0b92061c362860d095a16041d28a6d1499009e0868127002e009c17e886d0612062423882c301ea038430f40278062049c086801701de0414007805f0b920a8c0c380110d8a18342568487009608c4013886d041629b445884b4804f04342e48303008a221c15c8c310826076419a8345004e14b407b82da809713846294045830e1b14256814101f6029c18e4017801e017c09380311026005c022808110da03ac02588a5008633f43e2404b90da00c42b2810d0096188a027c0eb058603d402781068103017c4cd810d0b9215944a382d70056197c45087db061a004404088a509a2010c042860d0c1e185436284f9187a0d7c11d8bdd01e63afc7218552810b15940868a410b0207a41d283f7028a11dc04b83c11171020615885650b92075428d89530c4635d41d4863b03fe101c46986c10d1d0116409805f133604342e4809b00223afc61e88b90d8a293449f860d074a134461988a508b6) (ReplayFast.packedGroup 6 0x8e00d800b11820e6c1ca8031030e1bf40c98ac70b01002e00580230df20222011c01b004e0024007800b01d20184449823701d2003c00d8027001601844498031006e00245d28ba700b61fbc082803b0c2a008a01dc00b004e006c10580e9001e01844498031006e00242e48ba5174e016c1e787ef020a0dec01f88ef119e1004011c0230075009e007800901d2009c35d8d5f001e00dc004805b004e002c0828b75066a00ee107829f041600ea01fc071036633dc3cf806c8047002400783350f3e1d1c0114027801e016c00480e90062061c37e819306f6009c2b2864112ee0d0c2998a43089212f41408119158e03fa014c33516d5009e02d8187001600dc082820f00c20a7c10580a7071a00ea00ec0611119002e005801d0df2220a00ec05b001600a400e800f187e002200ec187113a0a8c362824b01a200740a0838d03c205c2005c0370012003c018837b003603a42e480410fde21e4181807705621c0c01380d50132002c6ce8b0511c5002e0078031006e002407485c90036010443c8303004e02641bd80770fde03541588703001600fc0f681b30101009e00d800f001218340138c3f1125009e02d801b0d8a009c0254041801e00c401b800901d2172402d837b030e01341848005036e010435d82b3174a2e9c38180ff0c8218f402481ed00c606cc39688ef0e1a233c09684851765018e0048a8100a101260188309001e0acc381800500b625842c18589016615a41d288e3149a0124362404181d206dc018803700121724184800506f6016c005803f03d207b40f981b30346010404c80d5010101360078031006e002407485c906f6016c0db8309000a040401f82b3174a2e9c38180ff0c8218f402681ed1ab60146004800f0a66108446980c8809b00c4184800f00121724381801b12c210fc2c18589016a14cc2b48c9d176900fe0078031006e002407485c9061200141bd805b001607a4020807701aa00fa020c29f008221aa01fc03103e607b4184800f0012172402d80770132039404080ff016a118438685550ea21b3c693400b861200c402d8b0b12c2160c3818333016a15a4005403b872206540ed403780b6006c004800f007e00ec006881f030e1bf400886c5104e0d5411b80371ca500fe01d820f001a044a01dc009001e00ec01f804d009f015c407404d830e063403a815f009a322c10b404d80ea061c268807a807f00ec004800f0036038a01dc11b0052061c02d818d00ea30a40af86c50496094412a8253149a013c12d402980fa006e074803b091e041439b8e8b007e0b5c01d800f005200c400485c9091e018c00d804d0a0606ac0608b7713220d7c55589410d1a0ed42cd805117f21b4c3b8826d04ce09ac5c88671010a15fc6074051801e00a401880090b922e9c5d2801b091e018c02d88ef17222312026c009005200c42e4800f0076123c0318309018e036452f80cf027207b40f9804d0062003c0048a5f003600ec0d180c4809b00c40048029001e172400d85330c9900fe00780290012197c3568169007600a4018800900a2013401f87d280a32e5c01d404d8012327c02d8031007600240148073053e003c2e480c714be0c2400d848f00c603640678139199207a42be804110d61aec5d28ba70582243a020c05107822de40ac814103c61b1201fc303017500ee0048c9f007e0b5c007802900620024247806308ce0104450818b0076113445280e1008601344438237041e019a026cb3302de01bc08f4041807e0024014800f009a06e4020404d801a00fe00780290012197c247803f00ae052201fc00f091e018c01480310012172404e805b009a1aec5d28ba71756006c041809303d207b4035880f031a0dcc19a8b7104fa1b5401f8db30121024e007848f00c600a4004809d009a1aec5d5808300b62704407818d180a0dca041c009005200c42e4800f00361aec05e80cd05a62e54249815108690136007848f00c600a404e805b009a02a40f4806b10d60a7c1e0805116f205640a0880f031a0dcc0de875680d700c40f980090052003c2e48b9314be2f1c24780630106024c61d857d00d502a601880090052003c2e48b9314be2f1c247806300b62e54229404d801e123c0318029013a0b4c02640a5831a035a04ec46705fe0012026c0cd017a0024014800f006217242bb801b172a123c031805b086a0ecc22940298012123c00b402380e235ea004c12f014a0024254805e803f23fc0614009801e029403184a9001200c402d819d003e21ec0e080a3015211ec44386bb17ce158c2b2820b041e05bc2d9815f0c72013401486d2803f016c00484a9001e0294031819d006201743ed88a1013a21b40118339014602a400f847b110e02cc05e80cd17ce1aec1598ba502da057c2b285670ad208cc095804d041e0c64014cd09066a1e32011c4a9001e0294031809d10da016c004819d00ba008c014888705860d8c0d381bd01ba0c7206cc03100b623cc3468a63076a03c2014c00f014a018c25480c70062172400488a111fe1f6c15987e311e6332423d8c348047003c05280630952031c04e886d00ba00c42e4805b00121f6c450819b00462adc1318363110e0acc5dd8ef911e6063c014409d801e029403184a900ba00240ce80e7013a0ce40548887143e003c0528063095201741a4827d171e11b45d286bb0062)))) (q (q (ReplayFast.packedGroup 6 0x1fe420b400f800601c4004c4a9010e0024012800f1052244c28181c6801f000c012837b001e0b5c29980f50b8608dc5cc86830d6e1ae422483431d6a290c0c081190ee21d746f34025801e022400182d70dfa0dec0b386410b863ad40e1802f0a6608dc1398eab14863114224826d03020d4c35b829512721dba00ac0030b86016a007c009043203d401280150662000c0058085001e0a7c048802d00ed005600a80350076015c53d403590b2244c36284f91caa29ac01f4025806a037c68a800b004a207c1988991010a02440544025801611c419880e1008a020400786970d320e8c0a684f10161006e0638085010213e40ac817f1636127c0f483a5003600dc01240358006170c00286410386281c00a8041101e207c6a1881100ae017427c817f02fa394c2f98035007e0e9424b8689048a251c3ae405d8d8a00e40188e528083000c00a85c30c82011c063832900a221ac02b804109f2016e2b58b1a80a3000c2e181f8802b002c0228081001e1a440ac8024801300540df8008802b000c00a800b091e011c0408011008a144c012404d808e026a016c259005a014a01ec33100c900be005829f0122089468b82070f3e02841b9402d82d6253a007c09100160c1400740258d32005c4b5400980160a7c0488225007a345c1d182070d222efa001c2a30006022400180730011008e5d28ba7039d002604a8009004a0144001820f022601f404a805f0006083c118806d009a008c1058063005e37e4176807509160e82011c09500be031c4508003041e00b4011805d033a0ca444382c300ea029c23c84e318862f440918903066a09f2026c0850d8a178c02d401f874a0122004c0090007007c00184a90065007e00181270006020c026801e80c306c404f401f812a110c0a4805f02ce023c03088a506622d8c2e782ff011e22840ce86c50c1a027c15480990282007c0c18338803f0bfc15880c702ba007c0f781eb114d018604a844300be059c047833116c601b40ce80390dee015e0a38414809b000c2544019848e2702001c0030032021c01940198006006453d80828033000c026808300d600643628057007500663618018809b000c0a180951226013410c8533193e0182026c0830006050c299804d10520cc4030c043012a244c0c6812080af051c3f8404d800608c4076888280330254016806108660132001c01900ae000c028c3310105000e04a800301de00b4041806b00a202bc45281670b9e116c122863903310146033809500060704077802d00da01ac041886d012a017c028881300de025c5448a7f01660e940138035034a22e43e2813f02d9025e04184f9007222e45b1802d12b61f543b54051812a017c0d0832900a2221c0fd88d70f8a0cd40e5401980ae021a007c00f0031019e077813300cd015e04a80970006015c43640978dfa0dec04b80ad0c1a00c401a8085016a041402b87d310de22045bc833109c614cc748844d17a602e42e7845b193a0ba4134817711ed02e610e83cd0c7a0b6205ac0ad010a00d4018809500ae2de41988159065221ac3ea80da815b025c0358061074a274436240a9874a0062053c6c5007200c44b5409f806200d437b409b830e0202033c20900cd025e0238082812b06fc0414033800e22d2000c0330001024e185800081230a64000408d8c5e0002032c06500010216149800081070f7c0004081869a000203ec83b000101ee04f800080ef119400040758e660002039c3fb000101c63c4800080db111c000406b866e0002033c5db0001018e2f58000805b00b400040618b26000202dc4df000101462d78000809f06a4000404d994e0002024c095000101161c5800080833644000403f948a000201ec9c5000100ee67a800080732e240004037964e000201ac621000100c63188000804f163c000401b8b2e000200cc5990001005e2b98000801f0ef4000400b8bd20002004c0ad00030024000800f011100260008009002e009c005800f801e000437c80b680170064000800f016e0024222800b00273414475400b8002004c4148031001602e4000801b1316016c00780b7002200f43ab87490fe224fc1bb40198032009e00082a311050066018800b01720a8c0078001016e016c005801b053e004400988290e92025c1e28a4d0496276c11d80f316320742009c00905fa002a000c00700022284009839b0732003c5f380611111004e000800f0012015c43740018036000400c805f0026026a00cc0270032003400040198d5a00640048023001d00660008009001e00c4356805b00260a7c37e816700322cb40fd814f03d21f7c4df80d309120e9463085c08033002400786fd03261f4c0058019122e21ca00cc4d1011a034c3ef4013827a0022000c6ad0012003c0008023001601840c440018012003c02783ff001600240578193035602fc087810906560014018801b02ce250400c80010026045c2b280448033002400581ab001e250427e845b193a2a0401a853709f22fe468986c48027002400581ab015e059c4a08193017e043c084832b000a00c400d8001022e258400c81ed03e630cc02840018012003c005894109fa00c402d860d0c1e241c36287150e161c8427c87450e4a0d7c2ab8c390072004c00081348017003c00580b70016009e004800f0d5a008e05781688017002c01186f911a9) (ReplayFast.packedGroup 5 0x204c00280c7010213e400781a480230014409800d00220cc400281ab010213e461e8a81011a2292008c1bf013500365e1800980120cc400280b7015e0024356818b017e003402f808102d213e449b800f893e0e94049400d800a02dc05786ad010a05a41914009800a000c05b80af02ce190400486ad0316003402f808b1142031c00a832909f2221c02884390d8a05a4161809f11fe00a40b9400d837e00260578005016e1ab40b48000800b1be42548087001e001407a8013001a00444418003001223ac2e288d51006008a008c00d091e00440018081010a0a7c048807704b210ec01240138006002400288eb001e03d441480130b8a1c12009c00911d6116c2478a97002302040048e55053e0244049834b00ed0016001800f01ea19042e18a07000a004400d800d0025006e00186410386116c66280210cea0f4c30c8611051a23744628b6702f23272009c0030c82070c2e18a0700121f940aa88730662350c028888d016602f4066811d09f205fc0ac817d0cfe17cc00984570eba22b44a340138006170c320824480230dec042808109f2004c00680108027000c2e1864108b6340401086750aae14dc03f88ef0006099413382f68023000c004887302aa350c446829f0122035c12c821103890016001800f01ea170c004800500221c1400483290039004600186410b861c1440c8873018e0142002c003001e03d40028d050012206400d832b00390016001808109f2003c07a86410b860dec10c80050026116c540867500fe004440781ab0035004e00480588023040c05588ee801f000c004800f11c2341437e8910801f003c16b82bb001e000c7718009003a0cac026400f801e000c00480f50026000c07a864100120dec00888e10fde230443c85c705fe116c6a180230cea224c0408091015613e40528079150100460238003010a026c008829f012201dc12c802580a605ac03d4023800619040e1845b198a19d41e986190c220a3408588dc801f003c0118829035603d4023800911d6383c04040238432003c004802311c2207c02381ab0102383c07a40238006002407a802310e6203c66281ab15922a02011c00301ea00146a180470006170c320800906f60204008829f012213e4289802308b62a0433a80ab00f1008e33f83c11119003e007804d1225003e02680e280131be42548009001a0094011800f1226327c53d80030012010c005818d1432058415387f90fe100960328008804700240068009001e021c01e80030086002c0c68a1902c20a9c142806501ea19042e1810506f6281c0e186710cea183422884610d8a00ac27c83a5013a008c53f88930096)) (q (ReplayFast.packedGroup 3 0x14362803102de00240b6817103220152000c00b000202440428005001e032c36284f900d2007c24f400b801e327c00680050122021436281a502fe0124027800b0785003e006800500bd0036006848f0992011c040400d800a0a8c0198007001e06fc0018005001a020461e8093074a146a007c005015e09ba006c0050012000c03888a48013001c0068009024d003600288130022017c4d780050022017c409800d0012003c0028003054622d432f87db1142031c5c98329110e004c43680eb058607d408380a70a5a13e42a88553002a068c0c240138006170c0638b93003227041ba824312f9003e002801100be) (q (ReplayFast.packedGroup 2 0x6005800101d20cc4093800300120014051819d001a21b426a88a502de10aa006c003000a19046a1888700a21b14059806080170004002800d0012000c00786ad06620ca4443800b09f206943618017151229fc05983a5009200fc0138221114a137409283cb1741002e00286c5007200c445c81410012) (ReplayFast.packedGroup 0 0x38003000e0002001c0050219)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h30 h43 h44 h58 h59 h64 h66 h81 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u107 := (R u43 Z2170 43)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3932,(R u1 Z5 1),(R u1 Z5 1)⟩,Z935,(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z4046,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),(R u57 (R u43 Z2076 43) 57),Z2908⟩,⟨⟨(R Z544 u107 107),Z4125,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1401,Z2340,(R u128 Z3308 128)⟩,⟨(R u7 Z722 7),(R u30 Z1609 30),(R (R Z2562 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1012 84),(R u37 Z1907 37),(R u126 Z2784 126)⟩,⟨⟨(R Z410 u137 137),Z4065,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u84 Z1220 84),Z2144,(R u121 Z3027 121)⟩,⟨⟨Z594,Z4153,Z594,Z594⟩,(R (R Z1498 u94 94) u125 125),(R u126 Z2371 126),Z3353⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2613,Z3746⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3973,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u57 Z1254 57),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R Z3129 u62 62)⟩,⟨Z635,Z1562,(R Z2430 u107 107),Z3443⟩,⟨Z787,Z1755,Z2650,Z3868⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4011,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2031,Z2860⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R (R Z1365 u59 59) u155 155),(R Z2274 u107 107),(R u128 Z3247 128)⟩,⟨Z685,Z1584,Z2483,Z3550⟩,⟨(R u1 Z821 1),(R (R Z1840 u44 44) u164 164),(R u84 Z2683 84),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3938,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z950 84),(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z362 71),Z4051,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4131,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,(R u26 Z1410 26),(R Z2353 u62 62),Z3317⟩,⟨(R u71 Z733 71),(R (R Z1631 u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1912 37),Z2792⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1226 84),Z2154,(R u121 Z3040 121)⟩,⟨⟨(R Z598 u92 92),Z4158,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u30 (R u26 Z1505 26) 30),(R u126 Z2375 126),Z3380⟩,⟨Z770,Z1724,(R (R Z2619 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3977,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1099 u150 150),(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R u26 Z457 26),Z4091,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u26 Z1291 26),Z2260,Z3225⟩,⟨(R Z647 u69 69),Z1566,Z2437,Z3470⟩,⟨Z795,Z1765,Z2658,Z3896⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4016,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),Z2049,Z2866⟩,⟨⟨Z499,Z4110,Z499,Z499⟩,Z1384,(R u37 Z2290 37),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z696,Z1591,(R u57 Z2497 57),Z3602⟩,⟨Z864,Z1846,(R u84 Z2689 84),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3944,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u84 Z997 84),(R u101 Z1895 101),Z2757⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1203 u20 20),Z2122,(R u121 Z2936 121)⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,(R u30 Z1450 30),Z2359,Z3322⟩,⟨(R u71 Z742 71),(R (R Z1653 u92 92) u94 94),(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R Z1044 u5 5),(R u101 Z1934 101),(R u126 Z2796 126)⟩,⟨⟨Z436,Z4074,Z436,Z436⟩,(R u57 (R u26 Z1239 26) 57),(R Z2166 u122 122),(R u128 Z3084 128)⟩,⟨⟨(R Z621 u5 5),Z4164,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 (R u26 Z1517 26) 30),Z2385,Z3386⟩,⟨Z775,Z1728,Z2642,Z3811⟩⟩,⟨⟨⟨Z293,Z4002,Z293,Z293⟩,Z1112,Z2011,Z2833⟩,⟨⟨Z467,Z4095,Z467,Z467⟩,(R u30 (R u26 Z1300 26) 30),Z2264,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z658 30),Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z799,Z1814,(R Z2670 u20 20),Z3902⟩⟩,⟨⟨⟨Z334,Z4037,Z334,Z334⟩,(R u7 Z1149 7),Z2056,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u43 Z509 43),Z4115,(R u43 Z509 43),(R u43 Z509 43)⟩,(R Z1389 u92 92),(R u101 Z2311 101),(R u128 Z3298 128)⟩,⟨(R Z703 u94 94),Z1597,(R u121 Z2516 121),Z3610⟩,⟨(R u26 Z882 26),Z1861,Z2694,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1003 84),(R u101 Z1901 101),Z2769⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,Z1210,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,(R Z1473 u157 157),(R u126 Z2367 126),Z3327⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3696⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3968,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1051,(R u101 Z1939 101),Z2806⟩,⟨⟨(R u26 Z446 26),Z4080,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 Z1248 57),(R u43 Z2181 43),(R u57 Z3117 57)⟩,⟨Z628,Z1557,(R u43 Z2394 43),Z3424⟩,⟨Z779,Z1735,Z2646,Z3824⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4006,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1124 u94 94),Z2026,Z2855⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4101,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,Z1353,Z2268,(R u128 Z3243 128)⟩,⟨(R u30 Z671 30),Z1580,(R u128 Z2467 128),Z3519⟩,⟨Z806,Z1822,(R u84 Z2677 84),Z3908⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4041,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2064,(R u128 Z2887 128)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,Z1393,Z2329,(R u128 (R u126 Z3303 126) 128)⟩,⟨(R u7 Z713 7),Z1605,Z2541,Z3633⟩,⟨(R (R (R Z915 u66 66) u81 81) u90 90),Z1867,(R u37 Z2712 37),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3933,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z938 u20 20),(R u37 Z1876 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z4047,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u57 (R u43 Z2080 43) 57),(R u57 Z2923 57)⟩,⟨⟨(R Z545 u107 107),Z4126,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1404,Z2342,(R u128 Z3309 128)⟩,⟨(R u7 Z723 7),Z1614,(R (R Z2563 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1908 37),Z2786⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1221 84),Z2145,(R u121 Z3029 121)⟩,⟨⟨(R Z595 u92 92),Z4154,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1499 u125 125),(R u126 Z2372 126),Z3359⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3974,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1087 30),(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨(R u26 Z454 26),Z4086,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u121 Z1274 121),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u128 (R u126 Z3198 126) 128)⟩,⟨Z637,Z1563,(R Z2433 u107 107),Z3445⟩,⟨Z788,(R Z1760 u66 66),Z2652,Z3870⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2033,Z2862⟩,⟨⟨Z494,Z4107,Z494,Z494⟩,(R (R Z1366 u59 59) u155 155),Z2276,(R Z3263 u125 125)⟩,⟨Z687,Z1585,Z2488,Z3551⟩,⟨(R u1 Z827 1),(R (R Z1842 u44 44) u164 164),Z2685,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z952 84),(R u101 Z1890 101),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z363 71),Z4052,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1197,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R (R Z570 u44 44) u140 140),Z4133,(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1413,(R Z2354 u62 62),Z3318⟩,⟨(R u71 Z736 71),(R u128 Z1641 128),Z2573,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1913 37),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z427 65),Z4070,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1227 84),Z2156,(R Z3050 u107 107)⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R u30 (R u26 Z1506 26) 30),Z2377,Z3382⟩,⟨Z771,Z1725,(R (R Z2620 u59 59) u179 179),Z3794⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3979,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1106,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨(R u26 Z459 26),Z4092,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2261,Z3226⟩,⟨(R Z651 u69 69),Z1568,Z2439,Z3472⟩,⟨Z796,(R u43 Z1773 43),Z2659,Z3897⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4034,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),Z2050,Z2869⟩,⟨⟨(R u43 Z500 43),Z4111,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1385,(R u37 Z2291 37),(R u128 (R u126 Z3294 126) 128)⟩,⟨(R Z699 u94 94),Z1592,(R u57 Z2499 57),Z3603⟩,⟨(R u26 Z869 26),Z1852,(R u84 Z2691 84),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3945,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z999 84),(R u101 Z1896 101),Z2760⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u20 20),Z2126,(R u121 Z2937 121)⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,(R u30 Z1451 30),(R u126 Z2361 126),Z3323⟩,⟨(R u71 Z745 71),Z1659,Z2590,Z3689⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,(R Z1046 u5 5),(R u101 Z1936 101),(R u126 Z2797 126)⟩,⟨⟨Z440,Z4075,Z440,Z440⟩,(R u57 (R u26 Z1242 26) 57),(R Z2167 u122 122),(R u128 Z3095 128)⟩,⟨⟨(R Z623 u5 5),Z4166,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R u30 Z1524 30) u62 62),(R u43 Z2388 43),Z3388⟩,⟨Z776,Z1729,Z2643,Z3820⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4003,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1118,Z2022,Z2837⟩,⟨⟨Z470,Z4096,Z470,Z470⟩,(R u30 (R u26 Z1305 26) 30),Z2265,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z662 30),Z1574,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨Z801,(R Z1817 u107 107),Z2674,Z3905⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4038,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1161 71),Z2058,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u43 Z512 43),Z4118,(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1390 u92 92),(R u101 Z2317 101),(R u128 Z3299 128)⟩,⟨(R Z704 u94 94),Z1598,(R u121 Z2519 121),Z3612⟩,⟨(R u26 Z884 26),Z1864,Z2700,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1006 84),(R u101 (R Z1904 u69 69) 101),(R Z2774 u62 62)⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,(R u84 Z1213 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨Z581,Z4149,Z581,Z581⟩,(R (R Z1495 u94 94) u125 125),Z2368,Z3328⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2594,Z3742⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3969,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1058,(R u101 Z1940 101),Z2807⟩,⟨⟨Z447,Z4082,Z447,Z447⟩,(R u57 Z1250 57),(R u43 Z2183 43),(R u57 Z3118 57)⟩,⟨Z629,Z1558,(R u43 Z2401 43),Z3425⟩,⟨Z780,Z1749,Z2647,Z3825⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4007,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1125,Z2028,Z2856⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4102,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,Z1358,Z2269,(R u128 Z3244 128)⟩,⟨(R Z674 u142 142),Z1581,(R u128 Z2475 128),Z3521⟩,⟨Z808,Z1824,(R u84 Z2680 84),Z3909⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R u57 (R u43 Z2067 43) 57),(R u128 Z2894 128)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,(R u26 Z1395 26),Z2330,(R u128 (R u126 Z3304 126) 128)⟩,⟨(R u7 Z714 7),Z1606,Z2547,Z3635⟩,⟨Z917,Z1868,(R u37 Z2714 37),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3934,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z940 u20 20),(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨(R Z360 u136 136),Z4049,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1182,(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,(R u26 Z1406 26),Z2344,(R u128 Z3310 128)⟩,⟨(R u7 Z725 7),(R u30 Z1617 30),(R (R Z2565 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1909 37),(R u126 Z2788 126)⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,Z2148,(R u121 Z3036 121)⟩,⟨⟨(R Z596 u92 92),Z4155,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 (R u26 Z1501 26) 30),Z2373,Z3372⟩,⟨Z768,Z1712,(R (R Z2616 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3975,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u30 Z1091 30),(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R u121 Z1277 121),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨Z638,Z1564,(R Z2434 u107 107),Z3446⟩,⟨Z790,(R Z1761 u66 66),Z2653,Z3871⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4013,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2034,Z2863⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2278 37),(R u128 (R u126 Z3291 126) 128)⟩,⟨Z691,Z1586,(R u57 Z2490 57),Z3598⟩,⟨(R u1 Z830 1),(R (R Z1843 u44 44) u164 164),(R u84 Z2686 84),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u101 Z1891 101),Z2753⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1198,(R Z2112 u107 107),(R u57 Z2928 57)⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4134,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1447,Z2356,Z3319⟩,⟨(R u71 Z739 71),(R u128 Z1642 128),Z2579,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1932 101),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z428 65),Z4072,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1232,Z2158,Z3052⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R u30 (R u26 Z1511 26) 30),Z2382,Z3384⟩,⟨Z773,Z1726,Z2632,Z3795⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z1108,(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨(R u26 Z460 26),Z4093,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u30 (R u26 Z1294 26) 30),Z2262,Z3227⟩,⟨Z652,Z1569,Z2444,Z3475⟩,⟨Z797,Z1788,Z2661,Z3898⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4035,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),Z2054,Z2875⟩,⟨⟨(R u43 Z503 43),Z4113,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1387,(R Z2299 u173 173),(R u128 Z3295 128)⟩,⟨(R Z701 u94 94),Z1594,(R u57 Z2503 57),Z3604⟩,⟨(R u26 Z873 26),Z1853,(R u84 Z2692 84),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1000 84),(R u101 Z1898 101),Z2765⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1207 u20 20),Z2135,(R u121 Z2938 121)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,(R u30 Z1456 30),Z2362,Z3324⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3690⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,(R Z1047 u5 5),(R u101 Z1937 101),(R u126 Z2799 126)⟩,⟨⟨(R u26 Z443 26),Z4076,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2168 u122 122),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z625 u5 5),Z1553,(R u43 Z2389 43),Z3390⟩,⟨Z777,Z1732,Z2644,Z3821⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4004,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1121,Z2023,Z2843⟩,⟨⟨Z473,Z4097,Z473,Z473⟩,(R (R (R u26 Z1312 26) u58 58) u154 154),Z2266,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z664 30),Z1577,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨Z802,Z1818,Z2675,Z3906⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4039,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1163 71),Z2060,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z514,Z4119,Z514,Z514⟩,(R Z1391 u92 92),(R u101 Z2320 101),(R u128 (R u126 Z3301 126) 128)⟩,⟨Z705,Z1603,(R u121 Z2525 121),Z3613⟩,⟨(R Z887 u20 20),Z1865,(R u37 Z2703 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3950,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1008 84),Z1905,(R u126 Z2781 126)⟩,⟨⟨(R u1 Z389 1),Z4062,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1215 84),(R (R Z2142 u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z587,Z4150,Z587,Z587⟩,(R (R Z1496 u94 94) u125 125),(R u126 Z2369 126),Z3351⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),Z2604,Z3743⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3970,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1941 101),Z2808⟩,⟨⟨(R u26 Z450 26),Z4083,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1251 57),(R u43 Z2185 43),(R u57 Z3123 57)⟩,⟨Z631,Z1559,Z2406,Z3427⟩,⟨Z782,Z1750,Z2648,Z3854⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4008,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),Z2029,Z2857⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4103,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,(R (R Z1363 u59 59) u155 155),(R Z2270 u107 107),(R u128 Z3245 128)⟩,⟨Z679,Z1582,(R u128 Z2480 128),Z3524⟩,⟨Z809,Z1831,Z2681,Z3910⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4044,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u128 Z2896 128)⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,(R u26 Z1397 26),Z2333,(R u128 (R u126 Z3305 126) 128)⟩,⟨(R u7 Z716 7),(R u30 Z1607 30),Z2551,Z3642⟩,⟨Z928,Z1869,(R u37 Z2716 37),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z948 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z361 71),Z4050,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1186,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,(R u26 Z1407 26),Z2347,(R u128 Z3315 128)⟩,⟨(R Z728 u143 143),(R u30 Z1620 30),(R (R Z2566 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1019 84),(R u37 Z1910 37),(R u126 Z2790 126)⟩,⟨⟨(R u65 Z421 65),Z4068,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1225 84),Z2150,(R u121 Z3038 121)⟩,⟨⟨(R Z597 u92 92),Z4157,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1503 30),(R u126 Z2374 126),Z3375⟩,⟨Z769,Z1723,(R (R Z2618 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3976,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1094 30),(R u37 (R u7 Z1974 7) 37),Z2821⟩,⟨⟨(R u26 Z456 26),Z4090,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u121 Z1280 121),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3211⟩,⟨Z644,Z1565,Z2435,Z3469⟩,⟨Z791,(R Z1763 u66 66),Z2655,Z3895⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4014,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),Z2048,Z2865⟩,⟨⟨(R u43 Z497 43),Z4109,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1378,(R u37 Z2284 37),(R u128 (R u126 Z3292 126) 128)⟩,⟨Z693,Z1590,(R u57 Z2493 57),Z3601⟩,⟨(R Z833 u145 145),(R (R Z1844 u44 44) u164 164),(R u84 Z2688 84),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u81 81),(R u101 Z1892 101),Z2754⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4135,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,(R u30 Z1449 30),(R u126 Z2358 126),Z3321⟩,⟨(R u71 Z740 71),(R u128 Z1652 128),(R Z2588 u122 122),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 Z1933 101),Z2795⟩,⟨⟨(R u65 Z431 65),Z4073,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,(R Z2164 u122 122),(R u128 Z3083 128)⟩,⟨⟨(R Z620 u5 5),Z4162,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 (R u26 Z1512 26) 30),(R u43 Z2383 43),Z3385⟩,⟨Z774,Z1727,Z2641,Z3810⟩⟩,⟨⟨⟨Z289,Z4001,Z289,Z289⟩,Z1109,(R u101 (R u71 Z2000 71) 101),Z2832⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,(R u30 (R u26 Z1299 26) 30),Z2263,Z3231⟩,⟨Z653,Z1571,Z2450,Z3488⟩,⟨Z798,(R Z1813 u107 107),Z2664,Z3901⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4036,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2055,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u43 Z506 43),Z4114,(R u43 Z506 43),(R u43 Z506 43)⟩,(R Z1388 u92 92),(R u101 Z2304 101),(R u128 Z3297 128)⟩,⟨(R Z702 u94 94),Z1595,Z2511,Z3608⟩,⟨(R u26 Z881 26),Z1858,(R u84 Z2693 84),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1002 84),(R u101 Z1899 101),Z2766⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1209 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨Z577,Z4147,Z577,Z577⟩,(R u30 Z1457 30),(R u126 Z2365 126),Z3325⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3691⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3967,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1049 u5 5),(R u101 Z1938 101),Z2802⟩,⟨⟨Z444,Z4078,Z444,Z444⟩,(R u57 (R u26 Z1245 26) 57),(R Z2169 u122 122),(R u57 Z3116 57)⟩,⟨Z626,Z1554,Z2392,Z3412⟩,⟨Z778,Z1734,Z2645,Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4005,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1123 u94 94),Z2025,Z2850⟩,⟨⟨Z479,Z4098,Z479,Z479⟩,Z1341,Z2267,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z668 30),Z1579,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨Z803,Z1819,Z2676,Z3907⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4040,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),Z2061,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R Z1392 u92 92),(R Z2325 u125 125),(R u128 (R u126 Z3302 126) 128)⟩,⟨(R u7 Z710 7),Z1604,(R Z2537 u81 81),Z3632⟩,⟨(R u84 Z903 84),Z1866,(R u37 Z2708 37),Z3927⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u84 Z1009 84),(R u37 Z1906 37),Z2783⟩,⟨⟨(R u1 Z392 1),Z4064,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1219 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨(R Z593 u92 92),Z4152,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1497 u94 94) u125 125),Z2370,Z3352⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),Z2606,Z3745⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R (R Z1075 u69 69) u81 81),Z1958,Z2810⟩,⟨⟨(R u26 Z452 26),Z4084,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u57 Z1253 57),(R u43 Z2188 43),(R u57 Z3124 57)⟩,⟨Z632,Z1560,Z2424,Z3430⟩,⟨Z785,Z1752,Z2649,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4010,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),Z2030,Z2859⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4104,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,(R (R Z1364 u59 59) u155 155),(R Z2272 u107 107),(R u128 Z3246 128)⟩,⟨Z682,Z1583,(R u128 Z2481 128),Z3545⟩,⟨(R u1 Z814 1),(R (R Z1839 u44 44) u164 164),(R u84 Z2682 84),Z3912⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4045,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u128 Z2900 128)⟩,⟨⟨(R Z541 u107 107),Z4124,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u26 Z1398 26),Z2336,(R u128 (R u126 Z3306 126) 128)⟩,⟨(R u7 Z720 7),(R u30 Z1608 30),Z2560,Z3644⟩,⟨Z932,Z1870,(R Z2722 u181 181),Z3931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
