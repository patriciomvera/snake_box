import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 117112149942421) (lf 3211553)) (node (lf 1695919) (lf 11745452199) (lf 53332690051161) (lf 3277149)) (node (lf 30238247673875) (lf 104465887019158) (lf 136904835916005) (lf 11543085063)) (node (lf 53330676293663) (lf 12101532535098593296452) (lf 1859763) (lf 123156577386536))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 6510288921) (lf 3457325)) (node (lf 14027202705) (lf 3288702993) (lf 6913040483) (lf 3391845)) (node (lf 48930482233365) (lf 12953493661) (lf 9224444023324234498218) (lf 15033491552)) (node (lf 123708011454623) (lf 1925339) (lf 25502253148) (lf 16644407340))) (node (node (lf 1237127) (lf 128104447402121) (lf 6510321755) (lf 3522875)) (node (lf 46731190509587) (lf 3959873587) (lf 13134550210374361710628) (lf 3441009)) (node (lf 32437539397651) (lf 175926222913568) (lf 130307833036972) (lf 10201194520)) (node (lf 11208532131) (lf 1712335) (lf 3293443) (lf 12214460470))) (node (node (lf 756683911430455428) (lf 26941055131685) (lf 123709890928845) (lf 3490121)) (node (lf 99516339626131) (lf 1387137825643986964) (lf 131407277777063) (lf 3473789)) (node (lf 6375612447) (lf 5704884293) (lf 1657385143260479568) (lf 13892812828)) (node (lf 88253503491431971867082756) (lf 12470404363979179180050) (lf 3178773) (lf 16644522042)))) (node (node (node (node (lf 1597573) (lf 2031683) (lf 1597573) (lf 1597573)) (lf 56627600613411) (lf 117112082825364) (lf 3211559)) (node (lf 5435957261) (lf 16040583343) (lf 12986944728738600517664) (lf 3318163)) (node (lf 100615582834835) (lf 1531963) (lf 136355080093924) (lf 12214255623)) (node (lf 35736342732817) (lf 12101532535098593280008) (lf 974903) (lf 98967589650476))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 6376087635) (lf 3391797)) (node (lf 3422724115) (lf 4362477585) (lf 6913024035) (lf 3539301)) (node (lf 10330573011789929414664) (lf 105565599924380) (lf 7315742821) (lf 15436144742)) (node (lf 123708011454621) (lf 5167947789) (lf 25636552814) (lf 12080144436))) (node (node (lf 22541666164741) (lf 1044931881915957384) (lf 6510321749) (lf 3440961)) (node (lf 46731190542357) (lf 12282405043) (lf 1062977070778040516) (lf 3539313)) (node (lf 981886983952621714) (lf 17248559281) (lf 909415) (lf 125354526933016)) (node (lf 24741763391523) (lf 1712209) (lf 3482023) (lf 125356540198966))) (node (node (lf 918820095555379332) (lf 11068532859376786243596) (lf 1008927827197329564) (lf 3260747)) (node (lf 99516339658901) (lf 12148056213) (lf 1044962122311188646) (lf 3383707)) (node (lf 12819112095) (lf 6778560517) (lf 1657384043480219696) (lf 126454307012636)) (node (lf 125905424130211) (lf 1794259) (lf 3375385) (lf 13893107776)))) (node (node (node (node (lf 1597587) (lf 15033172047) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 14899888326) (lf 3408169)) (node (lf 3288604689) (lf 3288719405) (lf 141302345490653) (lf 3440993)) (node (lf 12282175639) (lf 9224227823600260169882) (lf 7449976939) (lf 12885426183)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 2097401) (lf 11543273516))) (node (node (node (lf 11074183301) (lf 16644866148) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 16846135515) (lf 3522869)) (node (lf 10134659219) (lf 106114751766697) (lf 15369789603) (lf 3457383)) (node (lf 88520954929289) (lf 106115691372719) (lf 893005) (lf 92369177608216)) (node (lf 123708011454609) (lf 14832738501) (lf 17249009888) (lf 116560312827956))) (node (node (lf 1677860873) (lf 32438613270563) (lf 6510321693) (lf 3547567)) (node (lf 29139004465157) (lf 12550856883) (lf 1062977070777794724) (lf 3252619)) (node (lf 51129237069845) (lf 581699) (lf 131407344681134) (lf 94568469331996)) (node (lf 55528894275619) (lf 794705) (lf 3383707) (lf 12482797626))) (node (node (lf 9961593105864873607174) (lf 3288719403) (lf 1826911) (lf 3227987)) (node (lf 117110136316053) (lf 1396180759362289702) (lf 7047274597) (lf 3506559)) (node (lf 12819095703) (lf 125908377182341) (lf 811091) (lf 100066832859176)) (node (lf 99517413531813) (lf 51132995624981) (lf 3490073) (lf 126456722931776)))) (node (node (node (node (lf 4630585349) (lf 15435874383) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 122059885166742) (lf 3522857)) (node (lf 10805715081) (lf 35737416605737) (lf 1013431976714698912) (lf 3539297)) (node (lf 1253401) (lf 12550840493) (lf 16040960235) (lf 1695879)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 138004414546106) (lf 116559775957036))) (node (node (lf 188423) (lf 10920940892388331929608) (lf 14698569883) (lf 3473719)) (node (lf 1220629) (lf 3691421747) (lf 55531981545509) (lf 3457387)) (node (lf 84122707067016) (lf 1581121) (lf 59930162339885) (lf 102264782405656)) (node (lf 2617548835) (lf 663631) (lf 3195139) (lf 16644472884))) (node (node (lf 92918464454789) (lf 102815948431523) (lf 105180088500219139439820828) (lf 3375433)) (node (lf 83418980732527781374738436) (lf 1482805) (lf 61029808136231) (lf 3375485)) (node (lf 14832378013) (lf 1630403) (lf 7449976881) (lf 105563585773596)) (node (lf 55528894308389) (lf 114912791199888) (lf 3244303) (lf 116560715481146))) (node (node (lf 1302663) (lf 7449468971) (lf 15101321435) (lf 3424597)) (node (lf 117110136283269) (lf 11437512780695877238806) (lf 860261) (lf 10469212167)) (node (lf 18144022470681) (lf 12027736546106338197510) (lf 2056419) (lf 13087604776)) (node (lf 125906229469349) (lf 12544182333624451366932) (lf 3244315) (lf 14227767363))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 121510330671253) (lf 3326241)) (node (lf 927837191354318982) (lf 12819226795) (lf 53332690051105) (lf 3342685)) (node (lf 30238650343447) (lf 100617260679318) (lf 128108608659625) (lf 11543830572)) (node (lf 18143888220177) (lf 12101532530699875680264) (lf 1728691) (lf 125355600674856))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 1794139) (lf 3522861)) (node (lf 1204243) (lf 35737416572945) (lf 7181475939) (lf 3424613)) (node (lf 10330320810210796666888) (lf 12953428125) (lf 1941613) (lf 15301640199)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 25502253148) (lf 100067638165556))) (node (node (lf 1368199) (lf 792726454291169416) (lf 53332555816989) (lf 3350935)) (node (lf 46732801122323) (lf 3691405347) (lf 13134568226422339960868) (lf 3457393)) (node (lf 50031738724379) (lf 175926222913568) (lf 1957999) (lf 13892780056)) (node (lf 11476983971) (lf 1695943) (lf 3326211) (lf 13893025846))) (node (node (lf 24740957921293) (lf 59926672416811) (lf 123709890928797) (lf 3539273)) (node (lf 117108525670547) (lf 169328347742228) (lf 128108608413863) (lf 3506557)) (node (lf 2080595991) (lf 6778626117) (lf 1657385143260479536) (lf 116558702215196)) (node (lf 88255274378863047984037892) (lf 1745107) (lf 3211543) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 2031811) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 990909030104334484) (lf 3227943)) (node (lf 2214731785) (lf 8781505959783715651750) (lf 12986944728738600452128) (lf 3342687)) (node (lf 10268893331) (lf 172627285393450) (lf 128108541542568) (lf 12214919222)) (node (lf 53328528777233) (lf 647245) (lf 7986798647) (lf 100067101294636))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 6376087579) (lf 3424565)) (node (lf 5570207763) (lf 91880723694654925561987088) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 10330573015638421454856) (lf 102266662387868) (lf 7315742765) (lf 2031623)) (node (lf 106113677861009) (lf 7315628109) (lf 25636552798) (lf 13087703092))) (node (node (lf 1677795333) (lf 1044931881915941000) (lf 53332555767837) (lf 3473729)) (node (lf 29138736029701) (lf 12550840499) (lf 1062977070778040484) (lf 3359091)) (node (lf 1286173) (lf 17248559265) (lf 7449927727) (lf 126454038577176)) (node (lf 29139809902627) (lf 663629) (lf 3490053) (lf 126456051843126))) (node (node (lf 647185) (lf 11879686315) (lf 1008927827197264028) (lf 3293515)) (node (lf 117108525703317) (lf 99517749035156) (lf 1071984270166769830) (lf 3408255)) (node (lf 10671579287) (lf 55531042086981) (lf 974947) (lf 16644276252)) (node (lf 99517413499043) (lf 1728659) (lf 3408153) (lf 116561118134336)))) (node (node (node (node (lf 1597603) (lf 15034081376) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 14899888278) (lf 3424553)) (node (lf 5436088337) (lf 35737416622121) (lf 141302345490593) (lf 3473761)) (node (lf 12282159251) (lf 12953542837) (lf 7315742763) (lf 12886007872)) (node (lf 53330676293657) (lf 1695949) (lf 2040040) (lf 13087637548))) (node (node (node (lf 13221666949) (lf 16644882534) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 14967070931) (lf 3359031)) (node (lf 10403111059) (lf 97318390276241) (lf 15504007331) (lf 3506535)) (node (lf 720660063086346376) (lf 106115691372703) (lf 892973) (lf 94568200896536)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 17249009856) (lf 123157382692916))) (node (node (lf 2751602697) (lf 58827831877675) (lf 6241820749) (lf 3227973)) (node (lf 46731190509573) (lf 12282388643) (lf 1892455) (lf 3449251)) (node (lf 51129237020685) (lf 680003) (lf 131407076245678) (lf 98966515908636)) (node (lf 29140078370853) (lf 6510223377) (lf 3178765) (lf 13087752250))) (node (node (lf 1302673) (lf 3288719399) (lf 6510338139) (lf 3277139)) (node (lf 99516339626117) (lf 1396180759362289686) (lf 860263) (lf 3539327)) (node (lf 14966579351) (lf 954875284410613892) (lf 811059) (lf 102265856147496)) (node (lf 95119098552453) (lf 46734814781461) (lf 3522841) (lf 16644571200)))) (node (node (node (node (lf 1409392645) (lf 15436734566) (lf 1409392645) (lf 1409392645)) (lf 127005338443943) (lf 6510288981) (lf 3195179)) (node (lf 11879456905) (lf 3288703017) (lf 1153045214564843680) (lf 3309923)) (node (lf 18143619768341) (lf 12550840477) (lf 16846266603) (lf 14227767303)) (node (lf 87046201075363972919820304) (lf 1925327) (lf 25502253148) (lf 123156845821996))) (node (node (lf 319495) (lf 10920940892388331913224) (lf 16846119067) (lf 3522871)) (node (lf 29138736029715) (lf 3959857203) (lf 57731139018789) (lf 3285391)) (node (lf 87971199107208) (lf 21475369008) (lf 7315497005) (lf 105563317338136)) (node (lf 2885984291) (lf 647239) (lf 3227907) (lf 102266795671606))) (node (node (lf 92919001325701) (lf 129204227498147) (lf 123709890978005) (lf 3408201)) (node (lf 86321931657363) (lf 169328347856932) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 8117288054694580748428) (lf 1728707) (lf 7449944113) (lf 10469531676)) (node (lf 29140078338053) (lf 1728595) (lf 3260687) (lf 123157785346106))) (node (node (lf 1433735) (lf 7449468967) (lf 15101321375) (lf 3473749)) (node (lf 6641530511650192507012) (lf 100617327796375) (lf 7047258153) (lf 10470088732)) (node (lf 35736342749213) (lf 1035941177349128326) (lf 2056403) (lf 11274936360)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 3326235) (lf 14228676692))))) (node (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 120960574963908) (lf 3178789)) (node (lf 1187857) (lf 12819226791) (lf 53332690018337) (lf 3211615)) (node (lf 10256524826167014998022) (lf 104465886920854) (lf 136904835915945) (lf 12080021511)) (node (lf 35736342732825) (lf 12101532535097922191368) (lf 137454121795762) (lf 126455112319016))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 6376104027) (lf 3178801)) (node (lf 1543675923) (lf 4362477609) (lf 6778806307) (lf 3457381)) (node (lf 84628054144109948558278664) (lf 12148121757) (lf 7315742821) (lf 15301927012)) (node (lf 106113677893785) (lf 7315529805) (lf 7986864223) (lf 102266661453876))) (node (node (lf 1630343) (lf 1044931881915957412) (lf 6241869909) (lf 3375425)) (node (lf 15944596496389) (lf 3691405331) (lf 128108474425541) (lf 3482023)) (node (lf 10404368998033204142098) (lf 17248559295) (lf 7449960551) (lf 116558433779736)) (node (lf 8338730055520019054755) (lf 1827023) (lf 3350935) (lf 116560447045686))) (node (node (lf 24740957888517) (lf 59926403964965) (lf 123709890863261) (lf 3195211)) (node (lf 117110136283283) (lf 12148170917) (lf 1071984270166999238) (lf 3539325)) (node (lf 6375596059) (lf 6778691653) (lf 1657385143260282928) (lf 123155772080156)) (node (lf 95119098552483) (lf 14698586323) (lf 3227927) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 14227767375) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 120960574849172) (lf 3326247)) (node (lf 3288473609) (lf 1450033) (lf 12986944728738332016672) (lf 3375457)) (node (lf 100615985504407) (lf 172627285393434) (lf 136355080093864) (lf 12482723847)) (node (lf 53330676293661) (lf 745551) (lf 17181909224) (lf 102266124582956))) (node (node (node (lf 11074084997) (lf 16644833376) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 14967087323) (lf 3473717)) (node (lf 1812127763) (lf 97318524526761) (lf 15504023779) (lf 3408231)) (node (lf 10330573015638421438472) (lf 105565197271196) (lf 893029) (lf 2031751)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 25636487262) (lf 12080242740))) (node (node (lf 2751537157) (lf 1400875) (lf 6510321741) (lf 3506497)) (node (lf 46730922074117) (lf 12148170915) (lf 1044961022799544484) (lf 3391859)) (node (lf 18143888236565) (lf 1153027620231053472) (lf 909359) (lf 16644243480)) (node (lf 55528088969251) (lf 6510223437) (lf 3514795) (lf 16644489270))) (node (node (lf 647199) (lf 15906218155) (lf 995415378645057692) (lf 3342667)) (node (lf 99516071190661) (lf 1499191) (lf 1071983720075411622) (lf 3441023)) (node (lf 12819095707) (lf 97926681115943859833552900) (lf 974931) (lf 94569274638376)) (node (lf 125905692565667) (lf 14698569875) (lf 3424537) (lf 123158187999296)))) (node (node (node (node (lf 873787397950718084) (lf 15301640271) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 14094483606) (lf 3457321)) (node (lf 5436219409) (lf 3288719401) (lf 141302345474209) (lf 3490145)) (node (lf 12282224791) (lf 12953542829) (lf 7449960491) (lf 1597575)) (node (lf 53330676293649) (lf 1794253) (lf 16846250171) (lf 11543371820))) (node (node (lf 13221798021) (lf 89464347790445215167578120) (lf 16846151899) (lf 3408183)) (node (lf 12013723795) (lf 106114751733905) (lf 15772442787) (lf 3539303)) (node (lf 720660063086346376) (lf 105015911309487) (lf 7315693645) (lf 98966247473176)) (node (lf 8265006124671624773776) (lf 15906611405) (lf 17248813248) (lf 125356405981236))) (node (node (lf 2751668233) (lf 10994520702001000833058) (lf 6241820701) (lf 3211591)) (node (lf 46732801187861) (lf 12282388627) (lf 61029808365639) (lf 3187075)) (node (lf 10478164982626875818004) (lf 811075) (lf 7449976937) (lf 100066027552796)) (node (lf 55528357437477) (lf 663569) (lf 3162383) (lf 12482895930))) (node (node (lf 1433745) (lf 7449485359) (lf 6510338079) (lf 3375445)) (node (lf 117108525670533) (lf 11437512780695877238806) (lf 7047274537) (lf 10200743943)) (node (lf 14966841503) (lf 1026932878448541828) (lf 679987) (lf 105564391079976)) (node (lf 125905692598437) (lf 12544200349672429731908) (lf 3162395) (lf 1695811)))) (node (node (node (node (lf 2483134469) (lf 2031695) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 53332287332377) (lf 3309867)) (node (lf 14026940553) (lf 35737416605713) (lf 1153045214430625952) (lf 3342691)) (node (lf 48930482233367) (lf 12550774941) (lf 15906726059) (lf 14228185172)) (node (lf 106113677910169) (lf 1794243) (lf 3113068) (lf 125355869110316))) (node (node (lf 581639) (lf 92919941079177) (lf 1810525) (lf 3359035)) (node (lf 46730922074131) (lf 3557187619) (lf 13134568226422340206660) (lf 3375473)) (node (lf 87971199090824) (lf 21475368992) (lf 130307900350637) (lf 10201096216)) (node (lf 2886000675) (lf 778319) (lf 3252619) (lf 105565330604086))) (node (node (lf 92919001391241) (lf 1053944579064430763) (lf 123709890977949) (lf 3424585)) (node (lf 99516071190675) (lf 169328347856916) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 2214846491) (lf 1859779) (lf 7449747505) (lf 13087506460)) (node (lf 55528894341157) (lf 6107603027) (lf 3293455) (lf 125356808634426))) (node (node (lf 1433759) (lf 11879702695) (lf 1008928926708908190) (lf 3490133)) (node (lf 7822122132367603810436) (lf 105015642742935) (lf 7047258153) (lf 11274616839)) (node (lf 35736342749209) (lf 5973352517) (lf 2056371) (lf 13892911144)) (node (lf 99517413499013) (lf 12544200349672429617172) (lf 3522845) (lf 15033172035))))) (node (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 120960574963860) (lf 3309861)) (node (lf 2214731789) (lf 16040452263) (lf 12986944728738600517712) (lf 3277151)) (node (lf 10256632915856606773254) (lf 855784546461073558) (lf 136904835899561) (lf 12080701492)) (node (lf 53328528777241) (lf 12101532535098593296392) (lf 974951) (lf 16644374568))) (node (node (node (lf 78582687194285503361908741) (lf 16644735060) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486285992611741450374) (lf 6241869851) (lf 3375413)) (node (lf 1812111379) (lf 3288670225) (lf 7181492323) (lf 3506533)) (node (lf 10330573015638421454868) (lf 105565599989932) (lf 893035) (lf 15435874311)) (node (lf 123705863938201) (lf 7315497029) (lf 210014640652382) (lf 105565196386356))) (node (node (lf 1122313) (lf 1044928033423917192) (lf 6241869853) (lf 3408193)) (node (lf 29139004497941) (lf 3959840803) (lf 128108474179749) (lf 3506545)) (node (lf 981886983952629915) (lf 141300197744801) (lf 909419) (lf 123155503644696)) (node (lf 1351717) (lf 1958095) (lf 3449251) (lf 123157516910646))) (node (node (lf 9887797112474236461060) (lf 11068262641749675245580) (lf 121510330736797) (lf 3244363)) (node (lf 86321931657349) (lf 12148170901) (lf 1071984270166999206) (lf 3359103)) (node (lf 6375596055) (lf 5704818693) (lf 1657385142991847472) (lf 125354795368476)) (node (lf 99517145063587) (lf 14295916691) (lf 3277079) (lf 12885549120)))) (node (node (node (node (lf 1335443) (lf 14228774996) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 14966907031) (lf 3375401)) (node (lf 5435957257) (lf 35737416622125) (lf 12986944727638820388896) (lf 3408225)) (node (lf 10671562903) (lf 12819325099) (lf 1925227) (lf 12483354682)) (node (lf 35736342700049) (lf 876623) (lf 17181909224) (lf 105564659515436))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 14832853203) (lf 3506485)) (node (lf 5570256915) (lf 106114751783081) (lf 15772459235) (lf 3424615)) (node (lf 84122774184073) (lf 106115691405495) (lf 7315693613) (lf 85772107743256)) (node (lf 123708011454617) (lf 14027432133) (lf 141303956119745) (lf 13893009460))) (node (node (lf 22541666230281) (lf 32438747504683) (lf 53332555702301) (lf 3522881)) (node (lf 46732801155093) (lf 12148170899) (lf 1062975421309026468) (lf 3539315)) (node (lf 51129505521691) (lf 565315) (lf 7449960551) (lf 92369446043676)) (node (lf 29140078338083) (lf 5436448785) (lf 3547567) (lf 105565599039546))) (node (node (lf 647215) (lf 8707655931444491223180) (lf 1008927826794610844) (lf 3490125)) (node (lf 117108257235077) (lf 1396146124410372118) (lf 1908841) (lf 3473791)) (node (lf 14966579355) (lf 125908377247941) (lf 974899) (lf 98967321215016)) (node (lf 125906229436579) (lf 1744981) (lf 3473689) (lf 125357211287616)))) (node (node (node (node (lf 1089541) (lf 15302516836) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 14899789974) (lf 3506473)) (node (lf 9731940489) (lf 4362477615) (lf 1153045214564942032) (lf 3514795)) (node (lf 6715326495144419672198) (lf 12953542813) (lf 13355938164705535475754) (lf 1695751)) (node (lf 87045020344130017658339344) (lf 1925325) (lf 16846119099) (lf 13892943916))) (node (node (lf 73735) (lf 10920940888539839889416) (lf 14967070875) (lf 3424567)) (node (lf 7748434236364146507923) (lf 1466419) (lf 1876069) (lf 3359083)) (node (lf 87971199107220) (lf 864796144299262110) (lf 7315693613) (lf 100065759117336)) (node (lf 1335331) (lf 1695823) (lf 3162371) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 10994736874783114616866) (lf 6241755165) (lf 3342663)) (node (lf 46732801122309) (lf 12550824099) (lf 61029808365607) (lf 3219847)) (node (lf 10478164982626875768844) (lf 1614019) (lf 7449976913) (lf 102265050841116)) (node (lf 29139809902597) (lf 6510223377) (lf 3211535) (lf 13893058618))) (node (node (lf 1695889) (lf 3154468903) (lf 12913153249393756454942) (lf 3391829)) (node (lf 117110136348821) (lf 1396180759362191382) (lf 7047274537) (lf 10201653272)) (node (lf 1318945) (lf 1630279) (lf 1666396739890462770) (lf 11274838056)) (node (lf 99517145063557) (lf 12544200349672429731860) (lf 3195163) (lf 1695939)))) (node (node (node (node (lf 4630618117) (lf 2031823) (lf 4630618117) (lf 4630618117)) (lf 100617059360931) (lf 5973385241) (lf 3391789)) (node (lf 11879587985) (lf 4362477613) (lf 1859683) (lf 3375461)) (node (lf 18143619751945) (lf 12953493677) (lf 16846250155) (lf 15033171975)) (node (lf 123705863954585) (lf 1925315) (lf 3113052) (lf 126455380754476))) (node (node (lf 1122439) (lf 97318121824393) (lf 53332555817045) (lf 3391803)) (node (lf 29139004465171) (lf 3557187603) (lf 13134568226422340206628) (lf 3408241)) (node (lf 32437673631771) (lf 175926222913568) (lf 130307497500845) (lf 13087473688)) (node (lf 6644097059) (lf 909391) (lf 3285391) (lf 12214362166))) (node (node (lf 684626317392527492) (lf 1417261) (lf 121510733455517) (lf 3457353)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 108203214782563847118569510) (lf 3441021)) (node (lf 2214846487) (lf 1613893) (lf 7315529777) (lf 10469629980)) (node (lf 55528894275589) (lf 5704933395) (lf 3326223) (lf 126456320278586))) (node (node (lf 1695903) (lf 12819243183) (lf 1843297) (lf 3539285)) (node (lf 1237015) (lf 104465887019174) (lf 860201) (lf 11275395112)) (node (lf 53328528793625) (lf 5436383241) (lf 1859795) (lf 116559507521576)) (node (lf 125906229502117) (lf 121510330785989) (lf 3178785) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x274602c8242939f126440949cd86ca0e124e5c5610ad2151c15388aa91931b7c2ce46418ca2190231ec6e90c79027e04f88c8939312c40e249c782260c022dbc00103c616dc36a860490d31ba443449c584b607122fcc0d70b77051400085bb0bf1270e2d389c188e210424dfc1150601259e4b382dc937b19f417149bb92c6167a4dcc111082d26de1b284bc936b01c42ea86d50bfd13460fa84d0936715243ef49b181aa240a4d7c10f08f6105a4d6c20d1357152426f446d87260e6423646bb81fe04da2edc6bb0bb526a60ec879c934f0ae449248878dd2221a4d2c10b0825268e01784cc93430f1c1e184ea91c30c0417f810d11c1267e0888136933b086417f499b834a06bc23449998a8616a2217c42f085a10424cbc3330662020a4cac1dd03a61e0a4c9c2b910cd230e15a88c293230f442b4446f895a1392234c46f072a11a2438c56f0ada21c2481c2dd0c5718ac481859e931f03fc2388412931b09640e2498b85760b824c4c6d50b6e0002329c6d10ca5261e20a841707d211f2438c2dd10e20fda4c2c4510b3d260e063897e8cdb19b41c8462985ba18a4091498183b213ec11d497f825a18a416e497d85720bd24bdc3d3070d231e1818301050a231a4bcc2eb0b0610224bbc02f00bd25d62b985a112e71a9425f4971894e12a441f496f88920fda4b6c2b905b525ae0818101109523ae0ec88ea92830d944a0496985be259e2ba83f6918b246430ac8c50c2925962d0896391f20fda4b0c59d12bf226c2b446258a0e1332155c2ab0c4a01c24aec6a50979256e0c3848e91ab166c352c8d50d492566210894a92af16bc2c8493b884224ea2f9c52d0b3917b636985ec8b9f173c2f945d78bae01c24aac83b0cb5254e25084da92a3192431b89248b93172430a494f821602da4a6c21d05fd184e3698612909b08ec1a0884d0c25252e1e8848e92930ddc274494782260c0a333c667072125160c2833c90eb04b430a86c50bdd19de43a867692871a843084941894212f249fc111082924c61b284f90985049e20e8193024d02ce05989309277061c49d493d883e24ee02a812c9273044418049378a06132a49ac0cf07f104c609882429267085417f468186de133a334c6810b7f0e442df8668926305ac0a445f18d2e17c2497c84d0bd9171e31585c7125b1b7c2d0486b922a07ec435492b85920c0a435c247099613341d9802f06e5067e0cf886a925313fc1e88386924f044418149258b16083417848e78b12239c2ce49238a060912490c8550675247e1a2830f065122d62b788b4923b083427b82369237064c451c8a30b39246606782e28bc306ac15a834c81b3000406c85b70daa178248bc36f080924560fd8371099911e623c83e90821244e086808290e721cc31e46e78dce1ba43134911909e1b62487c0ef0811243610e84e692170aec16d49098dae16e2483c2bb05c2241633e859c92071b4c36f48398b12152427a883892030e14047838091ff033c20f82dd0aea0fe247ec56f0b5523ee3dc81d9106123e636f86798da619e247bc58905e523d62a4856091e712c426546658cca0e42478c1f905d523be0f2824291db0f8c20348eb85720b82474c57f080d239e2d588e591161b62457c449091d1aae45786aa91c70cbc18048e18432020a423c4a1108d237e2a484dc91bb12b426448db8686236645e82e291af14dc2ce43118b2e0c42310c2690c42167246ac6c50dc1234e10a82d30605234635285c90c5a0b82467c2df108f211c26048cd8432232e1988304919309fc463c169010523162e4862c8bfb173c2fe46218dc21b1431048c3855e020a350c6dd0d4123061f28406917f11440ab48b98afe12c445c84088bef1b5c2fb461f8dba187a45bc0e5116d22f641d8646917707d4121461b8dae186a3fdc7fb002922e606f8014916f0f9c05b46a38da61a8a3e9c7d30e1e005226bc4d70b5122d6449833a9167169c445868c9163213c30748af8dd21af2456c1270c6718cc37485e8915701c41c885d70dae19922e8c5d10c6522a61af84088ba31744322833c914f118c20348a58a02163a451c8550685193632686958d2e1a52450c4c70811227e24486db8db61b74347489d87c6105244dc8530d7d22662b188978b4e225644586bc912721ec2d44891868221ee43d86e68d5f1b4c357463b8b9e18ea447c50709952236277859291171ba4373488985920c02443c6ab09b92216256850309cd220e0c28342910311c42d3487f8dda18de369863690fb0f942c2487b8dd2191243cc2dd0c63173c318487787c61042314c62910eb1b742f546cb8aee167c36588738dd21b62438c5cd0c5d21be06f83e7080d21b622a859e90d706b404148698d9615da32bc58b09ba15cc17a45df8cae171603885c50bbd219e0e982da90cb077416d41a1834206c4041486383b20b6a430c2bb0b420b7433ec83d0dbd17362e6867c90bf0aec16e485d8326216242dc8550679216619e88578b3e215632388538dba1b6a428c6e90d55213e3748632909b1b4c324484b800201c42dc86d70bad16f600085bb8b7a16ea424c4bf108f18b4422c6c50d49210e15c82dc8c9f173c32748418dba19da41fc001072216ec3688666907b171c315483b8dba18a2312c5d50daa18921cfc39f002920e610684dd0ae60bc241bc20f0a96137241ac29f0675) (ReplayFast.packedGroup 6 0x13ec02a8365151128c61e884ff0b361b7c37086e30cba19c434a89290ad215842438295054e15245184a8988920f442cd83890cba1b7a543c41d12dd2176224885c950b0b044928a8390fe27ba540c8530b3d29fe36f867907f929f636f867907e929c61518a7094f70cf40ae830c94f3128c25e4a778582040c1794a758cce12942de4a738df21d6c4554a71852628f4455429385260cea537c3dd07e90a8e151818f068529b63b283250f3529ae2a385a88cd319a422c4a6986420c7c3a8416382c60c32533c76501c203cc00a4a6588a6298e298859a94c30ee41de848694bf0d4c1a783f494bb0ee41df8560839b12940e64a5b902a200439188aa94b3063c2e04a578962133a52ac23b037208e2523ca4709cd084e109823894a711c42d54a5183260cf2527c29b054a1e3a526c6d10ccd07360e684be9497071c4f44a498316123a523c205038e08ca1e6c569079a0f5c2eb4a458f3607fc4144a43946a0b043df4a4187720efc2b34a3f86b60d742c245e38bc611da51ec17d0679178e1ee842507ed041e2f18106947705842d54a39936a066a51bc3bf077a169a51ac35306aa21a24fac4750b550f362b48563079a27d2519c54d0b5128c623a85de908f0d9442382e094130cec32485ed0c26015420f84ff141128be15d89d8945b13fc4c84a2b8b0e20ca514c471144f15242c385a6944b12342ae85ac8a4b149425184be887f0f7421f83f6944709ec109489989ea152444c4a218a9227bc50fc8950ac5287615289e894370aec4ec8a199302189a50bc29b142d0c1e07f8306942f246450ac62d0b9227a24f2c7e913c9284e0678a0d941a217a344c0090d1126a60e989a8806f00e401b81289423074c4f44a0f90be064c506c8bd0679281650284149303222c4f7487590ea2602505c1d5097d2826164823b0472071c10282eb060602e407f8128940f064c0c28764940b045423e8410940714042c94891912227ba500c285044d27fe2568501099521ee43d833a93fb139427482870aa1276e15289da89830d9426049db93b6242a4fdc5230a86158a4fcc33b10f627ba4fbc67107a2159a4fac5470ca127ce256865f0ce215a42b385230a86132427289f186be0ddc1c049ef8b0e15242d4491d8cba1b02105c0cf05be18b42e48055123a033c16f862f0c5a17c433085c9083a27ac02a84ff127a08dc494817f0416177a3f2c0090fc91d76004875c93db11cc23a88aa93d7013c0c8812c93d3015427f823a93cf0f7c1fb49e58026004400486b093c7253c09649e18b12082c2a682f110fe16a24efc0f301c21ada4eec9d510bd276e41d86470675276606782dc93af0b744eac83b139f191c4e6c2a50675262619c897788fe16d24a7c65f0bdd202e1e688aa900f13f44e6480381fe10623ffc5150ff7000430e82568fef0a6419d47e5802600443e947ab80aa24a2344c01300221a223c9c055084224a2103c20b040d1de634384768ebb004c00886b68e7f093c4254207840e25aa390c36707f91c7614d85688bbf0eec2ef83508e3314042568715899a132c1d9837284a30944185470783aa08ea381c58905e11bee3bd877710951bde2bd84068dd31ff4408871f10951b7614b852711551aee10286bb05e91b5e16881e5042a0c0c17f810d066a020c02e82b304851b5625785848da7037c4a746d1857a0afc2de45d588e619b42df85d50b86129443446cf8a5a1e0a366c57b08111b163a781d90ecd1b0e15c82f28c0b0ae417841e3931216f430286670a6a078a00ac72100291ae637b86b88d6f1cb435b46b18e261ac234ec7070d391a6e38e87fa8d2f1ca434d46898df61a5a339c7250d11199637f86728c871c0c33243a38e320e8a1acc04506b10dee1e1837a86f31c64321435187760d441bc43a38e2a0e8a009c0130745002600483a2802300441d140158ffe005235cc73f00291ade40580148d631f9400a469d8f56005234dc80700291a5e3ae80148d13200c00a46738ef20052332c7930029190e3fb8014873b0e7400a435986b200521adc35b00290d5e1ab801486bb0d7400a45c38c86170a306c6430c19180e32186028bf7190c2fd43918d120e42038c68900e10006344800087c31b441f0460b8da2182a2f2c6d10bc9194636b86648b731b5c2dc45cb8daa172a2fac6d50be9186632886188c471944311465d8da61972335c6dd0cd518fe36e863e875b1a5c1d640278d2e009a330c6970cc1177636285dc8ce31b14361466f8d8a1ac232fc6c50cbd145e37485168aef1b3c2bb466b8d9a15da28bc6b70a2d177635c851689571a6c25545d98d3a12aa1f0c67107c1175633983e0875b19bc1d643918cd60e42038c5dd00e1172e2ea80708b83176403840278b96009a000c5c10001170e2e1800092d700e44b5486b801221aa4b8c35512e122e61ae88b8906f162c41b48f7858223da109c03b0425084601d821087c30d4c1f044ab86aa12aa23bc3bd08ed0db61a7836c86f300f41bc41078072041a082c03902090f6601f897686e70d5c1b94061807e018202fc03f00bd0f061e083d8822f010408b42278086089a112c043044908a6021822888fb0f1423e437586ae0dd22a8c3c70aa1154e1e3855286f70d641bd4909878a0f044e745db8bb601c22f1c0011212178a4d8c4551361274e15f82bd03ae16f22dcc5b90001)) (q (ReplayFast.packedGroup 6 0x15342a388aa93130b8c4e982dc913f227c2cf492f911616aa486c33d125e04aa44bc02b0062091a3e9c3d109e623d2275c50509d50a46294859c80af015c14887d88de315245574057962e1f3c2d787db0e1e164c27783d100ae141c28287dd0fbe0dec29685490b0e21dc47a8471112d015e58b87cf0b5e1f6c2c983d109de0f8c02b873913121c3c3b980550fa614043ef837b0a92161c43b8a0508e210b42d384050de20d7c33083888fa71dcc1f1870f0e1a1f74285852d146210f42288405080e1d5c07a80e306ea2b1c3e984d9872a0e5c25985990b090a4658b87cf0b5e1f6c22480570e72262438687d10faa167c37086e30ce21a5454684d90ee60a441e8848f090e21c40bf84730fba141c48685230a62149c29988ab0f1a15340fa856713fe13cc3ef490d90e21f744b0856509e6150c3ef84ad121921c629684f912c10a464c480570e722c5c3e785af0fb611242cf84d90ee61b7c351828d05221f7429688710fbe2506278894090e314b4282821d048a071c4984291851a262402b8739162e1f3c2d787db0892167c26c87730dc61a5454686e10ce21b7c32e86e50c621b64445870d0fa21f5428383d11516123c243817f08e62ae4148887113de151c2ad85df11562c161b0838090e3158427985a90fbe15bc10e89d9160a0912148c54d052229a42d487a5019e21c255cc5230a661e340fa8b1489b316bc3ed86e30d2a2a3436f865d0dca186437084490e1a1f443ea8ab907a213fc02a8a89090e0e2451887dd06c2149c26c829513d923164628a1c962f2c5c2c944d98ce213fc26c4b2595021a3a36dc6db0b452c5e58b87730a0a141c3ef87dd164727bc590c52d16412c5e02b8739054a0cec3248b170c26071c50e4b2191ca1672588c59d0d4a250202bc0570b5e2c8202bc7db0fae1c3c2c9811100ae1f3c58884ef0a0214143ee877307a214b4589c2a512c1015e08887d70e1e05d458984e306060c1416a82d3068e265c3e9805702752c3e2cd86db090d2bd621e8451080e03ac3ab495389e2161c2a48952931326243ed8af506722c3c39c8b218b2604445908415082e160c23d830106060a1419b4b218e1e0dec27185010a0a0c0c49587dd0ee60adc55587a4963f03c40ff8ada9313262457acaf50f9d2c7629687dc95eb16bc3ed8b0f0e72106c3ec83e302222bd42c9841316262be4199847d0a020e54216837508092c3e3878b1d0a5a14cc3ee878d0b26141c280877306f6107c21087d90fb622742d781130f9e2c3c1528b1706752c7658f8b1d0f9d2c7e2d78b1e963b164c2ce86d90dca222c3278b1d139a1dca58fc4210fb52c76387850506f61f7c20f85870a92270c3ec4b1b88e221da090c6d90dca222c327863105460a4c58d81d702420b742b786d10b8228ec19e4b1b85c60486090833c95eb1f6c3eb870f022205d42c98af506f52c662bf893e962f191c429864511161674291852d0fba2c564ff89ef0fbd216e42d859c96271f5c387895716230dec0ba4b0f83da08043e94b0d89422a92456c8ad0d852c2e20a841102e602c408b4af395de29420bac417082a261c2c18175137d174e4ff85cb95e61322033c5cb0ba6019a584c033160f0e541ba448d87a2123243dc87b0b592c160fc87a49607197c1c04b0187c6101257fc9ed0bbe0d8c1c04afd8b1216a257dc0ff082d2be60778409005e04e257bc70f06f52bd6210841b0e721f640888ac909c60c12405c3d7101524ee063893a95e700d41b9458f8a0a163a326c64d06812bc61e884ff0acd2bbe45e82dc90c70ae443144d987a201542b389f3047224a426c87de8d5723d435584da840f13bc3e887d50a021f7447581d907a20154210862f0c5a17c433085c9025227ac1c4823706d2081a319c2f50c6604a2576c61913d12546152895106752bae07f81228c7313d4106854905ea18e426e49c387c6270a574c245048e026c02f4ae794022222349c5070b1d197e32f869295cb05cc23e4ae383da08041cf4adb85d625e416782cd15b52b8625684e895bf160c2034add80aa0e2256dc37106ad2b660c0833c95af19c43254963819211544b1886c91470a7c29988a295ab21542ce4ad3864a1e3a568c83b108223fa567c2c905fd238e16888e2959b214446f4839909e214441c4acb8b06118c07584068c7319bc31c40c5880a101c019837480930124062812c9227265c17f83010446244a564c11111392b1e16982d506ad2b1616182c50b712b0e2bf84089583255c3ed4abf86421d5a55ec5a7157722542b04ab98e1a1c3c2d787db083a112402a8a8907a21f7428087df06f615242c388b308e2105c2088a3101fe0f6c299878d063e1e94067867712dd2ade2ce889b0ac52ad629681d9120a2462559c5ed0d212a96552853715632114370859c955f1674556c89b0ac12aae29681d91553167433e82da887f106c1fe843f06c222aa53fc0c908aa29fc4364aa78c5628ba552c537141519de33b8128954712f42b883f495430c3405685fb86160c3428981450bf619b254fc3dd088a29f653e859e953b14cc14d8960916722cc2434a9b8f360c8c3b24a9992ae20aa54bc9570f352a5620e844914fe166a549c2c905d5220e1528882952321b436d8a8a951f0b3c16686b6951b10741eb8191115d055609f817902a92a2e20f83d1030e22ba544c41d0a5a) (q (ReplayFast.packedGroup 6 0x152e14a854a96df0acc5db45df8b122dba01ec03d0bbd1b4e1f586d28fcb1f5c3f2475d903e1d72598c04316610dee022837a8387070c1134bc98c2a0b6a4a7c0ed03ee0baa095c94f025522a605c88a8978f0f4427983808ba317443024bc588b611840094bc3826e04e404c806097830f8c4134bbf81c61daa4e8c2d50d6d0ad615a89d0977b18f41854bbb819e0d941fc4bb9865e0b4417f4abb957616b25dbc1f313a12ed65c8824503ca1ada570c50315c12c2643b8b09085a2812584c59307c621dc5028405086a13141b8887d958e21f257fc4f907a21084296859b161e1b7c37086e308ea197433886950ac2123c2a3854d03222bfa4f8c3e3161227c42024b0987c623b45028b09080927f62798549113f14b455745d3830e227a1cbc4ad09ca27f41cb85190ba52ece4cb89bf01050cd61688219066a0bfa5d8c58308212dce0ee852f16e509f643b8a05072a10b40624229800e00ac44b80330496133413e84ad04512ebe259821709cd2eb61cb837482db05b419b441987d6044c20c43d387a606542474bab85222d121b4c36306d220fa5d4c30302e20bfa5d3c02f04852e96213830c974710841e886da9547168436f86790d462a8a5d0c1dd05c12e7e1f38b9d0b060baa5cec1e703ee0d6a5cdc853087a168a5ccc409080e0d7c21e88d509792e5e204840707620dd25cac04100860c0a070c2cf01c20baa36dc18708a21b6c2474b93838e0baa5c8c245005a092202cc2b300b22e3e0f9824a92670b4c4994b8d8a4613225becb7d13752e2e299859c9137226c2cd4b8983f6092a3b9c52d0ee52e1e2968ab6970b032422a896497071fbc14f879c970314b45588b7696fb15d45be4b7f85a60b543584b7d8c560b825bdc407080a03941ab4b798dbe235a5bbc52d16e52dd64fa85d696e7128427884be94cf299c5494b718a661e2a5b6c5870a921b644288b6c96df0b0417c4b6d894213c426e492586a60d3c1fd4271832a0c2c0dd82711095244616089251222167a5b5c2d304420c0a5b4c06102752d9e07588ec96cb124c5b1c137005604ea598c4e306f5251e1698358848f091404d8246913f114444f476185aa251a274c4ad03f607a41ac84e88d131d843444b2980aa10840964b1d87f22c462b884bc95ef08141214a7587a2121a251c4a314e92b3615a82af132e020c08683049583111c2cf40bf85c60b6c05f80d1057a167c2de859d088e115c5944443888611cc2434abf821a04ea544c1d103be1b442dc89b3817e0b724d5c1d10b7920e60ec84c28fc3015c3f0408f811a023c2b447d58c622caa3c6c52b0b391dce2788a208eaf112420e896680af1d5c02b87730b262d442778505163a1f7458887de8eaf1f6402b877307c6164c2828b1d15ee1c3e36c859c8e1b01d402f46dd855214c436e46b3957e1f3a26ac173022d081e16e8b310b3d015e4d984d50fbe015441c87cf12ae1f6c35980570f761c3450185930fba2a2429687d914620f8c21e8451080e1d5c05c80f7040e1e92359c421136519d60e384cc89ab015c3dd89b3041a13dc02a84d30e1e0dec41c87cf0d66183c33a8239046e0a9c14d82950f1a1f5426a82b913551f5641c87cf01fe10541ed87d5039626ae18f87a489ab015c3dd84d50c73162c31c46b389aa015c3dd820d09ee162c56644d58d66015c3dd89b3041a13dc02a84d30e1e0dec2c5857309aa2b0411c860f109e222c4d54ac180ae1eec269870f06f615cc35984d5158221042548571054e0a543ea80570f7615cc106858b15060bd23eac9b300ae1eec3e887d501fe25ac44e87d9083e03341b383f8958308342c586350dd626ae17a80ff1102105a359c0570f76083427b858b1356015c3dd89b3041a13dc02a88390f9e1ad430c82390d660ae43d2831f05361e32359c4f71366015c3dd820d0d6a1acc330863b09a61c3c1bd858b05ea03fc560841f113a1f62560c9b300aa20e43e78ac1070d2d861f388a696bf10b423e4b5d8b5221fc17b4b5b81ee229a41cc8390b252d660ff89fe943f287c2d44b57888a22aa48ec569123a0e2241cc8390fbe140459b87dc9073015c3dd820d09de26cc1528055047220e43074b438572193c318863b16860cea5aac8530c212bd6282859293672bd43b980570f7616245aa859d0db2222c4d94b1d8a0e2c725aac52d16a21f725a9cb210b512d462838592936716a42c9850513652d3e0d280eb026d2d363238b4b90a62d26224859e968f11042cf4b458b3e16741d584410ccd2d0e1788b41845a0b6a59dc6350c6e214c376859f090616aa59cc52313fd2bd639c8b390fb6164c57a8b410fba13bc02b87bb07a214b44af82a505361f3c3c6831f16761e92117c383045e130a5a0cb390fb62bd42c98501167e1f7a47ac59b113623d259fc59f167b260436c4af588921f641f18af49673015c3dd85910b5e1f3c45a87df14062ce43ee4b3b85722aaa59cc5af0f9e2cde2968b35854a2546490859c916b25442a482a511692b061e88ac096670a6c4af4b31817210f42034b2f85c60b6c596c0cb0da12cae2eb85c10b721b4405d82dc92bf257c2d1492d8cf224b24b3c0cf0b3e1b9436f86310cf2259a594c5290ccd2c9e21e859e80af015c2c84af791161f7c2c385490b4e2bdc4e04b179562130a2a5c4f50a96159a58ac5270b392ae636e859c93a7) (ReplayFast.packedGroup 6 0x24d416f835f0ce9078656b834083670aa41a140f387ae292203bc077103d02fe1e884f3089223d203bc1b307860f141e380770f5e02fc40d846f150613ac28284e5102e1f0c102857f0a5a0ae42c4859d0db2213c40182f4817f06cc5918b51102d02be59e859c80ef02bc40b852d036601dc3f4859309de141440d8549155e0f444ab8812815f01dc3f4846f103627bc37588530b3a14cc611407795f6205c296859d0dca193c03b88350f2d01de1db81b3103e01dc3e18afb102e14b41e183c706321f5c2ce86d9109e03cc03b87c3076e0c643eb82c115f6205c296859d0db218f4185830d0dbe1a8c12f82d9017e1fd438b84a109e22ddc2c584bd10d200940dd80af0003000430381e0836702fc3be40f3903613ac102870280ef01dc27780f309e6206a079c0bf0efa08744d0407780ee2c4c40d4077876e0e6c1cc839300ee1f9418c879701c314cc040c29f144101fe14f8c1e80ef0ce41db830910f6205c59a8743059202fc3be81f905d60e6403f807707360e4c040821501c21a240d98c0f06f203e44078a9108d903860708c0c81030ce459a82c9017e1df40fc82eb01020e6c18180b104d60c94079825d13920de2135c2c9017e1df40fc82eb06720ca41358909112d09ae16480bf0efa07e403b837909620714135805f04852cd616480bf0efa07e417580ed01d203741948379042a12c40e2830304d604bc121487b8a5a21ea57dc0bf0efa2d4440f49098a0e207a1dbc7af017e1df41db8afb13de206c58987c30b12216c2e8852d040a242440b4b139506207a57dc6f30c9e0cf21dbc3b70f5d2a0e05f877d043a14144d043b795061f0c05f877d10f614b41db88170b3e1b6444589ef10360874484c503134121ee05f877d07860f1c2ce86d9111627bc40d821d09d6207a1dbc43d02ee1fd438b83b70a6224240c081950906110436e89d310f52a0e0bb8a8315f6167c21e890895f7162436c86e5109e222c32786310c0a16a419d896d108609ec1548afa9507162459d8a830d852bee01087f50e2e0edc19e86c30c0a02940af884b8372212a05fc0bf103d23ae29884570b4522c62ac823a844b2f8417140bf9836204c616822b1852206c2378225102e13bc29683d1017e2c4c3f440bf9852206c1158c2d044a11bc40b8b350f5e076427787c3057202fc2c48a8315f622c417a804700aa18d43a1883b034a04f405c88ea95f730a440d83c3078a0f1c10284ed0afe1042541c3c3078a2bea4d3ca83134d30a661487e9017e30b43e18a85062e1f82614cc2d1851306e59a87af185a1f0c15c85910b5e1fa445a8aab183530b659a87af0b220f0c1e28877185a203c3a18c33102616bc3f482a5156a205c23789f9103530ce59a87af185a1d0c1e183c510ee1d5c4074c3183260a94326848c985f25d41704c2d87860f144dc40bf966a1ebc2c88c2d0fd20e4c1cc839b0d1216bc40984510b3e1b9431886d910a20f0c1e280bf102e11bc40d84f50a92161c43b880f01aa26c4421885f0ae61f0c3f084dd040a2ee2616c0bf102e11bc60a881a9857152444940bf966a1ebc1c9839907361a243fa8717076e13ec0ec852d120a02fc60082da914303c42c98adb114207bc1018c2587ce0d6a59acb351036309460a87e8966b11bc40b852d184a2cd43f44c29916a1f0a613c4fb17a930962c885af102613fc1e88a9d18470c7c3cb4c218a9213d414d8c1f8a662ada60ec3650a5a24b41fa4c1b903611bc40b48b185ea22c411b4c1997b62bc260bcb45017629ca60ac5490b0e224a56bcad70acd11be280846e9827074c171470385821c0a112c3c301020f1c27289a109660892237c3c3078e11ba608c2b90e05303e1e183c5083130360798378911f12c44474c0b840a249a447c1e9111d0cd65d483350105302619d885511ad301e41180cf0e910bde45e884285df0bdc2b782ee9127224c4e64c0584420bfa601c6eb0b5125a60678449083a166c37286df0c6219e44b44c018dbe15cc35184be938310f446a495390a2222c4a98a2706ee27025ffc84f111629745fec98f0b552fee52f80c30b712fe6067874c931b085c4c64bf78a5a20c25fac2a50edd2fce28585928d0307b429f868097e30f444384bef8e6a27a43b74bed89fe13e43c14beb8a7a14fc0094be993de1eda5f3cbe709f613d44174be78f0613c43c24be58a5a130a5f1c05312f52f8606886d097bf033c1fb4bdd817a279a5edc2a7052a27b25ecc5570a9a123c243819113d92f5e23985a70aae121a5eac3d115392a9e2248aa696f320f45bc4bd388920ff25e8c53703aa18825e7c53706ca2a8a5e6c8530b352f2e2e3898a934b0fac4d2492f94a224bc3224bb78b6a1642596c631165d2ae641d885305c60b6c5968baa88db11b4484491f8b220ba407680e901ba0b245ca891f06320e7411084b305072ea417f81c505060cda1ceca3f073e0e742cc491f972a247c1ad8359127d247e11084b305fe247c0e24a7383ae072c2de49b5936a06624c6c2d7096607944c6470789fa1c1a08bc3e310ee2c2c0b98b97000a045a52ec5890d85175651a85d48daf003436b45d5877a17524e5c2a91571249652e89ca887f249421f420b8572082a1b4c34f06d1274e1df89d290170ee440548998b0e22624f6c3bd13d91d7e3af8a728df71bf437d48c7972a231a274c50309d1)))) (q (q (ReplayFast.packedGroup 6 0x167c2ce843d080a11645fb4265872620b427587e104ca1fcc2c487cd0b0e20cc0498787043a1d8408c84e90dca18c442f80c70ed60c8c3d0856f10ca0e6c41844e98b121f342c38833043a1d84274426587261cac404881d012615bc0c98a0f067a032c05d86450c8e18f441d885306160c3416d859f0b3a06ec2898265084e078a275c3930b121f342c3883301261e1c10e8761105a04645dc87f314a2191c42984e98b3a0e6c5fb446d805e0dd222cc4ad06de16142ca85970eb90e6e281839a87f310140198406873712b4274886b15d10e4e1c980930b0e0e6c41282df0a5a15bc2ce867d13b109264968a868143027405082488737024c1c98af50efe033c22c83070f0612b41fc439788da2eea1c9c5870b12024c263839707c60e4c1bd88770b2210b42488a0487270e5c21e80930ade2bd41c9846307361d3a1c9caf501260e5c1c9843d0126161c3bd87770dfa2bfc3c044c78f960f1657a8770872f161c04988ed017215bc1cb83c505bd0e5e47680b9072e11662b783c58a5a0ede48282dc872f024c1c9c593060f1414280878285bf1e14151cb51105d068621a85848127068404983c4847715bc11bc62b05b504862b5856f11da101405c835f119d024e04981a1045616242b58bed02421f240ec8236824308ac08c80930342048411d8bed12ae0de440a8723100220a421083d10b1614c429382a3087a167c37086e30ce21a542438bd918310a8e4f88955072508ee2b587ef03b213ec11bc2df0a5a02e425f89c111d906860d0843d08b21f842c382a30e562024049856f0b3e1b9436f86310cba217c16d80cb018e02ec0e5876b0b72118c32a882d08420d443d541a180ee0a8c04983ef17820e5c41683b7107a1b7c31685c90c5e1984313888b080e02e4580836f06e20d7c02a8587106612b42c487cd02421fcc2b784ff0b3a14cc3d08237098e13ac1bb804509c60e0c563823b02ee06843148331060d13ae44e84790082044c3ae8ac70d6e08844e2423b8792155c24c84710b5908de29184ff095a132c0e3823b046e157c102894907050e5e151809307de2f0402a84590fc2161c41984ad0e56202440e856f084213ac27783d1153a1e842c585230a4e0e5c1af83890cc6196c318885310be305c16d43978816133c05c81ed04020e5c5df86b68b170f44210805514622abc2ce8961089a11042d285470a9a1b6437182a71156222c34a817f144913ae2c382a3106612b409087f300aa108427f83d1153a1e842c5852309d5162e2b784c909960d7c0e3838912aa0b6a275c6db09cb0c8c3b544598b0e0a8c41984ad01260fbc5e085890f9a15bc16885850b2a165c3ae8917087a119c22c439b818e240a1cbc56f030e25fa151c1210b0e0a8c50187f08547024c1f785870546255c501882b07c6164c1bd8421113a21dc502804108e210d421685d3073210143b480f5098a21f2151c5870b1209ae50187ca812716242c3809304d60e5c3e5882505462a621cbc26b01260e6c1cb895710410e5e1cd839706f2208a1cbc093084215bc280839706ee1eac331865b0c62214c16d83c38b3a071c59c439b8126280c1cd83c285bf15ac2b781d909f614b442482de87872ad4135809312ae20a21cdc0cf0ade0e6c16e42a380aa112455382a28737033c2b6862f0b9a2a1a135c0930242161c3f887eb04d62ad43f7426b8fd6033c38887e70ade12b4280826b072e015420f84ff06ee26c41cd862f0c5a17c433085c9127a04a41c2838702be0d7c1ea8a39099a0a54525439b8ade0b72135c501095a1fac067856d0ade10741cb805506ee24a4331865b0c62210413542a387361f8407f88e2833715ac0cd40938126209a0f0c4fb097d066e29784fb1415024e1e18587106612b42b789d9107a1b7c2cf84450b3a0eac29189b10ada033c31785cd150e19842f8812100aa107c49e8129126a057c1af84c9101220742778b150cda1944301865503360d4404983868243048440e88090e560784275882683c30784090882d0ade0a8c21e846308b3167c3b586e5018e21e2151c3e3076e20f436f82a30b3d0ede2b783b705b90a8e1f1859d07560a8c1dbc0b9080d0a8e2b782dd107a192419e883d0c920a8c14986270c7a04840f083ef0b121f342c388330e5620740be81850b8a1dac34184590846109c1db83c586f220c21dbc3e30ade12b4580840706e20dbc07186b70eba0b4c2c28595061a1f82090c5870ade0edc09084e513ad04862c381e1076e20ac39388051032162c02a856f087a118c2cf8769024206144c143b783c2164c28083b706f220a21dbc58b023215bc1e2883d07260b6c23183b68b170de42c588150e46200427588228b17162c02a84ad0a020e5c1bb83f9101a1c6c3fc82a509fe08ec0e389ff099a148c1af859d0dbe048432e838487f315b42b780cf13b2107c317883d0b9a1b7c1fc859d06be2e322c5c58710322014393882509d715bc4ec883d0c921b7c2cf8b1514ca111453844e58172033c1cc446f8a020e5a236c67f0c6227621e3c94314390f1632489cc87872ad441843b784560edc362423b8ade2f2411d43b78ade031c5778882873715b4067841f0cee2f7a0f0c42103c10e4e2b782db05ba07641c941e1854a064c61884ff07a216940f0439991da20921c9c0b911da301a1bcc56f15550bd6168830284d7) (ReplayFast.packedGroup 6 0x26ce06e80ed06b1265e12681c48527265c419829309830b24088898716d6244a149c29301510f4e327863113650a4e08883e3082611c42d586eb10a613042cf40a98f0e1ee43958809103a209c224859f0dca1b7c371864f0c6219e434a829315b2106c1e980a90bae17040e581d70da22fec16e49d183a623643fb49c7822205d45b583589383193c3fb49b3938224b649682bf13652706149893d067926a62288a80934306dc12b499789a6204a4c3c1110272260e09b809909d525fe088837b113909c615d864f0c621904138833c890b121419e47af8b061ebc49f495d82ee0cf2159c1e504860ab415980829297079c0fb801492930cf419d8091051e26d24a3c0b905d5250e07682ea834701740d181328cd7129c2a7866b1805242622a890885030b4417a8a010601070e14081c282d305a417540e781ce1a7249ec17b03121702496ca73044924a6401885e844b089416d42719216217c19d81d704e106060c0848882d301cc0b48133005a0182489c0dd01da1ada326c82d08961fcc0c682a50c9a252a487c6a50985242606a89b10aea26ea054c4490b3e1b9431886d911160b6c17180a9057a035c2dc8b7484e3030c138490383ce07dc35b416382c62a82467c2eb03ee2e5a465c21d059212cc0f38282903f044c40f87608f8704445648af906b10ebe2c0821d075e1f0a2b7c3470446232a09ac21d060904861b8890e812704d451581350242024c3a685890f9a23843f0811112061cb43958809103a15b42b788cf02762d8c09b855f00ba1d0c05c87870606088435b80a301be0fac06d882708261dac238845510da1b6437286df0c7a222c3188679061a16b44c583fb0286151c53983610ccd240e39681ab0abe233a47dc743180a1ada47ac3710402133a467c72d06020c143a1822316c60d1e0d5819d010504d62c88121012616bc09a880f102611ea09ac121140616bc2c984ef0a0a233c1a381350b121f1a09ac135119d0d1e2d7811102ea2cc449383050f5e0d1c5b148cf81261d244678730826b162409a48ef827a10241cbc02f172d04d63e481350ee214b446a839691c3044447148cf872e231e2968ab0918707ec0f486b690f714fc29e875c903704dc09e810f00ba020a362c297067516ce22f83a288bb1cb422e44fd96de0acc47786b6898311244138bc1112d0f06230875c86f30f042f94271830209c2090c12106f216243e6437988f62bd41bc847b8b0e16243e544658b121ef21bcc5890ee2164c2c4850106f21f2209ac43d089211443e28b670ea904860498121026a1cb43a6858710660874088845d86060c1404f8742875f140c435409f80b62d8c09c809f0062090a09ac3af026a090657a81110b2616441bd893f082e160c2498927048204ea1e0c36512b90ebe09a811102ea0dce2c9823b8a0a0dea09ac09315ea203a090c2d90ade11ec3c38135106223ec11d82db087a18b442284c1104e0f8c27e8120829f053c186413588f61fcc3c3887b0b66206c0e987a1038e0a942c38833095a024c3a681110ade1b1441389b10ed6069c27f89d505ba02e409a83af093a119422e875d0a7a133c0178372875f0f2404e89610782148c1d784ce8d8b0f8c36289ce898315ac260487b88f61fcc43d8786912f10f4228840701d61daa43dc82d139e214c2cf8449104e2f0436244c189fa130243cc92709c624fa23dc47b0eea161c3f88a0306f21fba23dcbb710f215bc2c3811110f61e141bd8ac9127e105c412858308f626c440d892706021da40e982850f3e0c7419b487b90f2205c501856b10f61dfc3c186cf10fb0d9427c895d0be521ee1bc8bb710f2280c08888170ade208c4d8881b0ece071c33f81a7026e2d8c06d867305a612cc110831d0505205e08888170b2521e60498731101e280c1bc874890931b9432789cc903715bc40d481f89c605d240dc9d505b5205e1f18ac915f2138c3d78926902704441bd8174901f161c3a54803818629ca3fac743138e1ada3f4c21d05fe0b541cd47e58a4614cc26581f50f411f5e58584088f87087457087af85aa251a3d5cb0107470dc41b783a30022004c1ab43978ad60e5a3cbc4b10b091df605880fa8e870b4c4e842498892092238bc041008a105236dc04100860c1236bc35f07111b162b7883b0d13214c103468381fe227208bc3e3022e105233fc99513521db226ac4d5082119de2bf852309950cd628f81c480ef01dc19a467580ee230a314c07717d5181e03b8bc48c0701dc56645d380ee2eca0bac07702e9169603b8912801301dc004401180ee00422c5c0770dad004e03b80128abf01dc4cb409f80ee027a289c07711c113ae03b88c689d301dc4c3419f80ee067a041c07701050e5e0ec852d097d0e4e1af840c84cb033c09340938b120e4c3e685871066024c3c3821d023215b42b78761073620c4132841f072d09961c985890f9a161c41980930f0e087408c82650ec20e6c41882d90ad615bc4138bc10a2613ac3f984e90dca1b7c31886a305c22e840e387a105622ed412184ef17ee2e6425e802b06be03ec231840489d70e4c13288271782144c2c487cd0b0e20cc0498787043a04643b0839b106211fc404881d0ade0b74313883d09d618f432486df0fc225142cf859d05220eac5d286688a2702e406388a70ed513ae2c487cd05a2161c419883d0dbe)) (q (ReplayFast.packedGroup 6 0x4040f881e703ee190a080c76d03fa07ac33240238046040441a87c68203008c19c83ef024e1ecc01f8747140e0c6c3ed814b0ffa2044160811d0c8a191c427863d10a623dc53b830d0b3e1674080842708a617ea08ec02306720fbc09387b3007e1d1c503831b0fb60b0420c879b0e3e204419d833d147a0a3c14e85c50d16098c31a86eb11ee16ac161811d08ee10a422289ba84c718fc429830b04c6167241ac023128e1e0419c83ef024e1ecc01f8747140e052c20c879b059220d4323885311ae20a40fc81a314cd20d619c83ef024e008c3d9803f0e8e106441a879a928f0ce41f7812700461ecc01f874708321e6c479c29911130cec3238853171510661928a0685df213c44589990e0509d6322884f0c7a058c47b419583de23ca0b6c31d0ed504161648b9505d6080c0f7839d02261d841f5816d1111008e224833907de0bbc0938ad7007e217437a89c10e82167c36c86e50dbe1b8c082888b0c9e19e434a80230b5616a40ca833b15b21cdc238827505922bd41bd874b0832153c52f8947087d2b86139827516b9270601f8731007e11240938ad7031a1cbc192859f13821cca56bc03f10ba1cd2566c3eb0226104a177c03f05dd1ba618c87e085df21743a642c3819a02f408d82f305de0b0c2d4827b0dd12b1616482eb03ee079c48187f502260fac3b0816d816e0a140b64a8995ea1eda53dc0b115ce1d8252fc1e703ee1ae2505c8b50e95049e01f81270e761fb43ab87ea90ff2dcc3f843e18da20f844344127824e21fc01f8745104220343fc871b14a224bc322864708e6222c41d88530b5216742cf85110756199c59781c71415292e0e881df03c61b4405d8af29417148c4f7852d104a27fc4114a078eca281c49ac45510b10f0e1ef886886a720ec54082dd088a2932093c87f007e0d4c093803f06a616d41e187810d26163c4148b2310550f0e4e68ab51126191c41485491076214c41583c312310d4e3a384490b3e1b64372888b0c9e27bc4e682658e962bd4398412783261074067833d15e6191432386490aea0ae415e82bf111620ec42085ed0b5624d448c835304ca049c23a8025020d2696282821d048925be5a8874892932bd43a548cf895e132a43fc827007e20b4432c7570e99212e10e88848d13170c345466b8da20b6a302c4730b550d4e1a9834f0ff224d439e45778a2216a2132c0390e36099437a44e38af6165c2ca8a0a89af008436180a506760cf4302809104e6212a01fc03f154d0d6622a8764844b0ae44d8866b06b2189c32286d912da210c112859d0b3e0084061844508a6078c4b881b90aee0ec631d8c1086b30ae4427888b10d2135c6084225867a25240af8a3b10fe29720dac33b067a1b14048817b044902a64f789f90de60aa414b864f0c62190419e82dd14f602a20c0cb51105104e616780dd05d502a606a89b4813f2de4432403f830202a401f809e80b307e456d403f81e20f8c2048407007e0ec40ac846b085a269409c82cb059a2ec4209832906b2043c0da837b16de138c02c409f976e027a17ac6310d11027e3dc818107c6027c3e682b9112e0ae431386d9040d04e617a8138890b0bac0fc88ce807f03c409e8137007e016c17a810b149508962eb85c1151208920c0c181176e209a0c0cbb7013e06043f943f581fe177a0c0c41b0232008c3e641058db21b94445864f090a16aa011c4490b3e1b8c34a81810dbe19e452f86d9111616a455886e50c9e213c507833b032a09d408285d70aea2b144b7802307e9179e27c84bc820b0bc408282f2830311d40c04195832a0d0404a848e820b2ac408283f70bce28aa082cab1014a04142f3c5e70bb609ec2d44ab1877e0ef42d640a981522a9e5db882c93ab275449646a58a5a13ec2cd86a5107102a65db80a8954319f44214a8791da0dec43b841502e62d7a054c0a90fe5253e2c183e7129e0baa541c6d90b3d29c629985a281532edc0544a5389a60dea525c2cd06ad28065fe88f690930dec43b40a98f0e21240544897909e222c5fe82f290930f8c44b8848831b06345004a498c4e210a4ccc205133128e601e8b04933326642734a3193a616a2515c3df0209279e06189e694030cf44d4864681532edc3f980a90f0d193606e80ed0cc902a6413841b0152193441342f785ee0cf2054c76b01521e1a424c8490b3d02a64138a010151289606a8842941f00e401d82ee94170e8c20549c193821b92502ca6513a5280619287a1169a1fda4a7c20303de1992409c20303de1ada275cb97006a1022187c2c905ea05d409c42f580b600fc07882eb03ce07e46128b96827303c409c82eb129e01040f38b9d06ae1022149c88b144d068e10a893309620a0c18781c482eb03740848138826b03ac09c81370346016c2758583158e102204fc2931026010c10e811102ea1d8409a88d3013e0d6203dc0ef0d6d010e020804300f201ec36d82f5066d207e22a83d30dca167a149c293103e1fb24f8c31903fa07ac5cb83e707390e0607f8af9172d0a4e14989f1103e1fac14985931026280c1c087ee93e3205c4bf49d78da22eaa4e3c2a517e12576152877287030d9420d83d109de04440ba837716620e0418186590b06222c5298412903f0a4c40985930222207c0ba89c716622d8c1818583082611c42d586f30c9e25720bac11102e90a4e41682930fe5) (q (ReplayFast.packedGroup 6 0x193c51b89ef0b520cec2a6829f0e561ee43a687a10b82179430588350f9a0c643f088f70e060b045158211037e1b2a184c30901021e1c040802308fe273444986450c8e0efc2a3888b10a616ac2cf8a65088a2024395865106861a1451d847686870a941a1864710a62c542cf8a6506a6111406b80c30cce29cc36e430981021e1c15280810f720cec323885310da2e2c21440d393de1b9c421408181022d4406942559252210a0ccca1b04a902f620f836509f22c7425e80bd019a128a0afc52d0b3a1b644458a370dca1c9c402811f93322312069c0d30102008c0af8057023e1c8c40087b5057606645098a2f02fa063c313883d0c7a222c36f830d0b5216ac2158a0483332054391847f0152254208fc11f0102008c23f852d0aba167436c86e50c7a222c32786310b560cec19e816105522a2442f82bb018603541868199085605142fa85fe82bf034c040830910061c8c40088150f6a057c12a89508d8b210c41e86490dbe1b1212ac54913de1bcc375864f10a62a0419d82550679057e40a87230102008c23f874915ea20bc4f786f30dd6193c31d885306760cf443682a9052e26d40af8a5d04821f22401c11f10051b4615c89d883671b4459588db0365266632786310369200e2ae808115ea14b42ce86d9111628dc36f8679004611fc39387b7118a11544d880d50aea0d941fd455d8a922d4a2adc88b0b51034e0698081023e254442a833913f2200c5c1411f8be61b6437286df1116193c32e85a906760cf42ad855d083e0d94573811f071118fe20f899881a7020431f80d312a32bd441740d38c7e020416c822b004611fc57a88190e4e201429689510b3a0a5c06988c48c7f27bc375885316462e2c436863e9333266457749dd982a20ba4e7cc150f3d272e60a87689367282c39b492997fe189a46dc17d14b1084e52a82128df70a94504455593fe27ec273408181021bec2aa88db0ede280c3bd87770dfa1b3c3c1859d0db21b94445864f0c6216a419e89d9123215340be818f057a077c59548db940621543a786cf0b3a1b94327833b053e207a3cac30b0acb06f410845558df60204152855507720efc51b86c30de61bac37784ef09f618c44298671102a2e2c2b284ad0f2a148c26581c703fe24643d64803864a1d9a37dc0810df61dec15286c309f6280c40a46fb8102008c23f85550dfa200c37d88c50b3a280c36748c58db21b94445864f0b5216ac19d833d0a9a058415489b48df7035422a89b110da21645408575057a0afc37286df031205ec32386310cf20cec17183fb052e009437d480394061b3c3c189510ede1ddc37e829f052e207c069874e8aab0204152833b0c8a191c324888b1076214c30985a9171621b4532859d0b3e2c542a185230a5a155422288030e461d9c400879d0cce231446d831d00ad236e49489da918b280c31f87b4912b0a9419d86450c8e192444588530c2616a42ce85430a4614b42aa8749100714042568a4713fd1b7641d885305b62c54526461b80aa08e212aca65088a0a5c0be82548a2f11dc51342558dba0aa42eb861b053e272c32886d90dca129c28b863104aa0af44ec46c594ca0cec362833d0b3e2c54154817d16ad0d4e1a188db0c8e075c1a946c3946e225452040818102200c3b886fd0eee1dec3c289ef0de61bac32786310c76214c5c5886d0e9e207c3b7896d0d860cf442184d782be135a40fc3250ed9200e040881f054a30ac3e58727103220143db82b91686273444989510dca191c2a385310b3e20ec222896d05ba200c333481f982a0a9419d89510c8e14cc429879f10da0c943b440818102207c37e87770ef61e14462876f11e624d637589ee91e7107c4b38453019e2b441b38934918b2b5c057481f810230ac3938819100a207c47987b7019e107c462896703ae114c4e7893590a62c541a948f38ed20c94479879e90ab061449a481f910621544364081804611fc040881f0e621dbc37e877b0f0a15242c984ef06f601fc3b680a900ae26cc18e874e81530aec05449b388aa2a043758a291371207e0408023182a1d2c3938819100a1edc40f8769034e267c05c89d10f3e0c744ee80568103299c5498bf303fe26cc3c2876d15ae13cc04049b397e62bec60a89b294cf2c14398878501d2299a582cafb182a20d257dcc150e9525763a5895d0e91049e3b0812695f324cc3fa4aef89f20bac05c8ae6928f13e44a34ae78a5a0d942ce86df0cf21a8c58e4ad9883e280c3c186cf17da0d944a3859d038e1b7c54986790d4602e458e4ad78a661db41928a678e9e2cf44364a5f85d6090c02d8a8e81a713e4296836510da115436f89470cf21a8c25e8571094a0fec06980c1000216f449e88a2933313e44cc4a078bbe1e924e0c6df0cf21a8c58883fa9333071c4a340e791ae14dc36f86a31281036e06d80e68c9b0b24088898716d6193241ac999067220d24ccc999098226ce1648a0306f6261c4dc80e908e21da42d588e510d926664cc84c1898220ca4ccc2c90672010c2c9850b124e261c43c82210db5251e1b2852d162d247e48f8a92906b0b240888987106a234c4d94835859204444c3893f0086234c36dc0ed01ba0d6a31fc767064a1e72214c7a1084f0c943b5441988e226e2161c4450b3d098e05880fc83ef14cc510412792061e1a08ec6db0a2601740d6813c8203) (ReplayFast.packedGroup 6 0x10f42d185330f3a07c417582cd059e1644144867285e70de41be428582f608d407880dd050a0bcc501872915b62c7c152820303de1e7c19d86970a66191c5cd886e86f3160c2038409172e0a2624a828885e703c415283790b122cdc19d87250c8a213c1a1879d06fa0adc2c1838105e50df621482ea86f31f24296859d0dca193c19f834187c605dc4774289805e04f2142c17b046a037414288b5054a13d43858a21163e2dc2142c0dd116a0a943b987c8846b036c06e8235050909fe5918824846b08d44128a03166e208a11ac8b50f8905ee06e874d02f608d43a58a03166e1d2211ac4d31365037606d80dd04fe08d4413830f0f0d08d616480db04fe037411a82858efe2bd4412828196a22c8c411427f81ba1d340bdc73116a21d240a7cb23129104164508bf281bb053c06e82c901b605ec13f882701e20414175427f85922e5450188a1104905ee164814f01ba036c0bd8235104d05ee164817b046b03c44c3417b8b2613bc164833910462094152852d12c2167448f86e50dbe071c30c86a317ca0dfc6058234829f037406d87450e9a053c3a54175875617ea0a7c339029e1d1c2da88a5138e1d220a7c2a50592280c27f8749170e14b443885f30a86151c2a683c907960f5436c86e50c7a193c0a782eb07c613aa0a7c7410e7a1bd4164833901ee03e4072872f0d7208845b584b309da0f8c2078585067e05dc0bd8499115610f430385950e720a0c0a181c712ea0c32082c8130212260c0ba40dd85020ce42c38105007e0b2406d80dd029e0bac0f781ff040609fc3a8864316c21e62140c14b020a134c11582c901b60ce45ca80dd029e0bac0f781ff04060ca41408109147e0d5c366869a829f036c08280dd05922e54269822b17ce09fc0a78549054a2e1c448879d02ee2a4c0fe813703d604241ce414f89a608ac5f38549054a2e1c18c879c81bb0ce42c3803f09a60b2407880ed01ba1a6c152877304fe208c3cc81ef09620c641bd8283043e24e44d78336820b036c19c8745029e1cbc07b831b064a1ccc27b8b0d020a1d2213fc4f501c1053e2c384d30672257427a8549054a038439981ff06322a4c39c80f901ca27bc44886b90de61bac37784b105061904429866f040a13742b9814f0b3d088e076820305d505a652187d081b702a4049858702d21ee43db80db15ea1dba05ec52d083e307422980bc81b7036c15280a90b0e024c0b487b70f7215ac20f84ff00aa280c3da852d06ca12f448e86a90d4e1a8c1ea864f0cc21b041a083850ac605f42a6803c82d302a42c4816908f61f341e28169015216243e6847b054a0d0c3c5833b0c8e214c2ce85f30a462d643e441698152161c2b6856b01b60ce41648223106605a43c3821d0ec20bfc5d48903050a232c19b86b7051209fc4428b9110622fdc2778378850b087403b82470a0620c420f8c1d08aa0d4a111c0db02d2088c57a8ad8844705a416480a90b0e036c3c2863f054505a637d80db8bca02a42c485870126036c3dc88330f9a0444495821d0f0e13040b440db8bca02a42c4858701260ce411187a30f6e17d408882a516d6036c2c187af176e16445b2841281b7261c06d8753124221b2111c0a90b1215ac111847b14061f24296887c8447179405485870672088c2f280a90b0e0a941be82848bcb02a404987350e9a203c2b585e506860c9439945f581261ee4544876e8447088c57a864c84471e141208bb682d30a94115833905920a144198939022224ac5b58223122605a419b428586720a1419c82c9008617d42ff80e9130d17d616485f4850b0b2449c8927050a164419b85b506f626ba260c4c106fb0ce402182cb063617fc27f837c8bff1da40888b6b0b26261c36d887886fb0b2c152837d0beb0ce4021886d0dca193c19f817702222dac09b8b630b2603741ad887886fb0b2c2b6845510da1b7c4c3867901720fdc1fd83190f3e0df454e45e58e5e2bd439884ff10da1b7c3518a030e9214b44db45d1947626d2251c84f0c7a222c5078ab1127a182c4f782c10f2a1c0a214c1ff0851068e0f481a280ef0b4403b442985ca27c21f8c54717b10ebe0498bfe83470b4c0d1416982e205a2141c2d305050c2604985d085670d54251422987c61f0a03bcb9500ed07ee0fd8228855b024c4564225801a0aca0dfc4b10d01036e07480da8367030c0ccc2bf05b905860208115010502a60df808110121cac40e80a9019e058436287cc82c30204395881d037e2024054819910660c2410e81610b3a2fdc44285430b5223cc375416181021b64372888b0c9e16ac2d4833d02c215340d940a98102207439581bf061208ac011847f01521f3415c89b1118a16742cf8bf7044a10a44194225810220743958809004611fc11283f101a502a604083430f422074395872d037e0c24011847f0bca16745fb81f50bea1f840548833043a140c1d78ba91246091c15680828beb21b40b645e5903a1cac40486d90dca2314445899913de16a441888330a86212a214c503095a1f920d9c81d0e56202437286df0c9e18c433c89d9123206cc01288fe83670af40d941bf837e21541a1808108521ee21a9c31b0ed5084618c87a0837f0c24040802308fe06fc1084343853e2222108c72b103a23141088b8b0f4108463b583250f7106fe115808108aa21b442c86d90dca06240bd884f1116))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac3b388a7017227443ce817b13b9012e04083e30e2e040402c825502320ce4025811706f608d43b8823b0b1a16d43b8823b0e121efc3e080930a5a0c9c2ce86d911160dd42d487550a862ebc0f0404b81020f8c0808059046a0eac069837b15ea1dec37e87770f0229440c48647009620ec42989d7040d0eae08083270102040411a809300b22c842d5847110ee0dec57a86fd0eee19fc0bd874f15620dd214ec8d7053a1b9459685c08313024c0c4437583a2077c0ee8185018e0cf4323883b10a60b742ce829115820afc0f142a985520f5443843278a5a0a1627c827d8b3a3004554427b830a031c46c833c84e7222c4278a008203020402c8119067204043da872507c609ec3c18bb70b26164457a84ef047620bc44e8877022e04542488b0104b209cc4998215044a0c6419b807507b109ee04083e300b2015413d87c90b1209f40c4882884fb162402c83e316b61d9c4418645112e0d0c16086e90f3909ee02a83e306720b245db859316b613bc3b3818511060a94324884d0bda184c0e382391526081405c8aeb060509ce070879c84b30fe45bd41e188c6229c0dac40507f2038c1ab41018102016419c8b3702022edc08c811706f60f8c57a876f0d9e2d6c0f0885a82032cdc040805906722edc1f18339036a2bd43b7810116b6228c0f0c1850e9d040616483e30e2e1db41be80f901ca199408084b304420c6414141b586f6164c43b859109de11c4248852d160216741af86d90dbe222c35184bd0ad616aa0d3cb9f090906262108193125e263c486417b87c61c5c23188a716020fe4071835706ea2b1c18e84d881a70f8c13e408181a6024c040882303121dfc591817a8313024c040811f846a208a069c0d3023e161c06d817b95ea209208fc0d30102208c0408af50aba2092069c05901a6036c3d888230efe07542968799064a1d8c08ecad51105034e069856b01b6208c3bf852d078e0782069c08110461dfc29680dd143901ee22d83c080ef037c03d405982f6047403b81c700b2047c3dc809306721d3401f82730312069c3f082730456016408f87b902f604743a68093067200fc23f881d0e5604d425881b50f9a034c4198503050a1f94445859d10b628cc25188c481a7047c02c87b904e6069c3a6817b023a04d425881b50f9a0fbc06980b91782101a0dac077038e0ce410a8282834f09cc08f80590f7205ec08e8077038e024c19c874d007e069c0c4c43d08b611842cf875d0db212bc44589ef1066140c265887b0311069e08e8273023e01643dc8077038e1d340bd813509620b5c0d387cd06861e844c68259106607144f7820507621bca0d3c11f0e9a05ec08e813504e6162c0c4c3430f4104d6048886f0d6d047608f80590f7220c43a68093067200fc23f881d0e5620245fb859d0dca18c43278093036a2312048c371075501de02c811f0f7205ec04983390e9a00fc23f881d0e5609cc0c4876b00ee1f344b6883b012101de3dc8093007e118c07588e91596069c3968135023a04f408482fd00b6017435b8077050607941934189823e01643dc8093103a1cac40483af0f9a0ae44b682370c4e20f42238457109e222c32486df182229742d585a9067a167413d81670a22062445543af823e09cc3a6817b159204441bd821d08b90eae077840c84e7047c02c87b90e9a024c19c803f02f60fbc40e872b10121e1c135876b01d62f04453426b81260f4c37286f30b3a167c56085a9075614444ea8666848311641bd4035806a0d5a0bdc11f029f036c41340918126191c31a86eb06760cf4608809104e6174208fc11f16a2047c0bd8059029e0ebc1e2824104aa09aa1e2ca0312fd0ebe02c814f02f6047c1208c1505e60de21c9c405098a16121c0c57b0b2a165c1d1840485e7134c4bf42418482280c3db42418ede134c45a897f0f45057e45e896c823f01640a782f30126047c57a815f0e46200440a882f04821f2406989ef0de6193c318863b067a25b426b8a5c82bf01640a782f301260ce401f811f15ea11fc19f815e8483024c19c8241007d0dfe05c8392823f01640a7817b05e6047c1bf882f102e09543e4437f89a62fca08fc059029e0bcc0498339007e11fc1bf877b0dfa1ddc367859d023e1b921bfc23505e50de612a8770867f024c2ae42f38f6a0bcc5918a8885e72cdc3b7427f902e1eda0bdc17b0126020413f882316a20a26501877f182a209213fc093010209fc57a828884ff024c040827e85131dfc11ac1d9046905ee02c80db0f61053e02c817b0e62053c4b742858572189c36c896d040e16740e3867684ab0f8c12a83af087a2a0a0a7c17b029d095604983e311da02e412a414f829e1cc211ac4fb155614b42b9819f92e616720bdc7350126225457d40dd96aa167202cc17b01b608d441380dd0f9a1624078872d050a1e1c02c8339007e03c43968787173e101c21e8831068204f42cf8177033e1b94327833f051a1e1c2ae88a310661e8410d81f114bd0a160bd80db046a209c078872d166e20c456d8b1f10261e8443787f7087a215a11ac17b046a0a1419c8bb70512280c5a88785167a03c437f894f163e101c3b6843d14e10a2614482f301e22bd43948b9f080e0d0409e84950b210d0602d8b9685e703c437f859106820bcc3b643418682228a144c0f1164627bc3c187250dd62e7c42984070812) (ReplayFast.packedGroup 6 0x2d4411d811683c307c454941c98a5a208a0d1c0c7108506562968ba28327167c0c7c67d10bd06261da8540830b14cc14f891a82eb077c4d5416d8c52133a0a9c52d083e0d9427c8a9f097a15c42f988f90179053e0ee893082570ae415d87ba823704ac1c2410190f61e8206dc2c704a1034e2e584ca81531114537408184a6153c2ee4059801e29ea024c985018e26f2021c13f08ea23f4186402380b2010c404872b103a008c3e68589009208ac1a180d30f720ae404080db0ed6209c5e080a9105a064c528892f08e62bcc080885b0612191405d80cb0372222c2bb81e281530ae42c488a7112e02e452440498086008c3e6878701522f0406987b90572012432289cc81a7010c01187cd06861e8405488271782016418c87e1058201243228a51128a20b45ad876a8153162405440498086008c3e68589112d008e02180230e5a207402c804901a61ee41a187a103ea036c4138bc102361dac0a787e102ea0aec528882d03c2229c10a82d3096202e40e282dd049a2ef4313414f80860d0c3d080db104e05b408dc04301a61ee402c802304d606343f081531059034e02180230092016419c81f905920bac0d189df0ed62154413807b81f2039435b40498086207402c878700921f8408d83430f4201ec3b583250f7205d44e6407b8086016402a881d128a1914323864902ea222c42985ed0cba1ee402c818507c6008c021872d0b3a167c291843d16020964203835f032a02e4277812301fe2274209837708e20e0c2ab85ac80930164021878700462074395880905a2046c02487b9012601ec4168a510c8a191c445883b10a616a40c480d30b390126021821100b2010c01182d100f620b4210835300b2061402187f70c92184c2f6864710a6187c14c8055103a1cac4048049121a04b4052814e82fb14ec295866c82a70b4403dc3e302a601ec0bdc5950da9054e1f18b010482081a0a7c59d0b3e1e34560853b02a619b42e181c9046206f4133411b8086053a07bc44507ba26ea011c043103a1cac40480591062046c416819301ee1f342c4818d004605ec3dc83530fc205f4239892e82f716240c982b9067a040442d892f15e619140ef85350a5202ec2ea40f78512010c08d882d10622074395880900b20ce40bd87e104aa209c0c7818d0f721dac07b8ac484ab217402c41a781ee069a0bdc28904560164021811b105a064c418881d0e5620240c6876b06361ee4049828f067a24bc323847310a62ae45d582911496167208dc04310622074395880900b2046c3f080db104e063c3dc82550f9a16245e0827302f50956021805910121cac40e883102361f84144818f0f72036c4138119067209520c7c175067a28f419d818f0a5a0c9c14b859d03be07443ea86e484ab0b241f18ac516b603e4072832915f21adc10a8ba9066e1c34112417d8582216c19e853504e905ee5ad8645128a1daa08dc04310622074395880900b205ec3e6858904aa1ee415c80db1782225c313864512da210c19e833b03be074408d817d031e2b84595425580b20d0c12a8bf710b505ee144822b008620c440e872b1012016417787b904f61dac19f883306ea209c147817b0f410a3e46b81dd18121b94147829d0c9e28f21bac09301510bde41e82f58a5a232213dc37504f50bbe021805901b6209c5e08b5b06321dac3d0818511450a260218831166e1e1a12ac7a1030a109a069c5111689010e02180d282eb09ac15d80930c8a28d40ba41b587c61c5c584415f8b2e1612025c5970745010e0258b510086057c025805904aa1f8450181b484d706140638a0c82eb0aec04986450c8e18f4445883b10a60c342d5885f0b3a167c0b2842b017605d20dac2bb012606d40a5826b0f0a201439389cd13b6191432381cb03ae18f4445883b061a16ac42f8165085602ec2dd426b857627bc37986eb07c60bd212ac15f0096010c1358a03051209543e54289982a0de2135ca0306f60b4402c8289036b06d43c28819100a1c9c1358768836b30540da89ee8513118c103c38107c611e436a87aa81c313cc27f87848087012c5a8815f0096016410387e100860a24070877105de1e1428084ad054a191419d8945053e207c3a742ef93de27e4379829f0c9e1db44a283250e9d038607082f6854b162417740e1854a0cec324864b0c2619c415284ad0a02015427f80e114390bde1bd8c150f960a9419d8645109e1a0c47b4043840e012c02c811900861dbc5fa8055182a13fc19d87b70c92192c28084ad0c2619c45f780e18472071c10285548087012c02c8593140613bc021878501c227bc19281b58de61d3c32789448087012c501859309de0ce402182c902be01640da89cf064a07fc1be89cb01f203944a2839d0c9212c43098283040a01541528238836b097c0da42078096081c144c76f140630543db42078b26280c18c84ef01c206d660a83430f3d03863c280e10ed9057e0af804a83132cbc53980bb1311057e5a880db051104060af8a5081a70ce45db4081830a031c17b407f836a101a025c0590202024c16c808102320ce41f1825500961f24069878315ea164c5db8591105e0dec277889d10ee15240898471092201fc2d388ed07f21e7437980b901f618c418e885f0fc1034e080808100b2012c1f1805501a6062441440d38202020412a804b0f922054400872307c6)) (q (ReplayFast.packedGroup 6 0xfa03cc4e7007d01162698552808312b401f400d89a61422005c4d30a19000e006800300160a8c3968079008a01044ab84e88547008c35842718c7a222c31880218042217a082cac1162a23ac41d8104807f00fc419418586fe0e22082c92d0ccd038620f8966807f0e0454c8185087a11fc08287b701260b7c3a582a30f0a09c407083d104d200fc3cf42db87c62a1a138c2a30f0a061421e81050f6e024c40287270fbe0aec2cf81930db21b94427863d111618c443382db014a0b7c3a587cb12fe0b7c3a581050f6e1f7c1518785030a10f42cf86e5032602e440c88050e4e209413887f11336267a010c02105b50a8e17781050f6e061421e82a30fbe167c36f882f0dca18c415d852d12161a8c0c984f9061e12e41bd834110490dee20d8aa28683061416f874b020a1edc21e82a30fbe064c05c859f07a20dec3718695058e0ffc1a0813d02ee2c6c245430f817204143db8185087a024c36582bf07b60fcc1af840910490bbe5a8883285470bbc1878185087a1e7c29985a30dbe1a8c16f874b020a1edc4198399104a053c15143998702061422f847f10922b945a7430f830a11fc234884906f610b423e817311390bbe16f874b08fe04143db8093007f0c5401f42df88420b7c4128185087a167c3718695030a10f41bd8b1b14e90b7e08287570f6d0b1e1f18408852f0f5c1538568830b061414b874b020a1edc3ab8398852f0a5c0c28398852f0b1c3e58449052e0dec1e88b490dc61a5420c8486858f04143db844905be06141638769169618d40d2813701fe23dc18b87de85bf04143db847f05dd0b1e3158a24852f061420d8398830b061441280b90892106c1e88a810d1e121c238837b13760f6c20842698a662cca0c2c18504d210843a54185906604143db81850fbe0aec05c826905ba189c317883d0c7a222c2f886610dbe1d2c08287b70576024c13a89f5052e17cc16f429793d600f43c94269830a1f7c05c81050f6e03ac3b484510325061616387cb020a09a43cf82970e9606143f888e301620c5c07d803316010b1e08287b704d21e7c29980b9058d0a5e134879f017204143db80eb0ed20a5c3e58aa1067d0a5e07780df0d2e03ac3b480b908fe04143db830f052e1e12187c1050f6e074c171883d0dbe0cfa14bc093042a2ee401f4269862a0e02129c29705b5069e02d8b888317024c1f04105820a0e020c1c2cf116d0536299871c820b0c7c3cf83130fbe04143e582c106421da4402872708f6069c19f86d90c7a222c021830b04ea0c342d58253028611c44058833067e1b8c34a86df0cf2114440c87270306209420d848f0316053421f41838b2621dc277823b153a1e12012c5330582167447383830db21b94371813f0282050c31e888b0c4611dc18580db04ea1a14343868b04a6170c32885db00ca115c15083cf075a009413441578306055a0d3ca99106505b61f2840102d9041641981051056255c1c04105820a20941c08321063e1da43cf844b034e08ac2c982df09de106c5e741a78f0a03845ea4105820a0c3c3a5822b05921ca416f8195034e1da2082c72900461fc4190831f0ed21e7c1c281050e950e162998ba287070c34439859c8703008c3f8437d8c52295a0b6c57f07ce05b41ad437990a6235a15fc52d0bcd08ce299859d0dca186431881d30536188412f87110fc60b6c171896d057a0afc00d85b90c1213fc55b82330a92288a0ccc0bb03310dd6256893686a7024c23c803e86870fac0858414867f1144538433d861a0c2c09f81410e7d029e5b18b68804309d4010830b061a16a428a81bb014e1fea052c275004223dc381830b0b5202940dc87fe867714e413483a909850cb64938583127d0c9e29f853d13c908ce3c78a4f03a608ca18dc4550b361b8c06485cd07f9027e15c809e819b0334390430989ee186a177c093007d0b1e4828842853f210c14bc83d052d0a76548875884a30c6c3ac404b8b2a012a120c29d04a21fac078829f0b2223b41f18461092a10242368240853f09443f58713163e2d44501878f0eea30843f8429d84a21fac078829c8533119401f425184a2280c2c98b510fe213bc3ba8549053211543ac83250f1e293c60f429984a2280c59f87f0852b0a9c14a88aa84a31fbc14c83650e221f8c2c984ef128e14b42f981c70db21b7c1758a93027218f444586a3056e0b2c16684650d62250425e8a790f9e005c3f884a514660c2c1868af50eea09440ea83250ff605043ac429d807e11941648986853303a43ac80b90fde0d9422a859309de167c29689c0852f1b7c4c242918582190431d82f1061608144cb428f861a05942d54289859223c213dc50709a107a63c78a4f142100c613d87ef05d200c40f480df01d61ac40f6832c83d30ba43d381e90eea024c05c81c70e760b8c313862d107a222c2e486df13d216742ac85a884f70ba40e387a701720bdc17141e9851209ec0f2878f03d21fbc17487a70172071c171862d108a1fcc282887e8513164c3f9427b80621ac407182e90f4e02e40e382e3107a1b7c19681f50be61fba13ac30b04f216a2135caed0d91099e428884f0a9213d4106865684b30ae44d84225842a089212ac7ef11ae1e3a128c7ef0f1e07543ba424181e204f20b3c16714b908c61e583d5146102ae0558868842310242d98406840f14f446741e38b26) (q (ReplayFast.packedGroup 6 0xeec1dc8263070d0efe40e838f071a0e2c037806d00d60efc52d8587061e11fa1dfc3bf08ff164c40e43bf877e0ee4277889e836b06d40ddc81d050a06ea23ec1af026d11ae2168433080903161f180c4814b162405244638b1209ca16fc4f915cd079e0f382de88c31084260414f8a5e053a22dc5890b55116623f85b087f711fc23543c788fe11f2000c49b00010ef624c800086b3125c0004349893a00020d6c1ad000106c60d880008653116c00041af835e0002165c49300010aa6248800085331184000428988c60002142c5af000106a60d4800084e307d401f4263877a0efc131418184e21dec0c08093075e205429684fb077a0efc1dc8abc84e30f140c0c81d03021dec1388b51102909c61df83bb0772024c250852d09e21aaa0c0c4f7012628dc37986ef0c6219bc0c086c284c7196444585a683cf0efc1dd83b909de141c40a852d09421aaa0ddc0230fcd06d62c8881c83030efc1dd80930302137c2b98b4083030eec1df84da823b0adc15d85850b2e1f82082c69512b10006000811c802b07645c0400180461fb400081810fb5000641680010f020aec5558829075e00043c088110ffa1c7c00a81051269005600a825f00462a6c3f6410590a604120d5c98914e6035c335415d92ea1162098c347043204c4466415186ca0fec2b882be800306ac3ed801504be1ff438f80010f6606d40ae876503561f6c00a859f0b3a17cc291882903ea00fc15d89ef0de618c4320885f02a20c320dac2bb01261b6413886e48357008c3f68181862a00520aec01500460c8c3f641538576024c2cf8193046e1b64427863d1116029200ac015023b1ecc000c001105903a616681e705d5015e11081c4802b20b43cd8015105214cc2c98b51075e13bc02b40158f3600543e380e903ba2e044a383d3104103a63cd853301d220a40ee828481d314cc416874701d2141c3c080dd83a60a6c06e89e881d3164c4164057823a1e02012c53312090056416879b0a6600543c08905132500563cd818103ba2e041e24001804a1d1c0008007002a2084078800307c62e5a00ac0150002001c1f78057105207bc1e34057804a1d1c00082cd0a5a0d9427c859d0dbe19e43518931097a071c2b882eb017203a41ac83fa802b00943a38001059a003c00a878112960bac078882101d21d9422a800700ae12c42734057904220a429688d51281005655384f5063e13843cd4001804a1d1c0a98139002a250c165805701da2a4c3e380011052000c4108b510f0213fc1d784e114da11544884001804a1d1c0a98139002a03b454980170b22000418f834b0f360a2409e805b0f01000601281530e8e04e400a8943056e0b2c02b815d0eca17cc36f86a30dca193c36c863d0a5a005c16c871f0ffa1fb4194825f07060c2c0a089cd0f020f145bb81bb000105762f986d90c7a14b438f881102960c8453687ed0552228c1c1830b02ba093c4da4153836a0f140d5815310521e04131801703fa1e6c144c29b09f214b401287470e3e1ff440880230b3a0a6455289610db20c4c1908573094a0f5431e8057067a1d920d5c0250e8e06d417282e904c600b401187ed075a06ac09e426382a620a417481c7002a251c41083e709d506d60a98829038e2e020a9c1f9075e1e0425b8c21148900960a98829075e008c3f6831f0f363084012411d85362882012c781078a047401187ed0f020c8408c81b51052141c0fc80250d260b241448349068a092c180802b04c5009601187ed063e1e6c19087650626015c2c3871f0ffa204401287c689cf141c38a41b5823a208401187ed06421d9406484550942107c1b283fd0cf6211415f4153823a054c410411d823a06d45918828823b0f143c081b5105214b4273879b14da0c7c08e87ec89cf0f143c0829b036a20a41bcc05506f2184438344e1853607da0dac3af14a606d2111c2c9044511de0778476806b00d45d344d981b60cf226bc37f05a6161226ac47b0699134e1ea803c89a3086c04141538e3e20443fe88c702a5132e3d389570f6513164ac865f0f251306028897a85b7164c11d889c836b0f8c0da82db00062c2a14fc0c7053d12e61f185848007000c450416d800605b201ac003006901fe001807e868f000c1a344b38006206a1ecc00307b112b60018674873b000c1ce44a38006180a24ac00316f5123e00185d28917000c563448980062b8a1d6c0030759121e0018ada890b000c51f435780060d5a1aec00306b90e7e001839e86b7000c1ad447b8006157a23cc0030a2511de00188b88107000c041446f8f5e11b60888b6288d3010418784cc820f00e4083445f88ea28ec244445d89aa105222cc5c705c1112e2ba896486f7112427c83650a5a0dea1bac89b0fa500fe1ba803e80b3134c02c42a5854a00fa223cbaf007d10a64a6803e884f269401f42db89a60b6a20cc46f007d0ffe5b5803e87e7221401f43e18fd200fa1ecc56f007d0f5e47d803e87a7205c01f4307860e00fa0e1c4d303850e6e1cd803e879f134c5f443c78e3200fa1e2caf5007d0f0646e803e8763163c01f43af940600fa1d6c5a5007d0eae4ff803e875327cc01f4399924600fa10dc21b007d085e10b803e8443088401f438189c200fa1bfc4b3007d087610e803e8683134c285430f8a0200fa177c503007d0b7e282803e844f134c11342a389da) (ReplayFast.packedGroup 6 0x258c53f80f70aea15c41b08275071e10cc0be808080e300a4189849280531e1c11e801b092600340148215040a026418a87a10a66167436c8a5300e102663dc80930e9a1f8415d80990ed6031c0c7859d1716261458a88eb1582148c3d0880907761a1402388310a92209c279809d0d6a1abc32086ed051e145a04eca5309ba127c47a86b70226227204cca5300e21b645c583230f4101c6149847117821042023cb6d0be500a63dc82050e9a107c014876b064607943d0403597ba1a242f140298a92024c24589630d5a15c427984dc801b006c24981270f7201c4413823d001a0bfc3a6832f14361f82006c12700e21ee411e81e7104e1e1c249809900361d342c082d505a20b4c3a18b91006a13bc20f809d08f60c14050800d1186090c2678047005600a40b0825f0a4603fc2ce86e50b9e04940bb832b02b605ac0a48395074215020b0c7870132124c16a82d30e8600d400d81270f7201c4413823d03ce0b443f08b910e9a107c277809d08f600342c088c3099e148c25b8305002e024c39588090f4206245e585a112ca1b642b883df10a216dc0b081b909ba150c136828a83131154272409d8e860adc04e82b51062071c42340a1887a1d3441381e7083e294c16a82d30e8600d45c8801705a21f842c0872b1012003446184cf0a462f2c2d089650dbe0f741ef867907fa0d8405087a10312073c287847e814310bc43d409d85aa1d0c46182b480e3049c3dc87870926026400d81e50f4207cc23d832f048e01c40d883450692028404e88bb001901c63d0807108a21392038c7a116de02140384247865e1e8423d8b6f010a10f4038c7e105761d0c049872b0b3e1b6431e888b051e0c2c13a85a90a2a01c43b0861d13420e720f9c1e50f420bfc2c1874303e6090c015802f081108fe1fc877d080d079629980ae824f049c1648787013208f412181e505d6053c4ef802b0ec203f20f2c4930f0e026400d823d000e003c12282c917722b3c198831f064200344e4825d05d6067c1f180fc833f12d419a85848133006c3c38493095a0ccc04c84ad033e160c17d8a530829067e19989be829f01ec549401b8036124a04cc1150609006e3c3823d01320cec10e81e51062053c0cf801b059210a4549833101f203941ce83e306fe071426b851f04b9006e04c87a103ca0cec3a687e10f7220c40ee82bb0035067e3c3823d03ca02643d0833b043a1d340e3823f159e10a415b8831003714bc387888b0c7a1f843dc8831012613e4297872b033e24145d08275051e0a84063801a847f071c3c3823d03ca02643d0821d0e9a049c19d847b010a20c427c852f033f20c43dc87e10576024c3958809033e167425584a50db2032c05d863d111616f413a828f0601079610e83e105de06d423d88c3048d053e11e874d104e107c3c380990f420cec3f0814f0f72079406483210ed50796463836509f214bc58e867905e9053e41382bb03ba079c468814e813308743a6823f05de026423d8acf08521ee415b832317ee1dac06383b6813308fc177821d0e9a01d45b7874306060bfc3b086b709fa07941bf89c5013202742a882a3081e0c8c3b5834517ee2e8c000419f90622fdc0cf423f856208743b08bb4847b1e1c04184928433050c09f8432835b01740d6813a8263016c5c740838222233404183470275043614285908107020c11e805d08f60c12041c083026208fc09d4083821a086425e8082821b12f4251849c8107043417e85e1010504c61578130847f017423d823f08f112f61a28939047f08fc25e824302620bec09d448b88aa2a02019c033091512f6256819d157e08fe25e823f094512f6098846e875b1d0c1d644ab8f721f845fb8906893b090c098805d09a90f9e1f3835a877f29cc18042518d660c4c12842af855e0d1a19ec3bf0ef1075629b81d4867708745dc42cf83b214b44b441d583ba09f203cc30f008201e20e6c09312f9066e2c182cf08b9022623d899d091d007e445863d0a5e075414d84fb153a2a945e8819b039a0cec2618573011228cc00f828f067a019a24dc04103f20bbc43587148933008c3f5401b8a5e077448388710c42006c1e583d500cd02ae1c8847f095602aa1cbc0f109d604f41cb8978886f10dc1e3418d818e063224bc6530715124e01187f280d701ac5a2449180d6136214ac06b05290cf6035833c82fb01ac0be447f80d620fa05ec06b01790ace03582b2855701ac155436980d60da221fc06b15fd10ee0358b2a80cf01ac033416380d6058a21cc06b087d0f3603583cc886701ac45543d780d619a21c8c06b07210efe03585be877701ac32843b980d619b21c7c06b0b890e3603585d680e301ac038438b80d6199a180c06b0b81098e0358970844f01ac4b541e797f2209a0e0c30306020cc40ddc1c1044d06d610e876083430c0408483d681f7052c07d418d8536074c50a8c1283030c9403741598866068209cc43908761612037c0230f1d01ae035881c80db07e409c406b80d606ec2c8406b80d62034224841b164a2982035c81d03021eb40da838f071a0e2c037806d00d60f8c0f384210e8203c42c8800311da10245cb802f027a05641a5875f031a1f9a0f3c81d07c606043d681b507760ee40f380f10b2623b420484ef087a0d7c5818a6083cf20741df874104c61dec0f3859284c720741df8055111a)))) (q (q (ReplayFast.packedGroup 6 0x67606185f880fb01f40ce84b2841b07440ef87fa83ff0d5c20441f586fa000a031c85300c500f61e88be3054e00f42b441ed8a4614cc267809d83fe000a044c42507ad014e0d7809c807b0d4401e865500a602241dd41b580461fba0c7c2b904a506162998aa882e707b400141618c56242a0a4c37f06b9049e0fa800282432d441bd87488237090439d408d80fe1ee2045c44d14c500661e883bb086619541a88901070e023400c808b044e22bc0c7411585820c2a04cc4a9013101fe0c2807f0e6a08445a8807f0e6a05841088a530686008c3d3876f022a1ec443b83e315922274238807302421e8c07f8a27078e1a7410686f3086a18ec0a48a06822b05842a4858707a21ea4382841b089222cc05f85310a4e049a03fc1150ea601fc3d880230f4e112411c859b10a601fc3d884490236008c3d38119022a1d4c0b9876f06f61ed411c859b0db2141c35f87d300820a943d181b5043a0e6a11cc53304130c8c001417380fe1ec421083d10f521c1402a84ff08920dec3da823b06ee10642c38549116608f41c4836106ce05cc34786bf151a1f4c2a5823882e711241e884210b0e1524459847308ea21044298bdd0b36149c14a847f041205ca11ec4490cb2196c32e888b10a61a445198a650b362a3411c423b889210843c984c50cb619740bf88530d221b04532859b14ea149c1f88473052a2bc208dc11b0fc108e629389ec82e7112427f8055084208e430886170c26214c34a86c114ca166c1f88af08237008c3d3823b022b01fc54887b080ff108408c83d107c608f408a87a50b22046c12187a3075e294c2c3854910ee2274238817311660f1c21e8435047e01bc03f424391ee18dc37683cf075d08f607f889d14a605862c883af0235045601187a70b2208f408d87a3065e238c5dc82d10b260ebc5a881151662070c43b816106220f1a11ec23d0cb2046c1d78b5104ce1dba11ec42102320bb412187930ede0f14529823d178d090e08c82ed06ee090c3b78b51022d090e1e8842102320bb402a84ff071208f61af83e30fad08ee18b8752845f11242cd42278a5a26420f9c05509f2107c40384d30711061601184ca823707cc3da82110e6a1ea4382852d06f61ec4105843f0882113421e83d109f20f143b78055023606140bf819113a62aea0c2c05508420f4424686990d22173c32e81851651046e21e842108e2120c1f1887708262c041bb80ff06be046a108c7b5042216440f9837b0f6214b4105827e8423164410881f3850a07ca108c7b506f61ec4296820b078a1dbc3d185890421085618a800280e701cc0ce8173014d08461bd87b10a5a1ea438282110dd6214c2cd843d08a223b4075875284230f4429684f90b5216ac2a6847108e611d443b8377042215a44928363089a166c36f865d0d4608ba108c5ab08ea11cc35f86c110a619742cd844d09022f8c518420b8fa61af41f1895283e7008c3d341b986ae13320d8c3e304e5063e1a7849706d9062623985a682fb00343e6416f87aa15a20b5c45112b505860b78436829312c416b8584814b029448540818ac602042b04105858a0f0a04ac5f312a61b62044c3a7074a0e22040c095055501be169879680c723ac560892d162a0e2a001c08100c601bc4bb8a690112000c037818708a204143714089930a01ba031c1490f1601bc001878900c60a7c3a8406589ea26b2031c14900061e2408c80890eda05843cc806500c6294c08b416180de1d5c00140898f1202243d081490f160ae400189e102c21e64037842100aa0f8c0b583af0172294c108889d10ee0e840bbc173078d05ae15c8093075e083452986830c6505860a4878b000601bc3d087910e02107406782cf0f3a0f4410581cb03ae058411389eb15662a320b0c05509fe0ae404981290c6617bc106822d061e0ea20a4c08100de25dc0a4879902c20c843c4806f0f420f440b5879d0a5a13e411a887104fa2abc3b6828d038e1524213416b8f4201bc1d78a5307c6164c44e8877022a0f1c1d0843508d610bc1088033072505863d081490f3201bc001875108a2061c21083d1032a25645d1879d0d1a1a44291888b0cba05841e2830f07821db41af84ff15b90586529814f9636289a0a4c06f0892167c3718695029201bc0018a8b14d1052603780030eae1e2204cc20911bd0226044878880e308340e6406f8f422a5c03740298a8a2ada001c7a1010200a4001879900e21db43d080990f3a0ebc22487910e02161c2a483750a62149c20d83d11166049e5ed8af115021afa050c6e10ce21f4a04cc00306f61e62001c003010316443d040038e6602043d0807100461e3c04c87890696000c04ec3e3072d026604c828514a621dc44e88ed02e610bc1e340998eda0ebc044c2350f390206075875101e21e2405c87a100e2008c3c7828508a22614372863110861e2c2c984ef05e60ebc3ce867f0a5a30ba038c0630f4201c4283879d047613bc011878f021a15242c383d10a5a0dec3cc8b1b157901c62c987a080cb2d443d04063878a1e82014c28500dd007e2f986d90dca1b7c31186a3003d006e032806305821242006c787003600a400681c703f22e04418400d89261e1c0068029042a006c11e874d00e21f841648089010a053c41385870e56202418f83210f421dac064845510da1b6437286e10c7a222c2fe8155083e) (q (ReplayFast.packedGroup 6 0x11439187c90572161c53e89bb0d960d9c0618262808b112453e835f099e02741008484805f008c017807104821fac3d38065051203ac4378407081a230456f86f706be01cc0da809107462d441f387750466097c136821100de0eac143804480e7008c12087a70a5a17cc36c86df11161a8c03984fb1071019601182410f4e01940adc7ef01fb17cc36c888b046a01ce011877513de0f12032c02300ca2d443ba4065804609043d380c10e221f8c03186ad0dd60ebc5138471004609043d3809307c621dc2098377022201943de4071805e0432030c1d3046d00be2c88977005e01c43f0806116a2008c03980830f8a08ac38d8823039217cc36c86df0dc2214444586a30ce20f142a484f10942289c5b9883708ea0202030c977005e01c43f0807300c21dfc1d788230be61b843388155042901ce189807e80e300bc3fc871b12ee01c403f803500e61dfc14d801f10460ebc19081bb067e0302039c03501060f1419087c50a92030457e845111ca29c2038c02f00e20a041e28071805e1dfc11a8823075e0186017877f0ff21c6c4bb8a5301fa03fc08880710f8900be01781ab07a625dc0d984b700e601fc2c984ef00c214b42cd86df0d461b641f1852d02b6076441c88a902b9056e049877103aa085413987e080e70f8c039402f92ee164c27783e30366018401787830e4620041a083d107a61f24039807f04d204f60a981e080e70d2c1cb402f83660ebc529887708e201cc51383c70dd610bc429802f130a0302017c0eb005e1032030c43d035200bc22880c0805f03ac0d28b4f027a23040178061012e056c18b80b2837713d42a489f70dc106ce1e285870a9206cc2cf86d91116169c23881ba83c308543f041bb86e621da0d9c43d08a22d9c06041ab894214b43e986bf0d42214c15f859b06be06a621e8451081a066e07580c0825b0824060408f8322023c0964181851203020bcc2bb0309056642980f882ab0a6c2998a2c828b0f4413440639076018a098c1a9018303043b5412384f60f9a07cc1b30586299458a81ab07150396076805b027903060918767075e164407282850181039607c807f006a14cc072874f053622642388a53017e21dc3b14123818203e403f803501ca1d3c3ad86f90672007c12840f981ca1d3c07c82350ecd03e6072874f0eb61be41d780f900461d642c88a53050a03f407f807102221d52038c54901260ae413380710c721af436c8637094e2bc404586ed17b6169a07ec415082e0fa403983c681f3030408683af01f21d8c2a4872f01260b6452983d1084221dc1f1889d08e208fc21e88b281f31d5c39740e5818204345a8876706f61d8c296820b078903060118758813b05cc0fa4095828a17dc1c64079837608f2037c4b504b61482025c3df01820fda01ac2270046012c01a811b0fd608e414e405992b22acc594404b80b2012c04e82e909d5016610e822700de008c01a812302360904228818700b20b240cd81e306ee13143ba405980b20baa037c023006a08e4113897702361d6403787750d2601e2037c11b00de01e60ca81b480df12c4228811b030e108402a895909fe2e8c1e8869103da197436b405981f203941ce404b83fa07ac1f340358b2204c4011815901720a14120811b0fc61c4403c87bd15a61d6402583ef10da115436c86e50dbe214444585fd0cf21a8c0aa859309de05440da83af16a201642c38a270eea03f404c841f002e00d2025c2c9050a126402580e501f20f8c242806f012a135a03cc28502b2162403c81790932039407c82e90d6217cc16681b509620a4437989ef075d05e6436812383021d6203cc28505da0b042c4811b0db21b7c427888b0cba29dc17885a9146627bc102854300f2048c1e281b50fd61dd41b281f282b30a140f080230f7a05e40f8815882f30a140118283038e02740fe81eb02f206d2141c285004607843de815985d6160c11c81590eb21fac436827f88c61b620f0c28503c105e6142817883c3078454981c7013a07f40f581b5004605e63ba828509f617cc36f86a317ca0d7c4a3849907ce10220acca93080e0aa421e828510ee104c07f81590be6168c0da852314a60eaa0acc2850db2213c01188f70f79048e0d887bc809715ec2be8579050a008c3ac87eb00960f143ba83af036a14b427d8123087a0ca414c859b13ca1b9436f85950a3e1a8c3f0815908120ba407280f90d62071411087bd08ca0a420acc57d06be100c5c984c2824715ec20283f9160e2eb410e859880970a14011857b02461dd4025851b02b2279421a8a5310ed05661d983b50809048e2bd8b51012b02540da404b8096048c0da4131843a1f82091c773170208b4023404b80461c443f1811b0afa15e404e84cf04f6012c52987e1090e015405c80e50d622a143de8283040a227443b80ff08e2056414983a30bd2183c36c850f02460c24475817915820a52001c131000509ee47a800284e309c4001416d82da000a137c27b0005097e193800283d3097c0f44225844a000a108c2110005095612f825483c307840014207840e000a0dfc1bf000509b6244800284bb097c527425b84b6000a129c25f0a81091e15880028487097c12e423d84de000a0f5c1eb000507f60fe80028403080400141f183e2000a11dc31d000508e61928002844f0c7c001421d8632000a108c4b51389) (ReplayFast.packedGroup 6 0x8ac02288310a662e2c37086710fa60c1c2c9402b805620c2023c04500521ed44ca81b5008a00a43da817903e61f72022c12d036900a6014883080770cfc370867102a900a601487ef035200d4299802b174600c600c874880570114014c3390369005627c8830802704e407a401182a203d405b400f812609d4147843a80130ca40788009002600441ad81fe800f02a424c80af0f4e001c0078015006211a40ad4015801e02a41638498801f003c3f7835f09f217cc2968007015e1e9c36f86a310720f143ba400f875e001e0548499001e001c00a86f7087a167c52986d91116053a003c00f000e1fbc0548499005210342048ac3087a0f944f28299076a1324277850707a21dd413481bf024500a600780070fde02a424c83a314a623042168876802b294c00c800f000e1fbc054849907c6105420486d5016a0dc45bf845c801f00ac3ba84f3001e108c05c8047015e1e9c3f187111432024c17182dd131215cc1c58b150052151436c822d110d003e0548499006202e400387ef015e1e9c3f18711001e143c257803b0336038c060873b0d62005402f835f09e60f44044806b0ee9022600387ef111e148c378406b884201541c486630cb618c4429898900d5017e39d80af0f4e189404e877502aa074c12e826a802b02a424c803b0182038c35880070fde003c257803100be189400a809c80bf001c3f780a9093200ec06080e30336003c28780b9008e02bc3d387e30802017c3de8b7f02f61f3c42f8627052602240c9405f94a60bb422e403b800e1fbc00784af01521264018803b06e2006452980af01f602c4054889d093100ee00387ef099e189412f801598421dd2007c0a9093200c405c80070fde27941d18015001e097c01d84cf04de03e423b84510eea039c39d400f802a02a424c8031001e017c077873a80bf14cc00387ef015e1e9c0548499031a2e8c3ba80f90afe1892007c533002a001c3f780a90932003c1f386b101f2037c5d1873a801f0054057800f003203ea00ac0a9093200c400387ef015e1e9c0cd80e3018207c439d86b1096206fc3128775002a18540f4404780561dd427a83cb0a621bc2015c00716a21fba00ac0af0f4e02a424c840d080a02e401880c10afe18940b68c130ee9001e05787a7000e00543ba400794a612dc0548499000e006408b40078152126429684a109e2001c1f18b98800f02a424c80af0f4e2e040ee802b000e02c416d4007815e001c358402b81521264018802b0ee6011c1468af6800f001c469893302e2089409780fb00be01d40d98336815f00d4299811b0eea02bc1e2411b829600d412e811b0b260c3c1bc87ee80b3108402a81d909f6031c0c3893b10ea01642f585ed089e1a84348852517b61232073c18700b102f60bb84148153039c3ba80a90f4e1f8c388815900321cec073877500aa107c05487a7019e17ac09480ff0dd602f45298093082e152444040bd817a0ebc3f740bd817a039c3ba80a9156a1e9a073c0bd01521e9c5a887ef083e033c16f40bd80321cea054c0a901ce0eba054c7ef023600d43f1871104aa1b7c33c86a3083e0d9415f80a90ae202f2073c1f5006a2d4407387ee83eb1dd40a5c03504ba13cc0fb40ab946a02aa0a3c14b07f501a60a5806881eb052c0a340c181ea03020d2c1a5018107ce18b80c081c7038c06041f188ce03020d8c589036107b62c4829082a30b540a8419d81aa0672038c1dd041900a62938028800b001403841c1810607020f4c02303d102662c38098819b107c06641eb87ce12520f1c2770ac906ae01a81aa80e3037c03841cd84f21ffa0acc83b02b100ee2bf8401099d0086445863d0576024c0104039807200ec0e6870883870064418415789fe051204ac275012a0c3200dc2c10036055c24841bb87ca0ca420341b3847603020d5c023044e1fca0d4c3210181057e078848682a30fb409c8113016d04ee26682eb06be02e45e9410985a2057a052c2b9014a217a07ec85f08c6189a07cc299122d03ae05c80c7030223b2017c30b061a095c0a1802e814f085c0e2409b86160c341278218812f074c0c2402d8b0200b44d14079812616243d1407380ca1e1c01a8533064203040868ba300321cc2038c109178501960118774805f0e4430e401980e200bc00c806500fe01cc00c852d0b3a1b7c3518679005e04b406a845502a101ce017801900ca03f403f4071803200bc032807f03ba251a032c0230232046c1bd810c807b189c36c80f8803300f400c83af0369006600c810c807b0064011803d008b04343f7403d94a600bc011810d04821e9c5a88775046600f42c88045059626e201ec775007a1ef2022cb5104821e9c529835302220cb412f813b014e070c03a8097013601e201ec259150a030411d87ce803300bc2248119008a0ebc1e2872310022fb43c1841b00ca15342a3803d0a6600d403f80930b3e1b8433885310db21b7c371888b0cba1a5422f8bd7003100f620d83d10892166c58786df0dc211d4239865d0ce2249401e8a3880cb0f442248065155a166a032c41b07a2112401185330a62149c01a808d012622cc23a847317b60eec2b386550c021afc36086c706a2214c32e869517c626140cb88ae808b00bc52985490686161c224841b017e0f4429185330a6222cc01a847108e601fc2088bb1137215fc1ed857b07d2))) (q (ReplayFast.packedGroup 6 0x16602080b7048e009412281bb042e01da016c7cd002a002415c802d038e063c0c2812c805b002415c872b023201041f7802d0a66025c0c2859d0f0e073c0ed86e5016e016401f8631009e210c01a80b904a60e8428c84470d6e028c06c814711d900b6395812d08a204f2012c04f015201e200ac01500121f343a6802d004a068a016c0150f9a14cc2ce86d90362027200ac0090f9a1d3409681a30c4e06c40f040098012004e0588592801300ac004808d0592089c02083e3002600dc11081c5033e005418980750485001e016800681a304ec00340cf824e001a065c101000d031e1388006818b09ec00340ab82e6001a036c06d000d007600e80aa8183126c00340bd834e001a05dc223000d02de1778006816b0fcc003403f807e001a020c041000d02ce1cc800681630c3c00340af89c6001a054c207000d02960698006812304d4003408f8122001a044c393000d0206409800680f71c5400340798746001a038c1bf000d01960fd800680bf00742ec4059922a001a027c4cd000d00ee1018006806f07bc003403586de001a018c4cf000d00a60fc80068027001c0d482c900f62a4c189820310261fd408981830666004a00fc3e5021100260158007011a007c3a680f10052057c0dd847d040607bc0f5831305ca002405986d3073d00a6046801f03561d340148787007606a2014c00701e20104177891503f201b407481b8803f00ac00f808d000e06a43e684ff00820fbc11383130fc20e145e0802900f60ba417381ed0d921b94379814d14e2116c1e4843d08e20d641a583bc80531f34476843d04fe29c200fc00702320104046878705de24540fc8a8f05d600c4574401d896e001e00380710ff2202400c873d003e00d403f80a9003a0162003c01f00e200a4413803500fe001c08f8036803b019400e40298056013c014801d003e089c046805903b20224003852d08a2057405c805e80cb07640448049000d016602c800714a60f8c0398051072a031202cc00d00320f143988089000e065400e404f809e023c0034053967a2612027c065011a0224003801d00a61c240278059098e1f32029c06500f2023415c801d011201c4003801f130a1b64372884f0c7a222c31888630346020405780a50fc209d408a8afd08b60c3428a8bc108e20504029841301a203fc0e681bd05f102be00c8264800b020c088800507fe08a2054c01f006a01fc3df82b9003a024c1aa834f146a1a7c15f40818e56006437a405f87c623b4204843d06be1a92027c7cd00321cda011c609071a013c1538212802b0b2423d848f043e2b3a003c071002a007c413803500fe024c0118007050a1c6c00e81c900be1dfc10a87d909f20aec2ce86d90dc218f4445867104ea0a3c04085490761017e00a8071104e007c01a805f00fd029601180a5000d022601180b480e3007c0118007025a008c003801f042a1f8400e845500ca023406a852d10c1019600f81aa802b0054015405f846a007200ac01f002a089c0464015803a08d400a4039854e05ba00ac01500ca005402f803880a7262c0a0807080730054398801f0f0e02bc113807f0ee204b400e82f70345005601c8019092600e400c8015003a020c054805300f22fdc404872b02fa023415c85f30db21b7c31e888b0d4602943f0811514660e0c5358141028601c42558089097e034415940a5803e085201cc023003e001c1138038808b038c0224039815e007c00e85f30db21b943188215011a213c01c888b0c7a01e400f812b0fc205a416e80a50e6e031c09640af821a0032019cadf00662c02039c42f00a302f42084037803a02c401b80730eee1bf43bf87310a5a023411780cf01261b644b48a950492222c0ef81d106d60f741ef8a6b08fd00de0588023000e007c00e8247015e00d4046852d006e01443e284f9011e109c0e3827c80a302bc00f80350162023401b87450ff21c6c00e852d09f20f44047843f0882113402880cb01760acc44f8547071605d425f818b0d3d014638d801d0ff210fc2268441084213e405b854d0a8e0ee41dd865506a201441c7817f02060ab2028c42100a206444f18460816f0f4400e84f9012614b42b0855b0d79023e1e889fd003900de049801d0a5a0484117841d019e1b6437286e112d22a54124888b0b9e19c425d834f06d60f7401b89f5011e28c205ac01f025a001a058c019015f00741bd88268153007c096405f80321e1a00fc023000e007c086801d184e017a04ec1f30fc1017e00f8023000e017c03980a9050a0ec44c0809c8153007402f8073003e14bc5c586e10ce21f4c1e2405f803a023427c81d4803f007402f872b1012007c3f080a9011a008c18980068153007411a805f803a005439588090046001c297817d0b12017c0d483130b3a1f8436c86df058218f444586a307060c2c06d8a6b051e05040a1823106d221c41308be4813f23843f0409d803a14bc38740578182038c3a1814900ae1ada044c45706c6243c2d0406b922604dc072810b0d6d017e00e808d013e05f2022c0c10d6d00c610b807a80130a64004402b8046001e00387f2805313e400ec04500521ed401589850dca17f431880310456200439181c30e9201240c380c7033222fc16e801d057a0e142db40319062011401487b50056261437285cf0f0624ec018404788aa0382022c02b008e) (q (ReplayFast.packedGroup 6 0x5e5608b1511d60cf200ac0010a9214cc004859d07921b641de888b1451004e4d4868f02d500460008053001f00040f2812c801314cc557400783ca0002002c9ef0001000e373885e8003004c24980110fc2001c00182270352002400688090e56001405d83ad035e003c04283450a660a6c27f859d153a2adc36c83c90796151c31e888b013623f42388000800b00443f080070006089c0d48005104e115400688090e561d34064841f0a660a6c27f859d170a0c6c5e6844b153a2adc07b86d90ada0d8437583d513a618f414740118626001a004c493000e000c164822703520014413841b0892003440482ed0082261400f86d90dca1b7c31e888b0b9e19e402580d1006e00ec04087f507d6044c19783330fc2010c06d80090e9a244c0084009883603240c38055019a041c09240078926023400a8003001a074c00288270012001c06a84550a662f2c04f4007811a0054001800d03a6024c00288270e56001c197847b0fc2021415d853309fe0a6c2ce8a9d143e241c31086d90796153406b863d11160a3c0334007800e023400a801b0013000c00681d3000a209c50b874c800f124c001800d011a005400288270892106c0e980930e5600243a6859f000e2df436c86e3065e11ec06a80c30c7a222c34a86050fc2021422f82bb0129001e001800f000a209c20d8449001a074c5be80b901aa0694001800d003e04440038938802b124c00a808d01260014001800d104e20243958017042a1f8415d812d01aa115400d847b010a167c36c86e50c7a222c3188275051e0c344c58301028229ca00dc003035e11b400740178e9a0014413841f011a242409640158926023400182150fc20aec002882708361124049872b0b3e1b6436f863d111619e413a89f513ce005423d85a90c0a0c2c0428515012a035421c4015803a000c10a87e1011a024c00288270892167c36c888b13ea0aec31e82750dc61a5437086710dbe19e408883d908360034404872b08b213fc1e8812d069a110c06a80f3051a0f342938438801300143ab8826800f001c09940038f9a16242498005104e2024395800300121e1c18981ab0fc20b040d4845509fe14cc14d8b8b0706257c36c813f0286222c11840098006124c00a8041016e00a4004804f0766089c129851d0046005c3a681af00d5005e39588090f9a000c24983130fc202dc0208029044e06a4002882708aa002429185a10db218f437285fd0192006c00b807a8007001441387cd10121cac04682b900061e1c01287e1012e00f44d88153109e18f4010844508a623dc41e81631191009604687cd0f0e0ae424980970429000e04684930f9a001441388090e5602dc012802d0fc200c4001886d0cfa00d2001c22b0572162400185331716239c1c186d90dca10ac0b2884f0c7a222c318811501b629ac0ce82e103b616ec05681050bbe017c30681e2805b0234249802d042a14cc2ce86e50c6207cc01ac0b70f9a0ae400288270082035417081c7006a01f4032807a806b02dc256824b01660174268402d8f9a023400288270e9a00b4299859d0cfa1b42016c0cb018d009605b8005092601041ca83a1005a1f8401880250006124a018c7cd011a001441380410e9a1b441528626805b0e841ca80b7000a010410a802584a60292011c02900820b340534003816e00140208247019e000c03d4015802a124a00fc005104e11242778144802b007c00a878703560014413844902ad007e00a87870f9a023415c8005104e112403087cd000a209c22488090e5604f200ec08d000a21944134015800a209c2248041016e007401480090352013c00a852306be1d342d0841d01921b7c33c8bd2803b023405b8005104e11243e6804104b2167c36c82a5013900560028041018201b4014821b042e013c1a3835701da02f402d84ad021e04ca004c029007d001600480190009003e3a181a0800b124c00a80050013004c404801500121d3400782ed02fa14cc06e400f802a0bb40be84ff00121d343958041003a148c06583e5003e04743f0859d0db21b94370863d111618c4338890b0072075c0e5800e803b002424980150e9a0074176817d09fe024c02080c50e86015407584b90046071c05586b7042a2b343f0847110be241c313862d1116172445885a68047124c176817d09fe1cac0498041006208543f082bb10be064c313862d107a10f431e888b0b921b7c37b8a33051e167458a80230a620eec2118ac100f2147c02b401d85da05f427f872b0126010400e85230196007c3f0859d0db21b94370888b0c6219c451989f51216066414b83be803b0bb40be84ff092601040628743084201541e8801d038e02ac1f3858500920114012840b015e0d7c3f0838912aa242a012c43d086207c40b0875d0b2a1f8200ec3d105da05f427f872b01260104018835f07121964331865b0c62214c04582150fc20aec485885f162a2d1c0eb81cb00390056404802b002a1f3401681af00120ae40498041004a14cc04b81850b3a1e1c0e386d90dca02dc01f884f0c62013c42180350172094c35d85190169009615c812d004a071c0558237087a0242012c2b900b21e1c4f08025017201dc42181b70c4e20f431e86df162a23ac10a802f0fc1009639580410376032c012803100f201bc21e813c80df01040488adf0dee096c0e2838100dd) (ReplayFast.packedGroup 4 0x158001000e089a000c0010032000a000c003021a00041e884f3000a00042a48008800b000427983d10a920014001807f01260ce4007873d0dea1d14006841b089202fc09088b30a4e1cc423a847317b60eec1c58af10c021af435f86c71082214c34a89e7130a22bc0058a73032e01341b380d7010e009a007c42107a20042002c0010006294c00780048023004c096400f90ee0f8c2c9805100e610d40198088800b00045298004801b000404585310141002e000854910a2222c04c818908fd00161f180731616101a001c011000600140008a5315920004041800b000206bc529811108de11b458c81c100f500160088003011a001c000800f0f9a269c15c800d104e11542cf86d911160012006c0010f0e033c1238549101208543f08afd0de61bac31d864110a6045458a859d164e23ac1268523011e024411e81b700e200bc034820f07ea06b2001c08d0e9a000c0068015002e209c023812c802f00042a4800d012620243958a53025a018c37589c2802b308400040038f9a1d3404688090022000c00b8130800700443e6874d011a202400b801503ce02740018004802b202400b80eb07c6005407e87e0802f00040d18627107a213c44586df144e059c00b4015800213cc0c080150429))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h28 h30 h31 h36 h43 h56 h58 h60 h61 h62 h63 h64 h92 h94 h100 h107 h108 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,Z2152,Z3470⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),Z2436,Z3746⟩,⟨Z496,(R (R Z1390 u92 92) u123 123),Z2675,Z3901⟩,⟨Z768,(R u36 Z1839 36),(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u36 Z2241 36),Z3531⟩,⟨(R u71 Z370 71),(R u56 Z1198 56),(R u57 Z2490 57),Z3776⟩,⟨Z559,(R u94 Z1538 94),Z2748,Z3926⟩,⟨Z794,(R u101 Z1901 101),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z4014 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1006,(R u62 Z2332 62),Z3596⟩,⟨Z447,(R u57 Z1248 57),(R Z2565 u58 58),Z3828⟩,⟨Z605,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2803 u120 120) u126 126),Z3949⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),Z3325,Z4039⟩⟩,⟨⟨(R Z190 u100 100),Z1077,Z2366,Z3658⟩,⟨Z472,(R (R Z1313 u30 30) u58 58),Z2627,Z3877⟩,⟨(R u7 Z714 7),(R u36 Z1723 36),(R (R u56 Z2880 56) u64 64),Z3970⟩,⟨Z885,(R Z2086 u43 43),Z3412,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4097 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,(R (R Z2167 u108 108) u122 122),Z3500⟩,⟨(R u7 Z338 7),(R u71 Z1175 71),(R Z2458 u64 64),Z3756⟩,⟨Z522,Z1447,(R (R Z2694 u100 100) u120 120),Z3905⟩,⟨Z772,(R u36 Z1844 36),(R u63 (R u57 Z3012 57) 63),Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4147,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u37 Z2287 37),Z3564⟩,⟨(R u1 Z395 1),(R u56 Z1202 56),(R u57 Z2503 57),Z3783⟩,⟨(R Z570 u28 28),(R (R u94 Z1550 94) u126 126),(R u62 Z2758 62),Z3930⟩,⟨Z800,(R u37 Z1912 37),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4020⟩⟩,⟨⟨Z155,(R Z1021 u92 92),(R u62 Z2341 62),Z3616⟩,⟨Z453,(R u121 Z1265 121),(R Z2588 u122 122),Z3832⟩,⟨(R Z651 u69 69),(R u94 Z1647 94),(R u63 (R u56 Z2811 56) 63),Z3954⟩,⟨Z865,Z2011,Z3335,Z4044⟩⟩,⟨⟨(R Z295 u69 69),(R Z1102 u30 30),(R Z2378 u126 126),Z3666⟩,⟨Z478,(R u94 Z1331 94),(R Z2644 u123 123),Z3881⟩,⟨(R u71 Z739 71),(R u36 Z1728 36),(R (R u56 Z2885 56) u64 64),Z3975⟩,⟨Z894,(R u121 (R u107 Z2102 107) 121),Z3432,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3509⟩,⟨(R u7 Z342 7),(R u56 Z1186 56),Z2464,Z3760⟩,⟨(R u107 Z529 107),Z1499,(R u37 Z2703 37),Z3909⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4155 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z991 u28 28),(R u101 Z2310 101),Z3570⟩,⟨(R u65 Z415 65),Z1219,(R u121 Z2523 121),Z3789⟩,⟨Z577,Z1584,(R u62 (R u56 Z2767 56) 62),Z3940⟩,⟨Z804,(R u101 Z1936 101),(R (R (R Z3311 u120 120) u126 126) u127 127),Z4025⟩⟩,⟨⟨(R u36 Z159 36),Z1028,(R u62 Z2345 62),Z3620⟩,⟨Z457,(R u121 Z1274 121),(R Z2593 u122 122),Z3854⟩,⟨Z659,(R u37 (R u1 Z1672 1) 37),(R (R Z2856 u120 120) u127 127),Z3961⟩,⟨Z873,(R u56 (R u36 Z2028 36) 56),Z3341,Z4051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1132 7),Z2382,Z3701⟩,⟨Z482,(R (R Z1363 u28 28) u31 31),(R u56 Z2648 56),Z3885⟩,⟨(R u71 Z748 71),Z1758,(R u57 Z2926 57),Z3982⟩,⟨Z901,Z2124,Z3437,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,(R (R u107 Z2222 107) u123 123),Z3515⟩,⟨(R u71 Z365 71),Z1193,(R Z2483 u108 108),Z3764⟩,⟨Z546,(R u94 Z1531 94),(R u101 Z2729 101),Z3920⟩,⟨Z780,(R u101 Z1895 101),(R (R Z3155 u126 126) u127 127),Z4008⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z995 u28 28),(R u101 Z2320 101),Z3577⟩,⟨Z440,(R u57 Z1239 57),Z2551,Z3806⟩,⟨(R (R Z596 u92 92) u108 108),Z1606,Z2772,Z3944⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),Z3319,(R Z4031 u60 60)⟩⟩,⟨⟨Z179,Z1054,Z2351,Z3652⟩,⟨Z462,Z1288,Z2613,Z3873⟩,⟨(R u94 Z694 94),(R u101 (R u65 Z1698 65) 101),(R u56 Z2863 56),Z3965⟩,⟨Z879,(R (R Z2060 u100 100) u120 120),Z3385,Z4056⟩⟩,⟨⟨(R u71 Z327 71),(R u7 Z1145 7),(R u107 Z2409 107),Z3710⟩,⟨Z486,(R Z1367 u31 31),(R u56 (R u36 Z2659 36) 56),Z3897⟩,⟨Z759,(R Z1791 u43 43),(R u121 Z2939 121),Z3986⟩,⟨Z905,(R Z2141 u58 58),Z3445,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,Z910,Z2161,Z3475⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1169 71),Z2439,Z3749⟩,⟨Z499,(R (R Z1391 u92 92) u123 123),Z2677,Z3902⟩,⟨Z769,(R u36 Z1841 36),(R u121 Z2944 121),Z3993⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,Z2276,Z3534⟩,⟨Z387,Z1199,(R u57 Z2493 57),Z3778⟩,⟨(R Z567 u28 28),(R u94 Z1540 94),Z2753,Z3927⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4017⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1017 u92 92),Z2333,Z3613⟩,⟨Z450,(R u57 Z1250 57),(R Z2567 u58 58),Z3829⟩,⟨Z609,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806,Z3950⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3327,Z4040⟩⟩,⟨⟨Z261,Z1080,Z2368,Z3660⟩,⟨Z473,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2630,Z3878⟩,⟨(R u7 Z716 7),(R u36 Z1724 36),(R (R u56 Z2881 56) u64 64),Z3971⟩,⟨Z887,(R u121 (R u107 Z2093 107) 121),Z3424,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z2168 u122 122),Z3501⟩,⟨(R u7 Z339 7),Z1177,(R Z2459 u64 64),Z3757⟩,⟨(R u107 Z523 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2696 u100 100) u120 120),Z3906⟩,⟨Z773,(R u37 Z1873 37),(R u57 Z3014 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u37 Z2291 37),Z3566⟩,⟨(R u1 Z396 1),Z1203,Z2511,Z3784⟩,⟨(R Z571 u28 28),(R (R u94 Z1551 94) u126 126),(R u62 Z2762 62),(R Z3933 u60 60)⟩,⟨Z801,(R u37 Z1913 37),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4021⟩⟩,⟨⟨(R u36 Z156 36),(R Z1022 u92 92),Z2342,Z3617⟩,⟨Z454,(R u121 Z1268 121),(R Z2589 u122 122),Z3833⟩,⟨Z652,(R u94 Z1648 94),(R u56 Z2813 56),Z3955⟩,⟨Z866,(R u56 (R u36 Z2023 36) 56),Z3336,Z4045⟩⟩,⟨⟨(R u7 Z306 7),(R u94 Z1104 94),(R Z2379 u126 126),Z3668⟩,⟨Z479,(R (R Z1338 u92 92) u122 122),(R Z2645 u123 123),Z3882⟩,⟨(R u71 Z742 71),Z1729,(R u57 Z2920 57),(R Z3977 u60 60)⟩,⟨Z895,(R u121 (R u107 Z2106 107) 121),Z3433,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4119,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3510⟩,⟨(R u7 Z343 7),Z1187,Z2471,Z3761⟩,⟨(R u107 Z535 107),(R u94 Z1527 94),(R u37 Z2710 37),Z3910⟩,⟨Z777,(R u101 Z1889 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4159 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z992 u28 28),(R u101 Z2313 101),Z3572⟩,⟨(R u65 Z424 65),Z1220,(R u121 Z2529 121),Z3791⟩,⟨(R Z593 u92 92),Z1585,(R u62 (R u56 Z2768 56) 62),Z3941⟩,⟨Z805,(R u101 Z1937 101),(R (R (R Z3312 u120 120) u126 126) u127 127),Z4027⟩⟩,⟨⟨(R u36 Z160 36),Z1032,(R u62 Z2346 62),Z3635⟩,⟨Z458,(R u121 Z1276 121),Z2594,Z3861⟩,⟨Z670,(R u37 (R u1 Z1677 1) 37),(R (R Z2857 u120 120) u127 127),Z3962⟩,⟨Z875,(R u36 Z2029 36),Z3372,Z4052⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1135 7),(R u63 Z2385 63),Z3703⟩,⟨Z483,(R (R Z1364 u28 28) u31 31),(R u56 (R u36 Z2653 36) 56),Z3886⟩,⟨(R u71 Z749 71),(R Z1760 u100 100),(R u57 Z2927 57),Z3983⟩,⟨Z902,Z2126,Z3439,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4123,(R u1 Z40 1),(R u1 Z40 1)⟩,Z950,(R u36 Z2234 36),Z3519⟩,⟨(R u71 Z366 71),(R u56 Z1195 56),(R Z2486 u108 108),Z3773⟩,⟨Z547,(R u94 Z1532 94),(R u101 Z2734 101),Z3921⟩,⟨Z782,(R u101 Z1896 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4010⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z996 u28 28),(R u101 Z2322 101),Z3579⟩,⟨Z443,(R u57 Z1242 57),Z2557,Z3823⟩,⟨(R (R Z597 u92 92) u108 108),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u62 Z2773 62),Z3945⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),Z3321,Z4034⟩⟩,⟨⟨Z181,Z1056,Z2356,Z3653⟩,⟨Z467,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2615,Z3874⟩,⟨Z700,(R u101 (R u65 Z1703 65) 101),(R u56 Z2866 56),Z3966⟩,⟨Z881,Z2064,Z3386,Z4058⟩⟩,⟨⟨(R u71 Z328 71),(R u7 Z1148 7),(R u107 Z2415 107),Z3712⟩,⟨Z487,Z1381,(R u56 Z2660 56),Z3898⟩,⟨Z761,(R Z1814 u100 100),(R u121 Z2940 121),Z3988⟩,⟨Z906,(R Z2142 u58 58),Z3449,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R (R Z2164 u108 108) u122 122),Z3488⟩,⟨Z334,(R u71 Z1172 71),Z2442,Z3752⟩,⟨(R Z515 u43 43),(R (R Z1392 u92 92) u123 123),Z2682,Z3903⟩,⟨Z770,(R u36 Z1842 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u37 Z2278 37),Z3545⟩,⟨(R u1 Z389 1),(R u56 Z1200 56),(R u57 Z2497 57),Z3780⟩,⟨Z568,(R u94 Z1543 94),(R u56 Z2754 56),Z3928⟩,⟨Z796,(R u37 Z1908 37),(R u63 Z3228 63),Z4018⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1018 u92 92),(R u62 Z2335 62),Z3614⟩,⟨Z451,(R u57 Z1251 57),Z2570,Z3830⟩,⟨(R Z621 u5 5),(R u94 Z1636 94),(R u56 Z2807 56),Z3951⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),Z3328,Z4041⟩⟩,⟨⟨Z264,Z1083,Z2370,Z3663⟩,⟨Z476,(R u94 Z1319 94),(R Z2641 u123 123),Z3879⟩,⟨(R u7 Z720 7),(R u36 Z1726 36),(R (R u56 Z2883 56) u64 64),Z3973⟩,⟨Z891,(R u121 Z2096 121),Z3425,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R (R Z2169 u108 108) u122 122),Z3506⟩,⟨(R u7 Z340 7),Z1182,(R Z2460 u64 64),Z3758⟩,⟨Z525,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2698 u100 100) u120 120),Z3907⟩,⟨Z774,(R u37 Z1879 37),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u101 Z2304 101),Z3568⟩,⟨(R u1 Z398 1),Z1209,(R u121 Z2516 121),Z3786⟩,⟨(R Z572 u28 28),(R (R u94 Z1552 94) u126 126),(R u62 (R u56 Z2764 56) 62),(R Z3934 u60 60)⟩,⟨Z802,Z1931,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4023⟩⟩,⟨⟨(R u36 Z157 36),Z1023,(R u62 Z2343 62),Z3618⟩,⟨Z455,(R u121 Z1270 121),(R Z2591 u122 122),Z3835⟩,⟨Z653,(R Z1657 u92 92),(R u63 (R u56 Z2815 56) 63),(R Z3957 u60 60)⟩,⟨Z868,(R u56 Z2025 56),Z3337,(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 Z315 7),(R u94 Z1111 94),(R Z2380 u126 126),Z3670⟩,⟨Z480,Z1341,(R Z2646 u123 123),Z3883⟩,⟨(R u71 Z745 71),Z1737,(R u57 Z2921 57),Z3980⟩,⟨Z897,(R u121 Z2109 121),Z3434,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4120,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3512⟩,⟨(R u7 Z344 7),(R u56 Z1189 56),Z2477,Z3762⟩,⟨(R u107 Z538 107),(R u94 Z1528 94),(R u37 Z2716 37),Z3914⟩,⟨Z778,(R u101 Z1891 101),(R u121 Z3149 121),Z4006⟩⟩,⟨⟨(R u65 Z71 65),Z993,(R u101 Z2316 101),Z3574⟩,⟨(R u65 Z427 65),Z1225,(R u121 Z2532 121),Z3792⟩,⟨(R Z594 u108 108),Z1590,(R u62 Z2770 62),Z3942⟩,⟨Z808,(R u101 Z1939 101),(R (R (R Z3314 u120 120) u126 126) u127 127),Z4028⟩⟩,⟨⟨(R u36 Z161 36),(R Z1044 u5 5),(R u62 Z2348 62),Z3644⟩,⟨Z459,(R u121 Z1277 121),Z2606,Z3866⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1678 1) 37),(R u56 Z2860 56),Z3963⟩,⟨Z877,(R u56 (R u36 Z2030 36) 56),Z3382,Z4054⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1139 7),(R u63 Z2392 63),Z3707⟩,⟨Z484,(R Z1365 u28 28),(R u56 Z2654 56),Z3895⟩,⟨(R u71 Z751 71),(R Z1761 u100 100),(R u57 Z2928 57),Z3984⟩,⟨Z903,(R Z2138 u58 58),Z3441,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4126 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,Z2236,Z3524⟩,⟨(R u71 Z367 71),Z1196,(R Z2487 u108 108),Z3774⟩,⟨Z553,(R u94 Z1534 94),(R u101 Z2736 101),Z3922⟩,⟨Z790,(R u101 Z1898 101),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4011⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z999,Z2329,Z3589⟩,⟨Z444,(R u57 Z1244 57),(R Z2562 u58 58),Z3826⟩,⟨(R (R Z598 u92 92) u108 108),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2786,Z3946⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1973 7) 37),Z3322,Z4035⟩⟩,⟨⟨Z184,(R Z1073 u69 69),Z2359,Z3654⟩,⟨Z469,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2616,Z3875⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1704 65) 101),(R u56 Z2869 56),Z3967⟩,⟨Z882,(R u57 Z2070 57),Z3388,Z4059⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1161 71),(R Z2432 u127 127),Z3713⟩,⟨Z488,Z1384,(R u36 Z2663 36),Z3899⟩,⟨Z764,(R u36 Z1829 36),(R u121 Z2941 121),Z3989⟩,⟨Z907,(R Z2143 u58 58),Z3458,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,(R (R Z2166 u108 108) u122 122),Z3495⟩,⟨(R u7 Z336 7),(R u71 Z1174 71),(R Z2456 u64 64),Z3754⟩,⟨(R Z519 u43 43),(R Z1393 u123 123),Z2688,Z3904⟩,⟨Z771,(R u36 Z1843 36),(R u63 (R u57 Z3010 57) 63),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z61,(R Z4137 u60 60),Z61,Z61⟩,Z966,(R u37 Z2285 37),Z3563⟩,⟨(R u1 Z392 1),(R u56 Z1201 56),(R u57 Z2499 57),Z3782⟩,⟨(R Z569 u28 28),(R (R u94 Z1548 94) u126 126),(R u62 (R u56 Z2755 56) 62),Z3929⟩,⟨Z797,(R u37 Z1911 37),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4019⟩⟩,⟨⟨Z141,(R Z1020 u92 92),(R u62 Z2339 62),Z3615⟩,⟨Z452,(R u57 Z1253 57),Z2583,Z3831⟩,⟨(R Z649 u69 69),Z1642,(R u63 (R u56 Z2808 56) 63),Z3953⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3333,Z4043⟩⟩,⟨⟨(R Z269 u5 5),(R Z1097 u30 30),Z2373,Z3665⟩,⟨Z477,(R u94 Z1320 94),(R Z2642 u123 123),Z3880⟩,⟨(R u7 Z723 7),(R u36 Z1727 36),(R (R u56 Z2884 56) u64 64),Z3974⟩,⟨Z892,(R u121 Z2100 121),Z3427,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u107 Z2214 107),Z3508⟩,⟨(R u7 Z341 7),Z1184,(R Z2461 u64 64),Z3759⟩,⟨(R u107 Z526 107),(R u94 Z1475 94),Z2700,Z3908⟩,⟨Z775,(R u37 Z1880 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z2307 101),Z3569⟩,⟨(R u1 Z405 1),Z1213,(R u121 Z2519 121),Z3787⟩,⟨Z574,Z1580,(R u56 Z2766 56),Z3939⟩,⟨Z803,(R u101 Z1932 101),Z3309,Z4024⟩⟩,⟨⟨Z158,Z1025,Z2344,Z3619⟩,⟨Z456,(R u121 Z1271 121),(R Z2592 u122 122),Z3841⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),(R u63 Z2817 63),Z3960⟩,⟨Z869,(R u56 Z2027 56),Z3339,Z4050⟩⟩,⟨⟨(R u7 Z316 7),Z1125,(R Z2381 u126 126),Z3677⟩,⟨Z481,(R (R Z1362 u28 28) u31 31),Z2647,Z3884⟩,⟨(R u71 Z746 71),Z1755,(R u57 Z2922 57),Z3981⟩,⟨Z899,Z2117,Z3436,Z4073⟩⟩⟩,⟨⟨⟨⟨Z35,Z4121,Z35,Z35⟩,Z947,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3514⟩,⟨(R u71 Z361 71),(R u56 Z1191 56),(R Z2482 u108 108),Z3763⟩,⟨Z540,(R u94 Z1529 94),(R Z2722 u61 61),Z3918⟩,⟨Z779,(R u101 Z1892 101),(R u121 Z3150 121),Z4007⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z994 u28 28),(R u101 Z2317 101),Z3575⟩,⟨Z436,Z1235,Z2541,Z3801⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1603 u127 127),(R u62 Z2771 62),Z3943⟩,⟨Z811,Z1958,Z3317,Z4029⟩⟩,⟨⟨Z178,(R Z1046 u5 5),(R u62 Z2349 62),Z3651⟩,⟨Z460,(R u121 Z1279 121),Z2607,Z3868⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),Z3964⟩,⟨Z878,(R u56 Z2031 56),Z3384,Z4055⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1141 7),(R Z2404 u43 43),Z3708⟩,⟨Z485,(R (R Z1366 u28 28) u31 31),(R u36 Z2657 36),Z3896⟩,⟨Z758,Z1765,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3985⟩,⟨Z904,(R Z2140 u58 58),Z3443,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4127 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R u36 Z2238 36),Z3528⟩,⟨(R u71 Z368 71),(R u56 Z1197 56),Z2488,Z3775⟩,⟨Z557,(R u94 Z1537 94),(R u101 Z2746 101),Z3925⟩,⟨Z791,(R u101 Z1899 101),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4012⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1002,Z2330,Z3591⟩,⟨Z446,(R u57 Z1245 57),(R Z2563 u58 58),Z3827⟩,⟨Z602,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2798,Z3947⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1974 7) 37),Z3324,Z4036⟩⟩,⟨⟨(R Z189 u100 100),Z1076,Z2362,Z3656⟩,⟨Z470,(R (R Z1312 u28 28) u58 58),Z2619,Z3876⟩,⟨(R u7 Z710 7),Z1712,(R u56 Z2875 56),Z3969⟩,⟨Z884,(R u57 Z2074 57),Z3390,Z4060⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z1163 71),Z2435,Z3715⟩,⟨Z493,(R (R Z1389 u92 92) u123 123),(R u56 (R u36 Z2666 36) 56),Z3900⟩,⟨Z765,(R u36 Z1831 36),(R u121 Z2942 121),Z3990⟩,⟨Z908,Z2148,Z3469,Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
