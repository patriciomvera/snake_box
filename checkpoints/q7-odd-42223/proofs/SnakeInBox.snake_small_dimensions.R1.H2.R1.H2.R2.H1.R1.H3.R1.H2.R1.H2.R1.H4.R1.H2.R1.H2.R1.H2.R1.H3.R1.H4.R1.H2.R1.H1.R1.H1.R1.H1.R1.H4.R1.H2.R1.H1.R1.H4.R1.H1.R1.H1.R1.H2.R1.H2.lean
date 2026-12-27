import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 1908841) (lf 141839281831940)) (node (lf 14026940557) (lf 12752076954) (lf 3260675) (lf 14026940557)) (node (lf 2214846487) (lf 3837319124235667931144) (lf 100065759117336) (lf 2214846487)) (node (lf 6778363941) (lf 5973401673) (lf 15436636262) (lf 6778363941))) (node (node (lf 4630683653) (lf 12953460881) (lf 130857656139946) (lf 4630683653)) (node (lf 10182836929063844724740) (lf 140200686117023) (lf 3244315) (lf 10182836929063844724740)) (node (lf 1318945) (lf 1925339) (lf 10469687324) (lf 1318945)) (node (lf 3691372583) (lf 1794205) (lf 2080847) (lf 3691372583))) (node (node (lf 110511187370117) (lf 12349513906) (lf 140753462165680) (lf 110511187370117)) (node (lf 1253401) (lf 869299194036617376) (lf 3211615) (lf 1253401)) (node (lf 87046200935750735069642768) (lf 778319) (lf 100067638165556) (lf 87046200935750735069642768)) (node (lf 129204361732267) (lf 53332220182560) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 647199) (lf 9076626847213796245654) (lf 140203773386943) (lf 647199)) (node (lf 10671595675) (lf 15369576645) (lf 11543830572) (lf 10671595675)) (node (lf 1335331) (lf 15101206673) (lf 125356540198966) (lf 1335331)) (node (lf 96768634421388) (lf 127558718603460) (lf 96768634421388) (lf 96768634421388)))) (node (node (node (lf 1597573) (lf 4362477615) (lf 7047274569) (lf 1597573)) (node (lf 1204243) (lf 35738356211759) (lf 3260685) (lf 1204243)) (node (lf 4228112407) (lf 119311039013063) (lf 10201251864) (lf 4228112407)) (node (lf 55528894341157) (lf 53332287234073) (lf 123158724870216) (lf 55528894341157))) (node (node (lf 13221798021) (lf 12148170899) (lf 200117827764268) (lf 13221798021)) (node (lf 47830433718291) (lf 17114325167) (lf 3309873) (lf 47830433718291)) (node (lf 35736342749209) (lf 663629) (lf 17046929436) (lf 35736342749209)) (node (lf 819750800901554310) (lf 123159933714588) (lf 15435874390) (lf 819750800901554310))) (node (node (lf 900803497552822404) (lf 1499191) (lf 140753059315888) (lf 900803497552822404)) (node (lf 396334361072549896) (lf 9445602264933327044768) (lf 3178861) (lf 396334361072549896)) (node (lf 123705863954585) (lf 1827023) (lf 13893009460) (lf 123705863954585)) (node (lf 11745452195) (lf 9445746397715736690848) (lf 11745452195) (lf 11745452195))) (node (node (lf 1302673) (lf 101717107974297) (lf 1153061708313116862) (lf 1302673)) (node (lf 14698111123) (lf 125907840311429) (lf 1597575) (lf 14698111123)) (node (lf 11476967587) (lf 1777875) (lf 109964048269376) (lf 11476967587)) (node (lf 4228259887) (lf 127558718357668) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 4362477585) (lf 860233) (lf 1597587)) (node (lf 15944596496403) (lf 12953575607) (lf 3244303) (lf 15944596496403)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 17046896664) (lf 12819112095)) (node (lf 99517413499013) (lf 15101272217) (lf 704591) (lf 99517413499013))) (node (node (lf 1368199) (lf 1466515) (lf 17114718443) (lf 1368199)) (node (lf 47832446984211) (lf 1581121) (lf 3350935) (lf 47832446984211)) (node (lf 35736342732825) (lf 1712333) (lf 13087637548) (lf 35736342732825)) (node (lf 3288637449) (lf 1576312102153994270) (lf 17047486560) (lf 3288637449))) (node (node (lf 86321394720901) (lf 3691298838) (lf 1859795) (lf 86321394720901)) (node (lf 119309428007049) (lf 1728707) (lf 3285391) (lf 119309428007049)) (node (lf 123705863938201) (lf 53331750363153) (lf 126455917625396) (lf 123705863938201)) (node (lf 26941055082509) (lf 15772475619) (lf 26941055082509) (lf 26941055082509))) (node (node (lf 927837191354318982) (lf 101717040857240) (lf 141304358772929) (lf 927837191354318982)) (node (lf 18143888187405) (lf 56630687899719) (lf 1106006) (lf 18143888187405)) (node (lf 8338730055520019054755) (lf 51682952798278) (lf 125357211287616) (lf 8338730055520019054755)) (node (lf 7449600047) (lf 57181517430822) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 12953460911) (lf 15638241481) (lf 1409359877)) (node (lf 29139004497941) (lf 106115691372719) (lf 3178773) (lf 29139004497941)) (node (lf 14966579355) (lf 1794253) (lf 105563585773596) (lf 14966579355)) (node (lf 1026915284114751620) (lf 1827035) (lf 15301640271) (lf 1026915284114751620))) (node (node (lf 1677860873) (lf 3557064724) (lf 140203773485287) (lf 1677860873)) (node (lf 100615582834835) (lf 4362469408) (lf 3244363) (lf 100615582834835)) (node (lf 35736342700049) (lf 1679501) (lf 123156845821996) (lf 35736342700049)) (node (lf 57177826181128) (lf 1843297) (lf 57177826181128) (lf 57177826181128))) (node (node (lf 112711552966797) (lf 135802102669463) (lf 17114783975) (lf 112711552966797)) (node (lf 972878684850667656) (lf 1459208065542299652) (lf 3187075) (lf 972878684850667656)) (node (lf 123705863905425) (lf 15101206733) (lf 109963377180726) (lf 123705863905425)) (node (lf 95119232770189) (lf 1876069) (lf 95119232770189) (lf 95119232770189))) (node (node (lf 3288473609) (lf 12819194011) (lf 3187075) (lf 3288473609)) (node (lf 88521223397517) (lf 44535120453701) (lf 2080903) (lf 88521223397517)) (node (lf 6778298403) (lf 1777753) (lf 1597519) (lf 6778298403)) (node (lf 11745452199) (lf 9076870068535266394278) (lf 11745452199) (lf 11745452199))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 7047274597) (lf 1106053)) (node (lf 10805715081) (lf 11946770586) (lf 3350935) (lf 10805715081)) (node (lf 4228128799) (lf 3837319128084159971336) (lf 105563317338136) (lf 4228128799)) (node (lf 3557072901) (lf 48934106505241) (lf 2080963) (lf 3557072901))) (node (node (lf 11074084997) (lf 12282405043) (lf 827469) (lf 11074084997)) (node (lf 10182836931262867980292) (lf 12819292335) (lf 3277083) (lf 10182836931262867980292)) (node (lf 18144022470681) (lf 1053962173398220994) (lf 123155772080156) (lf 18144022470681)) (node (lf 6912598055) (lf 1843405) (lf 2080975) (lf 6912598055))) (node (node (lf 110511187435657) (lf 101167217918116) (lf 130857454665904) (lf 110511187435657)) (node (lf 18143619751945) (lf 1153027620231119024) (lf 3244383) (lf 18143619751945)) (node (lf 88521357631641) (lf 909391) (lf 105565196386356) (lf 88521357631641)) (node (lf 11611234467) (lf 15101321425) (lf 11611234467) (lf 11611234467))) (node (node (lf 647215) (lf 9076653869361651826838) (lf 1153061708850118878) (lf 647215)) (node (lf 10537361555) (lf 13490495621) (lf 12080701492) (lf 10537361555)) (node (lf 2617548835) (lf 8265082710607389065360) (lf 126456051843126) (lf 2617548835)) (node (lf 1433647) (lf 127558718603428) (lf 1433647) (lf 1433647)))) (node (node (node (lf 1204359) (lf 4362477613) (lf 860263) (lf 1204359)) (node (lf 1543675923) (lf 35738356211743) (lf 3326221) (lf 1543675923)) (node (lf 6375596055) (lf 128107668906121) (lf 123155503644696) (lf 6375596055)) (node (lf 99517413499043) (lf 6510288921) (lf 125357748158536) (lf 99517413499043))) (node (node (lf 882795696314450053) (lf 1499315) (lf 1957999) (lf 882795696314450053)) (node (lf 30238650343447) (lf 17114325151) (lf 3244351) (lf 30238650343447)) (node (lf 53328528793625) (lf 5436448781) (lf 98967589650476) (lf 53328528793625)) (node (lf 1035923583015338118) (lf 1826911) (lf 2080854) (lf 1035923583015338118))) (node (node (lf 900803498022609030) (lf 34638307581975) (lf 2023651) (lf 900803498022609030)) (node (lf 396334361072533512) (lf 1153027619828400288) (lf 3195245) (lf 396334361072533512)) (node (lf 123708011454623) (lf 1958095) (lf 12080300084) (lf 123708011454623)) (node (lf 15772016811) (lf 15504023779) (lf 15772016811) (lf 15772016811))) (node (node (lf 1433745) (lf 106115288719513) (lf 1148553160883421374) (lf 1433745)) (node (lf 981871590655615122) (lf 15369543813) (lf 13422878792) (lf 981871590655615122)) (node (lf 15235063971) (lf 1728709) (lf 13893107776) (lf 15235063971)) (node (lf 7449485359) (lf 1892455) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 1597603) (lf 11215908654132681342992) (lf 15638257893) (lf 1597603)) (node (lf 29138736029715) (lf 12953575599) (lf 3260687) (lf 29138736029715)) (node (lf 14966595743) (lf 647245) (lf 94568469331996) (lf 14966595743)) (node (lf 125906229502117) (lf 14564270233) (lf 1695830) (lf 125906229502117))) (node (node (lf 1630343) (lf 1482805) (lf 16040943791) (lf 1630343)) (node (lf 10256632915856673923090) (lf 4362584112) (lf 3227973) (lf 10256632915856673923090)) (node (lf 53328528777241) (lf 14027432077) (lf 109962706092076) (lf 53328528777241)) (node (lf 26390829498376) (lf 140202833862875) (lf 126459138850916) (lf 26390829498376))) (node (node (lf 95117487743109) (lf 34088551759894) (lf 1859763) (lf 95117487743109)) (node (lf 828750302635278472) (lf 1859779) (lf 3309935) (lf 828750302635278472)) (node (lf 106113677893777) (lf 12396576851988690042896) (lf 17047126068) (lf 106113677893777)) (node (lf 3288703013) (lf 15504007331) (lf 3288703013) (lf 3288703013))) (node (node (lf 1187857) (lf 105565532897432) (lf 17248821441) (lf 1187857)) (node (lf 17594132414484) (lf 927851487757353094) (lf 15033491552) (lf 17594132414484)) (node (lf 1351717) (lf 51682952798230) (lf 126456722931776) (lf 1351717)) (node (lf 11879702695) (lf 495453140528185382) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 128108541542600) (lf 2483101701)) (node (lf 29138736029701) (lf 106115691372703) (lf 3277077) (lf 29138736029701)) (node (lf 12819095703) (lf 1925325) (lf 13087506460) (lf 12819095703)) (node (lf 1368103) (lf 1794203) (lf 15302516836) (lf 1368103))) (node (node (lf 4899086345) (lf 3557064724) (lf 16040927409) (lf 4899086345)) (node (lf 100615985504407) (lf 141300197744825) (lf 3293515) (lf 100615985504407)) (node (lf 53328528744465) (lf 1695823) (lf 125355869110316) (lf 53328528744465)) (node (lf 57177826164744) (lf 53332622901328) (lf 57177826164744) (lf 57177826164744))) (node (node (lf 918820095555379332) (lf 7010591510958326464662) (lf 17114783927) (lf 918820095555379332)) (node (lf 972878685320454280) (lf 1459221259950268420) (lf 3219847) (lf 972878685320454280)) (node (lf 123708011454617) (lf 14027432081) (lf 13893025846) (lf 123708011454617)) (node (lf 96768634470564) (lf 57181383196708) (lf 96768634470564) (lf 96768634470564))) (node (node (lf 3288604689) (lf 12013887643) (lf 3195139) (lf 3288604689)) (node (lf 10805813403) (lf 40136939708425) (lf 85772107743256) (lf 10805813403)) (node (lf 29140078338083) (lf 53332287348809) (lf 1597526) (lf 29140078338083)) (node (lf 12819226795) (lf 8781695141208057757862) (lf 12819226795) (lf 12819226795))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 57731273498697) (lf 1204357)) (node (lf 11879587985) (lf 104465551409306) (lf 3227913) (lf 11879587985)) (node (lf 6375612447) (lf 3837319128084159954952) (lf 13087473688) (lf 6375612447)) (node (lf 6778429477) (lf 5973401625) (lf 13422420040) (lf 6778429477))) (node (node (lf 11074117765) (lf 1482931) (lf 827437) (lf 11074117765)) (node (lf 1237015) (lf 12819292319) (lf 3178785) (lf 1237015)) (node (lf 35736342749213) (lf 1679437) (lf 125354795368476) (lf 35736342749213)) (node (lf 6912663591) (lf 1843357) (lf 15033172054) (lf 6912663591))) (node (node (lf 684626317392527492) (lf 12148162724) (lf 140753461969072) (lf 684626317392527492)) (node (lf 396334361072549908) (lf 1153027620231119008) (lf 3318163) (lf 396334361072549908)) (node (lf 106113677910173) (lf 1712335) (lf 13087703092) (lf 106113677910173)) (node (lf 129204227498147) (lf 15101321377) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 1216014783430770704) (lf 9076653868811560468630) (lf 1153061708850118846) (lf 1216014783430770704)) (node (lf 14698127515) (lf 125907571875973) (lf 12214919222) (lf 14698127515)) (node (lf 23092294615075) (lf 1794259) (lf 17047142454) (lf 23092294615075)) (node (lf 3288719403) (lf 1044961022799544484) (lf 3288719403) (lf 3288719403)))) (node (node (node (lf 1335431) (lf 3288702993) (lf 7047274569) (lf 1335431)) (node (lf 10403111059) (lf 1432179870104141854) (lf 3162383) (lf 10403111059)) (node (lf 6375858207) (lf 8560262142083443769540) (lf 125354526933016) (lf 6375858207)) (node (lf 125905692565667) (lf 5973286937) (lf 126457259802696) (lf 125905692565667))) (node (node (lf 1122439) (lf 12282388643) (lf 201218077605934) (lf 1122439)) (node (lf 47830836387863) (lf 140200551833759) (lf 3277119) (lf 47830836387863)) (node (lf 53330676293663) (lf 630853) (lf 100067101294636) (lf 53330676293663)) (node (lf 3288653861) (lf 53332690001951) (lf 125359358771296) (lf 3288653861))) (node (node (lf 1155085) (lf 4161200166) (lf 2023635) (lf 1155085)) (node (lf 119309428007063) (lf 1614019) (lf 3211631) (lf 119309428007063)) (node (lf 88521223381137) (lf 1712209) (lf 123157382692916) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 15772459235) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 1302663) (lf 106115288703129) (lf 17249067233) (lf 1302663)) (node (lf 1286173) (lf 8412634141899923931268) (lf 1105999) (lf 1286173)) (node (lf 11476983971) (lf 14497235140) (lf 12885606464) (lf 11476983971)) (node (lf 4228243495) (lf 60480119693382) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 873787397950718084) (lf 106114751783085) (lf 128108608659657) (lf 873787397950718084)) (node (lf 29139004465171) (lf 12953575583) (lf 3293455) (lf 29139004465171)) (node (lf 10671579287) (lf 22146564172) (lf 98966515908636) (lf 10671579287)) (node (lf 125905692565637) (lf 123709622395033) (lf 15033172047) (lf 125905692565637))) (node (node (lf 1122313) (lf 434212) (lf 17114718439) (lf 1122313)) (node (lf 10256777031044749778962) (lf 4362584096) (lf 3162443) (lf 10256777031044749778962)) (node (lf 35736342732817) (lf 1679557) (lf 13892943916) (lf 35736342732817)) (node (lf 57177826181156) (lf 140202833862815) (lf 17047519332) (lf 57177826181156))) (node (node (lf 95118293082253) (lf 105015777091751) (lf 1728691) (lf 95118293082253)) (node (lf 972865490711134344) (lf 1613893) (lf 3342703) (lf 972865490711134344)) (node (lf 123708011454621) (lf 12396644407632502292496) (lf 105565330604086) (lf 123708011454621)) (node (lf 216197523944275980) (lf 15772442787) (lf 216197523944275980) (lf 216197523944275980))) (node (node (lf 2214731789) (lf 105565532881048) (lf 141304291655872) (lf 2214731789)) (node (lf 17594132414476) (lf 1035941177349128326) (lf 15301927012) (lf 17594132414476)) (node (lf 3020202019) (lf 48384350666774) (lf 17047224384) (lf 3020202019)) (node (lf 12819243183) (lf 131407143526567) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 1409392645) (lf 12953460909) (lf 16040943787) (lf 1409392645)) (node (lf 29139004465157) (lf 140200686117047) (lf 3227927) (lf 29139004465157)) (node (lf 14966579351) (lf 1794243) (lf 109961632350236) (lf 14966579351)) (node (lf 3691307043) (lf 14967070875) (lf 15435874383) (lf 3691307043))) (node (node (lf 4899151881) (lf 101716973740197) (lf 15638077617) (lf 4899151881)) (node (lf 711652314142883974) (lf 106115288670369) (lf 3342667) (lf 711652314142883974)) (node (lf 53330676293657) (lf 663631) (lf 126455380754476) (lf 53330676293657)) (node (lf 1400875) (lf 53332622901280) (lf 1400875) (lf 1400875))) (node (node (lf 918828892453707908) (lf 9076653869361651925158) (lf 16577781943) (lf 918828892453707908)) (node (lf 1269787) (lf 13758963909) (lf 10201653272) (lf 1269787)) (node (lf 123708011454609) (lf 15101206729) (lf 12214517814) (lf 123708011454609)) (node (lf 96768634470540) (lf 128108474425509) (lf 96768634470540) (lf 96768634470540))) (node (node (lf 5436088337) (lf 12752142506) (lf 3227907) (lf 5436088337)) (node (lf 87971467575436) (lf 44535120437257) (lf 94568200896536) (lf 87971467575436)) (node (lf 3557138469) (lf 6510288983) (lf 15033983072) (lf 3557138469)) (node (lf 16040452267) (lf 9076870068535266164902) (lf 16040452267) (lf 16040452267))))) (node (node (node (node (lf 1335429) (lf 35737416622125) (lf 7047274597) (lf 1335429)) (node (lf 7674638256168252833928) (lf 1564735) (lf 3178765) (lf 7674638256168252833928)) (node (lf 4228112411) (lf 114912455614661) (lf 109961363914776) (lf 4228112411)) (node (lf 29140078338053) (lf 6510288969) (lf 13422477384) (lf 29140078338053))) (node (node (lf 13221601413) (lf 12148170915) (lf 630829) (lf 13221601413)) (node (lf 30238247673875) (lf 17114325175) (lf 3244337) (lf 30238247673875)) (node (lf 53328528793629) (lf 5436448837) (lf 126454307012636) (lf 53328528793629)) (node (lf 127005875364007) (lf 1679517) (lf 15301640278) (lf 127005875364007))) (node (node (lf 900799099506311300) (lf 12349513892) (lf 1153052362061512880) (lf 900799099506311300)) (node (lf 396330512580509704) (lf 1153027620231053472) (lf 3342687) (lf 396330512580509704)) (node (lf 106113677910169) (lf 1695943) (lf 109963242962996) (lf 106113677910169)) (node (lf 15772000427) (lf 15101272273) (lf 15772000427) (lf 15772000427))) (node (node (lf 1187975) (lf 106115288719541) (lf 1153061708849987774) (lf 1187975)) (node (lf 10671579283) (lf 15369609413) (lf 12886007872) (lf 10671579283)) (node (lf 11208532131) (lf 1728659) (lf 13087801408) (lf 11208532131)) (node (lf 3288719399) (lf 125909249589412) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 860261) (lf 1335443)) (node (lf 945853788618670227) (lf 1432179319744348190) (lf 3211535) (lf 945853788618670227)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 126454038577176) (lf 10805829787)) (node (lf 125906229436579) (lf 15101272265) (lf 17047289928) (lf 125906229436579))) (node (node (lf 1237127) (lf 1466531) (lf 16040943847) (lf 1237127)) (node (lf 47832447000599) (lf 9371810785588483047582) (lf 3326271) (lf 47832447000599)) (node (lf 18143888220177) (lf 630797) (lf 105564659515436) (lf 18143888220177)) (node (lf 7046832167) (lf 1576312652513787934) (lf 126458870415456) (lf 7046832167))) (node (node (lf 9887797121270329483268) (lf 4161200150) (lf 2023603) (lf 9887797121270329483268)) (node (lf 119309428072601) (lf 1630403) (lf 3244399) (lf 119309428072601)) (node (lf 106113677893785) (lf 53331750395977) (lf 125356405981236) (lf 106113677893785)) (node (lf 1417261) (lf 15369789603) (lf 1417261) (lf 1417261))) (node (node (lf 1433759) (lf 105565532897460) (lf 17249067201) (lf 1433759)) (node (lf 18143888236565) (lf 1630279) (lf 1695879) (lf 18143888236565)) (node (lf 15235113123) (lf 52232641372183) (lf 123158187999296) (lf 15235113123)) (node (lf 7449468967) (lf 60480119693350) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 11879702701) (lf 15638257865) (lf 1089541)) (node (lf 15944596496389) (lf 17114341567) (lf 3326223) (lf 15944596496389)) (node (lf 12819095707) (lf 1679555) (lf 100066027552796) (lf 12819095707)) (node (lf 125906229436549) (lf 123159866572952) (lf 15034081376) (lf 125906229436549))) (node (node (lf 1677795333) (lf 434196) (lf 17114718383) (lf 1677795333)) (node (lf 87421443301523) (lf 35738289045536) (lf 3195211) (lf 87421443301523)) (node (lf 53330676293661) (lf 13758931085) (lf 11543429164) (lf 53330676293661)) (node (lf 57177155076104) (lf 1008928926708908190) (lf 17047535718) (lf 57177155076104))) (node (node (lf 95118293049477) (lf 105015777091735) (lf 135255098540210) (lf 95118293049477)) (node (lf 972878685320454294) (lf 55530236715013) (lf 3252619) (lf 972878685320454294)) (node (lf 106113677861009) (lf 14027432137) (lf 13087719478) (lf 106113677861009)) (node (lf 97318390292645) (lf 8634112179769926238370) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 2214731785) (lf 12819259547) (lf 3162371) (lf 2214731785)) (node (lf 15944663597068) (lf 1646665) (lf 15436144742) (lf 15944663597068)) (node (lf 3557072931) (lf 423386749323493398) (lf 13423370312) (lf 3557072931)) (node (lf 16040468655) (lf 9076870068535266394310) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 15772442795) (lf 2483200005)) (node (lf 10182728842672787832836) (lf 140200686117039) (lf 3277079) (lf 10182728842672787832836)) (node (lf 14966841503) (lf 1925315) (lf 13892812828) (lf 14966841503)) (node (lf 6912532515) (lf 1843419) (lf 15436734566) (lf 6912532515))) (node (node (lf 9740205143287027277828) (lf 101167217918116) (lf 140753462165712) (lf 9740205143287027277828)) (node (lf 819742003734659206) (lf 141300197630113) (lf 3178833) (lf 819742003734659206)) (node (lf 53330676293649) (lf 647239) (lf 17047060524) (lf 53330676293649)) (node (lf 11745468587) (lf 436900846807679008) (lf 11745468587) (lf 11745468587))) (node (node (lf 647185) (lf 9076653869361651925142) (lf 141304358953151) (lf 647185)) (node (lf 155033153003538) (lf 125907840344261) (lf 10470088732) (lf 155033153003538)) (node (lf 8265006124671624773776) (lf 14027399313) (lf 123157516910646) (lf 8265006124671624773776)) (node (lf 95119165653132) (lf 128108474179749) (lf 95119165653132) (lf 95119165653132))) (node (node (lf 5436219409) (lf 12752142490) (lf 3252619) (lf 5436219409)) (node (lf 1302559) (lf 3837319128084159971396) (lf 98966247473176) (lf 1302559)) (node (lf 3020201989) (lf 53332287348761) (lf 15302418532) (lf 3020201989)) (node (lf 12819226791) (lf 9076870067985174806694) (lf 12819226791) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e61be838b0a11 0x16ee2d283810b11 0x16f61be83870b0d 0x6941f745bb8b76) (w 0xc7e18f80148b7f 0x12e22e0c2050565 0x418a847d09ae 0x423f847c8b87)) (q (w 0x11ec26d848e88fb 0xf5a23fc00100ca 0x3c0cc416b82d6 0x4dc15a4199800a) (w 0x171e09e82b48b8b 0xf8a2e4c1850469 0x69412645cb8326 0x52c0ae80708b9b))) (q (q (w 0x6260c482348b9f 0x8d22e8c17d0469 0x120c24b45d382e6 0x1540f0448380ca) (w 0x175601a80c8892f 0xae22ebc3850b0d 0x1340f045d98262 0x176e1148240809b)) (q (w 0x12da2eec3210751 0x19418a848f09b6 0x178608c80ea8bbf 0xf6a2f1c367011d) (w 0x11441b645e58806 0x17a60ad80d48bcf 0x1c22f5c227047d 0x7d60fa85ed8222)))) (q (q (q (w 0x1c2131c44f04c5 0x116c2324295852a 0x15c22f8c29d0bdf 0xdb22f9c5730bca) (w 0x62c12245f586ce 0x17e61e583e08bef 0x97a2fdc1c303b5 0xa8403845fd8522)) (q (w 0xe4c06a45ff853e 0x180e153825e8c03 0x9fa14ac2930529 0xa0a302c0e1054a) (w 0xaac03846078386 0xa8c13e46098552 0x12de25b83148c17 0xf82306c0e30bc5))) (q (q (w 0x6fc305460f85c2 0x182c30280708c17 0x11e425a83148c0b 0x2140fb807088f3) (w 0x18461b083c883ef 0x1c2309c35f00e1 0xf8230ac2210432 0x10541f24617879a)) (q (w 0x126230cc3cb05c2 0x404f847709b2 0x124c26884ac813f 0xa3e032828f095b) (w 0x3aa30dc225047d 0xa4413f461d8736 0x10340db461f8456 0x6940da4621834a))))) (q (q (q (q (w 0xe340634623880e 0x5fc0dd4625807a 0x189e01e80ca82ff 0xa1c12e46298266) (w 0x18b609882b48c57 0xf8a25cc4b90629 0x64c122462f8826 0x18ce09b82b88c63)) (q (w 0xae231ac2d50601 0x123c03246378416 0xe261c48628891f 0x18a610d821500e1) (w 0x93a31cc2f107e1 0x61411c424f815e 0x2ac053847e8c77 0x90c22a836c8c7b))) (q (q (w 0xdb422a82448c7f 0x97c0ff85ec8c83 0xd4418145ed84c2 0x191611282448c87) (w 0xfda25ec4bd0629 0x1212323c459086a 0x4841e0448589ae 0x12ce26b84b28c93)) (q (w 0x11de26c84770001 0x191a0e6c41d0399 0x10641f0464b8796 0xa6c14c80708c9b) (w 0x194605c80d28c9f 0x173c2ff843708d1 0x1112329c3c502ba 0x48416346558862)))) (q (q (q (w 0x105c21a84468caf 0x196e14b82c68cb3 0x9fa32ec05501f9 0x61429d465f8736) (w 0x198e21a84648cc3 0xdd2332c2710581 0x134424946678496 0xa3425680648927)) (q (w 0x19a62158440895b 0x129624684d90949 0x1920b2c19d02c9 0x73423244a5894a) (w 0xa0413f844f045e 0x864237861501c2 0xa5c234466b852e 0x19be335865a8cdb))) (q (q (w 0x9f2338c3310889 0x19d61158673838e 0x9f233bc33903b9 0x85c03846798386) (w 0x13242144217843e 0x12d618a84b509b2 0x7d20b8c3cf02e1 0x7140ed4085810a)) (q (w 0x7d60d281b6838b 0x11aa23dc47b0001 0x11bc32d44c988b6 0x124e24980648cf7) (w 0x19f614e846f0591 0x1220e6c1fd0399 0xb3c1794049805a 0xbd616782f485e7)))))) (q (q (q (q (q (w 0xf5a1dbc349076d 0xb4c0b543d785a6 0xbb616682ec82d7 0x6aa0d4c0310351) (w 0xbc05f41ab8062 0x2f601780bc817f 0x12a1b1c34506c5 0xb4022404b805a)) (q (w 0x11e0168046808b 0x13220fbc34b03ed 0xcf41aa44c9854e 0xebe1a083ae86ab) (w 0xd4a1d8c3410761 0xd0c2164353867a 0x182e115860a885b 0x9fa33dc21d0cf5))) (q (q (w 0x11cc329467f8456 0x19ae10e866a8ca7 0x19ba302c22b0c09 0x1204000466f8cf6) (w 0x120624880648003 0x192246c48d00c9 0x12ec18a4065892a 0x123626c848c862b)) (q (w 0x11ea248c4db0995 0x136c25b447b89b6 0x127626b849c892b 0x2244c4d10911) (w 0x1314032400189a2 0xc56262831480cb 0x12ba245c4b10915 0xb4c00a44af8962)))) (q (q (q (w 0xb36166801485a7 0x5218bc3170029 0xb3c00a42d185a2 0xc7618e8014859f) (w 0x52258c5790029 0x14c400a44b78aee 0x13162c180148977 0x52265c57f0029)) (q (w 0x160400a44d18a36 0x13662bd801489af 0x5226dc5450029 0x155c00a451b8ace) (w 0x141628280148a63 0xc8a00ac57d0029 0x2419140118022 0x4e00983228013))) (q (q (w 0xbca191c4e90645 0xd1c17a42f3868e 0xb3e01982ce85eb 0xc8a258c4ed0961) (w 0x13ac25b432389de 0x12ee27084ba896f 0x132a262c4f90989 0x137c26844cb89ea)) (q (w 0x135e27b84d689a3 0x136a26cc4f109b1 0x139c28d44db89c6 0x13a6272853089bf) (w 0x52276c4dd0a09 0x11bc337401589e6 0x71c00884de89df 0x71c004856b0386))))) (q (q (q (q (w 0x9c02d44f38ad6 0x16e074831c804f 0x3a61fd844b07f9 0xa0a1fdc1850a49) (w 0x3841404505845e 0x23a28dc29500e2 0x8c41b380b701ce 0x2de11885e2811f)) (q (w 0x146a298c44f04fd 0x9f228dc2150436 0xdb22a2c22b054e 0xac228804b0616) (w 0x12e17583e907ce 0x155e118822f0639 0x159e11582a70509 0x141a2bbc3cd08ad))) (q (q (w 0x16222bcc38b070e 0x15ee2bc850b071a 0x15f61c0838d0a11 0x15f62be85d70a0d) (w 0x15fe288838d0b1d 0x16aa2c0c37d0b25 0x13622c1c5b106fa 0x165a2ebc4ed070a)) (q (w 0x38c13f45818b02 0x19cc008466f8462 0x70c0d5467b8462 0x96c12f845d04fa) (w 0x85431480bb0456 0x856148826b0582 0x3ca160c40f0b59 0x10e41fb4681826e)))) (q (q (q (w 0x5d40db468388b2 0x442684175833a 0x82c15946858026 0x4400984ba8d0f) (w 0x89c0c5823e8d13 0x4400484de8d17 0x2426d468d8026 0x1a22347c0130022)) (q (w 0x101c1f846898012 0x7fc0d54691834a 0x2400884e88d27 0x148a34ac55b0026) (w 0x90a34bc13d0262 0x88c0dd869982e6 0x1a3e2a4868e8d37 0xd4e1a98479097d))) (q (q (w 0x198223cc17d0475 0x24342466182fa 0x1a362b5868c8d0b 0x105616f841507c1) (w 0xfba16fc2df0c99 0xa6c30a464d8336 0x1a7e0c882468d3b 0xcf619e8341077d)) (q (w 0x1a8616882d308ad 0x914123822304e5 0x88c13382408d47 0x1a9e01e81b68d4b) (w 0x1aa629c81930b59 0x6e0da801b0371 0x8fa355c1090189 0xae2356c22304ce))))))) (q (q (q (q (q (q (w 0x8340dd46af827a 0x1ac610585d8841b 0xad2062c1330189 0x15c01546b38252) (w 0x1ade1e783e68d6b 0x5fa35cc1390901 0x1a74162417f806e 0x32234ec2670596)) (q (w 0x16d2055c12b0156 0xae2095c5ad08da 0x84a09cc2110272 0x82c35744a98952) (w 0x1af612581b88d77 0x177a2e5c3cb0b95 0xc1c21f46bf8b2a 0x1b0e0c983e88d83))) (q (q (w 0xb1a362c21d0595 0xd6c22246c7843a 0x2a423f46c9843e 0x9a413046cb815a) (w 0x25c06546cd8446 0x66c3154037806e 0x17f611585fc8c57 0x2d233cc22f0cf1)) (q (w 0x9340008109093e 0x4b415a400184a2 0xe4c1b640b58516 0x1b4619485de8d9f) (w 0xfb215bc13d056d 0x2641c446d385e2 0x1b56171836c8713 0x91236bc3d108ad)))) (q (q (q (w 0x22c05946d982e6 0x1b6e09983bc8167 0x11ec36ec093046d 0xeb42ef46df891e) (w 0x1b8e08e80be8dc3 0x844372c13f0571 0xa2409f85de8dcf 0x1ba615982b9016a)) (q (w 0x1bae12681ad0469 0xaca226c44d06d9 0x1af406446eb8dd6 0x1bb605780c88d7b) (w 0xff41e981ff0351 0xff621a86630c8e 0xe0c323c2f106e9 0x67423f46ef815e))) (q (q (w 0x13041d7419d8342 0x118c08f846488ff 0x1ba2378c43508b2 0x104c32546f3884e) (w 0x196437886128c97 0x1bd60a280708c27 0x1bde21783d107f1 0x172a37ac1530de9)) (q (w 0x25411b45cb8826 0x7ac0f383ee8df3 0x1fc086848083d7 0x1bee0f483c1077a) (w 0x8da37ec10d077d 0xb8c32046ff8132 0x1c0e13682408e03 0x96a2f5c18f0bd5))))) (q (q (q (q (w 0x147c342425b84c6 0x147e112827e84c7 0x2f2342c3b308cd 0x10dc23240bd822a) (w 0xa441614115853e 0x1c1e0e6846a8e0b 0x159c05ec08d0179 0x1c2609983c08acf)) (q (w 0x986017803104c1 0xbb61b6833505d9 0x1194231811f076d 0x14602880fc866b) (w 0xc12385c2a708c9 0x101431c470d86a2 0xd4409f83c0880b 0xbce01982f286a3))) (q (q (w 0x18e6148822b04b9 0x3aa387c44b07c5 0x75c13f808701f6 0x3ae02980050046) (w 0x168c00980110989 0xcbe19780f48e23 0x316057837f0189 0xa0a1bfc2e106d9)) (q (w 0x20c0234713838e 0x1c5e21683ee8e2b 0x1c4238cc16d0355 0x1082388c5a30012) (w 0x112c0fd82038406 0xbd601982f483f7 0x1a22013c337004d 0xf4434143378a6a)))) (q (q (q (w 0x10561e584148d07 0x452317c3cb0c5d 0x1164331411588de 0x98613085ec8cc7) (w 0xff22f6c5a10bbd 0xd0437043fd88b2 0x1b8619e86fa8d13 0x1bee17083930bcd)) (q (w 0x10bc210471b8c1e 0x694128471d838e 0x50625281408e3f 0x11f2252c26b04bd) (w 0x11a2390c18302ee 0x39413f4723876e 0xe9c1d086948e4b 0x1ca623785648e4f))) (q (q (w 0x13942ad84ef0ac9 0xb1411085fe8e57 0xa7c39145ff8596 0x51437a85650866) (w 0xe84272855b0e56 0x1c8e39483a50e4e 0x72e14981cb04f9 0x322393c06509a5)) (q (w 0x4ee09d87298072 0x11bc395c43108d1 0x1cbe0c782448e5b 0xa02398c2250481) (w 0xa5c13e42938526 0x3942ab86068e67 0x177618d85dc8c0f 0xaba01dc03b0c85)))))) (q (q (q (q (q (w 0x141408b86050406 0x4c14a860907aa 0x1c303805900aa 0x772101c1c3001a) (w 0x80c00682af842e 0x70c13e8283022e 0x6142a84117845e 0xd2c33642038b66)) (q (w 0xa1c15943d58692 0x181e143846a8a0b 0x942321c20f0bbd 0x13242d1466d8116) (w 0xf52264c3490696 0x6140db43d588de 0x1cde23785a28e6b 0x8ea11fc223047d))) (q (q (w 0x89438147398136 0x15ac1ea85a28e77 0x1cf60d2825287ab 0x177c32584230b35) (w 0x173409f82090b3e 0xd1c19d82b50566 0x4fc2414347816a 0xdbc26a83bd0e7f)) (q (w 0xcec12883f10e2e 0x11a4102850486df 0xd241a5846d088a 0x191226ac5a3068a) (w 0x6941b745058326 0x11642cf85930b02 0xd1c143828908d6 0x13242d1855b016a)))) (q (q (q (w 0x13542cb83490696 0xa1c2e343478802 0xd1e1a383d486df 0x12021eac20f0dc9) (w 0x177a26ac03f090a 0x68c0dc458180fe 0x88c13482408b27 0xd241a586068dcb)) (q (w 0x166c0b9870e8693 0xacc1a485c9046a 0x102c36c81b48b37 0x113c22c859f034a) (w 0x15aa2cfc55b040a 0x167c1a4821d0b82 0x15ac23a859b0a92 0x10fc2648205043a))) (q (q (w 0xd1c1a2834b0886 0x81419d86f28693 0x15aa19dc5350b2e 0x156c1a4833b0e6e) (w 0xd1c21f84430992 0x90a19dc34b068a 0x168a1a4c22304d2 0xd1c21f833b08da)) (q (w 0x6a219dc34b068a 0xd9c168434582da 0xdc21a3c18f032e 0x13407a434b85e2) (w 0x13260418044809b 0x1a8229ac3d10e39 0x197c00880090646 0xba41f445498676))))) (q (q (q (q (w 0xf2c30742e9832a 0x1c619d80708ab7 0x181214ac33b0529 0xcec2e7456b8676) (w 0x166e19d86148b2f 0x85a130c33b04c1 0xcec27742178676 0x167e19d865289df)) (q (w 0x18222d1c33b0cd5 0xcec04245c18676 0x173e19d864e810b 0x4a10ac33b0429) (w 0xcec28d40138676 0x181619d86288a37 0x42303c33b0cf5 0xcec00440118676))) (q (q (w 0x182619d869c8013 0x184a30ac33b0de9 0xcec08b46138676 0x17fe19d85fe822f) (w 0xad2157c33b055d 0xdac1f3433b8dc2 0x954074462988a2 0xfe212ac663086a)) (q (w 0xd34224464f886a 0x59c0d44653840a 0x198e05e827e8353 0x322335c2870569) (w 0xe64231467b8212 0x1bce0b983e68d3b 0x12da37ac22b08ad 0x105c21f47178026)))) (q (q (q (w 0x8ac301471d886a 0x1cde00484d68c07 0xb323a0c0110026 0xc8c3a1c0110026) (w 0x162a173c2eb05ce 0x523a2c411081e 0x1d1e00880090026 0x24008801309b1)) (q (w 0x1d2e33582648e93 0x9921f2c2e707c9 0x1c2a3a6c2a70456 0xf441ff474f8856) (w 0x10c03847518872 0x1d562bb82e68ea7 0x132a3abc3a105cd 0x1d6600480110026))) (q (q (w 0x13b23adc14d00e1 0x51c038475d8022 0x6541f3475f82ae 0x884224476185d6) (w 0x24009875c8ec7 0x1c8e39185168ebb 0x11740d382a304c9 0x8ac05c860c834f)) (q (w 0x34c01180468547 0x1c42023c0690222 0xe9c1d083690dae 0x18da1b4c22b08ba) (w 0x824147460d826e 0x18cc15a810d06a2 0x163c2948137077a 0x9241b483790b42)))))))) (q (q (q (q (q (q (q (w 0x2ce059823686a3 0x8d21a8c39306a1 0x4d424043698e42 0xd442d84765824a) (w 0x11c12143518aea 0x49409a8482808f 0x523b3c637097a 0x1dae0c587698322)) (q (w 0x99413e81f90355 0x9940b6827c8edb 0x38c32e807082db 0xb43a9465d8016) (w 0x1dbe178851c8ea7 0x5b43b647718a4e 0x4fc0d1828e82db 0x5f431b81b5025a))) (q (q (w 0x4fe205820b0d0e 0x3f23b6c0770281 0x7c41f947738286 0x8240d182b30eeb) (w 0xeb4059849f0926 0xbc41b883750076 0x16ac20583930b1e 0x92406085a10b6e)) (q (w 0x2ca1a8c37906a2 0xd442a9449d893a 0x1be41b4833a86a3 0x14a419dc1370c66) (w 0x15d41a885b08eef 0x1c660fc871886a3 0x1de6115827d04ba 0xd423bdc21703c1)))) (q (q (q (w 0x1a4c36643518dca 0x65c0c780148d27 0x1d6e0a1875a8d9b 0x58e04f816307e1) (w 0x1a823bec08b06e9 0x4dc335477f82ce 0x5b6115816c8cd7 0xefa3c0c2110901)) (q (w 0x106438d478380fe 0x35c04182608f0b 0x1064186408381b2 0x1be41b4426185c2) (w 0xda60708772861b 0x1ad23b9c02d01b1 0x1c2172c2e5032a 0x50c0a6849303c6))) (q (q (w 0x29405980d5093e 0x3041b88375075a 0x16c42d084f906a2 0x4241bb40b38492) (w 0xc341048481075a 0x14a409b82b9056a 0x16ac178803b0166 0x102c2d0858f070e)) (q (w 0x2ce2ba85b10b6e 0xdb41b3811705a1 0x13e417082e503c7 0x127e2e485b485cb) (w 0x4fc29f835105ca 0x15d42d885a10b6e 0x1b82059c0b30492 0x2cc3bb42e5861a))))) (q (q (q (q (w 0x8d2059c5750b62 0xdd4045802102c6 0x102c06080ed046e 0x102c17883010eee) (w 0x78a0b1c5750b62 0xd4424f84f905c2 0x16842db813f0a7e 0x1ddc12485750b62)) (q (w 0xd40b1858f0082 0x16dc2c185ab0166 0x115a020c5750b62 0x5cc11583e706d6) (w 0x127c22e83cb046a 0x10637285530082 0x2ce176802906d9 0x1e0a09fc19709d1))) (q (q (w 0x63c09f416380f6 0x78e096873e827f 0x9321a8c1a50809 0x64412241ef83de) (w 0x10160c585fa86d7 0x8c407187130021 0xdee1bd834a8b07 0x8d22fdc7690489)) (q (w 0x61c04f46b582f6 0x100c1f6473f82f6 0x7fe0ff827c8ed3 0x27419581d1009d) (w 0x121c06f80f301ea 0x8d4249848d0946 0x1e02079c3c100fe 0x123a0e8c2b9061a)))) (q (q (q (w 0x5ee0bd847b07aa 0x1904195c34706d9 0xcac30c434785c2 0x65c123432b85c2) (w 0x8242f643d5898a 0x69431785b688f7 0x120423e808b04a2 0xa240b981770306)) (q (w 0x1b9c37580b5046a 0x127c2d885a1046e 0x2d432186e8890f 0x10424385648927) (w 0x81c24944878aea 0x17b621384a38dd2 0x16c42d085050a7e 0x1ba4373847a8c33))) (q (q (w 0x19062d080b50846 0x15942d886190b6a 0x15d424385530082 0x11ee108847a8083) (w 0x87e2b5821f092d 0x12d2243c7250e8d 0xfba24bc18502fa 0x155c13f461983da)) (q (w 0x8a425d455781ca 0xf420881ba8eef 0x1e0e0ca877a8f03 0x6e2321c2070c85) (w 0x4a435c4787807a 0x1e260c886448d73 0x1c5a3c5c2050881 0xae238bc0110012)))))) (q (q (q (q (q (w 0x7e41a2478d826a 0xd1611385f683f3 0x180a2fbc4590ea1 0x116c3a6460388b6) (w 0x69e11581a68e9b 0x1bd22adc4130ab5 0xe4c36a46f588b6 0x17fe23785fe8ea3)) (q (w 0x1e0a2dfc4070b7d 0x46c02347838006 0x3ae03480ea808f 0x3aa079c1e901e5) (w 0x61c0bd40eb8632 0x5ee3a9830e8237 0x1d4e00480130d41 0x107e20f816f07ad))) (q (q (w 0x160a3c7c1970485 0xb323c8c3a70742 0x8443c640298052 0x1e4e1e683e28f1b) (w 0x1e5611a86dd0e41 0xd5624684bf06a9 0x135a246c4270979 0x12fe29e81170b06)) (q (w 0x1e5e005800309d9 0x8ea35ac6b508f9 0x15c0ef4187830e 0x17861ce85e08f33) (w 0x1aaa3cdc5910bbd 0x10d423546ab8206 0x4641ce83b68f3b 0xc8c00887528f3f)))) (q (q (q (w 0x1e8e1d583bc8f43 0x9723d2c2730481 0x1e5424047a7854e 0x1eae21887a08f53) (w 0x15ae27b856b0a79 0x1cf2075c0eb043d 0xe843a3421f815e 0x1dc41bb47ad874e)) (q (w 0x1dc617383e086ef 0x14823abc75706d9 0x4341de437786ee 0x81c2e3828f027a) (w 0xe2c09e82b9041e 0xa2410382b28f5f 0x5bc2f08284840f 0xa2c359416f801e))) (q (q (w 0xd0c393842c850b 0x19ee081867a8d67 0xfc6178840907e1 0x1c9e0ac875f0081) (w 0x1eaa06dc39101b5 0x1eae1d0846b074e 0xe841d283b7054e 0x1dfa3d8c22308b6)) (q (w 0x3f42f18265004a 0x1eac0898119023a 0x116c3d8806d055a 0xb42012c223048a) (w 0xffa08ec197031e 0xbc3b9477f886a 0x1dfe22c877e8ee7 0xcf4194810d0b01))))) (q (q (q (q (w 0x1abc0f486db0782 0xf022c0c13d0716 0xef4086833d0da2 0x193a19ec13d0716) (w 0x6fc149464f88b2 0x146c0ee42938c2a 0xed4396451b838e 0x1cb6081876c8da3)) (q (w 0x111a3d3c45b0f4d 0x5cc322444786be 0x176c2f584de8f57 0xdac3c884de8f63) (w 0x1e1a3d9c225068a 0x10942b84787881a 0x1c2e21a870a8f6b 0x1d0a3dbc5e10501))) (q (q (w 0xa5216ec2e305ba 0x55e16582c302ae 0x160c279879909bd 0x116c3a742e3822e) (w 0x1d0e2e8852e89e7 0x1ce23a7c1770469 0xe8417147398306 0xb8e3a185d3074e)) (q (w 0x17ca3a1c4590dad 0xfc42b445f38db2 0x15cc0d285f305c2 0xb5434682250e86) (w 0x15541b683a70742 0x15b41718543004a 0x1e660d283f08be7 0x17dc3dcc1f90841)))) (q (q (q (w 0x10e634683d10872 0x1e642b983a70742 0x17cc1c9856905e6 0x15b402080250aaa) (w 0x17ce17185430772 0x1e642b983a70871 0x15541b2856905e6 0x150c1dc8041004a)) (q (w 0x10e62f9856d05c6 0x11541a2836b09bd 0x4741f3436b86ce 0x114427384250ae2) (w 0x17cc1b5852f06ce 0x1ed23ddc2e30a86 0xdac29787bb05c2 0xb8c2a185f30872))) (q (q (w 0x9cc012857486d7 0x1ed435181970f62 0xdae171854306d6 0x14ba21cc4190c1d) (w 0xb8c2a1836b0f66 0xdae1c285a885c7 0x80e2a882030469 0xd140c8860709ad)) (q (w 0xe7c15a8645050e 0x158a2f9c2030746 0x143c05a860f8dca 0x7a42c085510bbe) (w 0x1e3415c82b5061a 0x17cc2d784230972 0x183a2f9c5b30b3a 0x167421185df0512))))))) (q (q (q (q (q (q (w 0x4d409282030566 0x17cc098850f0b66 0x82421185de8407 0x49410185b30b3a) (w 0x14f209ac5f3026a 0x4d62d98135084a 0x6ec08181ed0ed9 0x1cda101c2b3036a)) (q (w 0x8ac33a866f0e4a 0x135a2f9c117054e 0x97a307c1910316 0x88c00780b90d26) (w 0x16042e2469384d2 0x8fc134850f0b03 0x135a11fc0250a4e 0x65c0c7850f0d26))) (q (q (w 0x149c11f81350b02 0x16dc22d8573004a 0xdb41cf82e6847f 0x80433847378aee) (w 0x9940b087410356 0x11b405286cb0d0a 0x3241028209050e 0xdc01e82b9056a)) (q (w 0x143c2c685a90262 0x1cdc1bc8391071e 0x1e3422d859d0aee 0xf9c21882e682c3) (w 0xad4143846d08ca 0x90c134850f0262 0x11441b28367023a 0x16bc11184f702c2)))) (q (q (q (w 0x94293845b047e 0x149c09a85730b6e 0x1a942db8573004a 0x80610c82c282c3) (w 0x1ca211fc2970b6d 0xa1c1274577825e 0x1b441d187408ce3 0x165c163859b0cbe)) (q (w 0x16a4338847309ee 0x158c398826d0a1e 0x165e11285b702c2 0x165c10c859f058d) (w 0x16a4338847309ee 0x158c398826d0a1e 0x1cca10cc5b702c2 0x6741284597844a))) (q (q (w 0x3141d685770122 0xdc2ce85a9015e 0xe2c29386db0266 0x9b428782190b5e) (w 0x3160b085630e62 0xd3421e8657077d 0x7f43d18468877f 0x1ccc14b81210c2a)) (q (w 0xefa0fec22509de 0x7f42db43bf8756 0x16bc1c584f7018a 0x1cc4136850f0432) (w 0x11141df8468818b 0xb1c30a84370882 0x86623785b683fb 0x8a42f140c5818a))))) (q (q (q (q (w 0xaa43ad865c877f 0x4d404785270cde 0x104322860f0326 0x1e94062857309ee) (w 0xee40628161044a 0x15cc2ce85ec887b 0x14f40b08563018a 0x81c3b3443d887a)) (q (w 0x158c2ce8577884e 0x4d4282853d02c2 0x1e92062c0c50ae6 0xe942d74135844a) (w 0x314293843d02c3 0x13dc1b4877a818b 0x12fc2e08556887b 0x13dc02b805500b2))) (q (q (w 0x174c21e40598a7a 0x3142a8853d00b2 0x31411a8550887b 0x12fe062855102fa) (w 0x1640f0443d887a 0x5cc049811b0a7a 0x8d411b8289040a 0x10f428785c70d5e)) (q (w 0x3142a880b50b3a 0x3ce37c80f28237 0x3cc2abc37d0b51 0x3142a88527026e) (w 0x149c31985c50b3a 0x3ce2db80b50236 0x171409b855705c9 0x149c06285510c66)))) (q (q (q (w 0x3ac26b411b887a 0x45c03482af06b6 0x15ac02c87910be6 0x1ebc11584f70a7a) (w 0x143c2db85630b3a 0xad404c82870a4e 0x46c287813d046e 0x3cc06285510b6e)) (q (w 0x196c194864880b3 0x14f410e85b70972 0x16741c3830d0ba2 0x1642b980c50aa2) (w 0x16410c857280d3 0x1bfc287406980d2 0x1a43c2858c81d7 0x16cc062855101d6))) (q (q (w 0x11bc2d181fc80d3 0x15cc27b85b7047e 0x26c0c340eb80b2 0x149c1c580ea81e7) (w 0x16da075c50f00d2 0x15cc0a784f709de 0x1a429380eb00b2 0x6fc07c81dc80b3)) (q (w 0x1542034c6150526 0x16602c80c50b92 0xa52075c0990c75 0x46e16282cb0442) (w 0x54c30a82950401 0x1dc18141878236 0x11cc27b818683fb 0x149a0c3c0590b5e)))))) (q (q (q (q (q (w 0x154428781870dfe 0xdac0654187818a 0x4c411d82b90362 0x3142a8850f0132) (w 0x58602c81608197 0x61c2b980cb0a4e 0x61e04c84788197 0x1d0421885f104e1)) (q (w 0x32c06283a3073e 0x16dc02c85af08e6 0x31606280cb04ea 0x16da065c1590c21) (w 0x32c27b82018b82 0x1642d780c50722 0x1d0439585b6818b 0x1642d780c5073e))) (q (q (w 0x181c0e387b6818b 0x1642d7839f0e82 0x13dc1b082010197 0x80606280590b5e) (w 0xe7c3a086550b6d 0x16bc27b811f042e 0x31410080cb00b2 0x16bc23685b6818b)) (q (w 0x16ba062c0c500b2 0x16606280590746 0x16602c84bf0a79 0x3c11785e104fd) (w 0xa0411885e0818b 0x119c06281cd04fa 0x58402c40c588ca 0xc43a684f880b3)))) (q (q (q (w 0x17a2065c4e5005e 0x47e1bc802d005e 0x9240b0c26f0ee5 0x47e08f80cb06f2) (w 0xa1c112861d04fd 0x137c090806d056a 0x3540a8877304da 0xb40178379023e)) (q (w 0x175c001800b001a 0x47e00680030016 0x47c00a837d09e1 0x47e00680030016) (w 0x1dcc124814f04dd 0x32c016802f01aa 0xeb406f804c8403 0xc3425d84a1077a))) (q (q (w 0x57c37c82bd0ba2 0x8d40b9820109a2 0x2c00a806d00ce 0x138c278800d0006) (w 0x3540908773023e 0x1382026c02d005e 0x89438940df8c6e 0xe8407d80df0646)) (q (w 0x48426f815f074e 0x1343b980d504da 0x34001802f0016 0x1360368067005a) (w 0x1b42358399076d 0x93c143843508b2 0x1343cb84c50196 0x19e00680030016))))) (q (q (q (q (w 0x32c06fc0af0e3d 0x1e5c03380590403 0x136278800d009a 0x19e00682010f2d) (w 0x19c27b84590f39 0xdcc1d584c5050e 0x32c08f8797015e 0x93c00680030016)) (q (w 0x19e00680cb0f2e 0x13c20fac03d03e9 0x80639d806780ce 0x8661d083a70645) (w 0x134430e866b04fd 0x13dc2fb82250432 0x1b401980310f32 0x134278839309d6))) (q (q (w 0x5426f80670082 0x80400680030016 0x192c27a40318196 0xcc3cc85c909ee) (w 0x34001800b098a 0x13c41c984eb0196 0xc4271804d00ce 0x56c13680da8063)) (q (w 0x2bc08f83728067 0xb401880330f2e 0x13627880cb001a 0xebc14684af098d) (w 0x93c128810d03da 0xcc3cb80af0772 0x32c006802d0062 0xce273804d09e2)))) (q (q (q (w 0xac406582490f49 0x13601982250182 0x19e036800b0c39 0x1c4c1cf83a30645) (w 0x48431b84bb044a 0x2c00680030066 0xbc06a815100ce 0x13426e8391005a)) (q (w 0xe442f440338062 0xb4017809909ba 0xb41d284d0805b 0xc401984e3046e) (w 0x139c001800b001a 0xbe13882c4805b 0xe4412482b102c1 0x134411b809909ba))) (q (q (w 0xb4001800b001a 0xc4065803309c6 0xc1d280308007 0x2e20980588007) (w 0x162006c3eb05e9 0xf4402c402d8796 0xce1f583d68063 0x162026c3eb02d5)) (q (w 0x10d402c406787ea 0x32e1fb805880db 0x16206ac3f900b1 0xffc02c40db81d2) (w 0x47e1f581aa81d3 0x1620b0c41700b1 0xfac20d416b88ba 0x80622c80588357))))))))) (q (q (q (q (q (q (q (q (w 0x16210cc3d300b1 0x196402c423f885e 0xabe34180588527 0x162172c41500b1) (w 0x1bc402c42f58c96 0xdae31780588647 0x1621d7c6f700b1 0x184c02c43cb87fa)) (q (w 0xf4e2e5805887a3 0x1621ebc53500b1 0xfac38c43f58ab6 0x95612a805887ef) (w 0x1621fcc71d00b1 0x69c02c43fd8bf2 0x5b61f5816c834f 0x1621ffc3eb0ef1))) (q (q (w 0xfac1bb432b8656 0x104e327805886ef 0x16220ac6d700b1 0x1d0c02c44178efe) (w 0x16638580588837 0x1a4a20fc3eb083d 0xa7c23443eb87d6 0x37c26c429f886e)) (q (w 0x13a411287530402 0xc5c18e82d10dea 0xc7600182d3063e 0x5cc1f385c90995) (w 0xc7426d831f846a 0xc26282d3059a 0x10be3918554863b 0xa52038c00300e1)))) (q (q (q (w 0xc2cd42958006 0x7de00181f6886b 0x13ba10bc003042d 0xc2e0443d8006) (w 0x216001808488b3 0x85222ec0030b9d 0xc18b42158006 0xb4600182d0862f)) (q (w 0xb32169c00305a5 0xc30242cd8006 0x16e001805a8943 0x1a8225fc0030c11) (w 0xc30a44c78006 0xf4600183d089af 0x1d7a26ec0030bfd 0xc3bd44e18006))) (q (q (w 0xd1e001834689c7 0x55a195c0030655 0xc01441578006 0x1396001875a8053) (w 0x47216ec00305b9 0xc28d411d8006 0x13ae001872689cf 0x46a034c00300d1)) (q (w 0x51c25040038006 0x135208dc6c502ae 0x188c39a81e900f2 0x69412885cd0212) (w 0x2a605480c689ab 0x113c22f8673090d 0x121e05d825a88bf 0x1172277c3390a91))))) (q (q (q (q (w 0x9ac16282cb0442 0x13d6135867c89e3 0x13c4161829909c1 0x13c614a827e8533) (w 0x13de2a2841f0de9 0x18da27cc06d08c5 0x88c3c7450f8d2e 0x116c1f5451b84d2)) (q (w 0x51e0a3843487d7 0x149e11382290029 0x14d6100806d08c9 0x14f6005802d0825) (w 0x10b22a2c5d10a71 0x135c21e454983e2 0x155e11587a68aa3 0x15322adc39301ad))) (q (q (w 0x1022b1c5450dca 0x8942a2854d0e06 0x13722b5c5450a9a 0x15342b5826d029e) (w 0x1b640ea44dd8a8a 0x50413e8075037a 0x18dc10382870516 0x15bc10582250d0e)) (q (w 0x14e42ca80ed09ba 0x15342b1855f0182 0x16542bb40758a8a 0x6f62b1855f0a72) (w 0x148c0de873b0add 0x1d62a2854d00ea 0xf420dec1f30351 0x75608a8323086a)))) (q (q (q (w 0x1e1a0f9c3650669 0x162401e81b703a6 0x1d4285840b0a72 0x19a41f741d3834a) (w 0x6d42d8820508de 0xb8420c83e902e6 0x10942d681a503a6 0x9720e9c40b0a72)) (q (w 0x16c408a829d023e 0x99c11184390896 0x16b40c781d30abe 0x15142a68539084a) (w 0xbc431a836c8647 0x15ec01e85a5072e 0x1b341b383230b12 0x142c29c84250b5a))) (q (q (w 0x15142a6840b00ea 0x157c11182670486 0x74e2a2854d03a6 0x6dc0cd853d0b61) (w 0x5cc2c48411007a 0x74c016836b0872 0x142c29c84250b5a 0x19142a641d380ea)) (q (w 0x4542a880c48647 0x74c09a40c588de 0x4d603a85450a9a 0x143c09a80250b61) (w 0x15bc2a2854d0a72 0x1d603a850b03a6 0x5209ac1c703bd 0x1d408b81d38f22)))))) (q (q (q (q (q (w 0x1a6034807483bf 0x19fa19ac46f0b61 0xccc1b1410f821e 0x17342af40818102) (w 0x149a199c287054e 0x1d412382410322 0xf460578250848f 0x157c28581a50b4a)) (q (w 0x8e401084d489bb 0x16540c284070bca 0x1792010c0c105ee 0x10ac2df42398f56) (w 0x91a287c1f309ab 0xdb4287804104da 0x153411c82d5089a 0x157c26e83930042))) (q (q (w 0x9ac14c40218b5a 0x8e603a8041043a 0xa661f5876b0485 0x17242a682690446) (w 0x5226ec0750472 0x5b433c851f011a 0x1a5c15a82870f12 0x143e03a845b004a)) (q (w 0x1e2429cc5c90a99 0x16c22a2c07503be 0x1bfc2a6850f8a1e 0x142c2b785450a46) (w 0x153407585228a8b 0xb0c163826700d2 0x151403a821d0522 0x16b401084dd0a16)))) (q (q (q (w 0x157c3d586208043 0x1a60108589007a 0x1a4352850f0add 0x9a414c40698a16) (w 0xa6603a82230472 0xa642af83510b49 0x842c485ad00d2 0x188417d869080d3)) (q (w 0xfb427982388533 0x157c01e82fb0a16 0x61420383db0532 0x842c480690a9a) (w 0xbc42d242398b5a 0x814220842b07da 0x15340c282390376 0x16b420381ab00d2))) (q (q (w 0x148a010c0210b12 0x1d43c8823b0132 0x65400a86fb0a16 0xfa41e7854d02e6) (w 0x106417084390d86 0x2b41ba406980ea 0x6dc0f3807f06aa 0xf4178840b0f02)) (q (w 0x5cc2f383e680ff 0xc0419382d500fe 0x142c1cb803d0606 0x162417885bb0b2a) (w 0x1fe010840b00d2 0x1a40f3c3f10b11 0xab42f742398042 0x87410b843b0082))))) (q (q (q (q (w 0x10fc22282ad80ea 0x16241a686d30856 0x1fc010840b00d2 0x78217dc1a50abe) (w 0xfb421584450102 0xbc403a83e9055a 0x8420580690b12 0x8e40d2855f00fe)) (q (w 0xb5417d82fe8103 0xbc42dd82390102 0x8420580690b12 0x2e43a685b08103) (w 0xfc40cd81a50abe 0x2040ca818d002a 0x1d4034858900fe 0x15ba010c5a50042))) (q (q (w 0xa642f24069866a 0x129c35c821280ff 0x4341b9407b80f6 0xe143d480ad0103) (w 0x79a056c2090422 0x6b40c285ad0f0a 0xad4056850b046a 0x16942ca856f0572)) (q (w 0x6b619a8020815b 0x117c218833308d5 0x3f41d387ad0f3e 0x48403a81df00ae) (w 0x840d68475015a 0xacc0f883ee83bf 0xc343b282090346 0x15bc05681df0a46)))) (q (q (q (w 0x2b62058595035a 0xfbc0f882b300d1 0x8420581a303d6 0x1a605683228043) (w 0x6b605687ab0a99 0x16fc22b845b0abd 0x177402685b1085a 0x64400a852706ce)) (q (w 0x125426680690316 0xf642f28021065a 0x2b42a680750b2a 0x1912010c1ad01da) (w 0x2b42a681cf0d52 0x74a010c02100ea 0x8429183450322 0x1914056854d00ea))) (q (q (w 0x1532010c0ad0a9a 0xdac0b983d3046a 0x1eb2026c0750042 0x1a603a802107ae) (w 0x2b602685c90b59 0xbb2076c26d0a9a 0x6b600a8367072e 0x3ac2a68789068a)) (q (w 0x1d402685ad0a16 0x46a034c0690a46 0x1a603a806901da 0x118c066879f077d) (w 0xd9c036820105da 0x19140c880150082 0x2b42a68247068a 0x1a4026802100ea))))))) (q (q (q (q (q (q (w 0x1a8c0c881ac8083 0x14e40268075068a 0x16b4034804101d7 0xc1c1b64041809a) (w 0x3b612a83ca80d3 0xdb41eb869d05b9 0x91c03a82730726 0x1b40f980ad0a9a)) (q (w 0x16402080210402 0x6b62d880210402 0xa4c034c30900d1 0x1b410081f301da) (w 0x6b410e82470b62 0x1040b080ad0a9a 0x11aa020c02100ea 0x1b41cc80ed88b2))) (q (q (w 0xabc3a380210402 0x5841af835700d2 0x58403684430042 0x7b435f40698042) (w 0x1eb4291878d0566 0x8f40da841b0846 0xb042d6864502e6 0x15341238021009a)) (q (w 0x104237856f015a 0x1a410b80ff040a 0xd9c2fd406980ea 0x1d41a2806908aa) (w 0x16b2034c0ad0a9a 0x11bc034804d01d6 0x9e433b40418082 0x1e7c02d846b0e8e)))) (q (q (q (w 0x23c0668217077e 0x541b382ed0836 0x91c1a2823d0322 0x1042e4854d0c8a) (w 0x1d4036820100d2 0x16c402685ad0042 0x861a783c0802b 0x1b9c15c81e90679)) (q (w 0x13609e80418b8e 0x1a619f834307d9 0x12c203ac3810695 0x2b600980110012) (w 0x113c0a9879f09e1 0x11bc26b829f022a 0x52075c43d02aa 0x11c400a40ff871e))) (q (q (w 0x6b61c8801482ab 0x520e9c4730029 0xe9400a415182a2 0x79e236801483bf) (w 0x520f5c3a30029 0xecc00a41f386b2 0x8e61da80148427 0x5211ec3c30029)) (q (w 0xd7400a4247878a 0xa4e1b0801484ab 0x5214cc3c70029 0x56c00a429f872a) (w 0xab61cf801482b7 0x520a5c14b0029 0x57400a41498292 0x5660ac801482bb))))) (q (q (q (q (w 0xeda00ac3c90029 0xee41b142af8772 0xbee1dc83968583 0x57a181c3b90751) (w 0x1ac275415f8772 0x43e088810e860f 0x1dc2062c2970189 0x10340fa43098632)) (q (w 0xd0419f837083eb 0xc8e07f832a8633 0xde4193c3190b21 0xc661c083188657) (w 0x18c030805f0f36 0x1682199c5850626 0x112411f808508d2 0x95400a82ad015a))) (q (q (w 0xcac0f5833302c2 0x2142018068810b 0xab405640858b32 0x7ac17084190c2e) (w 0x2b2042c333010a 0x106430b839903d6 0x216042833305c2 0x9542d0806907f1)) (q (w 0x1a418c858480d3 0x2142cc840f0b22 0x1a40f385a080d3 0x17c1be879a80d3) (w 0x1a4189806300c2 0x59c08f405f864e 0x18e02f828e80c3 0x1202034c05f0c79)))) (q (q (q (w 0x17c25c408580be 0x19602f8064815b 0x120a0b3c05f091d 0x17c25e428f80be) (w 0xc6602f84948627 0x12d218ac05f0629 0x17c2ef432780be 0xcce02f84ac8657)) (q (w 0x1b7a19ac05f0dd1 0x17c0ce433d80be 0x50602f8140833b 0x78a19fc05f0ec9) (w 0x17c3b341e380be 0x74602f81d08683 0x125a1a1c05f0925 0x17c251434b80be))) (q (q (w 0xd5e02f864286ab 0x12321acc05f0b85 0x17c1a9435d80be 0xd8602f872c86a7) (w 0x1ea2101c05f0405 0x17c03d436380be 0x7ac156869480bf 0xdc62f2820080f7)) (q (w 0xb641c7c4b30159 0xe4610084f885b3 0xe560ae8221058d 0xe5e111816b08ad) (w 0xe660f582ad0e21 0xa521cfc79307c9 0xe8e36282c302ba 0x1c2035c06b0581)))))) (q (q (q (q (q (w 0x1112160c14b02ba 0x102c1f743a5842e 0x107c22b43a9834a 0x2c36083fc8767) (w 0xe421dac06d05ea 0xa5413e43b78426 0x1c1408784348773 0xfba087c267097e)) (q (w 0x6e414580770d66 0x69415c8687040e 0xc3a1e1c20b0816 0x1024369430f84aa) (w 0x82414482b2878b 0xf1e05a86e7010a 0x14a21e4c1d30d89 0xe9c38843cb83be))) (q (q (w 0x15c27343cf8742 0xc6c1908583098a 0x9a1f2c117079e 0x4d40ed83e70436) (w 0x782013c1c7079a 0x6da029c21b00a6 0x25c0618123033a 0x592061c0f701ea)) (q (w 0x1c207bc47d02f2 0x4d611884f101ce 0x5962f585db07a9 0x1a2c2ed869f09a1) (w 0x74c0ad82c882f3 0xb8e171851887ab 0x1c3a058c0b106e5 0xb406d80cb0352)))) (q (q (q (w 0xa2c19f81d087db 0x74618686eb0512 0x1c21fcc36705a1 0xbfa0a4c1590292) (w 0x121a0acc32d0652 0xc6423f429b8536 0x97c030816a85ff 0x156c023406184b6)) (q (w 0x44405d82690446 0x11c0308242808f 0x2ec03782690446 0x9a41118082808f) (w 0x20e183815e80c3 0x4462f282d5061d 0x180a0afc4230655 0x2fc30042438ace))) (q (q (w 0x9cc021814d0332 0xabc383404388b2 0x9fc13e80e102d2 0x2fc14b8272817f) (w 0xe8411280ff0726 0x10a0b4c0250e62 0x9439882ab052e 0xd1c29f81df017e)) (q (w 0x14fa021c3a1044a 0x802021c04302d2 0x116c29680af0e7a 0xe4c27e80430a7e) (w 0xdc429f41698a6e 0xd1c226853b05aa 0x10e0b9804302d2 0x105c0fc81ff0351))))) (q (q (q (q (w 0x94296807f02d3 0x2cc22882f30a7e 0x14cc11281730a76 0xbcc1f6407f8086) (w 0xa0c296841d0e7a 0x1d54052825903f6 0x1d5c05b866f07be 0x12ec1b380e306da)) (q (w 0xe84112818f032e 0x1fe03f80430e62 0x94296835102d1 0x14dc29d8533044a) (w 0x10c29f845105e6 0x10541d383368167 0x14b41a883a10402 0x14dc059853f004a))) (q (q (w 0x10c299853b044a 0x33417d81de8167 0x65c25d80e3016e 0x10c03f80b3031e) (w 0xa6c21a40438e62 0x9ac270811f09ea 0x2ce0f3853480ff 0x9820b4c6e50a55)) (q (w 0x95407f8323001a 0x6c400681108333 0x79c33d8059006a 0x14ec29f806308b6) (w 0x824108862d0332 0x3fc12483850bb2 0x14fa088c5370b02 0x144a0fcc52b004a)))) (q (q (q (w 0x13f429581f90222 0x5b2088c52f02d2 0x19ec03141f9854e 0x18b40f4803d0422) (w 0x9428981310572 0x14bc29582490a7e 0x14cc0b484fd071a 0x10c32240258222)) (q (w 0x4462e480248087 0xacc3ca820900bd 0xfdc121405f856a 0x1e9c22d805902d3) (w 0x1b8435740598456 0x1640f3838b027a 0x9d402f87950a7e 0x14bc01282330182))) (q (q (w 0x17e178815880b3 0x5cc1b585370702 0x14ec2088235064e 0x14ca012c0250222) (w 0x16427e80250f0a 0x13f2012c1110a76 0x119c0b7807f0dfe 0x116c08a829d0a6a)) (q (w 0x3ac289822b08de 0x1d429b4059804a 0x14d402c84390a66 0xa7423784670756) (w 0x172429d845b004a 0x1a9401240598a7e 0x10d2012c0590a56 0x74c16282c30296)))))))) (q (q (q (q (q (q (q (w 0x1fe20886a680b3 0x59a075c435058d 0x7c0db41118922 0xe0429b40198032) (w 0x52e0ac8326803f 0x59e01287990a59 0x57a0b7c2270eed 0xa240f7415f8f1a)) (q (w 0x1c6c02684fc83df 0xc9a026c2ad0832 0xe8428981370042 0xf640268533003e) (w 0xc94193404d855a 0xb8420c8617066e 0x17a026c04d07b2 0x14dc17982f50812))) (q (q (w 0x14cc00f853f064e 0x57a00fc3d9009a 0xacc15a81250412 0xa2c144815e809b) (w 0x94296801f0a76 0x144c00f853b009a 0xa1c059853e809b 0x10c2e4852a80bf)) (q (w 0x10e026801f0a76 0x8943228725017d 0x16fc295805f0402 0x13429d86b30b92) (w 0x14fc144828b050e 0x94296801f0086 0xcd40ef40438422 0x7c026853b0846)))) (q (q (q (w 0x7e012852d0086 0x14da021c6610469 0x14d2026c53302ce 0x14bc237805f852e) (w 0x14fc02680bf803e 0xb8420c83e8809b 0x8d40b9804d0086 0xe7408c82ae8087)) (q (w 0x115436a816e8233 0x14b438f80be82bf 0x13f405fc0af004a 0x14b429b853f0726) (w 0x2fc29f4167804a 0x13f2012c0250a5a 0x7c29780250e06 0x10c295816702be))) (q (q (w 0x36200fc04d0a6e 0x1862012c0d70e2a 0xe3c16d404383e2 0x13c2458312809b) (w 0x35e10b81dc817f 0x119206cc21d003d 0x294012415f852e 0x59e1c2854a804b)) (q (w 0x5be10384270685 0xed20a4c1490029 0x10942a781e70786 0x7762a1816f0aa6) (w 0xbc41c0866707e1 0x1f603e81fc83f7 0x154c0f381fb0a69 0x5bc0ee8547050e))))) (q (q (q (q (w 0xd720eec5430a96 0x7f6159820f051e 0x7762a181dd0d0d 0x169a0ffc21905a5) (w 0x44167420f8a7a 0x7a10cc0130012 0x83c2d5418d831a 0x83e0d2819b081e)) (q (w 0x100420984110b1d 0x8760d2802d0336 0x87610e81a507e9 0xdd40d7824b0565) (w 0x1b406d82ef041e 0x36e0cd8401034a 0x7fc10981eb0021 0x14340f387510722))) (q (q (w 0x103c06d838506fa 0x8041d78745041e 0x694200841308a2 0x75206dc21d0336) (w 0x15c20d7c20108de 0x103c0d281af01b6 0x1d6206dc21d0e8a 0x36c2da41af83d6)) (q (w 0x52206dc40f043a 0x64c00f414984aa 0x756364801e8327 0x27a0ffc2270e5d) (w 0x12a200cc0190cda 0xdb2032c1e900ca 0x27e136863f023a 0x7a107c2f107e5)))) (q (q (q (w 0xf2400f421d8a0a 0xb843798234844f 0x13ec05785208487 0xe40b186bc8497) (w 0x96e0b384fe84b3 0x7a141c2cd06d9 0x101400f41bf837e 0x109c35a80ac851f)) (q (w 0xe601c820c859f 0x17340f7828b0d65 0x86c00f41ef8752 0x6560ca801e841b) (w 0x7a0c8c191003d 0x78400f418b8316 0x76e0ed801e83c3 0x7a0e1c1c3003d))) (q (q (w 0x71c00f405780ae 0x1760e7805c838f 0x7a0ebc1d7003d 0x70400f41d983b2) (w 0x15602a801e8383 0x7a10dc60b003d 0x85c00f42d38cea 0x7360e781cc842f)) (q (w 0x7a10ac215003d 0x128400f42db8cee 0xc1e303801e85df 0x7a187c6c7003d) (w 0x19e400f41c5838a 0xcb61a2801e8627 0x7a174c2e9003d 0x45c00f43378c62)))))) (q (q (q (q (q (w 0xd0e271801e822f 0x7a1a2c783003d 0xf4c00f43478e26 0xe3e1eb801e86e3) (w 0x3121c8c789003d 0x46c00f40c5839e 0x14e029801e8237 0x7a0e7c761003d)) (q (w 0x5e400f4027804e 0xe8e1d1801e82f3 0x7a1d2c3a5003d 0x35c00f43af87ca) (w 0x35e0c883f8803f 0x2418ec31d09d9 0x35c12243b58022 0x62c1fc40d7865a))) (q (q (w 0x64438043c38322 0xb4416686ce8793 0x1cec1c884de87a7 0xf4c25b43d7865a) (w 0xed600983b487a7 0x8ac13f80bd03f1 0xb140a3815683f3 0x55c1108294828f)) (q (w 0x78c1ae4147828e 0xa540ae800282af 0x5761c285aa8007 0x185c388800d05c9) (w 0x10641708261055a 0x127c0f1c0ff04aa 0x189c04c83ca870b 0xe161c2858f02ba)))) (q (q (q (w 0x76a1f2c3af0a51 0x5f41d743ed837e 0xb3c1d743f78476 0x1bfc29483f70136) (w 0x1042ba43f78dba 0x1b82020c38507ee 0x42404043858d6a 0x82409c862d00c6)) (q (w 0x77c29482b90b56 0x176c18e408182ba 0x9cc30d83910316 0x15d4040824907fb) (w 0x20602085530182 0xe6416a85e5071d 0xf42c780ff06da 0x5742d580af0192))) (q (q (w 0x191419b81730b6a 0x154c1c8822507f2 0x1042a9832d0082 0xb542f281608803) (w 0x9141b6844902e6 0xf241fc84c50452 0x15921e4c25501fe 0x154c04084010d4a)) (q (w 0x1ab42b240818082 0x5d404883588803 0x163c208803d0c4e 0x109421385b503c6) (w 0x43c2b2815d006e 0x20431b857503a6 0x1042a981df0a52 0x5cc3c0858e8103))))) (q (q (q (q (w 0xf020aec36b07ea 0x42c1d8417586a6 0x32401e8174880b 0x11ec357413b8276) (w 0x5d4352857482eb 0xef41d680af0aca 0x2041c5813b0b56 0xcda020c0410aa6)) (q (w 0xca41e0413b8452 0x10602080810716 0x8ec0b98479004d 0x77c1cc85290132) (w 0x5d609883ca8103 0x2c0ae823f0f15 0x1e04329830482bb 0xe7c30b817305aa))) (q (q (w 0xcde208803d079a 0xb2414c808708b9 0xfe42b2826706da 0xf7c0fa805d0092) (w 0x5cc0c98197031e 0x163c0f581df0182 0x111421583a88093 0xc14356834d0aca)) (q (w 0x48402483e705aa 0x574208803d079a 0x163c060857f066e 0x154c156839903c6) (w 0x5d42ba81d30102 0x5cc20040498082 0x8143c381bb034a 0xf4208815d0092)))) (q (q (q (w 0x74c0f183990b1e 0x5d42ba80810aa6 0x99c34d40498082 0x1760dc819d0aca) (w 0x2a2040c18d0d6d 0x19412940918122 0x30c0ce805d0302 0x31c07880ef012e)) (q (w 0x4bc0918575015e 0x1094113405d8122 0x1742d5406584ce 0x16d4207838d007a) (w 0x1762b281df0a52 0x163c1e4818b0389 0x19421280d900ba 0x74c2da81210732))) (q (q (w 0x10402481750aea 0x109404c83e480bb 0x1742a981850476 0x1242da81750aea) (w 0x10941d740498082 0x4f42ba81330a52 0x57202ec0490082 0xf3c14382bb0e7a)) (q (w 0x38c1df866f014a 0x19140cb818f098a 0x16d40b282670aca 0x154c099852900ba) (w 0x10409e857507ee 0x1bfc2a140418092 0x1ac221404985c6 0x4841d5825880bb))))))) (q (q (q (q (q (q (w 0x7c416384690666 0x173412882870212 0x11bc21581a50562 0x102c1d480d90082) (w 0x6ac22040658716 0x11bc032805e80d7 0xd2c11a405f8082 0x2461e1836c80cb)) (q (w 0xa1c14885cd0a2d 0x17342678548812f 0xbfa054c7210752 0x15242e640c38216) (w 0x3be26680c78752 0x1942078c2090b25 0x804294410b84d2 0x196c11c82ee8247))) (q (q (w 0xa5c0aa82c108ce 0x14a40ab80b2825f 0x1a1c1438637040e 0x89434c81b482ab) (w 0x14941fa851c82af 0x66c0ab840f0822 0x55428b816b04ba 0x8941058687050e)) (q (w 0x14920abc1790a32 0x1474191815d884a 0x13ec0b98781027a 0x145c1118269048a) (w 0x55c105863702aa 0x33c04341558a32 0xd6c16a809101a2 0x764131807107b6)))) (q (q (q (w 0x147c13e805b037e 0x85c3228173044a 0x21e1c884d1011e 0x9e402d82db04c5) (w 0x24406680cf877e 0x85c04383db05aa 0x19142688173011e 0x924139838f0722)) (q (w 0xdc4292840f02ae 0x85c067408782aa 0xe4426882a504ae 0x5840338442819f) (w 0x1fc1ad851d072e 0x69c10b819b00e2 0x5ac04680e704ca 0x88c06b864502e6))) (q (q (w 0x16c28f40678a3e 0x1344067806704c6 0x9a427d838f0722 0x5540ab80870a2e) (w 0xfea033c155065a 0x19c28a823506d6 0x33e2e88514810f 0x19c28a85d3010d)) (q (w 0x21e11a851480cf 0xae411b809b0709 0x1b7409e838b056a 0x66403a851c8137) (w 0x30c1ba40d18a42 0xe0421380d10187 0x14840cc851d0ede 0x174428a806701a3))))) (q (q (q (q (w 0x42c023808282ab 0x28c355404787d6 0x11f423b80850932 0xe2c01c82b702fe) (w 0xd4044804709f6 0x6ec26881a3033e 0x5cc0c78197036a 0x102c2e8851502aa)) (q (w 0xd628c820b00ce 0xd41a486bb09f5 0x174428a851902aa 0x2d414486b2806b) (w 0x82c1d486e70566 0x145c28c815500ce 0x69400c4035806a 0x4e40344047846e))) (q (q (w 0xa240bb81830032 0x8d40d286eb0e3e 0xd8a00cc40b046e 0x12741ba40698252) (w 0x4141bb4083810a 0x1dbc1c080830202 0x13ec3c2851d0a42 0xacc104821100d2)) (q (w 0x14640338019056a 0x434084837680d3 0x18c28e85210702 0x5a42ab40838f0a) (w 0x8cc03382750a52 0x7b410785208147 0x1e14041851d03e2 0x6428b840b0146)))) (q (q (q (w 0x66034851900ce 0x14843b7838100f9 0xae427d87850a3a 0x102c00c82110272) (w 0x145200cc51900ce 0x6601a8019043a 0x145400c85c90a49 0x13dc0778516806b)) (q (w 0x19c29486450786 0x108c18c80350032 0x57201ac0190a4a 0x1b3a00cc0350032) (w 0x146c31f818f07f2 0x9ac1c985d10a2a 0x47201ac2e10032 0x1a9400c406786ce))) (q (q (w 0x1b7407982ce80d3 0xd427d80690a2a 0xe4c2fa809e806b 0x7b4146406985c2) (w 0x9441b984af021a 0x13ec125835d049e 0x145c2e8851500d2 0xd600c82b1006a)) (q (w 0x1a6294879905e9 0x10ac23483ab06f5 0xa7423782f5078a 0xbcc28e80190a52) (w 0xbcc28e80690a2e 0x148201ac521006a 0xc5a01ac03506fa 0xd9c1818081039e)))))) (q (q (q (q (q (w 0x1bec367806986ca 0x179c034408385c2 0xc2c174406986da 0xbba015c1950056) (w 0x25c0f0827f01ce 0xb841f384530032 0x5b4332409f85ca 0xc4405e81d70992)) (q (w 0x112c1ee827f04fa 0x1c7a051c193001a 0x28c16f40e78496 0x134404f8231012e) (w 0xcc419c82e50056 0xb8403480830032 0x187c07385168057 0xc0c1cd83f50032))) (q (q (w 0xb8404080830056 0xbec1b6402b806a 0xfe405b805b05ce 0x1a4046827e80d3) (w 0x115a034c23105a6 0x21a040c123005a 0x20e0b980350326 0xf9a043c1f506d5)) (q (w 0x674016870d05aa 0x7a4146408d834a 0x12ac04681b9049a 0x1ce405580870e42) (w 0x10441c380190562 0xa440344087807a 0x3c04480870a2e 0x20c015851d000a)))) (q (q (q (w 0x3e27d80350032 0x14c22584ef0095 0x8ac1488007039e 0x13440e18170800f) (w 0x8ac00c8027000e 0x70c00384d08097 0x66c0dc820503b6 0x6401384110096)) (q (w 0x1892003c4fb007a 0x145c0438093014e 0xd427d800f000e 0x1e041802b0a3a) (w 0x8bc1dc820d03b5 0x1e64290400f8386 0x2013c1cf005a 0x60c0bb8799034a))) (q (q (w 0x22411882350102 0x30401384d107f2 0x138415f83ec8003 0x145c13582150236) (w 0x64003800f0002 0x20c015851d006a 0x432285148003 0xa5c05940018106)) (q (w 0x1e29480010032 0x3e003800101a1 0xe0e9800300b1 0x9c2007c00f019d) (w 0xc3c0ad82c10436 0x6400181d3012e 0x4ec14784d08007 0x6406c80030722))))) (q (q (q (q (w 0x6003800f0002 0x116c08a8425025d 0xe00c80010a4a 0xb0413881bf0b2d) (w 0x164163842502b6 0x11bc0008525052e 0x362001c0030032 0x42928003084a)) (q (w 0x46413f40038032 0xa5c0af8469089e 0xe001801908de 0x149400184d500d9) (w 0x9ac0fc40078002 0x1c28b845b0c72 0xfbc0cd8019052e 0xc03684030856))) (q (q (w 0x629480010a4a 0x1442001c2c1061d 0xb541ed40078082 0x103c32281730122) (w 0x10439d8510801f 0x10940d6800e8033 0x8943d28641001f 0x16d400c85750492)) (q (w 0x10428886e50aca 0x872015c165004f 0x9c372856502de 0x12e0c986a2806b) (w 0xac401a85110d76 0x9b40154035804e 0xae00380350aea 0x80a01ac6e5000d)))) (q (q (q (w 0x5cc1b081b301b6 0x18dc34382070416 0xac013821d0c8a 0xd42b280070182) (w 0x15d413681648057 0xae01380070056 0x87410384270681 0xac00c8575004e)) (q (w 0x6401a85648033 0x41c19780648033 0xc3419f8085056a 0x9e00c85530f1a) (w 0x5cc1b5840b0085 0x9c10482b3046a 0x642a985c90b6a 0x85410d84e0804f))) (q (q (w 0x154c11a817d0057 0x15d402085110032 0x154a013c565004e 0xd1201ac0190ba2) (w 0xa8c262805706d2 0x154c24f8001022e 0x9c2b280350032 0x77c0004027800e)) (q (w 0x11c37c80a8806b 0x5cc060841106d6 0x17242da823502ee 0x9e00c8553004e) (w 0x9c2c786fb0485 0x642a985c90b6a 0x661db8007800e 0x81c15a812503f9)))))))))) (w 0x4f 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1277980),(1,9445602264932655300652),(3,254),(4,128657491853445),(5,15638241382),(6,1630311),(7,99516070797408),(8,128657491853459),(9,128657491853475),(10,9445732883617782431840),(12,140752186032224),(13,57177826181125),(15,93469092708396),(16,436897547534540832),(18,7969894260933338890263),(19,292768064330899485),(20,108312969625746),(21,106115154255916),(22,15369789542),(23,77378373754332715907547288),(24,15772442726),(25,1053967672365301863),(26,786460),(27,396334361341009925),(28,468399102674280465),(29,3837359664878852816913),(33,57181517373487),(34,83572548509828),(35,31435871586986661555437592),(36,864790091011719193),(37,1031429879932059692),(38,54980682227716),(40,720662262378012805),(42,86321394720812),(43,86321126219820),(45,120407396147332),(46,71939646475164924085919841),(47,869248058087800857),(48,9076770962402073321622),(49,283756466425544720),(51,125908242833573),(53,9445804947808353386599),(54,17114718310),(56,11678236816),(58,56631157776457),(61,128655075049526),(62,3837319124235667644433),(63,40134724845593),(71,10671562899),(72,972885283799605292),(77,436884901539979289),(86,3244108),(88,423386749323370515),(89,140200484061280),(90,53330676473887),(91,10335994003),(94,10403119255),(95,342297762009817092),(97,3542202752501184823366),(98,140204242903085),(99,24562688055),(101,9076870068534930620518),(106,9076870068534930358374),(107,116010624892972),(108,12953460780),(111,56630687752217),(116,9076870065234516426854),(117,1153027620230922398),(118,1148553160883421328),(119,26307518519),(120,468430990457823240),(123,14647169688327136886788),(127,14564270176),(135,140750441865397),(136,200663959322640),(139,10940031020),(140,14966546529),(141,1153027619828211756),(142,1031440325292630162),(143,95668720124007),(149,141302545809504),(154,106114550227088),(156,4362280977),(159,8449428540408032542774),(160,29015916919841163728584720),(163,140750441873561),(164,77379443782593026330927200),(165,3837373175677734928428),(168,88521223381088),(172,468422744926134342),(173,106113677860960),(176,15638012006),(177,436900846807425041),(179,98962019614745),(181,16577388646),(182,1107989974219931751),(183,53330676473901),(189,534852968530387177594783252633),(195,29140078272537),(196,6778429485),(200,99516876365868),(206,2029317504987400634372),(212,100067236438181),(214,14563876960),(215,1053967671760814176),(222,100067437764773),(223,11745452076),(224,129204361715756),(227,15771983916),(229,129205569732783),(230,131403116462125),(231,125909249073196),(232,35737819324445),(233,17248559200),(234,1153052360249057324),(238,864790088193048621),(239,1286240),(240,96768030244908),(243,17249067104),(245,1679456),(247,56629211357200),(249,14027432032),(250,463910897484857369),(251,131403519107230),(253,463918595274432567),(254,292768063726919710),(255,15369412771),(256,17114783846),(259,35737819275309),(262,106114751537196),(265,140202699612256),(268,128657491853511),(269,12282355756),(270,15369412652),(271,463918594536169497),(284,140202699120736),(286,14966988896),(287,16040943718),(291,14966595680),(298,14027399264),(301,98966247776308),(304,1031443075883933894),(321,972892979105775748),(322,35737819144217),(329,14026940512),(330,12953575568),(333,7121271975399778410649),(335,119310501748832),(342,1794144),(343,122610177523809),(352,106114550341728),(358,108312768168068),(359,29140078182404),(360,116009349562500),(361,129205368447020),(364,41786274258948),(366,128657491828933),(367,125909249663177),(369,105559626350620),(371,128658230165701),(374,1026939476390772868),(375,106114751643692),(377,1638599),(387,981896881704689708),(388,1053969871523299533),(390,26642653213),(391,1153027620230922284),(393,12752019500),(394,3317836),(396,3219532),(398,89070643593348),(399,8338811115913922773045),(403,6711509036),(405,41784529109008),(406,12148039724),(407,42333345390618),(410,436890949659320368),(413,436897546729070621),(414,16019964363487499526471684),(417,90170557825068),(419,129204562903084),(420,100617461989529),(424,463926292795433015),(425,44535321788432),(426,436890949659320365),(427,342309309096763422),(428,41783723704324),(433,238716071031545872),(436,87421711753356),(437,15369273446),(439,105009870544921),(447,125908578615497),(452,436889299586359321),(455,15771418668),(456,12147793964),(458,1153027620230799456),(465,9445602261634254635052),(466,1153052360450490412),(468,7382818871),(472,192420910907422),(473,9076825020440807563367),(474,128657491853464),(482,60480052453449),(483,217709812391991),(488,47832447107097),(489,729667262072520776),(490,7121298997547969486944),(491,815235654992003116),(502,96768768639020),(504,56630687899686),(506,15369576550),(510,864791196161212460),(511,1107989974287310951),(514,192420910907415),(535,100059853537308),(538,12953460894),(540,15369781449),(547,9445804950007443751057),(556,17114325136),(578,3252489),(580,3285261),(594,74356059205296692592320662),(611,1107983375740846212),(613,1026909785281298532),(620,89070240825430),(621,810737003167514676),(623,864780198695960640),(624,106114550341785),(626,95668317429913),(628,819744202422255670),(632,106114818719888),(653,1031424932129742981),(655,12752167066),(664,16577446042),(670,140203101831270),(700,109961364119641),(702,13423018073),(704,53330676260889),(732,10201342041),(734,13422567513),(738,53330676531229),(739,53330676531225),(740,827445),(742,6912720951),(744,434221),(745,1351733),(746,617041529609068566),(749,12349513875),(755,15235481796),(766,1107991623554752662),(774,53330676391965),(779,129208187396292),(783,12953510042),(787,396356901530705940),(788,15369658532),(789,9076626847213795401767),(790,35738288889881),(795,4362444832),(802,1482916),(803,463919145969852438),(806,91816603746407),(817,104465551261847),(823,12751970451),(829,396351403905458184),(832,436884899929210900),(835,4362584109),(836,3579096240098109669392),(838,1053962173263904832),(839,1053962173263806516),(842,1053962173263822902),(850,12953510069),(855,53330676416537),(856,35737148039193),(857,61025982595088),(861,53330676391961),(871,115462211403929),(877,436900846807261209),(881,122607761547410),(882,12282405017),(883,6510092305),(885,35738289102901),(886,3247018800379179769864),(887,463918595274367001),(892,3557007379),(894,3579064711051554848799),(895,3557007385),(900,436897547735506969),(907,1053962173263970376),(911,6912663574),(912,218256615186450),(914,120409275383965),(920,1507509),(925,12953493657),(927,16019927483509051410784274),(930,15302459497),(932,128657491853398),(933,74355690216362675144237088),(935,434211),(936,115462211051653),(938,9076829528440629141682),(940,1053967671761666148),(942,1053962173263577112),(945,1153049061915893905),(948,60480052568134),(954,3837386676580341112870),(958,396364600662204435),(962,15369576601),(966,4362313745),(972,56630687899703),(976,1108014165824995506),(978,864791196161425560),(981,1482789),(988,1071985919098536103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd5a020c43507a9 0x9c14582b9084e 0x14e21984e4804f 0x113c02982af01d9) (w 0x1c0a881430642 0xe9c0044053829a 0x14e02983a100b3 0x7a032c1dd0a81)) (q (w 0xda402980fd04f6 0x9dc028406980ae 0x1b8c069405188b2 0xb3c058856c8103) (w 0x77c3a88569070e 0x8ac22a85550a86 0xeac0348017044a 0x20e0c4858a802f))) (q (q (w 0x1a422780c5000d 0x9bc0404017802e 0x114c17583e70046 0x8e11882250456) (w 0xeec2b0834f06a9 0x8c04183870312 0xac403480650756 0x14c1158225002e)) (q (w 0x5e22a81df0ea2 0x144235843100b1 0x14c00383a1089e 0x114c18f4017802e) (w 0x8bc11284db059a 0x108200bc231002e 0x3042be40238382 0xd9430b874880a3)))) (q (q (q (w 0x2029c2e105be 0x1740d440698742 0x34188405d837a 0x20e1af87628103) (w 0x21619a82090655 0xe52043c45501ad 0x17442a7408d83a6 0x1acc03b81b88127)) (q (w 0xea40d2840b00ef 0x81c143828b0166 0x1c10586370566 0x7ac10c409782de) (w 0x95420c82610c2e 0x27e15680ff05c2 0x2fa051c1e7000d 0x1a0407a801d0846))) (q (q (w 0x2a618d8308814f 0x25604e809506b1 0xdaa042c4230109 0x1b400583f500ba) (w 0x2c01680a90a7a 0x1c9402c40ab8492 0x22400b8117098e 0xc34390850d0002)) (q (w 0xe3c37383c7067a 0x1bac143828b0512 0x8d40c281770306 0x1c05585d10402) (w 0x174c02b81e0802f 0x81408b866f0996 0x4f42e382b9050e 0x77c2e486ff0002))))) (q (q (q (q (w 0xd202bc6ff0002 0x15c04d80598dfe 0xe2c04f805080af 0x84c003405780ae) (w 0xd8c0d8867a8137 0x15c35785c703d2 0x164357821100b2 0x2d40424057846a)) (q (w 0x2160e3828080b3 0x189a055c26b0535 0xa7c0a440b1871a 0x14e22880528167) (w 0x1a05fc45b000d 0x11bc00340c58402 0x3461538006819f 0x1a069c461000d))) (q (q (w 0x10c4003406d80da 0x36e21b800681af 0x1a073c29d000d 0xa8400340ed852e) (w 0x3f6155800681e7 0x1a07fc2a9000d 0x11a400341018472 0x4262328006820b)) (q (w 0x1a085c467000d 0x11ac003411588c6 0x38e0718000800f 0x207cc0f90001) (w 0x3ec00040e181c2 0x396072800081f7 0x208bc3a70001 0x54c0004123829e)))) (q (q (q (w 0x15602a80008253 0x1b2000c1450001 0x422097c42b078a 0x34413f413b81b6) (w 0x51606883fe8287 0x1a0a4c0e3068d 0x344084400781a2 0xbc41c18300829b)) (q (w 0x5460b08446829f 0xb0c16384e104e1 0x2fc073810a82a7 0x55e05f811482ab) (w 0x55a0aec0db0209 0xb4414141578146 0x6b400480130022 0xea42804009855a))) (q (q (w 0x91c0ae82c08023 0x2fc0a6401383a6 0x30e0618074829b 0x15c20aec2ad0e2d) (w 0xd204bc561012e 0x34c22241318262 0x6fc13e4015802a 0x1b4067810881a7)) (q (w 0x88406782c882bf 0x8fc3dc80e882c3 0x171c01a40e9818a 0x1bb41d841658c5a) (w 0xcac260816300f2 0x153a03cc4230632 0x4f43578079039e 0xa14158806508a6)))))) (q (q (q (q (q (w 0x8ac2a0828902ce 0x1b203cc05702ca 0x4240b1c42b0752 0x1e4143844f0146) (w 0x15c0b2822b0a82 0x8c411784da80f3 0x4c203cc05700f2 0x89403c4131827a)) (q (w 0x31414a815e80f3 0x39c05f810882bf 0x1b4062810882cb 0x5a60ea807082cf) (w 0x6407e80ff0eb2 0x314051838f0212 0x22c38f801682e3 0x8dc11a83c70e42))) (q (q (w 0x22e070827e802f 0x22a069c0ff01a5 0x3f40b4408b81fa 0xe3c00c81090eb2) (w 0xecc051806d018a 0xa1c10d827d017e 0x14342c082230c5a 0x50a07ec0870dca)) (q (w 0x9140c8831d01c6 0x1b9407e8143865a 0xb7417640fd8446 0x524066806906da) (w 0x1600280e3016e 0x3f411485db0f4a 0x132a05bc2b1010e 0x2de19680b70722)))) (q (q (q (w 0x147c19580dd065d 0x2d42e282870512 0x35c1d240b5826e 0xab40518293035e) (w 0x1e340698071016a 0x1e9419684cb011e 0x158405b82250722 0x25a05ac2b101fa)) (q (w 0x25e05a82b10dca 0x143410581310571 0x97a04bc0b5012e 0x2e405ac0bf01a2) (w 0x336095810a816f 0x115c08480d70065 0x3f6094807081c7 0x4c604b80ed0ae1))) (q (q (w 0x52627880e100e1 0x34a08cc1190209 0x4c2b84169844a 0x46408080eb012e) (w 0x33c13f8163020a 0x158404b8571044a 0x25c2b8873104ce 0x3b408540138262)) (q (w 0x3ae0768108812f 0xbbc3ac80e10109 0x15c41638069022e 0x6fc07d8280810b) (w 0x214094800100e2 0x15c4067857101da 0xa0407c801e810b 0x40388295037e))))) (q (q (q (q (w 0x344169401f8252 0x3e400b856081f3 0xd408b80690eb2 0x5e009854f010a) (w 0x5c042c0130125 0x2d40528646802f 0x7442b040938456 0x15c400b80130a9e)) (q (w 0x4c6036817081f7 0x169c1c082f10295 0x52e2c587450262 0x40404d82dd02f5) (w 0x53408580db01ae 0x95414f80bf01a2 0x1434098800d02e3 0x4c2a7812b00ae))) (q (q (w 0x404059412b8296 0x3ec2e8812a8167 0x3ee009854f0ae2 0x74c222823d0229) (w 0x4ac03580c48257 0x3ec0e9816301b2 0x4c2a785d10ac2 0x74c06c844480d7)) (q (w 0x58c12a85d10257 0x4c2a7856100d6 0x9ac1ea406b81f6 0x2c4090830e8263) (w 0x4c2a780990b16 0x35c0d74099802e 0x954066812b0136 0x364098850d0132)))) (q (q (q (w 0x1ac07381d3017e 0x2ec2fe409981f6 0x1432020c26b0082 0x39c04c8041030e) (w 0x153c07d806b017e 0x252035c0170026 0x1d3c11b83c1069e 0x5c09b858b070e)) (q (w 0x266009854f00d6 0x1b9c1e0832906a5 0x169c058c13706fa 0x1ac2b8809905ee) (w 0x49c1d84099802e 0xb1c0908020819b 0x1d3c06c809501da 0x162c1c385d1046e))) (q (q (w 0x153c00b80cf00d6 0x57a04ac0990026 0x42207dc0cf02a2 0x173414381190a62) (w 0x58c04280d901f6 0x25404c80cf00d6 0x216067811a80d7 0x1434035802b0ac1)) (q (w 0x4c2a780170dfe 0x4c2a785d10132 0xd3c16783268027 0x1be411b83c1013a) (w 0x4ea00bc137070e 0x34c038402b81fe 0x2562e4854280d7 0x3a2037c06f0165))))))) (q (q (q (q (q (q (w 0x15a417983510062 0xe92018c5550ada 0xc412a806f084a 0x2406b814d01ae) (w 0x26051801303d6 0x35c080823d0749 0x1554143821e8063 0x4540ab8105018a)) (q (w 0xab41da80d70062 0x15b4212850303d6 0x2605180130012 0x42435983a90189) (w 0xacc09282870512 0x1a3a018c78d0572 0x6600c838f03d6 0x1be092828b0569))) (q (q (w 0x82400c83a90d66 0x10940b185c90062 0x17242a040318f1a 0x57409787488133) (w 0x5c406b81eb055a 0x2640a6806d001a 0xd405180130062 0x36009800f0012)) (q (w 0x13fc19582890c59 0x1bc211878d0b92 0x10ac326806c801f 0x344115814d04ba) (w 0x3c0518099017e 0x38a007c40f04ea 0x534043806d0626 0xff2018c0bf01a2)))) (q (q (q (w 0x2ce007806f884a 0x3c05982230061 0x240068013006a 0x260518013084a) (w 0x102006c08b00d5 0x52007c0e7017e 0x56c0e982950526 0x3b40044015835a)) (q (w 0x10621280128063 0x1292035c0d700f5 0x2ec055811f045a 0xbbc12382c68157) (w 0xa059c1d30202 0xc4059810501b6 0x4c212800903a6 0x1a240d081b68007))) (q (q (w 0xef41e0856d05fa 0x24436783790ad2 0x19141ed842305aa 0x10942e48543010e) (w 0x79407b4009881e 0x67419580ad036a 0x49c367856905ae 0xf6c004842305aa)) (q (w 0x224047807100e6 0x21c0b483d70f56 0x15542e48543084a 0x260018013081e) (w 0x140c00486e50129 0x26001801305c6 0x1b9c2e480590a81 0x2462e484fe8063))))) (q (q (q (q (w 0x9fc08b80e50d1d 0x25611580d101f2 0x8241958107014d 0x171415c86e70846) (w 0x109404a80a7826e 0xc400180130b92 0xc600480030026 0xf4c062835109b1)) (q (w 0xe4411284e9098e 0x122424d4095865a 0x7419280a1009e 0x16c34080f5060e) (w 0x1714143851f01ba 0x23c09b807100e6 0x34c04a8089000a 0xe440438241065a))) (q (q (w 0x89400982330006 0xc40048013084a 0x16018801300de 0x50a00ec0310dca) (w 0x88c00e8425014e 0xc0098031000a 0x18ac15940058012 0xcc0364009836a)) (q (w 0x34407c84570626 0x90413980bf000e 0x1b6c1d58225010e 0x1bfc1c58543084a) (w 0x14060800305c6 0x1cc02c40078026 0x109403c8541001a 0x344331401d80ae)))) (q (q (q (w 0x7403c80c1016a 0x1d2a00ec0c104ea 0x1fc064819b014a 0x5cc1c5813d007a) (w 0xcaa018c079048a 0x4e410483530dfa 0x4f421182b9056a 0x1e9405f80310716)) (q (w 0x1e400980c1003a 0x7600280070006 0x1c00e85810005 0x1a41da4005800a) (w 0x15c2a04007822e 0x2ac038401d8a02 0x39c05f84e102c2 0x3f2018c0db04d6))) (q (q (w 0xac163810b0226 0x7da015c0cf01da 0x42c16282c30226 0x732019c0ed01d6) (w 0x9f408c81490392 0xb1c22785310252 0x13e06780ed0056 0xb0c16581290529)) (q (w 0x33c03680ea80b3 0x3b4163405b818a 0x48c037c0cf01b2 0x1fe22780ea80e7) (w 0xbc22781290019 0xae07680cf0056 0x34a017c03102c9 0x58c0a98109089e)))))) (q (q (q (q (q (w 0xc607680cf01b2 0x104002826b0132 0x21e00980910026 0x16606780d900b1) (w 0x21c2e4808509fd 0x21602080050026 0x53406c80c10055 0x4094807101b6)) (q (w 0x32000c0cf00de 0xb1a015c20d0456 0x7c01580e7019e 0x1040008004803f) (w 0x21437f8001810a 0x17c0aa85408057 0x436d83ab019e 0x214060802b04b6))) (q (q (w 0x602080050006 0x42015c0cf028d 0x59c08781190856 0x46076851f019e) (w 0x1400080030e76 0x14020805e80df 0x10ba020c06f0006 0x415880410d4a)) (q (w 0xbe416c4041800a 0x10ac19483db0ed2 0x19140b3810502e6 0xeac01b80cf01da) (w 0x103c3848133077a 0x403780410716 0x60098003000a 0xb1c13f80e10869)))) (q (q (q (w 0x45c034875c8007 0x4e1ec8000800b 0x115a020c21d0001 0x4112824500ce) (w 0x19e000802d018a 0x2025c04b0001 0x17406a406f87ea 0x2c036836b0152)) (q (w 0x1bc00080c5005a 0x174051801880bb 0x66033805b00ca 0x1b4065806f05e5) (w 0x40b5802d0016 0xb84000400b8032 0xb61e680008033 0x202dc3e90001))) (q (q (w 0xf84000405d87c6 0x19e175800080cb 0x2036c0130851 0x63c000406f8832) (w 0x21e0cb8000810b 0x2044c2e70001 0x1e14000408f8c52 0x25609f80008123)) (q (w 0x204cc7550001 0x10e400040a1823a 0x2a628d8000814f 0x132055c6170001) (w 0xdfc000404d8026 0x2d60e780008167 0x205dc1ff0001 0x14c00040c586d6))))) (q (q (q (q (w 0x604f800080a7 0x312009c013002d 0x2da005c00b0ba6 0x28200bc2690446) (w 0x1861a480610172 0x27e229802d0f41 0x152a02cc27100b1 0x2c2a084ff01be)) (q (w 0x3e43d040a18ba2 0x1a405bc0bf0456 0x2f40b640b9822e 0x27a05ec00b0c3e) (w 0x45c03480a70896 0xe15e800280d3 0x27e02780cf01da 0xae01580cf00fe))) (q (q (w 0x8bc02e802900c9 0x36c110813508a6 0xa6015804f013e 0xd3405785d50101) (w 0x1bfc384854b0a82 0x17600580190266 0x13fc11a817300b5 0x1bc2dc801900ba)) (q (w 0xeac067815480bb 0x1bc02d40658db6 0x19427f823502e6 0x1a400c85b900ba) (w 0x16c043804480bb 0x1bc06780810106 0xf041a6800b0032 0x4403481330b72)))) (q (q (q (w 0x9fc0e681188023 0x11611280ed04fa 0x4048801100b9 0x141c02f85588023) (w 0x17c2a0405d8022 0xc4280405f89fe 0x17402c805f0712 0x25a00fc01f00b3)) (q (w 0x13fc06786db0756 0xc941ce80b680bb 0xc34056861f012e 0x16405f805d019e) (w 0x7e008801f0af2 0x27416740598142 0xca02fc6f9046e 0x39c027822b0006))) (q (q (w 0x16400f80cf017e 0xc02f805c8007 0x15e400f8059017e 0x10ec01440038022) (w 0x33c015804f028e 0xc42a0401f80e6 0x109c18c80ee8053 0xa600585410052)) (q (w 0x5cc07683ed02a5 0xa406780d9046a 0xc00f802900be 0x2c067802e803f) (w 0xe8a001c003003e 0x39c05e401f81b2 0x10ac1e2402b817e 0x1bbc2a5402f829a)))))))) (q (q (q (q (q (q (w 0x2c2a384ff0a82 0x17440e9801e8063 0x4400182710062 0xfc4005401f8056) (w 0x8e01680228057 0x8c3a440338e2e 0x7cc03880330056 0x26c08083a50526)) (q (w 0x6941d4842b020a 0x8c03840338016 0x40414981f30d2a 0x1ac08284450136) (w 0x440e9803301b2 0x3cc17780148047 0x7c01485d10046 0xc00f800f0006))) (q (q (w 0x441e885868007 0x2c00881a50a0e 0x7d43d58002801f 0x3c01585090016) (w 0x112007c00b034a 0xc06780410176 0x5632280028023 0x25409a81cb00f5)) (q (w 0x894076808d002a 0x1cec00780110006 0xe00186a50006 0xc2a380570ad1) (w 0x12c0018048801f 0x24a008c0030a06 0x140c377855504ea 0x15b4020800b0006)))) (q (q (q (w 0x4400080510ad2 0xb8a008c0030a06 0x5cc01c40158006 0x1bc00c835300b6) (w 0x1014064401f85ee 0x7c2b4803d029e 0x1b6c18c804d0982 0xe2c1e08037084e)) (q (w 0xc005840b0266 0xc0088503002a 0x56377800a8023 0x15b4051802f0015) (w 0x155400180010ad2 0x42b4856d002a 0x4600185030022 0x1bc00c80ab000d))) (q (q (w 0x5cc02a8342800f 0x15040fa800d0116 0xdbc12f400d8016 0x324052800d017e) (w 0x9d4003800f007a 0x15c03c838b027a 0x2a003c0030022 0x2fc0a2400d808e)) (q (w 0x1d3c006801d0016 0x1c27f82750816 0xd4001800b0022 0x4c0588508800f) (w 0x1c008858109fe 0x9d40498030801f 0x3c00085470a96 0x2c008805704b6))))) (q (q (q (q (w 0x56405640138006 0x102428482f1061a 0x3c000857d0a0e 0x2c00984ff000e) (w 0x1c35d8010800f 0x3c2e884fe801f 0x109c061400f800e 0x42a3854b05e2)) (q (w 0x2c003800f04b6 0x8d43be873e8027 0x141c28482f1046e 0x4c02b80010afa) (w 0x2c00780070022 0x443588006801f 0x17c27f4013801e 0x104003800f0026))) (q (q (w 0x4409e8637000f 0x1bc0558004801f 0x10c03140058032 0x1a1c09680138016) (w 0x102431b86e702de 0x1c00880050a0e 0x1a002c00b001e 0x1600880050c1a)) (q (w 0x1ac4003400f806a 0x1aca007c011001e 0x2c1e283f10346 0x1f40218140802b) (w 0x102431b86870206 0x4283850905e2 0x3c0028011000e 0x7ec0fe40198016)))) (q (q (q (w 0x2c0138207024a 0x1e340928012803b 0x6400e86370d0e 0x428384090a12) (w 0x440078005000e 0x42be40078016 0x2d2002c005000e 0xdb2003c0670bce)) (q (w 0x304002400f8132 0xeec17880cc8023 0x130c1a781590042 0x150c2b4830d015a) (w 0xc005840b05c6 0x3405c85588033 0xcec00580110816 0x24400c85470e9e))) (q (q (w 0x2e42ae401d800a 0x102c2a5874f001a 0x1d2006c00b0022 0xec0058015075a) (w 0x74205800d05e2 0x444036400d8016 0xef40108043021a 0x3409b82b50f1a)) (q (w 0x102c0488019003a 0x1dd2006c0050016 0x152c19582f10346 0x1b9c09685d10a8e) (w 0xb8c31b8687084e 0xc005840b0122 0x17442a14015800a 0xc00680150c1a)))))) (q (q (q (q (w 0x2cc0378052801b 0x341bc837d0b7a 0x56063800a801b 0xd2400b808509bd) (w 0x134c00a85550152 0xc0208427062a 0x157200ac00d000a 0x5cc01f834905e2)) (q (w 0x7c40da801b07e6 0x1419580f10346 0x5bc24280110016 0x1b9c2138687015a) (w 0x1041058637025a 0x3400a800b0816 0x92008c035001b 0x6b402f871f000e))) (q (q (w 0x2c0028011001a 0x42a1824904de 0x532003c003001a 0x7ac34680a301ae) (w 0x3415680070aaa 0x5342a040078006 0x28c06b878d03de 0xd415680070d1e)) (q (w 0x1e005800d03d6 0xb406b81c70841 0x5cc047836d0112 0xab40d685d1046a) (w 0x1e0028007001a 0x1e6400540118082 0x2fc030800e802b 0x15b400a85550446)))) (q (q (w 0x15a400382ad035a 0xc002800d0002 0x69410380768007 0x102c15981030752) (w 0x4a007c00b0416 0x15741c082f100fa 0x3420580010ab2 0x22000c00b0206)) (q (w 0x88c1a480bf02e6 0xacc007800104d2 0x82c20580070c6e 0xc008800b000a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  intro h3 h20 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h94 h106 h107 h110 h120 h122 h126 h188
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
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
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),Z2647,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u71 Z364 71),(R (R (R u93 Z1497 93) u94 94) u125 125),Z3323,(R u71 Z364 71)⟩,⟨(R u7 Z710 7),(R Z1842 u164 164),Z3943,(R u7 Z710 7)⟩,⟨(R u20 Z877 20),(R u60 Z2231 60),Z4094,(R u20 Z877 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1228 120),(R (R Z2748 u118 118) u125 125),(R u1 Z44 1)⟩,⟨(R Z464 u42 42),Z1589,Z3445,(R Z464 u42 42)⟩,⟨Z758,(R u101 Z1901 101),(R Z3972 u107 107),Z758⟩,⟨(R u20 Z922 20),(R u110 (R u106 Z2362 106) 110),(R Z4130 u63 63),(R u20 Z922 20)⟩⟩,⟨⟨Z182,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u120 (R Z2907 u118 118) 120),Z182⟩,⟨Z546,(R Z1653 u94 94),Z3752,Z546⟩,⟨Z780,(R u37 (R u7 Z1973 7) 37),Z4017,Z780⟩,⟨Z1053,(R (R (R Z2461 u46 46) u64 64) u176 176),Z1053,Z1053⟩⟩,⟨⟨(R u7 Z315 7),Z1391,Z3257,(R u7 Z315 7)⟩,⟨(R u93 Z628 93),(R u106 Z1752 106),Z3902,(R u93 Z628 93)⟩,⟨Z811,(R u120 Z2057 120),Z4044,Z811⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2588 u118 118) u122 122),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u20 Z1187 20),(R u60 Z2655 60),(R u65 Z23 65)⟩,⟨Z387,Z1558,Z3376,Z387⟩,⟨(R u7 Z722 7),Z1849,(R Z3952 u107 107),(R u7 Z722 7)⟩,⟨Z882,Z2241,Z4107,Z882⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R (R u54 (R Z2776 u53 53) 54) u56 56),(R u65 Z71 65)⟩,⟨Z497,(R u93 Z1594 93),Z3550,Z497⟩,⟨Z764,(R u54 (R u37 Z1908 37) 54),(R Z3979 u63 63),Z764⟩,⟨(R Z964 u84 84),(R (R u110 Z2379 110) u126 126),(R Z4142 u107 107),(R Z964 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z1341,(R u120 (R Z2911 u118 118) 120),(R Z191 u84 84)⟩,⟨(R (R Z571 u28 28) u140 140),Z1657,Z3810,(R (R Z571 u28 28) u140 140)⟩,⟨Z791,(R u101 (R u71 Z1999 71) 101),Z4024,Z791⟩,⟨(R u93 Z1060 93),Z2486,(R u93 Z1060 93),(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 Z320 71),Z1423,(R Z3261 u125 125),(R u71 Z320 71)⟩,⟨(R u93 Z644 93),Z1757,Z3914,(R u93 Z644 93)⟩,⟨(R u65 Z843 65),(R u110 (R u106 Z2144 106) 110),Z4067,(R u65 Z843 65)⟩,⟨(R u7 Z1137 7),(R (R Z2593 u118 118) u122 122),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u20 Z1199 20),(R u60 (R u20 Z2667 20) 60),(R u65 Z32 65)⟩,⟨Z441,(R u93 Z1580 93),Z3385,Z441⟩,⟨(R u71 Z739 71),Z1867,(R Z3959 u63 63),(R u71 Z739 71)⟩,⟨Z907,(R u106 Z2262 106),(R Z4116 u107 107),Z907⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 (R u93 Z1280 93) 121),(R u120 Z2834 120),(R u71 (R u65 Z126 65) 71)⟩,⟨Z509,Z1606,Z3613,Z509⟩,⟨Z770,(R u110 (R u101 Z1933 101) 110),Z4004,Z770⟩,⟨(R u20 Z982 20),(R (R Z2408 u45 45) u63 63),(R Z4152 u63 63),(R u20 Z982 20)⟩⟩,⟨⟨Z284,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u121 Z2942 121),Z284⟩,⟨Z592,(R u101 (R u65 Z1703 65) 101),Z3823,Z592⟩,⟨Z797,Z2029,Z4029,Z797⟩,⟨Z1088,(R u121 Z2525 121),Z1088,Z1088⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1444 u84 84) u124 124),Z3300,(R u71 (R Z333 u69 69) 71)⟩,⟨Z663,Z1773,(R Z3924 u107 107),Z663⟩,⟨Z859,(R (R (R Z2191 u41 41) u59 59) u171 171),Z4073,Z859⟩,⟨(R u7 Z1149 7),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1217 120),(R u120 Z2685 120),(R u1 Z37 1)⟩,⟨Z452,Z1584,Z3412,Z452⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),Z3965,(R u71 Z746 71)⟩,⟨(R Z913 u84 84),(R u110 (R u101 Z2304 101) 110),Z4120,(R Z913 u84 84)⟩⟩,⟨⟨(R u20 Z158 20),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2843,(R u20 Z158 20)⟩,⟨Z522,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3665,Z522⟩,⟨Z775,(R u110 (R u101 Z1940 101) 110),Z4010,Z775⟩,⟨(R (R (R u20 Z995 20) u28 28) u148 148),Z2435,(R (R (R u20 Z995 20) u28 28) u148 148),(R (R (R u20 Z995 20) u28 28) u148 148)⟩⟩,⟨⟨Z293,Z1377,(R u121 Z3036 121),Z293⟩,⟨(R Z596 u74 74),(R (R Z1734 u33 33) u42 42),Z3866,(R Z596 u74 74)⟩,⟨Z802,(R u120 Z2051 120),Z4038,Z802⟩,⟨Z1108,Z2541,Z1108,Z1108⟩⟩,⟨⟨(R u7 Z340 7),(R u93 Z1487 93),Z3318,(R u7 Z340 7)⟩,⟨Z680,Z1819,(R Z3938 u63 63),Z680⟩,⟨(R u20 Z868 20),Z2223,Z4083,(R u20 Z868 20)⟩,⟨(R u71 Z1167 71),Z2642,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1175 71),(R u60 Z2649 60),(R u65 Z19 65)⟩,⟨(R u71 Z365 71),(R (R (R u93 Z1498 93) u94 94) u125 125),Z3328,(R u71 Z365 71)⟩,⟨(R u7 Z713 7),(R Z1843 u164 164),Z3945,(R u7 Z713 7)⟩,⟨(R u20 Z878 20),Z2232,(R Z4102 u63 63),(R u20 Z878 20)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u62 (R u54 Z2770 54) 62),(R u65 Z64 65)⟩,⟨(R Z465 u42 42),(R u93 Z1590 93),Z3446,(R Z465 u42 42)⟩,⟨Z759,(R u101 (R Z1904 u69 69) 101),Z3973,Z759⟩,⟨(R u20 Z924 20),(R u110 (R u106 Z2366 106) 110),(R Z4131 u63 63),(R u20 Z924 20)⟩⟩,⟨⟨Z185,(R (R Z1338 u74 74) u122 122),(R u120 (R Z2908 u118 118) 120),Z185⟩,⟨Z557,(R Z1654 u94 94),Z3753,Z557⟩,⟨Z785,(R u37 (R u7 Z1974 7) 37),Z4019,Z785⟩,⟨(R u93 Z1054 93),(R u110 Z2463 110),(R u93 Z1054 93),(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z316 7),Z1392,(R Z3258 u125 125),(R u7 Z316 7)⟩,⟨(R u93 Z631 93),(R u106 Z1753 106),Z3904,(R u93 Z631 93)⟩,⟨(R u1 Z814 1),Z2059,Z4045,(R u1 Z814 1)⟩,⟨Z1129,(R (R Z2589 u118 118) u122 122),Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z1193 20),(R u60 (R u20 Z2656 20) 60),(R u65 Z25 65)⟩,⟨(R u1 Z389 1),Z1559,Z3380,(R u1 Z389 1)⟩,⟨(R u7 Z723 7),Z1864,Z3953,(R u7 Z723 7)⟩,⟨Z895,(R u60 Z2242 60),Z4108,Z895⟩⟩,⟨⟨(R Z87 u74 74),(R u121 (R u93 Z1274 93) 121),Z2806,(R Z87 u74 74)⟩,⟨Z499,(R u93 Z1595 93),Z3609,Z499⟩,⟨Z765,(R u37 Z1909 37),Z3999,Z765⟩,⟨(R Z966 u84 84),Z2382,(R (R Z4146 u63 63) u107 107),(R Z966 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z1358,(R u121 Z2936 121),(R Z192 u84 84)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1658 u94 94),Z3811,(R (R Z572 u28 28) u140 140)⟩,⟨Z794,(R u101 (R u71 Z2000 71) 101),(R Z4026 u107 107),Z794⟩,⟨(R u93 Z1064 93),(R u121 Z2516 121),(R u93 Z1064 93),(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z321 71),Z1426,(R Z3263 u125 125),(R u71 Z321 71)⟩,⟨(R Z647 u69 69),(R u106 Z1758 106),Z3916,(R Z647 u69 69)⟩,⟨(R u65 Z847 65),(R u110 (R u106 Z2148 106) 110),Z4069,(R u65 Z847 65)⟩,⟨(R u7 Z1139 7),Z2594,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1206 u56 56),(R u120 Z2674 120),(R u65 Z33 65)⟩,⟨Z443,(R u93 Z1581 93),Z3386,Z443⟩,⟨(R u71 Z740 71),(R u37 Z1873 37),Z3961,(R u71 Z740 71)⟩,⟨Z908,(R u106 Z2264 106),(R Z4117 u107 107),Z908⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1288,(R u120 Z2836 120),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z514 u3 3),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3635,(R Z514 u3 3)⟩,⟨Z771,(R u101 Z1935 101),Z4005,Z771⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),Z2411,Z4153,(R (R (R u20 Z991 20) u28 28) u148 148)⟩⟩,⟨⟨Z285,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2943 121),Z285⟩,⟨(R Z593 u74 74),(R u101 (R u65 Z1704 65) 101),Z3824,(R Z593 u74 74)⟩,⟨Z798,(R Z2034 u56 56),(R Z4033 u63 63),Z798⟩,⟨(R u54 Z1089 54),(R u121 Z2529 121),(R u54 Z1089 54),(R u54 Z1089 54)⟩⟩,⟨⟨Z334,(R (R Z1445 u84 84) u124 124),(R u120 Z3310 120),Z334⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z1813 u107 107),Z3926,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z864,(R (R (R Z2193 u41 41) u59 59) u171 171),Z4074,Z864⟩,⟨(R u71 Z1161 71),(R (R Z2619 u59 59) u179 179),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,(R (R Z2697 u84 84) u124 124),(R u1 Z38 1)⟩,⟨Z454,Z1585,Z3417,Z454⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),Z3967,(R u71 Z748 71)⟩,⟨Z917,(R u110 (R u101 Z2311 101) 110),Z4121,Z917⟩⟩,⟨⟨(R u20 Z160 20),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u120 Z2892 120),(R u20 Z160 20)⟩,⟨Z525,Z1639,Z3668,Z525⟩,⟨Z776,Z1958,Z4011,Z776⟩,⟨(R (R (R u20 Z996 20) u28 28) u148 148),(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R (R u20 Z996 20) u28 28) u148 148),(R (R (R u20 Z996 20) u28 28) u148 148)⟩⟩,⟨⟨(R Z295 u69 69),Z1388,(R u121 Z3038 121),(R Z295 u69 69)⟩,⟨(R Z598 u74 74),(R (R Z1737 u33 33) u42 42),Z3868,(R Z598 u74 74)⟩,⟨Z803,(R u120 Z2053 120),Z4040,Z803⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z2565 u49 49) u58 58) u178 178),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),(R u93 Z1490 93),Z3319,(R u7 Z342 7)⟩,⟨(R u110 Z682 110),Z1822,Z3939,(R u110 Z682 110)⟩,⟨Z869,Z2228,(R Z4088 u107 107),Z869⟩,⟨(R u71 Z1169 71),Z2643,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1182,Z2650,(R u65 Z21 65)⟩,⟨(R u71 Z368 71),(R (R u93 Z1499 93) u125 125),Z3353,(R u71 Z368 71)⟩,⟨(R u7 Z714 7),(R Z1844 u164 164),Z3947,(R u7 Z714 7)⟩,⟨(R u20 Z879 20),(R u60 Z2233 60),Z4103,(R u20 Z879 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u93 Z1268 93) 121),(R u62 (R u54 Z2771 54) 62),(R u65 Z67 65)⟩,⟨Z493,(R u93 Z1591 93),Z3469,Z493⟩,⟨Z761,Z1905,Z3974,Z761⟩,⟨(R u20 Z926 20),(R u110 (R u106 Z2368 106) 110),(R Z4140 u107 107),(R u20 Z926 20)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u120 (R Z2909 u118 118) 120),(R Z188 u84 84)⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1655 u94 94),Z3756,(R (R Z569 u28 28) u140 140)⟩,⟨Z787,(R u101 (R u71 Z1988 71) 101),Z4021,Z787⟩,⟨Z1056,(R u110 Z2465 110),Z1056,Z1056⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1393,(R Z3259 u125 125),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u93 Z635 93),Z1754,Z3906,(R u93 Z635 93)⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R u121 (R u106 Z2096 106) 121),(R Z4049 u63 63),(R (R (R Z833 u25 25) u49 49) u145 145)⟩,⟨(R u7 Z1132 7),(R Z2591 u122 122),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u20 Z1194 20),(R u20 Z2657 20),(R u65 Z26 65)⟩,⟨(R u65 Z424 65),(R (R Z1577 u29 29) u63 63),Z3382,(R u65 Z424 65)⟩,⟨(R u7 Z725 7),Z1865,Z3954,(R u7 Z725 7)⟩,⟨Z897,(R u60 Z2243 60),Z4109,Z897⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1276 121),(R (R (R Z2830 u53 53) u56 56) u63 63),(R u71 (R u65 Z115 65) 71)⟩,⟨Z500,Z1598,Z3610,Z500⟩,⟨Z768,(R u54 (R u37 Z1911 37) 54),Z4000,Z768⟩,⟨(R u20 Z971 20),Z2389,Z4147,(R u20 Z971 20)⟩⟩,⟨⟨Z247,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u121 Z2937 121),Z247⟩,⟨Z582,(R u101 (R u65 Z1692 65) 101),Z3820,Z582⟩,⟨Z795,Z2011,Z4027,Z795⟩,⟨(R Z1072 u69 69),(R u121 Z2519 121),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z327 71),Z1432,(R u120 Z3298 120),(R u71 Z327 71)⟩,⟨Z652,Z1761,Z3919,Z652⟩,⟨(R u65 Z849 65),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R Z4071 u107 107),(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z2615 u49 49) u59 59) u179 179),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1210,Z2676,(R (R u65 Z34 65) u69 69)⟩,⟨Z446,(R u93 Z1582 93),Z3388,Z446⟩,⟨(R u71 Z742 71),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3962,(R u71 Z742 71)⟩,⟨Z909,Z2267,Z4118,Z909⟩⟩,⟨⟨Z141,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u120 Z2837 120),Z141⟩,⟨(R Z515 u3 3),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3661,(R Z515 u3 3)⟩,⟨Z772,(R u110 (R u101 Z1936 101) 110),Z4007,Z772⟩,⟨(R (R (R u20 Z992 20) u28 28) u148 148),Z2418,(R Z4157 u63 63),(R (R (R u20 Z992 20) u28 28) u148 148)⟩⟩,⟨⟨Z287,Z1372,(R u121 Z2944 121),Z287⟩,⟨(R Z594 u74 74),Z1712,Z3825,(R Z594 u74 74)⟩,⟨Z800,(R Z2035 u56 56),Z4035,Z800⟩,⟨(R (R Z1097 u30 30) u150 150),(R u121 Z2532 121),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1446 u84 84) u124 124),(R (R Z3313 u124 124) u126 126),(R u7 Z336 7)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z1817 u107 107),Z3928,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u20 Z865 20),(R (R (R Z2194 u41 41) u59 59) u171 171),(R Z4078 u63 63),(R u20 Z865 20)⟩,⟨(R u71 Z1163 71),Z2633,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z1223 120),(R u101 Z2742 101),(R u1 Z40 1)⟩,⟨Z457,Z1586,Z3425,Z457⟩,⟨(R u71 Z749 71),(R u101 Z1898 101),Z3968,(R u71 Z749 71)⟩,⟨(R u20 Z919 20),(R u101 Z2317 101),Z4122,(R u20 Z919 20)⟩⟩,⟨⟨(R u20 Z161 20),Z1316,(R u120 Z2904 120),(R u20 Z161 20)⟩,⟨(R Z541 u107 107),Z1649,Z3670,(R Z541 u107 107)⟩,⟨Z777,(R u37 (R u7 Z1962 7) 37),Z4012,Z777⟩,⟨Z1023,(R (R (R Z2458 u46 46) u64 64) u176 176),Z1023,Z1023⟩⟩,⟨⟨(R Z298 u69 69),Z1389,(R u121 Z3040 121),(R Z298 u69 69)⟩,⟨Z599,(R u106 Z1749 106),Z3896,Z599⟩,⟨Z804,(R u120 Z2054 120),(R Z4042 u107 107),Z804⟩,⟨(R (R Z1126 u94 94) u118 118),Z2571,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u93 Z1495 93) u94 94) u125 125),Z3321,(R u7 Z343 7)⟩,⟨(R (R Z699 u74 74) u94 94),Z1831,Z3941,(R (R Z699 u74 74) u94 94)⟩,⟨(R u20 Z875 20),(R u60 Z2229 60),Z4090,(R u20 Z875 20)⟩,⟨(R u71 Z1171 71),Z2645,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1184,(R u20 Z2651 20),(R u65 Z22 65)⟩,⟨Z386,Z1553,Z3372,Z386⟩,⟨(R u7 Z719 7),Z1845,Z3948,(R u7 Z719 7)⟩,⟨Z881,(R u60 Z2240 60),(R Z4106 u107 107),Z881⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1270 121),(R u62 (R u54 Z2773 54) 62),(R u65 Z68 65)⟩,⟨Z496,(R u93 Z1592 93),Z3547,Z496⟩,⟨Z762,(R u37 Z1906 37),Z3975,Z762⟩,⟨Z961,(R u110 (R u106 Z2373 106) 110),(R Z4141 u107 107),Z961⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u120 Z2910 120),(R Z190 u84 84)⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1656 u94 94),Z3757,(R (R Z570 u28 28) u140 140)⟩,⟨Z790,(R u101 (R u71 Z1997 71) 101),Z4022,Z790⟩,⟨(R u93 Z1058 93),(R u110 Z2472 110),(R u93 Z1058 93),(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 Z319 71),Z1421,(R Z3260 u125 125),(R u71 Z319 71)⟩,⟨(R u93 Z637 93),(R u106 Z1755 106),Z3910,(R u93 Z637 93)⟩,⟨(R u65 Z840 65),(R u121 (R u106 Z2100 106) 121),Z4066,(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R (R Z2592 u118 118) u122 122),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u60 (R u20 Z2662 20) 60),(R u65 Z31 65)⟩,⟨(R Z436 u74 74),(R (R Z1579 u29 29) u63 63),Z3384,(R Z436 u74 74)⟩,⟨(R u71 Z733 71),Z1866,Z3955,(R u71 Z733 71)⟩,⟨Z899,(R u106 Z2260 106),(R Z4113 u63 63),Z899⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u93 Z1279 93) 121),(R u120 Z2833 120),(R u71 (R u65 Z125 65) 71)⟩,⟨Z503,Z1604,Z3612,Z503⟩,⟨Z769,(R u54 (R u37 Z1915 37) 54),Z4002,Z769⟩,⟨(R u20 Z977 20),(R (R Z2406 u45 45) u63 63),Z4148,(R u20 Z977 20)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u121 Z2938 121),(R Z270 u5 5)⟩,⟨Z591,(R u101 (R u65 Z1698 65) 101),Z3821,Z591⟩,⟨Z796,Z2022,Z4028,Z796⟩,⟨Z1076,(R u121 Z2523 121),Z1076,Z1076⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1442 u84 84) u124 124),(R u120 Z3299 120),(R u71 Z330 71)⟩,⟨Z653,Z1765,Z3920,Z653⟩,⟨(R u65 Z856 65),Z2188,Z4072,(R u65 Z856 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1212 120),(R u120 Z2679 120),Z35⟩,⟨Z451,(R u93 Z1583 93),Z3390,Z451⟩,⟨(R u71 Z745 71),(R u101 Z1890 101),Z3963,(R u71 Z745 71)⟩,⟨Z910,(R (R Z2274 u107 107) u124 124),Z4119,Z910⟩⟩,⟨⟨(R u20 Z155 20),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R u120 Z2841 120),(R u20 Z155 20)⟩,⟨Z520,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3663,Z520⟩,⟨Z774,(R u101 Z1938 101),(R Z4009 u107 107),Z774⟩,⟨(R (R (R u20 Z994 20) u28 28) u148 148),(R Z2430 u107 107),(R Z4161 u63 63),(R (R (R u20 Z994 20) u28 28) u148 148)⟩⟩,⟨⟨Z290,Z1373,(R (R (R u121 Z2945 121) u122 122) u125 125),Z290⟩,⟨(R Z595 u74 74),Z1728,Z3854,(R Z595 u74 74)⟩,⟨Z801,(R u120 Z2049 120),Z4037,Z801⟩,⟨Z1103,Z2537,Z1103,Z1103⟩⟩,⟨⟨(R u7 Z339 7),(R u93 Z1485 93),Z3317,(R u7 Z339 7)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z1818,Z3930,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u20 Z866 20),(R (R Z2195 u59 59) u171 171),Z4080,(R u20 Z866 20)⟩,⟨(R u71 Z1165 71),Z2641,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1224 120),(R u101 Z2745 101),(R u1 Z43 1)⟩,⟨(R Z462 u42 42),Z1588,Z3427,(R Z462 u42 42)⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),Z3970,(R u71 Z751 71)⟩,⟨(R u20 Z921 20),(R u110 (R u106 Z2356 106) 110),Z4123,(R u20 Z921 20)⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1336 u94 94) u122 122),(R u120 (R Z2906 u118 118) 120),(R Z163 u3 3)⟩,⟨(R Z545 u107 107),Z1652,Z3689,(R Z545 u107 107)⟩,⟨Z778,(R u37 (R u7 Z1971 7) 37),(R Z4016 u63 63),Z778⟩,⟨(R u93 Z1051 93),(R (R Z2460 u64 64) u176 176),(R u93 Z1051 93),(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z306 7),Z1390,Z3244,(R u7 Z306 7)⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),Z1750,Z3898,(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨Z808,(R u120 Z2056 120),Z4043,Z808⟩,⟨(R (R Z1127 u94 94) u118 118),Z2583,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u93 Z1496 93) u94 94) u125 125),Z3322,(R u7 Z344 7)⟩,⟨Z705,(R Z1839 u164 164),Z3942,Z705⟩,⟨(R u20 Z876 20),Z2230,Z4092,(R u20 Z876 20)⟩,⟨(R u71 Z1172 71),Z2646,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
