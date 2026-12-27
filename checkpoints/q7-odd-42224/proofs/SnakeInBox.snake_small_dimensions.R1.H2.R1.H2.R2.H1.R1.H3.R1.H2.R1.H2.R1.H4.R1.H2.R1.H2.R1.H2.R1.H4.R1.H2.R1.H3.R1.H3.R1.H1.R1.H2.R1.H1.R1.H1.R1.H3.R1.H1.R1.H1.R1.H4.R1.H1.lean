import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2477524 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 6778331173) (lf 128107668906181) (lf 69826438324327)) (node (node (lf 918828891648401540) (lf 15302516836) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 6107603027) (lf 8389607484)) (node (lf 2080579607) (lf 106114751766697) (lf 69825364418591) (lf 3211553)) (node (lf 4228112407) (lf 140200686117039) (lf 56631426072614) (lf 3252619))) (node (node (node (lf 4630585349) (lf 13087752250) (lf 4630585349) (lf 4630585349)) (lf 2751782947) (lf 1679555) (lf 7382859824)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 33538393350181) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 18143619751945) (lf 507942) (lf 6510329936) (lf 3326257)) (node (lf 53328528793629) (lf 9445602264933327044768) (lf 128108541313192) (lf 15033491552))) (node (node (node (lf 40133852209157) (lf 14362869846) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 15906513101) (lf 1859795)) (node (lf 14027202705) (lf 3288719403) (lf 123159866687640) (lf 3219847)) (node (lf 1269787) (lf 549473243359428634) (lf 7181475939) (lf 3342661)) (node (lf 88521223381137) (lf 11953940561512800755716) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 1958095) (lf 8255266875)) (node (lf 46731190509587) (lf 12819226791) (lf 15101173917) (lf 3211535)) (node (lf 981886983952621714) (lf 8389107757) (lf 59380406698020) (lf 3211615)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 130307900350637) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (lf 6778298373) (lf 7969930299079227113608) (lf 140203773485287)) (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 129204361732267) (lf 6107586579) (lf 140754468946156)) (node (lf 5838725143) (lf 797232803100295312) (lf 123710025195735) (lf 3178789)) (node (lf 10805829787) (lf 1144019871287591070) (lf 9076870068535266394310) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 12482936890) (lf 11074084997) (lf 11074084997)) (lf 3154436131) (lf 1925327) (lf 7248412720)) (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 3984712917445207425036) (lf 51682885550102) (lf 9445881518900173848766)) (node (lf 17593863929864) (lf 106115288604825) (lf 6510215200) (lf 3277117)) (node (lf 53328528777233) (lf 1728707) (lf 8255283307) (lf 17046757502))) (node (node (node (lf 40134926016521) (lf 16913006716) (lf 40134926016521) (lf 40134926016521)) (lf 26391030841352) (lf 13758931085) (lf 17114783975)) (node (lf 1812111379) (lf 3154468903) (lf 8255168603) (lf 3285391)) (node (lf 10404224882845128286226) (lf 855786745484361882) (lf 13060772241828668530722) (lf 3293511)) (node (lf 123705863938193) (lf 125907571875973) (lf 59930565189677) (lf 139648178307096))) (node (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289417) (lf 6510223437) (lf 16980599019)) (node (lf 46731190542357) (lf 1450033) (lf 123159933714588) (lf 3326223)) (node (lf 33537319477269) (lf 1564735) (lf 130307766132933) (lf 3318163)) (node (lf 15235113123) (lf 44535120453641) (lf 130307497500845) (lf 94569274638376)))) (node (node (node (node (lf 1335431) (lf 11543412780) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 8560262142083443753096) (lf 1076488969238724782)) (node (node (lf 1433745) (lf 15033172052) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 46734814781461) (lf 69826438225983)) (node (lf 118208171548823) (lf 102266595197074) (lf 140202833862815) (lf 3309863)) (node (lf 12819095707) (lf 141300197744825) (lf 9076870068535266164902) (lf 12483354682))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 1053962173398220994) (lf 8188084306)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 130303739076749) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 119309428007063) (lf 34638710399019) (lf 15101321377) (lf 3244351)) (node (lf 10625756950164884652048) (lf 55530505183301) (lf 4501501009324950700074) (lf 102264782405656))) (node (node (node (lf 9740205152083120300036) (lf 1695939) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 92919941079177) (lf 1695823) (lf 2056315)) (node (lf 12013723795) (lf 7449468967) (lf 1794259) (lf 3178761)) (node (lf 87421711769747) (lf 1126002723126591642) (lf 15772475619) (lf 3244363)) (node (lf 123708011454617) (lf 1630279) (lf 7315693613) (lf 12886179868))) (node (node (node (lf 9887797121271134789636) (lf 139651399532616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560081976655523119240) (lf 6510223377) (lf 17114816731)) (node (lf 1946329093) (lf 26941055115281) (lf 1826911) (lf 3227927)) (node (lf 10537361549) (lf 69823216705583) (lf 1044961022799544484) (lf 3342691)) (node (lf 2751766563) (lf 40136872591368) (lf 1135037413930401964) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 126455380754476) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 876623) (lf 7449976881)) (node (node (lf 1433759) (lf 17046683732) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 46734747664404) (lf 69826371108926)) (node (lf 1253401) (lf 294932) (lf 8265145767599913156766) (lf 3260715)) (node (lf 14966841503) (lf 869299194036617376) (lf 128108608430249) (lf 1105999))) (node (node (node (lf 1630343) (lf 13423345736) (lf 1630343) (lf 1630343)) (lf 1035920284480454790) (lf 7315497029) (lf 2023603)) (node (lf 11879456905) (lf 1062946280693907596) (lf 123709622509721) (lf 141304157438144)) (node (lf 972878685320454294) (lf 279256166205571098) (lf 17248821457) (lf 3178821)) (node (lf 123705863954589) (lf 55531042086981) (lf 16846282987) (lf 10201194520))) (node (node (node (lf 92919001325701) (lf 15302418532) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335497) (lf 909391) (lf 8389615675)) (node (lf 945853788618670227) (lf 16040468655) (lf 16980386011) (lf 3178765)) (node (lf 102815008776339) (lf 33539064438813) (lf 59930162520133) (lf 3244369)) (node (lf 2617548835) (lf 1468229559387799623) (lf 59930162339885) (lf 13892812828))) (node (node (node (lf 112711552868493) (lf 14362992726) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 941365585509941392) (lf 2072701)) (node (lf 1237015) (lf 11215841098488869093392) (lf 53332690001951) (lf 3195163)) (node (lf 2214846487) (lf 11732696719070832476190) (lf 61029808365639) (lf 3211631)) (node (lf 3020234789) (lf 114912455614601) (lf 7449960495) (lf 117659019165736))))) (node (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 128107132035209) (lf 69826438324271)) (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 10994736881380318609451) (lf 5704933395) (lf 8389492796)) (node (lf 5838675991) (lf 97318390276241) (lf 105784551419033653416149022) (lf 3244321)) (node (lf 6375596055) (lf 140200686117023) (lf 60480052314150) (lf 3187075))) (node (node (node (lf 2483200005) (lf 109963645616186) (lf 2483200005) (lf 2483200005)) (lf 3154452519) (lf 1794253) (lf 60480387940400)) (node (node (lf 1140957193) (lf 139652339056726) (lf 1140957193) (lf 1140957193)) (lf 59926672416805) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 17593863946260) (lf 507926) (lf 6510329888) (lf 3178813)) (node (lf 53328528793625) (lf 1153027619828400288) (lf 128108407095464) (lf 15301927012))) (node (node (node (lf 40134925950981) (lf 15033958496) (lf 40134925950981) (lf 40134925950981)) (lf 26940786647049) (lf 14027432077) (lf 1859763)) (node (lf 7674638256168252833928) (lf 3288719399) (lf 123159866572952) (lf 3227907)) (node (lf 32437673631771) (lf 105015911211163) (lf 6778806307) (lf 3211591)) (node (lf 106113677893785) (lf 11953940565911115702276) (lf 7315742821) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160357) (lf 1712209) (lf 8255135803)) (node (lf 5704425491) (lf 16040452263) (lf 16980385949) (lf 3244303)) (node (lf 1286173) (lf 8389107741) (lf 55531914428452) (lf 3244383)) (node (lf 11476967587) (lf 1646665) (lf 139104127639725) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 131407411994799)) (node (node (lf 1216014783430770704) (lf 17046683727) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 102815948431523) (lf 12470404365078758055954) (lf 2089087)) (node (lf 10256777031044749778962) (lf 864788446912512144) (lf 140202833862875) (lf 3227941)) (node (lf 12819112095) (lf 1144019321196232862) (lf 9076870068535266394278) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 117660227125306) (lf 13221568645) (lf 13221568645)) (lf 6912532515) (lf 1794243) (lf 1007715)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 88520954929289) (lf 12886417576) (lf 15101321433) (lf 3309885)) (node (lf 53328528744465) (lf 1859779) (lf 7449960547) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 17047224446) (lf 40134926082057) (lf 40134926082057)) (lf 26391030824968) (lf 1941709) (lf 17114783959)) (node (lf 1812127763) (lf 4228243499) (lf 6376087579) (lf 3293443)) (node (lf 10404368998033204142098) (lf 1126004372998078634) (lf 15504023779) (lf 3342663)) (node (lf 123708011454621) (lf 125907840311429) (lf 68726792478765) (lf 92369446043676))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 128105521160329) (lf 6510223433) (lf 16980599003)) (node (lf 1677893637) (lf 26941189365801) (lf 138553499271324) (lf 3178773)) (node (lf 144131132739452940) (lf 4228341807) (lf 1062977070778040516) (lf 3342687)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 139104127393965) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 647245) (lf 1144045712696787118)) (node (node (lf 1695889) (lf 15301640276) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 5704925252) (lf 69827176546398)) (node (lf 118208171532435) (lf 4093943829) (lf 140202699612375) (lf 3326247)) (node (lf 14966579355) (lf 141300197744817) (lf 9076870067985174806694) (lf 1572999))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 1679437) (lf 2056439)) (node (node (lf 2951695242168969035784) (lf 138553901154406) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 792728653582860428) (lf 9076798002144061472918) (lf 141304224555201)) (node (lf 119307817394313) (lf 34638710399003) (lf 15101272273) (lf 3277119)) (node (lf 10625756950164750401552) (lf 55531042054213) (lf 16040960235) (lf 12886147096))) (node (node (node (lf 9740205152083657170948) (lf 1597524) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 101716705222823) (lf 663631) (lf 8523849851)) (node (lf 14161207443) (lf 7449600047) (lf 2056411) (lf 3211529)) (node (lf 102815008792731) (lf 4094124077) (lf 15504007331) (lf 3260747)) (node (lf 123708011454609) (lf 56630687899719) (lf 8389501005) (lf 13087506460))) (node (node (node (lf 86321394720901) (lf 688207) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 101553310987325458780586000) (lf 17114816699)) (node (lf 5704491029) (lf 3288703017) (lf 53332690034775) (lf 3277079)) (node (lf 10805813389) (lf 69823216705567) (lf 1062975421309026468) (lf 3178861)) (node (lf 55528088969251) (lf 43985364631560) (lf 1957999) (lf 11274936360)))) (node (node (node (node (lf 1089541) (lf 138550008840236) (lf 1089541) (lf 1089541)) (lf 774711505958748292) (lf 876635) (lf 7449747505)) (node (node (lf 1695903) (lf 123159664394326) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 5704810516) (lf 141304358887647)) (node (lf 18143619768341) (lf 4026826772) (lf 9371954918371161129118) (lf 3309867)) (node (lf 8191210140627843104918) (lf 1153027620231119024) (lf 128108474212521) (lf 1695879))) (node (node (node (lf 1122313) (lf 1572943) (lf 1122313) (lf 1122313)) (lf 1035923583015338118) (lf 5167947789) (lf 2056419)) (node (lf 14026940553) (lf 1062944631225090188) (lf 119311441666201) (lf 3162371)) (node (lf 972878684850667656) (lf 549473243426676778) (lf 9445746397715736690848) (lf 3195205)) (node (lf 106113677910169) (lf 46734412128261) (lf 16040943787) (lf 13892780056))) (node (node (node (lf 110511187370117) (lf 15436636262) (lf 110511187370117) (lf 110511187370117)) (lf 128105521160359) (lf 1712335) (lf 8523833451)) (node (lf 1677893651) (lf 11745452199) (lf 15101288605) (lf 3244301)) (node (lf 120409073901723) (lf 68723570860077) (lf 55531981545509) (lf 3342673)) (node (lf 2886000675) (lf 127008023060679) (lf 68726792233005) (lf 10469670940))) (node (node (node (lf 95118293049477) (lf 15033172047) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 1008921229322190992) (lf 68727732019261)) (node (lf 17044108140563) (lf 97318524526761) (lf 69825498701855) (lf 3244315)) (node (lf 4228128799) (lf 106115691405487) (lf 61029808136231) (lf 3244399)) (node (lf 24741763391493) (lf 128107668906183) (lf 8523735143) (lf 123156577386536))))) (node (node (node (node (node (lf 141839281831940) (lf 102266124582956) (lf 141839281831940) (lf 141839281831940)) (lf 3020201989) (lf 128107668906121) (lf 69826438291503)) (node (node (lf 647185) (lf 15436734566) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 6107619411) (lf 16980599021)) (node (lf 2080563219) (lf 106114751766673) (lf 105785658228184424664121374) (lf 3277089)) (node (lf 6375858207) (lf 140200551866543) (lf 131407277777095) (lf 3219847))) (node (node (node (lf 4630683653) (lf 12482895930) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1925325) (lf 60480387940400)) (node (node (lf 5435957261) (lf 125359358771296) (lf 5435957261) (lf 5435957261)) (lf 59927477755949) (lf 51682885648406) (lf 9445881521099733975230)) (node (lf 13745371906056) (lf 311318) (lf 53332622835744) (lf 3195197)) (node (lf 18143888220177) (lf 1614019) (lf 1925227) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 15302393956) (lf 22541666230281) (lf 22541666230281)) (lf 26391030841380) (lf 1679557) (lf 1728691)) (node (lf 1204243) (lf 4228259887) (lf 1794139) (lf 3252619)) (node (lf 32437539397651) (lf 102816351084699) (lf 7181492323) (lf 3227975)) (node (lf 123705863938201) (lf 125907840344261) (lf 8389501035) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 13422461000) (lf 110512261243017) (lf 110512261243017)) (lf 128104447385737) (lf 53331750395977) (lf 114248139091603012690067514)) (node (lf 15944596496389) (lf 16040583343) (lf 16980222109) (lf 3260687)) (node (lf 18143888236565) (lf 68723570745373) (lf 59380406452260) (lf 3277151)) (node (lf 11476983971) (lf 44535120453701) (lf 139104127590605) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 11543371820) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 8560262138234951729288) (lf 140203773485231)) (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 14698602707) (lf 69827243663423)) (node (lf 87421443301523) (lf 12550824099) (lf 140202833862871) (lf 3211559)) (node (lf 14966595743) (lf 106115691389105) (lf 8781695141208057757862) (lf 11275395112))) (node (node (node (lf 11074117765) (lf 123157785346106) (lf 11074117765) (lf 11074117765)) (lf 6912598055) (lf 1925315) (lf 1007699)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 8191327264458147414166) (lf 141304359002337)) (node (lf 119307817394327) (lf 12416516248) (lf 15101321425) (lf 3326269)) (node (lf 10625473221738958618640) (lf 1613893) (lf 8255299691) (lf 92369177608216))) (node (node (node (lf 9740061028098951421956) (lf 13423370312) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318121824421) (lf 1679501) (lf 16577781975)) (node (lf 369309464572100627) (lf 7449468971) (lf 549490837693284378) (lf 3326211)) (node (lf 10404369013426501156891) (lf 1126004372998078618) (lf 15772459235) (lf 3162443)) (node (lf 106113677861009) (lf 918844288368394372) (lf 8389501029) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 126457259802696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 53331750363153) (lf 16980598971)) (node (lf 46730922074117) (lf 3288719405) (lf 138553096503452) (lf 3227925)) (node (lf 88521223397517) (lf 4228341791) (lf 1062977070778040484) (lf 3195235)) (node (lf 1351717) (lf 43985364631620) (lf 1135037413930598604) (lf 12886278184)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 745549) (lf 1144045712428351662)) (node (node (lf 1302663) (lf 15435874388) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 5704925204) (lf 69827176546366)) (node (lf 711652314142883974) (lf 491556) (lf 140202699612319) (lf 3195179)) (node (lf 12819095703) (lf 141300197695665) (lf 128108608659657) (lf 1597575))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 5436448837) (lf 2023651)) (node (node (lf 9731940489) (lf 139653412798566) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 141304291885280)) (node (lf 828750302635278472) (lf 67624193466427) (lf 17248821465) (lf 3326271)) (node (lf 88521357631641) (lf 46734143692805) (lf 15906726115) (lf 13087473688))) (node (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 647239) (lf 8389615723)) (node (lf 12013756563) (lf 11879702695) (lf 1794203) (lf 3227913)) (node (lf 102814874558611) (lf 4094124061) (lf 15772442787) (lf 3342667)) (node (lf 8264866511433774596240) (lf 1468220762757857351) (lf 8389500973) (lf 109961632350236))) (node (node (node (lf 95117487743109) (lf 1695828) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123400) (lf 123709085524113) (lf 16846250171)) (node (lf 5704425477) (lf 3288702993) (lf 69825498701915) (lf 3326231)) (node (lf 87971467575436) (lf 8523341871) (lf 1062977070777794724) (lf 3195245)) (node (lf 3020202019) (lf 43985364615176) (lf 7449960551) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (lf 1026913085091496068) (lf 1486246157188972620) (lf 7315529777)) (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 26941055131685) (lf 1761367) (lf 140204578693311)) (node (lf 13745439023113) (lf 4026826772) (lf 1843297) (lf 3178801)) (node (lf 1318945) (lf 1153027620231119008) (lf 128108541542600) (lf 1106004))) (node (node (node (lf 22541129293829) (lf 1695936) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 14027432133) (lf 2056403)) (node (lf 11879587985) (lf 1062946280693858444) (lf 123709622395033) (lf 3187075)) (node (lf 7969822190145161576584) (lf 549473243426676762) (lf 1859683) (lf 3227973)) (node (lf 123705863954585) (lf 55531042021381) (lf 15772442795) (lf 10201235480))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 97318121808009) (lf 1695943) (lf 8523833435)) (node (lf 46730922074131) (lf 12819226795) (lf 16980336797) (lf 3326221)) (node (lf 120409073868947) (lf 68723570860061) (lf 59930162274341) (lf 3277139)) (node (lf 6644097059) (lf 7896134315035445444742) (lf 110016824868412175078228012) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1728595) (lf 8389607532)) (node (lf 1677910035) (lf 106114751783085) (lf 69825364451415) (lf 3277083)) (node (lf 6375612447) (lf 106115691405471) (lf 60480052543558) (lf 3285391)) (node (lf 55528357437477) (lf 128106595147913) (lf 7449927727) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 12886310956) (lf 1106053) (lf 1106053)) (lf 6778363941) (lf 8560262142083443769540) (lf 110621361574202983892762670)) (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 5839151123) (lf 17249050861)) (node (lf 5838659603) (lf 106114751733905) (lf 105785658223678075989245982) (lf 3326241)) (node (lf 3468267126628559306774) (lf 140200551866527) (lf 128108608413863) (lf 3277179))) (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 6912548903) (lf 1794255) (lf 7382630448)) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (lf 59927477723173) (lf 47834259308566) (lf 9445881521099197104318)) (node (lf 17593863946248) (lf 4161060886) (lf 53332622835744) (lf 3244349)) (node (lf 53328528777241) (lf 1630403) (lf 7449976939) (lf 16912539772))) (node (node (node (lf 40133852274697) (lf 15436611686) (lf 40133852274697) (lf 40133852274697)) (lf 22542538801160) (lf 15906480325) (lf 1126035161941164210)) (node (lf 1543675923) (lf 7449485359) (lf 6376087635) (lf 3260675)) (node (lf 50031738724379) (lf 138001260044443) (lf 6913024035) (lf 3260743)) (node (lf 106113677893777) (lf 112713432342661) (lf 7315742765) (lf 138548666662936))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521225897) (lf 5436448841) (lf 17114833147)) (node (lf 1946361877) (lf 8781505959783715651750) (lf 138553499271372) (lf 3293455)) (node (lf 33537051025429) (lf 11658900734477227884572) (lf 130307497681093) (lf 3293535)) (node (lf 12013854883) (lf 40136939708425) (lf 139104127590573) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 13892943916) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 1302673) (lf 14362001492) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 14430134419) (lf 69827243532351)) (node (lf 118207768879251) (lf 12550824083) (lf 123710025162911) (lf 3227943)) (node (lf 10671579287) (lf 106115691389089) (lf 9076843046387410583718) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 125356808634426) (lf 13221601413) (lf 13221601413)) (lf 10847144907794660253730) (lf 1925339) (lf 811091)) (node (node (lf 5436088337) (lf 138553766936676) (lf 5436088337) (lf 5436088337)) (lf 95119232770189) (lf 9076798002144061571222) (lf 141304359002305)) (node (lf 101715094462601) (lf 1531963) (lf 17248821471) (lf 3211583)) (node (lf 10625756950164884652056) (lf 46734412161093) (lf 7449960491) (lf 94568200896536))) (node (node (node (lf 9740205143287027277828) (lf 1597519) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716168335525) (lf 15906480269) (lf 139654554501334)) (node (lf 10403111059) (lf 4228243495) (lf 1827035) (lf 3350935)) (node (lf 10404369013426501148690) (lf 1126004372998013082) (lf 15369789603) (lf 3195211)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 7315693645) (lf 102265050841116))) (node (node (node (lf 9887797121270329483268) (lf 138551887888456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123428) (lf 5436416017) (lf 17114816747)) (node (lf 5704458261) (lf 3288719401) (lf 138553499156636) (lf 3211543)) (node (lf 10805813403) (lf 8523341883) (lf 8707908163813707907236) (lf 3228003)) (node (lf 24741763391523) (lf 360328107062231048) (lf 1067481769849749676) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (lf 125905424130181) (lf 745551) (lf 7449976913)) (node (node (lf 1433735) (lf 16912449620) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 46734747664404) (lf 69827176415294)) (node (lf 963857191810515078) (lf 491540) (lf 140202699579551) (lf 3244331)) (node (lf 14966579351) (lf 141300197630113) (lf 128108608659625) (lf 13422878792))) (node (node (node (lf 1368199) (lf 1597632) (lf 1368199) (lf 1368199)) (lf 783718705347707014) (lf 7315529805) (lf 2023635)) (node (node (lf 14026940557) (lf 139654889193596) (lf 14026940557) (lf 14026940557)) (lf 8707655931444491223180) (lf 123709622509769) (lf 141304291655872)) (node (lf 972865490711134344) (lf 67624059232299) (lf 15101272225) (lf 3350935)) (node (lf 106113677910173) (lf 55530236715013) (lf 15906726059) (lf 109961363914776))) (node (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289447) (lf 778319) (lf 8389615707)) (node (lf 14161240211) (lf 12819243183) (lf 14967070875) (lf 3326217)) (node (lf 120409073885339) (lf 8389107771) (lf 1876069) (lf 3178833)) (node (lf 1335331) (lf 1468229558850879559) (lf 7315497005) (lf 10469629980))) (node (node (node (lf 95118293082253) (lf 14362001487) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 1008921229322191048) (lf 16846119099)) (node (lf 83418980732527781374738436) (lf 3288670225) (lf 69825498701911) (lf 3162395)) (node (lf 1302559) (lf 8523341855) (lf 1892455) (lf 3342701)) (node (lf 6778298403) (lf 110514274869385) (lf 8523735147) (lf 11274977320)))) (node (node (node (node (lf 2483101701) (lf 12886425658) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1695949) (lf 7382859856)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 52232641470487) (lf 140204310257855)) (node (lf 18143619768329) (lf 4228177943) (lf 53332689952801) (lf 3244337)) (node (lf 18144022470681) (lf 1153027620231053472) (lf 128108541542568) (lf 14362402902))) (node (node (node (lf 22541666164741) (lf 1572948) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 1712333) (lf 2056371)) (node (lf 14027071633) (lf 1433647) (lf 123159866687688) (lf 3195139)) (node (lf 972878685320454280) (lf 549472143847800858) (lf 6913040483) (lf 3293509)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 9224444023324234498218) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289445) (lf 1827023) (lf 8523833403)) (node (lf 1946329107) (lf 16040452267) (lf 16980385997) (lf 3162383)) (node (lf 981871590655615122) (lf 4094009373) (lf 59380406698052) (lf 3162463)) (node (lf 441375855776923683) (lf 8486430125394151096454) (lf 139104127639781) (lf 123155772080156))) (node (node (node (lf 918820095555379332) (lf 15301640271) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994520702001000833058) (lf 5839167571) (lf 68727664902204)) (node (lf 47830433718291) (lf 106114751783081) (lf 69825364451359) (lf 3178785)) (node (lf 2080595991) (lf 140200686117051) (lf 60480052543526) (lf 3309935)) (node (lf 2751766533) (lf 128107132035269) (lf 8523735087) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2477524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12aa554c445087e101a498c39d074606544984aa788c2117c3fa88850d520da44e14aa5840e07e43fe4aa38fde23d43e54aa1874a0e9c2034a9f88c2117c3544a9d860e24c254dc3d315212a6602f80c28d531aa431986a6919710944654a97806604d254ac25707312a4e340862d09252a4623f84a6951f108421584e6951b29143f54a8b86c22a0a544c44b0be210bc2734a8788d618a2542c36111cd13be03284be89d713bc21184ea935f01744d74a838baa1a0a540c6530d0129fe3c8809e94fb03e427884ae94f716ec14b4a79842e15b253bc3b3140129d6106828b056529ce24284f3094529c6329869694df195c32a841c94db1e0c35d80048e7b1e0439e4a6b86d20c82534c2c30c41299e07780f303592996081812494c7019413a4a6188d6189a52fc9890a42148c0bc846b08e20f040d6873b0f0a1c0252ec62908d610d44d04a5b881226542084a5981fa049236ac7810da9295e24a868314ab19f418989d0936f18f41d4868909a226da529c17509a211342734a51896212cc246851a949f0c041cd4a4d889a01fa481c9030115292e3aa841c949308041254a4788da0fca522c357127d290e3208592948303bc0944a3f81f2048a51ec065081928ee1da8a390b0215f411585f5119d28e62a28547119d28de5158a358c5a1252519c10101fa235a518c201063128be1ab8316940f0ecc5034a2d88d60fd2515c49b0cfa0eb42e085729453040c1914a2787a61602512c30505fa027a511c4a107e51c7617c871d011528860d38528943f040c0914a1d86aa0c5a360c6c114371b840454a198a7e15f250bc667117e226250ac07d0575284e23f849494230da41ce4a0f85e626f2506c46b0a51282e3a8841c941311fc2494a078a7e157a502c3b30ac9275e06789d6940703cc4ff4a018ac618bc24b49ff8766126a4fec1a713d927ee1d6849a93db012c09448bf8cce217c4468669117e27b24fcc301057927de31d859b0ad927d60f6831893e7165c2b649f181de125a4f7c3b30abd27b6333866d106a27ae3f389e986aa279e079831693cb03bc18c49e385d20e624f0c2070635277e1a983168ea707ec12546c9883a1b243a949dd80fa0af24edc22306d60c824ecc2db03ca0a624ebc18f02c12756025812493a70f242b849d18c5615824e7c62707da17cc1e88592939b0d4c47349cb851e0aea4d3c54b0b2e269a4e4c21704e615b42b8844700560f324e3c46b07e527162a5864d07b616542c749c3844e0c824e0c59704dd26fe329818a937b089c12249bb844e091a4dcc361062926de22585b7086126d626a815e936719cc31c864906960d3414781930c221a9a399c6e50efa1cca4d8c5cd0cfd26be10b82728dd7001407b86bb0f061baa4d6c219042200624d5c50d07b926a60f68314934f083c2b649a58c7203624d1c54d0ad50b6605e82d9013d268633e862d0cae195424a8493083a03d44cfc3c10e9a1e0c39c46bd8d7a1d3420e499d8bf613dc34c499b8a7e15824ccc7850d7d265e2388628932b0f842cc83dc9327194c33f499187b62504320858e931f0e941d58572931b169c2d5855e9317064c26b851a931311fc252498787e202ac1f6498581de0c5a4c1c65f06752596180896493030dbc191493b83a224ea4b0c4bd12c125fe143896692fb0bfc1cc82e104e925ee2fd861e92f31abc480497787b612d24bac74f083925ce28886a492e30e141c3809e92df19b433986b492db1ab44b5c50d0c961a924b4c36f1095259e0a9809e92cb0834136496385160d424b0c1c5026d257e20e86cf8d9e1d524aec5fb0c4d251e1aa831a926b0dec49a418b89ee1a5a0c4c189069a0d440c5894692b70bec04f4959861a0a441a54949850e0e141a7834b02aa25224abc1c302690cce199814892ab04d44a9c1c3038a210a4a8c6af073a253e1c08383013d253613a81e104ed252e1878949861a00624a3c2dd013d25162a5856a9287179c2b647478efa1d1a4a0c3db0c9a12c249fc6590d0124f6319834c92771acc1d14939803224de1d283a70819113e15982b5089e01fa49ac37d013d24ce22d845d081d24c617f809e925f1744314492d8a7e158a1e7c40f081a10f41e7492b803e0c62494c3870699249e32584ae924b1bbc37cc7850df1248e2e8856492430a0438a870c923f179c344491d8602246e10a859b04e11c563c2871492330ca4180826c90a7214c00c49178f3a21d404f491588fe125a489c8210f220062488c6ad1085243e42281d111491c663be8718921b12f40e8813c9217064c0af490986de1a5a483c5fd0bea2416045841d12071b843c2874e9203199c34448ff8a96165c2c548fd831e033c08a48fb89ee148a47cc5c10d1123de113857e91eb138426d843091e700ec09348f18116014436f87830da123be03b82bc91db1d2c475c08b0d9e1ba2474c38700ee027a473c1f9062923961b088e3840e0c52470c10d01b1237e0f2823a91bb0eb424b48db84020c5246cc2bd0572078c14c48d7800a022c35f87850dc1235600286c58d8a1b0a469c0f9064523461dc88cf800a233620e86c30f021d42465c42f09d91c7636f87830e3923261a182b8918f19bc3388430918b072c1cf442d885a0062461c6e10d821afc11080049183040c25348bf89ba139421848bd845a17f42bf48bb88d214a245cc4f30a45) (ReplayFast.packedGroup 6 0x2bf41d680f515820bbc17b873095eb087c11389c510311cc639888190a96297e2ca856a8e63089c4e18325048e042439849bf86d226fc1bf83211026207410f86530d2a19f42fd85cd1032271440b41318cf20cac5588af715ea04c418082fd14bd2bfe57d809e94bf0ba408c867915be13ac1f18aff160e00ec019809f15f629143f588251492092457e882f043e089c52f882a95ff1e8404f8afb15fd2c1e174811907c62c1c01a87990f421e3457e879f097604da583ca4505d2046433c8adf09d60f8c04f8afb0fd620b44128afd10562c1625d8111026d2bf652b8a1315fa2b041254afd94ae28245098a5d0042038c5608ac895f7054c554c349055a05d2098c32b0cf22b7c57a8afd15ee2ac408c83e3073e0e6435a83290d1604c401a803300721e3452b81370f4612ec3cf8a451412284c1d680f51582102c2ca87a5044e270c1928247048a042405482ef0e630de402786d50e6104c6195867915622bdc1cc8329073e1ad457a897f026200ec3458679148a20b452b882f15f620ac581859515512c0e52288250fd62b9c4188227064a09240c08b0185de0bdc399c3790e66022a372c77d0dc92bee52287eb14ae20bc1f1847f142603d40718ac1048e087c11388310c92152c2ca858f15f60f4418f84a695830c4c560868295ff291441641318cf20cac57b8af5156225fc1cc8329073e1ad456f8afd148a1fac52b882f026212ec09b80f9064a087c1138a5f938a20c2098c67912fe29144168a57105e2094275811902c620ac23f8a0914260eb407a80e3026216544188227064a297c21c84350cfa148431584a10b01297e52f84f3094228e42c0413192fe2b7c54784eb081610441e883e10262128c324854b09e22bfc2268171118e066c355860f013d2bfe275817509aa139c212844b0572236416d82df0b152bf621f847a95f7291441287eb15ce0c8419186490a96087c11181091186162c04585f315f311c417b862695ef19e45588af515f20c041c68af7006a2a5a57bc67915be24d44a78af695f32bd457c803315ea19e45588adf15f200d43d0813709761e7c522879106fe1ea427b8ada95f319e45588adf126a253c35a83a306522bde1b48ae7148a2b6c1908a5715ba087c4e2882e95eb19e42758ab1060a018403b8af3818610fc27384d502e92bc60e38063065a0e62577c1d9004e28ca576c5c1057918fe33c8a45069e1ec40778319092a126c0f6862d075a19f42e0855d0aea20ba1a7c4eb15be25fc0b781b7013e0a1c1a4c34f0c7e0d22575c5c10cf92ba61008816937f0da41bf89bf103925fe54784eb15c625fc22584e695cf29143f589c310612b9652b882e92ff2b7c54784eb15c6139c226817512fe0ae2571c4d515c205d403d894a95c3134c26a834c95bf107c21384e695bb20b441a84f710552b6e1b48a710f5224d441a4ad98186113403b84ec95af0da41cf4ad586c6279a569c37f073d2b4641088f50f9d2b3e01a80330f1625843c44acd82c613b2565c3290745259e1bf828f118a0d3c17e830512cd27de4a7809f05fa0e7a494c0ef14250cae4fb87ed065624a255ec793106e291440f894b069a03644a4c36911a524a652b8abd01de1ecc07987d11516201c41e88371252138426d84bd038a10c409f813900b603e43c98837064629141b4881f051e19d44a5834a92532af407987d11516201c3c9883d107620dc1f186791086291440f8acb134219f421986510c5a194c27384931096135421a8529033a05d403d80771292252c494809e9597211455e80ef0f66038c07a83e315822b24249847f108212ec565821f044e27144234acb864a091c07c803b02752b2621c83c10e761ce43c287830da61aec0028ac78442091412382f7009d2b0607180f5062607c455b8a92957b0f8c52b831903e207fc24d84950c5a120c33e8ab7800a10e436683c10e6e1d024fbc9f70b36295c42249f7956e27dc18c81ed14ae126c42283ad0ae927de55e884b0ca61a041b187d1148a207c55b8a8b100e1e4c41b86791582295c42282150aea27dc1d684450792124c273894b08fa13541a8834d050e0a2c1c48019032a0362560c0ef0f6601943c9883d106e138426d8431051e19d45648ac0957b291440f8ab71516201c3c9883d106e19cc55e8ac701e603bc3e887b309c2136c032843115820a3c564c94b00f6084c15d4ac7948a207c3c9883d106e0c5c18c836303da1f4427084db08620a3c15d8ac580f605c44a58350958320f441b80f30fa2136c4b0843101f20a3c191836906952af6522881f156e2a2c403867914ae211410a8575157a0eb43d980ef0935295e5608a5715870c6424d84950aba18b433e4ac18d062a4c2ae8314957b08542ba83ad088a124c273847d09aa133c55e4a5786262afc52b84930cf615643184abf8c5e12442b14abd8ce61e4c41b82150aea0eb41e48493129611fc1a88841051612ec32580191577043c2574ab79516201c41e883b106e0f8c33c85c108962adc422859b042a178421884cf0d0619f41b1862d0ca61f4442584db10861ae424a89a1092603bc21a8a5d0f66187c17480650be609c43548ab9843e29aa55bc5c10d0619f4315862d0ac20c4c24a4ab58a9615c2559c2150a9615ba558c1c303a213aa557c0f902692ab60ca809e955312ec32683db1552139c555c4d1099e)) (q (ReplayFast.packedGroup 6 0x21e4100863f11010ff60e5893500ee0ff2203caeb05710ff60ba834311920acc2e081ed0cfa0c6432980ef0f9109ae0e584db0cf20ff4203826b14b62a8446286b1148a1ec441a80ef0ca60c6424d867d03da0eb42e085cd105e2b262cd857495430da44a78aa0958329143d84aa18646291407c87b1106a03bc5148653092a20ac34a847d128217ec4184a5b896e14d41cf8369136729143d8890d945220aa203c45b08ba1eec0778495093618b423f83ad0cfa21e42e684b71102166c203426b89b6072c1fe890d126a23141cc853913660e941d38aa104d610224d9c8f5051e19d41a4834b02e2252c10982b287fb11d41fe490d8396136c2998535073e24d41fec06315b106660cc83fd0d4f2b543e643fd901e202425e86791562046447a83fd05d224343f48a45100a19d4584822710321a9c329881d0d620dfc32489738c121a8a353c3e30cfa1a042e6881715ea1a9a486c80f0f1e202425e82ff060e0ca4032809f121a24c40888539102624cc52d43fd8cf22ac4522880507fa194c40e84b38d622b4a1fec679156212cc3f4811907c619f434085c10b9a205c1fe86a79592204a1fec80f101223d42a684bd15ea0c9419080f906d20e7c29783fd026d12ce1948065121a03e41cc83f986d20c8a0ccc3f9161a0fe408c8679156212f4259830112e60c1417e83e315aa1e2c3e58199013e100c5858653150219f42e68ac90fba04442878ac109590fe608c8679156212f4259830112e60c1417e82e902c606641fc84bd0cf22ac45228ad10fd61e4404f89b3106a1ac433785110a761a9c23185f30c4d26ce52284bd02320f8c3298a810cfa1734564882b0222143c25683d107b62584418497387c61fd457686b1111a194c340867d0b9a220431f8ac910f118fe22e845f095a03e4192821f044e271444243f989660c0417e830502c6066433c8ab102320fe457f44038d6219cc4d9897287f3058c5674199897a19e4558836907260e3431f8aed126a027c4a78199032a14ec48683f9080629145688ae7106a0c842a886530d2a087c2f9858c95db117c22d853a8c7f00d4019890c896718fc2598aec961b2b5452287ce95db19e45588399073e0ca435885390a5e2bb2585cad50fcd2bb633c8af1119612f408c83e315aa2a8c3f38653150219f42e687e115921f7456084ad01f204bc192840f044e16543f14ac187a20f6c3f18961844e17ec2c144b38232058c4b08acf0965258633c8ab10c7e0e6419488c50a5e14e43588961104e22341ab8a8092c312f408c83e3148a2bf441a87eb0ca62a0433e85c10b9a20bc2a68961025e2b2441583fd895a0ff41fb856a92c312f44b080f9064a087c11388310b2a2714208882b12670eb450444b38cf22ac431f88c50a720e64194852f0d6224ca256c4ad0c6e12ca499c4bd07c62bb422e87f5111a194c33e85cd110224cc01d812f16160eb42038595110a089c2fd82470afe2b04317849496171174504849310f211f42564933897a258449980f90b2a0c94113888495db12f408c83e315da0e941d483a710be1fbc2048653150204bc33e84ad0b9a2154564ca09142603d4071831315912bb625e88f5051e19d41a4834b02e2054c0aa894b056600a44d6803112c21024208811707b6167a31fc4bd0cf22ac431f8aed161600d40198136961719e457888cb129e24d457eca4515a220d457bc36315012bb608c816315d92bce32683db09652bb65678aec95e3107c21384ec95db291433c863f06d212f45588ae5129e24d456d883509e20c8419186530d2a087c07c867d0be617ec4b081390b9a20c41c8882f0b2a152c29d83f90b192b961b4845f08b614ec1918391156f03e409c463f897a2ac423a806115b2133c29d8391027d04c6545832b07c604c431f880d0f5e03bc18c8495093618b424080270cfa15742e2899f8ba6267c20e49a181de125231fc67915be13ac1f189bf15e218fc0db89a105d20c0417e8ab7013d268633c84eb0c7e05cc0ce89bf15e20f8c4d0878915e61e340778a41156e29761218318934326fc5228679069e1ec4416882514ae03bc294831908d207b457689a08c7f26fc5788a450cf213ac56f83e30c7e0ba418082fd156e2bfc3d8882d104a29743f54ab78f321e843c4878d14bb03bc18c84950936009c0f8848314ae2adc52e463f937e2bc4522867907320cb4579863f12fe166c5724af3806600dc48d8a570f452bc633c84eb038e0c1403b8af115e526fe33c8adf06d21cc4544893506fe1e643d087890f520c8419180ef137d2a261b48a450f221ec44168825129e03bc1908323106a26fe18c849b0ca61a5401381d90cfa185c2ff8529035628ca398c67909d602440e3830500ee05d426a84e7084a112c46488d8826319e456f84eb15160cac1f18119156204c4406878f102a291440289bf0e620ba45448af70fd22bf452b8813102e12ec57a8b09864a092407c8b07807604da57bc2ff0652019404f839d02a61ad44b78349069a18e4186813514f6065c3554a8985d2205433c880d156204641f18061060e1fa457e8a571026205c25d8af5064a03e409b4731951620545228805137e19e4544880d156204641cf83990d6a0ca434587e914ae205c39884bb15ea0c8419280f9030204dc01d8b0104911cc6545881514ae205c3458a45101a0f8c4098a091426) (ReplayFast.packedGroup 6 0x4642758a45100a202c3c7880d02c62b7c35a839f08d628342e985c5126a14840be80a109ea06b420e86cf0e0d044e23f8a0909ee1bfa06bc67909d6044c0988adf148a0c2c411882d0f22209406b830105fa0c143f5809f08d605dc0db852102e61ec4544832d01de0e74509896f0d161ad20b9c0d705d204c4522830b1046044c416846b0c52170429084f10cf213ac56f8791060a0bf404f81b706021fac52b882f151e04641a787310222066c26a815109ce26b42128445142a0a642a7857281af0c2c0988a4514ae20bc33c84eb02262b7c54780d70f6203bc18c849503da18b433e85c1057a277403b817309ce133c195832d137e0e62195ca450f6203bc24d83ad063207b424a862d0cfa17042ba847f105611f426187910cf2165c54483df073e12ac32586b481af04c433c811306162914411882d14ae20bc412879102322ac419587eb069e0e7c398849d0d6a11ac506868b0c9614840be84f112de257c18a80d70ca219ec35585f30c3d035e07a8a45104a1e44416867909d6058c547867d0b82174c3a684c509ce109422689dd11b205d44d682bf13ae035c25a83d1138e01244cf48e991d2022a4afc0e301ea07c418980050d022a4c36686570caa0ebc4af496f863212540ff81f10906120400285070d9a1cdc3b54731948a2094416882b08fe282450983af076a038c37f84f309f228343a68a6f0ea21d3c3c087850d861c040028a6703e21cc23a6c0e30cfa1a042e28313083a1d443a787810f0a1b0c380800514ce1cc61108049048d1bfe29083e509450d3e0988a450616208c3f5882d14ae20bc4128791022619e4275816315be0da4398894f15ce0c8c190883515b6060c10f865309ea1a5456e867d0be6169c35c83d1141a174c4e3841d00921d3437f81ac865719e45588adf06520e8c1cc8731129e1ad2185c131022619e456f84eb06160cac26189bf069e00d401c87a10f2e1e24077846b14261484481c79f09e212b21a7c30505fa027c0db8afe86570c04174867915620cac01b80390f421e5c3c68a5708d61e8c290862709e217cc1a786b90f4a270c2fd83690f5219cc32586aa8d73152c3268592869f00cc01a84bf026d0cae33c8ab1060a0bf42758adf06562bfa185c131022619e456f830b09860d3c01a8039012a1e24077849508fa11fc3cf84ad0962133c325851a869f19e42758a8f06560d3c0e3807707322b8c0ba832d09ce055453a844b13ba084c00c430b822604c433c8ab109d60c2c19486b9006a1e6401980390f2e1e3409b84bf12de18ac3168653092a124c3d480f501c60ebc1bf8a6f12061d442738781089611344ee86c3057207b4002827912ff08840ef496f8d720c2c19487a114ae1e8c33c8ab109d600d40198137097e1e343cb80390f3219f42e0846b141a14840be84f112fe0e7c48186b512de139c32589dd0d5607b42f983190c4e0bbc17b808b11d2299a4bfc039006e0da41bf89c30f521e9434a854b0c9a17cc2c9490389a2133c5708639096923864ee83cd0ae91ae633c84eb15622a3c195897f15c601dc2738175087e055456c80550896006414582b8865719e456f873112690c2e33c8ab115be0e641b4837d06f61cc4191809f01f22a5a089c13110761e4c41c8843148a207c18587b301de27fc18c8495093621140f6847d0c5a18bc23f8481075a0ebc1da867d108217042ba811305d20cac3f6804b13aa07c452082490356088c519432b9076165c50685c5108e068c0d5841d117a240a089c67909d62b7c54782bd056a01dc0b8807b050e0a2c4a58019013e044c06c430b9086291440f883b0cf213ac0b18adf02321ae42358a0d14ae14840ce817d108a13c419582e90c52189c2e285d30be623843f6830b0d52212c27a84f70bf61a4420e8841108e0c843a8864d0a96087c1108781139e1b0c3b783b5000a152424186530c610c2e3f6883b06d20b5c190830b044602844cfc08b035a23a636f86ff8f061bfa470c5f30f260bec181809f15f60e1c1b4884b064213dc2fd821f1082211c31fc64d11fd0cae33c84eb148a207c3c98a8f0c7e0cac10c89ad02aa294c0ba8abd089a134c273463f8cf213ac3c98adf151e1704225867d09ce194c26a8ae3109605d41c288e8865713ac56f8a8f13ba0af415a84e700ee05c403d8287051613444a5801911c2027a135c175057a05544d6419980ee23240ba413195160f8c1958131033209ac4068809101e1ebc077863f11ea169418c8495093618b424080270cfa17344cf426b84d618fe56a863f0f561f5c3e580ef13670c6424a81ff03e218b42418481000a19f436685c50ba6257a31fcad50f5603bc18c8495093607b431683ad0cfa17042e68ac90fc109ae135830105fa0cb431f89b3006a1e5401b80390f121e3447a80ef062e284c18c83570f3e08043c884b70f460a3c33a84ad0a9a17844e285bf0a1a18524d9c3010c7e0c140e58b0913660e743588a4515fa1ec441287eb106a169407786530632125424d867d004e07c424184810ba6233a4d9c369154212dc4d9463f8f7618fc07784b7142621e2584c30505fa072c57ac09f126a2bea135c26b0f2a1e6c3c488f501de0c5c1ab879107fb0c64147849503da0ad43168aea84d7072c135832d07460e6435885350c7e0ff45508a5b8122023c1c5463f8f761fd407789290632))) (q (q (ReplayFast.packedGroup 6 0x208c0778a2e8617058c52288270f622b440778319093607b41d9882f0a9a28da0e2c1c510c61edc3cb884d01de2c2447a828f0cea2b144fa82b2838b071422f845d0f7603bc18c8495093607b423e862d08fe120c24083ad076619f443c88810b8215d418580f9096a18d451b430b876622041d7845113aa04943fa83e70b2e28ec44241c5838a0c04584878d0f2a1e643c488f501de169424d83af0dd107160e287950f1223d407783fc838b07143da80ef0632125424d81ed0c5a0ecc33e88590b82263a0e2c8f5065619d418586b112cd066609780d7106e20f43c987b301de2b5418b87d106ae23d440f8319051e19d424a81ed158a18b457582ba825f19e40e28ab101ae04c456a8a45025e218c3cb88230faa066417e830515e90666431884d11ea19d43cb828f158a0cac15985c10bc207b433e89d110d504be5228ad50cf2071455880d70262066458688270f222b4441084e10b4a04bc174830105fa0c143f5809f080620d435888c7129e144435286a90c9619242f9882b1606189c1f58a08880729144128653150219f436785d310561ba425c850f0222257c295412f83322c342708a4510422b544138ad10f2219e45588403065204bc35888c7118a0da41908ae7043e19242a886090d4226ac2c9412f948a066433c8ab1161a100c19487eb15aa209c56885a509b620944108791106a0c2c3298a810cfa17342e9882f0dc21ba4415895f097213b41b488c50a7214bc2958111021e04bc4d68ad9056a0a2404f452b826e12b401d83d1049618741f944ed86461a5407c86190e61100e1cc83a306d214d455b832283332b5433c8ab1033200d43ca879b00661e2c47a828f0cea100c17483010f1a13b43d486b106fe0d2c31c81370a561a92276c0330f3200d454086cf0f3e12e409b44038f362b543c5879511ea16940198799006a19e45588135026e0ca429a84b90f1a23143cf837f14121ea41d7865315021b8433e419995aa19e4558819915e213b43f386b106fe0e7c17e8305080513b656a87d70cf22bc45588653150219f42e285d309da0ba418082fd060a1f2c04f86e10dd21f7418984b902221cc6583824a89db046433c8af115aa1f5c329867d0b8a174c1a785cd0fc2170454087d315620e7c1cc85390a6a14bc19487cb0dc21f7437483130e621d342268a4d09da08640178ae10c8615ca3a6c2b9057a0a1c4d6809f02b2043c0cd47318fa61cc4226807509da252c57047318fa60af406189ad007604bc24789bb095e19343f146e9863212540ff81f10906120446746e18d9e0bbc17b86190d26140427e8904869f194c1b4893506461a5453880a10bfe060c04586e90dc61cdc3c087550de2107424084fd092a038c08541998cf22ac40cc82fd060a0d3c358837f153e100e1bf86b1080627da1a7c19906020ba41a7846108be114422e888d0fea194c540867d0b9a22043678879097212b407c8325043e089c35c88848d9f11fc5048a13076a038c189824b048a01241f38223094e042433dc8c301150d3e18282fd0cf22ac457a426b8aea1ae42d041998cf22ac42598679156206642308851013a117444686530cfa17042e68881069e0ca43fa867b04d605c403d834912960a2c157834d046e238431d86330b26168233dc6530cfa11441b48ae506460c8434a8a710972088c30b818310f2282408384a1076a0fcc461804901150d3e1cc83a30a6a2b920ccc4db0cf22ac41858199118a0e6429c85350a5e0ca419587ef10be194c33e85cd10b20d3c0b88349055e263a1a7c5d30b8a194c42783a70cf205d415c82bd02a60a1c0f6809f06322b6407a80e3007604bc123824b095a088430c8855000a1a4c27e88cc865723d41478675158a0ae20ccc19912690c2e2e0867d0c5a194c249885f076623d42f088b0838b035c0988837107a1e4c41c8ad50fa223d40e28a45103e0a3c33a8ac506160aec2e085e10cfa211431589ee86171e4c41b81ed063205d40aa89ad108a0ecc089cabf0925035e0988a8b0cf22a3c56f80d7100e20544058a57102e044c26187af01de0c6424a849b03da11f4316847f075a19f440985c10aea0c2c325832b0fd2012c4ea80f909620f444e3432b90161e3c2cb83df08d612ac2788520861720543d780ef09360eb418c81ed1016295c40b84950c5a19f42e0857508fe204c24084830c5e130c52288050cf220740b987e9065a012c4ea8a4101f21ad42d0819d073a271c326837d07a229420b9c3af101a165c40c8a3b0bf615fc1f38695063e0492089c67909d62a2c4038815148a2014405878f101a058c56f811902261a2c1bf867306560ba41a787e908d62834290862702fa13c40b985f312be1aac18a864b0616204a1a7c2e90ce60dfc17f8307013e11ac0a985210c4e0d3427885f30c721aaa195ca8b148a2014339880706fe1a2c33c8ab1023220341cc83290fd211ac506852102fa13c40b9895f062a0c2c409864b0d5617cc31382ef05ee267a185c0f502fa11ac50484f3075e1d3433d8a6f0c521d3c17b87850e0206b20b9ca1312dd044e54588151016295c40b880d103a194c33e8113102605cc174846b141a174c2e285210c4e05f427a85f30bf61a442ff841d10320c843a7854b0c9a087c3c285930b161b841e8859701160fcc02487e882e72a2c40a881d0ca619f433c88071562) (ReplayFast.packedGroup 6 0x11945264a7f8bee1d7a53dc54b0c52189c2e085f30ad616241d68a7787a20fb2538c6cb0e8a0f5a537c0b7056d294e113853f0b0126ae00689aa949b13d427d8904948701140d58128947b012c1254a3b948612d2066c48301fa03324dfc00d137d28de17b824a9457120c24a4a15802e0054006879a93ef088c19049f58ba228124f7c4691209272e25684af0072123424780170751272627883d1095916be2d7871b800a1c6c14049bf802a005c3b749258196052c492810a932b0dbc4ca8980935b005c00a879c9357005c00a89129333005c00a8782932b25fc19049918096271a3e9c0170fa525fe111897e931f13c4291498b899613b24bfc22114650ed61da849a92eb08840f78246927b115447683d8888f15c42b684470799237e047830890bf1924304858890bb063c067811684b3087c19280f9026e096409c485b86020ca41cc48598516143c00b430b861e0c2c00a485786860e4c15c4855861e0c3421548098cee20241a6484d8ce60d2a17ec2fd060a2132429c5410c61214631c893c891713d427b8a4b0d92122c366884f8a8618c2426c935013e054c1a44837861a0d422c6c58d0c6a1642404c15d08551fbe43a828b051e00343e9c0150f15062604a818880331e8400c47b58f4e1fba3cec7890f691e6e3c987d28f171e7442947878f3e1e1a3c2c7a50f091e0e3c587828f031e8c3c0477d8f521df23bac78d0ee91dbe3c7876e8edb1e5c3b6460788ba181a218c79b08611cde3cc8736874f00e41d34795806e237a1f0c45d07c10f7622e83dc87bf11741ef47698f361da21ecc45507b10f5e22a83d687ab11541ea44318f2a10c200bc017086100360068430802b0054218401990ae00623f7c85d00311ed63da80188fa720dc00c478790aa00623c2c85b00311e0e3e980188f03216400c477d90be00623bac7ef00311dbe40480188edb213400c476990a2006239bc84f003110ae2158018874f0e9c00c43a987520062210c42100310e961d2801887570eac00c46cd8e6e1b3239ac7370e691cb639b872c8e431cdc39047138e6e1c4a383c7370e0d1bd639b86f48dbb1cdc36e46d78e6e1b5a045c769011500163b480048e7f1da439f47678ed21d9a3a4c7690e911b1e3be86c68a931e042a4470f8f021c3a385c7810e151bc63c086f08ddb1e0437647458f021d12371c7850dc51d7e3c289748d7f1e1435f475d8f0a1dd239dc7850e751c963c287248dbf1e0c36f46f78f061bda373c7830ebd19963c386648a931dbc2a446e38eda1522245c75d0915022e373808a8dbf1b7c04546cb8dc6022a002c6cb00091b1e36380048d9b1b34002496f875e28ea4b3c42b15c524c601a893092bf00344e4493781de29da0c4c09b03110f3e49b83ce929719344c848fd8b2e2aca47ac5e31395181e1d389948a0f1164303450588ae141a281c4570a0511e622b850488e7114c23942d988c20b621e6c3a5079901a6019806880cf00cc033445b88b611e223dc45b08f511de22d8476822f00d408b4115806a045246fc2db11bd18462308610846f00dc11b423b806e08ea28dc45f0a35184e23086128c2b118430a451988be14621f0c3a707c10f761d383dc847300dc11c43df874e0f7a470c2df14f5233622f898a919700d447e48c78bf6231629f857e918719341ed8588904311fc08184a48f230f6c51e47718646017c55746e58dca022a3aac10b000a26643774751890618c23a7c10306491d362cb8ab48e6318d42b94709846a0b9a35fc6bf00091ba6058871c8dc30ecc1f846cf8bf61a52362c5fb11ed1b0e141897e8d8313c435546bb8cb20d5c33f46b58a3a1ad212ac25502691a9e4c287b28adf001410586bb0f061c2229ac363062d14be07c821f064914ae145834a8a1f19d41a544ed8296001436286fa883b19542e2867c8807134c26786a487fb112c22682b8869f209c53f432b80ca04fa185c675051e0d2a0b9c6530cf904c656080ef062e0d5c41289b30fd504be02c813481af2a2c09786a702622a2c097880b101e1e3c404880d100e035c27081cb11ea1694522880506161ac429a852f103a194c540867d0b8217342e98817065615340b9839905d20d3c07783130f5e04fc01d824b0fd209a412e8059079a15ba1a7c31903da28aa0b9c8170b8220340b980f501c603bc18987af06521fa437088130a5603e41928221044e001436687370eaa1dc420e8549090218c20b9c80d0632125424d86e903da18bc2418481075a1fa42b7832902e61eba185ca45100a19d42d2880f0f1e2034185881d0ca62a0433e85c10b9a174c40b854d06560e7c1ce82e9069e03d407180ef06261ebc19487e90d9e091412588130442088c02484b9000a13b435f83770d810d3e406831909361ba40f683ad0fd2099c2b7432b8ca60da449a834f06460c8434a80a101de0b4418c8aef09350c2e5228805101a0dfc1cf839d05d225ac4098a1301de1ebc19487e912be1b3c18a41998cea16cc2db81990d4507161b183570f9d066631c834a825f04bc09880d7033207145228ad50f561f5407784950c5a19f4077831903da126c1d683b30fc217042ba83af092a1204241862f004e1f5c33c8af111961714374841d15461d443a785970f021e143f186c30e5e22f451d800507ce08ac5208125064215fc0bc85fb06f107160e2830b0f6e)) (q (ReplayFast.packedGroup 6 0x1ca446a8719158a08842a181df048a0b0414140a3988a08f462a80a30f61316e27a852298b3087c1364c559052311440f8329023231541af8805060203cc24d8a1306320ecc1de81ed03ee208c24a8065090609b410f8bb898af11ac2904b798a822de262ac31701e620a2629c36318a317343414c4f86c62cc261ec649187931366098a0a98970d7c471493b86520c0449d4c45988a1faa624c1690a51311e27a85208dff13cc37f4c45840230fc4144c4394da1ce41df4c4186c6236a61fc0f3063130f630783810d4530ee16285290a4602c40c286ca98730b1c161857e986f07dc10486bf186b037c18b4c3383ee2352618c0f307662452615c2010ac91d5e0e38756926f043409a4757836e027a040c175089a02022fcc54b138a2e7446140a390522094074831903ee2ec449b8c2b14da1b1c36887570dfa125424d84810772157405181a7034a067c23985f90c3d028e094812300a20404051814f02d530be0288c2d815202ac3144c2b81d228aa614c1c315952f4e267840317a61a82613c0210785309605580a70a4d308e32a85cb0cfd30860ce83a0983f040c093817b145130760d581268cf7088c33d4c1b8482049260cc1970229305e07c83d109612a6e0818a9a982b049406e80ed0d7d2dde5bb81269827195c3404c11818e1afa607c4f909e62412606ca1b0d7e036c18b4c0b84020912604c5c50caa19fa603c5ff0bee2412602c46b12f5300e15985b70531300623e849497ff0ebc1f64bfd8bfa189a5fdc3d307e52fe62fd8a18975718ac33e4937876624dc0fb89f10c5e12045d54bf788d6149a5fac6cf0c5615f25f9c01f02512fc60fc824a97df0f4c2c14bd997b215aa36cc6df0db201b25f3c65b17cd2fb6100882e97d711fc2514add8b862b725f4c5fb0d9e1a6432d8a4c97cf19744824be587620fb25f1c0f909592f86317857c97bf197434949ef88e227ba5eec0e713f92f6e100899a97b300c41e64bd787a615f25eac5d10c412f4e1c0861097a318b45cf4bcf838e2f3618383a2979719a43444bc983e207fc5e3cb1306cd2f16113874e978703bc5184bc1917a28ca5dfc4450ae92ef6108821908592eee2a5858e97730c9419086c703021bcc0854bb788fe120c2c08bb58d7e2ece3a183d4975b0b6c5d64bb184120c62295c30d0a552ebe187815506992eb60f2829697572cdc2af4ba987aa1d1450548ed8afe15f411288ed07a92e9e0688116974b18e432185890b2616640f3823681cb00fc07281289713039c50e45c98b922e225d1c29503d5283e0fe8a0e974313dc2904b9f89ee1a4a5cec2e3046d2e6e2af862f09252e662ea867e972f11c45cac1ab0a5116ae2d58630920f18a4310847108d2241a5c9c36f152d2e461b789c2971f0db41b586ca971b21a41ed889a91df0c144774b8b8906125a5c4c54115452e1e1ec83f2970b0e741d18305129d2e0e0bc81830a452e0616882c704892dfe32c835d0d012df6283862693db15042af49d593aa05e44f64b7b8c5e16025bcca0b0a8623525bbc31f04912dd63af8b2715ca24125b9c3bd040628025a0c04505ee2d025b8c36f06812dbe24084928c07180c34a4b6d85d218825b5c1a30202049a585c2ef16152da62fb869496cf012c1f94b658ba619f25b1c0af0c512d862298b5f88ae14825aec11d048d2d6e1b7832096b3114c22c861e964b150c5924b5793f615ca5aac54b0b2a15b25a9c2f514fd2d460238128969f0dbc34a49778c9a25da5a6c5f50af92d2e5a488d50ea700fc3a94b4983de08841224b47864225fc1914b458202048c0bd8322968700fc101824a9683092c0ec8248967f069c0914b3d83da092a59dc10116730db41914ae3958a2b8c2e7875e81f7037407d8122966f173c2e1855d14961b3424180dd092d2cd62f985be9667222400b800d002a1ed2598c0e7062d1f4e43a87d2935b19ac33487bb001a26b2597c6690cd62852596c045034a04a2595c2e9073d2ca61798806964f0ddc1ba8a1a964b07cc2b04b2383462c860c08122935b1eec334866b13592c7e2388626963b06a42944a7f8c5229fc2388a1a9637091400f82488bf31afc46a8a1b0bf2282a4cac65f15de265258cc5470b01244648886af0d6622aa488c91110952c5e22984590c4d2c561d483ab0c8d2c4e002872a9623292c35e86cd0e722c3e42783c0961b114c22b85269617088c1244b0988d21482583cac10dca1d94509850296071afc3864aff9582140a57ec36f06792a26326859515112bee24084f509992bc62658af086e7197c0c1837295eb286c51586be91d305ec0be8696836323a40d84af1819613b2577c45908ae1a4a575c65f09f60dca574c1f30a862afc3184a7f8c5218842348a7e95cf197c1b88ae58bfe1a52571cac50aca0ee43af4401880215b256dc7f515b52b7e2f9858a95bb173c5054adb801a005c00a877495b30da41cc4ad18c8a12d2564c5fb0d252b162e185410ac12b062408494957b17dc2e1862086e70dcc34b4a5f878a297a3e9c00d0fa52ade0d18122942b20f450a4a9f88fe2a7a4ccc00d13312ad60fc8ae89567173c3144aa383fa1582550c5b30c212a7e074849481a7034c3234a978cbe062a549c65f0d9d2a3e2c4858f05c6184a544c3db0a9627142c482e30c2608dc2d981e10ad92a061d9856288db17cc310446588da) (ReplayFast.packedGroup 6 0x266463ec9e910e92a9e41e8889047a1abc3338c7d154d343e0d485269a1b284c43a41e9834e148a0f2c45d08c207a40f285929a1718b45644d098a86077a683c1e5046d341667e8a2910f1340e0fc831c9a03013c36a86ca864f089c1934ccd8426333267fcb5b104d33f622e845f08c2270c1908323110a087c07c8a3a99f70b0c1234cf983f2203a576c1d115d933de100824699eb031c1924cf181fa0c9263ec64918f928ee3268a3a962f190425a46e9861a118422f883d110a339431a8cf3111a138c43e85fb0dd233c4407832919da1eec316862f193222042bf857d117a1b3c349820f043e0ddc27a81eb04f22c5c2e085d70b8e15cc52689af13de0eb402383f4962f188458b861e8dd320f4145820d06021ba415a85e7110133c6407846108be33cc44684e319ea18d420f866d0016083c67885c1195215cc2cd83cc99eb203c64c888099e70dfc677c6af0d51339641e866d061a21344468ce51102153c107864708fa33b4271887d10ea124c1d685730b82179c677880e99e321f4677c20f0bf6114418686210c3e0ba417a82ed08d211ac5f4886306d2166c1a581e504dd33b61948ceb99ce1eea674c31905420c5a673c9a110e933963748c99101d21363578c7c8dd314fc41e84510cda0c3414d828b041a14ac180884d06d20ad444685c10bf60c8c45e86990c42187c0c186e88c2b0b9430a4ce3979e24d464f4ce188d6187a4b1c89301de1f0a203c20111590e2608f824885630ac441b82e181ae20fa158c30d05160ac4008800b12c60b8441b82fd080e21343158653071222c266fcac5149530ae1d9886e966b11fc4604a7d8cea19cc309495b94fa1a5a42cc0e30d7d20de008800b12c60a2c15882e1061a2164426884500222164186828b0ce60d2c1588387106e2134005896305360cbc4248ce1057607b44ad87ec92e3234c09a495b82c60b0441f485990b20044005896305160ac4170829b061a0cbc424884b108a19b41a5835106d2064441b87ed19c20ae4174883b1092058c1008ac509ca005c4ad85551669256e31086950b9e197418a86c90e520d9a42cc0110016258c14582b105c20cbc0eb816305fa29d415c8ce1056607b415c85c10536225c45788011856236c1de831906ce038c58942b18022002c4b1807d0562216241bc01114ea0c0c4ad438985720acc2e081ed0ac10b8610882bb0bc2337a158c28b0022002c4b1830d00fa01dc00b893512e2155441b867503220e2417082e5056216fa670c5eb0bc6005a66fc5e9002d33762258688948f0124523496382ae19dc42a8962988b03bc5d88c450631336e06e8a2a99b30bdc1778a4c99af197427a86930c2e1482426c37f109933561bd834899a711fc27b84a299a30a5441b4ccf8766125a666c07b0579332e34b82d30d2533260228126906f19d441b4cc7850e0aca556c67702ae0d32287c5b70a1d02e601983a3073a0b5c05c8aac9577123c55d4cc583fe07c446a4cc389ee128c61283d7009e330636b874a95bf087c56f4cbf8c8215aa64ac32900be04d260ec045183931de0238a4697a719c45e940cd81ba0332404c00f10112e8e2aa8ba2987719cc337867113552ede22e84610b19122e22b848a96eb2bbc5ba4b1788a631da583c457160d241e58b89068dff18bc5db4485890a1bfa586cb0d1875119622b846497a710bc5e94c0788b2301a4f7c45313dd303e22b8c0e925703d44954a4d88ae29325d4c217192926be22b8ba890b30c3442c495f935e257a635c59718d532f61778bfc8bf316542fc48098cee20225d1c30d17452bee32e8afa94bf152c52f4189811e062242fc55110bd26fe40789be9357209c4d54c678cea319a303c0390c0d0f8601c83e087bf00e41ef4cbb828205c41a08279057132b6446800d19592d3624084830d9a1d2c52583d516992a0629f8a80997318d42234cb7851e0d4265ac5e30d1132ce0818b3e996311ac1f64caf8b821a0a656c88d002e00543be4c778c3a31da641c075001200a4155834d018605bc0af480982ba0c3c0098009085e2024641835097c30f4c5f04cab815e02b43124be197c2129a654c6350ad932562cd83c9192a11042ba4c79860e31e2653c5e705790fee25a83fb095d2ea627b84f5175126be2cd89ae9347166c4d14bbb8b2e2eea652c5df0d11237629e862f11ba15c2622c1f718890f7601c83dc994713dc5fb4ca18c8a12aa02bc30700ae09da64fc39b073a0bfc3ab4c9d87620edc4674c9b81f22a4213ec5f504fa16c2644c425191132662e882071335325e109827696f72dec2534c9580ba0f242054c9386ae0d4c40d4c9183ea2352647c5d51325323610b82768883110423d4c8b8ca61b3a644c42f09d1321e1ed840c990b0dbc5494c8385ba0a5a640cb27143613ec34b4c7f8b9a05ca63ec46108be1a8263dcbd1094931e6031827698ef27bc30d85b098eb03ac020812898e70024009821c98e309bc05c827298df03cc07387bc98db0d8c4244c6b8a96085c10783a70b1d31a64588871140622624ccc7d913311646326859907b61642633c66d0cee2cca170c2dd05c207aa632c5e712f1318e1ac833c98c3005c00a800d08620c4458a4c5f81e6284a60dcc1b0649317610080db063131562418bc7062d125e24b862f0abd31162ae8b370902125a160c8db06320d9c07180f50e4e)))) (q (q (q (ReplayFast.packedGroup 6 0xe741cf826704a6163432741e5954e222427187d901ce3432067c12d019e2232096caa71112117c2308cee819f045455388890fea033c41382c11a42197c4c08a93043e1a5c07c888506122edc2cc88790b2e218c27b888110fa138c3ec8c3110e9033e3fa83290c6618e45538889046e109c04e809b08520d2c1a680cf175a0a5c009815f03861ba41cc8bb70c9a09a408b8134819f1fd45538889084e026c42d893b033a070c43e815f019e04b447d8878825b117422f84ad097628344314115954e117404e842908be107c23081e71446209c61d8c67111a045409681e5069a0d243218645061a164c25a8297110a267443c41e58fea0ca4553841f18ce109c04d81e506960c34187815f0ed2070c09741e5954e22243fa809d08522ea443c8b9f176e16640f28863052e216c49d819d194621f25cfcaa711121fd411b8427013a026c2148885133a0a5c00986e902bd26762fd8aa711121fd442d893b033a21f44ce84f7173e316c1bb83750a4e196c4f74ba9954e22243fa823708ba109c04e809b0852117c25a8309091e22140af8ce50386216c14b412d8fea0ca45538889083e319c11b8427013a026c214812d10ba033c0af84e3038621f442d839905d22ea41a5829703ca1ba25d4c45d08be118432186450b2612ac44284bb0bf62984431412d954e107c63387f508ba027404d842908be0d341a48645061a2e9c2558297025a216a08acaa71446209c20f8c6701362ea4465811501a20d325d4ca2318762234553888903ce1fd45d4888506122edc2cc887918f633fe2718cff0fb131ee431887910fa2e862358ba09753079c51188271876223468c87bb0bf60c94116822b175221e45f08d1f10fa13dc63d4d1f944630ec4468aa7111208dc22884e30fb20c8c07383770632049409180a7003e23c267fcc5f10e92ea63dd8aa711121fd411b845d084e026c049845f093a347c25684b5028233fc24783e3096e057c43a8ce5019a1da400d8ba90d9a22043a583d517f134663dd8aa711121fd411b845d084e026c049845f020603f443c8d1f095a12d41848cff091e22141f184b702be17ec672876900362ea44408bf9118a0f541158a958d9a1d2a511c1e7154e222422e845f08c20b0451187bb14520c8c43c80f9096a0c2431e88850d562a4c4464a23954e222416081e7064603e43fa8329154e2224160845d08c22a54511839d07321abc134888d0b1a2a4c4424a238fea0194431803b01f2117422f819d03a204cc43e84ad08d62fdc511887898fb070c42d4a958fea0ca409a81c318fa1f620f3c21f03ce348441341e783ce1fd42148a95175a216c0e187d90f2a3464440821f08ba117c190832501f2348c25688750976280c4314a95954e107c63387f506521174213809d013611841a4834b0c860c34187823b02be16240e18a949a4721e4553888908c2117c679888d06ea0ddc3fa823708a210a43ca8bad1a320a6c42d893b1102067443e84f718b6149c23889ef0e3a2af20f3c21f0f76348441381e70e9e21e20f3c7f508ba117c23081e71a3e232c67f84b50b3219044614d21954e222416083209a3f2a9c22e809b08be107c633834d0c8a0c3c08a84b499ff2a9c444845d084e026c22f88cb095a12d4247815f09c6130a0f3c21f08ba027404d845f08c208ec3ca801303ce045425a863d0d560d2c67f888c9a3b0d843414d1b81b603ac3664d198fea1174230854b0b2e162268ac67d0c2e14a2682c3d317c2160c18f86ce8feb08dc3fa4cfd87a6128a67cccc50629330e2e98682987710a4213841f1356117c2308c3b06fe1aaa576c6830ba6282a11bc237154f035c43a4a3b8cb20d5c4d8480f8cf60c92184c45d08be118451d42c188be11841b4836f19de223211bc8890852109c20f8aa7135620f418486b310fa118422f8cf3111a08dc4428227138617ec1bb83750afe18ac3178545159213d44f7897b0c4e336421c849310e908de4448429084e107c55389ab0cda0b04576880f0bce20f418486b310fa118422f8cf3111a08f422e809d1986218c235852109ee21e467e86b906d214ac11b4cc3813a2d542ca8211046e2eda576c889058220f418486b310fa118422f8429084e107c55389ab19e6223422e82f303f2091410f8227110a1ae45db88790b2a13dc62b88628583222441e83090d6621f4230845f0852109c20f8aa7135633cc446845d110208045188cf9110a0b0440782f30ba2302c5248aed0ac218a410f801d0a7a18bc23585930c9a330c43c42c191020a6c160887499f3089c46342c1954e28c410080f305812bb65188a49003a302c2288d0518ba01141bb867a861320f4444846108be10a4213841f154e26ac679888d0cda08f4228809d01262bb43dd832d1a0a0da41bb839b05d20c2448f888118ba302c5a18a49008a19ea576c8890852109c20f8aa7135619b468a8aed0d120c642f38cf89a2b10a4213841f154e26ac4448d1510ea058c336888104020b0414d85ef0d112bb62148427083e2a9c4d5888910ea038c07a8aed10fa046433686890b82179c40782f303f2345e5a48629049629b423584710da2013a68acaed084e107c2744d1386be239a688c0f314612bb641e8889084e10a420f84e315da266425c887518be21e2553c889084e10a420f8aa7111a0dbc32f8cfd0d2e21e427b887d09c6) (ReplayFast.packedGroup 6 0x1e4625d87909393152c4e443c78b320f1a6c5c2011379341e336834c992b073464a4b1d8c962c724b9c64912e50b6e16d8d069b13152c4a14d8781c60c5a6c2c6210c4e10dc23947678ece08ba6c1c04f0eb611ca6c0c5e5137d1db600a800d0ed935fe334866b133135f62eb88ce9af7015406144998ab612626bcc1db045d35de33b8bae9aeb012c1244d3b9a7619d400a4d7380b604fa6b8c3b9092535be23f8cfc95bf2d6c56f86949adb009c24d4d6b805e0f323b3c7670e2135a62e888a49acf01241254d65980e187a6b1c2cf0afd35862f58a148eb71b5c3ad48d183ee23426afc03b04e11e8633682b10f42221469d88f500f610b26aec5e3051e0ad26adc3b90935356656088ce9aaf139426e86ac9aab15342b64d3997ce241460385410b611ba633686790dd234e427284dd1a761e726a9c01f01de01140f88af49aa31b343b54d4f8cba13d434b4b7d8ef22df26a6c0490cf52fd62fd8bf4841b0834119827091f7153447d4c37943630dc18a435d86ba26c26a5c35f13cd352607a8bb09717038c5c54d4788b2115c34c4d45840e044a663c2fb198d256e4ad83229a7b0d2c69e83509a870f242ba4d0d8bf634326a0cc0717ce1a5269fc47f0906042a515c0e3145534f60c8815e98c308846304d3b861e055465b80149a731374272807b043223d40064be3844e160c19283d117c5053e0798d2d092a1bec36584830352053c29480a502d534de11388c49a6b080451880e301ea2afc249863107722de2699c2c3064134c61e780310819347e1018d1e9a5f2c6c0274ca18c723282696c0f3063212542418cc49a5706745fb4ce38a46338c2904b85861e043c5c24d29952a0f5a693c3b9141107862c7858903c22e72692c5e71831348e23283ec9a430c8419181070cf5347e1de85629a33205c1d9880a970b123c5c24d0d8afe18ac5644d0b9a16129267fc54d0b7d33be0c084a49947054c6514ced986a33e2660c2f1198133ae24380c7094d339e64c881c838301640e08135036a027a0e0c05f038204d2672c4dd1109338e057899e998330941254ca3836a05d264fc4e51959272e01989ca990f0c240c8817498f7028c4174c61818e1baa62ac0f511a91d263a4871094e311545384c3b8402044e1d9811313fd30663368688978300a4018840a976f07dc35f4ba9807604d25c2c15501b1261e1f8898700992a765c286a493c70fb41fa83d919820132493c9e304911ab600680171539117628686ad0c121434493848d09be003422e4b9f833a28324b9c66f12e502e605c813e970b145c04f4b1d8ce2144c3554b17888a0f3255ac2190ae52a9e0e681bb013d250e10a8942953b00543ce4a51827204fc088805f013d28fe0068015002e1e02512c507000a1dfa41bc7cb106e1fa2511c5e70ae5272e030809e9393165c4af46ad8cce1ab435046078b26181c2c549b7912e0d5c414499d90920d5c40f4951801e001c008879a929f0afc478493581f22722498c0e704cd23ee2ef8572911b0f641f6488986aa1f923c3c00d002a005c3c34885802a003400b801891030d5c18a487d801a086a43cc015002e00343c2476d802e1db243ac89109c61f6a431c8ab09c61f9a426c4dd0fa520f6437891f101520de26e85e315b5209e0c081268feb2a9455a87e88fb30c3c00c47bb983212aa3b4c5c10ad9019e0338ce28563019c15840b980ce02e23abc06715391ba603388368c9f019c64f453780ce3182277c0670ead11860338b84801b019c006401580ce0052185c0670615117e0338a2488bb019c4e542fd80ce0bf200bc067002d1146033894e8853019c498442780ce294220fc067136d101603389508797019c49a409f80ce027a1e3c05d078e321a1c5c81d06c222da184c17509aa0582160c84906c2201a129c5e904320f2c2ba41e58b86241205dc0bb018209d20c5c2df0c25033e44e85e71025019e033883c813b0f4c658409b8156189a033caa711121fd4213841f019e0da4033888d0cce2134325887914521eec19481e5064603e427481c3026a13bc09c409388e22c72033c0cf013a026c345838b019e062c43c8369154e107c6338323064203e410f8309110a17ec367822d04561a64315862d0992196c0c182530582019c0f6831919d6031c08c810b10ea1bbc07a86be80cf03e418488850bf6117c22e84ad0fea107c136826f080a167403384b900b221f41e689ef12f617042b98731162d019e431803b08a2024c3dd806701fa006c5e086cd08de292c30f843907e90b0667687f484cf0d7c18b4253954e2224174839303cf23e4310418b831607965538cff1111062e067836910fa04b60c584f70c5a196c32e8699094a17fc084811593de1482067caa711121fd408a812d111a033c3dd81e50d66079c43c864f02060c9410f8bb70b3231ea11bc72d06cd079e08a80cf03ca2a9c44486870f7604b4446864d110a17ec3598635084e107c43a84e901de126c4f289a102c60eb401381ed0c5a18bc2b986cf0afe2204160822b193231520f2c7bb025a22343198639154e222434485c103ca193444285fb0c420ba41cf87bb025a223455388890136024c0f381d519ce05bc316834d0d9e0b0441341e7833a1eec553888908ba117c27185370fb231bc51f84ac83cb21e40f2887d025a223443c84f70fea11742308523033a)) (q (ReplayFast.packedGroup 6 0x175c0be862912560bb44cf4a218aae220c4678a0b03ae1cf43c283c1042e0f8c2d04141910622b410385d10ac20c642b280f5077205d45bc814115f507963d285e31a52377a0b5c66d1bfa20c427283550fc501be71088830dce388c44a89e5093607b41d6806f0fc6137427288790b4a23ec62688ac80df079442386e7112a2794711849b004e07b4343835f034e288445d881908e234e40a0816b00d601bc15e86db060234b43ff4d3983ca211c3738e23112a28d435788b5144211c456081a71176048c5c18c070d2a0da41aa88311426220c1a482790c060dd46228d38929f035c45941e59c4207943738847112a27940f68e0909ca11343f1835f06aa206441882bd1a4a0c0470741e5908e0794373c8b301ae22520f2c44b0dce21e426784d31c42220c71184dd0fc622541af8355034e28844f28a41103220c4506812308e2007c48f81e51706101c4a746e7908e1b9c4598e230bc6177c40c8e1d1159389623882f70c51388e077889483cb3494456866d0d122a8467988b503ca2252710c985112934a615887a51a51387e40c8e1d840e0c6270dc1c306522ede03284bb027d2c8e3658bb712090796079849b077a356c5608a351456220c70d81a103522c8c603851f0c4e1a5430f82c503c9386e44185290a4611c427d8c0716a61a52511c215144538666c481869c2f03d418b4c239b42308a6cac065065209da5dbcc3315892d4e18c8bb7164d2c8e6038a350d2503ee56080fb16a617fc53f8b2313092d4e674862096470a8418c492b81062d4a07dcac1034613ec59188bb025203ec34b865b063224ac6ca4e1597ee384e0bd8d8e9c230e8c1ce83050795383e20387fe9a070d7c6814d078796027c0a98d069c1b0ca46f54a9d8c96114454e4c8d80b23232694c07700f601f41e587851a522eba705c4ef1bba0a1c0b682b89c1337f43444e07875a23ea702c6570cf91d4e1798752973300a406149098cbe24221adc35b17310246048809903a91b9e2e0867d02e6196441886e7033222d2701c4df09b237f465288789c0317040b94cc9834a33220cfc101033e048a4b5c37f0ce61ac44b54dff914e1acc26f8dfd0d1213642f188789bfb19ac33488788dcf1964329883106fe22d2301c0e90252048c24d8ac1146a148c51083eb01560404010843507821ce437386df0d7a14141ba860286cb0d944c94dfb8c961a8a6fcc1a10a450d7632c835c9807117c04f8077180623ba694c6770cea21e2251c4bb07c103fe25284a301fe34a26fbc1ab008a14a4058824a9beb0b844244df383fe03ac18c4da78b9a36fa6acc0650b3209ca626c0ef13ca08240fb8497077228ac6ac49f38a9627ca611cc231b4e31326a1c59b1a8537c632f86309bdf0bbc17b86e49bdb123c08784b09bd70e8c1cd81cd0795222619283210302042a1b8c371004622226f4c37100460dbc444c98116b6260c34a80c703b216ba0e2c1c51111379e1038564982330444034bd78bfa08942c148d7844e0c944e181810dca1bcc07780f501c6235c085854717ad36660248d6185ee092246bc22713860c94063818111ad2d3e32f8b4e996707e41224c1581ce32ca608c5e31ac1203e081847f094e20841928a290442089c111818514e20f5c0228c150e851d6659d880e876b03b41da468d8d1a18c2199c9050dca2bec37e83328db30bdc1778904887717541b28682814b1cf43ac408b8bea3662036c319004a0c541af806d05ea0bb4045822f06420c946088b2681171c3438886bf0116031c1bb832280db0aa43108629087617fc052806d0db21b6c1bb870f1bcb08bc1904de3840e0d4c18a4de180120dfc2288073190d377e14782fd05713776277828719a9376e14a834a86e30dc419d82cd0d29376630c89bc9baf11fc6ea84fd1416233c3a2810707ae129a6eac47f1312128c0838d289ba71294251810914e136c61798db09ba317ec1138dcf1a1a24d42c14dcf844e0c926e6c845100e07f43f64957806a00cc4ab4a3d83fa28f26e5c36d1b93060c191482782f6209a6e3c103114135562f08d549b8b17344494dc3842a23ea619c2091865370600f80509aa307740ec856088f3354423c449781de311424b4dbf975615821fdc4b507f60f7a502c81510d222941038a049b7b14543524dbb814201426dcc4450bca2512360c5f30d8136de31082a7048936d62dd82df0c212c562188b149b6725b43258cdd080613a258ac015162936c60fe82449b5f1f9427088a89b5b115c6d54b2182f62c826d2cda50c6121de43b89049b5711545f588769217135c4854da98b762eb26d3c5db0d0536960ee8324877703b41dd428385063422583caef0ca6221a13dc27b130508c651a8b070d2d07ae11881ea996f19d465b4d6b8d2a1a5c1688b06889311246b54bd997b215b26d1c0f5040a0c726d0c8d503ea26e26cfc3b3140a0c4c24b4d9d801e001c3ce4d9b86420c8c116822b1465172e2ed85cb149536662a2857c9b2f13d40a5403180620e926cac1f5119d35360218d4c9b270eb448a4d91814e092a58ac00d002e2c526c7c17906450eee1dd849a9b1305fc1914d478b2e36225a6c47f1699320e2118c8290b303d442c445d8c9a117213ec5c704f91e462cc87909a83351c6a04c83811e320a22ec4b908b936361ba89f684fb198413e41c1800e070241bc44b106d) (ReplayFast.packedGroup 6 0x1e9c56183610f4624743b7459f873e37ec17483010be61e3c15386208aab0f8c0f687990f520dd447586cb0e96331461983d50f1a1e8c2c0859b11b9130615386288947009c51644078f3207fc4bf43c1851a0c8c19284c30022001c00780191b3a06ac0d182cf07c61e2c3cc86df0da21b943828a67024a0c646a98dc086670a3424e84c085530f5c3a4822e851b00441548d9d012a00e401a83330f3e12b414680390022001c01a800f09621e2c23e89a08667023404b80950666245a1b8c1a30a450d6e0758bb08667004415489291b390c262e6861e85cf040455b42a9806600d409b8011001e001c3c58019033a0b9c07982a885cf00e401a8a131206148a154c78303861e6a146c64b04ff133c28d406b98661e8a017c017053100b644a86e7005e00b413f88a6805f1b9c01688a7108e1acc03587ff09c600bc44a87e3080e30fa035c06b108e0ca401688a703a21e941d1839d0eae0c041be881906a620c213fc31701e6138c3f14239865237ac1ce83070795079618b80f501c6308a0b5c6730d461a940b588e106960d24187890a82d7004c186890b069901ae0358894828319641ad406b929e00b445388470d6600bc45687c500d6211a047c695058a2d3c2d8871704fd01ce18c849b158228ac10488d080d703bc70f802d1bfd01a61b08c8e805f00b470188a6805b211c373806b115a00bc3ff802d062e239c18a881903da179c63288b500de20c46928073072a0e4c0344073857a34a4039406f8cbe37a2034c06b115a00b401787ff11ce206463288b50bce0c540f881ed062e008c03787c50f4a023c1cc845f060a05ac09c81350282227c25d85a100d200ac2ba416b8222227c0a0cba109ee375444a408f838601ce3f180f3112901ae01787ff005a236a017c02d00de1f1401788b300d622b444a831713ce1f8c47184dd09ca21e44238819060231f40f28c2906d220c435788b5062a01b632f837080d700bc459802d112a279c3f184dd09ca21e42ef854d00d621b42cd89a90ad901ae01788b3005a22544f387e309ba139443c806f062e03d411e846b141a01b41d6806b11f501b61fa8a09014e278a035c02d135100be0178a45106100be016802f15062062017c847005a01bc3e2802f13520c0419487a500d900be657802d80de1f143d2802d1166211c1b1835706c21f8c418881903860ac46948175194613540aa845f0f0a00bc2258879051e0acc109806f0f8a00b442388b306c61f8c0e1835710620d8440c8d2902ea135465182b102aa1e14017844b10f2178445685c10ffe101c6df402f8f4a117c694851d05720af42738287005210fc061809e805b220c3d28847005a1394226844b0fc622541af835501e6206418c897903da22d456082bd0602117c3ff81771b1a053a016c84700de1f140b587a5005a058c1af8355103220c4017887909aa134444a80f3063207b462f849b146a227c1d6806b06520c046f5868700db0ad41438795154e09b442d805f079501ae0f687ff080e31942f385750e6215cc45a85a10c8612ec1a6836912b500be28e8c88805b211c03787c502d61f8c0e184dd10f200b441883531032178c017836900d601b41948301199a0e8c3c286af116a197c54b86971976227c2788e1b091e043c1ef89a5096901b63f1889500d60da42f188311456169403787c50386220c3d287ff00da01cc2df8279011e22d46328451070601dc4778c730611023e32f8aeb15ce1a5c1a084f5029627bc37d86fd0a5233143728def1b2101ce29e854d12f222b420388b50ac60c642488df080db01bc3e281c30f4a18541728c650706300c6f0821c80d7178c03787c503861e940098555051a16fc643861500ee1142017c16b00de1f1442387e309ba21e444a802d10620d4c40c802f18fa1ffc2f181c30a3a220c3d289db00da023c0bb847b00d605d44eb807303da2ef418c88ad0b3e30ec43681410f0a075c2aa828d10b216fc15c8a1b0be60ba458f414180522f04251813680e7178c515888305760af414685bd05d21e1400d8073048a092c33d8471021b029c294407386262d5c203406b82a201aa036c5e31456220c3d2845f057a0ae41cf81ed05121abc18c809f116a03d40508aeb0cf62d6a017c06f0f8a1f8c63e87ff0386220c3d2817100f601dc01787850472276c035845f013e0e7c14482e70d5e17cc5a788b480d705dc086819b09e2338a017c5e30aaa0a342df85f30bc62d3c4bc88b4805b01bc3e287e3108e05ac44181e510320504035817119a2066445a8073175e0d243c28279005e00b447d88ad040e17442b285610552150c179806c80e7070c3d2836907960c8c05a807301f21e1409a830f01b20e4420f835083331abc1bf819912f1050642387e303ca206444a806f0f8a28ac0e183330d0e177c0a088b506fe0662199c8470fc6079440c889500de1f1451585a50386220c4bc88b50282153449583c10cba13d462d85210d2e332c474847106650f06441806f12561f8c3af87430e020f042358a0d18ae2e840be83d9035a288605383f28783220c505873d0ebe1d0c2ab83d719a6227c5108319093608141e04a2180de1f145c280f5144124ae20a892a944328ac03787c51106233c3af87430da61bbc5108a09113e0f6444482210ffe261c70d886c94430eb42b58a210ae524ae45d8b0908d2))) (q (q (ReplayFast.packedGroup 6 0x210c194806511a20d4c1af882d0fbe254c4be88ad060e0e6455c827491a3210c03287950652279c18a87df03da254c70d81350e9a31e442e83c901011e8627284dd0f4123261a98355102a1f7c48f84e509ba19a444240a9844e0c944e18181137a33dc16280a91a010a46459885f0376117a0f5c30d052207aa461c3071531004e009828b056234f245ac3cb10b508e61e5809f03120e62003c007047122ce0038e10915b001c68348a7800e383244fc007153922560038e0a9107001c6014879800e377a436c0071bb900c6003803090bf001c6f54855800e2a9a423c00714a1019e00380668eaf001c3ab464f800e193a277c00709dd20c60038bbc88c3001c2304819800e215222fc00708bd0e9600383a48757001c1d5442b800e10aa3ffc007127110b6003842c8753001c1d442fd800e0bf2210c0070841114600384508fc7001c4b342d9800e0b62202c00708090f2e00383ca813f001c04f44b3839612ca3e2c3d516310d1e003843f089601ec0a9845f07fa0af44648287068e0d14641809e8f7713ec47485228f53039c59f47a785e618823d2c7bb096115de2bb8db4805b27cc01647a39ab200b23cfc57715410fee2bb83fa8f3336e4016463f8c7e00b23cbcadf00591e566a3802c8e9b1d34016420d841a00b20f0c1e100591e4e47f802c88bb1174016479192e600b23c7c79100591e364e4802c8c0f181c01643c7878e00b23c4caf300591e164bb802c8b2316440164749977600b2384cc6b00591c1661e802c8e0315dc5e946fd918600b2373ca8f00591ae64a2802c8bf317e4016464d974a00b2324cb8d0059185652f802c8c232d54016460f90be00b2305ca7b00591826544802c8b731c2401645a18d7200b22cfc8fd005916764d3802c8b3327040164597939e00b22cac94b0059164e4e2802c8b1f25040164235846a00b22c3c587005908ce119802c87b70f6c016458d8c1e00b22c5c60900591626305802c8aa7154c01645858b0a00b22a8c6490059152e326802c8863165c01644078b3200b2200c59500590f862bb879487bf15dc308423b8aee08ea1a7c59300590a362c6802c84d7162c01640978b1e00b204ac589005902362a8802c80d7152c01640398aee0f8201bc5770b3900ce2bb83de802315dc2d0400f86fe19cc6fd400780d600dc0468011000e003c01980390f0609ac1b1835f06321e9c3b781ed09be01fc47a84d9086100e60468097012a00e448b427f873e0e74180832c807300dc06b8038806b0ecc50440338f2600dc0198011000e00d40078317062a07b4135878303961e2c4c28d870f122b3c09a83290f1a236c4738cc50f461dbc0038799080e1e9c6098c0915d909ae04b8095011a03cc48b406b8022001c00789130f161e4c03589e90f0501ae01b81cb00d6004400780070f16244c0198035130a0c5c18a8789026a0ca43c688db139a24fc3d1876f00de1e9c632877c80d70044003800f12260d5c01cc4e30f4d00de4a8834f075a004400780070f1609fc0358119051a025c01c803701e6317c4f38a2b0a6a2b0418c879f06be1e9c0f6802709761dbc20087970f1a280c1d7859f0f46169463285e70c2609aa2cfc7990d92233c37983c1844222221a7c011001e001c3c5827f066703cc24d427f801e0044003827f0f4e035c3c5427f800e003c008879b000e003c00887830f1601ac146809506661e7c25d879707820ca43c68c3b0f46167c0f6821b0632319413f8c650f521e646c6834f005a17ec4dd804911ad0d3e63287a9012e02540468039006e00d432686b9096a17cc30985b90b7619145a78cb5069e16c61c8834a8b3f01ac14684bb0f2e004400780070f1600641e083290f1a30ec3d18039006e101c3c781f905e6091453082270be61ae43d24407962e179c2ba85730a9616821e0c95700d50cce146849d097e0f8c0358007001e00443c181c30cf21e2c08c8019006600d41e0829b066607b418c831501ea038c09a83290f1a087463287a917260d9c203872686670f0414d828d093a12fc1f18007001e00443c186790f1601ac08c80190f320ccc3d18d4908021e3446d8a310402349c07184070e4e0d9c2cf83210aaa2e3a2cfc3e30f32089c1108dd50d9a13cc66f4555848a02a412344078daa2b1c46a4401806e00cc48c433389ba0cca1e0c78f051a127425f8007001e00443c1806b038619e43c58119003200cc3cc8035026a0ca43c6821b139a07e418c84dd01ea038c19987a30b92349c1e089890a463304084899f0cf60bac12243c18f3213dc27986c90cca34d2199c4e5086223ec2a685df080101ae199879f002236741468007001e0064035878b098603bc52081230632007c1e0852309e21e6401a8529134202ac23e862f12ee00b46cd8691063e15fa1e0c0ef131e1e7c0088007001e1df43258039006a300425a40fb809626ea035c0111b3a0f0408f811b000e003c00c8793034606ac0ce83330f3e0a3401b80330f320c6418b81ed0f16130c0358321080e1e342aa827304e20e34180859f0f1e1ea415380fa8aab1e642cc859b005a1e8c6a48d9a80d700446ce80fd063e0da418b831906661e7c01b87990b62167c3d4855506ea1e9436589c500d516c63c6832d124d167e3458011000e003c2d8839f0b3e0c0445f86731926244a2d8c03700660044003800f0d5e) (ReplayFast.packedGroup 6 0x232440a87df114a125c18c8d49076607b46cd88691106101c031820c80e703bc45583170632284c03986510cda20b459d836f088501ce077831903da21ec24d83ad00e6229448f88fb088220541af87de80e7268431780ef146a28ac18c8207188a07dc0398c330bee023c55e409181de0244509889a812303bc18b8667047a04643258dfb0d4a145c3ab8199073e183422080908333199c077887b073e067427787df06be205463288a5188a0c646a48a410246367c0fb810301fa226c35f889f0da636ea095c01911521f040cc87fb0a021d5c0dd8007105a0c1c194840502551406194889118521f7c28089e6825722ac642812a8a030d5442f882c88cf0d7c4f042318b8230620ccc019112222a40cc81b3840207e4452881518ca34944558231105906663e08019112222a40d98199115511062728ce48333066441689cd06320c5440a80f311921f7c4a984e519ca08f42f183e508a201dc4778c73190d0f961cf879105d226f20ccc31901e61f7c27284dd033222120d9c891036608c44484019912222a4488801907ca08c64e6881515ce197c4548b9116b62d3c1b78909044217dc6e58427063228c40f68241114a01ac2f385730c220eb443483f508de08c2213c0f501e6038c38d898b06810f9645489110032224441683e5084e06ce18c80f301c603d443d831503660d9c393872511aa08841908555164d06ce43d82f304ae092c5a4821f044e1afc36981b31136110433d8b27009e0c8c0c186970cb6197446785d708ce18a2220c2f3009202ac43486290b2635a20d9c8d50e061afc11382f310f606cc02480ab1baa189c31484fd0bee35f20d9c87b0cf62c9c0d9850102123862213c1ed040207e40f881ff114a20542f387a10fbe317c0798a2b09361afc1d686ef0ae62224113806a87cb22a441689110032224443d80ef1b1a0c640f681f903e207fc60d881514661e8459687de84af0bcc65940198ff600643e0889101de22a4488831903da095c01d81251482040408180fd146a110c1b78375063e109c220826907c9109e0778985146a0c6443d84270d262bfc3b286e5195606941538766884f03bc454887b0be617dc21388150f2a01cc45244279136152c0778319130a081c15388a5084e10c4035864901291d9e454881506ce1e543938c331149110e36786950d2e0c842ff8aff03b21d9a220c5fb118e15fc46e88a484af1fec00c87c1115224443c6821f06420c945ad836901f2040c416889b0cda095c2fd83e11a1a160c1a584f107a218e4568425780321f04448821f064a040c44d80fd01f20c841b4898501de0c6445488430d5e244443d82570882109c62282a7114a1e5440a444181de0c640f6887b10d219242c388a51a92125c1038b53075a2054050840b088211ec22189f88b0f1a1c308442781de0c640f689851b3e229412dc9fb0e99095e2a5825b04ae101c2c38399098612b40c684268f1b22443e080ef063207b44c287fb1086244443d878d04e20f942188407114a21a46228cce87cb22443e080ef063207b44c287fb10f617ec642882d0fb220541f285c1188a0af4452859b0f4221a401984c3089a2a6c24a849b09d2226c23e83ad099e1cc425543e58bf603bc3fd887b0c42187c05883e5114a14fc6a488bd1b360ddc38e43e590f6166c4348a2b1582126c1f2896e8fb30a9c15086208f1b07b41748301072a20541398207054e229431085fb0861006645488430d5e2444448812b0bf62d3c416866d003222b442183290fb2017c02c83cb0f1a0e641a581c310aa1f7c14389e706be205200cc5fb169e20b410f83e1118e0c84452836900320d2a456c5fb169e20b44488301060e0bfc40a8c99114a00644568d4b0fbd1f66421832904da07b418c80f30fbe254c128c3990267252409a40198c8a18e42fd8b4f105a0c3418780190266087c68683250b0613c425080f907a212d444d4133842e0164321832912be09b42cd83970eae04d409f8111097d04ae4218329112204ac3218639026610c4128895f0f2617cc5a787d884a310c43218329043e08d442a83f100ca094402c844687e32abc192413390860ca4099821f046a0c84192885506d203e412a83988267229431c864310860ca41f88065080e04cc13a826b102a0ba42f98bd487e3229431c864310860ca443488cd076604cc01d805907e20f4404b826511d21f66416878d861a1f62099c84306020ca4136896503da084c18c801901e603444aa87de8257210c194878d114a04ac10f823510aa2d6c190882d06d219b41cc834d10b61d5c0a9881518961f7a095c78d114a210c194889111a21e8c43483b311d220b433688cd060209b4099805f025622d2466c8a5102a1744502413387660ca4136803b00be0fc41e583d107320d340e18133119a1f7c2568c31113523a65738de31212260440a8dcb060209b401d83f107ea128446bc46f12792346421832903da0c6418a80f30fbe254c46880f9026a325401d806504ba21a41cc83b31b3e0f2c1fa882d0c2e2d3a468c981064620b41b4866d07320d340a987568f1b210c194889100d61e5421888d111ae1e3422381ed041e006440a8319062a03cc1a987df105a05545c2866d06a20f74470828c91af1e54194821f046a21545ad8321105a0da43368399069609345d685df005923463ca88150862)) (q (ReplayFast.packedGroup 6 0x20a45568baf06961e343e9491d83960e7a48cc64b0a1a1a9248bc06304e1244e459839b03a60f2a485c4d909be2852482c6750cee1f4a481c4d70a351d1e3a38764816b02d4136473d8e7a20b247fc73b077d01061e9846b17f6129c2548041090e13e446a86ca91fb17cc04a4303814e06c2042c08506051f7e04287de83cb02140f240a9810a02a2478c0851365180e042860291db021459148eb810a375a474c0851bdd23860428adc8db3021436c417b810a05ea3acc0850eb1172e04285ca919f021446748df810a366a46ec0851a9923460428c36919b02145f348c9810a2de2461c0851a4122d6042899e829f02140a748ad810a2d32455c08518891c76042871c9153021464e48a5810a320244dc08517d119ee042867a912302146064733810a1cca445c08511d9221e0428b36910b021453f4883810a2e3a0d8c085036121fe0428b4690fb021457a487b810a2c9a43bc085162121ce0428ae290d3021448246bd810a1af2364c0850d911d7e042875e90c302145254843810a23aa372c0850dc920ee0428a1a8dbf021436f482d810a282a365c0850d9520960428b00901b021451c4755810a25ba342c0851465116604288f088331a1411e841903da285c33586690cda194422c87d31356104c14d836f1b1a0c645ad8981169e242411083730bee109a22cc685083207b450b866d08b220a418a835509ca1f6a22cc4df0cda07b418c80ef01c603d43aa84e508b11d56575871f96b626045c982210ea91a1638f86848f7310c43cb46858d0a106450b866b0cd219b431d8015002e26ac56d80310ad63214218471f8e3e1a1426f8a17083219b431d87b9088a15aa3dcc21503da10c42cd8c85100a208c2cb83148e3f10640f6866d0fd61fdc27287cb01e6251a35bcae715d6183e23583ed07ea012449e459788d617ec60282a50c4d12ce23585968833285c33586690cda18ec20c8015002e00344d583a50ae215cc2f389bf190a10c44e68ada883318ec20c4459905203cc3e744578fb626143d544558132237a229c111026910662f284450ae5105e64288288827005c43e431d80ee0f2a184c5fd05da189a044c0850ec61d843a2875f07aa022a042c4b30109021e25b84aa810b0c24042831d10c1021622b86b70832021404480870826105c22a887707b6152c200845908a6183c5b0861f096e14342e084ab197e12341e2871e88ab11544394309861221fa35bcb0711150c2622b888708b2114c18444578d6e20ea22ac45708aa2faa35bcb610d6e20343dc8cdd09b21c7a406c6b70cd220b434446b796c21aca301c1a70c0505ee0bd899e83130e1c0c444438976110a28ec1cd1185071619781c4897f147425f44c38a3a130a0eac51d03a913a628e84e889cf1474273453b8a3a1ada23dc51d08f511de28e84768a37147428d45198a3a1462275c51d09d5006629d8018839f073c00c41d383a600620dcc1b9003106f60de8018837f06fc00c45098a12006226dc4db0031136626c801883a3074400c44b98972006225bc4b7003112f625e80188a7314e400c45338a66006223ac475003114c629880188a5b14b400c45118a220062285c50b00311436286801889c3138400c44df89be00620e4c1c90031138e27180188d631ac400c41cb83960062359c6b300311fce2258bbe8f73115c22c86510cce1a4c44547378bca185238fc017002a003439b445d8a960f6c04b431d90762d8400c845d0fe60c743dc871f110e24ec40684b308aa114c5ac85c10ba221fc21883ed075a1ae238fc0d710e50c76439883b16c2006422b80ef1b560c744438b07145e222c4b58824863b12cc439845308aa0fb41d9887f00d60eb40778b61003211743f98a230e9a20340f6871f063920b62e08b588c470854016445d88a611545b387b907e60fb41d688731b5a0ecc43f845d16be006222ec45908a6188c22e883b15de187c359865f10851176259888b117e25b41b488d308b9188e4438b071116188c440882512d620ea311c4b303da090c035845908a615cc2e086228faf040c25444b389662d8400c44b39076115422c887b0f72160c434888b105a14fc2a382270966203438f898510e51c7e1b0835f110e138c3eb44b38fe621fc044808508b2114c14d830118ca221c31382f90e3e1c2c105836306ae1f5c259882484170c5c18a8023041521ee22c845510f60ca4441487b83a221a444586b110f60e0c1ce48838fe6089c2c1487b873a0da44e187f30eae0e8a434c82d0c562bba421c231104920b622a84590af91e5e1b78796902b24b44dd83e714a50c0e100892d0632009405441898ce6062217ec2fd05650aae15582fc85f70c0c17d809e888319c42204189831a062431c86a48033006406b88908ff70a3c2f082ba8fbf2d2c12480450d95029621a83bf014a11ca3e0c5f3069d1e862cd89d28f230734228478d852a10b20f2c36103c91d9e222843f08210eae2a783aa8c930ca4531450180d6191a24bc8e1069d110e1ed8dec888311446de809e841b089c12b41b3840e248a0ccc3750bfe29a4190412b96b6260411780fd160502461aa807300de0c5a039c35506290066421812b112203bc18c80730ff6224400c81b31151023e1e5834c80e708f40958019112222a4039809106d20e0c228838106fe261441680a10eae03bc43d835306aa) (q (ReplayFast.packedGroup 6 0x1c359811510262224502821f1016346423583f5130e00ec1ec803704e51b162b48811100e205c4f38315130a1f340f6897709ca1acc08a881309ba25cc4df854d11f615b41d684930c5a18bc3dd86c51016283423583f5014e22d41ba8ae48d8b1a2c2cd86090d8a1fa22b4c81d100e280c40d86af141615a43f44a0b9022236c40b897713ce1f322b4c811100e1abc18b80f301de1f343d781c3065215a2502c811100e03cc07787cd1c361eba501c0d7102127e606b881a80ab068c1bb8054928f155c68c849a8df3201c35986f9128d27ce25e81d1027d14660d38a0c89af06fc16c839a8327135c0c98518939f18a44c6c1a903421c722d6c6bf139d16ae2d685aa90b32f6c5928a310a0e21643bc4715981e374a37cc4d912e510162f98b6c850728ac35f88591ada0c6210dc3250642060441d86cb0e2a1afc6198282827334bc12440558202362427d81868053070c1b483a3064603e409c8321043e00a44b8898d0232058c40886f901ae201440d83cb0d661374272840500aa12fc4df8b8517461dba014c1c306d20e8c4b8898d02c600a41b48119102203d407186f9100a0f2c02f80d713520d9c395821b03ae001237cc81101c603d406b89f310361bbc35986af0df20c8c35f8321103a076c32f890906e6365c1a049f39022035c40d86b30d5e0c8c40e811506e6042a4c6c81106d2070c06b881b131a1acc1c88323063203e420281ed026a202c01d846b07ea0eb468c88fb09ca272e26e89be931b25dc6148959902e28c43f448fd8386202c08a8813097604dc405805b00c2070c0408115102612ec34588fd13861e24481c193120523f602d836906de20143368b8502a61dbc4ac89ca880b03e40e18405103a045440984bb0271101607c81c3080a018409a460183860ca4032813d0976204c08a881d0d5e15a65e7840488cb0b444c6846507ea0fb4023857b1279052e5ad82d1130203f41ad8b3b14620c640ec814b0c0204aa2b3c5c10ad2159c47e861e93e313c467e49e387a232c232bc06f1101195632a86571059278600e8023048d12462488630937718844dd861e93bb14bc13949d7815a2d8a4e9c6ef05ee08fc41d888902120c92181cb450605273e43d887e93931a4c34a83770a052716258848d0a35270620c8500887310e421b83f4937b188430f82c5137702c438e49b386c6330c1b18c1319da302441649a7880e154a4d2c4f50cba316c66587650f7622d24cfca2b0b4a03bc4f28ac1093607b41d688fb102e356c619882c93170c6424d81ed1c0e1fd24c1c0db0cf525fe0cb851a92ef106434484dd12e7177c6c046c188d62984360852092df2dec5398581020e203205ac215016a329a4b6c08d0b7d25ae02c8c9692cf17ec367862b0afd257e03284bd0279255e02f8c589187133c28c489599ce22c20e7c439086e0fb20dec1cf037a027a43ac1cf08ea00622a9c553046611721f3c0f906490cae11b886083cf00d43d5810306460ddc1ba87db020611fc4f880ef15220c640928123004e306c1f380a708b1077625e832a806b257c08a8875006a1f2c08a847f0fa2074435980070f9e32144c08b5b1be22b9c08381dd092a08bc07a8b02806b045401a87db12ae1f9444a832302122d3c34a87d10f9e28d407a88c305ee079a44ac9570fca00d408a836906de1f443e781d10d660e7c17481e78cda1acc0f3468d8b8a05ca01ac5fb112a1f843ed847f1a92259c3468d7100691a3611085430d1a0c8201ac03511d5259e32d85aa92cb035c3f2415b82b60d2244ac115112a257e3f2895781ae1f6a477ccc50d95225620c87d10d6621e626f84d9194a2662436c6b30fa11296243810709491f8e3b288b50a451df63a2882c825b0bfc42a41158efa04b41ba837709ee1d9408a47c58c62041c46447a1842e1e823b2c7650a45045627b8ba114e2374c5398bd10bee04523bec12d09ee342c18f8d0c838307041d24765815e1482181c123060604921c5c6c90ec90d1e33c835706c60e2c41a82ab0fcd0d0e08181010d961a143a287c4863b0c3c0478159013d0bf61dc88ce85630c8c07c8c94847315cc016864307c202d411c42ab85620aac212842f051e34ec3be807b10f20bf42f085e303da22c46d388b685570d1c43682ab089632b43f1831d02e90aae1a3886d055623bc1e58aa912ad0aae1a1834706920abc155434782ae0d1c65642ab855622540ba4347856205541a3877c92af0ac44ee82bd056a01ec147877d1aee32b24aac0451ac1254626e8c9e8687212c1e5807706f613bc1be845f02ea0d0c0ab83fd1959253e31382a50c3d10f626c8cac881b103c21e840c807b0bdc01e824a82970dbc32f871b11aa2dc44c186fb09960d540a5494b8baa18820e4c1c9013d0d962ea836492931064652494788321a224a2c4d909be1f4a3bfc0a111bd1cfe21f801887d70f441a743bf828e075650782f303fa174405286290c42092c5c085c90aca11ac23480210a0e0efc39f877e828f0bcc0fe85d1014a3634314824b15461594235846908e2008431583bf0e7622920a2c145028e233a052c5d103fa0bcc12585650c5230b401083eb014902f605e81d492830f7404a493b87b6168a49cc54b07b62aaa496c5fb17c524ae0df81d3013d249e081888e9247089c02580fb1aea25d40fd82eb05e21a123c6c36906de) (ReplayFast.packedGroup 6 0x19c3278bcf10520da4228889909c6032e32f835313020cf413d869715d60c5406584cb040a13b222ac23504d9062e3368419105d052e32f8796817311bc31440298052204202bc6b3123900a601486c50172062a014c0290d8a062c0b180571016201c3d781c308aa1abc359881d02960ba41cc83290fd2363417b8a0d0a1f384c45a414b8d8a201c22a86b30d5e207408a881300ae202c0c5881108d6058c2b486270bfe17ec2a5814b09ca182c21884dd0fd228344df8e13131622d41898d668297201c36284550d5e207402b880b10221acc23586270bee18a42b488171a32044c6a485cf17160c4c0fb8ac1119d00a60c5880702961ebc22a8391072600a222ac0570d8a062c408880b0ad225dc40b89ff0626044a0a5c18b0296204220fc0ef13fd0f9633a830d1bb5062e02b880b1022035c40d87cd0ad2201c1aa80f3100a0f943d7841f03161abc40e846b141a126c0d081a9158228d41d78c070d2a189c1ba814f0e39062e02b880b1022035c40d87cd01e615a41aa880507ca1ebc20f8947102e19b43448cdd031617044b9881d098a11ac506849b034206a41d78d64883f035c40d88070d661be40e8800712b10f9602b880b01e6146402b880b01ae206c37c89ff102d015e40889f900ae204c40883e5022a107a1f2c3e500ae204c408841f89c6317c3e643e5900e20743578811117e015c40983e30ad225e466e85c1031625dc40b8d491426282418980e3077215844cd88c90a860f3e2798dd4831715a440387cd09d20d5426a84cf100a0dfc42886a480af015c40880d7103612ec3d784b7093a15a4403818b0f9a0d5440282bf103a192c357837f02d50afe0d380ef0c06279402a835b03ee2b0466d8529110e235423881990d95062e02b881109761ebc0a5c0d7103602e6272899f1395015e40889f902961ebc408805701721f341e7818b0d1203a451a82be831717040c542bf942e0afc367418b9022127405c87cd02961ebc0c583cf0a7e15842af83bd077203a40fb849507c622b21e7c3e50fd2127402b881101721f340a587af0316155c2b488070a960f6c2038355100a19b4206858f0f4a232c004830f011e018c1e7440d8cda1914246848f083e34f21f2c49d102202e43e6814b0f5e062c0748a308317205c30186f8829702e43e685690296062a16ac63b011a1a2466e85ee8297052c02b8807025a19b405c80570fd20b543448973138624e216ac7e90f9a205c68888108297052c05c805705a904b6453812d000d0b5615f8369100e1a2466e8db3137e13a440e85b703a20dbc1ce839f100a0ca4287834908aa03544da42bf8cda285c1b78804829719ac1b480b900ae24e43448db30b8220741bb83750bf637444dd40b989ba02e43d782bf11a6052a15fc81100ae03bc4bb881702c619e42b482bf103a0dbc1bb83670e4e1c8c37b8319158205340668c32857f0da402b880712ee205c40880ef14621fa4206864b0d4a37ec28b85f30eae0e7c0ce84ef02461c1418f88c48297204405c87af00ae10344038977102e058c33c856905aa06740e584ef0646052c15f881d0c960e044f286a5041207dc2788685184a290216ac0b90f5e015c4038977102e20440778a310fd210340b186790ad2052c40e89e504120c8410f82d511be0284228889f05fe0e7a16ac4070b29052e077832306b60c646ad8ac101fa07dc61988cf0e4e196c1b3869702961a5205cc057100e070c05c82d5065218044af42d5900e070c4bb83e30fd21fd42728137137e018427188fd103a11441f240b9900e070c02b840d12ee205c07c80b906521fa427289bf06460da41cf868905d20da42da85b31b1637ec2a583db103a0d3c1b782d5100a193428740b9900e070c05c440d8c7a18cc328866d142e20141b7895a83170d544024057900e015c40e86af0d89015e02b818a878f302c67a89e105ee086a02bc057100a321402b88050cbe24b42a58797130219045114057925a1a2c50186b50cda240c2a983c70ede015c10b8586878f0f6c2a5848f1012163c4bf84aa80af280c02b855307b6152c403876f0f4a0f1c02e86410c8a103c698845d0dfa11ec6d485b118f1015e2a983db0a96201c3c7844300ca0ca43b78031081a103c02b847a9207125c2fd868b14061ad4336832f047a24b433c849d07c615a4403836906ee0dd44818817138a15f41e883d5126a1d0c3a584f10e4a210c1b384711a1d27162fd862f0a7a26ec2e0856b075a124c4084935994212b41a5834d1196063c1f08a04920717ec4818bf8925b280c24e83e3031608f42cd8407102e17ec29f88bd092e2fe41bb890387aa26ec3a285c30b9e23844d7865d1591125e2fd8bf5064624d434c418b8fd2125c4e1818b1212260427880f90f11062e34583db0a96280c403880503160df419180f9138a1e2224bc7e90d16280c35a836906de2014336818b092e0d34481892c892f18e43228dcf182e25820c5ca030d6a19b42a583db0316190c322830d1942163c48180f9064a0d2410f849683170d2c1a68903141616ec0c54a2381f2163a50dc3e70b1d282e2a584ab1942190431e834f05b60d2a502c7570c91280e40386b30d8915a62b486c59406206a2b4c6c511b61fa42ab85691022201c18a831703da08240fb80f301c603bc36686bf0f9a1ebc037874b0da61bbc0e18329100a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c4548227064a0c841b485470d660ba417782f70d0a015c1cf87e1033a0392465c0bd044e33c447b83250b0625542a38103020222a417786cb0d0a1d1401f83d5048e009c1fa861d175522a66ba8b1b1769047608e811b13c22ddc1628684817b02f40c4c1890f791ba667a86ea8313035c3e340bd9a6e1f0c45487b11386089c192818106d2201c11e832d0f6602f43e483750b0e201c12b80290dd2053c3de40bd900e1abc4a4839d0736355c0c480bc9153270c4e6836f00521f2463287b2914f33d45dc47218db22c6a2a9c7a700510be629f85fb17f222f42c383d50aa61d2c3a2872111c2187c310847105f1205e23588170feb11ac52382f70fea18a2452c36f17220f6c3e0cb5b0d2a087c3e0489f93de14a445a80a7146d1ba640387b318ca1f242c387ab0dd2355c3d885a515ce2bac4f786270a52224617b88b4910f0bcc5ea484d81ea2dca40ec6d3009e20ec67d8a48903711ac6238868902f24f44218be510c1204e2eb86f8900f201c35987b2902335245628d27133615842a188ea900f138c3d584df135a201c65a802906be202e6378316900f136426f86ac89ef0dac19082c9067108a61b5822906410b1e31482c70c3d08562cd82151b2908962fd846b08e211a42c3837d1a1a1a6434982250c5618b432d88cd0afa1d7c3708bb286fb17ec235847108d213dc27d888b0a8a29344d78bd682b70df40ad480587e6309c1f647f587b224f43a1804908721d7a3f4c4fb06ee2e0c6c48e13030d1f96046854b0b660d3c49d826a8f9b19a42d986888f7f13ec52388428f5f136451f47a589b61cf2108c21100510e9e238883a802b005c0068015074d1e5e077898517920c623c8c419123d1e3610a80288f13253411d476f884210ac2734767888a1d9c2c284088e7b1cf426f8dae8e7b2ccc27189988df327bc30f427d8a8a09f2370c4f919dd02be0578a208d8b335c702410d88d61d7c434874307b204341f9438b95820e2c57f467f99961d9441d464f956a00a2326c22711ee0c942a3868480830f4c63b874f020608ac11680408c67012c37088d707e918063a286ca88cb28344334429865210a442a838105fe0e6a16bc39d0746296c0ca82d7013d116e359839c876f14fc1d983b9115907163f083b70fca173432c81c50cfd0ede1db87e088530e741d183830ead0ede11e83b70fce10a43d586af1bc60d6c01483010fb627940f6845b083e06743ea839f06d2114419080a1043e237c203891688b727940fb80ef11560d6c22d8a41024603f435f86d3185d10a635783291bc600a41808a4f0f220e8a1dbc3b703ce1f741b7868b065e24245498b4f09e217cc21487ab0642087c2c887d508b7107c3ed44298d660ca40e884b9073a006426f8a5b08b610a43c443b786de079c32f823d076e32144c0832112122bac5738b4f1bc613d42fb89250682076c4908d78876f079c3ee836f0cbe1b3c02a8981064224245a780fd043e17cc2fb85910faa11941d983b70762122a2d8cb8918f5165639e83c28b0f13d45ef45698926120c24088ce89df0b4c6b141c9885e10944a484e9122106e60dc81c889db30b40264417834206a4365427b8cbe2bf2126c2d10d09051e17a899682430c5c3ec8318818b04543df4067907e0314014812104f6224c10385d1049a051c11e8417063206646f185650ac220a4012854300ce0ca43de80db0d7e310c3868435045e18a419082f510f5105e13d88930052174444c8a170aa21c142778de310520dfc3518405880a0e7a0a3c02904f6224c3fb81d51126051c014424d84f632644494121907e04844498c990d5e2264432824d028e1fda126c4070d5e226435985d1040e379c2b083ad0a7a150c18c8025022a066444786fd08ba1e3c2f9821f0f7a187c310832501621a12090c83f0d5e226435988650242105c1268115111e164c1278586849b01ac2cd86af11321acc08a888f0dfa164c1718587043e09342778ad90641105e35788990bf6106427286b310ca045420b84ed045a154c5fa857d06d214f45d787a10f160c343c645538bf60f543a587450aa625ec31080b108d2210c1bb889a8aa7171c2eb89af17be20b2276c5fb1a1a0c842bf858309ea13ec1ba854513de26bc2eb861e8243048441f44c1822a223a090c7f70d5e22643598115111e083430440c5805220fc0628120867b0bcc497412182421fda13dc4e512922132090c2f3024227344148c1909c61704543412183f21abc359889905e611ac1258a610c5201245c085f70bae293429040c5907e058c09086af0d662264235827b112613940628055067a12160f681f5040a070418984850b820a8c4ae802c890b066431482f5112103160b186b30d5e226413d889309ca0454447846b067a07b40fa8205018a070618b8ce9098103163de8329038613940b186eb018a031c67a89810646087c414836909ba0e643e9875705fe2e8c47d811103810cf60b1827b11260f8c18a8597086201ac3438bd884f711ac10385d106322b146f3856113a2066431483b1076e150c17a88a5149a1afc34b8bf701b605ea090c4dd09ca1f4c4a4889309ba13943e984e304f60ca43de82070cd204842a188f90ac10486103831901b60d6c2d28d1b0e96048446788a90bb21592090c207063219a434485c11bce266c506846b090a04845c3427b82c6) (ReplayFast.packedGroup 6 0x15c2f986af0d5213c43f1443d823a052408c822708c2225a1c4c3a7029210246fa8667044e276c4e1836d023a046408f8369064a015c2f9843d09e21aac3258841093e22ec1c4443d829210244ed89c306da047408c87e2829327a42048b7f074e047411389c306da2d6c4ed807303f20d540f8820100520c5c67a8897107e089c4e1836900ae17cc63286af09461aa42788148874f089c5ad8899044e2d6c1d389ea87f7284c56084951a7e1bcc37886e50ec614143b243a7844e2d6c4e1811d023210241b6832513b6015c0b1811f0bea226445d843d0712030419a86310a8e14a414183a6871317d411389c306da0c944ed838914e61c844b743898bea15e425086310a4e198c4f7411d8812089c5ad811d0f920c9467889c313b6015c4aa888307121ba42944389844e255430d846b0a71047623982270812270c1b6836913b6015c2f9811d0f66047c1c486d90f8d0e2632c8d14823f22d405380ad04910476113840913860da419289db00ae17cc08e86a909e21b7c08f82490c36148208ec409044e0c9408180f913860db41b489db00ae17cc37d84f10712192c58e86ab0c7a199c25a83fb07a200cc2c08a5307c618bc2a38617023a011401f8342823b04a44aa811c8c2f046c08f8495048e139c44981ed0fe50e2642086af114217d44aa865910762d943af8e050c2e18641c485288df710241138cf113860c944ed8057044e255444186df0dd3047c66282468dbf089c4aa852717ee186c29ccb1b068511ce2048227064a276c29c84730f6514e62048b7f044e0c944ed853908e61f1a29cc5390812270c1b480570be61b6633386af1bf61aa411e832d118606341ce45398812089c1928b5b13b61f24239c1a701ca069c1138955141a0d0a204c9c306da0da4113832516b6015c2f98a4508121b7c36c847317121f22239c32516b611cc354850d0a72142c286832513b6201c3338cf1020625e466e85310f0e0e7c2f182e90fbe00a236fc3690f6625a4424810308e6199c48c88408db31b6423986a90a1a114427185399b8e1f1a204ca45044e2d6c29c84090db3218c45b440980ae17cc1138b5b1386291429c854503a20da4239840887d30fa401445458fa2138c4244539948a089c4e18b5b00ae17cc1aa89e7107e0d544f389cd00520da40e8889908e61aa428883e888e724443588848853f0d6414f85d7028a0cfa230ca2f110207fc0f886e888a31eac08187dc887b120469f86f510c11026354851107d2273401443e988be0e7a121c911116d031e66e843c8183151405bc1f10629015e02b80ab018e12e424e8119044e095c0148d371ba223dc5f185470a1a15144258347016e1acc45b40b78972074405b88b7115e192c2868abb00321c0421f8b330bc219bc41889190d4211442bb80c114dd02de50b87911162246432584610a1a11441c0838d0d42006405b85770f3e0ae209cc5471771031e05580c71a6e089c09c824905e61b6406741398156015c08c82270486160c04d862707d204e43ad8d84848700ec69b80c7007202ac02b82f30052033c12184731092211441c85e7083212f43448539107e24cc204447380ae02ac0e880c71a6e0bcc06782e913860da4113839f0d661ac445b89611b9e128468640cf9142227442080cf08321acc3444243844e2fba063c0ab00ae046411389c30b060c940c086fb08e623a4379824307a62224063875c8487270c11383250302026c2c18057023202ac23982ef0dbe1b44121804f13c20c62239c09b0c42189c2e983e908e61d6c09c409b85ee026a3aec3e914ba189a37dc6fb01ae223a37dc22704921b6617789c3064a060417b86cb048e041c6624545862a0c5c0ff88a682932c6c12488d5184a1b2a055c2270eba02ac1798db6815723dc2a389c3044e0c940c08057023202ac0f6824511d21bcc0a48889018e0c620a4c181020e1512055c75d017a23dc2a3853d1386089c19281810b06015c08c8149020e151405582448a8b0b1417b86cb11aa27840ff8318829308f40a482c505ee210c3a583d507c611ac00887690c3d02ae47b85450c56270c11383250302160c69b8057023202ac0838149058a0bdc12188430db21d2c3bb83d508d6187c21c85dc8db30d5c5b288250b0e1b620a4ca610c4e0f54238874b0dae04e2055c1ff11ee15142a3862f0c56270c11383250302160c69b80570232331435f86fb0dde02ac444835716ca0d8c250880d029213323aec8f70a8a151c3158227138634dc02b8119062e33d44f086bf0d020c5c67a831511ce02ae05582c513a5154e2e085e70aa502f669b80bd0c9b22bc300c0d7112502f669b8845017a1a2c69b86791386089c47b8545064a060402b81190d5e095c05584a386d20ba4162882505ee0e7c36581c30fc20d5467640ab94c209243108627015610dc09c85dd0eba1b4a05ecd37138623dc2a2862b044e0c940c08057023222c408a858717221a4c1ba889d09e22f8c25d889310d6053c5308d9919b222d445d4057817a2f1405e822712aa015c11e84a311ee0f8c6ba80fb0a7a004417781ed0c9a006c22344a3844e255467888f70b060c942a388a907aa0404177860080af02f4465822700ae33c419288f70b06255408181010a8e22a417786cb0c9a1d1401f83d50946091a02bcd37115e211447b82270b06151c1138cf1064a)) (q (ReplayFast.packedGroup 6 0x152c3a6802d075a177c37383d107b632c43ea43bb801e152c3e581c50a7204640f683bb040a07d410387e100d610c43a6802d075a177c5c586e714da0f441ed86d1130e1f521ddc32905e217ac0e68855050e115402c844e84b707143d580ef0632115c3e5832f0cf2096c3f082071a92107c1b387270daa30cc07e80dd0246029c028425b83da003c12d4391838a0da41bf83cb06420c8c3f380a1060e087c07c8391063207b420183290f5609361918101064207641a386171a9e18645ba869507760932201c00f0b3231c413687e1080e017c3ea841f0f550e460778c950f550cde3308852847f18ac33182fd0ac507ce5748221066e34220e2c7cf0fa208fc0e284df1afd071611f86b3071207143e587e103e61f9c32f8679001e1a2426c873d064e02340fe89f50faa079c3ee854b11490e2620c8878847f07cc3f3865f001e0dbc0f387dd0a9608fc6c68321064624241b98d4f169e0d1c10f80f909e217cc1c487e1102e1f543c2864111490e2611e87dd0fce003c30485a10faa0f443df86b7075e218211fc1e70fba152c32f87cb038a01ac3dc41f3801e154433386af0e0a25e466e81f3071213a42628441099e100c05086a106d217cc11f87cb038a0d4c36f423f8b8208fa1c4c67909b21cf41a9832683e71abc33c81f309b21cf44a483270fc207143e581fd062907ce2e0800f0d5e199c382855109d2131422084cf0806028435083690be607cc11fc32113b6229c3108553107608fc43987e083e71abc0f9400f8fa2003c4b240bd8d161ad205ac0ef1485003e00787cf016a003c3e78c850fce02f42ee835311ce07ce3e5842908ad02d63578c850fcd003e00787cb017a02d410685dc816b003c3e586af08121f9a007c0bd001e07cc35786b306d20e4c1c883cb0fce259c1a38d4f014217ec10f822d0d3202d444d84fb102507ce05e800f0d5e1acc3f381f303ce1f543ee84510d0e0e22228c1ed041e085c4f287830f56043c1948065097604ea1c4c59b0fe6350c274881915c107ce05e85fb047a11ac31382e90fd228340ce80ad07320ca43d589e5090a26841da88df0e3a18bc277400f817a177409687ab001e115c3ec89e4817b07cc35986af0fce17ec05e87e103e61abc3f386b3118e087c3e5811505f20f8c1d98a81140e11ac01b81ed0ba20fd41788d5e83e71f840f987cb038a1f3c3368451040e0e22228c8f913350e263e587cf025a1eac00788c5045614fc45e866d08a21f9c2af898511560c8c1bb83888abf040447c89ba88a30bc43e7812d0f5619e4569819d01de2614104812306ce03f4589400f8be617ec3f3800f19e61f7422884f1131107ce3f0853f044e102402b8a0f0fce17d468f88c303e624042e082b5064e281c2af89990dfe0ee426288cf19ea1252461c0571bb2266a459c9550d0922a60c185048bb71a0c2ed86808f130aac41a42898512027a13ac78904e9229e5c18b3881c3120c0708494912b0ef41db4881958a15942b185cf0a8615a2076c3bd01da280242dc6690fdd18ce1ed884089470ecc3194029894600a210ac21500510a6e4b58028816b02d401440678536019a16ac29b05a9215e653802890630a6c44a42ab855600a2413c29b1925202648980288ff71fec0144291852200a2009c01300510bee17d802888270a6c20946238c4600a22cfc59f00511fbe65a802884ff09fc01447df916600a20b5c29b02d5020614d80808f2b31f40144791853637323bbccc700511dce6e180288ed33554014475d996e00a23adc29b1b511cee69280288e431e5401447019aba00a2160c29b05811bee4a1802884a7094c014452b8a5600a2374c29b10111b9652780288dbf319401446d985362eb235ec831005117c614d8b288bdf1fbc014430b861600a22f5c85b0051117e22f80288bd3215c01443fd87fa00a22f3ca750051178e47a80288bc3246c014444f889e00a203bc077005101d603a802885130a2401442af855e00a2142c28500510ab61568028851f0a3c0144343853617c2193c5e300510c162f0802886030a6c2f7407b80f600a2145c28b00510bc61808028852f0a6c14b42eb91b200a215dc2bb00510ade15b802885730ae4014407d80fa00a203cc07900510af62f48028856b17ac0144247856a00a210cc2bd0051084e2f3802883f7084c01441ef843200a207dc305005100fe1138cf100ae03ec0f782470aaa2e0401f8343064907be113832103de089c67881fb05a60c94080868505e21f7a07dc227009603ec4918d7512ea07ec19382f105d6235441386ca81bb037452c4655860e0f2a2edc5db1b42195215fc115057d19fe17283de8c3303bc51a4617946a35aa2e5c361062a304c18b81f51a36172c34145ff81f20444191875715b1032e1b780ca8bbb1e440144579865202640dd8846850f0a1c01445398d5e10a2251c32906420c941b480f918fa216c0e6844f00b204ea239c26d04de019401b42d185a211861698320887b06146e442b3856600a220ac4710c4e02b429240c9890213d432e84150d2617fc57d87bb0cfe2b042498c570eca1b2c39d802501922c3c46a44098bf6015a1d3c6bd0ee617721c4c7d913750d1e32d8b6882930d1c425411d80ae089c4ed89c306d20db4204811d02320e9c0a4838908c210f41b6811f145614a430d8471048a331444144618232) (ReplayFast.packedGroup 6 0x193c32bc6cb1a5a22d2327c46b1b1a0bbc65e80510aa219cc360425188d60bc41948529033a09421e1c0a107961e54049800e832328b423581430786175c3144081992a0ca40e18c29026a1d5c1ce80590322020231bc00f0c33279c44944e389c60d7c007461785b616fa304c1151141137626e800e8a03140400746058c6e190432f87c08bff0d5c32b8a2e8beb291441445bb850e24ac13f45b98792193a2d0c067062d16661a989848b1f06f425c88468acf0744565456387660ee41de88768abf0ba46104555840e0c544f280668a4719e426c873d128a317c26c84df0f0d14261bf879488af0ca417f8398889f189c4a5845681571fa4055844f0d22270a280c1630f49121618a81f90fed119e220889688b30d844c9445788d621ba22ac0e3063111465f88800889f1f8c66586050c5613bc34c4441950a1fda206c1e5107d100e16088e310890ce608a87f8866703cc233429d89be13645978c110d11097e21e8e148383254c007419590b6137c3d7412f90ba0d441a48195174d047e17883a2818f13bc0c289ba80a304bc08f87c91132279410381c100a2244445f87ef018d07060978403116d052603388e2825f22c4028811f0f9222640778317029222dc48885dd06be218a028c11f0f920a7418b831905ce052445b805103ea019c0e082a7040a11c4161887c80a3047c3e4829d025e097c0078c15003e180c44c401f8632069c094801f0f5203f40fb86bf0a321b4c294847100a1097e08f87c9053a0c5c0a488b7025e200c44c82ed116227ec12f42ed85ce0c641ad841f115607dc16182ab0d0a049622c8124855706ac6168a40853b047c3e480ef113104be08f87c9048604bc06d80fd18360c62121c1f104420c645ae8324825f047c3e488991be603bc4f288f1142628c45218c1b03f2180c43f868506d61e5a08fc119025e200c14e88b711320bb420688b1042628ac08f80f318be0ccc18c83ad004e07b40f885730d7e01ac37782271111047e44c8243025e200c19c829d116e14ec1768a2b0232003c4a882ab0b4a20d408e89db114e1f8c1db86f1198a047c18c822118a9047e08f88890aaa22ec607440d8672090c29d8899025e200c176820111b6352451888c3158a03cc071800f055620d44ed81f3114e23541dbc77b0d96141c57c424386720a741214339853a22dc17683b71162216c19c43b785da0a742ee88b68673226419c800f01e604bc518880286730a7422842ed853a22dc176835f001e0ce4458840d05da0a7445b889906be003c272812f10060bcc0fc811912220c6407a80e3048a13741108227044632b412588d50d7e16943bd86d30a0e026c530804e867304bc40181f9113217443d382c3158a2162176c12f11ce200a14ec12f1006052402d8898825f226409780d7116d07261e4878e825f22640e488b1025e212c488844e838b12ec2a581c4839304bc27184d909be0724656412f825e22620a1c2ed05ea0a74441883b02860ce2128c39906d208e63b883ca825f110445b8239075a0ccc007884b0652070c2728a091146386c2ff812f079908e611c800f1096110445b83b71162070c22a85df04a11156220845192a222da12fc77312a108e622088b7076e22c420c80f313ce0c64425835506be07b4194883505e2084c10c8247050e08e2128c54d065223ec2b5825f04ca09421dbc84b076e003c44c845510e20ecc6a28a2d0076114222ac3b7001e22646a4855707c601942288207106217446f38319158a15841d683b901c6150c3c78391114511460e1832902661e521dbc8991a92155c0798c5f093631a418c849511460eb40fb83b70f1d113e09688351bc60bc461489e9001d019e1af8067001d110633c86b510960ca40a48683148a17541488834881b25244a844038292314c18a884b001e29141038788879f1afc40e43c781e62b021c4c4e3001d072e0e5800e8597028c1008072858b17dc08642c385a2188416182c5064106660cc871d0c51096e1d68a770acd05761b48c8a801f003c3ed415990861daa03cc30f06960d34143815d02b2027c18582fb00f2086210ac2f10429079e23783f4838b101c03289a708861ffa007c00f12c9016e6c38c131986302467c882c806b0a1c2dc400f801e016c01a416b970619ea02dc5510a961f9c0f387dc806b096c1c48a3101de1eac1008ac501c6236c6a481c5065e19e402d87dd006a1f9c0b58bc70402150c110832103be0b2c1e34391879e233a02dc25b071228c407787ab040208f40e2866d001e100c436811307221f543208645091a123c1ed84bb1a7a0b6c1a785f30b76221c4cc8013087e108402d87668807096c1c48a3101de1eac1008abf0aae08f40e2800f081a0e4420187d50766124a201c4b9081a19b433c83db0b1e12ac07c8509064a087c34487e50e790e4651880ef0f56080400781130faa0f6c25d858f095603e427883250646148c3b2822302f50e263f0839104b608f400787e703ce1f7430487d50fa2100c35983888807363406487e9141a0eec17b87f50bee29821ddc93d132222d21c8c7e107221b7c3e84391801e15440e2816b8fa21abc1bf816a84b71f2c0e2800f0fa20e4412d812d0a721acc3f381150fba0eec18c80f508061f8408988810faa10a61d6878e8807152c3368403042e083c3c1830f091e1402201c43100d6))) (q (q (ReplayFast.packedGroup 6 0xbcc68b47c18ffa1e8c19382b5147e19ac2e084d905861f0441783550de91f063d18327056a28fc449866b098a0cbc37a87bf829e1ee621e8df88f5f03bc407804b14c91eae1c086a485af04b416b86c08f4b009c56081f505420a9c4678469161222ec312843d03560b4443e47a39796224c3d18a3f09ca30644f4882e8f4719ac344479f942e1bd23cbc869119e03f460e47958cce1a7c1a586a50aee15420c9c6670d3e1a8c32581928f130884467478382aa003a3aec08f02a6027a3adc1c7013d1d060e98bcc8e270c1c1c042ff8cce0e1c17f46738cce0e1433946f58d12337419386b789ba28fa1efc15702aa28fc3c0828f00f60ae217fc153069909a603b809e84bb1a740e8805f07020e843ab82ff04d20974288869f0f3e0f7c65486690d4904e61138cf513c21adc1ea81390b011ade3a586f511111a3e442883b0bae171c3af4547897222820a2c8cf028a198c63144f78a221d5a225c0810d49105e35b82b2832315442c586690c2e0d3a03ac075089610fc5cc821882cb317c44b404d909221bc11e85190f8e105c41989e900e60d5418b8c35003a05946f181f50d9a29b446a86bf0e821b445068191035201320b2c355062e007461a8a0d034206a40b284f711a21b2c2b786f10a8e08ac5138888882f105c4374673850e0d2a20bc46b0ce6099c1af8309003a037c18a81f511aa105c506467386520bc414880bd06fe2e7c1cc4649900221bc45786730d1e1d742cd86488d1f01ac400886f0b36117445087c7112e11fc081832510422a441e883d7012e1d2c2a8871314520dd43478da5045d19ce400886f0ce6228411a821f0eb6087c3a787c68ce722bc2cd81c90f8e1e0c25b88971092180c339478380d608cc3bd821f14351dee24787a107511d763848848839307240e2470980ca0ca44f9464980d6117445080650eba045442485510652215432487a30eae24dc384475b80ca2124194885507e119ce3e38897046608d410f806b130a0c9419080f902060da445086fd0ce61e843da4673843e123c3c2875b0ece20cc5ad85170ce6027c0e3827e8ecf29f4187815506991d6e1a9875b106605541a44603953e180a3aec06b046a117445081150aa216343c9473d84ce0d7c06f80f1062a07d446a80930d9504fe09f886f0226225a09fc32900ca27cc08a88a1097604fc0e18073189620cc05e8290847301dc03d83cb0a561ed41878155011d01be4578849112e261418b87c7062a03cc194820703860bc41cc806f06d208e4419405b80b61fb2350c0810c961a82382ca9f11411b9e2a886a28dbf015c40046d580be0e061c18381013d1b4e2a8863b0cde19a400a809486232a9418c400b80160c420adc42f01320a5c0ad46c18652070c1d1422d8cbe0d045788696807312ec01c40b789e203e43c2405b862e20fc07980b700b6151205bc317107e038c07a8df5016e1b343a5831503da08040fc8845042601ac308857310720eb42358a0911190076012801d145906c611681b08d6f16dc10c451b8516004c0ab8350896312c40cb851a8d17139434546b58be61a7a358c1550eb902a66a480a88d5f02342c586a1069e02041ee43038d0a0c0a031c06308ea01dc06146ab80fa0862354c66706a20d3416e83e1070e027c17d89168cff1a8433f86a48d17137450a44eb87a20f6c59a884089d3054c0cd416382c613a20bac16309d501fe0b1807e82bf058c0af400f82ea003a270c4e1001d136e26d800e836b06d400741b7836e003a03bc077001d01ee03d800e838f071c00741c38386003a03ec07d001d1396272800e82af055c007416f82de003a0b8c171001d054e0a9800e82a30544007416d82da003a0aac155001d14ee345853a8a371a2c28d46138d16184a028c6ab00a11a8635080508d4b1a9402846a38d46014234fc6a900a1144628880508d3b1ac4028458b8b16014228ac51500a118363068050870b0e140284387870e01421c1c38300a10e061c080508a27144c02845178a2e01422c6c58d00a10dfe1bf80508d371a7c02846998d3a0142339c69b00a119c635780508aa31544028466f8ce20142334c66f00a1192e32580508ccf19cc02845db86c2176a1ddc3bb03610a7e2e3829e8153080405443598c5e22b20a1c359028519861ba8d328c9f194c34a464d86ee36221fcc67507f1004e18680128c6f12f443a41178cd2045a221c54b0885180610b8d4285930b246bc41178bbe33fa069c117174e034a291c689064e148a2d7c49d07b90b3616685ae837306e4007450b8a1601422d5c0f101be233a29cc6af190a0142286cda31b0e324418a45098b5621a2264c8ed083620ec43486bf0902132442744378a8e15fa21acc4f0f7905fe0bf892487f30a3c4b64357886a10dc2b240818a1a0142003c0810c9a243c19486b3000e0e8c16bc82f06a60bc2040c90f065209b4300868b115e1acc00383a305ae0bc4040863684db014429c864c80530fe418b83190052014429c88af06c20d5c1b1882f0a12003a014c40703da019419481150bf622743ec84bb05e209b410f83e100510fe620380650652243c25e813d01f20fe445786b3000e20bc642853900a10fe618b836107f217aa128c82f0f8611ac12887fd0a4214a40be864f06d20dfc0288115068e3634204881b127a0ebc691464f88d614a4290817d0ffa) (ReplayFast.packedGroup 6 0x1c2e6824d0a66098603b80c309c2098410c82b30b6e17b2126c01908c619f430f865104990d763ab856706d2001c2e683c306ba19f21e1c6bb0f610d7632c890c83fb0a541c0869d00c21d0414a837f000e07f4101c35d014507f6003829500c21a6434d850b0702074c1c1875706fe239403b852d09c2030c13084170a6d057e26b839c81ff1a7433386a50c721e52076c69d0cce16ec1a58349061e057a030c29500c20ff407f80070406200434e80ed0d3e17cc36f855108da163417986a5125628f4337886f16661cfc25b85010e0a225a07fc20300c20ff4400800709e2020445081fd05e617443a98a3d0ac218bc07f420380c20ff44008007052a1a7425280ed0d3e17cc36f855108da1634352892b0c76199c337839f10662ccc174845f02ee276c5a1873f000e0ff440080610aa2080c081874f043e08841e183d1012e168c1f1880f112d080e45084b710de128c44b40ed86d20e04050887f040603b444b44a59002046434e84f10a22020422f88a102060c8c252836908f20e7c2538cc9033a20cc072875887fb0b841fe44a78d3a0cb4404447983960e7a030c06108f2129c254cc4b000d129e003829510021a742538a0f08da1402253c37f139a20ca23cc2e100c3001c1fe880105aa0184688889688db1544334858b0d450ab63378669166501860038801052a08040e8869d112e01841cf845f0a221a7c2f980570b161402030c1d10d3a0e0c1c0845f00ee1404030863710de0ecc540858b05590186040852d1142030c0308c2b14110ff61888295000e0ff4226c0d70fed0ff60e5869d0b9a0ff41cf82e908be188428886b487fb0dfc06b89b711b50f7e34e837f04fd0f0e25384a9098e121c23c43878be6014217fc2ff0ce6027a0e0c1c105fe19cc17d809f00ee11d454c4333917a21a214ac83f052a001c1c3884906660e221c3c29505c32394003429585c20a521a0c50b0d490ade4ec82b686230d8c628800685af0c9c56d42d5900e1f1a07fc99b164a03fa13dc27b10910ab62808a090cd21a84450429d811a0f6c0c842959092244414e428b8aa219a435742818cce076213dc7ed04db001c128c2011b4d09362f986a083530e1c04f41958a421d8c0d085048317072c34e837f073905fe1b48771070105be007834d089a01ec40c84e6829b055c0a984e7013e0a1c1fe4075838e06dc04f828702de0d22036c077001e055c0aa84e707fa01d4036410b83860e6422f815306920ab4007406d85161dba02fc04b13aa279406e88ee800f224c00380d7115d00a6352839f0a22117a003c84500be001c1af8618800f001c359805f005219c415f88928053017c13680070d6601b43fe805f11260cbc17887c301e60c640f683c304a221ac0148d9480db001c02f86b30ce2042c417835515d62b9c039831719da01b4365847103520bdc31386910a49042e003867100be1acc1978d8d112603243df405f8216053402f8316829b04644b1405f89ba001c359810b00be019c077831909ca126c5158a3f0b4a1e9209ec5b50b661bf2085c05f000e19c43598115021620bc1a9836f130209ec6a7817e8217001c33886b300be0454449813d062a361c70b81f50d8e1afc37984dd09ca1fa44d28a3f0216169419188cf10f611a42eb8b0905ea1a44312413d89ba065433687c3000e19c4359805f022a224c09e83290386227427287e9147e2edc3e18329038621ac235859718ae28344a7808d0be60b4434885bf116a25c414982950142016418e8780827b1ff4552825704420c6406480f501c61f24066c6cd0b8e175c430405f80be138c02f80070f86224c0e1813d062e20bc0c580f501c60c540a680cd03b30c3428d414d8ffa15bc2f581d914d5033600386710d660454449805f062e038c07a813d105e030416a82211529017e44980070d6619c402f80ef06320334417836f16b6260412681d901fa290c0d58bf30add033600386b30ce2017c077831903da2b0402a8679065e0d9c39387230dee05340668cc50ffa0bc438086b703b70ad4355405f800e224c09e882f09ba017a09ec6b30ce2045432f836f16b614e44c08aeb15ce353c1a3817f0682076c14087170de215243a8810a80bf001c35986790ce204543e1889303862274197866d00260d9c393874505aa1ff419485eb07860da41e582510646017c43580f9097604f216ac32f032a001c3598671022a1f0c44981c3113a10241ec82d510d612ec221878100f635cc007839509ca0f7a16aca4704a106563438007862206540038b310f8604b4136c82f13d2224a003c19505aa0b5c1368007062204b4065882e85af065418882f10d820b5627187c2832b224c0ca87c304da001c15f826d000e045444e81950f86015418887a301de2b0418c846d0542170448382d705aa0f6c2a58407012e025411a85b30c2511b63d18327056a28fc33586f484db224c13687c301de0c5c13687c3000e11b4301889288db224c3cf8353105e09b43e180ef142e1e8c2e08929113a192c18c87c1054211b2136c26d06210b5e543886a832b0c44096882f06aa0b5a003c311000e1f0c0ca84e3930a224a0cac4e303291f061bf86a286231ff43e0831111cd1f063d18327056a28fc449866b06220c5c07986f486231f040338aa513ca1f041af8aa500ce1ff43d185c107120c4407180f50f93)) (q (ReplayFast.packedGroup 6 0x81c03085d111c62394413880110660ca41bf83190366051c1618399004a1d5c44b817701c60ee426487e285db12a417d8007040e238c6f1806713ca0bb43d842fb80a609e450b8671000e081c2a880610232070c14682fb05fb174418c81d51a92038c3e442fb8ba2378c3f5837f080a1f02176c27900a6285c338855106021f0214bc381036e0a5a16cc381036e0e72166c39b0746071c1c042c98e660c8a0c6c66706fe1f04352839d0736063416c42a998de168214ecd1d10dd0a5e338839c824b192c50b8671060e1d5c1c08124851b070c1948671073a1c4c36042799932001a092c5170d4900e62088039081502a6173812480a702a43d98279071a014a054c00700a6081c0548061107e17444fa8839193206cc5628561075a0ee41de85430f1e210418c80e3072109e62018052847f199c0aa8647069a0d441c285bd052d08a614081db83b607ee21681df861e1ac20edc07b03f6178a0e9c551091a144c1ed84b4803f039c00f4053907e001c03080a900a608f40e2c0ef05d9014e0308007053a014c0544179970613e44c441059a92361c18a81f7186605e2029c053020a06d60798107892a126c0e98318820b014c29f87b3047a35241a7883900ca06d440f81051b0e0c540fb810708fe0cdc318866305fa2822083cd491b0e0c540fb86cd0e9630cc3b1853f117a0f5450c82cd114e1f8c28284cb0cc60cfa082c53f1a920714082847f066e18c433183350646041c467823f0626356a082c53f117a20e43d98841097604140ce813701f20c8c19a817b0c6211c40568ab306b1071629f81f70456077c1988320820b22ec29f88bd06b20cdc3188663066a233c191810513de14a20dac281036a1e6c03d81fb0bc61a2a0dac30f0d621a2a029c23d0f6635241a7883900a6317c079849b08522102029c23d04f2207c0298d49069e361c18a81f718661b34002874b0e220f5c0da822f05920b0c1b5833b0cc623820dac6c70de60c941908889030234fc539833702f3233c47080bf87722e6a029c7b304f2207c11e8d49069e20e4203806500a6067405f817904e20ba417d8177160a210423f8337036a0b4411486270a3e37520dac8b508e2189c31485f30a0e173c146877907a229cc3af4179847a1ecc6a4834f107207b40fd8319158a2afc0e280e31082229c6938391109e08a433188b513de21cc0568b7c817f067411e87b31a920d3c41c821f04b20c9419084bb02f20dac19a8841116a11fc0838471015a0cdc42786290b9e0e42029c23d0f6635241a788391176014c05f81ed03f60c6456281c501c62104453852911720e4411489ee80a71ecc11e8d49069e20e403282e905f605dc0da805306460c941b58335160a210423f8a91109e0aa2029c7b3117635241a7883901f204dc25d884108fe22e408383370722218411486dd0dae210c4f7807100a602ca05fc8bb080e01946a481db04e2087c192832101f20cd405f884108fe22e43e240bf89760f6c20780bf026d0d3e1d9811317162dbc51681f7186629b447086d109d909e6345832704f10a7614e800685af295c003429d853a20fa15ac2c30a1d0a7652b8848815302a43f64295856a0b5a13dc8370d1102a600380a9178620fa05fc0bf08f502a60548007040230fc41f42798b160fe2054c061000e02a43c883bf0ba20cf450789f515460d5c2a8853d0c5e20e42e48db1067a221c10f822308e217cc38a8633069d02a613d8061000e20fc42682010226285c33c80a91462038c55f849307720a542e085590c6216a43458839053a02342c585bf108209e41c882211a110a5642682011462038c55f84930772236c08980a9164a1584141800511aa1504377872b072222241b38223114e0eda0e9c1f7112906fe5c183fa82bf16343734061837e0a54030869d073a057c298869e80c30a5434e80610702074c0df83a307120a5425480fa81ff1a7407f84f708f106fe14a81bf00c20d741948807071b1554003435d80c20a5434e8a17071a0d041bf864b09b20d721c6ca170d3a148a1aec4df04c10c063448cdd060106fe0df832c83fb1a74288853107d106fe0fe829503a20d7400381bf19321542180c5b3060106fe030829503fa285c34e86a3052a07f403081d106ba285c34e8007071206fc3e68c1919ba0c021aec061142e0a5434e839f08be1444352864b0a4507f614a806106fe001c1c481bf837e07f2130c85b0a6d07f616587f6837f27a405140ed99ba14da030c007052a03b4130806118961a740e5839c80c30984076829500c206fc34e82f108f220241d081d103f90986076829500c21a743a0838083fb16c43e340ed837e001c14a806103fa09846258007052a01840df83290f8e07f413080ed0b610d06325844a84c31a7410182610eae144447180ff104e20ca130c69d08f1080e178847883fb06fc14a806106521f1c003837f040616c40fe42039bc620ca0fec295071a0e3c1c081bf00c20ca43e3800704c211d4437841f112d06fe0fe8061052a001c1ae81bf0405093634e824d074106fe34e81bf11ca0d02126c2e904990d061788808837f0d7419488e501db199c34e85bb04fe0d2c0df8639068203b21aec69d08f20ba4178824d8eae144434f85f3129507f60fe829506fe080c00341fd800e239414a869d00c20dfc1c1838103fa0d743a081d30eae) (ReplayFast.packedGroup 6 0xd4003806f019230cc08288e10a82196c24889ec83c703d40378035000e032456282d7000a22041dc8861046e0c52076c4dd01d9059e0508d40814721ec4fb406f80de028c0b3803502e6225a094c2c3060630b44eb812882cf01bc0518dc5112d028e051838880df078c051800700de08045628167065e001c1008005006a28c446d8d8d01c603d41b387270e52235438c85430d85059e0518389006a028c037800704022b1400288330cbe2b9c6a4831901c62ba40a4c71b13020dbc1b9822c827f01f40f9406f81ae01bc0518544823f109c24a406f806a08e4051800500de2004359814880df00d400380a3039600140b383290bd6047c1b4832300de04fc07c831312be27fc437416785aa001c4558b9b07720ef413d84811341028e01a80070592028c14a8c410402225c16582d901ce03c406f88db1b1a059c11885650ac22c9431588d50d7e0b7c1ab83b1043a18a216fc62f0c5600d40038c43119202e426684ff0d9508c6359823085b3001c518829581460a541888896852b0b2400280a30fee0bc4359856718de0c5c18c835503da20a438089448147078c051427b99b602c44f240a381460b54074800719b6126c5608d5b077a02c418c40a384f6078c00282c901e60744003831706320d540f680a3059a200435984d9052a3062166c32905e217ac1b483cb12ae0c820c7c2f1031d0b2641f8007052f03cc18c8bb11ab60a5c51580b0852f00d4003865d0902126431840b1800e07dc01a8c330d7e233c47085f7068e2af430f80b110f509ee688800684a300d400388cf0d7e0d1c55e82f710f508e663f8006845f001401a80070a7e17ec45e89ba843b0bdc1e7887b087a1a5a009c675002502e617b80b8840f0ca40ee411f8d66047a0f9cc670471078e0038c7f0069031e00380350b9a194c002853f0bf6322c0638ac883672aac25884aa8327001401a865b0cbe0caa0a4c85b04f619ac2728ada817f139418040a5813e0a1c1a4400585c20012046c83b0d961afc387822f19e10086203845d0b2202341728612800b0014003820713ea0522002c0bf000e1744103800505e602944f2833d06ae29240d98c2d0042360a002c007040e0c540028067112d001600382070ba200d42b08543063206cc01282c3193203bc0718811000a1b1c38886f3045e222205fc007017e05260a48896817f001c2e88035017e081c18c8d4901c603240c941d585be184a09ec6fd027a11741718612816f0f6c1b789091302181405b40bf8bb202fa0e6c2431be616b20e2c75f10f50186434883b11fe27b2029c16d069100d60038061006a014c2e68a3b05860d6c6df81f7038a10f41b841c5972e1a1416440fb859a03ec16c845e80a7001c01a825100a50216100808480a700d40038c53006a07540298007038a07340f187ad05e201d451d87b080eb0dfc03a839883c728ec0e187f710520dfc2f541cd838a07343de407586fe01d20e6c05306521fda0e2c00714ae00d20dac3810739064e4648560831f101c6ca415f887a2fda054c11303561a14054411382461a142388528820f1544046858b04d502661908c610645021640a8084806b075402980070132041c44b80350f8e3444030801f803e001a01acd1101e6200417881b5062e0d54051837f0bd621542c68034820f02640898007020e31bc518410780c2001c083801f0f79041e03081d500a6285c3388007020e15440af837f014631bc50e415f84fe1a940ce898e820f31bc08341138132001c089805303aa19c450b80610402063c2a882cb06320dfc07880df02be215417e418f800e08040298671059608c44cd411380a607540898061000e1fdc079849b07720c642ae83c71456024c16187b911d9044e1948671023e1b940e68380813301840038193112e0714029800700c207540c9889702fe20041008ac5109a236c51888c301c62afc44083b9022617042ac86310132131446786c903e61992089c201158a2c9416188d50e4e0edc453836681330184029819303aa001c089817f1002070c0b08b33013201f4174839508be003c524818f1751058621284e68133014c0ea819300c205fc0e18b3300fa003c10c82b9087e31cc0f1821d1af60534175809902c105fe0e1832902fe17aa089c897022607163e38bc30f8e071444b417786d21dfc1c041138232070c13088010402044c518884d01c62afc24980850aa208040b582fd073e1944174845f0c6229240bb85430ab230b41e7416b86d20e041908323014205aa130c2f10d81064e0ea805305da08f40c9832d0ce20b3407d829708bd064e17680530ce2064c2a8833104c21374272846d0fa50cc602981c300c2001c2a88a1700a619c40ea884d1462038c17e826180a6075427284dd142e19c41bf826085fb1a8c352839f0be613c4174845f082a302c0bb867a8327014c33882ed142e0184029800700ae047446185f317da0dfc3e0819310a10bb602981d500c2001c1768a170ce20cc43388a1705f90cc642d8cdd060313743e942fd90b6337426e81c50d590bb650b80530ce20754146827a84f306dc3ad41d589520bb4003806104f2239417e87c71786075217ec20702320bf217dc6670f8109e617d82ed000e081c13c806111ca17443e3831906b615840a380db0a860b0c00286850e2208bc19242fb80a6070c08c82ed000e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e217842309a6002c2e08173112e1f1c49487e90686228444b80ef0b8202f409e823905860aac235805f0331002e035800b077a152c02983c3077e0bac037405380160ef421186e907860bac029806b04d9014e13d89a70edd002e029800b018a06dc44b89291141002e02984d1085e152c00581d5098606cc1e881b7112e1f1c419880110de0ed463b8994836f035c2fa405382ea014c19a832d017a1f7a052c1c7036e0f2c052413d80d60b1409e43c3877e225c3e383c1900203bc0fc8318877f07942e587bc877b03142e5860885c701ac175826d052e14bc3c242e1889208620eac06b058a1bf414b82e300d60b1430986fc801710bc03582eb06ae0bc419b8219048e11240ea86fc8013002400541e18a9601ac16283db03c20b2a145c53b067908d611a82e0820f0a2c1628106836b074434e83290e8206d21dcc0ff031e2cca014c69d0cce0dfc01443b380d6025c5ce8094876317cc3d343ab83da02ea1d3c46b07470c540f6825a873f19c419e423f861e08fa12dc2eb00d6096a1c8c06711cd0e3e34e80fa871b170422c425b805a096c0b44385989e1eb212ec0530fbd001612e800486e30eac002436b8ef600120e4c1c90009001e003864886bb001c301435b8b72001208bc1170009096e12d800483df07bc00243598ee600121abc78d0009085610a8004819f001c067434f8d7a00121a5c5530009084e1098004867f1c84002433d8bba001219dc00710090cde2cf8004866b188c00243318e760012195c007074d08461088004864f215c002431b93820012189c0070b290c464a48004860b10640024303800e15ba180c7fb00090bf63d0800485f33234002420b800e082a176c73700090bae218800485cb18fc00242e18f260012016c02d000901ae035800485bf1ae400242d98b3a001216bc79900090b2e308800485931d2400242c58802001215ec5f900090a5e2c98004852b1d34002428f8c2a001213dc601000909de3b4800484db2f640024253888e0012128c8fb000908e641e8004846f1bec002423184a60012117ccb9000908b665480048437268c0024217800e1b8a107c0070a910826305800484031cc400241f794f200120edc5e10009063e182800482f7177c00241698ae20012095c20f0009044e10b8004820b0f2400240ff857a001207ec5e5000903962b58004818f15b400240bb8ae60012058c575000902a62a78004814f15340024091878a0012042c59b000901be0a5883280c336342e2810c806b0014218878d05e20ca413b86d5074100865ca893c803f0dfc07f40078aae0016058883f003e04640378035000e0084002811500c202143fb88c70bf60be41788329043e08ac2c38c0508e6170c2e781ed0b560c62030c0b1003e00d40378115111e001c01080050122018410088db1b1a28c456280f101be05a4053886509760f6c054852508d211c410d82210cf609441bb8d4e815301bc01a84f109ea13ec256810507cd018603780b1003e00d408a888f0fee02a4432846b000e008412f8c4700c223843a283d907da157418c8c49062902a6058883f000a12ec032818f07b6101c69840a7804205a4506806e812300d401080050121007e01080b10f7a31bc037801f004102364c68a0c80c301bc2358035022a001430f808d0331007e00f89fd00c1007e010801f00dd01860378035000e00840d38c5b01ca02c402a8d8d1176029c2e18e2500c1029e4348b410f2d02362fb808c804302c4010883e811b30b40bd4021804201bc01a8007011a31741008df703990236010806f006a001c05887f700aa0d6c063822f058602345ad8d510255023601a8007004201bc05380b10fee031c1618055045e0d6c33c80a9017607dc0d5808c818f008400380b1006a01bc1ad85cf0b86031c414865f1212260407e848a818f029c00280b10cda07640ed80be817700d4010806f014e19e40548055045e001c10481f7006a01bc00280550586044c04689bb01b611c435f85270e1a1a446f240a9800e001418a83190ac20d6c1b380db0a862c4a053c0b1112e08b4063822d004202c444b806f006a194c08a80070b9a26c411b82c306b6369c52a81f70151014e0db81c708be0f2c04f828700a60ae201bc1b708bd008605887bd0042001c0378035000a02c40e18115010a1fdc46383290bd6321417c821f10520f8c1e5803700ee02ec28e402180de00d400280b10f7a070c08a888f014e1fdc19485eb06d20d1c6a78321043e0084432817b007625c20bdc06f08d6001c1f98a2d07b20ec43be40a7800e02c403780350462363408a888f0f7a28c411c886508d6007404c852902f602b40538a488473152c0e18005016201bc01a84bb07b6110c05b88290cda07643c580bf036601ec193828f0c8a003c60c85e9069508c611880b10f7908de01a865300de001c2e6846b0d8a0b0c5b2825f058a187a118c22d016201bc00280350fee02f4130422d816209b444b421d80fa24120f1c3670e4e064e37883c111a90416110806f000e19ec46a88e11c4902c60038297032604140588193063204160378007006a032432f80e301ea04145628abf0ac622020c9c1e3043a02c600382091582356c16b83170162064c5c5855b0ea108760038ac11ab60b5c0028ac510c21cb41b3831a83c704140f141f383860b32082c31301c6) (ReplayFast.packedGroup 6 0x1fdc24e82bd052e075c140821f105226dc1928a2f13b603046618c09182604044f08796810700b41ec874b0e8a1c1c1db8083035900b652383bb04460bbc2308a608047002c011802d0aa203346a581e5114203441f183dd097e0b2410f832502061f1c0e1825881a308f400340cd81ae228462f817f12521f1a051c5510b1a08d2016c02d05d608f46a58a8b000e11ac06585c10145032e16181470c3e17cc172821f06420c940c087330d960d4c28640a38bae171c05187c7019220cc1a9850d062a20b40f6805f16dd03260e1832906fe0e643ab81110a2e13a2051c985054e2792016c23d005a053c2e080a315aa001c506846b0586273a051c23d01ae05fc00387c708d603bc15582c30c520b9c38e402d847a0f8c06b80068047225c0058551005a223c051836113720c5c01185db19ea33ac10f83d10591028e175855100d6028c43283dd029e02542e085f319c1028e178888f047a154403582150f7a28a44938325043e0b3c0ed82c90c0e00ec1e883f70be6307c09387d7066e06ac28f85c10e3a1892016ca8b0aa20cd42e080ff031e1f4c3378513005a219423586bb0c3e20a42f9837f00a100b614b852f03a5002e016883f00160a2c037cd4b0a760186188868a805b002c016821302f603f4037811500c21e1c6a584dc80c3002c016813d022a084c0bd80fd0b8201bc6a5806108d6097c06482c3028e187c49e8bff180d018626e876c805b002c0518119005a01bc035811500c20ce46c680c90fd2032c43384650c1e03741dd83ad00920bdc59e80ba81970bb416581ed187e13743c385a5113d018608c802d00de152c03080d11a96070c51587e9134a032c6c681f904ae0bcc18c8221110a03d406640cb8fd2352c27284dd022a01ac3f88adb08d6283406587eb021a02ec0f68315129e17cc1688117116a0b6c1f580ae81a3045408c867900d603440f68a2b0fd20c5418c80f301ea070c26e84e504da035438f81e281ab07bc108854b0fe21dd456d8c57091e043c278831b096a03542c2800f055e045a086c5a5060a01ac1d684490926003c23e862d02a60c6c1a285bf0be6162434a8693013e0dd469180a112790346182868900d602ec2248445079a0c9c0158395072e114c22f40a3801600b403780a3067203146f98d8d048603bc02a80b5948621f2051c00b005a01bc035854b03c2130c0518d4b09ba139451580b5075a02ec0f6841313ca0c642d287b70f5a269407a83af0f12095a05ac493093611f407781b313c61eda051c1e10a96028c0f6821103de27943db879d18ae123c278831b01a212ba051c06b01760eb4224849b064e0aec07782e905b612cc3db402d80de0bac16c82df00d607dc1d2802d03da028c194833f060a045405a8d4b062a070c1a9882b088a0c3c0aa826d069a019409940b585be01ac221844504d9028e05189e50189028e035854b091e052c18d830f13ca1ec2037c4c10a9601bc109813d00ce2194473846b07461fda037c1150982028c030886508d6097c03787f71b1a283429084f501ba0e4405a40dd88d601ac04986cb127a33b41f68c49075a0eac18c40b58cf202fc1dd85a50092389421c832a8147045426087bd00aa01bc3fb81e11b1a21945ee8a0d03560eea037c33f005a019c4d4400b801637d2030c1c903c1014e1d280ba8017002c171800b00a617040308119071a225c6a5813d10de0324235825f028e0be2030c5c108b2225c3e380ef130a04f414e846b06320a84314405f875a02c2029c00b0482014c0058069112e352c0e1805f100207e422a81e110de2004179825704be08e202fc329017a217c32a839c80a7002c1df88970f8e03bc1e1831903da00b2005c00b01ba05d405a8053021a017c24e8061112e20cc437880101920dbc484825f0cbe2d6c573806f068e088423e811e80c30664064806080bf0bac1ab82f106520cdc02f826f0892109415b4053816a1274005832f021a053c02988971002058461f83c703e21efc141808301450586437814f1002225c0e180bd0192097c6c684e7086605845958a61110a169c195416186d2059c1e54053829e194c06b88650fee1b1402940b5801602d406ec5c102e60ee205ac0dd02c2053c05a88970f8e20cc4008df301de290c4ca40b58332291451587b10fd602d40e641998bfe20a20b0c00b02c2075206ec10d029e066444b87c710de2004077804b148603740e64199829e0cb457b80bd04b9053e1ab82f105c20cda086c33503c1002e211842f021a0d0c08685c1001602f40a781730c11053e262813d029e04f42e0811902e6225c419886f13d20984400825f169e02e40cc414f8b820464262832f05220ca4700889710de200412f846b1b1a02e40a782f98c3e066615a88bb180d0436086819905c701a4304424180d2225c4198d4b0195066621781d500d2225c43784cf14561fa40cc880105e6095c11cc8dd08a10666246842305c5043608681758982035c304405f842a017a086c00b098a10bc211849d091a075402f806f156205d426a810d027e003a086c4c501ae194c3fb805310c901be2a5849d00c2225c400886f10662d6c4c0825f06de24244ed865f044203e41a384f1084e12d418c83d10482271a030c65316ca05cc2e285ff0fd6208c12f8d8d0219017e17582f106520cdc17c83cc80a705cc3dd8b6500c1)) (q (ReplayFast.packedGroup 6 0x304419836f0cbe26045ad8909068e0dcc1108427063212540ff84830291000e11081f10489000600581cb0026003c44b87f710ca194c0cc804f005e0004346801b02323634012837700561bb401e800303e203dc18c4025803604646c6832106460884084803d0055006e02181ff04960c6401283f50c3a05ca000c1191b1a194c035888f0972152c065800100360ddc015803d0006064a01ec653041e2354318848900da0c4c434804903cd00ae36d87030d9606bc024846f05ee02e405985d300e1006e08c809912b60c8c18c80cd01f207b409b802b017500062a58d8d0036000402181ff04960c6401e8025019a256c1bb887b127a210c10b83ef0ed618c430d8693098e140a066c63d091e07641d440cb8ca6106c2e285f7068e02e44e4837702b101b62e98172805f1fdc0e5832d0f7a37cc121806d005d02de1108d9910f60c82009cdf507c6003c00581cb002602dc25e8069112e20040fc82f3063203d40718b4904ae1144366821f00761d2c14b813707ae326c45040b78026003c0058069112e0f0416a4013801e002c009889710023634060883306de197c05b898116b624241a380cf0212127c110811e8183072c09f850106021e0c1a740138026035c0cc401381ae01ac02784db09c21f4c1fc80130be6193c1b4830b00b30d6c3c5404f81fe063c26d87d2805f0e6422f815309b613842f78348801f37d4005804f014606e42a8800f0d3a00bc194858f07ba0b2410f8321064a0da407c8255073500be005804f003e003c0178059112e0b54043c5991065016600f804a805f002c00f869d014606e4178835704fe053c1c080ff031e01dc15984db005d013e6fa800f05d6002c03581cb009e021c19480c1019620cc1b78353062a07b40a5897100b208ba065c06901830ca4175806b05e20d5c04dc29b04a5013e00581cb001e0bac035804f010e0ca40348897012a163c28084e11142282433a83ad02d209b409581130b6e1ed40978c95063902561bd8456810f002c007804f00d2225c16a808381de261418c82a7040a07d4094406d86d20f2c191869501420b4434240638bee2722027c14f01fe063c26d800d0771003e11e800b07c6003c0278063000e267449f881e80c70f8c175823d00d6018c036840d000d01b603284bd0502070418782fd0ffd018e41f806305821a9a031c28100c61ecc41f80ef14262102031c55100d602041ed836b010d013e005800f014606e41f180d1003e00b4025c1e50be900b634e82f10406018c1c040218396081a007c00b07c6003c11e8069000d003e11e833501fe063c00384db001b035c3e9400b801a20fc005806b001e00840798d4b04260c6424d802383da0eb405d4021907e012c3f6805b004620e4235802103f217c412b894f063211545a48629044603d40164021907211ac3f6806b04261a2c5068521032210f42d7802080471fb441f83e3058a008c42087af009e07e42f88257063211545a4822301ea23546ea87c9087a171c1db404f842624cc16f404b907e1544035833f05d6012c41c846b04b607b41048315054a253c06585f31281012e051855100d60bf4175833f107e012c3d981c9108228241d680e502f61a2a025c2eb107e01ac07784eb13be0b2404a881f043e08cc190879b06d21d9a007cdf5001b002c007839f0aa2003400b8671073e0c141888cdd0d1203b426e85c105f60ec456d401786be00566a58484801b0e7c2a8806b05d60b5c00b826d02f600341af8d4b074e2192006c2eb05ae005426e800c802f0e7c03582fd002a0d7c405832900950056338830505d60b5c0518551062203b426e837f05f606343b38015002e0b241d2824f0529012e05188550aa201ac0e48065026a19c418280d30706065c3524023858a01ac37e81e10be60d2a007c0230016012c44b8801009e21bc00781f911ce115418c89e501ea11ac17982570f92253c5a48223005b171c512400f912e11ac0078c5f1a5a0f1c0ca8a0c801f11ac44b855114562834290819d09e210f4010847f0f5e284c50484f30f8e03d41d7816b001e20cc4ed88b501360bdc19585a714c1003e333813f02161a94007839500da0532010c021010600b420d83d90e8e141204dce250a12187a04bc43d06da363c5fb404f9002225c2a8806b07c60b1404b81f905e6095c22a831913ca11445a4821f01ea29b413586d10be6026c0274097912e025c4508c5f1002225c04b88a10f5e1f1c1628551038628ac5048a1302f20eb4012816b018220cc4ed87e309e203342c5858d01aa075c1088283016220ec2e08e2481ab225c1d983d1152203e414c80d509aa05c41dc84e7057208c4210815108bd0356007819b04d1033616280cd01fe0a3a060c667050205bc26a815509ce08c43da4097858a01ac15e86fd052e08442c5821f064a03e40e983b9002e024604880b08097035c00580230aa21fdc4d9809710ca11ac060804b148a283429088291c2613c4333837f00a217cc53082ef1121012e24e8df30096249c3a78c1f14ca30744c140c188d626cc0108a0d0a4205f420e8082804311ac025899116d62c2c01040978046002c16287f713662a142a880c1012e1ef40e181b70cce0dfc140816f09aa055427382310f1503362a886d300a1025e447806b1be6249c3a78c1d043e025c1e887d7118210f4243867a8183) (ReplayFast.packedGroup 6 0x161c042800d00421ef464287b100ba13943f486ad014e16940bd821b018e0eb40f68493062a18bc4a788bd13dd0086000800d000617ec1f18021005b03bc0904021800217ec2c385a100ce015407580db062a07d468d874b07aa2fd42be808b06ea204c406400d810a000c11b803d0c6a1374017400b8002102419c4003805a00840068003112e002c62f88a0805b0004010800d0bf600b436f4021801a1f1c0108003008a225c5c487c701ce352c02cc69d1066199c1bf834111421f1c1ef819d143d0116000800d0f8e225c2fd86df0002000c0068b890bf6352c0008085047a20cc00180e7007a0bc41ab805b033e00fc2e0827b048e011403f403f858626ea006c00d0006006c016c0210e11002e010869d03a212f400180810c961cfc0058acc8043008401f88a102ca000a010c003007e0f8c010808306c60004113805716fe1a0403689c3064a18ac31682d30dc2160439984a10ec900860018059000600b4010408395aa130201fc021007e00041f18003112e03cc0418801044e30fc0ff81f10dfe1252041c003112e03cc1338214807f0084001803f093a0f8c02c803506c601b65bf86810c56000411389c3064a1604277818107aa0de439a874a80b32b543fb403f800600b621d8214804300343e3889706ba000a006c00d000700fc036800300b20002001c003004200b2036c001000600b410a880101061b7c2f980010d3a01b2041c001005a0854038c409100100fe016803f150a000c016803f000200d434e80570be601b64e1836903fa1a7a01fca8b042a113201ac409000100b6001803500da1f1c0168801007e0002036c035000600b4021c00100862002016c7c7005a01260418896805b00040e5802d190a20cc09f805a806b000c01a8a85000208f4021c32d08120e3a01ac0031516035c3fb8001039600b432985fb19161a4c0c280350b8226f201ac03d06ae0bc40e5802d048e066426d85ee8007000401a8043000607940248059841a2002024c001006a010c00181e5038602141948065009201b4419809504ea0c1c02c406d904e0c540f689dd02690166333831d0eba190c18682fd0f69012600080350386182405e84bb1422125a001c001006a010c10a804910021b7c4e18dcf05a20604204811d06f2209439780030505012606b8043912e2a2c00082150fee270c6e78057023a1024169818110520a0439980a11c4a0bfc2e08643061e016201ac049008600d40f280870f8d00d60008049008601b40988035100101b60428357007a035c3e3806d04ee2cca036c001098a03bc419835705e2021411e806d190a0b9c03880010cde091c1168219050a15dc03b809f07021454028406d80021314077883306ae021411e8c8505ce01b4038c5c10586241c155871c80db0004337842f048e02c411682990aee0eb416e8051122a144c45040498092010c00083bf0f8e01ae077898506322b0415082a705ce241a02ec6e900ba04ac089842a80bb00040ab86e9085e0214035815b08561d5c02e827104761b6466a406b82ae19dc2178085015207ac186875d060e245c36c835080c7060439940498002010c02487c7027e03bc02d88010dbe27940ff81f10bfa0b9c05a405b800202141788357007a179c3bb8c67047609c448b805d063a1ed2024c0d70085011e59586268087225c2fa8001112e1ef42e5803b0fee02141788357007a241427384d50086190c1a8808f008b0f8448b404380020d5c04282fd018e20642e081730d5100f61ab808501fe024201dc0011be6090c11380571386373c67882d10d0a235402281ab161a092201ac11d106500be31d8643014e2c52015cae715d61a3a014c3ad04a100361b189e70019003e08281ef0161003621a889680171a74337850b0c6e1eaa000c00b0002003400783891a9620fa007c00b0002003400780258712352c1c887f6801f002c000800d00d60bac16b800f03a20ca40ee826d02f60e246a58944801f002c0008807001a24c41c4400d80d6084c19f8389000e20fc02d80f306320d540f6881f059602ec48584490bc5001e359833c8003002c0008007001a006c4008d130036225c4f3855118da0d5434e8833001e163417d400d800e0004005800d112e03cc1338897014615444f48849001e20ca006c00b06c6279c21d883f014624ac34e80350025001e000800b000e006c44b880101e600944378d03005203cc18c81ff093a2b0451a8d2d093603843b183af00c60032012c01b1002344c00d889701e60c640f68025027a00a650980ce804b0b140f080b11b26033a00dcad513661fda003c0010016006c44b80f304ce225c424800710de03cc11e8357062e0d540a788330b820ee416184c5004a1f1c0e882cc804b03cc0cf89bb0bee126c51a83af16ea011c0d28a40800f08f41f180068037000400d8ad5107d006e000801b00d20bc41ab82eb00d6004c194809a803700041b28215002731bc29a400f925600a2006c75f016e233a000cdf50002003c005869d001a004c40081f905e6091410f81070a01004e0f28440801b002c34e801309b613840068500802701ac2c58669031e185c08340019bea004c007800b0002119c0f2880103f2279440081f908aa1f1c43781cb05e6095c22888dd007610f41bb8e130c9a061c07c81090a8e04da000c00f0016000406b88011b1a))) (q (q (ReplayFast.packedGroup 6 0x51201bc00106121cf2006c00b001e0e7c0068d4b055100be3258646803b11ac0e788bb0abe18a200ac671060a192c09286a5074213c4695400f8002002c001800f002a004400e803700021b7c40085fd005d00de000846b00821132017c03d00010076000800310de1fc454289b300ae089c08e8dcf138617f441181810e6620940508e25048a0bfc2e081ed0c86031a00ac003002a00bc0bf801515160074419837f006d0076000800302320d4c4ef8097062a00740fa8c57007613cc04e83d319d61d54375403b80020c540fa846b0612046444b850d1b0e1b2c35f852905ea02bc377844f0af6222201bc00103860ca4001866701920e6445082e90eae225c6b7844f02a613c42f9885100a100be000846b009a0d8c6618c0918261a0404985290c5606844348c3917f90056001886f1516000c1ab82f102fe2dfc1b188230d060dfc2e080370bd5003e0058015065a00bc2358047001e011401d400f97ba003a023c0010f5a010665e803d844e04746e789c31b32018a01dc001002a00bc01d86df100217f41138dcf1be6090c459403b807a0dfc01d8a8c807b0004235804100761fe4522864b0fd6199c03a82e908be189c28b8386805f000c3db803b0fe100560008003002a00bc01e846b061201143e383610baa330c6048c13028e0ad40af8868808b172c02380451065011e2e58353130a225a022c00108d60c2419785290002068c0d587330646237c08d820506310056000804d06c6005466186811812304c0498a0d0c560684199402f805e062423582f106ae08f40018045070202840e380770432170407f8629058e315c23b871d0186068c0c188f2808b000423582f106ae011402088a10c96011c2e083b90c3e19bc2898386808f00043258219048e01dc03e8577008e0ab402840478a26145c1448b32808b000423582f106ae291402080451056192c02385c101fe063c30f8c57135617cc278866f00a1011e000864b0432091c03b807d0aee011c02886690cde26aa023c5130a2e0a244d5404588d608f433380390b822a1c161861f0be6315c278843d00a21c7431c80a105fd00e629582f106ae086403c807b06e2014a017c00310de000c06b8864802b21bc62787b6801f0e14400400b802a002c0178045007200042fd85870006352c09080e301ea139426e87e90eda1694007846913de203445e400f800217ec4bd8627129e003a022c1190426011400085fb08d6315c313852909f602b433086570e3901160008003190a102441187f105e20d5c1668037848e0a1c42a402f8016000c01780010bf600dc01687b6805f000400a800b0bf600bc2358a0d0c4e02b402a8000805f000c3db82bf005d0056000800b000617ec00a804508d6189c02380558812097c330871c808f02b429440458006035c437403d90de172c3db400b8016011400085fb047a000c432846b190a00e4313882906ae198404681f2807300042fd80378b0e11ac60286270612175c2e382f5038a226a005c0450016000c43285190f79002e11e80010bf6002c001886509861ef4260846b180a097c24b862706ea02fc5068c570b4a06ac52685d70e39002e005803700022bdc0384037806e002c0008119007202ac40040398002000c0e186530bf6322c56480bd06d2011c000846b06fa1fc201bc00b006e000c57b886f0f8e2f744004037800202f42fd832d00061b7c00a8c8b06d209fc01b839a8017225c0348001112e2bdc329819905e2002c36780bd15ad005600085fb00d2113c4378c050b2e003e151831480170d5c13c80a502da1dda001c00f00060e24003835f002a002c384800f8016000c007839f0056005c001800f00560e7c338812d1a9601941948085105201cc0f68d9504e61d5c10f81bb07e100ae000839f0ce20c14146831119ba13741068ada801f00f4007802b1a960112015c085001e00f46a5835f098212ec18a857903da1d5c6ca400f807a000c0158045001e139426e8001145617ec2c3811907c60ce456d84bb0fd204842d2849701ea0dd437c87e30bae26bc02d402b80020ca403280850386000c4be8275060e0ba401e85fb060a0f8c2c386210c4e17042e385d708c611c4344827b0ebe00e41c98743075a00ac02a849b14122e2c07a83d500b720342be4055860a20a405f83e5063a10b201ec0010bf604640018215008a015407980930632126c51a8495004e1b3c3dd862f09de00f443e4055800217ec109830509ca137402a8225197a14a4290862702fa224202ac00115b6321405387eb06b607640fd402193520942005c0030016201c1c480e70712099c003400f85e600042fd82250c4d002e001800b001a0e7c0078d4b0f79003e001800b073e24c4006c39f0ce20c1466e831109ba02fc35680ef13be284c01689ab0f0e17cc32587c08017002c010800f018a2a7c260400b800200842fd80c500161304016800c80431274007c0010bf60f8c0108c6f001e011424d8d4b063228d424a80e10126009c3dd862f11160c0c01ec22b0afd003e6378003010a003c3de82670936084c1ab805e801f02140018b310f520d7c07c8213046e00f400786410c860dc40b184d501b1008600085fb0042011402a84090f59015600180ef024200be077821309ba13944f2849b03da0eb405d8201005d011600084090fed008600080030bf6) (ReplayFast.packedGroup 5 0x1642480038002002c00681d1000e1a740018033000a005400880130102192c25c84ab19421cfc320863d091a2c5413685b30d41004e34e8003002600941cf4013800221bc36f8801114217cc1138012802b002c00381b500190016005800d000e2a2c0008005002a0da41bf89c315190056002801b00021a7423c845f0a221a7c2f9805708990016002801506fe012a002c001065200140e8869d05e204cc1d0401586520744126401380020c8451383690c5e27c434f400f802209b2006c00b001a0b540078931001e002c00682d5000e0e7c0738b8900b1003e005800d05aa0e24024800b000e000c00682d5071221bc00a88331676003c34e82030085003e0008369070205dc19080a1036231d2006c013000e003c0a0800d002b002c00f832d0315003e00581cb000e1a7407d832d07be09fc06b82f106ae0e0403b82190b821aec414400d86c21ec44c285f4800f000420480010016000c007800d0bf6001c00b80150fe1005e00085fb0006005c359812d002a00046428822802f00042fd886f002b0f4c5f0801717e9001e005800f001a01a400081d1000e007400085fb0006194c00a8d050fe1005e18f8582801b003c005800d002e00042fd82d50002000c090810301ce2f841c4886e802f01a4006c0010006003c2fd800d0fe2005c3d6400d8002000c007800b000e17ec00682d5002e21ba006c001001e002c2fd8653159213f400683631812330c416870b0002082c1158436802f040c5f0400f8002002c00781d1002e1fe4642882b005601a445086b3025900ae1ab82cc802f005c034802b06be00dc4f387f6806f0ca425c8069005607440008d4b092e225c1b4845a805700040e8838910020ca46428833012a163a00ec80106ae32141668832802f000400384b903a2005c40085eb06d2125a00bc1d1089a0056000815d0bd5003e005800f002a0d7c1b28b3105a900561c480010bf601a43e3802d112d003e007800b000e000c637801310de1f1c44b819f002a28d400085fb0d261b3c57f837502b100560d28b50801f002c003800f089a2002007c001000e17ec00687c7112e03bc51a86930d9e2b040c285030ec21c946428367062d003600082f106ae194c06b86cf06d206640278039043a0862005c00b001e0e7c00a800d002e00aa00ac00b001e00341cf828d0ce204b401d835f062e30d418a80f103ea29b439c839f051a0d7c4f3846b0ce204b4194801d002a025c01b401d86d20ac41c04015800211ac338801510560f4c00e833a807700041af800310460c5c07880df04fa0c540fa88d50d7e050c01d86290bae0a7c33185aa8077235423484711106)) (q (ReplayFast.packedGroup 4 0x16fc02880a1052606a2010c64b014e021410d80c7025600c41b5823e803f00540018d4b0d16007c50483ad0041007e00a85a51c2e007418a850d03da07d43b18251075a2dbc2b48b09087a141200ec015000601ba005c00300c1002600b800907120d5c001801501e6002a004c001002a001c00b823d00360024079849b092a0c6451580270c5e0c0c45e822b037e0c92004c0150006005c00d8357060a1a2c27280a704a209dc11483ad010a124c50483cd08fa2104004802e8037000c1454017800637d200ac003107d004e08e881e800f0464002c00300261ecc07382670006004c00387b3000a20fc56a8b891092207c48883308027001c00183891be9001e00180010f66001441f8007034e03a454f88bb141a2b040918089115207a2003c003107e1ecc6fa8003000e03bc109868b13ca126c0538022800f01ac00040058006001c00289310f6500160018005001b00d43f6400b893600a448540058006001c3d980e71712207c41f8ad5000a0cc429d890b09360eb41ac4007800600042fd80070f6600b441f4007800600040058849000e10243f6400b80060a2c1c440078002000c11e883f0f6603bc2fd86530c9e1a4c5b28b21000e03bc01f85c512520e2a003c0010ca62d942fd869309f61b143678375007e17144f78b9510d1) (q (ReplayFast.packedGroup 3 0x18341a781bd04a209dc00c83ff0021002e001800c800f000400a800300121fb400b800b01e630fc6a58c5f093607b4109801b075a02c400380108017000c00087ed0016083400a800100061fb43458a09075a09441a781df0025002e00080030fda0834001800104261a2c27280a7001e000c00d87ed000f0f8c0008015000e015c6e781390bfa06fa004c00b002e0e2400a8d4b0011002e0048017000600140008015060a352c00e801f06a6002c40f868b0d0e029c010884114120eb4128821b01ca09941318839097e04ec1e98c9a8043000c0008007014e192c010883908d62834184894f0a4205f42f984f1116a) (ReplayFast.packedGroup 1 0x6001c00b80011082005462f8388800300540018017000e00243f6838901e6340c002800109720c1400589110102192c3508abb0cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477524 : (runProg 6 (evenMask 217) (s2477524,get4 s2477524 0) p2477524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h3 h26 h27 h28 h32 h33 h44 h52 h56 h58 h60 h64 h74 h94 h106 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2477524 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z879 26),Z1858,Z2817⟩,⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R u57 Z2070 57),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z499 27),Z1219,Z2401,Z3470⟩,⟨(R u7 Z722 7),Z1588,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z919 27),(R u101 Z1890 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z334,Z4145,Z334,Z334⟩,Z1087,Z2188,Z3258⟩,⟨Z557,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3551⟩,⟨Z762,Z1657,(R (R Z2698 u120 120) u124 124),Z3926⟩⟩,⟨⟨⟨Z156,(R Z4071 u32 32),Z156,Z156⟩,Z973,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨(R u71 Z370 71),(R u7 Z1132 7),(R (R Z2272 u106 106) u124 124),Z3320⟩,⟨Z599,(R (R Z1473 u25 25) u157 157),(R u57 Z2493 57),Z3641⟩,⟨Z795,(R Z1735 u33 33),Z2753,Z3953⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1010,(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨Z447,(R u71 Z1172 71),(R u110 Z2370 110),Z3384⟩,⟨(R Z651 u69 69),(R u26 Z1518 26),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩,⟨(R u65 Z840 65),Z1817,Z2786,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z884 26),Z1866,Z2843⟩,⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1053,(R u57 Z2083 57),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u27 Z512 27),(R Z1231 u120 120),Z2409,Z3488⟩,⟨(R u71 Z733 71),(R Z1604 u91 91),Z2641,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4056 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z928 27),(R u101 Z1896 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1099 u150 150),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1437,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3602⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),(R u37 Z2708 37),Z3938⟩⟩,⟨⟨⟨Z160,(R Z4077 u32 32),Z160,Z160⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u121 Z3036 121)⟩,⟨(R u1 Z392 1),(R u7 Z1141 7),(R u37 Z2290 37),Z3324⟩,⟨(R Z620 u5 5),(R Z1494 u94 94),(R Z2511 u33 33),Z3649⟩,⟨Z799,Z1754,Z2760,Z3959⟩⟩,⟨⟨⟨Z190,Z4107,Z190,Z190⟩,Z1015,(R u56 Z2025 56),(R u121 Z3136 121)⟩,⟨Z453,Z1182,(R u110 (R Z2377 u106 106) 110),Z3390⟩,⟨Z664,Z1553,Z2579,Z3756⟩,⟨(R u65 Z856 65),Z1825,Z2798,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4008 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1870,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z4133 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z2126,Z3231⟩,⟨Z526,(R (R Z1282 u90 90) u91 91),Z2418,Z3505⟩,⟨(R u71 Z745 71),Z1639,Z2645,Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1121,Z2220,Z3300⟩,⟨Z582,Z1449,(R u110 Z2465 110),Z3609⟩,⟨(R Z782 u32 32),Z1724,(R Z2722 u181 181),Z3944⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4084,(R Z164 u3 3),(R Z164 u3 3)⟩,Z999,Z1958,Z3105⟩,⟨(R u65 Z427 65),(R u7 Z1148 7),(R u110 (R u101 Z2307 101) 110),Z3351⟩,⟨Z626,(R Z1498 u94 94),(R u121 Z2525 121),Z3665⟩,⟨Z803,Z1765,(R u56 Z2766 56),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4113,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1019,(R u56 Z2031 56),(R u121 Z3143 121)⟩,⟨(R u26 Z457 26),Z1194,Z2382,Z3425⟩,⟨(R u110 Z687 110),Z1568,(R Z2591 u122 122),Z3774⟩,⟨(R u26 Z866 26),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2803 u120 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u37 Z1880 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z330 71),(R Z4139 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2430,Z3522⟩,⟨(R u71 Z751 71),(R Z1653 u94 94),Z2683,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4067 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z967 u91 91),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨(R u71 Z366 71),(R Z1126 u94 94),Z2256,(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z595 u74 74),(R (R Z1468 u25 25) u157 157),(R u110 Z2475 110),Z3632⟩,⟨Z788,Z1729,(R u101 Z2740 101),Z3949⟩⟩,⟨⟨⟨Z181,Z4092,Z181,Z181⟩,Z1004,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57)⟩,⟨(R Z436 u74 74),(R u71 Z1165 71),(R u110 Z2358 110),Z3372⟩,⟨Z637,Z1508,Z2547,Z3691⟩,⟨(R u1 Z814 1),(R (R Z1791 u3 3) u33 33),Z2772,Z3970⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1023,(R Z2060 u120 120),Z3158⟩,⟨Z493,(R Z1203 u32 32),Z2389,Z3443⟩,⟨(R u7 Z710 7),(R Z1577 u32 32),Z2606,Z3820⟩,⟨(R u26 Z875 26),Z1851,(R u56 Z2810 56),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,Z880,Z1863,Z2821⟩,⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1047 u5 5),(R u57 Z2074 57),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z503 27),Z1220,Z2404,Z3471⟩,⟨(R u7 Z723 7),Z1589,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z922 27),(R u101 Z1891 101),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u7 Z335 7),Z4146,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1089,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3598⟩,⟨Z765,(R Z1658 u94 94),(R (R Z2699 u120 120) u124 124),Z3928⟩⟩,⟨⟨⟨Z157,(R Z4072 u32 32),Z157,Z157⟩,Z982,(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨Z386,(R u7 Z1135 7),(R (R Z2275 u106 106) u124 124),Z3321⟩,⟨Z602,Z1487,(R u57 Z2497 57),Z3644⟩,⟨Z796,(R Z1737 u33 33),(R u56 Z2754 56),Z3954⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,Z1011,Z2011,(R u57 Z3124 57)⟩,⟨(R u26 Z450 26),(R u71 Z1174 71),(R u110 Z2371 110),Z3385⟩,⟨Z652,(R u26 Z1519 26),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3753⟩,⟨(R u65 Z843 65),Z1818,Z2788,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z887,Z1867,Z2845⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4130,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1054,(R Z2086 u33 33),Z3211⟩,⟨(R Z515 u3 3),(R Z1233 u120 120),Z2411,Z3491⟩,⟨(R u71 Z739 71),(R Z1605 u91 91),Z2642,Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4057,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z932 27),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z2217,Z3263⟩,⟨Z577,(R (R (R Z1442 u90 90) u91 91) u124 124),(R u110 Z2462 110),Z3603⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),Z3939⟩⟩,⟨⟨⟨Z161,(R Z4078 u32 32),Z161,Z161⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u110 (R u101 Z1939 101) 110),(R u121 Z3037 121)⟩,⟨(R u1 Z398 1),(R u7 Z1143 7),(R u37 Z2291 37),Z3325⟩,⟨(R Z621 u5 5),(R Z1495 u94 94),(R u121 Z2516 121),Z3651⟩,⟨Z800,Z1757,Z2762,Z3960⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,Z1016,(R u56 Z2028 56),(R u121 Z3137 121)⟩,⟨(R u26 Z454 26),Z1183,(R u110 (R Z2378 u106 106) 110),Z3412⟩,⟨(R (R Z674 u46 46) u142 142),(R u27 Z1564 27),(R Z2588 u122 122),Z3757⟩,⟨Z859,Z1831,Z2799,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u37 Z1873 37),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z4134 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1064,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z532,(R u26 Z1305 26),Z2420,Z3506⟩,⟨(R u71 Z746 71),Z1641,Z2646,(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,Z1905,(R u121 Z2935 121)⟩,⟨⟨(R Z360 u136 136),Z4160,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1123 u94 94),Z2221,Z3306⟩,⟨Z590,Z1450,(R u110 Z2472 110),Z3610⟩,⟨(R Z784 u32 32),Z1726,(R u101 Z2729 101),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4086 u106 106),(R Z165 u3 3),(R Z165 u3 3)⟩,Z1001,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57)⟩,⟨(R u65 Z428 65),(R u7 Z1149 7),(R u110 (R u101 Z2310 101) 110),Z3352⟩,⟨Z628,(R u26 Z1505 26),(R u121 Z2529 121),Z3666⟩,⟨Z804,Z1773,(R u56 Z2767 56),Z3967⟩⟩,⟨⟨⟨Z284,(R Z4114 u106 106),Z284,Z284⟩,Z1020,Z2033,(R u121 Z3144 121)⟩,⟨(R u26 Z459 26),(R u56 Z1195 56),Z2383,Z3427⟩,⟨(R u110 Z693 110),Z1569,(R Z2592 u122 122),Z3810⟩,⟨Z868,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R Z911 u90 90),(R u37 Z1885 37),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z331 71),Z4140,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3245⟩,⟨Z547,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2432,Z3524⟩,⟨Z754,(R Z1654 u94 94),Z2689,Z3920⟩⟩,⟨⟨⟨Z141,(R Z4068 u32 32),Z141,Z141⟩,(R Z969 u91 91),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨(R u71 Z367 71),(R Z1127 u94 94),Z2258,Z3317⟩,⟨(R Z596 u74 74),(R (R Z1469 u25 25) u157 157),Z2486,Z3633⟩,⟨Z790,Z1730,(R u101 Z2742 101),Z3950⟩⟩,⟨⟨⟨Z182,Z4094,Z182,Z182⟩,Z1005,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨(R u26 Z443 26),(R u71 Z1167 71),(R u110 Z2359 110),Z3375⟩,⟨Z641,Z1509,Z2551,Z3696⟩,⟨(R u1 Z823 1),Z1799,Z2773,(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z290,Z4118,Z290,Z290⟩,Z1028,(R Z2061 u120 120),Z3167⟩,⟨Z494,Z1209,Z2392,Z3445⟩,⟨(R u7 Z713 7),Z1581,Z2613,Z3821⟩,⟨Z876,Z1852,(R u56 Z2811 56),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4001,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z881 26),Z1864,Z2824⟩,⟨⟨(R u7 Z306 7),Z4123,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u57 Z2076 57),(R u110 Z3192 110)⟩,⟨(R u27 Z505 27),Z1222,Z2406,Z3472⟩,⟨(R u7 Z725 7),Z1594,Z2626,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 Z1892 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z338 7),Z4147,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1091,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3599⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),Z2700,Z3930⟩⟩,⟨⟨⟨Z158,(R Z4073 u32 32),Z158,Z158⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u110 (R u101 Z1936 101) 110),(R u121 Z2944 121)⟩,⟨Z387,(R u7 Z1137 7),Z2276,Z3322⟩,⟨Z605,Z1490,(R u57 Z2499 57),Z3645⟩,⟨Z797,Z1750,(R u56 Z2755 56),Z3955⟩⟩,⟨⟨⟨Z187,(R Z4105 u106 106),Z187,Z187⟩,Z1012,Z2022,Z3129⟩,⟨Z451,(R u71 Z1175 71),(R u110 Z2375 110),Z3386⟩,⟨Z653,Z1520,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3754⟩,⟨(R u65 Z849 65),Z1819,Z2796,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,Z1868,Z2847⟩,⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u121 Z2102 121),Z3226⟩,⟨Z520,(R u121 Z1279 121),Z2414,Z3500⟩,⟨(R u71 Z740 71),Z1637,Z2643,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z935 27),(R u101 Z1899 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4153,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z2218,Z3293⟩,⟨Z579,(R (R (R Z1444 u90 90) u91 91) u124 124),(R u110 Z2463 110),Z3604⟩,⟨(R Z779 u32 32),Z1712,(R u37 Z2714 37),Z3940⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4080,(R Z162 u3 3),(R Z162 u3 3)⟩,Z997,(R u110 (R u101 Z1940 101) 110),(R u121 Z3039 121)⟩,⟨(R (R Z410 u25 25) u137 137),(R u7 Z1145 7),(R (R Z2299 u46 46) u173 173),Z3327⟩,⟨(R Z623 u5 5),(R Z1496 u94 94),(R u121 Z2519 121),Z3661⟩,⟨Z801,(R Z1760 u106 106),(R u56 Z2764 56),Z3961⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4109,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,Z2029,(R u121 Z3138 121)⟩,⟨Z455,(R u56 Z1186 56),(R u110 (R Z2380 u106 106) 110),Z3415⟩,⟨Z680,(R u27 Z1565 27),(R Z2589 u122 122),Z3767⟩,⟨Z864,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2800 u120 120),(R Z3984 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u37 Z1875 37),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z4135 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z540 u91 91),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2424,Z3519⟩,⟨(R u71 Z748 71),Z1650,Z2676,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z361 71),Z4161,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1124 u94 94),Z2222,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z593 u74 74),Z1451,(R u110 Z2473 110),Z3612⟩,⟨Z785,Z1727,(R u101 Z2732 101),Z3947⟩⟩,⟨⟨⟨Z178,Z4088,Z178,Z178⟩,Z1002,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57)⟩,⟨(R u65 Z430 65),(R u71 Z1161 71),(R u110 (R u101 Z2311 101) 110),Z3353⟩,⟨Z631,(R u26 Z1506 26),(R u121 Z2532 121),Z3670⟩,⟨Z806,(R (R Z1787 u3 3) u33 33),(R u56 Z2768 56),Z3968⟩⟩,⟨⟨⟨Z285,(R Z4115 u106 106),Z285,Z285⟩,Z1021,Z2055,(R u121 Z3149 121)⟩,⟨(R u26 Z460 26),(R u56 Z1198 56),Z2385,Z3430⟩,⟨(R (R Z699 u74 74) u94 94),(R u27 Z1571 27),(R Z2593 u122 122),Z3811⟩,⟨(R u26 Z869 26),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2807 56),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z914 u90 90),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z332 71),Z4141,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1077,Z2170,Z3253⟩,⟨Z548,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2435,Z3545⟩,⟨Z758,(R Z1655 u94 94),(R (R Z2694 u120 120) u124 124),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z153,(R Z4069 u32 32),Z153,Z153⟩,Z970,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨(R u71 Z368 71),(R Z1128 u94 94),Z2267,Z3318⟩,⟨Z597,(R (R Z1470 u25 25) u157 157),Z2488,Z3635⟩,⟨Z791,Z1732,(R u101 Z2745 101),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,Z1008,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨Z444,(R u71 Z1169 71),(R u110 Z2365 110),Z3380⟩,⟨Z644,Z1510,Z2560,Z3703⟩,⟨(R u1 Z827 1),Z1813,Z2778,Z3972⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,Z1032,Z2064,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z496 27),Z1210,Z2394,Z3446⟩,⟨(R u7 Z714 7),Z1582,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩,⟨Z877,Z1854,(R u56 Z2813 56),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z882 26),Z1865,Z2832⟩,⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,(R u57 Z2080 57),(R u110 Z3198 110)⟩,⟨(R u27 Z509 27),Z1225,Z2408,Z3475⟩,⟨(R Z728 u143 143),Z1595,Z2630,Z3870⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z926 27),(R u101 Z1895 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4148,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1094,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3601⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3936⟩⟩,⟨⟨⟨Z159,(R Z4074 u32 32),Z159,Z159⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),(R u37 Z2287 37),Z3323⟩,⟨Z609,Z1493,(R u57 Z2503 57),Z3647⟩,⟨Z798,Z1751,(R u56 Z2757 56),Z3958⟩⟩,⟨⟨⟨Z189,Z4106,Z189,Z189⟩,Z1014,(R u56 Z2023 56),(R u121 Z3132 121)⟩,⟨(R u26 Z452 26),Z1177,(R u110 (R Z2376 u106 106) 110),Z3388⟩,⟨Z658,(R Z1524 u32 32),Z2573,Z3755⟩,⟨(R u65 Z851 65),Z1822,Z2797,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1869,Z2850⟩,⟨⟨(R u71 Z320 71),(R Z4132 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u121 Z2106 121),Z3227⟩,⟨Z523,(R u121 Z1280 121),Z2415,Z3501⟩,⟨(R u71 Z742 71),Z1638,Z2644,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u3 3),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4156,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1108,Z2219,Z3294⟩,⟨Z580,Z1447,(R u110 Z2464 110),Z3608⟩,⟨(R Z781 u32 32),Z1723,(R u37 Z2716 37),Z3941⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4083,(R Z163 u3 3),(R Z163 u3 3)⟩,Z998,(R u101 Z1941 101),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u65 Z424 65),(R u7 Z1146 7),(R u110 (R u101 Z2304 101) 110),Z3328⟩,⟨(R Z625 u5 5),(R Z1497 u94 94),(R u121 Z2523 121),Z3663⟩,⟨Z802,(R Z1763 u106 106),(R u56 Z2765 56),Z3964⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4112,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1018,(R u56 Z2030 56),(R u121 Z3142 121)⟩,⟨(R u26 Z456 26),(R u56 Z1189 56),(R u110 (R Z2381 u106 106) 110),Z3424⟩,⟨(R u110 Z682 110),(R u27 Z1566 27),Z2590,Z3769⟩,⟨Z865,(R (R Z1841 u52 52) u164 164),(R Z2802 u120 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,Z906,(R u37 Z1879 37),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z328 71),(R Z4138 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z545 u91 91),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2427,Z3521⟩,⟨(R u71 Z749 71),Z1652,Z2677,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4066 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z964 u91 91),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z364 71),Z4167,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1125,Z2254,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z594 u74 74),Z1456,(R u110 Z2474 110),Z3613⟩,⟨Z787,Z1728,(R u101 Z2736 101),Z3948⟩⟩,⟨⟨⟨Z179,Z4090,Z179,Z179⟩,Z1003,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57)⟩,⟨(R u65 Z431 65),(R u71 Z1163 71),(R u101 Z2317 101),Z3359⟩,⟨Z635,(R u26 Z1507 26),Z2541,Z3689⟩,⟨Z811,(R (R Z1788 u3 3) u33 33),(R u56 Z2769 56),Z3969⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,Z1022,(R Z2058 u120 120),(R u121 Z3150 121)⟩,⟨Z462,(R u56 Z1201 56),Z2388,Z3441⟩,⟨Z705,(R u27 Z1572 27),Z2594,Z3817⟩,⟨(R u26 Z873 26),Z1848,(R u56 Z2808 56),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4050 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u101 Z1889 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,Z2183,Z3256⟩,⟨Z551,(R u27 Z1358 27),Z2444,Z3547⟩,⟨Z759,(R Z1656 u94 94),(R (R Z2695 u120 120) u124 124),Z3924⟩⟩,⟨⟨⟨Z155,(R (R Z4070 u32 32) u106 106),Z155,Z155⟩,Z971,(R u110 (R u101 Z1933 101) 110),(R u121 Z2941 121)⟩,⟨(R u71 Z369 71),Z1129,(R (R Z2270 u106 106) u124 124),Z3319⟩,⟨(R Z598 u74 74),(R (R Z1472 u25 25) u157 157),(R u57 Z2490 57),Z3639⟩,⟨Z794,(R Z1734 u33 33),Z2748,Z3952⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1009,(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨(R u26 Z446 26),(R u71 Z1171 71),(R u110 Z2369 110),Z3382⟩,⟨(R Z647 u69 69),(R u26 Z1517 26),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3750⟩,⟨(R (R Z833 u25 25) u145 145),Z1814,Z2784,Z3973⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4120,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1044 u5 5),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z497,Z1213,Z2398,Z3469⟩,⟨(R u7 Z716 7),Z1583,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩,⟨(R u26 Z878 26),Z1856,(R u56 Z2815 56),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477524 ok2477524)
