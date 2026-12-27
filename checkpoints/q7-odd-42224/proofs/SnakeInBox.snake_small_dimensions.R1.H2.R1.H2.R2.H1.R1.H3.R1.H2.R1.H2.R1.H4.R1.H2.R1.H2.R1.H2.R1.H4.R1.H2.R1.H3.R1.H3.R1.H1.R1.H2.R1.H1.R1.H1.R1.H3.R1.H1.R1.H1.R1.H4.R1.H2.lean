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
private def s2468860 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362992726) (lf 286739) (lf 286739)) (lf 774711505958748292) (lf 647239) (lf 17114783959)) (node (lf 918828891648401540) (lf 3984766962290204639244) (lf 6376087635) (lf 3293443)) (node (lf 711652314142883974) (lf 12416516248) (lf 7181492323) (lf 3227987)) (node (lf 14966579351) (lf 1859779) (lf 1941613) (lf 139648446742556))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 101553310987325458780586000) (lf 16980599003)) (node (lf 1695919) (lf 4228259887) (lf 16980336797) (lf 3211543)) (node (lf 972865490711134344) (lf 1126002723126591642) (lf 59380406452260) (lf 3252619)) (node (lf 123708011454623) (lf 1468220762757857351) (lf 139104127639781) (lf 13087637548))) (node (node (lf 22541666164741) (lf 101716168319113) (lf 1777861) (lf 140754468946156)) (node (lf 14027202705) (lf 1450033) (lf 53332690001951) (lf 3244331)) (node (lf 102815008776339) (lf 8523341883) (lf 60480052543526) (lf 15301927012)) (node (lf 441375855776923683) (lf 128107668906121) (lf 69826438291503) (lf 123157785346106))) (node (node (lf 92919001391241) (lf 129204361732267) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 1677893637) (lf 797232803100295312) (lf 53332689952801) (lf 3178821)) (node (lf 4228128799) (lf 141300197744825) (lf 128108474212521) (lf 126454038577176)) (node (lf 24741763391493) (lf 1794243) (lf 1007715) (lf 1597519)))) (node (node (node (node (lf 1335429) (lf 15302516836) (lf 1335429) (lf 1335429)) (lf 2751782947) (lf 1695943) (lf 8523849851)) (node (lf 647185) (lf 95119232770189) (lf 1827035) (lf 3211529)) (node (lf 13745439023113) (lf 549473243426676778) (lf 15772459235) (lf 3277151)) (node (lf 53328528793629) (lf 1459208065542299652) (lf 68726792478821) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 1728595) (lf 17114816699)) (node (lf 3288473609) (lf 7449468971) (lf 16980385997) (lf 3244315)) (node (lf 972878685320454280) (lf 8389107771) (lf 128108474179749) (lf 10201653272)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 139104127590573) (lf 117659287601196))) (node (node (lf 40133852274697) (lf 6789194545579406164104) (lf 52232641470487) (lf 69827176546366)) (node (lf 1812111379) (lf 26941055115281) (lf 69825364418591) (lf 3326257)) (node (lf 1286173) (lf 8523341855) (lf 131407277777095) (lf 85772107743256)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 140203773452463) (lf 139650460008506))) (node (node (lf 7379382255801213173892) (lf 102816082649251) (lf 15101272279) (lf 141304291885280)) (node (lf 1677910035) (lf 4093943829) (lf 53332622835744) (lf 3342661)) (node (lf 4228112407) (lf 141300197695665) (lf 1925227) (lf 94568469331996)) (node (lf 55528088969221) (lf 1679437) (lf 2056439) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 16913129596) (lf 1335443) (lf 1335443)) (lf 6912548903) (lf 53331750395977) (lf 8523833451)) (node (lf 1187975) (lf 792728653582860428) (lf 14967070931) (lf 3211535)) (node (lf 17593863946260) (lf 105015911211163) (lf 15772442787) (lf 3309923)) (node (lf 53328528777233) (lf 13490495621) (lf 7315693645) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 26391030841352) (lf 1761491) (lf 68727732019261)) (node (lf 5436219409) (lf 12819243183) (lf 1679517) (lf 3227941)) (node (lf 50031738724379) (lf 4094009373) (lf 1044961022799544484) (lf 12483354682)) (node (lf 123708011454609) (lf 40136939708425) (lf 1135037413930401964) (lf 138550008840236))) (node (node (lf 9740205143287027277828) (lf 8560118009301034123400) (lf 51682885648406) (lf 140204578693311)) (node (lf 10403111059) (lf 11215841098488869093392) (lf 140202833862871) (lf 3277117)) (node (lf 270233571774644236) (lf 140200686117051) (lf 9076870068535266394278) (lf 12886147096)) (node (lf 8338730055520019054755) (lf 876623) (lf 7449976913) (lf 1695936))) (node (node (lf 24740957921293) (lf 1053937981860438178) (lf 123709622509721) (lf 3162371)) (node (lf 5838675991) (lf 4026826772) (lf 15101272273) (lf 3162443)) (node (lf 10805829787) (lf 1153027620231119024) (lf 7449960491) (lf 109961632350236)) (node (lf 88255274378863047984037892) (lf 1712333) (lf 2056419) (lf 13422420040)))) (node (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 10847144907794660253730) (lf 6510223433) (lf 8255135803)) (node (lf 1302663) (lf 1062944631225090188) (lf 16980386011) (lf 3178773)) (node (lf 119307817394327) (lf 855786745484361882) (lf 59930162274341) (lf 3211631)) (node (lf 88521357631641) (lf 15369543813) (lf 7315497005) (lf 138549740404776))) (node (node (lf 1368199) (lf 101716705222823) (lf 14430134419) (lf 8389492796)) (node (lf 14026940557) (lf 12819226791) (lf 1826911) (lf 3227943)) (node (lf 10404369013426501148690) (lf 11658900734477227884572) (lf 61029808365639) (lf 1105999)) (node (lf 2617548835) (lf 40136872591368) (lf 7449960495) (lf 109963645616186))) (node (node (lf 92918464454789) (lf 58827831877675) (lf 122609976533143) (lf 9445881521099733975230)) (node (lf 1677893651) (lf 106114751766697) (lf 140202699579551) (lf 3244351)) (node (lf 10805813389) (lf 140200551866527) (lf 9076870067985174806694) (lf 13892780056)) (node (lf 55528088969251) (lf 1794253) (lf 7382859856) (lf 15436611686))) (node (node (lf 112711552868493) (lf 33538393350181) (lf 14564270233) (lf 3227907)) (node (lf 10256777031044749778962) (lf 311318) (lf 1859683) (lf 3293515)) (node (lf 10671579287) (lf 1153027619828400288) (lf 15906726059) (lf 123155772080156)) (node (lf 95119098552453) (lf 1679501) (lf 1859763) (lf 126457259802696))))) (node (node (node (node (node (lf 141839281831940) (lf 15033172047) (lf 141839281831940) (lf 141839281831940)) (lf 1026913085091496068) (lf 778319) (lf 16577781975)) (node (lf 918828892453707908) (lf 97318390292645) (lf 8255168603) (lf 3326211)) (node (lf 963857191810515078) (lf 1531963) (lf 6913024035) (lf 3277139)) (node (lf 8191210140627843104918) (lf 1613893) (lf 7315742821) (lf 94569274638376))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 1035923583015338118) (lf 123709085524113) (lf 16980598971)) (node (lf 927837191354318982) (lf 7449485359) (lf 1843405) (lf 3227927)) (node (lf 972878685320454294) (lf 9224227823600260169882) (lf 130307497681093) (lf 3187075)) (node (lf 88521223381137) (lf 1468229558850879559) (lf 130307900350637) (lf 109962706092076))) (node (node (lf 40133852209157) (lf 128104447385737) (lf 14497235140) (lf 2089087)) (node (lf 7674638256168252833928) (lf 26941189365801) (lf 69825498701855) (lf 3309867)) (node (lf 120409073868947) (lf 69823216705583) (lf 56631426072614) (lf 15436144742)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 110621361574202983892762670) (lf 125356808634426))) (node (node (lf 110511187435657) (lf 102815948431523) (lf 9076770979996205891734) (lf 141304359002305)) (node (lf 1946329093) (lf 12550824099) (lf 6510329936) (lf 3195205)) (node (lf 6375612447) (lf 141300197744817) (lf 128108541542600) (lf 138548666662936)) (node (lf 55528357437477) (lf 1925315) (lf 1007699) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 15435874383) (lf 1597573) (lf 1597573)) (lf 56627600613411) (lf 1827023) (lf 8389615723)) (node (lf 647199) (lf 130303739125925) (lf 1794259) (lf 3227913)) (node (lf 18143619768329) (lf 549473243426676762) (lf 15369789603) (lf 3318163)) (node (lf 53328528793625) (lf 1459221259950268420) (lf 59930565189677) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 6107619411) (lf 16846250171)) (node (lf 5435957257) (lf 4228243495) (lf 15101173917) (lf 3326235)) (node (lf 1269787) (lf 33539064438813) (lf 130307497435301) (lf 10470088732)) (node (lf 106113677861009) (lf 8486430125394151096454) (lf 130307497500845) (lf 123156845821996))) (node (node (lf 40134926016521) (lf 8560118009301034123428) (lf 47834326425623) (lf 69827176415294)) (node (lf 5570207763) (lf 3288703017) (lf 105784551419033653416149022) (lf 3178813)) (node (lf 18143888236565) (lf 11732696719070832476190) (lf 128108608413863) (lf 92369177608216)) (node (lf 12013854883) (lf 647245) (lf 1076488969238724782) (lf 1597632))) (node (node (lf 7379454313395251101828) (lf 129205167055019) (lf 14564384969) (lf 141304291885248)) (node (lf 47830433718291) (lf 491556) (lf 6510215200) (lf 3211591)) (node (lf 6375596055) (lf 141300197695649) (lf 7449976939) (lf 102265050841116)) (node (lf 3020201989) (lf 5436448837) (lf 2023651) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 17046683727) (lf 1597587) (lf 1597587)) (lf 3154436131) (lf 5436448841) (lf 8523833435)) (node (lf 1302673) (lf 1062946280693907620) (lf 16846151899) (lf 3244303)) (node (lf 13745371906056) (lf 138001528610971) (lf 1876069) (lf 3342691)) (node (lf 53328528744465) (lf 125907571875973) (lf 7315693613) (lf 123156577386536))) (node (node (node (lf 882795696314450053) (lf 139654889193596) (lf 882795696314450053) (lf 882795696314450053)) (lf 26391030824968) (lf 1794259) (lf 8389607532)) (node (lf 2951695242168969035784) (lf 11745452199) (lf 2072733) (lf 3309861)) (node (lf 10404224882845128286226) (lf 8389107757) (lf 1062975421309026468) (lf 1572999)) (node (lf 8264866511433774596240) (lf 44535120453641) (lf 1957999) (lf 139649520484396))) (node (node (lf 9740205152083120300036) (lf 8560118009301034107016) (lf 47834259308566) (lf 140204310257855)) (node (lf 12013723795) (lf 97318524526761) (lf 140202833862815) (lf 3309885)) (node (lf 88521223397517) (lf 140200686117039) (lf 8781695141208057757862) (lf 13087473688)) (node (lf 1351717) (lf 1486246157188972620) (lf 7449976881) (lf 14362869846))) (node (node (lf 42334217805837) (lf 1417261) (lf 119311441666201) (lf 3187075)) (node (lf 2080563219) (lf 4228177943) (lf 17248821465) (lf 3195211)) (node (lf 10805829783) (lf 1153027620231119008) (lf 4501501009324950700074) (lf 10469629980)) (node (lf 95119098552483) (lf 1679557) (lf 2056403) (lf 13893173320)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 53331750363153) (lf 114248139091603012690067514)) (node (lf 1433735) (lf 1062946280693858444) (lf 15101288605) (lf 3195157)) (node (lf 101715094462601) (lf 1126004372998078634) (lf 59380406698052) (lf 3244399)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 68726792429645) (lf 139649252048936))) (node (node (lf 1630343) (lf 128104984289447) (lf 14698569875) (lf 17249050875)) (node (lf 10805715081) (lf 16040452263) (lf 53332690034775) (lf 3309863)) (node (lf 102815008792731) (lf 1564735) (lf 61029808365607) (lf 1695879)) (node (lf 2885984291) (lf 43985364631560) (lf 8523735143) (lf 12482895930))) (node (node (lf 92919001325701) (lf 10994736874783114616866) (lf 135804116066455) (lf 9445881521099197104318)) (node (lf 1946329107) (lf 97318390276241) (lf 8265145767599913156766) (lf 3277119)) (node (lf 87971467575436) (lf 1144019871287591070) (lf 128108608659657) (lf 117657945423896)) (node (lf 3020202019) (lf 1925325) (lf 7382859824) (lf 16913006716))) (node (node (lf 95118293049477) (lf 59926672416805) (lf 123709622395033) (lf 3252619)) (node (lf 87421443301523) (lf 106115288604825) (lf 6913040483) (lf 3342667)) (node (lf 12819095707) (lf 1614019) (lf 16040943787) (lf 125354795368476)) (node (lf 125905692598437) (lf 15906480269) (lf 1728691) (lf 138551887888456))))) (node (node (node (node (node (lf 1106053) (lf 15034081376) (lf 1106053) (lf 1106053)) (lf 1026915284114751620) (lf 909391) (lf 139654554501334)) (node (lf 253969) (lf 97318390292621) (lf 6376087579) (lf 3350935)) (node (lf 1253401) (lf 34638710399019) (lf 13060772241828668530722) (lf 3342675)) (node (lf 1318945) (lf 55530505183301) (lf 8389501035) (lf 102265856147496))) (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1008921229322191048) (lf 17114816747)) (node (lf 1187857) (lf 3154468903) (lf 2072801) (lf 3277079)) (node (lf 972878684850667656) (lf 4094124077) (lf 130307766132933) (lf 3219847)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 139104127639725) (lf 11543371820))) (node (node (lf 40134925950981) (lf 128105521225897) (lf 1761367) (lf 69826438225983)) (node (lf 1204243) (lf 3288719405) (lf 69825364451415) (lf 3178801)) (node (lf 981871590655615122) (lf 69823216705567) (lf 60480052314150) (lf 16912539772)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 140203773485287) (lf 126456320278586))) (node (node (lf 110512261177481) (lf 129204227498147) (lf 9076798002144061472918) (lf 141304358772929)) (node (lf 10182728842672787832836) (lf 12550824083) (lf 6510329888) (lf 3227973)) (node (lf 2080595991) (lf 141300197744801) (lf 128108541313192) (lf 139648178307096)) (node (lf 2751766533) (lf 1925339) (lf 811091) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 15436734566) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 1958095) (lf 8389615707)) (node (lf 647215) (lf 130304007577765) (lf 2056411) (lf 3326217)) (node (lf 18143619751945) (lf 549472143847800858) (lf 15772475619) (lf 3342687)) (node (lf 18143888220177) (lf 125907840344261) (lf 68726792478765) (lf 11274936360))) (node (node (node (lf 11074117765) (lf 139653278580836) (lf 11074117765) (lf 11074117765)) (lf 26391030841380) (lf 5839151123) (lf 16846119099)) (node (lf 3288604689) (lf 7449468967) (lf 16980385949) (lf 3178785)) (node (lf 32437673631771) (lf 68723570860077) (lf 1062977070778040516) (lf 11275395112)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 139104127393965) (lf 125355869110316))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 52232641372183) (lf 69826371108926)) (node (lf 1812127763) (lf 3288702993) (lf 105785658228184424664121374) (lf 3195197)) (node (lf 33537051025429) (lf 106115691405487) (lf 131407143297191) (lf 94568200896536)) (node (lf 12013887651) (lf 876621) (lf 1144045712696787118) (lf 13423345736))) (node (node (lf 7379454317793767399558) (lf 129205167022243) (lf 14564384921) (lf 141304291655872)) (node (lf 2080579607) (lf 491540) (lf 15101321425) (lf 3227975)) (node (lf 6375858207) (lf 141300197630113) (lf 7449960547) (lf 12886179868)) (node (lf 6778363941) (lf 7315529805) (lf 2023635) (lf 16913031292)))) (node (node (node (node (lf 1597603) (lf 17047347326) (lf 1597603) (lf 1597603)) (lf 6912532515) (lf 6510223437) (lf 8523833403)) (node (lf 1433745) (lf 8707655931444491223180) (lf 14967070875) (lf 3260687)) (node (lf 17593863946248) (lf 102816351084699) (lf 59930162520133) (lf 3195245)) (node (lf 10625473221738958618640) (lf 15369609413) (lf 8389501005) (lf 125355600674856))) (node (node (lf 1122439) (lf 97318121824421) (lf 1728659) (lf 68727664902204)) (node (lf 9731940489) (lf 12819226795) (lf 16980222109) (lf 3326245)) (node (lf 10404368998033204142098) (lf 8389107741) (lf 1062977070777794724) (lf 1597575)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 7449960551) (lf 12886425658))) (node (node (lf 9740205152083657170948) (lf 1400875) (lf 51682885550102) (lf 9445881521099734106334)) (node (lf 12013756563) (lf 106114751783085) (lf 140202699612375) (lf 3326269)) (node (lf 10805813403) (lf 140200686117023) (lf 9076843046387410583718) (lf 109961363914776)) (node (lf 24741763391523) (lf 1695949) (lf 7449747505) (lf 15033958496))) (node (node (lf 95117487743109) (lf 26941055131685) (lf 15101272265) (lf 3195139)) (node (lf 5838659603) (lf 507942) (lf 17248821457) (lf 3244363)) (node (lf 12819112095) (lf 1153027620231053472) (lf 16040960235) (lf 13892812828)) (node (lf 125905424130211) (lf 13758931085) (lf 2056371) (lf 117661166649416)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 5436416017) (lf 17114833147)) (node (lf 1433759) (lf 1433647) (lf 2072795) (lf 3277077)) (node (lf 119307817394313) (lf 1126004372998078618) (lf 59380406698020) (lf 3285391)) (node (lf 106113677910169) (lf 1630279) (lf 68726792233005) (lf 102266124582956))) (node (node (lf 1122313) (lf 101716168335497) (lf 1777875) (lf 16980599021)) (node (lf 11879456905) (lf 16040583343) (lf 69825498701915) (lf 3326247)) (node (lf 102814874558611) (lf 4228341807) (lf 61029808136231) (lf 14362402902)) (node (lf 2886000675) (lf 43985364615176) (lf 7449927727) (lf 13893058618))) (node (node (lf 110511187370117) (lf 10994736881380318609451) (lf 9076798002144061571270) (lf 9445881518900173848766)) (node (lf 15944596496389) (lf 106114751766673) (lf 9371954918371161129118) (lf 3309887)) (node (lf 1302559) (lf 1144019321196232862) (lf 128108608659625) (lf 123155503644696)) (node (lf 6778298403) (lf 1794255) (lf 7382630448) (lf 17047224446))) (node (node (lf 112711552966797) (lf 59927477755949) (lf 1008925627905540248) (lf 3260675)) (node (lf 118207768879251) (lf 12886417576) (lf 7181475939) (lf 3244369)) (node (lf 14966579355) (lf 1630403) (lf 15772442795) (lf 126454307012636)) (node (lf 125905424130181) (lf 1695823) (lf 1126035161941164210) (lf 139651399532616))))) (node (node (node (node (node (lf 1204357) (lf 15301640271) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1712335) (lf 2056315)) (node (lf 385041) (lf 130304007577771) (lf 549490837693284378) (lf 3178761)) (node (lf 18143619768341) (lf 279256166205571098) (lf 15504023779) (lf 3211615)) (node (lf 18144022470681) (lf 55530236715013) (lf 7315742765) (lf 12886278184))) (node (node (node (lf 9463472261) (lf 139653010145376) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 1008921229322190992) (lf 17114816731)) (node (lf 2214731785) (lf 4228243499) (lf 1843357) (lf 3195163)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 130307766132901) (lf 3309947)) (node (lf 106113677893777) (lf 127008023060679) (lf 139104127590605) (lf 13892943916))) (node (node (lf 22541666230281) (lf 128104984289417) (lf 52232641470535) (lf 69827176546398)) (node (lf 1543675923) (lf 3288719401) (lf 69825364451359) (lf 3244337)) (node (lf 981886983952621714) (lf 8523341871) (lf 135805726957799) (lf 17046757502)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 131407411994799) (lf 138550948364346))) (node (node (lf 110512261243017) (lf 129205167038635) (lf 9076798001593970114710) (lf 141304224555201)) (node (lf 1237015) (lf 102266595197074) (lf 53332622835744) (lf 3293509)) (node (lf 4228112411) (lf 106115288670369) (lf 128108407095464) (lf 92369446043676)) (node (lf 6778331173) (lf 1053962173398220994) (lf 8188084306) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 16912449615) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 1712209) (lf 8389615675)) (node (lf 1216014783430770704) (lf 130303739076749) (lf 1794203) (lf 3162383)) (node (lf 144128933447761928) (lf 549473243359428634) (lf 15504007331) (lf 3195235)) (node (lf 53328528777241) (lf 15369576645) (lf 8389501029) (lf 13892911144))) (node (node (node (lf 13221601413) (lf 138553901154406) (lf 13221601413) (lf 13221601413)) (lf 22542538801160) (lf 1522266157846519826) (lf 2072701)) (node (lf 5436088337) (lf 7449600047) (lf 2072781) (lf 3178789)) (node (lf 32437539397651) (lf 68723570860061) (lf 1062977070778040484) (lf 11543830572)) (node (lf 123708011454617) (lf 1646665) (lf 1135037413930598604) (lf 126455380754476))) (node (node (lf 9740061028098951421956) (lf 8560118005452542083208) (lf 51682885648454) (lf 141304358887647)) (node (lf 369309464572100627) (lf 3288670225) (lf 140202833862875) (lf 3244349)) (node (lf 33537319477269) (lf 106115691405471) (lf 9076870068535266394310) (lf 102264782405656)) (node (lf 15235113123) (lf 745551) (lf 1144045712428351662) (lf 1572943))) (node (node (lf 1155085) (lf 837765199746654370) (lf 123709622509769) (lf 141304157438144)) (node (lf 47830836387863) (lf 294932) (lf 141302345490641) (lf 3342663)) (node (lf 3468267126628559306774) (lf 869299194036617376) (lf 8255299691) (lf 13087506460)) (node (lf 6778298373) (lf 7315497029) (lf 2023603) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 5436448785) (lf 8255266875)) (node (lf 1695889) (lf 1062946280693907596) (lf 1843419) (lf 3326223)) (node (lf 17593863929864) (lf 138001260044443) (lf 59930162520101) (lf 3342701)) (node (lf 10625756950164884652048) (lf 125907840311429) (lf 8389500973) (lf 126455112319016))) (node (node (lf 1237127) (lf 101716168335525) (lf 14698602707) (lf 8389607484)) (node (lf 11879456909) (lf 16040452267) (lf 1135030266031079580) (lf 3211559)) (node (lf 10404369013426501156891) (lf 68723570745373) (lf 1892455) (lf 13422878792)) (node (lf 1335331) (lf 43985364631620) (lf 8523735147) (lf 13087752250))) (node (node (lf 84122371432581) (lf 32438613270563) (lf 135804653084887) (lf 9445881521099734106302)) (node (lf 945853788618670227) (lf 106114751783081) (lf 140202699612319) (lf 3211583)) (node (lf 10537361549) (lf 140200551866543) (lf 9076870068535266164902) (lf 10201194520)) (node (lf 2751766563) (lf 1679555) (lf 7315529777) (lf 15302393956))) (node (node (lf 95118293082253) (lf 59926403964965) (lf 15101272217) (lf 3219847)) (node (lf 5838725143) (lf 507926) (lf 9445746397715736690848) (lf 3260747)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 15906726115) (lf 117658213859356)) (node (lf 125905692565667) (lf 1941709) (lf 1859795) (lf 125357748158536)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 783718705347707014) (lf 6510223377) (lf 16980599019)) (node (lf 1695903) (lf 3288719399) (lf 1794205) (lf 3326229)) (node (lf 828750302635278472) (lf 1126004372998013082) (lf 55531914428452) (lf 3309935)) (node (lf 123705863954585) (lf 56630687899719) (lf 110016824868412175078228012) (lf 12886310956))) (node (node (lf 22541129293829) (lf 97318121808009) (lf 1728709) (lf 17249050861)) (node (lf 11879587985) (lf 8781505959783715651750) (lf 69825498701911) (lf 3195179)) (node (lf 120409073885339) (lf 4228341791) (lf 60480052543558) (lf 15033491552)) (node (lf 6644097059) (lf 128107668906183) (lf 8523735087) (lf 117660227125306))) (node (node (lf 110512261111941) (lf 102816082665643) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 1946361877) (lf 106114751733905) (lf 1843297) (lf 3350935)) (node (lf 2214846487) (lf 106115691389105) (lf 128108608430249) (lf 125354526933016)) (node (lf 3020234789) (lf 1925327) (lf 7248412720) (lf 13423370312))) (node (node (lf 918820095555379332) (lf 59927477723173) (lf 1794139) (lf 3285391)) (node (lf 118208171548823) (lf 12886417560) (lf 6778806307) (lf 3342673)) (node (lf 12819095703) (lf 1728707) (lf 9224444023324234498218) (lf 138548935098396)) (node (lf 125905692565637) (lf 663631) (lf 17114783975) (lf 14362001487))))))
set_option maxRecDepth 524288 in
private def p2468860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87e01c821e844700e411144dd881613721cdc37b0735173620685cc8b9f10342e744db8816136a1d6c37d07590ea61be83a887570df41d54961856e2582433c03710cd27d62dd89f389f615024f8c467100127be30183a70a9d27b617b806113011a5634a808e93d703c417c49838aba260a43ac5eb0a650afe10e82be8e0f132c1e988750e0d19d633a800293d302c436249e78b7619224f2c66906e9278e132829293c3058c27149df8972197a4eec60f065218d24edc62f0cd11abe26f86688ce3000c0f886710e461aba4ecc33505d9275e3eb81e70f0d275616d80a293a7039c10382f893a3098c18d49cf8c560c6a33cc135000619e435449cd927e1e724e5c48d091219624e4c3f707f20a5a48cc2e9123204a24b2c7bd12c9271e31582670635271630486329387016c08f49bf8c5615d42bc89bf0cad270619a83290ed526fe2f7831a935326a417b44c98992131443b483d907a023a4dec50b0a651ab6356808e9377141c3018558937316cc2ac4195811e0654356c68f0e461ab24dbc60310d126d649687be91d719944c748bd8cca18a447588bc9367102c20384f6936324fc3b549af842216ec2a24465865225a222fc45f0bda11924d6c33512d126ae30183a708c926a60738122934f08ac17749a581ce00f409049a381ce04824d0c55b0a590a1618c828502b5267e16382cf11d30d2c474808e8d2b1c7434a499d85e6114a4cdc41f059e177218fc30106dd0c6618f85f5063126662c08632932f079c3d648b1891e26540ad807b11612656246848f0639264e3e087c9097e1efa4c8c33b12b21d1c44d87c8931f0d441ba498d85f60de24c5c33b1089262619a8638930f03f4230498583f6260e28385309303039c08f497f82fe028a245c48b09121172431c5b310c525f6206840b0f1e203432d897b867623e24bcc1ed03be1e524bbc5f30ca9225e16f88968cbb0184061465b8cba17a432d423b84760dba4bac05d0ac925ce49f878492e30ccc4b5496f8832177a4b6c33310a525ae2cb863892d3182431b496781ce11824b2c7310145258e07384b908c125862bd827092bf07cc131829092bb098c0e8495b885612ec22749598c12192a4abc7230ce2000a372c7210dc9255619d82f492a70a7c2ed495181e2044a128c06704a1253e20c85dc8d171c84345494d8c72252e31982e9120525262ff850f0bf9251e16c8370928b0fe403f46fb8df60f4a4a1c1e70465250620d83ba927f0ca4453493d8bee156249dc5010a06210a49cc0ed01d2212249bc1e705dd24d619482ec92670134498c419077924be25c8466925b03c417b492b873e150a494c2dd05aa028a493c44d07751b1616886c5011d2496078811092470c9c17646918d22023a490c39f123f13ec29f48478c3a205430f87ef108d247616588f29237106427546f58dea0f4a48cc03d046524260688908922f063c48ac04d022d244e2ae852e92230c9417646f783c208ca33fc3d30cfe1bda487c07d05352436106833d05e9242e1088542921305e40a34907809a044a482c3930a61240e2f0851c92030c9442948ff84ce0a6246ec5070aba237247ec419077523ee2838603074e156c2aa48f984220bd247bc55d049523d630488b691e7084411648f1842208ba477c33305d523b6247814491d718a42f785ff06360c74133817d0b96196a474c6950e3a1b6a473c58f0c69239600180e50ce21c8c34c48e38a0e0e3c2ad853091c307f41cc853091bf074c17548dd83ea14ba46dc5090a591bc602e8391079119ce33986f107a523662dd84bf0c99235e27d851c91ab0bdc17a80f5042e085442448d3883e177a468c31d092a197a467c6090c6923362ba85cd057a0adc18d48cb8ad615b428d48c9877202ac1db48c78c2a0c22462c34105ed228e0d788a291870e3c29648c18b761762437c66310dd22fe1d384668de71bcc1e948bd89a6196245dc35706b2028a45cc2630641226e1a6889a916f12fc32548af82e20c741908175115d22d623c812091670d4c1aa80a291630b941718016915f0ad405148ad8a0e14b2455c5a90a5d22a61d3860308c5229e3078636914b17a418e48a38cce0de2450c38f0a61227e00b837b06fa0f2244ec29105260fec03f489b869e028a44cc38f111a14c244bc2d7014522561a8831c912713ec28f4891803a0bba447c1af024122362fb84429117180423048898d421a9e39286a6910f164c290488584b61afc35b48838b52190235fc7250d7d220621a80d68f6f1edc39880168cc319843ea487f88f2049243ec17d028921ee1a0864a90f316f42da8877811e0f4c34888758e4a1bca439c43110e30e0c221486f8c3a1902436c43108c501be037829a90d7188c2fe48698a0e15742a8486782f203440804865897e1392431c4b90c8d2186218846090bf1604320485d8422150242dc43108b9216601e811490af023c029868f0e461a1a42ac07705351a5e3778685811e1a1434b485383be0baa428c333109f07b4175484d8392088a425c1e705d510ee21d85fc9093000c04786750e4a1a4233dc0030cf319ec33c4847893a12bc1f3484581ce0bda421c00307a619e439086f48d8b1a3c39186c490830c4414b483f83520dd21f1c3e3002d20f634886778cee19d41048002907703c42294839842e16f42a04837882a13aa41ac4bb09c9) (q (ReplayFast.packedGroup 6 0x2892572cae50b4a2b6a572c6410c3e2b6a571c83912712b6e3de849d15b52b860fb81ff07c52b7e283855495bb039c25c89f695b712bc5084ad988f2110a56bc2f905ea19f40b486a501f12b5633a8ad38dd60e82566c2b315992b460f782ee93a30b8c4e84acf85ca04f418e4acd839209c2565c3a10dda1bd234bc5410a7e083c34b4ac98222258c27246978d2e0e82563c0d30205072e2f785f90a9e15642af81cb043d2ac61f987e481bb010406e81169247037c491458b8b162ac2562c42b085a210a561c26d03a1212607780eb109124760f1891c958312fc2714abf897e191a55ec2bb043d2aee2cb86349573107c55bc19309d515b62b685e690f3177c2ed841f082a21e255ac34114792ace19f833d0d01215616e8854956313f45204aaf86e60de416e88b2955b057c0b584e495570ab4151822c9553183c1978636954f170c2ee4aa589fa146a551c5e50a852a8637a84ff0cf52a7e2848532953b075c33a416786820c3a09ac30d0612059c09a4a9b831603b408a4a5d858e297254cc5b70c912a5e02683ba952b16543194a9387fe100c2714a91821208ba547c34105e92a361ff84050bb129be27f8a6e9517141c2ad852e9513201c43b4a878682192245fc603117d1bde02086f6950b0bd438482f6950701040f482329503063c0884a7f81da29f619f82f694f7204400a800b00261caa53cc0df05d929de1c1853294eb187c3108a1c94e70b041ba4a7186920d1c3484a6f83b21472536c169022129ae0c884ea94d308b400e82308b7319d433d86910b721bd2533c04d045d299628185428cc319843318667104d198633087dc94c70ffc20285dc94c30dfc1c085fc94bf0ffc20184e894bb08341184a5b808200941194a598cea1ada356c3410615065e356819694af10142018646868b1854261834494ab18541a185bf0c91293e3c78a4e94a716cc2a84a518b221bd2527c00b002a004c3884a4d8dde0e92525c4b9149316ec3234a478b0613f428e49a18b6e160c2ed4345868a192a1c6c38d134129160c58110943b1f4450e4a438ab22032507c00b141d265e0ef89969483078c28e4a3f8aea172a51ec615116d28ee30a89e69473153c2aa82bb0b9928de2d985da946b106c2088a289467141c2ef85dd0b0216cc296854f14630e0c517c39d076d28b634086ed07450a5605c82949457084427d85429423002c5084a29897a130c43b4a27808e064c08b4a25809a08ca49ec93d08cd288e08b8111008e24e2510c041045d284e0058a12943f011c1678232943b0054009800b0e49286e10682f49433105443b4a1789720e7422f45718ae2285600186c304b5284e00980150e1d22260668135111203e2508c01500261eda507c01500261c72506c04d11f91c261068a0c89971c242654a0d841224e20eac20903aa08ba505c4010d2e0e92504c09305c1281e0bc80d10205281640188489407081c17c80e7047b048411e812294031714286857e93ff1b7c42449fd85b20bec1b749fb84c6273c00a49c785ca271c009499585ca2654258813d002618ac18e49f986220d8c14b49f788be118430183aa91eb0b9417183e0917b18b43ef831c80db0e6429a8533006617dc03683c1088522be314831a912b18a444a48a585aa0b743f4484d8bde22923f7c4bd097e1bec33f868f0d0613fc2f347ed8b1e1e523f5c2e5086a03ec0a080d68fd3226c051813b06311f9e17183208fcb17cc22147e38252047c23681028fc31d9c0f3877a8aa7154c2f585568fbf050c1f047cb86760d4447a88148f43097c131870501451e26017807e8edf1f44133800b0fa2098c13380130e491d4e04f88bc8e7f026445740178e7e005a395c7450ea51c9e39487268e4b1ccc39247238e7a1c8a390c7430e411c76395871c8e2b1d0438a47138e8e1c4a388c72d0e211c3e397870e8e171cdc38543e78e760f9a36fc7390dbd0df601d837c8e6b00e442643ad88120eb21d4c40907510eae20483aa8e0b1cec38243a588020e921d1c40107450e8620083a087cf1cd41f34015802a0f9a005c00b07cd004e00983e6802f1f9c00b47538fda005a393c753002d1c963e580168e471f9400b47218fd6005a38ec76f002d1c563f480168e271fbc00b47118f12005a387c7a1002d1c2e3ef80168e0b1f8c00b46df8fc2005a1f0c3e1002d0df61be801686ff0dfc00b43d787ae005a1bdc37b002d0e061c080168d071b7c34146d58dbe1b52364c6df0d911af636f86bc8d6b1b7c35a46ab8dbe1aaa34fc6df0d3d1a3636f868c87a71c2c1e940038e16000a373c70b0dcd19f638e867c885f1c8421746b98e421ae2358c7210d611a8e39086a28ddb1c8437646f98e4a1be2379c7250de519d639286748e071c9438a46e38e4a1b8a366c7250d991a6e392869a811f1c8c047461b8e4e186a282c7110a091c0638985048df31c3c282442f8e0210ba349c705085d1a3e381842e87a71be41e9408f8d1e023a340c693011d000e34080028cfb19f400146838d06000a458c3e1116122f61a888bc919b103446648d18c5a2342457c09f115d1bc623c86f091ff169447f45c3880a170a265c4030995133620184cc88430ffc210406b806a01aa034c03500d101b601a806c884f101c2134425880e1092081c0370205040601b8100909b0acc4264221807208822e5c40d0b95) (ReplayFast.packedGroup 6 0x4fc18e497f8af2273a158c03506f20dcc15880bd12fd261e21c898697c707940eb867a97c312fc2278b410746014434686ee92bb0b8c28781f312b92f7e5588b5e94a7081c52943238c5615e41914bdd85f6018408f4bdb808e2ce25ecc04912812bce3138af2856b003415a4ac38a222b0a5ebc6290c4a189c5084bd5807200ec2a94b59881210342a947ef88061fba43cca6310f116e620285b894bf297c5ac4a35880628d2579c3e515e528661ff8a189653100c59444c988061322514c40314512b2e2018aca970318ac5c04bd38ee621da4fdc2e313f51d4e04e875296c315745b04bd1858e2c624f1c5a313c50ad631682b4878f15841e34ac385c62b0a1c6c50707191cfe049873e940318945004a138f4e284a508c7bd1421152e01c854a96bf18ac5af478987ea1e221d6c03b07590eae01d83aa93c707dc4f14bcf8bd600bc0168532917b205400588bc979b18642f340bb817601aa5e5c26706412f261c78442978f16943204bc581e22a025e1c419076d2a7617682eb01c62a725e0c5810c712efe1c381ef0a3d22f640a801500261c4a014c075000e00a4141831d018605540a242b582860b94008800707ca22f415a8320977b0e7c580cb0108a52eee2f5852e977316a414d4acb897e12f45654bb78ac214b246dc38f0ac2236a5dac3990a66142424e84af00152b7e2ae8ade9767168432043a980760ea25c3cb8700d2093a5d8c4bf16192ebe2fd845c975b143c10d8550975713ec4954ba988360ef25d3c385070e210a2b9c6090c8d09662da82590ae52e962c981ed11ad2e8e47085090962127c0054ba188860fcc1cd4aa39546114a1e3c05f07260f1a5cfc329064a1ec25cec597119d2e6e30489e697330d0451d42b5856a09c25cbc57904e12e562c788d6972729c434884c30c952e462c789c4971f10342058654971b2bc422843bf8aa20efc2ac4b8b81c2010c08b454b8a960eaa5c4c0070022080a5c3c24b017a093a5c0c3e50af60c84068814493ab0ac44ea4b6b866a1f6a5b0c50703fa07d41be8554941f1dd450745578c06157c1d3855696bf188c3168a7a85730ad415c81d096bb16a443749778812102c206860112ee119a59bc32b06150b9e00a801300160f9c1738a6095cb2cdc17c473183ce036417744fd96fe1f1c5ae87c10f6a1eec5c083310f3a1cc43a780df031e044457282ef01d203c4568866303ba19f433d87c9106e2cbc37a84fd0d1d2cbe25e84e48d1f1bd434786110bcd264e10382488e632d843da82fb17020cc43ce82d916fe1f1c5ae87c10e622d7c3318b8716d61ee448d8419030a138c1b784b913260cec2188b2f05ed2dae5ae87b516fe1f1c5c08b5f0cc62e1c56d85690f9218fc5b082fb06621e7416c87c10f760ebc0338b8903a62daa5c4c2930492094c2af8734970f1f04236847913261ee45c2c41909c52a8627e8aa0970716ec2a04b81970229e43a74b8196c21ed417d8b7f0f8e2d743e0851305d60bb40e981ed03ba07bc06d879d0cea0b6457286630f922e0429b84fb0b761504103824b0492019c2b14b818dd61f145c0803d00ce1ee420c84e3077612fc1d24b818f76092412982070abe0bd43dc8a710322246a5bfc33516fb163c31c4b7b866a29e25bcc60911cd2d6e2ff8b5a96bb1eec5ae87c7066a2d940ee81ef05da036c33d86390b36162459586f496bb2de45ae874e96f31ed45b088a30f3a2dde198884e91470bec16c88a296bb1ed433380df05de07b45ae4b6196c21d3c06f89370f092d863c281e716c22d943e34b6196c21ee40f387b510962d7c33387c116eb10645b9c2ef16e3053c2754b6f897a138a5b6c46d08852d860f38b650f8e2d845af82ea96c3079c5b087c116ca1f1c23c83af0f6a1eec33187c9148e212c5b5c2ef029e20dc06d814d01c62dac2f085e509fe1fbc33d84870de92dae28f83830712110c37084290ce6184c2f34b6992ae1b841c44b618f6a2d8433386650f8e1f242c78b67866a233a5b2c33505d52d865b087c716c70cd44254b6190962d7e1988b5d95ca1e725adc5c906a6195a0b9c12902e604925acc2a109d61394058816d0d012d5e151829f0a812d560ee81ef0cea2d4e06d82ec96a3077433d4b4f83ce14825a5c1a7169523ee47d87be969b03ec08f4b4b8336028a5a4c0a90156177a5a3c1a513192d1627c853295e712244e58af30ca92d0e00f838a968302ac05384e8967f2a8c2274b3d830a0dda04ac09500d12cee0c581149673064c08a483d841a20f259bc22902252cd60c0810096670be42a18b3181ce0e742314b2f81ce27da596c5ed08852cae30686369653130425d8876964f178428d4b258d2219d4591c0d905d92be62c78af896432c5428d4b1f83ce08b258ec5850c1618d258dc41911812c3e587879c963316f42ee4b17873e0eea48fc5bb123d24862dd8920962b17843194b13809a084447882f903ca075c49c4b118706146a587c1f703fe1eda586c41909d12c2e4f385e10a7d2c262848202960b18445824a518b062942583c5bb13ce19343088a28960b184c43b4b0381ce117a580c5e50a7d2bfe28685fc95fb184c3234afb8722110a50cc41f1431245e06f891695f3079c46b4af7873a115257ac39f0a7d2bce1a985ca95e3178c55f4aef85be0de2576c61f0c812bae2e9851c95d308444f54ae78596))) (q (q (ReplayFast.packedGroup 6 0x17c404b89bb05322bac2c788090a66055c3c44aeb83960c0c1ea8bd7102a181c1fe83dd07be18d42ed83350b7616fc507880d027a01ec6038705040e06dc1188a69008e24e417c49bb839620542f485f10c5e10241ef83d50b0216bc2ed85bb101a301c51c82070ab63014118497d85820b2c14887a6927b1024205840d12790a36205840d06760d044eb8814839720441ef83dd07aa25f450887d11852199c402840d081627ec40a82250812072c406821111f216ec17c833b06920d1c2a080e70bc214045248abf097a200450c845f09d617740c282c106de11b418041cb90220f7c1ee83d512fa284431181cb051a1e9c2d487d11852199c402840d081627ec40a82250812028448c87f30832138c25f880117fe26ec19d89d1043d24660508a8b0ab607dc10f8b58851b20440e587d11852199c402840d08160f7c1ee83d512fa28444fd881508120b2c0ef822d040e084440689bb16b220042ad84bf170a1fca0e5c8110fa230a43338805081a102c1ef83dd07aa25f450889fb102a102440481e7126e21fc40681cb0f4e0b2c2c98b1f128630ac28e85df040e006c27c85e5083215643018be11001072e1ef83dd07aa202449b81cb0eb2037c6108a0e839720243e88811081a102c1ef83dd07aa25f450889fb102a21fc40681e71852199c402828d0396300c19d8801116e12fc2f08aeb0c9921fe10889f483970284112881107be0f741ea897d1422188c4e8821f10121f44206840b13f6205449b884b1852199c402840916b2159c0e5831d063624646018479100212fc43f8a0f185f053c272487f8e76027c04b81a5159e048402e87a0851b0a343e88811081a0f7c1ee83d512fa284440481e71852188c112840901422c7c4a188f3040e00f44068b590ace072c43f836106d60c7445a89199806281a43fc87f06760d94147487f87ba027c1b7831d034a0514068887e851b1f44408840d08160f7c1ee83d512fa28444fd8815101224dc0f3884b1852188c112840901420b041b1836d06d22c7c4a188f3040e00f44068b590ace072c18e8c2b0eb22464146811e985724dc4a1801b163e0ff460a8731008e0d2441e4c298fa22044206840b07be0f741ea897d142227ec40a8623044a0ff4050809718521d641808c1506760d241b882c105c2220c4048731163e2a0c4a18047107930a640884b3185220441ef83dd07aa25f45088623141e19042c08c2b185e20242d487a718630cc44294c2f81c6036c402884b169e29bc0a7891b185b20dc5b44c2b90220bb449b8331101216a43d34c2993661f424bec7d1102225f440a83410c2a30545ff864b0eb2309e40084bf100a309633389b388ee26ca4bec7d110220894331861d140225f2611c19109d130862598810839f129440284bf031e13920e4c409081a073c0e48558983f10c42214c1d8bc6292260dc4ff0381306620480a1081a17e4171821f0ab1305e0e4821e982b2ffc496880085e3077c1784c138f420c82608c0df05e1303e0ff81f70e09303614d807b0f41302e028868b0d01302623c8870948717a42f88409081a081c1088a42980f102420685f10bd21562602c04d0fe5300e204840b0c063006236885a97ff1024205840d11f20bd417b880d040e039c49e4bfd853e08ba4d9c1af13652fee0f3822e97f3031c17c4b8f81d20be2500c5ff171d24f6301893c93f70d444ebc6630cb5258e3318b8e91770af42e748b9962a2752422c1e710511f9e085823086b7258c325428f908a047a146c473140d03ce00780091172098c14787e704e60b8c18181b7029212cc1ad850f12ba2fe44eb833b13f607440e9828d052e160445d880f1056280441989d5169e178442582ef0c92008c2df87db0672226c36786d1014a19ec34a80f305ed280645787da9177098c147828d052e16044e2835b12ba0a3c5fc800f05c6098c00488b90fce275c28789fb03a2074c14682970b020cec0db814914021f7445d80a50fae1f3c17782f7169e031c0118a8511c928064578bfa851b0b8c131835b0a1e27ec0e8828f001e002445c87e7114a0a345fe84b117fe280400a4bff8fba2e443eb4bfd801e098c45284b30fb527ee1ad895d051e2fe400780091172098c3f3820703860a4416088a5163e1f5a147c00f001222e403e828f13f5257610d895c97f3003c1318bf905c612cc3cc800f001222e413187e7052e0a442c081d317f622bc3c34bf9914a1e1a1adc35b13af003c00488b9096227ea4eac297052216040e9851c86b70a3c007835b02f6275c4ea895e93af0a3c00780091172098c3f38bf903a60a4445289d697f30b8c14784b3001e002445c82630fce2fe400780091172098c14787e70b020a5c45287d7001e098c1478581052e22942c787da97f312cc5fc84b3115e2fec41588d7105d2fee31985e10c1214744164bf98f0e1f643ed8af90fad1f9e0fb82b905310d6e131800f001222e43f384b100290ae62d18bf8851f098c007800911720b8c03e8077002a226c45d85110fce18ac0bd835b05720af4147857e97f316ac00a4bf78b1e14825fac3f70c8125060258940917304fc31688f511712fce30984bd0c8e174427148af86a222ba5f8c34d06312fbe199830d05d609dc31a4bed84da1f9a5f5c64b055e191a5f4c04702292f9e1a6826b06351f9e31587e697cb097c14849cf8c5a) (ReplayFast.packedGroup 6 0xf545af831305f610241ee80a1013e103418c831b0bf20b8c1728223028a153c0d2823a8cd320041e38811081a102c4fd8815068e0d24189806d07fa0f7c39a8acd0cd209cc4fe88a31012061440284bf165e13a420f8a190d8a2682383c2070eb21cec3de840713d62002203c4070e0d1cee1e38811051a0bd2383c3c70812027c20583d516be0c742fd82e50b37040423344078812102c433843108cd0f1e49f883f0b3620543e8862f0626027c1ef83d50f7a055c5eb83510bde2b3c457878f078e0bec0d287e3080e0dbc4fe82470b622eea1e3c78f0b3620543de883f0fa2055c2f788af07aa2f5c1a88acf078e101e3e8862f06261cec04f809707be0f5440485af10a21e9c16c8c0c878f1cec04f8097078e1e844b887a6878f166c40a86010bda1c1c1898409080e0f1c1cc847d08851e3e2cd88150fa2055c2ff880d03a61e3c5ca880890eb03640708682907f1c1c31783dd07aa12da383c59b102a1f44332870713661d62383c59b102a102c206865b067624b417b880101ce25da334c31308121034283855d0a9d166e321862f0e0e166c33447cb8c66174427547078c121f44189806d07fa1c1c400883f101221d417d8759110211a423588050fe610643e5880d0b76230452489e70bba165c2ca8585098612f41a386c50dea01240c986e5077a2e2c1c5488188621024205845f08ba039c43388c505ee1ef419d884c90eb1c1c400883f101218243e883131102180c40689e7067618dc199887506e1220621887d106261024050809f012e0f7c205885b08ce11b423580e710ce0404003801100d2231417b82f90f1e1ef419d82070632092416c827090eb0b643d3483f8b1e1c1c40084310c121f44189806d07fa18d4199833506521e9c3ba87bd05b22d1c41f880d0b7613ec4f385d90bb620e41a489e8907f102404f840b0c06119c073886702020bdc17c80d30676081c603831c8e0f18243e883130e0e20343e5880911ce0ccc19a87a70eea0b645a3875901e20bdc19d8375107e061443288048f9718241898409081a141c2ae854f11c22d642f4820704361c143c78bbb0b0218d419a832905ea1dd43de833b159d1e3e18981d303f623bc3d347078b76182455f88050b37129c4b483350ee9105e1cf8bbd0a8a0bcc4f3431380da1e3a0e8c0690491072e1cf844e80db1f4403687070f7901b60e581d100da1cec204809f012e103418987a70f9621d419d835111f20bd45ff82f7102a203440080f70c12192c32480f5098a11242db85e709f2105c1038559003217bc60944178412072c1fe867b0d0620f437a82cf0e02166c20b85de90eb0c0c0e5806d044a1024205831d109a17ec60c8157101a205410885bb0c120be4323854501ce11344f847cb80da089420480a1081610342f885f30bd2181c521862905f20bd440a80e70676119c18c8801182e156440685bb149211342a24707927e072a0e8c3df07ba0f540e581d106522844172806d1102039c17b82f90676290c18e41d183961f440e8806d05ca22544b4881484432f8c17541d18396229c3de412b8b2a18e2036c06d0255055e1ef83dd07aa2844205840d17ae0d4432f412b813e0f740a280c507aa0f7c50781cb07fa0cd458e8b2b05d62f8c31c85950de901b61ef83dd07aa04ac50881cb00da0cec5ff87d110021f2c253880480db1f441ef83dd07aa04ac50883130f4e072c09e83fd08161034036864317ae197c4e885ff0e0a203403d8af911f2084440482f9181e05a41cc899f006600f4118406d902a01b40d281cb0c5e055c1608375094e19a20abc1cb0c1218cc1ef83dd07aa04ac50881cb027a01b4112873b08120ff4050809f012e102c2c0858f1012303c0ab87a10e0a06dc17189d10a1607442f985e91486088417c8a6904620bd454580e70fe6119c025880114e203d433a4157844a01ec1cc85350a6600cc2838974825704ac1ee809f0606051c06281cb0c1e0ca45f78935061a0c2c58e82eb004206ec1538a1480db1d6409583dd013e01b43de8147018a072c307832902ae0c34153830a863f183c19488e682af072c307832917de24d418682eb163a03840dd8a1480db072c3ac806d12fa0c0c1ea8bd7063d01b60e587590e0e055c036831f10291c1e2cb87a70b1e20241ee83df07aa074c607813d141e0cd4608406d8396182432185970f4e055c43a880d00da279c19d89d080db08942c081cb0b1e20242cb87a700da20341ee83df07aa1c1c1768565066a14d4507813d07321c12036c75907ba025c1ef83d501be283c09e870500f601b2383c3af039618244f38a4902da163c40485850b2a16041ee83df07aa0bbc17681d703ca0cd4507813d0e0a0e4c5a285bb039618241fe853f0bce2b2c2408ac50e0d21d60e585970f4e163c40485810eb2205411283fd137621d43018919070620043f980f1009a044c08a83bd01c203640578c1506922bae41e82f89377072c2c788090a0e14dc2c28595102a182420483df081a156451c82070ab61fcc0268231059e0b1c2e985d70c92191c1dd816d0992282a4bec9c510290c7e205840d182a0cec32f86010bfe2004574880c862725b40e541578396181c0ab87a706662aea0abc1cb0eb20f5418b83130c0e08941ee83df02ae0b044be82930fa2160431a8335141e054c18f415783960c0c1ea8bd7062e)) (q (ReplayFast.packedGroup 6 0x130422a4ae3873e1dc24bcc03512f12b362d489bc951713f43e14137818e2392067c137019d28b62008a2c887b1274257843d151617f41f3800b002a004c1c04aaf8c461902545c61f15fd29ae345804e948704f406b48c9877223240274a3d895e26ce00580151365285e50583b6942b061448d42818732110a039c59900e60a02500c4590cbd27ee31384d50cbd27c63148ace93d30e644ebc1ff0a65271e0d5819d0145270e221802b174126ee0318128915707ec45549b380261c9a4cbc123025203fc03080a2932b002c00980150e2926462d4853292fb0cec2d984b90cb525e603180a292ef1714286855892eb207419487be92c71f6c19487b492930034002800f0e4924f60738a169253037c11c49278b4214ca48cc4af112d2366050810091ab12bc45bc49d117922ce3318bf4914b2fd452748a3864e1dfa44dc00b0026005439148978026002c00a80169103077c573485f86520baa100c00b040120fe1cc839507ce004c00a837a902b004c00a800b0e4120461ca85ab0a69203600a870a9013209c2568780900b05a408a480182da2c323f9c3830779087e0e1821e8fd312bc50e47d192f2265c3c147bd87321c723d3c5f7087e14ca3c7c2e5002d1dd659a845c85631604297406980d20ac23acc069112d0ae603482b881e701a4079473b80d22ed2173c06905cd1c1e0348ba28e0b01a45a546d580d22aba005c0690015004e0348012892701a44ca440d80d2271a205c0691251102603488a4880f01a43f4401580d200521fec06911650f7e034899087bb01a444d40a380d2028a1eac62905c625221e3c7b3066620ca1cbc7db06661e7a1aec5ab03fe0e5c29a431396d61db2146c4b30142099c3b4424596c223da111c2b70b99072624985fc82af0f9424e810082a320642d487a882031dfc258849f14f50286259849d095e283a034c0690fa101be0378150813f0e7c5e1409781561772034c3c71022040419d8069102a18744b1860110020bdc07b833b078e2044206840b13f61ef430e89630c02200449687590cc6280440681c9100a0f1c40883fd09661dd419382ed05d6008446a806d883e29aa034c1010142027c321835d0202055c400833b078e20441ea8b5f05ee0bd40738207127a20342dd89e7042e085432685e1090618440b5822300da01a40e982ef012e1d6406f84b30ee9025e400840b0812039c236845e80d3039c49e880d0b76102c204845f0626092412583c108da1fcc01e83fd012e1d6403480e900322b8c341841d0df617641f783bc80db0f1c40883d516be0c4c03683fd05f60d843ac8641096616043ba85db0bb2037c05886c504730cc41764223878e2044160836310be176a0abc10102ae0cec0e4892d0eb107261e38c251021055e080833b100a047645b84bf0bc61844309864d08a216fc07b81199432138a080c3c710220c4c080811d102a04643ac81570cce0724400860501e20be41038b590abe1e9a0e7c6d50671072608c875902020f1c40881570cce2014204840b09661dd40c780df123604443f980e708d6117a0abc759023a20542f483c7102219042c081570c0620342dd85db05820dd41e38811013e025c0e484b3036507261e384a51021055e4008157100a047440a8801097e0c4c204840d09ca06141b98375048a08e42a9860482af0f1c40884ad0eea04740e788148233047408c8814823b0f1c408840b081a275a08cc101078e204408c87bd051a1cec30a88c51476081c32580e7101a24f461341198bd217bc1e3881107ba028404f83df06360c743838313078e20441ee809f13fa228c0c281a5100a0514068811910ca200208cc4090816117c239891b0fe504061e3840901420f7c20583d5081a088c08e87bd02ae2d7c40a81010232072418e83190bf217ec171855908ce09c4406878f1001072618982fb078e0f545af83dd013e072418d82e305ca051438281a5138507261e38811062602841ef8407100220245ac855f03921fcc13889fd114606145d8880490130f1c40883dd0142027c1ef880d0f1e1c1e13880110e0d1e3e2dd83c710220c4c4fe88a3030a201446c84bf157e2cbc1a4834709d2184450c4407878e204420483dd013e102c3c7846682330f1c40883dd013e0464068870682330f1c1ea8b5f06261024050809f07be102c18e83190bf60b8c563845d04e204644fe4101878e04743de83d516be027c20388670202034c18e4407823a055c40a83c71022088c1898407101a24f45ac855f094a1e9e3f98801100a1e8620c8ac0880f04743de8157102a1e843ac85bb05f2085c2038801177a1e9c40284bf17191e9e08e8157102a0f1c408806d07fa12b43ba82f701be0d2417781130222029c00e88568f431d64078840710011e3e21c87078966051211dc6830ddd047611183c710221024205840d051a04743ac892d05ee20040738467127a17cc406865f1476205208ec3c710220a3411182f701ce0c4c17d83c710220a34204840d047604741b9836f0cc6091c40a85531476203208ec31300ce1fcc01e80e70812102c0c281af023a201422f8419161a249c4004669834a27f211dc31305f60f1c408828d0816103408f8125035e06944028775064e0bac0e9824908da0db4400865b147a2052111c20704461cec3de42238e0e088c39a820705ea300c3344223878e) (ReplayFast.packedGroup 6 0x3354679c49d102933563ec8cd5105e33f42d285a10f5e33cc4144cff883e0b3c2ef4cf999fe33e44174cff85da33f606f8cfb89661df267cc7d919ef2dec3be893f0c721f142c0859719eb33943d742b981e61d0c15c4cf383da0bba677c68119de21da4c8c1fb13212d6623c8b588487090c2964cf180ce0bec1294cef8e1a291a676cb0d19d705840af4ce986f20dcc16e83dc99cf11e462b42f186620bc2672c0f30e862fbc258849f0e42205403d8c9499c70bec65f42b980ee01ec03e83dd0e420ae45674ce18e0a2fc412f8153052d337e66b864099bb2a6c5ed811305f2038406c883c9577183431946f785961bda43dc61510f50cb61968aba99ab160431989c50c1e1f1466a89bf1061336e2c089c497d306345f44cd9945a083417c418781da061c0884cd78c42187c40a4cd58c1e18243e2835110610cde19b88ce99a7180432b4ccf99421eba197c60f065d33064178335089f129c3be42b98c5a18ac40a423b857226f2075c451089e03ac11d497d873e25f259fc211073e2cfc495895b0a8a1304281850105ea0be415780f5198131a625c8b848edf334c66787d718d2258c079876f03fe2fbc3924c698fae31a446f876f8962127c654876e99a71f6c4b6879e99a3079407082ee999f079c3ed8ccd8b1e31d2665c581169d3326033855f049d31a63da87db12c6229a3b7c0f3180e1dbc63487249227141c4894cc78c2a179a662c2c7059e1a52661c43901fa118a660c94110ee1a442088675008a0eea65fc37906e206ac1ee457185f20bd40b480f886870d0c0108570997b0d0c01083410ae3231454788c70c92031c0dc857099772e240e28c54997317ec6374cb798ae15845ac88e103ea0df2451c9c1114532d63d688930f5d32ce0f68520988331043cf4c1584523052658c6bb043132be2de820f0a8932b60258cab859e08c256ec34115b92a1e30a8a86995316ac2d18a1c994f077c1164b3980922ce2652c0df178931062d28c4093bf277c22a4aeb94fe2baa4bec0f1125a2c044be845498b718ac62d4ca3859e0b1c43b4ca18b2e0cdc31c45898c16162431946fd8dca1bf264fc62906360adc32b4c9d8c5617f264dc4bf08a9326613d85dc947b127451e4c598b6a316264bc1ed064a0baa64ac26708120a5a5f8c70504be2fc2649c26d06350d0e1a1830905521922648c5ab0b46004a647c5d311e53236228844f01ee28b2645c5bb191308446438b8d127a1512643c21105f12d1e01b8b46990b078c5124c8388da307a640c16b05ed20160b0880498ff032c2f34c7d81e22072619c5a3186531ee0fd892698f312e422a492f925e2c3263bc4b1093e225a5a8c1b90ce11c360f78b50899b1c342664c75962a147202cc05903f200ca1f9c3f30b4e22b2639c5b313bd31c62ed827f0459272e32b89cb17ea19042ba8c6e856f15ec15b85ca98df0f9c0098a6098db1dfc25588249837187431487c694db0584536487d892a21f212ec25d183531ae52b8609101d095e12b88c68a2b179c28a8632979718ac5e54c6980f60a62633c67b18cb076c4774c63801a00143934c1185ea0bdc10b8215127121ae608886b18c30b941be4c5f83b61a0c62e447f88fe20fa62ec59d0b1a1bea62dc62d107d3166280853e95bb185456e88c498af158444c4c5580620dea613c045184d2fbe258849f180d2e86033805b17412986005801514c123ee3e287c311f61ee20afc15f05ed05960b282f696ab157462a402987b200a259dc60f17dd09662c38258959b07dc5664029812600a2077c0ef1675286e1a38a1a8c2f0f6c5aa42598c2e096206bc2e501ad2f7623c8afa930b15744c249fb83562f7248cc4a5123125de30089fa87eb17fc4bb439b87ea0e6a60bc2b3182d315628388aa98a7176c2ee83ed084131462d38a12901b004c005880c989f06f410c4c4d8c5a2b3a625c04d0461301e603862b002531260308128988f15641ce8452988b17ac2bf4a53951e294c3244c4385561502620c5ad14391bfe34686fe987f2d0408a442f885e179a61ec207187700f41264c398b4a099c1494c378c8a176261ac4b5094226ca619c5090a5d301631180f3180a12d42508c070e4d30ae33a868900a51c36341870c9853184c25e864a984f012c41e4b0b8b762c2a612c1f304360932493c509124d3086090818509c93076341869296ab169413388ff05260b6c03f48e78d222d54175432f865e239a60cc58f0fad2a86550851e982b06e410c4be585a62f9259fc39f167d0d6e1ad82f695bb2b743254c1390961f5a146c6230bf610cc21a828d181b0c6c60683209823143c607c2e310d52e362dd8b8c981b05ec0a2443b85ca10ea09bc209026d301e172813d1796004a602c4a1096a01ec0ff88ff00152c0e108854505f20e7458149f3842227ca601c29f05e9259e2f785fb12ce0bda5ffca6900a12ebe2f78bae9233127448c4be185da008c1c54bd7830a2c321cdc02f0735290e17280fd148508ee11d83a2957b0b9452141c38aaa153c0e18abc976b004c005870a976316a455740d7827a2b3c2f980d6974714f43264a438872290a5cacba10062110a5c6c5410bc229225b5cc1d08a12d660338b4b871e15841e44b47806a04923f4c49d0fd12d160b48450833304ec0cc422196a6088259ac42d018e114a57fc1b90a8506660cc815a95cf)))) (q (q (ReplayFast.packedGroup 6 0x1b5c28d85d907d60e223a9c00f000a003400b8c6301e201bc222847d0c761144260883b190e1b5c17c83af0e720aac29e88570152025a31dc00f000a003400b83bf075e03c4216892d05f218ec26087530326045405584ea8ea70aac39c808f0d0e1af40888115003620f402946bd8e720aac34a86db001e0014006818f06961c7425986a7927e1d1231dc92d01e20be4155842b085a17940078005001a005c1df8713075e115431d8211042a1a9c35e89ff0dae038408946d78036224235eca6d100a006c61546a7832630fa31dc2ab075e003c002800d002e00ec01c87390e860e8c2ff86ef0dda1af431d872d04322b7c0dc874114a2147231dc6ed0dde0aac39c8bdb04121a04341804110090efe1d780f1097e24b464d8451068e0d242f182f9157e14f42d98743145a2f545ed855f0e59033e07880390be217a430380cf0c761d1c55f8c9b0b660efc121853d05f118ee0078005001a187431486270e8a1edc1f38aa90ea501be0078005001a005c037863b0e26211c3148745127e1eda31dc03b0be600dc2f484630e7a033c04d809901222ad44b2862d15620f9a067c00f000a0034312862b0e8e2ad43db406f813200ec01b806f0e7a117c31d803b006e21b2037c00f00de318c0788005001a005c49682f905561a9c36b8243042a329438e84b30e8a24fc067842d0f2e05b43d7c18b09c91e5e39c88e90696064c36c8111022a006c33d40cf81e20be4108872d042a24b4155803b006a20ec228839f098212ec39b80cf16961d043bec0e115a11b5e399800f000a003400b806f18c61a9c3898445013224b419d85ff007600e41fa86d709b60f9c32c86630e8a2dec3a9c4b10e391b5e0078005001a12743a28b7b093e1c72353c92d01e20be415584bf0692138c22885e308562afc2db8a1886d703b4522406f8d4e1cf40078005001a005c0378747097e00d401b8c2086cf05240078005001a0bb4177833103a61c3c0dac49d01220014257894511fe0f9a037c035001e001401b800d168e048403781b50ea61c720dac0990122003c002800d02920c9c19a8331036a1d1460d870f095e0dac09cc49d178e0f9a037c035006e04840c28b470d4e1cf40078005001a005c04c809105d6074c36b871d036a2d4c41a82fb06ce1cb4425885304421d0438786a916ba1d142728aa90c72130409c858100dd1b5e01a80370dad1d4e0d287248daf04840d287328d4f026401d803710da117c31dc601089f122426e40cf86961b6436b867b0d4e036407480ce8487090c41184a5105e1d4c3cb863b089e25a4418444f905e090c411844f0fb206bc47588448ea7090c41184a70efa20bc667882f0c761f641218823127e25a43e2875310611e5e3ec87430eb2102c3cb896d0f5d18ee12188230c7633023fcc2fb197e0dcc16f83dc896b2cac58e84b48ec318a432b86590ec2258418d831905ca21f23b0c01105c621f418e444f8486208c31d8cc105da1d8406f844e865b183c196463b8486129441144b58256088437a42b986662e72121c7d904861e5c15c880b096a20bc4b68639127e2c7431b87af0b0216543e2860d19ca1bd4110877c896b12d441482430f2e0ae4176885305d61ebc0e985a916ba20c439087c517621fe41b483630c751fe661c829b07f233ca390c615197918ee25a88290572090c3cb88530f5e2d7441885a905d6074c31d87610e86188c5d889d1102a0dbc20582dd0e42048c08f87f9103611cc2b2806b005614d23fcc7a108f21fe2390c0fb0e761c8240ac5a906da06940d5829b0e76251225ac2430f2e0ae442543438c2a0d0a121c7d9096a20bc24e84af102a12cc1218829057218ec3b0874305f6213c3d782d90b4a21bc66a88310f8a185417582ed03a60d0c149833b04c2271c1b74243896a20bc24e84af102a168446d87f90832142415c863b0ec2246c0c287d905f622e401e83bd0706090c49348b9893a12bc40a88b911be249a45cc441025112d625a8845927e1f1225ac2b9096a25ac3d744b58fb20ae431d8761096a237c16c82fb0e86335a25acbc1057318ec3b08743096a20bc3ec833506520ccc3be87c50f5e069407982b902b60664247813d08161c8467283f7102a099c14881f90c761d8425a87d9105e0cd43be81a506521f1419987af0572056c2478ce507ee20542d188290b021e5c4228c74896b12bc3ec863b0ec212d467d814906620c9c3d787c5117233ca66bc29304be1cd44e3824913fa01841ee48b98b4a099c45c8cdf19aa22ec0088b0891770f9460685f90afe22ec2e78319013a23b2584c8b904ce16941f28007081a22ec1b1857f161230e266ac2670b4a0bec16c8c39052e00b40f989450e4206ac03082e5023e03445e54c45814e13aa45cc66306a226fc437486586a226fa25ac62319ae1f1425a83270ef918ee3ec863b10ca33f467b882e90cb0bb431dccd50fb222e433188310c7633f431f84b3095e12743be881506620c9c0c78b2f0ad21ebc3e2891b022213ac272886504ce1fe40738aad0972206c50c843108d60a7423085cf188922e63ec8743105e0cd419483330efa1f143d782b919ea16041fb849f102a15e42d18409117220a267accf50fb1335667c8cd50fb2337c67ac82f066a0ca4199877d19ea1f1266fc4af19bd33561fb8cd5102a33e4680882f066a127c3be4d0187ee) (q (ReplayFast.packedGroup 6 0x2a4605482f912220bc0ce840a8cbb0b7c32e489f8022098c0798c0c8ff310c42a785fc800b00143fc4891800a33a243cc00519c521ae0028ce090d3001464a4845800a2fc2420c005197520ee0028adc9063001462a482f800a32fa414c00514c1208e00289c6903700144cb4759800a1d62382c0050e0920560028ae08dab001436a47df800a1f7a405c00511e9102e002840a86f700141bd4381800a0e021f0c00507c12016002889e87c700141f1437f800a0dfa204c00508110f5e00283d6880f001420347e3800a27da1fec00507f91f6600288b087bb00141ee40a3800a028a3e2c1a911d51e5e1d08a64862f086c1d64029800a0fc41fb807b0276102c4e4829b1082097c18b83150052028a3bac46b08b91d4e06f8a808e8f1dd423145378a6e22ea3a2c53716110ade29b82b68487244c12147438a6e327a3a0ccc904851cf629b8cb48e7314dc51f43f387e6090a39bc86b04851cd64db82428e67294c121472f975a090a396cb5504851ca64c182428e133094121443d887a090a0e1c1c304851b5e434824287eb0fd412146bd930a090a31dc9ab04850916122824287ab0f541214605917e090a301c95d0485155e2ab82428bff2b7c12145cf96c2090a2e5cb5b0485172629b8af28b8f27bc12145c59472090a2b2c8ad04850e361c682428ac728cc12142bf857e090a2afc8dd0485157647182428ab722a4121421d843a090a2a6c54d0485086e10d8242874f0e9c12145598b92090a2aac5c50485154e2e382428a1f143c12145498a92090a2a8c5ff0485153e30182428a8f1574121450d8abe090a283c55b0485138629b873488fb14dc2e543e78ab2090a1d6c55304850eae2a8824286cf1554121424f8a9e090a0dac547048504e629b85ce819f143412140918a0e090a037c537075900e629b8562806f14dc1d540358a6e1592007c5370c0900361a8862919a5001603780390122003c002800d0e6600dc067871d006a0cd419882ef0e8a1c3c0e984a900fe23fc24c83e6819f129c01c409b86ea0dcc16c8300813310742ee40378e660014006800f00720bb404c8035806a00dc06f872908ee223a037c039000a003400787b700de0266253871c80df00e401a800f000a00dc00689230e5211dc09081af0e4900ee11680a9045d00e60078005001a00ec3a2803909661c7201cc09905da0bac01081d300761d144a4806f019e11b439e84790e6e003c002800d002e00e401a8739006e05245a9809b0e5e214c42781db0e5a1d0434182fb023e093c0c2855d106a090c41b839f18b21bea04dc00f000a00340da87b7156a1c4c30e866317ea04e204cc03b0e8a01bc06784790e6e003c002800d002e026c04c809109661c74193896506ce0f7e20c8b708077252403780cf08da1cf423c8737001e0014006801701360264048803b007200d439c84e1066a0ca4199871d12ca1c3c0d287e305f61cb459f87430c7611f41fa862b0a1a099c3a383df0636182432385ef137118ee01d8039001e001400684bf0e260fd423e44e1929201bc067846d0e7a11e439b8105001e00140068017013200e401a873905da0bac01084e10e3a06943f182fb0e5a2cfc42581d70e861d0447285070196031c17c8451044e12fc38985ff188e16cc4a744e185da0bac01081d3129201bc067846d0e7a11e439b800f000a003401c8b2b16a618e431b85e109c21c3c31d81d703720774396892b0e820bec16c88f70e8518ee17582ed00422cac5a986370c161ce4095884289c31ce462f447d893e11f21dfc2c112dd033e1df800f019e1cf4037846b0e6e0014006891b002d115e1608a24889f013447843bf801e318c1df810705de0bb40858005001a005c0c7871d0e66064c0c280cf0e7a01bc01d8739006e10c42358737089e119c301860104861d1c22b833b068e2c4c35e872c88af064c39c82f5182200941de83b909c22e8a227c0cf0e7a01bc2358737001e318c1df810705de042c0748005001a005c0c7871d0316064c0c28457089e0bd431d872d05ea06e439c86d70e822b4460886830dde0e9447e46d7807600e439c8adf04863044353c025126118ee39c81e50e11113e03780cf0e7a115c235800f05da0bbc0e98733000a003400b809b0132024419d82f3089e0a841a3833d0e26259425984d50e8a0ccc387863b115e17e435387410dae08c439646d7807600e416c8adf0526090c2c08abb10f11a9e17781d3007600e401a8513126e1cb416c8375049a193c2ac85628c77099c23ec4b107cd113e04c86a7089d0efe002800d001e005c631818f0e3a1ccc0c58193030a0bdc17c833b05560efc39b847d0e5a18ec08682ed0d4e1af60078005001a12cc3a283330e1e0b644f246a78e72190c25988e906521d1231dc00f000a003400b8c6305ee0be406782ab0e7a10c40c7871d0316064c04c803b0e7200dc08980e101b227fc10a87430c06119c227864309661a9c474447d8e72013466e43bf819e1cf4235806e819f003c002800d002e318c037844508fa0efc078863b08a2033c08a8193098203c449686bd05f1033e0078c63125a003c002800d002e318c078806f088a11f431d84510976130425c883b019e0efc38983af06761d4c3a183a30bfe1bac376865f0dc616cc36b872d17b6336236bc3af007600e439c855f15be15543a084f914a2) (ReplayFast.packedGroup 6 0x282a211c4190b762c6c13e85dc8807027450443ff87fe187c3118adb064e187c310883f0be20bac0e9863d0a650ffe30f80a08403005410043d180ee0f720e4c49103910f3e60c87da879716f416285dc811b108c0d8800681170e9c23783c281132a341ff87f10e66100c40783d1079e0f2c046808b011216042c78a890eaf141c04888c28dbf0e9c3ba44038f9e2a4c3dd875708062fd424c86de8eaf1eec30f87570c811eee54986668f4b05840ca479388f223ca39fc3590e7d1e3617d88f48cdf11cc412465d8356197226fc303114506ce26f81b2896f137c25b466d89be19b227bc4df0cdd109e26f8426884b137c21244dd89be137226dc4df09b5001e27b8006835b06b400341b18362001a0cfc19f000d06860d080068937126c00344998932001a24bc497000d06be0d7800688d311a4003447188e2001a237c46f000d11ee23d800689eb13d400344f189e2001a211c423000d13b6276800689df13bc00344d389a6001a267c4cf000d134626880068947128c00344ab8956001a254c4a9000d129e2538006895b12b400344f389e6001a23bc477000d129625280068ccb199400341a98352001a333c667000d11d623a8006880f02740498406880b1684461440388061014303861d0c8e204a3bcc5a707191b7e00a801300161b7a3b9c54f074e0d9a1ffc3ff0eaf160454643ff9526001c1ff878d0e662a343b9880708021e942cb87568ee7163c3abc4a5101d10060fd824287ff0ebc1ff8401152e1d5c1dd803d080610043bc88131526001c23b877308aa039c44787ce8ef3100c1ff8c6b094a138c00347738ffe10c426887e301ce0bdc19d8a6305821f3c0d7866506e91cce3998a93000d1cce3e78401080a1e4c3ab85450ef2204c39984fb0a0608443dd87a50f820bb406f84a70ee51f061998331101e12b43b947bb8f1a201c0468089080a0ffc13982d916ba203c2ee82d10d8e1ac43d5833506521dcc3e287ba8f570bb4175802103e11e4e20284010f260bec3d54793835e1de440986650f260d541b947ab8f1a08442a2479386e60cec47c878d0eb20de23bcc7330bc2295a399c401080a14fa25ac41109d510265fa85a5116d0ec61a08732806300c444940d1871e11e4446403191e20ec4515401783ce224c17780231151001e3d580d1096a0ca43e083350ef203cc3ea800718ee127c5f782670c56005c204807b052e0a442ba80310f26209c1a888af063217bc09d81550cbe0dbc1808c8309b51e4e06884b506521f0419a87790faa1e4c5c888208f271eac63b8bef04ce168c40a8409052512d6003879301a2200c4a987c11096208448c84b50ef124663d5891903fe252204cc2cf0131254e45380d092931eac48c807b122631da39fc6290e7d238e20482908ebb0a0c2044287850e102216dc89103361c14205834d06e10b4e16d82d30145001e06889490ef2001c55487c0800f238c3ea87ab05b21d7443c819d104606ac1b2825f06321eac12f87d501a225243bc833505b20bac0e9889d000e23b239fc1770e7e17bc32c475d81a225243ae877891c71f543d589490ef20b6406888e310f21d765bd875c91c703444a48779066a1f543d588e313fa29e43ae48e391c61f524a4c9490f821eac07987d505b22fbc00b81f900f60a441338c76929324fc06849198f5603cc5f780169227099c2d182988dfb0fac1c486fd084124162d983e691ef158448248f583563122479c38f16b2307c03748eb8a160e023d5c8eb0f55094617d825091d725c406848e381a20d444ed48dd812217f245cc96107cd20961d38cc28f1f11ac2ad40d1904a127406887ab104a1e3c3ae84b312521de23c7c0d10f5620943c787931172214a43fc21104fd1e3e3d5887f07061e3c41f888710411e3e43f87ab0f1e0e0c44388210b42090c0e988b905d5221e0f688868f1f1eac3c788b9866212cc3bc478f8faa21fc30f87ab0f1e10fc22082fb109e2084284828115da19843318b9911721f042fe8be7001e208c40d487f90fe1eaa46dc5a111b521fe48c84b310fd1e3e2d0878e824f0184093487f8ef20cc443f489788f232da43fc2eb109e074c49388208f1f213c41040d1904a034448c4745868e16fc4a982f48613045c089818d1271087e54788c5043203a452c40d18faa087c3c982d907b6187c2d284b3178e1de4330830904ce30e414b81d303f207cc3c7801700fe0c8417780d101be27ec3ae430989661de410f87930f8218542d2832705b2248c420875d03a60a4c12a8261104627f419d8308843f0894139889710de209c48c84b30ef2087c3a287c1102f0c9c420872105d91d16284861f178e12cc1f283db04ce15fc43f81ff03ee20543c78745081a0c843fc833b06c20d941ee89f9102e02d40a08b81125a047c3ae487f84ce12cc14c8c390e760b744a2421f89661de441081e710821f0410f82ee90830c9c175421f912e21bc41389190c3e12cc3bc80df0eba036c071882107ca0894133887f1436033c2bf85b30aa6087c61c82c108162c7c4a185dd02ba08240558a04843f2e2410f8c0d0bde17ec3c7884117ba110c2b3846d07520d9a44bc5a50b5a127444b48bf87ba0c7213fc2cb194d09e613f82790bb522ee4c5811e91731e3c5cc87c09163260417c478f85c61e3a456c25f014522a610882f911f205a44798bfb0542))) (q (q (ReplayFast.packedGroup 6 0x32724e3c0d9102526e60c084dc9277163c3988a6f169e291c55d8826919b168462848c798e6138a2a1caa312b6150c07a87749133158423a8898917b07ec49d8bb88df3033c2bf46cb83a6264a34dc92b1756140c33844c9835e11dc094445180c2264a223c48909b506b61f783ed076d067e0d6819f014510a621a837e875b143c10d8772839f1dcc4e9863a8133039c17c405d80ba0482044c3290ec50116022874901e2073c08a811905ee0d241a3808901b2038404c84290ece0bac17c8207067623143b584450c86114431e8681088e0ebc33d877b075206dc10a85470bfe0eb42f785e9119a0c6c200896088a302a405580490bba1dc42d986450b76143445e44478d02023c33d86cb037e14742c785930671073e08c80450e9203c417b8349068e022406c80e1013210a43b382eb05f223140868197015a02bc2ef85dd0b6619142dd856b08a222f4215850d0a8e1dc43bd83bd070a163c2c981cf0df510a63a482f91026011c08a80ad046502660228749023203c417b8349068e022407082f903a606e443a82e90dd2203c04c884b008e08443bd81150aba129405787710efe0ef430480cb8c6a0fbc1c54099823201143a480f105ee0be41a483470112038417481b901b219d435b82190ece074c04c8ae308ea315c3bd84a516f21dfa04cc4550c8a2c02022c119008a1d9c04c877f0eda032c0d7842906661da44fe833b07a20f72214c2fb035e032c46785970ed20b641b784770f1a0f72065c76b13820d0442f893513ba231c13b83428133046425240458992046423b80cb138e26e43b884a50efe182432480450c8e0d242f38429085a111c22482f910ae21c41dc4045808a08242f08119019613244e389b90ee2144c324869b01321f3a34dc6f90b0a2712022c119019613244e389b90ee2041417a82f906920d1c07a8cad0f9e1a0434d8be305de08bc02280e4938f08442a2854105f217842268646899316ec08c84c901951456308856c81971dec49b876d035e08943f0810508ee1c1410484a50efe18245fb802311ca032c28a44c98232129408c89b90ee21dfc304811912da1da426481d30946125c31b8a0f06260a244e044c99436041417789c50b6e16542e9822d0466082402580450992252447249b98122141c4618581094a27143bf4949885a03d4228467f8cfe0654272476f8ede1db2489c6ed0de921a616b8822823b004c00a8948823321a408e8347069212fc33f811891ef07f447b467f8cfe1392487c2ef185e0baa45ec20705e62bdc1d6486b812214ba08cc4bf0f4228b4646895b15e216dc08c4869823a12fc5b582f317192156033847902511fce01e87f28cff02bc27140898222022408944cb8cfe132a422c99305f11f660538802878f18bc1948335078e1f2401487808f2f03c407686810e661bb43cb467785ee0bd407486768ebb0b9445f814101450f4617b80e713f50c4641181288513099c2d1850912260a4c29982dd0f1100a6079802907b60f941338c070e2601ec43488e30b4616940e9882d199a20ca142c155108900a60148845050a0fdc45e87d907a2056a142c029108a0a2442a83dd050a243a144c31100520c64144875c805304fc01488bc8ebb1d74435815a805303cc09e80290e25243e079890f05360a4c03d82670e26313445e4409908e102432041e983d228824d2c04719551c165fd89a505f10d360c7891b0ffa11ac652881e86231f741ee8077069a1c141a7840b02b60c4409f89c9117909f62ee827d0bb126de2b088a093571d6416f813b117d267e0d787dc932f08b410383aa807f0b3c01f82329317165c2ed43378b2e0cda38fc3ff17651bf61ee831a8dc7029443b458b87e2001a290c207073a0f9a1dac1310367247416581e30b2606cc2ef85db04662aac2c585210832105400f85c307121b9c38f41318596078c2c981b31436177c1198a410a42106420a841f003e17841c486e3104904be0978131108506ce2c981e3059608cc29085df1692007c1da86fc817f02fc0d943d987b20f942d742c98a9e0e9c24542c38b762c0a0f0c1a10362028a0eac211009a113c62581d503c20b0c1648732930b06a41ba49838c02134432c498191220dc40d883dc8a0b0f4c421850518fd25ae24a84dc92cb128c24b88bc85e3037c178495d859e204a4a9c405093a004a4a4c145181a02745cb493b816a092236fc54f08621b7a49cc38912331b9437a4043873e106458b845308aa010c21684c10cf61a0247ac5b3049d02260538196802f022400b430981120c22479c08919dd23c60448b3e91d3022466248e78112294245bc08919451e9604487a49153022457548a381123172421c0891085223e0448aa090ef022460848578112309a424c08911cd20f60448b04832b02240ca46c581121b12347c0890d1d209e0448ba6904b02245c9482181122c1a409c0891079203e0448b24900f02245624803811223a23ffc08910911a5e04486968fe3022455941978112065a3eac08915091f3e0448a708f8b022443b43d381120f4a339c0890ce519fe044867e8de7022437946fb81121bea342c0890d091a5604486948d230224348408f8112023a37ac0890de91a0604486808f83022451147bb8112267a3bac08912751cce04489388c7b022442b44918a8e0ec2237ca55068a10641db83bd0096) (ReplayFast.packedGroup 6 0x22e20e7c31b063a25ac22d857b0445022e3cf86670cca1ec43d9808b039e141c5c887ac89df039c2ad40998132156a22dc54f08ba2ebc2fb85f307ce305c18d41cf8b7632242dd87830ac21eb42c78b9b06920d1c4fc408b8f3e19943d9808b0b76073c2778845073a13e429f41cf81161e7c33387b10cca1ecc22d81cf08be039c64380e70bd217bc3cf878317360cec1a0879d05f20c74103817910ce218e3ac825088b716ec05e839d08b626bc3c18b9b06820d241a3879d13f2247c2c087ad177602dc55e88ca908b022c3cf86670f6219943d984ef073a26bc2dd8b9b06920d1c4fc891f0b02230c3d644ef8116216c0e7c79f0cca1ecc33387b10c12292a045c79f0cce19941d3854f0f661ec430481cf09f217dc048845d0f5a13bc2c78b110115073e2e38863039d1f0610e82508237062c1a4811a8e7b11ec0d781288d7f063c48d4103886a10c408141d9842227cc5158b8f07421bac33b8675055e076417c803b0f2d183606e87c087ab12742b7417d892a03fe0be84da817b02f407f87b107aa0e3c257849d05d6233450981d3153d0f563cf80ff0f6212cc3b480bd05da037c3a682eb08f2074c3e882fb00ce05cc092875905c3039c42240ff817a0bac0e986390b02163c3d6838f0aba14cc29a888d0ac211ac23c87a90f062ba43a640bd81fe1ecc17085510d7e1ec417581d3127e18dc31c879d0c0e16042c787ad01221e9c2fe853307aa0b9405e42e18f461e7c07f87b30e7a199420c86bf0f622c7417086370c72246c27180270bc218342ca81630ed220e437981910d211cf635f87b10f462c7417582ed004203fc3d9879f0c6e24fc31c86070c1a1e742c785950df61bd41a8868d0dca0e2c1708105004e1da439e89e5130627dc46442e18d7e1ec43d186390b1e0bac17680210b2a2c7431b860d0dea1b941c5874d01be0b84253876885c30bb406c82eb00420b844988109009a2d4417c46bf8f4603fc3d9879f0966198c30e8769094a1afc39ec2ed01b6038c17584191236138c0c8818909721cf430087a911e21a6c0dc8217109219c239ec6590caa0cec2d982f511f2177410b86c48d7f12742578a13094a18743cf86630aa2155463486548adf153c4dc40ff92d21ec43cf80ff093a129425984af142604643b4861f0f520bb406f843108d61d342218bdd071e0bac3e8872105f61e34033879d02e6028c0928be701fa0b8c38740ff8f460bac17680ff0fa225a43d8879f094a12cc08c87690f52037c218874d08da2e8417d8a15025109760c881890d8903fe17681d312d21ec425287210f3a03fc24e88cc81ff04643d484310f4612cc39d8769093a12bc06f8b8514261d3425c846d0fc603fc07e814504b915b633a8a0488b310c41fac54f06b50b862c78b270c6909765f6870e840b15bc2b641c785f20bd40b486910d021afc33a870d04b907165ff8230823703b40b284c302dd02f61cc870e80af009c0e980570f5211ac218844315f60e0c1c782050e7a071c0e287f880af074c3a687b101e224b419d885f0f3a127c56784a70962284c02b878303a602dc66687ac816f07d44ed4069867624b2031c225004e24ec3a6402780d20bec3c189ab034a04140a484b3094e127c25887b11426009c09080e700ae1ea407f80e700ae1ea417b82f9127e081c10682110f3a153c315806310b60fd426e40638a9e0cec2b4839d074e11643d1894100c61ecc4e28349035a28a433f40638aaa197a02bc1190f66189417b82f90676081c10883f50aaa15441ce89de804f12c424f8a1309661ec425380690236009c53087a30752298a013c4b1093e284c25987b1034a018c02b893f0f3a2fb40ad80270e1d018e25987b11486273202bc43100d2046c258849f142612cc3d884a71356273405b806300ae1f8c387896b05c6291205bc62b0276028c5f382e3088600ac387406994b212cc0d289ab024603fc0738129094e127c2588a13016e242417b82f900d218ac19d820706de1d6405e87830d5e0b8410886010ab228041fa4a59834a26ac09180e70252281c05bc2f70676056c1b784b1016e29624d5c1a508f211dc23687a3075212cc24f84b10f62284c53184078f5204643d98625127e1e74203835106de0b044d584190bba17bc4634a6385f624fc3ce84078f5218ac3c1811911e21ecc1a8855107ea155460b865f080e136a530c1a508f212c402e88b500c60204259849f0f62284c49f879d07ba035c0cc862b0e1e25e41718be694b3009c040496b82fa25aa52bc18b0326144c317893b044a163c20c896f14a7176415186c492771eb43d887830fa224ea51acc150d721a02465c3350ed114f615688cb146a0ef41db80490a7a282a285c50b05c617f2528c0910b6214ca522c26d115d23d620c85d905460eec5a4822b009e1a1c04780f715cd148e2c085250a4623d42ec4a418aa2093a51fc51b154a13ec2e14a398972072a519cab1142528b6390885e944708b40b487ba8c17182c30686f49443006c010822e93f3176c4fc85d894131a8416782270d2215c407b82f8940b1f3c3ea443788c610dc26e49ff87fe23724dcc43108d626e24fdc3ef07da0ef24fcc0b10d8927de1cf87a893df0cd409589e49397198c4e549e5866a2cac1108b1d0de9276e0fe870e875b14341d649d38a1626da4dcc3a70ab626e442d49c9819e)) (q (ReplayFast.packedGroup 6 0x202c2fe42a5867a0bd41528306823b0474437434d88ea11e43b2834d0f01047631183510cc622cc3b089bf0bde213424e811c898312cc317832506621dac3bb8749023203c417b8781067621bc33189bf11b10a8e2ef82a30bb1083e2dd8419083e105422f84bf171a1934323820f0bc2178c308883d0a7e1bcc2608ad2897f16ec20c841f082a12fc26186970a0228a45658cae8e0f0eec5a183b682df0e9450586eb009627ec37940f98412031c083885701f20ef435080230ce905962618349155a0594675816e8d27187c2ba86408937126c34941f783ee0012380cbc90bf610d421983f71051143e00a800b00260df21c0c50f07011b361ff888283f707ec00246ad886632a43d346938d2612a4636469394f612b450742598a020962260c4c1168918ee1cf85e10bc62674495461388860e0c590459b97e62aea2adc6090b7e192415085dc8aaf106437987c50dd60e9462283ba8417140c1058b828a7b275c002453b8c520d4432b45158422217417c85030e65010e1cf8bd913d603c410a8217008513be37686808927246c3fa42b385f6124c411835305ae0dc2137c96104de0acc1d541bd8ef606f43bf858f0c1e137c31a41bd837a1dea249c37306f20d543ac41bd837a1e04331861d192e101e0028bc7014106f60de80450eee0d0451d8a870b660bd41038557061f10c420341bd8682011430a822509262e6446282f510f60d1452a8a87192e12f42db8889061e06f44428c4e892701143bb83410c2a279c08d88c505ea21ec54380e9040e16cc2db85570ee214f41c383850fdd120e4918a8a885724641c540af80920eec0578114839710ac2f3848303951216234885a88bf12f457e445b8f3212cc3b34437855e310a203c4691075100e3f882f48177048c05d8124876306240c88680869f1854356430b859a234a13cc1f513a5095e176827905dd073e08c875a838f16ec1d086ef0dda071c46085db0162105434283491041071e2c3859915962bf437a41bf883207b42c982ef148e32cc28e89030e8a177c1c2838709fe0b344128a290cea192c58680d90f4902f630a8325118a0c2c12b864b068a0bac066848503d619e205bc21d0491003620e85de800b0034259800480c7199c4c240579236009e6758194801b001405e879f0f62009c3a68b9f0f3a071c0318513001a0cec1a883dd125a0bd417b87b3014a03a4076860912b2192425e82ad0d0a1a4c2f385150a7606fc380400d801a1e8c3d88063038e02f45cf879d000a1e7c013874d0962127c2498a1300ae14241cc891b0316064c0e78783016e1c1c29985470b0225bc58a8b570d89073e00687a30f62071c20c84e3097200143cf80270e9a246c0c284b1093e284c05e8b9f0f3a124c1128a0d06020e741b9836f080e1abc20184310c02166a031c00d0f46071c20c87b1017a00143cf80270e9a1eb4031858f14ae25bc2ec894b05460dac08b80490d89071e253800480af18ac0028acf0e1e18ac1718c92800b1da4002800d0f46015c3d880bd094a12742578a131236053c0c48191001a1e8c3c184190f3e24dc17787ad03a62334493850910de0e0c29787b3076e00d408c8a1b141500163b480570f6200343d180bd0f3e0c9c3ce84a50832071c3a682fb1236061400286630f6604643d4843108da110c3f98128838f00343d180570f621afc2524057866a02f2006c1c70f62073c00687a9023202f43cf8b9f066a1da4013874d125a03c417c82ab00ae1eb42c782c392960dac08887d90225015e00687a90f3e071c3d880bd066a1da4013874d01e2073c08c87b3173e1e7431482c30f06321c02b855c858700343d481cf02321ecc0e387b1017a0cd43b48b9f0f3a1e7c1a889f1016e15844e987070e1d073e0e387b1017a129c46541c7801a1ea405e879f094a04643d986630c3a21bc2598bf50ed212741938a1310ca1e72006c46b0019022e43c88690009003600684b3017a00345cf879d038e02f43cf8b9f0f3a1ec419d83510f6618245cd8458801b10c405e8769001a17e42f78335064e1ec43ce84a5181e0b943878bdd0e9a037c0c78ac8801b1da405e800d064e1e72006c00d0c5a18ac519400d8ed2022c05e879f066a1ec43208bf5093a284c2ba857712fe00343fc833b04461eca045c0bd0f3e022c3d986630f62232c3cf808b0f66198c3d880bd06521e741a881c78862071c4e78afb0962284c3158acf063609b438741c785c60b9457d870e8117022c0e74179963e2fe451082cf038d022e045879d1732022c3ce8615069e153c1d888c50bee13ba045c64301161abc1ea82230b76190c04586af0c460c0c112834f0c5e11141d780bd0f3e0cec1a4834705861eb421b853f073a0e840bc86eb0dde12e436686850672107c61144378b7613e44fc8581118505e65d7845f06360c74433817909c2218a161c5bb0586247a1a7c08b088a0ebc0e782250ac214343d685bb09f620e4111891f06920b0e1d089f90dda160c2c888e71596184c52442238b762c2c17b893d0c99073e3c1822311f2073c43d88c50972039c31d41cf8c860e9c2a7808b0f3e1e740e7834f05ee039c21b863a84471e0c321808b0d5e0cec1a0879d0c46073c111831d12d60b0a111c5ef0bf6321c59889ae839f022c35786230a9e0e9c0e785f90bf60b8c5d7855b12d6039c17c8319040e) (ReplayFast.packedGroup 6 0x1d4405383b302ee1d8a1d9c60f0f95029e0ca80a7015a08c214ac211017223e419d82f9121a01042d983b30cb612e414a810b0462175427143b38172084417c80f101ce23e419f833b121a01042d983b309720f6c300865f0be6222c233846b006d0f6e3e98663103a16d44d2860f0d222a543798abb0ba2174c3f384ea876702e41088b8f11f20be44868041042226943f882950563042c5f1822e852b08444d284e9161a1754143ca690f2d09de05c821105f2243414382770ea10a1e05c8aa904220be4486828704ee1d8a143c287017223e419d80410b6605de30e866319a6196c1128301088e05dc1b942878172084417c8a8f121a1d9413bc18f01ba063c10889a512361e5a05cc8f90676084417c8a8f008216cc49f80b9050e09dc491876484ef0be454782770cb613442528294850f0a1c13b865b09a20664256829598fa1d8a143c809106502e649f821111f22a3c02085b304562404002833b035e0a1413b865b09a602e2142c8330cce102213bc6610cca1f6a11dc32b04ee1664097830c838b24d442f81e503ae0f6a0ccc74901e21dda05cc40b06e901ae035805183ae0baa020c041015601442388445020a084413f800513e6322c42e8b030a06134403587dd078e02e43338832817311c40d780b9106620ac30084d1130e001c2e483f114f6168c3128815130619541fe82b701820a5205cc8470d9a20b44c186010daa13441fe835306be195400380b9056e1ce414b415181a2025e1c782eb03a614cc59687e50b461c02028c0ab00a227cc108809704620b2c0cc808e812f02ac0208105042205442a280970bba0ecc0e286ff18a5054602880ab02a208ae25287da82a3010405581af00a227cc165808f058223e419d821106ea199c3328833135e321c2268b8c811f207440c87d302a20ffc333864080a302ac0208105042223e42a282f902d208ec14388e90d4a01441cf8571018e0a12028c8f904220be40b480970a8a010408280ab050e0b1c04786870456014451082ee850f025c2ed85dd0b2a0ecc21086ff0389025e1678096850b0ecc4d385dc847701040558211020a23e417c8169046223a4352823b0ae2031c1768335094e1dda11dc2110462066616388f905f205a41678681045e03d45f1406b85d60bb40f28782805701ac015888d13d104ce11d800481e712cc3bd40d794d208c433d8b410d0102ae10880d701560b2c63840ab90ba140c47c821105f205a402081050156074c11688e90d4a03cc2b880c705dd03ce0b480f5026502ae06b80cb10ba140c27c88f904220be40b485450082041407980f5026602ac116413385420b3c340867b1442079417740f3844a03cc15082cf0d0a1bbc1d083af083200d415885d88157217428085e111f2084417c81690a8a27cc0208105015603d407982a1059e08ac34281330dde1c5c1d084190bb227ec2cf413386522a543dd845f116d03ce4a785dd0742107c377868d038902ae0f2885d0a02140c2f285e111f2084417c81690a8a27cc020810517c619d435486a1015615c41948a95066a11343ba8133090d035e42e85010a06178410888f913e6010408282ed17f2288433a863705da2fe41758853015702ac1508a08819727cc065882b050a27cc3eb80cb105623e419d821105f2039c020822507da0a1c052803b03a60ca419a87d10f861dec07980d70e2a01ec0cc88ad11c50fb63eb829d0542208c118803d024211e44a787f6850f27cc065882b10ba140447c821105f205a42a28041020a1a1434a86ef0db60ca419a834b032a046422f83a1096a1f12065c9f30fae032c32189f30c5e23e4108885d0a020be40b48041020a198c13f80ab03ab0cec16082a10f760b3c1ba8681034a1dec19382208157253c11885db0bba02ac1f681c50b3e1c0c34440cb93e621742f08041105a04643238819097211b458140bf88da10c4300886d179200da020c0bf15d20102031c04d015a02c448a83bd14421a0c37482e90195010605f8211134a0104112806310ba0be41d7804d1896113c27c850101da075401a82c703a6001428a8025077a104c2988c3308fe1f12031c211134a2e3c42e854505f2140c14383a101da0b1c2774041817e1b241088063171e0be442e8545134a03c40768503050e0b1c34085150dda01041d086a7045d018e4f9882b0fae217410885450a0608445c782f901e20a1c10882f905ea0cec281866705820b1c167873300c60dd43bd818501b91b2605f8211171e217417c8545134a140c07880ed050e0b1c34087330dda01041d0822f004a0ef42eb8b14850f312c5348ad4817f02fc364428590ba178431b40bf817e1d8c1128301042223e4643833b01ce217427c85e10a0609fc54a800513ca1d2429b89350e9e1d4406b828501e61c9c1b7828713d114de51083db97f2239205fc9f30ebe1e743a783ff11f2084419d822506021d4405f8a3d07b60f942d0827f000a3014133840d0a6d02fe25286630e3e0dcc1b88c350e7e02fa3cec8f912020d04002876516ba1d423c1cbf915ad1da645b8a688d9327cc3af40ff91a203fc32f41c789f616ec48f883908be0e840e386ef0dda1b2447385d90bb6107c168416f88322504167816f0bbd1d365478649040e2412387cbc714791a5e34480510d222ff44a145e3859a0032136c26d181914fe38f8a3c867b))))) (q (q (q (ReplayFast.packedGroup 6 0x12d41c541418bee10cc21a81330e3a1b241fa83fd141d00ce4b8838f0eda00cc0fb8133137a123c2c089c50c661e04307876b05c62252019c62f071e1e5c235879d0eda00cc25b8489091e12340a08581138a18cc3c0860f0ed60d4442683190cbe0a2c15b855c82831d5c3bb838f0eda24fc3b5804506ba1e043b388950bf22eda019c62f071e1e5c235879d07ea0fe41c680330e3a05040fd876706bb0664643414187ea0e341c785330a8617c42fc85610ece1db449f876b12f60a6c18e8141081500ce0ff803307820d723cbc443111a1e5a3cec38f0c5e034456c8797886610d425b813307ea1b241eb4783840e084415380910a0e0eaa272c42915b112ee27584e507d612ec49c41438002039203cc2e506360c7412f81430282028c20682d300f20a6a2d1c1fb0efe0fb439d85a311b1187e30f8aae8eeb18a43168781141e0114558876988da1dda20ec4310f1d0ef620e83bc8ec30d44314866503c219643b0898e8c2f0d4433286168ec3134c20542bf84be0afa153c5510a9e1e04022877682f3079c27f820905ea070415381788e7f282c50681948b8b153c31185c503fa07d438e82e5087223722e2c5470122153c3948243070616842e2839d074e2f0c3b84491808a1ddc2a786150ece06f404884908e5b190c35747178082323c46b40ef99a21cc410486830dde01344a188fd059e0e9407788128e1f269439942db85022f742218b9507360a6a0f4c7b905b61dc2099c1f7026507660ec821103d11c2631c83db0c6d098613080a28a232f6c45442658a2209942bf4703955a29f2352c4130fd1187e20980a0852b187c3524005852a0012142c2850009025e04b8004805700ac00242738e1e001208ec273023909be139826e8dff22f400246f184e6294236dcbb9000900a601480048dab09cc5cf46cd93020012144c28900091b264f480048813102400242db85b6001235ec82f00091ab644f800485a70b4c002420184e60802200c40100091aa635e80048d4f1c2400246038c060012352cbc70009026e04d80048d1b224400246699322001230bc2730ec1182e65480048be7324400245d58cd2001202cc059000917465f280048b9331ec00245b1986600122d6cbcb000916ae5d880048b531cb400245a5987200122d1c6170009167e5668004872f09cc1cb45439022001229cc8ab00090d761ae80048a2b278c002450193aa001227cc9d100090ad613982b489df251c00244e996ba001223fc815000910362068004889f27f4002440b88160012226c95f0009112647f8004888f2274002407780ee001203ac07500090986130800485070a0c00242d585aa0012041c2730105099e133800484cb0994002442184e616c2209c5a500090ff62d1800485170a2c002407b80f60012131c26300090b6616c8004810309cc040427184e609c214cc29900090a5e14b800480fb01f4002407980f200121fac5ab00090fc62d6800485270a4c002429b853600121f6c5a9000907e60fc800483ff07fc00242dd85ba00121edc59d18ce182a1e3c33b0dc60f721d9c43108da0fd20cec2fb04921d640ce811e857b016c264426d857a11f2135c33305d62cac17681db10ea228c31c40bd868202f200ac6cd00090046259849d095e1294311826b00220b8c136801484d70bec218846d0f1a110c04e83dd04d6019c5ee812501fa0dea04ec2fb013a067440d426b88da1374051809d08621f8c07e88ed109a0c64600826b00160df2134c823035609a404581850cce0ac41d9891b0ff90ece14e8b2f095e127448d84eb02ca28642b48bb484bf097c00243ad89862862134c62305c609a437e42b18cc60aca14ac2fb05ea0be419d80e70cd227f40d5889d00b604920f9c2fb0a262ddc00281f305220a54103895506e107ce0e981f903e6224c2148870852b0bec289829109c218fc14942918492092c033803884ef0ab415782f4845f05b464041d5852200120e2c54f0cde0e9c033850d075a1bc44024177883e177405684e682a316ec02040d78c222a6205cc3c70fb9029e48688f906760cfc05c8177052a035c0a880a7020a01042d986630cb602fe25c867e814f02e40bb829501ae0544082821104ee029c0e288f1017e11b40ea40a7814e11e405f41c5838a1fea053c21105f203d447c81a5121a0cfc08280a701ce22d401e8231045e2f8c52f4277820a08440e2877e817f041410881d50c02041410882f901ce10c405f8b3309f6071441541d5838a20720a8c29501ae02e43b7861d0422243447c833f02ee0414053833b05f201042d981510972197c30087d3089220dc13b415181ae02e448688f9067e05dc082867e81af02e4554829502ee041410888f9067e2a3c486884103be0c9c0e981d703ce0014176806b17f223c406b882b0ff611e40a840d781ae1f5c3e68479071e1ab422140d7842223e419d80410b662d7433181d50cb612e406b429582ee041410880b9151e24fc41982950f0221040ef832703ce0014035882d11e223543fe850908f2025a14ac211151e24fc143c4b3106509de2da821111f20cfc17c890d04ee256c3b4854284ef16d429c844d0bce13a430c8a1882ef02e41088a8f02ee1d9417c8b8f11f2243402089a50fe209dc15884ea84ef08444d285d508320a1a0bbc277042202e447c833f0676243402085b3052a) (q (ReplayFast.packedGroup 6 0x1dec00f85e9054e2e9418d825f04ce015c46c80190ef60a9c27d8839020a1db40de82250b1e03343c086010eee066449682c316f9033600c877b008a2c6c0e340578eda00640de876b05b21dec27d8839044a12940f0877f00ae163c3c08b9b0b760d244fc401f820a219c00c877b019a007c42880ff894a1dfa00fc76d003206f43b5801f0f0201143bb843108d2118424a887d0946103200fc76d0cca1d0c00f40cd8eda00640de876b0ef603343c0862913961dfc2c7885101f203fc4a6836a81ff1db400c81bd0ed622bc133825f0ef618a44e5877f0b1e2aec11289f90b6603fc32f88d109b221f450780a3018a0fa405288f281f309dc2ed829f05420bd2066c10510ce1db400c81bd0ed608943bd8643008a046c4b587770862119c230839d08d6247c3b88419037e2f64050858f0efe188c21e40a18e8a1b142ef406388ee0bec0934033870628bc291401980321dfc050803300321dfc07c857b00c61dc41c788db124e1d9c0e982cb0f0608b2031c0f904aa1db400c877f07fe168425285690066018c09c876b10de1e043d083450c2a16ec248887b118a2a3c0b38209059611bc25e80cd0cf2296c444413980321dfc1ff80330ad21684031876d094a04743c087a10b7e16ec48d8b850eee058c25e85c50ece05bc39f40f980321dfc1ff85a10a1215a4019857f0b6603e4031877081f3142400c877f07fe16842bf85b311b61d5c020876680c71db425284190bb217742cc82cd058a1904331878108be28a45e98b0d02c21932019c0190efe0ffc3b6801507da13a4333878111b2055c25785090d9200cc3b3806308160b541b1815d02821dac19e81d305060bbc2bf813901f10cf600c877f07fe1db40ab84af07da236428486c9002a018c1b181410ed600cc3b384e90f02199c49385b107060e3c3b880350f4211ba0a0c4f9081a1c72031c0330ece00643bf83ed07fe236428486c9095e055c28a871d0852018c3b582e5081a17f44bd82a680c7018c0e9876d00321dfc1f680330ece13a43c080150cce0d14177815101f31d5c3b887a11236106446280f9151d018e3b680190efe0fb446c80330ece13a43c080150cce249c144829b0b620e3c3b58789006a1dc41a28a55014a1e8439f891a806700643bf876d11b214242748781002a199c1f6822503f60b642d186690802236c14d876b0b761dc43c4834514aa106405286c50bb900660a080330032229c3b540198eda25c416c81fb0282006403185810526097c0f0805712d21e0202bc665131d00ce4b8803300321db43b38151127e1e043b5866500ae018a0a0c62f0282137c3b5414192e200cc00c876d00c61604318814100ae07ec16c88790526097c0f0898f01361e04145c33b1735015e2c0876d0ece084402081510b66174c3c0853b045a17ac0e98057006a14ba0a0c0630b0200cc4b880190eda19943c08b9b14920cec25c876d02a201143b3877703f60b6421884690526097c0f0844f113200dc3f1848510ce2132031c03312e200643b680630cca1e043048b9b0b7629242ed816d054205444fc406380c627143c04063806625c400c876d0c520d444c1877700ae1dc4571897d0e9206bc2278b1512161d9a02bc38f08ea0504221403380661e044d882b900ae018c2fd8433086a050435687bc80c700cc3c0860901220a9c28585fd05ca1c744cc86c880af00644d8862b0c5a128c5074033854e00643b689b1003f199430b86290b961d8200cc5130eda25c40198771051626c414480190ece0b6403183f5141e10cc316801f00ae0a9c354809107320cf200fc0330ee225c40318581083217642d9896f05161db44d8828907ea283c55d80190ece144c1a889770eee0ea400f85470122290200fc4190bb20a8c2da809f162e007c5a4842b0d8a278425a406392e21db44d880190ece0b6414580330ee218bc28983c108020a6c14982b700ae18a41a880790e3a0fe425b8489179e197a02bc4190c5e1db43c086af0c1223042cd8a490b76156c43c8a950b0a177451487490dea064c05486e517160e2c498401980c600cc3b8828b12e21db44d882890b020fd450784190bb216cc00c8b1b0f020d444bb88f10eed00664b8858100661dc44b782cf08320a8c4d8828b0eda0a241fa8a0f0c5a10cc18182a7012217f4405801900ae1d240268a0d0faa2a6c50581190f75015e082805680c700cc3b889710a26018c3b589c1126a183c42f89dd165601440108a950b0a10641e988430a0a1b0c0648bd104b60c32031c28b00661dc44b8876d00c60f04082848d0e3a10a406282e5071a0d740f281d711e2084456b448d8d920e64048888d11e21da21e0c9bd04c60b8c62d86fd05ba0a4a031c303051600cc3b8874900c60364074890680c701342898cd115360f045f181d70db2123411882f505f20a841a587330c12018a246c2111026024453b8ba8878328944ae8a66851725c43b681d303f607fc0fb87670e3a10a4062885f0ed60b94145833b06a20f744bd8781014a25641ae82f509861d2466888128517074c4b881fb0ece07dc0ff871d10be1dac172842905160e3642f876b06ba084464388f902a2288a1aec2a7012227243ba85fc851700cc3b881d312e207ec3b381f703fe1c743b680c50a261d245128a67009a0b0417780e10602082454d836f10ea204c0c286e91752) (ReplayFast.packedGroup 6 0x10c42358bc8837b0e3c24b8132835304643c8419d8952126453a8c410c8106661178cec82f3281c190831902fe2b1a08bc2d906f103fe21b816d13f102e62538312805305c44274011805200442528832802302e401480110eca0bb404bc0df026100a601482ed017220cc0b880110eca00a417680b910660bbc0e980970f3603fc00c89230f921f7416c85a511a90076177818f022e00743a980e903ba19d435f868909d6107c029411d8c7a044a07fc02901fe0bb2014c0110eca037c00c811d05d205e4419826b0fba00a445387c882f300443b2816381be05ba08ec0110eca037c08e8018812f00443b28139012e03640748ae505dd04e60eb820905de2a4417c409780221d9466886830dde025c0c7891701be2dec652860d0ffa0e84419881f195e0f5208ec2eb01ff02e41434097803212cc3ee811d1065015e38d86810b86266a008c097106600443cd80ff105a015c0b8884a80af00443cd80ff105a212c008879b01fe20b404b8833081219840b781e7148e1c5c1778327029e038c06d817912361a0c3fe86ef00ae0e8c40f895b106e210a07fc097106604e407f817109660fb400c88d5095e12743ee83270f920a24133847f081a0cec1b2836106c60f7414780b5052d04e6008879b10a6025c41983ed02721ff423c838f01a2167c36481618852110a09cc097106600443cd87dd11aa12cc00c82eb0442074c142828912361f240c48191121a1a0204bc0110f3602e4425882d10a604e43fe847901a2025a09cc0110f3602e417682eb03ae0794425810513de2c7400c8537044e08a42538b2b12de24c42ca842a802305840cc8163106602e400882eb03a6280c09c80b90c6e183c4b28ac30f9104e60b0883301720bac09c866b05f606740cc816305da048c07382f90372004415e8021044a1c4c31b80c50ce20f6c31c419d82c220cc0088b7f026104e60b0813910650666008847682cf0e3c44b843515b1058e008899e82c31294008c163105a05844198167096600641988b5305da0bac07181d303b6339c33d86750ffa106400887c9025a177c2cc85870dea186411d412d858a0b3413a87f10d2204b4183401182c620b40b3816110661f74259801906620bac0e98ce70ffa0bb40718b5303b61a0c374867b0e360bec134801105820dbc19d89ed07b9004620c85df0bba16642c382770b860e2c008809f103d059e0b1882d02c220cc3ee85a907da07ec25982fb05b20a6c149873b09c21bfc4a2416382c220cc0b1816702e30cc40b7416782c220cc0b3816f896600620b3c1611066058c3ee82d905f60c9c3e481670ffa09a420c836f16e20cec1ee82ef05ea0184365416782c220cc3ee82d908f207cc03382d905f61434128821d0621058e42787dd05f60b6417682eb03a607bc0ee816302ce0d3403382e10249059e17682eb03de07740b1801905b21ff45a986750d6e059c19d8a15089d059e17581dd03a60bec289822505ee0bd40738207033a0a4401e82191262146407c4163820a05242ea88e50676031c17b41618c5e1abc09cc7dd05f602e431c893f0b2e1af43e44131894e0062093c6750d2d047600c896d005224fc3e440ff8e3e2352039c2cb03be01ca077c4ad003103360d48018808b1d8c496881c803f13f40f38840803300643bd876d003e1d9c0228c9712da1dac3bf811d02621e0202bc6df091215ba022c0190ef6007c3f08057019a1db40938749003e1d9c00c877b0fc21c5c3c080450eee12941ea877101de299a066c01f0ece00643bd87e10e2e0a9c09c8781008a1ddc218846d17221dfc252849d13722e5400c877b02721e045c8877f01fe1dac46c861f0eda03340a0c3690b4904e600f80190ef61f8407f876b00ae1db4331861e81ff007c3b380190ef6212c3b684df01fe1e04093c61d0cc6101a07fc01f0ece00643bd87e10e2e011430a834107661dda066c76d0d7a0334317828d0cc61e0446c80450b4a11243bb82dd0f122db2066c01f00321dec3f08057999a1dfa00fc0190ef61db40de876b003e1d2417d80570efe214416c86bd00c6113c0d788230d5e097c31488af063213e42f782e510fa1c7432f805b03f20aec124406386760d441ee836505ee1abc073806280af1db400f8749003206f43b582b10f0201140088776803f00643bd877d0eda00640de876b003e0cec1a881270f0201141e38777054e10c4234835b0c1203fa00fc105019a007c02b4127820a03343b68019037a1dac112877b06760d441ee8781014a011408d80d718520f1c17a82f70eee039c07484310f1e1dc420c80a10b221f141098842819b1db400c81bd0ed61dec4278ba506661dfc08e84a50f0213040df83d50ee1015e3b68019037a1dac3bd8319109a097c02b84a50ec21dfc5c8878080af1db400c81bd0ed60c6402b85f504ce2134112877b11b216242c78abb01f2271463a86390f020ba41b589f91432231a02bc76d003206f43b5877b112a0c743c0862317221dfa017c5b70aad007e082876d003206f43b5877b003e17ec17282e3062a1c7402b84a50efe214416c81f9052607541ec802f028a110c0b884f306e9015e3b68019037a1dac3bd8057174a2144427877f098204741ea8781037e1dc202bc76d003206f43b582e305ca1c7418a82d903f20a4c0ea83fb091e283c2d284b6803f1db400c81bd0ed6))) (q (q (ReplayFast.packedGroup 6 0xdfc2a0856104a10dfe04887990ff615843b9881d0ec602442b087570aba0e3c13c88e10d52074c395892d05d60cec19883250f8e0fdc172813d16be0c7204cc7990ff6026440e821d040e14f410389eb0ec50266415846b0122086c1bf820701310dfe21c88f706fd15063ed84c980ce0bec39e425181221dcc40e8067099204643ed840505f6208c12887410eb22d342e7453d80ce1f6c17d882311611326048821d0ee6207408c8405088e1b5a239c7c1104502fe08282c105b20b5c3ac882302ba0dcc42a872d07b609a42d98277083604ec42680bf0021106e11c833101b6038c17581db0cf60ee6036868082130bec08481a507720dcc208c72d02610ee617d833b05ee039c0918477023211b440e410982121fec17782fb1082036c5bb80e30f8e0b6435e853d029e04645b88b2f103a104444782ad88da21ca084c2fb00ce1cf408c881d08e604a40d2884116ee1f1c39686bc820320ac08482eb0fb607b416c81d30ff60bb4156876301be1c843e38131023220742358bdf073607541338100873701dc03d83dd09f21cac172813d117d0ab63fd82250fb633c417d80670a1a132408c81c682130bac1cd8541088a20ac0f783af08361d8c59181dd0d061bbc1d2867505da037c0988bd902361f3c40782f505ee30a415681090c920ee430888268a830ebc1cd841b0ec620ac112881d16460bac49680f10efa07741a382f9000632c220dc82b0fb60bec176884f05d60b640e987210f8e1af420d881d023214f60d7806306dd106e16c82fb086211b43c6809d0146270c05b439b875e20ac3ed82ed109e0bac0e987210f8e106c3b18921103a10c4236878d013a028c2e8839b0885106e41582eb03ba0bb427d8bbf16461c3433e867508362074496839f01e202bc3e7441b81be14f43e781310326106c275453d888a13ec5df88770092025c6148ba9070a1a3a29dc3eb12710e06256853a839310c45ee84b30dbe0db42a7880b0702072229dc4af155e12742098a1c85930b24259452385521e1a28cc17307d21282242c17307d2121228ac405093513ce0208a4e89d301043cc44df86aa0d4c05144dd87f60fe44ca44d9880a17c41fd83f90a1e093a259c41d09661b7a26bc3a51191134e17d81a506f1051e00c829b1712051a1ecc3850f890c1e218846907d205cc1ec87e2858f12e40738604855f008c00d8930855313540b78c1309a6088426a82ed01220ffc3f485a10eae1f3448d806d0312052c34082c7129e16cc55582af055215fc0ef830704ce1ed226ac7db13de1dba269c4a509a31f6c4f78130899f16042cb81fb0a5d065e10b81968793027c3e943c38af20a6a032c3c90786019421344c184c60e3409f8320853f0a7c2ee417d82fa004225bc6bf02dd11261cd84488303107436f8181093a12a225ac6a50c81118e23184b3830212a2136c13d0b59056e067848f09420f9c0b983a882931284136849e81070524041407f829201fa0a2c149028900660ad8018895712ac00c419b8336006203bc077003105660ac801880f701ec00c41a7834e00620d1c1a3003106960d2801880fb01f400c44b18962006209fc13f003105560aa8018827704ec00c415382a6006209ec13d003112b6321866c801f190c00744a98c861372253c6430b99004632f801089431954008449f8cb2004224dc6570021126632d8010892b134c00844918cca0042247c5550021123626b801086af0d5c008435986b200421aac35500210d4e1a9801088df1354008446189b20042223c55900210d461a88010887b194c008443b8ca2004221bc64f002110263318010880b154400843fb8c4e00421fcc62500210fa6300801087b718a400843d988d621821eac3330e110cae39f81968477161c11d412d865604b21e0c34718050ece16c86fe874707dc1e04073866201ca1d0c6090c910e5e316843a838b18ac0e2438d85c61ab202ec47900b901d6284840480b301d402c434d8a120d321b6c54f0cdd059e068816683e30bac31c81d303e10d2e13383188567133c00842b181c6036c421428f8a0615020f8c58110d5071613386f882e71344008412588f20712081c7c3064a0b62064c001019226b400c40c98002069431788cf0b2e113c1c682c500c61f0a000c2fb044a041400882b1056620ac33281030292069442a87f705da0bac5958021163a04ac1e9867308561acc36e86870d3224c4072803d009e0004064828f010e02140f88b3b0695040e158882b0032040c55487c282070ac441582b30cca00641a881030fee246c1768b53030a038c384844e8207006415982b1105611e403382fb10aa1e34092817306da208c08182eb1942097c5ee81d3088d0e4e4988419025a0e2c2cc85de871b0bec08b43638696200c36c8be300750d7605a811e86b72f9c3ae434d87fa1b2219ecc170afd02ee07e80ba862f046440e431389420062142c28500310c4624f801885c317b42fb86150e990b161948a2d12690b0e12f81e101350af62818afe854f0e4c29e42a18e5e0c5c2a783a8851b06bc4c6428985822cf2143c17105d509d617d82d706dd09a62ee898b04e902ae0b280ab04d2191447c42858292126a141c333119d09d620c87fa84d319fc5f585c10bc210dc326425585a607e40ea4249872e213c3eb42278ede1e1a109c1f90ba107ce1968784837f) (ReplayFast.packedGroup 6 0x262a003c007033a0d441428000800f0004428819d092203741a8835509be078c159847d03621d64000858f000e13c403b80c30956090414d81d50af216ba003c007081e18cc2ec860701910ace3ac828d067600042c7832f056618ca197c9dd0e9d0ace30789b481d706c423b80ea83c7067426f849101ba11f40ce83510002078c142c32f09f9078e000819d01ba10ec21e82b309be06c41aa875906a2214403b84ed0956030c12083c305cd078624883db093e17bc2ad414589220f6c161831b06320b940a240eb85f6312206ec19d050a0b6c075800101ba1e6424884db093216cc274840508aa111c165849f03c232141fd87fb14f611d42c540eb81ba0a1416d8799000212e40b9881d03c60b2c2c986f7190a14742f280ea81bb0a1416d87990002067424880dd09b612642d984e9080a1154223849f03c217c41fd837514f60b04205815d1506162c16d8799050a101426e80f113d6081c10483ef073a0d9c23a856689bb11a440e44db86761196496881d05ee039c18340dd8f32041424884b9092a05cc205881d01e20bdc4a4833b089a0dd42328be9030a1f1c06e88a888cb124418086cc889b03341ba4285889a119414284cd96ee0002142c001033a1e6424884cd123a115414244cd86a2120648087c688cb0d14226c19d0922000416d8799037606bc098844d06ea102c24a84990b66128c24b804114f6115620283f9091e126a229c3fb07f229ea16dc2db026111361a8801e885b12441a8809a87df114c22a8481085a13321c5c5b30021091e12383f7014506762528001033a21443ed435f90721f121a2c851000106761a2819c86970acc24f434580020d0e317858f017218e216dc33516fa000212acb2b0561084e2098a4e837712943b140eb91ae29bc075413b82761f6a0cec7db0cc206720adc40507f2056a081c3db020504ee3c380e18002032e0f38ccc819316cc28c40018196000441580c916f61d7a064c0e1000220ac3eb80cb066a0322070c795000220ac4f780cb800220ac06580e104d61d7a09ac0cd09220d441b940e18fae038406540f3867627b426f40e1800220ac199896d01921e52065c0cb01c204c4000872c81970384000882b01960b143e140cb8fae032c0d3819b0146102c0d283dd04be0dc418c813d02a60c04109844d0e29032e000882b01c2032c23287c2819703843eb800110561a3406583dd06be0c44258899500ee099c66d829681c31f5c16d8001105604ec0d28365034e066c3af80a301e61f0c3078329126a217c54a8b2b16462c7407088430df606ec35581348277000441583430fae12c426e813106a213e4188840d132a1c54133807b06320c6c09d85ef0bf6102c12a836f052e0754180857510620044221846d09b50b6e000882b05b60d0e49f87c285b71f5c1a880cb02ab069c0cd80a301e7097c0aa831881971f5c1ba83110962102c4ca813b069500b624f8375092a102a000c7d70002102433380f3005a0cc453c875f02322064429879505f610c4236859505d500b601680f314f20c9c3e180cb095e0b6406f82ef03a616942d640cb8002199c079802d031e102459788370f2a037c09c80ca805b000433384090ebe0d0c3ca8119103200b43e18b99024a10c4236883a805b000420486670ebe0d0c3ca811910320b64079843108da12bc0168603024a153c3fb863f170a0b6c25c89870e2900b616c85bb04460cec1a48347089e27e40d588230b02097c0164343800203cc333840907161f0c193834514aa2104176822106861a0420f8191059e177432284e68717000420480f30cce04640a88a1b103212bc0e487f70832066424e863f00da26543428a0b038a1ba41db87070b660fbc2ec432b944e1a143748907126624543ff838b06560fbc58d44c18aee15d42e3410385c61302000c5c1094a00042df816f14f21d7c04587c3023220642d185b88003040c000875f07e329e40b741038ade040c19883f08207211c0b884068003170400085c101161f0c19381028b8b0d4424d45c18f2a16e442985bf82e216e62b783f188260fc42d6c49d1329168e17d8105088a11b421888410b2b0bb40e9802103b6036c33a8ba1013a1a843ac89930ae1040e045810309a515be576856f095e26522b7c6210c81032e0c780dd122a289c0888bc506d61fdc07380e9103216e4065841c8ab70f6c24c831b093e0adc202455986a20c6a2aac1a701450b561b8837305aa078223ec1b115dd0d6616f84de848f0f6c1ac824687ef0f6c1ab83f6848f04ec18e402d852e0a4c016807e847f12440d7806109be0ddc3ac82d7048e08fc24a84990e7211f45dd855187f2127a0ecc0f1103a10c407387fb03b21e3a2a0c0f101ce0bcc10886770dd6207420e83a512821fea29ec843025e186459b4503892a1d6221cc173093d0f0e1e181d48727101424783f9067a0f9a1bfc091080a21ac210848f07f2093c28c83a8854b1f6c3fd82250d7e1d8c1bf87c710820c9c1768b53055e0a9464b81db0d06255c33d86750dd21a1c48d83930322013a152c32705da0abc5a9891b031206440a582a510921a0433886a30a060854495857086ff0dfc3fd43f784be0c6a1bfc41906fe08e419883cb055e036c17583b183b619ec1d8891a86ff0bec16c86bd0e5a0d4450a836e84a326dc28488d881331e643fd882b0132)) (q (ReplayFast.packedGroup 6 0x13ac1d2810b0775031e3cc87fb0a1a04a40724053822e00040118763000e1df401280030f320b6427d883900a60ebc0218039103a10c406381d303ba045406c82e901da1c3459c8195101e04761178b0c822b051c0c98733022630f417c40c787d20ebc01b841909f620e43be82ef01b2021417c82150cf60654275408581ce041c497405389f620e43be80c703ba047406c870d0cea1a240768195026e04540428052832b064c0c581f903a103b60768107026d04760a381930e660472063c77d05d6235c44980c70b220ce41c486e70da505762c080f882af041c27541378efa07740a382e9026e203a0a3c1110e6604de20f84ea818f1df417588d711260bbc0e08591006303645b44023822e009400180f30f32000401881e7020a001c17787170046159c3fd82af01ee031c072c2f9040e2364067c405019e123c1d540c785e6031c0b4822d01ca23a434e40f785ea04dc17b402381e61e640f3871705de069425884790e0a05741038209041a051c40e802311b200fe20283f9019e123c1f38011073a31e2011c1e7020a039c06380f70242239401e8023007e250c5a781950bae13aa0a3c4050dbe0e9c21b846f07ce033c53d40318002045c012800301e61e640f381a5020a00c417781ab06760bd417b8209018e23940ab80231996051a0d5c45511b1057619d835506a60bdc4bc89a28063079c08280178062005a08bc003004a001c0008409108e101c08b827301be24dc00e41178006009420488470c82160420380070002045c10981e7003e0bbc46b835101c6036c202815c83430c9c27e8351089e208c22382be82bb0684411815c822f0bec204811709de06ac26f40f3834a0bec079844e84930cec37184de82ef0b64269415d8936127c1ba85b309720b042058177163e05744094147800600941a8835509be102c03b81468253039c078841d103902de2368b95174202740948759016e208a0d9c50d10aa208c16b847282eb066c2aa4003899a00040d98002828b0f6c2e240038492051400081ed02ea001c42885930ec60bbc3be851d0616036427f80f900061ccc35d821905f1092601281a5028a0004003884f10a21b543cc87c705f60d4405fc0bf06dd081626f819b06e507e63f8887683c70dc41bc81a709bd074640182f6839724a43aa413d87d2211c20482df0eb2137c09e417f834a0bec204837306b2134a0bacba5000104f6230849e823f05fc0ba811e823b0dac08e4025800204f40148024827b0924012413b87b604f42fe831d06420d5c2be8270824b0fa403d81f905320a6c2bd82d308c21282060c3e300cf0b941364025800e019c0008025027605bc112801d81be0072033c0250276001c000875103c6049410284fb044a20e403387b5064e21045a981ef03ba1c3436381d10a3603045b484150bbe01b416840c189f6072c57a85b5104d019e27d8839088a01bc423862f060612bc12d87cd08f2019c06085830b221fa40368267165205e461040c189f6235c28d81d307060f1424e84270182169450e425b89f6072c04f8af512562efc1c285b5042a0f4c403861b0bcd081611280ad0f6a0c9c1758b5303de077438680030e361aec0e880f9025e086417c82f501ee1fc44fc8191185a28fa0e8c5830b22145c4738807179904be20c80f90bbe176410c88f50b860be42258204824b1d440f1813b004a00043e983e9086211b409284fb10722ccc10a83050f6a0c9c42082ed03de036c221870d0fd20e0c36085690a36096c2c888e7025e0742182c001027611b42188025060a07e45ee844308921fa2182c84708da10c4221849d0fd20e0c1c688930e4a074c3f582d30b4904963a887d308da10c411281250f9a02b43da832710822d4c0f781dd0d06255c22186ef0d0e0e0c26b40ad815a1fa20f1c16f0049074630c830c838313ec0ee821503820c1417a40ad88260aca02cc29b052601dc03d84e103a1009600380010fb604ec02c80ad044a163c55d8b2118ea1624012893903c610540c9818b14a6177a056c0070002163c20c82a30832163c55d84eb164216240c9818b07b101663ed8b7f0b1e1d444ee87b500b21f344b7891b015a009e07c802680b3040c23c86130bf610a4123839100b104ee09d8786842712bc320849d04250aa606f8936827704ec142c3b5000104ee142813b0002001c154858103ce1fa400f87170567123c0e242a983ce235c17782a9029e036c071891b14de30b45a7428582de04ea02bc70300ad078e55d84eb0b1214ec59041a3820611e40d185fb05ca2f7438841a3834626ec12341a38346091a0f0c4d50f0d06862238514833b12440f0850308990516014800081bb214c5274007894a00040ce814503c6001c5bb8491019a0dca003c1e3028a067406e800709220b6422686cd06ee06bc0d041e3828a067406e849108fa137a0d0c4830ec505160038001033a03740d081e316ee00040ce80dd000e0bec3b181a103c60514241424187d210e20f1c4910362078c3ac8495109e078436a87c683c7124422641b185b211320d0c19d0676001c06e82fb08ca1d8a003c00701ba067400081b103420a12064c49101920dda0d0c491034221440f140c9858203220f1c2d90d9906860d882fb10a205161ed84910586026c18d81a10bde0d2c0a241b18922113416082d901931d6424a84990b66) (ReplayFast.packedGroup 6 0x2362073c00109f600c40018341118a331c0e08c29028d0386017800102ae000c018877d02322074218854f01c21f1c30a8341150e2a3c462887b026e30a413b80e701d212e43fd821f08ce13fc0dc839d0a3a10bc0d6812881c300a43cc82d9000600c408d8119103a012446c80e104ce1fec20c891b052e064c2c080a0825315ac37a40058336069c20583dd0146097c002829681ff066c205402f82de00bc0a6876301fe053401781290ec505360178003005200c40d2814d023203fc3cc881d05f6113c236833b135105360178017000104a657c8000805f05bc01740d78062106400083bb12620e941c28912805f035c3b18003006204643ad80e10eaa000c30480310002163c20c859b01f22a540cc802f0bb1038601881130005035e06b80290062000c0ab845b0e5a05da06bc0d701c21d8a093c4b1062226ca06bc0d7000200c40018029034a038440e846d0862153c089883b0ff60434425870502ca0e7419c820d12821a54368410f88f211b43fa40d780620464001404980fa0122058c2fb05b2113c19d83dd08a20bd201cc00103ba000c38686751086239c2db80d71342176405887ce80630b6c1158131006200045b1810f094a0ebc0018031000200e40d78477020a079c175815105de038c06d814d0e0a0824341867b0cea1ba409483890b220fac28e85df0bc20b3c09387cf045e192a094c0010006079c5a7851f11ce17842f284870972131436f881c821f00e401882250ace000c00081af08ee079c5b184a50ff60544177884b01c6036c0a68705040e082433d810f070622345968367183e0ea2087c0030002079c5a7851f11ce17842f28487098e204c42b83bc81db18ac1c6400d859e0032022c7fb009a286c184403985b606ec098803105520002018c031094a0b6c3cc4031807200c42648001068613241154031800201142c7862f000600c405c88ce808b08ac018c00102aa00c201ec9c5000500c601c8031000611d425287c706822e6430a8459008900c60dd8001000600e423a83af005212943be803d09f616ec48f89f510720f1c1ce821500c60d244fc85810b2203b40e9889300620bba076c4a505b211d4149826305862f7c03c872b00be0e4427a83c480c724b4111881c807b000c0008039094a00a416c850d02520bdc1a4834702620be4103877d01be0bbc0e981dd049a03b401e818d021d00e601c82db045500e601c80010262018c2c78b670005018e00081af00520b640ca8327089e0a3427e866700c500e60ab822b0376068401c813080932d7c1cd4039800200a416c80df094a125c25187fb007229ec17782670efa074c0ee829302ba061c184804901d900e60018001007227d410384fb01be1fec5df8217042a0bbc18481d31875068600184a50211065600184a50201055e00081559722000a07fc0010006163c304802909f616ec5cd80ff14910436245810b88c61172014c345005104263e38341061e0112076c6910d0219d435c8219171d00a601480ed000207b42c98003110e0e1420c82a30616291c46b811905de2ddc0cc8a2914162c341dd810d004d00a601480ed80022ddc0984029850a000407680290ff503b60768003023200042c981ed11ae213c19281710f3220743e381090215054e2e384c10ee60aec253414781d2307209fc46d10e104de1d3834110f6231417082c6825f0de41b881a707b9045e1d381c2822b04e4668856c82270c44259410b8862153c1d3846b09660ad43a340ed800200a43ed40e58de61f3a065c9330f71001e1f483fb08de127a002c1530631000e0008007000a000c2c7831f01f21df463a81dd019608bc3d740cb9572031e39981d0804b078c16e82050815008e2ec84890715000e00080050196000a00bc1e7002d000e002800116fe00140018025000e000401180c70e960b6401f831f0e9d00fe1a8803f06dd031e2c7831f034a031c3c2835103460dbc1df878a818f0694227885509be12c421280770cb9008e002802500060004011874b05b224fc3a783db06a2040c2c7803f0962031c1728c750e4e074c03d8019062a0752063c31d063604fc13389b2807f0d440aa4023800a000c012800105f6069425887ed13ba1e141a8810300460da41888b15149e1034133871100f61402011c35106ea0b0416e85db048e16cc2f78144803b137c1b94005800600940038001022e008c00282a90ec6007c1ed835109f2079c52382ef10961c5c07180db029e246c3fd801d103a20d425d8837111d0076218836d17ba1caa002c0230002001c00e80250006045c3cc82d9004600040038763007e074c0f781dd000a031c3fd841901ca2d4c38686750e361a8435b80ed05ea15c419d812f11ce113c0c2883481db086413b829e81cb0b640d04005822e001c01282fb00060b640118291054a081c27084790009031e2868cf080a71a6c2b8403f822e00943cc82fb00460004001800705de210417584fd029e0d4448d844f0ff6208c0d983f7112617ec60440238002045c00180070046014c3b1873103ce212c6688717027219ec01f86cf03b2144419c40538002045c00380230ec6014c063803f8832039407682f905ee2ce410382ab0676246c0c5810d11b21a141dd803f149903b620c815681cb1df4177836b01ca044c17c82f716720aac51a40e583ba03c407486750dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x43608c881d0a9e00e43fd841908da10c42218a31021904261218091043206042ba814d084103661148536805700ac022c9ad026100ae004872d008a074c47781d316ca069408c81f703fe12c418882eb065200ac44d87bf00ce1c8a015c1ff03ee10a40fd846d0a9e00e4085844306fa051c0154045935a011415c81f5135a0464304809109620c4404982c501b21fd43c8889b152a286c2b4859b0332155a06cc43108da153c0858443073a1524287838302ba07145e187b8812706040ee81b8808b02441218177063a0a0a015c46d0a9e03f44c38311024212a4049802a80130024022876312521d8c06c81d305d60c943e381310e5a046440e854f022600c43fd87990832090c13e819d0b660b041158237025d03663b181f502621fec0488119083220742a780310f32090c034c21900660602022c2b9001307a43b1800903a607ec177879901b2287c08a40098ec607d4004811b1246037c3e380690f3204e4668804480d30244121819b05c20afc39581e303ce0b941cb87df0ff22134034881c801307d43fd8763012206dc0048799143633440848581001a045439980d9120d04263fd876302020c541c189330211046e3b181f50ff60cac3cc8a1b0272334409881190236283418d881d073a282c218854f010a2f6a04ac62d05550026004824305b2077404a41e98642074c5b2832103ee07fc0fd830103a60c7c66d885f082200140f487b70f0a1d3c51280c5059e0452190c9ad06410ce65bd874a86430c7c19c832106820e0c0ae813106021cb400282c50e9e07a41a1c9330f090016002868c86831824048899902010c8604881dd0642060219cc2e10b022d9c195409584860a843538095094d0cae15f824303ba0c8618881b8863f336c14a423f82a60402000c23f00010c76267800084a323ac000409984a20002001c00301310c6e001832a86330d3400042a7854e00020f8c1f100010c561d18000806700cc000416782ce00020dfc1bf000106f60de8000805700ac00041ff83fe0002187c5c9000107ee0fd8000861b236c000408f8006023a068c0d100010c2623f8000860b0fb400042f98b52000200ac01500010ba6001870685c3100400042dd8d92000216dc54300010b5e2d5800083ef07dc00042d18e020002163cbc900010b0e29f8000857f1aa400042b587660002155c50b00010aa6378800084f309e4000429f8db6000214cc9ff00010a563ab80008523000c215428d8e3e0002142c3ff00010a064db800084e7000c282427192a60002131c86b000101d603a800084b71e4c000424d80061eaa122c7790001090e2a3800084571cd4000421f8dae000210cc243000102460488000842f159400042138abe0002104c3f3000108160018be0840717fc00041fd8a0e00020fac55d000104ce099800083df1ca400041ed8c1600020f3cc5b0001078e2f9800083bb16c400041d9800623ea0eacb4b0001074649380008393167c00041c7850200020e0c539000106e641f8000836b2f3c00041b38e7600020d5c8a10001068e58780008343230c000419d8ac600020cdc8e1000106561fe8000831b168400041818a6200020aec5250001056e293800082af07d4000415583fa00020a9c3f50001053e2d38000829b0e5400041478a5600020a0c529000104de1cc8000825314b400041118a5e0002080c533000103a629a800081cf142400040e1871e000206bc561000102ee1c5894e816f00040488533072620fa050c46d01750276000854f08da0bec0d2809d0246206c3ac80fd043a091202ec001012214cc435883f0726152c0ad403d8002024436483a3038a316c21481b50bf900e600080910eae141c0a9401f8002024400f403180020b2c04887fb04d2013450685b30a4208c2017c0010122157428381d3132d00a655b8a0a803f14c41ca837e802f0d440ce40038a26000600081570fb6000c05b87b4800700c4014838100050006017803d000600c400081e716ca00a400f82250072041408c801705de212c0a780a1021e2f7c06b849d095e0e3407084931136104c14a81c504ce154c0bc882300ba048c101814081c3000c0188119021e1274014843101c2110c5ca84491019035e00180310232207407087fa814300bc0a7891b006100f60188003000200bc014811901ae000c0188119005200e40828001005e00f43c8843108da153c070810d0f160e7420c819900da0edc1dd8b6f01420e1c53588e6816f000c0178029102d00f601c8001000600c405b82fb0232041401781b3007a1fd205bc2fb086202dc070c031000600bc00081c9026e13f201cc03100060004017803903ce24dc4258a1b121e291c5b884bd075900e60188003000200a408c802f0072035e27d85bb038e20e420c85dd04ba246a01cc0310006000401c80e102321d6c01781810eaa00f620c819916de00f42c188e701ae1bb434583a500da0edc1c3804e807b00c420c8003023200a42ec803d01410386001802f007226b43b140398062000c000802f031e037c1778111165e1df40748837007100f62db80e0805f05bc073802f007a1f6a073c02f079d03865a480d6807728343dc402f82de00bc01880030002055c3be80e103ce1cc408a8bdb0a8200ea070c02f0002055c00180310efa0464014879905b2038427d810101ce1f1c024850104ce) (ReplayFast.packedGroup 6 0x582018c153032a29ea011c02d0012003404880230f8e1f6c018804d0ff6106401e832709620c4453d848f07f2065418c839304ca10a41ce83a9027e0eda01ec7db006201343fd84190f320034082809105da0bac028803d0a6e0c44258822914f60eec0ca839d072500f617682af00a20bac486822116a62a7434186b70dd200f44988205079a015a01ec90d009630542014023805a00243ed840500c201343fd84190f320c0c0488069007a2dc401182ee807b101404882eb0047074c01e83db06a213e41cb83e105ba1604011407588660e5c04a81c707c100ee048824303f600ea016c009005a01d40f0809104860c7404bc9dd0f6901d6016840500c20782010c0210f1501860488243033607ec15f860301260e5c1bd402d880a0034018804d00c212440d78131005a27bc19a87850c1e18d42c084971082074c02e402d89220f6c1a8802c80c30134006806100ea0ca419a84b100d21ee420c809701520e741d482ad076d025e0ca8096815312c401880910726025e1888a1080d300342588031009a02441a88103012e0b74159806908520c440dc8442812f04142c0819519fe0c444068027123501a6026800d08da0ea408183db080a0414159806903a60c4440682ef0832246c15784e319d603dc25c87bb017501d6030804d001a0414595807505d60bb40f281d7163a04ac14882730c1e1ee44f780d9126101d6026809107b60d4427c807517820ea416e808798c21fe203ac03107b60d4427c8bc111be01a6202809105ba02dc1cb83e080c300c4026878b00420ca419a87850962013c0ca82b2809f0c4452740218832003408282eb05da2cac58e812b00421bcc14886890e3224c4027808701522a9a026c00d08f207f40fa80c508660b1a018c405001a024417d8243033607ec16c809304a6092c21983fb00c2087410d85fd09be028c41183e101aa034c246818280570f6c247817d064500a610082a8801b00ac00684a5005200c43a5814d003e1d42018c40505f205c401887550067106417581d3006500c604882430336091413c82710e4d00a609b8028805f07f40fa824500ea12741004029860a0a5400f84b70f99007e2048014801b00ac00687630fb600a401787fb006222043cc801f03a60bac1928331002e1f1a018c00d0ec61f6c248803103a607ec177830101be0092018c00d0ec61f6c24881310196248c18087c706a20b52017c00d075e07d408d80fb000500a6006876300561014048802f0ff600a420c80310f32090c0cd803303a6055c17584290e560c9419880398f8e0b9409d4033848602440344029880a1064019879919a228340268a9b14ba00a407889eb12a22ce44e3402f8ec610141d782950b0200e400182cb146e00ba01cc1f503a60bbc06f8038805704bc0158097028e1d2c0a6c17110a5051e0158097026f05c41f8412f8056025c09781d3050d04be01581ef04860244088818d093a06e204bc4a5012e074c182829502261d541758b7502dd044e0b182ee812f1294048830502020be41828295070604640b7809702ca1d2c3aa8419143601b450b4097888210fc0b780df031e124c2a78ac8801b18bc00680ed0225003608981d3001a00240fd80968247124401240978602048c17780970ea1048e2488b650049046e0fe84970189044e006800902260ccc08d82ff0a4607d420280910486066c5c3818104360534214837b02420ea42a6830709b2034c2fe4121848610140488109049d046e089800d0012007c1808ca1066604d408ac2eb03be07ca00fc49103ea090c00f4113801a04c419a80cb05da037c086c9ef0e95032e04882430077125c049403385c200cc15f400d807600340e988ef05de1d440fd80df044d00ee0048405012200340e988ef05d6217c0fd8335060200e418880c502b612c4065803b0025032e0ff81f703f6074c0d187270e221c2c22b803e818b07fc0fb81fb080a02440e1837d03c604a40dc83f9091e0cf4067403983f6024414a81fd02a606540e183110a1d0036004809103ea0034477896d04d607ac3a583d50486066c062872702120a82006c039066a0ca40fa840501220cac0658311001a12c406381b902ba00ee1c982b3073a1d3c01d8784818f040422187e5032a32e2006c09103ea12c422081010b02065407c8a4f101a26cc0268cd10272003454d80c6819706040498383026e0fec21985fd10161d3c0658784807300e45bd89ef03e2090c3a5403983ea2cac58e812b05da0bac010829101220cac18880930c7224fc2c08101016e06e41d4854b056611140ec83430e9d002600487db00120ae401c81d303f62d941134039935a024418880930486089a015c0090ea200ac01c40ed83a623ba01cc75100721f6a05ac0b90a4500e65bd813080571f6c5bd811904d6089c3e982e1057e153c01c87cd083200ca004c0090056043405a80ed03a604c419882ea81db03b4121879901f7214c198813081db125c0fa81af08ee02441318181026e06e42ba81310662214c3cc82fb14060a84091824b0e5603ec3ac40b5821a06bc23b8091026203b40e981f703fe210439584290f8e0b943f584a30886125c5ef87f90816004c0a3840d04ce0f740bc8297016a0482076c10d0262024424b88170f8e00f601e8a7b037208fa01ec0910126065418c810101da1cac0ca82e50079)) (q (ReplayFast.packedGroup 6 0x30c4068849708f606f401882dd0091011e24887c707b60d44120881d0ec610b40c28924807b000c01d80470ec6001c0028497007a01bc251804b14f61e6449182f10f8e06f418c8351081a1caa028c0f913f1011e001803b0ec6001c00280e1092e16ec27480df01ae08e401881fb01d100ee023803a809b29e43a5404b800e11d413c81d500be012621482c6807b11d42518497092212140b983e9011a143c26f8550800f000c02481bf103a00f4002825b0f32001c001825b0f3213a41088c8711f209dc0b480f500960c9c1b1404b8006096c3cc88f9190e05a4274827704420ee2003c0070005012601e8047800a038406883350c72160446f8100807b06fc01d8763103a3294002403b800a00ec5bd810c8077035c00280e1066a0bac31c81d30b0203a201cc1510f3100ce001879906020544091400582620014001803904b61e6443f8032807325c4019c0e108f2034416387e5165a12c418885fb086a31bc18480c6805f05a4401402d94e61772014c00319a204e4108804111f2321c5c782770e6619ec023819314be08c2003c20f158100160018007000a1d8c3cc821113d606fc40e4005800e0014135896d0e950016003830101c200141888132800b24fc014874f000a0d442588311024e103418c83e28053000c49f81bf000a12c4188802906320fe41f18429005e17bc136802c805f000c00485fd05ca00b63c28ae90f7d00a6001889b15d2293a004c5f10bf2039c6374005837e25a44e280090b020012003c00301ae008c00385eb0bde17a40d0828103a600a40df800f11b215e42ac87c70daa0baa003c02304f200a40df8099000e074c0aa872b08520bac1928038805325c4011c0d703f606ac16d81dd0bd617c42fc831118dd00865c2878a802b012414d40138cce0052006c22f067e057c586400b86f60402004c11912e900163968004800f073c13583168007004c0048405000e000c142800d075200a401084af005a0b9c005802318dd00b6048818d072500a600380090006003400983a9080a0a1404882430336080c127821b091e10a414c80210372085c0a7802305cd008624e8002801b00340b3802c8027003400180910012101424e802108da10c40e382850ff2001c0098023095e0b9c0c6848f0afe00a41c981cd05fa02841be40298122090c109826e80470b8c1728724804300340b380208013000c252800700060a14256849d0c82053c0c68a1c800f000c2528003002600242028007005200ac2048285004500b6009802f000500ae2048285028a1a4c24e8bf5029a293a014c003081210140098285001a02440b382430336022c0bf83a904120d9c041824f084a0aec32e848f09be028c173848d093d001e0018009081210141428007004700a40a7818d004500a600182850c81008604881fd022e07d2003c009000e004c001817101220a14006846d0812101403a81450d262fd406e4007801a11b421881c7000610242028013050a059c121808b02fe082421280830cba137c003845505cd002600184a50006004c0108009029a06a2004c00d08da0b2401080030012004c006846d086205c4429883b0f0900860048003002600340b381710042053c0c6802902321fd43df80bd069e0bb40a5891a80530a142a78023893a0b9a010c8df0431002600184a5001200840d4814d00250086001800d011618fc048824303360a14006821302521274220837b03721e34172835a80130034048846d0a9e10c403a81c70011004e001801300420be40b78523064e1ed2010c0030042004c0564021800612940098003095a005200dc2d7095a1292009c0030122007c182816f050a129414a82f9001a0414009801b00420c9c3dc8adb0232286c20c8b85033215a43df806d16de12e43e2846d0ff2282c0d68c3712cd008617582ed03a604041c187210f72046403582291261006e40b8784802712bc24e8305050a129400a801f01220b7400683150852002400981190e45004e3f5840d0026102c1ee836106ca099c14b817906b90026006809108da153c39b810a8007000c00d80b90a46006c3ed80090006008c202800d11de00840e9819f0212087410f40218122090c0cd800d02ce11dc20288ef03a604240908181043e1cbc1d4837b01fa08f200dc0090006006c0118021005212043cc402986660452010c00d003b06bc24882fb08fa007200dc0030046002400d80b500360244006840508ee01d4248835108aa06e425180288007008c00480030fb600842cb80968043078400dc3db080a0244121819b003604242478157085217f440582e503720f5c210812880370244127800d02ce066c39780870751000e0118009080a008400d87c712020c943cc80330005006e202800d020a0c0c1ed835100561e640ef885304fe0b2c1778331040e0834119801b01ee00b43fd804b10061e94400402d880a003423c829503fa033c168402b844a00b40018331006500860118009080a008419981151942090c0068167012202741d4824f01da0422010c023001210141a88333007600ac4b6802080570f6c202800d012211e414a81fd03ea070c1d382c705a217ec015403b994200b6121800d05f6059c04881a5013a0dbc1d48203049e08d4084402380120034048802d004611dc01d804d0fb6124424b803105ba017406281f70282) (ReplayFast.packedGroup 6 0xa6c149800b00fa099c316889a801b001c006813106620cdc53c81ba801b001c009800d001e26b43cc400f80060b640fd800d000e004c2dd8005006e11a421884a3135a1d8c06f89230f8e2d7c0318347030e0cec4fc84f90b020a6c03c872b036a1d1a006c007026100260b684ca800f0024002800f003e003401080070022000c00f8419079610240148285093a0a344524011866200ea006c009001e008400f817f0812022c015833105da2d4c17580e303b6255c370801f02fe1064204808b05f60064008800d004d006619d83d109bd00460018419081200443df839f00320ba2015c003066200143dc82ed01c6036c12c82eb03b619ec33a812d0056177c2cc823b0c320ac2015c67b082a107c3f8853c804f000c1e5841a80430024007816f003e0cc420482ed02c60b0a00cc419035a20dc14485de8023102414283e9027a127c1bb84b917ad003e0018009000a003c0088035003200ac0108971004d0086001833513de04ac58e8b2b0c6e008403685e1045e0d7a015c00309d21e642de8028804f000c20c802f004d00a60148002804f25cc1a883db09f212c401583e5009d006600180050ff61e2c4b689ef008208440538c8711f216f43dc816910061eec0528cff045a091c2c081d30bf20442008c00500220054079801112e2009c3e383510031009e0018005020a0c9448882eb055e076c5c284b9004e0e7c59a88e4804f000c01b881d07d2300200cc1a505f602fa00ac00308320a9419a812b163a2cac31b806d09d617840c487c516ae2c62008c0050ff625c400281fb05b203cc55483350f7218e41a88581002a113a007c009001e0c0400884190062006401c80268033245c00c403180061d2c017cbd1005308440538c8711f232b401740278006003c008802709d21e642de8211190e334409c870e804f009c1a8802912e5009e0018419008600a43c8893f07d21e141ed803f0582102c2ee846107150046002875500521e2a007c003000a00c4008800f08320f2c01c87630666165c0958b1d16560c2c013811d0f8900e60018005006e09ac021881d07d2012401c87c68093000c1358043103a10641e58325122229fc17582af03b6203c2188085167100e6001841907960c0c27580030316064c40182f710ee041c0f582ee8063000c1528335007204ac31b8b1d165601b448d85e103120d7a008c2d903f60124008804b053600c403b84de80970654093403180621d3c1ed800a80631d8c04488a68023106416c81fb044a001400884df014a069c03b829b0b02054c2ef82a3170a109436280c3031605ac42c40118006106416c81fb0096010c40e83e90022160401885d907f611bc1c5401180060fa414d829300ee01f415b804d08a60042026c46f08c2098453d404b8006106416c81fb127e010c02587bf07d201342c08153032a17645c28a110b6612e41fd8010809b000c1f4829b052601dc03e82b7009a00441fc83fb14210136237846104c22842025c419044a0f6c005858112de03e42ec85b3170a12e411780110d8a17bc0528246801713e416c81fb053601e403d82510015012600287fb127e1ee41a882d9000a0f6c0248153032a0c44406404989f207ec14d807900f61c2a01dc8530f1500e63fd802d96f61d5200cc3390f310056149825f1045003e3fd826b0ea900260018015001e00b40028035000a002400185bb008200643c54009800616ec002816f001207740e9800300820bbc17583df0f1500b617d8225000a00b40b8816f0006041408c82ed01c6036c175801903b6043c3fa867504461a243e78055083e0b340388191016500b6001830502de12bc16c81fb053e06cc149807f09c20ad200cc0030b76117c20c8b1b0bba0f2c2cc8587059a0394410400f800600540168005003200d401c8171001e013201cc0030b7600240ee81d300060544089874a805b005400c80030b7600145cc802d02e2072c175841919322c6a016c0030b76089400284af05b207ec24e802d0832246c2ee83c104b900b640685a50f7100660b78015802a006400189ad0071006600c80150006041401680ab0f3100b60018005034a18242dd8b9b14921cb419d802d0006106425f878a8057293c18c80670e21006600a8019000a26b43fd8763122e1e6200cc0030e5a16ec180800509d200ac5cd833b013603fc1b84015807600543968177034a0bec26983730eb20b7c08f817b00b600642588080802b005401dc003000a26b4152401580061cb4002802b05b207ec01d87fb16362e642c080150f8d00ee00181fb05b216ec1128b9b0ae60cec261809b02ea0a744fc858102b20a6a015c0030b760ae413487fb1636108c13d82ea800b001401d40078006007c204828502fe0a345fa831310fe293a002c0070092000c002801f01c211e40b7849d04b60a14596802b095e0b9c19888df03a101260018005000e05bc12d85bb08be012411c80030b7606fc0d48009041601cc2b482b0809303440708005060a00f60e482a709c9001e0028007094900ee2528004801f0b2c00185bb041e1772003c005000e10241618005000e04dc00f4007800e06fc00181510351002600184af093a13ca003c005000e000c00780d7039e05bc53c8171095e070424e8008800f0c3406b80e108d61274257850f00c9001601e803b000e0014001825b0f32))) (q (q (ReplayFast.packedGroup 5 0x2dec3ed87e912360c343e640078002001c0b78226800f00043a8800704d6002a003c001004605bc3ed84f70002000c3e681fb0ea2001c17f893f00861ed43e983db07d200240a4846f08c207b416980588013040c1ed8195024a0302003c0010012001c4948750800f00043a8800912461ed4006801b000d0036000875116f6002600482b9001705bc003400982de00240008226801305bc003804500021d440b78007044a000c3048a950b76191c261859b13ce0d1c028858514322adc3e2400780021f6a002c00100062ba43c340018006001c0048005006e000400584850922001425280030ff613a43cc881d0b660844006400b800e002400e800a8003000c003800b00120014000803512e204c419a82eb08ee125c0e981dd012606e444640018002003c07584de8003000c17d8001035e124416c88bb06ed003e17d81af0191003600182f512560cec2f28a390931002e003800b03760034494800d000e002c0dd8009003e037c4918046801b000c003800b03760014004803701de00443fd87c7001a0c941758b2303d6076c242867b103a07e41cf80f1015d00360038009000a002c0dd80ef0ff600443e38a7f001a12440d88032801b000c19d84df04920bd405281971715002e0018005000e002401b800b066a04ac58e8485005a2dec3ad89d905d60e7c15e8254801700140038009001625b42cb8333065a18d400785e3002200343a74011800e005c1808134801b000c47781eb10ee18ec006400f800a1e2c00b87b88017000c00380cd000a00242488037004a0c04216809b05b207ec19d84df00ee0a6c2c0832f13ba24b4005400d800600dc005c4850f7d002600181510006001c0028009001616ec0068011001e1e2a008c0030b76001400886670116003c0018b990f71004600185bb0ff6003e1cf8bbd00222c2a006c0070012002c15c8003035e004c00780030b760014304800d082e1e2a008c2f30a89002e00480070016004400185bb0376000c002825701e2037c5de80ef0ff5004615c800b800600140048007002616ec00881bb00161fea008c0030012001c2dd8609149213140988335163a04ac37a86b10006093410a828e801703c45de40098006001c00581af00121e445cc87bf00220ae440e8667011500460fd80b08013002415c84a50f32000c17d8471035e088c19d82751035002600181af00260024007c79903f62e6405887c6801304c419a80030c1216ec1d08a4916562c740958008801b000c145844e8017001c006800b0572129440e400b80061d6c2dd808f0c122e6c323816d16f6000c0478b9b06761e4416c81fb0b762e6402887bf0b02) (ReplayFast.packedGroup 3 0x8e417580e30761001e002800300021e1c12d8037001a1f6c142800b083212d43f484ad09c60c3c25c83830882001c1e44011800200340b787da801b18bc006800f80021352006c97100020014001862f0f0e002c12d80150002002c3c381fb0c5e0034001800112c6003c3e9809f070612c418881ed143a039c080400f800a0004218846d0886071c18884b103ce28741c680c0801b002458e812b16561bec34f86b505da093415781428017000400280030f0e096c3e64009820a0012003c3e910b500160008005094a1f6c000875116f604c4002c0010ea2001c00080090f0e245c3e681bf000a1f4a004c001031e)) (q (ReplayFast.packedGroup 2 0x1ac4175800300120034176824d01c6036c10a8052801b2624176858d0b3a319412a4007826200160038005029a003a002c003000200440038225001e001401a87cd08322f443f4891b00da07740c4868103a62dcc1104005800a0c1407080d10079001e008800b000e000c000800d0fb605c45a984190796) (ReplayFast.packedGroup 1 0x142528001000a134400180050949000e0008007000a02e43ed800b163a04ac59586f50d46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468860 : (runProg 6 (evenMask 217) (s2468860,get4 s2468860 0) p2468860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468860 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4117,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z911 u90 90),(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121)⟩,⟨(R Z296 u69 69),(R Z1102 u150 150),(R u37 Z2287 37),Z3325⟩,⟨(R Z540 u91 91),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u57 Z2499 57),Z3701⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),Z2753,Z3979⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z968 u91 91),Z2033,(R u121 Z3137 121)⟩,⟨(R u71 Z332 71),(R u7 Z1137 7),(R u110 Z2365 110),Z3424⟩,⟨(R Z594 u74 74),(R Z1498 u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨Z794,(R (R Z1787 u3 3) u33 33),Z2784,Z4004⟩⟩,⟨⟨Z155,Z1010,(R u110 (R u106 Z2154 106) 110),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z370 71),Z1182,Z2389,Z3521⟩,⟨Z637,(R u27 Z1566 27),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3928⟩,⟨(R (R Z833 u25 25) u145 145),Z1864,Z2824,Z4058⟩⟩,⟨⟨Z184,Z1053,Z2219,Z3293⟩,⟨(R u26 Z454 26),(R Z1231 u120 120),Z2444,Z3632⟩,⟨(R u7 Z713 7),Z1639,Z2689,Z3955⟩,⟨Z876,(R u101 Z1898 101),(R u57 Z2923 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4121,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z919 27),(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57)⟩,⟨(R u7 Z306 7),Z1108,(R u110 (R u101 Z2304 101) 110),Z3352⟩,⟨Z548,(R (R Z1469 u25 25) u157 157),(R u121 Z2519 121),Z3754⟩,⟨Z762,(R (R Z1734 u33 33) u42 42),Z2758,Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,Z2064,(R u121 Z3144 121)⟩,⟨(R u7 Z340 7),(R u7 Z1145 7),(R u110 Z2369 110),Z3445⟩,⟨(R Z598 u74 74),(R u26 Z1507 26),Z2583,Z3896⟩,⟨Z800,Z1813,Z2797,Z4009⟩⟩,⟨⟨Z159,Z1017,Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1194,Z2401,Z3551⟩,⟨Z652,(R u27 Z1572 27),Z2626,Z3939⟩,⟨(R u65 Z849 65),Z1868,Z2850,Z4064⟩⟩,⟨⟨Z189,Z1060,(R u106 Z2250 106),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u27 Z496 27),(R u26 Z1305 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u7 Z722 7),Z1650,Z2700,Z3961⟩,⟨Z880,Z1905,(R u121 Z2935 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z926 27),Z2022,(R u57 Z3116 57)⟩,⟨(R u71 Z319 71),(R Z1123 u94 94),(R u101 Z2313 101),Z3384⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1487,(R u121 Z2532 121),Z3773⟩,⟨Z773,(R u106 Z1753 106),(R u56 Z2765 56),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4161,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 (R u106 Z2093 106) 121),Z3167⟩,⟨(R u7 Z344 7),(R u71 Z1163 71),(R u110 (R u106 Z2373 106) 110),Z3491⟩,⟨Z609,(R u26 Z1517 26),(R Z2591 u122 122),Z3908⟩,⟨Z804,Z1822,(R Z2803 u120 120),Z4015⟩⟩,⟨⟨(R Z163 u3 3),Z1021,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3253⟩,⟨(R u65 Z424 65),(R Z1203 u32 32),Z2414,Z3602⟩,⟨(R (R Z676 u46 46) u142 142),Z1583,Z2642,(R Z3945 u32 32)⟩,⟨Z859,(R u37 Z1880 37),(R u56 Z2862 56),(R Z4069 u32 32)⟩⟩,⟨⟨Z261,(R Z1072 u69 69),Z2256,Z3317⟩,⟨(R u27 Z503 27),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u110 Z2472 110),Z3661⟩,⟨(R u71 Z733 71),(R Z1654 u94 94),(R u37 Z2716 37),Z3968⟩,⟨Z887,(R u110 (R u101 Z1933 101) 110),(R u121 Z2939 121),Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,(R Z940 u3 3),(R u56 Z2028 56),(R u57 Z3124 57)⟩,⟨(R u71 Z327 71),(R Z1127 u94 94),(R u110 Z2358 110),Z3412⟩,⟨Z579,(R Z1494 u94 94),Z2560,Z3820⟩,⟨Z785,(R u106 Z1758 106),(R u56 Z2769 56),Z3997⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1001,(R u121 Z2106 121),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R u71 Z1172 71),Z2382,Z3501⟩,⟨(R Z625 u5 5),(R Z1524 u32 32),Z2606,Z3919⟩,⟨(R u1 Z814 1),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2810 56),Z4053⟩⟩,⟨⟨Z179,Z1032,Z2214,Z3260⟩,⟨(R u26 Z443 26),Z1219,Z2427,Z3609⟩,⟨(R u110 Z693 110),Z1595,Z2646,Z3950⟩,⟨Z868,(R u101 Z1891 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4074 u32 32)⟩⟩,⟨⟨Z289,Z1087,(R u106 Z2264 106),Z3321⟩,⟨(R Z515 u3 3),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2488,Z3668⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R u101 Z2736 101),Z3973⟩,⟨Z902,(R u110 (R u101 Z1940 101) 110),(R u121 Z2943 121),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4118,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z914 u90 90),(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121)⟩,⟨(R Z298 u69 69),Z1103,(R u37 Z2290 37),Z3327⟩,⟨(R Z545 u91 91),Z1447,(R u57 Z2503 57),Z3703⟩,⟨Z754,Z1712,(R u56 Z2754 56),Z3980⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z969 u91 91),Z2055,(R u121 Z3138 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1139 7),(R u110 (R u106 Z2366 106) 110),Z3425⟩,⟨(R Z595 u74 74),Z1499,Z2573,Z3866⟩,⟨Z795,(R (R Z1788 u3 3) u33 33),Z2786,Z4005⟩⟩,⟨⟨Z156,Z1012,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3211⟩,⟨Z386,Z1183,Z2392,Z3524⟩,⟨Z644,Z1568,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u65 Z840 65),Z1865,Z2832,Z4059⟩⟩,⟨⟨Z185,Z1054,Z2220,Z3294⟩,⟨(R u26 Z457 26),(R u121 Z1279 121),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3633⟩,⟨(R u7 Z714 7),Z1641,(R (R Z2694 u120 120) u124 124),Z3958⟩,⟨Z877,(R u101 Z1899 101),(R u57 Z2924 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57)⟩,⟨(R u7 Z315 7),Z1109,(R u110 (R u101 Z2307 101) 110),Z3353⟩,⟨Z551,(R (R Z1470 u25 25) u157 157),(R u121 Z2523 121),Z3756⟩,⟨Z765,(R (R Z1737 u33 33) u42 42),Z2760,Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u57 Z2076 57),(R u121 Z3149 121)⟩,⟨(R u7 Z341 7),(R u7 Z1146 7),(R u110 Z2370 110),Z3449⟩,⟨Z599,Z1508,Z2586,Z3898⟩,⟨Z801,Z1814,Z2798,Z4010⟩⟩,⟨⟨Z160,Z1018,Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u56 Z1195 56),Z2404,Z3598⟩,⟨Z653,(R Z1577 u32 32),Z2630,Z3940⟩,⟨(R u65 Z851 65),(R u37 Z1873 37),(R Z2855 u120 120),(R Z4066 u32 32)⟩⟩,⟨⟨Z190,Z1064,(R u106 Z2251 106),(R (R Z3312 u120 120) u124 124)⟩,⟨Z497,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3644⟩,⟨(R u7 Z723 7),Z1651,(R u37 Z2703 37),Z3964⟩,⟨(R u26 Z881 26),(R u37 Z1906 37),(R u121 Z2936 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z928 27),(R u56 Z2023 56),(R u57 Z3117 57)⟩,⟨(R u71 Z320 71),(R Z1124 u94 94),(R u101 Z2316 101),Z3385⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1489,Z2541,Z3774⟩,⟨Z776,Z1754,(R u56 Z2766 56),Z3992⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4167,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z360 u136 136),(R u71 Z1167 71),(R u110 (R u106 Z2374 106) 110),Z3495⟩,⟨(R Z620 u5 5),(R u26 Z1518 26),(R Z2592 u122 122),(R Z3910 u32 32)⟩,⟨Z806,Z1825,Z2806,Z4016⟩⟩,⟨⟨(R Z164 u3 3),Z1022,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3256⟩,⟨(R u65 Z427 65),Z1209,Z2418,Z3603⟩,⟨Z680,Z1588,Z2643,Z3947⟩,⟨Z864,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2863 56),(R Z4071 u32 32)⟩⟩,⟨⟨Z267,Z1076,Z2258,Z3318⟩,⟨(R u27 Z505 27),(R u27 Z1358 27),(R u110 Z2473 110),Z3663⟩,⟨(R u71 Z736 71),(R Z1655 u94 94),(R Z2722 u181 181),Z3969⟩,⟨Z891,(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,Z2029,Z3129⟩,⟨(R u71 Z328 71),(R Z1128 u94 94),(R u110 Z2359 110),Z3413⟩,⟨Z580,(R Z1495 u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨Z787,Z1761,Z2770,Z3998⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1003,(R u121 Z2109 121),(R u110 Z3187 110)⟩,⟨(R u71 Z365 71),(R u71 Z1174 71),Z2383,Z3505⟩,⟨Z628,Z1553,Z2607,Z3920⟩,⟨(R u1 Z817 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2811 56),Z4054⟩⟩,⟨⟨Z181,(R Z1046 u5 5),Z2216,Z3261⟩,⟨(R u26 Z446 26),Z1220,Z2430,Z3610⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1604 u91 91),Z2676,Z3952⟩,⟨(R u26 Z869 26),(R u101 Z1892 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4077 u32 32)⟩⟩,⟨⟨Z290,Z1089,Z2267,Z3322⟩,⟨Z520,Z1437,(R u57 Z2490 57),Z3670⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3974⟩,⟨Z903,(R u101 Z1941 101),(R u121 Z2944 121),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z915 u90 90),(R u37 (R u7 Z1974 7) 37),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u7 Z304 7),Z1105,(R u37 Z2291 37),Z3328⟩,⟨Z546,Z1449,(R Z2511 u33 33),Z3706⟩,⟨Z758,Z1724,(R u56 Z2755 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R Z2058 u120 120),(R u121 Z3142 121)⟩,⟨Z334,(R u7 Z1141 7),(R u110 (R u106 Z2367 106) 110),Z3427⟩,⟨(R Z596 u74 74),(R u26 Z1505 26),Z2579,Z3868⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),Z2788,Z4006⟩⟩,⟨⟨Z157,Z1014,Z2170,Z3231⟩,⟨Z387,(R u56 Z1186 56),Z2394,Z3545⟩,⟨(R Z647 u69 69),Z1569,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u65 Z845 65),Z1866,Z2843,Z4060⟩⟩,⟨⟨Z186,Z1056,Z2221,Z3300⟩,⟨(R Z462 u42 42),(R u121 Z1280 121),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3635⟩,⟨(R u7 Z716 7),Z1642,(R (R Z2698 u120 120) u124 124),Z3959⟩,⟨(R u26 Z878 26),(R u101 Z1901 101),(R u57 Z2926 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z922 27),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57)⟩,⟨(R u7 Z316 7),Z1115,(R u110 (R u101 Z2310 101) 110),Z3359⟩,⟨Z557,(R (R Z1472 u25 25) u157 157),(R u121 Z2525 121),Z3757⟩,⟨Z769,Z1750,Z2762,Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4157,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨(R u7 Z342 7),(R u7 Z1148 7),(R u110 Z2371 110),Z3469⟩,⟨Z602,Z1509,(R Z2588 u122 122),Z3900⟩,⟨Z802,Z1817,Z2799,Z4011⟩⟩,⟨⟨Z161,Z1019,Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R u56 Z1198 56),Z2406,Z3599⟩,⟨Z658,Z1581,Z2639,Z3941⟩,⟨(R u65 Z854 65),(R u37 Z1876 37),(R Z2856 u120 120),(R Z4067 u32 32)⟩⟩,⟨⟨Z192,Z1067,(R u106 Z2253 106),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u27 Z499 27),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R u110 Z2463 110),Z3645⟩,⟨(R u7 Z725 7),Z1652,(R u37 Z2712 37),(R Z3965 u32 32)⟩,⟨(R u26 Z882 26),(R u37 Z1908 37),(R u121 Z2937 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4131,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z932 27),(R u56 Z2025 56),(R u57 Z3118 57)⟩,⟨(R u71 Z321 71),Z1125,(R u101 Z2317 101),Z3386⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1490,Z2547,Z3811⟩,⟨(R Z779 u32 32),(R u106 Z1755 106),(R u56 Z2767 56),Z3993⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z997,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z361 71),(R u71 Z1169 71),(R u110 Z2375 110),Z3496⟩,⟨(R Z621 u5 5),(R u26 Z1519 26),(R Z2593 u122 122),Z3914⟩,⟨Z808,Z1831,(R u56 Z2807 56),(R Z4050 u32 32)⟩⟩,⟨⟨(R Z165 u3 3),Z1023,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u65 Z430 65),Z1210,Z2420,Z3604⟩,⟨(R u110 Z682 110),Z1589,Z2644,Z3948⟩,⟨Z865,(R u101 Z1889 101),(R u56 Z2869 56),(R Z4072 u32 32)⟩⟩,⟨⟨Z285,Z1077,(R u106 Z2260 106),Z3319⟩,⟨(R u27 Z509 27),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u110 Z2475 110),Z3665⟩,⟨(R u71 Z739 71),(R Z1656 u94 94),(R u101 Z2729 101),Z3970⟩,⟨Z894,(R u101 Z1938 101),(R u121 Z2941 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u56 Z2030 56),(R u121 Z3132 121)⟩,⟨(R u71 Z330 71),Z1129,(R u110 (R u106 Z2361 106) 110),Z3417⟩,⟨Z590,(R Z1496 u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩,⟨Z790,Z1765,Z2773,Z4001⟩⟩,⟨⟨Z141,Z1004,(R u110 (R u106 Z2144 106) 110),(R u110 Z3192 110)⟩,⟨(R u71 Z366 71),(R u71 Z1175 71),Z2385,Z3506⟩,⟨Z631,(R u27 Z1564 27),Z2613,Z3924⟩,⟨(R u1 Z823 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4055⟩⟩,⟨⟨Z182,(R Z1047 u5 5),Z2217,Z3262⟩,⟨Z451,Z1222,Z2432,Z3611⟩,⟨Z705,(R Z1605 u91 91),Z2677,Z3953⟩,⟨(R u26 Z873 26),(R u101 Z1895 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4078 u32 32)⟩⟩,⟨⟨Z293,Z1091,(R Z2274 u124 124),Z3323⟩,⟨Z523,(R (R (R Z1442 u90 90) u91 91) u124 124),(R u57 Z2493 57),Z3691⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101),Z3975⟩,⟨Z906,Z1958,(R (R u121 Z2945 121) u122 122),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u101 (R u71 Z1988 71) 101),Z3105⟩,⟨(R u7 Z305 7),Z1106,(R (R Z2299 u46 46) u173 173),Z3351⟩,⟨Z547,(R (R Z1468 u25 25) u157 157),(R u121 Z2516 121),Z3752⟩,⟨Z759,Z1728,(R u56 Z2757 56),(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4152,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R Z2061 u120 120),(R u121 Z3143 121)⟩,⟨(R u7 Z339 7),(R u7 Z1143 7),(R u110 (R u106 Z2368 106) 110),Z3443⟩,⟨Z597,(R u26 Z1506 26),Z2580,Z3871⟩,⟨Z798,Z1799,Z2796,Z4007⟩⟩,⟨⟨Z158,Z1015,Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R u56 Z1189 56),Z2398,Z3547⟩,⟨(R Z651 u69 69),(R u27 Z1571 27),Z2625,Z3938⟩,⟨(R u65 Z847 65),Z1867,Z2845,Z4063⟩⟩,⟨⟨Z187,Z1058,Z2222,Z3306⟩,⟨Z493,(R (R Z1282 u90 90) u91 91),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3639⟩,⟨(R u7 Z719 7),Z1649,(R (R Z2699 u120 120) u124 124),Z3960⟩,⟨(R u26 Z879 26),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z2011,(R u57 Z3112 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1121,(R u110 (R u101 Z2311 101) 110),Z3382⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1473 u25 25) u157 157),(R u121 Z2529 121),Z3767⟩,⟨Z771,(R u106 Z1752 106),(R u56 Z2764 56),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R Z2086 u33 33) u42 42),Z3158⟩,⟨(R u7 Z343 7),(R u7 Z1149 7),(R u110 (R u106 Z2372 106) 110),Z3488⟩,⟨Z605,Z1510,(R Z2589 u122 122),Z3902⟩,⟨Z803,Z1818,(R Z2800 u120 120),Z4012⟩⟩,⟨⟨(R Z162 u3 3),Z1020,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨(R (R Z410 u25 25) u137 137),(R u56 Z1201 56),Z2411,Z3601⟩,⟨Z664,Z1582,Z2641,Z3944⟩,⟨(R u65 Z856 65),(R u37 Z1879 37),(R Z2857 u120 120),(R Z4068 u32 32)⟩⟩,⟨⟨Z247,(R Z1070 u69 69),Z2254,(R (R Z3316 u120 120) u124 124)⟩,⟨Z500,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2469,Z3651⟩,⟨(R Z728 u143 143),(R Z1653 u94 94),(R u37 Z2714 37),Z3967⟩,⟨(R u26 Z884 26),(R u37 Z1911 37),(R u121 Z2938 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z935 27),(R u56 Z2027 56),(R u57 Z3123 57)⟩,⟨(R u71 Z322 71),(R Z1126 u94 94),(R u110 (R u106 Z2356 106) 110),Z3390⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1493,Z2548,Z3817⟩,⟨(R Z782 u32 32),Z1757,(R u56 Z2768 56),Z3994⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z998,(R u121 Z2102 121),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),(R u110 Z2379 110),Z3500⟩,⟨(R Z623 u5 5),Z1520,Z2594,Z3916⟩,⟨Z811,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2808 56),Z4052⟩⟩,⟨⟨Z178,Z1028,Z2202,Z3259⟩,⟨(R Z436 u74 74),Z1213,Z2424,Z3608⟩,⟨(R u110 Z687 110),Z1594,Z2645,Z3949⟩,⟨(R u26 Z866 26),(R u101 Z1890 101),(R u56 Z2875 56),(R Z4073 u32 32)⟩⟩,⟨⟨Z287,Z1083,(R u106 Z2262 106),Z3320⟩,⟨(R u27 Z512 27),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2486,Z3666⟩,⟨(R u71 Z740 71),Z1657,(R u101 Z2732 101),Z3972⟩,⟨Z897,(R u110 (R u101 Z1939 101) 110),(R u121 Z2942 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z964 u91 91),(R u56 Z2031 56),(R u121 Z3136 121)⟩,⟨(R u71 Z331 71),(R u7 Z1135 7),(R u110 (R u106 Z2362 106) 110),Z3420⟩,⟨(R Z593 u74 74),(R Z1497 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3824⟩,⟨Z791,Z1773,Z2778,(R Z4002 u32 32)⟩⟩,⟨⟨Z153,Z1008,(R u110 (R u106 Z2148 106) 110),(R u110 Z3198 110)⟩,⟨(R u71 Z368 71),Z1177,Z2388,Z3519⟩,⟨Z635,(R u27 Z1565 27),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3926⟩,⟨(R u1 Z827 1),Z1852,(R u56 Z2815 56),Z4057⟩⟩,⟨⟨Z183,Z1051,Z2218,Z3263⟩,⟨(R u26 Z452 26),Z1225,Z2435,Z3613⟩,⟨(R u7 Z710 7),Z1637,Z2683,Z3954⟩,⟨(R u26 Z875 26),(R u101 Z1896 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R Z295 u69 69),Z1094,Z2276,Z3324⟩,⟨Z526,(R (R (R Z1443 u90 90) u91 91) u124 124),(R u57 Z2497 57),Z3696⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),Z2748,Z3978⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468860 ok2468860)
