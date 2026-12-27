import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11544002588) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 1302673) (lf 13423370312) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 68725718605853) (lf 17114783975)) (node (lf 118209782210711) (lf 140200686117047) (lf 1859683) (lf 141304224686305)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 57731139051561) (lf 3293515))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 1342130966160039970) (lf 14698569875) (lf 140203773485231)) (node (node (lf 11879456905) (lf 131954818023496) (lf 11879456905) (lf 11879456905)) (lf 100067571941522) (lf 139103322218653) (lf 17114833147)) (node (lf 6107144219) (lf 17248559295) (lf 55531981545509) (lf 3326211)) (node (lf 106113677893777) (lf 1925327) (lf 1049465172316979368) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 1409103) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 8191327264458147414166) (lf 132507191877809)) (node (node (lf 12013756563) (lf 17047347326) (lf 12013756563) (lf 12013756563)) (lf 12953395353) (lf 123710025195735) (lf 1153060609606910172)) (node (lf 990879889489084556) (lf 11953940561512800755716) (lf 56631493189671) (lf 3326231)) (node (lf 11476983971) (lf 15906480325) (lf 62129722712165) (lf 11275395112))) (node (node (node (lf 7379454317793297612932) (lf 15302312036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 6241869851) (lf 2023651)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 1024061) (lf 53332622934096) (lf 140204310388959)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 3309867)) (node (lf 125905692565637) (lf 53331750395977) (lf 130307900350637) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 97318390276241) (lf 68725987057741) (lf 16577781943)) (node (lf 13745371906056) (lf 140200551833759) (lf 7181492323) (lf 1157564759124345056)) (node (lf 53330676293649) (lf 647245) (lf 7047028777) (lf 3342673))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 95669055742114) (lf 6241689621) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 14362992726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 294932) (lf 1135028616763637916) (lf 17114816731)) (node (lf 120407194837147) (lf 1153027620231053472) (lf 468429893160960036) (lf 3227913)) (node (lf 123708011454617) (lf 1679437) (lf 7315742819) (lf 3195245))) (node (node (node (lf 9740061028098951421956) (lf 15302230116) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 4228243499) (lf 9076798001593970114710) (lf 8892402629997261095088)) (node (node (lf 1677893651) (lf 131955757547606) (lf 1677893651) (lf 1677893651)) (lf 8254890027) (lf 123710025162911) (lf 140754468831452)) (node (lf 2214846491) (lf 125907840311429) (lf 4353900032388126785574) (lf 3178785)) (node (lf 2751766563) (lf 15906480269) (lf 62129722662989) (lf 1597575))) (node (node (node (lf 95118293049477) (lf 17047142526) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 14832853203) (lf 2056371)) (node (node (lf 17044108140563) (lf 139654083887216) (lf 17044108140563) (lf 17044108140563)) (lf 68723839311901) (lf 123710025212121) (lf 9445881521099734106334)) (node (lf 14966841503) (lf 468418346611163204) (lf 57731273498697) (lf 3178821)) (node (lf 56627600613411) (lf 62128917192777) (lf 132507057823917) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 468400752277356552) (lf 8855446076609906933904) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 16913031292) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 8389369885) (lf 8389615723)) (node (lf 119307280507029) (lf 1581121) (lf 15772459235) (lf 3162371)) (node (lf 88521357631641) (lf 876623) (lf 132506789404873) (lf 3277149))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 50583038361620) (lf 508967238281003088)) (node (node (lf 5570207763) (lf 15302516836) (lf 5570207763) (lf 5570207763)) (lf 12282388647) (lf 69825498701911) (lf 68726792364093)) (node (lf 119857371898002) (lf 1859779) (lf 1062977070778040484) (lf 3244303)) (node (lf 2885984291) (lf 6241755205) (lf 4501501009324950700074) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 17047060606) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 123709622395033) (lf 1007735)) (node (node (lf 15944596496389) (lf 126458870415456) (lf 15944596496389) (lf 15944596496389)) (lf 67074370535450) (lf 140202699579551) (lf 572024230805094494)) (node (lf 2080595991) (lf 1630279) (lf 131407277777063) (lf 3326241)) (node (lf 6778331173) (lf 647239) (lf 13429734148749317144652) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 13893107776) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 14698569883) (lf 1126035161941164210)) (node (lf 1252047977422446610) (lf 4362592287) (lf 123709890961617) (lf 9445881518900173848766)) (node (lf 53328528793629) (lf 114912455614661) (lf 62129454243881) (lf 3227975)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 139104127590605) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815465) (lf 679955) (lf 140203907735783)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 123709890977949) (lf 8523833435)) (node (lf 119307817394313) (lf 35738289143840) (lf 15772442787) (lf 3252619)) (node (lf 123708011454623) (lf 1679555) (lf 132506789388457) (lf 3277151))) (node (node (node (lf 1368199) (lf 1491116) (lf 1368199) (lf 1368199)) (lf 1062946280693907596) (lf 531476438915366934) (lf 508966138500743216)) (node (node (lf 10403094675) (lf 16107823216) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 69825364418591) (lf 563017030879117372)) (node (lf 51131384569877) (lf 4899512325) (lf 1062977070777794724) (lf 3162391)) (node (lf 441375855776923683) (lf 14832771277) (lf 16040943787) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 1491023) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 123159866572952) (lf 1007699)) (node (node (lf 1677893637) (lf 126459138850916) (lf 1677893637) (lf 1677893637)) (lf 532541) (lf 53332690051153) (lf 572022031244836926)) (node (lf 10805829787) (lf 1468229559387799623) (lf 9076870068535266394278) (lf 3227943)) (node (lf 125905692565667) (lf 1695943) (lf 132507057873125) (lf 16107233392))) (node (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (lf 11216124835161333678096) (lf 6510321755) (lf 974935)) (node (lf 100615985504407) (lf 8523341871) (lf 9445746397716005191840) (lf 141304359002305)) (node (lf 35736342732825) (lf 119310502125705) (lf 7584161893) (lf 3162443)) (node (lf 127005875298467) (lf 132505178579145) (lf 9298240007368016167116) (lf 131951596797976))))) (node (node (node (node (node (lf 286739) (lf 12215091228) (lf 286739) (lf 286739)) (lf 1384489) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 6510321741) (lf 17114783959)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 6913040483) (lf 141304224686273)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 7584161865) (lf 3342667))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 96218878664867) (lf 981902380672499858) (lf 140203773452463)) (node (node (lf 11879587985) (lf 138551887888456) (lf 11879587985) (lf 11879587985)) (lf 4093943829) (lf 139103053652125) (lf 16980599019)) (node (lf 6107160603) (lf 17248559281) (lf 59930162274341) (lf 3350935)) (node (lf 123705863938193) (lf 1925315) (lf 1080992019110232232) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 1695916) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 9076798002144061571222) (lf 141303419347177)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 12886393000) (lf 140202833862875) (lf 140754468946156)) (node (lf 990878240020267148) (lf 125907840344261) (lf 61029808136231) (lf 3195163)) (node (lf 15235080355) (lf 13758931085) (lf 68727060930667) (lf 1409159))) (node (node (node (lf 86321394720901) (lf 15436529766) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6376087579) (lf 2023635)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 8389107741) (lf 53332622934048) (lf 140204310388927)) (node (lf 12819095707) (lf 1646665) (lf 1908841) (lf 3178801)) (node (lf 774711505958748292) (lf 62127843418185) (lf 139104127639725) (lf 11543969816)))) (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 468400752277372964) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 1695919) (lf 15302418532) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 53332555702301) (lf 16577650871)) (node (lf 17593863946248) (lf 864796144030826654) (lf 6913024035) (lf 1157564759124345024)) (node (lf 87045020344130017658339344) (lf 745549) (lf 132506789404901) (lf 3178845))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 128654538793122) (lf 6174687300) (lf 62129856946257)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 4026826772) (lf 1826911) (lf 1144052860663447770)) (node (lf 120407060603027) (lf 1614019) (lf 486445941139210276) (lf 3326217)) (node (lf 123708011454609) (lf 5436448837) (lf 7315742763) (lf 3309933))) (node (node (node (lf 9740205143287027277828) (lf 15436447846) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 7449468971) (lf 123709622509769) (lf 9445818464107209818288)) (node (node (lf 1677893651) (lf 138552827412566) (lf 1677893651) (lf 1677893651)) (lf 8254890011) (lf 140202833862815) (lf 2089087)) (node (lf 2214846487) (lf 1026932878649893058) (lf 4353927054535982366758) (lf 3211553)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 68727060930637) (lf 13422878792))) (node (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 14832853147) (lf 1859795)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 8389107741) (lf 123710025212113) (lf 9445881521099734106302)) (node (lf 8191210140627843104918) (lf 468414498119122952) (lf 57731273498665) (lf 3195205)) (node (lf 56628003282983) (lf 53331750363153) (lf 139104396091597) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 1728595) (lf 110621361578709332567638062)) (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 106114751733905) (lf 68725718491165) (lf 8389615707)) (node (lf 119307817394327) (lf 35738356162593) (lf 15369789603) (lf 3187075)) (node (lf 106113677910173) (lf 876635) (lf 132506789404841) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792728653582860428) (lf 6174572564) (lf 508967238281003056)) (node (node (lf 1812127763) (lf 15435874383) (lf 1812127763) (lf 1812127763)) (lf 12819292327) (lf 53332690001951) (lf 68727664902236)) (node (lf 1286173) (lf 1613893) (lf 8707908163813707907236) (lf 3260687)) (node (lf 6644080675) (lf 7315497029) (lf 16040960235) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 12886392896) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 123159866687688) (lf 974947)) (node (node (lf 1946361877) (lf 131956428636256) (lf 1946361877) (lf 1946361877)) (lf 549473243426537498) (lf 9371954918371161129118) (lf 572024230805094462)) (node (lf 4228112407) (lf 56630687899719) (lf 128108608413863) (lf 3178789)) (node (lf 55528088969221) (lf 778319) (lf 13429788193594314408012) (lf 15033491552))) (node (node (node (lf 253969) (lf 117660629778496) (lf 253969) (lf 253969)) (lf 62126769446929) (lf 16846119067) (lf 2023543)) (node (lf 87421443301523) (lf 8523358271) (lf 123709890961569) (lf 9408965512754617893054)) (node (lf 35736342749209) (lf 128106595147973) (lf 7047274569) (lf 3260743)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 139104127590573) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 6107619411) (lf 132507192058031)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 139103053766813) (lf 1040507)) (node (lf 14563942553) (lf 35738289045536) (lf 1876069) (lf 3260675)) (node (lf 88521223381137) (lf 1794253) (lf 128108474212521) (lf 3318163))) (node (node (node (lf 1630343) (lf 12886310976) (lf 1630343) (lf 1630343)) (lf 1062944631225090188) (lf 531472590289027094) (lf 141303419363561)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 12953510057) (lf 105784551419033653416149022) (lf 68726725247036)) (node (lf 720662262378037388) (lf 55530236715013) (lf 1892455) (lf 3211543)) (node (lf 11208532131) (lf 15906513101) (lf 15772442795) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 1695926) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 1794139) (lf 811091)) (node (node (lf 204821) (lf 131956697071716) (lf 204821) (lf 204821)) (lf 4362575901) (lf 53332690051105) (lf 141304358887647)) (node (lf 10805829783) (lf 127008023060679) (lf 8781695141208057757862) (lf 3309863)) (node (lf 95119098552453) (lf 1827023) (lf 139104396091627) (lf 16912539772))) (node (node (node (lf 647199) (lf 131954281152576) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 68725987057755) (lf 8523800679)) (node (lf 118208171548823) (lf 8523341855) (lf 9445746397716005126304) (lf 141304358904033)) (node (lf 53328528777241) (lf 128106595147913) (lf 62129454227497) (lf 3195211)) (node (lf 127005875364007) (lf 114912724066449) (lf 8855504637150434525356) (lf 138548666662936))))) (node (node (node (node (node (lf 141839281831940) (lf 105563585773596) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663461) (lf 123709085524113) (lf 69826572574823)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 8389402717) (lf 17114783927)) (node (lf 1253401) (lf 140200686117023) (lf 7181475939) (lf 141304224555201)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 7584161833) (lf 3211601))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 6241804309) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 139651399532616) (lf 14027071633) (lf 14027071633)) (lf 491556) (lf 1135030266232520908) (lf 16980599003)) (node (lf 10404368998033204142098) (lf 17248559265) (lf 486445941139456068) (lf 3178761)) (node (lf 123708011454621) (lf 1925339) (lf 1925227) (lf 3260771))) (node (node (node (lf 40134926016521) (lf 14362706006) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 9076770979996205891734) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12215189656) (lf 123710025195679) (lf 140754468946140)) (node (lf 990879889489035404) (lf 112713432342661) (lf 4353927054535982596166) (lf 3244315)) (node (lf 8338730055520019054755) (lf 15906611405) (lf 68726792478821) (lf 1491079))) (node (node (node (lf 95118293082253) (lf 16107618416) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 4501428942933745877018) (lf 2056419)) (node (node (lf 83572884127876) (lf 139653412798566) (lf 83572884127876) (lf 83572884127876)) (lf 4362575901) (lf 53332622835744) (lf 140204310257855)) (node (lf 14966579355) (lf 44535120453701) (lf 62129454243941) (lf 3309873)) (node (lf 1368103) (lf 62128917192781) (lf 139104396091621) (lf 12215058456)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 468396903785332744) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 68725987057693) (lf 2056315)) (node (lf 17593863929864) (lf 1144019871287591070) (lf 13060772241828668530722) (lf 1157564758318907584)) (node (lf 87046200935750735069642768) (lf 876621) (lf 128108608659657) (lf 3195229))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 95119232770189) (lf 6174687252) (lf 62129856946225)) (node (node (lf 1543675923) (lf 15034081376) (lf 1543675923) (lf 1543675923)) (lf 4026826772) (lf 53332690034775) (lf 2072701)) (node (lf 120407194820755) (lf 1630403) (lf 128108474179749) (lf 3162383)) (node (lf 1335331) (lf 6241787981) (lf 7449960547) (lf 3342701))) (node (node (node (lf 9740205152083120300036) (lf 16107536496) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 4228243495) (lf 123709622509721) (lf 9445818464106941382832)) (node (node (lf 1946329107) (lf 139652339056726) (lf 1946329107) (lf 1946329107)) (lf 34088887336986) (lf 140202699612375) (lf 69827243663423)) (node (lf 4228128799) (lf 918844288368394372) (lf 4353927053985891008550) (lf 3244321)) (node (lf 6778298403) (lf 1695823) (lf 68726792429645) (lf 1105999))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 14967070931) (lf 1859763)) (node (lf 47830836387863) (lf 1564735) (lf 123710025212065) (lf 9445881521099733975230)) (node (lf 1318945) (lf 468418346611163144) (lf 7584161895) (lf 3227973)) (node (lf 1324083581899038754) (lf 62127843385361) (lf 139104396091565) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 11342749833) (lf 712787) (lf 132507192090855)) (node (node (lf 5435957257) (lf 13422420040) (lf 5435957257) (lf 5435957257)) (lf 132504104607913) (lf 105181121531399715726917660) (lf 1024123)) (node (lf 14563877013) (lf 35738221944865) (lf 15772475619) (lf 3195139)) (node (lf 123705863954589) (lf 1486246157188972620) (lf 128108608430249) (lf 3211615))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 1761367) (lf 4169459615997977296944)) (node (node (lf 5570224147) (lf 15436734566) (lf 5570224147) (lf 5570224147)) (lf 12282290327) (lf 69825498701855) (lf 68727664902204)) (node (lf 51129237069845) (lf 5167980613) (lf 1044961022799544484) (lf 3293455)) (node (lf 2886000675) (lf 7315628109) (lf 15906726115) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 1597622) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 123159866687640) (lf 974931)) (node (node (lf 1946361877) (lf 138553498501216) (lf 1946361877) (lf 1946361877)) (lf 67074236170266) (lf 9371950412022486253726) (lf 572024230804963390)) (node (lf 6375596055) (lf 1468220762757857351) (lf 131407143297191) (lf 3195173)) (node (lf 6778298373) (lf 909391) (lf 13429788191944845590604) (lf 15301927012))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 11215908654132681310224) (lf 9224371956933029675162) (lf 1040503)) (node (lf 100615582834835) (lf 69823350956079) (lf 9445746397716005191888) (lf 141304359002353)) (node (lf 53328528793625) (lf 110514274869385) (lf 7047274537) (lf 3293511)) (node (lf 127005875314855) (lf 101553901350691461298487312) (lf 130307497500845) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 11544100904) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 14698602707) (lf 140203907735727)) (node (node (lf 9731940489) (lf 125357748158536) (lf 9731940489) (lf 9731940489)) (lf 12282388643) (lf 139103322218701) (lf 1007723)) (node (lf 7969714099905612644488) (lf 35738154827808) (lf 59930162520133) (lf 3285391)) (node (lf 106113677893785) (lf 1925325) (lf 132506789159081) (lf 3342687))) (node (node (node (lf 1122313) (lf 1597612) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 119311441748167) (lf 132507192074449)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 12953510041) (lf 105785658228184424664121374) (lf 141304224768237)) (node (lf 8117288054694580748428) (lf 6778626117) (lf 61029808365639) (lf 3227927)) (node (lf 11476967587) (lf 14027432077) (lf 9224444023324234498218) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 14362787926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 6376104027) (lf 67078128943186)) (node (node (lf 237589) (lf 138553766936676) (lf 237589) (lf 237589)) (lf 8389140541) (lf 53332689952801) (lf 141304358887615)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 3326247)) (node (lf 125905692598437) (lf 1958095) (lf 132507057873069) (lf 17046757502))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 8389369947) (lf 8523800663)) (node (lf 118209782161559) (lf 106115691372719) (lf 9445746397715736690848) (lf 141304358904001)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 7047258185) (lf 3244363)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 1957999) (lf 139648178307096))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 132505178546321) (lf 62129856897071)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 6510321693) (lf 16577781975)) (node (lf 17593863946260) (lf 140200551833775) (lf 6778806307) (lf 141303419248833)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 62129453998121) (lf 3244369))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 5570600981) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 14362001487) (lf 14027202705) (lf 14027202705)) (lf 491540) (lf 1008927827197264028) (lf 17114816747)) (node (lf 87421711769747) (lf 141300197630113) (lf 486445941139456036) (lf 3211529)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 7449976939) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 15033794656) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 9076798002144061472918) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 12886278296) (lf 140202833862871) (lf 139105000063196)) (node (lf 1302559) (lf 125907571875973) (lf 4353927054535982596134) (lf 3277083)) (node (lf 1351717) (lf 14832738445) (lf 68727060930661) (lf 12886007872))) (node (node (node (lf 112710479126669) (lf 16912924796) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 14967087323) (lf 2056403)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 8389140541) (lf 53332488618016) (lf 140203773386943)) (node (lf 12819095703) (lf 44535120437257) (lf 7047274597) (lf 3350935)) (node (lf 25841275035683) (lf 53331750395921) (lf 132507057823949) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 468400752277372936) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 8389369933) (lf 8523849851)) (node (lf 10268893333) (lf 1144019320927797406) (lf 15504023779) (lf 1157563658807279808)) (node (lf 87046201075363972919820304) (lf 745551) (lf 128108608659625) (lf 3244381))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 130304007577741) (lf 5503483924) (lf 62129722499121)) (node (node (lf 1812111379) (lf 15301640271) (lf 1812111379) (lf 1812111379)) (lf 12819292339) (lf 69825498701915) (lf 68727732019293)) (node (lf 86871888846994) (lf 1728707) (lf 1062977070778040516) (lf 3211535)) (node (lf 2617548835) (lf 7315529805) (lf 7449960491) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 16912842876) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 119311441666201) (lf 9445818463007429755056)) (node (node (lf 172051) (lf 125359358771296) (lf 172051) (lf 172051)) (lf 67074370535466) (lf 140202699612319) (lf 69826438225983)) (node (lf 6375612447) (lf 1026932878448541828) (lf 131407277777095) (lf 3277089)) (node (lf 2751766533) (lf 663631) (lf 13429788193594314408036) (lf 1695879))) (node (node (node (lf 918820095555379332) (lf 12885549120) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446953) (lf 14967070875) (lf 1728691)) (node (lf 1252017190694215698) (lf 4362592303) (lf 123710025113761) (lf 9445881521099197104318)) (node (lf 35736342749213) (lf 468418346611146760) (lf 62129454243913) (lf 3211591)) (node (lf 1324114368627269666) (lf 62128917192721) (lf 132507057627309) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 15637749925) (lf 745555) (lf 140203907735787)) (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 132503030800529) (lf 139103322218715) (lf 8523833451)) (node (lf 10805780617) (lf 35738289143856) (lf 15504007331) (lf 3227907)) (node (lf 123705863954585) (lf 1695949) (lf 132506789388489) (lf 3244383))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 531476438915366982) (lf 508967238012370992)) (node (node (lf 369309464572100627) (lf 16107044943) (lf 369309464572100627) (lf 369309464572100627)) (lf 105015642742935) (lf 69825364451415) (lf 68727664771132)) (node (lf 33537319477269) (lf 6778593349) (lf 1062975421309026468) (lf 3326223)) (node (lf 6644097059) (lf 14027432133) (lf 15906726059) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 13423263816) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 119311374549144) (lf 1007715)) (node (node (lf 1677893637) (lf 139653010145376) (lf 1677893637) (lf 1677893637)) (lf 67074370387994) (lf 1843297) (lf 572024230268092478)) (node (lf 6375858207) (lf 1468229558850879559) (lf 9076870068535266394310) (lf 3211559)) (node (lf 10773348921001831055364) (lf 1712335) (lf 13429788193594314358860) (lf 15436144742))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (lf 11216124826914795094032) (lf 1810525) (lf 974951)) (node (lf 118207768879251) (lf 69823350956063) (lf 8302034753247350751392) (lf 141304359002337)) (node (lf 53330676293663) (lf 114912455614601) (lf 57731273269289) (lf 3342663)) (node (lf 100617059360931) (lf 123709085556937) (lf 139104127393965) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 12215189544) (lf 2483101701) (lf 2483101701)) (lf 7181000739) (lf 14430134419) (lf 140203773485287)) (node (node (lf 14026940557) (lf 126457259802696) (lf 14026940557) (lf 14026940557)) (lf 12282388627) (lf 123709890863261) (lf 1007707)) (node (lf 1269787) (lf 12953575585) (lf 59930162520101) (lf 3293443)) (node (lf 123705863938201) (lf 1794255) (lf 1080992019110461608) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 13423181896) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 9076798002144061571270) (lf 141303419363505)) (node (node (lf 14161207443) (lf 17046683727) (lf 14161207443) (lf 14161207443)) (lf 12282306713) (lf 105785658223678075989245982) (lf 141304224768221)) (node (lf 990879889489084564) (lf 6778560517) (lf 61029808365607) (lf 3277079)) (node (lf 15235063971) (lf 14832738501) (lf 1941613) (lf 10470088732))) (node (node (node (lf 7379454313395251101828) (lf 15033876576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 6241869907) (lf 2056439)) (node (node (lf 172037) (lf 139653278580836) (lf 172037) (lf 172037)) (lf 499741) (lf 53332555735073) (lf 140204578693311)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 3195179)) (node (lf 125905424130181) (lf 1712209) (lf 139104127639781) (lf 85772107743256))) (node (node (node (lf 1216014783430770704) (lf 139650862661696) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 132503030849709) (lf 6241869853) (lf 7986798679)) (node (lf 118209782145171) (lf 106115691372703) (lf 9445746396616225063072) (lf 141304358772929)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 7047258153) (lf 3260747)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 62129856929895) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282e199836a9413031c1534a0783a226ca0b2c16502612816036823a9407060418e4a01890e10b24ffc415085927f61e1853693f7162c29848f381aa23ca4fcc3e909cd27de23b843282f30b6c0bc477d8efa0e520bcc179063127ce0408083061927c623b893893df105421549e78a0614924f2c6670cbe278e07e844493bf07941054161830e041a05ec0bd02c1276e06e84871271275e294865b085d260e19b894892730cdc21948f382f61046023810c85571a8444988c113061a8c33289db11e60aac208887f13ca275c0e389df1272237a4ebc2a9018e275a4f0c06d033a05124efc1c703a2214441b806d050e08f2208c6a1112623044c189df0822276a3bfc67711c90c9e332832688231a8416c88930d462304479898313660a9c0e380c710a201b411e814504ca278a193c59b0a610aae35088930d4623044ed88f3055623344c187dd0d1a0c9c1af89e50efe21fc16c89b3054e071c06389e6864f1a8444988c11306277c35088a513b60aac466889311821a8c47989ef10fe1044474858313061994364870511ae0fa44f0877f06a20da4199833711be14dc19381c7084e0aa23bfc6a1114a224c46086a311e6104447486c90e0a235c1f489f1032627cc25589a702d2139409f877f018e27d60e382a893e7199c32f843f089203ec22c49f18d4a1a84333865f09a610fc22484590222044c07b8131027d278635088c10d46199432f89e106d20d442ae855704c2189a4f0c66506660cdc4f049ef8d420b6444986a3118223cc4c1868d13660a9c0e380c713ca279a4f4c58f0a61260603681448a5b036c21744118e062602193c8c110a201b420883cb066614b4217823d018e0c9c0a244118822020c053890e93b71a844ed42ab8d420aac4edc81b0d7b0b7c47d42ab85561af435089e9018e105433c868d0cca19741548949038e0ccc4ed49e985561afc35e86a1112623044c189e905b221fc428806d028a0c9c0ce823d0ffa27b60e389eb81b60aa24f4c2ab0d7e1af435088931182260c34682a5038e279e428806d028608ec08f821d05a9275e06d87fd033a275c0a242ab8d42224c46086a30556037440d88f30d92279635088931182277c4c149e382da0c72155c6a1112623044c182ab13bf17dc42842ab882a10bc35086a3112623044c189df082a19e415549e18a5e237a4efc8c111260b7c40d885111e627762fb86c885570ccc34686650cba0aac0e389db8a4214dc46f477f912605b43ee877f0ffa038c070801910a2224c35188c111e61a944c1816d0cd2197c036823b028207040b082b910d11dfe44986a3118223cc4c1810510a201b411d8141047a02e413e822b0016039238ec3950e3a1dfa4ecc06d0479275e036885082c3058409849d5808e04224e9c3470a69274632b85269247065c49149cf8b0e0fa41b649cd8a1e1a1c1ad858d0ab9272e4c086c3077e260a4e4c5c70d69271e0af89c5814602324e1c1e103b200624e0c58d0a6926fe07d8442937b176c32249bb898226e620e843e85070a0c04649b78cca1baa4b1c6a112c50a1614c828501191de6203808c8e271c4c3bc8394936b03f41ad844493670b6415249b18a06149a4d7c7bb0e2926b61b0859506b926ae34786b493031b2436285db0bd626024d4c5a70b5a14924d3c16508de134a4d2c4150871268e1b5809506d11b6606d82a68daf1b6432886d693431a6c167499f8c3a0a0c326499d833a067c43a498788a2261a4cdc701129926662098442932f181431849958cca1b1a4c9c6f9126126461ad8448931f1dec1ca498d8582214a4c5c6f71313131c34186ec930f067c08e498589621b524c1c6a313031a941d3401d803e0074154497f8942067c201845109fd25f61818305011925ee24284e692f30b9c3fd497785ce213a4bac50f0a5d25ce41082bd103d25c617282ac92df17cc298496d8bca14c24b5c5bf08ee1b024b4c28b0bda193a4b3c3c1077e1b024b2c6a10d81258e30c86ea92c31cfc3b9c7b10ee5257e1ad86870889257634a86b692b715543794959857e214a4abc3010d0a1baa4aac5030ace14a24a9c01912a30cac1968382929f09540ae808c85030a04046494d8bda1b0a4a5c38507060edc1a74949882a10ba4a3c5e9051e100c383864e928b0ba435d49438d06110a3a1c7bb0e8525064a08287051621ea4a0c83b052a213249fc5f30d8524f60ee859b043524ee24384328ebf1eec3af4939868614da49bc6f710e924d614a864c8e731da43dc8738926701fc1ca872f0f761dea498c6a10d8524be243818109c524b608f82d09257143c2c78558925312c427149278b7e1b0a492c5e9052208f404f864e9247069c04649218aea227a48fc4130cb9247603f804d0e5a1ee439247378eee1c8e03f87230e6d246e03280a8923307041004917851e0ca248ac19903560232489c333085d24460e882a4921f08f411c81bd0455243620484fa9217019411e49098f4e174a483c18106312416002807f0e2a1eec3974719800a1c5e38c8716920700141ca87170f6e1df2254c3a50951240634a86b491ff102414b864c91fb1a5416e86b491f7037415348f980fe09dc47bc72d0f721d8a47ac1a506510e8e1d1801891e7126c25183a689170f9424584e691e3218c2b6886491df23bc46c856d11b523be2bc856711c123b6430857910c9) (q (ReplayFast.packedGroup 6 0x1ea641180188f4b20f400c47a3910200623cdc88500311d9e4418018865b0cb400c432f865e00621ccc39900310cae195801886630cc400c47218ece1c823aec7670eb91d463b387508e831d9c3a0472b8ece1caa1cac79b072901fe3cd807e800b1e6c00247758f361dd239ac7b10e691c6e3d8871a8a1b1edc28647598f6e1d6239ec7b70e791dc63db87708e631eec39847a18f76263a38ac7bb0e291e7e3dd87a88f1b1eec3c6476b8f761daa3c0c7b90f011cb63dc872c8f271ee43c9450d8f4614323c0c79f0a191cd63d2850c8e631e8428643958f020e5203fc73500fd1cb6396807e8e3f1cc403f40058e3e001238dc71b00091c86390800494b3296453049cb8e0e2a0a3bdc3d50ef5254619589ca929725444a54a4f8d02293a299c58f0a6526c62b389b0935b0cb44d649478b2e251a309c3d50c250fce1e783f28c230f5430844bf87a612fa25dc3d3097512f61e984bc87e30f3c1f843f5879e0fd24e3c3db138d0d36195834c80bf00d402f405d806a0172206c3d70819102e1eb840a881f0f5c2074103806e040a48cc259123107fe01c81fe8c4b0f7431241fd807207f2100c0390401134e1ed84d288470cbc211434b86560d2a313c3dd0c4d13561ed84d486c30cb41b0435d865a0d721afc32d06bd018601a8060934f0f6c4d3492d92fa1bfc26584478dde111c27d402d925a00b45734aed8c0a140c2a34aeb942e1ada574c6ff098e13e2573c2e111f6200c50a80db159f0af43ef4acd85d628762488a4a93871a1c1ad8556935f0d6c50e47338e6601fa17ec005135e1cea016cacf005a2a543f7402d959a24b45378acf005a0aec57383290dfe0bf434782e1142a1ad415280c701b616fc0e38aad028a04fc3f489d9046a019403489c295bf106432e42fd952a1ff2016c2fd05fe29940328141028a02e40728131001600b41d28ade95cf2b3c5108a15090a036c3f94ae5813218da571c6610a6d1c5638a800495c30b841524adf845608ca56ec5bf04692b6630286d2959f24b415e8acd925a2b341948acf0dfe216456488689387270c56c808c8b3f167c1c349c38252049c1d3801913862b6e113823495b3089411183a70256006256bc4850d652b365378acc95ab0cdc1b44ad38d2a0b8435a4ad1866e14aa567ca3f10bd2b361768a15018e04fc08f869505c20b4255fc0c71429267634a8ac4925b24b455f494f8146253a496c99d12592b1624286b6925b0b844968853147e21d45628acc9583050405c8144925b24b45604acb8a260712496c2e10d2a214c537892d15952b3636c87e6959721bc564887e925b1f1c438892d14b52b2617086751586292a563c6650ab1267651f899d15811c4600281d70e221ee43a94ac5958a28844378ac3891e11f417082a701be033c2128ac2958b19cc33a86790cee21fc439887901fa11342638943088219bc333895b92b60ae2561c2e10d2a197435a82a5036616a4481492d85da019415380c7125a04f2560ca7110092afe54a87e6957b131c201844b09e92aee148827f01192ae6067890481e703cc21080c49237015c48d47af844e071238bc125000a1c5c3a2477b872a18443bd87bb0f5d2ade255843e956b0f141e38238956700dc01c87dd0d0a0ae2558c0fd08812abe34786b2955b1f840e887f495570ee41e2864a9553074446d4aa78bd214e2548ca9104212a9625c84b712652a8e53a842a95430d444e74a9f8a2614da54ec6f30bfa18c254cca9900fd0d962708365086d2a6e03f818b15331cb43dc8748952f17a40ee8538952b036c50a46638c3e1baa223c3df0bfa18da220c4410cc6111a3aac7bb0ea92a4e343835b088d2a4601e811c8e671ec43994a8f87de09c431b49b78c3226dc51b4a8d8cea21a2545c1d110912a261e284a4950f19e442e491b880e246a535c5ef0c9529865308a6a869f0cac1a74a858b2218643264a8389da06ac48a897d0c3a1bba540c0db085929fe4be808d04fa0ca253ec0db13fd29ee17582a694f307441544a7781b610ca53ac65b084e14a2539c0f7088529c617588fa94df11dc510453383ba143c2994a6d81fa110a535c64d0c9e0f142d983a694d317f4369477f8cea1dfa533c66f0885299617f82fd0119298e33386e8924324842c4857310612986195832d06f92486490882494bf1f042c487ca94bb03744ff429381ba1f7a140c2930501296e183830901191bc620284fc8ddf1bc432f86ee89530e742544a5987ba0f5c3264a57823e04ea52ac6b714a719642154a51882a10ea527c1f30c461562526c5970a5d292e34786b6895b143c51b441b883612b421b4a498d1e1b52523c06503360512522c7b90e2200123b6c7b70ed9290e06d80dd0315290617586ba947f12145104a3d87d218da51dc33308551ca63db872893a31aec35982a313a128e634a86b2946f1a0430c8556946b1114223841d09a528ce34a848d0d6d28c640d82e510fd28be173887e8f071e0c1ca457b83a215ec1084a2d85b20a9a515c0d31419084e10982b894530b9447d4a2787d60db2512c48514471a5416e86b686f3110c1bc844894430b844ae4a1f81b6043250ec05b0705286e284850b12052866242842c942f19642164a1585c20a9a4f3c33713cd284e1f4836e94230d4c2a44a0f851a09f404648f784ea23dc03f4a0d85be0a9a397c72f00fd) (ReplayFast.packedGroup 6 0x83c127863683cf09a459c842f07622dbc32e826903ce14325b7c03f004e08420f3c1e70366082a286c50d0b5a16a4319450d84d21c4c3be87690a1a18dc31983e90a3a0d02286c2690c0e093c286852104152db645f86f910dd2d961d887a096a70f9424184e09697000c0008b5a876310b41d8842e8f231c743c884948f172b0439687330f161e6425d8415129210b41d884948e6319d4020810d0132025c03a85850c72083c31b82110b4e1814398479f8e2a1d5a398c1af0d361cc45a4879f16a61c540138433076a17525a4c75703dd1cc60d78419085e19740f785230e621d5a23fc7050e06234a090c417024211fc560846495f32b0425d4541821a00fc208872d0ed21cbc2c2869b0cea15045a589ff16922522313c6870b1a189a1c9c39301b60aac57c8b6496d70bc418c4b6984ce0bbc18b4b6796ce21fc37a887a96cf1be438188e896cb0aa40e88b630df220ec5af887696c7214446f8b5f8be61b1a5adc58516721cbc38f87350e2a1dc402389d507d20dbc1b6841901d60cd41ac8b5f0cb92d3e34d8b4d1666041a1c9c39315f30c44163417382e605540834ac1882e1174216478d896203c23c0c541019603645ab87148a832ce45a74463882e11e42578464872719d434d80db054e0aa416f81c9039e074456080b300ea01cc0208109021a025c04c860d0cba10b42178463076216241b6820f0a8207bc3ab878d0e620e4c24a460d882a106429fc2fd01e1118e33a865d085a10bc1d883410ed21db43c78495072611743c086d10aea14fc10740b38d362d743068411020e2ccc39a82f916aa1b54369860f15f2118c0594b338d36055459947358e5a1cbc3b48715083210b421783b10681183634d8b5d169a063c5a3874d0e9e0be438c86d30832183c30687350cb92d360a6814f0da92d1e54c818e958319d406d869b055207440e781c9054e0b7c5ae8b5916722c1c5608411020e2d3417c8b550da6183c57c80b381661c5a560c0db0cea2c1c5ac82a903a2073c0e481c7054e0b7c34d8b5d16b62d8417c86d3168e183c38188791076201443b858b15812d8659c872d00fe1cbc5a687630eb61c542c4804704f21064107865d085a07bc2418b5f8a121e825adc0db0cea2c1c5ac869b0552073c0e48b5d16aa2d6a5aec3d507a61b425adcb390e5e1c5420c842d0906136c3d086010da12d2e083810d16722c1c01f872f0e661dac5a7873f169603c25acc69b096a2cca5abc1cb0a0e29d432e4b138c7218cc1f28b1296ab1a6c17c86090da52d3e5a98b3b169e275a5a9c1cb03a61c5420c865d0a4210ba5a8cb3b0a562d3e19e87a0969b1cbc3b5871516971064216842f1693120c1a04b478daa1b4c1e984db086610b41998419169226542f98b47109926564ca85369693236c5a3c60912092d064148b40968b036c5164b4385e61b525a0c00d002e00543d44b3f85e62c8259ec6050cf61b4259dc5c10a0a149a59cc41708f210b259bc32105712cd630085c10c652cce17d86d4949b0d0c5264b31868616342974b2f810e020414d4b2d8d46177c3634afb90e22bea595c415140129860068a6095eb17b42f185f70d8a22e43528af5002a005c00c4b2986a217f42ab4ac190e217cc36386650d461a942978531006207643e5801500da2b02593c2f505ee1c7a2b5c5030ad6149a592c69b05e62612403c85b002e003400a8806940303545004b238d362612590c69b15b1189e1ad850f139a155c130862703fa16cc0dd8530963f033c06f890284af095c3124b1d88f2120c3c14b1b8bfa18ca58cc2f3062d2c5e0c48b158392073c55c43e187d60f845844b138c021e824c2c67d13092b6633d8ad896231c7c3b88356961f1604586c33713ad2c2e2f686c8961312bc25a8932960f01040c2810c960b210c42685eb15e52c0e06d82a91086074436486c510921a8c35285f115e700345794b0184e2084257fc0150f6d2bf620c842c95f7005c00a800d0f95215636286a50d9217dc2f1887115ea005c42a4af98d361b4c16b824b0b5e01fc3d9861095cf2bd45734af787ca24ca3b0c441088600ec20e841f002e0cba002c0050ec2088257ac6c50d921a8c35285f700192bce00a80170f492bc6335843e95df09bc18d4ae78d8a1b2435186a50bee2a0e00b80150fd1298600b80150f7126662558998935b011c4e7498f867210ca48cc3d10e6e0d62449c6810c3e155a448c8271209223e13585c3126522363478a4906320c5c35b814f08ba12ec04b87230f39222e30f85150b79222622084430d0e0d7a443c5050cb92216283865c910720bc2e3883291031ffc0e888128ab7156c330855e90d7291438c87530efa17340eb4855802a1f2a00cc7d9003120f63e9886a90471f6c42a47e98f7a1fa2403c7c510791f2e3e388228f7f1f4440347bb8fae1eea3dcc7bf0f711ede3ea87b68f631f743d847a98f821ea23d2c7c30f491e8e3e587a28f9f0f644d643a78f9e0e9a3b3c7cd0ecd0cb601d832c8f9300e448c436187b20d821aec3d906b90d7e1ec835e8f371f3c3cd435987a20d621abc3d106ad0d561e88354874f1f241d34017802e0e9a006c00d074d005600a83a68033223c00c486b9112006242ac89100311fa63f48018907b215400c482390d60062403c88700311eee44680188f73201c00c47b7911600623d8c8930031))) (q (q (ReplayFast.packedGroup 6 0x2d042fb881c803b1f8441a801d0e0602ce5a28820803b1f8441a88330252208437c8705106e20b406d867516b22d544138b39055202cc1f78185021a139c00e809309062e4c31b8601072a1eac2ea81cd15cd02ce59c867516b22d5434d872f0e5a1d8c13a8b710f42180431b86d107d2137405941478d0e2642059c67516aa0434059810682532d143f041218bfe1512059c71f123a1cf40008021129203c2039c1210ff601cc05985630afe161446e88e7168a21f406d88670fb622f4154884f038e0a3c4928a65065102ce03981210ff61f6c45e8a8f10fa02cc06d86d90552213c16f81c703a2219c147881911ba0ca42f4890b14c902ce3fd88e7025219d434d80b305f62ccc5ac8b4d0daa235408584ab0972011c27c88cb0896228a059c67516aa1a6c45d80db0db20aa439882df039e07240e88b5b016504a63fd80db10fa23ac3ed88bd0252051c4278a0f173504a6475887d025209945cd41298ff621f447388eb03ce04a447388d510fa1f6c45e884f088e0a34194830110cd111e4968a7e825323ac43e88bb16e22ce458386d90552213c16f81c7039e07240e881291031079e3ed88bd10ce0c04194826503ce051c507884e83cf219c18086791196079c46a84c7088d2a3e09089df968a1fea4e7c4c709f527061aa8548921b165c1a64735898e243452d86ee82c301a4019407382421fec03985630afe16242ba858511ba228c47188e70a1e2d1443e87070dfa2354475867502c20bec37e88eb11462374287870711aa058417c88bb01b62c1c15481cf043f072439a41618d361b4c59185fd1386232a05ac211035e083a039c121016a01ca0a8c67516b101ce3fd89c101b601cc47388bb139e23ac37d86fd11aa21f40ba8b39151e05840b98af5082204340a884e309ca00fc1d6821e939f19d45a749c191ce1fec3ed88bd1176036c36c8b4505520b7c427887d038e073c0e481d110320a3c38386fd11ba235447585e9160e19d434d8235047a2d84433821d00ca08fc17c8a65011a1b5459182d70956232c08f810102d51e4e0bd81068e1307bc10740b582421fec45d80db0db22d1415482df039e07240e889c1167202d40ba8a8f143e2bd408382090e3205445b8877d0d3a0b5c2d785ab0c6502d606d8b450db20b7c15481cf039207444e08b07167222ec384826904121cd438f8109139e1c6405a80eb0762246433b8792938321f446a86ff11d619d439880b28e131b6416f881901b60aa40e881c9039e071c5a2887d109e18a445d84d716722c1c5b8870903ce04a63c9850d02521e0c38987210ed210641a0852c825314344518b3911ba169430181290c6618dc1c985bf07be0d0c03683ca8f271c8c5ad869d0f05079e06d8b070552074446e81c9039e22ec33c86770f2614340f388a28f272c0c39a41e78cf219dc4e088cb11c6071c4ef89cc82532dc428686cb11761a7409481e71032105449d848702f62dbc1a084e30ed21e4c25f41298d5208fc3ed88bd11761a7430181e70c66104c20a85bf1196133423a8129141e242c04649c18caa19dc21788e30666143c4e04b03923226b257fcb3b16a217243d04af5819603a40834ae78b92170429187830e421064065842e872722f400b800d002a208a090c39302421fbc57387e295071a9435187ef001a2a0a090c393024115062f286c0824304842a04ac18d461a9457d43f189760fc22a0c5410d911e06582875f8bda17dc00c45418d8a1a8c3528af5160912ee2f285f1003322e400b800d002a00621f8c8db116217ac00b800d15fd061e0c385ed16f5088633c89a4830f21342f2884882432e5c06d86750b0a1a6c5ae8b550e622d3c39787230f3a061c1f882ed05e61b242df8b030242099419441878b0a19d45aa8b4f0d362d74398872f167215040c3822105da1b242df8b1304ca0ca458142218cea16145a7869b16aa2d74398872f0a822ce40bd87430f022d2c092875f0da60b5c3008221039227aa1f8cb5d0daa1b4c56084bb0c0210545b241218e461e24397869b0c7218cc5be83f10c0210443d08121168d215642a883a96072e642f98b0297370ca418082c4973329e443b4b9785561b125c8c26f10752bbe0e58526951f05d44cac153020d0e4e1c98b9115de1f9c38287f30cea1c0c3fc858516b22d5434d8995018e03743f187df028a04fc034806d023e118c54186c70fda16fc2f98b930fea2ab41388b510e5d2a0e3f786a30d4a2a0a4cacaef0fce1c143f986750e061fe42c28b5916aa1fb459c82a90fc6071c55681c9039e17cc4ca8333085e10cc20c84830e2a1c843c1872f0c022a3a5cac17f09cd2e4e31c8b1307de1cba5c8caef0d360bcc5c887f90e021fcc48387df145a031c09f811f05b20b42483c2db120d2e465778b8f85e62e361378b8b85b20c5a5c4c3b10f212bbe3f687fd0df21bdc37a87e70fe61fe41378aef17120b644d980cf01be2da418e81c90e2a06243974b89945a1f9a501c2db14052bbe178817715dd2e1e23c84e2970b1be438288d6926f24dc43f4b83970223a438088d697031bdc37a88d296ff0f3c1ea863696fb0eb41d5843296f717cc46d4b79830e2dca3c3c32f066219c210fc3f30f0e1e1438c87a10d3a087c16b4b778f061c4c390876916eb22141a04b73879e0f4c2724b7187ca120c31c83b308651436134804707d2) (ReplayFast.packedGroup 6 0x80c03949b5889e26d2519c2e314652b6e1348be2936f1a044db4ac98d262b224f3c5e115b515a62b489e6982b1a0c60a49e38d16278a4fdc50f13f5118e34c84629663143c5984a4d8bce2932611c68b18cd30762c88c1c970b1794611475f8bc61d7a25dc5df097524de5c2893691171a9c4454c818e062c2a449c51511252bce4218af28f9f00ec3e7436180760d821afc03b06bd2b6e0ec8ada98ff0c5c18e82ef18fb062438f4c71918200346384c7b85ce2d8c4754121882e1064390812098f307040ff41218eee1e0c1aa812098ef11dc2154a318352067c5184c758bc61b0a639c5bf0d750cee19d81d50a5131c64608017002a1ec2254c62506be101427e84f5034612a25e9c5e30d9111b60b4846d09a515be2b7835317a610ea330c6610a6131be0fa8689177131b62f9823c975b12c42578bac9773163c5dc4c6b86660da2621c1cd18850d7601d835c97b312c45ec4c6989461b224e2c56f0c0a2712633c41f01fe1122632c3eb0312139a508c5690a062842631cc4917ed318634786d085eb19ec17a860f0da51ce6216842b173e037c06783410e7203ba62fc29d053e1f2a482c61d0dd5159633d856486270f741ed86e88483062418982cf0362090448249518bca254436186650a6d317626186a90dd9316e00581fe869f00a41a74c59892227fa62bc29d0659315617582e510f929864068a6098a70b9c628c26f062d27161a9867d0962151432b86d082b305644e2455f8d0e16541ad855e989f096c12f81c4989b17cc4c941e78d521a0c0f34a6387b20f6c1ee868314c611224fec3c913f90a8600b82a08843108405c84748543005400683a705421e1a625ca170d65312634885c50d69311e2178c458cb61492621c52315ce105c2174c4187d213825b8c50516e130fe3028546987b171c35d4c3b85d630e606982a698671a046194bf989022fe261bc2eb054930d623b86c892c7185c4ab47798d42304c3408963050a0c0c3bc4c338c460c0c3754c31848a139c271809b02ae1c7a3acc7590e3d03360668718985f1bd43408962985b1c044b44c27839a07546134c2b819a0a9a614c1cd0e31309e15380cd0e29309635086f50d89308e2c58974984303744c14c1f894617ac3634c1b8342306a60ec6150a2a270a60dc19301192a1628785e903ba14c23bcca8518261de260cc093012a18e260bc477003912b62c584ac982b131c37d86e89827186434086e902d21baa608c09501221392607c4510e6930361a98436981703544ff4c098856196435c4c078516191a602c1cd0549223e13985cb111d12f63ca84bc9807071c29a4c01898e10fc2208667083e040c0b386ec97ff104c2154bfd890a138a5fdc47b17f31a4c35b4bf78d6e1ad41da847b0ef92fd6136818906392ea62558ba897e703241534bf1838e2a9a5f7c1d10a5512de25b867d0c0a1b425f1c57117c52fb6135888f12661a4435a4beb8c1218044994be9882a2f9e06d8a18932f0fa42b7899683b7076c034823d046616dc1154be5808a0fb45764be38c0e18da056c0ad01dd2bb62b7835306d915962b28aec97c319ac33089e297bf0a7434481f905712f7636286430d8d2f6e36386650a612f661f484e497972f2c2974bd58d2e2f525ebc415086d2f5634c893297a7196c2a24bd18a2a19c25e7c6990da12bde1f78af6979b099431b456b83a215aa58fc47909062c7a5e5c03106992f261a98544978f0fa42c38636978b12c42704bc381b629e25e0c6a50d892efe2f286c312a219942974bbd877e14e25d4cba90dd12eee0ec81e107452ee6287855c976f0aac2a0496d8b3225b25dac69510cd2ece0bb83189763195420a84190a921c545d7c76f06a90a5e0ea82a885070a5c1414af5839e2bd25d6c3550ee21df2068c5470a8a07ac06847378b82240a068c73706a900fe01f80d1021929ae14e829f06551006148840114d52eae31086ea975317f42a24ba78cfa12c43684ba58b8e23f2594c67d086e2ca43684ba388662ce419a8932974309840fe4b13866e1604582c5250cb610aa564c47d0d6d257e07f841f12bd25ee1f7818512f5273e37f89ce9587106421747359626007434a8b050f7a1fb43f782e1142a0a9451086b5019e037c0e4848508fa123c56187190fe62b2433c86770efa1ff43f287f10fee170c39a87f8973f052c0aa84e282930bc40a48318973b093c123820a829305241684b9b8a4219725ccc9d5029610425bdc36911292dc63be85070e311cd630c873496df0a3c0164b65890a292a5b0c3b30ba12d6e13382f5062d2d4612889329627007458287ed1626288424287f315921bfc3fe4b4b867e074c4eb4b138fda1a543f382dd142a26cc51086b5019e037c0e48485076a11f439087f315921e0c3fe85c30df61fe2582ca9500392c0e34a85c30d692bd63978aef83921c522e8c5d1072a1eaa547c417085526460d9865c925b18043694925808e0db2485c48f0b961aca39ec3cf07a61382398c3cf07aa18c2223c50715dd09d6287858d0a6104a64578932803b01cc00e87e1106a111c09480730fc220d400e84470af220bc13a86c88e5b0c044c444478ac620d45a288210e0620cc2bc856d105e20c428780db0552071c4b7881c84eb17cc40e41e7883a19c2094c8330d921b142f585db0d4a2d0200ec01d106a1b2436286a30d4a)) (q (ReplayFast.packedGroup 6 0xa6c13786650d2a09241eb83db07ba1ad42df85c71162210c18b831d0d6e288c298853705da05b423b86ef0e1e13dc60785a307b207e43cd822b005608da064cb8b011221c416e8139011221c413783db07ba0c5c17682f3196e2302044cb8b0d2a337c044813917160f341cf83a1072e1ad42e585c3142a0a9451080c70392073c23b80cd14c204fc66981a50fde22b40648bf6819b2e2c1e68bf90199337e1708b8a99bb0b745c5424997160b845c5813919ba172c58180ab079a1a5435b8249054a11844544cdd92022e2a663c5cb09261aea044c11f073e022409880ab04932e2c34a813905c2285416a82d116060a9401181b104920012650c2e113912e2e42d8b8b10e20af445e8cc70cca2e2c43882030fde210c06d82a9038e074445885f30a6e0ccc4fb8ca09997039c1104cc7998e1a144608cdd19961fba66ecb8b057a21c2663cb8b10e2331c15e87ee998f22f45c58871198e2304665c1390cea2d545c58871117a0f341cf83a107ae0f6c1cb8a2b14c2210c66588ad16b23374664841913d6036c6458b070e3d33765af8bc31161336e23b89fe997305ec27147598eb207ba5c5c8bd10b604e41378b8b16330bb465c8b1899a3033c1534cb987b60f743508cb78d0a1bca58cc2f31181298e0b688b984061cd2454cc8b0ef9192628381b8856f07040fe4139915222f415b8a6307ba0f5c09c88b90c8a1c1c43886490df6230413282dd1631298e45c82b702720f5c1ee8649115222f45318cd1196e0b9c66f8870996f20a445e8695115a09941e6839f01120e841cb86b708ee12345308843051e21c418e816d02ee04fc63f89b3026202ac6454c0188ee04fa531c0c7142a22f2454c2b7027222e41eb83dd0c92191438186f5118221c413282d916310c4e32b8546856f298c15b88bd11520f5c09c83dd11721c04325826510b60c4c60088c0980b12843644c01873e0e841eb83db072e0bcc18d831702da13ec25082db14c122a615b8a6310b622e445e8c01115a0c4c45488c0944707840ec879a91530f345ac89b3145a0b64179869b05a2008c18b8319015e0902189c68506250ade53182e71172288c66e82b711523014156c0df055930160ea81cf1162166441448a9945a0b9c65c88c1196e0ed423b88b9079a0e7c1d083d707b60e5c06e80cf01b611f453087ef033e13dc22688a919b61df42e88c050e3133765318a2511590ade33a82b70df6230266dc5630b52169c2e288b10b2e162c44b8bc9116932e609c88b907ae0f6c1ee86fb0c961bbc1328cb899b306243914cd5866e2952668c28b10850f661ec83dd0cca197c2b04a6390b621c415e87ef108621c409c88b907ae0f74147864b0e062a5445e4139917233644218139117216fc1cf8cda856f0f641ed83dd0ce619d433b8679118222d442d88a90dde33545318665056e1582600c6730cea0c4c4604139873e0e843c081388c871a0c6004139917216fc6688cdd0c8622c445e81390ad622d209cc591112e1a546708695073e0e841eb83db072e1ad4359847709f605b466981a50fde298402381390219338656b88ac99bb16fc45c8cdd19c21bf43838703118222b445e868f15ad33861eb83dd0c9a337e147884299bb16fc45c839f1086336e3af8c3111fa21c266cc5e910850336066877c99a322e442185e9116220a42df8cd905160f741eb864d0b26334445a4cd99172210c1cf875f186216fc34a86b30d6a0b744388707090a22b266bc1f510b50c4e35086f506253356342831299a70e7c1d0839703520674456848d14c133462ce8569112d333e2df88fc999b128c24d801699971c140d284a109f5332623b8a80998f1be41894cc589421b12661c1d111b133061738b64997f131c1ae47ab819e1c521cac3950f56175217ec0df019e0bf40564cbd86b2289a65dc2e710a532e61768316847308e411985bf038e149a554caa9106532de17389aa996b0764657823a996720b413788d2995f17846574cb18bee178c00b4caf8bea005a656c6c3078a1b12655c6510d69289e0228a26995317cc35286c694ff05040328a7e9887036c14b8c430551032e0658afc994f18ac30484e709c206145844ca58d3212bc368862b09c132863648c93864a1cd25cbc4a1172d2afe649883919022afc0d28bb5194a32046508866994b3204651c2e110cd3286562885e97ef1c645fb4add8c9a0eec3234abf99262afc09f811f1072320443382e1176a0a3c16a82a50d6a08740e38adc957f324c41c8c81157e219a64fc25b046532762be8c9b866e311a64cc6d504a21b423d9c07f0f652e760e38b9c992729bc6498866921b14dc29883bf1219324e24d84a31926325e3518806992b058c0984c938e061b143618c1f093632462ed8806991f176c3614a73898e107c5394c8d8b9a122624486ba9917073c0e4871899131a042ad85570cca145c4ab8c3303f9321e3958776990b131c22684f895332a640c64c8380da0502633c61d0c8d30c62f785dd07252fb6335852e895315e431b4083810612a24dac68b13692fae1ec83dd0ab52f8e1398bec8f170f4c3c544a9807612a25d8c65b17612dce5b98c3087c30f4c1f04af787aa2faa552c3cf15ed161e1e98aa48a1b161c286467d8cfa1b42584c3d316112eb61e98bac950b162c54241db8016076a25bc699096d1de637a877880e7) (ReplayFast.packedGroup 6 0x2012027c12f0caa0b64436831b10ee163c517402f825e07d44e786730b2a0d6c2af855d0c4619b428b82b901fe0404198808d009e018c62e80a3014e0e0401783fa98bb036c09789f50435315e33c8b9585b221ca544c5df0a6d29fe33b8679118d230632882a511821ad24e7ca8d139e0aec0974a7b89361b124e7c6750e6b2d1443f43d7883e19c21ddc29f18ad04be33a8a7f025e20dc33c882b103e0c041dd86ff13121a8454a8834877704bc41683d70775190e1ac8368877704bc53f8675106e207c33b8831106a1be40ba8679105619cc18086a10dda13346568b4082eb1a9c65b412f952a05d453f812f0776283c37f86a10c8626241808bc310c11cb622584fc8c8719e45e188c488eb0d6c32143bb94fe05d409786751786237a097c6730cee19e439a86ff01b604bc33486a10d4e1aa443388e311961f6c1c98301098e1bbc31184890776273c24f8cd287ff0b7c40c43bb87fe0eec1db808d12ea04042a882b8825f1bfc33c872d0dfe19dc3398cc5139629ec26389890dd20c0418288630a1e187c4038497083a079c23a80c1025d29ee37f86790cee19cc54388c70602255c62e861f0f7d272e24e8cba8e5b219c39688ca8f7f003400a80170f7d1cd633a88eb0e0a0e7e155893f10a105d632a80db02ea0e7c5f38a7b10210e7e39a817501b6338c33b89cb172a272c06d8a8913960e7c39a49cb8e6a19e433b8a7f0ce6272c46888c310be235418086f90d42255c376861f099a32b45dfc015001a005c41e49cb8e6a05d406d8a7f13962efc671c6a119a7283440c4bbf977e206447988a2977f195437c8a3599921b124e5c175146a19dc32a8a0110291cd60ba86750caa235c500881a82eb2a540ba43d781b6195450c4175939605d439a86a107ad1cd60ba8bbf02ea036c39a8a8994f2237239ac17513960e7e53f86f901b619e432a867314f22314430830112ae1bb430f84cd05522a0448a84770d9217dc4588015001a1eda0bac9cb0cf219dc53f81051512199435086a70d52235443388e311960e4c39a88a30cee238c06d8679073e05d42c588e68e6b1f6c39a4a89939629fc54488d50df224fc4234a899396036c33c867714fe338c5448ce510ce228c669817511cd339637c893f13261b1465685df09362bca671c67711c61be4670c93f10952a264e5867914fe041432a850f0b1a2a2443388cb0fb627340fd885b1502337e23b807295131be449f89930d8a32b42ef849b074e0054006801703c60cac29a49cb81b619d447589cb14f2237a4e5c6750556235c06d86790cee29fc1888a89114a337c49f89ca99bf05d45b34a89946a1dfa39ac9cd166207ec544885b0e6933762c4857f1139335e53787348a1b2afc43241758a1a05d44d64cd38dfa18644ab4ccd802a005c00687ba997717c44b24cb78c3e255a0bacb07082205d448c4c898dfa0d6c30c8591191132d630c8c1499630b7c5cb8804995f1a84655c5e50d8531ee48888c498370d7446384ad11911d66107824d0eb1303e1768b8c980718642c8864497ef0b9c1534beb943221f25dfc677172b2f0c46c4b8b8b2228da59fc0170f452c662c4858511412aee37a854094ff04141634a658b16210a52dc97d18f528d62c68a2f8a1e0e7a511c79b0dda1bac268861d0119283e1eb8834939719d4428497d91ae128440d4977914624fc41f49518936178c5a0410b82a6042a4a7c477027923060e388c0924719444e440838076131c4c486e901061e6a48aca8b103923062df8530917b09bc18e48b58b7e32aa042c08519990a0604282809163021465848ad810a32ba44bc08514fd223e0428cb482b302140ac4871810a2542150c0850541216e0428c1a8ef302143bc4843810a2efa141c08505050036042800c802b021400a4829810a283a3b0c0850ec1005e0428016901b021453247ef810a253a3cdc08514b51d56042897c8e1f02144e546ab810a2aea2ebc08514690a1604282848b9f02144914489810a2452046c085011911ae47182e710f1118665d886687f704ec0a2846b02610f764d38442870f25dc41d405180a20d141fd838687b728bc47543d98b8224ca1ebcbc311b90f36199852c830f061c42785e911cd0eb632882e713910e8627183ad09c90e362e7838d0bad0b3617982cc873f195406d852d05520ccc601431b866e14b2166c2d9063104e6139831a81930624139831c810b021443880c9117a0b644d98a2d0046031c06e80cf10b62c6440680c9117a0f5c1ed8317063205b409c88ad094213ec09f86f7023e230434d82d0827304e41358273079a05dc39782410e861c5434f812503620b321cbc3ef17290c9e39087768493040c22440cd850e00b2064c0c910e2021604282bb10b5032616e80c8810b021441440c982721a5406489c91161032606488b5010a20a42c78cd717d5032606688b101921a5409c808510520f6c1ee86770ada1ad42df85cb0b86210c0ee8149142a0a9435b802304920bb4177885b0d0a1bcc33283270a6e225c1998397063a0f3423e8933013202441b74397827202141e68273111e1cbc22f87550cba142c0eb42498d2a04e40a483cd05a20c5c230888e819b1a544e48138819304e459f88c08117172c24440898b961aea042c85b010a02244384085873e03245c586ad07421aac66e8085040604e4314808b0622)))) (q (q (ReplayFast.packedGroup 6 0x2f9c30f88448c5f013c37b8cb085870b1c31780a7009e080c1618673073e22d426380fd128611043378667007632d44ad82ed0f36023c62888b714612a4631183070de522d633c88cb05ce31ec33c865105ce229c1cf86771976071c0e781c9116a306c15380cf0e3233c245ac8b504e918be05382c7073e19cc35086f70c5e131c374861f0c46211401b80fd0b9e321424b849d100d211626386f71286110420e803b0b9e321424e800d0ec118be05382d90cf231ec1cf86f70d4219e449f8844814f029c550887703a20a940538aa110ee07443178b9710d918be5508875014e21dc0e8857f058e19e4439885301fa0e7c329835b15262f842558b8b10f629e40638ced0a4e10a427184e102da18bc5484aa1814e1d6616c87591222233a3acc2a701be033c15281d1039222bc3ac45fb81c62e52053c65106e2029c43a85fb15422b1443e4aa186e2029c43a839f058e214c028886d0d422a822fdc39f058e214c028886d0bf6013c550c85301fa19d45508a6590f62d9c5324aa18b1219541f48c770d8e11dc21689f909c2031c0b684ab023a110401e8aa098ef16fc2f98b910c71029e053885f05b22d2467488669693143c1cf86550d420a940e388390be62d7c29b8a3b88ee28ea053c3710a1e0b1c07e82d9014e31dc46a8b4911a6162c4604c77814e2e0615380df019e0a9467481c911761d6638c871519cd014607e835b136a257c2c689cd1526224c20e803903f607e4268832f011a014400640a781fa0e7c35087591692234c5c08619014d2d2633b826f0b0a22f4153816d018e047401e8c5115de02d4107824d16911d661cf86a10d5a03f4287851b0cee19543ac82a5038e2c660c389fb0a6e21341998c7716bd297e1018b1914be1bd4672475984de161445e82a702da05dc0c480c7023a00f46288b7f016a1d625cac19b02390dc633c887311862e541b88ce911950dc61cf86791a0e232437a83709a0f19e4453897c814f17940534cff955a00bc4d987e6858f080c1634cfb854e22f46288aef01ba05343b7874b06b2063404c804506d92a362fd89cf0fc61bdc49f4a318ca20b640a4857b96d215ea4bec65105b205245b480c90af72bbc397439f8cea00bc54687fd12fa2a3433a802f0ffa0af433a802f0ffa15ec1cf819f103628c447d439f99fe19d42bd816d19f623a4386867510fe22f41cf83da8af719d401787fd151a0af42bd4d058ca2340e1708ac499f30aac67c4d01855617cc29b81d903c21ec41ebc29f07ad33e6287858b19f20a740fc8671087a15722bdc57b19ff19d401787fd151a25f433a887f0cea33f650388de8af719d42bd88e919f719d42c5850f0cf22334546867319f6179467c89fb03b2214267dc67507b623044754cf98a1e1f742f28b85055627ec01887b114d60f5a52dc29d0f6125f615f88368af719d4314802f0ffa19e44668a8d057e20dc2bd844f089a229438688d712fa0e7c67988de92fb19d41ed8ce911d515ee33a887f04de25f446f8675005e1ff433c88cd151a03f453c80c7023a00f42bd497d8cea21fc45f865112fa0e7c1ed88eb19760a9c0678c8b19e10e7e33a839e92fb146c33a887f0c521c3438584d70556296c15380dd10a225f45af4a5b85ca296a097c6a9025d198e353866299ef322c19a877c85330a643274cf583c214da679c1d1172d301e2c98c0692cf1aa426686e8814f143c2c58b85138619143238967014e102a0b0c0e302c125be0ee896e99e31adc23e8cc499df00543f44ced8caa194c21782a30a5133ae0068015002e1eda4a8c7ff12a22072674c6511589288e31187ce941314dc1b98530930f015c5048986810703f422684c708820d7c22186670106288c20181a709f9339e3288b6902921cbc48dc26d18fd1bc62e786f085230a440cd891a99cb1a8430c858b0bca288c671c645095b029c3234371895a17945c2835d06e2300a669c5f30a6d33163288b0312161df265dc2e7054932de0fc855c95df0a9c1528023019e2bba120c1770481328e02b808c97d72fac41a4c5d84de2f1a60ac86108c2219c4918864972f194c5cb4beb8ca6237445181d1172f0cdc2c08528939f25e43f34239819e322a097c4cd0dd900be11c802f139e04bc33a86d90576328c37f82bb172e0b7c4014475889611d25f3c6a10dee1ba2563c6190b262b1a3e7c5610f9e1562578c58306d12b1e5638c14957f112c2ca835b15e2157211cc2390db1280630f85150ac108e6027802f0cea08e437b8b9700c508e616c887e805f04bc33b802f04720aec4314239805e04bc11c88978576217a11cc6d9005e04bc32a82bb04722f9c4334239825e273c01782bb0f8a195432986510df21a846198a0105da0c143aa828110720b7c49f880310c22afc42d806511da2a0411c8477043a225c08f82d694031a8437c8c330f8a2a1c32a86730dda1344140808d065206845008802805f00bc06d8a2f854e0b6443a402f8db219dc4e785fb005e0b6443c45fb8d42013e16c85fa805f00bc02745fb85c221f2027c0db0caa0b645f5402f945e00bc007800700220b643e5402f805e315c02789cf0f3604bc0fa859506b627342af80591126186436e8cad0d8617ec1448c5c805f00bc517c2d910a50c6e24d84a3100d00be0978c570cea19cc0fa804f0b2a0d6c2ae866d156600bc031c2d905be) (q (ReplayFast.packedGroup 6 0x18940ff88d90b6606ec50440a7898e03f422684430cce110401d86f717ce262413186f10f35023e025867710c600bc3fb82bd0cee012c01787f710c60afc33b804b10f220c40478cc31365023e025867710f2023c4708651014e238c2358ac4814f012c3bf86f5195d023e0258677106222cc4be4055818e28b2025c02f0ce60e7c0258055011e2a1c3f2881f0f8a04bc43282c1014d04be22684c70c32164c37d8cb5158e23fc377866704be26fc04640a7811e214c339839f150e00bc3f28055098e1f1431480a7182a1bdc5f382d9054e188c06e85cf1006128464240a7811e214c339839f150e00bc3f2804b103e01543e2850f0b1e0b6452785cf014e230443340a7898e1bdc5f389cb190a187c114408f811e0afc339839f00aa023c05382bb03ea2b1c01787f9005e1f9c09787f502ea1fec4e7892282eb00bc339808f03ea0154053839f098e2afc3f586550ca21a8437b898905da0cdc16c82a7018e0374168831908561f7c08f816d180104be0178673011e07d402a80a7073e131c55f87eb0b061fb40258651151a2ee41a8812f0ff60a9c06f86b7085211f41b589a3198a1ca4024412f83ea24ac30f850f098e1a8437b86ed139604dc15781e6811f0154025839f0cf200bc32886730fc220ac07e84c7089a11044a1803b0cde199c65a8a9112b620cc42282ed06021e6c410804f011e0a9c06f80cf062e09ac0a482cf136606c44484055825e01540ba412f86360aec18d82bf00aa00bc4e78055005e04bc3fd431b80aa012c32888351a0620b2161c36b13460122053c04b0cf200bc18d87f080ab015401787e50096207c4c680550ce60e7c543804b103e0cec432802f0fca0fd442b885f014e0b0c430433b8f8a1a8430c85930dea304c1418add12ce324432340a78afa194c19d802f0cf219dc1f4833719da032405343f5889e0d6c02d8595135e224c1c283b7100e13344dc42c38a1e163c4b7883880ab015415e8055057e0fd4176804b1042209c161882c87eb01541fa804b073e19e433b802f0ca60afc6178821106620b4244882f0af217ec41283e906760b640648337014d17ee07e8bdf057e012c1cf86750ce6113c4da895f152619bc3d484ab09a22acc15c805303f602342fd892f0ffd1226025839f185e0afc41986a10cf219dc01786730a1e0b6402888250b060fa415380df01920a9405381c7066610a429b84e10b7e12ac54e4051889e01421fac3f500a911ee0e389b287eb19e4025831b857e20aa02ac04b005e1f8402a82c785761f9a02ac02f0fe61fb402a82ed05870b6432882a701be0946067831706320904152413d815e090202ac02f00961f843f986790fe20e7c33a8673185e1fe416c813d0fea15e415380df019e032415281c7039a1f8c5228725009201543f58337142501560fa835b0abe1654311855d0cda145c55982b901fe04043f4808d00aa0a2410d413d8a1e163c4b787e2814f0da41b78359190e0122025c251014e012c1cf813d005e2a1c3f28867089a06a45378ae884a3012c1cf802f0cea19e409e80a7057a1bfc18082030fe21fec26389890dde19a43118ab30912335a114c497100d04f6053813d02eb217c6828866827b04f415e804a827b00bc05387fb05c204be67487f2814f029c1cf804b0df21a8461982030ca619cc09782bd027a21842bf81d114f203744018b970a4e215c2df835b0d920c6c44582b7140104f649f8838825f029c1cf804b0df21a8401786730fca0c040ba812f195a04de006801719dd029e0258679005e2a1c15e87f080970e7c33c8677005e1944053813d0096135c226844b0fda1f9c3f58589026e273c1fa87fa826f1a8437b8cb51312303c3fc404b809621d409b8d0510f904de025813d014e00bc3f3844f10da04dc6798876826f012c09e80a7005e1f9c227886d0b1221d41cf86790cee19d42878137054a2bbc53281c710761dbc1f485f306b231ac29b41378a1e1a842c488530cea1954328867314ca0fa463b86c708ee10b421589f909c2031c09b833302da12ac40285371522126c2518afb0c3e222c379821d037a0bb411482d7045a295a025c13d014e080c16c804b058e0b0c128844f19d22faa163c04b05b204f405386790cee1944163844f08f622ac46a889b0b120fd615380cf054a2bbc35a86b719161dbc3c283b508fa10a4662835906d2268c1fa447b85b2012c5c04371917a31440648c5d160605dc5a842c780960b6401787f30ff600bc3f6850f0ca223042c5814916d21ad435b87f90b86172c23d80c912650b0e01787f3119e113c679889a8097012c3ac4251840600bc67f404b85b22d24287851b073e1a8435682d9027a029c32a86730586113c52f82a5038e2c6415281c9039e071c15386790cee00bc45e8c51029a0374067804b108e226c57785f30ede1d2c29b8359031a0ccc4d1404b84de2dfc064804b07d2317463b82508097291438a87250e5e012c126820e84a314dc128833312320da2161c2d9014e00bc15281c70fc617cc13a8458827b029c1cf86790cee00bc43987f1027a135c22888990b120b6467988c519f6306a09ec67918ae0dc463d40a7873e19e433a8673058e029c161887310a6131c53980fd128611043378667083a00ec548895b0b9e0c243cd81310c5e211443e8a6f14e20a9c27b8805018e027c09e4845898e) (ReplayFast.packedGroup 6 0x237c0fb8223159505d603380fd0562019c07e817480cf019c2fd42679022096e1728c2b087a2d6c2bd4231905a22ac0828133046109460488a9884631a6c16c82cd16d2052454c82f3012e0c5a0e0ca291035019e03388bf106e070416c8221945a26cc17882ef019e322c48d871e83cf128c63841c1917e0b6451689b316d20c640678c8b02ee31f20dfc3531011019e03382b102eb0004592812b914e231c34d89b316b20b3451682f5162d045601a8ca281ff17942cb8530810b1a6c36a40678002113c1af868b022a046c033866d0cd219bc14f829d089204ac15684ab134e04fc09d8477093611ec03484e10f521e8c16c83e909120cec1fa875f1219019e08d81150002113c1af808514521ffc0338085089e0454000835f01fe0b641284085855a079c08d81150002113c1af806782561a2c0428067057206ec0e081c30105021633386a3037d020e338841d11621b1c3618235010a1c3431f85bc80cf03fc34582ed056606d4033808304420c340b48163089205d433587ae8443096c12a8c4f046a19ac2da81bf8892269c0ba41bd8be62a7a041c1bf037a08c43638085010616f20f3c2ad022a0004227835f01fe046c08a868b036e04ac0348a2d05b21d9c4d982cd019e2d6c17b81e682570b6409541b7836a0fec15c808703fd06d61fd81630275062e2ef86c30a5e16f431d870c829712c4110407f85d22872000c2bf000100ce2438a5c80030004019887510fe21bc29d810500fe21b4227887309620e7c11083570ede1ddc3a083a90296054c1b5826680ff00cc43a800110fe20845b2887d10de14ec1b1858907ba114c43b843516b20a9c152883b019e037c0e485f319161c840c58777197a1c7a000c063026600cc43a887f104221bc29d8105000201fc1b1844f10e612c41cf822106ae1dbc3bb82670e821a5c5d389850b5a054c56f80ee80ff00cc4108133000221d4437868908a621b407e858907ba21dc0da807f008a0fac51384e709ca0dbc1a88477090a12ac199887d08922e14333870d0d8906d6019887516b221fa03fc03310ea2084436858910fe21bc1ee88770a1e114c21a8133000214ec02782e1107617cc0c587230e3e1cbc03f89190f5a1d0c3b281b5038e0a8c64585370832244a0dac5890552033c06f8719036a082c13c83e913f210a41b441b58d3606d40db865d082e109409284e309ce27e416b83e1071a1b3c2d8418b8d362d5417c887b0da62e744fd400190ea21fc29d810503160d8c2278873096210541cf822106ae052c3b787770ed61d0405680ef076225240008a790681062e43a853b08a621b421a8589031601d404b8045144e02d41d0820e831721d4436858910fe21bc1ee887708a610d429d804f0d362d640c5874d0e9e1dc4399835916aa326443d84dd18d62e12019c0330bf7235c455882d05b22d6c1e4c3c9102230ac21e857b8af60c7418c826d164d15ee0b7817d0e3d10f664582a48793235c4168b5b11560414099869b05e60b340a48317012e2a621d0c1ef06b21dd43ad426789c60e8423c87a08473033c1d988a9054900ce01982d9047222fc41b83c9063a0c641368267136628b41788b14879322fc0bb81890af508e617b844f06c614ec0828239105612c41cf822106ae25841d442f785ee2eca1d4c0ad054d08e622783630a762d6c166817703120dc41cf88a70e3e26cc11c8a2c873f12c45eb437187a22c421b5c697130900ce01982ad85b228a440d87ff10160ab21a4cb5f073e0c6e1df834885a72c9446542b1964a20aa156c69b05e60b34035c9b3145a0c5c0e7806a8257207408c8b5b0d360b344d98b59145a2d741b5403388a600cc45f8837114a16241ee88df02560f6c4758ac5090a295435d86910d260cd41b885d082571a241558cf90e1a23a436183e918ed04660e782ac80670454019804f16ca20d445d8b5b16b20b344d98b171459031617388348067046c22980fd0d1200cc28b829d03f22f7c17680670ce210f42b080838bfa1a6c369406780261a8c3528c9502e900ce08d845301fa1a2429d8033001e0a7c20f8083018a047c095812708c600541d484a3028a0f2403386c70d920234346870d047e07ec31482b905da1b4c16c877b0b5e0b4a019c4530d120b64128848902320c6c33682b100660eec3d183f50aba162c19d40338d5a0fd415281c700660d24386833b12ed04663468b5d05e60b3408c89b28913073c4d9431b86360fd615382a5019e074434d82f3059a22bc12083168637143c338841d06361b0c363870d09460d221eec1d1066e14a41d68b0f0a0a141c58f43ad866e2a8c49c439f970a1c3449f436b8312072455c4349970a17941a6803113f50cee38686c50d8611dc24d85bf16260c6c5c788da86372e3c25d4251904e1ea434d82f300360944153425f99321dec3684229819e037c1204119945a0c5c035c0cf048100ce0358349006614dc08c83c50289079e6458c7c82eb021409f40ff883e03fc06289a71845023e14f841f01fe0f7406240838d462f42025c517196d00be339802f0cee012c53f877f0fee218c07e808f11a2131c226844100760d7c05380830dfe012c33b808f11a21dfc339802f0fee29fc226886301fa131c220803b06be029c04186fb11c2238c22186670cde19ac43c846b14e220544c3879b057e1bcc15c8261075a))) (q (q (ReplayFast.packedGroup 6 0x408788528053074c014405380a6070a07fc35b0d0e1634287862700e203fa0ddc0dd055210b420c8c8a82c305dc66c4153864e0d5a0a5c68f12162bda087c00110b205d2047c00110bd01c62ae855703762e8202ac099153100d604b810e80530cfc2944001857e00d443f88d7106e0004514881b00aa00a44668071006a097c43f4071919a229445f858910fe0f7420a81c518ca052c21684b3019e0b644d9805f96d22bd2014c68911ae03f4047802915260d6c4da85d708da06445ef87b100a6038c08e402981fa1a2441b88bf114a16241ee88df0a1e21440e2807100521ec402f89f317bd00a60148d0104f101c646f850f01fa1a2443f8851038a01c404187b117be07646278a2d061a031c0c8811c80e3038c0b0811d066605b40a9842a80ab00d443f88d7106e22fc08288e500aa1a2c466841500e20b644d98a2d17ea2da40e481d1039e033c0e28715085608a4259872e84bf33f420a825e80ab00d443f883711ae2394000810500aa233420a8071114a33f412fc85111ae146c0e2842b0666097c13cca2111d5097e43f82ab127e1c342cb8bf1136508a620a89a509c20eac39c41c588ee121411488ea80e3105445f857506a60f7420d843714a212cc0e28335067201c406782a7085a0f6c23b822985562d8a038ca1b01de01c42a441c593de13641b44055906e235c45f8a291036015404781c500a61ec40d682d9136628b45fa8b69039e033c38a872f03ff05dc5b541c5906e235c514881b10a2015407e81c50f62070c67e408f81c2023a0e2c8bf035a0b644d98a2d17ea2da40e780c7019e047438a816d16d61cba0e1c34702c307840b0405580aa0b320dac5470cae2cf20a9c99909c500d615f8034827b22cc0ba41118a2216f201ac035022101ae0a98438806b01ac4108035036e20ec5ac869b047221e4344886f020a04cc09e88730962105421b8ba70452326432e83510bfa120c23c85010b5a15842ab825f126607942b182711822083a09ec69b0d12000407e813d09561b540da82ed01c603845ef87ca827b21bc2218a930cce21b409e858907ba21da0dac6890002023c07e81330d3621bc08282290daa11dc1768bdf0f9601a40a281430322269c09884710885062e2388422829710541b289ee80d701ac413817480d71a6c1798b5d00d504f649f83490e1900d601a8111822221d2095cc2b0879044e03182a6821f026c27240358a7600040828035018e043c095882104721a6c506883b055220140e381d101c603840c588770f9621cc2f98513022614c41af85a313ca24345ee412b80aa00d601a812b01ce03f40a58872825700d434d8239036e208429d8001020a062c439868b011e0b34089c68b107615d43e381130956110c220866b0826199c20e83510cba0b4c281887b10ee307c07f8bbb15f5044e41d86ad026621bc59e86d1045221ec3058477090611e438987a70ba615ac43b8ca902262cb43328a4d15f5021e136871e80d70b640358318806b2c9401a40718e7607a438a40358a7600d4095882a80af12bc5c34035855a0bd417780010a760b3413c805301060bdc02b811708f61a2c04780fd006a01c2041c66f0776278a038c53b0d1603f4660808700020b3402b8053057207940ff8c79038601c41ba85351366020c28185670a91020e457813c80e314ec16680fd0d16278c4f28441082610744d3807113662454041883503a2237201ac0350d160abc159816902c6110c3358413083a0cbc0e280710676089c3b0806d03690cee48a89b285ef000429d82cd04f2014c08b847b0d16023c07e85d7022a0eec19681f70572313c3358379134e134c233813e80e314d42988333068622b42158071129d0bd6000853b059a1a2c07e827906f6278c220866f095611b415c81e505de158c2a4865716850bbe4d983d1027b04f45164279800203f413c811c85a7181434585450a96195c0f28ad90da20bb42558a6705710b3607e868b06be278c2eb84410cde021c040819108da047415c8c5b00bd0ac60d7854880030afc000413d80460b64179869b05a20b3409e831684f305b416641758d360bcc16c817484cf126c5df40678bd21aac11e400180ce000443f8875047321f40278b648453326427184e1169a026454d400180ce000411488d711a222ac41688d505ce1a3c17a83c884630c5c18c826d153108a60338229106e03145b288348453019c1148231117e0f6c47588cd158a121415386910d2627bc11c86ba846333041694229889e019c11488bf07b623ac4528ac5090a0a9c348869314aa033c67b82a48453019c66088bb009e1a6c1798175945a0b344d98229062d019e0338175036d070639f80ee836f201403188fa82eb019c410800110f215d40ba8873031721d443f8879082a0e7c34d8ba70a7a19720bac875104221bc34580fd089e0d7c43683dd10ee20ec0ba86670d461a9408d844915f6269c2518c8282eb113c1af80fd0d162d7c24d84a315f605d4337829f053a11243e589a709a6038c0348191027505d62888b5f08ee17cc07e868b023619c4209841f085610b419980c70a6e062c0ec822d036d044e36386c50bca1c32033c0670bf50446455882d0462099a033c06702ea0702033c0670226044407c80f5006e05d441b885107f609e40348a5a84f30fec4d9806900ca071c0e887b1011a) (ReplayFast.packedGroup 6 0x19d41d04627891e1742308c5a70c1f14242a2460b805e010a2fdc03511f10b6e2ce8c2c8097143c2c589fb0a5e012c018c0310655070638d81c082f317b460241738ae6159c44e4139919603f43fd4085810a0bcc06d8179010a19d409c82790742135c16d86ad02e5062e061818a85df003400b878685b718a433a82ee810b19d40424273822a0dfa042c2f30742135c042827310b21a6c2fd4273810a0bcc42c82db062e09bc17280850c520bcc17782731072207c431816f092a21821f5c33d0b920faa24ac58f0929021630582bf010909ce179827904e5021651483a109ae0bcc16c831718a209ac41383f50109182e1d084d705e628a434d87ed0bf72d5436a82d907eb0c6418b809707e9048620a812082df0b940b745d781be1eaa2e9c6870ba517562be8ad08b0f16542c343158e06210a0dec1d90379048632a8120810f0b940434241862a09022c0c601194d0f8633c83e0821b1a3c08643dd8b020f720e9c3d503a5174e22688448b6b080c6494055879e0152211c701084506d633d81b4825f1a0c097456f8cfe15ba033c00700cd029e34280a68b630f144a84587889e26ba1e4c67f079115ee33f8a108a6b126c65445138622013a280c68312cd12e6340866280971a2402541878a36061a15bc5ed1861096612c82b6892b143c4b743a98b0a1f82080c03702020232177cb4505dd05ce08686d502e6144a177c3a905de14021f9c33309290bbe43382bf0ff509ce1d084d70c0a1b5c18b8319029e09cc13582ef054d0ea61f988b70a02080c17982dd03071a3c36983a109ae060c18b82471119060e3478a490da60c5c18c84b9075104e60c1813887e70bcc16e868f0da60fcc35a45018a0220d45c788e6821b1a5c34c810c8a271b4c36a86090f15043632c810c8a030b9c36c82f30a0222dc419825b05ce1a3c1d084d7046114061798c53104e0b9c3478a4b121611f418b8319169a2f8a24ac47713dd08c611886d489131e9c2ea4367891e0d9a238c5bf0c8905be18b831904e609ac0b7446d802a003459f44538d461a945304443893a277221dc5f7100d108e2f6899b0d92127454143fb914e0f541e9867c87eb053c54c40b5816a1c221f9c62d062d08c65ad8319029e08c21f5cc4508610f8e1f1858687cf1a3c36943e18ac20d4421d43db889a2ac21e4c41518190ea604b824711f10e863658311008500ae015834c80cf0784033438d8bd2193a1bac0470b1208421b3c5cd0d650c9e55a83c715560974487409589460252086cb89142d0086243893b021a0084026430d8d7e01ca12fc5eb0d91023e54185f70fc5010e0008327008621f41ba808f10f6071c43a87e7090a1a3c06d886f15ae16fc5f48b39143210cc43984130666148c1d988770ba214e457185a70b16165c630845906be2ada047c32700021f9c43a804306ea097c43e80db011d087606d821c811f071c242868f10de2b5c2df85c30b96171c6538877194a10cc4bd808f0efa0ccc01389330eda14e412283410ac628f212fc87d01b6097c242868f10de2b5c3698b390866169c2918b6084bf12141c6421d9672032c454408f896a05345fe40438752010c000832710ea1f9c06d886f02261a6c17c82fb1076023c410825f10ee07340ea83db0e2a1cec3978185021a0c34083408f8fce21d406d8b3910de07240e78b07011e1cbc0658714836f17dc57d40958be21b1a021c32710ea00041d48043012a121c3f380db167221ec0e3808f10421a6c5ac86d51076250426d85ed036e08d40868877043a007c0e683db0e2e0b5a047c875090e20142418477038e023c1e4883a812b00043f3887501b621ec0e3842d0866032c32c8333004e1b4c36a84b507c22084026817b107625042f681b7046a21dc10e81cd05ae1c643a283a0809b10cc273810d012a2df41b383f3009a1cac3c443e190de07445838c8b10ee1c7c5c2860f10f10f6e56f852105590f263e386c70d4a1a8c57d806d140a2764129822b0026002c072814502b2050a1d8c5f317b5010e193887500021f9c1d4838d090611dc06d8b390c521c34364808f10422c8c590887310f2010c0fa8852811f16fc437808f10ee17cc41d438d81b62ce4437842d13fe104c32c88730daa1b4c56c84ab096a1824300887903a6139c0c28ba3071a21b408480e7028d0ea61938375800227ac3f340438d362c8436a86d306ea21e426d85fd0abe0434021886c86eb1b4c1ba86d48637150418d8b848743105c20c8124873f1c643c78494871b007c06d842d0866196420b86d30c122bdc10f833512390dee19e843286f3120c1f284e686eb12d457b436b9672240a1b2c4a3093604da1acc5110a610d26251833b8bee1b1a10fc01f01b607440208047043d0c9e0008327168a1fca193c2d90db200043f68174861b1e3460842f7839a1832047c57f03a20aa42958527004a033c5b84001811e00044344087863a04ac04342cd8632025c1238b4d153105be0b782cc85eb144454442ef81ba2a62169c86510ba271442b42cd8e5e309c15242b38d361972157c0df052d0ab60678ac2836f06dc12fc5f303ba097c24d84a315f61a8c288893f12da1c3213cc3d507a61b5a12fcbdb0d921664386410f83ba1982047c10f011d08a62588c4083a72a94308877b0f6a0f9c39141b58c0a06d20e2c0cf15f9070e07d8440821f)) (q (ReplayFast.packedGroup 6 0x1c7c3b681bd0682009c15441bd8e9e2cea0a5c03502a200bc26b83a1018e021c4708b3910961f5c0b684dd037a061426d802d02962f3226dc1bd030a0414017808711c2031c01a84db086613740b6815109ae0e8459c88b300e62d5447b8b930c6e0ecc2c041bd805e021c47080c7006a136c2198333038a13740a884d707422ce442588b30fee139440a80e301c21eec5aa8a21035a2a6c4718097037a2e4c31b88d90b4e0ecc2a344e5818e283201ac151005e135c3658043018e021c4708b3911662d4c27284df030a0fbc01a87f709c212141ca8a790bcb0b0441844df95ee1b443ba8a1709be18da272c08711c200bc5a98151018e2ce427283ef15ee0a4634d86d084d31d3c3be41778d8a1b2445a88a8827b09a45e34087810e21e409e817710620744148870315c2238a148c291102a0b7c09e8177122220c2148c177106204f40e8808710f222cc3eb83ad113e212c15480db0fee06741488917101a218a0bbc17710c5090617088e282ef021c15d8878827b236409e808710f20b84471817703030b7c40a413d91b204f440a808710f205dc4ce88e282ef17943818c6911521b0a092c12505a904f646c808710f20a940e3860f1149021e16c808680bf2fd402f4087827a239444688b3010e0c740bb8c7f13663344512874f11c6236435086f519c1021e51689b30046071c0438863116606046688a250482238c34686590bf6330c15f88308bf71bd42a086cf08ee126c2158ccd06660bd20c0c9b310c61a14459831905da09141788cd1144a238c35086f50dda12ac271803508ee1c7c2a0874f11b1021e43186850c5222cc40a8a030302241c176824514660bc447180870d421bd437684ab0bf523b62e38c4a919b1bd44b248c188ee28e245ac5f710951cae23b85bf155d1c3e392870f0e5522b624b8ccc88872344382844311521b1436184970bc63332454c6a50d463332186c6ad0619229651988e28b771a14350883111c223441378a03102a26cc41887d7038e330c42583490b7614d45af8ccd08ee0bd4288833314d62ffc33845bb838e20c40348cc30a6a17cc02980950476168c12d85bb1999224615f8862911b2d143fb488b942a1adc1da802f0cc610943d948718bb2179c0064317915a2a7a128c317041608440a6824d04a121165af884a88731c0c3614153887210dc07581528f6716a432e45c390fa1ce4437804f0f12071c0e781c90d2a1ecc35a85cb0b86198e66886628f671ecc43c8695005e21bc50a86b70c4e1ed6212865c8f6720ec43b887b0bd227ea39cc1d10f11117e22f865c86d715e406d89eb03aa073439c833d038a0daa3d6c50f13d11cce017841d087e26ec266800082cb11bc0b242b3805e0aca2d7c26904e21cca222c41f01ee1112125c24b0046268416886d30b5e06c405780048f571a9c5d543ff85c20ffa3d3c1b710751e8e30381eb0a951e7e138820e8f1f104c222478d8d2a19720dbc5e3036d1e2602782a48f0f2fa4439478581420e0206cc0d9131d1e0656084a31009182e305887e8eff053412846118d6a1adc1da86110ba1183e38188708bff17fc30742cf805e0aac350804284970be4167824b0da51dee0ee883a8eeb1b4436b824517a90e362cc838c8ecb1a9409843ad866e15f44eb80cf01be09741d6476383e6288a1cac6370c72169c1ca410b829a042a309c3d50f66184a3b0c5e70c9d0d662f083588eb7077417a47598d422aea3a7c1d518510b6e3a186c284bb120c23c842905b5076e0ed825d0dd5076e0348c9f03b5097603481db04ba08ca3a4c5c716351d1622487d085070a0c145800f000e00443d247438ebe1e042ed884c8e831bd44a6473981b6310c6234547867e240a25dc0d518b10dee241837a87e312ec1f885db11b505760ae830a8373286c2a385af03711cb602c83808e571bec55e47258df6100c263872c8e4712ac1e446279592195c28185090d6e189c35a471b99b61b1a38bc2ab0d851c262b685468de321942b188f10b0a23b4287896f103d1b3e2f584a312c90bbe1d3801505dd1ac640c849f11a919f61e986548cd705344ca46639592240a330c8a7126519561e88bd7114d0a8e14182a28ca319e45eb463f95923124499848f0b9a1aea044c48f011118b60498a1e87872d7434788ba85b72dc429442a380b202a213cc5db14c109de2be833719361ac4219402b878600aa12dcbcb0a6108c63cf80b480ff19d45ae407985e601e403f41798e0205e203fc62d00fe021443288390e02110c5858497192e266a0c1c47d151d01fe03f827909ae060c433407f80fe219a03cc62d04620b3403c825b057e20ba12dc08511b61c0412d881309422c2c424425b915e096a03cc2cd04620bcc31682770c7e28a403c8655080618bc3ff82db100101e638080850afa0cdc15680790ca216fc3648477086610ac1518a748ca30cdc2be85d50546311a03cc4d700f118fe380831103a218fc32889110caa18bc03146558e0220240bc883e8ca307442bf83370baa2c3c2df8a75186a10aa31fc0dd12e109de04282cd140e108a03cc31706320a9404b81cd03aa29143a48763031a01e413b4423857e20ca166c2310c5a02143fc84230fc508c6514867505e618b426b8311009e09e418b869b059a1b4a0c1c2dd0d1e19d40428231030518ee00780070fd118be380897e8c5b) (ReplayFast.packedGroup 6 0x156659480268aaf2cc4013427584ea009a2aac893004d154e29d89208a6714cc0134551946e009a2a7c9cd004d07ee0fd802683e707cc01345478aaa009a291c553004d07c60f8802683f307e4013435b86b6009a28bc61b004d14562a880268a1f188c01344e58c3e009a26fc615004d137628b802683eb07d401344db8a9e009a268c681004d13363438026891b164c013446b8b1e009a221c595004d108629d85a087d71a2401343db8b1a009a1ecc591004d0ef629d87c8876314ec31242018a7608021d3c561004d0dae2ad802686c31564013435f8aba009a190c557004d0a5e30c802684831454013420d8a1e009a0bbc53b06c1059629d835e8127162c013403b8a76168a01cc329050e0b1201bc3bd0819004610580930419003e06b8296800f1f1401b86850fba004400780070072092c3e540398f8a00e40bb87da807300e43e280370d0a1f7434d868b0fa219cc0088007001e00ec3828703107a1f64258816480771f1401b86850fba1a6c34587d10ce6197c0088007001e1b0c3628cad0942126c41e83a70962176c0b287d880730044003800f0f721f1400882bd06d500de3e28011000e003c1ec82bd0c7600dc51587b8806f00dc1ec8011000e003c3d882410df21a8401c87c2806f0f6412087c50022001c007869b07620b7c3d280370f7100e61a486c518ea126c1d34037802200bc15d82bd0f8218ec06d82a9038e07443ea85f30a6a183c3ec8165006e1b0c63486a3074d00de255803b007200440038037001e1c14190883d057212c4337874487631f141d883d98022001c00787cb049609040088007001e1ec435087cb0f8a0f6c3e986f707b10f6e1208011000e003c3d887cb07b61bd43ec87c50f9a2d143de82bf006a1f021edc2410022001c00787b10d421f2c3e283d9968a1ef415f87c1140e1f5449f87a486d728ac31d42418fb60dac12087c68763004415e86d90c750dae008836b168a18ea1b5c7db05ba1f143e682a701be0dac15f87c0872b131c1ed42418f8a05de54a82bd0f79059601d8039006e2cf436a86d10fae0bb42fe86890ac219b415c414b81720592072c2e31201021e06e8c58804f021c43c80e511c6212c0bb802711a2052c0438879035222cc3eb80cd1062060608c836a82ef090401388d1010e21e43828177004e2344250818086d71a5457086b50392222a043c08711c61a54188846b005e22cc15386b50d6e0a9406f84251322222a128c2510639021e12588e50d42009c46886f710960dac2f185f7010d0dae12588e5004e234437b8a2d01ba301440a42f384fe319a125c2d904430bcc34d802f145a092c4d9414b8fee036c110814a84ef036c13b86d884431fdc5a280e510f1052e50a88e281cb212c0138442810f22b436240438d0a1a8418086f90dd9009e0a580430fee009c23b808709ae00bc0728879000228841ca88e28297010c0a5417f8d36092a0b8c5290552109c15940e580861fdc15e88628087036c153802708ee021c47088b30482036c4f58433038e0ccc16f88150936128c66685a505ea0dac46c403585b208846284027810e238401a88ef11b2009c021848307d5010e01a88d9010e23bc470817f11c6039401382a9039a075459c88b30086311c1568736808700bc26b86cb008600d446c8cc31062021c47788e11166148c290817105821fda0b8c02f0d362d545ac8adf037a2e4c0c2862c804f021c470803511b223bc0bf88e302e22054072802f09ae1b2c02180271166036c06780df0fee067409f811f08c60ec453a825d08560cf45b882b28763330c2f2417f890a171c4e8817e81cb03943fb88e502e2205401387d70762067437c81450d92212c523822f0eaa0ca21d8c0e510f2052c3fb88e5010e135c1cac5bb10c50396472808711c200d446c80db02fe238c15580e482ff12144764171810e00d447788d911c20e5447184871452037443c81c513fe276c49d8b39085a0fac463889f0666104c1ec88e505560ec446c808711de0e5447186f9089e05c427184ab128603f4431417191b2021c47088b302e205fc0de823f08420c044314421889e1a0c37684ab09a213841ef82c1022a167a0dec71f037a24ca1ecc0dd090e00bc04388e1085a104c4ed889f13fe231c1f58b39142e22cc21087f7089e12340b8817f09be2bdc26e86370da618c412283d8891b138c25588630d1629b2210c0dd090e00bc50b81c502f627ac1b5874f166a18045b986d2876328ac3fb4395810e23842e3848d14810de60ee8cd2806b135c017803510f20e8451288e30556211201ac6bd102a009c4258035165a17cc29a86c9199a01b4192814483b7037c1534027810e238401385851062212c47781dd0ac60ec401aca3f11c5009e42580c7004e00d44188a150552238c66182ab16bd00d60638035141a205201ac02711ca031c01a88c7082a286447182ab01ca052e44887f681cb2d1443c86f90d8900d6013884b11221fdc5a28879050e239434180c7142a0aa447181c70df20aac3648bd303b617dc0728ccd099a1082013c0c7005e021c4708b391096135c365804302960de451f802709ce121c40a80350552330c43182bb1061054604988f6806b238c459851b16be17cc1ca88a904ca27d44ec4027805e021c470815102960de401a80c7167222cc1f483ef09b210cc0e28b55154a))))) (q (q (q (ReplayFast.packedGroup 6 0x8261e883cf041222bc172c57d15a908261038827000211ac03f88bb041a0f541e785610a5e22dc2df85830c61081e1b1800107a20f3c0178589040e1fb41b6836906660cdc33e88af05ca014c10482f30b3f01fc45d42f38b120f4c1ea83cf0ac20aac45b8c5d0c6213845b6896a84130d8c2c4802f079e0f4410387ed06da0da4199867d066e22bc172805300020f4c1ea83c30ac2138445b8429178e082415442e5805e0b9417983958d362d72179c001099a22fc15584c713162f9c13182f30ba50b9601788bb078622fc57084c7089a00040e3820905ca1a04179c0fd10b10b9610683d5079e199c29b859f0b7e18d445b42078b12249203fc3d3079e008e24284e08003008c029807f117e000428188af0e7a11dc24288bb0d422d7c42040238002140c457807f117e0e5445b802310820bcc4a381798e1e1fb2011c0010a0622bc03f88bf072a22dc0bc850b00ee0f541e883cf005e22542b982a50a960a9c36c8cd106da008c38a82070e4e01220bcc84102f2202c17282eb0b9e21ba0bcc17905c222ea1cac0010a0622bc285862f10de0e5416c82a5054e008c0eb8753019e2912317c56d00fe22fc0008503115e0f541e786ff0c161fb442c83011082313445d863704ca23d461d880a8c170af442c45cf989a22ea03fc0010cae01fa2a6c02f0da100060178001115e159c3054001805e000445b856d0c1500063b188270b320f541e8802f0c1615342b981e5112a18bc36583c30e4a173c16080008e4b1fb418a870f968a21ba317c02f117e18bc2e787ed168a19f4387886e8c5f014c31787ed16f221bc45f86fd00a61cf423b8bb7090a22ea317c62f05162102317c05b127a21022e7c59908a2016c201838502ee173c45f862f058221ba317c22105ce0b9445d862f1015173e20186fb133e173c3924763805e15d430543958aea00bc30583950eb32d143f643958ec622dc420802f07aa216432b83d30da222fc32d875900a60bcc0b28895181a0e5445342f38df617a420184510b2e193c17986250b9e132c27e47598e7a11dc242875911751d8e2ba83d5079e09bc31b460b87a20f542a240a38eca0234051814082eb182c5a28053005e00043f681750ff909a613485d085131ab43c4427b83a230da0c0c2e103010156173818080a7014c1708055105a22ac0c04231851209ec046405584622d1402a87f28eab166c4e94745841a19c223fc4910d7511161ad8444879b0a5c374434989ba0fac14e8670859f0744133c2df0549034e069841080a70d24517834911aa014c16786c301ba20441a488d500a60b3c42385e30bee099a1d0c3d9052e1bac374864719c605a412a863b06150d2644b834901b623541e688d30552225c416834901b60c4446a81d1119e211c62683a111ad0f3641680db079a0aa20adc10302ce056c194415984a605621e6c1c703a2183c467426784ce1b121a4c7f3057a217a029c8d500a621d449b847f0692217c3a283cd05511d1642f88750e8a0f3606d83cc8e8b217c43a83a1079b0af43f943a190ea1d1446a884703a2233c2f981cf0392071c01781050eaa181410683a10a6e2ccc30683cc8eab1fcc15382df005e2d5434d858511561b4436982fb043e1e7c3c5474590be211c46a81d1119e17cc0e382a705be00bc5aa869b0b0a079410282070eaa0bec3a286d10c6e0af43f98a1f01321e2a3a2c5fd0c0a0fac10682750e891d5656c86d307d6083413a85fd0e8b0e9c29b889b06a2282a1d0c84701b6275444d89eb038e074446785f304e90d26029882d0463217c15d887480a700bc46a83a111ae2e0c37a80530692233c4238b45115612544168cb30b0a28a451682d91366037c0678c5116d20c740e4877f04610d265a283490fe5014e46a8b450fe6014c4678349940e0d22029c02f07422e0c46b86f500a61a1442f4053908e2d143f98053069320b402ac2bf10bd014e42f826f040600bc2b683a105562d143f988ab00aa03f451682d9136603746288b69063a071c40882ed0efe0d2429a820f177e079417a835905721b3c029803a80ab230c137802f0ada2d144558a2d05b226cc06f80dd019e22f46288b6903920bc43bf871500aa083c39d863701de150c5284737855a037c5b84007800e2dba387c0070e1d00c60038030819b001c06642a3800e0a8a025c007009504be003812e8503001c1404159800e0562396c00710b5156e003855a8d9f001c53546ab800e2eea344c00710510cae003832a8663001c1984687800e254a1d1c00707450cbe003832e8733001c1cc4681800e2222016c007005919ce003880c8cbf001c3f7463b800e1e6a316c0070ea9189600386aa850b001c1424623800e271a2e7c0070b9d0236003808c8c3f214c286c50d1005186e25a8b4d09c5186606987928c2b1674203872c8a7712341f581f506bd095e29d8256804f1d8c01345fb8f5a009a025c04b004d0f861f080268bcb31bc0134495892a009a18dc31b004d01c6038802681ff03fc013405180a2009a23ac475004d174e2e980268b77301c01344b98972009a2d1cc03004d04be09780268b433224013459f996a009a2c3c587004d16563e780268b272a4c0134147828e009a2afc55f004d164654280268b1f270c013458d936e009a2c5c975004d160660e80268ac32e14013455d9826009a2adc779004d) (q (ReplayFast.packedGroup 6 0x1104169420784320afc06e880282b3056433285f10a6e0efc05186ad0d920c94103421981ba082636c87de840f007415e883882b319942f88537077e27f405186c902270c8c11e40a38d4a1a8c332811302f22bec2f889fd0a6e0efc41d80a3054e031c06e880513b228140a181590289028e35180630d9208f411d8175165e094c11580130145044e33286a50d4605e457d85f10a62086442982bf0fce036c08989d900a105e612582aa825f092c57d41298d4a1a8c2f880fb8be62bca03ec40506fd01ee25185c280ef11cc09840518fc62d1441d404b80021e5c3ca87710f420d542ff4023890a2baa000c001004622bc1e18023115e0f441e7804b05ca2252025c051009601ec45d405180fa014403b80fb112901de0118291115d0146094807d004622bc02886530cea01dc45f8895052e15f419b84710a4904a601188af07a20f3c2b183d915aa225203ec3d1079e0ccc23a807d0ac60f645bd407d8046014403e834b069e04bc094864d02f211443f68b4510de0a3c420417987a60f441c2835b040d04a602588bb052e16cc094412f80a2012c45d86450b46137c094c8bf068a1a3c1fd84c1083a13341ad807f889610fa03ec023115e014402588bb077e0f04322864f052e145c45f868f07f60a4444a844b09fe188c27a407b80fe100a03bc3d900a20e441c7838900fa01ec03b86750cf222fc3308859052e0d6c2c085010b1a0d1431d83f90f0a2b7207dc47508060f641e98655014f0d6c225837c8047008c09788948047029c41380230fda2d1443782bb10b1029e025836d072201dc03e807b07120e3c01187ed072a19841ad84cd04062d1443783db009622ec1ea83cf0b42155445b858500fe18c422584c70b7e10fc5f6841d06860d12011c3d307a2081c1ed835b0a9e08342c78261004611d422784c9011a045420283848047113c1ad804b11760f4c1e7859301f6023408a838500461012028c04b014e11d4028855d07410146053886f009604bc44a84750a9a22dc3858859168a1fb41e98655072201dc03e8389071e01ec104812900020142053c12f112a012c45d807f0cee0e4403b807d00f60e241c786790cc20d6c42c8675117e112c053855d156205e22a6c04b0b9e0e8223ac04b0b3d0f0e45b8209809622ec1ea83cf0411029e1c8838f071201f403d80770cea19e405388be86db0db445f42098b8e08221d0c3c3117d0db645d83d307aa1a3c2a640a589f2029427a435f8d46323a179c49d0d91012e000804a81ff100c32740a7898e1982025c36d117e012c44a8391071e0e2403e807b00ee0a4409480ff0dea029c5b640ff872201dc03e8389071e01ec0258895052204a41b688bf0d4203fc361429187a20f3c17240ff8b7e0c6c17988b6814f22dc2c18b7f04de0d7c413404b87220e3c1c4807d00f601dc148886f014e2d141ca87ed0cc213341ad844f088a1ccc1d086cb00f2021428d80ff116e0fc402543a1852221bc5a287ed072201dc03e807b07120e3c1ca8661089e13341ad8733117e0e8409483db06d615541a243a1852221bc0538827168a1fb41c8807700fa01ec1c4838f072a198445f82ab089e13341ad873307aa0f3c42084750ebe22dc0ba83a08c17131c558439587a60f44328429186220f4c1ea802f072a0a445b64395814e209c0178395108224fc45781d113d6182c3f641b985c2222a001c003037111fe2e3847e800f0c4400343ad825e0eb2066c311019918b634a8ca087bb04bc1ee45d38cfe3032151c5710f45020604082a2888b113c22244d78b322a5a0bac70302e9116626b845888ab135c22a44a789ae129a252c4d7094913f626b870c8817135c205440f89ae103a269c4d709a5014e27e805289ef13dc02944fb89f6014a27cc4f900a513d627a805289ff13fc02941a7834e014a0d5c1ab00a506560ca8052832f065c02941998332014a260c4c100a5126624c8052892f125c02944f389e6014a0d4c1a900a5113622680528897112c029445188a2014a278c4f100a51026204805289df13bc0294405880a014a201c40300a513b6276805289d713ac02944c98992014a265c4cb00a5131626280528987130c02944c7898e014a1fec3fd00a5127e24f8052893b127402943f787ee014a2e7c6fb00a5067e0cf80528347068c02944a18942014a274c4e900a5164638380528b131c0402945618dee014a2aec6ff00a506960d280528aaf1c140294551878a2ef2254c4df137905d637a870102e911d613784a8872b0f4c1ea868d0d421b4445f436b8be2155a053c001014e0d7e24a8840868b005c00a800d0ecd029e42c82bb014e014c4378b79057e1fb2053c02f072a029a104c5790c6107ce266835b06bd029e1e983d103e6029c103c651114d029e097889510de2d143f6805b08a222fc350800109a2110c1ad8587014e1ccc2aa894b068a0a820f9c12f112a22fc37b800107a600bc1608655057611d2097c12f0b06081c41380010e6216fc42083d1079e0da419983370a6622ba097c20900a6081c4138363000222dc246836d117e0a5c37d88ff0ac218b4437812f06ba15441b5866503e61574046412f825e1d622b0c6fb052e163465f86ee86db00bc1ca420987a20f3c104833306da2bc445b436d840e209c000836d0afa22bc2c8884086db082419983d1079e0da2179c5830e61) (ReplayFast.packedGroup 6 0x3c429f873f0a1607a43b989c08d9b142c0f48c3e8d7f2a9c028431b80620c6a35bccf500a11aae33f835317520f22147c28f00a1095612a86ea8d2723244fc88988cfb0aec4014287850e0142331c8850e3119862578bce8cab11e421546538856106420b83d28ca300c42508b5e8aab06542aa45d18806174231fc6ab00a118d62f98050895b12b420545cd93e21b222dac3950a3f036c64e445f8c5225042ce864688771a3c4d585c50b9a0a9452580b10a3e117c10c4079968a01e21c3c6910d26086204dc633013618c2028c0511071050e201845100a5014602881430576207415e85b500a20af43f180db057620741c38a8b05510e1e0288143057a1f8c06d838700621b121d7c0310e890e1e50a884e8423164407f418787660ebc1b7409b81360e42095c2eb198e0bac5fc812b160608620bec6fd0d4e258a028c17d109a061c028883b02ea213c1c384850442173c4284051830e11dc0be884d0c6a2124028883b08760154427418782fa18d4424883b030e0b9c2cf4187909a213c0c38031031305d4361417d90760b64028883b17221614328821118a2083c12688bd029a18fc45e8585031202640be8639100216fc11088510ca6060442746538ac212844b246519076014445e809118a205345b489b30c7f085c6688c8a8c6b0144503883a849f15142a4824f03d9014640e82bf00a107c622181f082871af423b8a6f109e200424d84a315e6128431a814280af12bc34c8057193217c430d83a08c6b07142d280db13d62ce421981c706660bd4424837b0e9e0862102c2050c65156620a84b10ab102062038080800317142e68000870b16741c2462f8986125c27d44bd84a612f21c2c05b08a20e12305c44d0c150c4e33b83128c570b845b243138ada18141898ad88c4f116c1e94197834e065c0464623890a167a16dc86505b6239c5a287f9057e0154419442383722b4a16dcb450ff20b6c311886485b705e416d824b17062d143fc884d16be219423b81c505b226cc0ff805f08450b6e514881714f60b6a311c9b3057e2aa20aec6e90dda18ec131815c8697131c311863b0695188e0d3840500a507c626e81f103e5184e20184fe8c230b843fd417f95c205fc50a460f880619122d6c5ad06ae2e9c3b7869704a516b6366865d0a7a16b41ab877104310dc625884370be231041b841df83be1d522f8c5f109c514f6258865b086e195c29e8ba68bf71c0c0a845f18132138203dc10700f604222e8c3fd0699027604f809d070116be19e83d28b53081431c459382ea164a2d3c2d31211164e2c985db0e2d168e201819f08a213fa2c9c59303cf126c0f345a182ea13f22bdc5a90b4e16321b4c3530a060cdc1e48a510af615142b489a306d2055412789a90c56184a2cfccd115921adc52a86bb0d220ecc00082a48b272c2c428458d8ae62f222aac1a301190ede29783b70c89153626181288a8313e41dc80528a030c2426586ec89a70a5c2dd439b87360e942fc447b8c4a192a0ccc1990356023223ac2ab127d10ee0188540870b100c1c243cd8812014a07fc59d01fd0d2e34184c70dd9016602c821a85070a0c32640b1805e1d3c28f865d01620a9a0f1c3b503c509a624b849d025d078e2d3830c82a300c4655412989a20f32051c5e3087501ee048834a8063028c155803102a201ec0ec812882a30aac01880a303c204a6125883a80f700c40a880a300f61dec410407b8062054415586a30d4a04bc09480a3038e1a8410181e313d61f9c13382a9100a031c03d806d0d9205140ba84fd033d00060008268830300040c0405580020152239c0010e6d00d60008034837300040dc41bd800206f2128c00104a1017e000805e88e30004331441d800216ba1fdc0010c210fd600087908007000400143d58002189a12ec00104b90f4e000890287a3000431f416f800205ba086c00102190f3e00083f4843b000410e421f8002087a1e1c00117a90f060008b7082c300040b043a180022a6a090c00102410e560008c428723000447b438f800231fa1c4c00118c50db60008b1c81a30004068434f80022b9a1a5c001168d0d160008b76861b00042e842f380022bfa172c00112650b4e00087128523000438e425380021e8211dc0010f0508ae000872e843300043be421780021c7a103c00110d505660008a1a82a311ec05140318146071c35286a3006227ac5418113857a201a018c0310252028c0e3811302a20aa406e80db0fbd0546634830d064a31a2089c0a3057a044a0a1c2bd0fc5044e0e382a9018e036c06e880310721f9425189e08063044c09480a30d4a1a8c3328015002e2d0401882170a5d044e08980a303ba0aec41c41138252028c0e3811318d2099c3ff41138146071c08986bf0552099c06387ff033a260440e411393d61f8207dc55705e501165aa8b5907d20da41b78045123102f62ab86c8814700040518311055619d433280bd0c1e03ec2f889fd0a6e14c41998343077e158c364855702260b7c426883f07d22d645aa836906de050c01d86050406054431b4143800211ac40e8047008a246454d8bd881f71a94351866501f502f635286a30cca02f407dc015002e003419580fb0a6d02f615380c70cca17c429b83bf068627f405182ab0d421a940ac896d0bf605941038c69028605140c98557017a067426984590576))) (q (q (ReplayFast.packedGroup 6 0x9c37682ed18a21ffc15f8802804f01f4110881b09a20c4423384a70d62131c26585b3097209041768c510ffe165401381f50615074e37a8129184a1b0c656846704f1072e188806280fb01f40e58062837f0a2c07f407d80fa200c0e58805168a1f7c0df82bf0ffd06fe0e5880519a20a940ff805e822b0724152407d83962014110881b10061a140e9881902f22d143ef86770ac20dfc3ff857500fa20240b2860b101e10540df85d30d5629440aa850b05fa0a9a03ec1cb100a074c40c81790442206c2b083ff168a1f7c228834b101e05dc20a85010b4e023408a840500fa28ec27f45a79032158434283070f561bb426186b114c20fdc27f45018d0a05b40cb88bd060e241440b43ff8d0a14021bfc1cb100a0c564018b45057e1f7a08bc11706fd074e0e5880503a623f2104c26f191609420e9c1cb100a0b744ae81cb100a1abc23e848f0cee2fdc06780df02b21ed20e5c1cb10320ffc34a8209158a06a450a80df15c21a5456980cd037207243ff41cb8cfa1c4c01886770aea1c2c2d18545103605d42ab8477102e074c36681c519161c6406f82a88053166418a40038a0600a44428b57088e07a40e5841713ae0ecc00185a68e271c4c33ec67d0ffd1c4e4018acf040622044f5471184c6065a1e0c1b307821c4218bc1d9062d12fe0aa84be8df70ff43b04389871232341c346f78bce2d02378c2bf10b915de2bb8bc88daf2d143f54699877220ca344c0170d11146628c82270b7903c65cf80f08ca718d429b45c990a62d143f24507967614ac4eb85290b92097428386528d1300540068b450fd117de28186aa821f1a8c2fb4051821e0142331cc6d00a119463288050864f0c9c02840a38146014219dc33b00a111d623a805089a7134c028423184620142003c00700a116ee2dd8050807300e4028437986f20142026c04d00a10e361c680508cab1d6c02846278e8201421acc35900a1135e26b80508c4b1bc4028406780ce014215bc2b700a1182645880508beb279c02845e1911e01422eec68900a100b601680508a6725a40284225844a0142116c22d00a1088e1118050845f08bc028427f84fe014213ec27d00a1089e1138050897b1784028406980d20142257c90f00a108de11b805080db01b402844858bea014211ac23500a108f611e805088c7177402841e183c20142145c28b00a10a361468050840f081c072440d889a13e21e7c53300a1013628c87ae803f036c1548485143e007c026406580ca014216dc2db10f50ee616d887b057621920abc3cf02ae12f2066c0cd00a10e2e02984f907721032119c23300a102be42982bf1041009620b84af0d320e2c33a86d10c12118c30d86f71672195462085f1042e1dac01280af16ea1c62300c417095e1a6433a86d10c12118c30d8b390caa17c410b8025015e198a244c2d3091117ee34b892c8be7245c02845a38df601420dbc05112621b1424b81b68ab7189402843a98806165c327436594de20142d1886c868b0f0c3614317862e01420bec7e502e30e3c3f382bb011e05c43fc838f0fce00bc3f083a902fa071c5568031039e072402885f3189a2d7c3fe8477038a322c38a876f03a6083413a85370fd60ccc11483e90c85074e302806b15b618dc27084e704e2053c10b417d82e21fe41c7817d00a200c4017808f07521f843f38c4d16be1ff423b826700ae0d1430286010c122d640e984e7074202445804345811e1f9c62687fd0cc200c45af84770fbe0d942d28b5516b22a9431b84e7058f09c41d0429381be2d2a0bec7f502e21fe4017808f07522cec3f0838f0fce1ab41ee826705520abc3ef80cf14ea0974215833d02fa1ff402184ab09c61be4155895702da1b0c2d98365003905f6215869b00ae0d120b8c38f0bf61fd41638aad0fc215fc0b885bf0bb617ac2958527088e29e409b833f067a1414067862682e3023c3f3817d075a1fac2ad87fd005e1f842bf87030d920aa423b817101ba033c06f8a750a0e141402b85af085505f638186d70ffa05f44d885bf0d920aa41b282928daf140c0b8c7e10afe05c2163c38f058d17ee1c785fb0fcd196623b8544892b12c434d8b3c871f0b6416687fd0d42023c51482a70fbe033c06f81ff136601440e3805f0fc21d043fc80c904d61ca43a780490fea2d7c24a83650ada0d6417a859b0666284c3f5426b819207fc1c7826b042d023e04785610aae1ff42f4c2cd0fcd023e2f486c90bd2023c36245e9893a17a454185f68bc7178c02846398b1217de63a80508bdf162436445e9892e17a22f6cc8100a1179e2f78050876f179c1db45e9893a04da200c40100a116b61ec858e86cf0cf452983668ae317dc028454596be0142284c49500a1091e31c82470c6111ee2f4805087df100c2d643e5961601421e1c5ed00a106d623d8050821f1664087406b8ae218141f483ef07ca198428481b50dae1b440f586570cb21a5c1e1854504a601ac5d745098ae218141f483ef07ca12c425a80d10a122c245d682a28e1f0a3c327470d892e33aa385cc4d00a11c1e24c86b08a6b14d402841d983b20142382c017001a005419644dd89ba0cc2380cb450fe11bfe24288a28df700c449f41dd83ba0142358c6fb093a1ac237dc39309422982035c4b300d516b60cb8052886f12c45d386610dae19642d684368def32642f8822a81e3) (ReplayFast.packedGroup 6 0x123c1b344ad8cf215ea24ec67b0a79126e33f858c88f319dc38444458cfe15da1f7c58314250e3e22883ee871b19ec36641d3874a074a0fbc1d903ed0dfe15f855284230a54108437985160e32088c6a30221032624b80c880a311ec028433187722aa201bc09f006d09ae360849d054104462ef8110834f1b1436185e3034d07fe2aa80268367130c02a417f968a0e3a0bcc56100a903262ab8bc0812b0b84017817e80bf0cc41bf4049944a017a01aca25005e28a40138b4505b226cc66881db088a18a4064805f02f20de413587710e5200d438c874f009206bc0d988610c4a207c29a8509012a201c2a485110caa07fc1998a1306a90de616c81db19a20de438c826a86f32d140b8817905b200bc06489b3038e076c5148027039a06bc0e481b304d61dc43948049057e20bc31a85350a8a02545a0847706b20bd42b18333142627bc41283550a9209d20ffc54507e60de202fc2d919a207fc4d98b4500bd111616c822100aa33440ff89b3168a0c4416d844500bf1fec02f883508a70afc433444582f2189a1f2c17507c910f62e78054886f131c02a402588f20092206c4ad0c8905160a28026827f04fc0134385889613040294299880e0a6212cc2590b790dc63fa82b1857a2182139c49b004d01b6036802684d30dc4013425f80c6228a0fdc1fb06c1095628582b082a30d1c35b412f93be21f2094c85d09761f92089c4c10819018e2c48063092e0f92031c58902a204a42ed85890226097c36484a1037e018c12a4129825201540898589025d0956094805504aa01e4488882084bf1624089812900aa09cc097c12f04d2097a139c12900aa176c12a807910da0cdc2c48273004e03744fb86c884e7162425083e484ab01e443b4113822616241af411384aa16242f685a3093a33ac0e889eb0226023a12ac255093a17b212acb4107860b040478589052a03fc23686ad0d9200a423b86b119d6035449c4129878604a20d3c6ad08ee125c222415d98160e22094c993078604a424e88cc82530f0c2f783c30252132c2c484eb034e10dc1c2815d15f61a2400a8017001a0cac1968129099613ac2c486a1078610f412a827308da131c39187be84ab187412a864a887b04a427583c30996162437081b4825310dc1c281290d0a201a094cc250d4216240948437070a0f0c0068017002a0cb4198832b065e2bec344815d0dd210fc30e838907de065c23680530ae617dc31e852f19d50e161e18497119906de00b800d002a1a245a0832d070905761e1858902ba13a436441a7852e06d20aec15d09e216240d3415d8d4205742c486ed0d0a10dc0db84fb0c5e10f20dbc58909e6069e1e1896482bb05743508589036d05760ae8589086e1ab45a2808f089a069c27d862f08ee11163588a5d0711057631d843702ba125c21ec49d100d0576350858909f6057432f86e30786192a21dc497093a2bea21bc6a10c71101636b886c87ff1c044394389892e12743df437f8656071c0e886530f6d0dc60998706869729bc473434994de21f219dcaaf10f90c9e2e18820862f214c0428864862b153402a430b90aa127424b8ac10f4e1b0a0cfc19f004d088e087823b0e1a1b120c2c1851832287a0f3c0310a8906961a38586808b113c266804480ab015441b8869034a0afc3fe41a580aa20dc43482bb0e6901560d286bd03ce237c01382d900aa0c44111807d11d5088e2d185a10ca107de0fb82231595079e50381a480ab009c474859300aa23aa0d2c869034a0af443f41a58d7a009c43f830b11d61ff406d81a5117211dc0f389eb0866071c0e8833305ea237a0d2c6bd10fe0c2c47580270e5a08fc06d816d020e287c0d282ab13d6074410f88df0cb22e7a185c027152a1ff40ce82e100fa001c47442e78ca2009a13cc1a5004d08ee24e833a844f2bdc21b420b8cea0b8421d40b195c21a5435a80b10711074e11385e082c319d45aa40458886016c0f884450d0d009e013830b0fbd009e0138819008a20140b087ff03a608260d480cc83a7009c51f881882c3009c0c0881880fb33445648089160610f410c4045820a009c40c804505ce334456480891606086411d827918a6161413788bd19160824105824d02c10116013881900fa205c0e987ff008a201417082210c46206c2e78ccf09a501160228802803f007c0b6802c808b074c022430b804e2a5440c41d3902e01f40e9820d01260c2c0e3847b0a610c2e0138ae11031074e10180271032220457040fb8d3a221a021c6570d3e16bc2944027804e201402188170e0617b4087828f07860c9c22986c28087009c402804303a6114c2b880fa83a7010c2ab81cb8d5a1b140e586c28087200c021804585761ffa021c07d0086200c1f5881b0cea16145aa8b5903a6204c018820d0a8a18d423b830b06921d1414f87b903c214dc13a8333101227bc022430b88ee01f41068675082611a41b8842b101e0ccc20f83170a6e07843dc41d38cea16145ac8b550d36074418582f303a50c2e23c860083a701f43ab822b002207bc5ab82a880871a8437c89930d8a32b40e984a708ce010c40141d38d5a072e24b85e30d61009e03e81790396088440d81d3102e009c18586c2804f01f40bc81cb0442206c0e98817004e0c2e2b0803504f30c543ff402780fa05e40e582211036074c40b84d1168a1f7c35686c5195a)) (q (ReplayFast.packedGroup 6 0x1d3a203c3370afa3274239852487f30a241f7ca0704450f762ea88568513208411181d105110f662fe83f0873b0bb404a422390c2088c1ce82bb10ed0e761118861168a0afc3fa437182e613d2111c82f0446060446e427f84fe156c265838e85fb055417e42b1886e2ac2111c2b110ee00d4158887700f20aac0bc822285630ac42ab84d106e21c0c46d8161005e2d6443086ad01b60aa41ae82bb105d0d7606d8105160e073c0e4821f042e287c38c816d19be0712158c35d05621b643fa435d873a178c2b88ceb0d4a0b7c1ae4113892e06a408943cd899e11bc2ee8141078f0d1419443c589421b221cec10f073a33ac35e85e0873b1af41e343838366056a0b3c16709fd0e0627d81730c950df619484ef0c9501ee03d8b4d020d06860d0808c86bf065c1e6808c86bb1b0c3628cad0bc609cc675433b80ca0232196c24b10ee0cec196820b10e60f6443e80630bb605d425483df186a2f1219dc58100f20cb626f839d10ee21b4105887d00c6176c0ba840d091a0f74410432b84f217ca0e1c44d0996070a190c4370ac10b362ca82328533011c1f740e386420fc41ae406980d2038c0a2413d8c0604f20d2c41f03be0cba022c1a50089081e2c2883503fb114c3fd8b4510fa05a615d886682cf0284029864b08ce135428040a1814205cc15b41438b4e2082050c0a10b7e11dc03183830286164419d4143814216fc23b8aaf02ce02841c1846700c621f40b481a9028505ce39580a082d302842df8477155e16fc23b806308f60fe20b3c0a10b7e11dc0318167155e1fea0b3ca2b0931040e5a282cc8143018c21e8169014214f4081846709320e3c0b3835f13bd059e21e80a10a7a05a40818467071e018c201834902ce0e1423b8a6f119629f43fd4103814216cc1e2806314de0e4a050c43d078a02841f886670986130408140a1814212640b9847714b905ce0318a6f1195028623180a082cf0664181832c814302840b4843d078a16fc675816707b216742b58b4082cf005c00a800d06561c14201864d06fa0a3c2288298814305a4201843d078a17642cb88710e0a005c00a864d06560df41c084e908a202842aa83450531040e00a8705086e12ec21f8449089a15540b382990602040a0b4c47b078a16fc23b806307f205a40b985b319d629c424c4173878a05a40fe889d087a0fc44628173079212ac0af886082e710f41e2831508c633aa0b4c43d078a081c2b181730afa337414b812d02d22092103c463080e0f14205820708da119c0af8856840f101c03184770b7e0fe41e285b3052e11b44d8845b09320754103440b898613042364407866e16fc23b8b0487f3228c46e857d066e2c121f8c437097615da196c59109da0cb40cc4399898e15721c1c47b00f10d7e2df847712890d16182830301190a0e2ce84030b2224d20b4c48d098e15dc2ae84eb02d20a0a0afc43d02bd0cb629e855485331a2457d41fd89861304675415f897215da0adc4b906021582096c4c70cca130c2608705064103ce36c87e4813f005409680f280bb01743528703068901760af805d013e0f64381835f02b600520afc09f0e060f641af815b002d017604f870307b201741af800d02b70fe42f5870e80bb027c38183d9065e0e8c26e832d06560e641c184cd0b5a07cc28b805d03fa185414a8045011a056c224816902be0ca202ec51707b2018c38182bd0a760f0c14c86c90ce6017404681330702064c32083288707027c1ec8063100e0af429d845506fa0e0c203805c813f0f0c04f86a508710f1e13986c8813f027c381835e813f027c23687030bd60f1a04fc703063618a404f83f119d60f1e2f086c901ba0f1c14789f50479027e03187030bda0f745a0848d052a0eb40e383c30a6608f404f840a8bdb018c38185eb13b6178625186c88bbf21ec031887c828301940a045cf8c9e13ec0ca855a8b5f0f6430745a78b4e170c43d8175122221dc04988428b4f0a9c06e85af00fa21f425085a7054916be15380cf01be16142e181150e421ddc15281c703a221dc0f38635041a09d423b853710da0ccc1f489ef0c85169e0e881e710ed16862df81dd0a6116562db823c8b13128c2c4421d81b6087415445938bfa15522c6c24109ca15dc1d3843706b908c6046823100b116261398afa81c3038c07087ca840f0bac6248c3704f630ac0e68206814b13e40528587832a02322bdc1a3093213ea253c4370e4621ca09dc463036904ce09984a680df04cc03740278276009a0a0c141004d06560ca80268347068c01344a18942009a24fc49f004d126624c80268323064401341938326009a032c065004d01a6034802681c7038c01341a18342009a0cdc19b004d06760ce802681c3038401344a38946009a093c127004d13f636584fc861f1b2c18744d58d96135202ac6f300a915de37480548ac31bb402a455d8dd601522aac6ef00a9132e26580548aa7157402a44e589ca0152267c4cf00a915363108054860b0c1402a430386060152183c30700a90c2618480548a1f143c02a4301860201522a4c6e500a9151636f80548a7b187402a45358c2e015214bc29700a914a636e80548a031b9c02a44f38db60152269c6fd00a9134637c8054898f134402a44c38d520152260c6a700a912ee341805489731a1402a41218cb60482035c67b00d50da633f836886cf) (ReplayFast.packedGroup 6 0x23e1938087806a0002040c049064d014e28783988003014c0008081057a023c0008301017228ac13c408180a600042a982ab010e0204064808f0d8a11dc250810f02b903260438001035202e602982ab0002154c19485dd0996158425d81a6810f014c15580010aa60c14043808f01921b0c3628cad08ee128406a89ff0aa6043c30487050712003400a84bb086e0cbc12440878002014c1558553063e021c13b8113097611342a080a5821e0a82043c2ab086e069a029c001010e0aec0298866810312ec1904053810e000415d808701020ee40298001052a154c05281990a7a15541be81b308c6060a052c0010582154c01c408180a6021c00082230632154c03bc287037d014e0298001010e0c0416082e301e5014e09a8001068a06ac043830505020c0c2a980650102014c20483d109f6028425740538002154c0438305068a0c0c09a8081097601940d5828104460ee42bc85c700a602941ef84f10c6205040a285fd017201dc2bb40a580ca13ec054849f042a08f411985b70bf1014e052805308ee0f7c35986310d1a0f62040c281058201940d5814b0812020409d414b80ca0a0411183b90b8e1a5435984770282051405c8131074a0e6c2574135800210dc28083450356021c18282810446154c16081350d2a0b8c4e483b908120a0c09dc45702cd04d60008087060215142a481b3068a06ac182828100ca03fc275849f0152085416682a081ff01940a0814b028903161708695142a0b4435c80c7023e04d423b813e810f021c0628a0e81cb28ac0df40c58002154c07f80e50d320a3c09d816f0aaa14f4062413b8002039434c828f0aa609ec19481b30996154c0cc84ef0a7a06d409d86f684f706cc2658553068a1404204840102762d02072c001044605bc2e385790aa603920b7c0010602207a07fc087000205bc07f828f06622b8207fc0010aa603fc180822304f606fa07fc0010aa603fc156855505ba0664194828f10c90b7629e8864855b154c26581b30bba0ca40cc84ef10ca14f40da813b0307179c40340ff820a00042a98305068a17740d580ff10ca10240c1838100a613ec14b80a10c9e10842258128830710240d98501080204ec40340ff8a1a0002072c0ff01ca06fa07fc55301fd05be11185c702de0c64111857f0002154c07f81be82df021c08282230b8e00041a281ab02dd021e0008183010e09b60d181b7857a219a0c1c81f057a1f82043c0010aa6088c0c187e5060206dc0df8319010e088c0008553060206dc0df83190be61fe20dfc279065106de2bf855304ca177414784cb0ff21d242aa4183844609ec00081a90446154c188818306520af42ee827d0c3e132c0e885c714de0f7422880a483070c441808bb51942187a0b9c4c7098213942ae40878aa606a40cc87f90a7a021c2aa84370fe105be46088b881ff09942ee86330996164a062c199065100de26083b08003031407f8001168a023c15f80c501fe018c1dc800104462d140478179055600dc25d8437089a158413682ed02de128201bc223000203fc5a2808f10ba00dc2288a2902f2067c25086c909f206cc051403780c605e442b89831842031c0cf84a1028a1b2401b80a3036613ea07fc001168a088c07f81a3036e03fc0008b45055a088a07fc223018a000415f886702e603fc21e8ba5077103fe15f844d086e2e941dc828b01fe0b740c1849119aa215a0c1c437089a0b740cf818309f211dc66a40ff88060dc407f418387720afc101818310ad05ce5a28173087a0ee40df82ad974a068a0dfc2bf174a219a0b9cb4502e6068c5d281b785b2167c23e848f19a2076c62482a5039a0f4a0b9c2bf02e6219a0c1c19f08a206da0b9c17305d2124466a8c3d0772060c2b383f1010e22620c1cc3d037d05ce0cf8ba507720ab42b3857d030605cc23185e7032a102c18a846c855b2e940dfc3b905b210342df81bf030621741b4885684ef0aac0d34001861629c411180c5000210f431683b883070a5c2dd4001818a088c11d894110f61ab41a480010fce09dc436859d080606fc32684630bce14f457d81b30af6161c27d400190f61ab41b2804f066e0ab40c182a500020cdc0c18407091e302211dc62d0445031617880b305e2031441a82ab02f21b0c11d84390d8903161788821018a088c1c7843d07de1a621c7c2e90446207c1f786990922021c66a882b104a10dc1c74439892e0fe62f18b4087e30a5c63985ae87df0ba423f42f187de0bc21c7c38f060f14f418342f185e20c2a1e8c4c10a6a0fc218cc5c701c90bc653880c484db05e4155843707e213e43888560832b114430940c5832a0314059c0b30fc106560628223032a0fe20d1c08f0ff506565a2808f025e10e445c816d032a068c046823f05ba0c6418e82f104da0f4221ccb4508721fe421e84770932127c34484c10a6a0fc438089ef066e1b5c201813b0996057c2e44439968a023c5d2812e860f0c1c2aa43f9818a1f9c1b3cbc3044503160628367106a0aac0bc81ca86cf088c0628a07061509461378250861721f40bc830a8513131c260858c818b0a240cf822307f20d9c22881b7110603120dbc43d0806014c27f84cb0366127c05081b70a6a06d2062c6ad018a103615281cd03aa1aec35a848f0d2211c21b3c3f90512088c3568825066e0d9c0c184070b8a086406282a5055a)))) (q (q (q (ReplayFast.packedGroup 6 0x17d400040f380060c32067c6bf000103265718000817b12f400040b78b2e0002057c347000102b600181d6814b000c1a040a1890a0002047c52f0001021e298800080f314dc00040778a720002036c5110001015e23d800080431664000401186860002003c59b000100162a984c30705000e28d8001800a004403b8021011e0044002807700420d9c008800100f2001c43e807705b60f0c33a8223000a00842bf81d1052605d40368a790d92097453a858900ae10ac2d2832d067a0f4c0568002800f001c002801100ee00840438367057a05c2043c005002201dc010808706ce1fea043c2bd000f001400880770042023c03b8007000101ee42a8781019101de111807b000a000433a857901b60dec0128077030a27ac62385210d362d545ac8adf037901063ab822b008209c405a407b800201e403d8087015e17a2043c087002202840b887fa81430af4043c0010c520c5c03d80f30fc901ee0008675044600142bc81d105262cec012806d0a0e0cf434d82a916ae0f4a036c0cf0551004651f8004800f01e430f4005800a088c00386ad00f61ce2002c0b7010e067c03d8007000201e42ef887d0942088c0e880010afe05840088447014a2cec15480c7019e04fc08f80048023088c2df81d10552031c036400584460744000869b0afe0a4c38c8715000a1d5c16b81ef05f6004410b406d828a1b1c0368ac0810f01ec000800706ce17a203dc0b7010e02f4043807b0002001c35680b704f219d403c88b9069602841478591037e0bb41f385fd0c961024339861e810f0004003822300f6171c557857f17de10a453c407b810e01ec05b80bd800201e415e861e810f04ec003407b816e001c11181d10afe2cec13c807b0aae128405e85bf0ae2178c2238bef055e0aa419e80c7019e0f4c0a2813f08b608bc00a813102c606fa03dc00706ce09b202cc675021a01ea003c001010e001c00080791042214c02c82bf03450166003800100f201642ef4077872a088a02cc00100f2036c1118579016e043433a8b55169e0abc4f5839500f60734623860d1735001e02c80b704f201dc003869880ef08ec02cc0b704f2088c02c869900c60a3c2c888350582068c03b80db00c629f449c88cb0146112c201859d09fe0e1452c4077816e164414782c10346036c13c82bb06520004111847700ee147c05184030506084427d8263056e1314187407780c616fc1da8211114615f419b8b0d085e07340ea841708320e7a02cc0b700ee20d42ab805880ef0aec07981a30002088c2bc80b70cea01e434d8b5510ce155c1e280770b7e0bb42fd86d502822c1419f80db13d62a045a782f700f5050605b822308ba0fd419e80db188d02de53880b682770d9c0d140b7816e044e51581a2821f17f40da40b7811e02dc07dc2bd01e70b0440f40b7816e023c0008079015d03ae53885de816f0004058ca2b0bd10296111857f000218144d882050ac9028e12f88a0810f082c1114021800201e40438835104225cc34c87030fc2008402c40878d3200041118079010e276c05180b10002088c43e85e9078605d406d85cc8147088c4ed80b1015d021e0008079014a021c051802101630aec30f40ad8d360002043c9410d32000443e886d0bd20f0c0ba80db0042117c04382a8814b0b0405740a382fa1fea043c6c90b12071c2dc823480b3043c07986a5022617845a0402181aa05ec010400f8a7a191a000c00f147e0002029c4c7048213941b0400f8d7a088c0078053036e1fec5e181691069014e02c805304462f0c0be405980a6016400782bd033a088c2638a79018e003c04384a304e60aac26880a4810f1344364814500ca08bc1e34059801e134411180530556249c2b540538556003c26880870146207c180815b02e6014c02c827309462d0202cc4d10d92016408940a38576134415586c30d8a09cc05140878002021c155800f09a2088c07982bb015a159c26882ab0fca04ec06d89eb06f62ce40e6834f0ad2048451a40ad8556134405640878556003c26882c101e501661e684cf0341010e0c981a0801f021c058800f0d7a00ce5b382ab0159003e11180010162010c0a080db001e121c0198619127627ac0658b9f067e073429f400f8406036c1bd8b39005e15e4007850302761b644f585b5039a048454080fb0cba0db412983d305961d743b780b7049e03ac1aa400f90a6036c1bd8b39005e15e44f5800f072a16d40e381cd030a21b402c8873082a27fc0a980fb09b212cc12382e480b3110c0fa84b90556157c0f985fd0a1e139433686330b120994362821b00b214a408082128283010c10180af0fcd04ee19f81d512a904d65cf84b31349048e0cd8191011902c600080490002088c43e804f0161010e02180871041044e2b883f881e71b0c2d886c48087088c5e1804281931b1436182730f4d010e0438042815b1b0c36282730e85010e021808f859e088a021c08f0002088c42982ab0fce03242df84b90afe0a4c0e883ad10da00bc36186c716ce11dc2c485c10552071453a85070a3a1974488804305921a7c32482f303ca07a439d824109ca0e9c1ad887307c22e7c05640c98afe0a4c0e883ad10da00bc4d884470a56149c53c833d0852109c32b8505019e175c1e9876f0e960d5c20d887301fa113c1ad84410956119409184e30be2290a05cc105025d) (ReplayFast.packedGroup 6 0x162419a85a50439004600281e313da05ba006c001000a05c400680d500220014000805d07d605c40f1820b03f207640e6819902f6116423b810701ce138c49484ab0d261a04220866f0a462cda008c00d000a00040c9816707d6060c0f181f9039a05f40a881330d9e06d2006c0050002004415d8171039a11dc13984a3002a003414e8016802b0734251827303c606640ec83eb00120a7c00a834d036a04fc05f80c301762cdc19280270a2a0442006c04103c2003409f833314ed01063d4805f13d50046002800102ce0fac0c181e3039a05f40a8847706661b3c5ff81b4800b00040028011057e010406e8c55145a050a020c0410002001415f8011020a020407182db040a0b640268207106a09bc128831d039e07245c68cd1029a322c38a874d0eae063403a80910169013616c8b031592022416c807d05b233441698291054a1d4c3a381db015a06c434a8149024901060008005057e0674008c005057a0002002c005025e29c4002812f008200040088405009a038c16d807f0166024c4e7807c81272d1406d84110692298a03fc12f080a038c16d8583040606141a88a95139e02245818ac903b6086439482a7058610a419981d70d750136002803500571f9c02786d88023001409780410002059c05e801101c607fc16d802b0166013416c807c809b02cc1a488b88057059c05e802f07d6060c0fa818500fe0d441ff8a5101ce077401582b9061208c2015c1a107750046002812f000200d419387e703ea058c3c3400581261fec515809300020104180802b000a154c13c817304d20e4c07f802f02ce00441fb80bd014e13ec46584ab09962f5c0468351013a01341e5402b8ff600ac15d883501b6228c208816d008e04245cc87fb01b60aa40e781c900e61834664402b82ce02f402187fb0576036c15481c7003a11dc01589ff08d2119c4658147056a058a05ec3eb0306143c0fd409394e200040208301012628fc2a98173017a03fe2a9800106020fac0df827d051a085407f845702b6155408086690cce0ae42a38448812700040208301057628fc002855302e629bc13c855301fe13ec1fb88b91681014e13c8092808301040298acd02250106081804110fa058654a85e88083014c0008279008203340d188a301b60aec41a804713d6073c0e48b990212183460b8a80819b03340bc404180a609e400082bb02f2068c06d883502ce19d400e8477025a27ac47381cf03922d3c0e2820702c21c54020417994de22e454a87e0812729bc45c40538cea084c02980010c561fec06d8b590552071c04988e702c20aec1ae883480a7000410982bb147e014a057c0af03c201da029c1670cea00041f581830ff620d406d869b0ab22d6446582a906ba163c17c8a68804b05e40d34001804a000411081df02f2131c01881e300a61b0424b826a80ff07c403f4221804a088400041cb8aae00c40e5422180c6077c0f981f903ef0b6c04281f683f3155c0ec4001800229c443341d78b7e075a001c0030d2e1eca049c093051e033e02b80ce81c7024c0fc80e2817b29bc13440538306139426080bd00a5085613c855301fe13e20fcc297087a015c2d740ff84f2154c26580ff0bba0d140df405384b2014a0dec33901be25220d9c44d09920c8c1c5419d84960812000c00110ce06460c0881e825b1644201828f00ae193a000c19d0001038e0718183052e10f40d9812c81c7131c0c18297087a038a000c8670322060c027869500021ad20d2c513044101fe2638183086e0d6c0d2807e833b009413c80cd10cd04ce2348132833300c4363818302fa0efc0a04127824e05aa015c19909490096012802a827b24ec09ac1c7066601e207bc87303c607341f9817c804b0094060c20b00e328fc4334045804e05ac19d4025804a00ae01a8852804b07e40f1867503f20174018807110ca0094015885d09622d4c3638477045204d42f882268057017443280310306011442b802b038e099c0ce86c708ee09cc2518c410552201c0a084ab018e13340f2841f01ee06d422480c109b6009c088c22d022100ae01886c3030601e40158323037901c60fc81df00ba00c435687e510ca036c01280710e362172038c81f01b62c1c2c2843500e2215c1f489ad05322e6448c8335048e04f40014213809208e2022c04500e10846199807683f318ac43340cf819e00ac11e4071899a060c0b3835b00e205ba0fbc2df0285074627e81d8814305d40fb40538512059c029404d814202f41c9401783f207440268016841b0a7c0da420b89a20762010c0210771081602781428003168400041f7863600020d2c1a500010116022800083e70b9c000415182a20002088c111000100a6014800083df1bec00041d383a600020f4c1f7000107860f0800083cf195400041dd83ba00020f2c63f0001078e31a800083bf142400041d98b4600020ebc3cf00010146028800083ab0ea40004003800612220e8c1d9000107360f38000837b198c00041b5875e0002018c031000106ce1db80008357000c0f141a788ea00020d0c1df000106662a8800083270dac000419188d600020c2c5e50001060e106800082fb162c000416f84ea00020b3c3db0001058e2a780008127024c000415d80060fea0a9c3790001052e1ac8000828b135c000414184b60002033c067000104fe17a80008277)) (q (ReplayFast.packedGroup 6 0xc0e881f28033000c0b0400b800618a42f4810301b6002c50a85de8017002c00186290d5a007c2e18018803f000c35683268017002c018801d8786062200cc28b003d002e00180b8800b214c001c005057a002c001820b10cd003e34c80631069000e001800504120642003c44d03860d7a002c00b000600140d18007003218a4515800e8033001c002800300321a6403182bb1069005e01d8140800f001c00180050225001e00180050396219a002ca71000e0014314800b0006003e01b8000800f29c400182790016154c1628039050e0774176834500ca08f42df80c4800b29c4000800b000a001c001800f0406005c45087f9007600041808553037e09942ee83750996071c2aa814b04ad005e18085530655003e34c80030016154c147800f0fc2005c18080e4802f000c0058699103e003e02b85530042054c02881dd08120d1400784cb0ac21994043400b8006005c00581f9036d002e0c0800a802f002c00180170032000400381a30aea19dc0fc88a3005228ac00e40298002011c302835315da00fc5f285ff05460f8a00ec69b00020c440d1800703f2228c02385750c0a19dc3698b3d0216036c50f8af90f321e7420e87510c6e0fb40c740198006001c10181f911ce1644147811304f206fc16282ff0ce6102403280a900ce018200bc00b002e04ac005800300a5005e00b86ad0016000c00c8acd04f20d2c45c401980021a3c33b8591051e006456681be8033015c2c882ed05fe19cc3698409021d005e00b800b000621942c8828f012a0bb40df832902da034c3f240178006001c3f588a10b220a3c04a82ed187606fa005c0fb0002001c00c867700060c440fc800b0c0a15b400b8835104a1f841f38353096e15bc24d85ff0a9603b4285824d03da026c3ab85cb04a5005e00181f902d2000c00e82eb057630e43f2400b8002000c0038019086a005c00582eb0052209452589ab095a120424980f280530aec094401980060064014803d0de220aa01ec1f9036e18a40d48007062200b414681b30bb900a635e800303f209e40148179106900a60fc8169003b0a1c13c83110059002e000869900c6001c45188350ae6002a00cc001002e000c34c8063003215cc0058a711069002e000828f00ae1644010814502a6077432381ef06660f7c204836f007a086c15d83bd04c2080411b800b00dd006600388250576215a00bc699051e000c2c88063002e06fc1ce88348007000c1058029057a0064020804d003a00041f480db13d6285441a8adb17320d72026c00711461fac41282e1142a022c5818bfb17e6045406b83d280830aec014c003018100763fd86111339006600c80030415006600e82bd0a1a28cc4334005802e0b12001c003003200140828311039a11dc01482bd008100a6000856d0c0a0fa4620863709ce12d404b802907220e840dd82168053000412182450625001600180290d7a00140b840298006073423b8019008227e43f2817b000900660008003000e078c0ec81cd0e0600a401d86bd094609cc00c806d0281000e00182bd00e1000e0008071003a19ec302856d0cc20aec0268997147e1fec41a80db008e0a641c68b9913aa061c19c860d0005007600b804d147e1fec41a80db173210444ea816d003a11dc4f581c501b227fc0e4853e809b001c45186ff144101060038856802f001c00b403f8002174c32d8444802f0ee414a800d83ba0ee401080ce800f00340fc8007057a001c006820b007e041400683110582073435e80010c0a15b423b881f00d62b6c27384e10c6e053c1634007801a07e4006820b0d7a001c000800d002e010424a80050fe1010600088c9082a12741594007886a001c006817114560102021c68b00620f5a014c0290771001e01f80010c0a19ec1b1856d008603740038487142e10b41cb861b0cb6034440f400781ba0034003893b03c6077410840438fca0106006800581b6078c0e6847704e6128c4f58433038e0ccc03c80c9000900fe4328017801a1c0c0ec401588ee0732006c6bd0019004601f8107019603c2006c011036e0032008c00d030203ea006c0010022003400a88e710ce005c01bc553060206fc13e85dd0996056c01b8554802f00043fd867702d220d42ba80db04f20c44302810d071a1b4c335807316aa11dc4f58059038a27fc0e7853e802300340084015816e04b2008c2790199003603882bd0019003e142800f01190036000807105760d8c51f87fb106a15d44f581cf039200344738011002a2a040908bb107660eac2d440158392073c06d847709060074052816d00861da450f8107047e2914074821e8023000406d84330a5a120c090400d800207240e781c70aea19dc1b18057051e02dc006807716b20ccc1ae852d03d62ec2006c30109a6191c194853d00850016332866d00da0bba000c0110002003415f800503c6005400b8041004a02840fb404181ba060c09e8266802f078c1f5818302ce05440be83330d9e06d420980dd085d005600281e300220004006803107d6060c0f980350d861b1c0ba84fd16ce11dc2c4827309ca16f428c822501c2048c00a886d07d2138425580550612023403280270262030c10640158306059c2c780f68023000415e800d800a00040bf8171001a28ac000800502e2004420280a105b600c40f181df03e61b1c059829908ee) (ReplayFast.packedGroup 5 0x340198005006a001c055800905b619dc0d2843d005600440b2804705b2003c41a80a3119610541a985d3022a0104528400f80060b6416d802b001210f400880ab007e003a008c1450ba2054a002c003000e0d2443e801b0052004400280010006002c14f80f500260b6c016843d005621b453884a7033e038400f8307004213ea016c0010006002c16d86770d1e26ac5258a711592067c0d5802d07ce1b442ad82ed0956049a010c40907fa027c046401b80062564005400780060b6c02b80370006000400682db007200f433b8029000e006c0d681a505b200ac0b2800f008e008405188cb082a0d4c2e98a5119a201060de804880430b6408c80208057002c21e805704fe075200dc0030002003400382db007200f401486770082006c0158165034a011c16c800f0042028c465841506a604542e98a5119a201260aa81c080430b6466881150b3e1c642478387004100660008677113210543c6400f8016000416c8165008e0dfc33b800f104a20ac1a9859f08fa0062023c00b089a0ac2020c0070072208c16c8cd1007a1ea401fc59f03b604542478719070e108a003c00b0006000400682db007200f401486770692177c01f87cb009e317c0d681e9032e010421e819502ca21b42538007142a21cc1e4835305fa2942020c0010016000c16d867714961a3c4d5847d091e00b40d580f30ab60f9c36885ab01f20bb4255816b023e0b5201fc00b14e2067c034403d857e002a01cc00305b6015c019803780620622019c003000219dc433846107aa1a5451087b5142900ae02b80b7015d00a600180808023000c027400d820a002e0088b4502fe01240d18a71000200440bf8049168a068c4bc867700163344564808903b605645fb800d1441008e00082a504aa076c238400d884a1e32005c003002205fc0248b45034625e416d800b0b3e123c0ed800d0fc204542388691004306e435a400d85160032005c00b087a015c2018021016e191424c849f0a6a04da00cc69502b90046001801100160c2c53880030fce004406d81f3142a21f2008c003000200442b686770fce002c00c817b01aa2cac245848713f22ce4083804b097e32e200cc0030fce0064193800301b6078c0e684770b1227ac219806d0269006600187e70006036c01181cd08ee00642c44023800621f40278022803f14d4260815e8023000c01487e7003e208407580010cee03542ba817b11e6121c59580108053000c00580330055008621e8057016e100c0ea85cf0996156a00fc0030fce21ec0a2833301b610cc36c847707ca013a005c0030162002a00cc4330666079a005c0030016007c00c812e803f))) (q (q (ReplayFast.packedGroup 4 0x14004802f000e0b64042883510560224581802306a2011c40f4007800e29c40fe400d801a0942005c19f0015006e226800a8033003409c400182b2000200bc00d0319005600680ee8027150c0004011823a002a007c165000100262b68000800f002c003845300020034005800305b200142b6867703b610d401a819f19a202140448ac9160611c40ac8023054a06bc1a982a708f20064063860708a2016c0ab8ccb0239001e00586f100160afc10188670016000400182d9000a15b433b82a701be0a9404284bb006a10dc2268cd101122b2458183c100460d4421f8bb5123d000e00180070012003c43981f3002a2972007c009000e006c002800b000600040f980dd089a18a442980fd0d16073423b843b00da010c0f2813f02960ccc01d83730f1e10c2004c00300360c9a003c01b000a00a435e80090002000c005843502ee001c018862903c61b0c0e684770b12128c4ff89ef00da031c199813f011e07840f2803b10a6317c25c80f50ce2062c007819b081e002c08d8116801f01b4013822d0b7a13cc294854d0089002600180010c52078c0e68589094601b400b800b000607342c4806d0c52078c439844f02a2214c0218083074607a409d81d300ca0a6a003c0030c5213f4001807a800b000c0028031003a0b6a002c0030002) (ReplayFast.packedGroup 2 0x1c668883501122b24000878c801700140018009000e0b646688085006a002c23b800f04de2e3400688bd05da053403e88cb04d2322c21b84bb09821d3402a80170bfa2b92007ca211069002e00180350016001416c8085003a01f4465801b086e13dc4338a2d0032011c063801106ee003a00ec003006a)) (q (ReplayFast.packedGroup 1 0x14004802f03b6334401a826f171a003445e8115029a322c38a874d0e76005c04c80910c6e083c00a801314a1000600182d9000a00bc00581db082a) (ReplayFast.packedGroup 0 0x1000600d400280850049000600182d911f6002c000800305b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h64 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3961 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,Z2053,Z2808⟩,⟨⟨(R u71 Z320 71),Z4080,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1213,Z2339,(R u121 Z3036 121)⟩,⟨Z538,Z1586,Z2488,Z3304⟩,⟨Z774,Z1867,Z2663,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1046 u5 5) u22 22),(R u121 Z2109 121),Z2847⟩,⟨⟨(R u71 Z366 71),Z4110,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1282 u90 90) u93 93),Z2371,(R u121 Z3132 121)⟩,⟨(R u29 Z609 29),(R u92 Z1639 92),Z2551,Z3327⟩,⟨Z798,(R u101 Z1896 101),(R Z2697 u124 124),Z3767⟩⟩,⟨⟨⟨Z158,(R Z4006 u22 22),Z158,Z158⟩,(R u7 Z1132 7),Z2218,Z2895⟩,⟨⟨(R u65 Z430 65),Z4131,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 Z1437 92),Z2409,(R Z3205 u122 122)⟩,⟨(R Z702 u94 94),(R Z1735 u33 33),Z2610,Z3430⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z2754,Z3900⟩⟩,⟨⟨⟨Z191,(R Z4044 u27 27),Z191,Z191⟩,(R u71 Z1174 71),(R u37 Z2285 37),(R u121 Z2936 121)⟩,⟨⟨Z467,Z4158,Z467,Z467⟩,(R u29 (R u26 Z1507 26) 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3254⟩,⟨(R u71 Z742 71),Z1817,Z2646,Z3524⟩,⟨Z909,Z2022,Z2786,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,Z2057,Z2815⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1220,Z2343,(R u121 Z3040 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1598,(R u57 Z2499 57),(R Z3311 u124 124)⟩,⟨Z778,(R u37 Z1873 37),(R u60 Z2667 60),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1070 u69 69) u93 93),(R u42 Z2135 42),Z2859⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R Z2380 u106 106),(R u121 Z3143 121)⟩,⟨Z629,(R Z1656 u94 94),(R (R Z2565 u58 58) u178 178),Z3353⟩,⟨Z803,Z1905,(R u37 Z2706 37),Z3811⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4011 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1143 7),Z2222,Z2908⟩,⟨⟨(R u26 Z443 26),Z4143,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u29 Z1456 29),Z2415,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z707 7),Z1757,(R Z2618 u179 179),Z3469⟩,⟨(R u26 Z866 26),(R u101 Z1941 101),Z2765,Z3914⟩⟩,⟨⟨⟨Z290,(R Z4049 u27 27),Z290,Z290⟩,Z1189,(R u101 Z2307 101),(R u121 Z2941 121)⟩,⟨⟨Z494,Z4164,Z494,Z494⟩,Z1516,Z2462,Z3258⟩,⟨(R u71 Z751 71),(R (R Z1839 u44 44) u164 164),Z2650,Z3632⟩,⟨Z921,Z2028,Z2792,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z996 u28 28) u148 148),Z2062,Z2829⟩,⟨⟨(R u7 Z339 7),Z4100,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,(R u42 Z2348 42),(R u57 Z3110 57)⟩,⟨Z576,Z1606,(R u121 Z2519 121),Z3317⟩,⟨Z785,(R u37 Z1880 37),Z2679,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z396 1),Z4121,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 Z1369 92),Z2388,Z3178⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3385⟩,⟨(R u1 Z817 1),(R u37 Z1910 37),(R Z2722 u181 181),Z3823⟩⟩,⟨⟨⟨Z180,(R Z4016 u22 22),Z180,Z180⟩,(R u7 Z1149 7),Z2267,(R u57 Z2919 57)⟩,⟨⟨Z451,Z4148,Z451,Z451⟩,(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2427,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1765,Z2627,Z3475⟩,⟨(R u26 Z879 26),(R u37 (R u7 Z1971 7) 37),(R Z2776 u22 22),Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4069,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,(R u101 Z2320 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z519 u3 3) u27 27),(R u29 Z1556 29),Z2472,Z3262⟩,⟨Z762,Z1845,Z2654,Z3645⟩,⟨Z947,Z2033,Z2796,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1014 92),(R u57 (R u42 Z2074 42) 57),Z2837⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2359,(R u57 Z3117 57)⟩,⟨Z590,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2532 121),Z3322⟩,⟨Z794,(R u101 Z1890 101),Z2686,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4000 u22 22) u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1126 u94 94),(R (R Z2193 u44 44) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4125,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1393,Z2401,(R (R Z3183 u58 58) u190 190)⟩,⟨Z671,(R u42 Z1727 42),(R Z2593 u122 122),Z3422⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 Z1933 101),(R u101 Z2742 101),Z3866⟩⟩,⟨⟨⟨Z186,(R Z4039 u27 27),Z186,Z186⟩,(R u71 Z1167 71),(R (R Z2275 u106 106) u124 124),(R u57 Z2924 57)⟩,⟨⟨(R u42 Z455 42),Z4153,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u29 (R u26 Z1501 26) 29),Z2437,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z733 71),(R (R Z1791 u3 3) u33 33),Z2642,Z3501⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),Z2780,Z3932⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4074,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1206 u22 22),(R u42 Z2330 42),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z525,(R u29 Z1568 29),Z2484,Z3294⟩,⟨Z770,Z1853,(R u60 Z2658 60),Z3661⟩,⟨Z958,Z2049,Z2800,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3963 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,Z2054,Z2810⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R u42 Z2340 42),(R u121 Z3037 121)⟩,⟨Z540,Z1588,(R u57 Z2490 57),Z3305⟩,⟨Z775,Z1868,(R u60 Z2664 60),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1050,(R Z2112 u106 106),Z2850⟩,⟨⟨(R u71 Z368 71),Z4112,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u26 Z1305 26),Z2375,(R u121 Z3136 121)⟩,⟨(R u29 Z615 29),(R u92 Z1650 92),Z2560,Z3328⟩,⟨Z799,(R u101 Z1899 101),(R Z2698 u124 124),Z3769⟩⟩,⟨⟨⟨Z159,(R Z4007 u22 22),Z159,Z159⟩,(R u7 Z1135 7),Z2219,Z2896⟩,⟨⟨(R u65 Z431 65),Z4140,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u92 (R Z1442 u90 90) 92) u124 124),Z2411,(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z703 u94 94),Z1750,Z2613,Z3443⟩,⟨(R u65 Z853 65),(R u101 Z1938 101),Z2755,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z284,(R Z4045 u27 27),Z284,Z284⟩,(R u71 Z1175 71),(R u37 Z2291 37),(R u121 Z2937 121)⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,(R u29 Z1510 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3255⟩,⟨(R u71 Z745 71),Z1818,Z2647,Z3545⟩,⟨(R Z911 u90 90),Z2023,Z2788,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z992 u28 28) u148 148),Z2059,Z2817⟩,⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1221,Z2344,(R u121 Z3041 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1600 u93 93),(R u57 Z2503 57),(R Z3312 u124 124)⟩,⟨Z779,(R u37 Z1875 37),Z2674,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1075 u69 69) u93 93),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2862⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2382,(R Z3155 u93 93)⟩,⟨Z632,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3359⟩,⟨Z804,(R u37 Z1906 37),(R u37 Z2710 37),Z3816⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4012 u22 22),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1145 7),Z2254,Z2909⟩,⟨⟨(R u42 Z444 42),Z4145,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u29 Z1457 29),Z2418,Z3211⟩,⟨(R u7 Z710 7),(R Z1759 u106 106),(R Z2619 u179 179),Z3470⟩,⟨Z868,Z1957,Z2767,Z3916⟩⟩,⟨⟨⟨Z291,Z4066,Z291,Z291⟩,Z1191,(R u101 Z2311 101),(R u121 Z2942 121)⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R u26 Z1519 26),Z2463,Z3259⟩,⟨Z754,(R (R Z1842 u44 44) u164 164),Z2651,Z3633⟩,⟨Z924,Z2029,Z2793,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1004 92),Z2064,Z2830⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1225,Z2349,(R u57 Z3111 57)⟩,⟨Z579,Z1614,(R u121 Z2523 121),Z3318⟩,⟨Z787,(R u37 Z1885 37),Z2680,Z3750⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,(R Z1123 u94 94),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4122,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1372 92),Z2389,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z652,Z1712,Z2590,Z3386⟩,⟨(R u1 Z821 1),(R u37 Z1911 37),(R u101 Z2729 101),Z3824⟩⟩,⟨⟨⟨Z182,(R Z4035 u27 27),Z182,Z182⟩,(R u71 Z1158 71),(R (R Z2270 u106 106) u124 124),(R u57 Z2920 57)⟩,⟨⟨(R u26 Z452 26),Z4149,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R u29 Z1471 29) u157 157),Z2432,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1773,Z2630,Z3488⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),(R Z2777 u22 22),Z3926⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1202,(R u101 Z2322 101),Z2999⟩,⟨Z520,(R u29 Z1557 29),Z2474,Z3263⟩,⟨Z764,Z1847,(R u60 Z2655 60),Z3647⟩,⟨Z950,Z2034,Z2797,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,Z1019,(R u57 Z2076 57),Z2839⟩,⟨⟨(R u7 Z344 7),Z4107,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,Z2365,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u92 Z591 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3323⟩,⟨Z795,(R u101 Z1891 101),Z2689,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1127 u94 94),(R (R Z2194 u44 44) u171 171),Z2890⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 Z1425 92),Z2404,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z699 u94 94),Z1728,Z2594,Z3424⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),(R u101 Z2745 101),Z3868⟩⟩,⟨⟨⟨Z187,(R Z4040 u27 27),Z187,Z187⟩,(R u71 Z1169 71),Z2276,(R u57 Z2926 57)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4154,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u29 Z1503 29),Z2439,Z3245⟩,⟨(R u71 Z736 71),Z1799,Z2643,Z3505⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),Z2781,Z3936⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4075,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1209,Z2332,(R u57 Z3010 57)⟩,⟨Z526,(R u29 Z1569 29),Z2485,Z3298⟩,⟨Z771,Z1854,Z2660,Z3663⟩,⟨Z961,Z2050,Z2802,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3965,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z971,Z2055,Z2811⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1217,(R u42 Z2341 42),(R u121 Z3038 121)⟩,⟨Z546,Z1589,(R u57 Z2493 57),Z3306⟩,⟨Z776,Z1869,(R u60 Z2665 60),Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,(R u42 Z2124 42),Z2855⟩,⟨⟨(R u71 Z369 71),Z4113,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R Z2376 u106 106),(R u121 Z3137 121)⟩,⟨(R Z621 u5 5),(R u92 Z1651 92),(R (R Z2562 u58 58) u178 178),Z3351⟩,⟨Z800,(R u101 Z1901 101),Z2700,Z3771⟩⟩,⟨⟨⟨Z160,(R Z4009 u22 22),Z160,Z160⟩,(R u7 Z1137 7),Z2220,Z2906⟩,⟨⟨Z436,Z4141,Z436,Z436⟩,(R (R u92 (R Z1444 u90 90) 92) u124 124),Z2412,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z704 u94 94),Z1751,(R Z2615 u179 179),Z3445⟩,⟨Z859,(R u101 Z1939 101),Z2758,(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z287,(R Z4046 u27 27),Z287,Z287⟩,Z1182,(R Z2299 u173 173),(R u121 Z2939 121)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4161,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u26 Z1512 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3256⟩,⟨(R u71 Z746 71),Z1819,Z2648,Z3550⟩,⟨Z917,Z2025,Z2790,(R Z3943 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z994 u28 28) u148 148),Z2060,Z2821⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,Z2345,Z3105⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1603 u93 93),(R Z2511 u33 33),(R Z3315 u124 124)⟩,⟨Z780,(R u37 Z1876 37),Z2676,Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1108,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2383,Z3158⟩,⟨Z638,(R u101 (R u65 Z1698 65) 101),Z2583,Z3382⟩,⟨Z811,(R u37 Z1907 37),(R u37 Z2712 37),Z3817⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4013 u22 22),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1146 7),Z2256,Z2910⟩,⟨⟨(R u26 Z446 26),Z4146,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2420,Z3226⟩,⟨(R u7 Z713 7),(R Z1760 u106 106),(R Z2620 u179 179),Z3471⟩,⟨(R u26 Z873 26),Z1958,Z2770,Z3919⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,Z1199,(R u101 Z2313 101),(R u121 Z2943 121)⟩,⟨Z500,Z1553,Z2465,Z3260⟩,⟨Z758,(R (R Z1843 u44 44) u164 164),(R u60 Z2652 60),Z3635⟩,⟨(R (R Z938 u3 3) u27 27),Z2030,Z2794,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1010 92),(R u57 (R u42 Z2067 42) 57),Z2833⟩,⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1226,Z2353,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u92 Z588 92),Z1620,(R u121 Z2525 121),Z3319⟩,⟨Z788,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2683,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),Z2170,(R Z2882 u184 184)⟩,⟨⟨(R u1 Z402 1),Z4123,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 Z1375 92),Z2392,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z659,(R u42 Z1723 42),(R Z2591 u122 122),Z3388⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R u101 Z2732 101),Z3825⟩⟩,⟨⟨⟨Z183,(R Z4037 u27 27),Z183,Z183⟩,(R u71 Z1163 71),(R (R Z2272 u106 106) u124 124),(R u57 Z2921 57)⟩,⟨⟨(R u42 Z453 42),Z4151,(R u42 Z453 42),(R u42 Z453 42)⟩,(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2434,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R (R Z1787 u3 3) u33 33),Z2639,Z3489⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1974 7) 37),(R Z2778 u22 22),Z3928⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1203 u22 22),Z2325,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z522,Z1562,Z2482,Z3292⟩,⟨Z765,Z1848,(R u60 Z2656 60),Z3649⟩,⟨Z952,Z2035,Z2798,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3980 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R u121 Z2102 121),Z2841⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1276 121),Z2369,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z594,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3324⟩,⟨Z796,(R u101 Z1892 101),Z2692,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4004 u22 22),Z141,Z141⟩,(R Z1128 u94 94),Z2198,Z2891⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1426 92),Z2406,Z3186⟩,⟨Z700,(R u42 Z1729 42),Z2606,Z3425⟩,⟨(R u65 Z843 65),(R u101 Z1935 101),Z2748,Z3896⟩⟩,⟨⟨⟨Z188,(R Z4042 u27 27),Z188,Z188⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4156,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u29 Z1504 29),Z2444,Z3246⟩,⟨(R u71 Z739 71),Z1813,Z2644,Z3506⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),Z2783,Z3938⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4077,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,(R u42 Z2335 42),(R u57 Z3011 57)⟩,⟨Z529,Z1584,Z2486,Z3299⟩,⟨Z772,Z1865,(R u60 Z2661 60),Z3665⟩,⟨Z964,Z2051,Z2806,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,Z2056,Z2813⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,(R u42 Z2342 42),(R u121 Z3039 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1597,(R u57 Z2497 57),Z3310⟩,⟨Z777,Z1870,Z2666,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,(R u42 Z2126 42),Z2856⟩,⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R Z2377 u106 106),(R u121 Z3142 121)⟩,⟨Z626,Z1652,(R (R Z2563 u58 58) u178 178),Z3352⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37),Z3810⟩⟩,⟨⟨⟨Z161,(R Z4010 u22 22),Z161,Z161⟩,(R u7 Z1139 7),Z2221,Z2907⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,(R (R u92 (R Z1446 u90 90) 92) u124 124),Z2414,(R (R Z3209 u94 94) u122 122)⟩,⟨Z705,Z1754,(R Z2616 u179 179),Z3446⟩,⟨Z864,(R u101 Z1940 101),Z2764,Z3910⟩⟩,⟨⟨⟨Z288,(R Z4048 u27 27),Z288,Z288⟩,Z1187,(R u101 Z2304 101),(R u121 Z2940 121)⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,(R u26 Z1513 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3257⟩,⟨(R u71 Z748 71),Z1831,(R u60 Z2649 60),Z3613⟩,⟨Z918,Z2026,Z2791,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z995 u28 28) u148 148),Z2061,Z2824⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,Z1223,(R u42 Z2346 42),(R u57 Z3106 57)⟩,⟨(R u92 Z575 92),(R Z1605 u93 93),(R u121 Z2516 121),(R Z3316 u124 124)⟩,⟨Z782,(R u37 Z1879 37),Z2677,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1118,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2875⟩,⟨⟨(R u1 Z392 1),Z4120,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1368 92),Z2385,Z3166⟩,⟨(R (R Z646 u69 69) u93 93),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3384⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),(R u37 Z2716 37),Z3820⟩⟩,⟨⟨⟨Z179,(R Z4015 u22 22),Z179,Z179⟩,(R u7 Z1148 7),Z2258,Z2911⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4147,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2424,Z3231⟩,⟨(R u7 Z714 7),(R Z1763 u106 106),Z2626,Z3472⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1962 7) 37),(R Z2775 u22 22),Z3920⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4068,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1200,(R u101 Z2317 101),(R u121 Z2944 121)⟩,⟨(R (R Z514 u3 3) u27 27),(R u29 Z1555 29),Z2470,Z3261⟩,⟨Z761,(R (R Z1844 u44 44) u164 164),Z2653,Z3644⟩,⟨(R (R Z943 u3 3) u27 27),Z2031,Z2795,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z1011 92),(R u57 (R u42 Z2070 42) 57),Z2834⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1227,Z2358,(R u57 Z3116 57)⟩,⟨(R u92 Z589 92),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3321⟩,⟨Z791,(R u101 Z1889 101),Z2685,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,(R (R Z2191 u44 44) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4124,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,Z1384,Z2394,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z664,(R u42 Z1726 42),(R Z2592 u122 122),Z3390⟩,⟨(R u1 Z827 1),(R u101 Z1932 101),(R u101 Z2736 101),Z3854⟩⟩,⟨⟨⟨Z185,(R Z4038 u27 27),Z185,Z185⟩,(R u71 Z1165 71),(R (R Z2273 u106 106) u124 124),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z454 26),Z4152,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2435,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R (R Z1788 u3 3) u33 33),Z2641,Z3500⟩,⟨(R Z887 u22 22),(R u101 (R u71 Z1988 71) 101),(R Z2779 u22 22),Z3930⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4073,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1205 u22 22),Z2329,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z523,Z1563,Z2483,Z3293⟩,⟨Z768,Z1851,Z2657,Z3651⟩,⟨Z954,Z2048,Z2799,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3982 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1041 29),(R u121 Z2106 121),Z2843⟩,⟨⟨(R u71 Z364 71),Z4109,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1277 121),Z2370,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z599,(R u92 Z1638 92),Z2548,Z3325⟩,⟨Z797,(R u101 Z1895 101),(R Z2695 u124 124),Z3765⟩⟩,⟨⟨⟨Z155,(R Z4005 u22 22),Z155,Z155⟩,Z1129,Z2217,Z2894⟩,⟨⟨(R u65 Z428 65),Z4130,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u92 Z1428 92),Z2408,Z3187⟩,⟨(R Z701 u94 94),(R u42 Z1732 42),Z2607,Z3427⟩,⟨(R u65 Z847 65),(R u101 Z1936 101),Z2753,Z3898⟩⟩,⟨⟨⟨Z190,(R Z4043 u27 27),Z190,Z190⟩,(R u71 Z1172 71),(R u37 Z2281 37),(R u121 Z2935 121)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4157,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u29 (R u26 Z1506 26) 29),Z2450,Z3253⟩,⟨(R u71 Z740 71),Z1814,Z2645,Z3519⟩,⟨Z906,Z2011,Z2784,Z3939⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4078,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1212,(R u42 Z2336 42),(R u57 Z3013 57)⟩,⟨Z535,Z1585,Z2487,Z3300⟩,⟨Z773,Z1866,(R u60 Z2662 60),Z3666⟩,⟨Z966,Z2052,Z2807,Z3960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
