import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2289522 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13892812828) (lf 155653) (lf 155653)) (lf 11476983971) (lf 8560262142083443769480) (lf 8389533805)) (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 792728653582860428) (lf 12470404365078758055954) (lf 811091)) (node (node (lf 10256777031044749778962) (lf 138552827412566) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 34638307680279) (lf 9298154428528259072156) (lf 3260687)) (node (lf 6375596055) (lf 864796144030826654) (lf 59380608024612) (lf 3342673))) (node (node (node (lf 2483101701) (lf 13892911144) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 1679437) (lf 69826572574827)) (node (node (lf 14026940557) (lf 12885549120) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 47834259308566) (lf 140754468831452)) (node (lf 18143619768329) (lf 12953493657) (lf 123710025195735) (lf 3211553)) (node (lf 35736342749213) (lf 12953575585) (lf 130857454854342) (lf 3342703))) (node (node (node (lf 1630343) (lf 14228488276) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 778319) (lf 140203907735727)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 123709622493385) (lf 141304359002305)) (node (lf 87421711769747) (lf 68723570860061) (lf 53332622835744) (lf 3309867)) (node (lf 87046200935750735069642768) (lf 117111747322053) (lf 925801) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 15033860192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15637749925) (lf 101553901350691461298487312) (lf 508966138500743216)) (node (node (lf 117108525703317) (lf 15435874383) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 122060556427418) (lf 3219847)) (node (lf 88521223348365) (lf 34638576148527) (lf 9445746397716005191888) (lf 3178821)) (node (lf 8265006124671624773784) (lf 40136939708425) (lf 131957033337000) (lf 10201194520)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 876635) (lf 13429788193594314408012)) (node (node (lf 1433735) (lf 13422362682) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 5704925204) (lf 2072789)) (node (node (lf 118209782161559) (lf 138553498501216) (lf 118209782161559) (lf 118209782161559)) (lf 34088551858198) (lf 69825498701915) (lf 3195157)) (node (lf 10805829783) (lf 1581121) (lf 61029942616135) (lf 3277151))) (node (node (node (lf 4630618117) (lf 126455112319016) (lf 4630618117) (lf 4630618117)) (lf 30239724199971) (lf 14832771277) (lf 69826572574767)) (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 122060287959238) (lf 8523726910)) (node (lf 17593863946248) (lf 100067639099544) (lf 140202833862815) (lf 3326241)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 1071984270166769830) (lf 10201653272))) (node (node (node (lf 40134925950981) (lf 16107536496) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 1008925627905638600) (lf 141304224686305)) (node (lf 119857371898002) (lf 1423205656064114716) (lf 123710025212113) (lf 3309873)) (node (lf 123705863954589) (lf 954875284410613892) (lf 860201) (lf 16107233392))) (node (node (node (lf 95117487743109) (lf 17047126142) (lf 95117487743109) (lf 95117487743109)) (lf 32438747488291) (lf 132506252353737) (lf 141303419363561)) (node (node (lf 7822230218758660702340) (lf 16913129596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8855234388183685070992) (lf 121510733455517) (lf 3285391)) (node (lf 990879889489084564) (lf 69823216705567) (lf 9445746397715736690848) (lf 3293511)) (node (lf 1335331) (lf 468418346611163144) (lf 7449960547) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 11544100904) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 1794253) (lf 139104396091597)) (node (node (lf 2214731785) (lf 14362001466) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 14564368581) (lf 2072701)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 69825498701855) (lf 3227927)) (node (lf 12819095707) (lf 35738221944865) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 13221568645) (lf 1474732) (lf 13221568645) (lf 13221568645)) (lf 10847144907794660253730) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 140203773386943)) (node (lf 14563942553) (lf 34638710399003) (lf 8265145767599913156766) (lf 3326245)) (node (lf 35736342732817) (lf 46734412161093) (lf 860263) (lf 1474695))) (node (node (node (lf 40134926082057) (lf 1474618) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 1008925627771322520) (lf 1157564759124345056)) (node (lf 33537319477269) (lf 35738356244527) (lf 141302345490593) (lf 3195197)) (node (lf 106113677893785) (lf 1468229558850879559) (lf 62129453998121) (lf 92369177608216))) (node (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664867) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 139103322218701) (lf 3178761)) (node (lf 1302559) (lf 96114251522628260181950494) (lf 811043) (lf 3244363)) (node (lf 2886000675) (lf 128106595147913) (lf 16040960235) (lf 92369446043676)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 810740302977712260) (lf 1794243) (lf 1135039063399416012)) (node (node (lf 5436088337) (lf 16912449594) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 47834326425623) (lf 8389492796)) (node (lf 7896026205551422750854) (lf 12953510057) (lf 69825364418591) (lf 3244315)) (node (lf 14966841503) (lf 292768064666468384) (lf 495453140528185382) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 1597612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 8707854109071898083468) (lf 140203907735787)) (node (node (lf 3422740499) (lf 14362894422) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 119311441764505) (lf 1153061708313116862)) (node (lf 50031738707987) (lf 270248416591036442) (lf 53332689952801) (lf 3326247)) (node (lf 53328528744465) (lf 4899512325) (lf 62129454243881) (lf 1597575))) (node (node (node (lf 92919001391241) (lf 1474639) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 53331750363153) (lf 508967238281003088)) (node (node (lf 86321931657363) (lf 14362001487) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 51683154083866) (lf 1157563658807279808)) (node (lf 88521223397517) (lf 35738356211743) (lf 123709890896033) (lf 3326269)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 128108608430249) (lf 10201022488))) (node (node (node (lf 385055) (lf 117659958689846) (lf 385055) (lf 385055)) (lf 95119232770189) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 1482917) (lf 139103053652125) (lf 3244301)) (node (lf 6375612447) (lf 140200686117039) (lf 7315677221) (lf 3178833)) (node (lf 6644129827) (lf 8560262142083443769540) (lf 1941613) (lf 105563585773596))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 93469629776035) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 1744981) (lf 811059)) (node (node (lf 10256777044239291965458) (lf 139652339056726) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 30239992635415) (lf 9298167940976408625308) (lf 3293455)) (node (lf 6375858207) (lf 1144019871287656622) (lf 57181181870116) (lf 3227987))) (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 5436448837) (lf 62129856929839)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 51682885550102) (lf 2089087)) (node (lf 18143619751945) (lf 12148088985) (lf 140202833862875) (lf 3244321)) (node (lf 53328528793629) (lf 17248559295) (lf 130857454854310) (lf 3252619))) (node (node (node (lf 1122313) (lf 14362706006) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 909391) (lf 140203773485287)) (node (node (lf 84672462880915) (lf 17047249022) (lf 84672462880915) (lf 84672462880915)) (lf 11215908654132681310224) (lf 123709622493337) (lf 141304358904033)) (node (lf 120407194837147) (lf 68723839311901) (lf 53332622835744) (lf 3326251)) (node (lf 87046201075363972919820304) (lf 112713432342661) (lf 7584161865) (lf 14362402902))) (node (node (node (lf 7379454313395251101828) (lf 15436513382) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15637749897) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 99516339626117) (lf 16107044943) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 123709890978005) (lf 3227907)) (node (lf 121506840682637) (lf 34638576148511) (lf 8302034753247350751392) (lf 3211591)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 1925227) (lf 13892780056)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (lf 1315073083908046852) (lf 1486246157188972620) (lf 139104396091627)) (node (node (lf 1433759) (lf 647226) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 46734747664404) (lf 2072757)) (node (node (lf 100615985488019) (lf 139653010145376) (lf 100615985488019) (lf 100615985488019)) (lf 30239925518358) (lf 53332690034719) (lf 3227925)) (node (lf 12819112095) (lf 35738356260913) (lf 57731273252903) (lf 3293535))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 15906513101) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 999917878962077846) (lf 8523595838)) (node (lf 17593863929864) (lf 105565331456152) (lf 140202699612375) (lf 3227941)) (node (lf 18143888220177) (lf 1614019) (lf 130857387475110) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 16912842876) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 1958095) (lf 9372022478413690945710)) (node (node (lf 46731190509587) (lf 123158724870216) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 1008925627905638552) (lf 141304224686273)) (node (lf 1286173) (lf 1423205656265465884) (lf 141302345490653) (lf 3326257)) (node (lf 123705863954585) (lf 1630279) (lf 7047028777) (lf 16912539772))) (node (node (node (lf 95118293082253) (lf 12214288438) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861283) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 7822230220957885309060) (lf 17046683727) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 139103053766813) (lf 3293443)) (node (lf 990879889489084556) (lf 69823216672815) (lf 9445746396616225063072) (lf 3342663)) (node (lf 2617548835) (lf 468418346611146760) (lf 7449960491) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 12080971816) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 1925325) (lf 139104396091565)) (node (node (lf 3288473609) (lf 15033172026) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 990910679573102740) (lf 1024108)) (node (node (lf 6715326495144419672198) (lf 138554572243056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953510069) (lf 69825364451415) (lf 3277079)) (node (lf 14966579355) (lf 292768064666468384) (lf 495453140528414790) (lf 3309933))) (node (node (node (lf 11074117765) (lf 12215222326) (lf 11074117765) (lf 11074117765)) (lf 10847144912193109418018) (lf 15906611405) (lf 110621361578709332567638062)) (node (node (lf 3422724115) (lf 13423370312) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 122060220711062) (lf 140754603065566)) (node (lf 14563877001) (lf 279256166205636650) (lf 9371954918371161129118) (lf 3211559)) (node (lf 53328528777233) (lf 5167980613) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 9740205143287027277828) (lf 12886376512) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468396903785332744) (lf 53331750395921) (lf 62129856913457)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607919) (lf 1794139) (lf 1157564759124345024)) (node (lf 144131132739452940) (lf 35738356244511) (lf 123709890961617) (lf 3244349)) (node (lf 123705863938201) (lf 1468229559387799623) (lf 7047028777) (lf 11543969816))) (node (node (node (lf 918820095555379332) (lf 12214460470) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361732267) (lf 8855378520966094717072) (lf 132506789224625)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 123709890863261) (lf 3211529)) (node (lf 2214846491) (lf 106115691372719) (lf 7181492323) (lf 3260747)) (node (lf 3422871587) (lf 114912455598217) (lf 15906726059) (lf 12080873500)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1925315) (lf 1080994218401956012)) (node (node (lf 5436219409) (lf 17046683706) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 52232641372183) (lf 8389492796)) (node (lf 1253401) (lf 12953510041) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 131407277777095) (lf 3260783))) (node (node (node (lf 1122439) (lf 13423181896) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 1695823) (lf 132507192090799)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 123709622509769) (lf 140203706269886)) (node (lf 10404224882845128286226) (lf 279255615845777434) (lf 6510329936) (lf 3162411)) (node (lf 53330676293657) (lf 5704884293) (lf 7047274569) (lf 13422878792))) (node (node (node (lf 110511187435657) (lf 1695924) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 62128917192721) (lf 508967238281003056)) (node (node (lf 99516339626131) (lf 14362992726) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 14967087323) (lf 3162371)) (node (lf 121506840682651) (lf 69823350956087) (lf 141302345474209) (lf 3244351)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 132506789159081) (lf 105563317338136))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 97318390243469) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 1482901) (lf 9298167940976811344076) (lf 3162383)) (node (lf 2080595991) (lf 140200686117023) (lf 6644342821) (lf 3211601)) (node (lf 3615787041520735256611) (lf 7969930299079227113608) (lf 7584194667) (lf 13087506460))))) (node (node (node (node (node (lf 286739) (lf 117658213859356) (lf 286739) (lf 286739)) (lf 1351717) (lf 745549) (lf 68727060930637)) (node (node (lf 1433745) (lf 12885426234) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 46734814781461) (lf 679987)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 1826911) (lf 3326223)) (node (lf 3468267126628559306774) (lf 1144019871287656606) (lf 59380607778852) (lf 3211615))) (node (node (node (lf 1409392645) (lf 117659019165736) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 7315529805) (lf 69826572574823)) (node (node (lf 11879587985) (lf 116561118134336) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 122610110881991) (lf 69826438225983)) (node (lf 17593863946260) (lf 12953395353) (lf 140202833862871) (lf 3277089)) (node (lf 35736342749209) (lf 17248559281) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 15033794656) (lf 22541666164741) (lf 22541666164741)) (lf 8486322021408760414342) (lf 1712335) (lf 140203773485231)) (node (node (lf 1220629) (lf 13422420040) (lf 1220629) (lf 1220629)) (lf 11216124826914795094032) (lf 119311307448473) (lf 141304358904001)) (node (lf 120407060603027) (lf 1423172670715281436) (lf 6510215200) (lf 3178801)) (node (lf 88521357631641) (lf 954875284611965122) (lf 7584161833) (lf 15033491552))) (node (node (node (lf 1155085) (lf 16107602032) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 117110136348821) (lf 16107823216) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 139103322218715) (lf 3252619)) (node (lf 121506572181645) (lf 69823216705591) (lf 9445746397716005191840) (lf 3227975)) (node (lf 8265006124671624741008) (lf 468418346611163204) (lf 7449976939) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 1695949) (lf 132507057873069)) (node (node (lf 927837191354318982) (lf 1695802) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 46734747664404) (lf 1745077)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (lf 34088551759894) (lf 69825498701911) (lf 3277077)) (node (lf 14966595743) (lf 35738356260897) (lf 61029808365639) (lf 3318163))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 14832738501) (lf 69826438324271)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 122060287959190) (lf 69826371108926)) (node (lf 14563877015) (lf 105565197238424) (lf 140202699612319) (lf 3260709)) (node (lf 35736342732825) (lf 1630403) (lf 1908841) (lf 11275395112))) (node (node (node (lf 40133852274697) (lf 17047060606) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 1712209) (lf 1974385)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 977398781112287384) (lf 141304224555201)) (node (lf 18143888236565) (lf 1564735) (lf 123710025212065) (lf 3309875)) (node (lf 123708011454623) (lf 56630687899719) (lf 7584161865) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 1342130966160039970) (lf 132505178546321) (lf 141303419363537)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 123709890928845) (lf 3326211)) (node (lf 990878240020267148) (lf 69823216672799) (lf 843875) (lf 3162443)) (node (lf 2885984291) (lf 128107668906183) (lf 7181459499) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 1794255) (lf 132507057627309)) (node (node (lf 5435957257) (lf 15435874362) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 1761367) (lf 8389492796)) (node (node (lf 7895918115861830975622) (lf 139654083887216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405033) (lf 52232909938719) (lf 3326231)) (node (lf 12819095703) (lf 35738289143856) (lf 495453140528414758) (lf 3342701))) (node (node (node (lf 13221601413) (lf 1409082) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 14832738445) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 1597519) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 123709622509781) (lf 140754603065534)) (node (lf 7969714099905612644488) (lf 279256166205636634) (lf 9371950412022486253726) (lf 3227943)) (node (lf 53330676293661) (lf 5704851525) (lf 7047274537) (lf 1105978))) (node (node (node (lf 9740205152083120300036) (lf 1597620) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372936) (lf 62127843418129) (lf 62129856716849)) (node (node (lf 10182728842672787832836) (lf 14227767375) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766697) (lf 6376087635) (lf 1157564759124213952)) (node (lf 270233571774644236) (lf 69823350956091) (lf 141302345474265) (lf 3277117)) (node (lf 106113677893777) (lf 127008023060679) (lf 132506789404873) (lf 12080840728))) (node (node (node (lf 253969) (lf 13893025846) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (lf 11289668611578869858322) (lf 139103322218653) (lf 3227913)) (node (lf 2214846487) (lf 106115691372703) (lf 6913024035) (lf 3293515)) (node (lf 6644097059) (lf 128107668906181) (lf 16040943787) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 25841275035683) (lf 1925339) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 13087801408) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449600047) (lf 51682885648454) (lf 17249050845)) (node (lf 18143619768341) (lf 12282306713) (lf 105785658228184424664121374) (lf 3326235)) (node (lf 1318945) (lf 35738154827808) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 1237127) (lf 1409103) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 663631) (lf 140203907735783)) (node (node (lf 3025491222364862709779) (lf 15436636262) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446953) (lf 123709622509721) (lf 141304359002353)) (node (lf 10404368998033204142098) (lf 35738222026781) (lf 53332622835744) (lf 3195179)) (node (lf 53330676293649) (lf 5704818693) (lf 7047274537) (lf 1105999))) (node (node (node (lf 110512261177481) (lf 14228553812) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 101553310987325458780586000) (lf 4169459615997977296944)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607917) (lf 14832853147) (lf 3187075)) (node (lf 86322065875085) (lf 69823350956079) (lf 123709622460577) (lf 3277119)) (node (lf 123708011454617) (lf 1646665) (lf 131957033582760) (lf 13087473688))) (node (node (node (lf 647215) (lf 126456051843126) (lf 647215) (lf 647215)) (lf 130304007577741) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 8265136760400524181660) (lf 3211535)) (node (lf 6375596059) (lf 140200551833775) (lf 7315431461) (lf 3244369)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 68727060930667) (lf 109961632350236))))) (node (node (node (node (node (lf 141839281831940) (lf 123155772080156) (lf 141839281831940) (lf 141839281831940)) (lf 2751766563) (lf 876621) (lf 8389501005)) (node (node (lf 1302663) (lf 1597498) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 5704925252) (lf 6577340466)) (node (node (lf 118208171548823) (lf 131956428636256) (lf 118208171548823) (lf 118208171548823)) (lf 34088551858214) (lf 53332690034775) (lf 3178773)) (node (lf 10805829787) (lf 1144019320927797406) (lf 1892455) (lf 3244383))) (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 7315497029) (lf 62129856897071)) (node (node (lf 14027071633) (lf 117660629778496) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 122609976533143) (lf 8523726942)) (node (lf 13745371906056) (lf 105565331554472) (lf 123710025162911) (lf 3293473)) (node (lf 53328528793625) (lf 17248559265) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 15436447846) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 1695943) (lf 140203773452463)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 11216124835161333678096) (lf 123709622395033) (lf 141304358772929)) (node (lf 119857371906203) (lf 1423205656265465914) (lf 123710025212121) (lf 3211569)) (node (lf 106113677910173) (lf 918844288368394372) (lf 860233) (lf 15436144742))) (node (node (node (lf 1207006482650996740) (lf 16912908412) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1400875) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 7822230220957885309074) (lf 16912449615) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607889) (lf 123709890977949) (lf 3260675)) (node (lf 720662262378037388) (lf 69823216705583) (lf 9445746397716005126304) (lf 3260743)) (node (lf 8265006124671490523280) (lf 468414498119122952) (lf 7315742763) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 1679555) (lf 139104127639725)) (node (node (lf 1187857) (lf 14227767354) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 5704810516) (lf 16913170612)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 12819292311) (lf 53332690001951) (lf 3211543)) (node (lf 10671579287) (lf 35738356162593) (lf 61029808365607) (lf 3342687))) (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 10846928735012546469922) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 118761685827734) (lf 141304358756543)) (node (lf 14563877013) (lf 34638710399027) (lf 140202699579551) (lf 3309861)) (node (lf 53328528777241) (lf 1613893) (lf 7584161895) (lf 1409159))) (node (node (node (lf 40134926016521) (lf 12215287862) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 1008925627905540248) (lf 141303419248833)) (node (lf 33537319477275) (lf 35738356244535) (lf 123710025113761) (lf 3178813)) (node (lf 88521223381137) (lf 1468220762757857351) (lf 7584161833) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (lf 1342130966965370923) (lf 132506252353681) (lf 141303419363505)) (node (node (lf 17044108140563) (lf 117661971955796) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 123709890928797) (lf 3350935)) (node (lf 990879889489035404) (lf 96114251527134608856825886) (lf 876643) (lf 3195211)) (node (lf 6644080675) (lf 119310502125705) (lf 495455339820105770) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 11274764328) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1925327) (lf 139104127393965)) (node (node (lf 3288604689) (lf 16107044922) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 52232641470535) (lf 1024060)) (node (node (lf 7896026205551489900678) (lf 139654889193596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282405017) (lf 69825364451359) (lf 3195163)) (node (lf 14966579351) (lf 35738289143840) (lf 468430992672604198) (lf 3211631))) (node (node (node (lf 11074183301) (lf 12886310976) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 15906480269) (lf 132507192090855)) (node (node (lf 1812127763) (lf 14228676692) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 119311441764553) (lf 140754602934462)) (node (lf 1269787) (lf 279256166205571098) (lf 1843297) (lf 3309863)) (node (lf 35736342700049) (lf 46734143692805) (lf 7584161895) (lf 12886007872))) (node (node (node (lf 110511187370117) (lf 13423247432) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277356552) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 10182981046450943836164) (lf 14228774996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97318390276241) (lf 6376087579) (lf 1157564758318907584)) (node (lf 270231922305826828) (lf 35738356211759) (lf 141302345474257) (lf 3309885)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 132506789404841) (lf 100065759117336))) (node (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 128654538793122) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 121510330736797) (lf 3326217)) (node (lf 4228128799) (lf 140200686117047) (lf 7315677253) (lf 3342667)) (node (lf 3422904355) (lf 128107668971721) (lf 130857723322538) (lf 10469457948)))) (node (node (node (node (lf 1409359877) (lf 11274936360) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 1053962173398220994) (lf 62129856929895)) (node (node (lf 10805715085) (lf 109964048269376) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 51682885648406) (lf 16980484317)) (node (lf 13745439023113) (lf 12953493673) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 18144022470681) (lf 12953575601) (lf 131407143297191) (lf 3309935))) (node (node (node (lf 1368199) (lf 1695916) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 647239) (lf 132507192058031)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 119311441666201) (lf 141304359002337)) (node (lf 10404369013426501148690) (lf 68723839311931) (lf 6510329888) (lf 3244331)) (node (lf 87045020344130017658339344) (lf 11953868503918762827780) (lf 57731273269289) (lf 1695879))) (node (node (node (lf 110512261243017) (lf 14362771542) (lf 110512261243017) (lf 110512261243017)) (lf 11342749833) (lf 101553901283135817486237712) (lf 508967238012370992)) (node (node (lf 99516339658901) (lf 15034081376) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 14967070875) (lf 3195139)) (node (lf 121506572230797) (lf 69823350956063) (lf 141302345441441) (lf 3350935)) (node (lf 123708011454609) (lf 44535120453701) (lf 128108541313192) (lf 109961363914776))) (node (node (node (lf 1216014783430770704) (lf 131953610063926) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 130303739076749) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 10256632915856673923090) (lf 131955757547606) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 34638307680295) (lf 9298167940976811344028) (lf 3244303)) (node (lf 4228112407) (lf 140200551833759) (lf 59380608024644) (lf 3293521)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 8389501035) (lf 10469629980))))))
set_option maxRecDepth 524288 in
private def p2289522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e13a8282959b18742ca4acb8a0a1aea564c3b507c92b1e1da8584932702944c94ac58d061602561c52508d212ec2b04ac18a52159c33886b8957f0b7c166808c92bb016c4ae471984ea080a371c13d000e1b8c38c43858a0a1aaa1c1c38501160e0a3b7c40b0c621dbc3d38796957b131c2348562957714142544ab9807a00fc1884ab7897a12b255ac6410cf52ace08484aa94e322345384ab18cee155c33c4aaf8c721ad2556c429086619ea555c2e708de19ea554c06b12a92a9e23b847b02012a9628c851312ed2a8e53f84869543141429d4a9f8d8a18f433b4a9d8c3a196238fc71f00fd2a6e29d83df09392a6610f81fa952f01fc0df871f8df61e9438f4a958c3a19da549c08501060e1a131c26307f52a4632186b4951f113430e865e89630f54258475d86de1d7403f47018f3a1c0224dc49b0b2d2a36449889b0a1a22424aec46d12b9258630a867a87930eac1e44887910e25843fb4a8b8baa18f433e4a89833a0ea2543c6390c1a19ea4acc54d03be25644d186410d710b2e4d1808d05960ea2542c04308012a0e0ca80c2950315dc3434a7f8d0212142c14a7d8c3a1aa253dc4db095129e6216842907f125a630e896894ef0dd41b9808c929f00fc02085a885c30b842e985bb10510b864a7881c859f0b841674a7586fa0dfc046405980b202aa281c477094113fe281841109fd29ce01e8041096529c63da808c94df03b4536c505095929ae31e85d50b4529a623e850709391b6e3d286db000d299e4528a658d1a214a4bac40b02ee25d2531c19d0a89298607c812694bf03c409346f58f461bd252ec8ad14b718043494a598c7a16824bac97500fd295e1a186968eef1ddc2054a558d1a23e2529c21b062129463458868949f11641f44a4d9296226a525c2a50621292647c868d10d1291e3458916948b0a24521c5f90d2529061a68310947f0ed42454a3d8ae615d449d4a3b87aa168251cc0f501e224fa509c3b5142528de22b83ea946b1a142444a338442165a518c0f9061128be1e6859692630b6c165808c85870b0c498807e945b06bc2a246fd8dfa01fa515c56d0b2528a60c98148944f01c41434a25844e287a511c07f0ef21e9437d4a21867a25aa50fc2eb069e0c1a50ec1b50739286e095812500961b8250cc477091128060678a00942f115c2a24945867a25123b8c771081525160d683968edb102c4a2876c942b11dc2434a138ada15fa508c3b50b861612507c21b04a128360dd8124941705b44f8c0c113e128262c18a078d02122a502c3b51321280e1da848e940306bc4ffc051025527f6038816e93f70b8c33f47738bb619fa374c40b0dd21dca4fcc56d0436165a4fbc07105111b8617580f101ea001c36f86e10dfa01fc4fac22306c20c1a4f9c2a5040209da4f8c18f029127be028812693db197c1f2861d079616aa4f5c5b5044e09424f4c07f06e21d76380879d0eb9279e300869493cb167c13249e38c1619d24f0c6370b41277e30e85a285a30b4404649dd85ce0b4c04649db88da023236ec6dd0eda102a4ecc1091335275e2b6858093ab0c2418380fb045a08ac49f49d38f4e1b7a4e8c3db0bb20f5a0f3c35b0c4a16e449141e183c2020c0f349cf812602441cd422f849607ac11749cd8bca17a42bf49cb8326137c29949c988ee127a4e3c3e7012a0f924e2c3650611270e19f8816891b11e424649c18c4a19624dfc3d5096526f634587d493771dbc20549b98d1622ba4dbc68b101a26d619f87f693671a2c44c45ed8bda0cea4d8c6bf135f149435b49ad86ca22c24d5c20d040526a628686aa934f1a3441149a588d2131c2b549a386f20dec04649a186b61aa24cfc63d0d691d9e3ce8766933b0d3c428499b87aa12ba4ccc3770d69265e2b685b10b05265600d83ab075a0ffa4c9c2a103160232167c2cf0119264623b848a8d370d0c34d498f87aa169a4c6c70f0e2f1e9c38b498b93160b5416c88ac931720dc17188488e7b1e9c39e498986460c9442948b7916e006a4c3c7c111ae02324c2c8870f6a006a4c1c6bf115126061908323103125fe345868d11ed25f6171867c92f70d9435549798c4e187c4bbc07f081625d637e87a70edd25ce0da853e92e3063c060811292df0af44b6c6250cb525ae0d6839c92d3141435349678476169a4b2c4e103220e024b1c2270b29258627984e7083d253e2de88cc925f215c4a488d10d66253c438892f0d6d257e03f80550df61e9437849358b2a1a0c185492f8c7a23341a6892f113e22241758307044e0c7c40e492f8c7a2334326892f12691c163b586ef80fe1bbc3824935869a231449c8309072e05d449a495d80d602aa4adc2dd075125660e681df0119255e1138306929f2524468894f0d6d2556144828503fe09da4a9c1bb072d25462378566929f0ddc44f894d9112252e19f869692931a2c42b494780d60a224a2c6dd12871e443044941836a0e5a49fc00700fe1b7c3d386fc8dcb001c371c6e50dc524f60418085070124ee003840b0dc61e8c3b84939867e222249bc33f0d2924d61838395072e089c1168097126701fc16289318df61e943a2492f85d62222496c6c30d6d24ae0eb81c9011924a632086b4924f22244478925876a121a20dc41b0035248e113859512431a0c183491f81f2128248ec0fd0a1e0d6448dc49f0d0a0c2248cc4510a89) (q (ReplayFast.packedGroup 6 0x2d64310822315da2c825cacb95173f0e2419646d786aa2e743558b9b0dad2e7615d81b707352e6e0d28b998302049236bc3550d562d645bf86d710c21b244328b75172f1c043c48a190a351b5e1aa838916fe1a8c29b81bb1686283436b839b0c9a0ad4380871302060bcc23d80b70d0e15b45834b9585fa2dfc42986cd0d961724430886516f22dd45c9870f0dfa012c0dc845b163604a42a180c90a1a040a5c9cb8f172303240688b7b0dbd2e3e5ac8b6a971b06e45be4b8b88f2142426c4b8985e2094c0f8834b06712e1e23b847b13a7274c0814b8189ae2e025a8c18116a12e160bb81790d552e0e38f81c2970302dc3714b7f888611043534b7d80960afc22d809c96f70bc45bb4b798a222d425bbc2070ae229fc3434b2f8cc2196c2288b2e96eb0d9c5b9c6290d512dae5b5868505e20bcc5b8c48b077a1b7a5b5cb6f16b62dac5044b6f840e082436f847b0d0e15ec2454b6d96b616145b5c3bb0e752d961d78038904320845b24b698c061dc25b3c3550d552d960078019002e1e2a54ec5f915392d8e1aa8ad296c31cd41194b5f8c4a1a9a074c0bf01d12d762a186550d592d6e2fd856f0b012d6623c848896af0e8c1884b558c422d4e2fd865a96a30da4355481b801e206a5a7c35512892d3610d8b4b81da0c42587c8a3161d2d2623b8b3c95df003c5774b4786ba0d7c3754b4588be1b743bc4b4386aa26a2588c85b16212d061da83ea967f21d400c800f002e1eba59ec0cf09112cee1d7858285470a8c3244b39876a160a59bc61d0cb52cd62828b33889a159a598c459089e2c72597c6210e752cb6375874d07a12cae11385b5165315b42cb4b278b960ed45044af1801e2bc2592c44d0cc12c8e30986a0964301fc38087410e362c7e136813d06752c76284851112ed2c6e02581b902552c6602885d104ad2c5e0958125009628e258ac04504a52bde41f88490c222bda576c537035e2bb257bc00f15ed2c4e23d84889623006400b800f0f492c3e00c8017001e1e9a586c4d702792c2e572889095af04dc56b4b0989ae04f428d871d0f1d2c1e354833b052e17ac582c07f0f3e18c2581c45112ed2c062e58ad495ff0f2c2554afd8bd62bee003874104d92be60b7816b01b6052257bc01700321e0a4c6c0b7027a26340804af5857a0e6a579c36505d627444e24af18032005c4c24aef8032005c3cd4aed819e04ac092804500962bb42a2843d13a12bb646e89d191820c1a40dc0191035230611188c09377141429f48c394622b941a685050d6d230610f8a38917f0edc24748bd887e1c141e948bb8b92209a08cc18f0182046245cc46f0d8615aa45bc46f0d8619fa45ac6430bed1d7e3af893e91670b7436783a88ac715942b184690da5227602d846d015521be2b7868690ab15c434348398c0220aa40dc0170f551fee37286070ee11f7614282810c1a0064007821880371f2400d47c58f8a20e23e6c7cb10351efe3d487dc8f5f1ecc3fd47a78f6e1e9a3d2c7b10f491eae3e088b68f471f0c3d1479d8f8e1e723cdc7ab0f351e363e6878c8f171eb43c547838f5e1e0a3bfc7bb0efd1ee622389d0883f1efc20f475f8f7a1d7a1d6c04107590f6e22383da87af111c1eb43d9888e0f621e9c43f07a50f4621f83d0879f10fc1e7441f8f72107a00cc019083d003e007841e802f005c20f401b917e006a41cc8bb0035206e460801a8fbb1f7400d47fb90de006a3d3c89d00351e9642a801a8f4722e400d479d917a006a3cdc7fb00351e36461801a8f17206c00d47839072006a3bfc8b300351d7e45a801a8833106400d43ad875a006a207c40f00350eae1d5801a8ddb1d7c37647598ebe1d623a5c75f0e951d0e3af87428e731d7c39c47318ebe1cc2394c75f0e511c763af871c8e2b1d7c38a46f78ebe1bda205c78d081501fe3c6807e800f1e3400347278f1a1c9a3bac78d0efd1da63c6878a8ecb1e343b446e78f3a1b9a3a8c79d0f351cb63ce872c89031e8c24047358f461cd2395c7a30e551c463d187108e171e8c385474d8f461d9239dc7a713751b7e3d386de8e131e9c3a847038f4e1c2237dc7a50df51bfe3d2873a89031e0c240440b8eea102a17ac74d05e901fe381807e8df71bec03f46eb8dfe01fa003c6eb000d1b9e37380068ddb1bb400349598d9e25623b7c4430edd221e446888693af16c44eb49d1875a27424e2c2eb138918ce221863288bf10f422f4631888618c231ac4430c69147e220851e8a37110428d451d8882147222ec43d08b9118621e846080c700ec031406180760182239c44508e511c6222847088eb111423a4115807a045208cc03d0231044e01e8112822f00f408b4243807e090a324c44b0c91090601f82408a67112429943c587560f121e3c3ab078d14d622485348a63112429843db875a0f6a1ebc3ad07ad192e225864a848b00fc12243d9875a0f624e5c449139525c601e897095d7268c3638529151f1ae4547856695d31894573c56d0b292b9623b80f9093d2b8e38987018e0201fa570c10113a7001c4e9870e95bf1aac35483070612255c28685e50446040431887150ebe1e8256ec65f15b3187435d437588f61a1a1b9c37306ea29dc035816b02de02fc0748149001a00dc20e8ad895b71e9c01786df8dbe001a56cc27705012b5e062816895ab0ed41f34ad38c4a1aa2568c09504ad) (ReplayFast.packedGroup 6 0x1a9c355857d0aee1cdc312836504a21a1c178823298630d9460f4c2f8dd61bf45b58c2d81920344615cb7b0dc930a644082eb18470d8c1844c1d81ea307a5b6cb5b16da180c39d4c159132307423c8b59167a03144fe880c88ab2d5460a8b5516ea08241038c210cc2308c5d78455184f032449d4c238dd6304406486e4983b193429b86d1182601e40d38c25183a1a8c4738b5b04a2095c0228c230c061ddc376821f183d309606480ef0249308e5ad865b13ae2db43cb8634983b01d403c88e70412081c189888105d60d8c51c83089827239c60e8b5b04a2095c0258c130c061cec37e8223183f0c4c4404c1d91ce08241038c210cc2116c473865b0cc211445f58c1788f6032424446af80061fb444c88f7057a2884406864d07121b643698bd511ce305c35785e308122d6c6078c1f00e214a457c46af8c9a0e2436986a30db214dc44c87ed17aa0af447386af1632094412b804b17772eec5a5c47901791abe47387ed11322f5432683890db21b4c15e8a21182e203435185370f9623a410482070d5e11e45a5857d09160314064816f02d21b94195806b13e229d4188821b04aa012c0918bc30dd52d2e5ea82bd11ce196c330813904aa086c60e8b9d036e0d341a781291696220209cc40500a2012c22e877d0ef21b9437d82f302720d44529c29706751abe32683890db21b4c15e88e7183e14143578525120228644e48ae501da047c4408a5304a9305e29b82bd09a6148c60b8c1f8412081c60f8c218c0617ec2be87770dda11ec064848a983f0af432d861d0d760d345ce839b1822032409186e504aa0a6c37540bd8812101415e8b1904a2095c022804b183a197c22e877d0ef21bec1a8821d07362fa4372812105e604e405e4c1d853601fc375879f0c6a163c110868718370bcc3724c198cb6198414d8a239446117260bcb5b182b2c64128825700962eee60986030e761dec37e845d1775304e32d8b6d05361bf2608c65b0cc22f4c5898bea981f23a400c800f002e1f32001c0030325303603589a2981709cc1414c0986ca2cd618988769037235c40d419392fe2172001c9bd00062fc40c9868b166a1a82603c4650acd2ee602581ab02552bde57b801b8c26185c4728019001e005c00d499993321a825c9c4690acd2cd643289998c2620c221bc4bb114d064e2e78437133203140678b930d161fcc430885b0f621a840b781690bf22cd4429819305660ea4418832900d629da0c9c6a30c9a198432d844d0c3a18942b5856710c6137c0c98535097612942f085a0966b0af41aa8661166a1aaa5c9c0cf018a173c5bf8b7516f21a2c3f9816f00ca2e3459bcb930df926665768b7516fe2ebc5c7461b8dfa198432d8bd30c422d6439d44378b9e2ee406280cf0c361a2c43487f310c21a840b785f9180e10dc42989990c3a17c432c8b11089a148c2b3461b8b9e193434587b110b621a43f986a102de17e421b8b3710a6266430e85f10cb6186c1598c0380d6268c1d4499993320ca25dcc68b0b9e1a842fc88691772301c4298c090c3a300c32d4c098d6626642828861109e1494572885e980f17e415e866110c211342b38523180b20c430b860f16212ee64348b3710a62ee4601c2b318030ea41bb83289773173c59b885316b221a4330865b087a114430e89991806188c39d807917712cde2e782bd166e3002601cc03034e049407a884e98072c6c5c74c01837621a457a834d0d69000e0018bf097ff0db41b586fc97fb087c176830b023e09525fdc2070b012fe606d80e313092fde0bf812497eb0d345294bf380962f6a5f8c68b10a1000e00189bc97df06cc2a24b2f8cc22cbc22d86fc92830cf44a04bed84a2008412a4beb8dbe1b9437e86230ee1000e345800297d3095c091839a97cf0a4c3544be580a2094a5f1cb7f05e22c1c5f0c5750b2d2f7e285853e97bb117c2a24bdb836e04aa5ecc6c10d9a242a4c1c98311612f5e21e84430cbd2f561a981a515e92f4e211848e978306ec5e04bd1808a04aa5e7c2b705320a74128857d0cb52f3615b865f0cc20a6c2be82509797001c3ab4bc98eb20d2a2f6c5ed0d0d2f1e3bb86ed178b0bc442a4bc386a20e6a5e0c43d0882150a4e8c7010e261224342847708f6040c1a789d0977f109c2474bbd84d208740fd4bbb8536197a5dcc7850e1e0adc2e78b59091211dc23d851f17762ed40228b5917721dda5ddc12704aa088c0814bb98dda08741038250976f01140178256976b114429d4b9796b22e5a5d9c04515e52ebe025812b0132025c58d807715da173c12a865f04ae18940f58baf0d0a0bac179848b046600bc5d8c6df0e652ebe0f58b6f175b1ccc3c28ba304652eae37e847b09161a1c1dd856f0e752ea61638250974f2dfc1b28ba592ae2c1a5d1c36514621aac5cfcb590a352e3e37e85cf171d000e0018b9f12892e861a98396972b0ad41a8839496fb2df445886bd11592df636086cb1229251643486c110a5000e5bf8b950006031406780d1109e1fcc1b289c515e62e7408e88530d9a1b2c430886502de01945be40038006012c58d812b036e214c36688608daf1e1428d400395da2dfc0018355128a1b5c35482eb138a255c1838b5901e2088c10f8b210dfa188438b813d160d2bb65c28b510249000e5bf884f10a60bac1b289c515e61b3436586a9060e03c4001886110ca))) (q (q (ReplayFast.packedGroup 6 0x33c068880d02d204dc16582bf18690b2e06780d101922dd44578b5516f61b6c003874f0e820d2c136833906260bac440413996ea239c5d78b5680cb22bc3f688f7122e04e406280cf10ce20340b7831311020bac1658065183a308a165c7cb11d20acc1d48c0d1095019643380cf101a0c4c44080c502de019406880c91226239c5fe86e50d5e2e34165890882731fb445789170f9623a409c81711496212c4988c00949730741898125110205dc510c2eb061104e648988f702720afc15b88e7171d04e647b87ed1226245c09c8909122622bc3f682cb8f9623a4473884b0596023c16d83a9069a0ddc44082eb06120c1c58c88c085972bac165413990ce2d6460988ae817b000c3f688f7066e1f2c44c88e9017a04e406280cf101a288403c807502e20d4c0d28b37109605bc035808d1496245c5bc86ab121214145dd4a4b9096033c40680c502de01c40b481370566193452589091696159c5438523181d28863f680d10192239c510891706aa1aac2828c3b0fda0e6c0dd8bbb121128863f680d10192239c61d87ed144224245b58bbb9696159a5d9c1b70dd52dae28285251202272457280ed023e0474440825517ea0e6a510c7ed01a2032447381bb17860e6c1a6834f110230cc025861b8c3604a209cc00311ee0cdc05e87ed11322fcc09c8b9b034a2cdc576812502560acc48b80f7049e093448089ff14120eec510854312122d2c292856694432344326844d08be2a2c3be890f0e9a15b44e8c3cf0b2d04e600188f7066e02f43f6889911ce04e41aa86ab0d5214144e882b505362f0c12a890900a2159c23488d093a30d543558bf30e022e5c38981bb141a2d0c589812b1766040a09cc00311ee1fb419b80bd11ce226409c8909122e2fcc43387cb11d22d2c2b38525120226441de89d105160ad4510880d1482212a5a5c44d08d22344547c051168129062948523011a01ac57c49d191ce1bbc37586fd0ed6305459388d108d2159c2828525120211dc24e89c901e60f44372856d05e21a1a09ccbf303762834095804513a20ad45e140bd8fda226448982bd144220345ea88e7017a031406480d102d205bc032884b00d604e44848a41122e2dd41aa8b9d186529063f680d101920af43e588e911ce2a3c046828b1866012c0db82550252086c0768a40951f14a40c88a8e8273034406482bd171a2f0c61940bd8fda22644898bd511ce2fcc05e8b7506aa2dac60d40bd8fda226448988e716d60af405e813916330114104825682730af45ea813900a227bc58c83b504aa081c2458223170d04e65f982bd17aa04e45ad8bbb04a104e615e82071696101423c848b179a15f432d8c19027209525a5cc21182102f65b58bf317aa30bc5a58479041202f25a5cbf317aa1bf43758b6b185e30545a54b6b97e60af45ea8bc316af2d645b586fc866f172419b445584ae07ac12a4337800623dc44c845512260cdc5ab88af0d9e1b144848b79122d2d5e3f6833716ae0314067880d02d205bc0b8807500f21f2c474838906a6069459b884b00d6023461889170daa2d4435581290a0a1464028890111a212ec2b14c31826e244c36189091497212c15980d101922dec372873f0efa17b434182eb11020df461885830afe081412785f902520a0c0768a4a98630eec1da8bdc8bdb0cec13685e70ade17b4242857e96af244c57689170d861b1448488af034e2e6c29f4b3786a606941cd433790ce1fb45ab8b37018a033c06480d1101a05a409b891311ce30ec45786c5122e30c45bd86a90dca0a4c39f875306960cdc2f5826c98770aec15a8c329873160c1358c378776182259bc913166e239c48486cf0d8622bc48b8bf3056a0d5460dcb970d552cde48988e716b22c6c59b88af0d8a245c60d8c3117cd2cde58d81bb141a0ad459b812a971306bc0924b5792261fb44738b89019203445ab89090d9e1b0c457891706aa2e741cd86a91866048c14d825496af03143f680cf101a05a409b80d1019230dc02581b904ae09540948207043603b43728753148222bc1a586c516ae245c4408c3105d60cd2520c389173a29041954c3781a203244738c33178622bc3628917186b2bcc60f4bc383762f0a619cc2b0dd530a611982549713244c4738b8912121b3c36188af122e2fcc1aa86ab0d522d645cb829b14320944244851b0d0a2dbc3c24b899226239c5ac8b1b171222bc362891718360d9c35489a90c3a18bc14d8901121e095402888d10baa28ea60dc8e70dde1bac37e8c1b0412305260dc8e714120eec3bb856f0b02179461886a8982b081c60d8b6e97132c6c0dd8a0d073604ac1a88b37808a274222ac00308aa219a370c07108711156001845510951abe17586eb0dc2088c185461b969a095222ac0030fda23dc44c86af115e115460e831318511156326889911ce2e2448b86d116ea14dc22a82bf166d11565ba88af11ce2d5422a861b018a033c06480d116f6203437281690e7e1d4c09b826d069630c419b4b89915e226447386c71212305415b82bf0df61bac3a78b8f018a033c06480d1101a1b940b48571040e04dc2c086571712048c2a24c158d8e24243e588e9182a304c269847916b2303c59e8487018a20340b4816f026e27c403584d91346141428386bb1202187432184b30cb6243c1e585770b25186e23c8b75175e2e5c30d848b00fe) (ReplayFast.packedGroup 6 0x2a3c44f4c3f8ace2a1c1668a4096ef2ddc2b38565089a11a4266889f00a227bc1f480ed079612ca5bbc5230a522c3c0388af88597149416541c3838621440e187d9111e0cdc5bb8c3f0d2d3116182825498871cec5ff8b7312ed310607a8124987f1a4c1c48601112e1b3c36288931136222c2ff860715ae033c50081af17722d645a2854495af222c3fb83450eaa1ba45ac8ad7171530f6372875306892dde19b8b770d2d30ee15a835d07292dde61881c3110a1f6444783370d220d0c3fb88350c0217fc3038897186a03140b7806b00de018419580c502de01bc03883c902d201ac44780d1019217e4442888b111a1ed417a81e9040e15c460f8c2f14fe160c0a08927076a2afc538828b0c7630ec44d86d508d22ddc33c81f30baa094444a82bb0716165c35583cb187a144c1fd84bb112130f63b8874d12ee14641e74c3b911a1ed43618a7511261aec0dd89ba85eb0bf444586ed000e1ddc17a8bc2986b20d44458bf30912123c60d86850d0211e423d857d0eee1d0c37681e917f230bc0b78169028201ac538828b12ee09bc0d281fb02560494126817f073530c63498336985f2fe44c2806f02dd307e4468bf902de05a40378071130a05145784c1d847e168a600c24b0619070e19b81c30fca1f546008b0698370ef41048a0898031f8452d87eb0d9e1b143f387ef16f21a5c34983310bfe2fd418987d705d627141b28adf815e2b7a5fac7e1091e2864244842708f61ddc38a8101138a0c4c3eb4be385d62fea583c94b0fb5070e19b81c310ba1a5c52d833f0682300443288590fe61b3c362886110d22de434983310bfe2f8c2138425091e121c2a280c50192034434281b9024605a409b8bf506ce1aa43178b0697eb1bf403f86df0e920b1c22a4be38eee2f8c06480d117e92f8e39d87630eee1c745bc8489091e286458d8a0308f60ef44bb83cf027a1bb41b3821d17c530560818128982709cc2fb4c099296214a600c33f10a5070e19b8ba7038623d45fe86cf0d8a23c447c8693166b30042f28c090d56142459a8077009606e42a2845301360c4c3b78255044e21da59ac5e511aa2cd43038b1c98230bac4ab4b3591aa0a6c1498bed15e62cd2600cc090d512ff64a588a484d317fc34a41c3838609a434b4bf596f61bb22f6c3650d5109a634983410ac609a45fa85ec97f70d9419d45ed81a20324062860717921b3c36288dd100e242c0b48b7b062604dc003887b0e820bac579836500ee17b25e4c8e317912fd634983410ac609a406880c916ae181c5e486c516f62f6c49d83318a122e2c19886aa97b71b943b8831308f2220c2438bd585d62a025e4c31310fe0bac5bd86e50ee22f0e23c84379502121a134c489091e1a1423c847b084e10dc5ab8b1b0eee1c745d683bd16f21bb44bb813d06ce09a419d45638bfe1a4a21bc389086e1b3c36388e30ac6245221bc38911ba241c39d87710d8a10dc48547298e2e04f20e1c94b03861a5a2b1c7710e7610de5768728838722844568691068220dc3fc86930bfe181c5e188a90d8622c40e180c5019203445bd81690dda04dc3bb8479090e13641da85050a26227c21b856283871224247847908f60ef43bb81c30dda012c22a809702552f0e2fc87b71146228445685370daa1a8c5d680c5019203440b7816900d601bc0388bc3011a0a2c5e4804b0372151404d845504ae1bb42be8777179b11e42434bc9975a03440648c33034e14fc2a281810a1604a439d80510ef6117a5e1c14302822c3c3d38639177709d42fb4bad96b2286458d8a030e761dec3c2845f0a8a14ec0d3851e8e53070c03b804b0256025c22a825516321b94179847b0d0e15b45d641c38e761e143bb872915da25dc0e18367024a04ac35580450a3611dc0798bc68c5b18b43544baf85762eae0db839c974f296c19b4ba3834e03d40944b8f8a0a17d435d4b8d8c421aa250dc8d50256011450d8b3496df01441f44b6b8c0a1a4a5abc43d088214ea5a5c17f02f60cea59bc365060d2bae2b88bfa949720f44bb4337800602f2165c4bb0ac902f641680758d16204a032c9cf17b5000e2e4833700061fb447b8899017a019403a8867115e292c57682ca9497193445788e7018a033c068880d02d20c4c09b888105d60d94579833b12ae1aa419a8077179217ac3d086308597307c32688e705d60d944e289570d560c1c0788505043e088c165804b163604ac4848bad012e02642b386df176e11a4357c3eb11a10b2e1758365060e088c10f8b59138a03c45d38a390dfa1c0402287170f1204ac09e81af174501d645787ed0f9623a447389170d5e0b2c03a817113ba292c18983a901a222041a682eb02711abe42582dd18010b2e48b88af0f9623a447382cb01920344189888105d61abc4848aeb011e012c0dc89a302520ea407c82b313ba240412a852f044e1ae431e890e95d70bac09c834d06c20ea437582b317fa1b92165c917115e1934473831311020bac357890916360b2c15983a9069a0c1c14786fb15831d1416346af8f9623a41b4834d134628c44a8852512010da61d48ac113b90b2e45783131102239c5ac8b1b05d62c6409c83610dd61bf45b78251043e2eac3724139860e230418440658fda23dc489806502720da45a88b79170a1aac48481290a0a14640288565120212ec468413990ce22bc4738139018a)) (q (ReplayFast.packedGroup 6 0x226c30e89a0994b1724650cca1102d328e51d889099430c7c4284c9f896e12a264ec5c71111276e5458c9713b5326e04980950cc1326629286c30d65325e31e86b303321ad264ac0950122150a627cc4f0939324e0a184e099230f3424e4c8f85b219da646c6e90f12147a645c1b9025124fe111821f127d32261258126990f065c0894c858616165c07683cb095d320e0dd853e99032fd437e4c7f8bfe081c49d4c7d81f20f342814c7b81da12b263cc12718ef032406886de98eb03240934c45988a04a2639cbf5061531c615d81bd073931be287850712ed2eb62828bac98db18a4310897698d7084c037828918d30a042f9827698cf06bc29f4c65825604a4064810281ff02bc07f4c638b5e18945154ae98b5e2ba211fc23f0621318622b854298bf14e432f4c5d8caa1aa2629c477093931461ae82b907352da62fd8b689813160c0218c08989b1a042c94b0388b62c0a625c0f914621a1424f4c358d0a04e2619c3cd0b25174622b85d10cbd30c6286853a81d706ec1cd40e781ce002c0754bad975a1aca617c1a9072d30ae18583070dce05fc3898100855b0cfc42842ab85560ab435a4c1f88ee11ec2cb8c0d8dbe1d8c1e742d185ca0b42604c3af07f5300e1e7874d0ee11c162ca8593044a1c141e740f7808a033409540f381ee03cc49f4bf585da0bbc36f496185be119c4b04bdb8a4a12a25e4c6450d692f0e1ad86aa975b18742c94ba78a1a1a9a59ac2af05ba268c554c63915512c2e1568240960f15fc340848695bf033c0d689fe95af116c0dc8544948317a434349798cc2196c22d845112f1286e23b850d0912127c08e853e928f0d944d448d785d60d944ab47e386c60d84375407b8b9201ea3dac90b11a6240c23484bb0ad50bd61ea8a58838706ec2a284870846117a03dc07b0386214216dc2db128d070e19b869700f6070c19b82f5106a1f64447888b062621ac52d889705ba0ea41a687b50fee033c5dc84890d0a306c09c47b5911e1f641c4888d0f6a296c44b82dd07520d34445814b068a1d5434985ff0c0e1ba43f184791126249c5208b93070a226a3f1c3890296222c44687b515ae2eb444d80c517b51ca6035816e85eb01ec5d38897066e221441a83430fee1f64447888d0f6a070c3948893186217fc30385f9186a031406480d102de05a403582f5183e30bc0a08a71157e09cc31d82830cf608142348a7f124d1f06282852516151ca6442883506861fdc3ec888d0f6a06ec2a28693089a10942fc85ff186a031406480d102de05a403582f5183e30bc0a08a71157e0dce31d867a85eb07a417a832a80f70cdc03e81c300f6302441887b110b61fcc52d886505ba0ea41b9832880f70cdc0e1807b160e1a5c3f187e10fca1ea41a087d30f9e0c4c3eb82eb13ea296c3f582dd07520d3418489570d2617fc39487e714821fbc35586a916a214143188b930aca1e643d087df099a1d34377849507a60ed44e347298fa60c4c3eb82eb0fd60b741d4834d06121d2c5e187288e9705d40c0853e8e531f4c18987d705d61fac16e83a9069a0c244fa87e10e521fbc56f8bf48e531f8c3f087a91346023c303897682e70d4c0b9839680f7070c19b807b0e96296c39480c50d2623d43e088d7062621dc17589f50d2e0d04420880305ba05bc0b483a900d604dc1a689a3060e255c19d88f9043e179c13686a911671cf43cb86308e531a4c59a88f10bf223d41c488d50f82235c189887705d6315c4fa86970682210416e88b3069a0c24183895701e2087c2ff8a1b1706025c090808f04ae268c10288f905061aac35482670c620cec3cb84d70e512cd634985f911ea1f0446b869706822cd4420880311f20b741d489a300d605bc17bc2f705111ffe02281268e9701ec5fe8336887700b4015858280f70cdc0e1874b0d26180403d433185e60dd203dc07d0d2617fc303807b018a03240688bc906622dfc21d87bd0ffe2d5c41e88dd11d60da45edcc0d02dd0cc603e807b0d2603140688607019217fc5e48b7b0d2e24ec23c8331090e15dc2be83b50d0e314c175832f0d521aac2898517149630cc02586df04ae1c3c6264a4b85360a4c12843318c0e17fc23c8331090e0c4c5ed85770d0e0bac3fa88330f6621d40b782dd180501f61a0869680f71a4c30385ff0912123c615868108f20ed4625843f088601ec03e8b5716fe164c5254c4b891211e46158771189625dc5768bad18a105ce0b9833498b718d432f4c5985261dba520c8b306f2268c5208950949725dc52588dd11c623ac46288e105ba11a45454c558ade15fa4fac2eb13e9314662a8c5118af0bac07a8c2298ab27bc0ba89fe98a71a1c1758c51862621fc3fa8833110621ec3d9887510e222cc1bc8a411725313e34085968e970cdc0e18c310c021a5c19f8341115a1fe441b85ff0c0e1d2c2698479090e12241da80c5113e05bc0b48071026e2c3c26c8505172622a428488b1185b18e4359474b91421dc4625874b185a30aa626c097182930ae025848f025615f45bbc09704ad1d2e45087770e961dc441b8977058e2c645bb80c918552dde45688a115da22c45d68b771151312e62580c901a21b945dec2f1040e15c45de4c4b8912123c60d86850d0211ec2be8bbd0dc931261f288c4988f03443724c3f8ee215c43724a819502122a5bbc7b711462ddc61f844d08d2) (ReplayFast.packedGroup 6 0x223224cc4990b2d112625c84a8888f21d422388ed0d8a3322223c4470892236a694c8a30626216a41fc6cf107e19ea46dc365138a26a407688da907f0b7441f4d27882a105c206833f1119006e472883f082a006c5218cf29a4b02bc1854d2385de03c418548db8966236a59bc2eb166d348627c84eb0031347e32d818f0cb134762e4882a9a3717244094d19905e20a44b6882a9a2f06741cd4a0f84060acc5074d1581da0c32689c12104a934462e4882298c711dc48f4abb98c62d7c1e58aba9a1f29bc3554b6196c22d1a686c34d0729341614282810bf208142c04d0390ca0af440947dd850a18543ee4d0190ca2b4c43145af8b5e16d42e2890c8b5f20ac2d78828949f013c527487381a2306a0cdc68b110200dc52d887e806f00dc17c884e806f213c0cd886b03b221ec0e887d710ea1ecc0e389dd14d621cc18f88150d162204419868d125221dc4418693006e17e430385ff050627dc5bc8a1b04e609c46868b3e984f09c41404ad181362b4259ac67d085619da555c10318850bde0ae82f68337066c4274a8f854e0a020cdc31f102a0c840cd868d00f525d62e387af876a32ea246c60b0d4107fe36286390d71066e681819b03b21b3c6808d0710ee213c1d48321063e0d343eb881503fe220c34985f90d521874558867b0b5a11342348a8f10e107fe0cd86cf03b20ea43d787b310ea18e44d18d051555066e6838d010d2207fc3d988750336220c3628d03091a0e844d189750d2617e459a883292eb1a4455684fb09ba059c0358832891b1b141d48a6b0c821ae426d8aad09f5066e680887b03361a4c2fc87b310ea20cc24682dd033a29ac0b18545050a1134154867a891b0b743518d0110f6066c34985f9109e1ecc43a895b05f20d3454989f7050626a435586a9054e21e4282861d011a19dc33d8195074f339423843a380de0a220cdc84f033621ec68388771a021ecc43a88730d2617fc30383a7102a0e8c0ce81d114d6151429f87d705161424288850d163a1dc404a871118c90e9e108883287473404427819b1a0e1a4c30381ff07120e8c19087d687471a4443b887b074e286c34985ff10e60e8c3b88711091a144458e81b900963192246c53f0d5606e44ba43a789a62e2c27d8137086a059a1d1c87b0d2617fc1d2850907450e96355829d0d4d0e8e34b8205029621cc3bb8759068a0d9c35485c91495066e01b887b1a0e21dc680884f0d221ecc43a8873063e0c841d383a3074a205434987d70bf2286c41982db051227dc141815f09f6134c26d886b16f2181c2e485ff1a1a07a4138808d033603b4621897706ce1aa45258209184e1232686c4d30ee21c4420e841904ee02b41458103188625da685c04b0251342603f879e9a0f1a344274d058c1a20ca681c2dd106534064408cff8d16213a66fc27305091ebe27384f3167d07fe41981ff0c26290c44041ff99be0b740b28285051207fc3d780db109d33f6130867699bf038c4274037806e2204419884f05ba085c0378a44806f00dc3098832806f1b2c00587b310ea1a8466f84eb167e20cc16e806f050a0a24139803714d6059c4ad8191029133ee3808713020533e602881288e3f1c7c0e04cf7841e085c3e64cf585560c424efc21b13bd33ce30a860d181d322e2e0865e9887012c6454c1996fe310a0c7c43d031d2f5e5eb8c1899e311045cb497997ae25e259ac44b1669307e3408c1e97d7110c5f54bcf8b8a2f3a1b4c6cf06d12cc62208b3098db110c6364b03887a2c0a637c44118dd2a962208aa4963b110458e4c038882300a635c00d18d532ae47589768007091c00149d9897e2762652c6151949284e2d98a1292531b144944bd98baa32aa00dc60f0035260e5ec898295e31b2c591488d911a2bc23dcc0410f710f6e02083da87b301041ec4cef826e057c19d8267050933a6476800f19d133b62dc82bd04a13206025804519012ce62b685b3167133ae2268544971303e45c44ce991da006400b878c831f195c0c74ce78c1e1a82626cc4d0941339625983ed0959338e11d898f8bb2263a601c50d0a12300a670c07112a90f5e02083d699bf13e43504cdd819e280a594c5b31651336e08784b299b311640de854499af11642a14a2f8b6615b45174cd588b20faa1d9c3b3077224ea669c4e709c10456060811499a3189430085af0cb525a61ea8a3b12d212a2667c62f0d5124a61bc8928999718046654ccd97fe1bf428886aa999715b42d785809993112c22486b2998f16bc2ca418f960619542f74115831e0452662c5a307da16aa661c0e1098a124a660c5230d6d2bbe31b85aa843300c41e440158016005410c480190022bba65fc2bd072916a62ec83d50b5132f620c87a3075a00f42594acf8c1a2b3a644cc890615123610382090c0e17fc2be848b091a11ec49d4cbb89161a042bf4cb98a1214fa65bc4570a7530fe2b78c3e996b05442a24cb38c8e0de435a4cb18e6a1baa657c293051e16524cfc6bd133d32b614482810c1a09da535c1d514d532ae31b8a3a995318dc2d14ca78796314a652c2d913ed26864d08c9d97e222624d0c9a10b82225a535c1c7011926864d085c9102d26866528885055a32742d68315064621ac3ec85b1112a268410d8a6b113618f452c8a3b0796224448f847719471a344474a6b86b61aa4186861d01f2328a4d0ca6b0b46)))) (q (q (q (ReplayFast.packedGroup 6 0x37061de858289f71a7409684bf0d1613ec4bf8939867e223a27dc5c91786141425983cb09ba24e446844dd876a0f941f385390736093c6bd403980de05bc0b3803909ba13ea6dec6df17ea11ec18480af091136761da883a90e3212c19f88348d3b161c096887910ee12fc43883b50ba61aac28285090d1612cc44083cb0d2618042ff860707ca1a743544d9b8036366c2868d9d11562f0c43e4d9d803636f400d8d9b1b6a26a26cdc01b025a366c45588fd10fa12fc1ad8d9c9b37006c6cd8dc1113e12fc4534dc18236370425f8879104a36ee2de835b1b753706438881d06b60b846dd4d9b825a0f746cd84c89b7f1a5c4404d9b8036366c6dec86d1032089c59b88849b370f741ec801b1b6a366a6ddc22712ae105449182ef0d56110c317851102021c3c3898bf51b731c0415d8bec9b6f1a2c4404db586b60d544354db388f2147a00dc01b062e21a25d0c1a9174136c6345890e87330acc1cc4daf82fe127a6d4c68b14d9006e00d8da89b5b1a2c34b89089b530c5c4304da7867a21426c3c68d0b3935f6345885c94db35f46c18da71b0d006e6d48317003621441aa8b4310be04245364dab8136150a536ca6d0d5536a618b88529b4f0d544484d838a1a360a6d2c33d0fe5006e18e801a9b471a2c4844da1833a14fa6cfc7490589335e06c8cd69b3b0f646cdc3850965006e18b801a9b07360c34b4d99957e0a2200dc01b10a5365e1ca839705761c7a00dc01b0b390ab615686969b071aac1c6853e9ae7325412b401b8036214a6afc58d0d0d006e430801b10d12a3611e82710405006e00d810901da1a24121835511222a344e4888e8037006c43049cb9876360a07fc0910e3d006e434868900360bf408d824306aa224407f888e848726a442f423f8076357a098c611162103fe5ab835f0a1a28644e4853f01fe06f43888b46803735cc1218131025e08fc25f83d9106212cc28289cb02d2006c34f82750bee18743534243848635ca69ac35510a1336e4a08850848704bc11f84bf07b2336c098812f048620c403787a48487365c69a83110116090a6cbcd350322059a11fc317047d36564578d9380fa22126c8c68d11e136061a18d809b1f1a2c52b89089b030e5c0da8d809b1b252c4494d8b8d16362652689169b0f1aac4a58a8c847f0c7411f4cd781ba1e9211fc23f10a506ce0d98cd6847f08fc4304d838eca0e741cb82bb168d1d960d081b10dd513163b28736847f161c11f83dd097e1314434881310be21742868d850a7e06a40de8d8318762cb2617c35f185d36162868c52965b10fc5964d83871a26a26c0c697101908fe11f88691ae721446b987f29aff280c6bd80cb01a6081c3724c1d8dd62d1c15a839a847f08fc60e88689afb24045a18898983b214442e84b91686217a11fc869047e16766bb869710cd08fe0978483099204242c3859d047e0d3442b8d1b076a1aac35485050a1218744e684b3183a0f2c2f083e50c9a35f22cec4830992042409885870266167466d80c3079604dc5c5885710a2346c1aa83b50d561aa41f289cd08ae35f6227869d8a7231641cd459d8f4a120c40988310b9201bc0b78d3502ce13e434f869d0106272c0c883c508e212cc18880390b3e167410d82050cea340c1284d7b876a2a8c50143b7876e121a6bcc1a90a7d35de15688668e0f03545bd86db8db61c1a6bac3a50ede1a9a6b9c3551281006e00d816899b7043c06189cb19b513a627484f7162135b66b686b69acb003c00c8d649ae311b45454d6f8a5e1ada6b6c52f011935ae173867e9ad314ac35d44fb885a13ea647c5d7191d359e29586b29acb005c3df4d6386ae0ae41ca4d61820e0e024aec4e7181d073e16f81cf12b902a633a80a90ced357e02d808c8f731afc35945a38b561ee42d14d5d8d1222ba6adc5c10b8e233a6acc5d90b4d027e0b4816d0312027c0f24d578d8e26ba6aac4bb0ad11e8e007801700321e8a6a9c017001e00643e24037806e21fa6a8c45f0a75353e0d7812a9a9b005c00c800f0f39351e2348d469a9718f464c4d498d7e1b0c4894d478c7a175433a4d4581da04a252cc5d514b10bd62ea82f48eff00643bf4d438c22118c33a4d41807a01042574d3f94ea1adc35a852f1a7b19040464d3b82fe04a269cc63d0b45321e64384a89a430af41ce401b80363482167c01b059d1f7600d87dc93b7006c4ed4a6b803629aa168c01b05a10da600d8368801f006c00740178036005a498c01b1261006600d801894ef006c53b49938036264a53ac01b14e9268e00d89a292b3006c4ac4abf80362afa4eec01b13b9023600d808c9257006c4954d37833206542564d3582ce05bc26e81489a6714143564d3184e60ac2697c3cb07cd34b6388810290b70d3c1ca401b8036216a695c3af07f92eae1608baa9a530b041cd4d27837a0b041ce4bef88b62fba20bc6ed0ed5006e20b8a5b0035249623b89248e5f001c397820a9993038c037816c99630a6412848ed927e0c2a474c1510a7d2396658823291bf31dc67848db82a2122203dc24700f5228e37a805290eb14344b9483f8ae207ea225c2010481111e3018776888b0d3c4a0401b8036216c20bc68b11d1103604b89768037103400d4415844e0c32206cd270d2d0e8e10983a28037228c00d88e5088a112c206883f11bd103669488a311ca105420b840d088e) (ReplayFast.packedGroup 6 0x1bbc58e87811aa1371e30e86789b8b123c2a2812b012a2f4c1f1845f00aa1bdc3c04beb88a22faa64acc9502512cbe23c847b0279111e3778dc5165e2d542234dc58b8617144af4b5d8776123a57bc39b15ee14445ae4dc38dbe1bcc02a4dc189ba1aa2571c9a90d52040c1498ae29b131424355401b803622c46c4801b14a1316e139808c825b04b428149238f2e316a027c04f127d04b63b183d08037006c09684c98646218200dc01b0d1a214c00d868d0992167234ecd770d2d1326344801b825a006c193c32310b9006e193812d003626246e0892302361a7417784c89b83295c515c32310cd248e191884e864f0c9c6e945ef8c5617ba465c5b114550c9e34583268d3b1a7446543279ba20c9c34e89231b770bac428492390be0d6c491830891970d6c6878d79060e232c18444c98d0a0bb42448487077a13226bcc5111af113761cd854505261372687c1bd0736026c2a243278d22064c6e98dd1064e1a74600c68b10bd0c9e34584bf10ae12546e8811b1b9621441ad8243166e2de435481eb05360c9a465c243180212244658aa69803090c057810111971c4c380829b0d51090e22184410d5904b60968243097104b612188f11152209c00d887b06b62374096811b1b76242445d86ab119623ec28c8a571ba9232e1ad86ab0a0a046c46e849b120a336446583b51a1e12a42568683079603b42c18c0107cd36ee1218dce94df2714491ca6f1785126e1ad85bd0936248a627c5bf079a313a6cfc50d196d317623e84d88487317453282429b3706d41a1839688a72c0c318876f0f42114c3774c5d98ba361c1214d0f9a1e0c226c0c68d10cd35fe1248dc68edb10943b64c5d8d12090a57bcc6d0d51041e08384aa876f182c57b4243825a006c121886d10320edc6e188a5003621b445086ab0a0a142428688a71b8222ac66c889f1ba622bc34b86930d5217946bf815114050ede121801b103221b40968dc3076d25061138ae6903f30fc2c143b7914a006c436811b0b921aac282850d114e37044558cd91b36227a121c01b048606d41db881f102a0d6c1cd89730a8a14445f384dd813601fc62e8d9e876f090c4a0835b0296046c6e283b71b0223da1dbc35b036a295c4738af51bae0e6c4b98545056a144428686ef1b761e0445e85c909ba0eda6e2c68b048625041ad8cda9283006c6da894110d50ede22f83bb084a2c1a121c2431b8a29b2121c243076e1a2c6e644fb8a121aa4569862b09f537062b685b5044e105407684ab0796165a6dfc2091b810ede6df83b706b604b44478ddd9a1e27126e3c68305da0bbc56286a90b0617941d943b7892a36fc1ad812d023636ec6e28bc31b8e141466c8509088212546dd835b0b920edc46886930c02181c35485ff0ede1b7462c807704461bc412a8c7b97da014a1dbc5110a0a0d6c24a83b718f60c326e3c90f129622526e2c68b048533661ea84b101da371a1dbc4410446087c193ccd9064e1bf41848bf50d0a0eda121cdbf06b637141214ddb85360c1a6e2c8131b7e12541ad812d023636ec6e2886307aa371c076899a9b8f0c3410d86a90c3a16aa6e2c85d0236371c42b4dbf803637446c7c8811b7e2d0e19f886a89f7275c4cb83bb0ed904b627d812d09731a34430412d89f612e400d8dc5003613ec25c812d1b1e2d0c34e835b128222426c7c7f50d3a201227dc4fb115204b44038d8f10c1376617588929baf0aec0d8839a89f704b427d87f91ba636526bfc5d30a8a113c6bf87709ba71a2c42944fb825a006c27d87f1102a0d6c4a088169ba3006c67f412d8036046c0a5812d0972374c46e887b104e22a447d835b1ba2242435585191bab224c19f89f51b2d374e09684b90036374c6e2cdc510d9374e096801b1ba2374c34e84b91202252c4484dd389722d0a6e8c68902590f1e01a83c6968721e45a1886a964f174c1da8aa3164d373e34588609b9b20b44e1c9c30d2d372e2e38d7a9b93046c0a58dc78ba6366a6dec41707a136e630e8d329b370ed46bd8a03090e081c104847b09931b9c38680d4864f33643a586fd0dd636f43888001020104b66cd88a9003621ec1ad8827025a0c9c26484bf11f6126c48286a90c3a36e46624b0b877628520fec5a70b4207f45854da981321c7a24dc2270b7a1aac20a89210935132641388a906b623c426488cb0ba61a2c48486ab076a141425983cb1b5136e610d8b37112536a61f38893166e0cfc126839492470d6c11389570d56105449182ed05de060431781010e1e1c4c6dc86de9b37006c1938d9b10da20646d48dc5914e370c4d44dab812e36aa6d4c01b10da12fc44f8da91b870d944424da98ba6229445083b50d1622bc34986ab0bfe181c6bd84870a121ddc103820908f61bb26cdc01b09f620541ad89a909f6209425f881d00360c9c40a811b103e208c2e38d7b076a052c345882d17861a4c2ff86070a12280c2438771005611ec38580d489f7366c2c3801b09f6125428684c907ba36a41ad835f06ba21dc6c28b2d037a14fa6d4c9a909f530be183830901f624fa34ec50d178513ee00d8db51b36006c193869d09f630bc34b868b120130be2c384bf0b9230ec1cb8395185e06f445e8da911aa231c37e8bc30a720fa4024824d17ea0c1a6d4c5c91876161c1cb81bd185e22f434b8bc30d1613744684b0588862c1227dc4fb1b51)) (q (ReplayFast.packedGroup 6 0x171c5634429885210ac3504d4796ae3542229c44308a5250621e8da88edb10f43b645b58b6a2502694c6c31a8d335e06f8cd699e7184c67943c788620f1a225c2a5089531462b883b50afe195c1f54c418b9e09525e1c65b0cbe109422e4ba586aa2fc40f34ad5807a04440464875858206c41ce45018d562e6c28041e7974a334448988e703ce219c43a86d31a52220462080d115aa03e4518891b17ea146435486290df92b5647388751882034436983e30a6e2b5407a811d18a21bf451c870117ea1e2418381f517861a1c6d1c4790a352b565698c4101a2091c186830904360bb45fa8ad50e660ae41184d9797ea0c22620c6d307c614dc28081a5188134a618a81e695ab0e6c0d286d307c61aac480890f0a6e263c46886a90b9a18a445e8cf102462b5268cc1ad019e0492668cba510ce079c5d283230fd9324619e889894672e6c5ac89768da706dc69446af864635da280c6a90d5618a467841e7974a244c0f3882d11ce21d42e782bd073606dc0d283e30a6e1aa4355862919e228cc4d9820718ed079e5d2882d1226079c48786a307121b4c43a88670b9e0af41cd83950fda239c1f185370d521aac5c286290a0a140407f8da904ae19842be831711021abc2638cd9142a2402280c505033a239c29b8483029605446eb8a190dde24043c784bd0a3615942b484d3085214025d2ca5b12dd25b65d286aa8b5f115463b41e783ce25b42c385af07c614dc41688e712260af4312887315d2197c32d8221084a2b4c1af8c910afa2f34610496d92da25be34b833f112d25b62c385af13ce161c351860112da365c68c496d8c0225ba0f3ccd112da20b40f3891292db161c2d7896d1056238c24d887e92db18944f3896d07161aa24b6c60112d9334666887ed062e219a668c697067e225c6688d9787162b4a2e1c3b50b8632ec2bf80c901a230fa61bc733046126ce0d289b294230ed450883eb0afe32ec023857101921cba2f3c5830bce30da3bfc017001e1dfa6c1c4f10c2e1a826bcc617167d34b614d876e8e3f05e438f4bb3834a2eca614c45518512aae40680db1555346e26b876e99f30ccc0f8823099db014412a4c918b720af46768257044a288e02580511445079e0f38880974b30ec1cb81791b2d042e0858141018501de03b81c095ef17e44eb4ae38776121a4efc477192126ce0db86fc87c70f8c4308da307c63632316cb3713be1aa226ec2230c610f8e3518389003613743ea83e313662e920f7c1ef0d0d0f8e1c486a3003613743ea81bb10b20f8c5e889b3073618b412782bb025604a40648ae316f221424d9cd3509bb26cc67c8ba507c626cc67c84dd0d1606ec473839701d62f4415a824f057604ac06780c9040e31dc37286fd0ea62bda67cc4dd0d460e2400d868b0fd92aae696880c936713744d94a6d91020c5441649b386aa26ca26ec2ad19f206ec53684dd03761aac34986a901d6343c2a285e5056a109458e4a6d86aa35e435183e319f20d7c1ae835b06aa1a444458a6d092a081c68d8c7701921c3c55586fc9af3205c18a8db49a370d7c1ae835b1b062c6c5068c1716fe33ea67cc6a30712006c5f343e38d460e241f1462d85760ad43164bd181a22f42223c10f09590f8e00d844707c6346c1aa87d910ea06ec1ae835f06b61a4c5bf8d83182e33e2696c0e30f99346e1238c1d174b06ec26ec6ab08822e921f1c01b088e0f8c26e8dd09a2b01442e9825689bb0d5426e881699f332e42a28cf90c0e17fc04a87711a5a04a226ec4dd10e933e665c8a1b19d7158c4bb4a1b8c0e1a4a26ec1bb06ba0d7c1aa86970d260e2c5bf8a1b182e32e42a2842519d633e402584dc99f30d741af835b168e1bbc3888781020633e422f4ceb8bfa2c0a43ac35511310f8e00d84470daa307443a895301d60acc0dd86a90c3a0f8c19f88970d2617e4675867a90eb06ec68a882d0d261aac302850910e934560dd8af4983b1fb45f3c94b0fb12e966bc8dc096630aa44aa4adf84463202519c2571496048c678462d848633342f4cbf50271111e345844689bb268412b40b981721a1a1f1c1bb197215141f1845110e90f8e0dd8cb9048613746bc85451a1e033c2478bd302560f8c31644dd837614fc28685451af2343c65c839b04860e5c354865509ba0a4c60e86fd0e9a1c443848a3300a2174c59883490bd22b7a519c2430dfa18b4203842308a60f3c5194b9197ce24ca316c45f0ef61de439d862d0df52bde5bc8348946716f4247848718ee1a045194adf866204ac094825302060344460402980523712223c8611baa06ec65c844710ca246469a887587360b0457b44fb891e04ac0118dc4888f21846ea84470376372c69a84fa8c970aa432544fb9026215c2ed864d10c2216434884fb10c626a442f88751b7228ea27dccb913ae13ec2a186ad0bca1db243ac3d519c6169c4df884f04363452223cdd510c2111c0dd8859019e2b7c5dc887512e6049460b8d7910ae307442f850501da1d3438889bf079e040c5958862888f091c6ea88611a3621cc0dd8cb9048e216460b8d790a8a2e44681886504ae314422d8446972334d432681bb0a7e14342a2844d1af232e442c8691072e03ac68782b3056a307441887010dfa1c44309871b0eaa04f41a486a90c3a19e45c8810305d62e925c8c5ad172228326eac01b137937461aa87d89aa3) (ReplayFast.packedGroup 6 0xed44448469075e21c4241811b00f6059c13f806b04f61a4c03085770b3a1aac35485050c3a2ac433d85d50aaa22541fd83cb07b62cac223886a86bf004408d881714362dfc241832b0216030c076810f11222724289851906be067449581290516012c675435f957e01ec0b3888700d61834605808c86bb00240378cc902ce221c495860d0c76304a05cc35f06ba1bf45a3835b18ee284437281250ada11ec05c401d803a0c440768125025203240218b650ca51ab634385770d2501960328cf08b3b286c2e488730ca60e2c2ce825704a212140258687168e07cc3724653979a30fc2c18c7f0afd16765f9835b06be0d741c68125143233ea26ec00900de085c6cc449b9b4e0f8c07f8d7702a3054443243b78686219a193cb7f07c614dc5f98b9b172d06866e386a680ef01dc0d08823064e1f920d0c07710ba1a2c03b8dc10342235469a853711ee24e44b6424388d2176c33c41a180ee217452b897e80ef03fc6e081a100ee37a434581518d92266203bc1a11b7234d42ce807701fe05420d8c86307aa217a0d0cd350b3a01dc4d28dc1034206c412186af1059090e0d8833f0d5e205a0d8c53704861aac354871f0729068607f8a5719220546121839503620e5a03bc6a90d56141430e8dc10a6e05444d2807703421a4407f849b076e37a224dc5c91722194c121849b01fe0ed449289cd09b9194e11189f5056a292c1838bed0692081c1778bca89bb18c43cc87970f421d3438483d30692271c4e28b510ddd068607f887f0fea1b2427a8b23106505466e089a500ee090c67f849b0d5218740a880ff0a6e1aac28281a1076e137432943b78d92252426384690ad215840ce84e507360acc1db4653921a358c47f84c719b113762e486ab1bae090c07f84770a32236c1cd82b500fe1bf43cf86310ade36fc204cbf50d0d06862e48dd7048603fc61d839703421c0403f86fd0f121e7c31884090ade146c6df8ac680ef272c6c786a90ca61374468824309361aac263880d03a6243c66885370a0a336455e890109ce13cc50a8c0f0776178c03b44dd8d521aac29b85c9076a2734329824309362e4407f850509ba249448044dd897a29bc256834901da1d54186875109b9194e29b85c91722090c24d833f0d5a222426386ab0a0a194c66c88910a6e090c24d86ab0d52286c2b180768ca714dc32946ad8d52286c35583b5139a2f3435480ff0d5a01de12180ff0a2614643748c590ede1c9403b839a9723090c4b64b4396861a5a4e5ca571922272a0a8cdd701fe0ed40a882b50b92090c35486ab139a18c43d086ef0302145c1848d7f0619272e52b82431102126c4878dd70a6e30ec1cb89cb0342234437e84c7070a090c66c89011432034c563cbf5185d272e1ca824314ae220424d89ca934b1f543458c1c8d5b1b5c03c876e8b3b37842ce8d351b8237ac356868b063a204a0d8c1b103422e42356c6c90d5a1a2c4ccc7f309ea2662356c0ff0d1626946d386ac934b1b24121853710ae0ed40a889a51b4e272e15a83b51bae172407f8397139606843a6892507a60f941f38461049e109456349a5848e161c2ef8dec82a30e541cd8151091d1ab623484c70d920e541cb82b3033a26942b484e50a0a1ab430e83b7876e19ea6f6c2b30ada17245098b390bf2092456686769bd703fc2ce8de98d1621926f0c9bd0b3b167460e471f85261c7a2cec3170b39374600880090f7d3706351838900360f8c3f24d359b8234d236bcb7f0e761b5c6ba4dc19b6a0c5c6e84da9860e0c24116822b1471368e2868c4a9ac7231c07f88ce9a2f0bac5184d01896630de4b884e088c31bec3bc8460974b11f424f4b618afa0f9a55bc4650c2a1b82508c35d16c1013e024804e8ca722541aa833f172a3702328c34319211406303857e81ff358c68080ff10b221441f1853716ea1aac36985010ca206944d986ef18ee1e3c5e284771b451946241864d01fe046c55b86911a02358c1f18851169e1fcc27a8d17048e140406886a90c3a2b4c431839b0ca219543298a1110ae2e944278c37166e217c10d85a8974b08ec5d285a29a2f340c68b83369ac7340469a4d5184760c42680c68b156d140607f86d307c614dc28044b1897612c261bc0f914621aa418682ed17ea18a461b4cf989760f625d2c3d50b552d8e281812900a2012c5964ab78c9a079a3b2c23f07f503fe3268ba503ce0f8c6d48d5101fe1a2c4288b37138a1aac3548d01043603b4282861d156e168a07fc64d03ce03fc03a47358d161fca07fc73507c614dc3268ba503ce0af46d485cf16e6090c1cd8b85128203fc330825708aa1a2c42882eb138a15e46f086870e1e2a9a39ac64d03ce36e46d4864d174a079c1cb8d6317e237a46d4864d174a090c3b2873516c60bac67c8b369bd319340f38ba5057a36e41ca4da99b52193467f81e69bcf05f43554de590c616a442b4de38776180c65d4dc1848637026d4cd51063a36a26e0c71f0d5536a63268ba503ce36a41cd868b1026173c32681e707c637044288da905fa14dc5d2824315a62dd45c2894101fe198412b845518521ccc6f0c2090af20cc436f4ddf90be218c42b8109096137066a8831d1b8137561da8b069b8319340f38db9174a0e543268da903cd36e63458da69b5319343458d028e3f0e5c1ca80970e3d354632689bd03cd288e21e8a22958f))) (q (q (ReplayFast.packedGroup 6 0x120c08d86c303ce26bc35b86b51982020c23788910a0a18f431c896b18a62254443888d073a1fdc1e6806d033a222403d8141102d056e0b0834d02ee05fc0c189c9112226bc29286c30d76225c30e815b112e348418a8816847b222c0b0834d003a2ae417e811b13d20dc404781b70eb61c440f3889705821a5c4d0823d1122090c12286bb0c3a0562122c4830a0a15442a58529139201ec04680ed102e08e418842438d6e141429489c9011a03b467a423d892a149435d861d0cbe025463241e78d861adc35a85291a7905864a581610d220d341c4886b112606ec2a28c830a0a1a5c1a189a10406079c11ac6d90d6d080e22684830236132c448847701f2285448f8129075e0f7c1e5804307f622220f3c7f710e214141ac834d003a125435b86bb0cca19bc30e863d0c8218e444a895500e215b4446859509a60c14115851f141a31dc3c241619296079c1a6886b11222b94282820315b20582101cae50a0a24b20f3c34d135e149436186bb0c3a252c0b0c8970d2e056e1c589a102b3180432d414185a20582060cbc111b902e60fa830a80cb1414572401d818200740a08397034a06b41ca809700ca2dfc1f1853711321aa4355829301722ecc4d980c901a21b9438b82f1161a0cd20a0c06506aa2264060c01d0d2d02e667886aa80cb0f8c07f868b02a22d3c428401d89361a2c328849b136e126c345849b07c603fc241811b03ce21c400e87cb11320d5403281370172081467b8211028a05044168cf3157e172443980c100f60564495828504ce09cc19d8c0f0d06119459d84388183051405684f319de005c34182f1158a178c2c186ed07761e5430440b9803a22641aa86a90c3a1aac3e5887103ce126c1f18537071202e416c820300ca21c40f380b9194a007416c838907c614dc24d889906aa1aac354861d01822b3c607814309ce091c09b815b02ba0a04133833b05d629b2060c2d90f9603046358cad0f9a01ac0a0808c8173019409b801d11320d543e5887103ce0f8c2418389023620b42e480b900f606740e4815912560e6c55f828905020cac2fc8267054a0a9c19d8311158a03b412781288173007441685c900ca04dc44c83550f9621c40f383e30712046c273815f19e627c4143828904ce0cac1598abf06760e6c0c886850622122410d812304a9019600e889906aa1aa430e86ab0f9621c40f3849b07c614dc1c480b905b20194101c92b0183091c44c86a314da0c541758b37138a315c1c18a31043603c4158826716120cea032c87103ce126c05c8211194a0b64123801d11320d5435586a907c614dc0608acf181e139c0b480c517360c544408b3705360192060caab02ce29b403789c50f9a03b406140b9803a22641aa86a90c3a1f2c473887103ce126c1f18483023620b42e488730172083c060807b033a24ac1cd827105762bcc11e88808183139c2798cf31776006205cc01d11320d5435585050d52187443881e709360f8c241838902362aac3e5832b017207244958abf0182139c2ad855919e619ea060ccc902da13843e6807119e6304c00b40b98f960cdc0b384e709e601bc0358cf3181e1f342fb810b18b5007643881e709360f8c19f89a10172007410882d90182004c56788870406056412242038422329416c8acf0032050c0ad80c502ba0a2414085f904e21ebc538888908de058602e80aa82b7004c108816f00d6023413882350405030643881e7093600741088ca505b202e419f8a4500de01ac4c28011028a0504046888d0c1a302a00ec0b9067e21c40f3849b07c6120c08d8817003a004c107816100f607240ac8278803b0cfc4d0881710e602e450d8b7f10e2079c24d83e3003a081410b8985002202b4060814502822afc32983af0486056c0ac892b156e22343068cde84870f8c0f3833f16fe286c4d088730ca60ed44448469017221c4241811b00f6221c0af86930bc618342bb82850b3a09cc2fa86ab0d5229c4558867b0a0a292c04780ab0aaa2a941f884ab1121007624d833f17f2205c05c8a1b13422dfc43881e707c6120c1c4811b0656058403d819d03ae07240ac8a7101120b3414482810c1a185415282a7111a00740a2841882c30cfc4d088730172286c5bf887103ce0f8c443815f182e1a4c30686530aee0a242be859d05661aac3548be914960c9a05cc33f13422dfc43881e709360f8c1c480b9041e058416c8ca5159e221c1214245984e24aa121c019062a36d41c284e082c3083c00984830236205c122824300f607240b0827992562afc6134245902e083c009811b0656090c0b48a8d125508f611e8202848721cc50d8887182e1a4c13a8acf0ca615f450740b9867e21c40f3849b07c61a8c241838917f202e410882d9194a0c546da886b07061aac35485050c3a09144c28011018603b4184830d0d0a086c121816909c224ac698888c84870b6444389270c1a090a122c2d919920e8c30688868173126c19f8bf9143626845bf887103ce0f8c35183890236205c439835d130a00440568653075e0ed4444846906be081413d819d03ae07244958061157e02e435586a90a0a187434985f90cf219ec13f85d50ab60e0c122816d04f20ac213fc4690cf219ec2ea855f07f6111c1ed40b990e62dfc1c5859d04a2095c2b8804b017109ee10283e303ce0cfc5bf8a1b102e268443980ad0ca6) (ReplayFast.packedGroup 6 0xd7c09542cb93621494165818b0f720abc1c042cb93621494165893d0f72159c33383f0885714ac680441989ea148c66087b906fa18744958b330cb90fc6215847287c7062c1c043e1947a16542f581fa876301741fe439d87ce0fa41d88460871f1b0c561438b8d8611a42928d54870b14144ef437183f221821afc04d008e36a21aec2070dbd0d6663b8b7080db01b403d846f09ce2a1c607406d882213cc0368af88673141424f432d81f201944e48a31061a0e5c1ca82ed051e06940db81bb11be26ca17dcb93099a15920adc9af0a4a1f2c35982af0c720e04495819102b6334c60742bb85d60194184830718ae0e5c1ca811d051e26cc38b8335165e1222152c065072d07e6032895282b713cc6034065803a056c03281e594a2245a0f0c0431a5505b60928b1b19f5042e35e8b2280cb07840fc825d03f205b423b810b03c20e341c5834d00ca2184428832f06a21a1c2b6856f10c6267c43289190b82079422d833880cb07e40b6810b069a046c1218065109d09fe22d854482db07e40f0816d04bb3694428416d83f20974427834d03c2042c42f89b110c221643d8838d07160e24152835106a620c417d88650b8224640f2845b02da134c6b489770c3a2d4a0f2c65f0a86061e30e8aca82db218448c885902361bf413f82bb018a31dc0528b110bc625dc23c8bc4814b13e430b807102de0a140b68187014a079215dc8590dfa2d644bb8b6d0bc608145888617144d09fe42c827f0576031419385f5159614fa193cb1113e601c45058310857704945ac897701da178c15d42fb8d7a34fc30982df0d6a021455442a583f2214213fc4f90a7e2e3c588425d933a07e6345810b8216056c43381e102b60a9423b88e7071a0e2c1a681f9110222641978351178a1a1c2b68315105a2f442e48b630c36012c079410b82b60784085825b99222032085c15b1202219c3e581e1071a0e2c1a6838904b60d6412e861d113221c41a8835304fe1b64332866f0c8218e44aa806b15aa023417d82f90622042c1b8427f8a6e352418a85c1105a186c32f865b084a288a12ec15b03c224041c6834d0d761414292853f1211096e0ad890103c20e341a689af0d6e26ec48441f982b60c9a0f0c01d0906046c0f0849508ee07e4345885906ba09fc43084cb03760a941ce829104b61af44328bab123227a437e85c10a7e141c637856f178a17ec5b68c5506622b6a12dc84f069a0e2435b85051392314c2a180ed07961134188832d04ba096c11d840110c6277c42b427f83c207e4345835d109e21643d88477069a0e2408d86bf19821adc35a850504861fcc24f80ed04fe21940f3863916221844188832d04ba096445b427f88ee033c6d781ad1756314c4b58291025626441f080231a42257a121c389065a13d435f86b50d6e14143d8848304fe272412180ed010a35444188ce70c9109fe27a86bf0d6a33043d8863904fe2c421aec1f90d162672032c6bf00c90ce6637853e846b17d4154864883f3078423b815b069a0e24433835906ba1934152835f139214140fc8537046907e65d5815b11ce226400e83510dfa1bbc6788c770f1e0bc428e84d70d0e07e419c435f85fa03b41888a6d04360af469085cf1a250d7624a815b069a120c08d891306be0e146a489c91212132c28281bb0d76140c09486690cda18f41e5804306b90e1635b850513910d7e0ad891306b20bf44738477069a0074076817f062229b410d85c910e60d7c35a8d49175e24240dd839d052227a41c1cbc501e50d7e30e863d15ce243a1aec401121e0f34468435982b60d564408327869e2262032c0650d6d07860f08c01003a07841aa834f06a60d441a689b10d16216443081bb064e348469386ef0f1e285c29f8c170a3e33ec1ac8b58864f0d344d888610376219435e832686b304a4068895e866f20342798908857727cc18841e182b6219c1aa834f06a60d441ae81bb06b20d441a9834f06ba06ec29b815b110224041a684830712046c4898315073a078415d835e83c3078427f83368577056c4168913069e220448088e706a60d441a682b3057601fc37e884b0f260e0c056810f19f60c4410d85c9024a31dc1788aeb040e15c42f381fa870720b467b85c906e20c440768111024a31dc0f48aeb0f9a17e426e437186e201bc03887cd159e080460782830cca35a21b8c289050218344f9435f8f9634fc35b86b5010a14ac31c8c0f00da0e74159884b19e625521aec34d02b6240448485250d7618744d78d491102239c1ac81b7071e26cc37d8779062a20b42e78c17178633ec02885af13dd0d666908a6c831f1c043c48b590256147c2a18c6112be008c2458681031d0d560ad8c9c864f26ec35b42cd98022402160c44104790ac60bb8bf682b7056c15642a582fe060c4e440b998ee2fd405c868684ff119436186b50c821adc29489af03ce24ac03688b90282133213dc0131309091649584f312a1056e0ad801d1499056e4a5815a847b10fc0b0cc5311b1056e0b082fd0d220d3400e83891116056c44981bb0d2e26842a28c830a0a060c35b86bb0db2187431e88950ada165410d8299062227a407680950251056e0b0834d15721a440ad823d05160a7414882450686268443887f704f2056444b42798d86079c35a8cc100d60b7c31c89550c2a2232122cab9048a225c2e08158848b)) (q (ReplayFast.packedGroup 6 0x224c0dd80eb15ea2f4460b82b5026e063c094874b02b61bec23b8a150ef20b120c7c2b5182e01940dd8af51906093c0288a7f0386121c3be877b0ef20eec37286fb15d6142c2ff873a82b71d2c67d4137835a0cfc03280eb056a305c6418b9d1116283450c8b9b19f503ce0d6833f1aee021418a88170296120c08d80f3033a01ec44386930c02225c3618137185a22442828a19023a2722079c1ad067e26844458d77010a0194241811b07360acc18a881715ea2e7415a88970d8604dc4488477143203240798aeb0ae221542fc81f3124e11a4694867b159a2252079cbd10dbe03cc3b186fd025227242818515049a014428283d116161acc51e8acc826f1b0c0a58525193226bc616864106fe221c53881d700f502160d68871071235dc032801d010a239c44c888105d6056c48481bb073607d409b882d17a20cb209bc89905d60c1c14788e718ae1bf4159830901da242412382111266193436c8159018a31dc0f481f1031e1f3406181370675063e13c81e70d69056648c82eb060e0a3c62b807f0e6e1bac37e8a3116b2063c4bb826b0bd605620fac0651a1d056e0d68d77071221c404281f5105a226444082eb11ce019419680d1008a04ac51883911202056c2e78bb7091d07d60d68d7710e20e24042889911020bac0328a3106122404076852503ea04840ad82030476149446884bb0959056e4898d4902b508ee25983b51a5d07d60d68d7710e20214032888111320bac51889010a4a0c240768307048e239c0a5839b051e0fc42598d4b09620f2c4898d5b11a21b4c1da83e50476195c0fa81eb0b0108ee62b807f0e6e1bac37e82eb061203c4183823102b2187c2c7868708f22c82101c5b70b9a155448741598e9a0c240788307146231dc372823102560d7c2db8023079e281c2c94085835a019419f886b111626840428817173a21cc2f4832d186a1dec17782ed1436194c1da888904062bd40ac81c31125080e19682ef00ca2e7461a81a5127e0c3408e848882b32e744458af50736225c15982b50d8611a451c8a8b082a2252042c1ad067e21ac4d080650906046c1238211010a224c0dd8c830736343c2a28505056608ec10180d1048603b425684b309a20f2c1ea83ed07de22544fc8264810b06b419f886b010a26840328389048a06940db839110d61f0429b8211048e056444b860104f60324068811d05820c2213dc66112ea32ec5e982a484f301bc5478c6a848b06b419f886b00ca0e6c04287c10422091c4d0888b0712056444b86d30572180419c897519760494095802301ea257a0acc14b0d86329461686b3111a221c3208964810b06b419f87c113421adc35d86c30c3a225c042839102b1021610881ad067e01941cd82b303ce0214008827a83cf01bc63582a90501021610881ad067e01941cd82b3048a0ce444b8279010a079a19cc0d10192091c0d6833f1342222c03286d3057218041608a31060e0c246d488910436047c51c8895131e314444442c185da1cbc5624245824a04ac07680f9008622442928245058212cc4f286ba865b01945ce813885a3010425987c2858b0ed40e142c18a4a0fc215dc4f309ce107a152cbd7077a11741838bf50ef5091629284b30d76166c1f84243861a365c14787470d26195c162423b8a8a123c349812b0046195c6e241f985a20b64008800900261e0a0d6c01d035a29440d6801d0d2e245a0d6c32d03f2091434b833910c20aec19685af048a1a5c19c8865054a06b43f9819d00ca32fc40988670f62120c08d82c105f61afc11d85a3048613d43588a750ace159423584cc86730bf4032868b0abd0b062d782bb0582179c2d782bb05821a5c3458359113109160fc859d0b5e11dc19682bb00ca120c08d86c30d2e091417d863d0d661ad4282837d06e2033c19c87b110ce1fcc28c84f5125622e42668ca714b10ce6361863d0d66148c34587cb0a3211bc19c811d0732154433d43718d8618f4359850506e2314c50283cb14b2215a1b8c6c30c7a1acc282868b18a628141e58a5911a10bee487868b10c5091636185af08ee0cb415d80650906046c2d8856d06e20b041be8609019e0344122868b0f6221443f9851909ea24ac04782fb0a0a0e4c4e4424581a2033c19686c308ee16c42b6837106fa0aec160869700ca120c08d87cb1132203428c808f048a0ce41c9c11d070632bc1c942458f9624ac3618c2d05f609144ae438388ee0e0a304ca190b5d179e42883598b6215b423b8065054a0e546578bc506620d644d945af85761a5c166459d9b5a2182196c2bb0d2e0b342ce868b10b20cb4427459d91ce0cb444043718d6e1ad4282861d06e110e61e8850286e3127c5a685948577019415d869706e2219443385c1072e06740d681bb0fe6218427a85250d7e159c3dc86a1089a2a721b8c43905760dc221cc697057614943618d4b19321adc1f88641032a03b401e808d10ce34643f9892b09ea254215dc0650d160aec17e86970872157e4898cbf14d910e63458697057610e40fc890888731f2c36185251a96326428c8c2d121e1874320846f0ada16c42c983cb096603b468c880d03ae09144ae856685771a2c34b888111ce10e415d88988ab711b43b94555896223422a8ccf31095146653a81e68937284c46843f187e212ca230c4b319ca0f6221cc1ad05490fc667c84ac86bf) (ReplayFast.packedGroup 6 0x17ac1368afb0e821cf458c807f0f2e0afc3184171843e22cc13640ad80fa225200dc01b00f31a4c457401b906e22bc53288a51142006c2e98dc90fb621cc60b82c4803722bc30088af0bfe01e4303801a80f3172453288a5077a082402bcaa3141100e60688a08803722b444f801b0d46214c53288a500f2046c2e4831710da00e42ea88ab0b6a089c02b82070afa307c2434057844e27ac52582530c66024c45187988073299445288af10a6227c2e485370bf200e408d801b0296228402b87a7015a194c2be831710da07b40b8825113d6086c10f88ab0b4a24ec1e583d514d2229a0b8c2b3114207b433c844d0a7615140bc8097127e06fc12988a30e45015e53288a5115e214c2e4801b0bf21edc450820f110a0c5c43689f503da07cc02b82b3038a0a0c567817104e206da0f9c5790afa0cc432941c591420acc4fb8acf0cf22c3c22684d3081a151202bc25113d607ca01cc0df00ae085c26e81c5007101e600d86a314ca2294457814b11421f6c2e48c170ca615dc2be82cb00f20a34163825705be117c5a2877916b21bec0918bde85bf15140d38310851b1d143a486fb0eea069c5ee40798596305c03c82df051a0a3c129831108be1df43bd86e50e1207ec17883450d2d0c4629d854502462d6450c8c8c85bf0b2c60b825104ae087449d86e516b21df40918bdc803722bc53288a50a6e2284458801b0fb6305c2e488731436158c30082c50ca615f416582df14961aa41488cb085bf351c58e81a70a7d0b2e0dc804b0a8a026c12b42c594360ed432942c18baa18dc33b42a5917a089c67d40f389ee0f0466140498ba6089c1e68c4f01e629a42cc850f0d0615d42b9892106160a7407d804884f7137c5144035806a10c41e44105820a12ba024ca4f12ee1bf422786df00920fa213cc30b060e05fc080426384c60fe2135c86706821fca12ec627044a166212dc2bf04a909161b28ddc84871ad411dc2a70bed08e607c847709422b941858a31043e089c1118183165a0f440258c790ec5080e1758c5711d907fe06888be83eb16fc67641f39156086c69c41ed8c3a18f42da88aa83cf089c20a85b506160a7464041c3857e0adc4bb41ad88da19f20bbc50d094505ce34687d482db020c29481ff05d1056e0678b8882b311dc4e4849d01f636f20a8c49f093a03f459640b381661a1a0a2c871106d04de2d8879c822b0ccc0b98395051a24ca079c3cd0b76165a077c1771a7503ae2218d090c6503063468830814b03e4480409f879610aa036c4b517b5019625084a309aa147200ec01d00ca21a400e8065035a226c19f8a4680cb06b4032813704b9019603681ad018204dc03281bb10c20e4441886bf09ea360c0a88ce70d4217e42e087b108322c42032c137106203040368065071203cc57a881301d621442e0885910c20e6c36982b901de0314052809f09f213ac58840a590a2170442c886101de0344064806507360ae415989190da62bd4409883105fa120c08d85e30c1e0e8c0528129022a285c29f850b12bd045643088590dba24ec37881e900aa1e941ee8c6109a21414637844710bd029648c853f18de056a04fc8610566246442c87b10236029420884d3034a027c2fc85c302b1027e1d181b704720df40b6809f022a051426f84951ad232f415489aa836f2554035808c834b14b464940a5834a2c441be8327014903be032839b057224643698af516b206dc51985fb0b8603ba0dbcb590a86318432b80ee834b2c4430b8ce082db08e41be831082b3246442c85f90c1e2c4426980ef0192034461f85810e5e14fc2a282f103da195468f817d067503be092812b1976008c02a895f0de603bc36f8b6d05e207b45a540eb90621afc27a8d8319ce1a842fc85c10f622c442918cc10f720df430e892b16661962060c06d071204dc06081bb02da069443040c1826e052c00e806d00ca0e240798af507361b4c15c816d034a030442c884f10c205641758309060e034451c81eb01d50306032839b05721b4c060886a834b1afc27a82cb0d4105b60328851109e345c42f40f380da04dc0a8883110ca1af459184f909d603ca0a8c14b02a104de345806c81d7170453f8bc4818303040328691035a21841a487530eaa1c0407a8c25061203ac50640f390c22c4429f8505185903ae1768c4680db06b4036825b010b0d0c4da406d81d6226447381ad1aee021417e806500da24240dd8315105a2bd42e4839b173a2f4415a80f3019204dc094838302b504de064824f049a014453f81370a7e1514243850b084630fc22f85810efa1db4372826b05e207ea09bc6fb0dfa1e4436f82f115d615c461c883e81e706ec032839b056a2f445ce8125070606ec092806507360ad43a58b1302d901b60758899035a35dc04282fd10e2052c0328483023614dc079882d00da2bd42e782bd033a06940db800309e6139c60785e3026e286450a812317d209542be83bb076a2f5a09bc5cf00ca2bd40db81a5057a14dc47389010a4a04dc0918be908aa095463b87630ef61bf414d82250cb62f0c0c7c3d316c104de60b88e70912123c342868108f22edc09b89ef11a212ec25483cb07aa243c2cb822504422c8209bc12108aa2e1a036c7cb1226352428c808303ae0b7c03640f3835a35dc18a808481d706b46bb808505fa019419f888b13420c5440b80f3173a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc421d812686e30084011858285630ac4077801f1b850dbe0dc8c9486d3275c017857e86c30a641ee80b90026002400887c50f7a1f1c1e8876b0e9a1ce4138863d0f920d8411881eb0b822da42c043618e9a1dac14c82a90f7a310c10f86eb0dda01140774271807e33120f1c3dd055203e42868da302ee127c1b5836d0d0a0c2c5d385910c3a1f1c596894f188617643d640b9817235043e140b981721ec20adc7bd0eba0dbc0dc875b024a04a400f86e4817302040448087054a004c0f18dd1001200443e28013001200441548ae50a1a1e340ad8a190f62007406480d10d161f2c05c88c3055205b617682eb187a1a5a05cc01d0f6e0aa450c87b1002600240088ae50a1a1e3434587cb0a0e143c06480d108ee03e43de86c50f922b5c05c8a3105da1a4c5b5816c817309c406882a90f7a0d8405c86fc86730aa40448087010228c4196c2eb14e10c4636286b685d303d40d3812483c71ec419080130022002417087ab0f8a010401d803d0f4e078c09a80c519ae1e6c4b98505143212ac3e141e38026002400887c505c21eac0438081033a0ba40f142fb8d161f2a174c3230f5a010401d803d1b9214fc2a287bb0a0a11341fd84ab075e28543e142e18d1a1ec2154c7b10f66022404380810026002400883171ba20c4c3d3801d054b1a344c342a3803a01da138c0870102022453840bf817e09ea107c3410d2907ce1bb86c10d6d06de22d82bf0cc105b62fe893a8267268c6b64025804a218a056c6c505ba06da032c3fd02660fe2012c025115622544a582fa804b083c43e88e106420c7c3f4882900ca241401280ad121a1b2c362890f122222544fa836512f61aa403685e50d2502b6107887d063e20a401283210fd201944828a5b121e1b04488809d11c2225462b836512f61aa42848621015a114c2a240c79606031c302873b0386248a063c6590cc218d415f87a10dde069c2a240ad966e087c4e280f106ca0bac0d781b9164102761b58b7280db18c43d085090a22114c2a281b90ddd0096345890f015a0274107887d06421fa403289050d16243c18f882911c21f1c44a8c5713ea031c48685cf108e0094488806d02da0ea4159893103e6178c1388d6f11f909c607c8c430dde1e8431a85d10cbe2cb45348b0283e73534151852d0d7105b603688e1041e21f419087e9063e20a403289050d16243c44a80c7121a00944888c57013a1f1c0ce8a6b02da23f407c81f282db2f2435b852b1a9901b6470820f10fa0c843f4831f10520194482868b121e2254063890d004a2444423806d0f8e268c17c82da804b2dac01240c7912a083c43e809d00da019448280c712220d944e289a90d561aa407688fd0a0a18740b6839f152619dc1d3867a82db0c441d486770cf607541d340c780ca241403687c7018e10740b68311036f0ea453586410cee19ec15286b882db1f1c1cf837b06f206dc42340c7841e21f418f882906421fa444a89f518ae0bac04e806d11c21f1c6a68639018e0d341cf89a314620c2418386770cf6023c10f85ad089a11b445e8a39119a01141f440c7813a2abc6a6409d80da0194482841304e20274063890d108e01c416e816d12aa0a141d082a90d722cd433d82a58a0a0a92063c84704e20274209806d00e2031c1cf837912a9031e036841304e2193403882e1013a031c35c42e1846a0a8c14240c7818e0194482809d0f8e14142978931054f36841d440c7841e21f419087e900ca1044138809d0c9a225462b8413063e23f407c81f3033a0ea415186b90a0a14c4572808b010623cc17480e509ee27f204ec421041e21f419087e900ca241418f882911c22444063890d112a009662b89f506ca271459b86ab0d5203c410f85090c4231b449d8453038606e458d804b004a0272152c44d0ce62a242a140c784e201b40638065120a15140ce884702db09c4209806d00e20b744ad8285054e2552063c413089a211c03882dd050a192c33d406d8bf21a2c349890e80cb36c4107887d06421fa403688fd01f201944e2889480cb2254488820f10fa0c843f4806d11fa03e429b831f10520e244708d1706c20d8c0b6806500a204a40938b83018e0334101416d841e21f418f83210fd2296c486806d11fa0a9407c86cf1052012c0d58129101206744ad816c80cb1c04596878900c905b6107887d063e0c843f48a5b121a01b447e82a50d9e1f1c0ec83a906d20b4c4ee84e709e605b46a642a5869a0cb4518406d841e21f444a806d069a0d946ab891080db083c43e889505d6125452d890d0a6e0c7c41483210fd223843e3837112220ce41ec88cd05c201b402888f318ae27d4184830701e2355c4d1808f054a0e721b8c895092a296c29b820f10fa0c7c41483210fd2315c4fa8b370d561aa410f868d11e61a4c2f286310f2e1e7c63b8769173d07ce107887d063e20a419087e9024a04a4028804b003e0d7c28181f282f303d409282b102f2246a0d5c1ab1a150d7e1e88b2d0ec6088c639435981ea067c09243498682279a19cc38b12b20e3a196c2eb11290c9e34986a90ac6180469640ad815a2022138c27110110c4616e884685bf068c29f420f8626083a146c6c50d6909c644a807d05f5085e3468076841f22ac18b87e9003a07ce34688f283db24c4046806b18d20b6a0e2c36505d6172459b821f138a315c19d86a901e2) (ReplayFast.packedGroup 6 0x132441388dd025621840258af3062621ea1fbca1b0b9203245bd8c770ca61e5c24286970d26158c2bb86310d0e0cbc35442c597a227fc06482c48707007445486c507050c9e4788893108a1f9c00e88a905ba132441388dd064e242c36283a9069a0ddc22e887b011e0bac45d887302710c9e28e889307ea1f9c264882711ba0fdc43d83650d261aac59b89f50c0e0c9c26b81c487eb132441383f51216224c46b887b07ef23c41fb87e687eb23c43f383f710f615b41fa43f7803a22a4189886087eb23c43f3801d11521b1426488270b7a211416e82d7100e161c113895b0b2e165425883cb0c3a0b04449850505d62b9418588fb01da35a42578bc90aaa354c26883f707ea185455686e08b3312243408b59091e158c1da84230e76163e110876313a10b5e28e807d11250b2616b82c901190f562ad8af707a90026494800889931324454831f10c113262c784c90fcd163e430801d1b21162e17586868b0f0d346ec895686e324a4196843b06e10e660b683988abf0a7431945559792190459a8d528aa324a4046452f80821ad228ecdcf121114661cd88db0729041615481048a2b0cf442d450f80821aca27bc2b906ae0e6a26ec1e30bed06560dd86cb05c6182c0f1867683132cdc4e2823101e22ec2054c04103761ad435986770152066415084610701044e089819503120ea2267c5ad0b620c42262c0f9138904ce1e582a918c623fa004c009026502b600480ac83db00240f6414180120502167c009059d0dc600483708963002453544ab801224c21d5c0090755128600489948837002420d440f8012103a24bc00914ed1246004899288c3002453a445d8012268a223c009157d10ee00489dc811b0024046429f853e0902218c3cf17c1108e4398b59182e24ea20fc60111e900de43680370fe910662888b850a7d103634587a487e300743d5868d0f490ec62ed846d07610b860dd82e087df321c25742c18c820de435c42358b0e08d2012c2c100490fb669c802487d3161c23043db8c5a00921ecc9e1004907f60fe802487ab35c401243c1991e00921d3ca9100490bd617a80248747338c012439d937e00921ccc96900490e4e4ec8024872316a4012438f998a00921c5caef00490e0e659802486e3276c0124361947600921afcbd900490ce66548024865b325c0124311953e009217dc8b500490b864b3802485a327b401242bb93360092158c59f004908de11b802485530f5401242a58c7e009214cc647004909c6321802483c718dc01241bb8bae00920b6c5d90049056e2c385de826f175401240c78b0e192205cc5ab004902262d28024810f169c01240818b420092020c63d004900fe2c383da807b161c2ee403b8b0e0f62009c34d182100461d482d5065100263d880810112021c152803b0f8602e401e82a900260024008898512f61414539403d8f8601040098009007a00443c68525096500ee17d803b0026004400487a70112021c040815a807700ec09b8013001200443cd80c701720764241831f00f61eb201dc0b9071204dc009800900221e6c0638dd10576305c50a84f50f962864068803b14b61f2201dc3af00760ed43dd803f0bb61eb201fc2a902da08e201dc2a9008200fc01d87bb18fa06ec3e3403b808200ec23483fc837718dc2d2413796920c843d440b98172031c009800900221e9c0438081011204dc3e5815b929629c209bc68b0f61031e19087b081270944049825281730aa4044808701020cb4009800900221f1405c80c7007a14fc28282d0817302e43d881370d1a134209bc7b10026374409b8121055203c400480110f8a06ec3db81a70372031c3e180b90f7a12dc3d5831f0f5a17240ad8873040e24fc09c8a39052209520adc2a90f7a094c43988c0826f0aa405c8309061604dc17084d0826f004c00480110f8a374406387c3017212dc3d581b90f7a069c14c86fd03761edc1548c170f620c7c3d6821f127e31dc3ff40c78026002400882a90f8a374405c8495099e078c26580f904e2127c09b81290a0e143c15480f90672056c063830a82b70aa4044808701020cb209bc013001200443e282a91ba203e405c8495099e132c138849f0a1e247c1ee815b14620c3434182ed05de0d7c3d682b106c204dc1b8875f03720c421b0c3d1098a08c2158c2a9045a0ac43e3435f85521ef456f415b8026002400887c50552374407c80b9092a133c2658271093e143c48f83dd02b61f1c15887ad188601141af42b1808200fc6ac415b8026002400887c50552374407c80b9092a133c2658271093e143c282891f03c61e343de813703ce15b41b882b1061624d417682ef05d62fd414e875f02b626cc188c0950a890ac63d6834d07ba1ef414c859112be024c04a865f0f92176c248804100760ff435b866d0d7504de2c380130012004409b42718552004c00480110f8a078c3c683dd01f21a1423f847d14620c2c1a682b10a0a143c24b8311037204a4049809504e2009409b8ad9189909c605c82710c3a18f464587c886230a6415487bd0df61bc406381250252007c49f8054818f1ef414c8505069a004c00480110f1a0aa40dd87b70d121f2c34987b1063e0c443d687c9044e173c2fe80c685630aa43428a3101f20c2c14c847d08fe1a04009800900221f140f1878d07ba128c1b0858b044e08ac1b782b10ebe)) (q (ReplayFast.packedGroup 6 0x306a3bdc6e50d8e081c1768a988eef2e8c337477584122c52174c5c510e60ba412882071a461b943ba825b0bba1ddc23c8b59023e121c5e7830c8eef19743308beb0cb50ba63ba85c5056e093c5ad877716b22d7417481c28eef047c091830b061a14fc0c186ae8eeb171412d887317461dd412a8207056e146463c860484b7012c12d47759746095c12982b7057e087c28c8c750cdd1dce31e89428ed31da452a4771819e123a3b4c3230fde007418f88b083030f342b683b513be140c51785931426271c1f281810536273432780ea8ebf171c6ea475d8b7630ca3adc0b710b91d4e22e86b88ea3075c046473d89ca13c440d473b85422f2239ccc0904ad1b8604786c8882f14144b98524816f21044bf80b706260bec452439787ae020217dc94b111d0b0616c8772816f21dc39c841f111e2ff405b834d05f502de05b87390bf2223c18f88230582235c47c42fb816e223c175831f12ae208a160c397058102de44780b7069a0d9447c87390a5e107a05bc7390c02223c34b834110060bac39c894b114a0c1c2fc88f505ba1cec30385ff0376208c4fa821f016e0cec133826d050a1d0439e807108161e5c269863110361aa417d88f8816f223c175873912962294370830711ea17e416e873b0376208c10f89f5026e231c2ff830902f602dc02787510f3e18c435488f900820c8433d87e5089a28c41fa83eb07a60ee420b475180fe001c10483b904ae026c1f5473b8cee0c4430e86a911f11b8618f8d1085830b741d486e105811ce634587298d2623da392cb3105091c8e1548a7a8e3f12ec2b04705888e19ea0e6c1cd03be02321cbc07d015a200a193c1d907510b0616e85a1039a023432082c10a46153c543867b0c2a206a08ac327072e025c08a4701858e095a2dfc5db0b7d1bf629286b684cb017413241f983f219f237dc1d50e511bbe272840d89e21032375c2a50cf11ba6234813709760aa41f085af0ad6100453c821887c316840ef81cd07c11b860ef82e707511b7613a860f05051b663078d7889db13b42718b3e8c971b942ee42c58122192a0b0c161058916660b0859880db058403641c582c20712024c16100911b560b088e48da705845b441c382c2070a0f3c16103cd080e0b082028da305845a2411582c20452002c1610009194e0b086528d9f058449d46cd82c2207a364c1611b51013e0b0804e8d8f058461f46c382c230ba35fc161152d1abe0b08c808587058416143b382c20eca339c161199919be0b0893e8cdb05843ae466982c21c1232ec161184119460b087e28c9705845c1413982c204e2324c16117fd191e0b08bc68c8705845b6463f82c225da205c161081518f60b086dc8c6f0584374463582c21cea316c1610eed186e0b086ee8c130584380460582c21bf203fc16100fd17f60b086fa8bd305843b845dd82c21baa2ecc161162d16a60b087fa8a33058451c44c982c22752221cb37138a251c10f8ae0888311942b5443f8b0e1a82206c0170032003c206443d8d060c0c2cb442f88d60fea211c4770a3105e60b080f902f2079c09343f782c217242b18a1b08450f6e175847715010f163e9801d106d08f623581df05ad05861ed84430bba235421f843d02c20fdc46241618bd205842d4823d1189058621f843d075e2d5c0b085ad026e31220b0c4c90bba235421783c50432176433e8161098e1f8400e88a105ba20f20b0c5dd11aa110421f840105520582217c4c9085e19d42ecc0410bb117a65ab8468847b2d5c23481370bba2354220823d0b5f0aa425d83f889932d5c26484428b5317742d788d48993168c2ec444391c616a44738443087a13221edc5b10ada0f6a2f3c46509da15822efc46f08b9132630084c88bbb1a3442c45d996fe23aa2ebc2a9193d17562b280a70ac1170e2928c2c8b7f11a433f45af887e10f41fb45ab889602222d4c68b10b1169e29286b287c3023421d82a50cf9001600283e0822b0cfc08a425d8b7209720a0c0830281041625f810485831b1416045378a6e1b422d2c5370da9134629b84d0899714dc26544fd8a6e13f22b4c5370db111c629b847088eb14dc23a45338a6e14ca298c5370a6113fe29b84fe85af15a416b45678ace0b5a2b2c56505ad15862b082d68ad715ac16b41db83b60b5a0efc1df05ad07260e482d68397072c16b41cd839a0b5a290c52105ad139e27382d689cb139416b44e389c60b5a0eec1dd05ad12d625a82d6897b12f416b44bb89760b5a263c4c705ad155e2ab82d68ab3156416b45538aa60b5a2aec55d05ad11be23782d68a9f153c16b446b88d60b5a234c46905ad15362a682d68a93152416b45278a4e0b5a294c52905ad148e29182d68a4b149416b454b8a960b5a232c46505ad13b627682d689e713cc16b44f189e20b5a2d1c6c305ad13be27782d683a7074c16b41d783ae0b5a27ac4f505ad151e2a382d68b431b3c16b44c389860b5a2cfc6c905ad167635f82d68b371b1c16b41d983b20b5a2c3c6cd05ad130626082d68aab078c4f1451d857a322a264c5c10cb112e6154808687ef171c56443f58ba62dba1edc43f0886164a1c1c36507b50b5e25c82d6864f0cfc42d42d785ae241c52d851c85af0b5c43083210a3a363445442d791260fd416b88f10fce007445488070c9a1474264882711ba0c9c0ce84b105160e0c4858bd107ee) (ReplayFast.packedGroup 6 0xc0e0de827e85ff31ec62042f581ea379c2888184815f0074687874b0bba1c2c3888aa7090e122401680af01a9011e2e38027163a0dac28486a90bd20a6c317874d1a460c1c1e982ed0dca0ecc02383e68453069c5ef41c38ac61a4c303862c804300844184145869a14ba010c229071200840a2802b05ea12142bd857d05fe0c843e980cf0d0e070c34c42ff81920c843e942f5804205140158305102217240abc487029f1a0423d83c4828b0c1440885c9004229fc24386931b3a0ed4010802d060a20442e48145106629fc3008577029e01dc1828811028a20cc111821f10920e4437286ed0f321dac0ab83d10d0e0bfc18186a90a06213417a8842829f0ed4010802d060a20442e48145106629fc114838906ea094c049814f0d2e2fd40e186f3019e014a1c8c2290712051441983051022008411385bd06ea007c2b685b5078a12141c88ccb13d6024c52582c708121d1a1e2c5010ca50e462be8692803f007c015825286eb0bbc6924305863e08a641b894b1069070e0a2883305d60bb461e40218d26180401041798b7a258a010c5ff0041049e23484c705ad01de17783748043212401087d309060514419812716b22efc03b883702f220442e48c1b038616840ee82291076367451f847b0ca508a62f4874d07ba11a426382d70a0a35d450c83cf1655070e0a288330b92306c5ac8489083211ec22181f682f3049c241802100ee20dc19287d2824f21344248021028a20cc5ac8bbf091e122450c85e9076a0ef4342847b10861c4441d86e504f20514419821b043e08ac4088041072100862ff8b5902360f1400e85f9024e204430088491316008424e849880432efc3008127028a20cc010840b0eae18d400e848f09121a5c1de847b1b8a1b3c0d781b9068a19cc1148b36824f18040a2883300422efc2f4874d0c6a21240e18127140a03e40bc84388387172460d83f716360bb43248138824f046c1e285a110861724241848f0b321ba46ce4021828a20cc0108bbf024e046c1e2884d10921b14205879f106a315c4fa83db0c6618fc42185b5011e2c6c29280410ea5049e0108bbf106a051441985cf0c6e1c6c2058741003a0bac62b807d13ea070c31f8ad70096096c093845501e20c1458f4021909a00843008848804320445df85e902360f142fc82e3004206ec188402182360f1440882e3099e1b1401085db093100862b681451066046c1e2881105c61cac3a686770cfe187422685950b2608ac2c483b516720fac010820a8b1328641e74145828a0c4c41844a38ba62f9224ec5a10b7d11fe25b847e872f17841cb423782da08da0a2c8310d16212c0a286968933367424744818b4614ba23fc2a9057612a40cb85328493092432d418788ae17440c3853a817702ec07c8480828311b40a0447d8a4613942b343ed87da010409b83d70171114e3448866842b21741518868842708541098830889f136c29841cb83b6072c046435b897a1bf435985d506b61592203c6b30d6e0d6e23082af07c50c060ed846b05ad08de11b84b8854f1a2403b41ef8ace159423484cc83671304234856a82ef1d641a2414f8b92286c356865281f711fc07d849e8037006c3fc404f8e9a17a2013c50d0d4e26a41b6850d03de0dac04c85fd0ef214ec013814f02ee127453483050d02013c22f840708a616c42cb414f8a1a0c041b5836d165a16342c485910931009e01389a906ca22640d989a906d60db4286814f0d4d06ce5d389a906d6143434681b313be11f20d9c02711ee26a41b5836d06b61434349853f013214ec2f286bf089e03e45d2863e829f143429f869703661a4c29d814f0bca113c62e863e83df26a41b288508113158c34980990c02181c6a3402793520d94013881713520d6c1b288850a1a26a41a6835b0112009c0f78325054d11f604c8477090e2a6c0a842a78fb61f4415387ea83df1e0c4d4836b06da14340f742a78d960b8c15342c593021f6c118c31f0fa1009e2e4878313520dac1b6850d004e07be0f7845b0a7507be2868d9f165a29a45d3804f8c422c0c29d4027804e013a0abc5e50c61009e28680890f061a444d48027013314ec04c853e804f1434180836b06da0d941ad86490bfa1d14013849f01f60c141638bed03de1b7a013c07f0f3e17f43a287090e2e1774286847f08fa2e9c163813f0c62101c2f58231058a0954337802b004e0d1c0ab42c588fe11f4010877a809f26a41b5836d06b60b142fe8745175226a41b5836d0a1a0b143c18305093e128c23f804f16590b1628682c51ae5013e4d4836b06da0d6c0278257058a0dbe2fe8ac084631afc29f40898f0626a41b5836d06b6143407c8301093e128c1b7830b08fe0f2c59685fd04362e9c3a2861d011216b411880510cde27bc65b802b0e0108c628680f909460f2c4d483010616086c3c1849f174e1874044836b06da0dbc03f879f0e6e2cb4340823103d6367c2d686310bca1602180c6850602127a24cc4990615163628686810b1a127224cc4990d0d1e0e3c18477135214344e48d8506021a1c2c6c58d174d1e0e4d4836519462142162c50d1b55049e09282c5024d066e427819b0fe910c607c80f50bba14643a6843081af02bc081870f0e06035a14acbf51b2e0c1c078821f0dbd07de2b186930c0e102c2f486cf0e821dec0fb821f04de0a54183477d81a6))) (q (q (ReplayFast.packedGroup 6 0x7962da861d01e71b0435a40a580fa089c59b81e480c706bc113825b142e10c2018c2eb12ae0d341138b37144a16d430e803101e60794175830b166e018c35c8525014a1494175830b137a03e416640a5814a1fb2079c2eb12ae089c59b80f309210b9e4dc885281e728941138b3705d600c44ab834d0b6a187435a80639306166c4574031844e289407982e7098201f4175830b01da091c533859b0eb6077401883210fe500c626184ef01c215ac249813507e6028c018806289832cdc52442e781e60bac4ab834d044e0c2c59b85b505ce1fbc22384c100fa203a260c4c10b8a2452260c1d90b420f564ad802085cf089c175830b01da255c1a68a250c3a01f426080f907aa0b9a260c7db07ab15cc01042e7914a229c25a8525095903ce175895706c60d34113830b166e27d451285b50c3a01f426080f316d6008417385730b8a1f6a173c5b50c3e089c2de87ef04b632ac23c8b590d0e15d417340f380fa0d34175802101e6111c407891503b20f52079c61d0ae603cc45645738b361ae4292852909560c9c3e780f9100913061758957069a28942da861d098215cc19085b505d628944ab834d06c6130408d8227061603cc456861f16d615ec2b686868af711e455387150c5903ce30e85a301e61ae4453850508ee357c629457390a607742cd86b90a5213a601084ab075113061758957044e2cdc248c44708930c844344447869e26b220bc6830aea30aa1fdc44700410f562d0895a879b0944049829185220dba1b0c8d711310d6e3b1876b0dbe186c00f8b1a867f07d45f68c0c85cf047c08e801f188a0a4428c42ab8c361e0202dc05b0fb5099623584cc842f183c01041f388d204dc1f041cf8b3e1a8208ac2eb069e0cfc08a41a5879a232a0c0caf1004105e630a80208213258401040f38b46149435c409f826e0d8202ec6170041016e10b87d4805f1984149865880131acc35b850f0c3a002401788570076016c3ea834d0d1e15b43ae885f096615ec076809f00ba214a04fc3770ba6213a02dc50f005e215c01d80090d661874347856d0eba112442f402f8a1e1acc30e86b700b6214c2d8856d10a20ddc42782eb08ba023c173834d02f2204c2ad83250bf21f544eb857f005e1b2202dc0090d1e1acc32080090d6e30b402d84c10dfa179c2718b1080b7219c1a68d9b0fe6016c3ea805d9aee254a02dc4e901e62c440d281ce8013143c35b868910ba16c4004805d10a60d6c02d405d8a1e1a2442e86b703e6017442b884f0b621a8c0c082ab10bd017635b885103e6213c175845d05ce143c2b6834d0d6618740bc88130bb60f54183820504360992004c50f0b6215b434486b30c82187435b805d0212214c00482e703e6213c1558179102626242ad88cb02621a7c04f42ab807612cc07685d282130424155885680bb1fcc2d8856d00ba0fec429405d90be00fc22e81d505ce07cc42781790eba204c42b83b100ba11b401a80aa87f7214442e87f3069a007402d82ab0faa215c2ca81cf06fe213c175822d07db02bc184410b821600820e7c08d039e0082084c6bd07121acc320868910ba00743ea84bf095a04246b0436d88d21ab21adc34d19b50aae42e86bd0556217c1ad836b964600821adc05b076a0f7401d86bd0d2200743ea848708f2284c1ad836b082e14ac3f984f916210dae34286b709660d3407681090612213a1adc64d0bc630b43b68aa085572174351818080b71a8c00e87d505561394278813116220dac42f803f08ee121c1d7836d0c721af4260846907f619ec02d873b011a072c2e842ab85561a2442e432d8c260082155c2ab0b3e16c43518389003a1f54196846910ae060442f852506b50cb600e87d50b3e0aac3518573039619042cf86b30d6a148c24881310cf50aae2cf850f065a0104292852302620fb4155808d08de16e638280208ae716c443485670ad61494260885f06db060442b425d96be16e4312845708b6114428685110cd215cc58e8c0304b90616288836d0e96379c5c281848e370b7433f43718d8a0dc2096c0f918ee04b219bc4e7066d1c2e00c800f002e0eb22e2c2270b8a1dd412d860115d6146415b86270cb51c066218776866f1c0427883368e03303c27a88008ba314a416b44c1898e13042e846fd88d2168c2b046ad83960b5a34cc5c710ad19ce50c8a15005a0352060c59b018118ce1d280990c0902260e18509074a02222e5c10313a61c4c2ba82210ece27422d7c36d0c9219bc639430d8cde0c342d7830a82af172c1da887302ad18c602885cb168117661e68bad13bd174e1a68dbb0611174642e801d0fa90b7616e802088c3118435b41318c1604c22e1c4470fb90a8615086b48b6f02641d28d468b5f2fd4324459385961b422c6c469026e16ba16ac2d5004116263b488688af712d425445018a121a9a0dec1a9037a1812267c48708f611e436744998ada2ca42c9829b163a18cc07587970a1618d2054c32d008206ec05482cf0ced12160e4875088ab1c3c13c4439909e009c42f44098a0e05621fbc66f0615030625d85250dfa08f422e402190620304420868b0042212a17ac1a706da0bd21f5c1af01ee0f6e2e482270b6a2cac69183cf0ec60a5436f8bf5053a081c185809308610ece07b85d8872319344c585db0ced0dae2d185c286af16dc4bc430586ae376a0a8cc6f02a1) (ReplayFast.packedGroup 6 0x193430e8227071205844ab830b069a05fc14e83a90d7219b40ce8505059905861138d230d060bb42cb816117460954149835b06de0f3c07c8c4282c3089c341859705da1a14691824f067e03e424f84150306079a096c5bd044e292c129809304a20114163843118e61d1a091c03110a1004e0b08a51122e004c09681a7037221a42e483db0d26226c34688f916b22f340918b7b0afa094c63b8257051e18121edc8690b92226c34688f910e6305c50d856303861bb45de8caa802721a452889170b1220bc21288b10b42172434688f910e6055c4698013101e0c4c5a4888312060f6c3744425803a2922009c769105e0c4c009888282c31624417412d90d2291c23f8161025a1514212869288ff29442b1891682c31934434812d0ed220bc0b08a4914a22f4448b8545182e1b3c14ac5c902ae081c2c9416190d20584441868d11f2007418988b082c321a452384d3025a21a43b4882f0d2614fc2fc850709aa172414a816114a90a5648182fd025a21a43b4882f11a605f409b847f05520d7c47c8ce9003a2cf4458880f05ba01c4255417d8b920f6c113877482ab05f40aa412d90d21a344348769105e23e42c6880f17a20a5444d4013803a22c42d081d90026234c09687b5120613cc273835f19d10a563b4882f11f2007445885a103b20c4c441801305d60f541a68295146204e43b1890307a6012c3748b0111a5004e00e88b107aa004c44d458d90d21da44178a51122e033c50c89ff091e240c46983af0b1a16f41dd85988b8705e441045ab8fda007447b4585840a08a2258c6e5034e17720f2c4b100d607922c1c14d10550fc600c83f084eb09d42fb45758b920ed4329457385d61d2c611454b88f6032c244454190da21dc00e87d68a6f17e4575450396b616142c186030ae2133a01cc3bd00710fc600b800f07e11306335866305050fc61f887be89570a1422485aa892315b42ec40218b860082239c6d900410b06160802088931c9401044478dba008221ec6fb00410b26164802087830f040104011802200820f6c1ed004102b6056802087df1c6401043cd99e6008217bc2f700410d8e6778020864f341401042db959e008216cc2db00410a36255802080d301a4010427384e6008213ec27d004109d613a802080df01bc010428992aa0082143c28700410a16142802080e301c4010428385060082114c28900410836306802083ef0834010413385b20082060c0c10d1604ca09dc957082a03b457f843c826704cc45683210fd504ce4b78912821b053468e40c1827623d4060887f003a0c4c45640c1818205344158031112d0306146814d1056030448a88f5003a22b40fb880b05fa046c11488cf025a04cc47f84bb00420fbc25d81d905fa036c15d84a912e20434282816909561aac2a5834d064d0a3606088f5051a08a4467428d922a106414684890d0a0d8a146c02711fe305c0a6882b0832034414680ed023a14fc282839c851b310c1864229829a20ac0ab88f481eb032452f40c1829a20ac47a80c102ae233a060c01d115a053441583dd025a23fc14680c1045203d41b1cc17029a20ac00e85c910e6286c34986530afa0b2c33783cd027108a660b814d10560c2c2e4821f10e6310c50d85630d9e08a4337428d85d6225a096c0f90472140c17682ef07a204b43b18a61008a1b7a0fbc8f5019e2d6460b848f00fa053441583bd03ed0a0623982d684d712f42b2425b877a1b3a063c2af018d08461088020829b053418f886480d701ac01041e588ba0ea20a6c8ad10ca05343f5801d0d1a23d20a6c32310c904ee345891281e70a0401040eb90da0c7440c409788b6197c04b8540812311e428486a70c522e2c20c863316b2121c04c853f0bba1c5c016814d01621b945e2813a80ff18942da403185d616d411385bd144a27d44ab834d06c600c4031811b00fe03cc04880eb03ca096c19088670d2620c42a285f90c9e02b4432425b901a1a5c190826a8243200c34687f281d7289401880f301d6006a079ca2500fa0b9c1138b3705d6255c03e807f069a28942da861d01e6219c4a286b481e70c8403140eb944a374a052c97f10cd026e50c8b5909122a9c38987110c121e1c28f809880ff0bac4ab844700c6089c59b844880c716f4113803105d6255c1b1834d06162cdc4fa8a250b6a018c3f7844701e6245c03f8545014a1a4c2f280eb0096026c622407f844e16f40ce81b9024201fc12a874905660b1c1d4864d0a6d03ce1138b3700c62942052c22704b6195422b80a480c7018c2de822700620bac4ab8363069a27d451285b50c3a0a343ed80910922130407987ec89832cdc4fa86930a8a1794327809501d512462de8227144a27d4175895706c6018c14680910fb600c41a6830b166e16d430e82550922194438884c10fca2a9c52080eb0caa1512260c28d02e5124615f87eb0d8a1ae42828daa81231afc048809704a90a361758957069a16d430e8acb0062089c175895706c60c2c4fa8a25051a14fa166c04b1b563112146c5b5044e16f40dc812100fe09543a482c70caa14ea052cbed0861018e01882eb12ae0d34113830b166e27d451285b50c3a16f403e80a50fb6111c45781af01ee1ad40318b7c814b16f4018807d05d6255c1a68227061627d42da861d014a0b343f681af01ee018c1468912859b02941758957069a)) (q (ReplayFast.packedGroup 6 0x16ac45741db90ee21e45a487d683b3148413541a58f5e215a0c8c5210e3d054e067885c80eb167c03a84e506d501d603a81530026167c344875b0546374a03ac19103b2018c2cf860b0d161a240a986a1034a01d416e81db075207940f381ed137a0c6c0f7838703320db41eb823703e6213a11bc60b09ba112c1c541f38b6a056c54a41ef8aa6131c33d867f02b6078a0f6c59f0eb62d2442f41e785ba167c30586a103b60ea41a681a50d16054c00981e70652125c187846f0cf619fc30e81e31a660fa20f3c60b0b3e1a840ed83a903ca054c0f34075834a01d20f3c31b097a34dc1c341a58d121a2c42e82e30b3e182c350868b064a26f40ca81a50076076403180cf1432079c33d867f0bea098426041e78a92154c254885e83cb18ec11d41db839a15641b941d98b3e13d424641d387760ef432341a585c616fa0c8c40d0301054e196859f0d4207642cf8153034a073423e868b03a606420ecc15308de11742cf86b70a5215420e7c4e5162106961698ab4832313c458841538b3e0644196868902a613c4232844103b21a2c0e589bd0eb600744294153865a073c19681530a52167c2a481a503a6076c0c88b0f07e2005c00c800f07560eb40a985290a92167c19681d90eca1dfc344881b0a4a0e143d141d98c820a8433d415383b2167c28781d303b61a2440d800f0032005c1d68b0f07e2064435984a90c82054c1b681e70efd07660c8859f03b1076e0c8859f0a4613940ecc5650baa101a0c8c32d0b3e06442a386a0834b01042dc419183a6167c28781d908ca11bc234855308c2076c25e892f0d6e1acc30e8641011a064427081a50f45076e2cf81d90aa615740f2861d0b4e076a0f2c59f03b2154c2878469007611940e981e5161e227c2b6875d0856229a0f2c59f0a1e0764234803b0aa611940e983f1085607642cf85530aba076e34481ee83b3374c0ec859f0a1e074c0f2801d137a131c25e81db125e159c0a981e78b7612420f2c1d30b3e0cb4344873d0d4107660e986ef0b3e101c2b341d38b3e18e4359860b0c72167c29485b90a52182c2cf846f048602320a9c4e509e21e8a09fc0c110c903960a5833681c70b2410980f28037006c40c40ad841e205a023c2eb0a361e1438b8635027a17ac5fd4029905a1f44056801305f2038c40a832b05ea03940d78c67145a01f465c86930ac6070c30386f70e3a011c078813f0052269a072c2f50d1a208c3498c170bf220e416e828304ce205c175836517f6362409e871d0385038e18980cd83a62062023c1af024a04a40668095008e0152056c82d102e054c3e881d9103201f403180e30d2617e441c80ad0d8a0b741d0837903ca059a071c07d00c6031407280e301b6208c3c58a1b16b2123c0f48c170ac6096a0a9c1d910320c4c40a881700fa018c17586930bf2054c41c82dd05ed054e2fc8839015a0b741a6845d06c610f2014c1af019e054c2478a5b005107663e881d3803a269a0e0c1d300c5038607080628027004c434417f8372326c0954085897e02120a7c4ef00c5015e02b84870412053a009cd8b11621a2c009891682db0764031401382da004c19087ee82db296c48a412190d225ec428410587120c944c0881280c7018c0904089888e09641f740638e6a203452d8062810b05b402f8237020a1282031c7f3010a1fc403187f9003a0c8c3e7406380c6202c04287f103761cd440682e30112203c5218310811302243fa87f700c6202c04287f103760e0a044c08506321fc2042c80b010a02242d087f30e6a203403182dd02fe0ea419081f3038105fe031880b010a022439a880d05ba05fc2fc81e7101e181c2b185a1069a1aa430e86770cf604dc23787fd092e0ed43fa87f7179a27d43b741e785ba168402084810bbe19ea044c7f3010a07b439a880d1016079c407841901120c8439a880d0ac6286c24184ff0b921f3c03d8873182e0674376854519720a520f6c735101a055c19087ce83cf1cd4406806306420dc40e0c7cf02ae1ff2042c735010a2032080c4090d9d012611385bd17da09544ab8bf50e421c3c37982ef082a00741cd89cf02ea070402980490201018e0318735101904ce09985be80c7018c042c7f9010a1a5a0c1c2ed0d0d05fe39a86931019018e3f9831f06260c843f887f500c61fda002c56d1b7e2f145bd8aeb05e2088410384791412109c002877281df16c43128ae904ba14041128c8b13820afc12685fb0c062b4c077863e82c30abc0e5414588b2128c68a828f06dd04b617e82470026046c096814502c20ca40bf837b08ba0de417c818282c30dc402086c5071219340b0845d0d72141463387fd0fee345462b89f51b560dba0b0c64d011e07b43fe87f71a2a315c4fa836e828b172436282fd023608140a2805102c205fc1bd845d06f2023c0c181ed0412079a0f6cc670a0a143a0f3c7f705d604e20c1c0410d8a042412381d505b207b410683290d1a006403d84db0a1d05fe362852e82c30104362834d0d7214145d183890c9a05846d58290828b0dc43628889041201f43fe814500821b141b8888905d604e4518808f119211746b383a7015a05e43bf4161869a31140ce83d4825b0b7400986c5071219342da817f02c204b20bfc61d044e091c32683dd00a207d40ad8ba305260dbc33e8b35011e11c20b0c0310b7a16d416e80130d8a) (ReplayFast.packedGroup 6 0x18c09b86cb03c602160898018801f1a2403186cb026e02140c6800f067204c2007c1370d960a7c231800f03c6182c16e8676853f04dc03a86cb0aaa003c30883c306f219fc33a829f05620c6c26583f8831b018c365813706be04c6007811388c6184438d40cb937a054c6a740858d12018c365813708360eb41d5840f0196027c25c82a5026209041d882e3010a023408984b3033206341d44131854a04dc03a86cb06360b8419681f30d42125c030808d02960ff40e386710751032e3448063026e01d43d18027167e0c6c17084cb07f20ffc236806080c71a24031837b1291018e365875b0196252403181310d161a62098c6cb026205242fc8dd482630e24067868b102626243ea40cb9292018c36585c90eb604c41bd80d3019e032c365875b00ea0ed46e58a15090e081c342868b08321f5437686df06361dac387884f07a62a9c52785af06110dee3658a030eb505260f786a0826307bc0c040638d16215c345813110b900560318229002a0522098c6cb00ea04c4305841303c6372c102818105ba08a40a5867b00d611c2098c68b02610de60dd89fa86ef0c04350413190ba2c4442b81310d961a8421a8dcb040a0b741144373853627343b741ad826e06b21b8c33b17021aaa1b6c8ad00ea22ba1b5c4b5049a12b21b4c06b02d50d8e28280ed073907b60e481d703d90d6e1e3816e85f703840a78492832f12bc0cb82fa86af187416c435384e20bdc05c824d07ad0d4628282f0867f01ac055407180e208a2063c2f7018e0bc219ec11f07cd0cde1e582a918c6229a14ec5650baa0724046418b869a0a740c5886d110a0b5c17584bb1462229a195c20d0b71059e14982e48297052c27e4073829601ca0a3c14b028d039e0a580e680c7059c031416b82d6018a0e4c1c900c5075e0eb8062862313d4031430589e6018a181c4e700c5071e0e3806280d701ac031416382c6018a0b2c16500c501be037806281bb037403141d583aa018a0e8c1d100c5036606c806281b7036c03140df81be018a180c4f900c505760ae806282bf057c03141438286018a17fc6a30b490bee351853285f31a8c29a40138d76004a17bc6b300250bc635b801285cb1ad400942d98d72004a169c52900250b362cd801284e309c400942c78a5a004a15cc64500250a9e1bd801285470de400942a186fa004a14ec37f00250a662958012852f0a64009429586ee004a149c64100250a4631c801280830104009428f8d62004a135c6c500250976360801284b312dc25642518b661262111c4190c6507de2b68368811307dc044421d8b9a28da10ac4c706d9084e171849c837b131c180419385ca156a0c3c60b09b9048615181928223064c452410b80ea37a207fc29715f9035624280628163148c00940af8222149c25640a98b3a004a016ca4b06ce1aa2004c2ad032600744338851005a02a428280af027e002407f40af803a1f5418e884f069e0bac1838309088a1704057828f09ee0c1462f40a9855a219c4288193003a1f54016831d109e11141a782eb060e0c2409080a9027e02c415c80ae815311141a7832d0d7a02a411680ae816300743ea831d109e0d3c1758309088a2ed405785c1003a1f5418e884f069e09741758309060a196c2fd857b086d00b64288193055a219c10a80d516ce004c085813f1a06204c19e853f071a14ec22b8099176a172400e802d15d6196c0de86270c460a6c0c382ff0bd202c437941bd8a76115c04c853f04ba00740de85fd0e061bc412c82ff06ae02bc51086d4805b14ec22b80990a7e2ed412e801d0bf600b40de863f01631c0c12c402d8b9200b436986f5030e089417f402d88f22d6412c848709b200b4386857d01621b9c10e8250830f215c2e487d50e9a1bd41e882ff18a6088c42f8393109d03561568867102617240c980d51a06042c151801281ab214410a833d1026064c1568867003a035409f810b01ff0a9c00940d584ba007407f8303030e0d3457a85390cbe19842f2821304d6182431f87890e1a2d64148802d01aa15dc198426b8bca292c13587890afa0a4650a8db3090d09ae31b847904b715f42434213860603fc10984270f0a1e2424387170c121a145978a52830f03fc009830304ba096c0c386090f12084a12ec1a906a60e6a12dc50506a209ac57a418781fe004c181801d0faa17743a68187109e0bac1a783ec830f141435d81870c3a215c32d85fb18de217c1e784bf1196377a10ac81310a2064c1568867003a08545d08c71172a0974085813f1a0634842e78cbf10b628741a6825b0a0a09ae29c8adc84b7173c2fe86f10c121c340c382ff04b218fc2fd8aeb06ae1b5212cc47916b2121c26c802d01620352085c6bd04b6096435b850512e6018c27c810a84b70cb435e825a84bb064c638885117422e543048789042a0a8c15688670842084c09f86bd065a096412dc0090a0a1ac40cc853b089a16e212cc6bd0d6e2abc58884db0215084e20282bd0b9e2ed4228851f0cc2109c50a40838b821df433782fe80d3020c1648069042608a2004c6bd001105ee0bd898c83270bec0c942558b46004a127c44d15090936292801280cb199c331806482df05bc03142438b421ba20b4c16900c508ee25d852105ad07ce2368d6a83df13ac03141ed87f61bac046407180e2018a072c0e500c5079e4f3886683cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1d412a886702ea131c234856b05ae0394169828482eb095403a88d1076a0c5c44081e3142a090448041358d1a114a021c07705ce17240e08483027e0af402180a906221a842fc821700ba1a2c58880b1164a159a021c2bd0b92046c43381b3098e010c18b888111320d5417589f500620e6c18480ed02ea0aec4a089010cc211dc12d40df849a0b5c120844d0c3a1472021c0df0b92070415e8257008604d418b80ed110222641aa8a2083670af42e4811b11a20ed418b888111320d5417589f5143e00c41cd8309043605d44a082d080ef01dc088868d03660cfc43241b3829e070412a81b303e50cfe03b81110d1a0e0a03bc07713860df203bc37d03820e1412a8077098e11a42b582d700f20b4c1fd85b9052608fc19f808c80ef0ab41c38209062e0dfc2bc8b43129a181c03b857486ff24dc1bf8888870f2c9c4a643858906296c09f43838c020df449b885086fb20640e088530d1a044452d88ad04aa0df42638469062e15ac16b886d00f20b4c0f185b886fb227c1da837d103104662b28135049a04621bfc3b506fb172402b41f98d0211ec6df83c4835b09ac0d681f886f70b4c10a42db913a056a0f9c14f098603840f942778752038e169828c801b003413b80e283b313940ee81d884e70b1c26f828d06d205960ca83a882bf0b7416d8283045209cc0b1816502be01ac037808d07522a0c20d437986221a8217cc0b1014d036e06d816e823f047c17c40a3814615aa1bac1e306e311bc14343618a12093a1adc3a90a9e19ea0f1c61d03c50d4614b82e485f3012c35783f685c3087c36742a581fe0dc20b5c1d50119036e0b680db0ace09ec0b5428585220caa039c689022100ce1428283006601ca150c34d032a0a542378851109e159c2b582eb049a130c42f8a310fa90a7e1a686ab0a0a15942b384b5098611bc42f87d5092e213c2628850850f290c33d427585a60bc200fc5bd044e0dd400f8275079e105c2cb42758ec61dac5fa871504f1093e20c85b6809f0fd429d83d30a12013a0d0c44d0a72068211dc295047507e60ca81f8820f12f4169810684970934178423b85220b9210cc34d06a107f61e788ca83f3010413582e4824f0a5417240dd81ba049c43341f386b60bea093c6890241044e222889881bb1a3409040a380f20b5c33d84db05f20a3a012ca790049021603c86770aae19e203cc07914860f3203cc0190bf201d42718121010a168403c40858bf21a4c042801909c6048426d8075115e028c0ee8126814717e434984e30bf201d4127408589c617e403a80850d26093a042c4e30bf201d439480190bf201d40fc80850d261fb2042c469060617e406780a3031a07cc3498075105a11a41ee85ad026e02144eb823b10e6081c0ce812b0912092c60f40a38bf21a4c03a80a310cd006603a82550032044c149821909b6138c181821501ba07f42d540dd84aa044c14980190432136c10a830309c6028c234885301ba08ec3ad885f16921f5210cc113014617c42198b108227095410c820d0225061e15082e481bb073415180dc822701d42198a43181d006612a80190b62171c2e48041030e207200cc20d003210cc13a877f09b6044a13ac0190146215a00cc01904aa09d41da875a84eb17e4583875a849f23443af88f68483093417b40dd8b42153406e81cc846f0d84440421989b60bda0edc1db044e28d418342018e1602e20f9c2dd0cf90066106843309c617e403a80188147290c0f98321063e0c4c33385f10cca198c30e84330bf201d43f68c0f0376138c18183e1016e028c067823b12ea23420fec5f90d3507e602d801d00f107ce34681f903e601d433285f9016e048414980410d260f3426d8215093507e62fc807500f107ce03a85f1086617e406584e3060607cc457820f110907ce34d85aa83c716d402041bb905a16d44404195854e0a8c046418d8bb611a42d0897c830f06ec17b82e50a9206640fc4131834a1d6a089c25505ed037614982d881970fc458740a7852a0bc2051c5a1016e0c8403a80a30bf21a4c04280cf0fd9028e21985f900ea0c0c1068018810b1a4c032ca19120100663498c0e802f1a2c365800b00820bdc00b84db0301005e365800b00820b94153843b0546023400b829500ca1c2c00c8081017206ec120406580ea002c365804105ca0a9c17b8531052a10ec151808d002e1a240ca860b091a08dc33d814b094a129c05180a7065204d4031c0dd01b2018613a841a802f1844233867a801f214459b884e80170cb4031800f0552002c3658689026e01d40a4868b08720c6c4de80cb099606bc0a985450086113420183af00c1003e00584110d12018c3658137010e02041528017001e0c9422581fd048200341e4806503e605240398286801f0cb4005868b002e0ca4365807502920de4226800f0a89005e00b818080c3123c3ad402587f2086420040178d161b2c18d89bd00c604dc04082a500161a2403a81ef0d3e136c0d781f3002e132c065824f0a89005e56a839c801f06bc4de400b80c604dc3658085001e002c01283d9002e118c3088d4303e61a841bc82a5085a0ff4030831b0482021a012c063026e1b2c08982b11a861c2c30582dd0049044e042800f00c604dc36583390226005a042c0630d9604dc0988187067202120c3c13704020ac40c38d43003104c603181370102) (ReplayFast.packedGroup 6 0x5ba010c035004a008401cc31310cd00860108035105a0094166888100b20bc42e4834d032a226404782eb1462240409c8309041200e4076836b11ed0166440882d059a1414169824d051a240407c891b01f60d3409983a90356067444c80f7040500d60108025059a033401a858305ba017c05682d905260162056c025059a0d3414a8195102e20540ef846f05d6159c16b828700f2010433f815b146212ec412405f804a00d42c182dd059a017c1d480b105a60b340e6854f052616e419585c280bf02c416982cd032a0a3c23781090656208201ac025006a18042e082cd00be02b201ac02501b61804166834d052a065440b881505d61a545188341104a00d43ad875f103a12ec11e40db8c020b3428282d3049a0a3441280db015b02b409940db869a0a546258814819b008452d80db004a0b3405380cc81b700940108a5b019a0c4c07181cd10ca0a4c06d40e3859a0a5413b40db859a049a066c025059a033417882cd05a602c414683a9039a153c06d887f052616e41958179167d036e16682d3051a0ea40e6828b033a04cc071868d0b920b343ad80c1019e078c1ad85370765033608d8025059a0d341538195051a077c06680db10fe11bc08c828705ae159c0208079025e19fc3ad815b019e12ec0ed411988de02c4147810906562cfa06dc195011e0a9c146834d0b920b341c48375112e0bac62b89f506de2c6409c40cd804a077c14682cd071200d40358037019a03040f1846f0b72006406d405f859a017a010c021004a04643eb816986261f520a1c293024d04ce0b683a8825f21fc14884ec82330094190831b109d03f614a884e8043008407e8174820f09c417240fd804a0366190886681a70ea413a828c8043009401080d306421f641a087d1059a279c3f581e305ba03640e682a305b20d6c058820d02f2359206cc2dd059a0ea41b8819481a7204c010802501a60364071c2cd10ca078c17240d9859a0a9c0ca828d0199034e300820f10a103361ba8864815302c4588402185fa00941c4803500420b14166816d01520ea416e8a5b018102a616682a7032a0a3452d83750181008601282fd006a0084409802505fa05b41668a5b0b6a187405483a901c60b62054c025006a05b41538195051a01ac19480a9027e0b6c04240218042204a054c16d059a065415180a8804305b41668a5b00420ea416e8864804305b417e82cd054e0654151806b065202a41818305027e00840f1846f08960cac10040a980d605bc1b480d9025e09ec14e405f85660a3432d82d306ad01660e683a8806b1a34194814f004a05b416684c301c207cc17d856b02d20fcc08c4025804a1a240128d81019a0094019c68d0d390096012818b019a044400e89bd063a00940c580cd022200744de80330152093412082f1055e187424a8133037a023408383230796232c0d84033831633fc01280cd0222062c00e89bd02861a2c0668111003a062c4de8c01124a252426380a9006a06f46d380a905ee0bc41a682af072a072c159856509e2073c34f85f5006500d60c580cd0222009403a814d003a26f46008925129211dc571850505a6314c4e482c9079603f401a828b1b72214443a82eb069e21bc59684c90c7e034c5ac403580be131c0e5808d08d610bc01a8058828701d4054832306221a8410b805d162202c4270814305ee0bc406382970701062e01280cd0316044400e89a4831728ac0c3c323055904ce03a80a9049a12f403b824105e213c415783e3127a0a02066c2e710a61a3406640eb848e0ed407587710fb503ae2e383b5142a046c075875f090e123c5e6854b0bfe181c34280d314fe16a431a81eb08a9033601280cd04aa045652d814c81bf01041e040cd804a296c4568853019a227c5218132819b04441da85c7048e26043ed875f0c0e2854453824d179a305c0ff848705e21b343978685062a0d340f583070a81009601280df0179010e08a8816804b0094346804308a60092045c18710c9010e012868d008600f603e8850804b03340218111003a009452b8174804b00940668043011602a412a80c1007a0af418b88810a2a2262045c0250222033402180df03161a2c09f808b048212f4126861d052601040dd8ab3042a00ea045c901124a23442638469011607040d985b88383078c18b8880836700641e680b10ac1062e15e81b3049a062c68682f083671a2c15e890108460c5c1aa418b8d1632420b0c68b11a1037e0668a57008500f61a189e6804b033402180250152219c05483b704aa279c09f4025819a010c012824d097a295c433810b04820bc415781cb01bd009606681110086295c0b0886710be01d40858d0308460d3417282f10c3a141428e8c53089a0f2c6d38d21033a131c03a856b09e2073c012803d04e10586088816110bd061e03a886682c3249442b40cd90a603344dc40e585220902045c08b06f503366c9804280ef02a412682410aca0584178404380ee010c3e880cd102501de021807701ca04443448d8682eb26f43f640e5890600744de8be703c901de6e98043115e2974429807704aa1f6c24180e502ea01ec0e481d7011a0a4c4428241030e229c2a082eb047105d60ab87da81cb1f6c12a8303060a01e406582910482229c50a83b5113e11a42dc82d303160b6203bc68d0221010e03b80bd00ee070409a81110086)) (q (ReplayFast.packedGroup 6 0x23c409885d0632213c12e8319004a0c040f780170b061f54588810704e221441a682a705ee0bac62b8d17060e113c017c01d04363792012c84f04ba1a842fc821700ba1f545888dd510ae2144012885f1a2e08645724011801a019c004881310ba0c644278319005e19342d8825d05aa00fc34f804d0a0a14ec29f844d033a00440ca806b0156097c114404d8ada097417b82f1046a06540358326807f09742d883190ada00bc32686a10bf2017410b8a130afe031c1d78505007e2b94588829910bd00fe6b287df04e60a640ea803f099611d4131402f85aa09742c1832d030200bc026828900d6058c0ca8010809b0b54026406780120186192881280ab09cc163816a804b0a6461b8024809b057c1488cfc80930e24189803680670c6443b402f84ba0a8c0b340198de61e1402a851f012a14f2009c68d10a1002600486890012004c00c800c804b0a641ce401d8b820ed422b8bcd043a0f9402683d3117a1d34369802e8027374c004c009003a009401980098092360400980490fda00940068323001101260128013001a01240c38172809300244a583230fb100964578013004a29940068013048e044452d804900a706bc06784fa80930444429814d009216b418a85b10b8e21b4020889f066e0202024c1111316214c108814d0d26286c60b85630bf20c54141886d04ce2214175857300a6012423b8ae5142a141c0e94049913e0bac45380490ada162c23c86350c5a1d8c3cb871d079e04f4465855f0675014e08885631436046c1ee83b51b96280c0ff84d1179a285426785790c6a229c0f58763061632141e9833c804b091c3ed898110a5006634580088027004c03980130d16120c01280188093010404f4007840e001c36f86e50eae1bcc024857d179a1b4a024c6f90b922fbc3be854b0ebe2c1c1dd80670092177415b80828093068c2b982df068e0552021c3bb08ee04040a882ed043e2f3c18340358b921df42a5850307762d6c5938bef13ae2bac00386df0d9e1cdc379805304ae094c15b82330cde142c16f40199ba6004e00c8013003b22bc433801d12fd00660098019006700740198110803300640064021835e15142b180cf1402296c50d8b5917721b42009c0131b020084346801280431a7401040258012003200fc08d047e02aa009c01300420034004801f062e079200fc94b0fb20c5c00440199b26006a009c019004200342b48dcd02220034009800d11020d5444c84450049004e5a185c903c6252c52b869700ae0ef41da801f069a0e3429f85050025007e44481e31a1e01a4448809f0092105400f82b50e96026a010c0210019006600680190042018401a882d0086205201ac07706aa22040898881006a044203bc0c100ee0d344a5886b0d2e078c1c689bb05b101de088894b018221ac2e48d0f1436078c02b83b505ca0bdc28281990a7e14ec1c081a908be0a2c1554069923a1b0c17682ef0db619ca030c00d004237340108a5b11020d540888af5036a00d644c802585d627d41f640219b2a006a00cc00d0012214a006c019004a008419289bd063e01d41668689006a093412582a7032a0a8c1d080610d4217542b385f9042e12ec0508d5b001a01a40a9813080d30da4074816e80c30b3401a824b032a0a9c1a6824d0d120c9418c831f048e0c4427284f11942039c0a3869f00d233fc175830901da2c4425980c301120eb201ac2cd064a0c6418f80350022073403086a100ba085c05482f080c30b3405682d90572028a01ac2cd0d120c944de8319063e091c15381950742045c01a8ca101ce018403b8325059a1a2418f8195074200d40738319054e045c27281470146085c03480c30112106a030c195054e0d3416680b1051e051c03086a100ba085c2398d170f45018634f80c300d201840514035862200d403bc5d504ca159a010c02500420c4c01282cd00320a5409382f9014e021c05681cd0d420ae402e8b10804300640108076815b0b34169854d09d10086010802503ba021a051c4f1039d021e01282cd01a5008600c802100ef1a2c1944021804a0c8400c8075059a0e7c1d08195069a214401081bd0bc2213c04384bd048201dc16b80a10d3e12a4224803b05620d4a043c2f70c3a0f5c17583070436204c2da808680430d34282824d051e0084427408f8b820432010c6890eb62144175885f060e314c10d83cb1026255c05c401980320094010805f863e219a00cc021004a0c64010805f029a0064012831f05c60b3404781cd05260b641ad80b1041a05e4588408f804a0c7c19282cd0021017e00c8021004a023c166805985aa04ca00cc059003200940ca81df00420a9c1678295059a017c237856700f219fc03c834d048e0c7c650826106820a0c133833305d6213a02fc059004a017c010408f848e0d24650405f829a091c18f8ca10682079a02cc019004a06540ef8021054e0b3c15182cd00d6016402f846f01ca159c03c828880bf00941668021054e065400c81df059e05342e0860100be113432c861d05ed017e035856701560c1412f822901e617cc30c4059859e0c9403581df022a11bc0a080a30ace053c2664019804a0934147819503be008415382cf048e0b3418f832500b232841a089e7029a11bc0c6867b0146133400c82a080b30094010831f032a077c01a814f0d1d00d60358369017e) (ReplayFast.packedGroup 6 0x18e0038bb90b92018c1ac8c190bf62baa032c05d02ea033c024806b00de160c03a85a108d220b41608079079a0644032406f80ba05d4067800700d62864409885f09762aec1cc406b80ba05d4067848f076a215a02ec05d0642012202ec03d00d6172402480070efa219c085831b109e01fc04e806f10ae01c423b8ae30a9601cc39f805d0ae2081c176821f16b607ec2c5826e80bb001c03f85c900ba018a039c4770dca15c40c140718636213c003885f00222142037c5c90efa0ed43af854b179a180c366820700c501ae003804300d30484033c9891025018e00386cf0dbe2e345aa82bf0c910176289815880ab28645ac86cf0c6a163a024c007008604844298007008604844dc8007008604846c940438d1a010c156804914c9014e1b38cce8087010c024c04900a6001c0a7816d0d1a219416e85a1053e0ea2029c1350d1a00f2026c5c9000e18944eb824915d1012652d81348087001c06e8d5c808318740fe403b8236005442e40338d2e00ae1a0888e804b00a43488033005600ec012881280770414019402b8b0600cc16e8029000e048401d804107ba0ed46e5869709a21a4c10285f90bfe181c11482830832280c2438bcd142a099c05a802b038618d418f871d0e621d643ea885f0416088c66e81e90a0a04f41a2806f095a2f8c3d2810f109d01060038121005200cc01d804106320c7c427404180820c7c42b4041800e010434b869300a60bd42ff8c1700860c7c00386930bfe286c34b802710be0d8400881770385010e0038a1b0ada16c41b0824f0386300c38e87430eb2232c2cb813d068a18bc115826d17c5010618f87d480770c94019c029000e160c09088191312214c01983dd076a1a5c268831501d628544368bcd114e070c12281768067001c090898900b61a4417f889f00660c544364033800e1a4c0198a1b0bf217fc0dc83610c6a0e443248a7c80671a4c2a285f9089a0b02014c583000e00a447b8111104606040058325008200ec268804311de009c019404394f6065c254404182221b2c196800702420e4430e888f0bda00ca014c007024202f42c1802913120b9c02f8035876a171c19681810d9635ec3458205091e1f5406781ef02be0132014c58313120b9c02f8007065a1b2c005868b0ada16c43ea885707220b0430e844d119616546188545079e06e40d3874d06321774116884e80330c5c436401192f60d8c4e2400d86ca27d42f68d890edd002605d85e8800f0034004800700220064014803514b61a34060826b00421d6a01ac00714b6002400880490032003401480070012004409680348053003400480070d22004400c811b004b0c7c0144019801200440038019064201f43ec401f86821f6200cc00714b6004400c85c9000e002401a826b064201243ec8031003e1f7c012803f876a015a01ac68d0181009634680b6803300440048389058900561188323134d004600c800d0012001c0088a5b0236219413582dd002a091c096832901fa0ea40e381d50286023200ac86505ba09ac4098319109e214417586930bf217fc30380df004a215c01a8997040a08a40358195002a0ea4149803e806b0ee402083a9033a151429f845907be0942012c2dd04d6064c1608195089a298c1d440158cf619dc238826100e100463ea8007007a001c0088a5b10c9004600481d1000e09ac16e83a9032a01ac34980110bf21612008c00903a20b7413583a9032a01ac44e8857000e004412386931b9617e442e80e100120654151839f002a01ac20e82888033214403e80068023002408287d4800f002400680070d16004400c831311022264012891312fe315c4fa82eb0b9221cc174821f006a032408f87010cde047413f403596362d745ac863f0a3232245ad4025910222644bf82eb0b92008c468823902fa007a011c87313ea0ed45938051040e03d466a85190405006600480070d160c843f64017863e20b2008c0070d1620b418f8008800f114c433885d0022001c006800904ba008c00680190b9200242a5877d004a005c3ea884f10ca054c5dc83590cde0ba200cc85d001a002412e8019004726f4053850518cd0066006800900321f540a981af16923374633812510be0d8c42b401984ba15b42d8854b0faa213c0a981af169204ac66e8b3d06b2123c5ac80230d0a006402086df05ca08ac5664007801209740088389001a046c18d80670b922174427877d0a96048c00b8865000e005c432885d17de152c2e4877d02362c9c5ad80350a06215c02185f90aee217c0d886a1097e12a43918505029614ec21486570e710046008886680830d343708194807f071c046401f80820b740d64011801209740088247003e00fc1948295014e041c1a8804d04ba07bc02a404d980a0ddc588403f803e004442e856d0b92091c004825d001a1f54439803f0246213c09380a70c3a141466382250442305c04b84b10a7d00fe12e8865065a0ddc0a4832904762c4200fc011007e013442e800904ba07442e48247003e07bc1808b11042e041c13880630029007e00481d104ba1a8403485f900ba085c0628b11034a09cc17b82f109c2187414b82a702ba1964146844d003d01a612e86a102de01ac13e8164809b002401f801710c900fe004831b00220096091884e802b00241538195051a01ac00a4011801200340338011002e))) (q (q (ReplayFast.packedGroup 6 0x6e00b8175002e001c241812100360b9a010c35d0c85006e18d801702ea005c003848302420b9c08280210d16000c00385c1003602443be8bef0a96213c0138025030a02743254021800e000c2e0801b0efa152c00b888111320614221401b802e001c241812105ce005c0ba831b0042006c4de868b000e120c0344021800e120c090802d00560082016c19b10d900ae001800716ea005c2418121004e0bac59b85ed12f60d944e2821f0c4214240bd8be3066a09b41a586ff0e9d00962e08025040e190c3874025843e0bb413c402197e2006a00fcb5b14fe074c281401b802e001c2418121115e006606c87ec802f00941238691000e120c09080030032005c00d802100b5005e00c80250006005c0108697003e005e01580250006001c2e486930c0e17fc34b8a5b0906048401f801706c2093c16581c3163a1d640168344805705a40158024808314241114019804a091c00180070d22120c090811b0086006c4298a5b0b921a4c34b85ff0c0e1df401f80570a9615f420c804100310096241800314b60092021c11b00920c6c1908003000e152c2e4877d08321a4c30385ff0d2e296c427803f002e010602080428093046c18d802a80872d6424486850af60b8418540418006001c4748cb50a122b44368402b8006001c20c86970d26181c2ff8a5b0906048401b802b068a235c006402b8006001c24181210eaa1d5c31b87270a1232e404c81be8007010c001804100561ca2020c003008600ac47b8111083e16843ad402b8086000c02e8110800701040018692802f172410485790afa07e432980b30915000e0018007008604844428853008217fc00b8a1b0092046c2e4802b009a018c2b68b391b7e0cc4383805480c7005c2e480070082010c0908003009a00b402486010bfe286c00c80070bda25ec68d8059800e2cdc2f6817117c5013610485790afa0cc41e24049800e000c02d80170b92010c4398121005622140208a1b009a04fc024805900f60c1418186930ac61a5c60b81570196194c44f85770afa00b4031805500ca29fc36786e50d0e0cbc35585170a2617742e5804b16ee04a2031c13706be0ce41ec88a704360f2c62980931549016602086930006001c0218121002e016c2e488730082286c0ce8059113e00ac06a828b0092013409f88850bf217fc031856d0662194c2be80650d9e1b9434b84790d0e0cbc35585170a2617742e58d0a80cb001c2e48221178a2dec049847915da18fa031c469026e07b202cc575019227fa024c0070006016c02080170b92010c50d8121110a21cc01589c5166e17b402480f1043e03fa026ca5b0083000c003804302420b9a001c0430056010402683210006001c00b85c91436048402c886505ba168418d8037166e235c2f6861d050e11a442b83b5179a0dca02cc32110a101360208003000e005c50d802b02da091c021812100f604fc03c86930ac60b742d08133069a1aa430e80850cf61134234846f02b6125c01b804d13ea1dbc23c8bd5179901363ec86311111010652d800380060104085400381b2000a020c0170006001c326802b02da091c06c8587062210fc18d85f9009a1a2c4278851180a2cdc4bd85ed03b2086c282861d0aca0e3c1cb40038082005c015816d0086000c1888038808300ac0b68007002e17240ba88730056010c0018311182e220444c89c5166e0d941758c570bda087c15240178082001c0218121002e214a020c0170082011e18c88128083001c023802b02da005c021812100b2160c01b82dd0b420ea44098105069a1f5450d86a90c3a063442b83b5179a0104428405994b6011e00b808b002e204c18c8007002e010c090806702ea001c2e08017005621445ba88670b0e0de402c85f9069a2b4c58383bb077a213c59b818903e2012200bc0070086048400b8819062a001c00b802b0086048440c832300b6011c1b68a1b131608442a086930bf20a0c1338885009325ec02084d717c5011e00b8a5b000e010c09089b8802f00ac0038043024205b400b80470b060b742d08313063e0ea401b834d14361aa430e8287089a11a440e85c7076a205c5e683e5166e16441b9404794b6005a020c4c518ae27144bd85ed01e2011a00bc68b002d00ae020804310ba0104021806311ee012405b85a111ea00ac4f340638092010c020805d8b0e1d6a020c0490086017403280410b92018c03580c105ba168418986930bf2181c3be806f0fae01c43ef854b0ae901c6234867b0cfe18742da813680df018c02085c9000e01ac3be86930c0e17fc0678b49182e2d6450186c700aa1b5c6ba819f173101ae52d806380821724123806500ba0124003804302ea033c4398bb900d60f7403180c10d160b742d0831308d222041ac806f079a01c403c8191120101c611c80f905de0c32037c67f0cf604dc30e81ba80c701740ba80cf00821724439804900ca152c5ac8de300c60c4c6db406b80ba05d4067806514060582020c065000e010c09082c500de0f7403580490086033c34985f90c0217fc303858316922d6416e85a108d2084c41286350cf6090c3b1804080df01740328049063e1f4466e881c80d701943458049002e019601e808b00ba05d400380650b92033c24783b507762d6460b8a1910e60124433885710be161c25d8063109e02bc55d828d057603b41878a890249) (ReplayFast.packedGroup 5 0x7c410583450e5a1d52009c389001e296c2b1800b000e000c2f68b3712f60a6c03640119a0e001c1c4801111ae002a008c00f14b6004c003800305ea17241b285ed166e27144bd89f51b12087c078806d038a17fc2b786e304121602006c00510ee0034411831f10b9003600288f7001e046c001800705ea009c47783890b92296c006822702fa16d40fa83dd0c5e0dbc6d584d10a0a1a9409d400d8712001400688f6801f0014008831b000a005c00780150fa9005e002800f002a0182007c00f002e003c0cd80310025005e00287e510ee005c018888e801f003c00c831b02e50066007800506361f92007c00f0d12003c0028d7c801f001400780150faa003c0824017800a00ea008c1730fc9003e00280a50712003c52d8036801f0e24006ca5b0006001c34985630016181c006400b800e000c34b86930ac60d1430387550e12010431b4005802e001c241812105ce003c17e80070006120c00b801b00521724008868b0032046c439813f10a2002c01a8b790ada001419886ed0dbe088c3b5850d13a60f3c6218597044a181200cc31b1379004600780170071003e0088483003604fc0038003002e00a4345800b109e089c00740118906006c00180170052004409f80071102009c4808019140206bc0678a2d07d62344095848f089a0aa409b81e08033000c2418017003600a42e48007030a1df42a58443113100460018483002e006c0148007024200dc01380110032046c09f800b006a05f200cc0030906005c00d8029000e009c5f889f50bda0d944e288d71b1205ec02c85eb17c500460018483002e006c0148007024200dc01385c91202006444c8237004600444684019802e006200dc007002e120c09082e7004a1a2c00380030b8200ac0128bf116f2024417e801b003a2d74016802108b606e40bf8543024a1b4c2bc850d0e22007a010c007000617045bc8b7501220084241812105862d5431f402d800e000c2e08b5d16f22dd4048802b05fa006c5ad8643141218fc581870f037205fc2a181250aee143400fc331020500760108813000e000c015802517e22de400d80d10192007c39781eb178a2ba423b801d10be0e8c42b401f80360324068800700061704048801e8057001c00b848302420b9c012802b0d16001c0018b790042006c4278813004e17b459b885f0c3a1894017402b97e20096010801700be20b2010c02117e2005c44c4021800e000c2e0801b01de02444398b7516f2009401586430042081c32e847b01920bcc0db886f16ba18fa015c7330c0a012c15f8c28804b001c00185c116f2024400d8873166e2714078821f000619bc37286d3036d)) (q (ReplayFast.packedGroup 3 0xb743498563001617e430380530002093c29f853b07ba056c0d0400185fa000c0038509163a06e400380030a22143400286370c7a102c38987610e6e0004009805113fe035c0944013800e000c286885f0a0a15b42e480051806215c1df859704b2265c112822f1a890046003800314b61a4c2b184190c0e004435383a501322c12008c00700061724282850d0a1200442f48051009e1d340c781448023217c2eb8856800300040228c14801b00243468046801300346c0819b000e000c007801107120014009856d002a1a4c005860706ca27142c58d89001100562d8856d000e17fc134862b0bde275c0fb85950bda) (ReplayFast.packedGroup 2 0x5000621743458005000623dc00080050065000e34480010d1a00f44334001800a0004088868900020014088868d000e00041568002800f00040028a668007001c06e88ae800300040028d7d0d12000600280a500020014004831310b90006004800d0d1a001c0078003048e0e2400880ef10ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289522 : (runProg 6 (evenMask 217) (s2289522,get4 s2289522 0) p2289522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h59 h60 h61 h64 h92 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have good : Claims4 f s2289522 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3970,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),Z1869,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1123 u94 94),(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨⟨(R Z515 u3 3),Z4145,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1353,Z2380,Z3386⟩,⟨(R u7 Z723 7),(R Z1600 u93 93),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1905,Z2808⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3208 u94 94) u125 125)⟩,⟨Z551,(R u92 Z1432 92),Z2409,Z3470⟩,⟨Z761,(R u92 Z1638 92),(R (R Z2641 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4008 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,(R u37 (R u7 Z1973 7) 37),Z2841⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1202,Z2260,Z3294⟩,⟨Z626,Z1510,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3524⟩,⟨Z780,Z1749,(R u60 (R u50 Z2658 50) 60),Z3922⟩⟩,⟨⟨⟨Z188,(R Z4027 u26 26),Z188,Z188⟩,(R u92 Z1011 92),Z2035,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1225,(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨Z689,Z1564,Z2482,Z3632⟩,⟨Z807,Z1822,(R (R Z2699 u114 114) u124 124),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z880 50),(R u37 Z1885 37),(R Z2777 u22 22)⟩,⟨⟨(R u71 Z328 71),(R Z4053 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,Z3413⟩,⟨(R u71 Z736 71),Z1606,Z2600,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,Z928,(R u101 Z1933 101),Z2815⟩,⟨⟨(R u71 Z370 71),Z4072,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R u92 Z1444 92) u124 124),Z2418,Z3475⟩,⟨Z768,(R Z1656 u94 94),(R Z2645 u123 123),Z3896⟩⟩,⟨⟨⟨Z157,(R Z4013 u22 22),Z157,Z157⟩,Z971,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨Z444,Z4106,Z444,Z444⟩,Z1209,(R Z2270 u124 124),Z3304⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1525 u22 22) u26 26),Z2463,Z3550⟩,⟨Z788,(R Z1763 u114 114),(R u60 (R u50 Z2662 50) 60),Z3932⟩⟩,⟨⟨⟨Z285,(R Z4033 u26 26),Z285,Z285⟩,Z1034,Z2054,Z2890⟩,⟨⟨Z490,Z4129,Z490,Z490⟩,Z1231,Z2362,Z3324⟩,⟨(R Z701 u94 94),Z1569,Z2486,Z3649⟩,⟨Z811,(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u101 Z1891 101),Z2793⟩,⟨⟨(R u7 Z339 7),(R Z4057 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),(R u122 Z2157 122),Z3158⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,(R (R Z1393 u89 89) u123 123),Z2392,Z3425⟩,⟨(R u71 Z745 71),Z1620,Z2613,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3999 u22 22) u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z940 u3 3),(R u101 Z1938 101),Z2829⟩,⟨⟨(R u1 Z392 1),Z4078,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1177,(R Z2221 u123 123),Z3257⟩,⟨(R u92 Z591 92),Z1450,Z2430,Z3496⟩,⟨Z772,Z1723,(R u60 (R u50 Z2649 50) 60),(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z161,(R (R Z4018 u26 26) u93 93),Z161,Z161⟩,(R (R Z992 u28 28) u148 148),Z2025,Z2863⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,Z1215,(R Z2275 u124 124),(R Z3311 u124 124)⟩,⟨Z664,Z1555,Z2471,Z3599⟩,⟨Z796,(R (R Z1788 u3 3) u33 33),Z2666,Z3940⟩⟩,⟨⟨⟨Z293,Z4038,Z293,Z293⟩,Z1050,Z2059,Z2895⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,(R u57 Z1253 57),Z2369,Z3351⟩,⟨Z705,Z1579,(R u57 (R u50 Z2497 50) 57),Z3665⟩,⟨(R u1 Z823 1),Z1854,(R u101 Z2729 101),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z914 u114 114),(R u101 Z1898 101),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z4063 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2185,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩,⟨Z545,(R u92 Z1425 92),Z2401,Z3445⟩,⟨(R u71 Z751 71),(R (R Z1630 u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z87,(R Z4004 u22 22),Z87,Z87⟩,Z948,Z1957,Z2834⟩,⟨⟨(R u1 Z401 1),Z4088,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1191,Z2253,(R Z3262 u123 123)⟩,⟨Z618,(R (R Z1472 u61 61) u157 157),Z2444,Z3506⟩,⟨Z776,(R u50 Z1728 50),Z2654,Z3914⟩⟩,⟨⟨⟨Z184,(R Z4023 u26 26),Z184,Z184⟩,(R u92 Z1001 92),Z2029,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z467,Z4116,Z467,Z467⟩,Z1221,(R (R (R Z2299 u46 46) u61 61) u173 173),(R Z3316 u124 124)⟩,⟨Z680,Z1559,Z2476,Z3604⟩,⟨Z800,Z1814,Z2683,(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4042,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1108,(R u57 Z2070 57),Z2908⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,(R u122 (R u92 Z1329 92) 122),Z2375,Z3375⟩,⟨(R u7 Z714 7),Z1588,(R u50 Z2548 50),Z3689⟩,⟨(R u1 Z830 1),Z1865,Z2753,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z859 u89 89) u113 113),Z1870,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R Z519 u3 3),Z4146,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1355,Z2381,Z3388⟩,⟨(R u7 Z725 7),(R Z1601 u93 93),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3701⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u37 Z1906 37),Z2810⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨Z557,(R u92 Z1434 92),Z2411,Z3471⟩,⟨Z762,(R u92 Z1639 92),(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨Z141,(R Z4009 u22 22),Z141,Z141⟩,Z966,(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4102,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1203 u22 22),Z2262,Z3298⟩,⟨Z629,Z1516,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨Z782,Z1751,(R u50 Z2659 50),Z3924⟩⟩,⟨⟨⟨Z190,(R Z4029 u26 26),Z190,Z190⟩,(R u92 Z1016 92),Z2049,Z2886⟩,⟨⟨Z483,Z4124,Z483,Z483⟩,Z1226,Z2356,Z3321⟩,⟨Z693,Z1565,Z2483,Z3644⟩,⟨Z808,Z1831,Z2700,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z885 u22 22) u26 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2781⟩,⟨⟨(R u71 Z330 71),(R Z4054 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2386,Z3415⟩,⟨(R u71 Z739 71),Z1608,Z2604,Z3755⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u101 Z1934 101),Z2817⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,(R u71 Z1172 71),(R Z2218 u105 105),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R u92 Z1445 92) u124 124),Z2420,Z3491⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R (R Z2646 u113 113) u123 123),Z3898⟩⟩,⟨⟨⟨Z158,(R Z4015 u22 22),Z158,Z158⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2858⟩,⟨⟨Z447,Z4107,Z447,Z447⟩,Z1210,(R Z2272 u124 124),Z3305⟩,⟨Z652,(R (R Z1526 u22 22) u26 26),Z2464,Z3551⟩,⟨Z791,Z1765,(R u50 Z2663 50),Z3936⟩⟩,⟨⟨⟨Z287,(R Z4034 u93 93),Z287,Z287⟩,Z1041,Z2055,Z2892⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,(R u57 Z1248 57),Z2365,Z3325⟩,⟨(R Z702 u94 94),Z1571,Z2487,Z3651⟩,⟨(R u1 Z814 1),(R (R Z1844 u44 44) u164 164),(R u37 Z2716 37),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3981 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u101 Z1892 101),Z2794⟩,⟨⟨(R u7 Z340 7),(R Z4058 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R Z2165 u105 105),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z540,Z4163,Z540,Z540⟩,(R u92 Z1421 92),Z2394,Z3427⟩,⟨(R u71 Z746 71),(R (R Z1627 u28 28) u160 160),(R (R Z2615 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4000 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z943 u3 3),(R u101 Z1939 101),Z2830⟩,⟨⟨(R u1 Z395 1),Z4080,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1182,(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u92 Z592 92),(R (R Z1469 u61 61) u157 157),Z2432,Z3500⟩,⟨Z773,(R u50 Z1724 50),(R u50 Z2650 50),Z3906⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4019 u26 26),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z994 u28 28) u148 148),Z2026,Z2866⟩,⟨⟨Z458,Z4113,Z458,Z458⟩,Z1217,Z2276,(R Z3312 u124 124)⟩,⟨(R (R Z674 u46 46) u142 142),Z1556,Z2472,Z3601⟩,⟨Z797,(R (R Z1791 u3 3) u33 33),(R u60 Z2667 60),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4039,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1053,Z2060,Z2904⟩,⟨⟨Z497,Z4135,Z497,Z497⟩,(R u57 Z1254 57),Z2370,Z3352⟩,⟨(R u7 Z707 7),Z1584,(R u57 Z2499 57),Z3666⟩,⟨(R u1 Z825 1),Z1857,(R u101 Z2736 101),(R Z3962 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u101 Z1899 101),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z344 7),(R Z4064 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2188,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z546,(R u92 Z1426 92),Z2404,Z3446⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4005 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,Z1958,Z2836⟩,⟨⟨(R u1 Z402 1),Z4090,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1199,Z2254,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z620 u5 5),(R (R Z1473 u61 61) u157 157),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3517⟩,⟨Z777,(R u50 Z1729 50),(R u60 Z2655 60),Z3916⟩⟩,⟨⟨⟨Z185,(R Z4024 u26 26),Z185,Z185⟩,(R u92 Z1004 92),Z2031,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,Z1222,(R u101 Z2304 101),Z3317⟩,⟨Z682,Z1560,Z2477,Z3609⟩,⟨Z802,Z1817,Z2692,Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4043,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1114,(R u57 Z2074 57),Z2909⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,(R u122 (R u92 Z1330 92) 122),Z2376,Z3382⟩,⟨(R u7 Z716 7),Z1589,(R u50 Z2551 50),Z3690⟩,⟨(R Z833 u145 145),Z1866,(R u50 Z2754 50),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3972,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R u37 Z1875 37),Z2767⟩,⟨⟨(R u71 Z321 71),(R Z4050 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),Z2126,(R u57 Z2928 57)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,Z1358,Z2382,Z3390⟩,⟨(R Z728 u143 143),(R Z1602 u93 93),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3991,(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,(R u37 Z1908 37),Z2811⟩,⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),Z2201,Z3231⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u92 Z1437 92),Z2414,Z3472⟩,⟨Z764,(R u92 Z1650 92),(R Z2643 u113 113),Z3866⟩⟩,⟨⟨⟨Z155,(R Z4010 u22 22),Z155,Z155⟩,Z967,(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,(R Z1205 u22 22),Z2264,Z3299⟩,⟨Z632,(R (R Z1521 u22 22) u26 26),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3545⟩,⟨Z785,(R Z1759 u114 114),(R u50 Z2660 50),Z3926⟩⟩,⟨⟨⟨Z247,(R Z4030 u26 26),Z247,Z247⟩,Z1019,Z2051,Z2887⟩,⟨⟨Z485,Z4125,Z485,Z485⟩,Z1227,Z2358,Z3322⟩,⟨Z696,Z1566,Z2484,Z3645⟩,⟨Z809,(R (R Z1839 u44 44) u164 164),(R u37 Z2703 37),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R u101 Z1889 101),Z2783⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4055 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),(R (R (R Z2142 u46 46) u58 58) u170 170),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,Z3417⟩,⟨(R u71 Z740 71),Z1609,Z2606,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u101 Z1936 101),Z2821⟩,⟨⟨Z387,Z4075,Z387,Z387⟩,(R u71 Z1174 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u92 Z582 92),(R (R u92 Z1446 92) u124 124),Z2424,Z3493⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),Z2647,Z3900⟩⟩,⟨⟨⟨Z159,(R Z4016 u22 22),Z159,Z159⟩,Z976,Z2011,Z2859⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,Z1212,(R Z2273 u124 124),Z3306⟩,⟨Z653,Z1553,Z2465,Z3560⟩,⟨Z794,Z1773,(R u60 Z2664 60),Z3938⟩⟩,⟨⟨⟨Z288,Z4035,Z288,Z288⟩,(R (R Z1046 u5 5) u22 22),Z2056,Z2893⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,(R u57 Z1250 57),Z2366,Z3327⟩,⟨(R Z703 u94 94),Z1572,(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨(R u1 Z817 1),Z1852,(R u37 Z2719 37),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,(R u101 Z1895 101),Z2795⟩,⟨⟨(R u7 Z341 7),(R Z4060 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),Z2170,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,(R u92 Z1422 92),Z2395,Z3430⟩,⟨(R u71 Z748 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4001 u22 22) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u101 Z1940 101),Z2832⟩,⟨⟨(R u1 Z396 1),Z4083,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1187,Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨Z594,(R (R Z1470 u61 61) u157 157),Z2434,Z3501⟩,⟨Z774,(R u50 Z1726 50),(R u50 Z2651 50),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4021 u26 26),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z995 u28 28) u148 148),Z2027,Z2869⟩,⟨⟨(R Z461 u26 26),Z4114,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1219,(R u37 Z2287 37),(R Z3313 u124 124)⟩,⟨(R (R Z676 u46 46) u142 142),Z1557,Z2473,Z3602⟩,⟨Z798,Z1799,Z2679,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,Z2061,Z2906⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,(R Z1256 u26 26),Z2371,Z3353⟩,⟨(R u7 Z710 7),Z1585,(R u57 Z2503 57),Z3668⟩,⟨(R u1 Z827 1),Z1858,(R u101 Z2742 101),Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,Z918,(R u101 Z1901 101),Z2806⟩,⟨⟨(R Z360 u136 136),Z4066,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1149 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u122 Z3196 122)⟩,⟨Z547,(R u92 Z1428 92),Z2406,Z3449⟩,⟨Z758,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨(R Z410 u137 137),Z4094,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1200,Z2256,Z3292⟩,⟨(R Z621 u5 5),Z1503,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3519⟩,⟨Z778,(R u50 Z1732 50),(R u60 Z2656 60),Z3919⟩⟩,⟨⟨⟨Z186,(R Z4025 u26 26),Z186,Z186⟩,(R u92 Z1005 92),Z2033,(R Z2882 u184 184)⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1223,(R u101 Z2311 101),Z3318⟩,⟨Z683,Z1562,Z2479,Z3610⟩,⟨Z803,Z1818,(R (R Z2695 u114 114) u124 124),Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4045,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1118,(R u57 Z2076 57),Z2910⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1341,Z2377,Z3384⟩,⟨(R u7 Z720 7),Z1597,(R u50 Z2560 50),Z3691⟩,⟨(R u65 Z840 65),Z1867,Z2755,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3973,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u50 Z868 50),(R u37 Z1876 37),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z327 71),(R Z4052 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z526,Z4149,Z526,Z526⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3412⟩,⟨(R u71 Z733 71),(R Z1605 u93 93),Z2594,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,(R u37 Z1911 37),Z2813⟩,⟨⟨(R u71 Z369 71),Z4071,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),Z2214,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u92 Z1442 92) u124 124),Z2415,Z3473⟩,⟨Z765,(R u92 Z1651 92),(R (R Z2644 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨Z156,(R Z4012 u22 22),Z156,Z156⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z441,Z4105,Z441,Z441⟩,(R Z1206 u22 22),Z2267,Z3300⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1522 u22 22) u26 26),Z2462,Z3546⟩,⟨Z787,(R Z1761 u114 114),(R u60 (R u50 Z2661 50) 60),Z3930⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4032 u26 26),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1023,Z2053,Z2888⟩,⟨⟨Z489,Z4128,Z489,Z489⟩,Z1228,Z2359,Z3323⟩,⟨(R Z699 u94 94),Z1568,Z2485,Z3647⟩,⟨Z810,(R (R Z1842 u44 44) u164 164),(R u37 Z2710 37),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R u101 Z1890 101),Z2788⟩,⟨⟨Z334,(R Z4056 u93 93),Z334,Z334⟩,(R u7 Z1135 7),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩,⟨⟨Z535,Z4160,Z535,Z535⟩,(R u92 Z1373 92),Z2389,Z3424⟩,⟨(R u71 Z742 71),Z1614,Z2607,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u3 3),(R u101 Z1937 101),Z2824⟩,⟨⟨(R u1 Z389 1),Z4077,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),Z3247⟩,⟨(R u92 Z588 92),Z1448,Z2427,Z3495⟩,⟨Z771,Z1712,(R u50 Z2648 50),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z4017 u26 26),Z160,Z160⟩,Z982,Z2022,Z2862⟩,⟨⟨Z453,Z4110,Z453,Z453⟩,Z1213,(R Z2274 u124 124),Z3310⟩,⟨Z655,Z1554,Z2470,Z3598⟩,⟨Z795,(R (R Z1787 u3 3) u33 33),(R u60 Z2665 60),Z3939⟩⟩,⟨⟨⟨Z290,Z4037,Z290,Z290⟩,(R (R Z1047 u5 5) u22 22),Z2057,Z2894⟩,⟨⟨Z494,Z4132,Z494,Z494⟩,(R u57 Z1251 57),Z2368,Z3328⟩,⟨(R Z704 u94 94),Z1577,(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨(R u1 Z821 1),Z1853,(R (R Z2722 u61 61) u181 181),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3983 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u101 Z1896 101),Z2799⟩,⟨⟨(R u7 Z342 7),(R Z4061 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2181,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,(R u92 Z1423 92),Z2398,Z3443⟩,⟨(R u71 Z749 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R u101 Z1941 101),Z2833⟩,⟨⟨(R u1 Z398 1),Z4086,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1189,Z2251,(R (R Z3260 u123 123) u125 125)⟩,⟨Z599,(R (R Z1471 u61 61) u157 157),Z2435,Z3505⟩,⟨Z775,Z1727,(R u60 Z2652 60),Z3910⟩⟩,⟨⟨⟨Z182,(R Z4022 u26 26),Z182,Z182⟩,(R (R Z996 u28 28) u148 148),Z2028,Z2875⟩,⟨⟨(R Z465 u26 26),Z4115,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1220,(R u37 Z2291 37),(R Z3315 u124 124)⟩,⟨(R (R Z677 u46 46) u142 142),Z1558,Z2475,Z3603⟩,⟨Z799,Z1813,Z2680,Z3943⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4041,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2067 57),Z2907⟩,⟨⟨Z500,Z4138,Z500,Z500⟩,(R u92 Z1328 92),Z2373,Z3359⟩,⟨(R u7 Z713 7),Z1586,(R u50 Z2547 50),Z3670⟩,⟨(R u1 Z828 1),Z1861,(R (R Z2748 u113 113) u125 125),(R Z3964 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R u101 (R Z1904 u69 69) 101),Z2807⟩,⟨⟨(R u71 Z362 71),Z4067,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u122 Z3201 122)⟩,⟨Z548,(R u92 Z1431 92),Z2408,Z3469⟩,⟨Z759,(R u92 Z1637 92),Z2639,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨(R u65 Z418 65),Z4096,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1201,Z2258,Z3293⟩,⟨(R Z625 u5 5),Z1504,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3521⟩,⟨Z779,(R Z1734 u33 33),Z2657,Z3920⟩⟩,⟨⟨⟨Z187,(R Z4026 u26 26),Z187,Z187⟩,(R u92 Z1010 92),Z2034,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1224,(R u101 Z2317 101),Z3319⟩,⟨Z687,Z1563,Z2480,Z3613⟩,⟨Z804,Z1819,(R (R Z2697 u114 114) u124 124),Z3948⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4046,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1121,(R u57 Z2080 57),Z2911⟩,⟨⟨(R Z514 u3 3),Z4143,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1352,Z2378,Z3385⟩,⟨(R u7 Z722 7),Z1598,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3694⟩,⟨(R u65 Z843 65),Z1868,(R u50 Z2758 50),Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289522 ok2289522)
