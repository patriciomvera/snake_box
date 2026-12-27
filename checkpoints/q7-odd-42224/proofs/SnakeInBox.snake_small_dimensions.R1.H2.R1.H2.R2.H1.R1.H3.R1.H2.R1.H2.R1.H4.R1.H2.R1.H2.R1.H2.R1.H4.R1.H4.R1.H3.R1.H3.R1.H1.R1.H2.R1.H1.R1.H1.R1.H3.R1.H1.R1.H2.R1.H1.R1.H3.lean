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
private def s2289522 : Store4 := (node (node (node (node (node (lf 155653) (lf 22542605918217) (lf 123709622493385) (lf 3178801)) (node (lf 11879456909) (lf 106114751783081) (lf 843875) (lf 1966192)) (node (lf 18143619768329) (lf 8523341855) (lf 8389501035) (lf 18143619768329)) (node (lf 53330676293661) (lf 1794253) (lf 8523595838) (lf 53330676293661))) (node (node (lf 11074117765) (lf 128105521160329) (lf 8389353557) (lf 3260747)) (node (lf 3025491222364862709779) (lf 417827) (lf 495453140528414790) (lf 138551887888456)) (node (lf 1269787) (lf 35738289143856) (lf 69826572574823) (lf 1269787)) (node (lf 123705863938201) (lf 53331750363153) (lf 141304224555201) (lf 123705863938201))) (node (node (lf 92918464454789) (lf 129754184581260) (lf 69825498701915) (lf 3342687)) (node (lf 117108257235091) (lf 106115288719529) (lf 62129454243913) (lf 117108257235091)) (node (lf 86321998758028) (lf 5704851525) (lf 1080995317913796782) (lf 86321998758028)) (node (lf 11208532131) (lf 1080987069898653840) (lf 3178765) (lf 11208532131))) (node (node (lf 385041) (lf 16040583343) (lf 1008928926708973726) (lf 109961632350236)) (node (lf 10256777031044749778962) (lf 68723839311901) (lf 128108608430249) (lf 10256777031044749778962)) (node (lf 10671579287) (lf 15436677319) (lf 9445818464107209818288) (lf 10671579287)) (node (lf 56628540153895) (lf 51682885648454) (lf 3277083) (lf 56628540153895)))) (node (node (node (lf 1335429) (lf 468396903785332744) (lf 1008925627905638600) (lf 3350935)) (node (lf 14027071633) (lf 11879653521) (lf 6913024035) (lf 117659958689846)) (node (lf 17593863929864) (lf 106115691372703) (lf 8389501005) (lf 17593863929864)) (node (lf 53330676293649) (lf 7315529805) (lf 140754603065534) (lf 53330676293649))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 8389402709) (lf 3211601)) (node (lf 84672462880915) (lf 34638307581975) (lf 130857454854342) (lf 126458199326806)) (node (lf 120407194837147) (lf 106115691389089) (lf 69826438291503) (lf 120407194837147)) (node (lf 106113677861009) (lf 12396716465226405969936) (lf 3162371) (lf 106113677861009))) (node (node (lf 110511187435657) (lf 4228259887) (lf 69825364451415) (lf 3309935)) (node (lf 117108257235077) (lf 101717040758936) (lf 57731273269289) (lf 117108257235077)) (node (lf 4228128799) (lf 11953868503918762827780) (lf 62129856913457) (lf 4228128799)) (node (lf 1351717) (lf 6107619411) (lf 3260687) (lf 1351717))) (node (node (lf 1433745) (lf 62125695688745) (lf 6510338129) (lf 1376296)) (node (lf 100615985504407) (lf 4362592303) (lf 1925227) (lf 100615985504407)) (node (lf 14966579351) (lf 468418346611163204) (lf 811059) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 122610110881991) (lf 3326241) (lf 10847144907794660253730)))) (node (node (node (lf 4630585349) (lf 92919941079177) (lf 1008925627771322520) (lf 3260741)) (node (lf 1543675923) (lf 16174686353) (lf 6644342821) (lf 117660629778496)) (node (lf 119309428007061) (lf 140200551833775) (lf 139104396091597) (lf 119309428007061)) (node (lf 88521357631641) (lf 14027432077) (lf 141304359002353) (lf 88521357631641))) (node (node (lf 40134925950981) (lf 11745452195) (lf 8389304397) (lf 3277139)) (node (lf 46731190509587) (lf 34088551759894) (lf 1071984270166769830) (lf 139653010145376)) (node (lf 2214830107) (lf 869299194036617376) (lf 140203907735787) (lf 2214830107)) (node (lf 7084274890716363292816) (lf 132505178579089) (lf 3252619) (lf 7084274890716363292816))) (node (node (lf 1155085) (lf 7449468967) (lf 12913288357382577635358) (lf 85772107743256)) (node (lf 17044108140563) (lf 4228276267) (lf 860233) (lf 17044108140563)) (node (lf 4228112407) (lf 116561924366468) (lf 508967238281003056) (lf 4228112407)) (node (lf 11342749859) (lf 5704933445) (lf 3227925) (lf 11342749859))) (node (node (lf 2214731785) (lf 62125695639569) (lf 53332622835744) (lf 117659019165736)) (node (lf 118209782145171) (lf 35738356211743) (lf 7449960491) (lf 118209782145171)) (node (lf 35736342749213) (lf 128107668906183) (lf 2064596) (lf 35736342749213)) (node (lf 100617059377319) (lf 118761685827734) (lf 3211559) (lf 100617059377319)))) (node (node (node (lf 10000343173) (lf 101716168335497) (lf 14967070875) (lf 3342663)) (node (lf 1812127763) (lf 132504104607889) (lf 57181181870116) (lf 139650862661696)) (node (lf 7969822190145161576596) (lf 1581121) (lf 1957999) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 1712209) (lf 141304358904001) (lf 123705863954585))) (node (node (lf 40134926082057) (lf 96768433094796) (lf 12839366270349736509468) (lf 3211615)) (node (lf 46731190509573) (lf 104465954168982) (lf 860263) (lf 139654889193596)) (node (lf 86322065875085) (lf 9445602264933327044768) (lf 140203773485287) (lf 86322065875085)) (node (lf 2885984291) (lf 132506252353681) (lf 3350935) (lf 2885984291))) (node (node (lf 112710479126669) (lf 11745452199) (lf 140202833862815) (lf 109961363914776)) (node (lf 47832447000599) (lf 34088216248346) (lf 62129453998121) (lf 47832447000599)) (node (lf 10805829787) (lf 179227241021511) (lf 132507192107217) (lf 10805829787)) (node (lf 30239321546787) (lf 46734747664404) (lf 3277079) (lf 30239321546787))) (node (node (lf 5436088337) (lf 11216124835161333678096) (lf 1153045214564909216) (lf 1736788)) (node (lf 963870386419851410) (lf 4228309039) (lf 130857723322538) (lf 963870386419851410)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 17181941996) (lf 18143888220177)) (node (lf 127005875364007) (lf 119311441764505) (lf 3162411) (lf 127005875364007))))) (node (node (node (node (lf 286725) (lf 26940786663433) (lf 123709622493337) (lf 3309873)) (node (lf 14026940557) (lf 132503030849705) (lf 876643) (lf 2064508)) (node (lf 17593863946260) (lf 69823216672815) (lf 8389533805) (lf 17593863946260)) (node (lf 35736342700049) (lf 1925339) (lf 69826371108926) (lf 35736342700049))) (node (node (lf 13221601413) (lf 6789194545579406164104) (lf 6107602973) (lf 3293515)) (node (lf 10134659219) (lf 417811) (lf 495453140528414758) (lf 131955623329876)) (node (lf 1946378259) (lf 35738289143840) (lf 62129856897071) (lf 1946378259)) (node (lf 106113677893777) (lf 62127843385361) (lf 141303419248833) (lf 106113677893777))) (node (node (lf 92919001325701) (lf 1433647) (lf 69825498701911) (lf 3178861)) (node (lf 117108525670547) (lf 106115288719513) (lf 62129454243881) (lf 117108525670547)) (node (lf 87971467526284) (lf 4899512325) (lf 1974385) (lf 87971467526284)) (node (lf 11476967587) (lf 5839167571) (lf 3162383) (lf 11476967587))) (node (node (lf 385055) (lf 8781505959783715651750) (lf 1144037465621479582) (lf 117658213859356)) (node (lf 10256777044239291965458) (lf 1423205656265465884) (lf 132506789159081) (lf 10256777044239291965458)) (node (lf 12819095707) (lf 15436792007) (lf 9445818464106941382832) (lf 12819095707)) (node (lf 56628540137507) (lf 51682885648406) (lf 3326235) (lf 56628540137507)))) (node (node (node (lf 1335443) (lf 468400752277372936) (lf 1008925627905638552) (lf 3178821)) (node (lf 14027202705) (lf 16174686377) (lf 7181459491) (lf 126456051843126)) (node (lf 84122774184073) (lf 140200686117047) (lf 13429788193594314408012) (lf 84122774184073)) (node (lf 87045020344130017658339344) (lf 630853) (lf 140754602934462) (lf 87045020344130017658339344))) (node (node (lf 1122313) (lf 1400875) (lf 6510256157) (lf 3244369)) (node (lf 1220629) (lf 34088551858214) (lf 130857454854310) (lf 131955757547606)) (node (lf 120407060603027) (lf 141300197744825) (lf 13503521126143666995246) (lf 120407060603027)) (node (lf 123705863905425) (lf 12396716473473078755344) (lf 3187075) (lf 123705863905425))) (node (node (lf 110512261177481) (lf 7449485359) (lf 69825364418591) (lf 3252619)) (node (lf 117108525670533) (lf 105565532782744) (lf 925801) (lf 117108525670533)) (node (lf 6375612447) (lf 117111747322053) (lf 62129856716849) (lf 6375612447)) (node (lf 2751766563) (lf 5839151123) (lf 3293455) (lf 2751766563))) (node (node (lf 1433759) (lf 62126769446959) (lf 6510338081) (lf 100066832859176)) (node (lf 118208171548823) (lf 4362592287) (lf 7449976939) (lf 118208171548823)) (node (lf 14966841503) (lf 468414498119122952) (lf 679987) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 122060287959238) (lf 3178789) (lf 10847144912193109418018)))) (node (node (node (lf 2483200005) (lf 128104447402149) (lf 1794139) (lf 3342661)) (node (lf 1812111379) (lf 106114751733905) (lf 7315431461) (lf 123158187999296)) (node (lf 119309428072601) (lf 140200551833759) (lf 16980517101) (lf 119309428072601)) (node (lf 106113677910173) (lf 13758931085) (lf 141304359002337) (lf 106113677910173))) (node (node (lf 22541666230281) (lf 15772016811) (lf 5704884253) (lf 3342675)) (node (lf 15944596496389) (lf 105015642742935) (lf 130857387475110) (lf 131956831289446)) (node (lf 1946378261) (lf 1153027620231119024) (lf 140203907735783) (lf 1946378261)) (node (lf 8265006124671624741008) (lf 132506252353737) (lf 3285391) (lf 8265006124671624741008))) (node (node (lf 1207006483456303108) (lf 7449600047) (lf 123710025195735) (lf 92369177608216)) (node (lf 30238247673875) (lf 34088887402538) (lf 860201) (lf 30238247673875)) (node (lf 6375596055) (lf 1630279) (lf 4169459615997977296944) (lf 6375596055)) (node (lf 11342749829) (lf 5704933397) (lf 3277077) (lf 11342749829))) (node (node (lf 3288473609) (lf 62126769446929) (lf 123710025113761) (lf 1490998)) (node (lf 118209782210711) (lf 69823350956087) (lf 495455339820105770) (lf 118209782210711)) (node (lf 35736342749209) (lf 114912455598217) (lf 2072701) (lf 35736342749209)) (node (lf 127005338443943) (lf 122060220711062) (lf 3227943) (lf 127005338443943)))) (node (node (node (lf 11074084997) (lf 128105521160359) (lf 14899962010) (lf 3162443)) (node (lf 3422740499) (lf 450611) (lf 59380607778852) (lf 116561655005256)) (node (lf 7969822186296669536392) (lf 35738356260913) (lf 62129856929895) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 53331750395977) (lf 141304358772929) (lf 123708011454623))) (node (node (lf 9740205143287027277828) (lf 129754184630436) (lf 12839492374438240419868) (lf 3244383)) (node (lf 10182981046450943836164) (lf 101167352037526) (lf 7047274569) (lf 10182981046450943836164)) (node (lf 720662262378037388) (lf 1153027619828400288) (lf 131407411994799) (lf 720662262378037388)) (node (lf 3422855203) (lf 1080987069898653896) (lf 3178761) (lf 3422855203))) (node (node (lf 10537246853) (lf 16040452267) (lf 140202699612375) (lf 116558433779736)) (node (lf 47832446984211) (lf 4362575901) (lf 7047028777) (lf 47832446984211)) (node (lf 10805829783) (lf 179227241136199) (lf 141303419314385) (lf 10805829783)) (node (lf 56627600613411) (lf 118761551593620) (lf 3326231) (lf 56627600613411))) (node (node (lf 5436219409) (lf 11879702697) (lf 1153045214564843680) (lf 1753174)) (node (lf 1253401) (lf 4228309023) (lf 1941613) (lf 1253401)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 2089087) (lf 35736342732825)) (node (lf 1035927981531652258) (lf 123709622509769) (lf 3195179) (lf 1035927981531652258))))) (node (node (node (node (lf 286739) (lf 26940786647049) (lf 119311307448473) (lf 3326257)) (node (lf 14026940553) (lf 132504104607919) (lf 811043) (lf 2080894)) (node (lf 13745371906056) (lf 69823216672799) (lf 7584194637) (lf 13745371906056)) (node (lf 53328528744465) (lf 15705260236) (lf 140203773386943) (lf 53328528744465))) (node (node (lf 11074183301) (lf 8560118009301034123428) (lf 8389353501) (lf 3342667)) (node (lf 10403094675) (lf 1499191) (lf 468430992672604198) (lf 138552693194836)) (node (lf 10404368998033204142098) (lf 35738289045536) (lf 69826572574767) (lf 10404368998033204142098)) (node (lf 123705863938193) (lf 62128917192721) (lf 1157564759124345056) (lf 123705863938193))) (node (node (lf 110511187370117) (lf 3288719403) (lf 53332690001951) (lf 3211631)) (node (lf 86321931657349) (lf 101717107875993) (lf 7047274569) (lf 86321931657349)) (node (lf 2214846491) (lf 5704884293) (lf 62129856946257) (lf 2214846491)) (node (lf 11476983971) (lf 6107603027) (lf 3211535) (lf 11476983971))) (node (node (lf 148437157003280) (lf 1450033) (lf 1144036915530088606) (lf 131951865233436)) (node (lf 100615582834835) (lf 1564735) (lf 131957033582792) (lf 100615582834835)) (node (lf 14966579355) (lf 1646665) (lf 9445818463007429755056) (lf 14966579355)) (node (lf 56628540203047) (lf 47834259308566) (lf 3178785) (lf 56628540203047)))) (node (node (node (lf 10872832132) (lf 468400752277356552) (lf 977398781112287384) (lf 3195205)) (node (lf 7674638256168252833928) (lf 12953460881) (lf 7315677253) (lf 131953610063926)) (node (lf 88520954929289) (lf 140200686117039) (lf 16175177963) (lf 88520954929289)) (node (lf 87046200935750735069642768) (lf 893005) (lf 1153061708313116862) (lf 87046200935750735069642768))) (node (node (lf 22541666164741) (lf 7181000739) (lf 8389402701) (lf 3342673)) (node (lf 15944596496403) (lf 34088551858198) (lf 1071984270166769830) (lf 138552827412566)) (node (lf 119857371898002) (lf 141300197744817) (lf 13503584177088541573166) (lf 119857371898002)) (node (lf 123708011454617) (lf 123709085556937) (lf 3195139) (lf 123708011454617))) (node (node (lf 110512261243017) (lf 7449468971) (lf 12913153249393756520478) (lf 3187075)) (node (lf 954846693886673028) (lf 4228358195) (lf 7584161865) (lf 954846693886673028)) (node (lf 2080595991) (lf 117111478853765) (lf 62129722499121) (lf 2080595991)) (node (lf 2751766533) (lf 12470404365078758055954) (lf 3326223) (lf 2751766533))) (node (node (lf 11678236816) (lf 35737416572945) (lf 53332689952801) (lf 109962437656616)) (node (lf 118209782161559) (lf 8523358271) (lf 7315742763) (lf 118209782161559)) (node (lf 1318945) (lf 468418346611163144) (lf 6577340466) (lf 1318945)) (node (lf 100616656707747) (lf 999917878962077846) (lf 3309861) (lf 100616656707747)))) (node (node (node (lf 4630683653) (lf 101716705222823) (lf 778331) (lf 3211591)) (node (lf 3422724115) (lf 132504104607913) (lf 59380608024644) (lf 131954281152576)) (node (lf 6789122479188201341064) (lf 864796144030826654) (lf 16175177933) (lf 6789122479188201341064)) (node (lf 123705863954589) (lf 15906480269) (lf 141304359002305) (lf 123705863954589))) (node (node (lf 40133852274697) (lf 128654538793122) (lf 8389304349) (lf 3178845)) (node (lf 46731190542357) (lf 855785096552431766) (lf 1908841) (lf 138554572243056)) (node (lf 2214830101) (lf 1153027620231119008) (lf 132507192058031) (lf 2214830101)) (node (lf 1335331) (lf 123709085524113) (lf 3293443) (lf 1335331))) (node (node (lf 9731940485) (lf 12819243183) (lf 140202833862875) (lf 1245208)) (node (lf 47830433718291) (lf 34088887402522) (lf 7584161865) (lf 47830433718291)) (node (lf 6375858207) (lf 56630687899719) (lf 508967238012370992) (lf 6375858207)) (node (lf 1368103) (lf 46734814781461) (lf 3211543) (lf 1368103))) (node (node (lf 5435957257) (lf 11215908654132681310224) (lf 1153045214564909264) (lf 1572928)) (node (lf 819742003801809042) (lf 69823350956079) (lf 16040960235) (lf 819742003801809042)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 8389500989) (lf 53328528793625)) (node (lf 127005875314855) (lf 123709622509781) (lf 3309863) (lf 127005875314855)))) (node (node (node (lf 13221568645) (lf 97318121808009) (lf 6510305365) (lf 3195211)) (node (lf 5570224147) (lf 3691405347) (lf 1892455) (lf 117661166649416)) (node (lf 7969822190145161576584) (lf 35738356260897) (lf 69826572574827) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 62128917192781) (lf 141304224686305) (lf 88521223381137))) (node (node (lf 9740205152083120300036) (lf 129754184630412) (lf 1826911) (lf 3277151)) (node (lf 10182981046451145187332) (lf 855785096552431766) (lf 7047274537) (lf 10182981046451145187332)) (node (lf 87971467575444) (lf 1613893) (lf 140203773485231) (lf 87971467575444)) (node (lf 6644080675) (lf 1008921229187940496) (lf 3211529) (lf 6644080675))) (node (node (lf 13758603405) (lf 12819226791) (lf 140202699612319) (lf 139648178307096)) (node (lf 47832447049751) (lf 8389140541) (lf 132506789404873) (lf 47832447049751)) (node (lf 12819112095) (lf 127008023060679) (lf 132506789224625) (lf 12819112095)) (node (lf 30239724216359) (lf 1761367) (lf 3195163) (lf 30239724216359))) (node (node (lf 2951695242168969035784) (lf 12953460911) (lf 9445746397715736690848) (lf 1835104)) (node (lf 18143619768341) (lf 8523341879) (lf 7584194667) (lf 18143619768341)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 8523726942) (lf 53328528777241)) (node (lf 1384489) (lf 123709622509721) (lf 3309867) (lf 1384489))))) (node (node (node (node (lf 141839281831940) (lf 468400752277372964) (lf 123709622395033) (lf 3178813)) (node (lf 11879587985) (lf 12953460905) (lf 7181492323) (lf 116560447045686)) (node (lf 17593863946248) (lf 106115691372719) (lf 68727060930637) (lf 17593863946248)) (node (lf 53330676293657) (lf 663629) (lf 140754603065566) (lf 53330676293657))) (node (node (lf 13221666949) (lf 8560118009301034123400) (lf 6510256205) (lf 3178833)) (node (lf 10403111059) (lf 30239992635415) (lf 495453140528185382) (lf 139652204838996)) (node (lf 87421711769747) (lf 35738154827808) (lf 69826438324327) (lf 87421711769747)) (node (lf 123708011454621) (lf 12396644407632368042000) (lf 1157564758318907584) (lf 123708011454621))) (node (node (lf 92919001391241) (lf 3288719399) (lf 69825498701855) (lf 3285391)) (node (lf 117108525703317) (lf 106115288604825) (lf 7047274537) (lf 117108525703317)) (node (lf 2214846487) (lf 5704818693) (lf 62129856946225) (lf 2214846487)) (node (lf 93469629776035) (lf 5704933395) (lf 3244303) (lf 93469629776035))) (node (node (lf 1302673) (lf 35737416622121) (lf 1843297) (lf 139648446742556)) (node (lf 118207768879251) (lf 4362592311) (lf 131957033337000) (lf 118207768879251)) (node (lf 12819095703) (lf 40136939708425) (lf 811091) (lf 12819095703)) (node (lf 10846928735012546469922) (lf 51682885550102) (lf 3211553) (lf 10846928735012546469922)))) (node (node (node (lf 2483101701) (lf 97318121824421) (lf 1008925627905540248) (lf 3227973)) (node (lf 1204243) (lf 16174817457) (lf 7315677221) (lf 116561118134336)) (node (lf 119307817394327) (lf 140200686117023) (lf 16980484331) (lf 119307817394327)) (node (lf 87046201075363972919820304) (lf 15906513101) (lf 140203706269886) (lf 87046201075363972919820304))) (node (node (lf 40133852209157) (lf 1342130966160039970) (lf 8389402653) (lf 3227987)) (node (lf 46730922074131) (lf 30239925518358) (lf 127558852591782) (lf 139652339056726)) (node (lf 1286173) (lf 141300197744801) (lf 13503584176538450182190) (lf 1286173)) (node (lf 123708011454609) (lf 132506252353741) (lf 3227907) (lf 123708011454609))) (node (node (lf 900812294115631236) (lf 4228243495) (lf 12913288357932669026334) (lf 3219847)) (node (lf 1237015) (lf 4228358187) (lf 7584161833) (lf 1237015)) (node (lf 6375596059) (lf 112163609419908) (lf 508967238281003088) (lf 6375596059)) (node (lf 1315073083908046852) (lf 1744981) (lf 3195157) (lf 1315073083908046852))) (node (node (lf 1187857) (lf 62126769446953) (lf 6510223393) (lf 116559507521576)) (node (lf 100615985488019) (lf 35738356211759) (lf 7449960547) (lf 100615985488019)) (node (lf 18144022470681) (lf 468418346611146760) (lf 2072789) (lf 18144022470681)) (node (lf 127004935774371) (lf 122060287959190) (lf 3326245) (lf 127004935774371)))) (node (node (node (lf 4630814725) (lf 97318121824393) (lf 745499) (lf 3227975)) (node (lf 5570207763) (lf 132503030800529) (lf 59380608024612) (lf 138551351017536)) (node (lf 7969714099905612644488) (lf 1144019871287591070) (lf 16980484301) (lf 7969714099905612644488)) (node (lf 106113677910169) (lf 1062963875027648652) (lf 141304358904033) (lf 106113677910169))) (node (node (lf 40134926016521) (lf 15906250893) (lf 8389238813) (lf 3277149)) (node (lf 46730922074117) (lf 104465954168998) (lf 7584161895) (lf 139654083887216)) (node (lf 4093878293) (lf 1153027620231053472) (lf 140203907735727) (lf 4093878293)) (node (lf 2617548835) (lf 132505178546321) (lf 3326211) (lf 2617548835))) (node (node (lf 10537279629) (lf 16040468655) (lf 140202833862871) (lf 105563317338136)) (node (lf 30238650343447) (lf 32988704620570) (lf 7584161833) (lf 30238650343447)) (node (lf 3468267126628559306774) (lf 179226167279687) (lf 508966138500743216) (lf 3468267126628559306774)) (node (lf 25841275035683) (lf 5704818709) (lf 3227927) (lf 25841275035683))) (node (node (lf 3288604689) (lf 11216124826914795094032) (lf 1013431976446263456) (lf 1638472)) (node (lf 963857191877664914) (lf 69823350956063) (lf 16040943787) (lf 963857191877664914)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 8389492796) (lf 53330676293663)) (node (lf 127005875298467) (lf 119311441764553) (lf 3326247) (lf 127005875298467)))) (node (node (node (lf 10000375941) (lf 128105521160357) (lf 8389402715) (lf 3244363)) (node (lf 5570256915) (lf 3691405331) (lf 61029808365639) (lf 131954818023496)) (node (lf 7969822190145161560200) (lf 35738221944865) (lf 62129856929839) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 62128917192777) (lf 141304224686273) (lf 106113677893785))) (node (node (lf 84122371432581) (lf 129753781928076) (lf 53332690034775) (lf 3318163)) (node (lf 86321931657363) (lf 104465886920854) (lf 7584161895) (lf 86321931657363)) (node (lf 87971467575436) (lf 5167980613) (lf 140203773452463) (lf 87971467575436)) (node (lf 2886000675) (lf 1080978823225868432) (lf 3326217) (lf 2886000675))) (node (node (lf 918820095555379332) (lf 16040452263) (lf 140202699579551) (lf 1277980)) (node (lf 10256632915856673923090) (lf 8389107741) (lf 132506789404841) (lf 10256632915856673923090)) (node (lf 14966595743) (lf 14362935495) (lf 9445818464107210014896) (lf 14966595743)) (node (lf 56628003282983) (lf 52232641470535) (lf 3244315) (lf 56628003282983))) (node (node (lf 10805715085) (lf 16174686383) (lf 1153045214162190496) (lf 1884262)) (node (lf 13745439023113) (lf 8523341871) (lf 68727060930667) (lf 13745439023113)) (node (lf 35736342732817) (lf 181426532859980) (lf 8523726910) (lf 35736342732817)) (node (lf 26940786663461) (lf 119311441666201) (lf 3326251) (lf 26940786663461))))))
set_option maxRecDepth 524288 in
private def p2289522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd418487749013075406782be900f0bb438c480589ea1502051c2b70576059c05180f6900716dc400c41d084e18923ffc5190aa11ff621e87fb873211ea3fcc3a107361faa3fbc5b50c2e0d623fac1e1097a1fce24084a48fe30e642ab47ef8a2615e23f6c0650b9217f42f0822f024a0b623f5c441088e1bba3f4c033030a04223efc02d041105f60be87de8fcf15fc16c824d09e20194324852a8fcb033c39547e3873a1bba37dc0070bfa08ba070c099024a1bec07047e184de0c92392c2fd05361c9439547df816a0424081802d00661c9632782aa89b300e426c464f83ba193a2efc5df0249193e0ec877c8c9b1b941ad40f982c2029c07c464b8772165c23f464784d613fc377463f8772165c2b246338b9a1902318c287058e0cc2317c4830ad91826242856c83f70c340fd45b78c1216da302c6090c0917fe30485fe8bdf18242f745e98c1217a22f1c6090bc5176e30485da8b7f18242df437f8c7e0dfa032c63f00c9001e31f80068c23191c30843cd8c960f322f9c64b0be5175e32585d68ba3192c2e846178c96185a311c64f0e4916b632785ac8c1b193c30645cf8c9e173a2e1c64d0b8517e632685f8879b18bc1e645cb8c660f322e3c63107990dfe311837e80cb172c03245c38b8601922dac5c700c9001e2da80068b6f16dc00347a9858a1ea23c9c4e30f25011620280448e7712e439d472b85361caa29ac4df0a691ee638a859b08b216343dc847a8fbb14843edc48109451f661e180d907c50dee1ae837a8faf17642e4c5c900c91f4628c858e87070f1c2b6412d860e0c243d08057027e050c05280cd025a002401283830fa11f5606c82ae8fa7193c00b85ad8b5a001a3e8c23504711f3e02082228f9b14842bf47cb887a163a2fbc1e90b730dfc2dc85f684ab021c12a427f852209fc03646e380921b8a2d7c125000e16bc2ef461d86fe14ac30e864f0c891f2621e83ea8f8f03cc15c47c587fa0fba1f6c0ed07d91f0e026811e8f83015c0e147bf85920cea3dec3c3078e0382225c44b08921bba3ddc5190a9d17962f28064831701940c585e58b8619342f2422184420dda29cc5390b111ee61cc85190aa9172632385c88f6f0b2419847b583aa146425846e3876e1b8a3d9c5150ac11ec617283368f5f137429985628f5b05b419b47ab8e2a01b413e833687ab159c1ea84988f530ae415b80e90e211e9e0f882b68f4b0b943d1c5190afd1e86184830700d91c06149870086270c44189806c8f3f03b408e479d808e02323cdc3c307c91e661cf85568f2f033c3cac43d07dd14d60f9853509551e4e14b87918096089a3c7c3c9087e0f822d4c64d0b52001a307c64b0c1d1e3606c81048f1707d43c4c04d044d1e1e29984a88e070b0438146258c4a0dfa3c2c3a106d91c1615d82b904ba1c123c1c34107b10dee026837a8f03121c24486d08eff0d74254477d81ae034c36a476786821d9a3bdc39f06dd1bb60f686ec8ef30364156477786aa12923bac28d04fa01b2363c2750d8e01922e2c5c500c91dce1aa8771890212823b7c165025908fe02e823e8ed707843b5476d80ca189c32685c28ed70a6c17382aa8ed307d415b461b85b6186a30fc61f06fd186e0bd83228a170dfc285861a8ecf120424a47658682133424d4763830e040a3a5c141014e1d2a3b0c4990ebf159c1ec475d86821bfa3adc0ed05711d6617282b68eaf00e4084475581da1d4e16282b88ea30434111474f89c615923a6c1ed056d188631b85b386fe16cc310425983ba0be415541c584b2071411a474b82c204b23a4c0390209136626c839f06d91d1e07682ba8dc30ccc19d830f0dc11d160f084c904111d0e28185768e8303a4036473f82da0c8a141c28300d90116022834d06f50a1614c828500d91cf61db806c84af021c12b806c8b5716ac30d837e8e77120424b473986c613841af473780e601c41924735840206dc0f3473389d613bc24a473182ca1064231472f87860f8a396c36b00ea0da238dc2870e351cae17e82ac8e5314842a7472786ba0fca392c61d06fd1c8e2c9872188ae162a38fc2fd0d311c760e881c68e37074411145b98b72189238cc4430b011c5e20280c7022d0eb61d6847e8e2b0c34187806c8e27089c0e082288e2307c4036470f8a661622386c35d07e11c2e0f682ba8e130c2c2c44707890212e424c470383e21c0a12ac2550e0b05740364703860e0ad2380c28100d91bfe1e183d88dfb0d7425746fb8baa177632785dc8bf7193c2fd46f9858e19d237bc5930d251bd614a85628de70bf42c046f18a46146c377c06506fe1714327861c8ddb0adc15d816701ed03d60b080a701e91bae0bd83268dd3078425141fb861607ea373c065007a170c32685ba8dcb18642e6c0650b721732371c05701191b860d1806c8dbf0a3c19b46dd83c20aaa0fdc2c7061e0a54036804703f51b6e19e83d88387090411e81c304691b660c383228c870ee423d450b8b56190c28546d783020c8a36ac00700ca16b432785c48b63001c2d7c5b10b5d1b4e033806906291b46003837f0b5e192c30f41fb844e08a40e081fa8d9f0ee414b85628d9b0b1c19d46cb85ba15da364c0dd055909de03282770d8f170c32686008d8b06940ca806c8d87069c19b46c18a6e162235fc4df03ea089a35ec56905551aee0f2852309451ace26584b90d65) (ReplayFast.packedGroup 6 0x1bbc13481dd0415188628e857e8873188421c4855859e15fa426c033005a193c17d82f90ddd210601c836c8a3f147c314483d84e201e42ab40ff83b203fc15582af04d209c40a886ee906b05440a682d88a3f179c28f826904e220cc0a38145020a00b41028497102615a42b380a10c1118ae17e82aa8c53140c21484210862179c31480af016e0f5c24a84830da118a631485e7890a213228fc5570aa201e428f8147028a1d2408283a7005a18ac2d882a3078e028228fc18f1066179c28f86228c531d5c0818109005a00cc3148269040a125c40985670dde0e5430446298aae15441d3862b0c52189c2d8862301a2147c2e1450785ba09bc420832703061c942bb850709fe20b621086ee8db702ac36d482580a219a2411c2e5064520861fd84788c03180413c464f8556193c15647b9855a0aac3ff864e8f571ee43d547ff805a073410647fd841a06dc105426383f2098a316c1eb041505f60e5817d10490146028868289eb147c2a8446585f60ab21f4c813104614143114395815e034408141d78a0a13f424986250b6e0f1c05783d882fb0a8c2d840518cf219540be805100c301842bc4179875e11ea040c03302f20422030c5130d01014626b808100c202ac05a80510cbe19f42bc8143027a13ec0eb8675072a099419b833b0592015c3d043958af6150c2ab855107321464290847f08f619fc20c816508ca0fec1f484e70951075e13782ed0aae1ff42c04051816a02ac26b882b105e197c0a18051106a20b42e2406189ae20ac03083010b8a173432084f5072a0b94176857909f619d40eb8265066d13d6180882b00c220821cac5810afe1054226851d078620f20ebc5cd0c5a17142ab8551070e0e9c28e87570c46108c419408189ae075c05580b50ffe1a1432f867d0af2050c27d8855072a19d4040851909ea153c1c2839908aa11ea3ffc4d70d0a197c2bc814309f61ffc33a80810a32154413280570e2a0cda040c5890e121c541648081067521460c3832683af135c2bc84fb0d0a075c42a867510ae1464428855090af161c384843d0cfa19cc22b87d90cf5215627d826f0aae19f41cc847b08aa214e28b850f0709075e34287ff0cea075c428c26506760cdc18582c883af135c3ff8675083a1a142ab8551073a146438488530a3e188c03181d68fff135c13787ff10a1214e42981750206035c33948538fd22082428c1870d0a1f841728588909f0c1418185c481ff076414e82af01fe082a426c1cb092d212e0a8810282fb05f432a46d785b61b5a424c207001e082a423c5ad0b62171428f861e908b092c2bf484380720822358c489094916862ca85a10d611bde37b869890830bac0b987e0907f00b408446098c4a16dc248c2a10c11075e2ea826909ae12441e183c7107e109c016841d03ae189241fc1050416077407141d78b6e075c0e58206892309a420e83d90c6e20fc42084910ada0a842d8861f0a3e203a420c02d002e083241fc2a30ada12461348491091a1542248c26904a21244103483d8c4618de1c583d8887716cc31b843a8c6b10542e185c90c6a18f422686ff071610ea030c033021201e403b87e900c20c0426b820b0aaa083429081b7107a15ac14d82a307b207ac00b85ad0be120f60db8825106f17c431c81eb05fa1de42c08831882a1132410c5c509ae20820bec17d106e02ac05a80af016e1a1430d865f0b2a164c2c882cb0cfa1a040c3826f028604f4192805100b60b9417382e905d620c433985c50b5a06d400680a7057120de30d831905961a142c985910cfa1a040c3826f0206033c19282e505ce0ae433947ed82e61f9e17583228e4b099c17483208c371a1427cc5950ce905f627c817d015602d405b86730cbe0bf43958725107603f433a85a10b3e19f4340814300a220c20bec17d00661fa408481830cea169e2d0867c82fb0c040be82ed0c36169c2c0857f05361cac36e82ab082a034c0ee81d90fda171428e85dd024a1f9a180c14b0602040a0bec6730cea0a6c17e872b0e4a16842cf85810afe0aac06980030cfa1a0420a851d03ba05f43f644f9854a20dc18c82ed0c360b2c2c0857f0a32197c41d85a7015602bc05b8143027a015c02e805b09f216b441e8173088e0c9433e826f0b3a1a0241ec5c5048601b40b18161057113e609081b50542003416c812b04560e1428784f88b4f0bb441d85811072169a41dc26d03060c9241cc17302a6040a2d3c2ed0b0210542bf85a70cfa1674340882b0a3a17142e486230c7a11341c586fe8b4f0bb418c857b08ce061c40387630b4e0c942a182670b92176407182a3078e02642b684810fcd20de15286750b42167c269867d0d0220bc415882d0baa17140198185074a1fa40838471015e110c071482d904202bc05b882d0b59208620e8820906b0614418430182a60c020a5c14902961602419c5e5031d20c60198271074a01f2416c2a1105920be2238300905b072c24283d50ad920ae17f88298a4a15fa410c8210ad60a84151882787b20d1c2d64821904a204c4108760904b072c0e685ad078e15b424883d89047204c24d8821868a188a40fc5050c3d20761768580903713ec3dd481985da1f3240bc5210af9033605280cc902b11c42a58582902713f4241849686570aec19582be90231474407c4fd0aa10c061808580901b0bb430d480b8676)) (q (ReplayFast.packedGroup 6 0x4f40a0815b00fe06ca496c3fb08f924ae29988a29253033c083478789ba1e1a493c34d07b5117e189858b0b12117c443c53700d91c264438708924b0544083492383aa248617282b4923f1054228491d84de0c9a113c43d0b05022e042808b044d246e1c3847092330b9c190491784e6216a48ac273064922b60c48273064d17b62db8618800f001c2f681ce83d722b40f54913911e18d207fc1fd01fd244606783e6921f0b9c36b490d87ae1262485c16d08f524260c485cc91cb074c472490787f20faa482c1c90e75240e14f80d3055d18ae14d862a92030e7c2a748ff89a619a247ec16d064923ee06782b091f3133c0e6834711dd1f2643e881706a61f2247bc7970b0123d634088f384de19a2478c6810f9a19fa477c50309351e1601b878491db02dc13148eb8b5a17c40f548e989a2239e1a088b691cb016c12048e38b02094c2be464980ca1922470c091020d237e08381090122038a2f2c8630aee142420f86ee831b17940c6425f84be0afa46ec5150a1a0e1243fc4cb0aa91f3e01986d48c8f09cc323405183fa01423b9c26910fd12de25b87728ecf0a243e746f789761d9a360c5990d8116862d086f691b7167c3f748c38a9a230a46cc50f0af11306260835510e321c41f247cf83a61f3a410c1f50dfb138437e40cb8886110441040c38196030c00647f380ba070a3e3c7a10f8e01b2376c4bb0fe5002e00586ec91af03c41f94777897612043bb488d90c6223246ac33f06861b42469c16b07e508960f88311056d006e112801b044d0106144804103a608a2433c86707c903de05380f691a30bd4467c5290afd1b0618686c09197140c46548cd909e171422385809197120425b84969193120425b84a2918f013411448c5809608a2461c7e30a9613ca2f0c5c90bc2049416a40f782c203da1b8c4ab06e212ca460c0c7080a0f6a45fc4550b1522f60fb82ba8033046400c811c917709bc19044b189c20d7425848b985be199a100c201055d22de1ec8567092922d607282ba8f03120c3c048b3858e22c614982810f4201b415ec0e9057916a62d4860b069122be08f815b023522b62f985b49157092c12384a2915307d416287468e1f164438748a583462292453c35310e522960c9806c8f5f0fdc1f5473d8f5e228439e407580e601d42ab488786160cd4199888704ad228e22b85970b0d2286299858702d6162244fc07500e211c244ec407080203fa44dc86707c12266094841a912f0d541f048958516157a36ac185020d07760ee81d90da90806100810491270abc25280cf06a60fc22b5c56b07c9224628081cb0da1223e05780b70b5914ee29d8106911b15dc1c6841f0c3d222e1368189064d2226222843f0ddd221e0ad82b8910b0bd417b86ee90ff130c43f44ff89fe15da323c6470aed220e292851d0ddd22060ea84a690ff148c2aa487d896e14843b847dd896e1f723b9c5210ee521ee19e849490f307dc15f4877873e11c243ac46d0aa921ce1e183e0903f13f440f40df8136037a438c56709411f8e1d287e290df03643bc856b07c521361aa84a0906f0a4c19d429782ee0c8a12fc25d04be1622141c297050520861ab86170c3d1b9625184a103be1b941ab474185861e8415b82b903f21d023f4c3c907961b423d9c29d053e16b21d8c29107621eca3e0c1e104151ec617985808f57110c2be45e38a621f02276c2d305aa13b409285e30c491bc6277856c8d87155c2a883a5073a1bc228fc29b05fa1b72096c2fb05f216d207fc4d30caa19e4412843501fe208432f851f0d020a3c19b833b025a0b2228fc4350cbe10c428f82c90ce60cd419d829b04b21194172828d0eea0aac36e871502c60764342813d0b0215fc055851d082a213431187e9106d147e28184350cbe10a433e87ab0d0a10c418c84210f62147428f8625015602bc05b85b7028604f40da805b00ae00343d081270eea1b0a3d8c5510f6215fa3d5c30b0f561b0a410c67910ca15dc41086748f57099414687aa828b0bac0a2832287070a8c1c1486d84a2092c1034145828a0b52435c24b0c391ec613287b090d3120c24a425985360962232c29b01ae119228fc431084210a42bb82df0a3d219e2b384a489eb09a427a48598a62161a41ec20703aa0ada410c5010fda1c9442e843110591e0630f84850b6118a622b88208a770aa4105450784ce0bd4190448b80b6050a167c1f7095503fe07f865484c70d1c0e6876084670a6c42f40ff904a19e407f82330aee1a04214838d084219f42d185970cea1a1439287ed10ba216427586ee846703fc43286810b46063e214867c81ff1d0c28180fe82fb038c08340ff82fa0b7c32f8507063210c421484210cfa187c2cd8685031e02ac05780b707a6050c09e85b100ae016c02e81b5054203fc006856d0ce604ac09387810f420e143ba806d0cfe08cc29d8262831f10842148431031e20f4314417d85be141c18c84ff085219f42cd8685105614742a8857d0afe09c40aa82cf0b6a05f427980af016e122c2d845078a0e19d2432c2dd0ce9218e280857690c30bf42bf485f85fa0b6213cc279041517a603b8108831f188c31c86250bd20c04377818f05fe040c0848581005a11341e180d50c1105f641985c50b6a0424016848302fa125a42ec26d10b7060c193485985da15fa42bc17501ae041a426c29b109a) (ReplayFast.packedGroup 6 0xb6c1904123824619ca0a7c14f0b011ace33f84b10ced048e32a812305da0b142a1857f11e214640fa87471269048e17688f3064a19a426b81bb024623cc152846705da1f34415814b031a09742ab820d0ffa0f4c2f882f5839a123c1c185ac824719543ed854305b60bb419082650d66150c16d857f11e2151c0fa812306820bd2091c67702461bf433d47db85b60bb4479832086f713841bd478b83fa227225ec4bd0fb50dee1ff837a869f0e4c1a746b3858a12d4359878b0d3d227e02382229137135c10540f381e601b241cc27302ff05fc19346358b0220e431a43c5878a113244bc7b3055921161eb8781092920fe41c84150ddd20f60c189149013033c3cd46358afe160429286349007202408347d78e861a023d8c3cf0ae11e8e1a084cd116e125405780b70f0117de24a8869090a17dc35e477f8be207a20dec17303791d961a0876506de125445b802f0e6f121405780068c5b145c2bc450b8a2e0e121e9c7fd0c5903be16981bf03d102a6077812701510bde2718283118a01b2091c3c30afe160417a851d08920d141a386090546048c16a42f5892a22dc2b4813305a9089e1e18896837706ec33e41bd830617120ddc57b0632037c113865505ee0bb417a80af016e001c1e981bb037a15b217bc3190af6037c32a8187044e1dfc17683250a1608141368109020e02bc41787b085eb061c20e832502121cdc21382f50b02111c17b42278af60c64113450b84da099c285477f816e20fa078c0f107dd089e113848a8ec700e426d820c8a17142c466458384560b62285c7b30c9d0e261eb83470dce042217bc84504ed089e33e883d030e10741138681084e0bb417ac32504e61f5a113c67d107a0bd40c382f705da19a433b84e30a8619f42b983890cfe1c6433d850b044e1dfa1c4c41d0e76255c238858309d60e22285c35d104212bc393867303aa23ea17bc67d0682134424c8761090a120c05b80af10050bd606f81fd059620f433e81870ae623fc17a87e10f461a0217ac427083a0b9417982f705ea19cc28582b91116033c3778763090624323d1c89f113619dc38c867f0cf613743d1877e913f24442c0489b92ae160241ec0df0ca9205612784a28ff3227c08347d7864a257422388148f631c642bf80e304961f5a3cbc4410b01172e1c5894e8a170b9418d883c81bf1a1433e80df0ce9044e2db85ca81bf037c285856f022619d2279c52709e51dc625c87708227254c0898949053619ec17987970559044e33c867512a6044c1ff867712a613441a082f30c5620bc3d8857f04a21ccc3fc880106de1cdc2e647978f2e1ec2264c4c906aa226a4afc1810d270b84191450b8ce61a0c16e869287130e24285469385e61a4c3d8495d910615fa3edc1e10fb5256e1eb87810931255e220857f0f9a149c4ab4943839a250a47bc8f70e5500ee424803a92b30944155411385e6044a4abc73b0e0e0d14285495584da05fc192490982ee24224a9c0df0ce525461fc867a869f008c1a745ed8bda0d62113c519044d253e1c6849a831b01e40c6494d85fa1c62491c0771245252e15582ad01b607724a4c4430f61250e1a384989223111c22083410932120c213846b0afe188c192886d04da171206fc0df0d091f9e0bb87e681bf19f406f8674832313141aa89110321234e0a883e281bf037c17688070cf603b4469492380f611c2469c7950b0122a6322852c90d70744111828984f60a2403647ab85b6197a3acc043018a09ec0e9873183e2088a0c8c3e10ace160449184a4818b010c062819d022a0644036419d808e067408a47118e220ad236bc0bf0eb11a6615d81ed00191a4e2358322893f10a433c40df81be19d218bc49f0ad9037e33e80df0d0908c611881c681bf037c076886a81bf037c33e425d80e2063206fc68501be21aa089c7190cf5037e08982bb01be0ae412e83ff06c2234c18b41138dae044c08880df07fe0d841f987310279176e067872e81bf037c16287ab0d321a4c45485db0d211eae3d5867c91af1d9c00647ab81be1a14454886a8eb3031400645db83ea1d6438c40df8cea037c33e446d82e205fc2da40df893a0a9407d846d06ca0ffc20286850cd219ec33c84430786250c39783590c2a18642ed80df09de05dc0c488d70a0e1fda277c91b083a188a06fc7ab0e3213bc17b80df0ad90a5e17b82969287110c43948d7863a1c62236c46d0d0a1b5e36b865e88db11b4342867907f221ae403867a88db11b4342448b88521a0a236c3cf081203b44a483cf081203b424e848b10f20b9433b88ff068216042bf843d0882146439983f3059e0d4c27383690a8611b2245c3cf081203b44a1849d0916235c1a9841d0cee23fc17683410b0215fc1b48733073e11b61cd846d10d60c92245c48b0019252608880bf018a22f4006494785ba1a0a4a2c8e30c3a15f236bc2ed0dad250e089819d0e09235e07880a90e62235a459c1f51165250622d858e832f06a40cb806c912b137c44a493f88b6161a075c119023e03ac023806c927b0bbc13583208d7f0a0c35f46e385220674371493b83ee12ba12ac3130f5100fe01f811e804b012403640198086006408d8255004a088a49cc4eb10d524de2c98586926b12cc39c84aa895b137c29984ac8e13165438449338ade1a5a498c54d09291a7e26584d10d3d24be1c5836882b7))) (q (q (ReplayFast.packedGroup 6 0x19da0b3c163097212041e1805903660c844558491070605e40de416381e619ea0a8c29101e6054433d8673057208620a8c15900b203bc0d9817303060c842108151042a23cc0dd818d0486099c346868b0cd6165c29988a109be1b3a0a8c0590642099407981bb031a23cc35586a90562090c2cb873d0d3903ce02c80f302a21a0434184cb064605b40c3867d08ae164c23d89370af20e6440d415182ce0a42079c1510572058c07982908563056402c834109a21084218832310c6060c30f85ab0c2e189c1ad83ab06d1063602c8481097206cc0b98183064222ac47940f388ae24ac0c68597114614dc22b80f3036605b4321416780b224ac2cb88a30e42059c39f82b082cf14dc22b859706c20fcc0b3806d0772242c1914367876e1d3a18dc313110d06360c683f2857305ec0d9418d831a0fba11fc23f0211057639184570572057449b826106290ae639184570c521b4c49b847b0ab20ae2168c455117e24dc18885190d8a1fec2a942b9871e0efa025c04b06f106ee02c81ba8563165c1d984571259058e148816302a30164191817302a10a460ac867c82a3016419081510d01058e233805901de058c33d8323064210840b98183042a19ca0b1c1630cbd08fe01a802f1049086e0e585ac82f3223c41341638b2e1c8422b8319114614c429b83150d8a058c0bc841b0709086606c80590e5e1de4158832306420a7412381730306061c48981bc842b03643ec82b1089e091c31941bb86460c840b9815083670164191415980b21b620a8c4310842191a02cc0ef0d0a08543d581590786016410a831d06360b940a881bb0cfa0b34174856d0902120c33f870f0d02109c26581b3074a08620ddc15900b20b9407d825f037619ca10cc4510b89056610a87ab05ce19cc172821500b219ec391867d063a0c6c17482eb04321a04265842703660e940ac841312821bbc28c880e8367155423885190f95056633e8427043608fa0a0c51700ba050c11e814102b2021c0d9423f8b8a107437783e909d207241c28517047d086e2e2821b0156071427484f70f9613ba0e2c385038a01743a582be8437040c20e86ef019e13a41ec42198b22117c28982910b1201a42f14215879e03ec1c483dd0786016417382150cfa102c0c38151064e092410c85910d02245c21385c50996086c21f88890906124427e83e910d20e0c3e9421b849205441e1887308e221dc277841d0fee121c2b682d11185086633982e50632162c21e872f10e611c4067835307320ae415f82cb043608640fa837d0cfe089c33b421587120164173867307860b9418c80fb0b2622fc2c58589087a097c32f83e3019e0d9c34088870a620e1428882b9057e0b2c10d82150c7d0d9e1e180b511a605ec48b88730dd6092408486ff06ce004448e86e684bf164c2c5843d0632097c16585db0571097e2c985890b1610f41e786410e5e097c06780690b0623642a046418b26162445f853111fa0e120ddc5930375114644484ee837706ec2c543898cf603bc02c82eb05d20b94391867d030e1fbc48e88ad0b9a132c320841d1002114443b84fd071221a23f7c6810f1716443f743d9838a0afa02cc0590d05063e2e4863d083a0424228847110ee1b9c00883d90ace230a02cc0ef0d0a01640c743ad8292212a02cc2dd00b105460a881550e5d016602c8681075a0c9c21084ff0862188c17481bc875b1a0412482eb10b501661728597110e22fc390858b0b12019c1dc867b087a14cc29888730e5e19fc1c2815106aa19dc47f83270dd605b432f8059075a23143c5866891ff01bc12488f291fb0ebc2cb85890a6e162c22c8721110e1b1402c864b118a103212fc58b087a1164397806d019e097a443c5970b16162422c888690b710c421084ff0c8e216c37748c58506231247dc44f0c7210c431148f38842218c21886ee837710f43ec40ef83760bb4191817302da0c8403b80ef079e03ec2bf824b01fe09da466c205020d2316025808c912310843c08499112212520ddc1bb01de1ec44a3488585c21a0a06fc0df0cf11ec6462868081bf1ec406f8885118b16743f7489d826a1d72442c0ef0d01037e2bd831901be06ec32d482585560ab40f281e30ef920660bd86928ffb149c2bf47db8132040a3e2c29b0ef103d607a841a871b15dc1c6841512711ed62e1862707551b3e367806c8ad703642b5477f83aa1f723b2c34f07b515ae2b587788c6b14244424549882a0f241f044ed86860daa258c0d90afe1ed4158446d8192249a1e2c26d02fd00fe064803e85eb0e3427641238a121252077c2ed01de06ec233882b0b0220f4406846d024605cc0de85cd111e190424883c30789048e1e7854301de03ec3d8857305da203431a81fd08da02dc2bf85190f9a19fc19285470a9615243b28677024619cc17a862b0cf60754258412383ea048c49a463591ea23f4412458383ea0afa292c1210b0511b6077883d0376119c3d885730c690bd606c87790afe0ac414e87b30a4a1dfa0c6c3fb06c1048e1ae84b281df150c17681bb02461954077862b0e5616042bf88f103aa033c21e85190f8a24d2077c66901de06ec23382ed04de048c26b8829064a052c0c6825d0aae08343fe829b0e56123c17a856d0baa1ef2077c2db02460bb4191893d0fb6048c176846d0be6206414d80ef0c551f6e176826f0dfb) (ReplayFast.packedGroup 6 0xffc07341a98352117a12ec2c304b90836160820c88db1014236446788ce1692204c4670811102e233840a881f119c20743bd88ce0ef21e0c46707810eee23383ba88c7119c231446188ce118223ec47d0cf911de23b867c88f711ec33e447988f219f223ac4750cf911fe23f867c835706ac33e41af835e19f20cac1950cf906660cc867c8337066c33e445388a619f20d6c1ad0cf90fd61fa867c87fb0ff433e43fb87f619f2203c4070cf90ee61dc867c88e711cc33e43b5876a19f21d9c3b30cf9116622c867c88ab115433e445788ae19f21d7c3af0cf913a62cb867c8343068433e41a5834a19f2272c5a30cf9100e201867c89c3167433e44df8b2619f226ec59b0cf9069e0d3867c8803100433e44c984de21fa260c35d064d12ce26d884087c30b7448c439b832e07c43a887028723138c46342858d820e44142839a80b30b1402c83e1009a0d7a258c1f505821e4c3d08416895f094c29644ad858e1e22255c31b0b11039e1ae80e689530c6c2c344a784d60bbc192438987ee0e2224ec2eb02e20c8a244c2c7065a0af438044518a4212fc1aa888108a10b3e06c872a856f07dc16787a5056d117e149879c876f0d5c358404b89c60edc02544518a42130406789210f99113e24e880480b3016433f443f896219fa20bc7690cfd104e45e867e882322cc33f43f1912a19fa1f0c6bf0cfd0f6629c867e87af24ec33f437b86f619fa1e4c8210cfd0efe393867e87571274478437186e219fa1cdc73d0cfd0e4e43c867e8723228433f438f8e8219fa167c2cf0cfd0e3629a867e87131c3433f41f983f219fa0f9c1f30cfd07be0f7867e83ef07dc33f435d86ba19fa1c0c53f0cfd07d60fa867e83f712740fd437989be19fa1bac4e10cfd0d8e26e867e86c312742a04359896619fa1a8c4ab0cfd0c9e257867e864312a433f431b8a6619fa188c49d06c50c0e24e84e485eb12741b042d3866e0cd414382c885a30e441df4207840e01cc104421580721d8c3a2821504110ae60c287f885631cec00b8494852300f406f40a5814a071213bc2df0aed05260a4832684bb0134076825d0e06065a133c07106d9097e1d282710aad043e0cb810f0e0509761ff879e845b1664147822c82cf0b840b34245860620a211fc441085a1872116c337114a14dc2af85610b1a10f41cc855d0f5a11c2110c0d702de040a10cc2df0e850856123864c841b0cec19a83090e0104c616281ed113e095204cc2dd05ce0a6c15682d5028a0c8c2bb8099082e04c417a41e985fa0a6c269862b03b21cac23282d90afe034c278822f0df617f42fd87ff00ca1914138852a82930c84103820d0292093c12e40fd86962302018c4db03c20d5426480fd0f1e129c22285690912121c35e82af04a6036c01841c588321dba011c02307260d42073c0e707e100c63c286ef0b8a0e6c2d6803106d9070e1e583c90fd22354091417f84420dd20b3c93d086e05fc178816682ff13fc21284370dde191c0bf41bd86960e120ddc52303be129a0dcc271041506ce17e88f6831f00d436a418d84e209a43774179876e158a0b9c2ed05ba16042bf83210aee151c1c64167884a0c8419181710c8d058e26588ee82bb0f0c39783e101b617b20adc3e307c203743fb415983da21aa04ac0950ad9050617083c5084a18d42bb412b85a60514190824504ed03f61aa84c5094903ce0a4892481e30e2c24a40ef8c9214b202cc1f5095900f6077868501e61eac0ac80f301fa00f40c3867d063e164c31687b111b215e427d84cb05a20e1201ec0fd02b2016418c81670fc219a40ae84cb0cfa0c9441e826b02c602ac09584cb0cfa058c05b80af00b20c941358265084e20f43f08669079e03ec274850f11ca0504083841d0cfa16ac36885bb036a00f4006836510ee104421e888901e219ea0a0c41d084e1e04377815307ae24c4238412b8cfa099421380fb02820e04209817b025613ec3d18172825723940c681f1062205e40ad80f702562504006825b0e3906360e1805700d905ee22e8898828305ec1c28311038a05020b1c059064a09ac213883d0fc210740c6883f09fa1e8c0b1418d883a11c443b854d02c505ee1c285170fe505e60f88311057d05ce21384fb0a1e0e142098163015e02dc42241638206042445b8011007a1b9c2de80d10b5a0fa415081b9106905762c9862d11b215e427d84cb070a115445f89370622146436287fb0a9d03f60ac831901fa061c0b9815d0cf903f6077815900b20c640b387e1064a20f4135817302ba19cc33e80fd05360ab415580b70efa06dc0b1415d8b2605742bc417380b219cc3e2867a82cf1fbc0ac416389960f542484159928e03ca0a8c427083a256a07ec42705360aac123846500ca17d42da85c50ef210740c786ef045a13c430b82ad01a60aac3bc888f0b6207a4084823f097e00441ab875f094103ce07980ef0d0903ce0ac867d01e605440b1817901fa1a040d9817b0cbe05b402c88bb0cd21a0c1e780fb02ce19fc2c981f5126a097c2c2831308f611e41da840c81fb0564077818d036605cc2108863037603f447d872e83770f0c31b875d0c3e188c30b863906b2113c439417982b219f40b1815101e60f3c07d859702ce19fc29985870b1210f41888179016a197c18d86c50c961034453878682f3165c2998587087a21cc3ae83530f0e)) (q (ReplayFast.packedGroup 6 0x1e8438087908053138c014401f80da00940d5852b023a0d4c4044019858a006401f801f0082084a00fc03f003206ac0238043003e19e41e182c5080e19dc020811501561e0a020c047058a019c0ac828903560394025800d03ea010402a8087011900fe07d804301be00fa021c2c500860324060800d008a01640748158810f0ed41074059808a010c06480c1001a006420182c5023a06640ac404580860324060800d036a007c16282a503fa00ac0268047021619dc12a84130d0a120425d83550322112437684a106d614a4293833f0b72079a021c01908060b140228047008601b407481990231010e0228043058a07c40b581f103a208c2022c01908060b1408d88af01ca043c0e982c50032100c457811f03560434036403f84aa1a12014c04d080e151a00cc01f018a095401f8019005207d40254029803e00a400c80e507ba0c4402286770eee07540254045808e0b14202804506fa00340f6808a807f007c014801901d203941ee82c50e720164026840506ea0954043803f021d021e202804d010e02241bb833d069a1c1c00681c90261016600f84b50af6006407480cf07ba0b1433b80ef0d020164141877706aa075443883e7088a09540378047056a088c275890481df00642a1830303ea0954025c0e901ca0b1402381c08053006407282c5033a00a4159820d11ad00a60ce80fb003219e400f80df0d0a033c07282c50e9a003401486810e5e10f42c785190ece075446481f48053067403480fb003219e400f80df0d0a03a41ee82c500b20c4425c80ef0cee012c01482f6841b0674023801901d20b140ac419d803203a403682c501f6037c076c2250d0900663a982c5003207b40768313033a0834108c42b0cf10836162801903da03b4189819d085e06062b7868282d722d400640ed803e03164038684803300641628699058a22d200cc2c5018a0b1400c82e5003e02a41408684818b1d9c18940a98cf20a44342401f803e19ec054816b07f219e4113865e803f19ec07682c50e16003433d80ed043a007c1628211018a08340c0865e842319ec16281f10e8d083600f867b041a0842113c42b043905ae108816b0cf605b400f820d841a208a0b5c2110cf603b4162811d009a011c3a381f103ea05ac036421d842219ec07682c507fa1d1c0f881f504261c14036821702d705ac17a83ec8427011c0d5811c84231d5433d420d841a007e00f8674841b0b14076870b0f5602a43ac800c833b197c36b819c83831d9c087c159001902a6162874703e202a2086c27b0e61007e00f81c1043a0b14108810d021d07060e082c5065a22d4106420f87720c0a106c25d001907060f881970382083c106830b05ca104434287cd0d02168c2cf848a841f007c0f88197041d070610981c10cf1083e107860c8383070400f81d3044d070600f82c5038222c438942bd86120af2113c22700190cb60e8801e856b219c2c98870844f039406082268427007c10982c5116a09740e8800c85031c64201425d83a6007a113c2c50e06065c08a4211803e0b1410880470f420ad210bc04d080e047200fc01f041a0a041cd410f808e097200fc01f021e07c40cb82c5044e0474023821704bb1e841984227821e07c40cb82c501d20acc3808330821f0b142448223008e1e84314401f821e1044162801f07fa137427284070806169c196833105ca1e84023822303da0acc08a862d044e1b5c12e869b0d461144353425d886a199c3e68664844f1aac3e686ae803f043c162825d003e1c04149848901d2089c0f68217022a1024114c0c90c65007e00f841104ba043c16283310f42011c1818228803f043c16282950b9e167c3d08047044608a40f682b30ab604543ce801f0c6615c212ec2c504ba0a541c8425d84ba0cb6149832d0f51097612e804d0822043c18c82c50662088c18581d508ce18dc31a861a8c6f1aac3ee86ae8c6b110c40b86808c670304006462d8d6a1ae435084510d5918a61cd833088230b140fa84110c52088c023838e8c5307440fa82c5057603940e9800c8c1b0b1419846018356066403645fb83560ed423e45ed876a11fa260c1ef0981178e2b780de8bb710041d9847e87c7101c3e143cb8796036c1f145cf858e0a5419842818502065a2dec5c30c0116de0268405023d16d622189228b4b09b43e045638582169c106856303361c0419945a385820a542d184e50665168e27285628a67040c29981048b3b160443088310a3a16cc31e43b781b2035c2da877d0c2e0eda2cdc09101c617542e780ba8b2f1ecc44b82ab01a607642d64545839a1f7a0dcc0330371089e3d087a70f8d03be1aa84810682089c3cd877709421bdc396836902a60944399854501dd02c62688341092a239c24d8869090a004c05885b7084610cc312459384a203ba2c1c623115102a607280bf033a02a40364565898a21322b1c7a1035e08322aec35f0641156613f85608aa7066c0d7806c8a8f0ecc1be43e1834e0cda095c3e1064601dc09544ef89c613ba2a0c0ed058606b408e80490f421d6a29fc3490a73183c30f45358c1a0d22299c071106514b62d38578854f15a415384a48a570ed41bb4511876a06bc23e43af875e11d21aec35d0f5d13de23c808908e913be1d98564893b101c0d6847e82570b74095439b858e0e6a22fc2db093906ee26181ba81cf) (ReplayFast.packedGroup 6 0x1bcc3424213858e19a2101c153020d039e2a48439070e24ba02ac05501ce00320ddc2f10ddd019e14584ee803f019c00f41b989ca084a0ccc2c31016065c183827d0665064625c85210fba06ec0c881df10fe1ca4138820309fa14143e680f30ddd062e130860081930a9434280fb003a03240c58199061a06e20c5c21d0636166418c854303161c542c6843d085e19843b1846504b2083e49185bc8317150c037842f0cc21d8c23282590b79032626980c90072062c0cc871500de073414d864e8373166414781fd05921b820ccc5990955062e18d859905ca163421e88570632150c0c589230461032610e8599039a10bc33080c90636166410e829b0c9e1de4037869d0e2a24fc1ec817b0459062e172853b02da1b7a091c4d3024607842a240d581aa02b4081417b8a2a0e120b5c0970b8d05662578159094505462698341112101de0a8876080e315ac1a9843e80cb0ff423c403184c20d82015c5210979007614d86dd05ca007412b816b02f6122c00e806504ae062c0b584c7097a197c33c802b0cee00c44a881988057078414d82af0dba0b940cf876b04b20bec07d8071019e18ac38b802b041609940cf8683066e1664340827100ed066633d81e105361204449418b803a10ac00e8225025905ae3b58674825b10bc341410181b209240b5863b0c7210b42148045033101960f0862b0d0a019432a40778b9218f428d854b085a0924444847080e3062c03880770415019626381e1003a0a6c36e82e5055e09643b584bd0a3204b42c6843d0202078417d84711236083c0dc80650b86180c31383a9007209e2096c29b0dba0b9425e85190f9600740f084c705361b7417282af04b21dac25e84f90cea166408081b9025a10a435a412d898e0a6c36e801d041e246c0f082af01b2240c12c84bd03721ad420f812c841f00cc491853a825b0bec14d812d0dde0f3437841018cea078426382a502da0404105826503fa1eda0dcc1e1037211c443b854b10920eda0bdc4bd0a3216542c4401d83c218ac342876b03c218ac14d801d0dba0b9425e85190b12168426e8696803b078431582590ed612f40bd820f04aa007416f87430505007614d82af019e07f433a84dd0cf206b432f8403018e11fc1ed811706e6021400e804e841f05ec14d86dd05f60b940f082af0c56096425e84c704ba1974127820f0cce22e4212828309fe06e413d420f84ea083c35b425d83c20a6c15780cf0dba0bec172862b04b21dac28c828105060a1406c826704b90a16133865685070b7c212857709d610dc2c142818a32078428d82810cae08641334281819e03640dc825d04ce109413dc4370ddd0976347869107ea115c1f7417b85361b7417d82e503c20abc31582590ed612f428c843504ba05ec218827b04ce083c32b427b897a146c0f084c70cba06e4416417b886a0b9414d817b049e199c35b8275834e092a0bdc51904ce05ec34a426789ba163422b84590eea0f8432880d90cc5097614d86dd05ca1dac25e851904ba095a0bdc51909d205ec2c68691087a0f0c18b887284bb19d40d684dd0b1a11643ba833684af078412ac62b0d09093e173871e8497139436f4249923e11c2118c2490b79089e240852110fa1aec0c883570c32185c302881f0a9e15441d28274835706ac1ad42078f420cca0fdc3b50819079e1aa877082f713a422b858c81fb105421c408b8aae092c2a740178b0e162c25485190f16005c33b82f50116195417285710902159433d83f30336033c07e817b0ce903f618581e70ce5022e25480170cee0bd43c585870a3215c42408565120e19ea00bc4a90b0e14642c580fd0cea12e4240830b0ce60a6c38a806f05320b94045866909c60d9c0fd84fb0caa1cec24a8017104903f63c585710b0e14dc3c5858b10b203f40e1820681fb1a0c172895f0cbe03f432a817b928e1b6207ec0fd070a05ec371806c844b15bc33c4223803219ca095c2dd05360b9c09541bb902e130c290839f074a0e7422184470dca121c3f580cb037508762cc828484270ecc24e420f83c2133c2a281b90a06179c3be82690a4615420fcc1f900d9083626a879880f301e413340c182da03020e1c4070802070a103c3b309d211d20f9c4d10ced07c61cf86230dde18541ad836d00e607420f6c3f50f91079e172829b055907462818798838719e40e0c03d0ca906d615481b90a8a1df2072c0e50aa1030e061865e8367169c143833a8357185c40f419d85821c24342419b87ea0faa0ccc6f10c450646220857c82d71054238416582ee06242e2409b81360f920adc2531029056612781e682af0fd40d9414f8746155a098c1f3095900560ba83050029048e26981e1097a1fd448183570c2a165c2d687b304a6072c1578207076d04760cd82570665046e20c816508c1043e2b381c2821b12fc361410b85de2562077c88902b500ee01d889a802b035c0a7844702ad00461a4801500220422074c54f04961b1a072c49510d2120429740c985ca12aa062c123112101ee2a8807b0a9d030621e84768117131c3744089876601a6203847e8093136c421401f8786101c0348049003e1b6c08f403f83ea0dd401f408789ce157203dc07b0d8d016625084a504a2079a02ac3750981012e1768322808f07fc2a84045813a03641e6404389ca154c19c404182c2106a01fc2c10612)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed41b740a384f2176c33b86550ec6012413681d50576195402481d509a602ac3a480cf01ae0c2c0518672857704f40a1834f07b60fd404c80f7057619ca0ffc0890cea070433c856f07221a0a0a4c4d30a320a142a881ff119102263348089029209be0e986828293022433a84d302b61a041378683007615e427d850f0a2e0e1405487f108f5051613a847d063e0e6428c84c88113022433c8391018b056c13c85db060902260448668812b0d0426888e9093612544348013090a16ac2f581ce811319d40ad839104f2022426980fb0d9614240a28493091e073433b80c5112202543c1414589a615cc33b8341128e12640a487250ad209b40a288f287231a041c5c5030d9619d208bc5030d9503e623c811704ea03e2062c567078e250c0624179848e05e40f5419785820e2c143819687170a0c16087a70aa50e1e19a838185321dd21bec28705820cc21bbc403018e08c4182811f023204f41b980a7038a11da182c403018e0c1211ac337056a1dd201fc2e50f9a00fa0d0c2e50f4201bc213895c8013002411a81a080cb06b40324363856210643ba813f063b0c6c19b4293850e0c3a13ec0a902d108f61dc847a84770cdc103c4730ac1076e28c831c81770a14162405d80ba050a001c003000a02ea0a5c5330296040a0e1c80b0326068c3ba82068373068c036410f86660cd413e855281ab06bc41b405f85260c6a010c23d0476008402f409b85ca0c6c14183b90ce611ec23f829b04ea100c33d87790ca901e61728581087a11e423d83f508060ee433d86550f420b3c3394029813619a406a87cd0d021a0c0148677098a0d5438c857f0b02149c294848101e21cb403c833d068219e420182310d26093c33a40d58e32074c1d5409b89021c6426387cd0d02074c341857f0b02149c294843d089203c406a867706aa1ddc39681db06862354087809b0ad903562bf85270a32120426383b3038619d4272828f0ac213ec2f3873b092a06e423d81cd071619540b681a701aa1b420e1c1c312aa20ec23b815b0ca903c6225850901e100a61ee83110cd21c6401483aa84130ad416841eb86360d8a06bc03901a6035c06c820903d613b40ee436d84ea0b421b5c28b081d0bee17282fa86cf00e40c4436384d6091c162436185060b120cbc28305660ce2098c131032d0d361fa81a7065b1d940a14325864a1a0a182c30504610c962b780ee863f09d4173419b84ea066a18ec4bd04d50c6e14c829100d90c5e27183b309ca1bd2189c25d0cf105a614182d0808305a402042eb87120bac1ae430f858e067c19d430d84a21ccc30e417986c605e2185c3f504ea0fba09fc057027d0c2621e80cf077d0c1e02b8142860b0d3c0a142eb82d20baa181c51905790bee21e82d085ef0754481424180ba0902018c2e700620b42178c47909ee065403641e78a1a15620d8c51903ce09aa097c12f0361017e097805e827f04fc32f413b8276197a0cac1950cbd06960d2865e8327064c32f405780ae197a02dc05b0cbd068e0d1865e833f067c32f40bf817e197a09cc1390cbd04a6094865e824f049c32f42ef8af6119a175c57b08c50ba62c7868485cf161c34242d18b161a12162c5890d090af62c68684856b116434242b389ba1a12158c45d0d090aa629e868485330c3c3424291861a1a12145c45b0d090a161c0868485070c2c34242818a6e1a12139c5310d0909ae18d868484cf161434242478b321a1210ec5950d0908561fb83ee83d7136c10a41d189020ac20c4c4d50ef505de26681d082a7101c2a0414d880e17ea086c2c30579042e04182d081df0a4433c40df83a61a0201bc0370b4902a622a86848077137c3424017893e19e401e8683007602a421e80df0d02005c14140df807a195400c867305ce0a6c15582ad0996037c12384a7021621d206fc153007a1074213846b064a09cc2e486ef0bb21ef431740a9893e1a0c33c803d0caa00ec00c8673121e0b9c14d821d0f161a0421384cb015209ac491841d021a03bc0bb80df09061bba077c03d0caa006433982e7053609ac20e8923084e07f423888770a9a19dc2fb833d07a20dec31780ef0cf5043620e892304d60b9c14d848101be11c42a6849507a215b206fc31f02ee0e0c2f040a9807a195400c867305ce0c9426580a912120532054c4cb007a195400c867305ce0c9414d810b08de155201dc679093e1a0c05480df103a1a143c5868111ea150c140866909a600f420e810d0fc206240a6846f0b7e24242aa85570ee621b41288519092600ec1b2836909ce099a086c2e905ce0c742388877074a1f8c2e184fd0b76179c08681eb0075037e24f86830cd2134c33c803d087a11ac23480df0d0a1e2c34088f50fc2155417287d08507178c342428182ee0bac19240a98cd219e424f868301521f9c44587250b9a1e2c34088f5123a135c0a6c46f100215542758556802f164400b40e1829a038207ec46b01f909e6274868484eb115c342426786a60c82127c29509ca093a0a1c1430cbd04f609e865e80bb017432f406588a6019212ec8e70ced095e05a867884ab0d141a38608849f06b436641d38a2613842bc41a18512074c11c41258536113431c85dd0c460494278885e82b7068432f415582b6055403d4249885e08c61ed80c7818e197a03ac0750dcd08b60c280750211069e0d3865e843b) (ReplayFast.packedGroup 6 0x1040fe838b0d0210bc04d86730146120425c894710a20c8c431841f111a1fb445585d10be610b431186ef0c8a01cc0ac80030211028e1bc826b03ea0d4204dc1fd025502363418675011a010204cc12b0445023632a80990445020e07485568083010400bc225079e005a03fc03910060122034c41f0936125c2168483008714e400840418cd21a0c33a8009128e00ee4458863085a107c39287e70ddd00962148008803301b4012808c802f002400b86748013002400c803b05660104162403b80120064159831b035e0a3419d40098076006402182c70caa074c159856f00d209d41b6829906360a44194857909ee11ec27d850f07f6020c34f800900fe095c189407f827e03340a14069856601a42bc85170a1e01fc1684069856615bc163831b065201a415980a900d7214c2bc406989ee07ec23d404380860064159803b05060d8413e80690aa615e4154850a80870b240218019035a01a600c82b30145010e16480190076074c159831b05ca010c0a684e70ce6035c173851906be0a6c15581d50cd212f4193404385ca10f413a82670ce615bc33c829b0cf60aac43981d506a619a436e835880771a0c01d8019032e01a401d80190566026c3408295014a010c19c806b05020af423982b3052a158415e80a90251029601d809b0d0201a400c8295056602942a98281057a08ec05488dc814b006416382b305a5026e034803b003208641598089850e039a034c06900320c6c0d782b3047a0064159831b00d206bc34084cb0a0611ec1cc854f0a320b9a034c01906360acc01d80d5003209d4133831b035e00ec15982c700d20b7c3a1868107720c5c23f809b081901a600c831b035e019e02b813f014a050a020c11d066900ee341806700320acc05f803b0d020a3c0348089057a0a04020408980320acc18d81af047901a600c803b0d020a3c1598069066e02a415a82b30aa611cc097406981520ad4159831b04ce0ee40c5403b803200ec28184cb056601a201dc01901ba140c15982e505060c6c335829b0aee1de416f8671007619e4044866d07f6144206ec503056610f415a82750eea19c408782e5050621bc33540bf80ce03740888019056605a405f41118032019c06e80bf026e154c3408281022104de1598283046904461598360817f0064159811105a20acc15a80a90eea0cdc2a98473017e1a34097c2810ab204a60f3817a822300641598299063606bc088868d077211ec1dc80a904ce062a088c31b00de0b9426983190536119412c85bd0f71037626980190566140c06e828300d301a4087c27701cd01a6159806881bb140c06e821909a60064159806901cd037603380fb00320acc14c831b0eea06bc3df406780ce037432a40f985020d82073c1a7066d037600c82b3018a043c1618672818b0a0c339406780ce1a0a051c33704121dd2033c66900ce006410c80a3017f0acc34081db0589028e1598299063606bc34081db07720ec40f3847b00ff02a41c2406780320a9401d8669034e0acc033807f066e0a3c340407f834e0a94159829906360a443ba833b0592015c0a1813f017e04440e282f080cf134c0d382b30a06019c19b806984ca1dd42a882b50605019e15281a705660b9414c831b05221dd4037833b059219e4033827507fa0bc2033c8f90cf60a6c364894a8083154c19b403b8032069c159803b05920b4c1c0833a807700640d382b30806031c182823108fe04f41b980f880470b0c0e14019803215bc34186750046006401d80fb10320b94033868104f2010403f867b0d0219dc0d882c480cf0b843a1403b8cea00641e780690d9613ec28185010d0209e403381350cee07cc17a819b0cf60d5407340238caa19d403482230d0619d4011806903fa059c09540238cea0b7400c80c50fad006603486750cf200f432a8019026e19d433c803d0caa035c3398137025219d433c803d026e19540e986810cf604bc33b8407004600ec05182e6804704dc33a867900d2074c340803d0caa19ec0978677078610cc21e82b510e61cbc144835301ba008c12182db10720a6c31784230ddd008e02684070c0201b41da852b00461e72097c12f028904a60e9803b0af2143c28b83850152106c09482e705a200c41428314826f01a433a8679007a195400c81370d05051649e8839086602c444e842309fa06ec1914137813219ca06bc3fd01ad04d613583f081131084218809480d301a4334407f88020ecc03f847480d302240c08068811319d4044845f05c2218c21283c50e4a09ea034c6750cf200f40348654825f04dc3ae40698cea0224034803b0d0600ec44282790fad01a633a808900d209d41fe812f0d06037c18f82d104c218040a240698cea022409781350d06074c06f88f50dfa0b94162851909920e6416d891d02da01a209ac6790cf604d40afc26f0d0104d61e186770f0604dc09a891c825f10d433c407f8bb60ecc0af812f015201fc0c58273070a06f428a8396808309d418583f5075e06541c2804108f213dc097419584e60c7a0c5c1e707620e1206bc03b04ea0c7c051c47903160b42044c669011219d40e086790ade07fc1658683038209e433c856f014605b40ca81a504fe01b4140894706461b2c17284fb040e0af2051c4d30382195413c85430cf215bc2ed86770072028c4a3885d0d961c943f685090926)) (q (ReplayFast.packedGroup 6 0x1f3402b806703ea002c0a183f5018611dc042871a810700142658503090214843e68155102d00d603187430caa19d401a83f5001719ec32a800505be0b3c0d3867305820df400587a101860c1a01ac0630cee19d4002874305be069c01a8477087a1bcc2c0867305ca0df201ac0050e860b7c41585030996150c1cc810b0aae050c05583010d8e00d42f4407f8cee001425b81ed0cf501b600282dd0d960bb440e880d0a1203f419140638cd201b40af8063013219d2014c2230cf60bcc014407d82b60c12036c68100da018c20083b3000a074c33a804b8096030440e406d80c6057c34081d300da00140b9867480db01b400282f507ea0fac21e8581000a0bb433a406d8caa12e424080050cf6012c33a82dd0306234440e886301e1012e33a89470095018e340824f00c501ae272807880c71a0432a85a30ce600140318069859e19ea031c1570009018633c842900bf001407786810cea236c341405583de1c6a020c2c70081009e37c837b07fe015401380be809f213c2c04041833e017a018c6f306121caa012c2fd04b221843cb861c803312e425881f2802f061401a83a100f90026175835d083204f2002c009000a10bc00c4005801200640128017000a150c2658503008207f420f804f050600c41b28367073e05dc26c833f09ce153c031839f0996140c0ba806100fd018e28c8353031a146c1904031800a140c265841f0bce10a4216803102ea01a40e68063090621a42d482a301a2040c04b856c80c7073403185e70c461b4429f864501a22334072406182ea155c2388205040500c62658503085a097c20f85e7085200c40e6806100ba09a427a85510da2093412982a305b2024c3ed4061830a11bc045805d8dde171429a8868809f00142658503083e179c339801d05360964232804f085a08341b3839f09b209c40c683430a9e1934317884707be0f2a027c6770ce610a433c841f003a0a6c12c8465085a035c01887cf055e073410086ef03ba025c31740418012005c00c80250cd2018400283190ce6132c281829b08ca0104027820d073e022c2a78101031e1b1a027c4cb0a0619cc2328041085219e4216829b083e19dc018804f01ae0ab4081810705f2004c03a404f8996120435d81d1092a01ec28d853e8083061423780828063140c265841f00d2035440981850081001607d8681048e0a3c050800503fa032416480c5066e064c0d180f900d9001634080a1048e19a416086730536119402e857501f60a3c0508669058219cc232829b048e10a420f8679085a00141b284d100620724035816d0326068c19480cd00da12041218281092a15b402782bd067a028c28a850d01560e141b583da81470424081803501b2034c2e485c680d70a3c12382d305ca0c6c02b813f0a4a08e2018c4d10e76125c24d837904d6120c24288d505ee0d42002c6770062120425c873b03a212542b683490c2618442f781cf000a078c3ea85c680bb10a420f8577111a218c21684fb0c2e188c09a8645090215b402282af055a079425785c50ee20ae40c783df06ad013e2b0855f077a087c12040258032005c004802500d6195421781fd033e10a402e867900ae016c063831b027a0cc43ba816102320454202804e8143091c14780a880d719540048019085e006401284d30012005c161819f0ce601ac3408503083e028c0e68429085a017433c8057018e0c6c09e812105360964050833d049210141fc867702360e7c3dd82e88143179c24a88690ace1e04311861f0c4a19142e885ff01ca02f4117818d106a0282051c4d30a06107c0b18813119610a4216833d0c4619e43228249080a096433b852f120101ae00b819f00320024123828f066e0c6c02b805d8852050c0638678804b009400c842f0011009600b8009004a028c03582470caa067c33486790c62031c02f831b00ba0eec02b81a8814719541098016804b009400c406b80d602a4143865280d702a40cf83868033060400c406185060b041be8193034603b4036401980320844004401980321a0a018c26b051e05e200cc017043a00c40fe801900c2028c164828302d202ec035821d01b9028e10e80a9051a02943ba40618062005c10e8061003a150c33983610af213ec22781490e75018610e8060803300c405180e70cf2134c00b819f043a15e407a84fb0a2e143c055838504ba0d8c17382d10836146414282990272153c3ba8399003103d610e85790286015c11b831c81cf039c00b40a3802e08740cc8031007b00743394031802e002401e80310cd219e40ce80a281d302340ea86b2814719cc10e857909f6143c28b8655070a026c33b80a30cf61f1417d87d88063002401e80170cd219e40ce8673043a12e424080e70a8615e427d85170a1e1bdc24a8031067a10f407487d9070a0a2c33d40e9850e02a41c2865906c60a2c0d1831108160f040bf40e791b61a0201ec017007a19a206ec363056206e2051c28b01ea028a05fc04d06ea02fc08f40d7819e03641c4867a81ab11bc03440cd834607aa05fc8af0e0204c2052c31b03260292054c3330676068c18d40a5843a0cd202fc0c70b6d00f60cf82c7043a0cd402f830e802f005c01e40a385160efa04dc41d084e0252046c4cb06820e7c20e818906d200d41ad864d0c2e207c045404181161bba01ec6830cea023401e8009030e) (ReplayFast.packedGroup 6 0x4f4090823310c213c40124027801600142698503085a107c12f882f05fa2572010c0070cf1007e0058005129a19ca003c3cf003e017c002800b099600c4417841d054a009c0038427006a00ac1d28185045a11c4081881f091e110c2eb80208057001400584cb105e20ac20e802b079e03bc36388110ddd00d6002800b0996109c417882b083a00c4152802710260fa43b086ef0fc617540c2822d08e2040c246844300430e0c0714007805619a4002800b006220bc01380b7015e008400381b709221f741e1808d0cf60f2433b4021804e02bc05b800b099610740104031800a002c417802b004e19cc334894d10c218ac33d85190a4203a2015c0050016132c0138191083a23b4415882f006200cc1f4802b0396075c1e382a304be18bc21386ee806717c42e2803304e20f4a018c0050016132c417841d004e23b4315872b01a6076400581dd0b62207c12f402b84360fa2013c00b085600141e780ef0cea1954002800b004e0b0c0cf841d105e0684198828d0eea04340ea87dd071d009e00283cf01de19d40158005001619cc415882f10c21bcc17e87cd0a3a110432a80050016253401387e30016132c1a0809b03560da2013c0050016253426583cf01de089c334867b004e19da015c67300160014415801f079e03bc4a6829b0c56218437982fd0e56076428e844101c208cc16a822f05c617e4303402190260f5412a8076803f10a4005c00b0cf2012c01081a7003e00c401a80050056134c218868109ca008c339862b0a3e2184379843d08f60ecc33b834108420c32018c02b0042069c00580fe803f00ac01081a7001603fc01584d3000a00d4281804711f2150c2188021034e07f401882c3003e139c33b825d056e0544055808f0286016c006401f8586069c0a9867b003e0e3a018c0050056134c01a84310a06179c210804711f219cc026872b01b6024433d803104b900d634180df005600d400285430042069c0fe86830b4e14b401184fb008e19cc429862b0de6218403281d5087a146423c8371010d00d601081a70056002c028402b809600ac01a86810b4619a201ac02b006a10842188669006a140c0028021034e0df401f80950ced00ae00280350042069c02a86810ce60a3c272833b042619542188421005501563348055006a140c0028431084200840d386550ce6025416386770fca085a02ac035086210840028021005619ca01ac15f0cd2001400580ef00ce195400284cb00421a0c2d38579011213ec17286210b02008420a843b068a172c45b8495016e1cda015c2cf08ca1cac379886101a60492010c021001619e2010c43502be01a41b28433084600ac32a80b5000a00d4269808111da012c02a85e70042220c2a78551074e09a43b6403582be01a401586550d06012c01a86730ac619a201ac4cb016a0014025852d09f622dc1a385a706ca00ac00580ef054a088401a806d05a60b94035807106ea19a2036c16d0aa60424121807480d70014219842305ca1672034c02b0caa02d4025867711d2015627d852d0d0500ae21a806909a6001402581ad0d06169c06f81990af219cc27d8853005602c42f380650cee19ec203847900aa10f40ae4069886a012c002800b01de019e0d686690d061be40d940558172098a026c0050da216b4310881104e2213a025c005001603bc33a4035800a120429086bb00f5008605a816f075a0e5431086d080170154010800b00ce1a042018035000a01342b9807d0766012a033c021006a219401a804d079e1954431806c809b008433a400b806a002c0108005009a19d42bb84370a02141c1e28425000a1bbc0a081710d25018e17f88ce80ab00d4010838a809b0b8433a40358116008601a804d0016134c0028035004206b420180c706ee0604161813d024208c419e807d08da140c47786730bce21a40e481cd048a18ac11986fb03aa08ac04781c7001900d6033868109ca00840d6800500f21b7a010c181006a013402a84010d02195414784e50766018c13b84fb07b6176c2b0834b0aa606bc12d802080c7002c00284e50156020416f8425060210dc43186ef0bb6090c2a9404d800a069c026868080ab00d40c0865500161a0433b8055015a02cc16f8425086e218c368813303960a8416b81bf0091015600580050eae05b4026c06b049500d6002818100160c6428180350432069c32a804d0ce620ac0238055019e052c055813d01ee029c0e2835c80ab069c2008063018604f40a1805b00ae0152023c4d3000a148439d80470fb9018e0fb8393065617b43d0404d8016001401580d70e5500d60c085030a86001400584d303fa139c03381a70caa19dc03f8035009a02ac1a6813d02860d7c07b805b00ae0f5c02ac00d0f420afc09381f8809b013401c8319020a1d5c0a3882b10650136138814e806b00140c080670caa0c64339803501560d340344035800a002c26982450a06179c33b803902961e3406781b50cf616041fa8794801719a40318035001601341c58005010a01360d682c707c60134002822900aa1dfc38d400b8016018c1c58005010a002e18c80630302020c160800a8107060401a8063000a0c6432a86730e56020c06b408b800a02161928932806b018c01a807d00cf08640c0403580c6001401a8117064900d601a81808017001433a874305be069c1be82e50f42))) (q (q (ReplayFast.packedGroup 5 0x3cc3778923002d0066005842d083e0dfc2fe848109a61c1c0e586d1045e12542ba82a305ae027c2b640158016134c01687ff01e6083a000c2a5001611ac002800b088e110c00385b30b560dfc2ec860b0bea000400a80390eae166c0834015800a002c221867b087a12042698007019619dc1a484a5042a1c1c0ef873512510036002800b09a6001c20f842d0032140424188630bce125c0e6800d0b02238c41782cd0c5e005401c801b11d616b4089820b0b6a171200dc09d012e1d2200ac4d30016179c003801d00ba02743e7400d800a002c21e844308d60054006861500721d5c47085ac8033002c216841f000a134c30f86230c2e00544718945105e00ca00ac005001610f4221846906b612cc006c67b06ba19da000c001005a05f2001c011000a002c33482c103860bbc0068005001619a400c801300c620bc20f842d0005004e24080050a02218c293885509e5000e24080050012002c16082a5000e1bbc2d9837f00de06142e985f50f420df40c98711019e040c0c782b90006032c02c400d8582070c143800503ea105c1bc82b700361e8419780c3001a015c09d80a70655004634186730012005400780050a4e2182007c00b085a107c2408005129a001c2d9861f0c46183c30b8021004615b414e829f0b62003c1a1802f00261c1a007c4b9000a002c4a6800706ae00441538707001e041a00ac009003e0052011c04502d6040a010c00b000a0614235804e802b0084005841f0029004e0098108802b00140058015000e0a6c430872b004613c437880d3046601142ef4023800a002c430862b0de6094411f4021800a002c00a894d000e132c281841f085a0bf441586f30f9a18842fb846b03e2010a00fc673000a002400584d3129a007c0f084bd0246151448180490a4e072c20f842d0da1007e0048027000a002c00a84d305fa2184315872b0de609643cb81d901a608fc0f48501090616bc0e68496803b001c3c085a9092900260128655003a002c0028023033e0b0c015801d033e008c16180050012001c00586a505de0a3c19882e50f4201bc031857f0b02149c21687ea803b009432a8009003a0014005801f0ce62534063819f0cd219ec02083f90659007e01e8008803b001c32d8687003a007a004c007044a0024010865500160014011819f058600ae06382ef051e0cc418387a080130024012c56f0041002632a80090ce6002c002894d003e031c0cf800b000a19a4109867b05260fe4177838d01d5007e003800b000a19bc03082930a860bba004c6550d06067c00f80070016001401286870d12031c1fc8009065900960108027018e002c002819f085a) (ReplayFast.packedGroup 3 0x214414b85e50bae01cc2da88de802700ec0054011844619a2007c0070cf215bc00580050002000c00484b9001e19d42168673097a149c009400f8022002425c8481000a0004001800b000e19e4006800f0caa19a401483f910f60922007c009001a000400180050ce60bcc3fe800e80270014468800b05e61fd42c087eb006e032a008c0050002000c28485010012002c006867305e61e5c468862302ca15d4191400d800219d2004c0010cea00140b98003800a0c9434b4001800e19e42b78683000e19e400880030012002c0028319054a00340c88007083e10b400985ab0b8200042c088e3002a014c00c853f0072)) (q (ReplayFast.packedGroup 1 0xc365800c800b0004001800d000a0b740094005801a003c15280110002000c004800d000a003c152865511a2002c00281870a12140420f85750c3e) (ReplayFast.packedGroup 0 0x70cf215bc005812d000e19e42b780050002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h59 h60 h61 h64 h90 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u29 := (R (R (R Z4018 u26 26) u90 90) u93 93)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2289522 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z973,Z2260,Z3545⟩,⟨(R u71 Z363 71),Z1213,(R u57 (R u50 Z2490 50) 57),(R (R Z4030 u26 26) u90 90)⟩,⟨Z551,(R u29 Z1569 29),(R u50 Z2758 50),Z551⟩,⟨Z774,(R u101 Z1891 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z774⟩⟩,⟨⟨(R u65 Z67 65),Z1016,(R u46 Z2335 46),Z3666⟩,⟨(R Z410 u137 137),(R u57 (R u29 Z1253 29) 57),(R (R Z2615 u59 59) u179 179),Z4112⟩,⟨Z599,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2811,Z599⟩,⟨Z797,Z2029,Z3306,Z797⟩⟩,⟨⟨Z179,(R (R u86 Z1128 86) u94 94),Z2385,Z3757⟩,⟨Z470,Z1425,Z2653,Z470⟩,⟨(R (R Z703 u94 94) u110 110),(R u50 Z1726 50),(R Z2855 u103 103),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z840 65),(R Z2061 u103 103),Z3372,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1175 71),(R Z2430 u103 103),Z3968⟩,⟨(R Z515 u3 3),Z1516,Z2683,(R Z515 u3 3)⟩,⟨(R u71 Z742 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2909,(R u71 Z742 71)⟩,⟨Z926,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3446,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z994 u28 28) u148 148),(R Z2270 u124 124),Z3613⟩,⟨(R u71 Z369 71),(R u86 Z1220 86),(R u57 Z2503 57),Z4042⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1585,(R u50 Z2770 50),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z778,(R u37 Z1908 37),(R (R Z3259 u123 123) u125 125),Z778⟩⟩,⟨⟨(R u65 Z71 65),Z1022,(R u46 Z2341 46),Z3690⟩,⟨(R (R Z436 u89 89) u105 105),Z1358,(R (R Z2641 u113 113) u123 123),Z4142⟩,⟨Z629,Z1638,Z2824,Z629⟩,⟨Z801,(R Z2034 u39 39),Z3317,Z801⟩⟩,⟨⟨Z185,(R u7 Z1137 7),Z2394,Z3824⟩,⟨Z481,(R (R Z1444 u90 90) u124 124),Z2657,Z481⟩,⟨(R u7 Z713 7),(R Z1734 u33 33),Z2866,(R u7 Z713 7)⟩,⟨Z864,(R u57 Z2076 57),Z3386,Z864⟩⟩,⟨⟨(R u71 Z321 71),Z1189,(R u46 Z2437 46),(R (R Z3981 u26 26) u90 90)⟩,⟨Z525,(R u29 Z1555 29),Z2700,Z525⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u164 164),(R u57 Z2927 57),(R u71 Z749 71)⟩,⟨(R Z940 u3 3),Z2201,Z3475,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z999,(R Z2275 u124 124),Z3637⟩,⟨(R u1 Z389 1),(R u86 Z1224 86),(R u50 Z2551 50),Z4071⟩,⟨Z588,Z1597,Z2793,Z588⟩,⟨Z785,(R u101 Z1935 101),Z3292,Z785⟩⟩,⟨⟨Z157,(R u86 Z1050 86),(R u46 Z2346 46),Z3703⟩,⟨Z447,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2645 u123 123),Z4152⟩,⟨(R u46 Z656 46),(R Z1653 u94 94),Z2834,(R u46 Z656 46)⟩,⟨Z805,Z2053,Z3322,Z805⟩⟩,⟨⟨Z247,(R u7 Z1148 7),(R Z2408 u39 39),Z3939⟩,⟨Z494,(R u29 Z1458 29),(R u60 (R u50 Z2661 50) 60),Z494⟩,⟨(R u7 Z722 7),(R (R Z1763 u97 97) u114 114),(R (R Z2881 u64 64) u184 184),(R u7 Z722 7)⟩,⟨(R u86 Z891 86),(R u46 Z2122 46),Z3415,(R u86 Z891 86)⟩⟩,⟨⟨(R u7 Z339 7),Z1201,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3991⟩,⟨Z535,Z1559,(R u37 Z2716 37),Z535⟩,⟨Z761,Z1852,(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124),Z761⟩,⟨Z948,(R (R Z2220 u105 105) u123 123),Z3500,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1004,(R u101 Z2317 101),Z3651⟩,⟨(R u1 Z398 1),Z1228,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4078⟩,⟨Z595,Z1606,Z2806,Z595⟩,⟨Z791,Z2011,Z3299,Z791⟩⟩,⟨⟨Z161,(R (R u86 Z1123 86) u94 94),(R u46 Z2351 46),Z3752⟩,⟨Z458,(R (R Z1390 u89 89) u123 123),(R u60 (R u50 Z2649 50) 60),Z4167⟩,⟨Z683,Z1657,Z2843,Z683⟩,⟨(R u1 Z817 1),Z2057,Z3328,(R u1 Z817 1)⟩⟩,⟨⟨Z288,(R u71 Z1167 71),Z2418,Z3948⟩,⟨Z503,(R (R (R u29 Z1473 29) u61 61) u157 157),Z2666,Z503⟩,⟨(R u71 Z733 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2888,(R u71 Z733 71)⟩,⟨Z919,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427,Z919⟩⟩,⟨⟨(R u7 Z343 7),(R Z1206 u22 22),(R Z2484 u110 110),(R (R Z4025 u26 26) u90 90)⟩,⟨(R Z545 u67 67),(R u29 Z1564 29),(R (R Z2748 u113 113) u125 125),(R Z545 u67 67)⟩,⟨Z769,Z1867,(R (R (R Z3208 u94 94) u110 110) u125 125),Z769⟩,⟨Z961,Z2253,Z3517,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z976,Z2262,Z3550⟩,⟨(R u71 Z364 71),Z1215,(R u57 (R u50 Z2493 50) 57),(R (R Z4032 u26 26) u90 90)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1571,(R u50 Z2764 50),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z775,(R u101 Z1901 101),(R (R (R Z3235 u61 61) u64 64) u191 191),Z775⟩⟩,⟨⟨(R u65 Z68 65),Z1017,(R u46 Z2336 46),Z3668⟩,⟨(R u65 Z415 65),(R u57 (R u29 Z1254 29) 57),(R (R Z2616 u59 59) u179 179),Z4136⟩,⟨(R u29 Z605 29),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2813,(R u29 Z605 29)⟩,⟨Z798,Z2030,Z3310,Z798⟩⟩,⟨⟨Z181,Z1129,Z2388,Z3810⟩,⟨Z473,Z1426,Z2654,Z473⟩,⟨(R (R Z704 u94 94) u110 110),(R u50 Z1728 50),Z2859,(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z843 65),(R u57 Z2067 57),Z3382,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 Z314 7),Z1177,(R Z2432 u103 103),Z3972⟩,⟨(R Z519 u3 3),(R (R Z1526 u22 22) u26 26),Z2692,(R Z519 u3 3)⟩,⟨(R u71 Z745 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2910,(R u71 Z745 71)⟩,⟨Z932,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3449,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z995 u28 28) u148 148),(R Z2272 u124 124),Z3632⟩,⟨(R u71 Z370 71),(R u86 Z1221 86),(R u57 Z2506 57),Z4045⟩,⟨Z574,Z1586,(R Z2777 u22 22),Z574⟩,⟨Z779,(R u46 (R u37 Z1910 37) 46),(R (R Z3260 u123 123) u125 125),Z779⟩⟩,⟨⟨Z141,Z1023,(R u46 Z2342 46),Z3691⟩,⟨Z440,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2642 u113 113) u123 123),Z4143⟩,⟨Z632,Z1639,(R Z2829 u39 39),Z632⟩,⟨Z802,(R Z2035 u39 39),Z3318,Z802⟩⟩,⟨⟨Z186,(R u7 Z1139 7),Z2401,Z3854⟩,⟨Z484,(R (R Z1446 u90 90) u124 124),(R u60 (R u50 Z2658 50) 60),Z484⟩,⟨(R u7 Z714 7),Z1749,Z2869,(R u7 Z714 7)⟩,⟨(R u50 Z868 50),(R u57 Z2080 57),Z3388,(R u50 Z868 50)⟩⟩,⟨⟨(R u71 Z330 71),Z1191,(R u46 Z2439 46),Z3982⟩,⟨Z526,(R u29 Z1556 29),(R u37 Z2703 37),Z526⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u164 164),(R u57 Z2928 57),(R u71 Z751 71)⟩,⟨(R Z943 u3 3),(R (R Z2217 u105 105) u123 123),Z3488,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1000,Z2276,Z3641⟩,⟨(R u1 Z392 1),Z1225,(R u50 Z2560 50),Z4072⟩,⟨Z591,Z1598,(R u86 Z2794 86),Z591⟩,⟨Z787,(R u101 Z1938 101),Z3293,Z787⟩⟩,⟨⟨Z158,(R u86 Z1053 86),(R u46 Z2347 46),Z3706⟩,⟨Z451,Z1384,(R (R Z2646 u113 113) u123 123),Z4158⟩,⟨(R u46 Z659 46),(R Z1654 u94 94),Z2837,(R u46 Z659 46)⟩,⟨Z809,Z2054,Z3324,Z809⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u7 Z1149 7),Z2409,Z3940⟩,⟨Z496,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u60 (R u50 Z2662 50) 60),Z496⟩,⟨(R u7 Z723 7),Z1765,(R Z2882 u184 184),(R u7 Z723 7)⟩,⟨(R u86 Z902 86),(R u46 Z2124 46),Z3417,(R u86 Z902 86)⟩⟩,⟨⟨(R u7 Z340 7),Z1202,Z2470,(R (R Z4017 u26 26) u90 90)⟩,⟨Z538,Z1560,(R (R Z2722 u61 61) u181 181),Z538⟩,⟨Z764,Z1857,Z3158,Z764⟩,⟨Z950,(R (R Z2222 u105 105) u123 123),Z3501,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1005,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3661⟩,⟨(R u1 Z401 1),(R u57 (R u29 Z1248 29) 57),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4105⟩,⟨Z596,Z1608,Z2807,Z596⟩,⟨Z794,Z2022,Z3300,Z794⟩⟩,⟨⟨(R Z163 u3 3),(R (R u86 Z1124 86) u94 94),(R u46 Z2353 46),Z3753⟩,⟨(R Z465 u26 26),(R (R Z1391 u89 89) u123 123),(R u50 Z2650 50),(R Z465 u26 26)⟩,⟨(R Z700 u110 110),(R Z1658 u94 94),Z2845,(R Z700 u110 110)⟩,⟨(R u1 Z819 1),(R Z2058 u103 103),Z3351,(R u1 Z819 1)⟩⟩,⟨⟨(R u86 Z290 86),(R u71 Z1171 71),Z2420,Z3951⟩,⟨Z509,(R u29 Z1503 29),(R u60 Z2667 60),Z509⟩,⟨(R u71 Z736 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2902,(R u71 Z736 71)⟩,⟨Z921,(R (R Z2165 u105 105) u110 110),Z3430,Z921⟩⟩,⟨⟨(R u7 Z344 7),(R u86 Z1209 86),(R Z2485 u110 110),(R (R Z4026 u26 26) u90 90)⟩,⟨Z546,(R u29 Z1565 29),Z2753,Z546⟩,⟨Z770,Z1868,Z3211,Z770⟩,⟨(R Z969 u67 67),Z2254,Z3519,(R Z969 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z982,Z2264,Z3551⟩,⟨(R u71 Z367 71),Z1217,(R u57 (R u50 Z2497 50) 57),(R (R Z4033 u26 26) u90 90)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1572,(R u50 Z2765 50),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z776,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3257,Z776⟩⟩,⟨⟨(R u65 Z69 65),Z1018,(R u46 Z2339 46),Z3670⟩,⟨(R u65 Z418 65),Z1341,(R (R Z2618 u59 59) u179 179),Z4138⟩,⟨(R Z621 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2815,(R Z621 u5 5)⟩,⟨Z799,Z2031,(R Z3311 u124 124),Z799⟩⟩,⟨⟨Z182,(R u7 Z1132 7),Z2389,Z3820⟩,⟨Z477,Z1428,(R u60 Z2655 60),Z477⟩,⟨(R u7 Z707 7),(R u50 Z1729 50),Z2862,(R u7 Z707 7)⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z3384,(R u65 Z849 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,(R Z2434 u103 103),Z3976⟩,⟨Z522,Z1553,(R (R Z2694 u114 114) u124 124),Z522⟩,⟨(R u71 Z746 71),Z1818,Z2911,(R u71 Z746 71)⟩,⟨Z935,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3469,Z935⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z996 u28 28) u148 148),(R Z2273 u124 124),Z3633⟩,⟨Z386,(R u86 Z1222 86),(R u50 Z2547 50),Z4046⟩,⟨Z577,Z1588,(R u86 Z2783 86),Z577⟩,⟨Z780,(R u46 (R u37 Z1913 37) 46),(R Z3262 u123 123),Z780⟩⟩,⟨⟨Z155,(R u29 Z1041 29),(R u46 Z2343 46),Z3696⟩,⟨Z441,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2643 u113 113),Z4145⟩,⟨(R (R Z651 u69 69) u93 93),Z1641,(R Z2830 u39 39),(R (R Z651 u69 69) u93 93)⟩,⟨Z803,Z2048,Z3319,Z803⟩⟩,⟨⟨Z187,(R u7 Z1145 7),(R Z2404 u39 39),Z3866⟩,⟨(R Z490 u90 90),(R u29 Z1448 29),(R u50 Z2659 50),(R Z490 u90 90)⟩,⟨(R u7 Z716 7),Z1753,Z2875,(R u7 Z716 7)⟩,⟨(R u50 Z880 50),(R Z2086 u33 33),Z3390,(R u50 Z880 50)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1199,Z2444,Z3987⟩,⟨Z529,(R u29 Z1557 29),(R u37 Z2710 37),Z529⟩,⟨Z758,(R (R Z1843 u44 44) u164 164),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z758⟩,⟨Z945,(R Z2218 u105 105),Z3495,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1001,(R u46 (R u37 Z2278 37) 46),Z3644⟩,⟨(R u1 Z395 1),Z1226,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4075⟩,⟨Z593,(R Z1600 u93 93),(R u86 Z2795 86),Z593⟩,⟨Z788,(R u101 Z1941 101),Z3294,Z788⟩⟩,⟨⟨Z159,(R (R Z1075 u69 69) u93 93),(R u46 Z2348 46),Z3742⟩,⟨Z453,(R Z1388 u89 89),Z2647,Z4163⟩,⟨(R u46 Z665 46),(R Z1655 u94 94),Z2839,(R u46 Z665 46)⟩,⟨Z811,Z2055,Z3325,Z811⟩⟩,⟨⟨(R u86 Z285 86),(R u71 Z1163 71),Z2411,(R (R Z3942 u26 26) u90 90)⟩,⟨Z497,(R (R (R u29 Z1470 29) u61 61) u157 157),(R u60 Z2664 60),Z497⟩,⟨(R u7 Z725 7),Z1773,(R (R Z2884 u64 64) u184 184),(R u7 Z725 7)⟩,⟨Z917,Z2126,Z3424,Z917⟩⟩,⟨⟨(R u7 Z341 7),(R Z1203 u22 22),(R Z2482 u110 110),(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z540 u67 67),Z1562,(R u101 Z2729 101),(R Z540 u67 67)⟩,⟨Z765,Z1865,(R u46 Z3178 46),Z765⟩,⟨Z952,Z2250,Z3505,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1008,(R u46 Z2330 46),Z3663⟩,⟨(R u1 Z402 1),(R u57 Z1250 57),Z2594,Z4106⟩,⟨Z597,Z1609,Z2808,Z597⟩,⟨Z795,Z2025,Z3304,Z795⟩⟩,⟨⟨(R Z164 u3 3),(R (R u86 Z1126 86) u94 94),Z2382,Z3754⟩,⟨(R Z466 u26 26),(R Z1392 u123 123),(R u50 Z2651 50),(R Z466 u26 26)⟩,⟨(R (R Z701 u94 94) u110 110),Z1712,Z2847,(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z821 1),(R Z2059 u103 103),Z3352,(R u1 Z821 1)⟩⟩,⟨⟨(R u86 Z293 86),(R u71 Z1172 71),Z2424,Z3959⟩,⟨Z512,(R u29 Z1504 29),Z2679,Z512⟩,⟨(R u71 Z739 71),Z1799,Z2904,(R u71 Z739 71)⟩,⟨Z922,Z2170,Z3443,Z922⟩⟩,⟨⟨(R Z360 u136 136),(R u86 Z1210 86),Z2486,(R (R Z4027 u26 26) u90 90)⟩,⟨Z547,(R u29 Z1566 29),(R u50 Z2754 50),Z547⟩,⟨Z771,Z1869,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z771⟩,⟨Z970,Z2256,Z3524,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z992 u28 28) u148 148),Z2267,Z3598⟩,⟨(R u71 Z368 71),(R u86 Z1219 86),(R u57 Z2499 57),Z4041⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1584,Z2767,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z777,(R u46 (R u37 Z1907 37) 46),(R (R Z3258 u123 123) u125 125),Z777⟩⟩,⟨⟨(R u65 Z70 65),Z1021,(R u46 Z2340 46),Z3689⟩,⟨(R u65 Z424 65),Z1355,(R (R Z2619 u59 59) u179 179),Z4139⟩,⟨Z626,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2817,Z626⟩,⟨Z800,(R Z2033 u39 39),(R Z3315 u124 124),Z800⟩⟩,⟨⟨Z184,(R u7 Z1135 7),Z2392,Z3823⟩,⟨Z479,Z1437,(R u60 Z2656 60),Z479⟩,⟨(R u7 Z710 7),(R u50 Z1732 50),Z2863,(R u7 Z710 7)⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 Z2074 57),Z3385,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 Z320 71),Z1187,Z2435,Z3979⟩,⟨Z523,(R u29 Z1554 29),(R (R Z2699 u114 114) u124 124),Z523⟩,⟨(R u71 Z748 71),Z1822,(R u57 Z2926 57),(R u71 Z748 71)⟩,⟨(R Z938 u3 3),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3470,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z997,(R Z2274 u124 124),Z3635⟩,⟨Z387,(R u86 Z1223 86),(R u50 Z2548 50),Z4070⟩,⟨Z579,Z1589,(R u86 Z2788 86),Z579⟩,⟨Z782,(R u101 Z1934 101),(R (R Z3263 u123 123) u125 125),Z782⟩⟩,⟨⟨Z156,(R (R Z1046 u5 5) u22 22),(R u46 Z2345 46),Z3701⟩,⟨Z444,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2644 u113 113) u123 123),Z4146⟩,⟨Z652,Z1642,(R Z2832 u39 39),Z652⟩,⟨Z804,Z2051,Z3321,Z804⟩⟩,⟨⟨(R Z190 u67 67),(R u7 Z1146 7),(R Z2406 u39 39),Z3868⟩,⟨Z493,(R u29 Z1449 29),(R u50 Z2660 50),Z493⟩,⟨(R u7 Z720 7),(R (R Z1761 u97 97) u114 114),(R (R Z2880 u64 64) u184 184),(R u7 Z720 7)⟩,⟨(R (R Z885 u22 22) u26 26),Z2117,Z3413,(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z334,Z1200,(R u46 Z2450 46),Z3990⟩,⟨Z531,Z1558,(R u37 Z2712 37),Z531⟩,⟨Z759,(R (R Z1844 u44 44) u164 164),(R u122 (R u121 Z2978 121) 122),Z759⟩,⟨Z947,(R (R Z2219 u105 105) u123 123),Z3496,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1002,(R u46 (R u37 Z2285 37) 46),Z3645⟩,⟨(R u1 Z396 1),Z1227,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4077⟩,⟨Z594,(R Z1603 u93 93),(R u86 Z2799 86),Z594⟩,⟨Z790,(R Z1957 u110 110),Z3298,Z790⟩⟩,⟨⟨Z160,(R u86 Z1118 86),(R u46 Z2349 46),Z3746⟩,⟨Z455,(R (R Z1389 u89 89) u123 123),(R u50 Z2648 50),Z4164⟩,⟨(R u46 Z671 46),(R Z1656 u94 94),Z2841,(R u46 Z671 46)⟩,⟨(R u1 Z814 1),Z2056,Z3327,(R u1 Z814 1)⟩⟩,⟨⟨(R u86 Z287 86),(R u71 Z1165 71),Z2414,Z3945⟩,⟨Z499,(R (R (R u29 Z1472 29) u61 61) u157 157),(R u60 Z2665 60),Z499⟩,⟨(R Z728 u143 143),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2885 u64 64) u184 184),(R Z728 u143 143)⟩,⟨Z918,(R u46 Z2135 46),Z3425,Z918⟩⟩,⟨⟨(R u7 Z342 7),(R Z1205 u22 22),(R Z2483 u110 110),(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z541 u67 67),Z1563,(R u101 Z2742 101),(R Z541 u67 67)⟩,⟨Z768,Z1866,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z768⟩,⟨Z958,Z2251,Z3506,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1011,(R u46 Z2332 46),Z3665⟩,⟨(R u1 Z405 1),(R u57 Z1251 57),Z2606,Z4110⟩,⟨Z598,Z1620,Z2810,Z598⟩,⟨Z796,Z2028,Z3305,Z796⟩⟩,⟨⟨Z178,(R (R u86 Z1127 86) u94 94),Z2383,Z3756⟩,⟨Z467,(R (R Z1393 u89 89) u123 123),(R u60 Z2652 60),Z467⟩,⟨(R (R Z702 u94 94) u110 110),(R u50 Z1724 50),Z2850,(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z823 1),(R Z2060 u103 103),Z3359,(R u1 Z823 1)⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1174 71),Z2427,(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z514 u3 3),(R u29 Z1510 29),Z2680,(R Z514 u3 3)⟩,⟨(R u71 Z740 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2907,(R u71 Z740 71)⟩,⟨Z924,Z2181,Z3445,Z924⟩⟩,⟨⟨(R u71 Z362 71),(R u86 Z1212 86),(R Z2487 u110 110),(R (R Z4029 u26 26) u90 90)⟩,⟨Z548,(R u29 Z1568 29),Z2755,Z548⟩,⟨Z772,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z772⟩,⟨Z971,Z2258,Z3525,Z971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289522 ok2289522)
