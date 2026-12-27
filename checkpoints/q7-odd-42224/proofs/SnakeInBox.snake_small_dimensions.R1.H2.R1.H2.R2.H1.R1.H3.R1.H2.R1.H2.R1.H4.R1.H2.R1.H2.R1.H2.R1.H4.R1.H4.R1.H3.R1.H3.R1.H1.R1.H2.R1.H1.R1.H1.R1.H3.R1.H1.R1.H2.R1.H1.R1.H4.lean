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
private def s2289484 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1695916) (lf 286739) (lf 286739)) (lf 2617548835) (lf 1630279) (lf 8389533805)) (node (node (lf 918828891648401540) (lf 14362001487) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118005452542083208) (lf 62128917192781) (lf 69826438225983)) (node (lf 30238650343447) (lf 106114751766673) (lf 8389402709) (lf 3162411)) (node (lf 720662262378037388) (lf 35738356244511) (lf 59380607778852) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (lf 11342749859) (lf 114912455614601) (lf 61030076833839)) (node (node (lf 927837191354318982) (lf 17046683732) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 8265082710607389065360) (lf 141303419248833)) (node (lf 6715326495144419672198) (lf 1351829) (lf 69825364451415) (lf 3277119)) (node (lf 3468267126628559306774) (lf 96114251522628260181950494) (lf 127558852591782) (lf 13087473688))) (node (node (node (lf 1237127) (lf 17046683706) (lf 1237127) (lf 1237127)) (lf 10846928735012546469922) (lf 876635) (lf 9372026984762365821102)) (node (lf 7674638256168252833928) (lf 7449468967) (lf 51682885648406) (lf 3350935)) (node (lf 119307817394327) (lf 855785096552431766) (lf 9371954918371161129118) (lf 3211601)) (node (lf 53330676293663) (lf 35738356162593) (lf 7584161833) (lf 13087506460))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 893005) (lf 141303419347177)) (node (lf 46731190542357) (lf 35737416572945) (lf 119311374549144) (lf 3162395)) (node (lf 87421711769747) (lf 33539064487979) (lf 1153045214564843680) (lf 3309933)) (node (lf 123708011454623) (lf 1153027620231119024) (lf 1925227) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 15436447846) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 1468229559387799623) (lf 13429788193594314408012)) (node (node (lf 385055) (lf 15436734566) (lf 385055) (lf 385055)) (lf 58827831861283) (lf 53331750363153) (lf 69826371108926)) (node (lf 47832447049751) (lf 132504104607913) (lf 8389304397) (lf 3309867)) (node (lf 87971467526284) (lf 69823350956087) (lf 56631493189671) (lf 14362402902))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 11342749829) (lf 128107668971721) (lf 110621361578709332567638062)) (node (node (lf 5435957257) (lf 14362312790) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907596) (lf 5839151123) (lf 1157564758318907584)) (node (lf 18143619768341) (lf 34638307680279) (lf 105785658228184424664121374) (lf 3195205)) (node (lf 10671579287) (lf 140200686117039) (lf 7584161895) (lf 10201235480))) (node (node (node (lf 22541129293829) (lf 13893107776) (lf 22541129293829) (lf 22541129293829)) (lf 100616656707747) (lf 1925325) (lf 62129856716849)) (node (lf 1812127763) (lf 16040468655) (lf 122060287959238) (lf 3211535)) (node (lf 119309428072601) (lf 12416639129) (lf 6510338081) (lf 3277139)) (node (lf 35736342732817) (lf 35738289143840) (lf 7584161865) (lf 10469670940))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372964) (lf 15906480325) (lf 9445818464107210014896)) (node (lf 86321931657363) (lf 11215908654132681310224) (lf 745555) (lf 3326235)) (node (lf 119857371898002) (lf 270248416591036442) (lf 876643) (lf 3309935)) (node (lf 106113677893777) (lf 1614019) (lf 7449960547) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 12214288438) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 1302673) (lf 1695868) (lf 1302673) (lf 1302673)) (lf 129204361732267) (lf 101553901350691461298487312) (lf 140754603065566)) (node (lf 100615582834835) (lf 3959873587) (lf 12839366270349736509468) (lf 3309873)) (node (lf 4228128799) (lf 34638576148511) (lf 468430992672604198) (lf 1106044))) (node (node (node (lf 10000375941) (lf 647226) (lf 10000375941) (lf 10000375941)) (lf 25841275035683) (lf 8560262142083443769540) (lf 132507192090799)) (node (node (lf 2951695242168969035784) (lf 15033401440) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719403) (lf 46734814781461) (lf 3195139)) (node (lf 17593863946260) (lf 34088551858198) (lf 140202833862871) (lf 3342663)) (node (lf 14966579351) (lf 864796144030826654) (lf 7584161895) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 1925315) (lf 508967238012370992)) (node (lf 10134659219) (lf 12819226791) (lf 999917878962077846) (lf 3326223)) (node (lf 7969822186296669536392) (lf 12953526441) (lf 123710025179345) (lf 3342685)) (node (lf 53330676293657) (lf 106115691389089) (lf 132506789404873) (lf 131951865233436))) (node (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824421) (lf 647239) (lf 9445818463007429755056)) (node (lf 10537345173) (lf 106114751783085) (lf 14967070875) (lf 3326241)) (node (lf 2214830101) (lf 68723570860061) (lf 7181459491) (lf 3219847)) (node (lf 123705863905425) (lf 5704851525) (lf 16040960235) (lf 11275305000)))) (node (node (node (node (lf 1089541) (lf 12214460470) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 360328107062231048) (lf 69826572574823)) (node (node (lf 1433735) (lf 15033172052) (lf 1433735) (lf 1433735)) (lf 95119232770189) (lf 132506252353737) (lf 140203706269886)) (node (lf 118209782161559) (lf 3959840787) (lf 69825498701915) (lf 3277117)) (node (lf 6375596059) (lf 69823216672815) (lf 131407143297191) (lf 11543969816))) (node (node (node (lf 13221666949) (lf 15033172026) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 8560262142083443753096) (lf 140203773485287)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 52232641470487) (lf 3260675)) (node (lf 88520954929301) (lf 855785096552431766) (lf 122610245099679) (lf 3260747)) (node (lf 18144022470681) (lf 1144019320927797406) (lf 7047274537) (lf 11544002588))) (node (node (node (lf 9740205143287027277828) (lf 13423370312) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875364007) (lf 663629) (lf 141303419363561)) (node (lf 15944596496403) (lf 1450033) (lf 119311441666201) (lf 3211543)) (node (lf 32437673615379) (lf 864792845495894168) (lf 141302345375905) (lf 3318163)) (node (lf 106113677910173) (lf 141300197695665) (lf 131957033582792) (lf 100066832859176))) (node (node (node (lf 112711552868493) (lf 13422788680) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 1695943) (lf 6577340466)) (node (lf 1237015) (lf 132504104607919) (lf 8389353557) (lf 3211559)) (node (lf 88521223397517) (lf 1423205656265465884) (lf 7315431461) (lf 1409159)) (node (lf 8265006124671624773776) (lf 5704818693) (lf 1941613) (lf 12886310976))))) (node (node (node (node (node (lf 141839281831940) (lf 1409108) (lf 141839281831940) (lf 141839281831940)) (lf 2885984291) (lf 56630687899719) (lf 7584194637)) (node (node (lf 253969) (lf 15033172047) (lf 253969) (lf 253969)) (lf 8560118009301034123400) (lf 53331750395921) (lf 8523726942)) (node (lf 47830836387863) (lf 132504104607917) (lf 6510256157) (lf 3195179)) (node (lf 87971467575444) (lf 69823350956091) (lf 1892455) (lf 1105999))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 128107668906183) (lf 69826438324271)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 5839167571) (lf 141304291786976)) (node (lf 7895918115861830975622) (lf 12349374612) (lf 52232909938719) (lf 3309887)) (node (lf 10805829787) (lf 106115691372719) (lf 1071984270166769830) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 13087801408) (lf 1368199) (lf 1368199)) (lf 10847144907794660253730) (lf 1486246157188972620) (lf 1974385)) (node (lf 1204243) (lf 7449600047) (lf 47834259308566) (lf 3178761)) (node (lf 119307280507017) (lf 104465886920854) (lf 9371954918370892693662) (lf 3244369)) (node (lf 18143888220177) (lf 35738221944865) (lf 860233) (lf 109961632350236))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 14027432133) (lf 141303419314385)) (node (lf 46730922074117) (lf 62126769446953) (lf 123159866572952) (lf 3195163)) (node (lf 120407194837147) (lf 279256166205636650) (lf 9445746397715736690848) (lf 3211631)) (node (lf 88521223381137) (lf 1153027620231119008) (lf 7449976939) (lf 11274936360)))) (node (node (node (node (lf 1597573) (lf 16107536496) (lf 1597573) (lf 1597573)) (lf 6644129827) (lf 127008023060679) (lf 132507057873069)) (node (node (lf 647215) (lf 16107044943) (lf 647215) (lf 647215)) (lf 1342104577880973346) (lf 62128917192721) (lf 141304358887615)) (node (lf 10256632915856673923090) (lf 132503030800529) (lf 5704884253) (lf 3326251)) (node (lf 1302559) (lf 69823350956079) (lf 61029808136231) (lf 15033491552))) (node (node (node (lf 10000343173) (lf 12885426234) (lf 10000343173) (lf 10000343173)) (lf 11611185285) (lf 119311039013001) (lf 110621361574202983892762670)) (node (node (lf 3288604689) (lf 139652339056726) (lf 3288604689) (lf 3288604689)) (lf 1062944631225090188) (lf 12470404365078758055954) (lf 141303352131776)) (node (lf 13745439023113) (lf 30239992635415) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 12819095707) (lf 140200686117023) (lf 860263) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 12885590080) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 1794255) (lf 62129722499121)) (node (lf 3422740499) (lf 11745452199) (lf 999917878962077846) (lf 3244303)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 53332689952801) (lf 3178845)) (node (lf 53330676293661) (lf 292768064666468384) (lf 7584161833) (lf 117658213859356))) (node (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468396903785332744) (lf 1062963875027648652) (lf 8892402629997261095088)) (node (lf 10268876947) (lf 11216124826914795094032) (lf 745499) (lf 3178785)) (node (lf 1286173) (lf 279255615845777434) (lf 811043) (lf 3342703)) (node (lf 123705863938193) (lf 1630403) (lf 7449960491) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 1646665) (lf 62129856929895)) (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 132505178579145) (lf 140754603065534)) (node (lf 118207768879251) (lf 3691405347) (lf 12839492374438240419868) (lf 3178813)) (node (lf 6375612447) (lf 69823216705591) (lf 495453140528185382) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 1695802) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 7969930299079227113608) (lf 140203907735783)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 5704818709) (lf 3219847)) (node (lf 13745371906056) (lf 30239925518358) (lf 123710025162911) (lf 3162443)) (node (lf 14966841503) (lf 1144019871287656622) (lf 62129454243913) (lf 10201563160))) (node (node (node (lf 40133852274697) (lf 131954281152576) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360931) (lf 1925339) (lf 508966138500743216)) (node (lf 10403111059) (lf 16040452263) (lf 122060220711062) (lf 3227925)) (node (lf 7969822190145161576584) (lf 12953526425) (lf 123710025113761) (lf 3211615)) (node (lf 53330676293649) (lf 141300197744825) (lf 132506789404841) (lf 10469998620))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 92919941079177) (lf 778319) (lf 811091)) (node (lf 10268876933) (lf 132503030849709) (lf 14899962010) (lf 3178789)) (node (lf 4093911069) (lf 68723839311901) (lf 7315677253) (lf 10201653272)) (node (lf 123708011454617) (lf 46734143692805) (lf 15906726059) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 13893025846) (lf 1409359877) (lf 1409359877)) (lf 2751766533) (lf 468414498119122952) (lf 62129856897071)) (node (node (lf 1433759) (lf 15435874388) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 123709085524113) (lf 141304358904033)) (node (lf 100615985488019) (lf 12416491669) (lf 69825498701911) (lf 3309885)) (node (lf 4228112407) (lf 69823216672799) (lf 130857454854342) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 15435874362) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 745549) (lf 140203773485231)) (node (node (lf 11879587985) (lf 16107143280) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 47834326425623) (lf 3285391)) (node (lf 84122774184073) (lf 104465954168998) (lf 140202699612319) (lf 3293515)) (node (lf 35736342749213) (lf 1581121) (lf 57731273269289) (lf 100066027552796))) (node (node (node (lf 9740205152083120300036) (lf 1695939) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6715398561535624495238) (lf 7315529805) (lf 141303419363537)) (node (lf 46730922074131) (lf 35737416622121) (lf 123709622395033) (lf 3227927)) (node (lf 50031738707987) (lf 34638710399027) (lf 1153045214564909264) (lf 3342687)) (node (lf 123705863954589) (lf 141300197695649) (lf 131957033582760) (lf 11274764328))) (node (node (node (lf 95118293049477) (lf 139651399532616) (lf 95118293049477) (lf 95118293049477)) (lf 6789194545579406164104) (lf 1827023) (lf 8389500989)) (node (lf 17044108140563) (lf 106114751766697) (lf 6107602973) (lf 3227943)) (node (lf 86322065875085) (lf 1564735) (lf 59380608024644) (lf 12214919222)) (node (lf 8265006124671624741008) (lf 11953868503918762827780) (lf 7584194667) (lf 1597612))))) (node (node (node (node (node (lf 1106053) (lf 14362706006) (lf 1106053) (lf 1106053)) (lf 3422855203) (lf 1468220762757857351) (lf 68727060930637)) (node (node (lf 385041) (lf 15034081376) (lf 385041) (lf 385041)) (lf 8560118009301034107016) (lf 62127843418129) (lf 8523726910)) (node (lf 47832447000599) (lf 132503030833297) (lf 8389402701) (lf 3244331)) (node (lf 87971467575436) (lf 35738356211759) (lf 61029808365639) (lf 1695879))) (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 11611218085) (lf 119310502125705) (lf 69826438291503)) (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 6107603027) (lf 141304291786944)) (node (lf 7896026205551422750854) (lf 1499191) (lf 69825364418591) (lf 3350935)) (node (lf 10805829783) (lf 106115691372703) (lf 130857387475110) (lf 10201194520))) (node (node (node (lf 1630343) (lf 109964048269376) (lf 1630343) (lf 1630343)) (lf 10847144912193109418018) (lf 1695949) (lf 62129856946257)) (node (lf 1543675923) (lf 11879702695) (lf 51682885550102) (lf 3227913)) (node (lf 119309428007063) (lf 12953526455) (lf 1843297) (lf 3342673)) (node (lf 35736342732825) (lf 292768064666468384) (lf 860201) (lf 10469629980))) (node (node (node (lf 110511187435657) (lf 16107724912) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 15906513101) (lf 132506789224625)) (node (lf 46731190509573) (lf 62125695639569) (lf 1794139) (lf 3244315)) (node (lf 120407060603027) (lf 279256166205636634) (lf 1153045214162190496) (lf 3260783)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 7315742819) (lf 13892911144)))) (node (node (node (node (lf 1204359) (lf 1409148) (lf 1204359) (lf 1204359)) (lf 3615787041520735256611) (lf 7896134315035445444742) (lf 132507057627309)) (node (node (lf 1216014783430770704) (lf 16107823216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1342130966160039970) (lf 101553310987325458780586000) (lf 141304358756543)) (node (lf 10256777031044749778962) (lf 132504104607889) (lf 8389304349) (lf 3178801)) (node (lf 2214846491) (lf 69823350956063) (lf 495453140528414790) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 1597498) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 128107132035209) (lf 132507192090855)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 5704933445) (lf 3162371)) (node (lf 18143619768329) (lf 34638307581975) (lf 123710025195735) (lf 3211591)) (node (lf 14966579355) (lf 140200551833775) (lf 7047274569) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 117660629778496) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 1925327) (lf 508967238281003088)) (node (lf 5570224147) (lf 12819226795) (lf 122060287959190) (lf 3260687)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 6510223393) (lf 3244381)) (node (lf 35736342700049) (lf 35738289045536) (lf 62129453998121) (lf 123155772080156))) (node (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277372936) (lf 1695823) (lf 9445818464107209818288)) (node (lf 10537312403) (lf 11216124835161333678096) (lf 6376087635) (lf 3211553)) (node (lf 2214830107) (lf 35738222026781) (lf 7181492323) (lf 3252619)) (node (lf 123708011454621) (lf 1613893) (lf 7181459499) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 13087719478) (lf 1597603) (lf 1597603)) (lf 93469629776035) (lf 40136939708425) (lf 69826572574827)) (node (node (lf 1695889) (lf 17047347326) (lf 1695889) (lf 1695889)) (lf 128654538793122) (lf 132506252353741) (lf 140754602934462)) (node (lf 100615985504407) (lf 3691405331) (lf 1826911) (lf 3195197)) (node (lf 2080595991) (lf 69823216705583) (lf 495452590436827174) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 688186) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 8560262138234951729288) (lf 132507192058031)) (node (node (lf 14026940557) (lf 131956831289446) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 46734747664404) (lf 3227907)) (node (lf 17593863946248) (lf 34088551759894) (lf 140202833862815) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1144019871287656606) (lf 62129454243881) (lf 139648178307096))) (node (node (node (lf 40134926016521) (lf 12885917760) (lf 40134926016521) (lf 40134926016521)) (lf 127005338427555) (lf 1053962173398220994) (lf 141303419363565)) (node (lf 84672462880915) (lf 16040583343) (lf 123709622509769) (lf 3277077)) (node (lf 7969822190145161560200) (lf 12416524441) (lf 141302345490593) (lf 3244383)) (node (lf 87046200935750735069642768) (lf 141300197744817) (lf 128108608430249) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 909391) (lf 811059)) (node (lf 10537312389) (lf 106114751783081) (lf 6510305365) (lf 3227941)) (node (lf 4093878293) (lf 1423172670715281436) (lf 7315677221) (lf 10470088732)) (node (lf 123708011454609) (lf 4899512325) (lf 16040943787) (lf 12215222326)))) (node (node (node (node (lf 2483101701) (lf 12214501430) (lf 2483101701) (lf 2483101701)) (lf 1315073083908046852) (lf 468418346611163144) (lf 69826572574767)) (node (node (lf 1695903) (lf 16107044948) (lf 1695903) (lf 1695903)) (lf 97318390243469) (lf 132505178546321) (lf 141304358904001)) (node (lf 118209782145171) (lf 1515685) (lf 53332690001951) (lf 3326269)) (node (lf 6375596055) (lf 96114251527134608856825886) (lf 130857454854310) (lf 10201022488))) (node (node (node (lf 7231862348606289805445) (lf 16107044922) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 876621) (lf 140203773452463)) (node (node (lf 14027071633) (lf 139654083887216) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 52232641372183) (lf 3293443)) (node (lf 119307280507029) (lf 104465954168982) (lf 140202699579551) (lf 3342667)) (node (lf 35736342749209) (lf 35738356260913) (lf 925801) (lf 10469457948))) (node (node (node (lf 92918464454789) (lf 1597524) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 630853) (lf 141303419363505)) (node (lf 46731190509587) (lf 62125695688745) (lf 123159866687688) (lf 3277079)) (node (lf 10404368998033204142098) (lf 34638710399019) (lf 1013431976446263456) (lf 3178861)) (node (lf 106113677910169) (lf 141300197630113) (lf 128108541313192) (lf 105564391079976))) (node (node (node (lf 112711552966797) (lf 688207) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 1958095) (lf 8389492796)) (node (lf 30238247673875) (lf 97318390276241) (lf 8389353501) (lf 3309863)) (node (lf 88521223348365) (lf 35738356244535) (lf 59380608024612) (lf 1105978)) (node (lf 8265006124671490523280) (lf 112163609419970) (lf 68727060930667) (lf 13423181896))))) (node (node (node (node (node (lf 1204357) (lf 15033794656) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 1468229558850879559) (lf 8389501005)) (node (node (lf 647185) (lf 15435874383) (lf 647185) (lf 647185)) (lf 1400875) (lf 62128917192777) (lf 8523595838)) (node (lf 47832446984211) (lf 106114751733905) (lf 8389402653) (lf 3260715)) (node (lf 86321998758028) (lf 35738356211743) (lf 61029808365607) (lf 1106004))) (node (node (node (lf 4630814725) (lf 12214829110) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 128107668906181) (lf 110620845065368920025317422)) (node (node (lf 3288473609) (lf 131955757547606) (lf 3288473609) (lf 3288473609)) (lf 8707655931444491223180) (lf 5704933395) (lf 141304291655872)) (node (lf 1253401) (lf 34638307680295) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 12819112095) (lf 140200686117047) (lf 1908841) (lf 13892780056))) (node (node (node (lf 1122313) (lf 12885549120) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1794253) (lf 62129856946225)) (node (lf 1812111379) (lf 12819243183) (lf 122609976533143) (lf 3162383)) (node (lf 88520954912905) (lf 12416639145) (lf 6510338129) (lf 3227987)) (node (lf 53328528777241) (lf 35738289143856) (lf 7047028777) (lf 13892812828))) (node (node (node (lf 110512261177481) (lf 1597564) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 14027432077) (lf 9445818464107210014928)) (node (lf 10182981046450943836164) (lf 62126769446929) (lf 778331) (lf 3277083)) (node (lf 119857371906203) (lf 279256166205571098) (lf 843875) (lf 3285391)) (node (lf 123705863938201) (lf 1153027619828400288) (lf 7315742763) (lf 11274977320)))) (node (node (node (node (lf 1335431) (lf 17047060606) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 8486430125394151096454) (lf 131957302051020)) (node (node (lf 1187975) (lf 1015887) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 140203773386943)) (node (lf 10256777044239291965458) (lf 8855234388183685070992) (lf 8389238813) (lf 3211569)) (node (lf 2214846487) (lf 34638576148527) (lf 495453140528414758) (lf 16107233392))) (node (node (node (lf 13221568645) (lf 13422362682) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 128107668906121) (lf 140203907735787)) (node (node (lf 5436219409) (lf 131956428636256) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 5704933397) (lf 3187075)) (node (lf 18143619751945) (lf 34088551858214) (lf 140202833862875) (lf 3227975)) (node (lf 12819095703) (lf 140200551833759) (lf 7047274537) (lf 126454038577176))) (node (node (node (lf 40134925950981) (lf 123158187999296) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 1794243) (lf 508967238281003056)) (node (lf 3025491222364862709779) (lf 16040452267) (lf 118761685827734) (lf 3293455)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 53332622835744) (lf 3277149)) (node (lf 53328528744465) (lf 35738154827808) (lf 7047028777) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 13422461000) (lf 1155085) (lf 1155085)) (lf 468400752277356552) (lf 663631) (lf 9445818464106941382832)) (node (lf 86321931657349) (lf 97318524526761) (lf 6376087579) (lf 3277089)) (node (lf 1946378261) (lf 68723839311931) (lf 6913024035) (lf 3187075)) (node (lf 106113677861009) (lf 46734412161093) (lf 495455339820105770) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 468418346611163204) (lf 62129856929839)) (node (node (lf 1302663) (lf 14362001492) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 132505178579089) (lf 1153061708313116862)) (node (lf 118208171548823) (lf 3959840803) (lf 53332690034775) (lf 3244349)) (node (lf 4228112411) (lf 69823216705567) (lf 131407277777095) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 14362001466) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 8560262142083443769480) (lf 140203907735727)) (node (node (lf 10805715081) (lf 15436054630) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 1761367) (lf 3252619)) (node (lf 17593863929864) (lf 105015642742935) (lf 140202699612375) (lf 3244363)) (node (lf 1318945) (lf 1144019871287591070) (lf 7047274569) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 139650862661696) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 1679437) (lf 132507192107217)) (node (lf 1220629) (lf 8781505959783715651750) (lf 123709622509721) (lf 3326229)) (node (lf 1269787) (lf 106115288604825) (lf 141302345441489) (lf 3277151)) (node (lf 87046201075363972919820304) (lf 141300197744801) (lf 132506789159081) (lf 11544100904))) (node (node (node (lf 112710479126669) (lf 131954818023496) (lf 112710479126669) (lf 112710479126669)) (lf 101716168335497) (lf 1712335) (lf 679987)) (node (lf 702645114753925252) (lf 132503030849705) (lf 8389402715) (lf 3309861)) (node (lf 88521223397525) (lf 1423205656064114716) (lf 6644342821) (lf 11275395112)) (node (lf 8265006124671624773784) (lf 5704884293) (lf 130857723322538) (lf 1409082)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 468418346611146760) (lf 69826438324327)) (node (node (lf 1695919) (lf 1015892) (lf 1695919) (lf 1695919)) (lf 130304007577765) (lf 132506252353681) (lf 141304358772929)) (node (lf 118209782210711) (lf 1515669) (lf 69825498701855) (lf 3211583)) (node (lf 6375858207) (lf 96114251527134608588390430) (lf 1071984270166769830) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 1015866) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 876623) (lf 8855513644349823500462)) (node (node (lf 14027202705) (lf 17046683772) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 51682885648454) (lf 3326211)) (node (lf 88520954929289) (lf 101167352037526) (lf 8265145767599913156766) (lf 3178833)) (node (lf 53328528793625) (lf 35738356260897) (lf 7584161865) (lf 105563585773596))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 7315497029) (lf 132507191877809)) (node (lf 15944596496389) (lf 62126769446959) (lf 123159866687640) (lf 3326231)) (node (lf 10404369013426501156891) (lf 34638710399003) (lf 1153045214564909216) (lf 3244397)) (node (lf 123705863954585) (lf 869299194036617376) (lf 131957033337000) (lf 13087604776))) (node (node (node (lf 918820095555379332) (lf 1695828) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 1712209) (lf 2089087)) (node (lf 47830433718291) (lf 132503030833321) (lf 6510256205) (lf 3326247)) (node (lf 720662262378037388) (lf 35738356244527) (lf 57181181870116) (lf 12886007872)) (node (lf 1335331) (lf 112163408068740) (lf 8389501035) (lf 1409103))))))
set_option maxRecDepth 524288 in
private def p2289484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0437f42c781760b1a543c6750af92a1608e833c9507136c0a74a818a62126426a855a94ff187c121465f8a6a158432f869694fb0c1417980a08dcb17d414a46b582ba000c35a86e4876b145434343b3876a026c1d947358886189c39a87710ec529ee26d84990ab929e628a84c894ef047c19e4a758082010c1a14a738232132a4e2c9c502a928a64198a2894e3268c0a74a6f80d20552536c9a3029929ae25184a7021929a629285211235299e34e86330cd11bae04686c70ede1baa532c09301220ee2531c6390d2529861bd83308e4311fc308865089a3102c268439d873a1c8404646cd8ece1b3225ec4bd0b21297e2fc82ac94bb08bc2d1c6110b45241618181e91209296e41c88410a3620da482c49d120929661818a578d420f9a52ac60d0cd90ffe1f483fe94a71744319866e94a306dc1f24a4f8c5e182c3364a4d92ae028417883e49497102c2644a498ae619e2523c673096215fa522c22f04f9254e19e833b022a254a521c11102952906126833a926b0f8c1f381af126928fe1d283a3014128f61bd88fc9477010c02285a29217242c2e785b70fd9242e48587e094731ddc2e78780946f0c1c49a4a35875a0ebc0504a3380c60302518c4a3098528be023826a945b010402284d2945718cc3484a298efa0282513c0f90a2a1332512c24f0c6a1672511c0670505288631985d10b39287e03a81e303111ab63b786ad00051cae3b6872a943b04140994a1b81f2130a50cc0fd02651b163b686c4942f213c280884a942b18cc2cd493b869624ea0a3c0b70056051c0354a1386a20c8a39ec73d08852846117834292730cfc19e82d11271283e0168322941b0b2c1a14a0b91ba2102504c37b0685281e06b8136940b0fc425a4a038ada15bc4724a018816166a4ffc10101fa23a24fec22f067d272e1f889ca93f7121c20f49f98a2a134a4fbc601138d27d6117826c93e7092448c49f1820a0cc24f7c4030b21236e18082f101410ba617488db011927b608281308d931b2404649eb880627a62b3858c93cf06b40b449e58476276a4f1c48f13c3023439f876f0d8d277e1b6891293bb124c33849db86220df419749d984a20cea4ebc2d10771275609b813100a21aca4e9c223101d27461bd833c939f089440749cd823a0cfa479c36d11e51cde39b844291e707141e44733888623cc39949cb8ace15ea4e4c119099d271e1f885bf0b012716023826e9387074409849a381a6268a4e0c57f137f19cc25a49bd87e224ca4ddc119067926e61bd833a936f015c09b49b583ca06224d9c119069e0cf24d8c37b05b20f7a4d7c13f04f526b6124833a8e731d3c35dc4430d761ce24d5c22f0b2126a603e82ac8d670c4407e810100061ac435986c9011a269e11b838f065d269616582130529268e0d481689343015c099499f81f204c24cec651082e184420085a493371734243841c9333046419f490387c20f9c1d58902932f08ec2dd826a932b02341d087218d9a1d9c39049938c0219f22ccc117099909fe2cc827e932306cc050498f822a02824c6c1b70791262e308859c93130e241e342f785ee028217cc30d05f202824c3c49d01410b2605d82c901411abe3578733088526162b3857c93071dc435849818822175420641fd871218642da88cc83ef07dc04881fc92ff029c05283cc92fb178c2f4857a92f706b4278854092f3128c2604977883602a420b497583ca079c427495b85f6256a4b9c393066125c61b787da92930d444a4496f8c3219324b6c40b09a525ae1b7879c92d31cd42214967844a1e624b2c7d312c70dbc3de45ed8bda0daa4b0c28d06d1257e298869492bb0e4c42b495b843e09ea360c6c10e79256628d868692af0ea41d580a092ab0a0c107828492a70934050495187121a124a7c3af06790a061288280929b18dc050494b8816133a4a4c2fb128f0894142494584920cfa4a1c3a70d2525062b385ab0afd24fe1f483eb086924f61f383df074e1a8a49dc24d126d0b1e1638939834e028249bc3a3067124d617a80a088c710dc21a846307fd24ce25184b49263102c2d0492f8db21b8e3b886e2925b0bec112835104f524ae49582fb05fe214a495c7f90612202a381c7710e05217642e80169253126421b49278f0e21fc050482d905a1df400b49258dce1c1e3b3870692470d4c1aa87dc92430c24337491f87261a1a48ec61b0c26246e04684430d921dc439a491986760cfc0d78122922f0b8c48ac6190c9d244e0e283ce922309442d0490f89e606ac1d8490d81e2060a485c5b910e9016e046805b0d8e1dbc36149098b1e19d419949078e621b4604686c10da1241603a80c0920707a4050490186060f9247fc1e103ea028247ec23b065d23ee1f684b484230ab41548211052923e60e883c891ef127c2b048f580ea0ab2479c6af11e31d7430448ef83960f22476c35107c123ae0038011045923a6001808d0d621dc436446b780061ad635b86b491cf024404983b091cb000c22186b50eda1cda471c49f061619ba470c35707cd237e1b7882e91bb0dbc33e42eb811a0bac46dc6c70ede1c3246cc2250bb9235e34d869491ab07ac0ed80a091a707b41f248d18c6e1a4a467c5d304a20a0a228c451002d233611d858f119719d419748c9820a130a463c23f0c36163a462c4c10cee0cc2461c5bd0b5622d2460c5bd1049) (q (ReplayFast.packedGroup 6 0x2aea5c1c4f516f21ca4247854f0ad214ac33c80ff17030c5c35b4b7f858219425bec04b004e09ba5bdc72916f3117425a4b77926611745bac6bb0e9e144a5b9c4e70d8e1b343a587570a4e24cc22e85128d530e0c5a98b5516860744354813716e3012c5604b6d80a204dc05680ab15be02145aa85cb04da1944137861904022db433b8311063212d4122802716df1ac437c4b6d84022ce45b5c6f90ea62d941224b698d92129c25a867907ee15a43944b6796860e4c47e8ace96cb0e4c4f88b638d0e2d862738526969b1b242e58b4c96bf0b641344b5d837a2d6e1c083c896b30b6c1bf83c696af1d4c2934b5596922c4c0984b5385c207341e64b51837a067409846a987060eec5a1867f0a8a074458289c30d520f3432182db0d9a1b740878319094e032433c8567159d2d3e5a680db01c6291c3584b4d89ea2cca5a0c1cf16812d2e25184a71307260c0874b4589de2d12589c19d16252d260c881930d0d2d1e37581d6968b032435a4b4388ea11cc3414b4180a20b9424580b0948f0c5c5234b3f8a3e2c4a523c2190ad6291c33c4b3d872a2cee30e868496672ccc33b8317063212d41fc86b096672ce458c8b3313812ce610c821b0d62129c59bc6790aee12d259acb190b022cce1fb872896630fb401e4b298fca2ca2597c22b06452cb6301873696570e0c3434b29801600540098758964f0e0c54c4b25874a0be2591c48f0a9d2c8616c83e6963f0dec1ef4b1d8c321a0a58dc54f0c921a2258cc5fb0ad215f258bc33f07a60d0a58ac6150bf6193a589c3970d0d1f7e00587de96230e0c4794b0f87ce0f8c1d288da961b08bc585c0f906852b564248ad4957b002c55e4b0987160e3435e4b0789221afc3a24b0587062562581c33b067e06bc068812296030fc420f4aff9036005400580130ef12bf6168825c95f70fb42bf4af987e215fa57bc4f509fe1cf257ac47f0ac12bce35e8af18e5e101a577c23b15db16bc575c5670b212ba62e38ae787e2270255fc00b157d2b9604686cd0e121b9c1468ae382ba0daa570c5190a3e246a56fc05115bb073c09b45cd80ae17341374adb826e04c402889fe95b3012c1354ad7894e03f40674ad5802a004c005877095a72ab441b492582ba24941464ad189de057429386e90eb52b3e342836b057a17ac04687690c4d0fce1f9841e959b120448d4acb8802132a564c5eb158f000c384828c958b06240c280ed02d124be064815d125e0432561c2e307992b061c98311157625ca55fc015002620b255ec01500261d9a55dc981065d266e02b899a8fbf00543ef4981846e260255cc7570a4d260611989fe92d311c4483840892a7024418741a98b8a1faa092c1a901a60492434c88311d1219e16f85fd1235219634383c9078e064c27385270156218e368875a90c318e42fb485f85f60d5c1ef485d8c1e0ab242dc3030d420f9242cc55f0aba126435246cb820a03f435b86b90e6e1b2c421c5690cf120562b586788ff718043f747df80261dd200bc78f002d1f063c587fa8f431e443ef47858ee61e823bcc77b0f811dc63bf87708eeb1e1c42e476f8f121dba3b6c78d0ed91d9e3ba87668ecb1e4c3b247598eee1d623a4c7790e911d1e3c087468e4b11e44c043eb808a0faa208c4790821103623c840c881f11e420744558f0a1c92204c4710811101e2388406880b11c42024015802a1152005c00b08a9004e0098454802f219400b47fb90c2005a3efc867002d1e863d080168f83205400b47719086005a3b7c85f002d1db643180168ecf1f0400b476590d2005a3acc7df002d1d263fd80168e8f216400b472590b6005a227c44f002d0fae1f5801687d30fa400b46bf8e4a1afa38ec7250e391c2e392870a8dff1c9437f46f18e4a1bc2374c7250dd11b7e39286de8daf1c9436b44438eb2110a046c7590119000e3ac80028d731d9c35c473b8ece1d92255c76d09551bee3b686fa8deb1db437a46db8eda1b6a369c76d0da51cbe3b6872e8e531dc44b446b18ee21ac238ac7710e511c063b887148d8f1dbc36346e18ede1c02367c76f0dc112ae3a384aa8d971d2425544438e76110a046c6cf01191b1e363808c8d7b1b2c04640038d7a000a35cc6b900051afe35f8002926b010449a493f869e254a39ac4750e69118e49f8462930b16ac4c2498187d626024b9c31112e518a623a8628891f11bc247462788ea189a315c4750c5514ae239852a8a4f11cc293452988e614a2246c46f091912462378490944b174c51242c988fa0b22036c03f00d901ae01f806a894311dc25041238082048a092c04102490486020812084bb010c12e463f88fa18fa12dc04304b5150623d854087fb0fa41fe464188fa190229fc47b0a7d150e23d854288230fac208440d87d61032207c3eb081d051e01f814692f711ec4bd4a9d88f611dc54e4ab792ae1a7c29a87218d2e1c842b04ab58c861a84469837b11fa0cbc34282370bd21cd2559c6191563159c2c74aaf8d3e14c42af4aad89462aae08284c095531a843e646cd8d9a0232553c10d1307000c4c186d8954b184434c4aa3894e19e2550c24f05ad1ac63588002953f017413d4a9d8aba221254dc3f108352a6630c8684952f176c21c4a958c9a194c30a82e512352a4e14982a4952318442c74a8f8a2a1a62546c3f1082d2a2e2e28a8987e21602360c2430886) (ReplayFast.packedGroup 6 0xe040de8b77101a01d40508a0d117e1a9c5898687026a14542928057115221e426a8858941b055c40682d901c6036c52386b70e0a2ecc33a8311104e0eb4259857f0af6085c13385f9026a0a9407c8a0c97670dac14685e70ad217b4258857a971b020c45d888f16aa22fc34d869d116221540df84f51766270c5a88be5136e04dc0ca854f009611645c64b77870206f41e646a98f662ddc35480d701c2036c07187d30306055c16c88bb111e2fe442a869d117e2fcc52386850d6e0adc382871706f20d9c2f5828c97f30b8416d8bea97d30fdc30446a991761aa444788b10d421a6c42a88bf175a0b6c588838317572dcc34346a985b222ec44784f515be1aa442a869d117e2fe45f98b9a8d532b7c0e889c305b61aa44db8be9026d2dde45d87b3111e2ddc06d80e3175622c4350869b10aa22fc1c18b53079a1a145f5812f058209b25d5c0d70f6603843e9818302ae038c06d8bab00a2073c137826d026a085c10c822f01f20c8c35b8717141221541bc869d162e0f6445f882717e62fee188836494130eec5a98a0906b12eae07180db01ae223c5f58b8510aa1a7445f8ac1072a209c342834505822eac1914b8583a22e125f5cbeb0d792fde122826c96ef22ec4478bf711621a8434d8855117e277c5d683830d0e1a142738b730582188c5bb8269174a149c33b8b390ea52fde45d888f09ea2b7c5fb88550d3a22fc5fc83950d0a25643088625058222a445b826d00ae21e42e88a0097f3223c36886bd0d922fe410d8bdc97f3223c4e083f70e7a15a42be85e3101a1a141818bf297bb08645ee8b3897ef2b7c0e886a913860f344db813706fe2fa60258aba978701f42354485890a2032359c3110d7a1acc11b8332969f185c327468d961a09b2242c7b3113e20fc3468855090a02245a788bf072e2d5452386870d0a038406d80e30d6e066430a87050e2e0a341bc8366969f22443c8818b11b61a7c5ea88b1037e04c406b80e10fa6062403a895707be0d145f4448590aa190c41f888f169e22fc3518b3d0a8a121416c82e517e62fbc2738686890b2cf442a888f162a12145e180d701c2036c0718a470fa61adc0c187050e2e1af40ab828d06f201441b3826f17e6085c1ec8322969f215441f888f0d3e22c45fb82dd05ca2d3a5fbc69f116220fc27a8bd297eb0a341b54bc3894a2cf45b684fb16e62f0c25a808d0d061a1c2bc85730dfa18641c982690cf20c5c1224bf386f60e4c1ef8bf1868a209a5f7c6bd0d922ccc5f6c0db01c62fae52386b697d3209c1888be787220cc25eac0f902022e7c4134b3596322cd43018728890b2c545ea8b15167a086c10c8be30ca612145e180e10a2512165b6848501b623925f2c0db01f604c25ebc7630c552f4e4478bd7163209a4137822f00a22f4c30187290d9208dc4138bdf868a0e9c19d4bd7911e086c10c8be30ca6122c447864f0ca612045d080db0a9a2754098882701f22e7e1a28b7f874e0cf2346c7b3107e227c17189df0fa6190c1dd86ab0a8a1a943a7888f17ae1a342f0844116322f445cf807d0a6a2b12346c64307761a9433f86ab0a8a20fc3d9874f05c6223c34685cd04d209bc0288b0b96fe284625282308d1b223c3d9883f0e9e190c1dd86ab0d4a0b8c4ef8bd70fa619fc2a287911122085c10d82190d1a12945088579096a035c06d83230312060c35b835900ea268c51a8343045e09b4028812f170a1af2508c74f05c6223c327865302b609b41178bdf16a607341bd837d026a2c2c413415b8876015c028848d0e861cfc35b86c70632056c1bf82bd06d51a3632183bb0d56151435282e3111e2e7c28a868d0a6222a45bb8979155a03e40958827142209b25ebc54505c613942978bd7173f086c10c8b9f17c7180c2fd85790e7a1afc2538be181b612d25cfc2e30c9e184434c837b16a6144a118c44108760b8c2e6826904de012c0288bdf0ca212343a1873f0d8e0dfc11883cd173e1adc096831902b6033a5efc2c1011a1af43b4862b0b0e08d433c8bdd86321ada5edc64f0ca60b044f0c9e109192f6630885f697af2c645eac5cd04d209bc0288b7f97a6180c39487410d9212345bf4bd38c9e2cd416086c88a27193c32984590a252f4644880150016004c3d04bcf80ea255a5e6c29105492f2e1bd839307be0d1440e47df90fe1f7a5e4c4950ac12f1e02881c3026d2f1624c8560969f2d3c3644b7b96861a1c34284e70a4e18542518b7a97871b443a286c90ca6193c22c848d0c2a26dc39484fb168d2f0607c833c977f07441e74bbd85c61fe25ddc39b07321b225dcc23306260ccc095826c976f08642be4bb581da03d44164bb3837e2ec60cd8130975f0dec5084bad80a22e525d5c21704d123be1b688ee9753088c4d48014974f0c64253867916f217a42a48729079a0b8416d86c8974b139c5bc8b74974709a400e826c97431ac435b86c90c2e1cda5cfc26f025e0f325cec5eb06d52e6e15b86849733015c1354b978ade16425cac1cd026d2e4e23784750ca11d3e1c081bd1585144e289874f0d9a185c35d4b91809604da5c7c2dd0ca2194c160857904d12e3624787430e821adc3948b8b862e0a241b54b898e3a0de22f6c5ed0cf12e1e39e86bf102b0c5c40a4b8586fe0f325c1c46f08e6153a55dc1d10d8e1b2436686bd0e7e1d5c36e8b830cee128c253810f06fa))) (q (q (ReplayFast.packedGroup 6 0x2db628488470c022da655784f9156d2d96191829d07bd2d3617280ad0ca52ce60cd819506d52ade55d8ab705ba0b945a3818f031a04cc02582670afa2c6433a8673019e2e1a599c233164b0e4c1974aaf8c02140427c8509155e2c8623784750c992abe55d8aaf1617036c07184b3160315ec2b488e4955f2abc55dc56b176d2ade329864f015a2adc0c7818d134204cc246804b0e861adc18c84a7019d2ade0eb8b470dda185c3944aaf936e04c409b804b00a203ec16e82670afa2c64339891b17ca2e1a07dc6530c9e12343a187410e7e1adc39480fb0c2e1b1a526c36f132528363ff891a91f7035c47d457181061fc2242c37b07910de64bf8b94838f15c433c415b8c261632041c5c5090a1ecc44f883f02b60de40e3808293bf23d451f41c790aa277c5aa81c693bf190c42a87911122223c06b80e101c61f4c0c186ad02ae209c188839315820dac47e868506ca02145c485eb0ed6189a0e3c7911122071c35688268e272de447241c78c86223c188839312e623f4343832f01fa14541198237038e014456f813711622dac05580ad0ac21ac45be84990d67107c43c41c786220e4c197823704661a1c273897301fa2d9c4ff86c90d9a012c3718757026e05740e38b648d5b0d141f38b2507c5020e42a87b30f22224444788bf0d5a020c0c582f9149a1c841f280e3104e0dec18883f28d5b22fc42a87911122223c35680db01c61c8441383110d6622c438980a300a2073c4ab813507ca041416c82f9115209b429e823b0d2e18cc45b471386220fcc1bd838f07ca1af416c8bb90d6d1ab645f88550c86223c390882706221acc4588adf0d5a0b641f2837b065e0acc363870d8e1a0bb2359c7911122197c1bd895713e223dc29888a88cbf0f9432f82f88d5b21543908827111e13d456f83110a260fcc1c786bd0d922ce4134823316d21ada1f9c32f13020cc21bcc7b3113e22ec1f98379072e2c4c59f8b490d0e22c409a85150a4a015c2af88a909aa21e21bcc855111e1acc06b80e101c61f4c0c1815706f20b945908ac117e10de607080e301b6035c59e8855111e2c545f58a4700a21ab4001826f0e261c2410b8379051a0c8c1b483450622209a359c88f167a2db436687570d9221543598b7b06f60e4c50646b3967a223c5b68b3287e721543d9889f117e0fcc06b80e10fa6062439088270622277c3598bd517cd277e3c8889105b20f945e7880c8d6703843e98721104e035c0c4806f01c6036c45d888f17721adc3598b4113be22c21f9c7b310aa22fc1f98a4d97aa1c84098882703221d3e188833087e722ec3d9889f0e9e0b9416e82d910aa22fc4478b21169a0d141f288b1104e0dec188832f13e20cc413288a913022abc29884d50ac221e423f83f28e9f227c3d988bb117e1d3c45888bb10aa277c3d94721874e1c82506cbf107c5277e3c88891111e20344e180a306020f941bd83a7104e0c44198832f0a26260242ec09100ea0624562831b088e114c42e49c3956e29323a7c4f5117e2f4c42a4721868a0f8a0adc7b3113e12143c8883f1122056c39080d701c21f4c3a7808903160e040de8b77101a062403a80a1138622fc59f8687116214544ef49c381c21f4c06b8a0d03051d3e3d980e301b6223c3a788bf07061a1c28a8bf90f660f340e889df11611d3e3d980e301b6223c5fc87b30e9e22c44e189df957615824e1c5150a6222a44bc8aad01f204ac094882704da2ebc1e6474f8f66038c06d888f03a22e141e6837b06fa209c5f580510d1b1a3409a4721913e12140ad87b3107e2eb43908b51037a2ddc5aa8131026e0b6445f810304ce099445489b713820fdc3a7854f11622aec29885608e9f21e4321847f091e294c3a188b70e5e159c20285908e43227c242815b0f6620fc447872107061a1c34285150e9e0b6c1608b8504da22c402b8561093221e23a7c3830d0e139c3428b11175a1b345b986dd03a2270c5828ba7026e2dc40874721913e1ecc242815b111e20fc3218721116222fc5d6879111222aec2b08531115224cc1fc874f055e0b6c4ef87d31412203255dc47f093221e4508c0571601282629a852f014201d4562474f911e1b4435e86c90e622f7457488790932158428a85311152128c25f897901fe101c35b8567062e19e2390cbad03a2270c4db813700962aec16d8b84846314c447b8a350d2d056e3d9883f11760b8c4ef87d30e9e223c0ad80d701b6038c0c1818900de203403a823111621c8445f8b3d07062d4c5f547218f66038c06d80d705c61e44448888f0e4202841578beb00a20734137826d026a085c11780f914120c8a390c53503561c82118c0e301b60b8c5a08b8517d5056e3d9883f11760b8c4ef874f111e2eb40ad8b3d07062e345d5415b8f6620fc45d888f171a0b8c118815b0a27012c21dc21b04dd056e171874f02b6015c4d085cd07e209b410c84b5046e2d2a0adcbad05c6277c3a7815b16322c2c134415b85c60864289843b094a12d45c785790c9e2f6c0ad826c8a272f8c2894231971a2eb43a78bef1422129410d823094232eb43a786c90d7a2e345f78bdd14212e365d682e30e9e2e14599c4f510b32ccc36444858b8a1212354c26f040209b2242c89f107e121445d86a910b22154350869d11622cfc45f48598f661aa45c680d701c21f4c0c18189031602243c888910776) (ReplayFast.packedGroup 6 0x18945954c11837a2f92607cbb5105a01ec0c442bb8fee20c42f085691796303c2f786830d0a0aec5a8828b0e061b22607c6110c3e2cae41d85d116552f2e4198bb50312060c03d807d105a059455f4b2b84ae167230bc67d1056190c35585450f3a20c428484f9165620441ac82e30c9e194c55d86171767035c2598323042e160230bc2e30a262eb430b873d0e521afc3a080fd1342123230bcbad1632185c4ff8adb02660efc5cec26306692cae3ce882b0a8a20c419280fb85c6193c2898abb01f6036c25986bf12fa1cf207dcabb05c6144c3278653175a065c07d848d02621d043a281bd0e52185c368419787e226844db84b5031e2d2a0acc571032e1ea40ac8b2a93bf277c1ef4b6787f2086c4e0415982b21ec435085010f5905664c9860116ce0dc43ca87990a121e9c3d287730a0213e43d6873d0d3e1c2c3da8b3d15760a340ac80d7030606240ab8b650f3610ee1888c0882b31e9428484f90e7a1c2c59e828d0dfe1ca40ac86bf173a1e9454a86c9015e02a421d4b9d967a0e5c5898687153225cc0cc824506d619dc25a8027003e09aa0acc50909f22cf439e870b0e52000418c84a7051a12d433c8159152a1b2405780a90aee09ba0acc319072e05641b54b678bfa14043d6869f172a1ed2595c79f06de1e945ac867d0a02118427c87ad120a1ec434d87b507062da41e483c70bc62d24170891a920b29343cf43d9852217da0cbc57107b2065c43e889d16561a8434e889911421c9c33d84610a0e13dc3e48b670e7a200c3c3887f060624145e580d70312060c5b2815717f620725b3c5e316ce200a5b5c31111f92d9e34186850a362ecc44b4727967e227443e878710fe19f41b8850509ee200c3e487270e7a1c2c48280d70312060c5b28157103a0c441c98b67065e0dac0428233051924161818b3f10fa1e1c43f8adf0da20e5434386850a920b0415b81371746011c02b8ac110de20744828345147e0f7a393c7c910061e1c43f872701ae06240c18b6502ae20741888393173a1a12393cbf3167e0eec43e8adf011a1b1c36487110e4e0bb455d85690af6144c35883fb063226840668678965721f4425836f16b22d745f7867d0da211845b5873d09ee139c44c869b165622825b5c84b06de2cce2ff867c832f065c599850d0a02118427c85ff16d52aa655487d096d72dac06d80e3181e1a844418c0c981f222c606c73d148e1afa605c3930d0930261c9836a971f0bb41364b338cfa0dc428084f90a122e3c5b580d701b6038c60186a10d3e1e3c446888b0fa2202c45e873d03121afc5b2831716662092603c233065d300e4418bfd8e6e2aec35b4b6b87762dac350869f1116301445e4b6b8776220c45787290e6e1a745b588b2971f2e3c06b84af18061a8434f878f111a1f4440588bd0312060c5b2815717fa2092601c8850f161f3445788070312060c34e8b6502ae22cc4108bfd86220e4c2f64b8f887e0eec5fe86a10d3e2e3c45e4bfd887e0eec457869d11662e3e5ee8bf317f9065e5c78853108e300c33e850d0a02118427c884f0d36215c2ff873d0dd2301406d80e3095e1afc18b867904160da41b1819702b9301639b872916d72d545b54c038cf60dc442388530a0213e4284884f0d36215c5808bff96aa2ffc394873716d730040428051026e02ac354826d0a261adc18c84a70cf2159c5b54c018e521d4c39e86f116aa246c0eb8395026204dc343804b0a4e128c07f8b869603211c06d80e316012ffe5f9884717ba2ff6028813701561aa45fcc26d0ad2144c2bd84ad0cf20c4418c83610d6217bc37c861f04892f765aa8bdd17e70e54311868497bb2d1c36486bd026e012c2b48bdd0af92e3e1b78b590cfa140423084f90bfe2d745c7891b17df0b845e7c1cd079d2e3e23a888311162da434d889296d30e0c34243d98ae229345b4899310960dc43e48b8f01ae06240c1860110fe1e1c40187c901ae2d9440e831100fa01ec03a806f10fa0f6444c869f11422f3c4b9839302520cbc1198bea96cb01d41a28a3f16c92fae59e831112e60e4c0958b1301fa1a1c273873915ca116417280b0979f190c2f0861517a60b6432743d980fa01ec03a806f10fa1e1c43f86430a8a1a8c4ab8b6516820f641a2881d0a0a13dc1888bd30bc22df65be8bcf17ab06fc080813497a71e1c43f87df02ca058c3ba80a104460a3c30782a4979f0c445be891b05ba08dc1364b8d86222b7c28284f716fa2e3409b4bb98c2a1a125dbc13304ca0cca5c7c371109618045c788990d3e228455d8b9517552ece3c3887f06f60e4c40e8345175f0f7c53b88da8e731ce42884bab967a212c43e8b55174e2d345a34ba790fa04c409b80f9009601444ea86c9103a1c0c3588345051a0c6406489d106d52e562b486150bde0d761ae8684971f1804425887d0c8615143518adf1576141427b839f0e462e360df854d12360b743294723826e012c5c6439f95762b7c33f884b10fa2c642b4821b0af62e340df854d0c9a194c5c785eb1742099c046831902661c8c07e80c9073e0daa5c6c87d0262275407c8b9f10392da65b4899297130cb41b24b85832a0d925bec05100960fcc1c8838f12352dde3e680ed01ea1f025b4c50116d218045bb4b7b80ae10725bbc0e301b6142459084f9160312cc55d8b0096d30dc4300850916422da25b8cab7155d)) (q (ReplayFast.packedGroup 6 0x189a21ec78710fe2274356881d06221b3c06b843d0cf6110444c851106ca055c0b781830f9114463c3887f06f60e4c32f88a08883227421e878710fe1ab440e83110cf6110423086cf01ae21f4288850709ee01440e787c90e7a04d40c186d701fa055c073836500460cb413546cf887a1b3c44e878710fe1ab440e8311077621f433d846108821bc40288bc7026604dc39c80ab09d62e2413646f1934e2f9c44c887d0de2246c27e8b468d9f2b7c28846cb8a0e1f22288c43d113a1e1c43f86ad103a0c445f389a710fa19ec23084f7123611062f3836310060dec480443d913a1e1c43f867d06e21ab440187c9103a0c0c1888be707ca0dec4f88331065e23f407e8233046e144406b818900ea255c45087270d0e1a1421e84408a230dec1dd887d0f0e21fc365843d174e2d1c051895711421a1c342844189ce149c313873b0ead10f6220843d0a221d343a584ab0d9e17b2365c4f715be1414365891a873f18041cf46f1862221f409b81310096041456083f3112e22841bd895e8da701445a681368d971af436684ab0dce17b60ae85ec873f21fc3c3867d1006185c40e83710f92190c43e8abb073e035c0c4818300de01d403d807d0d96178436988990de20f9416c88db0ca606b457a46f1862221f43c3887f06f6255c19888a102522faa369c31109ee14145a08b7c8d971e1c43f87df17a6058c46d439f957621fc3c3867d1006185c40e831106e21f2432183bb10fa0e7c44c86cb175622843918b4d0da6270c049830110ba240a369c2dd176e04045a346cb95760c44220843d1632144410d875113aa1b2c3788b4d03ae0644198439f8cfa21f427b8505073e2e3230bc345161d0e7e1cf8b9511410f06043857110960dbc5ae8bef16b20f0433e44e981ea03b43ba43c190fa023438486bd0da611841b785ff123613f427484eb102a0a341e083690cea0c640738025004615fa1e0c28d06ce0da418c86b700960f0428940878ae2056430b8a0d0c02021a045c3191545021e2868a0d0116021a0cbc2c1056e09a2045c0d70c0e17fc33d850109f2022c236878311161f143ff88830d5a060c42d881902ae0dec5fd408b81c6036c6064087941a181c2ff850109f2065c23680870f06220c44587ff0d5a022c42d8819062e0dec603419796ce0eec6028737166e022c0cb86b700a2286259bc001043227042568b86955f06341b24a0d8cfa0dc428084f90a122abc5b88a0d01b6038c2598b3718052d3e15b8734966f2ff42bd846f08e211d4239888b0ffe159c20b8683169d283655d8b670116021c0288737026e1adc0558319094e2cdc137408b96ce0eec0458b431801022e5ee81970116246c506846d0f06220c44587c511262fce42d83a912ae282447b408b8622022c5f94b4f912621ac44383030932294a0cbc197169d2dc65b884b3183b15a42bd49a78622269a5fcc8f712ad2fce1c783f297bb2f745a78be7862204045f34bdd9342063c4db4b71887e0eec55d85690af612b41f88b7117ba2fcc028813701562fe25b8c67906222d3e5a788250f761fd441488210ef6206c40b885b075228245e24b4f868a1c841f3880f060622f2557c50909f20eec5908aaf169e036c0718bfc969f2c8428484f90a0219f41b88b70955f0eec5574ab785ba2d3a557cb210a1213e4280867d06e22abc2b48ab7096615ea5f6c62f0d212da6117833a9457105c43546178ae2142427c85010a1a185c5158b69108e215c2ff873717da30125b4cb690cf617fc60e4b6988ea2da44494c1d96ba2d645f7850916db13e448d4a2b8ae2142427c85010a1a185c30081591456211c424877f10a61efc42787f916da035c06d80e309662ffc10b85ff0afe2c0639b856b0d6d28ae33d8bef16b22d74515850909f217fc5064a2b8cf62fbc5ac8b5d1602142427c850d0c0217fc51580d70966246c237847108da1e0c44587c5082e2ffc0c4886b042e0a7424c894114a6221a5ffc18900ea0c8c1ac8a350d2a1a4c31b8a089457246c4458a2b0f0611cc236847508e212d452485730622163425f8819110e22043198230945711d423886730946163444088870a6228aa524ca4909690f061e081369603142427c8501110617fc48d46178ae2056433e836f06e2140427c8509108e1fe43df884f1602185c4298b6d17fe215a5b6c77f10922db460a847f093228444224c158ac2293c1798a0896db2db42b0855f08fe1264270884500ae268420e80f90802134a5b6c52f0a6a2b54595c07d1589185e33e836f0a1213e4580850106e22db20acc159106a15c430b8b2b182a20f2595c6011655306e196826c98331ca45dd8b3b1235305e08081309657305441e8b2b0cf930563508c138a0220e2595cabb077620c4286850109f2142441c869f10820dd438c87070d760a2e2b48b150c2a0b7414585ee8c2f185c0ac882b0f3a20d42b88b2b0c0217fc303883d17de20c428084f910721a6c4208c0f975a2ece48d81bd071a0f225d6c2db07160f1a595c6170cf615c230bc5710cfa05642b8883510560dcc3de879d1576185c41e882b1062140427c850910721a6c42082bb10220d641c48b530d0e1a145d98b0b87122d9c5a883f3062a1ac435f86c90c461cf215dc83115762c2c55d83250fee20c45d68b67032e20bc15d873d0e521afc0618c0f18221b241c586850c22) (ReplayFast.packedGroup 6 0x280441b4aa18d3a255c349429b8a3630140db854e849f0c24612883910661df4337866b0d3a210428387bd140220dc52d895906f630141ed81d903d20284550824f053609f2602c95906f60f7c42f834b0f3a30144084c298612184431686350c66210434186850a2a0dec61486a10caa296c108840b18560d441ef4c2b90661df405980a1034a134a614c8330efa0f9447f8839184f140441a4c258d4212643374c238b8620ba4c3ca53182a261a610c0a7183f02a432942c9874e0f8c1f08b7d0591306e298869b0d213056319869103661a4a608c0a9014a153a607c16309e5253e08a894e981b100c25f4c05820a3012603c2ff0cd1301626084c50e3619dc2008611066608bc2c5859f1075219e173860510cd300e3a985289803073c09a48e9846e08cc4744bff84c604ca5fec7210d912fee33b84c297f317fc10c88e497e7100c5184beb81f213325eec6010af52f4e0998bcb81b6038c3584bb781b604ca5d5cc1b02692e9e3908332972b139c39a4b8d85c2074c1e74b898a3a145c48d4b7d834a0cf2557c1e903b228fc5574b7187160e3448d4b4d8bfa19f259bc8670cf92cb630e861512352cae113807b055a0a8c585c5f305291a2e34582d5076d2b4e1178592959b03140854ab58b5218644f44ab38b522aca4f5c61913d52abe46d83e094ab121c2a74121899e13240d880d10241284619d837b0d11283625184be94130e2c16f83cc93e717ec59640cb8196042a4e1c04705b209ea4c7c6730b1925362458acc923b04144f886770981241e0e883cc920b07a4481c30707cd23661a389f290bb08a4110882c90b708a4228485983820f223e2c2d105a61a4a3c3c4a3094e16443b9c6b10e5a101217bc30b05ed1d46202872f0e6d1d362c7858d0472241c2024439893210e23a5c04b01be04da393c34d147e0cec19e8259131d1c8e1a4833e8207040c07f88e88e430c4c18a86b0892f0c1424b8a548c7718ec349471f87121a1a38dc51b0d051c2e18183e68de30d9406486e986c60d942f3815d0dd21cf207dc7cf01ea03ea36bc7bb01ea1de2367c5e90cf1185e329864f0916120448e45ed87262562288c311072623f221ec5610852157a1e0c391071e1af2043c5c5010d048e04081228743220c48d42bb916621ec455849909aa15920acc8730816228a091c0ed031103ee3e780ed0ed9021e043879d02b215c407d81230fee20d42808839132620f415d885b10820dec3438515178a1584417847f1421048e04387f7010e15c441a879d01f6140441c850d0a1213e433e882b106217fc39e815f1082048c4c9883c82bf2fbc60740fb810e05642b880fb02be1fda15dc8330efa0aec5fc865e85771454390853115a620420afc835057620d41dd88330efa185c408815f107a05ac1ba87170e321cbc18183e506f620cc3be879d106a20c428084f90a1220e435d8bf310821a1c34285150c3e2f142b0855f105e11fc2708057096e102420e415f82be0aee28687bc82bf05ac1ba87170e361804284883109f2110c2f08bcb03fe15a458c8c1d043612b435b83150cf103ee04380fb107a15c44158373106a140441c867b010e15c43ce88350f7a1fdc415883109f214241d0873d0246210455d82bb10220e245a986870d0a2c2c06d80e30d7d048e37480870f7a20ac3ce883510661df40ac812310220f041118bff01ae057c0ff8b670d7d057e18a8c1102be2b5a1e0c8330efa2ed45e5818917fe182c60a862f053a0a6424c866910c22362091c8330efa048c5da8bcb031218bc03a8a350d250e8604388350ae21e7428484f90fee20ac0ac83a11082307415d83f1102220bc1c483b517890e862f08bcb0f3a048c4088c1d07e220bc5e282318a2a14c4569412390661df409188f7146a1a52091c01110661df429885351412048c1d68253068503ee043857110561fdc1b987bd0c02021c3ce883510560b8c329847f0c9e20c40ac85710a12140427c88390ac2159428a82310e521c7c3a083a10d0e0e2407d43a18a2a20e43ce883510661df44208531141220dc27082af155a25e42098103091a0e845a942319066178430a88410a6a14bc5958abe831b0f8c1f3830112ad021e2b88159010e06343d387a50f521dcc11889930f62143433e850109f214243d686ad0f360c441e0873d0dd210f41b28331019206540ae443d8f4e1dcc1bd83930cbe1ed21e0c5e706c61e641bd885a84631ea41b887990f2a08c43d887a70ee6185c3cd831106060f941bd83310f4a140427c85090f5a2fcc3da8687156a2c4c33c808b0946043429386df0eb508c630087a70ee61e6430b879b0a12269c18883710f4a2aec28084f90f5a08c4198843d0e7a1ba4385828d06d62ce41e0443d8f4e1dcc30b879b04620c44288843d01460b9432789c30c2a1ed221ec7a50d9a10f437384af018a17b2288c31116722c4c08485eb0f6a1eac326853115e910f63d28858878303240ae42318f4e1dcc1bd839307ca1ed416c8301138506363d4879f06de142427c85010cfa24143d885ff16b21e9439e870b04620e041cf83c9062e0a340c6836684631e9439487530f5a2d6448d80a305c20f3c1e380a506f60e0c13687b50a5208bc118837d0f3508c63d38773068603e44bc87ab0462047c4a6439f87022abc1e4408782b215c404383c1073e10f2220c7030ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x57c3d381e701e20d2453d8189064600cc111806d14861152672c383157d338e2f18a6899c306dc2b04cdf9982223423b847b08fa1a6c336869705b232ba66ec1d30da1336e225844d088a33441e34cd984760cd266bc2ff100132861138ca099ab089c01882ac999f08945094cc79092333c4468477198211f43508cd70cd933064008cc7111a17e42258cc0998f224466a888d0cc221fc225844d08ee11ec22285010a1a331c4424cd5911a335466c86a1199f333c448459b8b36222266cc47708fa19bc66bc303100133562fc888d08962004660cc8319822122669c44b089a1114668c36f157d333e4428ccd8a0221fa665c0c5066533261bd8698998f2af4662c1ed0ac1330e18a80fd06652c961888b24998323744194cbf8b8a1fba65ec7f30fda24543f74cbb81e20c8a65cc4f911c932de096826c996b170410d83f9118132ce2e287e694f32ad458e840114f132c65138686995f0dec1e34cad85520a8c2fc82170af9324e3f582e3115d26c64d885af0b8222d24d8c7ef0b521fb2460c6010b011de60718b668daf1c641ba43db87b6021a14cc81d054220940b5882711821804280882103da324c41482990fb2142427c87790646035c07686d7186e0fc440b8cab1046186454c89b10c9d32ae12585d5042a09f42ce82f50bea19023bcc819042e0884114857d163216043bc856b0e7a0fe406186be9927209c2808c931041329606b8ca3842e0c8a649c77b103607b434f818d0fe90a6641385011042209c64981ed064606243fa829d00ea0a641ef4c9384be03c4280882103da021a150c2a103da2084646cc8d104d234e14782a288cb19bc232866885431fd4181877b10360a844698cab19460f7c53281ab053202840bd8c9313230b3415142a18fea0c0c3bd881b030a060c018807d00ea03b4649877915262bfc150835119490a861ef8c3b132213ca14cc77b103606240c1832300fa01ec0d5829904460a84050877905aa05942fb8afe99570d443ec8353010d32a62e18ca787e230da652c7d901e2021a651c69d18ce325c0ec82f8994301ec1564c9f864608943fa4c9d8d0e0b0c3414c9b80a204d264cc08d0ed1325e1f383e3061a255a64ac2910551324e07682230ef132460f48c8f80e20622469c8270012001c0b587f5060608ac03d86d70546254419182cd11a60f6c0c448d38fea0c0c4698821191b140440e4c8b8d9a1b740874c8998da0cec10a82cd076d321e1a6833c8dd71bac0ea4c85844608ac3d047c58f8a0d0a4c5c22f1315320e306860b17a132062de865098330d5c031814a9803014460048d9801e236254fc0db153d2cde1738b3697b72d0c60c4a9596422a524c7c46f131d2e4e5c98bda96e711cc5b946179726185a5d2c47317491e1e3398786974311d45d04aa18ba62a8232fc6a10cbd2cb623a8b2c929b11bc4a64b8988e62e22534c47314d12b862398ae08ea311cc3a84c73869631ca595c0091655236600888d896fb224c48d408384be020a49ccc65127127ae2d489ea95af0ebc5be477d8c1a1df254fc31515ad272e17e8a9e8b5b16b44e548d18d3a2342316c5d10c592afe4198abe884b01142124725808a1c92208c0450821103e022840e989722540058c4a82b7129425386bf02b531fe109825c82b71cc439e840502b531f62da82e304d12ff6028804b17f92be62b385ad15f131ee06b81509897225400a80130ec9263e3258c4a8b6716cc201898f098531e61838c4c953f089c54f442389a6108c26649318baa24c23a8c51b0a321d42639cc73120a28fa63bc37b12b124666328918881b01142064c75947e29dc0504c7387c20f8c17a829a95d716b45754c71823a134a637c5ad13df159c4f744898912107a636c33f035e0cea635c1b309a531a64bd84d298cf0f9c1f083a9053531960208043067d318e12683ad0675318617e805d18bf089c1424c5d81a20cf2345c2510b3a0cec19f81af0d15165630c86010b52193a120c56712361af42ff861f0bde1bec2ca82070481316e1c58c598c4a1a1262bc22104521d9262ac37b0d0d284628d8ab30c3208bc50848d187522342629c6010ace16a42be4c518ace16a42c74c4f80d20a12626c0670509312e4a686490bdd31262ce84230b49311e2978694988b095c19f4c4380da054a620c14f0056054a017c02f07fd285e50b8854884b10942064abd8f8e2af261fc2e3078d30f642083710fa930ee16682d104292a4e3058a9297ff2ffc1994c398d3a0e9c1f04c37896a19cc2bd4c3584a20cfa619c58f186308bc13d4c2f82220cfa616c21304f52c062b48b00985718642c74c2986ae0c1c17a8a3f01420d0608a8340984b18f41d4869285030d3c1404c23869e04540a94c0582aa06940a84aa1869e0944141815502a2069417b4a21856e0acc2c74951855a0a8c3058294853707a414d462d8c5a2802464c30906a209f23bec2ff1351093e41f824f0b7a20f214dc1d90141093e12785c50fb5093e127882b0fee308c2d382ff05360d1c1aa88110f3a16ac41d877d045e25444208633142a280420088371192128c41a495187121a1419a8611020a30123beca210b3a2104308895085371fdc11283730f7a169c13e8323176a092c2d5883a849f308c2d385ab0b8a20ec3ed87f7061220cc3be8c29184a20e4127847f093a2a84420829b180b) (ReplayFast.packedGroup 6 0x325c39282d50c8233b4110885a99db09443918143023233b252dc2d50e4900a652d884f0052343e3df850710a9343663b833c9a1703ac079877094b700a452d8d049a13143444c4d0784561f0252dc02914b61f5428388be94b7296c0148d0701f21b2e68485010d9534264548cc1113d341e0148a5b06920cf41bd81cb1a0e0dcc4ac88a89a0f25643e54a5b82321c8c12c8349188a13640148a5b1a0b1f34671c8990a1a22c252dc34902320cf41bd83b711de33ac19141cb8792072c50bccf10f9123be07580f30ece23bc4164029942e296c45987eb116200a4451889910720dbc1c18b59078e19f434386850a120b846714a5b94b63402681c7650456203a680c8bf19fb14044504a5b80520d246778cfd06f60e0c19e8a5b106e20d467fc0f912f133f64ac8501112d00a61a48ce701e2046426c802899f721344dcc25113722562584ccf9079e0f241708b0899f306ec0e486bc99ef0e0c41c4cf5872e13d439440cb8e3625642f4838d019619e242cc38d10b133ce28d8a0c95e711c45794cf18a021f4a677c8a9160a20fa014c33f067a052c12c83b7012206ac0144ced8502175426e4ceb8122069c0a5802d00d933a612885d30b41327664e87350d05339e0a08ce482930524672c1e308d925ee08e80d512f631c25c2c80f044608ac3b246f1970a1bc266fc34704a2088464449198022246266dc40f1391331600580151989335e4b4841c90ff094443f4cd38a6e1a62668c1ef03ba0282603c5d3180d333629b8690998b004c3c24cab870a0b7c1e34c9785ee233a633c34f18cd31d612b85a098e702842cd8a7698cf31942cd847883f3024c0fc4c5398ca166c19d833d04b204540504c2980ca30a2625c065014130a60f18154975f178c5a74ba98a5a312a5cfc993114d1c962d287250b392d962e986330b3d236e2e988da961f16f42e18876957b1a7c4af4aaf89aa158a550c013001600543e042a18542209254ec6390b4929f606b8132949713545254a3f8c66306a51bc69b1175246612b8918946b18cc2e8866693bf174450a49a3802a1d1a4c3c59b0d2a1a4c29e89578c6e02824a1c40f09910b261648942927f01040218338927316b44564935833604d247ac5f911e9243611788ff86f60ce246dc6330b392356273852a912b0b8c1e74033806628da448c03318cd22260198c96910b00cc4ef487f806630a2436c03318e921260198c72906700cc557481b8066261a400c03315410a6e019829a831b00cc0c6472780661c9a17bc03305ed1f960198ba88f8f00cc5d747a780662d9232fc0330cbd1ab601986ac8def00cc587400b8066002a009c03300251b5601988da802b00cc00a46d3806628fa163c033058d166e0198a3488fb00cc4ab447b806624d223cc033127d11de0198a7c88db00cc49c42f980660be222ac03311fd028601980a0889b00cc46a444b85220b5a222c40108350e5e22c854e8247007c02d40e786fa0f1a04ac2e7179d021e17383cc81031afc3984033912221fc28687c700662254073884908ee11ec28088850d3e3312019c0e71092021c1a880330b7a1804321867f072e1a8c2a2887f0a1a1f1c0f68a9d0102025419180d701da03d461b845507e212b443684d519562364444881b0c32159c54c8c51064e19e204ac087012a111411082250452048c22a4081810e0d4404a844501e232ec6678189045202021cbc87f072e1404442439781ce2124225808706a207b41cb83e6889721fc28687c6872f0bec400425b80061bdc10e40e790660dbc0734087810e1f9204fc365078e0e7c2758b36813b01ac13d4087810e2124448844b089a11146688033013e021e448809d04be112c22684451066096c1b88abd10fe14040438884855703d403d818684b72244073c9930065027e42482e308f611f41e3837b10660e0c34c8894810f07b44868086813b11342258445157e027c0198891089602740b381691346039c42482e306de0f1c1bd837d10360d2419e40e783ca03a4003889104be00cc23c809508fa0d4c191814b029e085c036842f18a6166a04fc0e7112a113404f809d089605a40088295112220cc4d181670066097c3218479088a11f44c9860f06de212440082ab042e314c44485a5173e096a073c44d013e0274225816900220a54061816702d6224441980330b961e9c0ab8643088a2004307860115760aac10b8b191182117407386d3072e1adc3bc887e872f00cc59e846d0e6e1af42738b1316920e5c0d040e7804a12cc35c86d501cd0aae12f82ab02f2021a664c8e9066500a60bf802900d9331e0f283de9983146c4bc4c2d97962dca4c4c25f010d2236109825a8d4f03e42624033912200cc353847d08ee330444686670d422124335869b112a0b64225844d088a334c67283c68d4f20044468033198211dc23e866b0cce224418186a713120c0c42482d919b5262623d847d1991057e1be88ee80672244663844b089a111466688850066206c668846d19be22541c489890d0e1a1433e83c90bc60adc23084e7169202ac48d4033999a331c225844d088a33444468cc10896113422280330fca175c1a38cd710020894191815f157a143443f415f844a025407880ed01ea01ac22a8c2d054900ce225844d088a19f443f850d09f22af4400888d110a337c44a846104be11b404a847b0bfe)) (q (ReplayFast.packedGroup 6 0x227c52dc36f1069237e2e2871f0a2a134c2008a1111be21e2508c3f10a8e105a486c5c50ffe1ff4486871e93f30fc43fe4955901a0dbc3fb490d8a3e14641f8857f0ad213fc2a486850e520f340cb82e10d911dfe014877f0a362434428871f10452436014890d00521dfc14089588eff00a40a2877f10a2229441184d9071234a23bfc0290efe255442284d910992556093895509b2207c3f487478b720e243a34955902e1f841c4890b0e8d1dfe0a284130efe1372488c501104d1dfe014877f121b204c3ee823b164a20aa3bfc413081e00a41408d268e8f08ec47e8cd9119a0c5434384750c4a147c08686d90dba1c84365c6cd05c22e8a353cc6901a90a061c48383102100a601488a100523492085c1c116b500a6140884f02160d3c01486a719de33ea353c281109e042c1a7802910a21b2c0348845081e1a9c4e4884c8d9700a4085834f18f60a04428884f0efe2554208884d0a36243442289f91422214a140c10b069e00a4140803f00c61b2c677825108f231b452d80a08d97042c1408063069e00a436580eb022211b40a746cb8052042c1408069081e272402386cb115a226443988a30b56100c54d46cb80c600fc3658c7708f11b2e02f834f0ede251409d8d388503042c1a7802918f61b2c68787470baa2444140822104520faa3a3c34f04a20cec63d8cef0e8e226443988a31a8e09ec16381551373035c4de4747869e0944677833b18f626e444b8d3704f60b1c0aa80f11a5d1b2e3a3802902160d3c63d8d0f12aa10444fc86cb115e347445646cb9a4234c41a78a110d9527e61a785d7160a118c114828492ab0d3c08c81f9139225144fc4747881e00a4085834f18f627243a388ad113221cc4518403146203e46a081508e8f00a4085834f081e272468787471a422554698c89b13df140445b49558d4e284443b4747869e31ec4f78b05050a25541148d370eda1a9c3a34c7b81d604440a84b05869e0bdc185811508da308a4f7c34f13de229444d88750a360fc44bc893301f231ea4f7c5a71a422c144f787c30a0621ba4f7c34f1a7603ac4f7811518de0bdc69849ef8e4608bc4f74d3b869e30140a882f7022231bc698c22f04f6085c57c8d3a960b0d3c0788b0502a203e469e4d219a620d3c0788b051a713476593883887970b641e549ab880226aa353c5ab0806146c3534d0f812e02641db893e960b04440748150921b16dc20186a68d972c1441e46a78d4e2432085c0290216226445886cb19cb14343e646cb869203c440383230456088c3e0811119ca053a085c10b00521b2c4288cef109a34744254cef869204640fc84cf188a315e07589f981e60faa477c28704291b2e62b810b00520d2407580f101e633bc4fc86cb01f20cf4622837b11dd33be3e78c6b8a06226a4fcc119099e31141f540cb819633d2085c0290216213c4fc8aed81e234124fcc7eb13f2228c41c838315da351462d86870d0a0f1c29085250c3e22c4170850f07412bb60938883070622c41b78c5b0d0e149468a49f9869207e2085c9f9021603c4687410b93f2211c1a48029064a20ac0fc884d1096146c0938b3f19e625e438d858501f2187c045814f021606dc67a86d893f3315c4fc8aed106a227c1c1836f01e2072a576c0290232133c20080f10e4608bc57685030f6d315e1a4802903f227e6690885b8a0233ba0fcc119016f05440a780b708d90526057854e805327e445988a1005203c469f402990b627e41a780290222315c191402990b627e41a7802918d61374034814b13f2216c1a7802918d61374034814903f20cf20a4c34f0291350e10f827b05de0bf40504c6b91661364450840f18d634fe28187d483f3069c0fc83b693f3216c1a789f91a7e044409e8d47064534fe4fc885b069e34fc0758d4181e625143e04d3f93f200a442d884f1a8201a41a7814b1a7e1f346a28d430f160cf445882c713260a142eb88ae9a8f088411487c09a8b0dcc4584d41881e350426e4d43844a201a6a0c34f128a350407580f30f8135064bd87c104520c8a696c5671441346e07780e90f8127e668d89f901f20464426851b1a5a212a4fccd1b10b627e426e884b1a7e140c3df4d3f869e01a40a44d3d869e34e466083231a77088411487749a730c8c69bc22104521dba69ac0eb01e61dba699c50319e134c644b8d2f8a061f2a0a4c0f1029131561178c6e93f3216c1a7802909b20cf420789f918a931ae0788c6a9a5b25e4426490d897e19cc343890d0b21348669088969a57018c0f1814a829305240a54d29881e349e1da84d299cf1a1462d861f15c131ae08c834f18ca0cf419f8ce705a2052c0318c6b0141216e42d88a110b634964598d238a0222fa42dc85b1096216c4278d1f8a02215257ecafd0e45216e68d87eb0052216c44c88ad0b7222c42518d1f0a1a1f34078850909f2220c1a48323042e2ccc2b3857f07f220e40458b869a3f22c41b7883890b7346c014885b1145346e68d8d1f1a432c1441a4d1f9a36225c014885a9a37346c68ec51b069225e4686c0f91a19346e014885b1a331404454485b8692046426c8723067a103c168885a9a2f11dc1564c7f859631fa68ac3c707920b843754d138b0a19e2688c253051e0852584cbad161133b605286ea989700fc625485b98d60eda014c34918ca00a41288723067631b408c81110286) (ReplayFast.packedGroup 6 0x8ac11187588743044419e410f821e22c4087867f07760e8401487ad19ee220c342883906de2d7433e83c7079213e44338d3b81560adc1754d21839a1b221d0c10f11620eec33f8029021e1eb4690868510720dbc5ae8bad17de0e8433e498b964a262c3424d37846e189a690c10f19ed2c6e58d87d29723209c1a387f0821f19fc1dd810e920f038c5c8410f8052241c69b810e963703d43d0410f9a5e14040e8825f111e20341e482250a0613fc27a89590d0e0f3458d851f1a42029c09b813501ae038c06d84af0646043c1a38377104e0c445808678920f34dc4834d3980ae173c1374d378a022b3e1c1883e920f00a4697854b0a0634dc47c890705c20b6c28086890d0e147c366871906ee13fc5674d378a9607445614d2f8a021eca693c2cf042134961378197025e2dca20cc0ed083134863448b9a99cf0a1c1b5441981ea005a0e3c419083e16dc204410f8e2e1c6436d86b70d76043c18981c697372e6c1754acf8d0a07445c1851f0d9a1b9c35e86db0d92146c27a8ae119ce17a4045815d159e0c4418b810f179604c258dc3cd05ce2c6a68ec5e30e69341e1c1879c9a0b0afc2c74ba189022e82608cc1102690e8623085e309f20e82680c4a5094e057258dc3cd165e147c58d49c3826e270c1e64cfb8a321a1a22ec45d19f531a61708c68805300a468088b298d30b6c5be4c2981d603cc3b240cb819628c202ac05511d1032e3968406805300a40658c05913222c428687cd173b0d540788cdd100d289e10486788053032c014889f0a0e21663e4876b9962200a0e9c0f1185230140504029819600a40e985031739074e42c8503144e1dac5138c6903a60d5403485010fa603c41918151044208a408987a0944f209c51385070f7521662818858993f035c191485990b22e763df835501e20c8c11287f890b32e7464f876b90b21daa66ec2250645216642c8d2f19630d546464c9f89b2074c634c35518d132361128cba98d3089419180f119e1074e3dc835501e20c8c10b825f0712140434481d310f12e763dd8a2786aa03c464f49e98c3e17ba40fc5ab13d11dae42c88048d1311d423986888a93341c19140cb8a92226442787eb005220841c488830196049c45881a90d0e1dac45185250a1a207a3b5c3890d0e14540938883097a22b466b887307e231a426484cd0cea100407c857f173a106a365c973144e1c7a25ec3890b7212f43654483929a189c39a876b09061b42634ccb106611cce22d8732965f2cb4342485b81e62cba265c117099515262a480290fba204c0658c6910b52d6e11d8ab093df12cc486cb010afd216e42580291026171434385150a3e146c426890d10a2335c42283f10a8e105c20f80551056269c4b445498a9232341c4885b12b2225a2a4c5490efd24362b385af0476336407c84cb0802164221ac463007610d23a3c21b16b5152664685490712032c41a8cb112e5152625b8c8d0712032c09387470e3e27bc28a8cd7096e1d1c2e2854912192fae5d180588a93147c28a8389096e15245f5833499af102c26880f919b9152611b85490a8e0f34170826519ad33ce0db82e10799337619a822f0d0a18442d24c8d8052323263bc36f1021072e4c2894107ee1cca065c1cb01963412624c31110712c1617081c90799072e06581cb0f7e285e425850d10a907060e08cdc8397032c0148a1703960e2464641cb83960dcc488c503113d207e41c836f134e345236cc36f05c6039a065c6d9109e00a441087eb0712226406588b10d0a18440788323042e207c0d484d9114612f467988ad045e312240fc8990d0a220c26e8873096e173c54481970cf6219236cc6d90efd074e2e183f11282074a36cc8df00520a0406580290db2136440f881d10b2225a40fc6d909b2104c078812712b2207c58283228db303c426e86d9103a227c40183230456088c3ba811301aa20d40ab831106de0d9236cc9110db2243628088788db303c419182170b8a2434115822318ee03c408986d90d4d31de28087a09423020420346d98802284438f41458a122cb2065c0cb109e00a441083890fd6051436c84d9114612f445686850c2231dc6244d1987ee33ee230858099e70e243438389065e232c1348a870afe0b8416d86850bc60fdc5344cef815a1baa25ec23b0b721a1c66c88cb09791b663f5884f0712226426e88730b9e22c434383f10a2a134c20086d898ef08bc59288388db3106c41c8b2506de09941e346cb871208ec47e868719b223341898315033a189408686d90dba1b2c35840cb8196237a0a4c0ab029131a61c9882a91bf347c42540cb81961dfe3f3854b8a021fc20e9c3f10b0215fc23084f50ad215ac46587370d0a0b0437d824281971dfc2c18029024e152c25b851b09ba104c46f8389071a0e2c40c881d094625e4679840715e61cb439881d30dbe032a46fc9590a95216628d871e8a9700a4140877f0052323446f854b1a32225a2a5c58309b217145d683c9078e21640e9896918d221f443786c90e3e152c20e804f04ca1c841974c698b8a2eb42c183c903a621644b485010e3e284443c48df91be216c44b4b058b8a220410b8b0505c20b6c402871f0456088c28f876f0d7a1b2406186db021a0cc433a872116b70fe42bf4b058b8a0f34134826f0382074c11b86bd0d8a016400d8b6691bf32340a284d911be))) (q (q (ReplayFast.packedGroup 6 0x88c6afc3a11059356e2dc8c8d1686143458485670e8e20fc1c1808b0d0a1adc30f8815043212940e54d558f66350c4b587a5191a341c4324d4392d614343d2810f0a8a341c4b84d3b8d0a189c2f583629a4b181c2bd4d1d832a03246454d15868e2762091c131026630dc65381cd024530d61a38c3489a313542684cf5868e0cf2677c4d5081d33ae518813500ae01445794cbd841e0cfa646c643025d31f630085091ab506660cc868698af1a2462b4c7b82221d9a62bc6870dd70f241e380ab0dd5056e251815a88c701a423149e188de27825c1c5c31511120e23a8482927f2e0c67a43db84be0f6a3e3c93f0f8d27f61b989fc983311bc677492989b624a260bc34918ad1cce237873296b706bc67545af8b5e2d6a5d9c00f1a85222634e888887430d241d04b9f869231ea593c1ef18312b3e1a98cba911b0b2c4464a7d80c609ea504c56b07e215ec325841e8e3f172c13646ff8082047c05046b385ce07f60e483ce825f1acc51388bb111e07f4567808714fa209c59386ff01c604bc08289f1118a1c8429286850c3a1b22097c88f159e2c9c37f80e3010e043c2a2812f020204a450486c913fe1b343908757065e082438f8679094a149a097c88f15322c9c37f80e304be0cd4198822f06261c8409786f905be090a5b1c72106612c9e043810f0a8a07145b88a09020a0404366875716c51bfe043810f0a8a1bfc0de8c1694fb07f435988bb144e2b3c0938347164e22dc128833f01f22dc453e812f096e2c0c57a412f879a06f4043810f0d0e22a445b8545126221e434285c90c3a25a45b9812f153529f616c880d044a09ec191804714f92c9e35988bb164e20fa5b8c1c501c204c2513c1fd0d6622ec3d98355144e29c43e98b6d81e22bd61918225101926c626d89b094e30db441f4a2794e2209c3d98355159e223c1e48cab101a089465d87d3037633e436d86fb1532097c41f8973164a0c445358a2704852bae07980eb0f4129c63d98355159e043c62b86850c22186445b891784a21c92359c6b3111607f412f8a71122e21924f6c61f0b56159c2bd8aeb096627b2575c5090af613e4259872916a22d5a432c685021e151457583c7056e2192575c6870d0a0f1c1e485251a752ad618989fe8d6729c435989eb06de093c5a186870a121a1430a861d010e2ad407180db0c0213e42598b010af52ad65a884e71235021e0e6808694e307f41bd83830a1a0a043de87f7068e089419189ad1769245607c8a308d6707f448a850d0d6627f44f5c9eb0d0927f61b7895519621ef24f5cd550cf91ace48a87a50f3a0dbc359491583fa0e0c1c4850d122926c60348d4c922b24544c9879d0f7a25541a38c8c922b1e6c1aa8aea8dff1a14343861d16e51ace28484f9078e0f245a48b3683fb07f445d86b30fe2223c56785cb05c60f340e681bd038a043c2a286850d0e18745b98d251a4208645e546b383fa1fc445d867f07761a9456785cb05c60f340db83c70f66223c08785450d0a1a1c5a4861d0a2a05cc6768cef04de194c2bc86b309b6157a0fec1fd0dfe1fbc48b8bad0cfa142427c89151a3a1a124b8cd150d0d1bfe37f87fb12e219f237fc1fd0a120b8c2e28b430cfe0eec352810f0dfe1a1c1e68515036e180457a86528dff0b8c58a838b07120b8c3008abb0ca613e439e86ff048a09b40548b70922b0e0c41e45db97de2db20fec1fd0bb6160c4d8810f0a8a1fc444788bb05c618643bc8ab30ca2193c11a845b15322c741c68c7d09ce2f8a2edc5db0fde222c62d8915122f0dbc41e49158cfa2fbc599860709f22eca2edc5831362264c2c1867f0c02176c5388cbc8bb7180448b41fd8bb624543f881fd117524562c189b1122a1fbc44584bd1049245630c8993122a0ef434249158c0224522edc5831362176c08789fd0fe222ec3d982e30c320d245598651045e11fc4f58999115127ae55a8401094627ac43c84db08620fb44a08ca5096927f65cf89fc9abb03c40a74b9f86de20f42ca8a71877a2a624fec10f13fa264c3d884d7069207e4078850d0fa127f60878b9f0946264c3d8850d10160d243e889fd1976079c07888770456088c0c184db002e286e0b28a7093fb100c50d89fc9ab70fc42df8c370af6036c0718b008d8315ec60e856b0d82232a690c1bd1a412fa62bf85e717d1268e009800b13451bae0c986ea9ab3280443c4bf78d522fda58dc7d301da2c6a6abc18f0dd5355632383c69aa7081c1214b7185c62c545b84d5180ae09b263ec5b505c631f4137823913c3014402b89e083fb07f44134d15975a0f240c98d1497e703e408c8bf3115131362eb82f7189a093413e4d4f8236058406a4c4d8bae0bdc62680a099d3092413e492989ae1034674415189b601a44948151023210426a6c1e701e20552575c7f5044a32ec28687ba93fb27f457541d5810a07526a5c5a50802130a6a4c50d0f9e32344044d4784b20eda69fc2210f41315e26b811903f234fc4a28c569a8335040874d459532202a6a0c583082221e426d806912522a6445d4d3f89ae272262ac8a90946100c26180f918aa1c8a69ec7c3191a1ff2494c5d7125130361f88941042e32ea120c7cb07e216b420185210a4a181c4bb82409357046453989ab0e45259e2518c0c88730bdc4b3827c807300ac01c843890cf219c67bc225044208a43a448678fae) (ReplayFast.packedGroup 6 0x13e40c48165036e20b44f680190d822c04256857d0cf2081412d443980f601d4416800d02ca05840508abf0c162f32179c12306de2554097810f024e1f6c179800f044626240ed81790d950bce1b7824f0fb61de4091850916862554097810f05e608ac416800d018605940b0847708220fb43118179089a2a6c55f860b19290bce1b78bb50fb6048c284824f16862554097810f0776049c1918359131206dc0f581db02f228a404c82f3055a0a8c305860d05960b3455f846302ca113a091c36f12aa04bc08783bb0896003c111868905fe1df454980150dde048c0be81b591a61132091c955044604bc3be82ff1526005437780d709ca097c007836f0a12093c0878545191a19fc1dd8127030a01d439d828110220ecc34386850a2a2d443088439024603e40da80a1051e091c16b41238d0e2d445a1867b02451cee0048347049209ec13e85d700d51bbe191834705020ed427946898446003c09387db0d1226240ed817d0d97113423b88d28d13088c007812706460d640c18d110899168e129821488970dbc4aa812f021e19fc1dd8bb50b46089417f877d06460d1c140881107661a1c34285150c220aac416800d01aa03e419a822f030613cc226844b157d168e1b78bb50a12093c5a189550fb61de4155882d0186168c2084623824e26222d1c1270fb6035407c8989036e12cc09844bd868e3132231c019068603e4098813501b6011c598841086f30de45b944398d0a18941608623066a04145ab441189f22c042bf8bf90af507562e28103039319ec55d4151800a01ec1158d168113043c2a2838306de1a1c45b8b5118b62dca01cc03902a21f9c04487c90ed61ea20a8c0391a7e022443e8d070a8a227c52d8970811300e46838089113e0dcc4f581c8811300e443e8d07113e2c141b9867d16660f245d684fd0c0e06ec48d40399a0e00e404484391a7e07540a882410fe105460a8836f13fa1f6a120c7d306aa2db20a8c5450d121a1c3428151078d0756646850d14e2072634483c703920f22044cd3f087209042318a270112075443c86870fa6079c513851514f5075634286870a8a17141f8897d144e022434484bd0b46323428a8411115217141f8868512fa1a1c34484bd03aa346423084590af6107c13188ca8823135c36584cd06ee03e438c83350e7634da044c5450b8a168c34484bd06de022441784db0d0e14542088cd7106e15142e285a30d1212f41b78089105e1a1c28a86850a12128c29281d50ad2188c3a386790e4229ec67986c88823151420840898d0a142434383f112fa13e43428c8d011207563448c8d0a42149435d8b4f0e6a1bbc0ea83cc8b471a244b8446384821a242a2882718ee350a120c50d14e214345138545079209040db887909b612641da855c84830f1c344850d104e12f4120443988721ecc3d28c8d12d62192044cb5701121cd221cc7a51a7e15143d9850d12d625c20e4c1c903762e6a120c2db07e22c142e28c8d07922c240dd872f0396102420b841b181a099c22d8b82839705c44de4173878e05cc1e640399a8e3554683803882a30adc3754039944e0c9469f834902a200e40e587d30fe222dc60b89b104a2174c342840d0b45072e1a4867f0776072c12084631a1e10e443381e702221c8c0a7833d186a0b4426d8b5b076d351e6aa8a27064a19fc1dd834902a200e428688b70fe230d468a8115144a0eda6a1cc8d12e221926a0c00d000a1e1269fc67f077600a408787a882a30d2401c8150993b14343d94b5796861ca45ab8c9c9a0f0a041c1883507120e0c1bd8d07069200e40a8883b1a2a1f6a11fc349137508f61978331047e08f44ff4d3d8b160cd269dc61f0d0931ee00b82231015315e064813098ab0c444f84baf8cfa11842738bae981b1b1c39f849097f7238c0504bc3820a2f0a5f9cc8510192f0e5fd89f09537125452ec60d178526ae082868514ba0cd2494c2e103f900ee01d83e89003143c39a4055809e01523f1c4610dd1118e1dd867f04820c8a21cc7b7125230d4400805f19be31ea120c0f101d603cc3db8cdf0ecd072e6a487ec82a3090433f83bb02a222dc0e587d301e2203465d8223045626ac3d041cb911e32342e2883f07060db45ac8b0507922c240dd808d0ed234ec33a831706321d1c35b41518482143408785450cfe0eec208843908c6072c65d822304561f8c0a889ab874204446a78d470e4505465a1815110591f8e1bd83831abd072e5a181cb0f79118e5a189551ac61fda21cc0f101d603cc3dc876704ae088c644441190760e0c1b78b5918ad0906513867f07761ebc3d98d0f1a861e5c2e9825118da10e20e5c38302a30dbc4b84039821e35540e589ab00721fc43e98c1701e2079c4d888a910f2100c2db8bf30296011c54d40399aaa072c0878a271356160c1208c17082200e42d582411686316c69e8c0d02a1090664687e30fb60e0c1b7886482a31f2c12089668073054426d85d70072118a4d5c50d0fe220fc1c189aa950708a469f49ab821e305c62a8d408397356c2dc8d61021e32345a18a830fa620fc07883830ace0c8c3428687042e187c28a81cb135614844544a8386de1ef43fb80f103ce32ec1158223042e20b457c8111150620ba4d5c4d7135535861b98a709ab7356c08785451ac1358e1c189709ac32d0c4b8837b07061ef43fb8cbb0456)) (q (ReplayFast.packedGroup 6 0x182c4d244638f22261c34a8693012614dc3178bd100ee0f3c16c880d19060842225c88f04be33d41a38c630dfe028c17583ce887334541a388b7067608bc62843d9904e1e4444a87f1172233d468a89ad18c631cc08e863f0f422a0c2fa85f1079e203416c8073054d0e361bd8071115222c44af8a37104e049c1c681b7038a15c41d9c7d30f2233d41a389ad18c604743d08b1b191e31ca1c6c827112a1fc45c88cf501f204740988a83193d0de6366875709ea04dc295854f14aa016c00f84b50ce6263a182cbf306450bde038883e82ff11cc179416383222ec20b0c19b033e25e2060c00f105901c61bd801900e221041bf838106fa20a400c884106de224c093817f117a13e433e8509101e030445584a302c2073408741618032203c44983cf02c21fcc170890718d21af42f2867901162e020b0c25f068e08941758323014e281a060c84106de19f42fc850d0faa05841e781b713121fcc17f80c082c3210428687d506de19f42fc889305b2030418287f281830d1c4d68cf5194204743b2407186f6058c038836f06fe0e0406081610a02220c0bf88ae82c3049c0b085011146128c2868379036e201c4c482f686f314341b785010a1219f427c83cf100e0de417bc2f70fd50de644182e1120e246c2f2867901160c5c43442f7868e26b41128b77064505861b781270a1a19f428085f9100e0bdc1e781b713121fac17f816085ef220c16c8161060a1faa0b0c8070f9a097c1a389ad19ea32845bb816081830dbc0608379038a264c0db81270fa2262440582f70fdd0de61b783cf01820dbc286899311161f4440582f70fde0c16170810e85ef0d1c4d6822508320c8a0b0c11d02c103061b78a750d360a044af86950a2a0304179c47105cf283444040c18146043a038cc1302c60dec53a807105ce0abc16182b501820dcc12789550f7a08140da883c840b1a6c1408693188e01d4182862f0422183455f40c194ea030441e85bd03690306093869b0502257c34a8693188e024424f88370a2a18cc3178913141a20ec55f83cf0f7a100c03b81b7105e262406087da80e3058c1bd81910336067c28689790f7a20dc4af85310d361a6441e8611040a20f444a87db1a2a0d1c4d68cf518c6047437f863f10ba20b41e785f10bea01c416c82a70fed0b9e418816306f6006453a8325024e26540518281107a0b9c179824f05ee20dc1bc838d0d3218440da438d8a2a155429a89791312028407c87db049a0d0a1bcc6950a2a14d44bc80a101f21f1217bc5310d32184433d864e85e720c40bf42818d361a54349853512ad058e0b1828106fa1404410428182c6304a123c6ab0d29058e1bd824706de0dfc1c0837d0a1a20643dd817f104a1fd434d86950d26311c29a8162848f0a041bd8811106e2ab428a82f3154a091a179caad0a2a235a140c37b12be14c434d86990c22091c1b7837f07020df440c817f1049091e41e883110220e141c3817f040b0ef412781b58c02193a0bfc50909f22d3459b8bcf1235058e3bd86370c5e11dc0508aff00ea183410840c185ee03020b0c8670eb20d1c19141238a521d4c2848728821f13e459985091235022628a8aac8033006404483c9037a06dc1e380ab168632340938685056e26241754089870620fc00c850909f20e2c1c68b430246043c0e6808882470e0c41f82810032142427c838b071a0dec5a180db01c612cc2578b331602176c39e86790fb61afc1028d15128220ea087c0190a120f3c09b80a707160e3427c80899666246a00ccd6112ca043c093812f12aa00643c8883f0706048c0ab8089042e3214112816502c21fc464184770b8a26240bc844d05520a1c148836b17a219d424a8afb08d502260918019107e0e0c34286110d0e1e444aa812f021e15141dd817f05fe02240bb844d036a0c8a044c12312aa04bc0bf877d00320bfc1dd810f0a8a20fc1c186870d0a18441238a9317a2058c12f81570a2a1e4421c80d702f60ab41518287051e0dac0508311014623dc4138b9101121984345424785fe1e4458d8323036a2cac4a887a100ea0584050417f8246055c00c883f07061e444aa812f021e0eec09387f10b8a26240db81db02f205dc22683cd08ee0c8c15682a306b217e414382cb059a0dac1a18a8701f2099c09a4123803220fc1c186850c221a1c3c88955025e043c2a283bb0246089417f817f036e11340da832301ae2c6c12389c2836b097c41f867f17220d1c1888b2512e62f9c1d989f1045e03f416b828715a20daa0bfc955025e048c11282ff04be006441f83830d0e1a140878545024e05fc0c1818501ae01d45a8873b104e2c94160837882ff2c6c191817f172201ec4b987a101f20352091c019107e0e0c3c8888f12aa043c09387f10b8a1de40918223131206dc22683cd051e0b8456085a3104d048e00c883f07061a1c28a86850c222554097810f024e2c6c3c88571089a0aac0c384f30f4201f464183d9002500664aa812f021e0dbc127812305e6089417f8019001e112c0bc81b4889708943be82ff152600540b1843901ae05ec15682a30bf20a3c6538a29105e127c060c067018110e60078225031201d4050828f048e085200cc955025e0bcc112877d05fe097c091815706de14241278b43021e15145da8323068e0a0440886870d0a2a7c21c8951055a0abc2fc860b157e) (ReplayFast.packedGroup 6 0x1f4c2268815077a10e43478103077e28843f883c5025a091a345c4a3024e0c740db817f09f22ccc3458979141a04a45bc89bd06861a3657887368d1714541de43d982b2220445483d9012a229a1ecc15911020d0c45281f711461e241d986430d36188c1c68c15012621c440d847710090ece0ac83b303ee01c4451888310420414458831d037a0734087833505660f1a1d9c159076622a444788270be20f621d9c15903ee01c400c831d037a07340bf83c709f21a2c1d9877b021e02541a182af05b6209441187d90d3618cc60a85d317f51a2e03883c705b205643c480950686043c45388a5071a0abc34d881b10e114f634a86930a2a184429e40ff96021cdc07f86898e5e17ce2038a308a7b1304586858e848f1aa41368239020505660388247064a05643c8853d117630fc3f88b9118c631cc04883c9078e06dc0e282d90fa6203403a822505460ab42f980770c1d14f60ac8247089607dc458444b8f221a6c2988a3f1836188c45b8611093e159c2d5858d0802134c07c8b710fa607ac2b0415982b2112c0fb88af11060252225c159096e14c420d844b1496264c445838d10ed112e45a88870129106e03885ab063a06f41e384f9083618042848b21166d106e445834282b312dc321853d03ee220c1a188ad071a21cc0ac89de871b07dc03883f10b8613e428483c91666073439b86af0e5e1cfc2048491082d0d0e03885670b560c740de81cd078e2884087424783ee106c1238883116202544574247848e209c44785f1068620fa123c531083612dc2258a4b161e1a242f88825071a091a225c41b00e2230c2258c3f104a222c45a88cd11fa33641e38bef0ef20adc55a444b9186112c344c60116420252225c071078e222c45a8d2d0895106e0fb8071083614f43f588831162197618e81bd039a043c16d83c68837190c0fb84b704be14f432e85d30c6628542ce840102b208bc20d453d80e228fc29e441b80e220842e183f1063a0cd4096841a8cbb07dc32e80711106159c2d583c71442112a29ec69b1836257c344898d0a791a2631b85310d36103c2698041035e028424f8ce1079119760fb88ac8cb302842cd863d0d25195626888788c7f320c40646238b360a022f2c5e509a517d62698423081d17c60e2831c8bcb33bc266404d809a04da106ca030b1e17ac10643ef883610741f78c0c812b01c404a45db8d362a022d1c21711e914f634d84990a622aba026c053009a08f226fc2190d61112e03883c9078e06f40e682ea80ef111c03b443f931a262203bc077158910e628a84c087b30414038897913e20cd41e483c706260acc0de81cd03a230b469043bf8bae238a1decbc509c2157a1d9c10517862ab419a84710a520acc431409587920f1c0de8094871b01c41888331065e2f9c1b28363068613e407e82b9040e10fc492437792be14c43c8869105aa18bc1d8844d03562f242798bd086870c440388331065e2f9c1e483c701fa0acc69086e306ca13ac0ae431d80e20f22123c071077620fc41b883103ee20e41e483c7036e06f404a883d0d36306c123895f05aa06ac4738a28848f14c4348862f179213cc55f41f780e223e204ac50909f22cda038c01900e2025445f416182622b7c645411f8a562de4591409583ee025403881610946223c1df83bd06f6047c413883f06b60dfc40a86790ace22dc68a87f1120e1714675868d00a2040a0fbc071012a07dc105ca710fa507de03888a90f2202541df83bd06f60eec0fb838d0416184441f895506fe0e0412386ab0caa197431b862f042201d463986ff01420c7c18e83431a9e168a123c545146e10e42de87f10d1a1944327845b13c1082e1c68071012a22a40fb816b111e1e441df83bd06f60eec34c8cd304161454298853d11621aac32183970a9e20fc4aa837f0702320c23b82470d1a015c02889e2848f0c943f88b9119ea0ecc1128c630dfe02cc156420b8b4e16ac2e18d59116d07de0b580711152223c04a83bf077a0dec4af86950d2622c428a8611023e07dc45d85bd0a9e193c27a85fb15ee1c741bb837f070225320fbc071104e0dec31988b70b56112c1178343067603e45c88131026a12cc1318940823f01c40fb4095823e128c038837b07760e341ec864302c2137c5b889790a2a02542a28246812b0254038888f107e01c400c837f0d921b445b98bcb0eb60c5c29484ef0cf2082c1b444df864a03e419e8343172208bc17188950b9632da1ecc4b700e20dec09388bb0bb6179451b89791162137c28a81d10d3228c409a86590cb618cc200804707b1179634a851512f1176e03888bb071a0c9444784a306f6006407c819b067a0d0c5c8822f0b8a1de42258693146e2fbc45881d1079e0ad44ca8463902a040a225c6110c662ac445b43d9886e22dc2018878871b01c417bc82703ef0df441f411f80e222a417b837d06f60eec1c6854503a2047c32186ab07b21a4a08fc37f07020df41c681d10a8a01c441388a906f60eec09388bb08960f3c0fb811f08c507de0fb8570823f01c43f888bb06fa209c454888f07020dfc1bd82d905c20234364880d0ec2047c061811d19160d0c11785c502622f2c18b8abb043215ac5f4820c823f1fc464285c50b460d0c07c811f02622f2c0ff8abb0f4217e40a845a38b4601ec03e87a11526084c5e882a50caa334a2d1c2ad0546))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec59b427f8b7a23020d1c5010f5105460a8807b0556068c0c4424f872a0d8c15e8684848f1dc411187f8847b128c11885210e6e23943978107080e130a118c4a312f212fc0838a10844f130425f810915e5082e1248bb2840b16842d286330bbd08064a0880883f725543fc409f86de027a0fbc363073e0f1c15882ea83ab1f343c586d503ca0f9a0e4c20f067500a60f88cd10051071620185b70b2106d61a2833a82ff064449a411f88ea3264314409584a22d92026c4c3098a13b429440198032013404a884106de22fa060c34719b9021e07a80ed0ec901de1088075014101c629d8c0e809b0254026820b00bb0dcc4b1404d80ba20fc4478095009a0c944aa816b00e20eec09380771162074404387f10b8a0f345a9890705b20b6c06080db02fe04d41df811e82ff036c133816189fe13d44f7411f991613fc27a84b3031615c4580857b121a168c0fd40c183a201c41e682db120e2d4c09883bf03a204c44db8071079a0b6c4838b531586006468e80c117ca2d4427f854f091e1d0c3a086b7171624fa060c4f5136e058436686c7094e1d5c39f811e810f08941a3832301ae2c6c4cf894480ef01740268071024e01dc3f8808701822b0a043c7911176021c311407780ba1e4404a804d12aa05ac0938225068e318c191844d1636092446c821518da31cc225829300ee01d417e860f0421017604a836f182602541b78955009a05fc3ed8127024601720bfc225068e0c8c06b8bb50492251463680f91766011c099405d812a0dbc1278831009a25540388127079a01743ed8ac316a60b6c41e869b02fe20dc0da80db0392241c35881030e5a1b2409a89791462148c133826500ae14542038d190d22280c54841b5812a0dbc03883cd05b6241c5a9883103aa04c20bfc69b1836257c31b83af1452021e0f5898880bb01c411283470646035c5da82491385013604a8955077605ac038801900ba223c41f88270622021c45881d117ce27c41978331079a03f40bf804d0fe2241c0e2404d907e0c4419782b3111e2f9c36482d9066203e4458825f044a0bac32186ab009a035c5e581ff040e06d43d080d502ae0daa0dac1f7040a1a4a026c4ff06220cbc1598be7011a1bf435e86c913e213d41bc891b051217ac026417f83a201c41e6801912fe052427a81370a56038c3aa87530d6e1b8c1038ae2810f02544aa805d010e1fc441f88270622223c09381c501c6012c09b80c1836e020a043c09512aa0eec02e883f104e0c4403889f1066222a407c8531010e04b40da80c102fe14c443c84d5099906d645d8a3706ed05fe26983f10889021e04a895500ba01c4413883f062227c44548531066203e4197825f111e05ac1e682b30bca134c51f84d1080222ec5878879010e0fc420b817f0c960824100857c82ff2f9c04686fd0d7a1b24188833101fa0cbc121804d0c26161c33c84a515c903062d885c90caa22da026c72f066203f419789f117961adc1218137009a16c400f8405137e163202ec09500e20dbc4088831049e01743ed8779038a0c54189850908220fc4417817f0182304a0bfc127024706dc4c440c196a620c456183cd107a0b6416d869b093227fc5298cd91075017604a836f182602541b7881100ba093c03883bb036a06f40e683c3102208c42a2822504be030441e86010246036c071812902fe0cc2091c653195230dc22c812283ef01ec4c88b2a836b02541b7881100e20f3402e8231044a097c12788310776030441e808705be18040fb8ca9186e04c409b801f0202016a060c69b0efa2fb43488abf0c6e243a02ec09506de08c412786950d321a6c308883d00ba0f0c0da405d844a02541b78071079a0b64102805d001a0302102c07b16560b3c151405d844a02541b78071079a0b6402e81f7107a0814049828083ef038c06d825f012a0dbc127883100e2021c16f860102fe27c41978331047a20dc117812b13fe20ec4988a09105d05fe189825b150d0176098813701f2041402388370a6201740bf84d304fe1a620e2c07116a60fca0bfc5310bc9048e5c983f9091a0cbc390874080bb14c426986990b2e179201ec05d044e00f204ac0190246224c45f817f012a22f20bfc123003222fc0918019112601c40bf87f3063a071440781bd039a035c0948225021e0c8c1e382b3068e0cd441441c58032048c0bf87f311260d0c45c86430be21f540fb88b3063a203c0de82250efa13e459983cb11560e3443d8a4b0c5a2ea20bfc0190246224c038865c82b3138c4a14123876605641ec824702460c94038812711760c7461f81c50fe205fc46c8b1a82ff22ec61f87f117222bd2091c1f70032106c18e81bd02fe13e459983cb0252048c4bc43cb89462de44de87370e521cbc3a984070a522832123c1f7076605640388247110622c418e8343037a0734456810f0c660f1c16d89170fd5091e1ec84a307660564038869b0d16091c45b84630d3618cc348852f0f22188c24f843902520f2c31f866c88c71a6c31986910a2a28344de840113be21e2123c3d9048e038c07083b30d36128c2d585670a7a0eb40ac817f0d1601c40938791107e1f4c31180a308c610e409483bf14420f12231c791089a1a6c1de43bf8946118a123c3d90b5624cc1fc89bd07661a6c25185670a7a0eb40ac817f0d1601c40938791107e21e431180a30be2) (ReplayFast.packedGroup 6 0x23942418343039e2b7c02880210161036623f866514a2153a026c8b7009a1344456404d916e02a441180fb06a61ebc0eb88a5020a01344b9883a809b20ec45c80a9104603ec1a987af03ae2294082854506a21fb41dd888718aa0e3c1c88177009a015c09a8133168e036406f83b282ef02a441180fb06a20d4c3d781d7114a04143f681c302ee1f3a026c6cd15e61d5c02641778152208c07d83530f5e05dc45a81d7114a0afc3c681ed0cbd0afe1bd83d313e1075e05488231076075c1bd8393157a22e20ebc0a9104620ec18884b702ee22d407d854506a21fb41a987af110e1e340eb88b90bb621d4485805711362f9c4d38331065e03f455e847d014611641f741d7907605dc07d80a910460d443f68353057e075c3e742bf86e20c44592823706c61a1427e85eb100105de0bb87cf01f60d4c1a887ed03af07b44c44085955a0afc1998313095e021416e81d717461c8437642bf857e08cc257cb4705ca014405681330ca619445e585fd0d022f5a0c9c1010262058c0c988c48387070c64d417782ee20ea22ac9e1026d112e08081b9026105de1b8899281f722dc44d850d0f9e03ec2e288c30fda0c2426681ed14ad03ee28687cf02ee02a441180fb0a0222b40f6844b095e12b461b86011012296445a444b89f214241bd888707a619e4198856b0ad203f447283f901c612d21e9c311107505de45b889b0a5622dc0bb889b0f5e07940788acf07ce140445683d30fda09e4482847b02950f4e0bb87af03ca0f9c16c8acf042e03c444d88b701f61e341e988b505f206ac0c143d38b8a18045c1887509b609bc0238d4c82ef20ec3d788b71a6222b435088b50c021a7c45c80fb07aa0f5c05488230cfa0dc43e7880901e205dc0c140fb89da112c1e9878d01f60a6c3e7889b08aa140c45640fb91360f4c29e8323101203ec3e7850d116d03ee0b5817d11a603ea29ec53d09db0f4c27687af03ca07cc3e78c6b115913b644d83d309da1f3c0f684cd116d13b644d87ed0152208c2e2877907a606dc44380e1026e2f1c09889b7008e04144c08875114a13b44e0826907da0b641f08503115a13543508559152d13b607085c50152208c3bc81b7110e08644ea883a87a7226c45b850d07c60f7c45b889b0a0222b4350869f11720f4c3f6844b85f620221e9c8b50c02230c44d87cf05b2221c28484f9196a2aec58a88e5018626241e98ace876b0fe435b40a9907602a445b415987ce0f8c1d2803281530564276844b09a222b41da80a90fda236444d8acf0a551346280889a815313b41a2878d09a222e42cb86a1116a2cf42d181b5067a08bc12980f908aa172c0ac88a509da0d141ef82d9113614243008b1504da194c4bc80a914d1168e0ac88a509da1e341bd86d30d0e1a1405185210a4a051444d459789da0d143c685970da607d41f3878d09da1b4c18088088b2f13b41a2878d036a094c22a83e289a313b41a2878d074e1a7c0da825308aa063440444cd8a0222b2225c4ed07a60044404889b0a02143445687cf01f613420acc4ed068a056454283d309da0d140ac833d036a133412986ff08961f3c0f487c71011112e0ac84ed089613340048345150a05ac07b8322899b22dc1dac89b0a1a13b41a280fb0645056627685970fda0564667880882b313b41d388b906f613341da878d09da0e942cb87ed0066168c369844b068a1f3c07d8849049209f413d806702b21a842ec4597916e13b43c686d30896165c44d45a3916e13b43c686d30896226c29e87ed0b2f14343e7859383d22622225c4ed089622e41a289bb06f604642c984d91a51164e276878d068a26ec36981ef0232054c0328cda8b0f03ac52144ed90a213b43d78019113513b61a484cd0f9e03c4276852907a60c8a29ec225101114ee0758322899b133445b452b8a1a1f3a294c3490022044457e833c87a70f4c4044523869e092453e8c668a1f221c0b6c36f06fa0c441988365073e0f2433e80c909d605b43f144ed996220221e9c22b04461db20bbc67f064a05dc1e987ec82ef05ac667822501f605ec0bb82a307be0a3c28743d387260c4419281570cfe221c592823709da0dac34287af0bd6079407883e707be0f4c287c1ab077113b61c983110b8a2c94119897317ce0dac34280fd0bd60a3456387090e06144c046876305ca189a1e9c393199e1fb41578311164a0f4c1b58685088308cc220828c87a7333c3f685cb055e221c1888393164a25cc1b58685045e08cc58982870c22185416b828d07a61c24191808d042e0b941378601183d13460f6878d0f4e06220c8c3c704d209bc0c882bf19d91336286889a898b18042df857a897f038c4e0449d8b360e82231c50907e2104222cc9690476322a07fc5690ace03fa226c4f113cd044e08984ce88970e9c11f42819882310a086c333065e066c08641fd9956143c0fe8387050107f65a684fd0a1e246c59b81fc8873186c11c859288370b9413643d9859a17da1e5c407020e28c21e1c22f18fe2f642c743bf820a128c2618aad066627c4119823b046e067c579840700a22f4c39643b386222f9c664438d8b8e1de457480db02c10de62dd8d5086ef08ec66c85af06660b0c5fe434385ca0b7448d431d89d21f2216fc49d0cdd0ace1c1836f05571a1c34283c70cfa191c5d7428986220cbc1b1822f11dd0a0627e83c70792)) (q (ReplayFast.packedGroup 6 0x1a743604139909e201c0d4893d03de1b4c32c83e107421a8c5bf81b50272094c2a441a98512213c40381a918721c945768323044608ac3e0889907860e84088858907ae052c0a7804700ca21cc26e83f1088a1a9a177c2fd05de02823e7c6d3049a26bc49d46ff8dfe003a3d3c0b312a11e4e17d88ec851322c414487a68243102c0904289907222c45ce87ad100e1e4c427816b05f60894667835101ae2ddc44c81ff0f8e0f7c1bd87cf050e084c496827d008e169c09b813309f2063c07c894510420c4407e828906d61ad41fc867b186d1f3e4038793109e0bec1a88225199e05ac5bb87c707be0a8c10a8075045e092423e8821164a22ca3e3c29b02fa234a3e2cb3915991e4e3c98c050f591ebe2eb8c4e854f269415347a79a121f323c9c01911311e4664880a08f1f088412583991191192e125864a8f1b095c5ef40118012004407b8a128f170c4433c46c18d820f840f7847c8f13034c0a7478386f6312447e45a191a2165c17c85a08f0305ac3f588830646085c0d481908ef70d245938659067917564ba8d1b029502561a780950baa01a420647778c7618dc2328aa08edb01143494281822a0a020eec72503ba0be23b0c5111071044e20581128eb70db4073475984d208bc67f87228e7701143484243964a25cc12180fd16dd1c9e1c081bb07911c9637b83e107461b4a37fc62900c6196237bc34d07c60f9c18686588ddf1a2c32e4277845e09dc58f832e8ddb0d5c1ea83410065160e30c85b108062b4c2c14159820a25ca05dc3e3058a069405d80a0800b00140ac40df800a037a058c00501611276002849c80530014014403b800a00ea03bc00500ed191e0028646897b001425e41d3800a074a2f8c0050be11b560028c728da7001466845d5800a1752164c005059100ce00280328d97001444846c1800a2222356c00511091aa6002886c8d1b0014424468b800a20ca2d0c0050b410a6e002829a831b00140c64589800a1622332c0050f4d197e00286ac8cbb001437b465b800a1b521f4c00507d1113e002844e88a300142284659800a1b4a163c005058d166e002859a88fb001423e4479800a11e223bc00508ed0be600282f8814300140504655880a2e5a2d9c60111390a8640982a10f75160e30c85b301f223fc54c45298c6e0ea434b43c38b0614a2102c58307850136102804c8c97236c02642018b0608022fac5830be9191e32c804c812b0254026463d9316013231cc9ab009918d66a5804c8c6730d4026462d9a2a0132314c9d90099188e622804c8bfb337c02645f190fe01322f2c91900991776629804c8bb7160c49c45d9980e01322eacc970099174e531804c8ba328d402645c7953a01322dfcc75009916ee392804c8b4b25b402645a3984a01322d0c81b0099167e500804c8b3b18b40264597982a01322c4c72700991566533804c8a7b21840264459944a013221ec99d0099103e4a5804c84ab0954026425984b20132125c24b0099095e12b804c8817102c02643ef8c6a01321e9c63d00990ef631c804c84a3094402643998ba60132193c5d500990afe2c185dc85071744026425d8b06097204cc5a50099025e2cf804c811f167402640858b420132022c633009901062c185d8807f160c207400f919e0132006c37b16d500160478099012e249c01f878908b201041e9800f000a0034416891f0a2a28b2020c789008a003c0028041001a1d9429884d280871804654403f8f2200fc007800d000a1dc41e98099012e023c3c1816d145100fe25184b708b20f4c0078005001a15643b381ed0a7a35040828aad0986145401f879100861d9434f855f0ac2138421484130505010e22c8005001a003c2ac876707a614f46a08791007e2ab40f687830a420afc350878f18fa1164002800d001e15643b383d30a7a3504082879103da00fc15f86a10a122ab429084a30986021402142bf87a6003c6a08aad0a4214542518105098612dc22c855f077a1584270842908261424021428387a62ab427385150f020afc3c781050946003c002800d0a12010c3b2869f0ac211fc300864d0c2228ec34b804d06f634f2021c78f07a6041404c804500861e0c33f82830d0a0c9c3c684070b3e1cb432085e10e5102161e98aad09ce1454002800d001e1d9c0f68781057e1e3c251810509860eec2a28783087a1a7c3c887930a121494141868507320c9c3c685d50eee0214675432792120c9c2c4867885071e0c30a86190d1900fe1e9800f000a00342ac87670a7a3504556851508b207b42cb85a7008600fc1a8828306120fba2cbc7771472172c15f878e8ab314343c8453d83ca00fc02080f106a6052a295c269014e09aa287c1970d0913b634a865b0d3113460e78c10899b2614013857a895f141c3b34483820206fc0984459801e001400687c10eea14043c843ef8b7a1e3a1e9c77b0132025c0478043001e0014020800d0e4631946a083450ee200644934373803200e215fc6a117890a5600a829483fb0dc433e419183220f3a0ebc0a5083905de24582e50ca505065f38adf134e25a44cd40fb80c6319a06fccd1028224ea058c69d060602c2054c37303f9013602688510152208c41d850f116d03661cc8b3a8043141401040b187ca0a6c31b86690cda1a5c28a80d880432f9c4d3839312e62c94343868501fa08cc28c8615165a) (ReplayFast.packedGroup 6 0x1c4a214c79f01ae2c0c636833f0862322220ac0d70f3e17140b5882b065a204c20a8429042a2c0c636833f19120a3c218c0a101f214c40f5813300ae211426a849b0ab910a6017879f0b8a1de441581ff04ae094c2b3808b0d621b240c580a103d6262220ac051026604dc07c80ab13ea0cfa196c02f0b8a07fc188877917ce269c27c8adb168e02ac028813304da03f4117832d0d6a339c10a43fd82d206120bdc22315261f9207fc07101e20d8407f83fd0bf203b407a877104462154300892b10a62a4c3f282ad054a05ec03a828f09e614e405043fd81fe01c407880ed01ea1dc441580d7109a236440983110946292207fc0f100e21e7c1b080ed01ea1dc406b83fd1056097c0ff85bd082a0ff42de8855105607fc125802f04be13e461b8ca70a120fe44228327084e213407f808b04b615f21fec82b10aa097c11181ff1256214c549877d15aa13942188857085217f4409850107f910a60ff8428886320ac12f81ff0c9610a62d584158ace261461b808b004e096a1fec02f06220e4c2848be7164a27c4605891f05822d843aa87530df629fc394407181e20d8400c87b300e217e40788019052b23743ce407181e200643ce80710f660dbc14a82ff13261ec214ac01901e21ecc00c80f10f2e01c416c879d06de048c1e7407181e2006407a80ed0f0a088c01c87b5054a26a41478293052a01c403b43618f3200643fc42f383c20282173c49b03ea04e2033c347044209244d68c6d0cb200cc033827a805f0d84214887d08e211bc017841510d500be017887d0862223a017c02f0bb60bcc435402f88e211bc1f68475005e169c1418a2a805f1a6c43e866707fa00bc345866f05ce136c3d28019108e0c0c3ff42e790fa11cc238843708160b9a333c69b08d2199c345c0450d1510c6280849885e711d424c828310fa11cc179840b09aa10c2264c40b09911a6e23a869b0851176e2ed887c8d37133c3454475911e140443e44299116223c23a846f08510d862d5856706c110a630084288d172d0c449463d8ab602f42ab463b893219c22eec3450591176e238846f0829083605082f907de19ba000c001041907de1b781f68bab0d5c3e7456586ae1bfa0eec34d03b9158e1b68726887316d421c411389b2044a002c34b000914a634e85288053024c01445458a8a1a8a26ec54509b9138e2a284e28ac3151435544a18a8a12822a0c5450a8114fe2a2853e8273158c09c455d8aba04e22afc5610271156e2af81388aaf156c09c45558aca04e20f8c1f1027107d60fa813883b7076c09c41df83be04e20f0c1e1027114b6296813883e707cc09c44d789ae04e226ac4d50271136e26d81388aa3154409c449f893e04e22a9c553027115262ab81388937126c09c4499893204e2299c5330271150e2aa81388a6b14d409c452f8a5e04e2298c5310271125624a8138899f1a6c09c41e783ce04e20f5c1eb0271131e350813888c71a7c09c41ed83da04e2222c2e3190110a62de864c884f102c04244158b862a321d0c5cf16f50d8623884750b190b5e1c9863c85130dec56141d59282265c20a8aee82f30dbc0734139827220e20adc35310b504e609c88af11622264403815b1166323442781790f5a1a8c1a9885b0a1a1f340ea81e5159e03c41f18223035e06ac06a87c082f3049c44c8139115e056c4598c8d109e22c414487eb100e220c351850d0f9a0b5c41083450d1626220adc179116204e4457889905121fac28485cb110618042b38cb51326176c55d808b02b613e433c8b8706c2184c2f7417985121fac09c88af0b9622c444c8807110605e442785090a1a1f341d0835310b632ec10b822316321f043008cb501862aec65c43a1916204e4457889905121fac1d0882111061eb416bc5090b96180465a8abb131206dc16b89d48743201c0bc884f027222bc45883a70f1a06d412c899306e21f345bb829b0cca06220bcc289027222c444c8c9306de109c4108ce500321eb41a4828901e21e0209cc80719c61f340bc8127074204e44278d3f116603c441c842710420d2450f85dc884f22c4441816c82730e840bc8ce30f9a0794403830307760a24078835303520c8c09c885b07be22cc111882106f6299441c83110c7a0cc414180f900da17521d0c17911320a243f5880707420eec1818353035204e4459876110410e8614487eb0b7222c4441884f10720dbc2b384f90a12022c599874711ca086440a84ad128107be1e383c905b6355a0bcc83902f2338c44c87ad0032213c3e688b105121fac44183a1036e0a6c0f788b3120e109c14487eb110604dc098805101f22b044108259068a24da213c5090b8a0b5e06d84b30821081648389b701b6118a0f7c019109e1a742d1417985121fac0f788b311321eb400c88390a2220844278ce30f9a0e8414d83a30b72201c181856702f2182c1488631040a0b5a0bcc807068a1f3414d83a303d20764213807b00fa05f40bc8aa10646088c23684f30f82150c263897a884f201c65689a506750e8614489890fd507be44c87ad100e338c00c884f06061f3434e86cb074220842b381ee874300641a2884e83df22643d68019109e1a7414487eb0b72201c1818ce30f9a1e0c11d89010b22163c14d84010c2214a441c851506222ab419988a301f2334c267863b0eee2a842718429084e29720d4c30306a6))) (q (q (ReplayFast.packedGroup 6 0x17e41b18365032a032410382b90bce2b1c14687050e121bec0468d53009205f444e83030166086c141826f10de02bc1fa841e82fb18142758442816719a42ac86110d0a2282037c0210bf2169c2de889d052e01bc65940ab83c207d432d847d07c1008641a889f00421bba04fc30307ca0c340fb40218156027c010889d00de1f9c18184570156027c010889d00de227c41a80b302d6195c14d81ed03ca207415787a917ce13dc282817d11420ea4058417d8fce14444b98c0b164a1cd41198cb30d6902ce44f829f106901fe15682a501660b32037c303044a0d4466782ad0e1600c4059817d00fd008644f8835015619f41b887c900421f9c11283510f260bec48282a5059a0f9a010c835113e19f41b887c90cae207418880ab0b7a027c4d383dd08ae07b40f284f70a0a1ea45f3806f07c21b2c1bd88a111fa0082037c7c903ca1ea40f6829b0cae20741e8806f055a0aa4115822306360a443ba818702ca1f7a037c83506221f24037807b168214e434586e709260a9414382cf051e1dd4061815d18121a4c4504493842e2c6222bc3e7088f0d4c4c443dd85e20a6c4c48acf053a11aa04fc89f106a0a7c44f88350dde027c233847f01560f742de889f08ae112422388350cae207423587a917ce194c16c89a90fca085c11284e90fce062458c81ed09ee0d0a235c0f11369027e05583dd08ae227c41a84930f92168c40e809f109601f42de867d08d61e141f685dd13520bc417d829b13121f9a2eec2171181027e188837d013d168e24987c9113e20d432b86ee8927227c0fe8834859b069c16643dd913a115c44f80ab106a168c2d383dd0bba19b42498467092a21bc15682170456088c3ba80c30afa160427b83f50d9917762248835113e02ac229807d053d168e44e8449113e02ac41a83dd0cd219c423384539a4e0aa21eec89d06061bba14bc5c3196621bc17f89dc8157227c39c884b052e02ac3d48353031a1b4c1d482f107c102ae41a80ab053f07f43e440ab824e0a5c39c884b106a195c40e8be70156063436581d90cb502ae055889d0e72212c32b881d052e16f41a887e713120a6c0f684f70a0a168c2d786170c260d0a14bc0ab113a1ce442588351142264c1b887c90cae20741c9829f0f522c9454c822f08a60a5c1a887e7131200840f64297864613a410a83dd052e0f9a229c5bd1816185448f84e707262a6410b822508ba1f9c010869e853f0d4c56781e5053e0f9a0a3c44708a6183a055c147103a1cf42728835015622842ee86ef91ba212a055c83503fa02aa0eec2ff044a077432f8793002219641d187a6815720d43e4865710960dbc1c180aa8caf0d1437741478e7a13943218835028e1f9c2e2816d1096195c45085110cfa2c941b8823704661f244b98c0b16261ad439a850508ba07b410b8acf13111ad618885690bd625f433c857d1812009c06686b48caf20d40b6884b0352195c28387c91312234414d46578e7a14bc3a681f5093e1d820a3c1471142195c17f85070cfa1f2439583510d95195e39e88350a5e195c0b6884b0eee1d320a3c2ff044a20d4592867d045e1cac464892d06a2333c2eb814707cd1e9626a85568f1b11dc336478783c207d405040ab909619f423083c9078e02ac3428b490bc60adc3454785906a03c403e818903ca212c1b7889e8f07127c09c47818a0e02c43e4477d83da0f923bbc1f50ec3131c2af474d88fa131c18181f707c91cf6306860b0fbd07de18184c703c2028431b85290a5e154c527866d0c1a1f7a0bcc179079202ac0fb42cd859a028232bc4cf0cae127c34b847d10961ce646e88348c77175c31d47378a621a52395ca5b10951ca61f7866a85030244140472782320d340f9815300ca19644dd472583da197a106c4c703ea0784106430d83ea0c341f2471587f61a9e395847483df1c541fd40a5814a1a9a017c02f03dd08160178204815300bc054416d805e05b20c8c02f032100860178020847b00bc11e4713805e27ca1a1c02f06850dde0178376876700bc1d9438d805e0e320fbc02f03ed1bfe0178b74813f00bc04f4001805e00020b0c02f02c1104601784108def00bc472410f805e043a378c02f12191bae0178c7c80ab00bc02a46e9805e1baa175c02f05d51b460178c8a8d9b00bc58041c1805e0702364c02f19f11b1e0178bfc85d300bc17446c1805e2bda35ec02f11d11aee01786f08d5f00bc374439d805e0e72081c02f02051ab6017874c8d5700bc5f143c1805e0f02353c02f168d0fce01783f28d4700bc5dd46a1805e2e1a34fc02f0e711a6e0178b348d1700bc48d4443805e110a333c02f0d5d188601786ba8bfb00bc39445ed805e1cf22edc02f0da114e601786cc89e700bc364408d805e023224dc02f0d8d11d6017873688e700bc35e4471805e2b6a237c02f15c910de01789fe80b700bc02d4431964a25cc2f68233154d083e107825c885307d432c44158136254a0eec1dd0ded0cae33a832b0b210ff624d843287bb0a6c17887c6865b00bc2e284b5186e129c23084111019064e017810503260ddc099431f8d5a0f7c1d2865900ea0a8c149860f088e0ff207fc3dd0f8d01c607680f501e20d840388771044603fc3ee831f10aa237c01780d70f3e13e42e2877902d620ac196881303fe10541578429045e095c2b3808b1442163c1bc86210f0e) (ReplayFast.packedGroup 6 0x1d9c0ff89bd07f208f21c4c4c70e161ee21b2c67d08c21ef41c9831112e6247c29086ba865312a408384c086370d5c1e842a38a360a8c4ac8393141a20fc28d868312b20ca420d83dd07260e2428284f706ca12ec33c831b0bd2101c397847486cb0ccc2c584070e5a1c041b285fc883725641c98507107d0f764ac8393107e141c4ac83930f7a104c25b84dd08360f7428d841d113e2ab44bc87b301f207946ae441d92b20e4c613441b87ba146c1a9835108362ab4697441b8a362564194839b0fce1ea42e78057020a04cc09a84d109820ccc2a684a9083e009435e43dd92b20e4c1c4882a87a30c241ef43a186a6331a1b2c5e306ea19f217ac2f50da50d8e491879f06a21e5a1a1c49b0e190ca633b832909810c6e2c2871a854725641c9883482772da4559405586960c2402a84c707c10156263805480231edc66787d30f92140400882a301a20c6a008cccf044a0d440088249128a04ec08a8bb285470d44667822505461d9a18dc351067e18cc5bf833d045e1f5402a8ab315510a8e17d802b0062335413d82a3049a2c2a186c0ab0319029609880a5026506763438685066218540ce82f38c422ae2167c50909f20e4c4f88be70d0e302c5b086150c421d5a14cc2990f750b36082810108e610dc397865485731c845b1832f01fa08cc35842b397aa1af213bc27705090a5e10d8ad8846f17043bc823704d2086466182a909ea1aac3298ba10c9d08de11b85c105521de416e826716320a5c0b084f509fe120c1a142378b820aa43bc8bd5046e09b410c82dd086e2f4c27942a980a2106a14bc4a701b62de427a84830d1508de5ea826f04d60b741728233086e2edc35e41878cce23c2043c087030e1ed40eec0191141021e07f834710ae0774450868d117e273c191808701da26b41ea83d70a02131c18f880e83bb22fc42b87d5187a141c07f8993117a131c0ee880e82fb196452086a881ff228407f88bf030e1ed400c885706a2143428087d503da0f9c17d880e81ff22fc414817d101e061c3da801910ae14343ea83f907ee0d4411282fb199e021c07f84f907be12b4420837b06220cc433c80fd0d9905f614b8237030e1ed400c8857117e05f4499850103da0a7c45e84c705750a7e2de8601186d0a5e0d887d5030e1ed400c885706a222fc14b817d81ae05f214bc5c3194e1804280880f117a07b4148c4c70e15047e201856707e2259c5188c6f0b1a16b44bb8417033a0b044be8645023d08de0d887d4840f129c37b41f7829600a423641b18a1a22fa0c3c187117d06a62e183f10af6329c2c08c1d0ad6008c06e86bf09f6142c2f64187901e2284658850d0fa905f6667880e82f703ac088877a82a304440748d2b1a9e0282081c0ef01d21d92024c2e5009209ba05ec4f308de1c0c2778bf4816b07ac050408189aa020204fc52f0e75027619786850d0e08dc5ca4081893214c4173852905e604e2001c003100501de1d5847d006607d41f340558cb207d4002402186a20f841f181e10065000e44f80210006015432b83450f9219742d9830307c2196428381f480ab212c04e8055000600842fc88350b66020402285970eda11dc323878d075a02d405e807705520a4c2748188813b1f2401085b300aa000c41a80210bf2020402286910a0e14bc29a878d093e12543ef859b0ba5020615988a080df08941a3825107320bfc13e4055804217e404f87e7044a000c2d982ff055a030466a8347010221bc41a809d024e32c402a87c9016a119c250806e813b0d1c3d4809d0f9203dc47980d113a102761a3822509d201d4124809c813f020443785b7106a0dbc0018325004217e412f85b316b2118404f87c90bfe05ec27481510eea030c1e187a9131205f45ae8bef00ae06dc23f8135083a100c36840b382061b4204fc021106a0dbc2308b59013d020641a836f004202043f38b5908c202cc3e4809f8ac624a427e809e816720d400180810fce00841b784610b6602cc2fc85ff02f613a40a88775078605f641a836f16b21ea44c48b5d17de06dc34583c9079e13dc1c182d903d6076c450866d0c6e02820bdc83516b2088c06487a913122d745f781b70d160f3c27282d902f503261a48cba81670dbc5ac8499171a13dc085809f96661a2a040c003004217e411283470b660bfc2eb84bd054a19a413e809b04261b92037c49f106a0d1c0378127162223cc450837b18c61b5419e80a109c22b5c0d8855a80df1ea424f8c670072228202ac5b705fe1ea433680390c22159c4508c6700c630ca001c81d004216cc41a800302da212a001c00306f601ba001c003004217e441a87930fce015428888a080df0c0c0378003106a0c4401085f900fe1c2c1a888fd0fcd01be0018835062200842fc82250b661f9c0b685111096228451e80558f02027a001c83500060dec1c988a100421db42d940038042180441a817d06e21f24188802102da212c19785f9113a0c0c05986070bfe0e643f389a70466000c1b58287051a0aa4384870300fa110c3b184e50c4e1f7c342853d1141000e41a8311004205b4425806f065e22742fc830301660e643f38233134e0a0c43785ff06620654064805500061da43138685114201140d4866d0f5211fc4f883a1083e10241fa808080070234001821b07ea09bc057841e82fb20d4188802102da212c037832f0662)) (q (ReplayFast.packedGroup 6 0xc9c081413b88be116c20f40af815e0ba2064c13b0c5101661178ab104a100b60168802809b095c1418426805b00b4026403b89b60322016c41306c20d243fc801902ce085c0be825f11d600e42e2880f031608fc19d81c9067a2014117822d007603e42518d190a5609a4135802d12f2130c16d8bbd0a2a0164200880b09da136c219418b8ff20d840be825f00320d2401c880f101a00241d68c4b0a1a14043dc84db03a505f61b081670fae219c0348b9f101a140426d416786c20d241918071101a025628687b8809b0d843fc8095009a03ee280880c809b1ff41a48079100a10340b382170ffa1f5c2e780090692006401c8321101a203c4fc8af9118203ec026880b066e05ee267876c82cf26e41914079869202dc4cc84d701e603ac3a4807904ad02563fe87f906e60d841a4880f129e001c04a85c3023d02564068007096e0254405860102a707ec33e4151814619620a1c3110fed04fe130864e819b033408284aa827b0f7c1f085450f0d04662f086f682070d2c1d286590066288a074c2ff0f5d00a601488a0816f0d2426b81f8805300a405b40df8142312c0f883fd02a6100448a40c9866e0b440508c4b01d102de45f850d01921f5202cc51d1712126c2b486c30e8e0162014c7f30b8a00241a4821701be21ec09e8029130a17e405b8103069204640fb40b7808e312c215842f028609bc13582d905c608bc45e833905aa19aa014c87b09b222ac26d8349016e00a4625814304b20cfa014c87b042e0d2401488bd050607dc07c8111146210042df8d028053171468c834905c62c6401487590296145c07c868908e904f6081813c805306dc01480a104b20a2419d413d80e604664e98c2881bf085c2e283f11382035c06f810300e5037e1f882170b8a270406b8af90692037c07d810382222e1207dc33f045e096413580a1008e07c40a540df88260d241dd84dd047e266416883b6816f0d2409e8cbd185101ce1a480b68013049c01c8349129e22841a48115067a0d244a78d23022a1c8c1a4894f034e01cc08a80090c461d946148a0f0295002611781b3034e1fcc08a818b0122026c12e800901be21ec140806d09ae052c45580d7038a100c2518a0d0ada00f206fc4db02a6011c2dc826d05c622f424c855c80e70d2408a80eb067a06ac06a403d96f200d6273800f8bfa300a003c34f000e040c26c800f007e09444cc400f800e003c06f834f139a0934075803c801f037c003811909a606cc07d834f128a00d43ba844f027e15043b3800f0b3500d60038119069e017c01a81b701e6052a01ac073000e00d406f413f8a0603ea081c0df0206001c0db8073006b00d4242410381be001c08c834f02a601a40318999049a094408180a081f7037c0038119069e135c4cc824d04a203ec23680a1002e040e0d9803f14e503ee03180e983e2054a06fc9b3000d01e601f89c880e7001c1a78119128a001468581f91096347c26b403d869e04640a880d518e206ac2788166806b0d3c08c8945000a00d468580c10ff100d61a78119128a00d41b6836f101a2c6c060403593fa20fa007c0f11a55001e003824902062012003c03d01d20d3c402800f185e319c17e8007044a00d2003c00707fd00d6224846900f20a9a007c805007a03a41a780fb00760fa4007827b13960bbc2cd8340801f201407480fb001e229c128803d07da22a42d4856717b9003e01e803507da0d3c17f800f0b56159c52f857a807b01cc453880501d2037c1a78cb118ce1f2c4548063007a1dbc08880eb0296141c0f8403d81e600f206fc21f01bd01ce402807304a2040e074834f185e03ec6338c6d1396082c3b740738c86040c074834f008201a44a7820b1a6a030201ec0730079040e074834f18ce018c40282fd128d03a6002884d1156049c01c40df8a460c2c633403180be317a002c00501be09e41a780e9027e00c206fc0df069e30bc67b800481bf00141a7824d04e21b4c06f810306420012081c34f12761b4c0a540e9800a0d3c13980630cb20ce200bc06909b6054a002c017000a0bd42ea40df866e0f7a018c06301d1005e00b8031049a1b4c1a780df02a6018c13a80e98cb20f7a06fc031049a1b4c1a78115066e00cc1ef4031869e1bb413d80630cb2107200bc0df08360d3c0bd84d708c6131c26d854907aa0f7c1bd865900c628cc13d8249066e052c018845102fa005c142886f113a160c4504017820603a454c8016850b14343ea8a990fa105f64538a99115505ee1a7845702f60c1c0be84dc82f705ec20d845701be0d3c1ef865900c60104142417b81be0d3c184831b0cb2018c13d828504920cdc331814b146600c40bd8acf095e1e8222bc34f08ae0c243d7445788ae0f5618383d508f1115e06f834f07be0e9c2a24451917622fc43c8583115110762ea83de88370d3c12885f1083609ec0318588883717c42b28251069e1624049862d02f608841148999074e114432085ba83bf07c40ef80a087bb05b441e43d18abe156c24c84e087130d4c07883e307ce060c0d582f886cb12642aa4209817a1e5408289730f79041e26d8a6e817b1f4c1b280bd00ba1efa05ec2a306a607cc1c487d10f7a0e4c1888973164a247c6058a99167a03e4084810709721ee430a867910b608243e480bd0a12028c1e8814b029e333c26d806c87a3035c07980eb1266) (ReplayFast.packedGroup 6 0x9f2056c0ad03ad04e60ef8138854f13e4179429b85620a32100c46304010a262b7823518550a1632e802c80871af419a804306650a0607180db0d99045e181802c81ff080c10e40818102193a021c7210d4500463e9825f00861eec008802c80870d440218795005a1f2428081530faa118c18640438f92140402180bd999e00b2021c0d701d603cc3b38221017a010c3e140bd83e60c941a88069002e0a04048811708f61f2c23180bd01fd0a0601983e704f60f7c23189d684f30bec016427586e6047a138c6cf0bf9097628c868284af139c2a7424f8586341205ac1db016908b628b8230844f1af4199420189aa14c439b82e708f900b6401802d101904060df839b020107ee2e2823b0b5e2bbc66184050e5a0ae4358872105860864199852b059907de3a58470835b13c40d6853e839316c430b41a79712089a0d0c387066106665f5871e820304040cc851f0341007e1fd8025003e04da0c9c4990cd9050e32682b705d102062bd8c1d0ace18aa033c37b0ed900b603384b300ce050c011821701021f5c2e2802d0a12143420887b901b62b3c3cc417d8ce6129c09e414381021f5c2e2802d00ce05f427c827f0a121404286880b0f72050c3cc80e301b61bc20bec4b300cd04f66928410812b006c011826a81130c546654081810200b63fc802d0fea05b43fb408180ce035c1a880810966328c13f408186a20eec03380d7005a1fd4405892b0a1a1ee4191821701020f9c3fb829b062211642b38201096219e2040c501098d019e280850d012a0224033813d101e0204405802d0fea1ee40be879902a61fda0bec089012a069c1a88081101603c408389f9053d054e18882ce827b0d4423180210fee11f41b889050f7102be32780af0c99019e033867c8113019c0a940818102203c04483730ff1022604a81a7098e0c241a883e6810300b43fa8081100a128c09e80890f0e07cc29487990a2a2aaa044c081100a133c01687f502fa1e6404483d082fb025409e8309099e238209ec4cf0c860d8428687b903ce04f2040c4cf0a6202041b084d70a1a156c0f387b88103133c04087fd00ce32a209ec7b9101600b43fa87f702da0e243fc409580ce140428687b9027a0254405867d03f6050e0f384c7071104f63eb850d0f72140409e40958fae140428687b9012a04f61b080bf83da262204ac067005a1fd43eb850d0f72140428484f90b96079c6548cb5053e2aec3fe84ad09b603c405f84750dee02543fb86d90ff20d4c0c1814f02ae03e406740bf805a1fd42b481430cf1019e300806680f30c5455140679016019c3cc80790a1200e43fc80bf0fae17145b38501098e07cc08d87fd13f2281425384108237126426d8554817f01e403380390ff21e641ab892b1016140426381f307cd01e6280880f00f21fda04ac67706260c541da84b480f3019c3cc85f900f200b43fa83111016133c24c85d10ace05b43fc80810cf2128c4024079805a1fd43fe89f90b8627040b682170a1a1fe456787b880cf17fc27c812706c2006403387d70c02202c4958501098e14341a887b903da0f9a033c601005a1fd428484750e5e202c2808067137a04140c985f280cf20142e28b67024e0d84263850d0f7207b419689f9093213542aa40378d061a141cd8526805b00dc1a2802c806f00dc3fe85c300f2025401b87fd00ce085c401802d017e1f5c02a880b101a0fc446040bf817e00b404a83a30f0e262203cc13d101e00b405f87f70cb2028c1bd8095006e1ff403382171006001403c87d7100a173c4fc86850d0e16042bf897d08ba19d4534880d0cf6093a05fc11b0f32200c01b87fd005a04f4407809503e6019c0c583df10160c8440680bf0c0206a208dc095006e1ff40338217005a062c405880d02fa0f7c16c85cd0fae09c401983390236219a0bec803012a069c016413d812a00b423182c881bf173c5cc4037812a00dc0e480df005a04f440784630e6d04f606f84d5005a05f42638067150a202c33f8217005a06d4433822f0b9609a453c82d904b204f20bec0370f32200c0be802c81bf019c19080de839300b41bd83a70746203c3c389890fae040c02a8d4481bf201401680df07460e943c381c91016131c0fb41c9805a0e9c407880301f6203206fc02d0316202c0e480df101d0726401802d08c620341f181a78a1a07b43dc418b898e0f8c0d383e081bf037c406417d87c60f840db878703da0b143dc833901c2267a06fc803005a14343dc81ed07be02fe16c87b90c86019c0168595039206d4316822d058a10543c8403780ce085c401802d000a136c39381f30fae201405f84c708c62034405880f0b9603ec1ef82d9082a024c18782c5067204444e28067006e07243a440938946136c049806501be23ec0aa40fb86f619643438685014614842928144817f07cc26d83e307ce196405f855480cf062c033802d0cb207a40be87b880cf019c04ac0fb1005019e01680950fee200c12b84c7101a202c19180d713260dc43dc80f101ea0a7c3a489f900ce26243eb4257805a062c1d3880f0cb20dec1f380bf0d0e14542af41f785f20f9a04ac803101a0c8c07680948317062c0e9cc5d064502ee05d83e0834b069405041a783c20be20c5c02d06460cec0be87b901e203d43a489ad04a61f5c14d898882fb2034286880282cf0244035410384a2)))) (q (q (q (ReplayFast.packedGroup 6 0x12a0eec6110476097c321841300ae0de415f8bd5056e0d0c3378465014612820cdc08d0b7216bc08b800d0d3a190c308823b0776077447e833306f6066c16183e50d2e0e740db85150715077611d8cc30cea0c4c2c881dd17aa09b415b830f068610140828c0083bb08ec33a8591062619dc6618267061a04142608cd9033e0dda025c5b90476065c135852b04d2012c17682cd174e1c3a006c8bf19fa00343ea81b183622282006c8bf010e1fcc0ee8857098e17143928829114200341f880570a121de41c88410834317140fd823b052d003600c8857098e07b400683210575003600c8857066e0034420410982120682201c8cb070e0e1408743ff85f62ca21fec7b30032227a1fdc7a3003221ba1f6c12d0fdd0fae2d585bd00de02721f4c5c507e210421eec813103a00643cd43d58bf22aea0b0c161138101c61fc84be8063143403887be805b00c401640e981d200b2055c0ab00590f46229802c80df01bc016407f80fe00b21e0c85b0059056e0ad802c85df0bbc01643b78f2600b21dac5d9005902c6058802c8417082c01640c1818200b21d1ccd500590e864e5802c87372a4c016439798c200b21a0c85f00590cae32d802c8603252401642ff925a00b2147c28f00590a7614e802c85e30bc40164293852600b203dc07b00590846108802c80fb01f401642a5854a00b2156c2ad005908f6305802c843f087c0164223844600b20bec2ff005902fe180802c813b227405f809c821b23f466c80f915960caa04ec8bb0f620274429812f117a0e6c1a4802d0a1a1f440788cbb10b6287c24e8c7a813b1ec41d188bb013a20940f9802d0a1a1f44078866508d502763d8818d117a142409687ef0b8a0d4c11e85ff005a056c086817d16ce1d1c10d80e5003619d42b387d104de027416c837b074105f609687ef082205f406180d718f60c8a086c5ff025a1fbc1fc857300f20d0431086f70dba0c4c1198679094604321a0c4a5068219e211ec12d0fde2aec28684f90fa22b3c10b8581130a15f45c18a8707f215a404e823d072d0e6e1ee8824871304b465f40bf817e22ea0ebc5b90bfa1bdc38782350b1e14ac134819705d905f60be84b4817f227400c8853025a1fbc09381d70fa20e2405f439787362d5a1c8c0db14310e26280889c86830c4441e4321820a0efc5188313062a101c009872d143a012c358431f9786100431c42a992b600b2138c35100410896112802c825b04b43e888bb03af143444e412d82461ec40eb812d10a5075e44e88bb0a0207b415483bb117a09c409187b1107a00b44958ccf044a0f7c20c80ed01ea0dec61d831f0772209453281af03660c444f88b2503ae229c117842300d624b2154c1230f62227400c885304e20e8c010427186a209c203ac075005909c642981230f6204b600c889c801f1ba40cf800e824732c401640cd8c3216ba046c311047616e447e837b06c202340668123025a0c84678412d811a033409185b904760c4447e837b06421f22091c9e511be0d82066c3610a060d84283889e811b16e411d8361062223f41c8837b06662c944d389e50b5e048c3da8341117e02341548547020a0cb412b87550ea6141428080cd04e1023611d85b9036e073c096808d04da1c4416c82ed07ca190c2a2412386c2048c0d187b2824716e411d8361062223f41bd8333134e27942d7861107121a5c28a8123055308ec1c8854f072e0e2c154808d09361c4439f848f00ae2e3a1c4c31111fa0dec2d78611151e0d8411d85b906220ccc4d389e50b5e237c34e812305520e241d1c50111750e262dc831111fa0d841c5839704760ccc0828cc3134e16bc15488bb09ee0e221c5c05102922eaa1c4c39106220f0434584ab0d9d0aa611d82a90a9e29543248ba305990d86158823b164a22fc4f28311056223f41bd85af0c221a4c2318854856308ec4f282b106c2212c231800286c32c944504337920200b2158c31111fa0e441bd823b06662c944d389e50b5e18442868361066e1424016838907160ac43cf43898b5e184c11d85b90f6a0aa427c8b7c866f14341bd8311005a0e241a087d5117a07b419b43898c220e2c1c488528717118c34b85310a6a196c3be8795020a1f2a1b0c361071606360f9846303190e2e2d7831113ca23f41bd839106c2049c11d83330712214c30985090716159c33c438b894a29ac36f85ec8713184426782f50d2e213428a84a31a2628321b0c50d062223f41bd823b164a16e41a083210fa906361a9818c86830df44ae433f82da20ba19cc47700590cde2638900866b07cc1a98291852200b2196c8d50a9d0ad615a834286432b3c1d0821716bd0c6e288883e861f1cb439886b10bb6025456f430d86f22e8c3b9430b8bb61d12010c463004101de01c879e804301dc01041e1805a19740f081f50cb60c0e32c83e0841b1264141820c82f30c441be836f02f10bf6201881e85f7183401640bb81760cf217cc49700590bd626785310d2d0bce141859e831b0634016422b845600b2155cc5b07160aaa167c653056e193209cc49902710b163c6802c85732c742da8619090e122c240851b0a3e1ab42b68ae10ea210e2065c69d0b4100560b68840802704145e580ca80170054005801307d50ace3d58019112d0ac611d85c1052e0aa43008abb086e0b7430d864e84ef300415941d784ee) (ReplayFast.packedGroup 6 0x65e34e800c8127077c04941398b960662091c5670999042e2e489fa807712dc01d40f389b604e2074c34503a502ee26d872680ff0b1c03f402186e6008205ac021109502a63f880a782da1f6a048c2bd1591019605a801080c714bc006405f832e0e543424041868a02ec0da40398382153436086510bc6194a010c021037a227a010c0410fce00e40068003099e227c41a88dd06de181c2ff8b5902160082020c0a70f52018c020809d00720034048805f103a1dac0088039001a20d4001815f099d017e0be8567069e001c091877500be08a413d80e9045e07144374041814e1ea40318091007200341dd8643015220741a781230eea000c079856118ce0194020839682470d3c10f82490a4631b4177409186aa048a031c0a70f5200e4006806301222072091c2250a7502a609180110152227a048c83502da227a031c34f04a2319c617809100c60e841058774832b065449740a7913e029c0dec5b30e71029e41a800300720034267836f11f20dbc0018039001a133c0e8838106fa0dfc40e8bbf166613dc282868b17de029c3f3813701ae030201cc89f106a0e0c1b78039024e10fc01c83bb000619fc3528643106a0dbc1c183c9055607340de82eb078d0826267800c840b14c4006406589b601920c4c1890021019603281f102a9060e0c1801084030d14263865f0852062a0fec88d0bed07ee19c8729014101f603e801083db0b8c6468269001a08bc2e341e787fa21520eec52d0f49069619d833d04b206920d8c22f145d067e26b85330b31067631883d8831b0fdc1fc86a082f7135c2ae415b83fa1f6a0a5c3110a4e1d4c37185fd02ba17ac60441338fba00643f3412f829e10940a540fb81e234ca04fc09f0019032e2218708817f079c0084087849e067c057405b80b604ca02ec1cf184204da014c68d0021005626d806901950036043802910ae005445f802910ae003402e88bc805322fc45080290c0222f400687b50a020cd2014c02910f622841f880870fe617140d485810022085c56780be805300a442b88bf114202fc07d8223159e143400840fb917e02fc0ad8353114230a43b281b100220794280818309b6286a05fc8a10a02228404387f313121434055c1ed002100a64508087003200563da80291052005445f405d8c02282a008c0110f9100b62a6841e804313dc5c6868a80231f4c01686430042017409787bf19e2180405587bb068a00bc3e1801103e6162426d80bf0e4e0f7c07d87ca80231f4c016864300ba04bc3df85bd0c0202ac3dd834500aa13e43de80110f6e33c459e85090f2a26245aa81b708aa2a52055c7d3005a017427c87bd19e2142410483110726067202ec7d50f7a01743df87d3149a00b202ec02d19e201742e582710f6d01763e9802d0f7a33c40c6879508c600443db8989036e02ac10283450f861eec1008311077e1f2a02ac0d709661774191402f8b7a271c6528ca6805b01543df83730faa00bc3db80550f7e00643ca835500421f441cc864b02fa00b4112853b0ecd015601087d1005e1edc1cc87d3061201543ea80450d3a19bc3b6847d0a02127a02ac0550f761ef401087d1005e1edc1cc82d680ab00bc3db87d119e20152017c5c5005e1f443e9802119e201740db81f3041a1e5410287c280bb111c148402f8fa61efc02e87d30fa200841b987d5008a00643ca850102f60dec1e382db05c21ba401789790f96133c17a84d70a620dec4c6855a83af08b437b419b870e1a2a010c0210fa5064e0be863a830f0d242c340cb9846024e04980a081630244049402180421efc05888dd0f7900ee1a48007001208fc01d8998816300843df805d0ace1ef427c8509011602c433b831701960fe425a80231281032e27c85090bfe1bda058c0210f7e00643ca839f0cf21abc251837b06fa1f2c11f87ba8043008406583450f760d4405887b682ff16ac2b389850b5a15ec03c84cd034212b412d80eb862619e2065c7bd01961f4c01085ab0ace022c2bd867d0a120fe425684f90cf21a841ad8d3a81971f4c06586010fa1032e06587950c8617e43e98021077616ac2b385ff0c0e045c07580bd06461edc10b822b04461de457c87670f86030c0eb817f06f613d40c5417f8d0a33ec30884c7032503ae3ca87d30b56159c32183bb09f203ac10b8225045601c43db80f70186075a075c11702fe01fc280818a819717e43e9815b022e032c075876704460a9414786d302ff140414840cb82b6008405e83230f6e088c3b383c30f7602c628887bc80431f4c3ea85010fa600841a883450f6e1eec15887bc8043118c01082c90f75008605880210f6d02c61b087bc8003159c3a38815148e2aec18b8235043212944e0845f0002061a033c5ab0c322acc15c825d047232044b782e504ca17ec3018a9902fe1a2a025c00d024e012c03380b10336164c23e40b18196011434e83bb0c8602c423e86970a2a141c3e187bd1a722f9c4d38149068502c632180a30a0e1f0c3de8d3917ce269c1a140678b8a049c03380570162066c23e80a30b26141c10d87bd06220fca0cdc69d0ed902c6022869d06f61a5c28a8bd50776190c0cd81490569019e065869d0436141c3e18067008a1a74065882f06220fcc4f880a310e211f466685d301620bec4d1419b86f62eac0db83368097045c006869d0776190c2d781dd0336)) (q (ReplayFast.packedGroup 6 0x12cc37b8989036e076c0f5813717ca028402882af09e5003e00787f1001e02fc42a80b5006a082408d80f1041202fc042821706460d2441382f5107e0bdc0c489e506220cbc03e809f045e0adc005408590f20fc407882090c86171405f812715f22704022883f0312060c03a807b00da021426b88a9081a2e0c230857f0cea15a42b580990dfe182411784e70ebe1d744ed826912f21b6c370829b0f8902160aa8349024900d60078855013a0b8c2e2812701e2021420984db012a085c10d821906460d24413883f05ee0c444d3808d079a0cc407c818f081e306445484450ca608c42f186030069025607885c5017e0b8c137804702aa05341a480f9104e20fc17b874e810b03c417185c5017e049c2ef887907e2021410b83230692209c41f82f70622269c4ed808d079a0cc4117818f183210f2042c3f10b8a2be4134822f010a10f4206847f040a05ea007c0b5012e02fc007809509b602dc3fd80a6816f08241b240a7817e03c4053821706460d24054c0a90fb1029e0788985014e1f641a4800906460d6c4334095801e025c3f085c30a1213e404a8209004617e407880a90fb2002405b82ed008a093c12d82c50aa202e2011c3f10b8632a42c080230af502561f884f90b8602743fd89c7098a0a7c011cc1d004615ac33386f30439003e04b80bf0232082408d80bf01e2003c10b821b04320c8c1a480950bfe181c2ba810910220dbc27c84430dee060c384831916b2055c4b04109867e181c03c83e8812b07b410488dd048e20ba007c0f10412190c05f812703fa17fc3038109001e205c417800906de06f410581d4801f181c2ff85c5024e0fc457c89c109f215fc2b585fd0cf61cb437c874103220b6c17082450922025420b86f10812003c062897882130cfc2e282090c860fc42bf84f90cea17f439687410636064416d82e1021e100c248810904ca071a0feca8b06ad046604b809d023207f20f6c8dd1021046605f84db01e207b410c821b0c020b8c2e288dd0ca611fc27c85090312060c2ae807d00c6113455f80c3023107b630082e30b8a26140c488dd0ca601f423f855d0a2a08140318837157e283420081ec83fb18042ef80f103fa085c10d832306920ccc1abc8dd105d0cce30082e30b8a0fc414f8509098a16b446e83e90c9e19d40628611011e08bc199881083fb180446e89f7105d07561ab8188812f1f7405f80b5012e214c104811b01e21f7405f8845072e0754409834907820c8c1118771030e062403a806c83ab17e442283f104121f742e280bf064a06240c1807500fa01ec036812509ae10340ea8575043601e409e41d5864a08243ee81d503fa027c56a41258ab605341028124872f0824123881306920c8c10b8b82848f0bd427c8509048d0c6e17a84f90a1219ec123c3f10b8a2e0c654857b043619d436680c514c2093a04bc0b50102171430080f1108a136c1238813157632d405f84f90a1206240c18075012e159c2d780790c261bda04bc84509b6091c04b82050991025e409884509b621340928231029a14542ae847f085a10843268611001a025c0d582d10141091e1a4807307820c8c08882468577065c15d831a871f0454195438b845a03ca1c1c3e703670f8c10f832a830309e41a583de81a7034c226855c817306cc05f80630416028403a80b914da06020dec24f04a206f40e0822d014219f419c80750bf20842160c37b1532040a113c279058104ae095822686ff127c2af437d87ca154c33642f58c220bd2113c0510d8e089a052c0a5169204c21bbc1030c59059e136832702cd0c0e16483de850b0a140ec81e906560c0a178c3e107c60bc43c3437383ea240a1b0c20b06750d6e1a48c2f030e096462541e383c6028410581a486af01d4050433786f6093a18dc2c906350c8626b822d099509ae0788322845314e4600805101fa1ae4119821904d505b646e860102da20920fec22903fa026218dc045032e093a020c1c50081057e0af883e8443088467443178416093a189c20504b50c3e18d8826861b1ecc43c80e11951002e005809885fb05e43ce42f58b5e0112176c7e9023e1f82175c7f10b5e209a16fc78705210b3605583e68593087c10680a0858f175c24c84c712410b061ab81e507cd0afe160897d0e690aee14182de81130dac5a2868681030fc430085c3053e142427c8581183a15ec0d480230bda17f433a86cd0e3a1d8c4c986eb018a1e7c01783491246204c198808906ea0e3c13089730101004603a801083f7145407c85a4804b076c0f581fa8037009400d810a85730b6461840ef8c2208e2030c06101de055215bc22904b60264102840c856b10244bb42b18ab618f4155c1db014109ee0f5855e830b08f4162416b8c220bf402240f782d603da008c185002106060c0801083b7076c00841eb83d600420ecc1d9002101d603a801080f701ec00840ef81de004207ac0f5002107a60f4801083c7078c00841e583ca0042076c0ed002103c6078801082cb059400842718cfe1512136c67f0771097633f8640801b1a64006425b8d220032128c6950019093e349800c84731a5c006422d8a6a0032115c463001908a61de800c843f0eac006420d87520032105c3ad0019074e1d7800c83a314dc00641cd87a600320e2c3a70019070631b800c837b18bc0064045808a00320ccc68f0019) (ReplayFast.packedGroup 6 0x1be003822b059207d41bf4063800e00541f68117045601bc1f28063045a08ac3c3855303820b140c283fe80df018c116822b0592066424f82f9030a2ca200ac00700de18042de822b002a0202037c00700de1804115837b038a0b243ed87d9062227c43f4800301361f8426a82e680df18041158515045a081419587e900de02060ad806880df0dec0e2891d0fb100fe003822b007a00fc0208007045601bc128822b045a018c19583e50f0e154c040882503820b140c282fb15fd0206115822d06560f943c382af036e01a42e2822b0006027407082f506fa0f540fb406f800e08ac10f82c903ea01bc412849f0abe127c031819905f2061457f406f859207d4051837b0b8a08ac1dd806f06fe020441e406f86f61714037808186222f9c4d383430a260fca00ac22b002900fe3008007045600fc04085c5000e08ac00a8068807f00f4093803e81031434001406f8a2a081448e8836807f001c16481f5131100f601e8007045600fc020879a80d302ac1f2403d807a1ecc01fc069000d00f6003803f00d21e741b887970456264c3d882f5022e00f43c3820d04720df4031823d05f6331201ec11704560f9410f803d059101a611581f306a60e0a01fc00704560eec055803f06c606cc166403f845602ac01f844705e100fe11580ab043e0cac22382cc807b127c17c81850abe018c662401585b20cac327822d01dd004e3c383e4801f05a40a382ac801b0d341424007801e02d400c800d002a081400387b3021200fc0968209068e020400980a1093e143401e403f800e003c05a800d002a04243218225068e020400982ef0142024c032807501820ab4076814702d20042003c00d001e005425b80b5000e0214413803f041204b4120822506aa01bc43c8069020e29c4007406f896e001c41381a909f617ec30185fd14e21acc65584f303760e1c1e4403f89ae081404f812d01720c4c03781c1008a028401f8320813f12dc0038827048208941aa80a7013e21e4034883f06da039a04fc4b7000e209c0d484fb0bf6180c2fe8a710d6632ac1e481bb09e5021607180b480df07c43c14015816a00640378209025a005404287b2802b027c1a780070b7a038c05b801314e2142c00a409f81c622a4079882680df02d400c809f0f660acc084810f025a05f4112834707d601bc08f83fb097a175c24c8c6d0cde184402c410f80320212084c0b500321ecc3cd825f05fa00643d9864302da1e7204fc0b50212001c07180b7013e29c4003834f0b7a142c0098015802a21e41f881a904ea26f427d85fb0c5a0374072816f0dee20fc1bd86f104060d9a00ac1df000e0d3c00a410981c622a441380f3013f04b404f80b982fa136c24c80b90c7503ce120822506aa29c4079887900d2041e41f80e781ce0ae44ed40f399561acc28581a9039613ec2fd819b0791027e43c85c302d609d41da809f0c7d038e28680b7844a0d54135408183a629da007c00f10a9004e1268360801f02d428680b5001a004c104812d0102211405a800f0f3e142401884f901820f744158311132602542568843031a2a7c07e835f066102562de8601053e0a042bd4013801a004c429892b016e21142eb84990326025433740b7816a097c11280970f3e0fc405b809b09f217e42ff86070c420a9437382871056038c40980310181038e1888be706d234045f0815c816f02d412f867b013713e42848022812f03c44918322812b08f417d81c115aa018c01ec27b0556157a009c0b5001a02043008031018202d4422800f07ba2114007879f105600f40098aac807b21340bf820509aa0c4c0e682b08027128c188878b102a2f9c4218567002600f2007c25f017e03c44918106801b003400787f0811f05e43ed403b8506023a006c097001a02d400c803b1939024e00c8c9c807702d404b800d012a0824049809d0a1a0b8c04d803b104e1d6c41f409b8a1a21e427d81a90bf6180c5388895187e1acc0dd837b0d1608fc1c288268127027428682e3115205cc04d88950d66072c43c82f705c605cc1bd80190692024c19d82af045e1b243628138813714345384093869200240494095816a025c006800f0136027404a831309ae081430881c1008a0bac53980f3007d025645480b710f2136c24c809501c602e416240e385ea07044138349012502e631f80630aad02de2e28a710a160fc44de816b09f6037407281710de2086435b8743066e0f1417082670922107a04dc2e3013608145388caf04a1029e1bd823f05ed026e04d82e3115205cc1bd82f70692002419e833b012603e416989790a2a08e204dc879013622540e588a881370db4417883702ea26f204bc00f10a9025604d838a801f02d4286800d801a003c0998796801b003c00680b50032079c4c481b703b607ac05082af0f3a0dbc1e483cf07020b8408740858c020a52006c00f10aa003405a82090f3e02144c481db03d602840e0882b06260c5c42683dd06220efa042c08504361e7c02b8989036e04d44db8509018a0fa2042c209010a211424c898903b607ac19c80a103820b1433785f9130a0a0a042c5c50f3e0fc44e080db01c62e0c30383e8801b003c42980b50c021e7c01a82171312076c0f580a100620c8c1ac820b010a093c2a1800c810b171430881cd0c9e098462840358b8a180427c8abb0a121de413f8b190d36))) (q (q (ReplayFast.packedGroup 6 0xdc5ed86190569005e55d804f165a1934327848d05ba0c2a009c50d00a607cc1a9850b09f60cd404e8013002e007c43c806b115202c40318061104e1964643838f07bd018600380cd00d21c4c23a8abb0ad201e403040698e5e0f2c034406b800e02ec41380cd001620fa00fc02f00c617ec1f884fb0a16007c5748a050432081a00fc0d701ba0c8c10b86f0802f014c286800586a607cc00380050fe202f4112834115d630ec00f8879002e06bc136401f8fe208940f98341017a2bac61d837b04f200140038335013a004c00f85f9054a09b410982931532067c12e85ba80d3128c35b856b01d5001600287f080c703945b34061800e1bdc3588bb9162a0b94351405b800e159c30c88c7015d014e0038021142d013e07081b902c62f945dc86f680970e5462c40498b8a001c30c8985027e2aca022c0070b7a18042b386191532021c58e402b8056008c0938507003501061b8883480571404011c89f000e00843f8892b0056104c02088550046140c05e82250bf22c6c07a82ad054a084c03a806b05fd010642a80fb017900ae49583ed10aa21e42eb80bd044a0d444648301005631e41178041104e088432c80e90f410106003803f964a20fa019c24b0551007e54481a9042e014a00ec32709aa102c0908427064609cc21a4019898e0d4418482cc802b136c07880bf00c207e40398155109a03e408a81111896128c3b883ef04aa18d2005c91f03f625ca004c393134e302c67d8734800f001c00c8507003e001c00a8019001200742808033001620742e284f7038a0d140da8323045e141410b829704fe2c6406f8714801700cc28080d7103a07141a2833d01f220d44d08131037e002a019c0330a0220d42e2860109ee05dc09389a717ce140428280030d162c641ed8ca28067035c2418501106a02340058057143a050200ec009003a01a40cb809c803b007c003801500320024025809c802b00640038507000e002400c801f007200cc00983ed0c02140427b83bb0fce005405e80d701da03d43ba801d053204dc02e804705fe092c2b3803e80730d443bf4033832e00cc3bf401f8032001c2838007003200240d1835301e209ac0f2818900ea0a74181401b8f5202dc3f3400b8b7a1804282817709ee2aec280800b0436007c00d82dd156e193c37b82bd05860c641b580c718ad007e0e7854d059e006e34584f303de307200ac1bf039e153400f400b8c0216f427b800b00c62c640e780148033002400380190036227c2e28039104e07140da822f00820a5c022833d01f230040cb88bb00920c8c182821701862a140b08b1904d222a41fb82dd171225e2024c12704be035c09881b70ae100e61928038808b0d1401cc827107e00e445d889f17ce269c18885c50ef200b411b8229077e08cc3ab804501b604ac13b86bd025201ba022cadf09fe13d4345843717fe2c6201cc827107e227c18885c5005a21e41df81a1008900b63bc89a707e20e3402b82190722122421b83b28037001c0048019122200b40cb88bb0f66227c1a980f104d60794182883f0186085c2e2803d104e02344d3803907e22b9c00d81608073171458c80c310f2044c45484a31a32069c29580490466075a016c7b3113e0d4c281805b03ca06ca00cc007113e140c3f8802d0f66002405e8351000e00cc58d81971176004c00e8019104d00760e289ac80331fc41a880bd113e07fc06b822504f2120c00e824b05fe09f40238327143a006443c401d890613d427f8567118e00e4027812300e217ec00e8add0d1500b6003802d113d01be245832c809f01bc0e78437009d01be09880fd086e1adc02e848b04ae1c4a022c045022e0aea034c3bb00820a82031c54d001500ce1a8805b060e00cc16481d907c5016e1f083e703d20b22029c3bb012d013e241805a804713d427f8022807f231c24182e9039100e61f885ad09ea042c2fd860300a61a2a00cc5bd07e2121c27a810b082e014c20489690e5e1c4c1674015859e1a2a004c0150012006405a4009816a001c02787b3001200b61aa8225007d007e0a18652801713dc2c0857d0a0a15a4353801e8013002400380390fe1002601680150016001c01c80b503ce0024281834904d6078c1e18bf2805b002c0038015009e02d4413802d036e027417b8ac2809f02d42808006801702d4003854b001602d4003850103ce0d242e2803d007f140c135403d8692085c5f98187036230ba005c00b002a02d400385610a9602d40038501000e209c016c2f50c860bdc41f831113ca276c198822f005a00ec43c402d89fe13d42e283f1005a2e0c2bf803d0ad2013c399841e805b0984131802d079900f61f886f1018a2b9a00ac8df000d002e00388df002a002c3f8808f0fb1002e04e8039104e057c41382f503ce03c441f89e513b608bc0c1818900fa093c12d81ab035a07441d8863f033a002a01cc5010169005600388df0152237c05a85c10a02209c17b80b505c62b0c41f89a70071004e2de8388800f0054009800704560eda00ac007059208ac0098373000e0d44009c0070456010401e80130fe2001c1158827002a09442e2837b059220fc051831107e6086c038889e802b209c3f8822b0a2a08b4102832b11520414462832906f601a41f281c3036e20fc3a583b2802700f4003822b007e00541f6811700c601bc11c81c10025) (ReplayFast.packedGroup 6 0x137c34d401d800a140c00e401f90261e6c1a98298803b190c00780070042001442a82710f66089c0f2801f0fe1006630f86ac802b196435482530369004e02685e48023045c4e68a8505a2083c32c82f30b3a01d41e8400f8a02001600288350022003c2e28013000a02d40558007113e0d4c19a804104d616cc10b80491632117401e869f103a139c48f4011801e004c002802f0169003e00287e70026216400287e7113e02d413c80130156001c0108019017a0d44112889d01da03d41ef80450eea092c0198c3b04fa003c0b34005800e00440098025017e00740028021002a03c40c181571056001c2e284f915761424013805f0b0215f454383f9096612b42b486cd019e110c2f68b130e121bf42ed828d0a5600dc4c28244804f001c10b826b0692204c4d38c0b087617ac065828c802b007400380211056004400285c5004e00142e2800700220074010882b00be009400980f10c02027405f8183002a023457c8813108a0d2426d849901a6053a00ac013004a02fc078818302ae062403a807b003a0044300809d0bfe001c002825f004200d4409834906460054111806d030e1dc201ac007164a302c220843a804f086c2ba8579011604f2012c005131200740038021004e204c01a809d002200142e280771056004c2848779036e0194157803f108a009455d803b0ace15ec04584b30d6e2d5409b805108e500ee12c83ef0075009600e80070042001403b85c50ef2004428481b7007e21140098065055e00d404e882b0bf217fc0128567011610442bc804309f21bda021c0070b8a08d440a8a470a5612945aa868a804b12641418024807f0fa406d89b6804f001c00e8077002200142e28509004220ac3bc801312e62c94605802701fa08cc0484035800e008400e80050b8a01dc41580110a121de40098153006a2cf44c48219036e13e404a84b30aee2d5405281370116014405940118022007600980ab003a00fc020c3530522027201fc005002600be0558988803b001400980ab1312001400e86010092004c055802f007b03c40c480750b1100be0038021002600142e2801d0a1218044c98abb09f200c465a835304d60a64017821712e6247c58c8b1300c20a9a018c6d7000e1c1c1458620803b00740188335117500de4b9839316260222018c005003a004c055801f800e190c2e2825f107e0d4c078826b007a209c0668973164a247c60582d701f208bc28a86110bbe108c0978098803b004c0558083000b001c010800510aa1f7400e8347003d009e48f802709de10ea00fc0050026001c01087dd016e0f7403b88550a1213e4013882a803b089401883228023001c0108854800b004c00380210156001400e83ed022e131c100801907ca0a841bd85090d0a1a1c28a855f08fe12643f085c307e21f6c27c8417164a162c15f400f84f202f4112818101da19641d28075001e004200ec0050c02004c05580070042007449180b701e2025c01787e10306219c26d8788803b001c01080051326004c2de860109f2142400f8375003a0d140178055006e1e5c3d1804506ed00de00385bd167a1804009802116aa029405780f9028a054419e401d800e00840028993002616f430084f90a12007c1ba801d06a20d8c3ec802782b22f9c4b9891f181603f40a5401d803a0a6200fc0070e2e1c6437a86210ad22c6460e86150bde009c07f401d800e1804017801d0f2e1e743d18279044a01145928327148900762de80550c0200bc14f804507f212b400e87db105e09e405e8225064e03b407a827d049620b200ec007167a2054121400580261fc400c809d000a1ecc00385bd002602ac3f88279017a0d4411283df01ae2c6c1bd81ff15322ee43428687049600cc308861d09ce2e9441f827d0132011c33b84a716aa0c9c200813708de02b443c40138026227c0298003098e2274020899280271434009401787ae2622009c01d0b8a097c0098053000e1ecc0708779178e007c2098017013a045c26382010932209c22580370c7e00fc0ee88a8807f0efc0828315008500de338866d050618441754017800e004c3d980e1003a014c27d850b002e17ec01b8bf1007d005e28584fb000e007c20980130f66038400e85c5178e1de400b403f8a1613ec00380130f66038400e85c50ef2014c2fd8037104e078401f80830a1613ec0708bc70f0e07d415781a50d160a24027403f87ae020a01bcbc701b2112c345401f80261ecc070801d0b8a2f1c3bc887907e2015c5748ca9140a107c09d8219003e129c583401f80261ecc070801d0b8a1de427d887915d206a410c86aa803b1434029801f0fe200741a883ed03160b7c16a82c6803b004c3d980070b7a007c07080530fe20d44112801d006e209c16080c8806f1fc413c80070042112c02d832704fa08bc01f401d844a014c13c8351017a004c3d980e1000e16f42fc82a5074603dc068805900c60f7c1bd801d162e00dc081401d800e2a6441387b3000e0c9c00e831f1151018e0db8787026e0b2c02382fe80b3089413c8351076e01fc1f3401f80261ecc070805310f2007c2e18ae707da085c26387f1061a0edc1a885f900fe0a4200fc3f10a1613ec00987b301c2014c00385bd035226f42fc85fb0e261cbc3f888a9017a0d4413c83a301ee034400f8827139a18cc01bc61900b1007e2fe87530896)) (q (ReplayFast.packedGroup 5 0x1409384f70a0a262400b883503b207a459f80a1034a0abc005868b17823002007c009001a049c002800706960a14138834b050a09e400080bd044a03d407687750492088446c801507360854147866100ea0842005c567000e17fc599861f06ba27a2004c005000e000440e82a3112e00243f38279001600e41128835164a25cc48f822f01f214542fa827c8017000440e80090fce002c44e80bd0f1e0c72005c001000a001c321827100050026000889f001a049c002800702020a8c44b83bb0b8a004c004823b034216bc1bc84130c4a0d0c0a484e30a2a1a04086400987760014000889f0026171400382a3112e13dc28288350622302c0058b2500120afc43782330bd60fd401b400d80021ea400881e5001a0d34003800f0002001444f883504e2045c1ef837b0cb2028c02586850d0e187c2828ae08023003c00087a9103a00440468834801f003c00087a903ca00f2007c001001e006a008c001000a001c3f3802b044e190c138400f80021ea4007800100222072009c005000e171430089930a0a2aec27b817700622cfc1c98b2e8023001400381e50b8a0004001835304e209ac3218117042e0f7c41a837b00be302c0148972801f001400383bb0546007a000c00f000e008442a80050a0600941928007000a003c00e80230b8a009c3d98779107e2cfc00885670002022c35f8013005e260c27f84f515be268400c85ec8027001c002871b0c3e1b02008c007000a003c00e8023004a009c3d98345107e2cfc2e2877911760c9412f802d115200bc0088879071a26845028219169500461a2801316360c8c182811d01aa00440b2863e805f003c4548007000a00740118b3f004a0d142e28779064a035c06d8a4706460c144c186b7042e2a14600847306f6143a016c007000a34346604027803a003c45d8117004a07941a683df0cb201d40788188804b009c012402999f6065401a85eb08750096002800f003a008c003802105420a8c2e288a9004a20fc187802d001621e2012c005001e0074011800700420a8415185c50f660d4c078883f060a2cfc4d3839312e61444061843119f606543a3856900690076003800f004221540028503003a0094321800f000a001c13880290fe10076003800f0042215400285bd000e13d4012801d0c86003c13888270fe2040402c83b7017a17e41bd80d700ba2ee427f8bda804b0094007883e804b001c00285bd003a019c27a8779167a2cfc01780330d36009410c86ab094e0c640bb884309fe1a2a019c6f909e601441728bf6805f001c00285bd167e13d400e8779164a25cc07e8233000a1af435b871302ed009e2818004804b) (ReplayFast.packedGroup 1 0x889f0006141c0024003800202d4000889f0002003c3f3800900020d140018007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289484 : (runProg 6 (evenMask 217) (s2289484,get4 s2289484 0) p2289484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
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
  have good : Claims4 f s2289484 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4007 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1765,(R u50 Z2764 50)⟩,⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1020,Z2025,Z3231⟩,⟨Z499,Z1222,(R u46 Z2341 46),Z3517⟩,⟨(R Z700 u110 110),Z1556,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4043,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 Z892 90),Z1851,Z2819⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4139 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2059,Z3310⟩,⟨Z540,(R u122 (R u90 Z1334 90) 122),Z2394,Z3610⟩,⟨(R Z728 u143 143),Z1579,(R (R Z2644 u113 113) u123 123),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z938 u3 3),(R u37 Z1885 37),Z2856⟩,⟨Z386,(R u7 Z1148 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z579,(R Z1392 u123 123),Z2432,Z3690⟩,⟨Z768,Z1614,(R u50 Z2660 50),Z3967⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,Z971,(R u46 (R u37 Z1913 37) 46),Z2896⟩,⟨Z453,Z1199,(R (R Z2273 u106 106) u124 124),Z3441⟩,⟨Z626,Z1452,(R Z2485 u110 110),Z3816⟩,⟨Z794,(R Z1654 u94 94),Z2700,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),(R (R Z1791 u3 3) u33 33),(R Z2777 u22 22)⟩,⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1041,Z2029,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z512,Z1226,(R u46 Z2346 46),Z3524⟩,⟨(R (R Z704 u94 94) u110 110),Z1560,Z2610,Z3924⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z904 90),Z1861,Z2830⟩,⟨⟨(R u7 Z341 7),(R Z4145 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1126 u94 94),(R u57 Z2080 57),(R Z3315 u124 124)⟩,⟨Z547,Z1353,Z2406,Z3633⟩,⟨(R u71 Z742 71),Z1588,(R u50 Z2648 50),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z153,Z4069,Z153,Z153⟩,Z945,(R u101 Z1892 101),Z2869⟩,⟨(R u1 Z398 1),(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z591,(R u90 Z1423 90),(R u46 Z2439 46),Z3703⟩,⟨Z772,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2664 60),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),Z2907⟩,⟨Z467,(R Z1203 u22 22),(R u46 (R u37 Z2281 37) 46),Z3449⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1472 u61 61) u157 157),(R u57 (R u50 Z2493 50) 57),Z3824⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4034 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),Z1817,Z2806⟩,⟨⟨(R u71 Z320 71),(R Z4129 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1053,Z2035,(R (R Z3258 u123 123) u125 125)⟩,⟨Z522,(R u57 Z1248 57),(R u46 Z2351 46),Z3550⟩,⟨(R u7 Z713 7),Z1565,(R (R Z2618 u59 59) u179 179),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4054 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,Z918,Z1865,Z2836⟩,⟨⟨(R Z360 u136 136),(R Z4151 u126 126),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1132 7),Z2126,Z3319⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2414,Z3651⟩,⟨(R u71 Z749 71),(R Z1600 u93 93),(R u60 Z2652 60),Z3956⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z952,(R u101 Z1899 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),(R Z2221 u123 123),Z3390⟩,⟨Z596,(R u90 Z1431 90),Z2466,Z3749⟩,⟨Z777,Z1638,Z2679,Z3976⟩⟩,⟨⟨⟨Z284,Z4106,Z284,Z284⟩,Z997,(R u37 (R u7 Z1971 7) 37),Z2911⟩,⟨(R u90 Z478 90),Z1210,(R u101 Z2317 101),Z3475⟩,⟨(R u46 Z665 46),Z1510,(R u57 Z2506 57),Z3868⟩,⟨Z802,(R u50 Z1726 50),(R u101 Z2729 101),(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u50 Z868 50),(R (R Z1840 u44 44) u164 164),Z2811⟩,⟨⟨(R u71 Z328 71),(R Z4133 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1108,Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨Z529,(R u57 Z1254 57),Z2385,Z3602⟩,⟨(R u7 Z720 7),Z1571,Z2639,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,Z1870,Z2843⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2183,Z3323⟩,⟨Z573,(R Z1388 u89 89),Z2421,Z3666⟩,⟨Z759,(R Z1605 u93 93),(R u60 Z2656 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4080,(R Z163 u3 3),(R Z163 u3 3)⟩,Z961,(R u46 (R u37 Z1907 37) 46),Z2890⟩,⟨Z441,Z1182,Z2258,Z3424⟩,⟨Z611,(R Z1445 u124 124),Z2481,Z3756⟩,⟨Z787,Z1650,(R (R Z2694 u114 114) u124 124),Z3982⟩⟩,⟨⟨⟨Z289,(R Z4112 u126 126),Z289,Z289⟩,Z1008,(R u101 (R u71 Z1997 71) 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z493,Z1217,(R u46 Z2335 46),Z3500⟩,⟨Z680,(R (R Z1526 u22 22) u26 26),(R u50 Z2560 50),(R Z3902 u22 22)⟩,⟨Z808,(R u50 Z1732 50),Z2753,(R Z4002 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4008 u22 22) u106 106),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z817 1),Z1773,(R u50 Z2765 50)⟩,⟨⟨(R u7 Z304 7),Z4118,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1021,Z2026,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z500,Z1223,(R u46 Z2342 46),Z3519⟩,⟨(R (R Z701 u94 94) u110 110),Z1557,Z2594,Z3919⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z895 90),Z1852,Z2821⟩,⟨⟨Z334,Z4140,Z334,Z334⟩,(R Z1123 u94 94),(R u57 Z2067 57),(R (R Z3311 u124 124) u126 126)⟩,⟨Z541,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2395,Z3611⟩,⟨(R u71 Z733 71),Z1584,(R Z2645 u123 123),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4066,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2859⟩,⟨Z387,(R u7 Z1149 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z581,(R (R Z1393 u89 89) u123 123),Z2433,Z3691⟩,⟨Z769,Z1620,(R u60 (R u50 Z2661 50) 60),Z3968⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,Z973,(R u101 Z1932 101),Z2902⟩,⟨Z455,Z1200,(R (R Z2275 u106 106) u124 124),Z3443⟩,⟨Z629,(R (R Z1469 u61 61) u157 157),Z2486,Z3820⟩,⟨Z795,(R Z1655 u94 94),(R u37 Z2703 37),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4013 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z830 1),Z1799,Z2783⟩,⟨⟨(R u7 Z316 7),Z4124,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1044 u5 5) u22 22),Z2031,Z3246⟩,⟨(R Z514 u3 3),Z1227,(R u46 Z2347 46),Z3525⟩,⟨Z705,Z1562,Z2613,Z3926⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4050 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z907 90),Z1862,Z2832⟩,⟨⟨(R u7 Z342 7),Z4146,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1127 u94 94),(R Z2086 u33 33),(R (R Z3316 u124 124) u126 126)⟩,⟨Z548,Z1355,Z2408,Z3635⟩,⟨(R u71 Z745 71),Z1589,(R u60 (R u50 Z2649 50) 60),Z3952⟩⟩,⟨⟨⟨Z155,(R Z4070 u106 106),Z155,Z155⟩,Z947,(R u101 Z1895 101),Z2875⟩,⟨(R u1 Z401 1),(R u71 Z1167 71),(R Z2218 u105 105),Z3385⟩,⟨Z593,Z1425,Z2444,Z3742⟩,⟨Z774,(R (R Z1630 u64 64) u160 160),(R u60 Z2665 60),Z3972⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,(R (R Z994 u28 28) u148 148),(R Z1957 u110 110),Z2908⟩,⟨(R u90 Z469 90),(R Z1205 u22 22),(R u46 (R u37 Z2285 37) 46),Z3469⟩,⟨Z652,(R (R Z1473 u61 61) u157 157),(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),Z1818,Z2807⟩,⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,Z2049,(R (R Z3259 u123 123) u125 125)⟩,⟨Z523,(R u57 Z1250 57),(R u46 Z2353 46),Z3598⟩,⟨(R u7 Z714 7),Z1566,(R (R Z2619 u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4055 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,Z1866,Z2837⟩,⟨⟨(R u71 Z362 71),Z4152,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R u46 Z2135 46),Z3320⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2415,Z3661⟩,⟨(R u71 Z751 71),(R Z1601 u93 93),Z2653,(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z159,Z4075,Z159,Z159⟩,Z954,(R u101 Z1901 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨Z597,(R u90 Z1432 90),Z2470,Z3752⟩,⟨Z778,Z1639,Z2680,(R Z3978 u126 126)⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨(R u90 Z480 90),Z1212,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3488⟩,⟨(R u46 Z668 46),Z1516,(R u50 Z2547 50),Z3896⟩,⟨Z803,Z1727,(R u101 Z2736 101),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z880 50),(R (R Z1842 u44 44) u164 164),Z2813⟩,⟨⟨(R u71 Z330 71),(R Z4135 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,Z2055,Z3298⟩,⟨Z531,(R u90 Z1328 90),Z2388,Z3603⟩,⟨(R u7 Z722 7),Z1572,(R (R Z2641 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4060 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u37 Z1875 37),Z2847⟩,⟨⟨(R u71 Z368 71),(R Z4163 u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),Z2185,Z3324⟩,⟨Z574,(R (R Z1389 u89 89) u123 123),Z2424,Z3668⟩,⟨Z761,Z1606,Z2657,Z3963⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4084,(R Z164 u3 3),(R Z164 u3 3)⟩,Z964,(R u37 Z1908 37),Z2893⟩,⟨Z444,Z1187,Z2267,Z3425⟩,⟨Z618,Z1448,(R Z2482 u110 110),Z3757⟩,⟨Z788,Z1651,(R (R Z2695 u114 114) u124 124),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z290,Z4113,Z290,Z290⟩,Z1017,(R u101 (R u71 Z1999 71) 101),(R u46 Z3178 46)⟩,⟨Z494,Z1219,(R u46 Z2336 46),Z3501⟩,⟨Z683,Z1553,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3906⟩,⟨Z809,(R Z1734 u33 33),(R u50 Z2754 50),(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4009 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z819 1),(R (R Z1787 u3 3) u33 33),Z2767⟩,⟨⟨(R u7 Z305 7),Z4119,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1022,Z2027,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z503,Z1224,(R u46 Z2343 46),Z3521⟩,⟨(R (R Z702 u94 94) u110 110),Z1558,Z2606,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z901 90),Z1853,Z2824⟩,⟨⟨(R u7 Z339 7),Z4142,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),(R u57 Z2070 57),(R (R Z3312 u124 124) u126 126)⟩,⟨Z545,Z1341,Z2401,Z3613⟩,⟨(R u71 Z736 71),Z1585,(R (R Z2646 u113 113) u123 123),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u3 3),(R u101 Z1889 101),Z2862⟩,⟨(R u1 Z389 1),(R u71 Z1161 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3353⟩,⟨Z582,(R u90 Z1421 90),Z2435,Z3696⟩,⟨Z770,(R (R Z1627 u28 28) u160 160),(R u60 (R u50 Z2662 50) 60),Z3969⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,Z976,(R u101 Z1934 101),Z2904⟩,⟨Z458,Z1201,Z2276,Z3445⟩,⟨Z632,(R (R Z1470 u61 61) u157 157),(R Z2487 u110 110),Z3822⟩,⟨Z796,(R Z1656 u94 94),(R u37 Z2706 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4015 u22 22) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z833 u145 145),Z1813,Z2795⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4125,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1046 u5 5) u22 22),Z2033,Z3247⟩,⟨(R Z515 u3 3),Z1228,(R u46 Z2348 46),Z3545⟩,⟨(R u7 Z707 7),Z1563,(R (R Z2615 u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z913 u114 114),Z1863,Z2833⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),(R u46 Z2122 46),Z3317⟩,⟨Z551,Z1358,Z2409,Z3644⟩,⟨(R u71 Z746 71),Z1597,(R u50 Z2650 50),Z3953⟩⟩,⟨⟨⟨Z156,Z4071,Z156,Z156⟩,Z948,(R u101 Z1896 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z402 1),(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨Z594,Z1426,(R u46 Z2450 46),Z3745⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2666,Z3973⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,(R (R Z995 u28 28) u148 148),Z1958,Z2909⟩,⟨(R u90 Z472 90),(R Z1206 u22 22),(R u37 Z2287 37),Z3470⟩,⟨(R u46 Z656 46),Z1503,(R u57 Z2499 57),Z3854⟩,⟨Z800,Z1712,(R u37 Z2719 37),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z859 u89 89) u113 113),Z1822,Z2808⟩,⟨⟨(R u71 Z322 71),Z4131,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1075 u69 69) u93 93),Z2051,(R (R Z3260 u123 123) u125 125)⟩,⟨Z525,(R u57 Z1251 57),Z2382,Z3599⟩,⟨(R u7 Z716 7),Z1568,(R (R Z2620 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4056 u93 93) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,Z1868,Z2839⟩,⟨⟨(R u71 Z364 71),Z4158,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2418,Z3663⟩,⟨Z754,(R Z1602 u93 93),Z2654,Z3959⟩⟩,⟨⟨⟨Z160,(R Z4077 u126 126),Z160,Z160⟩,Z956,(R u101 (R Z1904 u69 69) 101),Z2887⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1175 71),Z2254,Z3417⟩,⟨Z598,(R u90 Z1434 90),Z2471,Z3753⟩,⟨Z780,Z1641,Z2683,Z3979⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,Z1002,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨(R u90 Z483 90),Z1213,(R u46 Z2330 46),Z3491⟩,⟨(R u46 Z671 46),(R (R Z1521 u22 22) u26 26),(R u50 Z2548 50),Z3898⟩,⟨Z804,(R u50 Z1728 50),(R u101 Z2742 101),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4041 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z885 u22 22) u26 26),(R (R Z1843 u44 44) u164 164),Z2815⟩,⟨⟨(R u71 Z331 71),(R Z4136 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1114,Z2056,Z3299⟩,⟨Z535,(R u122 (R u90 Z1329 90) 122),Z2389,Z3604⟩,⟨(R u7 Z723 7),Z1577,(R (R Z2642 u113 113) u123 123),(R Z3944 u93 93)⟩⟩,⟨⟨⟨Z87,(R Z4061 u93 93),Z87,Z87⟩,Z932,(R u37 Z1876 37),Z2850⟩,⟨⟨(R u71 Z369 71),Z4164,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),Z2188,Z3325⟩,⟨Z576,(R (R Z1390 u89 89) u123 123),Z2427,Z3670⟩,⟨Z764,Z1608,(R u60 (R u50 Z2658 50) 60),(R Z3964 u93 93)⟩⟩,⟨⟨⟨Z179,(R Z4086 u106 106),Z179,Z179⟩,Z966,(R u46 (R u37 Z1910 37) 46),Z2894⟩,⟨Z447,Z1189,(R (R Z2270 u106 106) u124 124),Z3427⟩,⟨(R Z621 u5 5),Z1449,(R Z2483 u110 110),Z3810⟩,⟨Z790,Z1652,(R (R Z2697 u114 114) u124 124),Z3984⟩⟩,⟨⟨⟨Z293,(R Z4114 u106 106),Z293,Z293⟩,Z1018,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z496,Z1220,(R u46 Z2339 46),Z3505⟩,⟨Z689,Z1554,(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z3908 u93 93)⟩,⟨Z810,(R (R Z1759 u106 106) u114 114),Z2755,(R Z4005 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),(R (R Z1788 u3 3) u33 33),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z306 7),Z4122,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,Z2028,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z509,Z1225,(R u46 Z2345 46),Z3522⟩,⟨(R (R Z703 u94 94) u110 110),Z1559,Z2607,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,Z1858,Z2829⟩,⟨⟨(R u7 Z340 7),Z4143,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1125,(R u57 Z2074 57),(R (R Z3313 u124 124) u126 126)⟩,⟨Z546,Z1352,Z2404,Z3632⟩,⟨(R u71 Z739 71),Z1586,Z2647,Z3950⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,Z944,(R u101 Z1891 101),Z2863⟩,⟨(R u1 Z392 1),(R u71 Z1163 71),Z2214,Z3382⟩,⟨Z583,(R u90 Z1422 90),(R u46 Z2437 46),Z3701⟩,⟨Z771,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2663 50),Z3970⟩⟩,⟨⟨⟨Z186,(R Z4100 u126 126),Z186,Z186⟩,Z982,(R u101 Z1935 101),Z2906⟩,⟨(R Z465 u26 26),Z1202,(R u46 (R u37 Z2278 37) 46),Z3446⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1471 u61 61) u157 157),(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨Z797,(R Z1658 u94 94),(R u37 Z2710 37),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4016 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),Z1814,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z319 71),(R Z4128 u126 126),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,Z2034,Z3257⟩,⟨(R Z519 u3 3),Z1231,(R u46 Z2349 46),Z3546⟩,⟨(R u7 Z710 7),Z1564,(R (R Z2616 u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4053 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1864,Z2834⟩,⟨⟨(R u7 Z344 7),Z4149,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R u46 Z2124 46),Z3318⟩,⟨Z557,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2411,Z3645⟩,⟨(R u71 Z748 71),Z1598,(R u50 Z2651 50),Z3955⟩⟩,⟨⟨⟨Z157,Z4072,Z157,Z157⟩,Z950,(R u101 Z1898 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z410 u137 137),(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z595,Z1428,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨Z776,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z3975⟩⟩,⟨⟨⟨Z247,(R Z4105 u106 106),Z247,Z247⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2910⟩,⟨Z477,Z1209,(R u37 Z2291 37),Z3472⟩,⟨(R u46 Z659 46),Z1504,(R u57 Z2503 57),Z3866⟩,⟨Z801,Z1723,(R (R Z2722 u61 61) u181 181),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R (R Z1839 u44 44) u164 164),Z2810⟩,⟨⟨(R u71 Z327 71),(R Z4132 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,Z2053,(R Z3262 u123 123)⟩,⟨Z526,(R u57 Z1253 57),Z2383,Z3601⟩,⟨(R u7 Z719 7),Z1569,Z2626,Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4057 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,Z1869,Z2841⟩,⟨⟨(R u71 Z365 71),(R Z4160 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2170,Z3322⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1384,Z2420,Z3665⟩,⟨Z758,(R Z1603 u93 93),(R u60 Z2655 60),Z3960⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,Z958,Z1905,Z2888⟩,⟨Z440,Z1177,Z2256,Z3420⟩,⟨Z599,Z1437,Z2478,Z3754⟩,⟨Z782,Z1642,Z2692,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,Z1004,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨(R Z488 u106 106),Z1215,(R u46 Z2332 46),Z3495⟩,⟨Z679,(R (R Z1525 u22 22) u26 26),(R u50 Z2551 50),Z3900⟩,⟨Z807,(R u50 Z1729 50),(R (R Z2748 u113 113) u125 125),(R (R Z4001 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R (R Z1844 u44 44) u164 164),Z2817⟩,⟨⟨(R u71 Z332 71),(R (R Z4138 u106 106) u126 126),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1115,Z2057,Z3300⟩,⟨Z538,(R u122 (R u90 Z1330 90) 122),Z2392,Z3608⟩,⟨(R u7 Z725 7),Z1578,(R Z2643 u113 113),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4063 u93 93) u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,(R u37 Z1880 37),Z2855⟩,⟨⟨(R u71 Z370 71),(R Z4167 u126 126),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),Z2430,Z3689⟩,⟨Z765,Z1609,(R u50 Z2659 50),Z3965⟩⟩,⟨⟨⟨Z181,Z4088,Z181,Z181⟩,Z970,(R u37 Z1911 37),Z2895⟩,⟨Z451,Z1191,(R (R Z2272 u106 106) u124 124),Z3430⟩,⟨(R Z623 u5 5),Z1450,(R Z2484 u110 110),Z3813⟩,⟨Z791,(R Z1653 u94 94),(R (R Z2699 u114 114) u124 124),Z3986⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4115 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,Z2011,Z3211⟩,⟨Z497,Z1221,(R u46 Z2340 46),Z3506⟩,⟨(R Z699 u94 94),Z1555,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3910⟩,⟨Z811,(R (R Z1763 u106 106) u114 114),(R u50 Z2758 50),(R Z4006 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289484 ok2289484)
