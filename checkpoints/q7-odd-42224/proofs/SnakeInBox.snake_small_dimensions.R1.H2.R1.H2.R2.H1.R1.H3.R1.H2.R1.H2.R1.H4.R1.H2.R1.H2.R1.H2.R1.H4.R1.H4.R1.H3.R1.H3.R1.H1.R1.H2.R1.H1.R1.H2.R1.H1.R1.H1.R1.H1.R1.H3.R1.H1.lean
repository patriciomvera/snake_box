import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1522310 : Store4 := (node (node (node (node (node (lf 155653) (lf 163834346455083) (lf 123159866572952) (lf 17248821441)) (node (lf 5436219409) (lf 279253416822489110) (lf 7181492323) (lf 3342663)) (node (lf 101715094462613) (lf 1581121) (lf 7449960547) (lf 2064508)) (node (lf 123708011454617) (lf 6241787981) (lf 2023543) (lf 123708011454617))) (node (node (lf 11074117765) (lf 12819226795) (lf 8389369933) (lf 3162383)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 486444291670442020) (lf 3277151)) (node (lf 1269907) (lf 1153027619828400288) (lf 15906676941) (lf 126456051843126)) (node (lf 55528894275589) (lf 53331750363153) (lf 16577650871) (lf 55528894275589))) (node (node (lf 9740061028098951421956) (lf 864788446912512144) (lf 12913288357932669026334) (lf 3244321)) (node (lf 12147925125) (lf 11946770586) (lf 131407143297191) (lf 3187075)) (node (lf 6375596055) (lf 56630687899719) (lf 140203773485287) (lf 123159664394326)) (node (lf 30239724199971) (lf 14430134419) (lf 68726725247036) (lf 30239724199971))) (node (node (lf 13758472325) (lf 33538661720085) (lf 53332622934096) (lf 3195197)) (node (lf 118208171548823) (lf 12953575599) (lf 57731139051561) (lf 105564391079976)) (node (lf 10625612834976808763408) (lf 468414498119122952) (lf 974931) (lf 10625612834976808763408)) (node (lf 26940786647049) (lf 531476438915268630) (lf 572022031244836926) (lf 26940786647049)))) (node (node (node (lf 1204357) (lf 3288719399) (lf 14832853147) (lf 3195139)) (node (lf 10805715081) (lf 531458844581478422) (lf 15504023779) (lf 3260747)) (node (lf 119309428007063) (lf 35738221944865) (lf 16040943787) (lf 109963242962996)) (node (lf 6644080675) (lf 7315628109) (lf 974903) (lf 6644080675))) (node (node (lf 13221798021) (lf 1450033) (lf 15101305037) (lf 3293455)) (node (lf 3556941843) (lf 106115288703145) (lf 1044961022799544484) (lf 3228003)) (node (lf 10805797005) (lf 4899512325) (lf 1957999) (lf 117660629778496)) (node (lf 125905424130181) (lf 15101206729) (lf 8389615707) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 3557187603) (lf 140202833862871) (lf 3211559)) (node (lf 30238650343447) (lf 173731159187508) (lf 9076843046387410583718) (lf 98966247473176)) (node (lf 10671579287) (lf 127008023060679) (lf 17248936173) (lf 139652339056726)) (node (lf 10847144907794660253730) (lf 5570600981) (lf 17181941980) (lf 10847144907794660253730))) (node (node (lf 385055) (lf 32988905898004) (lf 123710025212113) (lf 3326269)) (node (lf 963857191877664914) (lf 106115691372703) (lf 128108608659625) (lf 125355600674856)) (node (lf 15100813471) (lf 8560262142083443769540) (lf 1007667) (lf 15100813471)) (node (lf 468396903785332744) (lf 9076798002144061571270) (lf 1153061708849987774) (lf 468396903785332744)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 999920078253867162) (lf 3260675)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 1876069) (lf 3211601)) (node (lf 119309428007049) (lf 35738154827808) (lf 68726792478821) (lf 126455917625396)) (node (lf 3615787041520735256611) (lf 15906480325) (lf 7986798679) (lf 3615787041520735256611))) (node (node (lf 22541129293829) (lf 1369129474381430800) (lf 1826911) (lf 3227925)) (node (lf 3556941829) (lf 864792845495992488) (lf 61029942616135) (lf 3244397)) (node (lf 87971266199692) (lf 11953940561512800755716) (lf 1648378493627318318) (lf 138551351017536)) (node (lf 125355601207428) (lf 1008921229187940496) (lf 68727732019293) (lf 125355601207428))) (node (node (lf 110512261111941) (lf 12282405043) (lf 140202699612319) (lf 3309867)) (node (lf 47832446984211) (lf 69823350956087) (lf 7047274597) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 1646665) (lf 1153052362330144976) (lf 126459138850916)) (node (lf 127005875314855) (lf 5503483924) (lf 69827243663455) (lf 127005875314855))) (node (node (lf 1433759) (lf 828761849185206420) (lf 9445746397716005191840) (lf 3350935)) (node (lf 13745439023113) (lf 12819292335) (lf 15638241481) (lf 1474612)) (node (lf 10805780625) (lf 876621) (lf 549504032302579762) (lf 10805780625)) (node (lf 97318121824393) (lf 9076798002144061472918) (lf 17249067261) (lf 97318121824393)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 8389369947) (lf 3350935)) (node (lf 5570207763) (lf 9076653869361651826838) (lf 59930162274341) (lf 3277149)) (node (lf 7969822186296669536392) (lf 1153027620231119024) (lf 15906726117) (lf 109963377180726)) (node (lf 55528894275619) (lf 8707854109071898083468) (lf 17114783959) (lf 55528894275619))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 69825498701855) (lf 3227927)) (node (lf 12147925139) (lf 12819194011) (lf 4353927054535982596134) (lf 3285391)) (node (lf 2214846487) (lf 125358017413317) (lf 16040943791) (lf 125357748158536)) (node (lf 56627600613411) (lf 679955) (lf 68727664902236) (lf 56627600613411))) (node (node (lf 110512261243017) (lf 12282388627) (lf 1144036915530088606) (lf 3326257)) (node (lf 10256777044239291965458) (lf 69823216672799) (lf 7047274537) (lf 139648178307096)) (node (lf 35736342700049) (lf 57729259986953) (lf 1153052362061512880) (lf 139653412798566)) (node (lf 126456052433063) (lf 52232641372183) (lf 572024230805094494) (lf 126456052433063))) (node (node (lf 3288473609) (lf 34638307680295) (lf 1859683) (lf 3342661)) (node (lf 13745371906056) (lf 17114325151) (lf 1925227) (lf 1753174)) (node (lf 15100813457) (lf 1925339) (lf 1859795) (lf 15100813457)) (node (lf 8560118009301034123428) (lf 119311441666201) (lf 17249067201) (lf 8560118009301034123428))))) (node (node (node (node (lf 286725) (lf 15772016811) (lf 6376104027) (lf 1157564759124213952)) (node (lf 9731940489) (lf 531458844581576742) (lf 6913024035) (lf 3162443)) (node (lf 119307280507029) (lf 35738356260913) (lf 16040960235) (lf 2080894)) (node (lf 123708011454609) (lf 7315529805) (lf 1040503) (lf 123708011454609))) (node (node (lf 13221601413) (lf 16040452267) (lf 12839492374438441861196) (lf 3211535)) (node (lf 1220629) (lf 106115288719529) (lf 486445941139210276) (lf 3318163)) (node (lf 1794203) (lf 1613893) (lf 16980484301) (lf 138550679928886)) (node (lf 10773348921001831055364) (lf 1513254010118275088) (lf 1144050110474928310) (lf 10773348921001831055364))) (node (node (lf 9740205143287027277828) (lf 1466419) (lf 12913288357382577635358) (lf 3277089)) (node (lf 1237015) (lf 68723839311925) (lf 9076870068535266394310) (lf 3219847)) (node (lf 6375858207) (lf 179226167279687) (lf 131407411994799) (lf 125358687682646)) (node (lf 56628540137507) (lf 119861130453138) (lf 141304224653533) (lf 56628540137507))) (node (node (lf 112159850864772) (lf 32988906012708) (lf 53332622934048) (lf 3244349)) (node (lf 118209782161559) (lf 12953575583) (lf 7047028777) (lf 109962437656616)) (node (lf 10625756950164884619280) (lf 468418346611163144) (lf 974899) (lf 10625756950164884619280)) (node (lf 57727649128457) (lf 119311441748167) (lf 140203773386943) (lf 57727649128457)))) (node (node (node (lf 1196164) (lf 4228259887) (lf 14967070931) (lf 3219847)) (node (lf 11879456905) (lf 105015777091735) (lf 15772459235) (lf 3293515)) (node (lf 101715094446217) (lf 35738289143856) (lf 15772442795) (lf 117659824472116)) (node (lf 3422871587) (lf 14832771277) (lf 8523800679) (lf 3422871587))) (node (node (lf 7231862348606289805445) (lf 35737416622121) (lf 16980386013) (lf 3326223)) (node (lf 29138736029701) (lf 106115288703129) (lf 1062975421309026468) (lf 3309923)) (node (lf 14832378011) (lf 55530236715013) (lf 69826438324327) (lf 123158187999296)) (node (lf 125906229436549) (lf 123709085524113) (lf 8523833451) (lf 125906229436549))) (node (node (lf 110510650499205) (lf 3691405347) (lf 123710025162911) (lf 3227943)) (node (lf 47830836387863) (lf 1564735) (lf 9076870068535266164902) (lf 100065759117336)) (node (lf 12819095707) (lf 14362935495) (lf 17248936169) (lf 125359358771296)) (node (lf 10847144912193109426215) (lf 6241689621) (lf 16980476124) (lf 10847144912193109426215))) (node (node (lf 148437157003280) (lf 101716973625493) (lf 141302345490653) (lf 3211583)) (node (lf 963870386419859607) (lf 140200686117047) (lf 15638257865) (lf 126455112319016)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 811091) (lf 106113677910169)) (node (lf 468400752277372936) (lf 8191327264458147414166) (lf 1153061708313116862) (lf 468400752277372936)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 1810525) (lf 3285391)) (node (lf 1204243) (lf 9076653869361651925158) (lf 59930162520133) (lf 3342673)) (node (lf 6789122479188201341064) (lf 141300197744817) (lf 68726792429645) (lf 138550545711156)) (node (lf 1351717) (lf 15906611405) (lf 7986798647) (lf 1351717))) (node (node (lf 40133315338245) (lf 106114751783081) (lf 69825498701915) (lf 3277077)) (node (lf 10182836929063844724740) (lf 833265998702641304) (lf 61029808365639) (lf 3309933)) (node (lf 120957017735316) (lf 125907840344261) (lf 1648386740300103726) (lf 139650862661696)) (node (lf 125356406513796) (lf 1728595) (lf 68727732019261) (lf 125356406513796))) (node (node (lf 92919001391241) (lf 1482931) (lf 140202699579551) (lf 3178801)) (node (lf 47832447049751) (lf 69823350956079) (lf 57731273498697) (lf 123155503644696)) (node (lf 1318945) (lf 44535120453701) (lf 1153052362330144944) (lf 138553766936676)) (node (lf 127005875364007) (lf 6174572564) (lf 69827243663423) (lf 127005875364007))) (node (node (lf 11678236816) (lf 99517749035156) (lf 9445746397716005126304) (lf 3178821)) (node (lf 18143619768329) (lf 12819292319) (lf 15638241449) (lf 1490998)) (node (lf 12953329817) (lf 876635) (lf 2023651) (lf 12953329817)) (node (lf 97318121808009) (lf 9076798001593970114710) (lf 141304359002337) (lf 97318121808009)))) (node (node (node (lf 10000343173) (lf 12819243183) (lf 6510321741) (lf 3178761)) (node (lf 3422740499) (lf 9076653868811560468630) (lf 486445941139456068) (lf 3162463)) (node (lf 7969822190145161576584) (lf 1153027620231119008) (lf 16980484331) (lf 117659958689846)) (node (lf 29139809902597) (lf 1712209) (lf 17114783927) (lf 29139809902597))) (node (node (lf 40133852274697) (lf 12953460905) (lf 69825364451415) (lf 3277079)) (node (lf 10268876933) (lf 12752142506) (lf 4353900032388126785574) (lf 3309935)) (node (lf 4228128799) (lf 112163609419908) (lf 17114718439) (lf 126457259802696)) (node (lf 30239724216359) (lf 6107619411) (lf 68727664902204) (lf 30239724216359))) (node (node (lf 900803498022609028) (lf 1466515) (lf 1843297) (lf 3195187)) (node (lf 100615582834835) (lf 11732696719620923834398) (lf 57731273269289) (lf 1376296)) (node (lf 53328528744465) (lf 44535120437257) (lf 1153051262549885104) (lf 139654889193596)) (node (lf 1384489) (lf 531476438915366982) (lf 572024230805094462) (lf 1384489))) (node (node (lf 5435957257) (lf 34638307680279) (lf 6913040483) (lf 3211591)) (node (lf 17593863946248) (lf 140200551833775) (lf 7449976939) (lf 1835104)) (node (lf 15101075617) (lf 15705260236) (lf 1859763) (lf 15101075617)) (node (lf 8560118005452542083208) (lf 123709622395033) (lf 141304358772929) (lf 8560118005452542083208))))) (node (node (node (node (lf 286739) (lf 15704899755) (lf 14967087323) (lf 3162371)) (node (lf 10805715085) (lf 531458844581576726) (lf 7181459491) (lf 3195211)) (node (lf 88520954929289) (lf 35738356260897) (lf 15906726115) (lf 100067638165556)) (node (lf 2617548835) (lf 6241755205) (lf 974951) (lf 2617548835))) (node (node (lf 11074183301) (lf 12819226791) (lf 15101305051) (lf 3244303)) (node (lf 29138736029715) (lf 106115288719513) (lf 1062977070778040516) (lf 3342687)) (node (lf 14698111123) (lf 5167980613) (lf 139104127590605) (lf 139650191573046)) (node (lf 99517145063557) (lf 1513262256791060496) (lf 8523849851) (lf 99517145063557))) (node (node (lf 9740205152083120300036) (lf 3691421747) (lf 123710025195735) (lf 3178789)) (node (lf 30238247673875) (lf 173727132655668) (lf 9076870068535266394278) (lf 92369177608216)) (node (lf 12819112095) (lf 179227241021511) (lf 140203773452463) (lf 126458199326806)) (node (lf 56628540203047) (lf 6241804357) (lf 140754468831452) (lf 56628540203047))) (node (node (lf 253969) (lf 32988906012692) (lf 53332622835744) (lf 3277117)) (node (lf 118209782145171) (lf 17114341567) (lf 15638257893) (lf 117659019165736)) (node (lf 10805829785) (lf 468418346611146760) (lf 1007715) (lf 10805829785)) (node (lf 216195324652584968) (lf 122610110881991) (lf 1153061708850118878) (lf 216195324652584968)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 14967070875) (lf 3227907)) (node (lf 11879587985) (lf 105015642742935) (lf 15772475619) (lf 3342667)) (node (lf 119309428007061) (lf 35738289143840) (lf 1071986469458690218) (lf 123157382692916)) (node (lf 6644097059) (lf 15906513101) (lf 8523800663) (lf 6644097059))) (node (node (lf 1122313) (lf 35737416572945) (lf 16980353229) (lf 3178773)) (node (lf 1677893637) (lf 101716973658265) (lf 1062977070777794724) (lf 3178861)) (node (lf 14832328853) (lf 6778626117) (lf 69826438324271) (lf 125357211287616)) (node (lf 98967322140804) (lf 14027399313) (lf 8523833435) (lf 98967322140804))) (node (node (lf 92919001325701) (lf 3691405331) (lf 140202833862815) (lf 3260711)) (node (lf 47832447000599) (lf 35738356211759) (lf 9076870067985174806694) (lf 105563317338136)) (node (lf 14966579355) (lf 15436677319) (lf 17248919785) (lf 126458870415456)) (node (lf 10847144912193109418018) (lf 6174687300) (lf 140754468831452) (lf 10847144912193109418018))) (node (node (lf 1302673) (lf 101167217918116) (lf 9445746397716005191888) (lf 3244351)) (node (lf 1253401) (lf 140200686117039) (lf 15638257833) (lf 138549740404776)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 811059) (lf 123705863954585)) (node (lf 468400752277356552) (lf 9076798002144061571222) (lf 9445881518900173848766) (lf 468400752277356552)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 6510321755) (lf 3293443)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 55531981545509) (lf 3178845)) (node (lf 7969714099905612644488) (lf 141300197630113) (lf 1639370194860933196) (lf 139650057355316)) (node (lf 29139809902627) (lf 14832738445) (lf 7986667575) (lf 29139809902627))) (node (node (lf 22541666164741) (lf 11879702697) (lf 69825498701911) (lf 3162391)) (node (lf 10268876947) (lf 864792845495894168) (lf 61029808136231) (lf 3211631)) (node (lf 120956615032972) (lf 125907571875973) (lf 16040943847) (lf 117661166649416)) (node (lf 1368103) (lf 712787) (lf 68727731888189) (lf 1368103))) (node (node (lf 110511187435657) (lf 12148170899) (lf 1008928926708973726) (lf 3211569)) (node (lf 10256632915856673923090) (lf 69823350956063) (lf 57731273498665) (lf 125354526933016)) (node (lf 35736342749209) (lf 40136939708425) (lf 1071986469257216176) (lf 139653278580836)) (node (lf 100067236446375) (lf 1761367) (lf 69827243532351) (lf 100067236446375))) (node (node (lf 1187857) (lf 101167217803412) (lf 9445746397715736690848) (lf 3195205)) (node (lf 18143619751945) (lf 17114325175) (lf 128108474212521) (lf 1572928)) (node (lf 15100813465) (lf 181426532859980) (lf 2023635) (lf 15100813465)) (node (lf 128105521160357) (lf 123709622509769) (lf 141304359002305) (lf 128105521160357)))) (node (node (node (lf 11074084997) (lf 16040468655) (lf 8389402717) (lf 3211529)) (node (lf 10403111059) (lf 106115288719541) (lf 486445941139456036) (lf 3211615)) (node (lf 7969822190145161560200) (lf 1153027620231053472) (lf 139104127639781) (lf 123157516910646)) (node (lf 55528894308389) (lf 53331750395977) (lf 16577781975) (lf 55528894308389))) (node (node (lf 40134926016521) (lf 11879653521) (lf 69825364418591) (lf 3326231)) (node (lf 12147957909) (lf 12752142490) (lf 4353927054535982366758) (lf 3342703)) (node (lf 6375612447) (lf 125358017388676) (lf 16040911023) (lf 138551887888456)) (node (lf 56628003282983) (lf 5839151123) (lf 68727664771132) (lf 56628003282983))) (node (node (lf 9731940485) (lf 1482805) (lf 53332690051153) (lf 3309875)) (node (lf 118207768879251) (lf 11732696719070564040734) (lf 7047258185) (lf 98967321215016)) (node (lf 53330676293657) (lf 57729796874249) (lf 1007735) (lf 53330676293657)) (node (lf 26940786663461) (lf 531476438915366934) (lf 572024230804963390) (lf 26940786663461))) (node (node (lf 3288604689) (lf 30239992635415) (lf 7181475939) (lf 3227975)) (node (lf 17593863929864) (lf 140200551833759) (lf 7315742819) (lf 1867876)) (node (lf 106113677861009) (lf 1679437) (lf 1728691) (lf 106113677861009)) (node (lf 8560118009301034123400) (lf 123159866687688) (lf 17249050849) (lf 8560118009301034123400))))) (node (node (node (node (lf 141839281831940) (lf 1433647) (lf 14832853203) (lf 3187075)) (node (lf 11879456909) (lf 531454995955236886) (lf 13060772241828668530722) (lf 3244363)) (node (lf 119307817394327) (lf 35738356162593) (lf 15906726059) (lf 105565196386356)) (node (lf 3422855203) (lf 7315497029) (lf 974935) (lf 3422855203))) (node (node (lf 13221666949) (lf 16040452263) (lf 16980353243) (lf 3260687)) (node (lf 1677893651) (lf 101717107875993) (lf 1062977070778040484) (lf 3195235)) (node (lf 10805797013) (lf 6778593349) (lf 1135037413930598604) (lf 109964048269376)) (node (lf 125906229469349) (lf 15101206733) (lf 8389615723) (lf 125906229469349))) (node (node (lf 84122371432581) (lf 3557187619) (lf 140202833862875) (lf 3309861)) (node (lf 47830433718291) (lf 173731159212093) (lf 8781695141208057757862) (lf 1245208)) (node (lf 14966595743) (lf 179227241136199) (lf 1144045712696983726) (lf 138552827412566)) (node (lf 10846928735012546469922) (lf 6241804309) (lf 17181941996) (lf 10846928735012546469922))) (node (node (lf 385041) (lf 29140413874196) (lf 53332488618016) (lf 3309885)) (node (lf 118209782210711) (lf 106115691372719) (lf 128108608659657) (lf 123156577386536)) (node (lf 12953329823) (lf 128106595147913) (lf 1007699) (lf 12953329823)) (node (lf 468400752277372964) (lf 122609976533143) (lf 1153061708850118846) (lf 468400752277372964)))) (node (node (node (lf 1409359877) (lf 4228243499) (lf 14698569883) (lf 3252619)) (node (lf 14027202705) (lf 135802505322647) (lf 128658297356515) (lf 3178833)) (node (lf 119309428072601) (lf 35738289045536) (lf 1941613) (lf 125356405981236)) (node (lf 3422904355) (lf 14832738501) (lf 8523800631) (lf 3422904355))) (node (node (lf 13745036271621) (lf 1369121227842846736) (lf 1135030266232520908) (lf 3195157)) (node (lf 3556974613) (lf 106115288604825) (lf 1892455) (lf 3195245)) (node (lf 14832328845) (lf 6778560517) (lf 69826438291503) (lf 126456722931776)) (node (lf 125356406538405) (lf 15101206673) (lf 2072701) (lf 125356406538405))) (node (node (lf 110511187370117) (lf 11289650596080848748562) (lf 140202699612375) (lf 3309863)) (node (lf 30238650327059) (lf 35738356211743) (lf 1908841) (lf 109961363914776)) (node (lf 14966841503) (lf 15436792007) (lf 15638077617) (lf 138553498501216)) (node (lf 100617059377319) (lf 6174687252) (lf 2089087) (lf 100617059377319))) (node (node (lf 1433745) (lf 101167217918100) (lf 8302034753247350751392) (lf 3277119)) (node (lf 18143619768341) (lf 140200686117023) (lf 128108608430249) (lf 139649252048936)) (node (lf 123708011454623) (lf 745549) (lf 679987) (lf 123708011454623)) (node (lf 92919941079177) (lf 9076770979996205891734) (lf 1148553160883421374) (lf 92919941079177)))) (node (node (node (lf 4630683653) (lf 11879702699) (lf 68725987057755) (lf 3326211)) (node (lf 3422724115) (lf 9076626847213796245654) (lf 57731139018789) (lf 3244381)) (node (lf 7969822190145161576596) (lf 869299194036617376) (lf 1639378441399517260) (lf 105565330604086)) (node (lf 55528088969251) (lf 15906480269) (lf 17114783975) (lf 55528088969251))) (node (node (lf 40134925950981) (lf 12953460911) (lf 53332690001951) (lf 3211543)) (node (lf 99516071190675) (lf 864792845361676440) (lf 4353927054535982596166) (lf 3244399)) (node (lf 120957017686156) (lf 125907840311429) (lf 17114718443) (lf 123158724870216)) (node (lf 30239321546787) (lf 745555) (lf 68726792364093) (lf 30239321546787))) (node (node (lf 110512261177481) (lf 1499315) (lf 1144037465621479582) (lf 3260721)) (node (lf 10256777031044749778962) (lf 69823216672815) (lf 7047274569) (lf 138548666662936)) (node (lf 53330676293663) (lf 44535120453641) (lf 1153052362329948336) (lf 138553901154406)) (node (lf 126455515512999) (lf 47834326425623) (lf 69826438225983) (lf 126455515512999))) (node (node (lf 2214731785) (lf 1499191) (lf 9445746396616225063072) (lf 3227973)) (node (lf 17593863946260) (lf 17114325167) (lf 15638012073) (lf 1638472)) (node (lf 12953329809) (lf 1925325) (lf 2023603) (lf 12953329809)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 17249067233) (lf 6789194545579406164104)))) (node (node (node (lf 13221568645) (lf 11745452199) (lf 68725987057741) (lf 3227913)) (node (lf 14161240211) (lf 101717107974313) (lf 468429893160960036) (lf 3244383)) (node (lf 1302683) (lf 9445602264933327044768) (lf 16980484325) (lf 125356540198966)) (node (lf 55528088969221) (lf 53331750395921) (lf 16577781943) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 12953460881) (lf 12913153249393756520478) (lf 3178785)) (node (lf 99516071190661) (lf 12752076954) (lf 4353927053985891008550) (lf 3252619)) (node (lf 4228112407) (lf 1630279) (lf 17114718383) (lf 139651399532616)) (node (lf 56628540153895) (lf 14698602707) (lf 563017030879117372) (lf 56628540153895))) (node (node (lf 13758505101) (lf 29140480991253) (lf 53332690051105) (lf 3178813)) (node (lf 100615985504407) (lf 12953575607) (lf 7047258153) (lf 100066832859176)) (node (lf 53330676293649) (lf 468418346611163204) (lf 974947) (lf 53330676293649)) (node (lf 26940786663433) (lf 531472590289027094) (lf 572024230268092478) (lf 26940786663433))) (node (node (lf 5436088337) (lf 34638307581975) (lf 6778806307) (lf 3260743)) (node (lf 84122774184073) (lf 9371810785588483047582) (lf 7315742763) (lf 1884262)) (node (lf 123705863905425) (lf 5436448837) (lf 135255098540210) (lf 123705863905425)) (node (lf 8560118009301034107016) (lf 119311374549144) (lf 17249050817) (lf 8560118009301034107016))))))
set_option maxRecDepth 524288 in
private def p1522310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140e1da883b0ae20f3c1c384930162145419886770d610bbe30082ef0a061bfa451c2e506391e9e275853b0ab1140e1d484250f1614dc281823f0f4d140e2818557099e13dc278850f0db61bf40ce87fa914309143bf489f815e0f3a44ec489094d226e0ce8266912b0c8c256481d8b12091444a881d0ee60f4c1e784991133159c2dc48958b82224c24c8262903b098440d881d079a16cc42cc4930ae1206e2b583c9093d201613083ce8eeb0a5414980df0f991c9627984ac875716042c185870b121d6436c87490e4a13ac0b983f9080e0d2407183ab054a206c1f8805503a61dd2281c5590ab60e4c281837a880f0fe42ce8349112e10bc203840507d11d662c187588a87030c1ee43ab87f616741a48805112e0dac42c837b08d20eac2a1889507e1225e1c7838b06d10b9e17482e700e50bbe275853b0bf60bbc1d78469112d1e1e3c384e309ae1baa3c3c7870dc5225e3e885ea8f4f1ff43e8844d0bd50bf611c87a685f70bec17e8072912b0384039431f85ca0c7a449c5bd0ace0f32448c3b507bd223e1bc842e805b00b40f2480989e21292028c051101122362b18264911716942de4889891221e2443c43107d9221628482049107048409948818062099243fc5690b7121f62d285dc8c0b1b0430280068cef1afc33b487b80b207f230fc6bf0c3d207620e885b0b8216e4130881c90f3165c29d84c290ef04cc098840710eb0e5421747a985461ea2439c3ef07e20efc22b485190a20992438c2c30e6521be346837490db104c28785ca90d70914143486987420d8a3d5c297052a08943d5486784a609ca432c0af01f9218e40f87a890c302ec3e9485f864e0f4242ec48109061dba42dc41d079d21661a48805098612341bd48578ace0f3a062c0c9018a183a42ac19d0ee520e6193883890a7099c428c56f079d213e0668595050921361a084ba909714a42ab46238c4601aa424c1d10525211e1da83ce908b069c154826c908713942534841867e130a41fc0e5052d20f62c487248d0f1a1c1ba483b876a0f3241cc47b093520de07183ee906b057407b4833893e15ac1e84831864e1e82417c32707a520b6165829290570c8c1e94829807e03f23acc5850eb1209e07182a70529209605783d0904705cc2e68397026d1a2608281f68c270dd43098688904300fc07c481f818603da40ec565093905fe0d481fb094e12a41c8801f067505b60b6817e9037038c14b81170236006c3c74819891216741a484e709911e062c98780902f163440ac5a50f89204e26a81bf03cd20460df84db03d1203e0578268901b095c16f82bc901705f411c82af063d19be03582dd0c4e1ae43374809835207ea2f6c44b01c20fb2177c53b0b2e15643fe82ef089a17b2403c51b0aa1201622283bf07d1200e11a8072900314643ffc48b09491ff611f823700e51a0e046821d00e5181e303868306e91fee23d849c8ff31b0c30447f7869e13bc1a547f58b4a16ea3f9c07900ee0c3a3f8c4fb0a02126a3f7c14d081a115a3f6c3b507b91fae1b0807b06bd1fa605787e584ca17862b783d08bbf17842ae85de8f23158c2b485dc806315a42de402f805e00c436d4775889601ca019c5f50b8d00be01780330d8d049e3428374806700cc00687908067030c01980750022003c016800d024e1dd438447d5823e05423bac7d5054e1dd23eac7e50fa91d9e17b87668fcf081415f47b58be61eb622485990bd1049e06180750022003c009802d001a049c3da800d005a01d406187ad0fcb1f1c3ec81448c6b18d4303865f05911ed61fc87b48fc710741e94127824e0a9c3b986f28f5b1f4c08a4127824e1eb412b87e18fae01cc3efc2570fbb047c17982bc8f5b0fe43d087730e35049e3e3811b0232049c0a2461986ea186434642e185c21eb23e2c4350bb9051615e82c1028a1f123edc2f505291f66090800a8faf073c17882908fab044c3e9c0b500151f4617682ef00e51f3e16f82948f9b073c03947cb85861b5a3e4c2c30e011f1e12d800a8f8b088403947c3891212923e0c51f094d1efe20985c48f7b0e441c785c48f7707440fd47b98a76179a3dbc63b0cff1ae433f47b58f421c2a3d2c3490b3a0fba3c8c7910f491ece2b385bc898313042f747b185d6166c2f347af88f6134424f47ad85c601ca3d4c1cf0f520b9c14cc5770531086e10d87ab828a01ca3d4c2e705211e9e1198072836706cc0ff47a5855a1d723d1c2e505791e861da83d08f3f16641f6479d869213223cdc0b704dd1e6611d86f48f2f0ea41b5479585560ab4370464d8d7219323c9c06b06ea188c36186848f230954005478f84b2002a3c6c1bf09711e2e214842506f51e26129826c82ff05fc039478789b21cea3b6c2eb0ed91e1611d816b063d1e0e08f82bc8c5701ac30c862a8f0306fc141476d855e0bbc11d807300a61db23b0c5930ec11dfe0ce82628efb0ed42b8477b82ba0c323bcc3af08e5183e003806b0c121b0c311460d800e183c3064777848a09923bac7190ee709141334771865a1dbe00383750c1a1afc343476d83b207f23b5c3af047a15623b4c2af06411d9e17c80728ecb01ac11786210d82194a0b4c17902d201ca3b1c1a50015182e31186250c16183c3048639000e06dc06a4761837e12e42b68282886f034c21b82cf0ebf0f742b782848ebb09bc05b80bf0015) (ReplayFast.packedGroup 6 0x188431186730c120ee41e783d1070a0cc2475c13b027a1772474c32300551f660da87d891cf0b2c2ed48e58c960732471c3b7082a0f3a404c3331011189e199862691c314742e548df8872036246ec2d305aa185246dc3a30c0e1a3a112c22503ad236605480b10edd235e193849e91ab105420d886e919b0e841ce88cc8f8b16343e248d38c2a19f41a248d18b2606fc26a847b0975233e27083271065233621984390f25232e01c815b01f9232607e80f700720312463c52306f523161dc83ce918706ec14148c180d61aec29848bf84aa02e413748bd8af20fa245dc1bb036e03121c8c4a9094e0e4419d48b98b2e150426148b38e96137c37348ad875e17dc23b476d8b4a21f4186830b0b7a04f4201843f00fa1b0e31586a48d830fac1f6859d06991afe02a83ad01211ae612382490c191a9e35382bc8d5f095c17a82ba8093012404846ab8aee0af215fc2e100e6047c15f46a9848a0a12263c4c70ae6132a353c12500151a8e302860d0c8a1a1c28981a28d370bb43b641518bf20542338c5951165185e33886168cd319c433446598ce2196231ec6710c790dd6351837480d71a8c03540078d46001a308c6b90c21196e35f865a8c971afc32546398d7e18e2318c6bf0c6119f635f867c8c4b1b0c31246298d8618a2093c6c3024d182636186088d171b0c35746758d8619d2330c6c30cc118be361862e8c431b04310465d8d821a6a243c6ab090d196e35484868c531a9c24343758d160dd2127c65d049d189632d824e80d718a403546218c4201aa30ac62500d5001e30a80068c23184400346178c2e001a3bac2a70ee910de2ca8436904710b44114785855e1e123fdc4d10ff51f5e12b87d6910b0bd445642238446221245bc47b097122d62ce8349098522ce1da88b1819a0f72457c63b07b30f6403547f9800e1fe431b48ad8b3617ba451c249048e066c3064899877215c2446c0af11191826304800690eb10742dc421b883a214a046c08d0435218e20e85bc8983130414d46b5893a1a162b682668caf107444c885a8c17048415e44018a721432097c3750a621a1436186b4825b0fec1d4846e8257195c35c86428047008c37a812b0fbe1ff2095c12b05be21d436380af04ae229409686db0c02104c3638405033a1bf40c980af0b5e10bc1be838f072612b442386f90b42182c1e785a7076615842dc84fb0bf213c4272870308020d342ec843107d104b6151831702a605dc0b3886300e504ae095841305be228c36380af080a064c12b880d025a04bc08f81210576085c039800b011620ac015412b85be0c74095880c91470b7c0b982a5063522562d080e7052921d60b982a505be0c5a425c0e307d520f629b85e6902316942dc47c78d8a067436a468d815e09922f6c0af11011016057885282170edc2b840238dea008c300817b02161bdc3798589082609740a887030b4a222c2dc850f0d1a08a43fe879905c6047c36d831b057a138c15985770afa03b420286f907ee17b2346c601063a0b2c17085db075e212a0a8c1511145186605787768c17214c1e7819b032a0ee41db876e880b16241da883b108e0ca4054826103da079c01e835503760f7c069860b00d5038640d83cc8047042c20986f300461bec37986c7015e0f4c191877303261bdc40886fd10b6159c2dc850f095a13cc34686da80471bd401180e102a30b9411b85f90ffa047c15f82bd0aee22142f340e18dea0b940b985f90639008e37d84130dee162437a87030b4a16e444a86f9004616bc0b986fb082608ec3fe86db05c6047c070868d02a2028c20288750261008e37d84130e061bd40b986f710221bf41228589107a1b6c37b84e308261bec2c488950b4a16e428785af0dea05cc07688110dfa091434680a30152186401187c711571bfc454c48909ca12923e3c7c70f01008e1c7833b004610bc2048130912b0ed441d843510291a36271850f10221bf42c4877310b60f4c0c9819b032a15ac1dc83b706460c9400384ad0c2e139433886ff0d1a06fc25c84fb06e920f6157831705960b84279828300a606d40fe481d8bf214ec2a943f187e201aa30cc0a90162065413080070b7a224c30b85a90b4e0c9430c47c785b20b5c3e3481588c20d4c1ed481189ba20723f3c1b703211f6629484cc8f8f06fc143881103ce00f406b82310c761ae432b463f80d605841f8c6210d8218fa085c10b0de90fae1f5857507e11e0e2ce834907e1189e27384a487b31ae431343ab87b212ea085c41302161bcc36380af0ee6064c1e783d30ace0c8c2dc850f09321bf427884ac85df160c41e410b85de0eac02a804f05c21f1c08587830ff90e560ce86fc821716bc02787c7114a10bc1ca8173062e042c281c7d90261101e44a83d2875716bc0b982ef06a2104c1d586f30df61b6c2c48245080e1be41da88150a060f3c3fe82370146047c0988395085e0de43f344078b1209142d783f9080e1bfc0df82870186218408a4503876a205418e85f90e061694281481585960b9440a8702880f13ac20348a7848a1e02281c5b90ae213f428148a588120af23c5c5870b121c6a1d5c5af02e603b411d84f7055e07f40da8321062e17e416583ab0de6112e122828285df0bbc38186f3048a160c2d283a90c020d44209817b0f1616e427c85030df20fd423a8431089617743fe82cb0639)) (q (ReplayFast.packedGroup 6 0x16543c084bb097a15ac2eb83da911f0ddc4474a1d84a609ba50dc0ad127d286605388c4942f10ac2e444f589ea12da50ac559071a154a4e6c4f11399284e26e8a11864e277a28dc51b0b99283e2ee82150bb1283603586ba847f0c8418d823f0fa124ae25584a7071e24aa505c519094d282609182bc940f141c15d4a0582ee017409b4a038bfe1724500c5c70a46109c4ffc51b06f527f61ec863b01b102ae16180aa93f300fc07d49f78336065430649f3898e1ec44ee81d487e30fc40b149f18f221e02208c123082127362bc84a4937f00e44df479d8b1a27da3afc5950ebd151e2ca854682ff16443ce408b8546022a0a4c2a302910146028817e844f139c11348398b5225a2269c4d31071263e2fc89f092f716644e648378b4220da421c4891085189e244862690131484404483f8b4220fa4bac5a113f122a628f88a89173123445c48d787f625d244ac039006a26e2353c0c302a6045a352c47b09a6235a22bc0bf034a09c2205c39b08cd0cae19581a1093d0de631586a50881053e20e82c30bd904960a7840b08ad0026092825b00120de4353822184420b023cec98f07bd132616f8257052508e62d0809c811713bc2cf81d106921e7426482390466022a3cec1d109de22543ce44f5886a10cc4bd405189ea014244ac57b0ae6074427789f28fff13d43ff408b8af60b9c44a807280b7022c02d81fa93f7095c0e782f1052527e61e080e507e50e861d0815f08cd2136269847b109927de21a87c50ace0f6a4fac7ef07e527a62d285d883f30bd42f340e984b203a200ec1f9003a07f24a5c94b07bd027604e89e893e70a4c0fe805705cd052612b82df052a0a4c0e789f3047201cc0a4880c8b17162c169852f0bb506a60d481fe93e7059c18b4221844208124f8c2ed0a7e179a4f7c58f123a188c4f6c4390bb927ae0ae882893d30524074433d888e17a200dc1170036046a00fc01f06791a162708684811707e404581fa907f096441f49e78352002a14cc25305790a4614c829089971674277834909951e6e12a82ab0f35279642b85b893c7067412480a504cd27862d385110b75277e1e8856b0935251e23e894693bb165c2a282ed0bcd276e40f829a8f770a9c3dd49d980f219ba4ebc20d041212e24eac1d10b3e0a9c14949d38be21ee62cb87b893a315b43bf49cf83321832341c5f10b91148e21685230b95059e0bb81668a6b14d424684c482cf059c03942278912206411388b4828f0bac2cd831b0632051c341488989ca22224e6c4490bee17924e5c53b0b2e17940a785e6939301ec03b8464938f0d041ed49c5864e1fa24e1c24504c51ece20e87b310b52706122884e937f056c07d460f837606dc30744a9832612a24dec15d1377107423149b992e6188a4dbc56f07bd26d628881970edd26ce05380ad0c1126c61bf8792935f0b442c7844a83bb0914185828303ba098a4d6c22d02be0c42055c26904c602ac35c49ab8c46185430486b9014a09920a3c1470bd11a161938684935306d425f49a785a60b543c948a384d2228c13249a5815e216a4d1c09501a926862b285b8933f15e42b98836933b064c139499b87d60fbc439857d029e22524c4c9890949264e2d5899293330ed41ed49978f220a0a4cac09b01a9264e2d687929323245c311498f8ad612da2a3c0cd109e15bc1ee421d8ab6154410e8546931b078407e498b867e0f8246cc415083623624c4c0290675261e1a084b68cf30cc430b8678930b05741874685815e1a124c1c51f0b8d1f0627987c09303055c186497f843e08124bec1a104cd182e12d860a92ef163c4bb4803847a200a4bbc24505a20a123e7c2570f9d1a160ce868512ed25ee1a189798cfa1a1a4bbc19d093d25d61d4836c8197032c063860e92e7092c1268608907b17dc17a859b107925c62d2896f85a2163c2ee496d8b1a10d42ec496b87a6238c1928792844f089c0ea4969883216f24b3c1ab12c12596137827504aa258e0d5800a92c322fc005495f8a0215c24aec41d076a163421a885b07ba03bc231495b8d72237418549598e6e0d243a0495787720f424aac1390282118a4a9c213041a079a4a8c20d025d253e23e849a929b12042b8494b8ad612ea4a4c5370bc9251e343847f0c1924c62248930928b107444549438c1a198c162494184560b4c185493f865e067c419493d832a1822359c51506ea1aca49dc3b7079914b629685da927308b40ac8310926f06242b840b98172002a49ac82901fa0f4c01a8330923711fc48d49338912139c253493187ea11c2242c4850ae122ee14188bb050924be0ac8614925b0d0c25d492b89e20cea494c1ed030a07aa493c21303d507360e681ea8b8b147c2e24925874e11ca491c5870fd9248628f86fc923f0574188491d85b20b5c311491b832e127248cc13f01ed245e33082c8920b00e4482469991fa1a6248ac1e7002207aa489c0b912230304005490f83da03d4187490d841a176a485c03f03d1242620a8462920f09cc13a8251056924160ac80fc920700d407e490186621e8247fc38707a523f61e7838507a11a66309869908451a56478862107b21a54350843f076a1e841e78385084523ee00c86498c12192247cc8f1087d23de2ff85f10e6523d634e843e91e705540a080f691e30edc20183ce91df10d406c47f9876a0ee43fc80d891db) (q (ReplayFast.packedGroup 6 0x15f417a84c082db161c2b1874705861dfc2c382c314fe16142b0819315262884499414787ce023c53f85f30b021f1c22485e50a82151444d816d08e1023e2c4888d011e1c7451487ca811f22343e3808f07ce076c53f858714da051c459874b033a1334193873712b220fa0a3c8790bf6051a446c589103e1bca43cca7f069220fe4cf8878903f2a1c53f408f8aba023c395883f103e218c398481f811e207a41fca6d103f160c47b89828f9717ec39147bd8b121bca047c7c709121f2c047881f0f7a1d3a40fc4910ac6098c2fd881e811f023c53f481f832629a442147cb8f9629b2403c0bb008e1fde0b881148f970b0c2488a7f14d2292a3e3c5870df11ef627289f2811f14ec2f8851f011d0f9e0ed803307ce1dd63e380330b121b2c53f856304c62a1c02843e783b6097415b83e68da300f41b143e78066162436585870da229fc2c0853b11120f9c273446d8912147c45488430052002c3c7846c8eb30a9c0e882908ea327dc192868682d705f40b5807281d3067407443b1889e1792047c48909ca22a445a85510aa61ef404783b08e8305c403945fb8aba218a2fac551011e154a2b0c2c30ac6098a2afc0bb00150bee17d877489c3158c1328263002a02a449e44cd8abe127a264c05500e50bbe0a386ec8037013400d8119011a00940fb40e98abe03a20a3c55f0ea61cf40ce80e9864e138424f40518f961b32019c58100a2051c2c2858905de17ec0198a730e4211242664033828e01441778589006603b42c080e90bf6112426686f281d317ec2c080e90f150bbe0a380330b020bbc264875881d3074417582a3099a0a44149844d01d1133617585e888a713343fb84c4828f22340a384530b1228a2229c14705de01440a4c5f3142d051e53680510066160c07687030be6201c40f4051806616042c285890ea201440a48720811717d40a340518ea216242c3803301da114c3a0871d03a20a8c41f808b0e6e014453e44538ea2162401985610b02132422989a50e45114e2c0803314fe1d4426482e50bea27743c585810bd2114c17e807302ee0c723a8c6fb0b0a1d4437f48b985ea29fa3a8c5890ea21bca44dc427085a0dea3a8ca7f01da00cc40f88b90066158444d872714be1d44396489b815e00cc0e88a7f0b02057444d48b98066074453f84ef0692132c45c8545040a1aba541c51d095529ce2c285870e8927ce2ae856304c629cc2dd401d83a200743c744c983a213221f3c3e71109207e2c38585103d276e17a82570535226e17a825713b5207e2c0878b0e8a074417a8257057a027414d475189d22a0a236c3c10afd00ce2368a7f05ca11b40198a7f0b0e17ec3d686f880671bec01980af0ac2216a019c033015e158c53a8266806729fc2c4846d0fb600cc3a88722806717d401985c907261474213837a8fb7161437f47b189c6137c39c47518bf214ec3d846858bf20d2429d84eb13e511b62b1846d0dc202bc546846d103e29fc2c386e50b121b7c37684a98be6201a236c81f14fe03b412e82b708da02bc25487270b121c5c2c088210186139e12b87da8953161c39483f50b0211242c2872f06920fa42bc80af11361cb427384a888db158c23682c30d1911b640f85870b0a29fc2c085f708da1a142248a850bca14ec3a84a858b0a161c34285f713062a543ab480785ea1eb2342ca930d0911b653f881f0bee16242c2880708920fd423687230eae13ac1a487830a762a143dc446d903e0fd453f8449075210ac23648078bee161c2c285810e8e1d14275853b0752201c2f28a91088e231a54ac53b12f51dfe3bf874295270d2c4448744952314ec2758550903f207c37d4a8d8586099240fc6f50b1229fc076825d056e16040ae8a8d0dbe02bc12b881f0fb52a365468563151f1f243464a8d951a02bc44d86fc951b15845448a8b8826227a544c49114c921e62758878950f0bd44e94a85851a131a541c48909512a0629f8072828f051c3d84a7f8b061c0a53ec56114be1d2a539c19314e529ee0da82cb052129e629d84c494ef29e42c98a7694f31c842ca874494ef164438d4a75872a1b6a539c50f094d28862878a2094b7296c1a34a718eae0b0c3974a2994521c8a537c7ef07d929b63e486f490e321c43ad49e7914a0dea02dc0af10690146274848913ce014402d489b8ac6226a535c425077e1042342c7350d0a1d0a3a8c7510d0a1cea534c9210e010e06231838108c9299e31c80d894cb24842e54a6387820a2a530c257052d12a62b08563015e209413383230951297e1938824904f168412b882694bb06d4061829094b7185c34044c98546132252cc29f04db069c1364239852608e41484a57854a29560b983168d2b26cc34a4a5381520992528c9f70d0d293e06183e0948b09445224a4d8bfa171a525c5f10b8d292621a87c50f22159413383cb093d291e0c98866917b22f4266428b8242182c14580a0944f08a45134a45854209ba521c15f0c5529060df8280947f028c4334a3d84a60a843ae4a3b87ae12ea3e7c0e30f9d28e604a8286946f27ec0394a35815e1b52144c0bd04e90a061448563050128ce114830a94630b0c4a24a2f8ada157c1414a2d81521822472c8e511b928ae04a860e94530b0c38b4a2785960c2a512c2c30fe9288e3a8871110aa1c821c9c5c707261722510c55d0b75287e26d81bf0682) (ReplayFast.packedGroup 6 0x1bbc218843308720fcc4ba86230766002c317885b079a00340598325012e25343c946ef90fa0c14231440982221024377875b8a06251437645638c7217ea204c1110812158a3a8c1270e9318dc2fd45638e7e21c43ad874910c6107444085690b4e16a441d85630b811cfe518870088130fe4088840910e21d6c39f8863083a22042b485a70b52224c054875104c51026204811182221bd23aec96d096615c2088c6fb0e06044407180c30e6e1be2088c1110df501de03b83f082231c0c12b81108a970ed421a87c50bbe16ac2d6852f0a961d2e1878381051608ac1a0812e8a97055c0af81ad93260f6447e863b1345044636d87dd02220ff41a8801d035a0bac0eb84c905220b2c37c8861086a1f1408985ab0b5a054c14542eb85e20a4410f82ba85170c3c1c08465045a236a0d6c111021e043400e87dd07fa09dc07681ad057a182c15d812305160aec15e81230c1612a410182ea8953002c254837a85d70aec1028a070b96104c37c829585aa10d4423892308c6268c0af863911b90a2e37882950406148c1bd41ad8fba0b2c17881ad05161bc414ac6f90dfe002c21a879d076a13642ef84b500e6017435f81370452104c185880503cd06b637883b30af21be437f843509b2248c2ee85df07b6159429784b5035a089437e83951492127c19681e903ce255403c8992844b147c27884a6835b06bc0d683350a3e2732088c257022200742d08297044a0a52088c257021a00741fc8111021e0baa19bc42702650bae1a680e90b421f743aa82f10e96002c1a6807305d60174098802b0fde048c15c833707e60dec2bc851d094e152c2e3474b8e9606b23aac29b0576087c0eb474b804200a409881370fde048c15c842d07e60dec2bc81af0a3a171c252854b8a96143239bc43512451b9e128875c803b28f400e45438e5210d40e8859f0a85007600e86f482db030c491401d8df605b400e8715054e07442cf85450e1610d42a1c4530ace150c530401d82da1b9c39b801d07f9114e21a81d10b3e1f142ec82cb0a520a4c2bd84528e6f0a9c0e8859f00b213bc3dd81fd032608a4131830b048620b200ec2a703a2167c0718759052e0b2c185822909da0072373c70302da1514257827701da0ff41a884e08a8b0a9c0e8859f01c629820b6c6f502da1bea236c0b10c1905b6257827701da05b41a883f90a8a1c5436e870b086a0ed42b08923068a19ec340867d0c7a1b14367815702be11b44a088d28d9f118c1c08415024d1b162d5896d0f8a140416a89950ae1158e054838714a2098a2a2c16d0a8a1c0c31683f906a212bc13b80ed0ac61b9421a856112460d143db85fa8c5b0b544c045fb9346035404d82648ac725041fc8351095e17ec188830d045a0b542b145fb92820d440ab815f0ac7234c37c8561886a26622a2c16d0e0603b413b84af06a20fe42704541886a1f143ce883b08c216ac2d6834506fe25e2270c6f9086a0ed449183db068a19ec340867d0c7a11b42318381082a049c2d5896d0f8a140416a857104920352236c3b502ae0c144d187c511c623f42d58686885f105c20f84fb025d0ce630a88dd04560c3a0e9c43507421184231839d0612055c18287c50f3a177c4c98357124d05b61fe816d0e2a1bbc39f84e3099a1d540e988710eb6218c20e88930b82169c2d483250d65074e2cf846c82db21840e9810f02220ce40b6440987162514380438b8f921bc20b6c59f02da0ff4071825709c22514389800b05de003403a805d026e04c4204842f071e0e2c0158091032608a44ad82628a071b7416186ec89c329b437844a9885a018409b433983a6043c1fe80e309520ce400544cd833a0c9c24f80e1119e130623e847f11b1038619380e1105d0ce612b82ef00ba04dc2098427085a0dec2468339005222a40d744a984ae298a1f3c15708c5074e1fe80e304ae074a1d8c6050c590cee454851f067600a442141d38b3e051c14b82950226074c1798073008e020c28143a5941e04bc2ec4147820e051a0b6c25701b60484050816d10ed0ce62cf857f05de0ecc023805d11d20f32175c17105d50bbe12c87dd00e50bae023805d026e00ac216833884b3167c0e982f1053505b6087814782e21eaa074c3c101ca02843f78974811f09641e080e514de0282019c7db14fe00cc54a87c68067162401986f280a3048405040338f8e29fc019808f03a2014417582a30522038c3634051811e1f1c02880e311721d62028c147006601440a3803301d21b5a047c7c7028e023c01985810d8a1bb4373816d0dc20a943e7416d858617ea0a3c81f0b12160453f878b011e1b7c29d84ed0be2272c4018a15076227fc2a9408f8f7a051c2c3808f054a1be42c087ce81d317ec369408b854a022a047ca7f0b12161c2c280330aba158c04787c701d2116c1fb83f50d961b3c27184a900a20e9436b40e98f8e023c0ed83e702da133407484c107f217ec17744cd82da0f9c2c484cd0f961c721d2c26509c216ec2de867b0d220e241e5834706be1fac1d244cd811e1f1c53f853b11120f9444240e980661b4c3a583f901d21cda260c1db00661dd21f3ca6d02db1f1c047814707f205b42c4881f0e3e03a438c416d94fe12444908a4a828f00cc363408f94fe16242c3858107ce023c0a3872909821c5a0a3c08f028e29fc54a816c89831124071879f07d6)))) (q (q (ReplayFast.packedGroup 6 0x6c04480ff0e4e0fe439440ff81da03fc1fc871b0dca044626c82d1017503fe38c86e305a21e1c05d408980360ac4084810d06a20ff407f82530056040c044872c8207258c13940ff803603b400e86db09b61bcc05dc1bf0f0229043b0824d0f2214bc21c80d70c6e18ec4b9808f87b208b448a4089864e26743d7405180160f044fa80a080570f04028401d85a21bca00dc7030056040c37d802b054e02ec047802b003a02242a282a70d7e006c06180fe803707442cf82a70eb20a5c00d878e8113023c044802b054e0074088805300b206cc06187d700e605960b28861022d044604780890d7e10d40b6811083671afc21a8737010605c4384411180560a9c00e811082e328c439e411190c20462044c089005502ee05d85450a8502ee015801d0e5e0224394843502220a9c21a80830e4e016408d817102ca1dfc16580ba8113007404440ff886a0f742b3845281130a9c04480b50365023e047802b078610d449180c301fe0bba1e1c5a10df103fe0298577054e1f7403987d705e2036c07f810509510bbe01582a7003a046c0b885770fc1023e015801d054e095c4fd87dd00e6014c0b8808f0abe04720d9c2a70abe0222047c0db016a0462041c4d70682293c0d9402b80561bea02ac13f07b9011e4e481ea8057095c047802b0e5e00740238729086a248c06182ef100e1f4c0b889230186045402a80830e4e04dc20983ec808f21840234261881e0f0a047c861148a023c01586dd07d61b9421a82610dda140c2d28a25111610bc4f44261811e0fac37286dd04ae10d401586eb003a09dc0768561076a1fb406187dd04b209843718345099219ec34081150c7a054c1c64261886a1fb41f684130836105454486e9064e13743d080a90162251c24f819904c21824316874887db0ed440a883a87d70074023438d8d8a1b3a047ca45011e0e3439f81ff0e250eb638a8710871b00ac378843504ee03b43f6838d0c5a25042fd863b135a0f621c6c3d509c2138c0e984cd05d7104c5324125824a0af2047c01d011d06b64e8849e811f1be4023c2570fba1684071808f035a09640398171022a011c005402b8df6218401540898b42038c4cd838d02320eb41a6402b85d600740158257071a1ca421a8257071a1ca4044892285d72184015801d05d6095c1378257071a1c2c21a87ed0113030c08b816501110eb6027878e85d7007401583ac8113095c08c811705d6022403943ad84ae0e341d686e50fba10d42b089230682030c371811905d613221d6c257071a09dc07681290df10e362d080e30232045c04487aa86db02042324367845a0c420d6c5a1075a06b431742f38e260e2c4a2402b90c200aa14ac5690ace099c1e78a75051f104c544402b80561bd20d6c2f305e201cc26487f6805700ac15086f104ee03b436d81298ac210d449183b50a960b5416982950252106c20a828f139206b43a08792851f105420d84d9068210d40f681eb033a066c25a85d90b562354343863d0cee268c48041af8f3e1192094c2d5045a0c0c2b188dc80571be401582a10de1042e2198908805700741b3828f003a12bc1d6802b009e1684047800a805706bc00e84af075a168404780e3022a05c400582570056003453a81290dd21344085412989b2042c37e402b866a00ac0948144835f007425783ad0b42023c0d7804f001506be25783ad0b42023c07182a1022a054c00585a100520db41cd846508620fb42bc83bf035e12941c6851906f50a3e25780e30b420cfc1474367803a12bc1d685a101c60fac1b3828e87d7007425783ad0b42023c071811502ca002c2d08873067e133c00683eb092229d4085c47b14621fec25b87af0a560cb428b86b10d5a1ae430385ad02150fae27886fc875b038c2d0834d051f20dc43983eb0afa01c409281d783ae0a6a00ec01d0e05025e43080e3012d07fe21a872a812f0a9c0a387d7051e0bcc039401d8df6007404b8103854e1b9a074c4350df1007604b801d020603a421884350e52168407183f9069a07fa074c10301d2030c07189230e5106ce1ed85670ad6177453d84ba81d3040c04b82a701d20ff402c80bb05961e2a05dc059054e177c43e85290e621f5c27b80bb0fbe200c03981b3075a147c2aa40bb809a02ec0a3811302ca01ca074c01d07f20d3404b82a704ae1f5c41382f300e6051c07487d28e8314ac4b6442f941e10ba147c2a7028e1f7c3bf414780a605c408941038206051c1fc86bf086a05b414746bf8e1628c43a3428f812e016415387d710c2044c0b2874083ff0fcc4ba857d001603a605d80e88207025c15381470eea036c06f81070d7e0a3c2bb810303fe01cc254c2bd0576048c10184a88e6f1cdc3a246bf854e28dc0ffc05909ee200c35f81ff0042002a3cfc081061d1e2e3ef860b0efe05c42af81128eeb025c153814700b21dd404b82a702e205943eb80728eff1f34148477590c2044a0a3c01d028e025a3aac5650ba212e20a3c86107fa0d3412b80e981c61684153814701d2044c026800a812f28f404b472b928a107437747158eae29c44a2462f84ae1d52088c0c30fd9025e08880970e0e1ccc395873114da251204bc0970df51026185830d045a0fc204bc111003a09dc07684090e2a1c4c04b870b102e107414a40978e221c4c2d2858b01da168407183f9069a1c244a2841d0742) (ReplayFast.packedGroup 6 0x177c2328213096a089e298812f0d7a0e7c31541dd919a119a0e9c0a9118905c61228571135e07144c9416d837e22da094c19d10aa02a405883cb0233251c24f405180a21bd2074c0810ec9014605a82d10036014407486e5086a0a5c094896f0dd613242b4835107da177c141834b082614a40da85c90b96153426340e980a202d4076811901d20b4443e89f10f221d1c46181708233014405a80ed02da03a416885dd13e21e442ef85650ace16ac2d68283037605c43a184df017604641f141718bbe17742d685ab075a04641f6416d81d2043a028c0510db504462d585d109e9043e16885dd0f22177c2b385ab0b5a0a0c54482130826118423183cd06fe0a2c43740bb833e114a021c1eb122a010a028c0b5017601442668111021d05961a481650f05044616880ed07aa044437f8349024a05960618516821f02f4129827303260b4417740e184a6040a05dc0b505a2006c05d80e10dca1b7421a8297099225bc2d585ad08960fb42ef82130231038605d80b500360ac402880e10d7e218421a89230d4e0faa070c0b505a202ec076817102ca1ec408780e10e161c3c2a084350f8a05b420740e185a2229c22580e103761d0c21a84370a060faa0b8c2d101da0d441af83ad02221d120b2c2d102ca1c2c3848435051e0e320b2c2d103ba229c22581bb07561e1c3a2873b086a1f140e985df0b5616b408cc41b025d02ee12d875b04b602d400d82b1017603b41ea811105a2014400d8171023216741a485170186059443941718f62043c113871302e21c3a113ca3101c21d4a05dc0ed07aa044405d873f044e1c4205dc3d505a203b405d859d0e7e122438484e3064902ee16887870175096e36d80b506da0f5400d82b105a20144076811104b604642ce83490a2e030c3c187a5086215e43c885df0fb20a0a28bc59d05020a140da85690f22176c2188529117904963c187a50fde15f409241198e22288c4bb802b0146030c005804f0231096e05a836d0a2d043e16887090e720774225819d10aa043c05480b1045a0c24307843904b5145e168851686db03b41ea811100360db426dc2270dfd0db61ea811109b60db42168a8889b70eac39d436d87aa0b44271833b06d9133605e82530056040a05ac01b0de500ae05a802a87d710d4168896f0ace16ac2d683db0e96177a1c6c5dd13e21e442ef84610b5616b4141839d07d50a2e0ab8a4284b70b444b785ab0b5a0a2a094c6df0dca1bb421a897080a3014437d40ff8f5e136a028c6db00a21bd2015c25b00550146028801b01fe0b4409484c10e0904a600d82d105a60b5407684cd06a20fe438d8435076a04a41c644cd85a228c439182d305aa1c6427184cd0e3e2a24209889b085a0e8427c88dd0c4625ac05480b113ee1ae4516833b04c61c8418181b903cd03fe02884c101fd00ae06e802a898302f450e4171883a150207fc6f501fe13040b8450382be12a2260c3f906bf0d4425784c90df105c607f85030f62138c38483ab02e10c9624887090e26169443a887d0bb610cc29484fb0d660e7419284e510820d7a070c19d064e215407084c1093d140e00d80ff0de60ff428182f3146205c435480c3099a21843a98a6909ca1f0c42180290016150e12d802a8a07006c37985030a2f145c3784541864e038441783cd032e067c1dc86110c6602ca28bca7505dd140e07f83ab8a460cea07fc01b01da0eac1a883f9075a03fa22fc37f07990eb60b684c881ff03fc3a243ab8f0e006c37983fd07aa0eaa05dc0bb07590eae076836d81761bfa000c3a112aa188c30a845f0c72000406b405180a21bea19bc123066d04260df84d913e2290451783aa811f0b440df878113e229043b0824b049a050429780d70c6e18ec047860880a3014437a408980fa0db2028c089095e006c08486df05a201441ea84c906a20ff2028c01b0562094c08486e507f21b8c00d82b10dbe02240868051095e0b4437484dd133a136a270c3cd0d0e00541dc86310165136e19384a301c2127c1c484150aca11f423f8a2f0d0e176c109864b0391014600d808900a20ac2084c089095e03b408483d5086a0ff41a884db05a20b5416983b5071b1fb42b0834511a619ec340815f0c7a0e3226dc10907aa0ff426d808887c70f8c1e744db86a212bc264c5610f8a0d142d585ad0a8219ec20d81268213006c15882530112006c1588051021112a64b785df0b562302084c1090df1114e197849e821f137c18781e703da055c0af81bb0c2a187c021800f127d0426084810f021a0fe4229802b0015117e304897307720a1404a83ce85df1ec437e86f7085e0bbc24f856512dd114e13981930f62008409b84130dfa038437b442f8dfa0c9c37b43e38f22118c141828502ae057c5154051821a09cc0d586f9021204342ce848900a20f8c2bf40518b3a0142177c43908660c9c24f80e10aca11f420d845f0bb6049c1878953045a188a044c01b01120f5421a83fd06a20bbc375872f0e420b444b78541081f15a42d585ad0836177c14183eb837604ba177c089086a006c158810d05de1c5c37081bf09b20ed44f887ed059609ec129860b02061cb423d83c38ae2174c25c42ef8036022407682ee852f10d436f82d1052d0bbe21a801d02da1b7c14bc96f0ad20a0c2b081b3896a177a0b6c4350f8a1e743c885670f02152c1ee40898dfe)) (q (ReplayFast.packedGroup 6 0xb4418882c902ae198c33486770c7206cc07b80fd11aa00ec4e4802f086a036404d83b90ae20f4423e83308367104c20d8415025302b405383cb1512096a01ac3d90eca19941648310800b0a54209810f000a08b401c81ed09be2992002c10f02ba004414a85af016a0b5416983d90cca0b24188862b0366237431c8677082a106c168829701ee03f43c988290252078c01a8465000a10d423e883301b20f1404d8570852f043c0ae8011052a16bc05a82d505a60f6433282c9062218ac0d988dd0c72105420d841305a202b405383cb052e119421a80d901f6078c54481190df90a5e1e3862b0d26188c20a841b08ba0e8c09485d909c607a43c989b30a02062c2b84295821e02d42d7801102ba118c21a846714320b54168829500f6020407d83110c6a036214ac15d08c610d42338a1905a60b5416888dd07b201ac31186390cca194406c82c9106a03ec18889b30eca04a40ef837106fe08041e6856f0ad60642094c62b0d261d9401f83a281ff0574233812501fe0c3c18681290bb608344c841298ace117c0d740b5825202d4087815d00220c340ae830f08262a2420a841b03b6055c2ee85db087208343b287f301fa02b405383cb04b7172c37e850f128e128212ac6630cca18e4306861301b2092c24241578b5e06ba05ac10f025209540ed80ff02ba119c092810b02ae0dfc05a83cc84ab043c0ae81290022119c1ce83a1024a076c2d7830d061e07060d7890d0ec904a609486da835f16ac2d682c90cd221ba0abc3a30d221a3c09386210b5614b2094c10f02ba16bc008877b061e08ac11681290836055c0d78439132106be2d784650746245c34841578022043c094877b02ae117401f84e313d60f2c1b241578b5e0b2433481b30bb904a60ae81250b5e0c344c280ff04562642074c2110971004600886f4818b272407d400591da001406c84350f420e041984045865a0f4a008c0110002031402286d30e9e02bc13285a50bda15bc1238249083210841348825144a006424c86b90c0a1a1c32284fb0346176c49c88dc808b03a4057804508362142074ca310dad03160088a6c816b159c02d40658492294a02dc0e90bb5004600886fa808b0574432877b0d1a203c02d831105a207840328156802304a405a804505a226bc4bb810f02ba2194057830f0fe61dcc1048011030a0312022c4131512105420d810f008a1bf20abc56f048e092441280130c12181431b867306620d6c1aa84650ac2237a022c15d015e016c432806502ae099c0cc81af05aa1fe44128045092a27242ea8570835f02bc133819902ae057402d88650fe601142b389ed0ff1011652f8825008a125430e8571022316ac09340658ade091c1248a5f104a0cbc304861d0c6e011403288ef1391043e00086c6816b04a4000812503820b444d7897701fe04440ae81d3021e06bc05a4111824a044205ac2450daa055c05a41c18252049400081af0d8e1bf40ae886500b6101444f801103321fe20d7ca89085a109c36386db06f6101424581930f8104a600081c1035e104c12a89af036e06ec2098a890836105412d84df0251096e36a8a3502ba219401a88c884ab1b2c0ae8865015e00e401a8a890e3e067412a8266835f04940d782d1135e03fc0dd86150d8e071650c89f70809070613b81c10389095635c833911ba10e43c841c188262a2400081db0d8e29d437e80af0836105414a826709be278c46581c1048e286c30b86b910de237427d85da838b00040d741c189be067435a84a3093a005c0548946835f1b1c202819b032a016c44f81250ff1063627e85ba82bf00f430740018e06000437d40b784aa02dc1384139831a15c2028c48b1505006e09c83f080030004028801b0dea1bcc0af810f0df1057e39f82f302be02f413a82f3034a05c6015800a82bf0ab417940018dea00040848050800300043784111861e0444233410f85a210d40878996824b10e41f340e9861e119c10680e88223082407440b5838a035c0e088ae800302d44d780010df2043e168843504b60a5c21b85610bbe057c1a08213095103fe0af830f0102119a000c3d5016a25dc06182d1135e0914000805103b603b407f8351021e1bf409286ff09a211ec0e18157038a02a41dc80cf11fa05c42b8815f022206ba0abc0b112f9043e1ea89af036a25dc40c86ff1306070c54485c30826109c21681d306f607143ff80b1105503fe16889af12ee043c37e842f0dee137414580ff0342055a14bc2d1086a13242b085df0f2212d414140018002014408486f084db0ab4136428b8152255a0e2c6170c22182431d80d700d201944aa89ef036716ac46a415785a206cc03480650872055c4aa896f061e16ac117865911a906ce06b86370c7618e4304867f0382070c1a386150fe621a2000c0b500a203b437a82d1135e06cc1fc86f70dea0b444d781b307aa06d44bb81db021e1bf421780ff0332000414586ff077e109c20885cb0b920f942768549098d043e37b86f5135e25dc0878a890872104c21681d30742035c31d83d9038a0a3e19d86fe83670ff437c8351086a15840d984c885170f540da86f500021bfc2ce852309da14d41bd4001838a134c436800081ff137407f4109855a094c1378457016e002a047c2d109b20424047405180a21bea12dc43505a225bc2b485670b5616b4141843707b6) (q (ReplayFast.packedGroup 6 0xa9c0d984910b06222c20c84210fea0ce437b86ff0d6613f420440838596160c3918257054e209c12f81b30e8e1cf40418756811f147c526406983fe116c2c1812a80cf0ea427b855480b71bf40ff838d01aa058c03386c703fe1c04047805b09ba1bdc36d82c301fd016e04782c30b4a160c22d85db00b601a437b86db01ff1bc415681c080b716942c1810f058611ec295805b0db61bdc1fd84f700b2072c46b833f064612ec3d781b5032607ec15686f080b70c9c26986a5065616dc02d408f8e02116c07f406783fe1b1c1c686f30e02116c2c184df011e01a437b85a50bb621f408783fb0862116c37f817502ca04b437c84250852019c27c837a80d3160c2d285db021e21f419387f10656160c2ed806700d10cae20c893a80cf10ec21e861312a204bc3218067061d023e2c1808e84ab104c2084069865601a40974163891e058a117c9ff0b8d058e06a81ff08b6058c3a984a108f9058e06a81ff08b611f412a87010b061694161812b8bb60c2c186820d00fa23ac117812b02c5095638084df05860954445447d81aa07fc22d847d0e260e2c07f44a1858603fe2d2858304b603fa06ac0d5091f0e340ff44858a36173450488c681ab03540ffc5830009035637e84850716121406a86c705a21bcc38082cb04ae07fc378848f09be1b6a247c2cb04ae07fc2d2845b0b76144c288888b0832123a12ac19d04aa06b2247c2d305aa1e4c36d8a75045a0cd212fc25703fd071e1688199947a1bca06ac6fd090a0e2c16886f3090a1b1c38085830596123c16982d505a216944f087f51116043c20c86f100ca06641da81c704be049c33d8637068a03541ef425f876a0c9c41880b1128e15c412f849e838f160c1da806508f615c4123886f068e185c05880bb038d06662c185a508b60664195c12711ea0e920d6c19d0359066624784af03321cd42d0882701c618ba0ccc47b0d4a0cac0ce81990d45123e12b84d109be137439d89d50dc5121616886f308fb28f4363445f88421aca22ec4350a8d115e051890688a7141c160444b84ae2962207c2c90ae1029616180a481570334207401180660042052c0ab13ee0294451440f936e213a1ddc3bb07b90fae2458a0a866b0b4c16a83eb062107fe1fd82a700b2209c0d981fe809f13c4027833511ad102e06f87d488130b2c1a0889102fe030c2eb89a905210fc61a0817f0bae12da0afc2d311c900de01b815e87db27dc1314271817e06ac13843eb80ee07b21f3c51309350f962cf81d105350f8e14f81b2878b142c24743ad912203ec01f803911a5098604f826081cb03942a143ab92461be20b6c59302d90bee2cd82fa873f17fc4c1402f8b4a00ba0b2c58f02c90e362fe8a16870315743aa416d89aa05b21bfc58d0ac10db6019886a847f17e411f417f8b2205fa1afc59110990d76019844a84b3095c12c435b8b36276a1aac59b09cd0d3e2488a6885130aac14441d5843e0752073c0e700e508760ab827483830fec10e4083810629740e043478bae13ec3a887ec81ff16942ed800508b603fc185820d0ed903fe2d2887d0bb60c2c186843d01fd0cee274889c86731b1c41386f8838f0ed413282690ada091c12484b9038e23ec1e8432591e623c43c9421d80b20872017c5ab0b5a159c01742f3821e16e420c895108fa253c24e83cb1319096e12d85dc821f10840874117817a045a05ac15501690bbe292837a859324e44a086230c4a061c0c581e8828b05e40a242b182aa24ba0e6c92903990a5e01f81ea852b006435c425b92820c3409e840884ab0f2c134421d82ea02f408e41ff869e072a033c06702c5072e27b879682ff0ed44e340838106135c1a085d702fd070604184d70682175c25e41b38b3e21220abc7630db503fe03e820d0ec902d60ac8622800b001437d409b856a09ba002c3010b9e004437880050326094c03dc91304e5016e27083d2800b173c1808004807702b44814005800200440028603013600ec3638701083a16940ae82d305aa0b440ed894510ea1bbc0ff8a190bae016c20e815680b7057423383830736042c50c850f05a60b5416886b309f213f427f805b00f60e8407e80fb015a036431b863b0cea26cc326867f06620d0c1e6856f0322072c25784b7099e087202dca1902ba0b4c16a82d111ba188431186390c961a3c06c83a301f620d41ad835d06ae26cc1e684b70ade072c0c8403b83b61b1c0ae803b02ba076c07f830d0836105402d87c50bba0c3c21c81c100f203f407d80ad014e0f1c12a82c881370004008800505e6026c05a86c6835f00fc27181ec816b02d436d41578216119c0ab85130a2201ec3438a6701f502d605a870082af10742d2810b021e1e4c094c5110b71043e28985b8816b10742d2815d0596251443a830312ba28642338383016a00e44df81e503da030c0da84d904a6007414d859f0b421d1205ac2d305aa0b4446e862b0c721a4c06c89f90745026e0008011000a180c363815d01361bb401dc5a5083a00ea04dc985045608b4114877b02ba016c2ed85dd0a5210e41ec86650592107443a850f0816155a02dc5a501fe106c0d7403b824a016a01ac251053e244c137402f8d32215a002c6fb016a0a5420984150836043c0ae82d305aa16bc0088005006a00bc03c812901f900be00885af021e057405a82d505a60a5400280350836) (ReplayFast.packedGroup 6 0x246400680050072241433787b3001a0b2c00280f7019a00a201cc00d0622035407e402f907216f42e088930b4e0e1c309400d8596003409f8143000a248c4dd80298e061bec37c80138bee1eb2006c00d0146094c002830101da0c4433782770eca076c04d400d801a0d9c36d400d84a60b2c00685850b121bcc1f186fe801b0014188807901f620e400982530052224c2e08387001900a6009825308420032009c9e10b4e16ec2de84fd078e15c413d86fd08961bca006c2cb024e19ac34e82dd019a110c4dd82bb0e061bec37c822312f500162478701001a160c002830d02aa0c2c03e85a511161fd42ed84190842083427d8792800b0b541698013000a123c0068713015e203c34687e5048e006401a89ab05620c4403c8864800b00342c187f51116108420c85a500260b4c16a800508b600a40ac802f0f260ac41ec84fd09f61a842ec88f9076a1e842b886f1006b0a544074029802600a4017c0af0de1004e247801305a60b54168800d005e0564380888b0832108437987930896278437e402f8026076c16882cb005e028c379860b053e0872009c48f00721c04006888b084210643fa85a504ba004c05380ad01ea0f1c36d830705a60ac405a868b0b0600d428a84fd0c1a15c40c5818703c9004e2c18005091e00e4380800d1116108420c87f50b4a00ec16982d504ba116c3c983d900d6278427e84fb0d42176447c83b50f4215c436d82d3056219dc024882101f2004c198404985a60ac433b82d505a203cc06382c9049e138c00183308073003401c803b92721b6a01cc00d0b0600142478311005e1c043fa888b078e0f2c21084190b4a02b405382d305aa116c3b283d90c421a84356803901f607840ef81e30232145427e84fb0bb212e41d6843e8073028c12e82cb060203b407880350dfa182c4b18906806b0b54168858309be251c207402f891e1c04014c00d111610842c187f5062203f403c82d305aa001422d802f0eca237401d882903c2077c33b89690f26278427e84ff11da0cc42f081908043015c048400d891e018c380812100f624442c1812102460014010800d06f610a409b800b02a6160c00283a700f6094c04685830b4a01a437e807b04a61b6c01a85db061e09cc26f819300520e6428787fb05e500d626f82d1060609cc0c9802903ce07b41cc80390a1e246c3fd815e803b0f2c2b884930b71003601080690dfa1694090811f00f6094c2c18005060203b427c800b001a0b2c15c85db0a52007409b8413143216e4287850d091a09cc50e86ff032606940ab86a5056a1bdc17883a9006a01ca00ec583023e0084090800500f6094c005800d02d20bc40468066801b003427c85a500f6094c0348583000a0aec101816900e604dc03a83af082628642dc801d006a1b6c4018048806b160c2d285db10fa01d400686fd021e137c071842f0932012c4a98091064a08a4487401d8b4a104c2dc8a1900d21bf4087807b003a23744d3860d065611fc24c808f006a1b6a010c1210041021e030800a80cf01ec18080ed010d008603d82530042002a031c70100f6094c03480630a1e204420984530a4e0e5c03380c10269019e2c1800500f6094c033406380f6094c07f86db00c60304046c1a504e5018e2c1807b04a600140318067817204b2031c58301fe169403d8069000a0c0405c86db0b06173c433815705320b2c2ed852900ce018c21483a7026602342aa81f512c1019e037806d02f208f417f813300ce0394209842f10761be207fc07b04a6160c00280ff018204ac096c145026104ae06082530043008413940ff80f602e403481db00f606c4433408f8b06169408784df1436038c181808f03da079c1e480390ae223740c5860c81c70cac4a3849f136a126a047c90509be286c16882d505a60c1407b808f13f9035603c8764819713741938a110b6e0f4a047c4df108e032c2db891a810f0ad450e407b8b0600141c6838a80d301a41c5808704a61b6c0d3807a810f094c07f80d504a6021c1658a09011e06ac305800a811f13c41f584ad06660dea043c58300d20354278800507521c042d285db011e14a40d5896704d61554005822902420c3c0a98133026210a4043806281ab1bdc07180d481ff148428c837b0246088450440e383b60c040768303060a06bc414819308ad035601f84e300d21c042d281db0b060c0407685db011e064c0d5896704d606bc0f4895300160ad4116830901ca00ec07d86f9076a032c0c58138811f076c18080ed1226241a041c25304da1b6a03bc989094d013e02d804f00d3023c0ff404f8e0201a406a86c7009e071c378404f85a201a402785a50d8e016c0ff888b0826106421087f500ee1bcc16585830b4a1be424880830862176427d86b2810705d407183f70816212c237834d075e096403940778dee138c2c183b500ca016c24881ff08b61acc27e857107e2091c03b822d11ba11b4451407780ca0b4c16a82d106220cd403b819b0c920732034c0690db5013e0ff86c7009e020a06ac5a50b0607fc22d825a8107160c445841310fa0c3421881530259013e02782d10d8e0664378404f8d8e07fc02d804f0b4a222c209841908421fd404181710df1020e16a82d10d8e07fc2c1834702ea1764218812c80d31c0404185a503b601a2041c1ff0d8e0b44041805b0de60b2c12f82570596))))) (q (q (q (ReplayFast.packedGroup 6 0x224200cc41b008900360478149000e01bc006809b0e260064076868d0bee090c17a80210f5a1d1a00cc7130c321c8a006c06f0032003202fc4510bd1003603e800d0e19006602f806f00320234057868d0ad2203c3f285bb0326126428788430df902362fb8007011a0ea451987a6811b001c18687090bee03b40a98a9507fe0d2c38588890e1e0c9c41d84130f4211c407784311245006604686f1015e0d442f684210d1a15a41238249101e1f942dd8019093219e2046c08d01da02441ea83ff0bee001c2f6830d0826054c2388477088e0e9c41e837a812300cc00380910e8a1cd4346830b09ae15b4123830d0fd205540ac89d7065226aa048c007061a0554003830d02b2054c18584490bee0d342cd85ed08261de423983a7014a081c07383f3077e0242052c615014a1d92046c5f7000e1c24388858509ae0c34185809d13ae02d401f80d90e161124046409d9072159423d84810b7a117c2dd408d800e0c340ac815509ae161418080ed016a188c0ed82b7011a20844d984830372012e02584b8811b030c1aa405f80de023404e805e811b01f4046409d8de6001c186815902aa054c41c830b0bee116c002861901821c2c07284291261023638686190119017e22d8007000a17dc02f834b01e60274444830d061620e40aa815901821c1438c89c50e3d027600380ed07fe29dc079809d02a603d4055870913821c62055c3b50682019c21880ab08e22a2c38240f58e22270439040f38e16186438d405f8bee017a072c44914d60246048897a81b3054c1da8591068205fc1ef8363086203bc1cd8847082611ca02ac5e50bd214fc3b3816900a9031e17a8292816b001c186830b02aa05643b2405580aa10943bc406f80de01f437d85f705ea09442cd804880df01bc0638723019a001c491884f05020c34185824b041205540ac815d0d2a02d206ac4f70ed5031e0378007000a0c34185883902aa05640ae86f301830334338828108820824361409d800e0c3204dc77b0e9d01be03785f7011f1bec03ec0070ef501be003830d02ba1bec37c805f800e0c340a98599089229ac02ac5e50a6e0dec2148924806b1be4009c7ad0df5001e00287030026017c0578007059601541ea83b500fa0574182808f04ca21443f288fd006a1a5c21184031246030c037408f80fa0c1402f80af04ca0914379407d80be02bc02a8013059603dc42380cd08261bcc12b85f1090901be357835b04ae166c3ef8a09007617bc034c5e70be6115202ac01300be02bc16580ed00aa0c1403485f30f6a1864132871b0486166c2f382bb057a142404e897f053501a61658013000a0154182815d02b2055402f80af006609942b6856f048a091c12488250cde203c00c82150422184430b863b0d02036407c808f13a61d3202ac6f90026015416585990be217a42f38431089e14dc23188c70f7d015616580130f6a1bea009c06f00be1f24009805f015e001c01983b500aa09dc12e82cb000a0c04076826510a215b41238249101e1f9447e8019006a181433686970ce60b7410a821104160c440ae84230806248c06180690eae12e40bf84970661004e13b800700be02bc00280130e9e0574188820b010227644324013800e1d1c165801280df001c391805f048a2a3a02fc09b01821bc42f883d505960e3402f85770b92109c14c82bb023e115411185ea80bf0b2c06340218b360f5403e85f700de01b40bc83af0bd2179c19e84310a6e14ec1bd842900be22b41ff80211246030c0eb40b9876e0f3a04dc2cb000e03542cc80b901361c4a05cc599000e0b2c12987010be2179c2e48393017103563a3870b0be2094c34183930b8e22944ff40c78bce1a0c29b889a8183001c38040b98a6e279a04dc5f10bd2179c1c9844f012314dc1bd4007800e018e0028702805f05342068454801b053c37d4007801a0b0c057802f04ee001413288810ad2091c1248421101e02043f285bb0032126430480070c0a19ac323867305ba0cc4108820b00c6068a034c25707ca01a202ac14300a9020609d8918801b00343784069856e0d52017c00d0b5e0e2c006802f011a0b34167861900d21c32017c6f308b600341658005059e186441c85f70f5a1c2c0668923086211042f485eb0d4202042ba8537005e09541bd408f897e12e41ac8342811b1c140a7871c81030e9c21485eb08e614fc0b4407d8bee17a42f3844d150101a60ae841d08ce247c41c85bd112602042d389b08043200c01040678b0e2662006c0050e060b2c00680690de6094c15d822300ce2212034c2530596182c18080ed04ee002c0608a1d04e6069415a4067886226f2006c0050e060b2c00686fb000a03b4014404b8a522212014c25305760af4379802907aa02741ad821f02d2012a006c2cb001a0c14034806680f716a42b84069819a182c13b825301da03dc0518301143a09cc3b182b480cf094c15d86fb0df2166422482230bdd0036002870304a60b2c002800d02a6057415e815902aa03b4034866f040e019c1ea809d0097094c15e811f0c160aec37d86f30b360d6c039803b0096002a034c00d02ba05640aa82cb000a0b3441c806706f219c2033c15d000a00a2031c4e3052d01760608057835609ca025c8850bce030402e846b026d01262f38223057500ee284897e801b00341058310807310c4338400d801a) (ReplayFast.packedGroup 6 0xb44310865300860ed41ee83db04fe08c40f583570c7e1192021c2d905ae1884329861b05a2234c042827f0462010a062c04100060b5c16c82d1086a162406680d107ba0f8406282870ace0ef419f88d30c4206d44b686530a5203fc267812d007e183c4108015028504b621a80cd0b120f8419f800301a20a1c0da804107ba159c4b6852901fe0b5c16c80c500d61aec327856b03920614267853109f61274077812d0dd1010600184350b12010406680d107ba0f841438567096a25b2020c003086a162402080eb837e1364046808301a315bc13d83dc8107020c143408d886a15ac06983da810728ec1e14041876a173c13b83d501d6000c16882cb086a1624491837f04f609fc06983c309a2010406882530106023413688450d99010609780410bfe02844c186d4825f00044c1872c81a71594259896c81a31b2436e80a10e0d02361298299057605a404640838dc201061cf86e8806f020c1c5400388ba10d42c4875f0f8a177c3c880d301a2159c2d685ab0a520a0c1ed81b504260cfc25a80ff044e133c230812f0c4201ac03189930c36193c1c28365006e010400181c8825f10d42c487c50b5a177c2d5875f01a61e4414182130ace0f6c25a822708c206d4294833f01fe133c0d889c9025d01fe03f8460836310d43e285df0ace16ac1ed83450cfa1adc298412f86ca0e140974047886a011c044c4350111063e04781b10a260dd4343876f0ca207ec0c781b70402083c14141fb8c1a251c0cb824b0fcd06c6047891b0b72159424d80bb0ee1069e0dc8175038e075a0d0c2df101a295c11c4101834e0ab402680d7034207ec11a8100816f0ab405b406580ca20e42de88930b8200c42d383870362098a102c0011305060e26b898682df05bc0c1807283ff02fc18e4143846207b209ec4f703fd00a61ba876f090e00a200fc1b9020e072c0a1813d040a075c1b58897003d04f60a8818302de04f207cc56d04fa0152048c41309be0f444ef83b90a1e0e242e680e30e0102060668081012203e20bec4df083a215c047810f02f9082e3638209800a1bd2103c1a70df908160a181cb06d102de0d380b683ff06e42ad41d583aa03fa09ec0730ffa04f42ac40918b260242031c59500c506ae15781aa83eb16444e340858b1a0212008c4f7002102ae15180aa82e317e40b840018bfe00020f1c45b07f9078623a86fa83bf11cc37d41d988e21bea0ebc4770df5060e0c186fa82df05bc37d41d1888a1bea0c0c1810df507361fb86fa83970fd437d41c787f61bea0e0c3af0df506e61d486fa8367112437d418b874e1bea0bdc5f70df505d60ba86fa82ef10ac37d41518c021bea063c5fd0df502fe0bd86fa80e301c403682be805f05440bd85f902ce05c44c7857702ee062c29f80c7005d00062f885fd000102862ff823b0141004611d80be800300cc0008011036607fc36c41b3800a00420d8c0070d65006e185830d0456006a0d7c3cf0ad602e41e9808f064e05f409381b90cf624b20d5c16b039e1a243d441a981b60d520d1c98f03450696165860a8347059c0a840bf855e21ea037c0ef01ea01ba02bc0bf00ad0686150825104e1017e3e8805f00e506660b5811a8323166c0fc418b85c20af20c3c2af06260bf406f829082c70a9c0b1417d943602e450c876e82f310e4475846282e314fc17685ea82d312bc1e2409981321bfa0b2c33b0dfd01be03786fe82c706cc37f415f8d0a1bfa0aec4cb0dfd056e45a86fe82b31ee437f41558f861bfa0a7c8430dfd053645486fe8293189c37f4145903a1bfa0a1c3490dfd04f629e86fe8277074437f41398b2e1bfa09ac59d0dfd04c6257869a825b13b437f412b89d21bfa094c4ef0dfd041e27586fe820312bc0ec40ff898e1bfa07ec4c50dfd03ee26186fe81ef14ec37f40f589121bfa079c4af069903be27286fe81d712bc2d140c785ca031a073c2530f4502e620c80b880f3079c03c81e8818b056c062404f800a013a072c23b0639032e05780cb1389036616f8257057503560b581070f51001e0038686818303540bb816705c2030206ac31b01aa0c82050c2af0141035e02681a881930c8c0284081819203dc040813d0ebd035617187fc818f16642f340c1846e0c6205ac32f0c1902ae190831b05d20bf2052c10d02020fba050c321063205f4170409b850e0a0c09f80d6813314ec0fc4091837e29040b68287042a2252008c0110e65023e2d38128810b10d41f0407d8b36031a037c59714f1018e1ee83db01a6234a02ac5870682135c25d4049941a14ca014c0990ae1001e0d089ce800b00143818007001b1a0c2f88a00800f00341c58029000e1bec0ae80490b0216642cd86f90de6033441a80fb086e0a04142830f015a1fcc10489b880931bec129830101da0124489826f056a0bd435782230bde10c40ae89bb0e010126129891304e61d8c090860b05820bdc3b38049111e0812024c135010a04ca014c049000a03b4489845b04a60c0413782b504ee0bd4014404984a603b402485750b32166c489827300c61d8a024c5f704a603b4037808f00fa0ffc12980490ece01542f180d4811f10a4212837b129214dc2268469011e200c2ab408f8a0a114c046c2610afd01f6129804905ee05a4456876680df112402a40638242182c05082f901d501164d0849c801b00340314021868a)) (q (ReplayFast.packedGroup 6 0x1b1c05780190e02001c4f2841d02a101660198267032a27dc32d8898803300042ff80078096000414e86f1000e0a9436380af05461b6c00c86fd072a137c35a840504d2143c2db85cd0e010066000804b053a1bc415286c7015e001c2e4870105be124415186db0fbe019c02c840514320f4c0cd8195070e1814339893502a6006202cc0010fbe0b7c02c40678096000414e86f1054a1b1c05787df05be279402cc41d0ffa07fa029c4e31215012e00082df000203643ef804b00a61ff418b405381b2095c18a8167043e0682025c3190636085c0b3403b82a204f201ac5f902e205bc0ef40198ffa0c72000c019009600d437a80010e0229b420e804f02f61c0a01ac04b08260824363803b0dfa1bd400c80330b8a1c04536841d009e1c0c2cd81a70dee0bd40c880990a5202740c18034809700ec37e86f50032010e02182c300c9010e380834f011900ee104801900761bd426f819d0922016c381859b009606b413483cb00ca010c380404b8b36006453680438d5e000411181f88077082c12b86db054e00ec37e804300961c0c0d482fb001608f406b404b80761bf400c86f5009e081453640438db600ec27986fc80771b6c15382570dea010c37b80590076012c09d812902c6289c0fe404b892203b437a806b0db6014c23d84d1054e095c00c803300fa0d540da80c3124610c4025403b89221b6c02983d5054e095c00c8a6d0fbe020c2cd86af05ea01f4033803b00d22212041c6f501da01aa021c4910db6014c15380ed04ae1bd4041835f036a010a041c2a701da095c09d804380fa01aa012c52f037a0b4c2c583810bbd00663788a3d0415001e378830100461c042098033084e10b40bb837b09f2001c363802501161b6c38180890162010c04186fd14ea137c40d83cd065a0062041c6f10602008c38084270106023600085c6808710cc2d6810b141e010c0bc863e80331a1c43786b90cd20b1c131400783a613e4057840511c60f4c0c9832300a21bf400c80068113214c1e98193019229d2041c51d05dd01c6063898280db134445b406b80b61c0a029c0970df10096035802503e60a9c029810500e10096035806d0106036c04480250015022603682a702e60472041c2a70f520662029c06b054e07bc02982e7052101ae03580ab014206aa03fc34109ae16144a5407180a601fa035c06d00d6073c0b582a700e2046c02981f100ff0b9c18b407180d6073c0b582a701be0a3417e831680d70a9c0c381f700a60b9c035406d81aa0b7c062406b83560c5a033c2f5141101060ef81d903720ffa016c00302a202fc01681b903be10c41da85a5000605442c48067067e17742ec82cb01a214a40ff85710ffa11e4259811f020e1aac07d402d8dee01040164063855602f418d83210266052c3fe40418006054405f83d501820aac1ff81d9086219c4363402d87aa0d2c0018151017e162413b80c10082054415983ff005a075c023c1c105c101060a880c10b4a02fc1ea85cf055e01040ec81d7086207042ec82e10a5207fc3fe854f02fe0754038404182a2030405f810d008204cc03681c1024611640ef404182a202fc06082e1021a07fc0468132805b0544072401d89be1694087801d01c5000e041802d048a1624020800305ae0b64168843500fe1cc4491827f02e601ac03183b501a610d403382cb083610540448793018a1bb4271804681a716ac4af896c811302241a2896d022219ea035c0830082000c168807f0e6205cc165806b0dda031615781428113174c069407f81fe01fa041c083008210d408b812f00fd020e02084350ce21b5a016c4350ce2000c04482d100820b2c03389230106030c13f87310dae182c1448173025a02f415587630326044c114802d0dd9023608f87fc8107162421a89e9000603442d28089018a0b440418043083e105c04683d701a715c4069850112f20d12046c287096a0d1433d866101d6049a041c43501a20b5c16c88d3011a12c425a8082825f019c41d835308c1045e338841d0dad03161a883d503c606240b48041086a031433889230dae030c0b98116818b0314097418982d2010400182d7086a1624155867102fe1b5c20e806282d3000c16886f4828708ec18b412f80060b4402082cb086a16244b689e90ace1cc412982bd023e1ff409688b10dad04b61558a548113010438980890e1203fe2d2896d018b107406240eb89f60b142dd40c580060b5c16c82d1086a162440884630086118427d863f073a03341dd8792814308cc0b5408980821c4c1a8807f8b4a000c16b82d9086a16241da841d01a20dfc3ae80670086234a035c003086a1624075404180060b4406280410d8e01fc37085ff01121b7403587730146208c0b98337045d02263ca84c080ff000c16886f5018a0284363406380860ed41e6881500c501ae1cf8a74808701fc23140418082000c16b82d9086a010c26f84e30112188403580630d1e1aec2b3896d0a620dc41d182eb08c1022602185890082000c21a8089139203fc4b6856707ba09fc09681e481ff162421a89c90112010c27184df099e000c06880410a52174c07f81e5076a0f6c2b8834503121404314867a81ff06d413f898b01fd04b60c984df099e248409684df0df904b607a84a6810b13ec2984043886a162406280410006010c023827f1245010e21a82d705b2) (q (ReplayFast.packedGroup 6 0x842b880b304960ec2018c0050922016c38180010de6162404784df000e20e42e0803111260e1c00b886f031e0254142828705960b3416781bf02b218ac4d6817a8023001c008820b055a076c0518275117e055a00cc0010de6092c4a140118552001c0518a1c800f001c32b801103b616bc00c870300721bd41058005009e00dc02d403980321c0c0088007017e054411d80010de616244088413063a0b2c43e8431008e077a00cc0010de6162400c86f9076a00ec01c816f030205c43638431116100e600c86f902f60004379803d0d8e211c2098039008100f6008803b047605ec3b4403b80321be40bd801103b6001c2d780010de61bd410589e508261e840ba81a7085e00dc3bb803a803305ec00381b30032082c0e689e5082605d40ec40198b32068a008c0010de6001c2d789e508261074008817500321c0c0bd81a70dee284c37e803b0eee00be0178a6c80771bc405e80338de2094c44181028033001c4f2841d002205d4076841300321bc405e801f02661bd409080e100b5006600380010de61b6c3fa85a513ca108405c80190d0e19dc093841d0b5e091442a877314da01640cd89f702a206fc26c88a705160b2c48e833103fe00f411481ea8033001c00086f313ca10740088175082616bc27c85a70b7600643788a6d02a200bc381802d0df207340eb81d9031607441bd4019800e13e44f2841d002205d40768413017a04dc099801f0dea094c441811f02460dec1cb801902f61c0c081805a80330dec0c58175034e075c0ef86f7039a10c450986f908b21bf41da81f50031007e0ba815100c5004600380010de61b6c2c489e5083a108420980b90d8e082c0028151005e030438182b30b4a1fd4016825d04a61be400f82c50dfa199432f805d0c26197401a85290a5603bc09a80f501fa056c0da86f70722064c02940078022144437e84fb0b4e001c363850f00021bcc2c4803309e600ec02f86f1048a2a3437a82af00961c0c0b988e70285017e2798101016e002a025c5f9026208ec40587851502154a01dc0110a22012c019c0110a221bf427d84fd0a1e000437986db00be03d4077803b00661f8a01dc0010de6004427e84fb0db6017c28886fd09f2143c00c803b0e0500660bd80f700de03bc09c85530bea154410c818b0032090202fc58909b21e3201dc0110a221bf427d84fd0b4e0dcc00386c70a1e000437985890bb2176c21882d10dea05440c0803b0dee06e40e381e08077000437985890bb60b4437a818102a20b6416b85d90862138c3c680f501de00ec1d983b50df200d40e681350d420fa40f083d9067e0e6c368403b87a200ce19184a48043093444c4011800e1b1c00086f30042169405c806b0d66124402d86f500221b6c26f893f006605440c0803b0dee10bc42f83b901c500ee343867d0b120d440dc81c703c2075c2188413074a211c1a188d080670004379858909be24fc05c841d10b60ee40c740118042001c00086f30b1202e403586b30922016c37a868700be18e4363850f0f3200cc01d80110006216c0da83b9013500ce0108007017201ac359849100b61bd436382af0f3210bc3f1815103020c82010c021083a1c0c00380010de6162405c806b0fc6216c42386870d660c9c197856f07721be431c86f70c1a026c00086f3036a06dc0e186db01ee0572010c0210b62215a010c0010de61c0c05c806b0d0e1acc02f86130d420dd435d886f02f6001c363858900421bc401986f500ce030c034828300261d9c03a806d0db6137c49f81bb036e1dbc067862a80db02f41568146802705ec00086f30b12004c0ac86f908f61df2034c58905960b3413f81590a6601b2033c70300021bcc2c4828505960b3c00984410755017e2b7824b049a02d41e8403383020aac11f402182f60004379824510aa2a3436d86f50f320abc0c0831e800f001c05c8020800f13e42d384fb000e0c8c02f87030fc603b410585f90f420f4c37c84130065017e076820b00021bcc2c485d907a20f4c3f184310766104c0a880bf0822077c0c5837a804301ac076820b000a143c01086db0d661e6402f815100761bdc06586f1055202fc190405f80d61acc00086f300be16941ba8667000a1f8c43184990ee60b12010c0010de6017c03586870cfa049c2c486b300ce007c41880cd01020082033c4df127e16240be88cb0496247445d401f8df2137c49f849101da082c0a8801f082602fc048842f0372072c0eb401f81da082c0a886f909be124400086f30b120f4c0d7801f085d017e38180ed005e082a025c0010de61bf4287812b00961bc412282650ee616dc0c984068097081c0b240358bb2176c16c843e800f144437e84fb09fa0004379850f0b12001c378803500961b6c3c688aa8097081c39240358dfa133c2568155040e136436d40338b3206cc01a81710382062c00cc05f06f5001e28886fd09f613f428780010de616243b98193095a133c27980ef0f1a1b6a000c00100960a8c14e82a50db61bc436380af000e006438080b900ce143c034806b0d0e054410d87e3032629d41918033099e12b2035c42111fd00ce025800105461b6c14e86f1054a1b1c00c870100ce01a42878007006602bc2d384fd09f605442fc88cb0fc61074381832302f2176c256861501d203ba034c0af114616dc0e240678002012c14e86f1054a) (ReplayFast.packedGroup 5 0x16d400f876f04c618e409081850136002c1b68055009a030c37b81c70229004600786f100021bcc4508007015202c4122801107da007a008c0010de609142c4857110ba098c0ca818d0051003e0078a3f000d003e00380a30026003c00a86fd0032005c00086f300221b6c12e819312c6024c3cd86c7015a006c41d86f909b61bdc2718053007e06dc52d83608037104c20e80bf0065006607a85a50e0604e412980e70afe09cc04f8962802f001c1e58323002a1bf400785b90a1e22aa00ac0130602000437980110db609740038589002e064c00a819700360f2c1e4832d092a126400e860d003e15c400c85be803f169c2d486868037001c00b80150326004436d84df0026006c1e6842101c6007605382890d8d006e2b583b90071005e00886db09be004c003881b002e0cac1e684130842107400f86c7015a029c08c401780221b6c26f800707960114248842f064e0cb4003801700221b6c26f80010de6162440d80130a22124c00d801d014e008436385a5055605cc11f8702803b004436d80010de606ec0db800f0026162430686170ede1adc34085a9010a0d142b8827904fa176c448870302be1be200dc00f092210bc083850f000e005c1e580110db6137c00086f30b12206c009830104ba00dc0f38229028a1c0c00e80191115003e009830100021bcc00886db000e16240df84d9006e003c018847b02da00e41e4832d0036204c3fd807912a614441188655024e25cc03d403987ce038a00dc0010de6162400380110db606fc26c8037001e00c40cb860d0cda05b400d801306021264408887f0f020a1c09f821505b5003e007801503d100de1268a3880631bf400d80010de6162400886db037e004c180825d000e028c4b282ab0d8e00c41438569003216f2018c4d900021bcc0df80a301e2291c0f4401b80021bcc2c480110db61364009825d000e028c20983cb083a02fc00d80330df9006e210801a8027004436d825d000e028c37a820b000a00c4209841d02ea00cc37e805b0025006e23d849b017616c401080e28027137c20c841d0842001c1e580130b6e128c4a7891b002a049c3b7869d006d004e38184df000a001c4f081270d3a00dc07180bb001e067c2b6856503da05ec009822d00ce0b2c00d403780021bcc3818007049a02540bd80668063001c37a80110db6001410580310dfa0004379825d01461624129827312c6024c01586f91076005c05986330c22092c0db81a5050500c600086f300221b6c2c486f509be094c018832b079a15ac1dc80bb031d00c600886db0062001400086f30b12137c003825d014600dc4ce8044806f0f2400b84930b66)))) (q (q (ReplayFast.packedGroup 4 0x10c406186c08027104c470401180021bcc0c9896313861bc2007c2730de1001e003800f0de2000437982450b5e005c00a870300320f1c210841d083205ec00d82630022061436d835d00260b2c0ac401b805e1bc200ac01700021bcc00786f10b12001c05786c7048a028c2d785a5002a29b41c581730046006a00ac5a504c60054445401b826e04cc0918121023e002c3fe8a0500c20b84039837b063a080c29c8151057621d42bd850f0a19005e00086f3001e1bc42c48007015e1b1c05480b1014616bc30686410d3e005c1be836f0842019400c8a6d07161c0c0b980230b4a2044099802d021e143c1c18123023e1bf41bd848b003605e4233816100ea01cc10184008037047c3fe803502a214a40ff82b90a19005e003800f0de202a4058860d00021bcc2c482450b5e007c00b870300320f1c20c85710d0e13f401785ba8033003c37885af005e019200bc007001e1bc405480b10c1a007c35880010de6162405786c7048a028c2d78017111616e4536838b02e6008c09981370246048400c876f0a2a0edc42c832a803313e4043837a802f007c34f82450b5e162420983c7083a10642b8868709fa14042dd8035005a29b200ac3c7126d004e05786c7015202c400086f3048a028c2c48413078e108420e841902ea217409985710b4e) (ReplayFast.packedGroup 3 0x16bc1a785cb0826010c00740138b5e0d3c2e58413095624ac0138012802316bc1a785cb0916005c008801500a2009c4954017891616bc1a785cb08260c0410584f1044a2004191883b0df20814378802b12c500562d7834f0b96104c00880138086219c378401180021bcc37b8377051e16bc1a7848b00ee13cc36d81bf099e13e40c981e700f208ac00c86f900260f044b180110de20c0c453401386ee122c03b84f30db60a3c37b8301041600043798015039a005c11584f905a2013c4f880130612077200cc1bf0b1205fc1a0807f028212f407c8a1f0091005600086f3002a005e5258702802b06fc16889f10502)) (q (ReplayFast.packedGroup 2 0xf0406e89f10ae6221a007c0110b5e0d3c2e586f7001e023400086f308260c0410586f1130604244b18009018e17c436d837b07421c0c271837d071e0b44092814d13e21d8401284330a561e4a007c5af069e172c20983010416053c07980130ae615e400780a3108e1be4052878900861bc2007c0130af6) (q (ReplayFast.packedGroup 1 0x402d800d0e050006180820b0b5e0004379834f0022003c10286f11306094c084805700e217c436d800b0e060024168800306f61be40a4880907f2) (ReplayFast.packedGroup 0 0x1800114061bd2000c0010007001c3804001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1522310 : (runProg 6 (evenMask 217) (s1522310,get4 s1522310 0) p1522310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h58 h60 h64 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u67 := (R (R Z3902 u22 22) u86 86)
  have u78 := (R (R (R Z3961 u14 14) u22 22) u86 86)
  have u33 := (R (R Z4003 u22 22) u86 86)
  have u97 := (R (R Z4004 u22 22) u86 86)
  have u39 := (R (R Z4006 u22 22) u86 86)
  have u103 := (R (R Z4007 u22 22) u86 86)
  have u42 := (R (R (R Z4008 u22 22) u86 86) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1522310 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2275 u106 106) u124 124),(R u120 Z3310 120)⟩,⟨(R u7 Z344 7),(R (R Z1362 u28 28) u155 155),(R u57 Z2499 57),Z3651⟩,⟨Z575,Z1606,(R u37 Z2712 37),(R (R Z4015 u22 22) u86 86)⟩,⟨Z803,(R u37 Z1907 37),Z2999,Z803⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1169 71),(R u42 Z2346 42),Z3382⟩,⟨Z436,Z1423,(R (R Z2566 u58 58) u178 178),Z3754⟩,⟨(R u93 (R u78 Z631 78) 93),(R Z1658 u94 94),(R u120 Z2791 120),Z4045⟩,⟨Z884,Z2029,(R u121 Z3041 121),Z884⟩⟩,⟨⟨(R Z162 u3 3),(R Z1229 u86 86),(R Z2406 u39 39),Z3471⟩,⟨(R u78 Z483 78),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2639,Z3866⟩,⟨(R u7 Z723 7),Z1773,Z2843,Z4140⟩,⟨Z928,(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u78 Z291 78),Z1305,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨Z526,(R u93 Z1581 93),Z2663,Z3984⟩,⟨(R Z779 u14 14),(R (R Z1842 u44 44) u164 164),(R u57 Z2921 57),(R Z779 u14 14)⟩,⟨Z982,(R (R Z2195 u44 44) u171 171),(R (R Z3236 u64 64) u191 191),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),(R u101 Z2311 101),Z3319⟩,⟨(R u71 Z365 71),(R (R Z1366 u28 28) u155 155),(R u121 Z2516 121),Z3666⟩,⟨Z582,Z1620,(R u101 Z2742 101),Z4022⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),(R u60 (R u57 Z3003 57) 60),(R u1 Z821 1)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u78 Z2370 78),Z3388⟩,⟨(R u42 Z450 42),Z1431,(R Z2591 u122 122),Z3769⟩,⟨(R u78 Z680 78),(R u42 Z1727 42),Z2806,Z4071⟩,⟨Z906,(R u120 Z2054 120),(R u57 Z3111 57),Z906⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2414,Z3500⟩,⟨Z499,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2644,Z3942⟩,⟨(R u71 Z742 71),Z1799,(R u120 Z2887 120),Z4146⟩,⟨(R Z940 u3 3),(R u42 Z2126 42),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2463,Z3604⟩,⟨(R Z541 u67 67),Z1585,Z2677,Z3993⟩,⟨(R u78 Z788 78),Z1865,(R u57 Z2925 57),(R u78 Z788 78)⟩,⟨(R (R Z994 u28 28) u148 148),Z2217,(R Z3260 u125 125),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1146 7),(R Z2325 u125 125),Z3323⟩,⟨Z386,Z1388,Z2541,Z3690⟩,⟨Z592,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2758,Z4029⟩,⟨(R Z833 u145 145),(R u101 Z1937 101),(R u57 Z3013 57),(R Z833 u145 145)⟩⟩,⟨⟨Z153,(R (R Z1206 u22 22) u56 56),Z2382,Z3415⟩,⟨(R u42 Z460 42),(R Z1442 u124 124),Z2600,Z3813⟩,⟨(R (R u78 Z699 78) u94 94),(R Z1735 u33 33),(R (R Z2829 u39 39) u56 56),Z4077⟩,⟨(R (R Z913 u81 81) u86 86),(R Z2059 u103 103),Z3166,(R (R Z913 u81 81) u86 86)⟩⟩,⟨⟨Z183,(R u121 Z1265 121),Z2424,Z3524⟩,⟨Z509,Z1560,(R u60 Z2649 60),Z3952⟩,⟨Z754,Z1818,(R u120 Z2906 120),Z4153⟩,⟨Z952,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3225,Z952⟩⟩,⟨⟨(R u71 Z330 71),(R Z1338 u122 122),Z2484,Z3613⟩,⟨Z548,(R u93 Z1590 93),(R u120 Z2685 120),(R (R Z3999 u22 22) u86 86)⟩,⟨(R u78 Z795 78),(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u78 Z795 78)⟩,⟨Z1002,Z2221,(R u120 Z3292 120),Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),(R u42 Z2335 42),Z3328⟩,⟨(R u1 Z396 1),Z1392,Z2560,Z3746⟩,⟨Z596,(R Z1654 u94 94),(R u120 Z2780 120),Z4038⟩,⟨Z873,Z1957,(R u121 Z3037 121),Z873⟩⟩,⟨⟨Z158,Z1225,Z2392,Z3425⟩,⟨(R u78 Z472 78),(R u93 Z1487 93),(R Z2616 u179 179),Z3823⟩,⟨(R u7 Z710 7),(R (R Z1759 u97 97) u106 106),(R u120 Z2836 120),Z4108⟩,⟨Z921,(R u57 (R u42 Z2074 42) 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z921⟩⟩,⟨⟨Z187,(R u121 Z1277 121),(R Z2434 u103 103),Z3551⟩,⟨(R Z519 u3 3),Z1572,(R u60 Z2656 60),Z3959⟩,⟨Z775,Z1828,(R u120 Z2910 120),Z4161⟩,⟨(R (R Z969 u67 67) u81 81),Z2188,(R (R Z3232 u64 64) u191 191),(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u7 Z340 7),Z1352,Z2488,Z3641⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u93 Z1595 93),Z2700,(R (R Z4009 u22 22) u86 86)⟩,⟨(R u78 Z799 78),(R u101 Z1901 101),(R u121 Z2942 121),(R u78 Z799 78)⟩,⟨Z1018,Z2258,(R u120 Z3299 120),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u93 Z1064 93),(R u37 Z2278 37),(R Z3313 u124 124)⟩,⟨(R u71 Z361 71),(R (R Z1363 u28 28) u155 155),(R u57 Z2503 57),Z3661⟩,⟨Z576,Z1608,(R u101 Z2729 101),(R (R Z4016 u22 22) u86 86)⟩,⟨Z804,(R u37 Z1908 37),(R u60 (R u57 Z3000 57) 60),Z804⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1171 71),(R Z2353 u14 14),Z3384⟩,⟨Z440,Z1425,(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨(R u93 (R u78 Z635 78) 93),Z1712,(R u120 Z2793 120),Z4048⟩,⟨(R Z887 u22 22),(R (R Z2034 u39 39) u56 56),(R Z3050 u124 124),(R Z887 u22 22)⟩⟩,⟨⟨(R Z163 u3 3),Z1235,(R Z2408 u39 39),Z3472⟩,⟨Z493,Z1513,Z2641,Z3868⟩,⟨(R u7 Z725 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2845,Z4141⟩,⟨Z932,(R (R Z2112 u97 97) u106 106),Z3198,Z932⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨Z529,(R u93 Z1582 93),(R u60 Z2667 60),Z3987⟩,⟨(R Z780 u14 14),(R (R Z1843 u44 44) u164 164),(R u57 Z2922 57),(R Z780 u14 14)⟩,⟨Z989,Z2198,Z3257,Z989⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R u7 Z1137 7),(R u101 Z2313 101),Z3320⟩,⟨(R u71 Z366 71),Z1373,(R u121 Z2519 121),Z3668⟩,⟨Z586,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2745 101),Z4026⟩,⟨(R u1 Z825 1),(R u101 Z1933 101),(R u57 Z3010 57),(R u1 Z825 1)⟩⟩,⟨⟨Z87,Z1187,(R u78 Z2371 78),Z3390⟩,⟨Z454,Z1432,(R Z2592 u122 122),Z3773⟩,⟨(R u78 Z682 78),Z1728,Z2817,Z4072⟩,⟨Z910,Z2055,(R u57 Z3116 57),Z910⟩⟩,⟨⟨Z180,(R u57 Z1250 57),Z2415,Z3501⟩,⟨Z500,Z1553,Z2645,Z3943⟩,⟨(R u71 Z745 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2890 120),Z4147⟩,⟨(R Z942 u3 3),(R u42 Z2135 42),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z942 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1328,Z2464,Z3608⟩,⟨(R Z544 u67 67),Z1586,(R u120 Z2679 120),Z3994⟩,⟨Z790,Z1869,(R u57 Z2926 57),Z790⟩,⟨(R (R Z995 u28 28) u148 148),Z2218,(R Z3261 u125 125),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1148 7),Z2329,Z3324⟩,⟨Z387,Z1389,Z2547,Z3696⟩,⟨Z593,Z1641,Z2770,Z4032⟩,⟨Z864,(R u101 Z1939 101),(R u57 Z3014 57),Z864⟩⟩,⟨⟨Z154,Z1213,Z2385,Z3417⟩,⟨(R Z461 u14 14),(R Z1444 u124 124),Z2606,Z3816⟩,⟨(R (R u78 Z701 78) u94 94),Z1750,(R (R Z2830 u39 39) u56 56),Z4078⟩,⟨(R (R Z915 u81 81) u86 86),Z2064,Z3167,(R (R Z915 u81 81) u86 86)⟩⟩,⟨⟨Z184,(R u121 (R u93 Z1268 93) 121),Z2427,Z3545⟩,⟨Z512,Z1562,Z2650,Z3953⟩,⟨Z758,Z1819,(R u120 Z2907 120),Z4156⟩,⟨Z961,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3226,Z961⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1339 u94 94) u122 122),Z2485,Z3632⟩,⟨Z551,(R u93 Z1591 93),(R u120 Z2686 120),(R (R Z4000 u22 22) u86 86)⟩,⟨(R u78 Z796 78),(R u37 Z1885 37),(R u121 Z2936 121),(R u78 Z796 78)⟩,⟨Z1008,Z2222,Z3293,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1163 71),(R u42 Z2340 42),Z3351⟩,⟨(R u1 Z401 1),Z1393,(R (R Z2562 u58 58) u178 178),Z3750⟩,⟨Z597,(R Z1655 u94 94),(R u120 Z2781 120),Z4042⟩,⟨Z878,Z2011,(R u121 Z3038 121),Z878⟩⟩,⟨⟨Z159,(R u120 Z1226 120),Z2394,Z3427⟩,⟨(R u78 Z477 78),(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2618 u179 179),Z3824⟩,⟨(R u7 Z713 7),(R (R Z1760 u97 97) u106 106),(R u120 Z2837 120),Z4109⟩,⟨Z922,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z922⟩⟩,⟨⟨(R Z189 u67 67),(R u121 (R u93 Z1280 93) 121),Z2435,Z3555⟩,⟨Z522,(R Z1577 u29 29),Z2657,(R (R Z3980 u22 22) u86 86)⟩,⟨Z776,Z1831,(R u120 Z2911 120),Z4167⟩,⟨Z970,(R (R Z2191 u44 44) u171 171),(R (R Z3233 u64 64) u191 191),Z970⟩⟩,⟨⟨(R u7 Z341 7),Z1353,(R u57 Z2490 57),Z3644⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1597,(R u37 Z2703 37),(R (R Z4010 u22 22) u86 86)⟩,⟨(R u78 Z800 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2943 121),(R u78 Z800 78)⟩,⟨Z1020,Z2267,Z3300,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1072 u69 69) u81 81) u86 86),(R u101 Z2304 101),Z3317⟩,⟨(R u71 Z362 71),(R (R Z1364 u28 28) u155 155),(R u57 Z2506 57),Z3663⟩,⟨Z577,Z1609,(R u101 Z2732 101),Z4017⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60),(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1172 71),(R u78 Z2359 78),Z3385⟩,⟨Z443,Z1426,(R Z2588 u122 122),Z3757⟩,⟨(R u93 Z644 93),(R u42 Z1723 42),Z2796,Z4049⟩,⟨Z904,(R (R Z2035 u39 39) u56 56),(R u57 Z3106 57),Z904⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1239 57),Z2409,Z3488⟩,⟨Z496,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2642,Z3940⟩,⟨(R u71 Z739 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2850,Z4142⟩,⟨Z935,(R u42 Z2122 42),(R (R Z3205 u122 122) u125 125),Z935⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z535,(R u93 Z1583 93),(R u120 Z2674 120),Z3991⟩,⟨(R u78 Z785 78),(R (R Z1844 u44 44) u164 164),(R u57 Z2923 57),(R u78 Z785 78)⟩,⟨(R (R Z991 u28 28) u148 148),Z2201,(R Z3258 u125 125),(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1139 7),(R u101 Z2317 101),Z3321⟩,⟨(R u71 Z368 71),Z1384,(R u121 Z2525 121),Z3670⟩,⟨Z588,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2748 u125 125),Z4027⟩,⟨(R u1 Z827 1),(R u101 Z1934 101),(R u57 Z3011 57),(R u1 Z827 1)⟩⟩,⟨⟨Z141,Z1199,(R u78 Z2375 78),Z3412⟩,⟨(R u42 Z455 42),Z1434,(R Z2593 u122 122),Z3810⟩,⟨(R u78 Z685 78),(R u42 Z1729 42),Z2821,Z4073⟩,⟨(R (R Z911 u81 81) u86 86),(R u120 Z2056 120),(R u57 Z3117 57),(R (R Z911 u81 81) u86 86)⟩⟩,⟨⟨Z181,(R u57 Z1251 57),Z2418,Z3503⟩,⟨Z503,Z1558,Z2646,Z3945⟩,⟨(R u71 Z746 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2896 120),Z4148⟩,⟨(R Z943 u3 3),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122),(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1336 u94 94) u122 122),Z2482,Z3609⟩,⟨Z546,Z1588,(R u120 Z2680 120),Z3997⟩,⟨Z791,Z1870,(R u57 Z2927 57),Z791⟩,⟨(R (R Z996 u28 28) u148 148),Z2219,Z3262,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1149 7),(R u42 Z2330 42),Z3325⟩,⟨(R u1 Z389 1),Z1390,Z2551,Z3742⟩,⟨Z594,Z1652,(R (R Z2776 u22 22) u56 56),Z4033⟩,⟨Z866,(R u101 Z1940 101),(R u57 Z3015 57),Z866⟩⟩,⟨⟨Z155,(R u120 Z1215 120),Z2388,Z3422⟩,⟨(R u78 Z467 78),(R Z1445 u124 124),Z2613,Z3820⟩,⟨(R (R u78 Z703 78) u94 94),Z1754,(R u120 Z2833 120),Z4106⟩,⟨Z917,(R u57 (R u42 Z2067 42) 57),Z3168,Z917⟩⟩,⟨⟨Z185,(R u121 Z1271 121),(R Z2430 u103 103),Z3546⟩,⟨(R Z514 u3 3),Z1563,Z2651,Z3954⟩,⟨Z764,Z1822,(R u120 Z2908 120),Z4157⟩,⟨(R (R Z964 u67 67) u81 81),Z2170,Z3227,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z334,(R (R Z1340 u94 94) u122 122),Z2486,Z3633⟩,⟨Z557,(R u93 Z1592 93),Z2689,(R (R Z4002 u22 22) u86 86)⟩,⟨(R u78 Z797 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2937 121),(R u78 Z797 78)⟩,⟨Z1011,Z2254,Z3294,Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1165 71),(R u42 Z2341 42),Z3352⟩,⟨(R u65 Z424 65),Z1421,(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨Z598,(R Z1656 u94 94),Z2784,Z4043⟩,⟨Z879,Z2022,(R u121 Z3039 121),Z879⟩⟩,⟨⟨Z160,(R u120 Z1227 120),Z2401,Z3430⟩,⟨(R u78 Z478 78),(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2619 u179 179),Z3825⟩,⟨(R u7 Z714 7),(R (R Z1763 u97 97) u106 106),(R u120 Z2839 120),Z4112⟩,⟨Z924,(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u78 Z284 78),Z1288,Z2437,Z3560⟩,⟨Z523,(R Z1579 u29 29),(R u60 Z2661 60),Z3981⟩,⟨Z777,Z1837,(R u57 Z2919 57),Z777⟩,⟨Z971,(R (R Z2193 u44 44) u171 171),(R (R Z3234 u64 64) u191 191),Z971⟩⟩,⟨⟨(R u7 Z342 7),Z1355,(R u57 Z2493 57),Z3645⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1598,(R u37 Z2706 37),(R (R Z4011 u22 22) u86 86)⟩,⟨Z801,Z1905,(R u121 Z2944 121),Z801⟩,⟨Z1021,(R (R Z2270 u106 106) u124 124),(R u120 Z3304 120),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1129,(R u101 Z2307 101),Z3318⟩,⟨(R u71 Z363 71),(R (R Z1365 u28 28) u155 155),(R Z2511 u33 33),Z3665⟩,⟨Z579,Z1614,(R u101 Z2736 101),Z4019⟩,⟨(R u1 Z819 1),(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60),(R u1 Z819 1)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1174 71),(R u78 Z2365 78),Z3386⟩,⟨(R u42 Z444 42),Z1428,(R Z2589 u122 122),Z3767⟩,⟨(R u78 Z679 78),(R u42 Z1726 42),(R Z2804 u86 86),Z4067⟩,⟨Z905,(R u120 Z2051 120),(R u57 Z3110 57),Z905⟩⟩,⟨⟨Z178,(R u57 Z1244 57),Z2411,Z3495⟩,⟨Z497,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2643,(R (R Z3941 u22 22) u86 86)⟩,⟨(R u71 Z740 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2858 u103 103),Z4145⟩,⟨(R Z938 u3 3),(R u42 Z2124 42),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3603⟩,⟨Z538,Z1584,Z2676,Z3992⟩,⟨(R u78 Z787 78),Z1854,(R u57 Z2924 57),(R u78 Z787 78)⟩,⟨(R (R Z992 u28 28) u148 148),Z2214,(R Z3259 u125 125),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1143 7),(R u101 Z2320 101),Z3322⟩,⟨(R u71 Z370 71),Z1386,(R (R Z2537 u81 81) u97 97),Z3689⟩,⟨Z591,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4028⟩,⟨(R u1 Z828 1),(R u101 Z1936 101),(R u57 Z3012 57),(R u1 Z828 1)⟩⟩,⟨⟨Z152,(R (R Z1205 u22 22) u56 56),(R Z2376 u106 106),Z3413⟩,⟨(R u42 Z456 42),Z1437,Z2594,Z3811⟩,⟨(R u78 Z687 78),(R u42 Z1732 42),Z2824,Z4074⟩,⟨(R (R Z912 u81 81) u86 86),(R u120 Z2057 120),Z3158,(R (R Z912 u81 81) u86 86)⟩⟩,⟨⟨Z182,(R Z1256 u29 29),Z2420,Z3505⟩,⟨Z505,Z1559,Z2647,Z3948⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2904 120),Z4151⟩,⟨Z948,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3211,Z948⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1337 u94 94) u122 122),Z2483,Z3610⟩,⟨Z547,Z1589,Z2683,Z3998⟩,⟨Z794,(R u37 Z1875 37),(R u57 Z2928 57),Z794⟩,⟨Z999,Z2220,(R Z3263 u125 125),Z999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1158 71),Z2332,Z3327⟩,⟨(R u1 Z395 1),Z1391,Z2557,Z3745⟩,⟨Z595,(R Z1653 u94 94),(R (R Z2777 u22 22) u56 56),Z4035⟩,⟨Z868,(R u101 Z1941 101),(R u121 Z3036 121),Z868⟩⟩,⟨⟨Z157,(R u120 Z1217 120),Z2389,Z3424⟩,⟨Z469,(R Z1446 u124 124),(R Z2615 u179 179),Z3821⟩,⟨(R (R u78 Z704 78) u94 94),Z1757,(R u120 Z2834 120),Z4107⟩,⟨Z919,(R u57 (R u42 Z2070 42) 57),Z3178,Z919⟩⟩,⟨⟨Z186,(R u121 (R u93 Z1274 93) 121),(R Z2432 u103 103),Z3548⟩,⟨(R Z515 u3 3),Z1571,(R u60 Z2655 60),Z3958⟩,⟨Z768,Z1825,(R u120 Z2909 120),Z4160⟩,⟨(R (R Z966 u67 67) u81 81),Z2185,Z3231,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2487,Z3635⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 Z1594 93),(R u120 Z2692 120),(R (R Z4005 u22 22) u86 86)⟩,⟨(R u78 Z798 78),(R u101 Z1892 101),(R u121 Z2938 121),(R u78 Z798 78)⟩,⟨Z1017,Z2256,(R u120 Z3298 120),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1167 71),Z2343,Z3353⟩,⟨(R u65 Z431 65),Z1422,(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨(R u93 (R u78 Z628 78) 93),Z1657,(R u120 Z2790 120),Z4044⟩,⟨Z880,Z2026,(R u121 Z3040 121),Z880⟩⟩,⟨⟨Z161,(R u120 Z1228 120),(R Z2404 u39 39),Z3469⟩,⟨Z480,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2620 u179 179),Z3854⟩,⟨(R u7 Z722 7),Z1765,(R u120 Z2841 120),Z4113⟩,⟨Z926,(R u121 Z2102 121),(R (R Z3183 u58 58) u190 190),Z926⟩⟩,⟨⟨(R u78 Z288 78),Z1296,Z2439,Z3598⟩,⟨Z525,(R u93 Z1580 93),(R u60 Z2662 60),Z3982⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),(R u57 Z2920 57),Z778⟩,⟨Z976,(R (R Z2194 u44 44) u171 171),(R (R Z3235 u64 64) u191 191),Z976⟩⟩,⟨⟨(R u7 Z343 7),Z1358,(R u57 Z2497 57),Z3647⟩,⟨Z574,Z1604,(R u37 Z2710 37),(R (R Z4012 u22 22) u86 86)⟩,⟨Z802,(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u125 125),Z802⟩,⟨Z1022,(R (R Z2273 u106 106) u124 124),(R u120 Z3305 120),Z1022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1522310 ok1522310)
