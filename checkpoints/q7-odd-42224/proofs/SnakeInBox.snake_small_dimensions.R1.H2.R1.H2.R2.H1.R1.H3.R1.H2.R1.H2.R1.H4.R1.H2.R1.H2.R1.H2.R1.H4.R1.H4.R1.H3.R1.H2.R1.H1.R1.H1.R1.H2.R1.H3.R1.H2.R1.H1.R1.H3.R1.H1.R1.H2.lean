import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 7896134315035445444742) (lf 9076843046387410583718)) (node (node (lf 112710479126669) (lf 10469629980) (lf 112710479126669) (lf 112710479126669)) (lf 100617059360931) (lf 1712209) (lf 8389533805)) (node (node (lf 237589) (lf 16912449603) (lf 237589) (lf 237589)) (lf 7583703087) (lf 123159866572952) (lf 974947)) (node (lf 10537361555) (lf 105565532897448) (lf 1843297) (lf 572024230804963390))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 6644097059) (lf 128107668906183) (lf 62129454227497)) (node (node (lf 1695919) (lf 117659019165736) (lf 1695919) (lf 1695919)) (lf 468400752277356552) (lf 132506252353681) (lf 1135039063399366860)) (node (node (lf 10256777031044749778962) (lf 15034081376) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607919) (lf 6241869853) (lf 1859795)) (node (lf 720662262378037388) (lf 69823216672799) (lf 1013431976714764496) (lf 3326211))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 335909) (lf 1794253) (lf 132506789388457)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 8560118009301034107016) (lf 6241689621) (lf 132507192058031)) (node (node (lf 7896026205551489900678) (lf 139652339056726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499315) (lf 139103322218701) (lf 17114783975)) (node (lf 10805829787) (lf 106115221553312) (lf 15772475619) (lf 3277079))) (node (node (node (lf 110510650499205) (lf 109961363914776) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 15906513101) (lf 15906726059)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 122609976631447) (lf 508966138500743216)) (node (lf 101715094446217) (lf 531458844581576726) (lf 69825364418591) (lf 8389607516)) (node (lf 53328528777241) (lf 6778626117) (lf 9003056068993060733092) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 44535120453701) (lf 62129454243941)) (node (node (lf 253969) (lf 125354795368476) (lf 253969) (lf 253969)) (lf 8486285992611741450374) (lf 62128917192777) (lf 7315693645)) (node (node (lf 85772108734610) (lf 13422420040) (lf 85772108734610) (lf 85772108734610)) (lf 4362477609) (lf 4501428942933745877018) (lf 1007667)) (node (lf 14698143899) (lf 12013887643) (lf 53332555735073) (lf 17114775790))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 11476983971) (lf 8560226109437932765320) (lf 7584161865)) (node (node (lf 3288473613) (lf 131952670539816) (lf 3288473613) (lf 3288473613)) (lf 101716168335497) (lf 712787) (lf 69826572574823)) (node (node (lf 100615582834835) (lf 15436734566) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 6510321693) (lf 16980549861)) (node (lf 990878240020267148) (lf 1581121) (lf 1013431976446263456) (lf 3227913))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 6778331173) (lf 1794243) (lf 1049465172316979368)) (node (node (lf 14027202705) (lf 12885450816) (lf 14027202705) (lf 14027202705)) (lf 15772016811) (lf 50583038361620) (lf 140203773485231)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 1466515) (lf 1135030266232520908) (lf 16577781943)) (node (lf 14966579355) (lf 680003) (lf 59930162274341) (lf 3178785))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 56628003282983) (lf 14832738445) (lf 1071986469458690218)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 8191327264458147414166) (lf 132507192074449)) (node (lf 119309428007049) (lf 100617327796375) (lf 123710025195735) (lf 139104597410012)) (node (lf 35736342700049) (lf 112713432342661) (lf 61029942616103) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 57729796874309) (lf 7584161895)) (node (node (lf 647215) (lf 139648446742556) (lf 647215) (lf 647215)) (lf 26940786663461) (lf 101553901283135817486237712) (lf 139104127639781)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 7583834161) (lf 14967070875) (lf 549504032302579762)) (node (lf 18143888236565) (lf 11946770586) (lf 53332488618016) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3342715) (lf 10000375941) (lf 10000375941)) (lf 8338730055520019054755) (lf 647245) (lf 108807456308923179341512744)) (node (node (lf 3288604689) (lf 12214362166) (lf 3288604689) (lf 3288604689)) (lf 128104447385737) (lf 5839151123) (lf 69826438291503)) (node (node (lf 118209782161559) (lf 16913129596) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880016) (lf 8389369933) (lf 974935)) (node (lf 6375612447) (lf 35738289045536) (lf 7181475939) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 16912539772) (lf 40133852274697) (lf 40133852274697)) (lf 6778298373) (lf 5436448837) (lf 7449976939)) (node (node (lf 1812111379) (lf 13893107776) (lf 1812111379) (lf 1812111379)) (lf 26391097933836) (lf 531476438915366982) (lf 9372022478413690945710)) (node (node (lf 17593863946248) (lf 138553766936676) (lf 17593863946248) (lf 17593863946248)) (lf 3355738132) (lf 1135030266232406172) (lf 8389615723)) (node (lf 18144022470681) (lf 1728707) (lf 486444291670442020) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 138548666662936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10846928735012546469922) (lf 663631) (lf 7584194667)) (node (node (lf 1946329107) (lf 15033172035) (lf 1946329107) (lf 1946329107)) (lf 16040468655) (lf 9076798001593970114710) (lf 132507057660081)) (node (lf 7969822186296669536392) (lf 1107986675685277846) (lf 123710025162911) (lf 139104597410012)) (node (lf 87045020344130017658339344) (lf 918844288368394372) (lf 4353927054535982596134) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 468418346611163144) (lf 7047274537)) (node (node (lf 1695889) (lf 13087604776) (lf 1695889) (lf 1695889)) (lf 468400752277372964) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (lf 62125695639569) (lf 6510321755) (lf 2007219)) (node (lf 121506840682651) (lf 69823350956087) (lf 123709890961617) (lf 3252619))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (lf 55528088969251) (lf 876611) (lf 132506789404873)) (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123428) (lf 981902380672499858) (lf 132507192090855)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 417827) (lf 105181121531399715726917660) (lf 8523800631)) (node (lf 4228112407) (lf 12953518256) (lf 106993846205060452603936802) (lf 3293455))) (node (node (node (lf 9740205143287027277828) (lf 100065759117336) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 92370051022980) (lf 7315628109) (lf 7449960491)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 59376849420300) (lf 122610110882003) (lf 508967238281003088)) (node (node (lf 119307280507029) (lf 139653412798566) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 69825498701911) (lf 13946306041455445885018)) (node (lf 53328528793625) (lf 55530505183301) (lf 130307497435301) (lf 3326251))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 1712335) (lf 68727060930661)) (node (node (lf 1677893637) (lf 15435874371) (lf 1677893637) (lf 1677893637)) (lf 1071953480082866342) (lf 123709622395033) (lf 1085498367919390896)) (node (lf 1270031589472165906) (lf 106115288719529) (lf 140202699579551) (lf 69827243532351)) (node (lf 123705863954589) (lf 12027664488512367419458) (lf 131407143297191) (lf 3244363))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3211601) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 106113677893785) (lf 8486430125394151096454) (lf 9076870068535266164902)) (node (node (lf 112710479093893) (lf 13892812828) (lf 112710479093893) (lf 112710479093893)) (lf 127005875298467) (lf 53331750395977) (lf 7584194637)) (node (node (lf 172037) (lf 16913031292) (lf 172037) (lf 172037)) (lf 35737416622121) (lf 1794139) (lf 974899)) (node (lf 120407060603027) (lf 105565532897432) (lf 53332690051153) (lf 572024230268092478))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 3615787041520735256611) (lf 128107668906181) (lf 7047258185)) (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716168335525) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 10256777044238889312274) (lf 15301640271) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 106114751733905) (lf 68725718605853) (lf 1859763)) (node (lf 8117288054694580748428) (lf 11732417495893667069982) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 2751766533) (lf 1925325) (lf 128108474212521)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 1400875) (lf 6174687300) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 125359358771296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 123709890863261) (lf 17114783959)) (node (lf 10805829783) (lf 1597507) (lf 15504007331) (lf 3326231))) (node (node (node (lf 92919001325701) (lf 10201194520) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 14832738501) (lf 16040943843)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 118211661586583) (lf 132507192107241)) (node (lf 119309428007061) (lf 531454995955236886) (lf 105784551419033653416149022) (lf 68727664902236)) (node (lf 35736342732817) (lf 6778560517) (lf 9003074083391570215076) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 40136939708425) (lf 7047274597)) (node (node (lf 385041) (lf 126454307012636) (lf 385041) (lf 385041)) (lf 8486322021408760414342) (lf 53331750363153) (lf 8389501005)) (node (node (lf 83572884127876) (lf 13893173320) (lf 83572884127876) (lf 83572884127876)) (lf 3288670225) (lf 14967087323) (lf 811091)) (node (lf 14698111123) (lf 1458346) (lf 53332622934096) (lf 17114775774))) (node (node (node (lf 10000343173) (lf 3195259) (lf 10000343173) (lf 10000343173)) (lf 12013854883) (lf 8560262138234951729288) (lf 7584161833)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 745555) (lf 62129856897071)) (node (node (lf 118207768879251) (lf 16107044943) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912512144) (lf 68725987057741) (lf 2023543)) (node (lf 990879889489035404) (lf 35738356162593) (lf 1013430876934635680) (lf 3326217))) (node (node (node (lf 40133852209157) (lf 15301927012) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 1925315) (lf 1080992019110232232)) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15771984035) (lf 6174572564) (lf 140203773452463)) (node (node (lf 144128933447761928) (lf 139653010145376) (lf 144128933447761928) (lf 144128933447761928)) (lf 3422855189) (lf 1008927827197264028) (lf 16577650871)) (node (lf 14966579351) (lf 811075) (lf 486445941139456068) (lf 3244321))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 15906480269) (lf 1941613)) (node (node (lf 1677893651) (lf 1695939) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 9076798002144061571222) (lf 132507192074417)) (node (lf 6789122479188201341064) (lf 135801968320663) (lf 140202833862875) (lf 16980541676)) (node (lf 53328528744465) (lf 125907571875973) (lf 61029808365639) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 1216014783430770704) (lf 100066832859176) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 22542605918217) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 7583703057) (lf 14698569883) (lf 2023669)) (node (lf 51129505521685) (lf 11946770586) (lf 123710025212121) (lf 3187075))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 745551) (lf 132506789404901)) (node (node (lf 5436088337) (lf 13087719478) (lf 5436088337) (lf 5436088337)) (lf 128105521225897) (lf 14698602707) (lf 110620845065368920025317422)) (node (node (lf 100615985488019) (lf 17046683727) (lf 100615985488019) (lf 100615985488019)) (lf 1080969475564830864) (lf 6241755165) (lf 974903)) (node (lf 2080595991) (lf 4362469408) (lf 6778806307) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 17046757502) (lf 40134926016521) (lf 40134926016521)) (lf 6778298373) (lf 6241787981) (lf 7315742763)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 59376849469476) (lf 531476438915366934) (lf 1974385)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 294932) (lf 1826911) (lf 8389615707)) (node (lf 35736342749213) (lf 1859779) (lf 486445941139210276) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10847144907794660253730) (lf 647239) (lf 68726792478821)) (node (node (lf 172051) (lf 15033983072) (lf 172051) (lf 172051)) (lf 11745452199) (lf 123709622509769) (lf 132506789224625)) (node (lf 7969822190145161576584) (lf 9076626847213796245654) (lf 140202833862815) (lf 2089087)) (node (lf 87046200935750735069642768) (lf 1026932878448541828) (lf 4353900032388126785574) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (lf 3422855203) (lf 468418346611146760) (lf 57731273269289)) (node (node (lf 1302663) (lf 109962437656616) (lf 1302663) (lf 1302663)) (lf 3837138962656239321096) (lf 132506252353737) (lf 1135039063399416036)) (node (node (lf 47832446984211) (lf 14362001487) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446929) (lf 68725987057755) (lf 2023651)) (node (lf 86322065875085) (lf 69823350956079) (lf 123709890961569) (lf 3260675))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (lf 303139) (lf 12175328519692063703106) (lf 132506789404841)) (node (node (lf 11879456909) (lf 117659958689846) (lf 11879456909) (lf 11879456909)) (lf 8560081976655523119240) (lf 6241804357) (lf 140203907735787)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 417811) (lf 139103322218715) (lf 7986798679)) (node (lf 6375596055) (lf 12953518240) (lf 15504023779) (lf 3326223))) (node (node (node (lf 9740205152083120300036) (lf 105563317338136) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125355601207458) (lf 7315496973) (lf 4501501009324950700074)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 119311441748167) (lf 508967238281003056)) (node (node (lf 88520954929289) (lf 138554572243056) (lf 88520954929289) (lf 88520954929289)) (lf 34638307581975) (lf 53332690001951) (lf 2072701)) (node (lf 53330676293663) (lf 6778593349) (lf 9003074085041039229124) (lf 3211583))) (node (node (node (lf 1946296333) (lf 10469531676) (lf 1946296333) (lf 1946296333)) (lf 100617059377319) (lf 1695943) (lf 62129722662989)) (node (node (lf 204821) (lf 15436636262) (lf 204821) (lf 204821)) (lf 1450033) (lf 123159866687688) (lf 1085498367650955440)) (node (lf 1270064574955216914) (lf 106115288719513) (lf 8265145767599913156766) (lf 69826438225983)) (node (lf 106113677910169) (lf 12027736546106405347394) (lf 9076870068535266394310) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 112159850864772) (lf 117658213859356) (lf 112159850864772) (lf 112159850864772)) (lf 127005875364007) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 6376104027) (lf 1007715)) (node (lf 14698127515) (lf 101717040758936) (lf 53332690051105) (lf 572022031244836926))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 11208532131) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 101716705222823) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 10256777044239291965458) (lf 15302516836) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607913) (lf 6510321741) (lf 1728691)) (node (lf 990879889489084564) (lf 11732696719620923834398) (lf 1013431976714764448) (lf 3178761))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 6778331173) (lf 1794255) (lf 132506789159081)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 1342130966160039970) (lf 6174687252) (lf 140203773485287)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 139103322218653) (lf 17114783927)) (node (lf 14966595743) (lf 565315) (lf 1876069) (lf 3195163))) (node (node (node (lf 110511187370117) (lf 13892780056) (lf 110511187370117) (lf 110511187370117)) (lf 56627600613411) (lf 15906480325) (lf 16040943787)) (node (node (lf 14161240211) (lf 647235) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 122609976533143) (lf 132507192107217)) (node (lf 101715631349897) (lf 531458844581478422) (lf 105785658228184424664121374) (lf 8389492828)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 9003074085041038983332) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 44535120453641) (lf 57731273498697)) (node (node (lf 647185) (lf 131951865233436) (lf 647185) (lf 647185)) (lf 8486322024707295297670) (lf 62128917192721) (lf 132507057873125)) (node (node (lf 85771907383428) (lf 117661166649416) (lf 85771907383428) (lf 85771907383428)) (lf 7583703081) (lf 14832853203) (lf 811059)) (node (lf 981871590655615122) (lf 1458330) (lf 53332622934048) (lf 17114710238))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 15235080355) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 3288473609) (lf 139649252048936) (lf 3288473609) (lf 3288473609)) (lf 128104984289445) (lf 679955) (lf 69826572574767)) (node (node (lf 100615985504407) (lf 16107823216) (lf 100615985504407) (lf 100615985504407)) (lf 1080969475564880040) (lf 53332555702301) (lf 1040503)) (node (lf 2214846487) (lf 4362584112) (lf 1859683) (lf 3178765))) (node (node (node (lf 40134925950981) (lf 15436144742) (lf 40134925950981) (lf 40134925950981)) (lf 303109) (lf 1925339) (lf 1080992018976014504)) (node (node (lf 1204243) (lf 109964048269376) (lf 1204243) (lf 1204243)) (lf 128654538793122) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 409636) (lf 1135030266232520860) (lf 1144050110474928310)) (node (lf 999887088878043286) (lf 1614019) (lf 486445941139456036) (lf 3277089))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 56628540137507) (lf 8707854109071898083468) (lf 62129722712165)) (node (node (lf 1677893651) (lf 14362001475) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 9076770979996205891734) (lf 132507191877809)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 123710025195679) (lf 16980541660)) (node (lf 53330676293657) (lf 125907840311429) (lf 61029808136231) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 8264866511433774596240) (lf 468418346611163204) (lf 62129454243881)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 999920078253867162) (lf 2007267)) (node (lf 144131132739452940) (lf 35738356211759) (lf 123710025212113) (lf 3195139))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 2751766563) (lf 876623) (lf 128108608659657)) (node (node (lf 5436219409) (lf 109963377180726) (lf 5436219409) (lf 5436219409)) (lf 128104984289417) (lf 14430134419) (lf 110621361578709332567638062)) (node (node (lf 118208171532435) (lf 17047347326) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 8389369885) (lf 8523800679)) (node (lf 4228112411) (lf 106115288670369) (lf 7181492323) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130211) (lf 7315529805) (lf 7449960547)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 59376849469452) (lf 531472590289027094) (lf 62129856716849)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 53332690034775) (lf 8523833451)) (node (lf 53328528793629) (lf 1613893) (lf 130307497681093) (lf 3326247))) (node (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10847144912193109418018) (lf 778319) (lf 7315742821)) (node (node (lf 1946361877) (lf 15301640259) (lf 1946361877) (lf 1946361877)) (lf 16040452267) (lf 123709622509721) (lf 1085498367919587536)) (node (lf 7969822190145161560200) (lf 1107986675685179542) (lf 140202699612375) (lf 69827243663455)) (node (lf 88521357631641) (lf 1630279) (lf 4353927054535982366758) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 6644080675) (lf 114912455614661) (lf 7584161893)) (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 468396903785332744) (lf 123709085524113) (lf 1080994218402152652)) (node (node (lf 47832447049751) (lf 14362992726) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 53332555816989) (lf 2023635)) (node (lf 121506572230805) (lf 69823350956063) (lf 123709890896033) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778298403) (lf 1695949) (lf 128108608430249)) (node (node (lf 14026940557) (lf 123157516910646) (lf 14026940557) (lf 14026940557)) (lf 8560118005452542083208) (lf 6241804309) (lf 132507192090799)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 123709890977949) (lf 7986798647)) (node (lf 6375858207) (lf 12953452704) (lf 15772459235) (lf 3211543))) (node (node (node (lf 84122371432581) (lf 10201096216) (lf 84122371432581) (lf 84122371432581)) (lf 125355399856260) (lf 14027432133) (lf 16040960235)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 122610110881991) (lf 508967238280806448)) (node (node (lf 119307817394327) (lf 139654083887216) (lf 119307817394327) (lf 119307817394327)) (lf 279253416822489110) (lf 69825498701855) (lf 68727664902236)) (node (lf 18143888220177) (lf 4899512325) (lf 9003074085041039229092) (lf 3244351))) (node (node (node (lf 9887797112474236461060) (lf 13087506460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338443943) (lf 1827023) (lf 7584194661)) (node (node (lf 1946329093) (lf 16107044931) (lf 1946329093) (lf 1946329093)) (lf 3288719401) (lf 123159866687640) (lf 1085497268139327664)) (node (lf 10671595675) (lf 101717107875993) (lf 9371954918371161129118) (lf 572024230805094494)) (node (lf 123705863954585) (lf 12027736550504854511682) (lf 9076870068535266394278) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 1646665) (lf 1908841)) (node (node (lf 112160656195725) (lf 123155772080156) (lf 112160656195725) (lf 112160656195725)) (lf 6715398561535624495238) (lf 53331750395921) (lf 8389501029)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446959) (lf 8255168603) (lf 1007699)) (node (lf 10671579283) (lf 105565532782744) (lf 53332689952801) (lf 140204243271902))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 2214731789) (lf 126455112319016) (lf 2214731789) (lf 2214731789)) (lf 128104984289447) (lf 1728595) (lf 69826572574827)) (node (node (lf 87421443301523) (lf 15435874383) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 8389402717) (lf 1108019663920054450)) (node (lf 990879889489084556) (lf 11732696719070564040734) (lf 1013431976714698912) (lf 3211529))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (lf 2751766533) (lf 1925327) (lf 1080992019110461608)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 11745452195) (lf 5503483924) (lf 131407411994799)) (node (node (lf 18143619768341) (lf 131956428636256) (lf 18143619768341) (lf 18143619768341)) (lf 1466531) (lf 139103053652125) (lf 16577781975)) (node (lf 10671579287) (lf 581699) (lf 57731139018789) (lf 3244315))) (node (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 15906611405) (lf 15772442795)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 9076798002144061571270) (lf 132507192107185)) (node (lf 119309428072601) (lf 101717107859607) (lf 105785658223678075989245982) (lf 139104664527069)) (node (lf 53330676293661) (lf 125907840344261) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 57729259986953) (lf 57731273498665)) (node (node (lf 647199) (lf 138548935098396) (lf 647199) (lf 647199)) (lf 1384489) (lf 101553310987325458780586000) (lf 139104396091627)) (node (node (lf 85772108734596) (lf 123158724870216) (lf 85772108734596) (lf 85772108734596)) (lf 4362477585) (lf 14832853147) (lf 679987)) (node (lf 1286173) (lf 1392794) (lf 53332622835744) (lf 140204243271902))) (node (node (node (lf 13221568645) (lf 3277179) (lf 13221568645) (lf 13221568645)) (lf 15235113123) (lf 8560262142083443753096) (lf 7047028777)) (node (node (lf 5435957257) (lf 105565330604086) (lf 5435957257) (lf 5435957257)) (lf 128105521160357) (lf 6107619411) (lf 69826438324327)) (node (node (lf 118208171548823) (lf 16912449615) (lf 118208171548823) (lf 118208171548823)) (lf 1080961229026295952) (lf 68725987057693) (lf 974951)) (node (lf 4228128799) (lf 4362584096) (lf 6913040483) (lf 3244301))) (node (node (node (lf 22541666230281) (lf 16107233392) (lf 22541666230281) (lf 22541666230281)) (lf 827429) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 1543675923) (lf 12885549120) (lf 1543675923) (lf 1543675923)) (lf 7315267621) (lf 47834326425623) (lf 9372026984762365821102)) (node (node (lf 13745371906056) (lf 131956697071716) (lf 13745371906056) (lf 13745371906056)) (lf 409620) (lf 1135028616763637916) (lf 8523849851)) (node (lf 1318945) (lf 1630403) (lf 468429893160960036) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 1695823) (lf 68727060930667)) (node (node (lf 1946329107) (lf 14362894422) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 9076798002144061472918) (lf 132507057856721)) (node (lf 7969822190145161576596) (lf 1107986675685277862) (lf 140202833862871) (lf 16980476124)) (node (lf 53330676293649) (lf 1026932878649893058) (lf 4353927054535982596166) (lf 3260743)))) (node (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 468414498119122952) (lf 7047274569)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 216195324652584968) (lf 114912724066449) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 1810525) (lf 2007251)) (node (lf 414348759850450956) (lf 35738356211743) (lf 123710025212065) (lf 3227907))) (node (node (node (lf 11074183301) (lf 11275395112) (lf 11074183301) (lf 11074183301)) (lf 2751766563) (lf 745539) (lf 128108608659625)) (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 6789194545579406164104) (lf 14698569875) (lf 110621361574202983892762670)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 450611) (lf 68725718491165) (lf 8523800663)) (node (lf 6375596059) (lf 106115221553312) (lf 6913024035) (lf 3260687))) (node (node (node (lf 9740061028098951421956) (lf 92369177608216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905424130181) (lf 6241755205) (lf 8255299691)) (node (node (lf 3025491222364862709779) (lf 125357211287616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 59376446767116) (lf 531476438915268630) (lf 62129722499121)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680295) (lf 69825498701915) (lf 8523833435)) (node (lf 35736342749209) (lf 5167980613) (lf 130307766132933) (lf 3195179))) (node (node (node (lf 7379454317793767399558) (lf 100066027552796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 100616656707747) (lf 909391) (lf 8389501035)) (node (node (lf 1946361877) (lf 15302418532) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 119311441666201) (lf 1085498367919587504)) (node (lf 1269787) (lf 1107986125593821334) (lf 122610245099679) (lf 69827243663423)) (node (lf 106113677910173) (lf 56630687899719) (lf 4353927053985891008550) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 128107132035271) (lf 62129454227529)) (node (node (lf 1695903) (lf 13892911144) (lf 1695903) (lf 1695903)) (lf 468400752277372936) (lf 132505178546321) (lf 1135037413930598604)) (node (node (lf 10256632915856673923090) (lf 15033172047) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849705) (lf 8389369947) (lf 2023603)) (node (lf 121506572230797) (lf 69823216672815) (lf 123709622460577) (lf 3293443))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 6778298403) (lf 1679555) (lf 132506789388489)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034123400) (lf 5570600981) (lf 140203907735783)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 139103053766813) (lf 7986667575)) (node (lf 3468267126628559306774) (lf 106115221553312) (lf 15369789603) (lf 3227927))) (node (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 125355601207428) (lf 14832771277) (lf 15906726115)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 122610110881943) (lf 508967238012370992)) (node (node (lf 119307280507017) (lf 139654889193596) (lf 119307280507017) (lf 119307280507017)) (lf 531458844581576742) (lf 69825364451415) (lf 8389607532)) (node (lf 35736342732825) (lf 55530236715013) (lf 8707908163813707907236) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 1958095) (lf 68727060930637)) (node (node (lf 1946329093) (lf 16107724912) (lf 1946329093) (lf 1946329093)) (lf 4362477615) (lf 119311374549144) (lf 1007735)) (node (lf 120407194837147) (lf 106115288604825) (lf 9371950412022486253726) (lf 572024230805094462)) (node (lf 123708011454623) (lf 127008023060679) (lf 8781695141208057757862) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e1ed84ca958b04c41b84ac387aa132a560c131157f0df41b84abd8c6e177255dc0fb098d2ae607d8350956f0c4455ac1cf07652ace101876f08d606aa558c3250df92abe32286fc955b13e45114aab84ee0dba3fdc24305411e7621d879d0ff52aa602a814e930f1ca42de89870ed12a9e1f585e0954b095c15e85dd0bc2119401783f0937707f44dd4aa38c5a122420c4aa18b761d1c1ff86350c01269e39e89a6953f18dc15c4a9d8b9a1c143af4a9b8c1e2a6613582988c3709ac30d829c952f03ec1a9425f86820e3212dc25b0012097a54ac4670cc2113a06dc0db1527143c0c64a918ec21d7c22c851b0cee10ea547c20d06462a361bf83be9517024c1d387df8f6e20843ef4a898cf21d7a543c25705792a160e28a83818a028a540c6bf0e8217ec3c3856f080104fe2b581ff0b4e1e2c287871f0e8a07341c9813f00220b3253fc6bb14fb1a3c37a4a7b8d7217042fd4a798ad229de25984e694eb04b40514a73866e0d82538c33702c929be18f80a294db1d3c3ae4a6b81d2262a534c5bd0bb5299e13f860094cb1afc13f85fc94c70f544ec4a6186520c8405147f5818a0bc405147938f261fd421d4a5f82620ffc2764a5d8d5215643c14a5b8b5e173252cc82d0f29295e24686e094ab101431e840094a71d3c3af4a518cba1b3c17a838a949f0724288857c949b12a42694a4b882e02bc20a4a4981f6291e1a787858e1e131a3c1c7850dfe1e0a522c7030e121e02521c6c3063e1bea520c203040a235251fc6af0ef928f625384ea94770cdc4494a398e121d8251bc31d076d28d635486d894670ffc2784a318fee10ea517c63d11b128b646b869311b528ae2b787430f1526e61a189b894530d044d94a278ab21e02512c5ad0b9d194e389876c85b30b4416c86530589288e24985aa944315141028a1f893613e42d54a1d857e08941604a1b84f6028a50cc31f057d285e12a82bc942b1a4c2ee4a138cd6145c3b44a118e8a0dc2507c46508c61da2506c27f0579282e00e835294131afc3c449f789f213dc4fb47ef8f8220843f74a0787fe1d1c2764a058e9e1a1c3af4a0384ee005a500c9db11ad27fe13b834306e527f63a2878893f7005c4fcc3cd079e10aa4fbc9d9126d27d639989f3866e0d7a4f8c27b06eb0db438f837493df09dc1a1836c93db0c7413d82be93d70c7405149e98cfa1b8212ec2c1057e089412e49e7885a10ac22e83f293cb126c37e49e387fe18023e2c82d0f89278633e861d0ba5277e29484ca8faf20b43eb49dd893610b24edc5af0c16173a4ecc4a9098d275e44d89110c8224524eac8950422228a4e9c3250df527460e4818c939f1aac35289cd812610ec3d9882d0fed272e1cc83ac939314a40f3858c938f16ec31b85fc938b071c06f813a9387077c1d949c18aa61df24dcc345002d2646335876a92e3150c29e844e818f031c3c686bf1226182c48889711372226c30389910f1526fe29a8760937b0d3411982c093231afc35d86c30e8a22d419b871f0e361c4c420890b11c60d3411989910bc2177416082b908ca01a44bd844f014606241c949719372226c3c686c30d7e031c3038971122e244c35d88411216238c1be88b50c160cdc488878b0e261c6c38e871f069a08cc4c885e10bba1194335844f0eca145c28a8189014601a41c5897b057526ee10780a293731e3435f80c7136f186448949b58126016c3d888290f4926ce0be838c93531cf42f8870d06c51eee3f987a381261e8c3dd40c7818e26844d449b184660d324d4c8b5066e26a444d89ad84820d324d4c8b5066e19044888165849e0d32063c78b134222d419b8971122e1e3435f89130d761b0c351884112161c7c3a189ad039e26a4466834d076608cc17d80c7014607041c98241113625ec15d82b902ca0e0a4bdc2290519031e39e80c7017e1bf4335875f0e0a17c4130897a93531c7c38d8713066e1cf4351884112160d344d482330e0a17c4130826b1136264415d80bf071a070405149ad916a0cdc1a682330e361c4c39e86a313621c142f8826104d6226c4c882b905760ef445a8337069a26cc3b289ad13692646119871b0e261b9c4c849b58a2e1694293890e936708cc33589918bba26424d8c8b5066e0d3c1a682330e7a1d7c3b0866b0bba24442d784bd0e2126b60b4838293532434420890b069a0d3c11989ad135226be0ff8213014526b648789ab8a4e1d824d4c90b11c60404254887f0e2216bc48885dd0d2a1b94227853d0b4d269e135835e934b0f5426349a3864e01a415f49a18e8a1e2a4cfc249069926760f683ae933712842d3497192e22666389878a92e31e3435d878b0e8a25c24cbc4b70e4d26562d78993848a17323ccc00301261e5441687b28f2f000c3cc879692e322d419b89710ed2264c1a649719216238c4b8897910fd264e3498991849e24424c7c4b309e1263617d82ba93170cdc1a74989866e0d424c3c53b0a82113a4c2c5af1307093c2e64981800610ec3cb88270ff125fe074834e92fb000c3d187a092f70aec135889a92f304041a74977841207e405149758c7609fc15f4973844e0b34225c44b002d25c629f8547089d25be13786ab0be125b6269870f06c125ae242852d0b2125a628e85550b19259e4608611118525964b2894d0c22253a4b2c61d0c1625524b1c8bf0c3a230a4b0c3110759) (ReplayFast.packedGroup 6 0x2b7a5bac23315ed2dce25484c2938319e43b244bf8e1612fc2e7454d8cd6145c3b2413f8a2e2d0c09f89c10a9a2d2c46f454d8a2e2d2c2a64b678a2e2d2a4dec111149915364de851710e624645b388c716a60dec456875b0a9a2d1250dc37106de04b450d4b67866e17941ea83db12a61d944d6834d0cd622b411986410bbd2d96098816e937b145c51c87610eca1d3c343887312a618fc4d688ad06fe01bc19289bc965f09ec1b74b018df61bf4233865d089d2a06094810502d5153610182110a99270609f851713822d2c4ae49c18a2e2d3a4b8c6110c52244a3d0c50d0a16139a3b1c46308be10922cec6a3138104fe28b813f0b3a1d8c3d08a03169e22a23d0cb4f11851d8e3d08b650b3a04fc5a18763093625c41a6833710b222e441c821109f216a42b989d594c20ef24b8c49b0b02090451d889f10ae22644ea863f09f22d9c2d486fb0dfa142c59747638a2e1d8c4b88a3b15ee22fc3438b01069928ee1278241114925c635f87410c6616ec2fe8b2900860f3c23d8a808ec728ec5a381010ec619244b8833710b208445b94971935a227c41b89710d1a1e342ca857314c21be25b9c8b91072224c43b89ad066a0e341de817d14c11d8e28b8b750e121d8c3358b7296eb26b40b2889f12e222943468b738dea16543c64a3b88fe1aec5b9810106a60d3c1208a3a96e725c412089ad15ee0cd44598877071a06142a1844e92e322644b88874936f26dc3178617114d2dc61e683cf084926de4db889a96db20dc317884096cf084427c85a90ae6298401f804508592d962ce813f112a2d8e4578a0384822bda2cec7a10b3a280c3a285170f161e242b7850b11a62d9446888cb0a2e1aec2278543161221e258ac47f08fa1e32501c37b13d708441dd459d8e8a1e845a1878b10ca217c28b856f0a16219c5a7886f0f121aec2278543162904fe3d08b43027e1d142ce885b106621941bc878b0b2e15cc1df89b9864627aa2cec37d1372084454783bf063a26842ca85930b3926e64dc8597134126e6465883b13720df428b8b630b2626824dcc37d0e8a018c4dc837106de04a45014b6382ea05cc074813115be234a5abc13102e504fe09f8b430a2e2d8c09f87a10a2e2d945a8c211152b0dfc1dd4a9194d605aa2cec5a908fa15cc0518041007e05ca09fc7a116862a44192813f04222a3209fc59d064a1d6c42c833716a2216419b88651066217c192813f012e084c3c685a90d7e1aec54a86fd08ce113c34f878b0a1e1c7c3a184ff072601b4166897b04aa0aea5a8c86510be142c54a86fd0df62cbe23386bb089d2a5632082ab869a093c435413f864a04fc2cb850b0ae60efc05186c314861be41558a9505f104fe3c686c30d76028c4d785a9064a1e2c3a184ff0c8a1bf4233813f089d1676192851708f2167424c8595151a217c3c6878b0d761d0c22788670a7a2c5642a8b0982022b7a548c8af066e2a444bc887895231e8446888cb0a8614f422786bb066e2bdc0b2823311ae190434685bd0dea17742ca87ff8e261e1a3d0cb430a2e2d445a98b0916ce1e8444a864116b6179411983d5162a177a3d0c75b0a2e2d4c5ab8b6d16d62d4c44e8897167e2d6c08180f30476000c3d087e10ffe2a443b2868b165d2dbe23f84790df52db642b8b69864a0ef25abc54d040e07dc10188571066219419280a316ae1b0c34a85490a161e325b3cb090a2e2d0c5b48b6d16ce21aa5b6c51716a61d6c2a682030eca1a1c4528b6b86fe2d125b4c8d716cf093c5ad4b65969e236a5b1cb4f10dd2c2628b8b0916c50a9e15383b6961308ec12687610eca2cfc345868101e624ac47e8b088bcb1d8438384c28bbf179438a85de96c7145c5ad4b61895213525afc4890dc12d7613e86cb0bf92d6e51c834c96a728e44d64b51968623544348b53114609045a8837b16b32bdc45e4b5781461b0c37b86f90c7e117c2514b5586460f025a9c37f16a31d6c2a6855184060eea2a6c55108821532543c067150d2d3e3408764969b1c0c1a74b4b8e9e1d825a4c5bb16512d1e28b8aee968b0c941df4b438a2e2d0607d8aee967f28e41a74b3d91be26844574b3b8cca0b3259cc72904ae177259bc7130e2a09f436085fc966b0c9c03682be94cf1c4c38a8a66966712bc2aa84d096631d3c3c04b2f8ea61d4421d479190521e4400147e7904e1f9a596c06f057d2cae1ea84c28f53209c3d44b298e821afc2fd4b278c260fdc20a4b2587a21c5c3b6876b0a1a2a52234c1a503421434234854896471c4c34b876896430de44f84b1f89da13bc259857c963b256439e88c696370404577caef069d2c662978760962f1ffc21d4b158cd61d92589c26106ed2c463358770961f0cdc1b14b0d89161062585c7210c092c263a9875113012c1e07a8152960b03ec0a94b0382220532580c7090ec52bfe037842a95fb16d42db898095f7149c2624af98e0e131257bc33706992bd608b81130f312bce124898895a70f6c5694af186a22bbe38784c495db046439f836095d70c441d947b38f66024a574c5af0bdd2b9e18483b295cb093c4ed4ae384fe0dba570c1e707652b7e25484c495bb18cc2ee4adb8912164256cc13706e52b5e39988c68ff31fe421d4ad583be0eba569c5af0b952b4609884ec8c3f0f6c30f85d2959f098414c4acd83da0532565c5cf0e16131a564c3db13b1)) (q (ReplayFast.packedGroup 6 0x316e28c8525162d316635186da98af122c2418c4298ab1a9c4044c538b761b8436f866b0d46176c2fd83d518a30fd420a4a278e6e289a5fdc73517f5313e3cf8c4d8fda0fea625c73d04d6183c2d785f29893189c1ed8aca988f19ac3b74c4580f206aa621c5570aba2732620c0550c5a0a82585cb0b09e1035e256811301ad30fe0098828987b12b42624c3b802a004c005883098731ce4133835e986f19f430f4c358aa61692619c485139930c639084e6985f0c241d64c2d802a004c4154aa380aa2a8a615c8130ac530a62a9878a984f098c11a829c984b11cc3dd83fc98470c443704c218bc2177423283f0983f02541974c1d848a0a8260dc7410d8a17ea60cc9430c4a228a60bc89d112e1e6260ac1c701be050a0b0c2bb02c20ae2604c8f1123e1e62580c4a10b55295625086fc946309841b1811102da0aa40b748178e9e2cc41d783ad0ec206c4282856301621e8c40b497b87861f843cc490789d213ac3a38402920716f439348ff86920d1c22448fb80d6127c06548f7830a097a479c33906761e5a477c18904bd23ae0c5838c91d30d041c548e38e3e0e32465c0a302fa0e3a301c875049222222ffc5ff0e36180a0c5c18b089122ce39f8c08802f213c00b4899909222ca43ec8511131217e419885e906b20e443e4831907620c2417c847105d20b6426882c905720d44154829909620a2413c853104d208641b88209033210440c484588f62952227c845089d1f8642187e0879f01141e743c3907a0f0a41fc04312f5101623d8404880311ec200440388f6100a40ac84510290ff623983fc87f711cc1fd43f988e60fe21fec3c707f90fee1e383fa87f30f1c1fc444f907e113a00ac015089d002e005844e8027004c227401791fe005a459c8f3002d2266481801690bf217c00b487d9166005a418c8cb002d20be4778016905b23ec00b482b90fa005a414c8f7002d209e48380169043226400b481991c6005a40ac8eb002d1f8647480168893112400b43cf879e005a1e1c3c3002d0f461e88016887f10fc00b43cd879a005a1e9c3d3002d1f663f087d88fab1f843ea47c38fc21f0a3d5c7e10f5510ee40a843a812720540494003902a000a3f8c8150fe11e6e410879a8fa3209c3e847bf904e1efa3f6c8270fd91ed641687b48b7320b42dc4809905a28c23cac82d0f291ff641688088fcb20b43f247b190521ec23acc8310eb11ee641787588f6b20ac3ac45b9903216e221dc7fd0875024e3dc80928f631ec4049479f8f6a024a001c79f00051e6e3cd800294370df450d4afd96de2c02552c00b15491fde23b87f694a30f2c57e49f988fe29424f3c9f913cd26563078994930f0f4c4c34ab38a8e2aca4b7c73d12dd2cd63228b3496bb1d045ae4a5b8c16296a52ac3cf14a927b61bc89ec8b730f2c2dc46b588ee1ad2248c47109210f961e283e48d6711dc35946b788ee1ada2b3c4750acd158e23a85628acb11d42b2448f88e2123a59bc63b166d1fd623f87f4950b11f454243f1879a0fc203ac03f00e901c601f807080e700fc0394077807e01da251c4790945129623c84a4827b010409e41438082050a09dc04102750506020814092f70bcc4bd428980860a22366c47f0d990a1e0218286851b010c146457d88fa15f225cc3d109710fbe1e683ee8d9f11fc367457f88fa15fa2bdc47d0af510161e7840488030f3c20046d188fe1b42145c0430515100e1e7840296770bd459d40db833a036a527c47d149d271602089c4982712740514c118b5e17c2607c855181b0cdc5df4c0b8e8e0ffc2fd4c09895204642694aff87fe2bfa603c7c10f6f1edc0494a59800629643de4c058e8a1e3a601c33b0672091c3cb47df8efe1b6c182877d0db606f418c83a38fbe0e8a5a6c0fb1699300638d87130bc52ffe13e82f88f2b1e540014bfd8e9e2fc25fdc6a90efd2fe61e5871097ef294c4634bf58c4a18ac4a74bf38d4617c25f8c5270eb92fbe38c838a97db1c644d94beb87b610525f4c3db0ba52f9e38685cc97cb14d459f4be38b9a1c341a84baf8a6a2eba5f0c56f093613cc2d04bdf83020e325eec52716952f6e088881d84c20d8a3fbc43b0d661fdc416881c97b313e424d85a297af13044c44bd58e9604e41b84bd38a161e2a5e8c0410086214c3a28376979f1b0c37c4bcd80321e5a5e5c37b07752f2609884e886db0d04020804306d92f1e0378174978b1c843344bc38d761e225e0c857049221aa5dfc0fb069d2ef607d8af0977709244a74bb9820e2ede031816a976b19743308bb10f112eae5d583bc976708ac3934bb18e3e0e2a5d7c101167d2eb625f84c297570c84530817d071e0e3438f834716761e225d4c78f0d461b623e4c7c901252e9e2c5840909a12e96423855309d12e8e3a1878e974316ec3a38604973f098c1114b9d812607c43e4c7b110521f225cdc747138d2e6607d8b3e972f03ec4394b958e821b143c44b938d461b7a5c8c12f0ae213a25c7c47d08f216a2277c3d516e513a6274871d09dd2e363a383ff09dd2e2e07d84c49713011c0b643a5874a1f7e3ef80928f6f20843db4ad78e5a2b5a5c3c23305752e1619b89a69707143c1c64b718e621ccc45d4b0196e22c021f9c3cd07e52e0631c86bf0df52dfe0e783bc8a9f063c2a74b7d8202262a4d7c597135e2dee361878c96f30cdc4cf4b7781f6) (ReplayFast.packedGroup 6 0x2b45454e1586fa04b40b94e1382ea070c0b84e1186fa09fc15f817502e2070c5374e0f8fa21e7a706c3db148d382e17082dd0be1382613f874906fa0dba4cfc70d133d380e11f825311e6380a703c0ef069d38161a6870d0b9d380e1a780ef0f2938063198dfc9bff04045644dfd8b7637ee39485da9be3081c6f84df98d7217046054df78d7217042fe4df587ea36126f9c12702d537c60fb80a29acb1ca46b24def84062a326f6c529177936f63a283bb077236f43fa4b498c662d226f5c56f0f0d37a635f87410f11379e05780ab0b1d379619b8ce49bc708641a64ddf872a0e5c3d18ddf0a3614ac58b8de18ea219dc3af4ddf8ec21d943a887530d1627326eec1cf077d376e19b8aec9bb3203c2b24dd784ce098c3cc4dd58e7a04641fb83630e1e135269fcd3f06c5374e1cc873913e50a4619b82910759374628d8dcf8ea61d826e6c7610ebe116428d87f885230d7c148834c9b970eb41d98d5f072a07bc4e64dc9862a371e0f783b29b8b072c0a14d358aa634d26e1c0f506a537063d9879f0f2a23cc075834e9b7f2f9c1a64dbd838a1e2a6cccd990b9536ee33987f89b7309842fb4db78c4236d612482989b670e6c1ce89cc9b6318546d0466f8cde1d443af4daf8d5a1a9c4e64dad86a6300c1a74dab805600dc15e4da98912184c51a4da784c217d26d2c3d70829368e3098da18d561b7a6cfc0cf023d367630983f70831366e30487350d522ba26ccc7050eb9195e32b87109b2f1c8438d8ad09b2b04440e781729b270d0c3a4828306ed3646244858e9b1f118c1f94d8d97f61c142f74d8b84820a826c4c4ed163e1c945ea4d6f9ade176a6c3c7b10f5a01f26bec7551af9361625484d09b070e6c18383b09b03035408f4d7f8d522fec3c18755188535f63ab89cc9a9b173c0238d4c9af723cc1a84d798e1617ba6bbc5c10e4d35d63ab877c986712346194d7382322bb438784d29ae30fd426b4c618a3214946304d6f80760fc26b6c3f70bdd35ae1f2897d0fd135a6244862d0dbd359e33e86da821f1c1c69941098212001c0874c41861a31026b2c6930ed5358e18b8c409a6b34d43c34d618b76180250ac6411429357e1cb8d5d83b60eba6adc2f70f1135663f583f89aaf12542364d5185e635426aac0271575354e129835097bf0d245ef4d4f8e72353a6a8c229059929be1938a6e9a9f0cdc1cc83609a9b0f542134d4b86820dc26a4c3f91a8f1fb43fc47bb8be217bc13487bb07f1351624d842e982716942d585731825350e384877e94eb0dec1b78371050a29d268cc6751a3135061a18345079934fe19e833f0f2934f608c83649a771d145e14d398ab2162a69bc6c90f1134d635185ee9a671cdc2ac877c98e71cdc2688c730ef934c62658c7f07ae2732697c2f7050d34b62e5870b098534ae28f87609a531a043af4d27826e12d45034d258caa1c424e7c6e10db6123424289ce95f7149c25487370ab22bec26981470b19348e4798c6d075934862938b989a3f1c5c2ed4d1d8a6a2d2a68dc4ad098d34662d889929a2f06b40dd858c9a2b0ba417082989a2716c42e54d11922a24f455089549a1f1c2c2f94d0d8d761e1a685c7f90b661e5a684c30307360eb2683c3e304962b2a682c2370f29340e18a8d0183d20eca67fc2fb0db533f623884750b1533ee1e483c5098533e623884770db133262d98cc899ef16ec31a85dc99eb32744e649a581d22692679c92311ea2732519c05102a51fee3a38a32809301243fd4235846a098c14c4cf183d21e7a677c2d319db0b4422d807c99d70a8410c829e99d307840a64c8984ea0a7a33dc66d191219ec4044ce792620054005801310f9339607a834e99c71ca4670c6930ed130fe66e8c3e99bf30ec34b88da99bb1a4c34c8cdb925a00540058013002d30fe4a789250d2e00540058c3e99b31cc45264cd78936169a66ac88d0d262222669c2fb077933460888370999f0e841cf87b2999b09245f14ccb91e61fe2664c2390b99331e0ec8cc583720532661c3390676091c65d4cc181f632fe1248352997b2c4c14c4cbb8f2e31b265cc317076532de0f2859098ab1b8462a848d0f6532d618b83ac901b32844064cb38532007c14f4cb180aa0a72657c5190b190a2e14582f8995b11c423b86de9957114c22884ca99530f441e98726994f11c423a858e994b0f944ec4ca3890a14942c54ca1898a115c263480d8f3a203429c480799261ec43db88071026158c25489d9098a115c29c4c9f804e1e543e74c9d87920f142634c638e8e18d46314c9b85f60a6264cc7290ee1325e4078562992b075c0dd814c992712ac28284c4992315640924509895614642ab8508991f29640924c8d835e06c43c04c8b88ee11d43be4bf987922fe262ac6e10db6121462a4c898cda174c1f088088847108c2ee4c8787aa00f2642c89f00160054009882099071f4413a4c818d521cd43be466d8cda16c42e64c7f895614642624c7d8dbe161c3c14c7b87ce18d42ed4c798d221dc216ac2c305a931de08883769877234461d4c2d801630b263ac4990df931ce1fa86a30bf531c6120835298df15740924c6d87360e743cf480189221e4c4004c6b8222053a634c65d0d99319e45c80150016004c41a4c65848a24e2631c3ff0b762a842fd82f70d9e0a1c32e82250bb931860798c5f8206260262ec3db0b9d))) (q (q (ReplayFast.packedGroup 6 0x3c3e3a482831b26055c1b74f0d8952046426a4f0b8e1a1c041af4f0999f603cc3ca4c7d98fa0ec2641cc8318d9296608180f314b2367a5ddcbbb11513c1e57988c0883f107c2fe84049e0b183c31089549e071dac233876c961b014c5864f01834a06a405c808497ef03f447948cb98f21dc434c8c66836b20e445c88cb1be22fdc4718e63118e082c45e81b5071a1c643b68efd97ba2312774c6fb08c21bda5fbc1b517ee232c3b788c503ee082c41c88b91be206147748efd118d3ba63618ee897ef232c0c28839117237c40fb8a6117ee319c34a869708c222fc4628e3d0c0e182c37d86c111812fde3358ee70d1e1c7c4628e6317ed232e4658eff86520ef277ecbdd11793bee12688f29df3188c71bc3db1c6d2756042817f034d232e4ea81b5107222e446583bc9def149c59f4ef5830a069a465ca61064205f446581a70062021422182cd068e0e32779c24f06a5275641c88b913aa06d40be81a49de31a3c3b74eef8f020bac3be4eed85920e2a0daceed03693b8647d849f033e1be43328390836b23142a288bd1dc21ca445f853f0a8e319c32787130a2e063c45b88b11786231c1278aef020603cc1a6870f067223cc261897d0f8e0f8458b85570a1229140da81789dc31dac2338ee09ddb0ea409f4eeb830a0e32774ce630f1a1d0c2bd4ee78cc20e2a772c20700fe06aa771c71907193b8629f8edf8d1e319a76ec953073222fa76dc52b0ec93b6612382370f2d3b5e3a085ff0bf6170c4fe8e1b050d3b5634a868d19cd3b4e2ac84d11bce0fec02c8ed18f561fca767c37b06e13b362b784f50b491f263e481f2934f29144d346278c4e3072765c3370e7a09ac1b14ec9830a145268fc7211a3d3b1e30e86de9a9319ac4c14d3186fe01a40b54a5f80a22c32475c3c71a9103b63a58a5e81af03b406b46a1801a23aa34dc47b08fe17fa199c69b08861a82196c32d012e0cca3efcc8b0fbd196e238865a89931324698480788ea201a2cec7470b39273e65689ce9d5b0cdc55c4e118c7638421ecc3c507b1315e23a8c569d1f1cdc7474daf88ee36ba619c471186525b639f896c9ae71cfc6b94d3d8e7e34f2609cb8f1825390e39b877c988711d46214d798e7635e26d8c2571d59278e1bc89e29a9311d46a44133801a04ca552c3791d2d2a1e5438aa494bf13dc52f4d2b8c6e390a039c37900e50c161828db095a71d4c69540d7867e035a4f6c71f13d918363068ad29d03190c7404e798c8639e2597c745165d37ae3a18dea95a31d2c5684add8b762b7250ac729142914263ab850898f716ec63d4ad98e962b6274ac74b1d2937e631c8df89c031a4c7004c798e5231e266ec69119b9306e2e08c1a908b01144224405808a1012201c04508051b5e49a800b0dad3b1627c8d449d8708a41444ec18b5e183462e4ebf8e261c6c6104ebd8912184c20a4d05869e0d3407e8d049d77014c02687989d73050c0b943df87be094c2e746d7926a005400988268cb71b5c32d4eb789ca137c21348eb8692004400388ea9d6b184c1fb8d789d6702cc05886dc9af335e426a4eb18e361c4c2ee4eaf8e520e3454987709d5b190c1f58e811cea177a755c27f0e923582754c3230da93a9e1a0836e9d4b1d2c72c49e38e92278a210c4f1084213aa4f1c27f0c7a3a944f14d498ab2155c6a44a878c862a1a752c7230e362b8a534c64314d1358631b8d609d471a443b549ed8e4a0da4278407393da09ec18e8073005a0ae2200c045080101ce04b807313d92f565ea80a29d43391c03982bc9d3f0d045974e9d8682097c72c83709d37151c3b74e998cfa182274bc3b907760c746f84e418c261aa4720402b801200ac6d580390582178417785bb05193a5625a813709e13a4e24581ef0b213a46245858e87b30f641ef89809d1f1564513870709a13a363a7877c9d1704445b04e8989721c9a743c67d049e1822742c04100860dca741c2b9005a0afa331c6630e4d2aae1a18aaa9a1f343c26a4e8180ce0fac2144e7f84761e5a73ec68114a5396606f8e588b3b0ffc605859d09cd39ee39a839b0d621dfa73cc0671cef095c1604e7588c21292739c4650df939c635186dc9cdf11941f94e6d8d4617fa735c31111a539a618888d89ccf0ffc2154e658902162a731c6c30f1139862ae87808c1316bc30485cc82670d1409980a29cbf11fc23e87868da319743684e5d821e134a72dc5af0c1217c2099c13306e113261e483c509911b5603682c08cb730cc36a865a9cb3071c09e4e578bfa10843024e558ad61e2a729c5c10d721812728c34305060dca727c07502e539360b7802b02e5392e0048288805f00bc1f94e4986860f3a723c2b901820af2722c74f16312b661a28ad89c8716ec12b8255079e1802616c883185939061fb87370ab217bc382877c950707045414e3f8482224a3aecaf90eb919ce3a886730ebd38f63438e3b849e36fa71cc24f0c3a36fa71bc4c70e16172a71ac8f30699147628e85570b1938ce3aa87109c6312242c54d0b8b62342a717c6a90be138b62978e2b81ea2cfa70dc7411c35373e2918dce9b770d4c1a680ef01fa1c2419c8a390f2e1d7c29185371b7538a612786871c4f0d34712c7090ebd388e3358e218a2e1dba70fc51d0aae162a53ac74914e938764cf85cc9c371b2c3c44e198a522c6a506c37d1419052e023814a9c2f) (ReplayFast.packedGroup 6 0x284146883f045527b64968f3d126a227c1bc8f4f12521aa43088aab08f611e423e8f6d04c2396c2f885f5124a1c143858c81171e219474e8e9513da20541b88e810222242c07d8abb0816053a74ec89f06f23a725c7c89f06f23d3c4948f3d126a3dbc48e855907ee248448584f9171d3dbe23d847d026227b47674f6d913e0de47534f4f913e11ec23f827f06de1c8c3024f319e9e3cc244fc04f113d3b6e1fb84d08f3308643cc467f8cfe3b6a585c67f0ec9013e027892d0d022c2a7b1c11b0f293d3e73e892c998f080c5e54b0b809e11f423f824114a624d46028af71171272e23d847d08fe2c2a027c04f125a272c468828f0da6028404c8cc7070a0cbc1dc4cc7809e22e47a78cc7048226227a7c04f1e9e22e2663c93101e6040c6638921028a013c45c892d0c56239c394876b0cd60c341208235846a1b841508791091212343d28058998f272c4688931088a111c23c847d087a3cac1088c2d1ec2169a027c35513962344498892d0c560a3c36988e708de1114050809f0132111c23c847d08fe1e341a08935071a0e2c19782cd061a090400882990542063479589211e8e21940278cc71ec608bc49486a904d21b6c3418d7e9ec724b43a587491ec62472752c36f1d4a0dd27a3c37b04060eda663c92d0c560904186829905ce0a844e5804f1e8e03ec6634f158ab22932682c51715bd300e0f0858c939724c44e58f6f1172341479e893511ce11bc6818c6d177e300c78a422f88f611fc11782290c0934162238445087a3cf449a8341071a3db42c0892d062e18ac23d847f076634140f180ab016630b414f86df0dc2151413086a90cd624a43b887490e2a1812682c445073a0e6c473846f013e31b43db87b30f9a07cc0c7818d019a3b646828bf797ee0d4a707ce0f04e93dbe65a892c9edb24b418b83ad1e7a24d44968921062e239c23783b303de31b478a82471db223cc7b5c0f3069d272e798892d062e272a7b4c70719013d9e2ac89c89ecb08a41434f6394ba24a2583c1e1160d3d5608884d69ea7300c54b4ebb8a4e2d4a5b7c12906e524b675d8b6f125a11e423f86f49e4709a414f4ac58e962b1275dcf231d7624c47aa8b6f088a111c21e8f5f185a3d4c7b0c51716353d4e23c8b6f08fe24b47a986f89ebf15143b74f5d8f1a24d2566c0fb15993c56473846f1e2a31b27adc70f06993d5e05a89cc9eab3c8c4968f371ea91ea602c87a90f3d3d56490860711ce11bc23e847f1eaa22e47ab8925049e0d341a987090e1a2f9c2e786890cea3014012893511e61fe42ab87811eb331b46e3c30f1b8d3d5e30388e708de190431f889f121609044d6830915ce0eb414c82a103de076c173804d11e61e7a7aac33715ee26b41278f549d773c8c303892d11ce11bc58a8e29126a2494320863f113e242c6848241135a0c2419c833b075a0a841ce8eba9eab2494320889e986330c43024f5388f211f417d83b3039e169a7a8c1ef0f453d2e135835c9e472dbc496847908fe2344791889f064a1be2791cf2311722dbc496847908fe1be47a5826b125218cc7a7cb7912493d3626785f29e970bec3038f4984820a627a3c46f07453c8e4688f2310ca3d1607d8c709e47181c7a28f2312613d16496847916de11fc37c82fb06f6090414c82611d4e3d0e389876a9e472c5449a837b16963c8c1dd4f3f86f63c863a581311a952dbe222866b1e422dba79bc72b0e5a397c49a4b6f925a3cdc5b7866b124a09143038f3f0c722fa44854f3f848a3cfa79cc24915393cde5b78f390cd611ec23f8f37124a18947a1892904923d143a485fb0b5a17327a2c69b051e0284143822b84560e2a7a1c9250492296c4924f378cd61114790ccdd1e4224c25c7c211171d3cb6124829c96df2dbc44f4f29861e27325b7c92d08f211fc5b788d1064a3cb437d89250c763cda5b7c92d1e5219ac222844716de249461f8f211da92dbe3358b6f126a397c3a08f379e6a24a25b7c24f14b624a431d827f16de22e417d89ca9e533cdc7944f4190120bfc18787b29e6f24b479b8929088a111c79a8c3e9e7b1d1472f4f39925a11142238f29187e35443358f39113e091479e869b1e7d3cf644f866b1e793cfe52d89289e7b181c79dc99f13253ce679a89291e6f18ec34d4f358cd63cce1278a5a9e632c5449a4f2f861209041694f2d8c820c945b74f29926219ac790cb151e410cfe19f811306c52c2e3a38b0a9e471114223843d0422080c490852f18593c8652989348cb7151c29f801480a30d1c23f847d08f2239c46889290e5e1844793871b0e261e3449a8f2b12421aa4791837906fe3c8445c88650e0e1c2c74389250be217bc4b78bfb0efa095413083a10aae08c4161865b0cd61a0c33885e3188623ac61983d500a2106a32dc6db0cb61b62791c47f08fa1e3449a84791e563ca4389871b087a002412a8f230cd63ac42f1864307e13cae10585450b4d3ca674389249e4724843088f229e4f234430883471cbe24d474389250b7e09543948727094e3c8479285170a8a248426183d50bc619ac7914f258e521db2791c2550d520d1c36d86d905f612244858643071608a415c4f2186fe21943b68f1f8a2e2e2a78ec2611d4d3c6e29387649e332fd44544f1781f621aa78ac34d1e270d4c08188f286cb09244a6435d86ca1c0c1ae4f118f9607ca744c0111d11)) (q (ReplayFast.packedGroup 6 0x16ec3198e0118161bd437b8a0f0192128a7b7c01310bd3db60b78175025e01a40514f5d872a0c1c1d64f4f8402028a79ec00b002600544144f378dfe26aa4bac90b12e93cc613f837d1d42028c39186cb10893cae37a8f2781921bda20ecb490d263804200841d15113b5e14186009d433a1445c4a1784ee285a74ec25700fe00f274bc6a30aa61e3274ac06b0145111e45f88c5088e230a58ecb1d0e6a1ce44604e6d86fa09fc1ba4a878c6e2a1a589cb13052d391e13083f51cd924c62ba878a88fb0de413f8ad913c618dc23e8d2b00e6391c38c89309ccf08cc17d82b8908b181442285fc9cbf18a420a4e5d8c761afc2ff4e5b93620ada724c53f0a8e319a708c0431d4d383e34885e29be31cbc398893a8cb71bfc381834d0cb61d7a6f5c72304fe18047418cde9b37366c4a78623122936f61a083769b3718a430e89109b1309fc66f8d609a0312d43934cdf868a392265bc4f30b513106394854116052f560058013002a20ba5dcc0130016005444c4bab848231025d1c62f0c4a24425c7c00b04b12c96009801510592c7e35f89fc962b004c00a800b10592c0e34c876895830ffc35f86391dad2a9635f8dea953f0b9c7074a898d7e18e437a4a838c722ca253ac015103129be46d868f19bd2986317862b1229286e34b84950de927b636180a2939736f44fe49bb92961514448465b8466196a4dcc26106e926d61ea841a935f1afc2fe465b8cd61772027c04f0cb5261e02789b892ef013c5414935809e3a5a099c04f026524c60278bd4925b013c5524929809e3622492c04f1c2124860278df0923b013c53a490b809e29ba005c04f0015004e0278012802b013c00a48e7809e26ba468c04f175522e60278a1a913f013c58f4883809e2c92432c04f14c1205602789868e9b013c4dd40a3809e028a275c04f12ed019e03383e91ccd125e52784ea80c301841f48497085d1a6e6958a9e88ff18f41ff8a6688fb18dc2dd8d2b150e3a8223dc0c301920afa23cc1111a9511be31085cc88a702fc03844478dfe2a22222c04513f510f62c684530b1d08be088822b86820dca06bc3db1575013e79b804e813307b4575404f809e234444f8099123a035c115893507320e6c1ce88b9042a08bc43242b587aa10a2117c0fb125a239c237821b977e2a5c387821b098e009c6e0831b1a0108ae23e847f174508563a583411581026602788d1125a02644b040d7809e23444b0892c81430c6c1d840998952013c4688099098a32842638517125a3cc449888e708de11f423f831113160d3c1a983b31172086c19d8027049e30143c88797124a24d43f18c9918da0f9433580b30c521b8204cc101110603ec23e847f01323d7204fc1ef06360eca04cc0e91e6210f402788d11262028404c8447073222e41a0838b013e0ecc0e780d71242151416681ab0012021206bc39d073211bc2ac81ef19b231b43df8d9e813f0c444964051891a32da027c04f00a221944968b15126a1c4c38f8f3112621dac3b6866b01ae1d1c49486110d521b6c17d83bd013e0264115821503320e32115c1cf10ca3cc4498847b08f211f4795859b1106040458184e881af1c4c48e80d712422c5449a891d0ab21c4c7988931113e11ec23f876d0a2e16340e783bb077a0de415982a50bfe1d3206bcf31126211e423e8f2b110603d4682876c80a32c5449a804f113e0dfc028874b0e92247449480d7125a1aa430889210ab234cc38287070be2134c089c26101bf04441ba40d796a2227a028c04f113e0dfc38f83a91e6224c449684450142027c223847908fa0e2c1c68d51059a00440c68f2b040601441db869b0c7a1d1c15a814309f605ca027c0a1088e27b41158e5f126a013c06f80d7113e0dfc222809f02260e2c1a38349031a20541018bb8822702842238113045e0b32089cf3112620ea444f892d088a028404f8447059a0044028818c81bf227c1bf8f3112620ea449684450142027c223847908fa044c60a80df031a3cac1018921076e0bec485838b059a08bc028490b925a11ec23e847f0e461c9430284e7125213dc30886a912161c8624486de8227028422380d7871a0e3c1a382cc809f27b404f804f138a04ec070838c809f27b445c8e5f126a3cc4498822b08f611e423e847f009e24a44e586050e2a035c79585011105035e48e886512421564459404f93da08ac72f8935022622e4432892d0c221aa44d4826f04da035c48e8eb5009e24842ac8e5c809f27b445c8e5f126a3cc4498804f08de11e423e8f2b110629cc07a83a11312053c0a680ab003e26d2280cf610ed9035e43288b907523cc4498892d0da6227c473847b088a027c04c847d099a2e3c27484f102ee140425a840709e6063479380d7102a00646d8897d124a1fcc1fc8d9a8227219445c83a91e6224c449686d3113e239c23d8445013e026423e8119022624745c784e909e2272c28084b51252101c279818d0d523c9c40a80191b6224946cd8e5b07f209b4153c97d0fe508ae4f6822b088e354444f837f08f61114050809f08fe0e3c1c58723068e0d24146818d0bf6080c153422b84c222e4432822b123a0464587422b913e11ec23e847f04562e3c4e2850109e218f43908c0a971f11ec04f847d071a1c941a4813b09e11406798893108f6111404f847908fa271427484f1096a063479585008457) (q (ReplayFast.packedGroup 6 0x20223f7c51b0a5619447c687f680ff01fc3f788ad15ce24cc482840706aa0514728c1db03de0c2412089ad075a0d4c19c833b1516040c3c882e70f4a016414b47ef9aba13dc20385e706aa051472888a10ab2386c66c83fb0fde03526aec39d1ab903566cf811f01aa0d3a728cd0909ee101c2f38e8f07660ebc18a839d1ca13a3e684840703b607bc728cc4f1b12386e2ac8d849b1323b46c44c4f88e6313a6c4c91b0f3e090478989ac9b031d545134d77878e3a3c4764d018b1a10f428c88090eaa34cc5138655073a36043884c539c322f744474bf797ee0d3203fc07f06aa314a643c463190d314e6298c839c322242629c5e71c3221fc43a88810c5e0c2412089ad15ce34241d68299067207bc64141238612090457383ad0532076c0f780e785ce2a2a03fc4fb00fe241449988ad123218bc5d6895301ce3aec4af40e78e921ca4680895d0ed612247c4407f89f604c4091807f02c632ec691407f82461d2427d813101ce1c6424b8c5302d201fa091c0e70e9213ec09887190e2e26cc0918163020a041c65d8e85079e11242be84f0824704c46c981310e522f7c0918829103220841e187e10e0718945d641238e521c640028a7704b61c0a073c4fb0262039c0b18105020e048a691cbdd163d32ee3a48e5082471d241a0822b1d0a0a0c65440e79976059c0b4812300ff13ec0988d930e92039c27d813106822f74480892f10a221f453b8019014a01fc0d581a10a1e1524231845f007a032c11982fb1a460d3264dc261193531862a380830355048e65d816709f604c42668bdf1b26048a1efc63307bd2eb612483db0b9e2b1c62485b10b663182563c3db175a2b1a552c341000a29dc03f81ab0a2e14fc2a3800b0b822a94751825a82470d043a48355028a35dc68489ad0e120ce419d8c8b1b12001400c8a77014a01fc0d581a10a2e05dc67d879511e61ef43d98c6d024615740ed81be9b1332a402183769aef0d043a4889d112e226c4108005003229dc03f81ab0342145c29f854702ee3214284864f0b8235dc55284a70466130c1a683d71995314e27d813118a532ee27d81310682314a643ce010d260fc401d8adc98a71d241b84bd186fa09fc3a4863b0c021c8c1b74ba991423d9c43a4b4d9dde1fdc3be4b1f820a041c43e4469820a041c41740e7868204a40c080e7092e11a2069c0d30672040c65d4ad787da00f2552c7490e4e29dc253805d00fe321c261470384021c0a53bc65b130726cc051470380ba01fc0d5803d0a8e0fba32dc749050a0dda24bc16706e104de1a284b5026e125c07345a38b863b5a016c02d007610a21efc9f90ed50aae1558df10e5e1ccc4608b4d10da04c439583df088f0df46a543df85561cbc7be88a685571ccc56b82ab07be2dc455288c30e660f7c3958ad716e22d3442c82ab0ade20e438186d30b46111c3c3834f0d9604043a688770a8a3b322d1c73307be1cac56b8b71169a21647be8893130622d431482ab09ea15bc41c86ff0e0616ec31b8b5d0e9a29dc462834f0cb61c5c3b084e70a2e13041fa8f810b4529de2b7878718823b343628f9087bf1cac15583df15ae292e2b7878a9263060407342ab8e6624c41558f86926324c41ef8f7f05562d3479b493185563df437f88ab1356228a23ec4171496015a1efcb4d0e62219c7be88a106fa2b5c395847d1cda0db449e812d1e6201a44ba42ab8e660aac3958ad716e22d3442c8f7d112620e41ef88af1c362a3c7bc878a87bf0aac39988bd0e661cac56b8b71169a21647be8893130622d4398872f0e0237a449888c3117e258c1ef498389ee0ffc037863d15fe306c216845d18ce15d453b49319bd2230c31b8729062224c445a86290912314a498c63709ee0ffc0378f7b183624c463342ab95ae0aac4e5898293931c64391827f150e36224c1c2ab130604c47be8ad70e621cbc5a687011cda37a444a88a911462c7c452861d1392226c1efc48907be027c1ed8ed0939304c46c98e6d1efa2b5c396872b09ee03b46938b8d0e4a20842a9857917a20ddc032828501463e0c4e48874963f3df456b8de9026239b445487310e5e2d34381872b0b761ca4030889b0c5212241a78103013e0d34768823307aa13042f1858b0cd6154c5d4406189ee01824c1c2ab15ae1cc46f4893d08fb1cc47be88a104fe0df4380872b1cda0dbc55581290e461c644178a871272187433e898285572b5c7be8731169a1cac43388570556216c58f837910de0db423e89e310d6218433e824f0c3d0aae5a68f7d10ae09fc434873110ce2b5c381872b1bd221bc15586370e522a84430862909120c446294ed1882a106c1fe8ed100ad3e4629d8c669e6f21c479b88689ee31ca47b84f8f807217827b7c00b002a3dba4e5c37b06da272a7c6c09f13993e1e7c388bc9f07041c7c14f8b8a8e002a7c4c66b061a1b827c3cf3711892cae28b8b2a80c304c41ff80ed1a4e18d45508b8d183612cc0218285050615e41e880a300c2002a7c2c10700ba3e0e100816c9f03120420a4f718d263dc2680c5bb0c661ca4680834305061c9c26d86009eff04c47364d018b76214c3498e010e522b7401d88271a82340256bc72d169a21cc398894115ae04c473688ad1efb1c0c4d64b81893e2e027bdc63507fe0f9c2154f798af2028a7bbc3290df93dd610681fb01453dce09780a29ee3) (ReplayFast.packedGroup 6 0x3f260ae8fcf10f23f247e949b989a21c2c4dc85f29fa72c244694fcf82ba29741be8fc909f601bc4f7837504f620ec7e88831020a3f3a7e8c063020e3f3e0ce816b1f9b07d40514fc9842a29727e3c6af1a651fbe3a78b4b1d1a294c6ae8eef0fdd2f364768bf704660adc13082770be220bc2db8bcc9eaf3d5c47c8927122624ec44581e71c0e134c1d781e50e1e31b41a7834d01fa39fa7abcfb30a3a134c26b8707095e11cc7ce87810efa39ec0f3839d0d5e0ecc2c7843d1ead1476486888503ce07946ae83af0736147251fc39b016a35f451f89cc8a3b10f465388851afa1e8c28e877d0d5e2c5a0cec069040205aa0aec15d1f8e13dc6298fab0ab22a940ce4fab97ba24fa0ceca5d033a01bc1be89f113de348c0b586b183ea3d3a0cecbdd10a105760ce81111f8e13dc7d58a5d06fa3f1c0ce8041025204b403f84f7022231f40ae84470e261c7c0ac86b10ab20e340c2876b1e063b9c5ea46b18d6233640518db3871a0e2c0c282c705922f54630882e98fb3a3c49d44479b66156423a840706fa0d0474f80a3014a111c49e86a90c2231f4636836f0fda09841fc85f498fb1aa42ac8e6b18f936ce1be86b111f73a7c05146b1814a3ecc66c891b088e24f43548c8119461e0c3aa87571b65111e0378645121623ec50e82c1006620ba0cec44714ba3f1c03784f706fa01fc1aa8145033a20047e2855909521ac41ce8f91039e07bc0f3816b110203a4636834f0f7e0cec08f84d29f233f2440046b1895215647c881db03de079c43d888109a61e043c186b11f2d3e4625485590b1a14a47c8419d888e29747e3806f06fa28a47e1820102d61c7c1c6819d0ca53f2e4f880a3001a0014007882f1f9315642c685170ca5111e2238a5c9f870db47e14f918ab222047c84fc786823f1a3bac7050eea17c27e3ca5d06fa2b1427d4fc59c32222a7e1c9f101452afe098874b157d31762d78c5c9f8314fc5dc4fbf8906162a7cacbdd12ad3b0e1a0838b06de0bcc7614e9186823a4252ecf9514ba237c46a8fbd97ba23727ddc0b317393ee65ee88aa9f6f1efc06a4fb59bce0a827d9c3c7079223b42ac84d09f6320247d7c7bd01a932f6184824119793e5652e8f9510f2386446a4f9594ba225403f88d90c3205147ca88d31af7235446f8559031e225446c835519b235ec0f84fad9a6617ac3884d7b91aa146429285170c32232446782411e4a235c68c89db0ff20f8c2608d7a83e32b7c2c6858b1a2e367c05987bf0f9607c27cac8d5112a232446784f7119a2eb47ca88d69f5307d40d04f9589ee04c41a089b31e4a3e5429f857c9f2b3c942a3872908061d2c27884b319073a8c61d4a5d80fe3ea47ca8c8314ba04c47ca81111f573a3c4004f9580fe0d547d589331f2a22b27c5c53f1f153eae52e81310222116c74788a088b70d0422d4a5d80fe29747d4c94b123e23c44518fa9110e3d9e7038ed71a123d9a7d4c94b1146251430c891f028a063c7d3c309185e09045738d09073a3e961508fa381561f227d0c3410e963a467cc8e9094bb29741aa8933115a01fc7cacf9512b13e7e2a386d69f2b18641848c2f04822b9c14c81db03de09a45454f159efa3a4252ec3411f2a3c5403f814514b93e764458f9b87ee21fa52ec3551f390ec623983c70952156452e8a270f061d543ab86b11f360ec27cec8010ab2386c66c84731c323e2444548019c3222121d8c473076210f4400830307ee1fda7cdc1db03de3e5a7cccf7d07161c4c165804f0ed93e5e6be87b719421f046cf4f959e2a01fc1aa814508b6229c7c9c89d114212a42ac8f9189a63e266ae80d50f821efc7ac8f889f1b0c3c1d94f899aba1e0c1d786b103de1eda74ac37505e60e2a400c3b1087a163c18a88009b0f00fc74a445b985e0e6c1ce838b0586063c120830915ce26b4797835305a207bc384810308b6322c6c34f8799fa0e742ac8adf19b216346cf81ef0f7e31b27c1c6930c7e17727c0ce1910e93c561a08f150e963df61bb8f7b84520e2a78ac07f1e293de629f81a49e2b1d2c748c37707160bcc1444e8f8ab233626c0cf15127d2c262948b08845f234c2ac827f0e92125c383822f09a52a960888cd889b709fc3a4837d1d4d01fe03f83df1efe13ea24bc55904fe1d243be86a306de1c8c42243df86fa09fc3a4806f0c7a2834119834d066a0dba03fc07f11aa0f7c1fece1910f107960f28e9087bf01fc46a88df1192233c2f38355028a0f7c46684f711a6156470d8cd907f61fac3f987c301aa06b40dc8d811d1d0f7e03f88d511be22545ee88dd1192233c203862f175a13ec46b874902620d0424b85bb0e521c9c25a84db07be010c14183d1020e2a921efc7290b762e841ef860080ff01fc1fe4f679e620ecc1d78f37862a31b2798c1d303c61e7a76bced917ed381e19d8e0687fb252c45183fd110e3b360808c7087fb228c684891f0bce0d540a283fd09f624dc2038ecd07660ebc18a839d18da313c3df80d516c13b360c78d0911e2247c2f381451d9a1f2418a80a71dad3c4e12089ad1bc20d4c62fc3390676317a76bc34107160b0c12082d087fb063c45188f1123e0d540a284cd09ee243c573862f1a123b343e4831500a602cc675829f083209d41fe87f18fe21f4a766cd09073a06c46468cb50f0629143aa834f069a1acc0798ed9103d3a3e2c6843d0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4e1be8131147e01d44ff8107079d11161be806f1372190c50b89fb088a041c2028e131fb126e6094810502e1111651f8075020e0414222404f80ba0df403f840300ea013c49c894d12221564390c61707ee26e2027c07f00ba0df420180751626013c3b6876b0a7e25c466e404f8e42013c23c8c7c809f3c94781876b0a7e1a4466e804f0016004c72088188e4324f4486893b1cd61aa43904b138c820df41a08e9f1d0a26cc051890b00d2080450e82c102e6095c0948ca895a3002c1f84a779f3a386a4dccf55137124a624f842c80eb04c4494405d80ba228c03a894911e2247c3f7cb4b0a3e14c4789407580ba01d44a2807f11aa228c3a488f1123e05147b383410fde221c46a88a3123e3e9c60c85bb0e523c945ef87270a7e12e23f7c8d5114623c448f8f67028a2b44487862f1f4d196e0dc84d287633e1405141379bce0a7a02ec1371f7a04dc1fe8341026e20ec03a88d900fe0174469855919b2044453b8f850762041478788308763080466c811102da01ac05b88cd0356145c589405d912a2324467805d15a203a4466862f175a235c1208f250a2e2bc20f8c513097104de0f88075114e04dc70c8875020e04141a08f0f104107c61d88137826e225c44e807503e222842ac865b0fde22aa32dc13703e222841a08559112e227403a88a700fe0d540a28ba91c3612a452681111366196c5c4889b07f6361c3f587f302da1f0c0e78d00971315645268897113a2c4c28b85250a323c9445283db0c46276407981031a16173c11f87951aba3eba589c4a9174e2dca0f8c1371f7201fc02e8f80826f386409b855906aa051470d8a4d08e6357468480d50f8237243db4137868201d403f8137111622143a481f095a304c41a08b8d149e0e3209bc07f026e3eac1a0807f0e9607c609881f0933f267c2e7489f82fa3ea209bc05d185e2b9c1ce839b03de362202ec34113661d2c09881371f42227c32d8045014608040b6805d1b260f3a03ac07511aa228c30c88f1123e05147b38fa688b7381c76b407580ea116c44a430b86163ed251fc74b026224a45628171147e100a0abc1e7194e1f9a03ac1571e4201d41aa814507623e4a51fc06519bd25a62ac84d28fcf079c2ac83b31aba0ebc2c7843d12d228fa28dc74f0ab22d2c295851b1cf63a346ae86af139a07bc1d980b5816a163a0f8c30904822b9c58981cf1711055e0f881570682116c5ee8e19115621d408381051f32208222dc1f1076303a463843158a2e3c920f8c07503e204440988e8f11a507c603a85e7028a0ff41aa818f062a234c2ac8cd91af607c429388dc862b1d2c7488fbc856f0d0478a407580ea386c239855919b20d540a28f8882b3386c239855919b213347d984a907620e741cd8f8702b2149428c82b71bce3e5c7e389cc856f1464292861907ee11cc2ac82a1053e092412385ed0efa1d5462d87f90f861f9c6cf8ca482b30e7418a8fb718d901d603a88a108b62002054c557195d01d6098874b0bce01d40548341013a0ddc7be8288815304c43a5807f026e386443a80a902da073c57340a98bce04c43a5807f113e0564201407581520adc03a4a5d8e4a337c56842b78bce1d2c098804717ba0ada1b4c5af0c1617ca198c7290bc10ade04e834106ee09841448f9911560c24140c241052d01d603f85e700ea02a43a5813702b30194098874b00fe227c0ac8d86815301fc09880a902d9056666f83cf05020dda054c74b039e179c5ee8ae71d2222aa03ac1310e96100c568889f0e4a027404a81f502da0ddc725807480ff02a44a5807f14ba0854202895906fa386427d8891056e0564083810513de209a15bc06f10a60df40af8129025a0da41b582b7104e27dc50e8a1712160cc24fbc6450c860cc64ae8e8712a50ade4298fd912a60cc415f890b056d0da6037815f02520df41b48aab104d0da6096806f10a60df47ec895306620adc096806f06fa242c15f82c106d200b424f88b88663191415bce8712b9057e1be819d02d605760fa8fc28153057446a88f1123e01fc4a28a5d06fa3f4c0888131025204b40ac815f080a24dc72d84a919b2157c2b082b7110e0404703834f06a627dc3848339004e39ec3cb8c090f8e3cc40bd83b30152065215bc37d04622124303860b1286285c7ec889884630d040c788d51092247c1be8355028a3f5c44c82771fb60e6c555871b1fba0adc11882fb12160b1c1d98331014a1f227eec22707153f6e1d783ad01620bfc3e44fd7831e2124478828f00323f5c1cd877b0ef23f644a185af0e2217c419c833b1f913f661f58e9d1b62242c73c4fd7923e0ebc1d682fb016239e43e489430b5e382a72dc9371092243c30b83f709aa35e4387870b0d5217cc4a382611216396a7e9c8f1123e25141478355042a24dc7e980e909f6101c4fb84a9098a32847ea8abf110e381c290834f06a61c243868339004e39ec3cb897d0f2a1fe43f487cf0d5e0f94138860b0be12afe0838abe9fab0df44f74fd3926e2124478891f06fa13ec037816b0952073c4f88fcd110e040458d83b313ee0d3c1a98ca10a420bec013870d11e608cc1ba82c10ff2098430386af0be13f360ce8fcc9f9f1dec6d383749f931e543e78270957f041444c415d94ba01fc0ae8fc90aa61564469874b026213dc20184f10e4a2afa7e4c15d1f9204440988cd911a5) (ReplayFast.packedGroup 6 0x56470d816f19b113261cc8bdd118a22dc458839b073a22d43178bad117e3c9428b8e491d26193c63684c901e6136e0818ed91c69048e095812286d3013c0a28c2f119e23244578b8509b6101c27b88d31c360fec3f587ed103e0da226dc9f304ce09845c288d914e62324467818f09f62334266862f175a235c25288dd0e9e149c5f88b310efe345c32886a318ae2e842c883f5161a2e72252c8c9119e23343178bad11ae27cc1318a73119209044c480f302061e5479287bd09490a9e15383fa894b145c68b8120892f09241ed8af3158e173c07981030a4a146438283cb1916342a23cc3e116e611642e94445830a3de21b9c6010bf60894697436b81661f2205ac0b101690da62ac8a27148a1e0c3aa875706be20241338ca30d6508c61ed85d3158e173c22c85190e0a16c42d98f0b0ff21dfc17487d104e505be1fd8c4f0fd61fcc0f787c31a01057e35182610bfd05761f185ce82af1c443bb85f0824712d4498407f849e381203ac4ab0acd013e091804f129624cc48281570e9209fc7bf894100fe01bc48c84011ac2254c31183db15922dcc07981030a2e149429385191a16257c6a480750ed101fe027807f0246055c7bf894112963864448837d1372056c4a9815d01d22b241ef891882bb01fc02788df06fa214c4928175156e25720abc04f12963864448812306fa214c499807f06aa05144ac8157128212a40ae804700de246430b83f709a22d8420c855b0222160c24584c501d2367c0b787c11f9a0b6c3db415d809e01fc09188df129638644488157128212a44ac837d02ba145c293895f02be03a47928ef312a5057e1be885302be05d47098111039e080426a80a307ee09ec48c89f7057e0bec1d9415d89522dcc26280e907aa05c40ba8111039e13542c883f50812120421389188247013c46f894b115a24cc4828355028a048c2038e5115cd048e4998355123218bc09140d586763daa02ec5f10e0a3202027c05d00fe013c06a8f7f046224dc13f874902ba221c1ef890f080235846ff894282bb1d241be815d15562afa118c27f0e920df4031823102522aac44c42318e9232ec1b9834511310576424837d1c26146a06ac04f01aa221c4a288d511e2247c0ae422f9ed2134a0aec101069e0d4c384870f1cf6131c01388f31e620ecc1d7830f18d9035603f805d02ae10140278937128a21241be84a9045e158406a806f02ba04b41188943088a190c1b582bf085a10ac485845d08f61292118c60b046203a4779423180de0574096837d137208c206ac07f00ba013c46a822f0ac212a40c7837d06aa0514487861707ee13540888fcf02ba011c20c83af01aa02cc3df8f1082bb0df40ae422f86fa1c84526890f022201bc0aec1711faa2afa027c04f02ba3ef20abc74b02ad0576027805d02ba3dfc1be8fab1cda04441b4415d809e314c027815d00ba0df403f822f007e01a40378479022227c405181f502de27bc691422f809e05747d5822f022215647ca8fb309b511e67d5855918fa1c8423c422f809e125c02e837d00fe08bc0078b88892f013c0ae805d00fe125a28dc175040223ea24bcfab0ab20df47ca8fb30e4211e403784970222136e6c084d708e6146a24bc37d13fe08ba23ccbdd122d08be691817082bb017403f874b02ae314a027c05d06fa013c0ae8f7f045d057602e807f11b2085446983fd0ab226f41be85590e4223340378173040205721b4c55909a61c1c24b415b84fe1d2431b8d2b1419013e02e84db009d01d61be874904fe1c641b7404f809e1ca4389871900ba0df403f815b175211e4098807506e60fd4130836882b7013c39487130e32017403f815702b61564389837d0e32111e6688cd882b724e41be8e85088e35020abc37d147e0414589404f809e1d2c0ad805d06fa055c03788010ab201fc7c88d9519b1055e4008fc514ee3ecc0ab415b809e14743a5805d02b601bc1be807f136631f4088884d171126ce0ad89b30e9601740ad806f080a01fc60483d51d0e10ac322893c82b701746bd855919b204440ad8ca49af71d2c6a0c90d07b63022657c94d0c8610ac50b83eb105926ce2ac805d00de32ba28ec04f00ba14740adc069007e1d2c38f837d1366028c4f88111025205540ad8e8f1b6514763a5851d0ab232be66c8111194b01741be807f02e608040e7874b0e3e26cc7e54b898e3e26cc0b98e951e9d147649c8f250a7e151c7518bd4809f01741be851d009e11e2494c645125111e6400822b8ab211e466c404f80ba0df428e813100fe08ac130804f00ea0fd41b4c3691f89147602e851d00de0df4708807f13722c4c223855906fa01bc1a08e9f1366028c1008aa502e5111e1be806f1372111c49d451d80ba0df4708807f080601d428e805d06fa01fc7088b8898132b9449d4b8986fa0d0474f89b3014601a410089b902ea041c5558ca88fcf0f6c1278aca809f01741be8e1100fe013c5c48215080a2f344a6892311ea22243f38938979b01bc1be8643142e10ac1f589fb1a8204a41b84ba99c3222225c4c05d06fa384403f840300ea147628e837d068215645c4451d86fa243449d891b11da221430b8ae103ce381c17d83af0a3a0d043bd88b906e202940348129179a31b25c4ccd11ead013e02e837d1c2201fc027806f137211144a68b13088f0d0474f89b3014608040b98111088d)) (q (ReplayFast.packedGroup 6 0x35c55d83e30f2a1e9c3de805b011232446f349f387920f1455d885c93e3357c7a08dca9367357c6f08f291b95033e0118a73019e26ca069c0531bad013e06988df1296013c4638337126624144f7c34f1abe26f657b810301e626cc1ca87bf84761efa4d9c3ad075e27cc05882dd0f3126363f583fa926332343e4416983a605a22e8c6a91b19034e02780d3117a0cdc46a8399123e051453985d11ba523ee59c83f090773c0c7e047f78b7a383a2e8c3ad075e0d3c16e80b1035a146e08087c8897b18dc198448b94e224e20b4c7b30f3e380c5fb41218c4638ea069c0d3009e3ef477e839917ba2404497860e81a724c43fb83371192233c0a2812107420e7c069855909522c245268e1b0236146c292851904ce235c4cb824f1a16262438884c10eaa276c2e787f90c463132069c9310fee05a470c88d302420e7c1d083371076232446780d3051e051443c848b11ae265c1278989131a03cc26085170a4a146425e89db1a16236438885cf0ba235f4311861d0cd6029446688db0ee223ec59b8f72931b093c469839f07420cdc467851b0aa61dec3bc89b302b20d8c46681111319122e19b80d30e523c94245853f0a8e0d344668c3b0466190c2de86910bb926ce12588d3066e23244cb824f02b223344d9897d0f2a1fcc3e783f9046209ca4d9c26d04422364388874707fe129c273498d89d22e341fa88d90463182c57441598c462b1a090c8c9119e034c147814513e629cc09085591612386c513811d0f0626340ac85ed0eaa0ba4466860711b2146c31b8c5b11ae1f54118821904e504864698a73066e04840b288d692631fdc1cc851d126235dc30749a78a2e1db2498c4cd0fee051449849978206354a498c931062a0e6428e8cfb0c1d21260798d1a8a3b11dc23a878282d31fdc19b80d3028a05a446788c90a3a13ec46984070ab22c2470d8a4d023a046c42488d7049e0d44081898d073e146c29285190982342c4ed85d107f619d46a3498d8ab227cc3c181590bda28ba424c559149a04745848e1b119e190c0ac839f04ce146a0acc55913e61e0c0ac85ed11b1147646488cf09ee233424588d7049e188c1ed898917d2173c563810301e61a2428c8d0a891714741cf83a11192233c19b80d3051e1ca40908e19069e0d341b18879020603cc119823b04ce000c3cb8f250fa61e7c29f854704e6122c61d86170b2216f470780ab1369147646488cf066e034c1478a730242235c12783db0a39048626688c9028a0d3c1a6810301e608ec3cd87c10242099c68b416982d213ec0378399109235dc322860f12c224aa0b4c4cd028a05a4498c399066e0ebc1a781db020603cc6a78af7024208ec12787bd11ea1e520b4c4cd028a05a44cb8399131a269c498499782d21904498c3991ba60eb457b82611ccd05a60a28169132e24c41cc8849134f18dc4b08954932f1334498898d87320cdc1d7834f03b607bc0798d4f1ba62584090826f1256301a498c64110930e6457b82331ba60eb4130898c8a3b188c28e47a384ae1e8a3fbc04f115e22dc4588e1910ee3574307839b10923b74127834d06a60ce419d81030f7f1e546e387b28f47095441a460f9aba0eb41d782ff061e1e7c3d9860f0a4a16146be87808c1f2bbc0818f090b0723cc264c23b0699034e06984c8894b1564718448792021d3c5fc43fd98661acc3fb8825090e1e8a1b4c3eb0bbd0176354805c849703cc61e416f8692265a0acc9f31c36391c3c140d381a605640c783fc82b3034c0278895115e23244678159028a092c1d0839f02de235c31283690a36155c3bc8497866e092457980f3020612fc261871107c2342a1b4c6251192233c292851904922bcc07981030982342c2e7416f81a621e40b78fbc84cf145c29385828497013c45781450c1e235c31282670aa61564469824b11b20da424b88cc84cf189446488cf0f022914382875506be0d840ae826704c6129408d811d12fa316c28d44a59662237452283610222269c46c88d311f61292307c04f115e05143078fbd009e22bc0a2855911a6154c5c288d906d21292307c8cf1662291446e835f06c2099c79285171a2e146a069ce1901a61efc43a424b8b5e183c1358f4b022213a41fa85f282bb092c0ae4925853e32cc02c436987fe2e34088892481a7034c3df8fb881a7034c3df836886e71ca41b949258e8e0d741b082610e1229143bf85530d4630c247dcb8d140e293c392838c8f7f0a44069c04f1dfa013c43b87bf009e224c45b88b1109222fc12480d290931ca47928ea31c910dce1ff87470c6a16ec63183731f051efe02787be8247041409147bf985e224a0acc7bf11aa228c0ac888711e2247c7b347bf82b20ff40ac87bf1f0120060ed8f508f7f0564148804f1c3221da0acc1590993235402788bd11460a461cc829081a72b9c1a6835303de034a0acc15909923ee228ec9db046113260ac804f11260da61b48a3b15ed0da63948f250a8e14fc7518c8482b305641b4804f115e0e7c1d088cf031e0514264840709ee234c2ac8cd906b6146c28b851d0a4e235c2c1cf2511b91476254862504922bcc79681030982276c769451b8b1a3eec2c544c989923ef2091c3490245132646488cf119a18bc5d688d702df1ca479285470a7e320a0acc369009e0e6445b88b107360e740a284c9080e13dc45d85590952) (ReplayFast.packedGroup 6 0x3ad2465c729119500ae12b802a8eeb00147e846ff8dfe1dd2657c7371c3532b61a08e94992b0df47504c4d8e3e37aa02fc05f1d392bfe27b8afe950f16ec54340678c7a019a587c2ab161d107e20f8400897b16ec25e4b038e763132494c06d1251272638f89c8841b08346984a73855629ca57cc28f136d1fde39487f695b31d146de4a778e8a352a2d1c7490b45259e3498ed491730bcc7b242918c56215a06bc96105062ea42c0877307320e6c1ce8ad901ae216445b88770a8a08145ef829111260c4445c83b30c52258c4b387c9116a1ca43d18af90b7612f405288cb07d629da45cc31107660dac370866b0cfa1dc43948edc852318ac45b829081af2c0c56c828317521dcc1a088b90c22187406b837d042a2b8c2028971111613e40378bdf195d035e1a0885501ae21ac2a289f9193122e61ce839b17520c441a08581192a0df4571836d195a0ecc3e4836b014a1b7c37088b90d5219ac389888b0a8a1dc264ac86306220ecc1b586df0dc21a8c354867d01ad321e3948af896072ea41418ad906822c0c1ce839b190d2c0e315861d10ea22942a2838d0e522be463c8b02990f160464388750a8a0c4444e83b306d61b8433587710e5219f44524c87862e32b47d34c3586760d3a56ccad9063604041a78399116222dc6368efb17ed2b6656c8341186a085418d8ad906fa2b8c080834f0e12322c19c828f07360e6463687d104e2321c3088c9f127626fc4ec4c8782020d3c3868c87137e2764717893a990f0f1c2f98c9e986b0c6c5cc4c178c560a7a5ccc101069e0cec19c8353073a0e6c120824d182d2b6618d886318da2174080834f137e1e1222ac6db0dbe11542474a4d808204e4051431b8636078c1d949bf97ee32941a74283975216044df8901125e256c0b480fb0506028456a851b901a1e0464a8b98850724bc480839b073a086e07d821a82d326fc4ad8283186a24bc4808169118a0f7e6a783af1316321c57b4169925e30d428d895710e224045d4858106fa09fc1d683af07be0c6c18381cf15b224fc2008eab12a205a43e481b1035a293256cc4f502622b6465d8e4d10f9146e5d485810d521dfc3c183ad075e1c240d8831b060e146c1a74c3590e224bc480828f073223141a0821506fa24fc57189570c2230d435487050ef217c4089822e986b184435484a9073a0e6c1cc8ba90b0230d408180f30202330c18d8c6d11e61e5c2db87109987348c1d949bf9cfa24ac47e8b4b0a6226fc07d834f0e1e0d4c55d8027161126fe73e88fd125626fc2b04b3185f608cc1be82c0937f39f43a789bf111a2ea443782051696147c298851714a623f4495828307320e7440b88c3127a0d041be8ae312aa2cc43be85530b4a13e448a8c09987a044c6044b318ef619447d88a4c902f0e6410a88c28ac31d3c3bf8ba90b0215841d682e1102d15865a5851f0a621d3c598877f075a15841708b0c993f217470488f881af21b406b886a986b12a41a783530e1a0ce419d85f104e2327c26340a183d202825c8c74906dd0a0e1418b9112b520363aa875710192e663bf87810d5a201a5c8c8ab0c562ea45c88cb4901b1c1c4064b91925e24047b38c91076324bc148c5811f4d0a0e73e88a9125623f41488cc305050a4673e88fd125622a464882839cfa24ac47e88a90522230c7b3888d0e9e2ea42c0886f040a2e643038f190c322984317895509f216ec3a4828309522d2c28b8c3518e50a0e27c8955127a344409183ff0262010c1418285002e2e441d84b9992563e9a574c34f17321c3c2988ae91aaa2a5a691c36b0dbd346e29e8ec89a0719ac3064169875a0ebc18d830702d129d6009800b14e934062a2876c99870ebc6848cc3199533c648d847708ea390a675c1b10f91332e0eb8cf0991333ac6444cc39ea62efa652c02711e532466818bbf19862a5a643c1ad019d2ba63378ae89907283c1f946d58c8a242c36a80a298fb10144ee4c6f82e609ec3a64c638e52190434988150bb5316e3358a5a98af1c6c33449dd8c8a2772629c3c7079617ba626c4a91db52856349881514290ad615a85ca987b1c8430b83f718631dec6bc4c098e42185c1fb877b0be9301e1228e9895c71d24571429b80b20a6a5d4c77307520082581c18519092be62a38b02901b203457c4a77810a29da5c4c6970edd099e17385f0804300845d488d51712099c12788d6975b14a45784ba98042013c54b885a9713013c5a0885a9673151c29f8c3a96270f8c4794b0d9bc23ca20a8cde702a12c266f08ae9967e0d3c28f8cca959b338c6438e00957f2efc77d8a9694ef14fc77a4a3f87c2132a517c525090a1642307c5470a7e3dba010c60f009e0084434891f11e22524506c0fb13ef0d3c5cc870f0a3e14c41a98abb004e23cc6f087f8804327dc69080fb120200842928aee93ef2f7443840d78e9209fc4e3405b8e1e0ce419d80d70f2a1e9c02d460f809e183c43480fb06a62bbc28b8f25049e250a307c04f13e62834292860f004307b4582899d177e2a5c56683b307320a544fb80208c1f145c0278f2510d6093c0278863069a0d4c19c833b0206183a506c04f13e633f4577824b0206283411d860f8f2e183a506c04f15de27cc67e8103069a23cc307cf590c1d0086387833906762aec01087950f221ef43f183e50826102c2c78e1b18dd27de38783390676))) (q (q (ReplayFast.packedGroup 6 0x1504631864111f505a60538561014201e43f7858109f2087c1d68c3d05f60b140b4888d1152190c037837d142e26e473c8016843f0e6410f82c59186288443b421f89f20d040b4888d11521514643864300de31e45ef8eeb0016005422789fa82d328841718874814f0b140b488ab120224bc7b382c502d222ac1848901125e1fbc2c083b31a120eb41cc839d1f461f240538241135a0ec414b82d106a61c3438786190206087a0b4cd1d0fde160416c87ef058a05a42f485810ef609041cd839d06121d3c39680a116960ecc28f8531191637847d182a10c5e18644708b4c8ef709041cd839d06121d3c2668cf116960ecc28f85311f460a84789862f11c117a62c0889d112e1f643bd41698fde16040b482d98e9e1cb4645877a82d31cb43a78c8b1696145c68e839b073a0b140b482d90e5a322c1cd839d0ac201e43f78581078e21ec5fc8897193a08141a5830915ce2f647d18553052e0a846c2877d04c217a44768aa111f10b163e18931118a1cb43e18901125e0b141ef49318f8624bc16285610fde0d041be83ad075e0c3c17f89311e6226fe08089bf148d24c61d7892f0b021f2467581ad19b22b1449f47c3858a1d3c3968c8b0fde16043bdc74f0e5a34741d683af061e0bfc49842e386fa190427c82e300de27746aa8a17008a242c4fd82bf025231ba162c7ef0ac21cb40b48399058a1cb4462834106fa08543e18ae3127e245c6048956858b1d3c1cc872d02d2158416288b7042a33c2162c561058a1fba165c2cb07150b161cd839d07321cb416c83cb11620d041be82150ef6327c47682c511c12fde29d8ce28ac3158403c80a110de1fbc3948d0119c63d8442a456190c621744388bf70ac1371e0818d77849a0d4a5fbc85d10c621c43ecc39d07360b665a5851f0a622c3406a8a531bc20ecc6bb89cd0ff21f6405385830002093416c45838b061e5a584c3e716112d961d683af17ee0bfc798407980f21fbc2c08b651b8e22fc6e58c3d8a3a1cb41d781b71fb52d9639680790fde160461e8dc711ea248c61788a506fa372c44482051fb60ebc0d881ad191a33644068b651271372e3968dc700f2248c47a81011b3e0d3c1d683af0e121dfc1708efb1e61371e03c87ef192e0eb428e8581049e0bfc1a68ceb1489267e31283db133d36e671084c29b3f04041a94bf397e61bda61ec72d00f21fbc2c0886310d6325c1278fdb075e0d343848c8c8faf191437d45618e5a158203fc00d000a217a03cc07f07321fbc3b980a100f23b744618c9710ee15147af8d011de21a5c38c8eeb18cd01e63f7807f187a02841a0807911ea248c4a78d9311121f5c488877b1ece22926c9c5451dd63d7c7788c3e8faf1cb449188f5068204047b3834f114a1c341be821515c624e4162894c80f30d043f7807f187a364c64b80790ef628ec51088750c4a1cb42c08353069a38140818709078a2f9c645866b1ebe21d43eb88f31e6d01e61a080a1111a23f449582050a8a0e2c161824f069a0d4c06a833901d2040c3cb81ab18da01e418782d09b27325c6cf87ef049e0d347028be707b619ac7af887e987b028403f87ef10d621bc1a08c3d10aa325e0808ef2987b3d7c77586971ede1514778407f80fe1fbe3968ba880ff0e64396807f187a21ac4a888bf02d20d043bd88a5124623d43f74c3d80fe364c1cc8c3d140a231261ec72d02d21604502892f1202093c1a0877b11560c2431287d68f870d043bd407f873a0e6403f891112a21cb406a8b4b0a62147c52988bf0682248c47a886b1aee3c4c3e188a5023e0df410a8ae3127230f44a64b4d9916202464b8b4c933f09244cf4db3842a04c415b407f8732364c03f8623116a367e1a08d9480ff281448b83db00fd365630586250c46244c704889a9b2728144384af586be0d84137826d15e936362c7843d092136261d783ad03ae2c326b9c5591ae5360e18888a89b0319841c84d7b81422452584c6950bbd292607d8a4907ba2c226bbc68b0cee2c5a6aec5b50bdd184e30986151135350e155802086bb12bc269415f8232350c0af835c9aab07f470a4d538d52184c2f74d478b7618cc56e85db0b4631f601d83cc8faf0e6c1ce8f671f4a0eca3bdc4f906fa01bc10a8ae318f90b8e31f806507d63b12162c3f716c22c0c088877b1b720dd210fc2ab05c6087c13a87cf0fae1e54162833b1c65034e02680d28f8f1a5c76f41978c2e182c48841958faa209206bc93f026221c2050c0d7032a065c07d80a0832f0e741cd81968a371d2413f8376832f035c396814513e62efc0bd821a832b035c56a80d701ee1cb464e81df1b060e7410d834f02f71c24645407b873a035407b81df157e1f1c636807b032a065c290817a8143327406b872d014214745d485811a8e1d6c28d4d438e72350c57641f181ca07c26a7c00b002a32a26a4cbdf1059351e36982838e5a0a0a06bc72d01ad35066c384269a6308644c44d2f86d61b820dbc1ad191a1c241b041b3836e06cc522836085ab19ac16a4b6581d213d45b240d78da6035a675c3af075a02c467544978556125a3dfc24d0f7d2c3617f8b0c9a47040c7844be98c462fa2688c74519292bfe31e8afe88c3117c230876e901b1d3c40649bf878a26fa1fec47707f930e61cf8c3886d711c41b5405d8e6a01722e8c7350ba1342e1a18f7c99870f2c6854cbb8e76) (ReplayFast.packedGroup 6 0x1f762a98b0283db039c1d783ad03ae303445888b703d91f0e60688ba8b9306ec2b2440f9a0624e21efc6950c7e1bd21d5c0e7075d0b8e073899c83db17a45698b0c81cf01ec0738c0d118e07b42e4807b01ce0eac60688c705c613343898719028a0e341c58ee7081d0b8e073807b12820b8c1d580e700f61f0c4af872912a61c641aa893303da17243b383df00f6039c0f6894b01f61f740e78e0d123213cc5118ee712611f7603d80e712661f720f6c07b01ce24cc0f645c981ce01ec4a580e700f60d5449985c907bf0f7c44845c980f61f0c0738f5f12bd0eae073807b05c60d5449983ab03db07b43ee43ab81ce01ec171835512660eac1efc1df0fb90eae03d80e712961f0c4af83a79a022242171c07b01ce30344634125941e1a646fe40e781f61f0c0a28125095217240ef81ed01ce0d3c57789f3148e3284171880b0a72141455d8cd883d318442f840e78b920eac0f681e903be03ec09282ab0952201c1d3807b069e0cdc45b88b110ee22f45458f5f148e3284073866b05c620141ef45c98b92049255fc4a905561d143c5855309a62aee0888a0c94c70cd41a74a0d95b21d143c489c3891e23a2073c3a701f622f44618de91182039c3898a63157e14ec5fb87691e6a22fa073c3a7118637a44608839116e0aac254880700f61e2472a877b0d4628340528729117e182c2d780e70be1172660687dd0b8f11cc23a8700824b03ec0a28125145630341a788bb066a1d143c4838b071a1994207ce591aa20dda092c3a700f6171c1d581ed03d2075c07d82ab11e2247c1a78aef0e1a1c3c19b83390676145c55d8ca115162a5c01382e305d60b9c3cd897d100a1f043f98125029e103c4a28de9128e0f7c33585c91932250a2e3c5c7123630343ee45c78b8e303465387dc8b8f171c1aa8a2b123e1f7607d807b17b1171e515851b981a22f21d3c7c316ca0d541d3888f17a60aac254880703be1f0c497807b13860b7c58243a796ca063c5e980fb0f860aac254880706aa240403d83a9028a0d3c577870d06720cec54b8a471942009c17187910fba202c3f183a705d60b9c16f83b303da14e42828cd90222146c4ab85f11606171c1f24bd386aa1f0c49780fb00f62f4c4a481ed17b30ecc16f87d9160b385c5824bd38f862e66515893e96cb1f0c5a6cc0d11892cc607b852915bd2c2e1c3844696031e243b68bd30d9b3c0c3b5865d04590bd633282f50d992afe4618c670d1e34143b44a638a822c8a524cf031dbe1daa506c8c30d762924633422d889e2832065c95b0e8a2144266877b012e025410484a10f161e2472a85530d761afc673854301022c0427f80cb19b204441bb8289045a3a22524c6970a821da251fc4ab098928360098d4e93ef223c2a1894893bb07b465349d18a4a28fa4dfc07b01f6241449989f692633bac36b48fb839214442bd47db9a4223c448f8a0c8f8703ec3e1835500f605141a78b3f0e120ce419d8531152e1f644f98a470ebe009c2e487950f221f6c3f183a707ca0244524481788ea1e0228dc3410a360e1c53b4807837a196a3ecc1af19891f0e60688b711622832207c5f70be2103c1fc422184421c42342c91b0d091e062398d8512351dee3c587890ae627b2065c90b01951c063988d848d5f14444e8468591da27322f4c5310739123e3328d5087bf022c17586dd0db61044247439d8d161d92110c70104420d8a1cdc6850ec905ee2a988b2816314c4585407b87360eb41d781d700f60bfc0bd407b8e5a0e6c1d781d7075a02c403d821f0e9e2d2c529877f0a3e14c417086510bd10e6e1ce839b07be05ee396807b043e240407d8a97177e291c19c802705c605ec6e043df87360e74396807b043e2d2c28f85311bc20f7c0f485e981f633d21efca5307660b3c54b42e3994a2a5a10fcc8b0e9e24ba0b4ccc30b9d01ee3ad872d175216040a2807b02d214741d683af0162075c17f80fb13e6087a0b4c07b02d21cb45d480a105c62a5c5df8233049e0cd450a8d9311110b8e1cd80a111fa24ac55f8c6d02f7332c7c6407b8e5a03dc64e81df075e2efc0bd807a843f1cb440688070f0105a63968ba9014205a410f82e310ea15141d8ca9719c628ea171cc2f0e5a2ea40b482e31a02220443d8c9085c71ca4162ca3b152d087e7a288a882d3077c07b83af0766054c0568b98819701b40654003814205a4001821f11fa24ac7b3427198ea029e6b785dc800705a403c80a7058a087c6bd872d014222a449588fd02022c6c7038b7d1b3e26fc523834f0a66148411987f907aa0f74384870d067212f400189550fa6185c73d86af04e217c216ccf6119c50b162b080a10fde01e40538169058a22a4037864309f20b6405081690ac224ac47e872d07be2d944618b3107590b6603780a10732205c461893d06fa0d0457184050202298c21542c58e521a4c31f88150bba08cc6cf416981421fbc0b482c5043e2984684892b0b020c2457383ad073a3e8c6c542c582d201e4053856101421fbc10f8309111a151439483ad07320b141a087711dd6337210fc0a71aca01e20b4c0a70ac2028403c87ef0b0205a416c83ad075e30f428e82ff043e22a44618ceb1fb60df40d68cd91e4224f210fc079043e1fba16cc39905b2087c46142d98e52171410f888d0a8a0d0463c8eeb187e1dc210fc693102a1ca46808ce310ea)) (q (ReplayFast.packedGroup 6 0x11c037806300d2244c4b8848908360f740d589ff12ae321c04249ff924e23e4293824b192104ce0998203109a05ac0ba812d09f6261c3218a80826721343a58131041a27fc5908f75026605ac031882c9b1301bc1bf82c09b072df44604d778cd619f43b889bd8e5225322c4c02101d216244b28f251dee255a2c4c0e90b1226f463888a68b130aac01089550b02249c46c8e6907662ea404f896115de262c0d78a8b0b120bac36f49bd81d221344de886d021224d41bc8d55981a23024dec84d06fe24d44de888a96af13dc5ab4a478d0238941a740219aee229c01089131aaa09244938aba85170eec52389208043008446c8d771b620c846c18eed0d7a0b241a083470515360e01088d91b1236c419083b91b0635dc1c288f7162a36cc34b8e9a9b6735dc4538d550c4a38f44ab4db1804223646c1884d1aee36246c980a302fa24841dd825f0709364e19482070779362601088d91b0635dc4538d55109a080c6c4895707760dec4608af301d22acc2228b151de21a3c3b587191dda260c1948ee09b1335546bb82a7114d360e4458d891b06008446c884d064235546bb88a7077625dc7ba886d04be03d47834d899116008446c83b91b0735546bb88a70492360c6f6886c9b0735546bb88a7004223641bd8b79118131b638c871318d935de6bb88c1066e008446c8325177e21b46bcc37f077135de01088d91adf0de419283b88da3127c04b86450df61b445574a8185720b0412b8a81105935760318e76857309dc15c4d55929a38644458d6512ae3554690886c9aab008446c8d6512ae21341018bdd11a225626a4c0f91aed26f62948aee80430ea42c082ab137a1dcc01049bd92b226f402d886c937b26f446085811f8a350e1a08745071a1e2c7758db31a8526f66af83370556249c47c89bd069d1eae3d5882480930c340244d43839215ea68dc66b14d92f8618682988363045c0a687d9036225b2473c80711ce2f82684c09501823ae2592c7430f11291e19083b893ab0bb416642a78c4a0a9a0cec37d02520d140ce8d109357262c46045bf8da6181c31588a70b020da43c985bf00de21341bf8203190e2c5429f89ab105a095450e8ea913aa261a4d5c10503063c023c9c7291d4516fe2c0862b114e25c436989650c0e236402d8e190f2621b444585bf1a920da603783eb020e095c02f83691cea36c421784f708091e4e314861d124e23e44ab866f135602c43c945bf8c56229c369896504aa16fc00489710c0e236470c888b0e520cc42ee83d507ce1a445758b25148e073c07484449a0b1a3434a800a98d70eb414c82a1035e0b9c7d142a78d0e3ce208ac4d309a2045415347e38e5e185c1fb8c6a8f27149c3a987930bca1f8c59f802507c9340e31c86b90ded33d665288dc99d708dc19c834c998b09046624ccb81d630d262fc24118bd33163408e2698bf317c46e4cb780de18f415e4abd8b762af2652c8cf1192035462f824d1921317e46788c918bd327e06a81031923160c2f4cde10bd22b4c3fc4c5f869a37841a985e915a6317a2bac2ab0966139c53c8575009d0da63218368989b18ec6268ae2825712d409584ec98eb14bc5a74c6f9c9a393a331c6630f1108be39b822e86331aac13485f480a7014c18c829e98db2c343c581c9071931ae08c8d791d2e135a631cd4311bd30f61c582f50f1130c624f86fa9813156426b4b9186822e425fbc1af1f452f6636d86e10d560daa5e9cde10eca14ac3fc46a58d4a35725ccc74506dd2cd633c8b34935f1d044d74b719862135a59ac61d15392b562548cd909a2046c1534ac989a6134408e8c4e958f0c346db49a98d52185413589a8957f1df43c182df1af9266e2b5853b133529963a2863b14c92aee1ed8623159603cc08180cb158d292e31d8b28941b1d045064a2391ae091444a4a0d8c02181435f864c937f0c246c1480b864a0efc10984208fb706ec53947c3878e0f2426a4531872a0bfc1d643a78d2a1bf2171c27f1cb90ae612a82b883db0f1c1e288e11d7a23e20ebc7450682321c63c8eeb17be353a073c6bb0cd1032e2928519098205a205cc56b1a3501ee0d480b90349016e03d805b0196039c3948b6512a5039e02d807b137e257a065c07b00b60b8c4a5880b12be039c56a83a680b707b455f87db01ce246c476805b03ae24f202dc7db019614c449f872912720b8c49b884703da108405288ed01f62efc54b8cbf04a6016c6358a0c8a631f6c476853083db1f6c07387c31bb622c445b81ed03ae288a0f6c7db16e2032c52581ed01ce1f0c6ed8839160a0ea40a2838301f61c4c3c48de90ef61a8c4608ac90c1616bc45a85f1197e098459a88928f871f6c3e14a4b85c6039c55d47db85c6292c06587db12921ca44a18b65849e2a5a586ce630145292e065871314952c164628729117d1f6e51587da95772aec45e4aaf893e2aba210c7450ef50eae27884210805032e06581df0755269e4c588bc819703ec06589a715dd2aee6ed89369447230c6ed893c933b262c46144eb8d861b9427585a68437337461f868f129d032e073880b111e032c4ce894881972d34480892f01ce032c4ad81d7875a0c1c1d781d70435032e0a280cb177d283e036842881971b4c19a80cb1731202e0738bbf075a1c2454b82cf0ebd14c607380fb12362cfc28f85311b11201e24d856f196d) (q (ReplayFast.packedGroup 6 0x10843a184108843011402084ed094e2e2a208ca4f0afa142c0d2436d801e02e403f8b770363003c05c807f06da00140068899108e03ec0d8436d808a01041b687130e2e13b21b6c517001e001400688990a4e1db442841b181321ccc0078005001a04640d8814f029a02ac2c284d312da1c3c258836305ce262400f821912f50a2e312862b1096359442740b9813200fc02080b914d605b20b4c241106d02e604c800f001a001419b88990e66011401f883d108601040e780b904960a2c2c68591020604042a98481105613a410188471062013c2548b730aaa0f54228842710820f6c56d84110812212c4278b49004229442f7865713e102e60e7800f001a001444c85170a5214942938519105621441018831017213040b48ce315d6213a0b4c005020603cc022803f1086212c12781691576181c4f3884086d329ac04c428b808a010456f8ba50b1902e64c580999072026402080431b79000e02d800281331c4c04d800f000a003404c882b175e21443b68a9311c5026641c809905160ea43898d0110a204fc04d8713013220e41458d0110a21d2c020804315b223dc2bf820b0e9200841b68379106e186442380b906d2210466b884f10720a2c1b68379198a20da1b4c20b07ee015420c84810b4d0a2e05c800f001a001402d883081730db4020804315b2214c0078005001a20cc1bd80031061026641c836d0e5601040218ad9013220cc1bd804e813320e43a588470082010c56c8853001e0014006889901322bec428409990721c4c1a0876d0ed63c0c5c18ee7089d008614580b911b20264010894506d21514445810108420dec4d5442181722364010894513d602621b4c28b1e4a00844a280b911b20a2c04c8211129a2a543b788a70cd6090418ac6251c390a2e4ab8dc7124e23e4138c0d5192106560ca86b6824f327c1a740b98132051405c800312b102e618a8021128a02641458205109a0da4138894d0c8202e4210809d012a15cc0be877b039a1c7c75881270726095c4b940b980422514426868d0d2a2c5405c853d0ad61c7427587868843242c52a89ed0ded09c61388e2912ad0da6453824106120c54010894501320a2c102818f028a249c1b2860715f213e424d8a1f100e145c202893b09de10921b2cc6b07650c561d482710042251404c814512ae0a2c0c789551cd20c544b886070c56229c1b28003145625621b2c09900de00844a284f904e2255c49388f9080a10ac1ea88491b8e3242165c34705950c56340896107660ac636d86e1035e0bac1b542af8dc20e5c1b5428b911609c45d7895684e300844a28099028a000c4ac88f904e22554575828b066e0ce419d88c112c2371c5158745035e1e6c49d878b0f82154c08f8cd8851700844a2834f0202222c0b289bd1a0109c604c814500062564138888b1b0600844a282711116040404c884d08420d0469d820f13362c542a08c41155a25344898d950fcd09c601089451ebe19ac04c8021128a1a4c510894d0242244a04cc86d00b6236404c8c0d152e23041208379114d0266436805b11b203ec04c88a70516255c5f2888b04e233144aa428b90da026445382b106ca2a5a138c84d0515071e1208dc28133026411981c6833b1ca4349881513ca09c204cc19d10da016c46c8021128a21341578a1512ae0c544ac8d1d01310c56436805b11b200844a2884d10163552157c955055e255c0ce82b190da03ec18a8aee855f21b407d892711f22ba20e3ca9710d906764368b651299026649a888a80430264453802106d22362010c099114e071c010895505560264453862b105a21b41bd830d135a090414c83350e1e098479f8375173224ec088896912b102660108955013225344b2813382ca093c33e8be6813327fc4ab8729033a145c58d888b0a7e151c58a86910b7a0264489864314d217741ea82331eb6130a04cc19d13fe255c28b802112aa2c6c445853f0a8e2c542de8691105a21b42df8aef02061ca4147840709122b6c053813307aa1fdc15780988267106c5b980ab1da102664ff8957033a145c58d888b0a7e151c58a86910e5216f4053882d10da2bbc074858104660ac457b8099026623024ffc19d0a2e00845a7895493832ed44e045bf804225542df897093831dac38c8713187920b65a1819c8f33080c1bf806f09ee05d20cec02112aa06744a6882d0f32255a416c52713812096773869c8f3300844aa819d129a35dc71c44a5849e2f8a0f2c4891c3e12942ac852d0b1e07940ea8daf157e1b7a2c4c52f0ec902660108955055623644b88913091216044938e6912c202646118aeb0dbe0bac43686711002013c41287730d6d0da60108955062e18ac4938ae712c209044d6809f03b62bdc14c8339153d071e50188c0833b06744538ebb1e4a255a0cec19d10da03ec70c888b1a42262c4ab88c118f2326447b8699162906760108955124e23e40e388d9033a230406a8af71abe3d743df419d838e3864445858905561604027819d0f3203546e383688f331d141be8063155620b21b4c37d0556160402788d9004225541b481cf1cd20eca1b4c02112aa160449388f902d605d408887991182067409884fb0c860da450b882c8f33027c155833715ee357c7ae879906c5071e2c48e1911162134101837f13fe05ac0d283b7038e261a4ffce191116080c01089550b12) (ReplayFast.packedGroup 6 0x904451413b8276272e0e183bc8a37099428d826501f60d3c1bc83350716097c1dd83b9121f0bb44bb426590d2099445185e79af2261c0fd8a9484cb25241328947051e359460c89430bce243c478891f1d9a221c4e5866b0d1e1a5c66485d30b9a2f8c5dc802507c216c407985031301272e2f3876f0a2e2bc40818e9b0ede14fc5dc876b0e3221a41d48a41080e179c48f83bb1dda0dec00288bd065202b44b4490f921e0f6c5f48acb0cd612fc6dc45e7849235944a1426584822524132894b10d21b4c2f348438e52321c7e0876c8bcf0ea44e588bd131203a4080888714822acc2228bb90bce210a132c3a918e221a40808887148223545ac8101110e03a431582ab06f623a479f8f47145224dc17d82ed0146295405280bb04c206ac01085170d52037c1328d231006115252ac30d1e91293e096837481bf1aa430883f71b4e037a525c38d02fa261a510c72703e20e3250fc37d114d28561d9824118d5283e3ba812d0145136626c8f84819f0aac18883b312c206bc308810116fa078c1a78a8b0e1a1aac133407f80fe033a40ac8490206330a3d4c5c517763ab42e28bbb131222a440a85c51776317408188a9102a17145dd892b015b09ac19b82ab06c62e140dc8a9b1e5a0b7c05687a8930711e41bb4017868e0d2400b4005800a260a506c00518d9239e00288e68d6300143584a09800a31f20ebc00503ad281e0028b0c93ff00146a746d5800a1b52460c005118127ee0028bcc93e300147ba49ef800a3db2423c005108d261e002898692ef00144bb4935800a24d2496c00512592486002892093db001460946c1800a1b02485c005121527ae0028ca8831700140c548ff800a23fa1e6c00507990f4e00283d28893001422449e7800a27ea225c00508950f4600283d0887f001421f4907800a241a468c00511a11fd600287f490cb001443249e3800a2a123a6c0050e99028e00280a293bf0bbc14349c985ea16fa4e3c4670a7e336a4e0c5350ec926f65be888c936f03dc56f49af94ba04c41bd8e4c836b22bc43b81b5118526ae2ae8c8d0b19266e07a8ce892f70c3436d49758c8a127c50740df8d52037c65d49738a3e11e413f84028bcf179c4e046d18bce1b424b8c5e71a850bd62f382f480432e4401049699a0600824b2ca0900412566525802092af2af401049558bce30f24a6ca0d0041251665b802092773134010492794ca008248ec9af0041244e2f38c688757179c1d541ed8bce07b2171c2e300410496092802091f32e6c01048d994f600820afc15f004123066a38020914f2b8c01044bd897a008244ccacd0041222e5e8802090db179c761415b82b6008215bc5e7056d0dce1b9802080c3018401048538bce37c2428c9c70041213e4e48020909b3dc4010484b97020082423c975004121162f38b1c90872e5401048419512008241fca830041107620e8020907b2b0401045a38b46008241ccaff004120de736802090672a1c010482d908a0082033c067004111fe23f802090572e34010469b8d36008240ac5e71e09202e4f180208ff71fec010459d8b3a0082076c0ed00411fc672b80208fcf358401047b99ca600823bdcd2b00411d2660580208e8f37f401047419bf20082395cdf700411c0e56e80208d97380401046c79bd20082362cc7300411b0648e80208d7f349c01046b998f6008232bccf70041192e60d80208c932cdc010464797fe008231ec5e7136d18ee5d080208c732d74010463794ce008231acb29004118ce55080208c0b281c0104285850a008213ec27d004117e62fc802084f309e401043ff87fe0082300c6c1004117fe36580208bfb1b1401045fb8d7200822e1c6c7004117062e1802084ff09fc01045bf8e8200822ddc7470041147e31d802089df18dc01044eb8c7a008224bc5e70c9111e63a4802088a318d4010444f8c720082211c5e7107d0a262f38288851b179c14644218c0a0082208c5ff004110162fe802088071804010436d8bf600821b4c5e712c90c2e35f802085fb1704010428b8b760082138c5e7080906c62f386468333179c20141698c66008204cc5e70c9500fe07d824f1311003e34686f4801b0c9432086fc800b026401f8337000a0d3c1a6802302ca212c00687291a01003641e884304e22142002c099001e00140068b7d1055026e28f8a3e80ff06b41d7403f801e003400288991c3200fa022c10113bd00fe01f8851107a210c020cdc704e100fe01f8040808706641c7404181321ccc0078005001a2264418883d10860cdc4f7403f800a0034007882b02d2211c03f809b09ee2104007800d000a20f44218099113200fc1bf88370e06212c5b68045008635944278241061a0a646b4826b0d462e84426403f80fe0264101803f00822a420b4c0990136133427d807f008600fc0d880e902c626241198169049e0af4321884a8363026404d84cd09f60014006800f105601fc10183a90eb6051444c803f107a210c020816b06fe20dc12c828b04822624222810301e606c44258d1908f2032c1b48cd90b1a0c2c08e8b9d1bae0bf414c4369813220f442185590aaa1e743dc849683631ca4643844f0fee16f4348842280ff026419b800f177e01fa0a8c3fb0fe209ca05cc1eb02a1026e1b481b1001e02e403f8005001a226404d804500820db442384e90aa616340e781e11056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10224dc49b0081165e2cb80408b2b165402045718ae201022b9c573008115b62b680408ad715ac020456f8ade010224cc4990081150e2a180408a831504020449389260102102c2050081082610480408a8b151402045938b260102105c20b00811ae6468820b12422dec731871f071a1b0c59288fa8c7317ec53e447f862e3b1a027c04f1e4a0a4c0ce8909009e176423f87290a2e1ae42d186910cae08cc5de886316a218e235cc5170a7618e667e80408bb31ca434c86b888ff233c23f80410bb2145c67e45d99e4a013a23fc47f000624ca23fc04f052611fc145819d121213ac31c805b10c61d344f685170a8a2c6c44045a3802a004c00587e088ff0674484847508e626c2027c47f0b460a4c02789230d8e04cc49545a3924611dc23885a305f60c94763892a8b4711fc4cd80408a3b0c946bc447f8526067448484eb08ea11cc15585d9100e233c28e8c8b116e1c1c23c827f09a2246c1a083ff09e6205c23f86bf14f2168c17e87e100ce27fa403c19d121211d4239831d100e26c627987ee900f2d444318923033a242445b833713ba26c440349dd8416379444049b188ee11c42a285ab0ede126c335892b1227187436c48178b760ffc20147ef8e02246a2ecc93308ea0aac5158780833b176444e8817125e0674314829308e611c43f7866b0cfa248c277841507aa1d1a40bc19d0d021fbe489819d852624ac0ce85f78d8e24ca20ec2ab043d06762ec889d125611d423982ab033a233c28e88b719161c1c268891b042a1fba0cec2ab0526176444e841d0082087c28f847308e2205c192819c883b176444e82ab0b0210743b9804f0bee24ac192899b96fe329a2fbc47508e611c431489130cd6087c20a858b0a2e1dc439483db1245107623984710bee0f5420e8e5f1255107649985810526266c311841d1245266e2fb83d508e611c420a441d883a239a489c62919f117de23984710bee205e49186cb8c462faa2fbc5d9113a0a4c27788e5125e0a2c23b84710d9637ec495866b0c521b622ecc29308e611c4155862f082a0f541ed88171246176402085f711cf239449745f78c5e11d423b84710e521b2c49586d91426162a2ecc29308ee11c42ec87290d9624ac4c886d88bb30aac10f8a2b12650a4e23a84710bee16bc491829300822394497858b0a2e338c2ec892a91cb11d423887d98a4e162a2ecc293008217dc2d7892308ee11c43088cfd0db2145c293866b193224ba149c5f70b5e248c3ec892b05261c345df88630bb2239a149c5f70b6e1c34472808d08ee11cc23882ab1212185c1a685f5069e2efc06a841900461e5414987a700ad1f6623b84710c221f6446783110dbd201e67288808fb31f6443185f70e1a2efa3ecc61108ee11cc1558807116e1f641bf89dc8fb3201c45b82110fb224cc36985f70b5e248c386899b013a15cc3c689130f1628ac48d89e1136211c46008eb107aa190c593890893c3184423b84730556277644e826b0be9266e2fb870d077e261c473480784221f6449985f70e1a0dec1df880711cf26b444e4807934215cc4c347d9855617dc3828c8a8bef0aac2fb89230c161f622fbc2ab0bee24ac30887d88bef266c44e847708e60aac3ec85f70c2e098448488071aca087a403c2ab1266201c2ec886300b6205c47388ce900f24cc020880710c62774467893310c6010423a84710b1e073c0f088d11101201e32082ab100e233c4f082fb063e242c57088810d62205c0be8579025e07324f0c06f05760afc119837d15ee22da403c3251285176632084f900de126c6a2842d04e2201c4998003119e0c944f285d91b11201e24d8a430e9a201a28ec3990a39266e15586190fb11fbe02d88628fb311cc23b85ee803f332c155899b01ea07841a7815306a6262c3848339003e1f646478559144e379c77783a28fb31f64730404f8556013c63189e10fde21ca4f0c05b18c5186e4ed861b0816312a4d3c6790c423ce226dc4db1b59212e5578c5b109525de38f878a92ab0d043a2895492e30df44a5407f866e0aac57b834f00fe0d824a5c12914ed25261a28b6e923f14d43ae48f18c862a9a171c37d05c6211c037840080f71a1c127860b1539010603d891f11e201024a3c341173124ee1bc83251275250e1bf8b2c926f0a2c39348d5877207ec43248bd87fe04aa451c6930e05221e185878690d3147c208431d86f20ee412f83bb063a25da426c26114a9210e17e85fb0cd120ee12789e08a37147c192868f0bf61bda132c5c108f20d0c39341338cfa38e203dc2ab1292099446a805b175221a44a58133114601ec28d883b069e269c19a837d0e8a2e6474f8789122609fa41dc66b05562ea44a586931286093c6df87678c161b1a28dc76f0a2e2b7c49b88d500b621a41a78337042a22f203dc265129201ec0808887055623545d4894b00b621a43b587130e52250c28d896514e225c445e451b849e251c30e867d1b7d01ee080888701d20aac13288d51752252c4a4851b12861d9c03d8bb510751d9e33586971c72251a03dc7670e323b9c5dc869d030a01ec506483b90761db228dc691108504ce4a4826518e2040444381330e523a8c4214133851e250c60c8249026619ac6df413392860a3c60c82ab11aa2ea44a5876b0ede1c4c29f854717722f0c0998946883b0c2c426841c84cb099407d83530a36) (ReplayFast.packedGroup 6 0x24c2528c49b040a13e42d5493194561db43b787190d2e24c2515c53f1f3d1b46125805b10e62414127813302ca29c40ac8a511b8e257419c88c712321e5451487a70ed61c4c36888ad06123724312805918391b46515837d0da23a7c0514a518d1e04cc4ae4a4380b621ca520c8c71d5a21ca50ccc790dad14ce177828c8a43191424d842e8a2709f450c423d8d1219d411e40f18c460f6c2e58e370ba6344c38585b3004603c4261897d0a4214cc2894a2b8a3e09fc39540ff8986132c25584ad01fe12fc11ec23d101128564af85e981aa371c2c185e8942728e409349bb8a2e2c6c4dd4837872a0eb20adc8370252056a506c6171ad927fe096816a93db0824051406189e601823dcc56b110d019e56787b880c3126c2b7806116f6019c02046d1864e1b424f2c2ed18ae34da4f0cd4d054127362a087689393156439049c184c20fd421049b38ae61e2a326c3ff0c99260627985a092671e2c1c589c90f1924be0ff8213014524ae1278dc292471a3c778876b0a961c6477680049237126c216491384160ef2484c59f077d11fe322847e91cf1d0c2b7878a80db01b415d4899903e1aca2b8c729113113a627c81310c660ffc27482850ae115f6288857c91cb126c22784f307fe233c04685ab085a1d8c01748cf842607fc4ff400f8bf6003a443c5bf110d1ffe3ff876a916f1a0453644d587ee12246ce84d509ae012c258855b0f2e119244ec6a306d9013e5618dfa803f013c00f407f809e01fa093c04f024d218e0278a14819f013c0674815809e2052056c04f0159079602781e4907b013c6354365809e0d92415c04f17a517a602785e8901b013c55f480b809e2fda065c04f0195202602789808e7b013c39e40d3809e034a400c04f10191efe02787be8ff3013c4d947ef809e35f23f0c04f19851f6602788008747013c1d147c9809e2e723ddc04f1e611ede02787c887b3013c1ec47b3809e36ea3d8c04f1afd1e7e0278dcc8f3b013c6eb4781809e377a1d2c04f07491b2e02787ba8d0b013c62a467b809e333a33cc04f139917de027867a8877013c21d45c7809e1e722d1c04f1011144e0278b1688ef013c3db4475809e1eca049c04f012511ce02787b088e3013c3fc4465809e1e7a21ac04f14a110ce0278a8a844b08941444431893216aa20ec007002209621fcc62911350dce04e8c1e8603000c61d4293802a2e3a0cdc7e11795042e24e842681bb066c018846b021603743508d810025087e2898726833b1d0c2b784f509cd024635583010dbd023e0278811101e1fb440483f90d49013e149804e80cf07fc0514061893a084c020404f809e24bc03389230cf2019c491847308e20184365890880c30184027892f11ca126a030c06101220674047890880c3239c030844f06e50186033847508e601841f7802f13ca11d4239842d07fe1fba030c0671246013c497846308ca1bd437e830b0c0224cc3a78cf100c2242427985ab13c61682048c72d0bed023e473849b089e11d43c0808d87fe13cc212406786e6107444e87d910c6016c4678451086a10cc2188091011e02342e386850b760ffc319880b04f222dc47384f3043e24cc325856f09ce12cc25a83d100ce168a10fc733043d10760278477083a24ca23bc435011a024404784310866171c34283ff0b760a3c228804f125e11dc238883d0c9624ac31588e50db213cc2b7866b09ce347c25983e70b451f663ec85c712351f6622883ff0c660a2c3a482f70fb2239c2b8c4f70ae2028c6c3849d08591f6627b83ff009e24bc23a8471105604bc0518d87085a1f6424e48e7809e239a33cc92b08ee11c433c89129183219457e421f843e013e149804e91031d0c2b78d0c907f15043b7447f89361bf2027c04f06e70674484406188e611c4365404f886a10cc2188091011e023444088cf009e016c2e388630d0a16ec1ff84f70b5215d4030877300f202842e2872906e624ac10d88c080c32204467805b10c610d40468091011e10c421985c70d0a13dc2dd83ff0aea24cc0308cf308a2176432585a280c32204467804f113a016c4318435011a024404784310866171c342893300c22de445b406189ee0ffc23b847100c2365c491883f08fe24aa4d8c56f17911176216842b08ba002a4cdc56f0f0d2206027889d136224ac4e0824113c227b4294899b110221945f6876c93db113c24d89ed0b4216ac0e2821313ff028c43286010df527b623a847313cb13cc3f749e199fa2ef424d886313bb13e410885aa9383113c28b8cfd0a82126c29d86390b4526c6027889d08ee11c43158921861a1b7a47dc73f15a9234633c89c08e7b1cf457a47218e6a1c8206fc73501bd22f639f8ac8900f067455d41b7835e06da0d9c73903651f861bd88d48e9b0dec1dc462d8e763b6a18cc6150631014e31680528e6f1cdc60446bf8e6a354a2d4c4f7117916061bc83ba87bf12541ef44fb8b0213ea27ec58109f9152e2c0854a8a9316042a444a38b02128a2bec5810af915ee2c0857a808316a402045a78b4e01022d2c5a5008116862d080408b5716ac020420f841e0102109c213008107e60fc804083fb07f402041ff83fe01022b4c569008114f629e80408a7714ec020459b8b360102108c211008113d627a804089e713cc02044f989f201022ccc5990081167e2cf804089431284020449d893a)) (q (ReplayFast.packedGroup 6 0xa062e08279102d090e0888b0e84471e5c3dd421d94e2086a10cc5a70b4a126c27f41e5893616aa09bc4f9178d046e1088a94821f0f6c5f48e2316e5034e0c4838e81270cdc093405789361bd2026c4b10236134a00dc0b9066e1ccc00b8057073e0e841cc8559009a237470c8cd9111e0d6c101801b012612a406985590e02121c2928519016a19e4087895b16d622ac3178136821f014c54a88aa81a71d546928d32816b02d41fd8d330fd61d542d1401b8172005c02b8399009a237470c888f0406034c00d895b16d622aa05ac7770e220f740f2404d809a391439985591d1a0cdc00b84870a4e02d205cc219002e156405c810f0099086600b8559116621c20f2c65507f6055e3f68470821f1c045b984090b1502e6459852710e102d602b839f07420e642ac873314da1634059858b0ca21f24241811906ba19e2026c74f00ae0e7c1d085590e6612a42938359195e3eb438080b3189d00ae28b8d1a8037015c2ac873302ad005e02b85590e66006c1ac802b002e22a4140834c802f156402b83990e660d64015801702ca106a00bc55900ae0e642f680b900361ccc1ac802b009a0e7c2ac8017012702cc25484c3174e22f200bc51d0a2e005c294888c802f0dfc10183b7130e292c0be80170063069401881a6809b216c42b886f03ca0d32015c733005602e42f68057073e0e841cc8559009a02d4059848d0a2e311c370402b80ae0e6408782330e6615642668fb30bda088c2ac8057073217b40878733099a3ecc05c801b0466087414a82430c0e0d5428e821905ae101c6cd828b0e521784049869909f60fc466c8063005604440b842d7846624544a2824f04c218c4587824d04763d8c40d42198ab217b40878733099a3ecc10c429784f2112214ac2330c0e0a0445486290c3a226c452828b0e5217642f0809307d61a446428e1911fe3bac43a42819aca28ea121c23306fe088e10c82230c46094c11f88fa8447236c46b8a2d0e521c0a10ec85b10ae079443782198c52093411d88fa83cb093c2f5414984ae23c2059c0b30b19043e02b87330ab20d641a6401b8bda015c1cf83a10ab21ccc00d862f021e313c6c2410f8e66015c2ac80b51bce043c699870709a60d6c140410f8e6615646f380b5003618bc312860700ae0d642f686a30eee043c14b84a909a21c441fd821d0caa16e43f5410f84c20d6c6b8841081270a2c2ee401b8e6602e42f68057073e0e841cc855900360864026c559099a3ecc0268c4f117a2ccc08786a71b5e30cc21e858b0a5a1f22026c559099a3ecc0f287c91b21006e2ac8733099a3ecc2f68057073e0e8402681490036024c41182231a661c1c3f788bd08b23efa111c6510d6501362ac8733017217b402b804d0433086409b404d8ab20d642668fb3073e0e841cc867b0446090c26984d102360d6c0268cb3053e1e54206821d0b16163c38887c90a5a1fba121c46509623b62111c3a1073e11cc3d2867b0ab2313c45e873709620d6c492804d852a090c613879480371ccc2ac805706b202e42f6839f07420e640a4867b08e6024c3d28823067a0d8c14e82990236013445e80590e0e006c69986b30cb20b5a026c5590126208c2668fb3009a1e5426784d10e0e1c2c69982230cb21aca267c559099a3ecc267840d0b16163c3e48e1f0a5a1fbc2d18d2510190cf602b855904330d6c66c41498ab202d47da40b980ae0e842ac84cd0e6604647d9835909a602e41b184b102920cf43ce41498ab2046439984d707ea015c1ac836304c217b426987071a661a8c2088607073e0e8405c809310461f4c62784af0e1613347d982730432207c6c88a690292262240fc6070d6619442e6881f114a147c4a7481f89de05a445445ed80ae1564399881f02320d6426984d706c61c1c2f68d32903f015c2ac8733103e055e135861907ba055c1acc70f06b2134a0abc15706c50f762ac870b07ba13420abcf4d02ad207e06984a900ae0e642ac873319b232bc581811106b20d6c1ee81570c16386420d881f11523594452481f8bd621bc48a888d06fe01bc101816b076e041c00b8a4a8bd714746b2886a8837236c1fecd6511ad0f7638285eb1a65034e02b8559045e18441ad805c80af35cc2ac84cd0e663ecc4b68a270f06291408e811b0e0e1d5c3aa86a306be134413082e907ea17b420883fd0c0e162c1ee8473012622f43f787a50fa6115c20d80d300ae000413943dd8ab21ccc5138757099a3ecc3c1875512da0474522835f05d21c1c26885ed07fa162c13086a307ea1044303811b103e379c20d845708e213041ee8d310f2d02ce059858a903f02242ac84cd1f66289c3c180b50e0e1d5c3aa84d107fa0fec2c587eb0fda168c40f84590dc21aca534c4891c6236bc22b841a826f156405a813694cf08441df40b58ab202d2532c39900fd0b563b882d5071529761bc858103fe261c1dc4a418b8e30aa498c3790e9b09fc010433d848e03e44c4418786920e340c380a284731e5c3f08239067a2e7a368c6d10e9a1dbc3b585450e52254c496c24f100d1d36368866b0d2604844a946d18e9a237c4988a5d0a2e15146b286d112a51d366b28953049e1d34456892d064a37bc520474d926235944a9824f1de21514226844306a6040c3a6832912451d3648c89310d1e35944a989690c1609247a280ad10e61d344634a5d9de2) (ReplayFast.packedGroup 6 0x540058013079d275e02d886a894717041e9447b80b6219a061c6fb1dd2128c23d809701860a3650e828c939f273c2a089f6939f339c2a28c2c934b1a0436d48a78ae6010226cc4d9134a1e2a427c84f114d196e2ad865a938f126c2d047f996be34ba295c2ff00810e766e885310ff214ac1ce44d18a2e366205ac5591a6625543c187090e0e02d426840b39dde02cc23a479d8e720e8433d879d1a7d26c639d83f71a6a2c0a26ac3f714be1cec6ea811904da09bc26a49a58ae6261a492c925115d25c633a86890b4525b64a383b31abe0c3c23a494b929616424aac5571ae9252e282858e928f076c0f78474926f14642614933898612b4255880884cf0bac13340ff8d1219d431183db19f603fa493c7450e8622ea415c82b0ebe160c384824d069907e60fc89ec924b237c00d88d2923b3c9c251491b863a226a487c31314ad02e605c8866894b187425248fb8ea60ef2478c6830db122f61358a54913b0c344f4481f849e174a40dc0fb1df115562aa88fa8487090c302480d91720e2a08bc1d90742045a3e9c4f9042205d21accd3d06b20d8a2bdc511039215ea1aec92f0b4a16ac2b9835c8eef111477547758c22273a3a9c6a319fd1d464b7826f072a3c2a3a6c39706c11cde2a2876e822f045c0d9855d037d1c0e02d80788baf15143b64445888a041c47f457d839215f22eac66b0bae175444e86d8853b1d443a98470803b0074011829c857b190c037847317b60af236ac119161d1ace43283bc8cb318bc658465593e2192e6c38b56841f0eec32583b880d712a427c809700d6083c4d281748ca308441dd464b83fe2192318c25f121e23a2306cb7b125e169a2f6c261182209fa2f5cccb1f920ce46f1428189d60a022dcc5570eae02a477780b313561f22296c729126d079e0f38ada8a3b12a42ac86c489b324bc1df44cf9d4a238a12ec56d0b4d00b6322890b0daa028c016825c818f1914063402d893e00b2258c6990d22004a241c56b0a76169a234c91d0616113c2008420841f028c6c3820f021605cc13bc3f51d1508566508c930b463762063c06f09f2246a01dc97500761b52034c21504ee0df44a3806904fe0f540638ae5127101a6063893900d2120c49e851f0c8a2434171c24f1d810b061be874c80d311a426782e304ee34440348095121a031c49c837d096224f448582c10466031c49c8ec1121912c633e860c85c709dc6888095018e24e417184b0899f031c49c833502c912c6099893c88d311a449e8483818e04cc49c446984ee0df42348d11173225d4138827e88d301bc13b837d0e460cd41a28343124e20bc138842b12ea13e41a68e190466221416082bd05de05561be8a0e818f09dc3a2837d068225c46888a1f155609c441780c7110a055473c80c91d01031e13b89710e8a0df4555882f08d20d04688805f018e3a7c358817507d623b427d84830bd224fa241c7290a8a075a13bc31d11a6000c4a041fd89ea26c20aac41b12f21cbc1be83350e1a2e6413085f10d4627f2063c06300d20554417403789620df40638919006e20641a18277173100de063891903fa0c744668037122a106c1be8483019e133c083887e899f23840a28311019e25842f4887f0766245c0e781af02d605d409884fb0a8a2c445ec44838906238439485e9122d120e01b89111d0e24520fec06300d220640aac3431a21031e18e88cd1af600de18e88cd0da60a3c01b89d70c820514296874506fa059419a8ac506e224340888cd90aa6031a01bc31d119a106c1be848303fa03a40aa8037121604b4001891914c6284201bc2c1143a00da0aac37d08360c74466848303fa055426c44838e5e01a419382c1143a0afc119881904c2095c48885af14b619ac5f941fd863a23341be8145099e147409681fd02d6018c241451d863a23341be81451216028c13d82bf1d06120e24185b8899f0c74466837d028a133c28e890b014609ec74185b990320d0c688852d80f2246228ec31d119a0df409684d994ee000c48c44cf863a23341be82b91032357417d890b063e2b84096877510fd106e18e837d0c0e184430b860b122a233448882b90906133c40c82571aba0bec485831f025a1dd443f841b156a05aa20dc41b0072000c2ef8e19123234142b6878a899f185c258c37d063a2334001894b1231120e0348063057220641a28d1112320c7400188cc85730df413b82b9149e242a01bc0371031106e389871b083511ce03784f902e511ae2ac805c883f261c1db441b9f1e3afa204c50b0af50f760748ef7163e386444743998a0620221b4c3531bc2093440442ff841e07f4051421d84e2056a05ec8fd017a17a44ad410f8a4e284a076c4e109b102f6001895d017a386444680ed0ed61db4335853f138e337410e821b1186093c17f8dbe81db016c437800312ba02f470c888d0e321c5c394894f14e2093c4618807122a25545148eeb126603b42bd40bd817a145c2a28b1b111902f63b68729017a3bcc4a740bd8eda1ca44a7876f0cd61c4c38a895d00b621bc0748101111a08140d5846b021e16942d585730ade15ac05e80a319b61b246ad824f083e296c210410f8eda1ca44a7805b10de13e427a8915127a093c087435d893a028a19ec5410a76336a17fc7450c0e0da478c8d9b0c960bf42fe827f07fe20b216bc30f05fe119214ac261161d))) (q (q (ReplayFast.packedGroup 6 0xc1c3cd87950f820c0c044811f18523362183c33909910c0e301887900b6215443b887b01aa042c6e381fd080e016443a8069099a09c4254806f06fa1cbc3de8303039e076c4a3811f05b633642c2858715de2dcc07483d502d604b40518975111a18441838da086070ecc1d782df0cb611d202cc05b0c32372467587970f221e5440287a500b2156c181894708ea0ebc0de8d8c86070c0c791455b862e32e460b8269128d07f643b860310f2016c42a81fd110a04c42ad806910e9156e3018879000622443a2828f056d07f643f86170216180c43c8003112221dc3a2805b0e5e21ec2548f9b0c5a26c45b0855b0b6d042e30188790006224443b874500b62154397887b0b6a21d430c810b10fe06640fe888509523e6c31689b116c206ec2dbc70d0b6e29641a7410b8c0621e441580031122217c02d885509f2239c44282710952219c45480a31b0e12740858b2b0b5522a63a28d370f1615ac4e78c2d092616aa433c745039e0bfc65c8e631119217e3a289b28b6b180c43c8003112221dc3a2805b10aa1cbc1be80690b6a13e40378e9f05fe3854035c06b014516d6301887900b6215443b8069095222443a2872f10f621fc7cd841b0c5a26c45b081bb0b6e16d452c82148c07180c425c88f105721ec2f447f191ce2212301c82b10ea186430187290b8a3c943b587931e0633546168a55170609ac1a088768c0720ac3f8888d1112182c43a86031d82296c335876f0a2e2bc407d8855003a066c43b47f18fe221d4415c31d10ee20962f38c0e8fe3301c44447ef8c062a5a3edc5ab0b4e15a427f479f8376159a2c1c82b1bc2160c14e879e8f8b180413e8850874f12641d3478390ca244a3aac3a9066e06d23a6c11d0e991cde46a83ba8d8b016c43846ad80b6218231dc341071a396415b428d851a0afa01dc095155e25d401d8e6e8c3f138445445ed802a17b230ac0391b1d183e39486991399182629d8c3a8bef22bc02d88588be30fd41ff8caf11a517b6009800b00b6217a2d8c5af1361157e4eb88d68abb157c362455787aa0f6c01e8065122915463a1899a853b1a2c2c1829c89c302f446d831d118613844de436986720da2270c0bd09c224d446d44e18a56138443780fb06f22672270c4e106fe14ae05e88da89c704bc20f44e1817a154446d448d85d20bac4fa4191837a1f6a00ec26b003a2bca0bcc0691e7e2282068c8af00d22252059c5570eae1cb428489ab016631fc2c687c5032203440bc40d982e603640ba4399893618fc37e433d827e21e452888cc815b3c943c9833c803b092400e80ac853719ac4bd429187d2320a06dc47900bf017c42d831d10ae090406d886f10ae0a6c186872905222954130834104be0ddc72c839913221b6a1ccc0db10de1a8c4fe88730d5214b4271863a8537036c437829110ae21ac14d887313fa1a8c1c3c30d1acd0a6e18a80db10de0a4412f817710d6215c1aa885d0a1217dc3d387cf180e22741868c370cfa123436d85d319921ab41f182750535075e0818d0681b7017c6b2886b01b62f0442b862510ba075c335868f0d2e174c2e68cc9199a3dbc1f183e10b6203cc1cc41d790b61dbc28b831515e2040442a860f0a8e14fc6c9892281b7017c18e885a80bf14ac437805f026621aa02fc3410ac221cc1d487290aba21545148bdf071a075c47480db0a2e183c16482cb12061994051885f094e07c460284c309c20f5453b805f070d157670c83148a57158443983150f121aec295886b19c6183c70c88548a57158443987890d461e2c4b2834107520aac2ae860b0b5e21842f8826115b22e640e583871216281c322884b046601b226cc2e7086512962b0885a862b0c54252885888c3118441244a5894a1ca430a4315862a21bc252872910d61874389871909b2216c2b088730f16239c29585531616219a295c2ab0f161e2447385530d46219c66c85ed18ed136625287130e3214ac439860906f22cbc26c4609894a14ac439875510ce26842a989fd062a21bc394886b0e261c6442b8cd902220ddc13082f71b6e24bc669452b862a21bc252872910d6187438987190e2a297442b8bc10a5621843048d9f10a918263b9820b0a8a1dbc4fc8cd30cd61b843048db7090209843f885aa8a571294394886b062a21bc30f8c490cd6040439b8854894b1db418a886f0a8a14ac42a81010ed619ac34884a510d51d562b789a08d970c4457581cf0b4e1e342408e70862b1b2c3b78f250cd621ac127831509362fa443043158d961dbc792886b049e19ac52d864d10e6158442d83150a3e0c9446783bc862b1b2c3b78f2510d6093c335831510ad1c1e32080a68c9b1b2c77886cb0da61c1c38987450ed2193442c47078f161b2c2b58b891edd1b2e28b854516362152326c86f0d261856538886a8a5714ec295455d85c61572118c3f7046115763a289648a5715047b743a18ade221a18cc44f0e910b8637082e10db108c63978230837f126c295405d8c2a1aa4244848d090a25540df805d0f061df413487050e0e1d543f785ef0b46196c6ac41bf8c2a1aa4244848d090a15642ae86cb0b6a310c4758318836715741d08d17036606dc0df42fd85fa16ec347865d084219342024a1d8cba19945f7876a9427150431c853b1e79284629e89ce941f18945d183ff127127de24d89dc93db1dac389872a93d3) (ReplayFast.packedGroup 6 0x191c17ccc5f112905c635882c90e46196c3348203039e1a443478171065a0be413084dc8c8f26fc1d944dd89ba2bac05e44dd91b6235c44a8a230c3a2f820b8c6b105921c8c32d86690d1e1a441418203020e1c7c0a2806309c209f44168421080a05c40228079056704cc46b41718f1e191c26e84e5056605c2141c6b10e3e0a0c69b804485071ac416487230cb619a4335844d040a080c0a286a50506341403c86ae85071a9433582830d5f2ff446e46a58d221a3c03c88d71d0e236a32dc6b10592080c1a087190d7a170c3648043108a01143b68341066a196c45780a11185196e2438a650bd22372301c89314e222922eac3f71a1d0a46212842d052200ba07fc86514cd03c607f80f08b6f2594022455b8c3a187c30585c50e06138a289ca711125138e363804488bb06b41b043f18f7201120aec01b1141055612785c502aa22543818dbf026601143b38f1882ab093c0aa8a9710ad05560dd8101069e0cdc0cd88928217325c2e280450e06093c15581450ab6138c46681550e1a1c2c08588950c4a265c1a880f3019616e426183e10fc1042e46d85af089e1c142d680450216234c492855908f209fc20286a31c8505562e280450e06156c27188cd07e2093c0a2815d14e20552085c4f700de19143a085bb07fe042c2ba845c82bb171438188c9049e0aac31285cd02ba346433586890ede0d4c28b80f30b7233ac40441558b8a1c0c457805911b62254068864506fa01bc26685b704e211e413f85131346055466f836e8b6f0df42db860b111516de02c8e8f0b9e04441ea8cad145216a64ba80a28ab701642e2870311b60fc40a2854514a223341ed86231192093c4248ec11596173c08185ad0e1a16cc3ca87a714e226b423e88af112a0fd44b944e387b6188c2e287031192093c15588491d82207c56585cf0cea1a2408188150e0a16cc49985050f2e1df4777889887e3171438183f089b30c7446243f1940a237216fc0d91a1106de1558191036e364216cc20500b1033e60a838e808b033c19b834f172e0114456824115ee033a156c3eb1071011616c804509b2254a022c0451e49085627b810b8b76042a022c9bb051e08544af804505be187a022c21512be13644a980cf055a0f540228059109224142aa88df06fe080c2ad8c8718f2145c2658b7301d225043cc84e3176e0fc22aac3370b520d32156c0cf066e24142aa8059055a237c2dac34d01aa16a66af8f5d0f7d0ab610a895f09b2254c101855b0d220ab22adc21512be13644a98c870dae080c3bb455596fa033a156c5bd06fe1ca43fb85db055a0eda26cca71019d0b7e06786d105a72df402c4215920a043a067c905019e0854087895e842b033c16f89530e52386402c876d0f2628aa0ddc1330c3d033e16980cf10e622b4463805b063a237a067c8c705a622b426c82d90e5206ec067861f0da2338c7b0805883770df423c828b04fe13bc419821d12921dec61040cf918e0b4c4568069099a09c426c837d063a237c0dd891909f201bc3218a1708560fac41380cf137201620ddc8c705a622b403484a90c220514155890507ee18b45b086a5037608541838a5889b3254c16c82df85a63bcc080805902661b4430f42d985b2257a10ec069099a13e4037821d13f50b4e16f8a43120a285416980590da2257431582d300b21b444ae82df061209040a283b3107a32d46e4829903b6136216fc2d300b2231c46f8cc710e6231c16982d912be0164368895d04820b7c5de89530a2e321c47b8a1885b324142f442d38aaa2ebc4af82d305b22572169c8c705a615564a984db8492367a169c2d309b6237a169cbaf12be18ac0c7830d048231c44d68a5501ea0cd413088e910e60b0c1bd82d306ea293c33581291d5d136e315890508b632d465c87bb05ce2952246c20b00b10b7e186867d048a189452d86db032b19f41228ac71a2a3464664819504e90b7624686db05ba0b7c4fa443b8c8a30c2181c3d518a21752158cccb1a92160a140cb5f0561087e242880883e31a041888ad3016219bc1d683b31e36171c21d81af0f9a208c0f9808b0d6e3aca085c4eb00de0a042d489e681cb035456980b10cde136c238405990960164085887708f20d041818879126223a4072888d0336220c42a852d0fdd0396085887700b20c0c43c893110ea097c474834108f218ac26488550aaa0a2c394852d043e129c0f880e51716063428b813918f235444c14555821621dc02c8479060621e449888750c5613243f7885489930dec78e8a548607042c43b834100b211e402d885500062244363888d0606287c4448875062e36dc130838d15b204a4357878a8607016408588770006224423c83410e522c020fec5551011042e501805910f621d4085833714e222243948003069a03546e38891046608ec2df89570f2e1e543358cd50d321a444b08311185a3d741cb83b308ca251c759856b0d461e3a085c875104a21e202cc3030c0621e402c810b1abe21ec1ca81fc8607180c43c805910f601fa0fec0d50f7e2bda085c059066e042c0b288888217180c43c882b111e000c44887290c1e042c6718c790ed22234616866b0ad61b2a085c60310f220ac44780590006224457b82330a2e14ec4e787f707aa2dcc3f840598c0621e4001889110ee1d1402d885510f603540858dc703fa101c02c887500d2)) (q (ReplayFast.packedGroup 6 0x1d6c16940bf8f161d14060875b017e0b4e2d384830a82273c062cb7d18cd02fe3c5878d0d861d1438988870b3607e417f80c5017e338c3b480590c9a1b8c1c1828d038e180a15ac6c30d461c74389888704e2214c06082d305be235c46985a716461da42d7860b187619ac37185150382283405188cd017e0ad217ec4830a2e0bbe58d89ce85bf14ec2a08c3a85a70304671860f0c11087e35688cc8183030435d82d281831a3c35d80c10cd22f1438a871b0e46198a060cef10b261aec34782ef0df215cc4f280a30182278c485886511020bf43a2838105be1aec778854500b2145c10f42fd8cce15cc35d868f05de1be44858881061e0bf43b5430f88d227f445c42fd8e523bc42a280590b26145c35d868f05de1be42b989e5014603044f1890b10ca29fc4408271092e109c30a89fd070205d410fc64d136e087a177c68f0b2a1da4389878885a71a3c3ff421f8aa2087c48682ef05a5087e2a8849b043e1a3c53f88410df2181c31f864504e20bec49c88a10b5e1ffc2b9886518ca234c23d84f913c1087e24d85510506087c30689c711a613e423d421f8aa215ac10f8bd485e311ec46942ef8ad615cc2a8840708020bbc1418bd519c61a5c24c89390ed21bd437c86230e2a0bec485824f1142125c567894c85df3bc428b854516360162169c551110e1e1c389892705de151416942ef99c6103c3b442838a7615045ea421f8a822c8c3c4419f800601144558241033e367c02c419f94a20aec35d8af713fa23120bbc871008721742f4402981f61d7200bc029002e0d241a3871900860d1c1a48017017b0f0c2f440438bae21f2014c347002e0d241a080291042280c41a402986920d1c00b8341106a0f0c22584490e320cd4093887d00521dac5388c3e80530d1c00b8349068220d41e185e7106203542aa40178052010c222810718c2002c17780bd050601141a082ab068e1c643b6876b0f262a5450e83bd0a2e198412d89df05f60e3c0bb819f0a1233ec347866b003228ec1258017129e3c642ab85d2802f1a3c335864f002e224c45f89631992087c44e40178cd61c7c19a8723002e06cc3ba82fd084222845078c390d0902f605e8029008611140838c6100161c643b58793056629ba177c0290e32175a164c37f146d081636f89a504090aee0c78a10840b122448b40298682010c19a80bd01ce0eec1bf8029034323140b8ca03115500a60148977008a0cd41558143890e17a208ec897024d039e464812711b902f6014871f000602963c58044806723d42f4402986820aec19a80e7005200cc5388950806717a453888f480530cd41a082bb02860814073871f005202f401989010b6a041c0198553031e05142b785730ad624fc66c8aeb023a3d744d6834d0f6e22ac11980a500c60cb422f80a28067154c3408f1b0ade17a41e3870111d900a619a83410576050c1d4820501ce010c08383490e321c8c014803281cf22c409388c480671c8c0d581a10a160e24682803307d60fb40738ad080671c643918b750bc500a60148033006a05c42f08641070108160a181cb800601120a1c043020e0d241a0871f0e320cd4391830f066608140a181cb1dca06940d5817d030a020c014857f0146002c27a816d022213943c1876d008a0bbc73e82c885df23f4093895a85930aac46288ab1d96170c40e84208397041c021830f02860114102834106920ccc00c871f066a1c8c28b85450a7a164c0e5857f0592044427286b31226108c1b080a305e20bbc21088b7118a26a44554361808a0aac0528487116e2314455836104821e740798988884704fc4ad42c98a7a150c00585450a2e1c9402181070e3e1c8c0b684ed1f0a011c03281990146244c16482f105de0bec33484050cd6181c0228a6d073b362c45541cb820e072c44f802902d9050e102830f020e0d241a0871f0ade15cc0a189130f120bc40518f850b263b92102c3410692041c021830f06661c9438f8205073a05f40c2857b0afa1ae42118ee50356028c041845f9a6e002a211c5530a2e04fc2a4858b118a22ac4ad846308be0904315830d09122954150891704d6011c27b8eb70c090e7601881a10a16020c2a4433386fe018c0b8430f857623744648335024d0aee38c85d7040b010c222810718c2002c38c82830afa0812141c719176a1daa102c38f0cc21daa0b8c17502d6137c6e2416786120c3446d4079827e2372021c30f00f20a3c358820504060d0402181670c3e05c414188d7117e23d41ce895085070d04127807b15ee23120b8c6010665059e021820306822adc4578a7111ad010e101830f00f208140e78647050607d4102830f0e461c641a0820302e201e4083806304ae0cb400581490d621c9438f87c5121619040cc8d5d0bba0aec0b3866b084615d40218ec90aa63c6c48b8b03127d191e464810f11b913763408f1a865b020c56b430f82e21c647c5876c85072bac2704079861e08040fa81cf050601e4323871f140d0a0e187828302e2073c38c8c87001614fc6708646861f0a0c10181710e322ce43b6428384060be410281cf061d01e60a28079008905c635882050406073c32d828302e20cb419982f9061f0d041d983af06120c3c44988ab112e1e02199c71f0e4609f428f8404865b05c414186b105921c8c32d86690e3e0cb413e885106650cb61018171039e) (q (ReplayFast.packedGroup 6 0x1dbc6868e4885c7359412788be84df072c2a98887032209bc16fcaf705c60b7c1e580d50f7d0b8e1e484ad0f7d0b7e19b82ab03221c44283898b03961dcc07987bf12da10e43da407596e601d426140ed8e861e3c0768726821f149c2f283c5021d088e73f82d68047008c11d839501de088a15dc30910c50a4e19b82ab14d628c212dc3170c5209041d98d6310c630bc14c831b03a6116c12d4285859e0d3212ec7c311d9096e1738464841f15bc022420b864a0b8a059c519016506ae48e86f483173bac02c4185835601620bdc4f30ad201020a9c49f1eed042e10d896712b5042647b805881bb14fc02c40878576016203bc031122d01ce47085e880c3061402c403f850a101201ec6c511b900c60858315007e14ec030844d0062016407a80dd007a13fc107876f0eda1c643898ee30716144472c81891aa208642d0886506ee073c377838502a6011c5c38a96807b0374085803f0a7601842b484b30a2a01cc14986f1007a2714483859f077900f6018803f088214ec03080730942021c25985690a2a338c06e83ef021604240c488e9063a028c163825b00ee00f40c5407380e6037401f853b02161f6c0e784b30ad200c402c831519c60b1428f80f5029a044432983aa80e7018406e803f0a76042c3ed892f096615a428a831519c6233c0cc82c500e6271432984f081bb00fc29d849b01ba058e2b4898081bb03740b18d6f00c1058e24d803f0a76042c18a803100b203d4671820b02c604640a681cf02f6169a105c03f0a76338c24588ba82c7325c45f40dd82160c5401f853b076100c6085803f0a760184105876f0062126c2d38511034a03740d3415597ce2ae2018c03f0a760184105810b08821f6c25081850061042e01f853b00c20844085815504ba058c0d2817f0d6505560aa805884bb018401f853b0ede0f0443286f104b9055601f853b00c227dc67182df049e179c3b7866b1b7e2e8c0aa42df807e14ec0308ce30eb6179c3b6819b114a280c582410b807e14ec03082110b4a15b43594031834e00c40424061807e14ec6718061021502fe05f870310362332149c03f0a761dba128c715080900fe6b2803e847b094411e403f80c200fc085c6d3008a042c05f428385fe13d44f7410b8216093c17e40bf8e06235a01fc0bf007e0a0c6b282b4850702fc01f860705be1ca4092857111460a0c14942df807e02fc16f8541065a18943118c850506226a196c6071426229424d8ba285bf1b4c16f821b0edd0b7e01f80bf0c4a188c44d8283190a1a5c41f42b58c161864452403f817e1b4c15a851b05be1a5c61f80150016004c25183cf0c4620644b980c70f8e00fc18a42df856a146c19280bf0c0e070437e857109323cf43118a74856b0c9405f86070da6185c305821b03821bf44888499056a29d205fc2df017d0c3e1228ec085df28ec1a642df85de0b7c766805885df0bbc3c988a51476144c0cd82fd952e0c52177c3250d1e1dbc17183150a2e0b7c0ce805885c7084454642df8a8a3bc215ac68f088616f439487068507126c227863883830c9423f40c585f6377205fc0bf056a1dba05fc6d3187e02fc06280c18d2e002c00a8013079e0f4c3698c3f0cd625cc79d8c84817f1b4c61f866b1309018636980c100c219ac05f856b187e0a0c71d40c594e21f1a05fc0c5017e070430642838da61d9c61f419d81ee2bba062c0c105690186060875b00c2031416f4061817e018410880c10eb6120c17185170a82273c00a800b00260f441e78101033a2b7c14142e3817e0b8c0308ce30c1a27dc2b9886501461be437e830b151e125a030c76f0c9a0bbc05f82e3125e120c03080c10a822da464242ef8182126424d86c711ce0b7c2ca853b0506268453a87e318cd0b7e25082de80c3030403084a1056a0b7e3b481c10e2615cc50342b58eb6031628b853b05dd0186030864d017e03043ad82e3125e120c06281c7139d031630685ab0ade13fa030c49b017e0b8c497848300c2193406282df017e03043ad860d0a2e273c4db8282818b02fc24d82e3018a0ad2171c321179d0ad6051892f114d031605f849b01821d6c04b821305fa0d7205fc0bf018a15043078b230862398c17f864d16ca157a062c30f056a02fc0608c3b002a002c00985ed079a0f3c06285530ade15cc5ea82e30ed21c4c1968a7516061b1a196c49b1cc63502171c6c701820c3c05f8c3b0bda004c00a800b079a0f3c06285730b2a0b8c7318d4114ea15bc3ee8bd485c7030418787450666319a062c0c1061e1d6c17189cf065a1d1406243338eb62df44e7432d85c6221c060830f056a002c00a8013079e0f4c1e683d1187617b405f878709ce1b0c14181bf05fe29d402086170b621ba46fd8f3c85c70ad4171430f856a15ac29d82e393321da215ac2e3049e0ad43358a5b05c71a5c34980bf01823cf42b5853b0382168215ac69701821b4c2df8887074215ac5378c3f002a002c00983d3079e18d423489590c0e0c3a05fc0c10da602fc2b7856b0b26338c171869714de30fc00a800b002617b41e983cf09f229d431182b50b7e2564234830f990a09841848db485c702fc16fc5930edd02fe05f859903810b4e1eb8808856b0b8c79e41c18f161e3438986e50ed102fe06088e70f161e3438e87450d860ad405f80a305a6166c17f81c1164614542f642d38182) (ReplayFast.packedGroup 6 0x196013844f0b8217ec00a8f030e321c4c7bd8402808f009c22780c1008e019406d800b092a1a5c37e89d517de3c0a0a5c027089e00c40cd805f130613f40f080f50222052c21740db8d1e27b2032c065093e1254193800a80cb113c018863900161a5c1f4847b0dfa1bd44ef85f9033613f42124047804e113c01885bb0e820ffc00584950d2e0ff41f486f5085211ec300804700ca063c40b8287160e036a0c7c7150e461b32060c0271aca113c1e8844b09460f3c1e6843f1052086c2dd8319102e1804060828712ea0c9410a80a3027613c40e283bc818318042278031033625cc64286250182054c3b780710146063c21481f70dda0ef210dc027089e00c45ea801b18ce066c4b984fd084a10ac24f8070804f009c0188e1901ba1db40ebc719031505665c1876e804f15c401886d30752086c221864f0a3617ec34781db03560b0c30380271222238444d82ab1c4209245de835310c2075c08080f3097e16e4261819b07c206d411c8470804f15c410d868f0a36193c7108cfb02b22294125848306a6132c51f8027046e0b4a241c44300623bc40c78f1704063bfc19341598062086c34784430bf606ac3038e2119f60f6c0ac82df09861c2c256823d0b9511ee28f8ab08437086c53a86970905086e2b886d308f6086c79e84839c422c6c1fe447b925a00c21fec3d70edd0bce46d803111b90ace185886884eb13dc138406d891e0b34113806c82cf1e141a84057889e015a072c0e518be236c1fe81670a2e00c414786250492201c6df8b79119a19ac57788af089e040423c80dd07ae30ec0ed872b0bf625a41798f2b0655059e67188d70c4a09246238dbe81cb23246388101020603cc0b380e511ba103c120862b11920d3419c83370f2a1f3c13a82b282cf09044648c7101e6040c3158ceb0f2a1f3c23d8101069a2bdc387813311ae09d428b80dd07ae130c61d83d50d221d1c2288167119909d63948771053609d452a41678da6059c52a8d6904eb345413a447b9192039446e4469813e029222fc18d072511262bd80a4887b0f5c21e444780c20692222c353069a040c19c880882eb01940838174887b037461d443b87ea0ffc78688d2886f154c1078b0311a5109e08381051061108e0be81cc841308241f685a68837242c3eb423187120f2a0d3c6a304620c2a0c7c18f0a9504360c7810c831b063c0c64059834e01620d1c1a300b106a60d48058834b069402c420984120162207c54500b10fbe2a1805887db14f402c41f583ea01620fbc1f700b1041e0838058840f081c02c420184020162101c20300b1041608280588103020402c4083810601621ebc54700b105fe0bf805882fb05f402c4183830601620c0c18100b10f4e3b986ce808b1e1c02243cb8f1201121e4c78d00890f0e2b98044876317f402243af8d9201121d5c57900890e862ff804487131b0c02243878d760112185c30b00890e0e2df804487031d0c02243618e8a0112035c2ff00d50d763ab855c83671ce40d94327924600c201dc3270075017639a805c8577016c15d411f8e7e047a1acc72d0ef9007e02d801e86971cec2ea43338c5625ea196c73b1419077e0ef8aea83d31cbc0f443078e7e1d3217ec6250ab50b963108386837f13e40df42e386f6195216fc4ab126d0b6e1bd865083cf14a40f342d788a213a216ac4e10f5104963948124815b00c405642d1864e10ea15cc379109d0ad620d863c8447190415c404d8e7e0132007c169001d042e2e2810a83f318fc58441ef86f6293a0edc68f1085072e2708f188247089c4ea411f82320d62076c1f900b1027e2b580448113016c002831480fb03f4077880880eb126473940179b8e035473f834c800b0ea408782ab00ea09bc0e58773000a02241278017086e10e464e8cfb116223d41a5851717f2338c2958aeb1eba1f643ac401781aa093c11d8dc70466386402c83a905be1e442fb88bf160a1eb417180170a56321c6518311013e01f477582d518ce145c32787f707aa24ca044c00504de01d470c80591b8e03541a68af7066a0ce44588eeb0f2a07bc401808903b61634575843d0b1e145c24888cb100e22fa002c26f00ea0012065cc7f06a22b2c5898470800b016c0e5874500be0ea46e380d5000a076c573858d15d60ebc28b852b0372338c3638cd900d2229415a8a3b01963bca002c05b03961d1402f83550ee6386402c8005078e327467d870101d2145c0348897185e2b9c18482411b9210cc0e782e5188a0b42002c0d51b8e016c0e5874500be0d5470c805903de08ec12082230f2a0ecc3de8947023e0b6c66c8069114228ec09181310e52005c0028ad911d2342c15b848f13d60a2c07641ef869a0ce447987950f5e0b5c1d983ad03de251c1728cee84df01d470c8059021e016c43889011b8e000c06a8045002e0b7c462826f115626b46178ae7061209046e488f303b61ebc23282e519da3cba16fcd5f05bd09be3a2837d088e01a203ac10f00ea24046e3800301aa09bc462819105bf2bdc3df8223106d09be137804480eb072c03a826f8e8a30a203ac1cb0ee6043c1d4830704de14ac099896115d6371c18880d5013e06f42c3858519f61554219879b12fa0bac40987e90dbe1b7403a86290d060f92137c1cb0aa6386417e819104de27d41ca82de85fb01641d485f7002e3bac52487c70e26))))) (q (q (q (ReplayFast.packedGroup 6 0xf2000c61d0c2218ac3148951051622ac48b821b047221c4000826104f209fc46286d5127e13cc1218717096a05241e842398c52245c30e89510c5622ac3088215127e01bc0ad88c50e66086c27c8607066e054446e80a107060d3c074810105b20a4c0b682770fcd0856156821482a301bc0ad88c509f20dfc10887d308e603640888295128a36ac12a887c8003184430e89510516181c3148917102e24fc31588ab10e2016c46e82b9118a0464398828b095203ec65089d91e1a0fd41fd84030fd60e0c3f2815f07ca0e7c587800102a1086e31489170c5622ac30e89510c220a2c303821b102e24fc0cb88710e62016c46e82b9118a006c08c83830fce0fd45b041978516205c49f806f02b623140028197003623741c1837f13e2250c70c8945130e1dec0828df2843718a448b862b11561844130827d04fe231410d806f000a23741bf89f1161e04445484107820e041443e421b90e2086c114c05b11b9086e308862b1156076e43881c9826a2efa0cbc28b04fa205c49f801b07060e84428418f868209ec2678e9e82f70c740ac4141869206041c64135866e24c446240d3806222ac02b802f061e245a017c0310a2e00bc27c84f3031d00be01880d3088611342a7849b00ae17140098141005e09c40bd81c1026905ee018817a8283126c2e280310c8a0504138813502f7237401e870305b2083c020414180621914455849b0b5e182c0bd88dd026b00c445582450c1604d40a086f9118a0bec54c417b848a126c18489e08283123437c804110ca072412f41358062199447481a0805f1d8c01740d3992e021a02bc51700ae17ec58d808680af00c42e289010026145c02b89170282188c1ed84c3099612ac256823d097d00ae1bd81ef01fd004e01886d3002604d4015810b01a61c0c46e415994e22312069c159093600c423381350056339c32e86d30216004c396866b01a622ac0bd848d032e21c427c80410aa600c44a8849b132a113c472802f1bea24fa0cbc02b006204d4369810b12a2119c673865d02b2034c45582450c4a19ac0aa417b8062119c09a854e82b300c409a802b0da6042c4a8866b0242245a015c02b0025052e07288948273016c2b040138062052c009838902b2142c0df81390a9a1b1209cc0130712052c0ac850b037e00c424d8079027205ec28b813f031f24fc5bb887082b3004c373865d0dc6052c24d84670062339c57e84f90bda04fa009c13d026a004c0a5849b02b21bec0c7886507860f220c7c0270296126c233866b0a2e09c40c784f9005d063e0188765007905660188013029619ac28b844f0c8a05643b288aa82b31d9406d4153940622fa009c14b0936119c346863f1a0a27a400a8013079a10942c983c88297052c369854d026a042a0a5c4670cd6145c01881410296056432e81531e7905660a58911027a24e40138b030aa60f220a5c14b032e138a0a5c0310a2e19ac0a0814b00e5054e5d783ec829700c428b866b02820f6c33584d08283245c4a8862307b634b209ec20f0702011209dc361079504e62cb80c1125d04d628b8b1b07d9036e4ca895081a7191424d89d2808f0fc41c1804681830e241e440718bda30ea036c361008901961b080a4808f27a41b6403b800e138a013c3830795001e0138047089a113c01d800700da1c8c38c83470eda0194287838e80db0c94226844f071a143c0c4876d0c92028c168806d0715001e6b28007066a0bba032cd5116761012003c047000e06241c64007808e1134038802710ca001c023844f170601943b6860104a1001e013800707fe011c2268479033623a447786a11aa204f46de40719aa20e2a003c047000e00ee389876d0e3e2e0a003c027089e00ec38c814b0182001c038837f101901c639b80078182009c227803b0e2a0db40a58717008e01c4192800705520ee2003c031004e113c6b28047088200ec38a836d01a61b9401784fd029611346a88717018201c41928719085239bc003813b09e214441c840d38076011c38c815880e318042208d65089e00c41438385002200241f980d302a61dbc038850b085610a427e86ed02761fea069c6e70dca0f0422984288183009c227803b0296011c2268d5111d100be212802f085900ee0238027089e1db428b80dd0a1a142c060803b01a6036c09a87fb02720d9c43283b8826b00c40cd805f03c21db428b8d6509fa050206dc027089e00c414389df0c020ef437d81cf0269034e2e08bb280770304023876d0a1614340138d65006224ec13e80db09e2034c051803b12520dfc27e40d3889a35440694141852204d6240859081b70c9406d81351396028a09ac09500760dfc0a040db864a11043d084f70276001c09a83f30b5103060238027089e10443b6850f08061c8c22685c10c020b341c8406587720ef44f88384808f009c2278065008e001c06080db0026125434b8a1b02a61dbc23d860108c610a4038819b050e1dac0a5c7150e26100a06dc68f1e862362060c027089e03042fc8a1b13d21a3c0a98326818301940238027089e036c0098027092a113c34b86fd0642054c0c34065804e3594227803100ca0ffc06080db002a125434b83fd1e061dbc23d86f50e321c4c23186a302960bbc38483371a6622ea060c44f045217e40ed8a1b002901962e08027089e0194208836d04521c4c0ed8f030029) (ReplayFast.packedGroup 6 0x36c15b81310891036e1aa8625032a236c03ec30b027501360028010805f09bc17c40278742009a008c011009a00bc1dd80db07920f2c2cb86528023013403e8010810302041218308831b25bc33c4011805e00441bd804d058a0c520acc76b1e060632008c385009a008c0ac801101490566018838302b23a1c4614011813e0f0c026803100460f2c090889311860924008867d17d20abc45a418d8cba1a72008ca1d034e1c64771838b031a004459d41a78ed63c0c34e415980623a1c16a411f804618740e5404d805e013418e802302b2013401181a709c21a1c08f41a78046187471e415385f6261c1e183c90d46269208fcf3309c5045653881b481b70eec1dc81ff0fe902060a980a50e3e0aa2026c26d009a01940d0404d84da008c10d88ab1202154c107893f022a256c069804d118a0d8404f83c3048a04ec11885b7070e069c05180db13b6339c48b81c7010219ac1ea8d56822b1894122830d0cfa0124110846f0e160452026c6250e6234641228119009a047c26b84d304c609ac38584af1326173c4b883d9131909b6011868704da093c59a861f1b7e182c271428996f2230a10dc02f00460484153830f118a08441bd83bf0436256c069828884373a1c10d42a780460ae4153885685730484017826d11260dec03a8032851303fc15c83c30dda169a096c12d03de0a241a18ece861312341de426d854e008a128c38307620f2a0aac49d13b901d6108837b077e0d841a583730682352c12882c302520632017c02f00fa01d2078c26d101101d603a805b02ee00bc01180f102aa13340348158847f0e5c3fc40f1804600bc0aa815906fa24fc099824f09c203c448b806f018e0274138884681e3101c76081a7080203c20aac023005e04cc2708687049e3ccc5f4830b00e6126c11f407580ea216c017802319ea00c4270867d0c3a093c0aa42b389360c2c11fc09d08350486538802281e309fc434407580ea2374017807d80620dbc2704075805e2324011875b00fa14d407888cd11a213e403788db0c8a126c04e85210836242c03a83870d3e11fa03ec02300fa093c19e8b3509c101f601186870241015e13f82b2805f008c184805700460c24017889707221ecc11f82531b9e19cc404807d18690e4e351813a872314dc1cd4309805e136c011425186c204ec1288392827b0e1c09e41bf829a13140888a3c813b02740df42fd875e04ea0f2c4f903c900be01782fd112a016c42b42fd805e0bf41848022861f0c54438430980b60c54153803c822b1cc43128a5b1992045217ec02f10b6019e6608022805f008c17e802f00af22ac01881ba805f0bf416c8023072200c446e830900ae13e424d802f0b55015e01882450c4a245c18783db00ae0e0c185806709ea100414c8261144a1082033c38300621694218820f013e10040338ce6872314ac1b7c13300450d9618b836485fb008c1b782fd1c790dbe44a8023134e236c1b7840706790dbe0118895119a092476080e486db2d9c4fb43678786169a1abc3a105fd0d2e1bd80ff025a352a193c37b14cd064e18483b318e2064c5ad41bf878606fa18cc261004109ee1b0834104f60dbc088826106950bbe1b0848d06f20efc4c383c301490b361078bc882a712345b44033891a0eea011c02300662542011c2cd11ae001416688d70e0600c402d886b02a622941778023117e0d841a0813b06fa325450f80a504f6025417a809f0252117a011c2ef059a235c018894f062223d41d9807f1316008c57b42ef859a235c018894f06221c0c02d886b11ea103c3b7866b055e366c12d88bf18b204ea157c40f0eda1c643b782d9006213e423085aa84b7016c03f83b3072a0aba0a9c2cd11ae00c44a783110e0623d40a98bf504b604ec1d986a30576078c22a845b10090b9607d8ab9177a059c19c833b0a4a35aa169c65f0cba1d22168c37f040606940be841e859b0b34168831d117d0b461688c0d10d50b462f382cd94760b3454b886a859b229450188bf06f62f2c31883b8846b0c3411a42c3813e019215cc3c9078603fa156c17d091a1aca154c3c90716029417a8382852b0f241e583810af50a4e30886a913490a461c6817d01450a1e10380a28427084c5aa427b86c20dc2128c48f06dd06ae38188d704a206ac71488d3089e2374018868f0c72120413bce211a7109463a08703035717ec22188d71c522374018868f0356147c0a542438786261a11ec20f014908e61b6813d0801088602a86268437000418e88ab06aa06560ca82e483cf0ca41df41db86821b020cbc9ad1155057e18e88ab06f6000418682410532098475380211e7e0d8406f893e82b7245c0a8831d03ce23720a8cb7d118900260048dab0a663572083c8ab122e2544321828b020e205c49f873102be01bc0ad88c5032e13e40a888dd01422df41c1898b05b21f9c07483f51d1605b20cbc643032d057e14588ab122e190c40b893f0e6221c401e84a90572231408c8b0f11662d841fa83fb08061fcc1c187d502be0e7c3bc827306ae08820b9c1350699041e455891704c209fc46281db127e086c083827f118a09f4130806f161e04440b982ff052505ce0028e1911ba080c1bf8172820f09fc462827904fa098411c806f09f2001446e8e1906fe27c45878111020e05aa11cc27f118a098410dc6d510e1076e4a8821503b6)) (q (ReplayFast.packedGroup 6 0x2162176c62f00aa105a099c13309c10ac66e882b085cb294c3408a030c3d0b5e53082d70c3d0b4e13f82d303cd0b5e53083f8801309dc0b740078012001a10ac571000d041e10a800681a7034c08342d581a60b920fcc1f9000d02b605680068217042c003400d801a001a169c303000d0b1e6b28006858b0e9c003421d843a001a15fc399000d0af625880068573338c00342238446001a15bc2bd000d0abe296800685531e4c00342a785ae001a007c00f000d013e027800682930524003429f9aba001a14ac5d9000d0a2e2778006851323e4003428790a2001a13fc957000d09de1458006824b049400342758cae001a139c7e7000d09b6228800684af18cc003416982d2001a12ac4bd000d094e6fd8006849f3c94003424b9a0a001a124c3df000d029e0538006848b1e8c00342438662001a118c69b000d08864b380068437347c003420198f2001a0ffccdd000d07de346800683df1a4400341e78bc2001a0ebc255000d06ee12b8006836b18fc00341b187d6001a0d5c0d307c9065634a8006830b1a64003417b8bb6001a0b9c5dd000d05962ef800682b316f400341338c82001a090c693000d045e394800681e30f9c00340e58c86001a06bc007061a0a2c48b820500aa2a8c35189c1053d034e2e28006803f391400f40d1867603cc1a8407785561c4419c833b10121a9c3ef40578e120ce419d8bfb05ce3f22025c0771229008e42b872d0036045c612802300961062011c47508ca1e543e88273067d00861b983be800f008c0998006803b1d24169881705ee0f4a008c1111d1e035a003c0230022281400e800700460084495830e803b008c0088a050042004438182f3000e015c00e82db0197187c064ca0311850076011803101a60074455405789c20c74018815080433864003401f9202007c43840078022001c5028022800f008c02b80070042093c026ca97061d0086008870300ae001c179802100460b6c1444021851e008c01880d3003b27dc4cf8916800f008c312824f1a32008400388fd019221ba003c023049e18940088d190042013400e8007120221c4064c0fb13a2032a026c011004633042524021803a004401186250e06093c0268203140606d41bd802119360eda05fc7551359013600e80110e06039200ec0110e06007409081b501e2008a00ec023049e00444ed83d50c4a0a3c3818145003a02fc10181b506f603440d88f3f11d2097c49e83b702fa272417680a3122a361c064804c81a30dec10183b705f6219414c826103dd02fe011824f0022276c1e2872d132a1a2433586251a321c0c46e876f0a2e16e4125844480af00443818023049e187c0ac80bf0062015c46e40bf82b2034430f80110e06048405f8007036a24c445540bf80221c0c46e889503561294457851f087a1dbc3b6866b0c6e17c405f41598c3e0044381802302b200c446e88ab14e235bc0da4159804603440088703024206d4078c60b049e296c33586890cea27cc0788871019703ec06540f1952e3d0c02f40d181a2187c00880f1000e22ac0bd802281e30044381889502420b0445740d18c3e008c10d80110e0623740088031112a23240118145049e296c33586890cea280476083d5119a1914037804d090203c413b80d081e3008c008872d0c1608042d78337131203cc25f84c10e22162c2dc80f10dfd047e2d1867a80f70bec1844067877a0e340be8864803b0924312801c805b1c7c1e540278322364200ec61b003900960fb82868023008c03d8383004a00443128e3d026616dc4ad4011804e009403d802d0022008c127806700ad009e012802300f60e0c00880270c4a38f4480811f10e216dc0ff895a823f189471e8901049e0514271895b0cfa065408ac989020603cc11a405782e622aa013c023026600b430f802300f60c2c127813b0eaa0d32012c05700f600b401d811f0046093c008802713e604540ac867d032a20ec5f1802501e6330411a4159998221ba08ac02300f600b401d81ba804f00b410181fd004600b403d83830076047c0b28cbf01d20f2c08a8251004e0ef40ac8b3b065e075c00a80bb07ae06120b2c61f0cfa23ec1e5411580f600b401d838307960e2c38c815880f7079c016801100460454743807b10e224ac4ad820710ca05940be825e840f08841de871f11c6081c1c5829505220b1c59d4115805a008c0f381151256072c5388858822b093c54b8e870752072c08a41c5879602941dd83b9038a1fd2110c231077a02940e282868437080c10d41e780ae0882096c36104620dec1b089f103ce04b4051422180463a1c01682030046086e5e581658eaa05920fec2031529019e3438588805b00b402bce19002101362178275085100b6016804d00462d9442d402d8046013412780671192004401688db023e19f461b88cd00de3a1c41d866d0b9a0e0c27583d507c20f8c2d685b31072234c02b88af06fa09fc15f87530809015e4c480f303f900b6011804d049e019c1478a71115e0344266802d119a10047608056805b019c1be8361009a01bc555842709c609c41e5838903ea27fc016420187c6094c4ed41f5840207d405140db866e0b743e481af08b9019e033804d1129019e03380da83ff18941248bbd01f619b429280ca83970d8402f40db809a036a0d3c1011759036e008802310b62d8c1b08341071a) (q (ReplayFast.packedGroup 6 0x20041ea845709761c34005866b0442042c0d18001127e01241ae8076801724c4455834104da1cb423c827702ca05ec10d80851dc6002c4ad8e59000221341bb40e793e617a2069c31501a6002423c834112622f7443880e3922e22ac07d8aa902220ddc13082410cb1034e0048315126209b423c827717ba21c445580fb04820d44384851d127e1d244e1825681a3027c1f685a4819f0e0c29d809f0b4a0d5c02240b9866a0294128809f045902de08b8185139902d65be8092806b03640864009801200d4054c093022e1402049c117081e1db2042c49b001e0ab41848123071d011e13b830b02d202a424d8249001e011a01ac035175e054203fc07f198a032a03fc8970126224a039c13f010d00d601a81a100c302cc19b89ad02390166001814a80731d5401d403580120a2c01a8059010a01840a280391202231446e8917015214ac000831115d62bdc03f825b04660e541cb880b0cd60dac4da8164807302a4295803901660c4434080730c522bac298823f12c100e601c88ae81530e0c13b830b0471018603080858012020402cc0590006005202cc009091a00d4145827700b20dfc10584e11cfa04d4164897f05a20a0c28b808707de24fc5b983d5010a079c05381d70376198443e80cf041a061a042c48d05920dfc38c82130521016600482ab00b2072418740599cfa1d540a14035801200d402c8085080e0a3c03084f900de041c159852b01a60aac65280a9016722c42f440a981da0cdc0a2834f01d205b40f8811104b901862fb8337177e05da02cc009006a020201dcbbf10ba049a01ac035000633d201cc8c9012500d6004848d006a2da43358407051e138452980d2806b0024203828f0382138473e80d2801709dc279859c8013002c00480391c3200140a58117000a22bc1c18035042a233417c852a806b021400282ab0706045c13b8149052a0a2c457803b10b607d408388d3006a2b7c5b980e907aa094c12a81ef03ae10f461d88310306069201ac1f50a2e080461d80350516045c13b816f00c223fc4f58059034a075c13c80bb02c100ee21d827304f2050441840398016001400ac8af066e039a005c009070600e405480b30076230c08b838304ee0a2c0928015116a029c314848903de0b4c071800a802b045c13b81491c320052054c00900720e0c19b80a90167386408b875b05523c0c3b6876b01ba19ac1e5810b190a1a8c19940a9822e09dc14581250152029c0f78e1900170a2c0928117002a1db406e800a8153045c13b814912f200561458125022e0e0c154876d01ba07140a089e9002a09cc1e682a304a900e601c80a9118a3aec44940a980720cdc0cb83370a4e33ec09340398072043c4624039801200e41558383066e3864087893f0152101c20084fb04e6098413c8363023221c410183dd146102a614784e301a61382042c383074209f201cc28b051e0aac27184e109ba24040698001091202143358038810b0cdc16e890f0db21a8c144826106be0d8c0dc801708c900e648083370d0619c400b834d08e208cc18082de8047080c1bf83b7130e04bc1d5842280370a7c3b2400980120a5c00288af0036052a00ec2a90879006e00d88d30b76386400e81d703760cc4418401d822e09fc0f7843d0ed9002614b803b07520cfc335818503de008c0a280091162230c6338e190a06080c01c88bb034622d431484890dc20c34449837f003900e63968559195e3a3c65180390c5212246c8890f05c206b43e44039816a0fec3538156803b037408b85bb020e12cc45a82af0c52122416981bb048a041405b4009828a19ac396803b04ee002470c820300720214136801d1f66057431582410229021670c801b0cd61cb401d83a905ae243c16e80db015228bc0428489036e1b646128daf078a1052042c89b11c20a6c1208a550d4e03444c482630206202201cc1ff0c3e0374120898901d2111a004c01b028a07bc0c2866b0e5a00ec1d4811704ee0a2c2708e1900123ecc5ea850301ba00e44868629091206dc48782dd0db21f240e6403984060dfc0a48a37006a3aa40eb86a1105d00d604280a302fe0162004ce190076138400d81450752045c2dd80090c5212240db890f05ba0b4c3e48c25046616445eb8414801316ec083837f022e29d40048189130e08c2011c297067e07bc0c2802310b2319c07d8e1901ba01840c5833511fe0d441198e3f006a0952011c297067e07bc0c2801b004602e45ea8e1901f603744c4823304822284030818b04aa23fc01ac039006a06a2011c297067e19ac01d81a301660b5c4f983370686243c16e80230482034455c8989020608d2011c33713e6215c44d8ab9091208ec011434390de187c1208ab881670a5c01d833f0346006c33584e113e60d0c3148489036e02cc16e890f0db230946d28dae86873034430433f852e0cf608b876a866312d41a482ae852f0a5c18ac26f1f790c061ea8164852f0a5c5ee88c51c320cdc1018a95032d0a7e28b80e905a10a5e5ee81a6839b28bc6d7418983f604bc2bb8189039908c6145829f052e08c20d3cb4d10e1068e13b826d0039038e11981a681c31dc41008185045902de07180e1034605ac05b8084850f06140f7830082bb0574449427d84fa0a1a181cbab122d0bb61e283c705da238217cc4890c522bdc11982d3851609dc16940b98172) (ReplayFast.packedGroup 6 0x1b7a01ac001004a1cd435489550c22314c00380350092001c4308047123500d600087350d5225543088c53006a01262448da90dbe1a0c33880d5059e111201ac861181a22d2012c08d003f000439a8007003e0094354861118a600d448b815f00fa231201ac74f0d022fc2012c01f17ba256c0cd8bdd12b638641018b6b0341007e0248bdd10e200d400f80248093001c02480b193e617a470c887101571d545df40a3922e218447082b0812b00043098a03113601f600087350d5225542448da90dbe024434186710626047c3d84049800218443548e7d040a245c4628da900430cdc1424007804202a4003402180fa001c051831d06f6025436980490276019401080ab0812093a055c37b02620b8c17b8374804307ec0104049812a01f40518e19000218441bd831d0e5e080c0248fb3007222842ac846b022608ba051c07d000e025404bce190002184408b81fd0eda0aa478180dd18ce22f46424095800e023670c808b822e1db43b580dd03fd00e600086a90071020e65588f080fb001c054800700ef386402e405f8c3e071c437405d822e3c0c3b682a90a2e03745a08f6e80730174490400f82421daa003c03900be003c080800700eb31c44554007863a001a01cc05f10e2003c03b8b7d09b100d67a288aa800f000401c821109f2003c072837f00de04dc003803480bf2ebc00740599c0e0da41a7403b80be000201cce19001f00ec02c800f00720b6c0d04059800200ec397800f007213e4246831d01ca0dfc03788c502ea036419b89e703ae0ada01dc00f007213e424683a9007601640688075198a04fc4ee81550b4a124c1e18cdb01460bf4064407589f227dc24d81b5013a230202cc03b06da0232026c30d052500ee01d837b006500ee01d861f0d0213e424683a9009a224c09f80e506fe01bc06c82451b12261c52983c30b490136026808100d50136172803b875204fc4fb4039801e00e401d404381e211b201dc03b11560904026403b90e2123460688c506f20d040c783b706460a4201cc03904822a5c0214039801e00e403582ef0e9e35bc694861e807300ec01c861e80771a043af8709007500e63698038807f00b4103803f07121b9c19481870e461c641a38173141205ea007c00f04062f2c02c405f86c221b202cc10f118a05c4000800f021e080c072837f00de0b241468987064605f40c382911dc61c8c1a3814910f901263a5813109ee26bc767402d8e6e00b401fc207005f0ed4033400f880e00bc0848025001e240443888ab01f6090455c870f06720cec5788167194231fc28b83d5007e011c4ad810b03f2355c4748083044e0962023c0010c32012201fc9010212339c12f864f05960604404801910f900961bc818f004a1602007c527001d00be08781a6802306e41d240098e360022007cb53167e1d943b0889710ae03ac07c829c801718ec00040098e46056411640018002045c004847900220b04017800b0202011c0a58003069e02dc05c400b801600bc0048011058205140008117042a14ac16b8047081e1da4335814b137e0ecc15d89610502226a005c02f001200441608001022e09dc136800f0296001400184f9054e00fc067806509720f0c1328d870146002c24e81b1085d011e008802f00120b04002814a805f00240088001022e11e413b83411e7e2882008c00101523864000800908f2017c08b84790682042415780e1094e3c7a007c11708f20d1420e82af04ea12dc15e400b84b20f34121400180120d54005800f058200440178101029609bc023852b175e24044558001062e0d3c1d9870f03c6074c65a845b0866201417582e70dbe115460b8413098d00be008800900160b04007814506aa00bc023852b02960164000890111560c5c1b283b3048e08dc65a80d5035e3b643ca87cb0f9e07cc04580ab1911016602382c100b20b5c15d806b912e17a202cc2ab0582101c1538cc5112e22843378ad30162171c23888130fda0fec01ec7010b922d82008c00900160b0402c800f801600240078011063a386403a4011801e002418e8d1d1d9a22aa007c00900160dec019800b0012003c008807d007a025c48b403d8a4e2d4c3b286810c3d0046007800b0012004401e81db122e0254035809782be256a035c37b01fd00f60cd803c8023002c004837b028a11e45ee80111a95003e005800906f60c7400784e300d622ac4ad8001061a090418c829880d709b401f84e304060dec18e83a900d60efc128832f00e60552035c52716a6138c26e861e801f002c101800906f61cb400781db012e0254325893f00d611e4115400f80162f74007803d807a0236662808591fa17a201ece7d0c3d003e10183a903ca126c00780728017002c073803c801700240738871010a039c43880090016034c161804705de12344ad8251115600040438ce70606011c4ad82ab08f209dc13680f1092602342d3893f0aa636141fa884d0805034e43880d3126222ac48b80550c5e11e406b839d12b60bec10340d390e2240420384e31262256c45580010093012412082d4807f11e413b83a1007d002e09c800b01a6347446e40d38016034c0048d1d061e02164988077838e22aa005c13919ea034c004800b08f20d0449880e701c60c3a005c0d30012039c08489311156090418780fb120209b409c847906aa09dc5de816706a2)))) (q (q (ReplayFast.packedGroup 6 0x1c00086a9119203d41a7898b0e1a07a46388353049a015a011c00700460044252805b0002001c2958e7d0012045c30886a9112a0a6c3b54023800e004427084a51cfa002408b80fb1682145c4c585f70ee20d040c5828680430d3c00086110d521cd4384870d06722fec0f482671f91004600386d3094a04e446480110bd20bca008c0fb00160024006cb470571002e00388c90561002611480078012001c016800d00160044010800d0016009a010c0b5034100460068009000e002c000837f00221b4c10883bf130e0f0c1e482f517620292008c0110042280c46280311185008630f80311155002e006800700120084369807f00020dfc308800a804300440108893175e02fa010ca030c3e2df4108830910ca019c1e1871f01490046108837f168a1382005c21102a60efa003c00d000e002c187801100420c74054830311550086008800b001a009430f80311ade22aa008c00d00160c3c00880f51316009a005cbaf0042002400682ef001500865d780118012003404083850065002e1b0823d06c2002a004c001001a0ea400886190012008401186a914060c341208a5505421b7c36d8269015e19ac015840d0ba21afc1d18705037a3202015c007067a245a011c023015a256a011c0010062090430c8a03118a0c9c64d802a804300040048011009a09041a68085175e066c3aa40098002004430c828f001a001c011830f004a1b4c3548099061a1b6c3358303022e1da401080b70a760022012c00d061e071c000800d061e001c0258055051e1864049807b0739008e00380110bd20bb442e401180021cbc00680070022009401186a90c22046c44d83f7197600bc2e840238c3e00c4011820b1155008e000861f00620844003820b0c7a226c1fb8b4b0a2e294c335802311260dec39085530b4a169c2408909082a0c8437983d5005608940b2402f8bea0d6c449837b01bd0096008800d004a00bc01a80a9115500d600086a9061e00d40548001000e245c462837901bd00d600080071316046407a8cbb0126245a017ce7d004b0044006861f0062007c000800d0062001c3978d6f004a0c3c02588c50232185c1fb833716e22bb2012c0310166008e000872f066e050a008c00d0022008c012811b1141009673e8025005e2df40bc8892805f0c7473e802516fa009e05488c4804b084404988ab063a0dfc462898b059203a414140238002004430886a90e5e00340118e7d061e03d41a7898b0e121c345fd81e904ce314c1a9824d0bd5008e04980010c221aa43978c531cfa21c407d880101062d041ac8bfb0a0a06f42b185390ffa203a00dc1dd14650046006861f0062006c00884f50422187c01880070752082c455813f00c216ac1bd8131094231ba008c8ed127e228409983250021006e006861f0062006c01188ab112e215c71580f50a4614dc02c40239ade00340188d1d0071006e006861f0062006c00fc06b1155006e1928133006227cc00888711ade02aa008c0010e5e1d3c3b08a531bc2116433586f70d460d643bf8505037a2902006c001001a007c308801106c2029409d85530d46006c1bd80230912364406286de8047000418e8611000e132444d401b8002004400f801b02761a8c1b080a50aa6045c0068611000e01740e581e10046300c28b87691b220a6c44d4023839607841b0837901ea0d3c0a6833519a1006e008801f0036008c1bd803a80470004003800d03da006c011802510e2331442b402597560ac44554023800e028a00dc31d00230034008809700ee0046006801f0022006c26e81a08037001c00d802500361374000820306fe18440038023076e24fc17d8987160608140be85530d46238c022402580021cbc0f684890c22056c297867f0cde374458c80510b221c140ea86791c16368a00dc007122e22d463a86810036262a008c00d003e0ea40128027091200bc000885910ae0c141358ecb170a014c0084027800e22d4501889a804b000400386110e5e07b41d4802501461224048802f10e22164340867f0cde374448780db004e19e2017c001000e07b415888c50002001c30881ed0562135449f8381091202441d4802f1b22252c2a981910ace011440986a308ee0c4c102402f80020cdc0ec81eb074a29cc39e8147049a2622012c0010c2207b40ad852f006a38b433f8b190cde37440288adb10b21c140ea818c801b000400f8007004a003418e837b025a04ec30f89150d4626b419a870d158a0cb449e400d81960b1c0064025801a022c08b800f00bd003600f800d004a00b6000836106f60c744364025801a007c01280cb005a06842978b3f1ba228e407e80ef135a225c2c1402d8002001c1bf8133064a2dac061838913e100963aa8025135a187a012c02d040e1cdc375803e801b007c058802f00be003443881c7063a0092006c52f16a61d94012866b00ca00342a98e64805f007c0588047005e256a023c04711fa0ac44374047803e00be1b08207068200bc0e2403990e237944624035922e38b44304025915638b442b4021822e029c2318252803f000400f8735000e0094354861118a600d402380210072246a023c0010e6a1aa44aa80488043000439a86a912aa18446298007116a38644c5809501d203cc08182d10a2e0f5c06e81b314ea193c0108485186610d44b74021800218443548a350042) (ReplayFast.packedGroup 5 0x8c03a402980120004034837d00260ad413d8036804b001c29582c7000e0024000852b0e5e005400c8005000600a401188ab0c32067c0cc804b004a24fc4d683f70e1a0e4c2f740298002002400280030e5e01a41be8223002612a401b862d07ee154c0608b6105fe04440b58063017a21f200cc00719e9005600a80050032009e0d08023804601aa00cc0070002000c295828f0266006410b81d7002600ac48088c500960cdc30b8b7d15ee00b4126893f002e035425483f7060e18b440887910aca1e94281801b02160c02009c009013a00a44858013057d0066003800102660a3c001852b0e5e009c015804b1202231443e861716fa0cdc00c81bb15ee08ec00b80d510221e443d2802d127e0fdc00d803d07aa140c1258164805b002416c84f5041e04f404385a48057000414780030e5e17a41e383c508722384458861718a614c400d87ab0d69009e00484f900de009c4f34015800e0052014c0090002126c27c80c70b42083c13840278012018c27c81b10a41009600484f50599008e00082410c32064c15d401b8022105c23e824d141500460a280088017000430883110d022bac1d681af17b10026004808900b605da004c0070036002c004885b002203d452388dd016e045c0ce85170ed2262c0f788af06c211a4038401b800e002c46485e901262372005c00700020024308872f10b62324008800b03c203dc598896b0a522b6c63f814d011e1e7c601400b800e216c00880070016237408b8c0d115e0d841a0818b16860382004c0070002236c397885b1192004400482f3004603dc29a8025043e066430b8adf05e2247c1c0820f0036132c04d84c50d1619dc253870b0b4613c4088814f029a102c0e885ef0be60ba423a4025800e14d442d80f70022126c012889514062b7c45782f106c2083c27981bf039e0102012c007093606d429a885b004a1bf43358028804b001c01880790936004442d890b0786169c0e18de512f222bc19a836106e20a941bb40238002001c46d80110012008c44a8a03115e0d84012821f033210dc06080ed004e01cc2d3821909421264526898f00e1009e1c3806c804b001c008849b004a004c0ca81f700e2027c03685a7071203b2012c007093606d415f86f5070e0e2419580bb004a30ec1f78042804b027c1044023800e236c00481330002001c008803110b601e407d8023043e10dc4c58b3c8047001c008849b00461bf416286fb03ee01c41c4809f02c603b410c4009800e216c70c800700123d1444a40098266001c46d800b001203ec15c81210a2e10f40ac804e80470c7c48580ed06cd00460038011094a008c003852b03be)) (q (ReplayFast.packedGroup 4 0xd3c219870d005100060038003001a001415d801f000e000c006896106220ecc05080050022002c00788c5002a0d840048001004d003e001800d000e00144b08311076600440058901035e00843388683039e371c06a833715ee262c0158017047603a4011801d08e225f400d87e9122e06ac012801316e6003c2828aa4802306bc18880a1005a0084340893f118a083c1c0802b008a00745c9400b8022002a000c27b0001002610e8008805b01a4004402b8ea20002014c2670001009e00080370011009627c800880470044405402180222f64000401d80220daa00dcd9d000100663558000802b0df4004401380de0022007c16d001100363088000800f001c0068895001e00647668092801b001c0078019022e0a3c464800301262c6c00685170ed202dc0f78b7d18760b0c457400f80323864003801d049d003608080d51b8e2df40104003800e000c08b800f0a55000e0038001001200342958019000a004c094834500060d8401480231156186465e4013803200140068027000e000400180cd0a561cbc147813300260664015801512022314025893f066e185c1fb834d046608ec12687910f2a1e94407801b007a0f54281810b02c9005600484f5070204aa006c0070a560094074800d000e0094074852b0032001400a80030052) (q (ReplayFast.packedGroup 1 0x1c0018311000a000408b800d081e1da433583ad07661b6c37081af00320072000c0070006003415580a1062225841d981af000204045be831b0013) (ReplayFast.packedGroup 0 0x1558003001a001c050831100020c6c1d683b3035e04045be80088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h30 h42 h44 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,Z795,Z1813,Z2644⟩,⟨⟨Z288,Z3969,Z288,Z288⟩,Z954,Z2011,(R u22 Z2768 22)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4099,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u22 Z1186 22),(R (R Z2275 u106 106) u124 124),(R u57 Z2920 57)⟩,⟨(R u93 Z631 93),(R (R Z1442 u90 90) u124 124),Z2435,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z827 1),Z1852,Z2660⟩,⟨⟨(R u71 Z332 71),Z3991,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z996 u28 28) u148 148),Z2057,(R Z2805 u86 86)⟩,⟨⟨(R Z515 u3 3),Z4119,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1217,(R u42 Z2336 42),(R u121 Z2942 121)⟩,⟨(R Z699 u94 94),Z1572,(R Z2482 u128 128),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 (R u22 Z875 22) 26),(R u101 Z1891 101),Z2686⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1022,(R u42 Z2135 42),Z2839⟩,⟨⟨Z544,Z4146,Z544,Z544⟩,(R u121 (R u93 Z1274 93) 121),Z2369,(R u121 Z3036 121)⟩,⟨(R u71 Z733 71),(R (R Z1658 u94 94) u128 128),(R u121 Z2525 121),Z3427⟩⟩,⟨⟨⟨Z180,Z3948,Z180,Z180⟩,Z917,(R u101 Z1934 101),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),Z4079,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1139 7),Z2209,(R (R Z2885 u64 64) u184 184)⟩,⟨Z586,(R (R Z1364 u28 28) u155 155),Z2401,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z771,(R u42 Z1729 42),Z2591,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z799,Z1819,Z2648⟩,⟨⟨(R u7 Z304 7),Z3974,(R u7 Z304 7),(R u7 Z304 7)⟩,Z966,Z2028,(R u22 Z2772 22)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4103,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u22 Z1193 22),(R Z2299 u173 173),(R u57 Z2925 57)⟩,⟨(R u93 Z641 93),(R u93 Z1490 93),Z2450,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z849 65),Z1867,(R u60 Z2664 60)⟩,⟨⟨(R u7 Z337 7),Z3995,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1004,(R u57 (R u42 Z2067 42) 57),Z2811⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1228,(R u42 Z2342 42),(R u121 Z2977 121)⟩,⟨(R Z703 u94 94),Z1606,(R Z2486 u128 128),Z3353⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R u26 Z879 26),(R u101 Z1898 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z370 71),Z4065,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u93 Z1064 93),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2847⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,(R u121 (R u93 Z1280 93) 121),(R Z2376 u106 106),(R u121 Z3040 121)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),Z2560,Z3469⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z924,(R u101 Z1940 101),(R Z2748 u125 125)⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,(R u7 Z1148 7),Z2218,Z2891⟩,⟨Z592,Z1381,Z2409,(R (R Z3205 u125 125) u128 128)⟩,⟨Z775,Z1751,Z2601,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,Z803,Z1830,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z316 7),Z3979,(R u7 Z316 7),(R u7 Z316 7)⟩,Z971,Z2034,Z2784⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R u22 Z1197 22),(R u101 Z2317 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z653,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3872,(R u65 Z66 65),(R u65 Z66 65)⟩,Z859,(R u37 Z1873 37),Z2670⟩,⟨⟨(R u7 Z342 7),Z4036,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1012,(R u57 Z2080 57),Z2824⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,(R Z1232 u86 86),(R u42 Z2346 42),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨Z159,Z3936,Z159,Z159⟩,(R u22 Z883 22),(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨(R u1 Z392 1),Z4069,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R Z2191 u44 44) u171 171),Z2858⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4156,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2381 u106 106),(R u57 Z3110 57)⟩,⟨Z759,(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3501⟩⟩,⟨⟨⟨Z188,Z3958,Z188,Z188⟩,(R Z938 u3 3),(R u37 (R u7 Z1962 7) 37),(R u22 Z2757 22)⟩,⟨⟨(R u42 Z447 42),Z4089,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u71 Z1165 71),Z2222,Z2901⟩,⟨Z596,(R Z1390 u95 95),Z2415,(R (R Z3209 u94 94) u125 125)⟩,⟨Z779,(R Z1760 u106 106),(R Z2616 u179 179),Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3767,Z35,Z35⟩,(R u1 Z814 1),(R (R Z1843 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z992 u28 28) u148 148),Z2051,Z2796⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,Z1201,(R u42 Z2330 42),(R u121 Z2934 121)⟩,⟨Z682,Z1560,Z2472,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,Z868,(R u37 Z1883 37),Z2679⟩,⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1018,(R Z2112 u106 106),Z2833⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R u57 (R u26 Z1244 26) 57),Z2353,(R u57 Z3012 57)⟩,⟨(R u7 Z722 7),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2511,Z3388⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3943,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z911 u86 86) u90 90),(R u37 Z1913 37),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z415 65),Z4074,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2197,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z576,Z4161,Z576,Z576⟩,Z1353,Z2388,(R Z3129 u29 29)⟩,⟨Z765,Z1724,Z2586,Z3525⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,Z947,(R u101 (R u71 Z1988 71) 101),Z2764⟩,⟨⟨(R u26 Z454 26),Z4093,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1177 u95 95),Z2267,(R Z2909 u128 128)⟩,⟨(R (R Z620 u5 5) u29 29),Z1425,Z2427,Z3227⟩,⟨Z788,(R Z1787 u3 3),Z2639,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3690,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z796,Z1814,Z2645⟩,⟨⟨Z291,Z3970,Z291,Z291⟩,Z958,Z2022,(R u22 Z2769 22)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4100,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1187,Z2276,(R u57 Z2922 57)⟩,⟨Z632,(R (R Z1443 u90 90) u124 124),Z2437,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z833 u145 145),Z1858,(R u60 Z2661 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3992,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z998,Z2059,Z2806⟩,⟨⟨(R Z517 u3 3),Z4120,(R Z517 u3 3),(R Z517 u3 3)⟩,Z1225,Z2339,(R u121 Z2943 121)⟩,⟨Z700,(R Z1574 u29 29),Z2483,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z876 22),(R u101 Z1892 101),Z2689⟩,⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1023,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2841⟩,⟨⟨Z545,Z4147,Z545,Z545⟩,(R u121 Z1276 121),Z2370,(R u121 Z3037 121)⟩,⟨(R u71 Z736 71),Z1659,(R u121 Z2529 121),Z3430⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z919,(R u101 Z1936 101),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z430 65),Z4080,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1141 7),Z2211,Z2886⟩,⟨Z588,(R (R Z1365 u28 28) u155 155),Z2404,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z772,(R u42 Z1732 42),Z2592,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,Z800,Z1822,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z305 7),Z3975,(R u7 Z305 7),(R u7 Z305 7)⟩,Z967,Z2029,(R u22 Z2773 22)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4104,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u22 Z1194 22),(R u101 Z2304 101),(R u57 Z2926 57)⟩,⟨(R u93 Z644 93),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3867,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z851 65),Z1868,(R u60 Z2665 60)⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,(R u57 (R u42 Z2070 42) 57),Z2813⟩,⟨⟨Z523,Z4124,Z523,Z523⟩,(R Z1229 u86 86),Z2343,Z2999⟩,⟨(R Z704 u94 94),Z1614,(R Z2487 u128 128),Z3359⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z880,(R u101 Z1899 101),(R Z2698 u124 124)⟩,⟨⟨Z386,Z4066,Z386,Z386⟩,(R u93 Z1067 93),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2850⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4152,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u26 Z1296 26),(R Z2377 u106 106),(R u121 Z3041 121)⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3471⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,Z926,(R u101 Z1941 101),Z2753⟩,⟨⟨(R u26 Z443 26),Z4084,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),Z2219,Z2892⟩,⟨Z593,Z1387,Z2411,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨Z776,Z1754,Z2606,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,Z804,Z1831,Z2653⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3982,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z973,Z2048,Z2790⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,(R u22 Z1198 22),(R u101 Z2320 101),(R u121 Z2930 121)⟩,⟨Z665,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2462,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,(R u37 Z1879 37),Z2674⟩,⟨⟨(R u7 Z343 7),Z4037,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1014,(R u121 Z2102 121),Z2829⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R Z1234 u86 86),(R u42 Z2347 42),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z716 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨Z160,Z3938,Z160,Z160⟩,(R u26 Z884 26),(R u37 Z1907 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z395 1),Z4071,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R (R Z2193 u44 44) u171 171),Z2859⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4157,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2382,(R u57 Z3111 57)⟩,⟨Z761,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,(R Z940 u3 3),(R u37 (R u7 Z1971 7) 37),Z2758⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4090,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1167 71),Z2254,Z2904⟩,⟨Z597,Z1391,Z2418,Z3211⟩,⟨Z780,(R Z1763 u106 106),(R Z2618 u179 179),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z819 1),(R (R Z1844 u44 44) u164 164),Z2657⟩,⟨⟨(R u71 Z327 71),Z3987,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z993 u148 148),Z2054,(R Z2801 u86 86)⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,Z1202,Z2332,(R u121 Z2936 121)⟩,⟨Z683,Z1562,Z2474,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 (R u22 Z869 22) 26),(R u37 (R Z1888 u5 5) 37),Z2680⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1019,(R u42 Z2122 42),Z2834⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,(R u57 (R u26 Z1245 26) 57),Z2358,(R u57 Z3013 57)⟩,⟨(R u7 Z723 7),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u121 Z2516 121),Z3390⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3945,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z912 u86 86) u90 90),(R u37 Z1915 37),(R Z2722 u181 181)⟩,⟨⟨(R u65 Z418 65),Z4075,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,Z2198,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,Z1358,Z2389,Z3158⟩,⟨Z768,(R u42 Z1726 42),Z2588,Z3608⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3966,(R u22 Z261 22),(R u22 Z261 22)⟩,Z948,(R u101 (R u71 Z1997 71) 101),Z2765⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4094,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1182,(R (R Z2270 u106 106) u124 124),(R Z2910 u128 128)⟩,⟨(R (R Z625 u5 5) u29 29),Z1426,Z2430,Z3231⟩,⟨Z790,(R Z1788 u3 3),Z2641,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,Z1817,Z2646⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3972,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z961,Z2025,Z2770⟩,⟨⟨Z467,Z4101,Z467,Z467⟩,Z1189,(R u37 Z2278 37),(R u57 Z2923 57)⟩,⟨(R u93 Z635 93),(R (R Z1444 u90 90) u124 124),Z2439,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z840 65),Z1865,(R u60 Z2662 60)⟩,⟨⟨Z334,Z3993,Z334,Z334⟩,Z1001,Z2061,Z2807⟩,⟨⟨(R Z519 u3 3),Z4121,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1226,(R u42 Z2340 42),(R u121 Z2944 121)⟩,⟨(R Z701 u94 94),(R Z1577 u29 29),(R Z2484 u128 128),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z877 22),(R u101 Z1895 101),Z2692⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1049 u5 5) u29 29),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u121 Z1277 121),Z2371,(R u121 Z3038 121)⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2541,Z3443⟩⟩,⟨⟨⟨Z182,Z3950,Z182,Z182⟩,Z921,(R u101 Z1937 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z431 65),Z4081,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),Z2214,Z2888⟩,⟨Z589,(R (R Z1366 u28 28) u155 155),Z2406,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z773,Z1735,Z2593,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z801,Z1825,Z2650⟩,⟨⟨(R u7 Z306 7),Z3976,(R u7 Z306 7),(R u7 Z306 7)⟩,Z969,Z2031,Z2780⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4106,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u22 Z1195 22),(R u101 Z2307 101),(R u57 Z2927 57)⟩,⟨(R Z647 u69 69),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z853 65),Z1869,Z2666⟩,⟨⟨(R u7 Z340 7),Z3998,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1009,(R u57 (R u42 Z2074 42) 57),Z2815⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,(R Z1230 u86 86),Z2344,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2488,Z3372⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,(R u26 (R u22 Z881 22) 26),(R u101 Z1901 101),(R Z2699 u124 124)⟩,⟨⟨Z387,Z4067,Z387,Z387⟩,(R (R Z1072 u69 69) u86 86),Z2170,Z2855⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4153,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2378 u106 106),(R Z3050 u124 124)⟩,⟨(R Z754 u95 95),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,Z932,Z1957,Z2754⟩,⟨⟨(R u42 Z444 42),Z4087,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1158 71),Z2220,Z2895⟩,⟨Z594,(R Z1388 u95 95),Z2412,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨Z777,Z1757,Z2613,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,Z806,(R (R Z1839 u44 44) u164 164),Z2654⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,Z2049,Z2791⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1199,(R Z2325 u125 125),(R u121 Z2932 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1558,Z2463,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z865 22),(R u37 Z1880 37),Z2676⟩,⟨⟨(R u7 Z344 7),Z4038,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1015,(R u121 Z2106 121),Z2830⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,Z1235,(R u42 Z2348 42),(R u57 Z3010 57)⟩,⟨(R u7 Z719 7),Z1649,(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z894,(R u37 Z1908 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z401 1),Z4072,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R Z2194 u44 44) u171 171),Z2869⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,Z1341,Z2383,(R u57 Z3116 57)⟩,⟨Z762,Z1712,Z2573,Z3506⟩⟩,⟨⟨⟨Z190,Z3960,Z190,Z190⟩,(R Z943 u3 3),(R u37 (R u7 Z1973 7) 37),(R u22 Z2760 22)⟩,⟨⟨(R u26 Z452 26),Z4091,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1171 71),Z2256,(R Z2906 u128 128)⟩,⟨Z598,(R Z1392 u95 95),Z2420,Z3225⟩,⟨Z785,Z1765,(R Z2619 u179 179),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z821 1),Z1845,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z994 u28 28) u148 148),Z2055,(R Z2802 u86 86)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1213,Z2333,(R u121 Z2937 121)⟩,⟨Z685,Z1563,Z2476,Z3324⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u22 Z871 22),(R u101 Z1889 101),Z2683⟩,⟨⟨(R u71 Z364 71),Z4043,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1020,(R u42 Z2124 42),Z2836⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,(R u57 Z1250 57),Z2359,(R u57 Z3014 57)⟩,⟨(R u7 Z725 7),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u121 Z2519 121),Z3424⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,(R (R Z915 u86 86) u90 90),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z4077,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),Z2201,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z579,Z4164,Z579,Z579⟩,(R (R Z1362 u28 28) u155 155),Z2392,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z769,(R u42 Z1727 42),Z2589,Z3609⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3967,(R Z269 u5 5),(R Z269 u5 5)⟩,Z950,(R u101 (R u71 Z1999 71) 101),(R u22 Z2766 22)⟩,⟨⟨(R u26 Z457 26),Z4095,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u22 Z1183 22),(R (R Z2272 u106 106) u124 124),(R Z2911 u128 128)⟩,⟨(R u93 Z628 93),Z1428,Z2432,(R (R Z3232 u64 64) u191 191)⟩,⟨Z791,(R Z1791 u3 3),Z2642,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,Z798,Z1818,Z2647⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3973,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,Z964,Z2026,(R u22 Z2771 22)⟩,⟨⟨Z477,Z4102,Z477,Z477⟩,Z1191,(R u37 Z2290 37),(R u57 Z2924 57)⟩,⟨(R u93 Z637 93),(R (R Z1446 u90 90) u124 124),Z2444,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),Z1866,Z2663⟩,⟨⟨(R u7 Z336 7),Z3994,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1003,Z2064,Z2808⟩,⟨⟨Z520,Z4122,Z520,Z520⟩,Z1227,(R u42 Z2341 42),(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z702 u94 94),(R Z1579 u29 29),(R Z2485 u128 128),Z3352⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R u26 Z878 26),(R u101 Z1896 101),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1060 93),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2845⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R u121 (R u93 Z1279 93) 121),Z2375,(R u121 Z3039 121)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2557,Z3445⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,Z922,(R u101 Z1939 101),(R u101 Z2745 101)⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,(R u7 Z1146 7),Z2217,Z2889⟩,⟨Z591,Z1375,Z2408,Z3201⟩,⟨Z774,Z1750,Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,Z802,Z1828,Z2651⟩,⟨⟨(R u7 Z315 7),Z3978,(R u7 Z315 7),(R u7 Z315 7)⟩,Z970,Z2033,Z2781⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4107,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u22 Z1196 22),(R u101 Z2311 101),(R u57 Z2928 57)⟩,⟨Z652,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3870,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z856 65),Z1870,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z341 7),Z4035,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1011,(R u57 Z2076 57),Z2817⟩,⟨⟨Z526,Z4128,Z526,Z526⟩,(R Z1231 u86 86),Z2345,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z713 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3375⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u26 (R u22 Z882 22) 26),(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u22 Z1089 22),Z2185,Z2856⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4154,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2380 u106 106),(R u57 Z3106 57)⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3500⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z935,Z1958,Z2755⟩,⟨⟨(R u26 Z446 26),Z4088,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1161 71),Z2221,Z2897⟩,⟨Z595,(R Z1389 u95 95),Z2414,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z778,(R Z1759 u106 106),(R Z2615 u179 179),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z811,(R (R Z1842 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z991 u28 28) u148 148),Z2050,Z2793⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1200,Z2329,(R u121 Z2933 121)⟩,⟨(R (R Z678 u30 30) u142 142),Z1559,Z2465,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z866 26),(R u37 Z1882 37),Z2677⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1017,(R u121 Z2109 121),Z2832⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,(R u57 (R u26 Z1239 26) 57),Z2349,(R u57 Z3011 57)⟩,⟨(R u7 Z720 7),(R (R Z1653 u94 94) u95 95),(R u57 Z2503 57),Z3386⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3940,(R Z162 u3 3),(R Z162 u3 3)⟩,Z906,(R u37 Z1910 37),(R u37 Z2714 37)⟩,⟨⟨(R Z410 u137 137),Z4073,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R Z2195 u44 44) u171 171),Z2875⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,Z1352,Z2385,(R u57 Z3117 57)⟩,⟨Z764,(R u42 Z1723 42),Z2579,Z3519⟩⟩,⟨⟨⟨Z192,Z3963,Z192,Z192⟩,Z945,(R u37 (R u7 Z1974 7) 37),(R u22 Z2762 22)⟩,⟨⟨(R u42 Z453 42),Z4092,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1174 71),Z2258,(R Z2907 u128 128)⟩,⟨Z599,(R Z1393 u95 95),Z2421,Z3226⟩,⟨Z787,Z1773,(R Z2620 u179 179),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),Z1850,Z2659⟩,⟨⟨(R u71 Z331 71),Z3989,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z995 u28 28) u148 148),Z2056,(R Z2804 u86 86)⟩,⟨⟨(R Z514 u3 3),Z4118,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1215,(R u42 Z2335 42),(R u121 Z2938 121)⟩,⟨Z687,Z1571,Z2479,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z873 26),(R u101 Z1890 101),Z2685⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1021,(R u42 Z2126 42),Z2837⟩,⟨⟨Z543,Z4145,Z543,Z543⟩,(R u57 Z1251 57),Z2365,(R u57 Z3015 57)⟩,⟨(R Z728 u143 143),(R (R Z1657 u95 95) u128 128),(R u121 Z2523 121),Z3425⟩⟩,⟨⟨⟨Z179,Z3947,Z179,Z179⟩,(R (R Z916 u86 86) u90 90),(R u101 Z1933 101),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2203,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z581,Z4167,Z581,Z581⟩,(R (R Z1363 u28 28) u155 155),Z2394,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z770,Z1728,Z2590,Z3610⟩⟩,⟨⟨⟨Z284,Z3968,Z284,Z284⟩,Z952,(R u101 (R u71 Z2000 71) 101),Z2767⟩,⟨⟨(R u42 Z458 42),Z4096,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u22 Z1184 22),(R (R Z2273 u106 106) u124 124),(R u57 Z2919 57)⟩,⟨Z629,Z1437,Z2434,(R (R Z3233 u64 64) u191 191)⟩,⟨Z794,Z1799,Z2643,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
