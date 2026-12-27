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
private def s2479497 : Store4 := (node (node (node (node (node (lf 286725) (lf 1062946280693907620) (lf 1013431976714698912) (lf 3285391)) (node (lf 2214731785) (lf 3355738132) (lf 16040960235) (lf 13892911144)) (node (lf 121506572230797) (lf 1026930679425286276) (lf 508967238280806448) (lf 17046683715)) (node (lf 95119098552453) (lf 132506252353681) (lf 139104597410012) (lf 95119098552453))) (node (node (lf 4630814725) (lf 16040452267) (lf 468429893160960036) (lf 1695879)) (node (lf 10403111059) (lf 1107986125593821334) (lf 68727060930637) (lf 15033794604)) (node (lf 14966579351) (lf 647245) (lf 974899) (lf 15302516836)) (node (lf 100617059377319) (lf 999917328870719638) (lf 3260675) (lf 100617059377319))) (node (node (lf 145136608681988) (lf 106114751783085) (lf 9076870068535266394310) (lf 1245263)) (node (lf 152834129715218) (lf 69823350956087) (lf 139104396091597) (lf 131953610063926)) (node (lf 123705863938193) (lf 1925339) (lf 1728691) (lf 16107962480)) (node (lf 101716168335497) (lf 8389369933) (lf 3211553) (lf 101716168335497))) (node (node (lf 95118293049477) (lf 8855301943827497320592) (lf 132506789404901) (lf 10469629980)) (node (lf 828746454143238280) (lf 565315) (lf 110621361574202983892762670) (lf 1638595)) (node (lf 2751766563) (lf 663631) (lf 8523849851) (lf 2751766563)) (node (lf 15772016811) (lf 123710025195735) (lf 3350935) (lf 15772016811)))) (node (node (node (lf 1204357) (lf 1062946280693858444) (lf 6913040483) (lf 3187075)) (node (lf 5436088337) (lf 279253416822489110) (lf 16040943787) (lf 126455112319016)) (node (lf 990878240020267148) (lf 127008023060679) (lf 132507192107217) (lf 1753288)) (node (lf 774711505958748292) (lf 14430134419) (lf 572024230804963390) (lf 774711505958748292))) (node (node (lf 10000375941) (lf 35737416622125) (lf 9003074085041039229124) (lf 15436144742)) (node (lf 1220629) (lf 106115288604825) (lf 68726792233005) (lf 138550008840236)) (node (lf 35736342732817) (lf 745539) (lf 811059) (lf 16912449615)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 3211529) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 132504104607919) (lf 9076870068535266164902) (lf 15302066276)) (node (lf 100615985504407) (lf 1581121) (lf 139104127590573) (lf 13087801408)) (node (lf 123708011454617) (lf 7315628109) (lf 1040503) (lf 131956697071716)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 3178789) (lf 6789194545579406164104))) (node (node (lf 647185) (lf 417827) (lf 132506789404841) (lf 125354795368476)) (node (lf 87421711769747) (lf 1614019) (lf 140203907735783) (lf 1753155)) (node (lf 3020234789) (lf 1712335) (lf 8523833435) (lf 3020234789)) (node (lf 216197523944275980) (lf 123710025162911) (lf 3244363) (lf 216197523944275980)))) (node (node (node (lf 1335431) (lf 3154468903) (lf 15504023779) (lf 11275395112)) (node (lf 11879587985) (lf 531458844581478422) (lf 62129722712165) (lf 100067101294636)) (node (lf 6375612447) (lf 128106595147973) (lf 1085498367919587536) (lf 16107765872)) (node (lf 30239724216359) (lf 5570600981) (lf 17114775790) (lf 30239724216359))) (node (node (lf 13221666949) (lf 62125695672361) (lf 9003074083391570215076) (lf 10470227996)) (node (lf 237589) (lf 12013887643) (lf 139104396091627) (lf 13087719478)) (node (lf 123705863954589) (lf 1695949) (lf 2007267) (lf 1835222)) (node (lf 1384489) (lf 14832853147) (lf 3244303) (lf 1384489))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 7047274597) (lf 17046896766)) (node (lf 118209782210711) (lf 4362469408) (lf 1957999) (lf 14362869824)) (node (lf 6644080675) (lf 14832738501) (lf 8523800631) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 139103322218653) (lf 3227943) (lf 8560118009301034123400))) (node (node (lf 1302673) (lf 1499315) (lf 128108474212521) (lf 139648446742556)) (node (lf 14698127515) (lf 1613893) (lf 140203773485231) (lf 15301640259)) (node (lf 55528088969221) (lf 1712209) (lf 8389607532) (lf 55528088969221)) (node (lf 97318390292621) (lf 8265145767599913156766) (lf 3260753) (lf 97318390292621)))) (node (node (node (lf 873787397950718084) (lf 11879702699) (lf 15504007331) (lf 1105987)) (node (lf 1543675923) (lf 1107986675685277862) (lf 68726792478765) (lf 13423181868)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 1085498367650955440) (lf 1753295)) (node (lf 10847144907794660253730) (lf 50583038361620) (lf 3162371) (lf 10847144907794660253730))) (node (node (lf 1237127) (lf 62126769446953) (lf 4353927054535982596134) (lf 12886147136)) (node (lf 83572884127876) (lf 11946770586) (lf 139104127639725) (lf 14362787894)) (node (lf 88521223381137) (lf 1794255) (lf 2023635) (lf 16913186940)) (node (lf 468396903785332744) (lf 1810525) (lf 3211543) (lf 468396903785332744))) (node (node (lf 1155085) (lf 132504104607913) (lf 7584161893) (lf 105563585773596)) (node (lf 101715094462601) (lf 12953518240) (lf 69826572574767) (lf 131954281152576)) (node (lf 12013854883) (lf 14832738445) (lf 17114783927) (lf 139654889193596)) (node (lf 11745468587) (lf 1135028616763637916) (lf 3326251) (lf 11745468587))) (node (node (lf 1695919) (lf 1466515) (lf 1080992019110232232) (lf 11274838056)) (node (lf 51129505521685) (lf 112713432342661) (lf 1974385) (lf 16107044931)) (node (lf 88255274378863047984037892) (lf 132506252353741) (lf 139104597410012) (lf 88255274378863047984037892)) (node (lf 130303739125901) (lf 123709890896033) (lf 3342687) (lf 130303739125901))))) (node (node (node (node (lf 286739) (lf 8707655931444491223180) (lf 123709957996704) (lf 3309935)) (node (lf 3288473609) (lf 3355738132) (lf 15906726115) (lf 14362673192)) (node (lf 720662262378037388) (lf 1026932878448541828) (lf 508967238012370992) (lf 17047249022)) (node (lf 125905692598437) (lf 8855378520966094717072) (lf 2089087) (lf 125905692598437))) (node (node (lf 10000343173) (lf 16040452263) (lf 486445941139210276) (lf 1753223)) (node (lf 12013723795) (lf 106115288719529) (lf 68727060930605) (lf 125355869110316)) (node (lf 999887088878043286) (lf 630851) (lf 1007715) (lf 15436734566)) (node (lf 127005338443943) (lf 1108007568553951382) (lf 3293443) (lf 127005338443943))) (node (node (lf 84122371432581) (lf 132503030849709) (lf 9076870068535266394278) (lf 1695896)) (node (lf 87421443301523) (lf 69823350956079) (lf 139104396091565) (lf 138550679928886)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 1108019663920054450) (lf 16913268860)) (node (lf 128105521160359) (lf 8389369885) (lf 3244321) (lf 128105521160359))) (node (node (lf 112711552966797) (lf 8855301943827497287824) (lf 128108608659657) (lf 13892812828)) (node (lf 828750302635278472) (lf 581699) (lf 132507192090855) (lf 1695811)) (node (lf 55528088969251) (lf 647239) (lf 8389615723) (lf 55528088969251)) (node (lf 15771984035) (lf 140202833862875) (lf 3227975) (lf 15771984035)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 7181475939) (lf 3219847)) (node (lf 10805715085) (lf 531458844581576742) (lf 15772442795) (lf 131952670539816)) (node (lf 990879889489035404) (lf 7896134315035445444742) (lf 132507192107185) (lf 1835208)) (node (lf 1026915284114751620) (lf 14698569875) (lf 572024230268092478) (lf 1026915284114751620))) (node (node (lf 11074117765) (lf 35737416622121) (lf 9003074085041039229092) (lf 16107233392)) (node (lf 1946329107) (lf 105565532897448) (lf 110016382146554406048989228) (lf 139649520484396)) (node (lf 1297054836638056464) (lf 876611) (lf 679987) (lf 16913129596)) (node (lf 6715398561535624495238) (lf 6376104027) (lf 3227913) (lf 6715398561535624495238))) (node (node (lf 110511187370117) (lf 106114751766697) (lf 9076870067985174806694) (lf 15436284006)) (node (lf 118208171548823) (lf 4362584112) (lf 130307497500845) (lf 13423345728)) (node (lf 123708011454609) (lf 14027432133) (lf 974951) (lf 138553766936676)) (node (lf 8560118009301034123428) (lf 139103053766813) (lf 3227941) (lf 8560118009301034123428))) (node (node (lf 647199) (lf 417811) (lf 128108608430249) (lf 126454307012636)) (node (lf 10671595675) (lf 1630403) (lf 132507192058031) (lf 1753283)) (node (lf 55528357437477) (lf 1695943) (lf 2072701) (lf 55528357437477)) (node (lf 486415151055323172) (lf 140202833862815) (lf 3293515) (lf 486415151055323172)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 15772459235) (lf 11543830572)) (node (lf 14027202705) (lf 101717107957927) (lf 68727060930667) (lf 105564659515436)) (node (lf 4228112407) (lf 110514274869385) (lf 1085498367919587504) (lf 16913072252)) (node (lf 56628540153895) (lf 761877) (lf 17114775774) (lf 56628540153895))) (node (node (lf 13221798021) (lf 35737416605713) (lf 9003074085041038983332) (lf 11275534376)) (node (lf 172037) (lf 1458346) (lf 132507057873069) (lf 13423263798)) (node (lf 106113677910169) (lf 1679555) (lf 2007251) (lf 15302574180)) (node (lf 26940786663461) (lf 14967070875) (lf 3260687) (lf 26940786663461))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 57731273498665) (lf 92369446043676)) (node (lf 7895918115861830975622) (lf 106115288670369) (lf 69826572574827) (lf 15033958464)) (node (lf 2886000675) (lf 15906480325) (lf 7986798647) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 139103053652125) (lf 3309863) (lf 8560118009301034107016))) (node (node (lf 1695889) (lf 12282388643) (lf 132506789159081) (lf 94569274638376)) (node (lf 14698111123) (lf 6778626117) (lf 140203773452463) (lf 15302418532)) (node (lf 3020201989) (lf 1513254010252525584) (lf 8389607516) (lf 3020201989)) (node (lf 130304007577771) (lf 9371954918371161129118) (lf 3211615) (lf 130304007577771)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 1876069) (lf 1597575)) (node (lf 10134659219) (lf 1107986675685277846) (lf 68727060930661) (lf 11543371820)) (node (lf 14966595743) (lf 1044945627757707400) (lf 1085497268139327664) (lf 1835087)) (node (lf 10847144912193109418018) (lf 135804653068487) (lf 3195139) (lf 10847144912193109418018))) (node (node (lf 1368199) (lf 62126769446929) (lf 4353900032388126785574) (lf 1245251)) (node (lf 85771907383428) (lf 11946770586) (lf 139104396091621) (lf 15033876534)) (node (lf 106113677893785) (lf 1925327) (lf 2023603) (lf 17047404670)) (node (lf 468400752277372936) (lf 8389369947) (lf 3227927) (lf 468400752277372936))) (node (node (lf 95117487743109) (lf 132503030800529) (lf 62129454227497) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 12953452704) (lf 69826438291503) (lf 138551351017536)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 16577781975) (lf 8338730055520019054755)) (node (lf 129204361732267) (lf 1135030266232406172) (lf 3178801) (lf 129204361732267))) (node (node (lf 927837191354318982) (lf 3355738132) (lf 1925227) (lf 13087604776)) (node (lf 88521223397517) (lf 125907571875973) (lf 62129856946225) (lf 16107724912)) (node (lf 95119098552483) (lf 132506252353737) (lf 16980541676) (lf 95119098552483)) (node (lf 130304007577741) (lf 123709958095056) (lf 3195245) (lf 130304007577741))))) (node (node (node (node (lf 1161964990027153412) (lf 1062946280693907596) (lf 123709823778976) (lf 3342703)) (node (lf 5435957257) (lf 294932) (lf 15906726059) (lf 15033761832)) (node (lf 990879889489084564) (lf 1630279) (lf 508966138500743216) (lf 1638479)) (node (lf 125905424130181) (lf 1728595) (lf 572024230805094494) (lf 125905424130181))) (node (node (lf 11074084997) (lf 1071953480082866342) (lf 134706081079493) (lf 1835143)) (node (lf 14161240211) (lf 106115288719513) (lf 68726792429645) (lf 126455380754476)) (node (lf 1318945) (lf 745551) (lf 1007667) (lf 16107044943)) (node (lf 127005875314855) (lf 1108003719927611542) (lf 3326211) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 8781695141208057757862) (lf 1753240)) (node (lf 100615582834835) (lf 69823350956063) (lf 132507057627309) (lf 139650191573046)) (node (lf 106113677861009) (lf 7315529805) (lf 16980549861) (lf 17047486590)) (node (lf 101716705222821) (lf 68725718491165) (lf 3277089) (lf 101716705222821))) (node (node (lf 918828891648401540) (lf 1466419) (lf 128108608659625) (lf 14362574876)) (node (lf 828750302635262088) (lf 680003) (lf 140203907735787) (lf 1597519)) (node (lf 3020202019) (lf 778319) (lf 8389615707) (lf 3020202019)) (node (lf 1053937981860438178) (lf 123710025195679) (lf 3342663) (lf 1053937981860438178)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 6778806307) (lf 1245319)) (node (lf 11879456909) (lf 531458844581576726) (lf 1071986469458690218) (lf 138549740404776)) (node (lf 2214846487) (lf 8486466157489704943750) (lf 132507191877809) (lf 15302459492)) (node (lf 1368103) (lf 981902380672499858) (lf 572022031244836926) (lf 1368103))) (node (node (lf 13221601413) (lf 62126769446959) (lf 8707908163813707907236) (lf 16912539772)) (node (lf 172051) (lf 101717040758936) (lf 110016824868412175078228012) (lf 105565330604086)) (node (lf 88521357631641) (lf 876635) (lf 549504032302579762) (lf 17046683727)) (node (lf 8486285992611741450374) (lf 4501428942933745877018) (lf 3162383) (lf 8486285992611741450374))) (node (node (lf 110512261111941) (lf 97318390276241) (lf 1908841) (lf 16107372656)) (node (lf 118209782161559) (lf 4362584096) (lf 139104127393965) (lf 12885549120)) (node (lf 1335331) (lf 14832771277) (lf 974903) (lf 139653278580836)) (node (lf 8560081976655523119240) (lf 139103322218701) (lf 3309861) (lf 8560081976655523119240))) (node (node (lf 647215) (lf 3691405347) (lf 132506789388489) (lf 131951865233436)) (node (lf 10537361555) (lf 1728707) (lf 140203907735727) (lf 1835075)) (node (lf 2751766533) (lf 1827023) (lf 68727732019293) (lf 2751766533)) (node (lf 486415151055273996) (lf 140202699612375) (lf 3342667) (lf 486415151055273996)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 15369789603) (lf 12214919222)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 68726792478821) (lf 11543273516)) (node (lf 6375596055) (lf 1044949476249747652) (lf 8892402629997261095088) (lf 17047289982)) (node (lf 56628540203047) (lf 565269) (lf 17114710238) (lf 56628540203047))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 1892455) (lf 11543969836)) (node (lf 86321931657363) (lf 1458330) (lf 139104127639781) (lf 12214460470)) (node (lf 123705863954585) (lf 1794253) (lf 2007219) (lf 15436791910)) (node (lf 216195324652584968) (lf 14698569883) (lf 3293455) (lf 216195324652584968))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 7584161895) (lf 94568469331996)) (node (lf 7896026205551422750854) (lf 106115221553312) (lf 69826572574823) (lf 125357211287616)) (node (lf 11208532131) (lf 13758931085) (lf 17114783975) (lf 138554572243056)) (node (lf 1400875) (lf 1135030266232520908) (lf 3326247) (lf 1400875))) (node (node (lf 1433759) (lf 12282388627) (lf 1080992019110461640) (lf 100066832859176)) (node (lf 981871590655615122) (lf 6778560517) (lf 8855513644349823500462) (lf 15435874371)) (node (lf 6778363941) (lf 123709085556937) (lf 8389492828) (lf 6778363941)) (node (lf 95119232770189) (lf 123710025212113) (lf 3277151) (lf 95119232770189)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 486445941139456068) (lf 1638535)) (node (lf 10403094675) (lf 9076626847213796245654) (lf 62129722662989) (lf 13892943916)) (node (lf 10671579287) (lf 1044949476249747592) (lf 1007735) (lf 1835215)) (node (lf 100616656707747) (lf 135804116066455) (lf 3227907) (lf 100616656707747))) (node (node (lf 1630343) (lf 91882494582086001678942224) (lf 4353927054535982366758) (lf 1597592)) (node (lf 1237015) (lf 35738356211759) (lf 132507057823949) (lf 125356540198966)) (node (lf 123705863938201) (lf 1794243) (lf 1859795) (lf 15302656100)) (node (lf 468400752277356552) (lf 6241869853) (lf 3277079) (lf 468400752277356552))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 7047258153) (lf 13087506460)) (node (lf 720660063086346376) (lf 106115221553312) (lf 110620845065368920025317422) (lf 139650862661696)) (node (lf 1351717) (lf 8707854109071898083468) (lf 16577781943) (lf 1351717)) (node (lf 11611234467) (lf 1826911) (lf 3260721) (lf 11611234467))) (node (node (lf 1187857) (lf 409636) (lf 7449976939) (lf 13423149096)) (node (lf 121506840682651) (lf 125907840311429) (lf 508967238281003088) (lf 16912449603)) (node (lf 125905424130211) (lf 123709085524113) (lf 16980541660) (lf 125905424130211)) (node (lf 130303739076749) (lf 1013431976714698912) (lf 3309933) (lf 130303739076749))))) (node (node (node (node (lf 1106053) (lf 1062944631225090188) (lf 1859683) (lf 3252619)) (node (lf 3288604689) (lf 1499191) (lf 16040943843) (lf 125355600674856)) (node (lf 990879889489084556) (lf 179225630400578) (lf 132507192107241) (lf 1695944)) (node (lf 125905692565637) (lf 14698602707) (lf 572024230805094462) (lf 125905692565637))) (node (node (lf 13221568645) (lf 1450033) (lf 130307497435301) (lf 15301927012)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 68726792429613) (lf 131952938975276)) (node (lf 35736342749213) (lf 876623) (lf 811091) (lf 16107823216)) (node (lf 127005875298467) (lf 1108007568553853078) (lf 3350935) (lf 127005875298467))) (node (node (lf 110510650499205) (lf 132503030849705) (lf 9076843046387410583718) (lf 1835160)) (node (lf 118207768879251) (lf 11732696719070564040734) (lf 139104127590605) (lf 12885450816)) (node (lf 123705863905425) (lf 6241755205) (lf 2023543) (lf 126459138850916)) (node (lf 128104984289417) (lf 139103322218715) (lf 3326241) (lf 128104984289417))) (node (node (lf 385041) (lf 450611) (lf 132506789404873) (lf 15033663516)) (node (lf 1269787) (lf 811075) (lf 132507192090799) (lf 1695939)) (node (lf 6778298403) (lf 909391) (lf 8523833451) (lf 6778298403)) (node (lf 1417261) (lf 140202833862871) (lf 3195211) (lf 1417261)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 6913024035) (lf 10470088732)) (node (lf 11879456905) (lf 531454995955236886) (lf 1941613) (lf 139649252048936)) (node (lf 4228128799) (lf 114912455614661) (lf 132507057856721) (lf 15436677222)) (node (lf 30239321546787) (lf 6241804309) (lf 140204243271902) (lf 30239321546787))) (node (node (lf 11074183301) (lf 35737416605737) (lf 9003056068993060733092) (lf 17046757502)) (node (lf 1946329093) (lf 105565532782744) (lf 132507057873125) (lf 12214362166)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 2023669) (lf 17047347326)) (node (lf 8486322024707295297670) (lf 14967087323) (lf 3211535) (lf 8486322024707295297670))) (node (node (lf 92919001391241) (lf 132503030833321) (lf 62129454243941) (lf 16912679036)) (node (lf 118209782145171) (lf 35738289045536) (lf 8855504637150434525356) (lf 13893107776)) (node (lf 2617548835) (lf 15906513101) (lf 8523800679) (lf 131956831289446)) (node (lf 8560118005452542083208) (lf 123709890863261) (lf 3211559) (lf 8560118005452542083208))) (node (node (lf 1216014783430770704) (lf 3691405331) (lf 132506789388457) (lf 138548935098396)) (node (lf 120407060603027) (lf 1859779) (lf 140203773485287) (lf 1835203)) (node (lf 6778331173) (lf 1958095) (lf 68727664902236) (lf 6778331173)) (node (lf 97318390292645) (lf 140202699579551) (lf 3244369) (lf 97318390292645)))) (node (node (node (lf 1597603) (lf 7449600047) (lf 15772475619) (lf 12886007872)) (node (lf 1204243) (lf 828762948696850582) (lf 59930565189677) (lf 13087637548)) (node (lf 10805829787) (lf 936859236700815496) (lf 1085498367919390896) (lf 1753167)) (node (lf 10846928735012546469922) (lf 6241689621) (lf 140204243271902) (lf 10846928735012546469922))) (node (node (lf 1122439) (lf 35737416572945) (lf 4353927054535982596166) (lf 12215058486)) (node (lf 86321931657349) (lf 1392794) (lf 130307900350637) (lf 13893025846)) (node (lf 123708011454623) (lf 1925325) (lf 2023651) (lf 16107880560)) (node (lf 468400752277372964) (lf 999920078253867162) (lf 3326223) (lf 468400752277372964))) (node (node (lf 7379454313395251101828) (lf 106114751733905) (lf 7047274537) (lf 100066027552796)) (node (lf 101715631349911) (lf 12953518256) (lf 62129856897071) (lf 126456722931776)) (node (lf 11476983971) (lf 15906611405) (lf 17114783959) (lf 139654083887216)) (node (lf 1342130966160039970) (lf 1135030266232520860) (lf 3195179) (lf 1342130966160039970))) (node (node (lf 1695903) (lf 1466531) (lf 1049465172316979368) (lf 105564391079976)) (node (lf 1286173) (lf 125907840344261) (lf 9372026984762365821102) (lf 15436636262)) (node (lf 6778298373) (lf 114912724066449) (lf 139104664527069) (lf 6778298373)) (node (lf 130303739125925) (lf 123710025212065) (lf 3318163) (lf 130303739125925)))) (node (node (node (lf 4630683653) (lf 11745452199) (lf 486445941139456036) (lf 1105999)) (node (lf 12013707411) (lf 1107986675685179542) (lf 62129722662957) (lf 14362705964)) (node (lf 14966579355) (lf 1044949476249731208) (lf 974947) (lf 15301640271)) (node (lf 127004935774371) (lf 1108007568553951430) (lf 3252619) (lf 127004935774371))) (node (node (lf 1122313) (lf 97318524526761) (lf 131407143297191) (lf 1638552)) (node (lf 30238650327059) (lf 35738356211743) (lf 132507057823917) (lf 126456051843126)) (node (lf 106113677893777) (lf 1925315) (lf 1859763) (lf 15436873830)) (node (lf 128104984289447) (lf 68725718605853) (lf 3178785) (lf 128104984289447))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 7584161833) (lf 13423050780)) (node (lf 828750302635278484) (lf 106115221553312) (lf 110621361578709332567638062) (lf 1638467)) (node (lf 24741763391523) (lf 1695823) (lf 16577650871) (lf 24741763391523)) (node (lf 15772000427) (lf 1576312102422429726) (lf 3277119) (lf 15772000427))) (node (node (lf 2214731789) (lf 409620) (lf 7315742763) (lf 11274936360)) (node (lf 121506572230805) (lf 918844288368394372) (lf 508967238281003056) (lf 16913031292)) (node (lf 125905692565667) (lf 132505178546321) (lf 16980476124) (lf 125905692565667)) (node (lf 792728653582860428) (lf 123709958095008) (lf 3211631) (lf 792728653582860428))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110a455c81104f922a6369864711561a140b488a9054a22b643b86ba91570aa4454c56b07ae0f6e09d82d887af0f6c19a83d6906f013441b48a7894615d2452c5610ae5228e208888a9143096416e489f902209fa44ec48903c9226e2a28185085522660ee81fe912f07740ad48958ac21622449c05d1125206629a88011032224e09c810a912318242cc8004911f082c145488d834a01540e845ab8c0e16aa445c55509d21102444c52f098215e23e7c2a30f9d221e12582d68bdb17b4197488582de116c0de4883891e15d2440c18d054121fe133828e90fb14f4225487b816e02d400c487980aa0c6a43bc26704f921d60b7877e90e70944120807a8b5f16bc037427b82de09ea438c409086d21be11782d090db05d43db486b834a0a62434c4610855219e2a686c48bd317a41974865819a0e92431c54b0ea5218606682a70535217e232842a90bb018c085485b8eda19c242cc22705a9215e09282d086b704ec2bf835b021521560ce829890a7018c104477d8a8a104c3be857890a30bec217484f83be081a426c185039e10ac2178353004e0bfa3cfc1350f3d212e208855b0612118c223478d8aa61e32424c55d0abe1cd2423c41f0a4615c2422c4531087064c0db484184e20ad241fc357090a0d0a41ec3b101e920ee0a2825710730aa416e45df8a76155415982b503be047c27a8594858f01bc16385b30c02177a41bc185039d20d608d8833812201ea418c4e5084b12c428840d78cce1134331865d01ae1994184855b084a19b41bd8315063a20bc418834309c6105c220483185ee19a422e863100aa194a417c3e10fb70e1c1cf44258ab60c2422686630cba183c22c845f0cd2194c2088447033e068c3188055063a0c6c1be82fb00f600641f48389073d0e76064807a87370524202428384ce0a320c5c2670f25035e33586650cce1154336837b08a219a422b8653089a198c32e860f0c62015418f82f705f6035c299853d070e0e241a18019095e05f421540d7889a199c1bd8055063e0bec17b865d0cc6183c141818b0a5e151421280d707d20f8441783d90809035e1bd860f0746032c2018055028e035c3ed42838a6e105420980190686031c1f083a283171134333837b00aa0c7c17d82f7063a198c32e860f03160a0c00c80c7073a0fa41f0839b068612bc41780dd013e150a417c1470a36091e123807a873b0dec1fd428382fa10ac257834307c20fea0c5c66706f6015418f82fb05ee0c7432e860f0772062c24784bb084e19bc1ec83af07620a0c00c882f073a150c0ac81cf01ae100a417c3a30aae19c4416c5610add0a0e06383a30a76157c0538657038b02a43c0418b8772199c1bd8055063e0bec17b865d0c1e10ac0ae817d0032031c0c5866f07b20ebc1d88283074602a429d80a683170154333837b0ad6146c12d81c5031520ae27481a5088520a612e824900f50876048821d00f5209e066830907492096204841e90470c34235830a904315842b8481f890213dc11082b2903b020c04082ce87e7047c1d983f28b1b07d40ec810b027204b403d458b8b1a14742c5481b8a4214942c448198a6a0174400481789da091c28c4815827604f4369428390220a0a409c14905bd20462928572901f0fa403d4801900220360ec82b2901707643ff4809848a0b52403c5e7065d20161f5859290070f9c2ab859290030ad43ffc0eb00f51ff609e80dc8ff709c43ce45a78b4e17b20c5c18b01c511fe297857c83db07a40f6847f03ad1fe61e8813d0f970dec202418b8f96183c337866706f604d43f487db031601ea3fbc1a100f5062e123818a8feb04f407147f3856a1fc613c827700311fbe0be81ce8fdb132421547eb897610aa3f4c24f0986146a3f3c35306a215e23f2c1a5039d1f8e27485908fc315542c947db86f60c741b5807b048e07440e982230fb51f7e184855b07491f762b084a70ae11f6e1bd8515084e0c7a21fc43f0b2d1f660ce827305391f5e2ac85908fab006417482eb06351f4e2a687d184ce0a2a3e7c1a1053f0a5c29d829e8f9b067413982968f970da41b5831c8f93091403d418b83a607440aa818a8f8f130c2bd47c5897e094c3e1c37b0a351f062ab83a28f7f1efc125824f0db11efe34982590d4d1ef62a284c90af51eee0c184710399175e30585d68f730dec18e47b78812114421047b58cee052434247b384b214623d8c11f01e91ebe037832f0b5e182c2f347ad85820b2a3d5c41108ca110a3d4c3dd0b091e9e0c984388f4b0f3c1e483428f470f0c2b947a184fa05740e9479f828e01ea3cec0eb05691e6e02e82088b6f01bc2d385b68f33057413e479782d209f23cac05d01291e4e0ba827c8f23055c0d7478f826e052c03d478d83260a2a3b2c5530ec91e2e2ac85928f1305bc13e47878a5e164a3c2c16b083d167e002806f0b36182c2d7459d800a167c2ce47838eda197a3c0c26704fd1dfe13382808efb0f1c1e683428ef710243bcc175083d1dde1798775800a0cbc2ce86070bd11dce06d8771815209fa3b7c34107b1169600285a70b491db6058827e8bb701bc11e85ad0c12176a3b5c141026201ea3b4c14305b51d9e23481a503a10cfe19f80188ecb064c21c852905151d8e0ca84d708711d8635f84550d811d7e3af874708aa1d223afc45908a21d3a3aec6bd08b21b023adc2350595) (q (ReplayFast.packedGroup 6 0x21ee138880090b718cc0b78648907f03fc06b884101fa0b6a3f9c16f0e911dbe05b804901b503fe2b580d70c2e03fa080c1dd003103fe13888ef11620acc15a880111e2077441f80fd01fe040407683d500320d441a6876f03de023c01a476f8ede08223f0c4bf08651dbe01288c081af035c0e1876f0d311f1624084850f8a16422e3c5c705b51f1629d82b28edf1dbc06b863e8edf035c3b786b28f0702c444f476f8f8a1dbc06b82670ad623243c186e10c3a1c1c3f0824104a2240a3f0c7070dc21e9430e81df11ae1f840ff848f096612dc0ae87110e1a11643bf839508451f863d281df11ae08123e2c0d70d951dbe06b870a8b8f092441480eb056e0ad429d8277113a16422d3c32f0b4e171a2d6c5ad00dd16fe2ab85968b5b16b430485be887b12fc0c1843281af070c46a88e701ae18d421e86370a73099c3b68630887b1da43068643074f0944120814300f603ac15b81df03e21e940818015001a02e206bc7c5074e035c34886a704ce10f43b68654887b099c34e86130d2e15ac46483b90f4a233411388c50ce6117c21e81930d4a15cc2b086ab0aaa13bc2c8443d851e06ec05e803f0fe5035e06b83a791d6200c43340d7919a09441d3856b0ede0ee43e288c90496242c120843d01ae242221ec8bd07ea1f842ca40d784ce14e442d876d01ae183c03d40d78cca0fa432980d70cca032c21e83a0874f15ac464890b074d177e2688502874f1f14466824104a215ac46483b9074e01ec2ef887a900b032c1f483a08bbf177c40243a781ee186c1d3487b80f6241c43d490b86da0da42014909914a1b1229cc76d0cd910f618283090cd6064c26a843c874f23b43d280ff03be0ada1d0c3a10a720e9a483c8a50e0524162ad8309074d2406198833907b1239e32381c311ce1a823f9c0dd01fe02dc3f948e78ad6235446488e7120209042b588ef11620f5c312890380f621ee07582b703ba07c443d81029203233446a45b38c0216ca473c56b1192094416d47c58f8a239c32348ff83b20ada433c54910cd23f60b786a291cf1f1447386a091f70d5c1ea48f984ce1e3247bc25305b523d6405820491e70ec4478810300c21fc2478c3b1056923be198833907a923ae2a686b88f2b0dfc3ca48e380ba040a3e2c8e30f8a239c1dc82ad11d6050c478889e91d7094c16f48e784a623362b588c905b5232e46688ca918302541ac805d07b11f162b588e704a60dec239851b09661f1402a88ef016218f43d286308f8b15ac1bd825311ce11cc28c87c511d6001c0068181119607341d78223118123ae1bd84730a360d5c47548f1816218c2181c2e9060523be1dc889e91d72334181831e91c7238c46986aa91c7238c401869e91c715ac47388eb04ce09fc12980a9016223b447182da91db00e401b860f0ffa1832475c8030d71239e198833911ce23a607b83d891cf0dec1b686630286100a472c0b10f01238e1fb878f11c313b42ca48df84ce1e223ffc2b7048209443ff48dd82ba21da46ac8d50d5a0aac3c086390162196405481c30d261b3c36486d3079e0f2409e834301ca012c30b86c903be236e3f882b291b3126c2ba48d58d5a1e840e186930c2e1b3c36486d30f0202c432c83cf07920d0c46a81df0fe201840c0820691af018408087f10571235636786c9016219641e483430a4f077c15943918a4e0e4421048a7818e0e8a3d0c48f077215d2216c183082210b20e1c3b90386229c3d088a50db91e861dc88a50f41234e1dc88a48f431e8438a47f785360a6406487f68f430ee440885730aea158425386510e9a11b43cb868f0552015412c87a0919f068414c48cb8a32146c1ab84810685232609d814907ad229e0e183b9114e22943ab48a78772229a454c4550e1d218e0d2884b0c911ed62a488628f530d441a683148f17156c184841108820e9c26887a883870ee40e1878b0f6a22a445f88a70d1522a645386c08f6b22a4464878b0386233c1bd87b504fa099c31b86b70c2a052420183eb118720a416d47b586f605a446886810c6619ec3da846d1196100c28c851b075e230a468c17502d21a1a467c67d117e1aca466c2e905d60c52465c14908060fac4148037007a0c72464c78b038619dc35688bf82d221da3c5c8a90f1622cc2ac859307ce1b4245ac36f06da1652459c2a50f93052416c478b8ab222a42c983e70c89070e45481c30ab21e2c31c860d0c860a8c2c983f707d60b7412bc2570f911e2e15388b3029220ec16e82450f160fd445f48b3854e156436883e7019a0e8c2a0829a8387070c1dc88b3038622a41dc88b5118f0524462c2a905b11f863f084f4917f100c1b683eb00f600e401b80e2917b100c1b683e707d6188c03d41c3915222f412c81c3029220e2112c04f0129070e45f82590c6e099c11286430c1a18f40e1814b08050896321863d075e089428d851911870d5c2728342844b11bc13e81750c91070e12c88c307ee0ebc1f582dd00f613b440b8517038620fc11248c38b2a13b4460c78f080522fe12c837b07f220e431f48bd8d5a099c45e876d0cb11dbe19b876e917b22a436786c9079e0f241a184e504ce21dc3c9815d0daa11bc25784130a2210ac1fa88bb8a5e163a45cc36f06d2146245bc25905b522d645386d89167229c32641bf837e0b52219c4330a6210b2458c333067a0f52457c1a309e6) (ReplayFast.packedGroup 6 0x3400b80150c0124de26a854f0b091246269849109fd24d617b8463085124ce25a8580923b1b3c48e460f801a183a47ec16911f924c60b48284925f0b0c16285a2925b1adc00b800d002a1972495c3090822212c220822309ee06ac2408155085524a60598774924f134427f45dd8a9e17722a9c5530326114c204843a924b130c2bf4923891e15fa43ec87d0751248634e86a7098224660068918923f0054305491d802e0054006861692370e841d1803d070e0e2400b82ec9233005400b85fa922f14f41cf4915845e0b2a307c017002a183a489c5f507bd2446217842b06a60bfa12fc07104bd243e2aa84ef0881243639e845d0d09224633f86790b3d208e11684930f5d201e0c6828f017a03740e080de8f23158444a82cd059615cc08883ab07be021c2db85f88e0713bc20b848c82b709c40ee817b033a056c29b8298852f0a9437f82d5048221cc06482968dff092c41c429784e20a5c14d855d056607740d646fb84f2149c00a433d84f209dc19e46f781e22102379c26904d61672079c0f305691bbe13882b2808b011404a46eb8a760ad2373c68709361a2a372c07b01d60ada370c5750ae20efc1e285630bd11b26329816f0cd11ac613c82b8888b111429b844881e703cc19e462b83b207742f8807a8b9322442ce85c90bd212940bc40198c56006234bc6250dc919ee31686e08c7b183431e465d8c2a1ac230bc6170d91189e31186968c2718a433d460f8c1e1972305c6270c15181e31786068c03184430045fb8c2617ea2fbc61d0bed187e1b58822868718841a145e18c3e1782175c03d05d5186e01d8790861b0dac186430b86d60c2a2f8c6210be10c1e1b182e3060d0d0e30d8342802f005c1a1400d801a0d0a00ac0150685006637d80188dcb1bbc00c46e18dfe006231ec63d00311ac635880188d931b2400c46978dd6006233dc6f70031197632e80188c171bcc00c46078e060062300c67b003117ee34b80188bef1b8400c45f18dce00622f0c6e500310cf619e801885d70bac00c42ed85da0062199c33300310ba6174801885df0bbc00c45d98bc217622eac5e10ba90cbe2fb832e80df17dc03740058bee00122d0c6010b4117ae30085f08ba3181c2e845cb8c0e172a2ddc6070b75178e30385e28b6b182c403459b8c16166a2d8c60b0bf50cbe2f5832e80df16d403745a38b6201ba002c5a3000916862d080048f17118c3c548f3867a23ca2e3c8f70b8d1fde15387f6919722e4465484d801a21321d3c367074d207e1b7881e8efb0bbc3be435b87a60d6a3b1c5530ec522be2aa88ae885b1194216484f8972213a412c4511049208e1758822901b09c440644df86ce137a26ec36709b913861b384e087bf0d941ef437386c20dca10ec36f043920d61b6883485ff0ba417f4057806e015a1c1c3690705034e01c80d281ab00e406a4791843e1e420d6c03b035913d61b784f4835700ec0d541af807606ba1c6c2ed07190c06174830089ef0dbc27b43f186da0fc2186c2eb06190c2e175830a913b088444e43f386da0fca484c37d00f5241e1d4871892070f9c1ff49018ab60c242204879861221e22d9c5b300dd23d62ac859691b709ac134816d0b39235e0448502901f14dc29784308b37166c00245e7808a07222eec4d50b0d024616d80908b1b0b9c296410188ba117c3a440b98a6a0aca048c80f020202e4048858d0c2e1b3c43d40b9901e1b242c688b10d9e035c30b81010bce041c078834301da042c13885dd017200c443d809306ba07cc15948c9855e0a622eec6170202035c36485e70bb904060808638913314a420f46098786227a2ccc00502f2166430485c8900310fc15041018202163440782710c2e1b3c09c88008203203c30b86cf0d92035c0804795883e14a4140410182021e542ee480f8cb21e0e1e187828b1b1ab42c688e50cb116362c6863890170d3c04a47f181da0ad22c6c6ad0d92185c2c685e7102a1fc22f3c1f10bcd1fc630b86c901ae17762ee810a8f1f0954121807a8bff02f40c6828e8b1b20542c645dd816a02dc00c87f103eb077415941018bba04042ff806103ea236a2ffc8f5020d040602e8893040a02d405b81008b1b099c30b86cf0d92035c2ff878f02ba163414045ff8c2e1b2406b85fe8f1f17743c7879580c207e446d478f820e202c0ff45ff80ba224c05480b5016e1dfc00c815d11311776104805d0bb91636054810b0b1a179e03088da8bbb0824100885300c207640ee81df0fe201ec00c834301d602d4061838b014d0f66028879487af0df41fe43a7865e13742f3860b0bfd070e1bd83fc81ff177430085c481af070c06b80ff0d26232431a40ff81ae03fc1d3878f0ad60f5c120825112020f6409b82d311ad0f662b583d712021e3c1208251119209c447883d9069a100c322860d101d23262b588c90f4923be1d7859286b30d5c1ac82048f1f234c2b5890107ae09c447883d906ae0d6410281d911ce1e3c16d48e7807200ec3178559054123362768516874f03fc1dc87830cb103fe06b80ff119a050c1d386430f4b0a9416c4769819a0e821d3c3a70c361e921d3c76911ce0a941d348e782860b6246bc07b11ab09c401c803b052d233606b80ff0d9e1b243d2c8b10f49230602a80e4917b14f424648b184e2149a41fc4e50b2103fe06b80ff107e1894128856b11de))) (q (ReplayFast.packedGroup 6 0x97416d48c382e61bca014c8c314a6185435b802905b51b960788106805320a412480eb0dca041c0148065066e079413b82b49187185435b88c314a6296e075810494b312c42bf4a5780c2082252ac589042e16120f0c1e10565294e52986c307a21aea529c2c901ad29460ec81fe949f03c415a4485890a0aca526c5350569292e258892c914f0e244534a498e9a0b0435e4a4782da05842ce4a45897a12bc4b04a43854a0a6a2d6c5ad0255290640d878c912f09dc20c817b112d28fe26284b312c1261e07883b68a7b14f44c34a2188b2140a4eac2a9009e036a4d9c24f13a9209e2af882681e7003c079444586d60dbc2224979847626ca484c90b12112136330897882b70a9c0ad4837906e2132419c4651065275e23189d6931715944c545e7849a179a14ac53b05290136238804c93bf11c451049d18aae2742434c41110d11fae2a287ea926b104449a492192b224824edc46713b5256e25d89de9267151449949598972256a4aac4b512b125164a28954921f105c48749198d3a246230fc03d0c3d0c3601e830c947b042c082806101da181a1aec72f001a0d7251dc157035928e6297853712210ae60ef82b8946f12e42bd4a3584fe09f405784aa94670354071435d8e5e005c00a860680b712e42bf402580b60024019802503de07dc15a809506ba03f407a40f384f2004c00480f28a03022404385009463151415a883d0b0128be0d2855d133d28b613882988bcf06042f34a0b8abe282a41bc471106d267e232899e945712d42bd42958a820a541d4430b807a0c2a467c271119d113e24f844e9453127c0ba844e944f00e401d829c944b072c01281d0890f121c2a1485584e62152026c04d05f60c62511c4a31041282e0508a0a8a9f153c16184db0b0d28860268a1f830a074a50ec6d1143708d434f4a198dae08d43524a1793b20b5250ac03700760742509c4ed0b21113e204844f083d28461b7836d0b1d283e11a8634941b01540e94a0b823a034a02bc05701c50c0e06f802301c5009e0138302941309cc1754833882206140be82eb088d183e331860e822f045c41944498ab611ac1848448940f0d0c00a801705da0bac31383e70aae0e7a502c69102d219d2501c563092a15c2500c4a713ff05d44df49fd82ea11644df49fb8de609f24fcc5670a591036205840c93df135421c45c9913e059c0bb80ab0b9127162aa89ee877f0efc4e249bb850a09f405580af0a4a09a4408859d0ae20efc1e289ba93ef09f4292857093eb0aa41258812873b15741ce49f3893620824f8c9e9083d27be27985908fcb0a9c3f249ed854e0324071411981ca046407049eb834a1574153829893d314a43c449e182ce05dc37989e093cf02ac13f49e584fa14a421049e382ce16724f0c27f0156166a4efc46113bb10442a2842893b304fc4ec49db89c6105c48049d9825e01ea4ebc4111096263448049d5897e060c216820913a700b41aa82fe934715144d14839827620e24dec55905b20b5c4de821c9147118445149c1938215c24e8c3e70b1d273e27485550b21273629484389397093c28949c98ac612642b848238476128441149c7858215443e849c384ce270c16549c58aca15ca4e1c28b036609f24e0c523083926fe44c827c937b046c2c949bb892a17a2211c16f084526e622d816f036d26de4b7815d050926d616182c50f5d26c624989b0936708b441187af1363158c2b848db850a236c13f49af804600bc0e74871889e153c26a887090cb14f429b8864935b09cc2ae81a7054126ae1a88302935305a40de49a7934e10a24ccc421007e26624d3c03305fd269624f84fe934712ec2bd49a182fe061c19f499f8822111a3f5c46f0fd51686147828b0b42044c2de80c084b7087c12d499d82ee0a020fac27703e91fc613c87f0933715444cd425b82ae0792123c25b048d266e13382c1051926661788316932f09c414d499582de10824c1c37b063d028e05180d492130ffc20283eb12110e761528299053606a41ce4497892e260a4c9c559107d26462788590931f064c0dd498d844606aa4c5c3bb0ae5262606783890fbd261e29984288c5f151c2a487b510ce18bc39787150e7610441bd884b0612069c220831d105e0c54271802705d20bdc00a4985878622924c1c40b0f092606273851692ff085410781b692fb1c4439b884b0e9d25ee272858e881b17a4206859c92f3196c3d7497784a60242115c22b05860b2a4bac061021525ce23385fd8aba10640d38442895705842cd432f89560cbc2fe415182a214b24b8c3c1094215ba0b1c40d02c525be2088463085525b634d86950f5d25ae38f86f10f5d057e0af818f036d25a6030803492cf06f40a781ba92cb066c0dd496380c60d7224ec49d0b6925863958017001a005433d495f8a8a12ec2bc491f92b2247a4aec91d09821b624adc4c3099a255a4acc4bb098e255e3938017001a005400c491f8e921c842608017001a247a4a2c4c31289255635384bb0d45254e33684bb0cd1254611382da929f05bc3ca494d8de617a20b1c163083d220644081b6929708e4168494984720b2a00dc1b7003606ea4a3c36106ce140a4a2c4c90e91250e17682ef0a8524ae2ad84631255250611381b6927f132449ec5450b0117ce2f983de9277043c08885888b1b0d9c1b2858485cb0b942c649398d02) (q (ReplayFast.packedGroup 6 0x1cc123400d80e6003200ac0730029111603986fa875301cc439437780e6246a1b7c0730ffd005e0398016852f01cc14b436d80e6171a1b5c0730fed0da6039878e86bf01cc40c435980e620a219dc0730ef90ce6039879e85ab01cc43d407b80e601ea14ac0730ed509ee03181ff06b20796017810a837f132c0df41c7808e0be41bb831e837f061c17e843282b3148413d407988ce0dec18a4077928a1aa425f875480e71c1c03b86cf00e61c6403c81590e5e0b0435b80a30c8505661b6836f0b7d028e2af827110c101e638c80790d6e2a64321407982b201dc36782cb045a08ec43b859f0f0101de32180a300ee157c38c4077814601cc154853b06be1cac0ac833900f201dc19d82b3056a06fc12d81e5002603d409d8a7905aa11142ad81c7146506fe310807281470dac1b68295037e190c0518369056a1504483436980e60aa419c807706d20acc13b827901ea17c409d876e86d31c641af872b00e605641b5833900f201dc19d836d075221f41c4872301ea29c409d86ff03c9028e1af872b067201dc1b4836d0146028451a40a386d601dc1b682b50a820e7c05141bf852a190c039833b037e096c310c9f50e3906fe03982a906d60ce403c807706de0adc159853f04ee09e40d780f5088204ec0df42958c42190c38c836b06da033414a8a428c4301cc1518a2c86bf0d7c54243ab849602421afc71907561524039815906be099429482670d6e157c14c818d034a1c8c22a89ee86bf0d7c06b876d0cc6190c1af86cf06d20db409d84010e390eae1af86cf14e601ce039868086bf22d4397862b05820b1435b872f0d3a1c8c410872f0c4215840ac86e306be24dc16885730756208a310c1250c421c72315c8b50e5e15840ac80730d021774391869d0d6e154441087d10936063431587208d3b0564039868106d606942ae899f13e61c82315c46508891886397836906da234c200459f803a1b8c1af82cd05061f4404c810d04c7053c2cf41ab894215d2039c2630d6e099c13186b70a9a01cc0d8836b06da0ad4375854103561c8c0c9828f017a241a198c1610ee9098e0398840812f12841e2857480e701cc03b833901ea025c198833b0c1e05643d686e306be0db41b789b1077e098c39788f50d6e099c13e8a470dc212842f44263930a1eb2039c0ed06da0dbc13180731519098e31082630d3918863d6815909462562131c0ed0c86098c0fa85f084c704ec16487ad00c202dc06b810a80e71eb40ac81b109f2188403c807700e6098c410848f0936128c390869d151618aa547c13b0f4925663d6836d06de05a4410872f11ea21dc35b487d86d60db41b7887c8f5b190c38e87ad12b21b3a505c29914160a7a53bc2a502760b5251aca7701e91eb639587ad152e1adc19d833906622a3c3978271056a1c740ac823908be0dac1b782d1146a04a404080890c1e06ec281850507a2063426a848f0e4616042ae8531089528d619c82c505861b8c1af8077125e16cc2d785c5025603dc07a8097148e28d452fca5f05092a661b5836d0ed12a5e4a48158952b02b413f47ad950a056411c87ac9527018405b810a94f7291c2f441ab86d601e41b7853f04ee06ac225490b82ae06aa393c0c50539056648581590e4e0da41b78510921729ec38e836902b20dbc3938517044e0b44092890a95230f442bf4a8d8b2a1cba545c18702fe17c2315c2010412018431545ab808216ac2d14a8981660a1248bc917089529fe0c9828894f70564393836906de1b3c53d868104b2145a52bc18114ad29ee53d86b70d9e0564393836906de145c53f81930e46118446f872094ff094c34e8227089a29f60b481b694f71b3c32182a514fa0b62508c2a51173157c066899682b30ce42478a7b02b11c1e2a3854914221cba0acc72702b222e42478339067629fc49087211512119c3834a8982d62a4253fc48f11720564390872b089a101e0b7884682b322e4546848f06d60dbc53f872108ba2a24391816f02b215742208407083d056622281b100f206ac0ac82b295131c840b788250e4129fe247833914f7255453d872a92b3052448541b982de06e245cc72711720ce44ac8a7f147d2a0e04c828e917322e43404a8184661eba45cc69d0e4e0da41b788b90d9e096454185190e4211a454448b98e4e2a042478339067622e4390891f14f6291245cc69d091e22e43978a110aaa2a265448722917305d4412872308d2069445c86b7044e1eb2540c69d15021c9c545872306720cec544891e951f15645084a8d8e4e0ce419d8a8112b2248448f825b091e2a34340816b151e11145484a8f8d02123c5474a91904a1c8a547c44d0f0b27a43c24a8d95121c8c545c46908892a262478a8782ea2092542c8b50e5d2a0e237825911712a063958a7f891e29ee45a8a7a90fb156c43e4a7d82921c7253dc8210e5d29e6538872294ef1c740a183d1080129c6538872114ea0f4438e4a758a8a15f2539c2a90c8529c60fa8a290d3929be0c68a2c94db0404345429182de1d1a144c2910a420a22535c5290a3e0a2a44bc19f112d1fce3f9868a94d305fc532820694cf1a1411c874094cb12dc265801688a7114c22d874e94c715ec1ab857c94c314742b84a5f815e1bca52ec9330b02131c4964a538b9e066a014c02902861aea014ca53059200a4129892501221b0a014c02904bb) (ReplayFast.packedGroup 6 0xf2c3be4837897e0da4104480184e20acc14c821f14751ffe0ef848c8fb7224c03d47c185960b3411b85ac8f6b08bc0b488808f5b04b4081462f8a42151c115862e8ef308bc48a816910de08ac1628773837a1dae04085ac8e570f4c1ae46cf84e2157c0abc1570d9d1c8e0038600806f00dc4ae471d801e03b4471807a8e3312ec236842a82af0a840ab82b28e0f0f2c08246cf85420acc10f81ac8d6f0a9c0d2855d00aa11ac3f2815d04fa099414c462f8bfa0b441668621846e24ba2fec1270252168a2a3ca47087d148613589e68a3f05a43cb89c9050a1476134826b125112ae266857e887f297c13e431386a20c4a1f7c18d12810c4e4ad84bb05fe00cc434430f94aa0e9c2c24159816a02dc33d405f816a02dc3134047883226f201fc03f0a961cfc3da880310e500fe2a680470a8e18bc4758637007e19d40ac86b2808f151c02f80470c5e0f9c2c940a781da029a023c0470c89017e02f854d0d750566184805508d621e4487831d069624b41f687da80bf191c02f80cd007e2564342405f8c8e011e31789cf0e6e00fc34181a5054e18bc28f854712b2235414c8855018a032429f85350c4e27cc41b85e70e661a7c22c849f0ef100fe0ac805f008e18bc01f82c90a9a23ac31b86c30292035c4814159808e18bc01f88b31006191201fc54d0d76191c023862f0a8e0a9446a8731019a290c14f87ff0a82063439588270dc2148413f80a901b600fc42c81ba81df00c4217405f8a9a1484077805f02b2219c0d8854d0a4209f43de8a0482b318bc02389c50a42151c06682a511aa29a4538877280bf03bc3178047138a15342a485470c6e1c742c988d107de095c53185350a8a239c324807b02b202a405886310b3e0f4c02f810a84af003400b8a6481df18bc02388eb0c8a0a9446a86b6819f0ee449f40478c5e15342a38047019e03bc36882570d5903be06780470a9a1484255830f10ce18bc07781b1019a1c64391816f0fe61bc421f430f8a8e153431780470956033c07781b1061e1c8c50286b30612275c189882f0c410c4e1f3830908c620bc1cf890f0a7a0bdc496430f8a8e18bc077825787ce03343e083a10a822002077c5210e721b3c28e85210eda199437487170c5e152c391815d02d205b40b0869f01de1c1c13f80ad0b3a2742077c8eb062603bc1e483cf0f1d03be475831308c6104409e854704ae25bc219853305ee0bec3c783e307fa0c3c22381a7076e03bc313431388c613bc48784b70bfa10cc17d831305d6031405a87fc8957033c023862f0a9a151c25583e70b1e13bc279876b0072033419c8903078e0f34496476b87ce1f041d08387007a0ce448183cd001a0dda255c76b0e4605a43de869e819f1eb425580470a9a1484067886694a70acc15a81d901d601ea067c0cd03621524290827f04fa1e5c0b780b10d921a8c13881f511ce1fc4067860a90cf1e2435e47ad8ed612ae2a686bb0e62011c317870b038f033418488271312118c4258905121e0e1c01d81a9034e0fbc176807b038e003221fc54d0a96148411c845f129609fc09280a901ba00fc4a484ab12ce06ec1098a52819f0b54021c0b7008604e406e40478362011c42d8722808f06c415786470a9a18dc322843f0c7e034406780390612118c42587ad0352069c18e807b008e18f221fc6450c5e191c1f3854d0c6e151c3e083a10a8210fc14e47ff854a29a40d4829e8c5f1524328862f0ffe04f433885210ed91ffe2a487448c5f1524328873b10ce03342a3862f054a265a34ec2750ffd18be2a4873b0ca2219c34e862f0d1d1a7606689588c5f1524317869d0e990f661ec82d48c5f1524539875708c218bc3a24a738a92194439d8867019a256434785490dba08e4539874d0a92194439d8867019a056405480dd007e2212539c5490e5a1c0428e852114e61d64391827f015a291c4e84a738a9214843cb87bd0d5529c616e8593011e0fbc03d43d586a20f52534c145026601ea4e5c469139525a605b89688fdb15140c187ec93a315cc1dd89d094cb005431e4a6181be0394065804f00f528d636f87050e1a278c2d14a27857a08b41654a25827201ea50bc00d002a005c305470383be1c0a2dfc00d0b7d28260028602940f1a8425c877c93eb091c3b349f3834a0a9c4cf807b0a7e276627988b487b3095409c83d893a314744d889710bd1169e2d3812a937b069c223499f944e0daa3f7c19d0fdd12ae290827f04fa007405684aa92bb014403d4959854e069414f483788ca20da48dc0b50c2d241e44982d491a30fb42c948b58896187c221487d87960f4c496487b896a10c2439c54b0e691fde29f81a5088e28943fb481990321c42430c0f10ef920a613882a09033116438647ff8712150a3fbc27514111eb6425837d035201ea3cfc545079a1c823c7c00d002a005c313477d802a003400b86968edf1174386476b8a421b3a397c00d03111cae27487d68e47148413e4721898e15e238ec4ef0fad1c6627489d08e0f0c2c39a88a30e6d1bee233888a8dd7005c2fb46e38db212c44ae46e188be1c42367c7890e651ade4de87d68d3b14843c446818e8a0f44338466389d2110a321c8d111fa19ca315c2790d2d095e2478a6080e701cc12b462180e629922f8c07314d1171e0398a16822f01cc08b45bf80e6281a2cfc07313b10e76039839c848f)))) (q (q (ReplayFast.packedGroup 6 0x9fa021c4a10eaa010c4be87290dfa296c361899b93360b343c08aaf10ed296e394897d13e61d4432786b70e2527ce26a85870b160b2c1668525022208ec11689f304fd294e2c5856907bd25f632782c112e31b0c3d1c0a30e71128625087250f461d92402c22702ba0a9c0e947a38942193402187918e6e0b0405186c08ecb15842c382cb041e1e42250c805058a0b0c16085610086160c3b286b50d5e185441087a3144625c44d888a50942123c24d86570d220eec35f8a49030626d4232841100fa10ac29a8a528ecb0b0c16284a11042126c3b248638c7627ac37a485d8c96299432444a1914a0eec2b0897109aa115454f858d12f21282411c55d053120162b08587156e15c21f9ca5b07e51d9613888490e0e0a9c0518299034a1cd2383c64b0c8a218c31f404380861d54346845f0fa22524249c7290dfa18bc0d3c2c10d8609c433787290c9e1de409e86a903ea22c40ac885c8087124c39286f90d161d94360862f0cda1f44326813d0e0e29b422b86e10e9e1cdc4be80a70612033401d81a70352006440280428e0f193433687250ef2229435383b90c3307d455c80b7016a0062249c493129219e433f8561114a25c41dd82cb059a24ec4bc4493892619fc33c82c50c3215842b888230776229230cc4930c660b0433a82710ac215c4251867305a21e8c45281250ca60ee40fa88b1149e24e40318707021512862b084d508aa0b443d1826d0a05124e11c82c505860b042b0845f1042163424984a109460b443d188a50ed60eec13685ad0a0601f426a89650b9e16d430c86af0cb60b5434a485d95660f3c42e4ab983ea2ae2563caad0b1115be1e084a50add2b16264833b0fd928ee16582cd047608b451d4ac3878e24e2375c015001a1baa255c3cd09552b06266892c957f0f1c12b4abd87a215f255dc1110b5925964b389649573041408580ed00c2006255bc4fb05952ad617082e708390a5615b81d9052a041a43ec0ed10fa0412559ca4f12c12ac601086f290fb0f241e7887c955f04341054aad84560b3408887c0955708e4115894905a20b142d649d18e2e1ba431789d10cc92aa61cb8284954f0c343dc41a181c6068419c4aa58a8a11bc25d833b08512a8e19c80df01ca032401b4aa18a6e12323dcc4730f712a7e17182e7086d1fae25d833b0fd5113e0b5844e90d7157443547d18b060b243e84a9d81e224e254dc187106d2a6625f851a952f127c39e472187a61c8254ac0650dc92a36260857e941f283c1654a8b842610e2542c4cd12392a064e48a80929b27244a6495b85aa09543cd494d913e09fc1dd894c8627257c189895a8c4b07d4312877d10fa213c0c0833e909f07d4312877d10fa213c030833e94ff12e40ef82008dcb0f2c3724a79882610aa539c3d314e313342c046b183ea160426684b904ae03c4083806103f21ac431e47db83ea24fc3ed83d3079621f431e4a658aba06943d547d184c6191a38ec4ab04ad0fce38e810b00c218f2105c01d05060264105426387e61d12105c2cb059a1f44043820b04c5297e1e1866694ab0e4c4524a41927616b24fdc2c104ce27ea51dc1270b5d28963b6866687e70fcc35d82670da60b0438d89fb850627ec4e3489b91360bfa502ca6310b121ee209887a93f70b2c166827f0416021c08689f3816216b20e2c1c50d59279e232842e93c3077c10245af8b5e168c4f0843e933b02cc4ce49d183ea017a1b2c36706ca162a4e2c545123329d41e583d3145624624dec1851379270e11f8a50937b05f432e498d8de6059413e401b88ae006a172c6fd0ac20b924b4c91912661a8a419c4d51065250606583a0923712c4490487d84f203b415c80148fb724fc1e583d300c2061c427800c85eb185415982b503be0764075887d0fb505c60b882f485130c2448280bd0511245e2a2891a8513156c144828d031a149440d858707ba134448b492b8096250248dc3090ab6118c208892b07621c62053c0b5014d1e3611b8129059d1d9616089c28e0f02dc05a86008b7302dc48d40a784f2029a26dc0b3148e27ea053c0c7014d0f5607887068763111c2208155131909b604485ac80370b040c9878d148229fc3b2826d04de045426d80c10b7216f400d859a85eb0bd4210403580c2042c081803507620f5200dc5b3046e006a053c389014d0fce1f9874492bb09ac54a494185f6061c4b448338872148c49b43f387e6028c39847e5834a157423288330fc9240e05a860a91d71d1c238831b0fde0bec30948e7818a02d407047ff882e1ffa1f9c68507e61d0c376871b114a26141dd83c10cce147c35081f510e623aa1f9c9030e7e1b4c342855d0dda1c6c317866704e20fcc4a086a103ea21cc47349418cce1b4c342871b0ef22434208854514ea1fc42a183cb07190fce1f9870a8087010c03d43b5876a0e321f9c0cd04e224141f982b4925327a421047ad81d61eb2367c0cd0d9d240e36989030d0a115c376871b0c5e199c3bc887303ea1a82481c68508ae1bb438d862f0cce1de435088eb11ce1d0a475c625114a0ee448348e78c4a0b5444983cb07a622c43be45478a42151a0abc27102ad10be2a2842e91c7053c21d48d183420722459c2cd0596021c11485ac90e702dc43948818b36173c0cb4873816a1a5a096c049016e21cc06d812d00f521ce027813901b5219e0968a2490b3) (q (ReplayFast.packedGroup 6 0x123c28184d1037616041e683c70ffe183a0ddc5310a5e112c45a83090cbd066625686330aba13e40678283138e06342e0823b045a066408a858b0c8a134426a864b089218fa0ccc641000701bc2db85b30ba617e42de81bb0332000c06045c18aba1f4427c8043019e0c8c25686310e0e18d43ed86490c66271c0c6845907a218ec32082cf092204941de80890d62192c298852f0ff6127603384d90256161c27f85c10ad212723fdc26d0a061344221846b0c7d1c1e27c80cf0eb5169e1de826d0a0915763e884f90086033c0ad83230cae18dc09e83d10eb61c8c34844ad847213e406782ca87e71fc40fa893f1526182a1dec10d12761494146432389f2033c3ad894909f2033c1b280b102b613e40678043077a1e0434886af0cea1afc51d81110d7906ee26a8a530bb9044623284ac81130d9426a85dd0a0613fc54f858b0ace15a41a280890222169a0adc4f90086056c067875b0fa206ec1918271054e0b2c11683bd0b620f443fd83f3101a1c1c2ae81a514591c1e1b2862905ea01ec40d877111250fce16582a705921a942ae81a5053a033450e43bd89f2033c1b289f28647056c27c80430fa209c419183bc82b713e40ad42f5859a0b2c0438aba837713e402187d10b06056c0dd845508b21c1c17a41bb89f2010c0ad80cf07e606ea19ac2291501009619a8024903315643ce455188d621e21a7c34d069e15fa012c07100490a262a8828884db0d84136440d85ce10323fbc1f514791fb60038a9a825b001c096479d854e267a3bcc53b0fed1d8601f887e8e33151438c475f828a2752141c03f05051d762a2887a8e43156441445cd8ab2265a023c55d008d01de20d807689a7130c51f44a18976291210fc21f12150fce3ad84d2877b056c02180cf0fa20d9416582cd047208d411d822d0cf2194c33985ad07a224fc49d81110d0e149429185670ad2162c4ae827d133a13ec0b3859d083a0bcc2f441bb8fa21904318863307a208e416781250ef218d440681f50fb60fcc324885b01522214140881d0a4a161c49d84d90b59056e0dd80cf00861f4416483bd09421d6c1658455054e11341138a150b9a056c390893f0992060c1e683c7086629fc006801505d11c86153844d0ebe223440c45cd844e0a9c50c888d0d3112b620887ec8943113422a84590c96192420887ed141d0ef622f845508b21a24343867d0a8a02c43ad8673099226da17ac45f0c6506ee02180cf03760bd4164836505960b3411a823b045a049c058827f0a4a17742c384d109f60ef4058827f04d214ac14282cd024e0b2c116823b046a06c403785cd094205e42568021106512b63a386b70e19128655a8a3a877b1a5450c85af034a15743d586a285eb010c3ad836505960b3411c822d0cf219cc2fe80b11476128413f86870a5620ca0ddc1bb0c820a1c16582cd047608b409383bd0b4506ee320863b0c5d033e02187d10b060b0416182c5019e06ec31b86b50cae0f4409e87f105ea19d43918691046a12b4168875d0ec216b43598545137a1c8420889e700fa297417d8a948e471fc40fa8a930cb912b611a82d104da1414247849f0b02151452442f58cae1fc431b813d07a21ad422f82f504ee19743bc80b712ea1a4217ac6570fe21ad431b87790d2207d417a80b70cb906ee0dd80cf00861f442c18271095a115422c8707054e028c435830d115219ac02a87f111d51c1e138863110ba19241e8881f127916c6051866489a709c431886350fe2293c0fa88b10c7a095c0038181099a134c16a44ad858a0b0c3e884ad054e028c46a85b1046a0d7c3328a1b02b60b5402f88928b6309c425682a710d623544a382d10b5a09b403e85030a0a0dac26a848f0a5e19ac1e88580895b09c431887f1149e1e742568635101a07d4458863d04ae001c0c084cd00f6134e1268852895b190411a82d104da140c28284d109aa127c42e435f87a20f341e386551162183a195c9690d460abe2a2872083771f4402180cf04e20c8c16282c305820abc4ae81ba8647117c22c86530d0e0f4415a85450e4224cc54e41bb84e215ac0dd865307a20ad407680f1064608d433981f51162180449c8007016e0d7c53943238ca609c415a80ed0cfe0b442d6826d00fa141424785810a8a1a1c24f867305aa07d439141bb8472251c168877904da1dac281850512ce22140dd81bd09aa134c0cd816d0b9e166c2d8832309590ca6135827e855f09c416486410c6218cc15782b511aa282c07582b3043e01ec03e8aaa819f010c067897d016209fc29582c10d5e1ad416282c30b0624bc2d784a1087e2924379839902e60ee449f8690819f1c1c13880cf014625f438382a710d602c413f85250b1a09a40d882c3058224bc2e881970652115439a4329816209fc29489ef0e69033e058804304fe14942c6897d016209fc13582690a560a1416282c3125e0ca433c88910b5e12840b986870732033c3394329816218bc0b4816f05c20c8c194832b0d2a25ac419c0cf07311c1e4be863b0c8218bc31982c505860b0449783bd08aa116438343bd8c8216cc2fa85d10c6618ec058827f094216bc29582690732065c1de870707be20ca532c4ff0a060d141b94a5b879a2afa068c03901a201ea4bec23b107b04a416843d780aa0a9c138880d056a0ce455189ed013a03d403d883d07660f5a250c43f1562) (ReplayFast.packedGroup 6 0x127600185490162124413f82cb059a25740bb81750a4a04a409384490b0e083c51a44938cbe06ec34c449181620a12224c37b05960b3411381250f96100c1e383dd0b16134448d851687e701641ec800300f20f5c1b2844907e60f64001866d0d160a9c21480550fea033439b43f380061a2c1b280b105960b34214828504fe04a409386b702ea14941f9874e88931be431789150cda1a9c09e83d10c31011e4138533008d0f5e03c8549000601641ec86410c9219341eb863107a2249431a817511660b3413e852512750f5e24983d885f3190431d862f122a18c40dd8634842311cc28c407980b2084438f83010e95011e2af89db104e26241848541070e01e4023894305f200321afc20f05e90846108835f0a92010c02c83d906d60f5c3d1868c87af152400185610fba08f62c382cb059a083c043893b01ff08f407f812a86d724541b5862d0cde1aa409e81f502b221f433d80610206042c07880eb079e134c1b489e112c10dae22e84ad114908461af83d90a92010c13889850e261ca437e862f04221a321afc0590c82193c180c5490ec908ee4c2864e80b30c0416083d90b06000c02c8a490d8201f432b83d115222af452c84c10a6a293c496407d80061b0405886b306f61abc35a862f050a19d40ba84730fd21a4202cc3d906021244001827100b21bc438f874900fa19a438682110c5e1a1a03ec3d1149e2a4452c891e80b309c41ec8301092201f41af805904220f5c3fc865308ba1524142827d13ca02cc29282e1113216342478a910ca608ec379862080b309c4001866d0df21c9409e83d105660dac0ea817504fa0a144ae8269015202cc2ce810b125e016411981e886bf09c400180b106be084414283d782de190c26188b109562b0c2bf435f81ee1be4392862f050a1a2c0ba82a70d4e23541eb407d80fa0d7a1b5c66d0d4e04f430c435f889209c400183d908520dac0ba835f09390dae13e836b1131127652c857f09862484527865486d7123c548865e80fb09c416182c5085202c414287050dbe18740b781750b5e19f434c807d06d614bc3e3449180060c041ec86490c9a09c42488631092702c4001864d0c7e0dec320863b0c5e0a14319817508e61fa431a44919522293c260825707a22962180c3d906020ee41608491114a1b0a248c3d906020ee424888a50e9512462a4804309220f641808271093a08444698492893b0f6418083b9114a1c4a248c3d906020b0432486370c9e1f744c286350c620f3c0ad43d98a921f42180c2c10a920c041ec86490de21c7c3a586bd008609c410886870c5e19a409e84910d4607d44588a4f142e018c1b9810b05f2240a248c6870e3e1bc445283bb0782147a1ecc30109220b041ec86c30fba12721ecc5490086153c1ec82710422124e346845d09250f661388211130a157422e86110ce60f64329455d930a09c410885610a9215c425284950b1a22941dd855d116212b43088653027a07d4527893900c60dcc08582f9016a0cca256c16f155212b22aec69505860b144b686730c8608dc11d454f8a92010c3ee87290dfa05d413882110d1a08bc22e823a89b309c410844918a92010c32782c10c6e1f7431a89850c62056c0fa806306e60be431e800f052b03b414a43018e1a0b0424883010c6e1b0c24ec691130a195c09e872286030c043898003058a158450188a50ade0eec2a4856104e2112424e830f05ce218c33c82e113290c3e2c685b50be60c3a256c16f1251127621a87090abe126605180cd02ad0c062a48043092218ec320864f0c6a15844c28571131618c4252849502b626d41b9807d0602001c16a444984e21122248c7dd0e251126228845d0e1e27ac33e442980061c421f9c5dd0a9e176a1dac4a9093217b21b9c379098a258a1a2c13513d90cae11b883c8647104423088690852011c141c03305d108ee16182c50c5e1dcc1684211854e0154051886b154d075e236804b05f6260a0a9c03f0422054c0cd85cf0bae166c0eb826b13f108b61e7800c8377130c54841998982292a0adc2711162293c12b40f38baa1812052c0a50769033e0068017128502363f886128113152402140038a9206643e884f90086033c25681bb027a0f44001844d08aa11643ad815b07e61a94351869906560abc02a83d50dca03cc05b85fb02fa067c032808d0399000e27c804303761f441e88199027a157406784ad06ca1d6c044823b045a0a0c4e380bd031a056c19187f103ea170400181150b16189c26884d50c2611242fb4323831a0a0c19181150b161a7c26884d5093a1a92191c28306ca000a0adc6730fe207d45498600811313e406783230aba06ec3ad82cf077a022403384d9025613fc28185c5068a17ac1b9408989f2033c3e883230086056c25680890aba0ef41e88199027a0b242d3826d091e140c2c084d10a6214bc14189c7017a063424885bd0fe207d42e082eb0896184a2e0c049016e1ff22dec6a5116a12762248698892319cc15587f103ea0c0c30041bb89f2010c0678323095a194c3ad86550376115422c866b022219a20ddc55d09f2033c19184ad138e0a0c0dd823b045a06343298661000604542c5866509a2135433584490cbd06ee2ae87d109f2010c0678323095a194c3ad89c7031a195432d8661059e0ef4044866b022219a4248849d011219ac1de85a704da))) (q (ReplayFast.packedGroup 6 0x268c00240198002000c00283d90032010c02c8062808700640008033000600141ec80430892018e33686a707a224fa00cc0010066000c00283d90032018c07f806f0d161b0415388b90e6d01be002805907b1018e160806300b21b02031c5450836016433683d104e224cc527891f0b01016625d833b0a8a2af44af8653079a00f6552846f113500660008033000600141ec8043059603fc1138047007a19b4345847100aa0a9c3f788e713be0062021c2c10086011e36087f90cad010e138803d0cda1a2c1e882af08e2015449987f1149e003400b83430fa900f63fc803d0ca5000603180010e521bf4346862f0002011c3548003000a01dc31680630d1a1ca42a480430cde01641eb8aad0d86206c3cc895a80b30f64019866f027a18b400282c10d8622c40fa8271034e2acc0ac844d037e21f4199404780c6000434686fd0e5218bc03180010d1a08bc37e872907b20b4411582cb05820b143b585ad00fe05a43cb81a7036a07a414285290a56115c05981528003261402c80bf0002011c01983d905821a6432f87090d6622c40fa80a704e201bc478822d0bed01be34c865f0e1207d409e80a7152617da02cc00100c615240218033000a0f6430886530ce604f4452805907720b0433a81f504e222c4527893906e60d5417e82e9016a042a000c98502aa018c023800102d20b0c162822f0ac2152400188a505a20eec1e0858d13921dac0de84570dbe0c3a000c67f0cf2045416282c30001011e1ec85490086011c03740bf8ac202fc0ad419183ea1a420adc5610a922b1a037c549114a0ee444a82cd07ba04940e14047930a0b04037803307b200142a4804300c6011c0eb846d104222941dd83c102b5063e0fa861282b70b042b0800302b6063c348865703ea029c32e418f8a92163420d8271019a157c3c582a1031a063c19782e305ce1bd422b843a831f123c23d847d0b0a0f741d1837705ee14f20adc69f0cca274409e81f510fa189a023c0470ce901be0aa8561017e0b040ad86af00dd056e2a48043000a018c01983d9008e05a452a8284808f11b43088683008e1b3a031c549008600cc00283d902b6018c3548713049e015401e87bb0d8606344e3406382b6018c0d880598ac2000c4c2805882b7056c0c786c30a92056c37e872900c6266a0c7c15b0a92010c019800507b200f4389415b80c605562b085490b1a04562b08549130a0b2c16682330452290201ec2a708de075c02a87b9068a1fbc01e82470faa074406281a0817f15242c6406380660b044b885490086261416080330a9200141ec80630b62195a031c0630d66028c3844063827a1584237837b03ae01544c187b905ee00f426c86b9014e197405f806307f902fe13b83c9002e078c159406388de0f741f083e90b0a005c12384d1095e1452019c0030c9a0f640318033017e0be431940bf80c60014001864d07b21fac0ae8491000a0f642a28abd0c6100ce0318005000619341ec84bb0676151430682c9058218dc138895f14b619142af863f0a8611b438c83890a7a00cc19f817d02aa2322031c6410c9e018c180408780f201f605981730509018e1ec80030c9a18ec320864f058a0b0c002823b0c620b0431b80630c6a000645283bb07820cd44ae882113920b441da87af0bd2176403f8079000205cc0f64079931a1672031c60d03ea056c1e7837300c60bf414a833280df208445284a907260a140b9894c80b3152411e401b85960b3421f82290bf9001602c83d9000601e400286bd0e92006c334806f0e960f4449280ff0d45006e002807911ca1af2002c0bf0036016403c8005022a1524001836505960b34043807d077a149444785ac822b02fc00d805901ff0d942a482cd077a22ca05fc8e5003501f604385871276083c07f406f8ac215241b288950b0e0d7c165401b80b201e417a800307b21b0400d8657017e1b0c35a83008037261403e86c2800b0bd42a4800307b211741b2828900de04540d981bb000a161c29285230ace15a41458171031e05bc43a8421015a1dda002c54907b2000c22e82f5051201bc08a81b303760d9400d80050a4a148c2b38569051606441d382f3132906ee37c865b03761a52002c54908ba0d941ec82f5051201bc08a801b0006099c0b789c710ea26744bf818f015a0e44002852d0c06102c26e41b386ca11742a4816b045e06dc16781bd03220ef43b5411580061b0432b80bf8ff21aca037c3d905ea0a242a483650f1a01f400d806f0b0e162c2928569051a0a2c08a81910b66244a037c549017e01bc2c440bf8a9211743c68365000614942918567051a0a2c0b88191031e137430286030b6e049c05f82cf000a06cc170842080df1e341b2800304560b3409385b300de17d430184dd065a0f7a144c54900860a241b5401b80360b8c2a943d786ca152411582cd077a1f02144c549130a0d9437e86c300361d443c6800304560b34093871300de180c14483dd0b12162c2b384dc85130a2439c42f58c6e19042a489fa80f3000c1ec807907ae0bd43a483f30cd21fe438643f38a920f6403c82f5000601641f9871f0de202c4248827f05960b342928129024e161c10785fd1186176a1f9c0030e920fcc33483d1124a245435143f38e3e1bc431742f580f201641ec83f3093a000c17a844909250bd6165836502ea08a413e82f51035) (q (ReplayFast.packedGroup 6 0xd7e2238849034a0ef2160c43506bd056621a815880af0b0402b45518fc6015a0f4c1e900ad075e0eb805685fb0bf402b43018602015a0f6c1ed00ad08b61168056845708ac02b41a18342015a191c32300ad153e43580568a9328bc02b41118222015a189c31300ad14f621a88008a5b1f9402b4157886a055a1d8c3b100ad14ae48b8056838f071c02b451d8f56015a28ac70300ad13ee3bc805689eb272c02b44f393ea015a277c6fb00ad13ae2a8805689d3256402b44e3920a015a229c43508a5138644b805689bb209c02b44d99366015a26bc90100ad12f64d68056895f275c02b44ad93b6015a255c86900ad12764e780568933228c02b439d873a015a249c93500ad121e4b7805688f725cc02b4479921e015a23bc8af00ad10b6216805688eb222c02b446b9096015a234c7df00ad06a60d480568347068c02b419f833e015a184c30900ad119e275805688cb13cc02b446389de015a230c4e300ad106620c8056834b069402b444b8aaa015a224c55b00ad111e23480568887119402b444188d6015a21fc43508ed10a623180568843119c02b4417886a186a0d6c4350359104621a84f4835f10d40d7440b8896015a1fec44300ad0ef622380568737110402b434389d2015a187c41700ad0c362088056859b10d41864291886a11d20c7c76700ad04362308056807710d423c4039895e1442008c2db05b2092c15640078072099c003827f015202c4476400f821a0b32003c011001e001c34b40398c2a063c01c803b1051063e30a855f0c45015e02b830f0dae192c39f818f07a219ac0588291054a0d0a148c30f0dae1cfc3e4864a831f015c53a873f061e1b5c02b864b02921d1c462857f0d12123c148808d88ba27c202bc7510e7e192c18786d7029218a406b80570e9e063c3528297011a1afc472866a831f1cfc18786d70c96052406b818f07360ef45118752877b0fac1ff439b861e1b5c314807307521a2418186a4831f1cfc325830f0dae052404886a506061a24154873f0c960c3c40986d680af0c3c06b873f0c961b5c0a489770d4a015c16e82a505520ef435f40578e7e192c18786d702920ffc1cd83810f9618a412c8359031e04841338057054a1afa0c7c30f0dae09643cb868880f3257403c408d8e7e192c18786d70292063c046810a81e703cc27042f785ee09fa1f9c45d07e309f429284ad0ae50fb619682d087bf0b4427f8505021e085c13643d78a0a0afc13642f994060efc3c08877015e02ac17c8167078a1dd204bc3bf1362025a1dec8bf0d110c3e00087530e7e200c39a4097812e0c3a148c1690522132435243b5852e203453443b38f2605d424f8898874f1bbc156408d83ea02321d2c1750f290e8e09d82a911810e1e0f38385890a133a1bbc1811385074e02a82a903a50dce0dd85e8831f02d405b818e858b14d429782c486d70aa416b43658092287a0dfc19d037d0236030808c840b167c11d81d901f608121afc2710ab20ad42c98a4f0932047c1f84355891e20b21a2c071011e28ca18cc45d06310d0e3c086be867708ec08343358a8a28aa199c4af097a0032196c2cb036e06f408782130ed50c66253816b108d0c3e2a385e8860705a418742f58db6035c31c881505ea05a4181869280ff257403f430f894627da17ac8150db6035c17a830383ea16e40fa810b020a018407686168603015423581ce85fb104442f42f98aea129c2b98563077e172217ac6930d9a1b1c17a42f792ba02cc03cc07900b3272402c898b0bd10bd613e89c9050a01644c5851c851700fc1c3839f105e0fb413140c78712031c1d240578606015a084c0f102120ad4030833c81830a3c145811301810b9e243859084b7289c04b82e7057e096a173c9b1077e025c3d7897910790b3e167869285c714a413f42e1870a0e92167c4b915090b160da8593023e0ad2161c09d05690b0613888228543043c3b54295949e1112144c4ff0a0a135c136425b877e0b2c166812712f108f60ef836f040908ee47f859e8467156414c422189360882116c46904571554331422989f62112110c459108d05561188154841f11bc54c41ed8ab211a441541e988d2222a0f1c4a7108d075e0d189d8839700bc0158102838712dc53c41bf82fa072a0ddc17713c5022e084808b020906d6509807a8367255448f84b10e91014e029831883570dec1f38402834f1a7c40186a083431f9c26389dc82b716442be88ef14c615ec24080ce82b3122411084f4819f0d0c00a80ce82ab116c0a9c16b036d045633783cf0e8503fe527835c817f047c1d983f080ff262c3ba406f8e2e01ba03bc3b30f6101be37487ae80b30f0402c40638912096a02cc4a90ae9010e24d8846807b12942ba4019878206aa000c0030032000402186f90e4a18ba00dc9a70855000600d84290036000400283d912be0f3433e84bb067600f200dc03300060f64002800100320164345805508e2018c00d8ac50d4d006e001801900661c9437c85491336006c36088050595018e001879080b3151425d846d067610ac023c15d0921006600280010a8a000c20d83d90032011c021866d0dc20f4402c822b0e4a08bc43782cb058a1dac4d440478032001400085450066000c20d83d9008619b41e8804700b325142c04047845e19b41e8854505960b0402382710b02293c4aa40438002) (ReplayFast.packedGroup 6 0x2044059827d0eea053c39880c10081054603c81f510e600fc01581e7077215b42c386bb04ce1e0443b80b3071e05440bc403580f200ac2b5827b0cce07d443987f10d2e012403080351386162a070c49b08b206ec423404580f201140c1846f0fc2191c127870b05f606dc15386bb11ca199c0fa811281330a9c10340458c8e05ec15386bb11ba0112007c267007e21dc13f800f05190116323873d02f60a9c35d8267005601e412781b10e361bb404c827f01520be433381f50fe21a5c024806114ae07343d689c30a1e01ec2c580448133191c39e817b054e1aec015803f0592098c2c184f903621bb40c681c1013203840d18267005615ac32380790e361bb413f80a905f2199c2c587f1006a1a5a04cc267007e1144204887704fe00740b387d3051e10e450182bd0132282426f417b8c8e01e4127817b036e1c2a0bdc03f0592191c131807902ba05ec0c08697115a081e06285cc836f11cc506417384ea1c9a0a2c1df096e081a070c419033e08b205fc47110a102160a2839c80f31a8401580850e8a01e43ee873c80f301e435d8647010a1d1401f826302e60a94164802b0ac21c2c05f86850f9a01541bf832a817f191c03c86bb007e021413182a50d421d140b980bf053e0634038802b0e361bb40b48293044e06dc17b845704ca0e7205fc6a100f2191c042870b01c21aec3a2803f04c60a94015829d017e1a14181874106b20a4e149898500550dfe40a887301b50a7603c8647010a1aec3a2803f04c605cc015856100260a7434287cf00f61d7c439832b94be15ca14ec6a1010a00ac3a285610e361bb42b884a9114a0eec28f429394ee199a0b9c0cd0e610386015846d08e2121205fc073037e277c34b40858c8e01e435d86a1010a02fc385802b018a0324070868502d205cc062802b0192038434283030e820d0c23d8697009610841ea82fb035201ec1bf831e81c30384149873d0a920a7429642938056129c0ba8293108d0a7602a830a85270a9c22c87410e16015427940bf80f21aec32386a1017e0a4c15385cc8527243425540bf810a00ac35080790d76191c274868506061d041ea80e10686173414980be81c3038439e81c70e15038638580cd0ab200ac18484dd10ca1504277874106061164342832b034a0a72042c64700f21aec350870b0e6203342ac84ab08ae1a141538055010a1f640708873144912ae19585cc890b1a14181874088a7129c0ba8451108d0cae38d86ed054a0a9c3698685045e05a40dc89150a8e21bc19581b70426049c2d141e384e208ca0b9c73d121a078a03cc6a100561c6c376887702e601e220ac41505dd0f56086830d04550f4e186854287670dbc1d481f101d60cea099c2d702660d62063c309018d0e5625d84aa848b0d0c2c7411785460b5c42082d9048a045a162c44704b212c4230851282bf106442482730a85022e24f89fc8057057c342802b01150b06228849c81171cc4323827f010b099c020c0a30d7500ae0af868500561d0c0588667008202142bf83cb07a61892042c0b10cce00fc36987d10e8a191c350857b0a5e151439e80850aa2062c16086ba810b05d43a08459093e26fa020c0b10cce02a401f802b0da61f443a28743010a1cf402086a1058a022c3e28394858b123c26089fd0e81022e2bb8535090a1df426780f101160b12020c74309721334020877d0aee04221caca050af9010625c84cd0081021625a808482bf1d0c015815f0162199c1ca8545145602121cac1b10e7a24340b78395091e26fa1cac73d0362243401f86d30fa21d142bd857f0a6a14bc1e583d30efa20fc3a083b30a4e1a820afc74302be0a121adc219022d00ae323802b0d0a0abe1b5807302662312015c74300561d0432389a3055e1cc41ca80b106b6199a1cac77f14221aea1adc2af0e7a06c4486870b01520e541ad84230f6e123c25688590afd0abe0b789a30e7900ae3a1802b02bf05bc0b4873d0f7a1a82042c545055e010642c857c8057191c164874308a602a405980b1015a199c398881506b6284405383d50efa1aec02086a1140e07d4427823d00561a5a020c45f0dda08c41da81bd02be06340c9859b0b521cc40208231010a1c2c282846b152d114e3bf86bb000e24c435043b5846229f2196c8e50ccd09de064829e841b09dc31540a58a86029415a420b854e153a0dcc2d102d20cb2096c12d019201ea089c7f10d2d003e007820a817f0ad405f88f48107106c3f9877f01661a2c229841b0fe61c940c98267007e0a3c47c8113108a06e410680830b55001e00383b4858b001c1624205800e081219dc007067508f6003823c8213001c084423b800e08ea2c5c00710cd0a0e0038282836b001c0da4323800e0c8a2c4c007106d161e00389068ad3001c53044f3800e13ca039c00700e5159e00385c6822f001c08b455d800e167a2adc007134115560038908873b001c1ce4247800e091a19ec00706790ea600383a885d3001c17442ef800e0bba2a9c0070fa90cfe003833e85db001c176436f800e0dba14bc007052d0db6003836c886b001c4794369800e0da210ec00704390d6600383588673001c41a42d5800e0ce2158c00705a901ee003807a84f70f0c2ba40fd91ca19b2012c007069a0d5c03080eb01fa0ea413d820903b20ac4012807a80531ab432b80290d81014e239837f00a5))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba010c47304c60c7a00fc021003e0a1202cc05912ba021a053c0a70c0d0f1e3fb86aa877b02dc05a860686970c741a5831a8283050403d43bb83fa09121d5c137045a008a10cc219154226420dec99903790e8617c834d00450e3e1b48516829704dc0a5807a8703098c18e437f82860b6a089c47302250d262ab81f70b250c861a4847d06410df60bc81e501290c4e2a2831286c303342358309074206a41b0437384c61084184837906e60ac418e87a9004d0de60a5813706f100e6230803884bb052c12e4245889609121bdc8bb0af501a625c8ac0808b01a4022403580d200d204bc069012d00ae034802a801f01a400742f780d20bda0dcc0690371096e034825a86ef01a41f6407f80d201fa02cc06900b10a8603482a086df01a43ba436780d228ea1a9c0690b5d0cbe034840c864f01a42fe432580d226ea190c069065d0b1e03485e884bf01a42d1413380d20b1a081c1f30561002600480130311036603a825e812b000448e406f802e1cba036c1330f4901ae2ab81f7073d01a604a80d90e520d9c38f810306ce0c9c192832100da01ac034806f0e0a0c24210826306de0c74013835106a60b5415885110a3608b410e436f88420c9c192832100da01ac034836f00dd0dce184831486df0c24131831486cf1c14320871708520c24235830d09ae088c1b38361845a0d821b3c30909c6032c1b0c07b006e0a3418e41038e4a0d9c1b0849b02050c8e1ac88ca81b3025406c41c78aae07dc4bd417b83ca15fa089c2630a3503663828327064a0c84036806b00d20dbc36680d90c8201bc2248309018e0a2c0898583000a000c20d85450a561c940d9832282270dbc320832700d201b40358321064a01bc224830905161cb40bd896b0852054423c811282f70dbc36680d90cfe1904193806900da01ac190832500de1cb40bd88df0d6905ee184836706c2071c432871f09de05ec392436f86de1c941b983768237098c16a82b10236052c1bcc07b06b2119c28c437784c619041bac14905610dce21081e504c605e40d5811286df036433f8327064a0c84036806b00d20d9c1b0845f09fa140c247822704621a6c3de857f0e3e05bc0e08641109a052405882df0efe0a9435a436d893609ea1b1c2c912ed0cee16483aa82670a940994331854a0b5a196c46f0879008e20180228657100401142f987fe008a16ac3fb00450ac62028022828f051c011414b8296008a098c131004504d609a8022826f04dc011429d87c2008a14ac3c9004505260a4802285270fe4011428f8702008a146c37d0045098e1bd8022847b0fdc011423b87ea008a116c3e9004508361f58022840b0f9401141fd87c6008a0fbc3e7004507ce1bc802283df0f3c01141e5879a008a0e5c375004504f609e80228283050401141c187a2008a0a1c143004506ae230842482f708e451040d981b20abc3204179878e008a0a8c545098e124a06cc6cd00460364000872c81b3036404a830d0e0a11043cf84770c820b542aa83c70e2e0c2423c85be8227005c00a800d0bc1036606c80228207116427e40d98c82231c366800501b103ee22483090779025604a802281c31e0413e801d02f1025604a80d98e5a200c38b4095807e0254291858c812b00fc06c871f08a2025206cc03f01b21c9422a809481b3036433f870500461904237805506f6260c18e82cd01c21cb400086cd04b21f0c21381d281c30dec40b82d50355036601f8457012b0d8c1b3843680f312e428a404586e60cba01ac16f137500be24d845b080d00ae4ae8877131600644d88a7a804b136c46d402380461b4c3238035012a299c0158079004a0ee41e1866703ea21cc3f8869700c2215c085402580461b4c02280350d0a02543a0845f14ce00ac38d86ed113e257400c89b113160fb40598330804700ac01187830ccd008e03c82c90056009401180d901ae0eca011c07903ea1fc434b8061004a03840ec81df005e00d4015856b03e6159c01188fb0dee10d443982ac81c30dbc0ff402f825e15741d48a50804b01e40fa87f10d2e0b2401280fb102a191a012c079005e040c03082050216072c01280e0820707bc1b7402380f20184085833b004603ac078807b10161df207dc07903ea00ac2b581f703fa0adc07680f10d2e23ec0f240d980f208244298061041a03ea04ac0450cce191c04a80d90da60f643a2802b006a1a1408981030e7a05bc1f8410380f207d4439849902060c2c053869700c21eb43f6410380f207d4081411380f207d401a890d0e16040e495811281b3191c0228667027600fc1b680d8812b00d43428647008a199c03c80950d76099c46f827f10ee1cf4054815d03ea1fc434b80610f5a162204ac54b0129036632380450cce01e4015874504c60f6409d8976812b01e404a826302760a5a04ac07903ea21cc13880350ab2161c1588157116214f4527813904aa017406c877d069a025207dc07903ea018414a869681c301e4081823d10c10116058860900550106126823f00f500d602080350da601e4151888680831aec19680350da6010403c81f50aba08ec07680fb06ee1a5a020c02b00f20eac36940358c8e00ac0228741036201e438d86ed12ba26c44c580190bd2172c070873d030600d402083c302a2199a020c6ed005601143a0895d0e3626c44c580190bd216ec01f8647113e) (q (ReplayFast.packedGroup 6 0xf6c36c4353867601921a6c02305f20d341c141d983b201920ffc1ff00c90d1e0268a110d050cce356804d0ced0cbe26a81968637126c0dfca03037e15d4423801f068e059c03f430f87520b6a0cfc267033e058413e41978326115c2a68a9f032d026e071809b01c9065e0cb840f033f099c13e878102da067a180c26308da146a17fc4b70996255a179c0d70cb209ec36542df94ea0cd41f34291856a14d42bd4283891e132414184fe833f067c2d0428384620192129c7bd00c904b611889a4811b00cc31c405b84a618dc046805b0c8902360e0853880b702340968545050618e429a88e50c62050c17c82b10afe0a741a783850382016c38e4283811a193409685450c9214cc31d80330ca2039c0c5863100ca070402d857f099a095c0fe898684a7094c31c80330ca20d243224253811a193409685450c92116408b885b04a612443184253828607042bf8951091e14141b882b0825b15f4046864d0382094c3188a37016201942bd848f096a04b4324408d85060a442bf892500ca29d43248175091e20941308651006618e4046844704b20de416d408d852215fc492806514ea19240ba848f011a18ca148c2910c8a0a0c12984b104c21944019863907560d6428b848909ce052c1d382de8523094c25882610ca200cc31c8259022618fa141c2630c7d006e237801a84df2494032426184de296413784f9050614bc2ac857904c218da141c59304de07f4546825684df094c0e3864484c3193425d86490986062c032425382f2079412b424d83ee091211fc93f00c908ce25f806483af098c0eb418388e2060c0e940b98902122405c857a845707940d58179142d085614a8114840f098c1ba417f82fe01920f6c18300c904560f681e5022907b64b081c10c1d078e25184fe83af0fac01141d187ba0dc419541cf84a601920dbc217151505060988140834f098c17f412d88b20e92092c1930769019609686910f02069c354812d0d22239432a86350d32049406b86930152073c0328672834f06dc0d38672836f04b434888df0d46151448c81b6834f0494349812d0d22099c13f80b10caa069c31a41cf824a1a4c05480b10caa0e8c31a41c9829203920dfc49b08b227020cac763032a0af453541b791ca1952073c36712fa289c15f835280cb06dc0d8813b025a0ac413d82f906e2072c14686a707ba117c07386a906fe1a7c11381f70216141428186ab00ca126c26a800b095e1a8a073c12d0d22099c09d89c50afe041435188fd091e039c43a899d0722108c20f80ad05e6148c1d6832e836f04b434883930f01069e09d88c4834b158c2b282c6833f09bc541419d88e201541f685ff039d065e2a684570f4d05ce1318022825b05cc09682a50c69063e1ac82da830b052416c4173825a0b5c16c884106b61bba0a3c8e102960caa096c693024b00040d386aa823310dc21d8215032d03be220819e81b715141e940a3861e123204cc473009d024e26384b50029017e0fe81790655014e115834308420c2c205404f80aa0e02026c0a3030a0a9c0ce8185054e078c02981a5009e0bc4026886d0e65013e0c282a7040e1a7c0298185054e013c14182e900be072413b804080bf1a7c0c2804f00a600c4153823f00be0ccc332405f8d3e0614027805f034a03dc13882b3056a01dc0df405f80a60bc40268733030a0a9c127818f036e036c204841d091e017c12782a7047e1e6c049405380a6026439b84730e110266026873301321a7c24f8a8700af0a9c02b4099830a15641538099034a05cc077853f04e6075c31385e700f6032427440ef81de061204cc04d022e1b4427c80530522015430f8185054e0c5c146881904ca09fc13e80a902ba046409240538e12061402a8053025a206413a82730c4e026440c853f022e0a9c0d28477060213ec0c08260825b014c39b8055009a1ccc153812d034a0744126808b0d3d04b602a809880a70614153812d103208cc02982cd034904b602a81850a7e07b404cc2cd0635024e153812c80bf051c332404d830a15641538271013220641058855059a189c02f8665028e277c049804c80bf061404c8559054e215402f804f119e0cce2c580e4830b045c36880010e75051e06d876d0a960a9c13285290466063421c84d10fad013e024804f030a189a092c117054e0394092814705a201ec11f8a1c833b09cc0ce8232847f08fc46841bf82b223d20c2c273103103be153823281b7045c153844d08aa114438886cb0e1a06fc1f883f50bee06141b28227048e0324077885701b503be0778031000210cc38a8333040a164a1fac2a7022e1b2c00082070e290fc60278049037e17dc13a88190e2a045c00086ca837f0a9c0ce81bf04ee091a077c52f0a6e03ba1f6c05501c503be0778a3887d7051c09a807a87d300043ab83490e6d0f9e0f2817912ad067e20c819f01f502f607d84e3031a02f43b043e58b3a0c9a1f1c26305610f86131851086ab19b41d986a685eb0bd432c42c387720d5204fc09f058502fe0c280be87b30c3421543d582920b721e8c237131d0f3e1518057834a015a17fc1f305fd0cf619e82b4879b1fc430340ff81fe0f260e08a5884f7098c09e82b081ff09ec2be857f0a6a130407f427b87961caa10dc27b035e1c0424d8495094a086c380832484370efc2908044835f05d424840878436) (ReplayFast.packedGroup 6 0x1f5c36140c38002007c43b849100ee09ec06181e113261b0a10dc64f042b18ec02c41ff8d8e01620c1c3e9030507ae16480d703d5010e0b7804283d70ecc04841e7855220220f0c0f7042907561728058839319e417b41b98d8e016436d419f8b26007a0c9c6f100b1060e06b87548303035c36d415b808206040ff41558d5a000c360414d86b20f5209ec459061e114420d8005024104d60c586748243127400f40ff8776007a073c08b061d029e0d7801f0836001436c80a700ee1b2c061c1c104f5029e20d80050fba1b6a01cc09b0689008609e8076803f1944010868f003e237c3a688bf11ca029a010c0e70eb206c43808021061e00e43a68459063500e60738759083600e4024801f04ce09fc13e801d03621c0402c80b1015a01dc2cc814d079900e6010801f04ce00e436e82a90ee2072201cc0390e29013e17d84ea807306c4187803901ce1d6400f8267007e1c0412d827f00ee0164054880707f20e8c0fa80dd0082030c303403981ce1d6400f8701027a052403b825b0db900860738759007204f409a83eb00ee091c10d874d0e2a11bc02a82630042044c28c84270446073201cc71500aa11cc02782630042008c1588351075e232c1ae8247045a048416680dd007200c2073c0e7036203fa073c1550e9a007c380818302b6039c0c580770d0204f41de83c683070abc36e415b803e062c0fa415582aa29d203cc44900f1055600f88e50d0103fe187801f01fe04464728076803f1944362801f009a1a3a00fc6510222056c0aa874d003e1c0412980250eb105560ad811102aa007c0b7845b02c708e41bb401f80ee1c043ab80ff0eb2029c3a6816f13d211744f28a0304fa107c00f8269094a01fa053c0770e2a0fe40fa80a70e75056e380815b00b21d620adc11100ee03fc3ab845f022205540abc22f0371055608880770d8a1b745478650822305543c1875902221d5c4af81e502f20d740588413050a1c540ae871882231b1408881558e9a053e0b784908223117c3808547029e1b744a4894b02220c9c10983b5074d053e3c1875908be03dc0a7823102d21e5c1da8265031a1bbc32881d5054a07ac14f8277091e031451841118f061d642a2845f0e02151c4a4894b064e084c1da8271047e23c4088835c829f1e0c1298758823b050c03b411183ca079a079c49f02d605544bf849702c603cc0cd40c78496060a03cc44100aa03bc063855280ef01dc337807909f2196c0ab86710112196408880770cde01e432d8653004b25744c580191362009416340c1829e030203cc11d0cda056c03c8418822318c40a4833a80f319b403c81690c6219b408e811102b71964000849d0ce1044603b866f0592073c0a4809080f309f4318811d04ce195c42480770cde196c02c80070cb200042a8867080ef01e432b80770cb20444336806d0c61044603c8657023a01dc32c83cf0ca6212422f8631000e0a9453783b480ef01e432b8271023a212431880010ce212743368111041619a432982391372063415a8721018a01dc2c94111823a01e432b80010ce22124138854502b501e603c88df0cd2094c45f8079823a196c329819304ce01e433485450222000413e895d00fa19c40ae816508960bf42ce848f12a6131c25a875b046a183c51382bf05a2097c28081fd09a2165a03cc1930ca618c4164811d0836062c0028671089601e4332865f08820154184828b0696183a0c9c653081a196208ec11d0cb2199400083490ce1047608e866f0cb60164318819304960daa0c9c193000e18c20c9c6530a96195c0c9865b033d055e1a48664823b10343298457023a151420d825314ea15ec19a8a6312a6183c1da88f1032609c432b411d881a08a433686690d92197c412848f0afe0794412848f0af614d42bf88f1052214bc329860f04c6097405c81e10a2e01ec113811d108a055c32b422984521066329840d855e18c2114c669081a195c0b7819704522092206c6690c62113c0034085852e09c4042420183b20802205c2c904ce00a2203c04d0d710c3e07e868a806300c44d54065861e019217fc2ff00c9060e0c1806480d301a4032438f871e01920f3ca7100c903660f380d8828b0514032407980f201921d9c3b300c90106020806480df079c037400983ce0022202c42d00c9100e2938064880313840324007800e01921b1c36300c90ffe27a80648023004403243fb89b20192084c10900c9083e10780648387070c032432d865a019215cc2b900c9018e0f380628223044403243f9925601921fbc4d300c907d60fa806487eb17c403243f1910e01921f6c55b00c90f9e47b806487b7111403243d38dfe01921d4c3a900c90a5e14b80648123024403243ad83ce22721b4c36900c90e9e4588064874b203403243a38f76019202ec05d00c9076e0ed806483f307e403241fb83f601920f8c1f100c9095612a80648487090c0324241848201920efc1df00c90e4e25c8064872312dc032438583ce133a030c06100c907760ee80648497092c032418983ce0622101c20300c90e0e265806487031334032420184020192104c20900c90dfe259806486f313140324371898601921adc4c900c906060c08064830f061c032424f849e0192128c25100c903f61f486d9022e1b041ad80fc86770cec02c806486b719341ad82a906cf0fa436c435b87d2))) (q (ReplayFast.packedGroup 6 0x193a14ec01505260a740f5829f075e075c3d0864e853f0a7428585070526098c465429d8522123c1dc80150aea1ce214ac8bf0d790a4e00a87a10e250a4608581b5003d0a2e0d9820e84f71a340cb86c284ef11cc13187b284df06cc0cf4027862a009c18e42618db2005436d41318a360cac098836884bb10841f040ad815a18e20f8c0df076d066e075807703e20ada056c0ad03361b6c36c825d130a048212ec0ad05ea066e00a86d8815b1b1c12e80a9016202cc0568021004a1b6c0e0826108be1b1c13e826904ce166c2e7810501aa066c07686d5011607d40308616833715142c0823f05060ed44bf819a84c305bc0b4823f0da9097614286c704ba097e01286da84bb05bc36a816902ba15141ad84870d9509360ba819e849303d415d424581da185a11dc4d1041908de07682b881cb0a1413e80b304d20dba025c04b016e0392115c0b7016a185a108c52f033d041e075812281ef091c10840bb81ee02ea07ac0f701e901de0838076820b041403b4131826201da0e0c1c100ed07be0f78076843f0a5403b412f825e01da02ec05d00ed01860308076816f02dc03b413f827e01da09cc13900ed04ee09d8076816b02d403b40eb81d601da074c0e900ed03b607680768433160c27b401f8b1e007a107c591003d08362ca801e840b083400f420388c6007a0fec4f1003d07de232801e83d713b400f41e189ca007a0edc343003d071e225801e836b155c00f41b38ab2007a070c26701c104f622e813c825b116c0964185854a06120d5c42906c1020e07e80828353005416f41a1849e083a0a3c41b028d066611982fe831f0a9413b418d8afa15ec1c9825a828709f42ba815d028505060a0807682eb07f400f40af91be1a32055c0af01560dba0b2c4170405054e00e8165057a02ac1f24143891e0f62088c1d90565028e0ef80a2821707dc00f410984b20daa00bc017117e04440a181ea802f099c37886d5002e007c084800f04fe21dc15f82bd016202b4523802b04be1d2411b849d05a20a841e8410988ae127408040e384ba099c47280770f2e15fc1c08393142e0f2c133827f0152042206ac10b00ed0146038828d00a20c74071809b061203520a3c1b309421d5209ac0910f060d5208ac3cb00ed044e0f080768207005438940f18dbe016206fc0f100ed034e0d483fc814f07640a58010811f103c471406f8026034c25e406b83b61232018c29d05f1005600a805a80370a7416a4015802a05e400d814905f208140c7401b80b600c400f801502f2257c27c8017014e09ba00ac9a30062005427c801b00d612c42bd8535080501ae018801f002a02541be8a8c8037007c00d801680a70fac2b4401b814e016a00bc0050da9005602980150036268c00b401b80a60054226801b0a8a094c0d08313072a01ac037401b802a014c00d81e5011e117449c806b0cf9023e226822b0d0e098c3b7401b89f2006c0d9857e80370054029845d0cfa01ac49c84c102f5005e22884570d0d005600d82c5011e130400b800d002a0bac2fb809900b5023e00d82c504b2014c226805f0a3607cc375401b84b2014c22684f908a206cc02f851b0e1a07cc00d86ea80a7023c02940cb82d21dfa047c4b10afe023c06583c900ee073c05889308197032c19a868701be073c09a806d00b5037e258857f011f023c16d40cb84b20dac02d408f82960a4c4c0401b89620cdc2098545003501ae13184210355017e12c811280a7014c02f856b00d609bc12981e5022a285c058805b054a21d4496406b80be05a402d8053054a13e413e82850162102a029c05302f6014c2bf805b0292070400680150176096c06f80cb0299017e02f805302f5017e49c825900b6045c41c81111259014e27c8371123e014c04784c1001a005c00a82eb05de13e448f8371091e0d7c3c2893880a713e448f8371091e1dea018c4f90062014c247837100be07f448f806b13fd023e0c5819880bf017c0a9406b89f20b0448f405f8062014c260817900d5014e018805302060d2412d405380a609840a4803100be023c0f2806b802e003400a82ed05d601ac12d408f80a6023c130895f028e081c106835900f6145c28d8343107610fa081c28f0af2071c297820d0369023e12488cc80a7014c0f288890206284c1f5826080a70634018805303ee1e3a029c031031a15ac029811502ea1564047417580a600c40c6800d002e005417582ed073e096a029c05302e9063602981fd02f205d63c3857880a706341b8817500a507a600b800d002a095c49c82eb0131014e029848f104a063626084bb0062285c0fe817902a7071c16a405386e2130401884f90896091412681fd0dc6247c00b800d002a0bbc175847500a607a42268939031a08bc0a941c78b26165429785090af1023e472892c807305e40f2891c806300c4272827a806312c42728031091a22f429885370a7e0b9a018c4e5096208ec28b820d043201ec0478339048e0d640e380310ab20aac01c82608063122c10684e5096208ec28b8247038e087c018857a843f014c3eb821e8063151452c84e5096208ec28b820d043201ec0478339048e0d6441881c7059a10fc18b80310fae0aac0728260847712c411d85790a5e164213dc4b106f509760e0811084b705e40f2878e8453000400f868d02d208a42488076845309ec0f084e510ee) (q (ReplayFast.packedGroup 6 0xa9403181008193053418a82050a1a0caa057c0f7008701d4011809d0086039c361814903660a9416e82510752090416080c9031e06b41398a42813b19d431982a502920272021c0750046003c02180af029e0db4088800f004602bc0a7836d07ce19320a7c11d05b502be22e82270752073c102864d041a126c4934043801e053c011800f08ba0b2414d82a5008600a203ac075015d03de18c800e815f003c07b80ae827b071c101820e81ef03dc01182c9001e07c431980d706da0c3c103867c822305240a5864d03d60834085864481ff0a341ba40f78046003c08e88df05b6073c050830e81b3081411d406382920a9416e81b302b60364138899700c60c5c06280f4813b0b741d4820504dd009e15282ee8047008c013801501fa003c0458023004e016c026803d004e016c35c88e50f0200840e080a901aa04140fa806101da189a013c0270436009c011800f013a0134149409d801e008c04580fd094e2a1c0ed80f104c60272013c00f004600f4322804d004d01161028210804f1ce401383c311b203f4022845103d21c22022c8d90089009e01080a101fa03dc2288027053e0dfc1bc83e301fe1baa07bc0a100890376173811100f501164ae8a031316037425286b90dd2011443b40dd92ba2ad44df85750ae206ec1e081a4815700841738111008201ec02e828d0449028624d8459156a06fa04ec01701ed01d60c5800e807b042c0da819e804f076c1ff40238046003c03a803d004d008e03a8633001e01d4011803d0d1a00541878459007e02c43c086750cfa0e940d9813d031a067c52683eb040a05d407a80a1006e027406e403d801e01d40118679007a0c940b38177077e280c1b780ab065107f61c9893883e3237c007403d878a00f20f4c1db1106097209ec10b019a1da427183050812075c21b40758046053c007406383660a2c03182ba802f01d400b402f83fa0a2a011c0230c66008c017800e81cf016c327402f80b608bc32740278d1a00540734023805e008c010800f027a040c1318027056104f601783670187022c007402f804600bc34681c10afe15f41c983810a6607c449c402f801e008c017845d02de058c1b3801501861c4a017c0210db607042bf82cf02ea0be2011c00f005e008c09e8a008047008400782430492008c1b386e70441008e1318023056208140ba81ef028e07a40f0838e844319e4110816702ee15d42b883c10ac601fa124c67d0487003c117c16f07e5082e173811105ca0352017c677001e00bc17986d883af1344148419b91a6081a0c9c1f707d5056e152814d0192265a07cc22f05a224c407c88aa82b3090c1b48017840a075a007c00f0e961e0c00b4153823a22da080c11d05b1005e007874b0326005a071c0d7013f02440cd83a8802f1924010800f0e9607d404f8101043e07bc0718a170d0e0e9c00b86bc813f027c05b860a8203041406a80ed05f9038e10f81ef142e0f6c0ef860b056e0184075815a80e3067c16d82050751003e18d86d5000a005432481010d0e0a5400786bd036609c414582a70f3a082c0cf829900e205640ba80c50491003e14a831b0daa038c00a8749046a1bc4168800f0f02054c43b429581c619240f2c1c10afa14d42bf8021002a0ac41a78386822b003c16882bd07ad040618d86d501c600543a48235000a1bc414a810105160b442688157025229942a385ee81c7038c343831b0daa001400a8649022a1af4138828b074a0e9c208820a822b239408a40e3802a1d2418d86d5000a040411c80e30d7a0a2c1d384d103ca248c27f41e582f2079450b411586361b5400281c1022a15fc29983930702285c0f8c17503e10c76241848109ad07e606f807703f20ada18dc649055e0c6a05ec10b01790c6e3248687063622fc0c286bc806305e40a4803086371924343800701c61af218bc17504dd0c56106820502990c2e268819703b50bfe10682b3033e05640e342fd80c2182a17ac45509aa078a177c2d9025e0ea416b429b85ae0b64120814a853306cc14d406380c60a6208ac57b0afa298c1c98115142d0b9e07582b485cb017403d42df8292008a162c20512810b0e1028072825b0e6c148830a81e7021403c81170d1a0a1c079812c858309c41ce42bf80c202dc06a408791ca1b0a005c00b135e021c1b242b98d1a1c4c39c874b009e193a03cc0790c9d0a862998389017e0bb203cc71308b21d2c22f868d08aa1ce4027c04f00f106f603081f50cf606be13c80ed056905ae13383cf0d85047e00a8713004f00540d78337068223a413182a10836051c0b58027059a06f402f811e837b00540de416b84c6106c00a847302d60b3408f81bd8db6193c00280210216008a0b5c01508e61a34131840908a206f436d811f802a1a340b584510572047c28b86c3044e210a0dec16b04c608bc0de411f823a145c0118359023e210215cc01509a21224377827a804f1ea401341af835e044a150c01508360a840ed80050db61c4c1b98738854300540a3825d0e2509de45f86c282e70a940c7814c828f005427c829d02e60a7c0a38277000a1b6a149c18b0d8509de149801506ae05cc14f8961090213e40a3874b07ee123c13b868d02d61ce44128372853f0b0c14e40ad815a19da0b9c29d091e0ee4416829f053a00041d780150db60a4c0a48172853f0a74019801501ae) (ReplayFast.packedGroup 6 0x7d4176404f800202b2021c1bd057e084406a80b50cf607740f1401184c6073c04f851a801f0044007804f00be010c060c0f10e2502be35686c700ed02ae0e381ad03b604b2021c15b028206fc0f680ab0d86099c13f80a9015e087c0898135008502ae01f819101560d9a057c1ad057e008c29a817c81571acc36f808984ce21dc4ae801d8f0200644c589b1003a0b1c03f85bb0181017e007821b0c6e193c0ad8141037e1004133827f015203b41dc81ef015e14d40a1404f8106003e008800f00be008402780010d5a1b1c36d807784ce0bda027c19101121b6c0c0804e80bf003c046404f81220104075807713a607ec0f5400f823a0044007804f0552042407e8a2302d6079c3b880530e71013e008800f007e039c511840b03a9003e08e82c9049606ec00780910269004602f81bf036206b40d1804f015607f400842198d5e01620fec6e900b102ae02a81f5015614d413c80bf0aa5068e10d81f50c8a048e0e381ad02160c240fe839e80eb18ec17b405f80be000436d8181011a00840ff840100e9017e02f848f03622084008405f824606c402f80fd14460042091c11d059206c412580910021003e10f800e81d303a4091415b838e07dc0ad40fb81f6068a104c0350af506ee0f6824b037607aa007c0df001d03ee0d681a101f506ee4e98208834711240d681a106120ec40d2415b834606ea09ac13502b62582045c08b01f9084e41084a3117e0c3a108c0df00ed002e370867c800b002c002420b86260012101c415000907f61508004809f013c002401180220ae20d4c1a90009050e0a18004830f061c00241ed83da0012063c0c7000907e61f6800483e30a0c00241eb880a00120f4c301000906660cc800483cb094c00241e387ea00120bfc17f0009077e11f80048127024c002419d833a001206dc0db0009076619a8004835706ac00241c380220c820a2c145000902fe05f800481c30044070415182a200120dfc443000906ee28e8004835b0c3400241a5890e00120d0c42900090436086800483230fec002418f834200120c6c1c30009062e1968004830726f4002417d922200120bdc75d000905de217800482e31284002416f926600120b3c80f0009056e1c8800482a712d4002414d82fa001209fc46d000904e617d8004826b0e0c002412f88620012064c433000902862098004813f08cc002408b88de0012034c4bb000900d62a28004806311c4002401188360012007c1f9025e0322002c0110062003c034813f006200442b0800f00d215bc00280350d8e12540b78a890f1209a403f40318062028401080350022001436d81c10116027a050c139006b00c408e8011000a022c01a856b014205340c18134829b00c408e808b07cd02860508034827f20b422e8423072e253a01ac031023a01a404580e7052e07c401a4069802204fc00280690cee00c4045814d0f7e0244010808c829b04fc050c0a1001d04fe045803100d2004400286db0382039c010809f83ea01d6115811e80d301a4018811d011601d41b1830e80eb00440348031023a022c002800f093620b41dc809e80d300c408e808b00d21a340e0857f03f201d2034c031023a022c1e980e6806b1b0c0e0811d0d8615fc0fc8068806300c44c280108063039c3c1800f027e117401a8149011602c40b7887505020a5c35c82650a521b0c20f848f006205ec201892c827f022c01a818511ca05241e98674806b04e401a80b10f02004400283328223239419940358272004400286c7001e1174058803502de098436d86cb0efe1ab4140852904d209ac0b8841f0b4a123c2f286d1060e0334438811108d104e60468010826f1494134826b0bba084c440410382061c42082c1910cb903b608280d501da018431e411f81aa04140308244822314cc2bd40c9827e01ec0ec82b68117003c04580c881f7135c18e80fb04460862064c00f00221f74073800f00221f74008800504c203240c280f7861e03d645f86c081e709dc34640c9801e005408f82070e25030e16d82b501d60d6205cc1cf05ad02be15a82b301be077c12b40a384f208da02ec1f50412017403080dd04e2197203ac38103f9010e10180a28047082c09c80dc80230044021802305b20324106820f047a11fa008c011008601d400a80c301f9020e05782c3029d0046011807505520a8c00880f280eb008c03a82a500b6010a03ac07505590196102823d00c901d602180230292020c00780750172067a03ac015038e01d451486c0817305d41028023008600540a48083041e079405c80f70a6a293415980f500260eb207bc57b14c60e12041c04300460b6c1d48205033e14bc0da818c80eb005451480828087008c0218117001e01d4361818b01ee008c1f8804281ef01d401180430552193a079c24b029d01d60218023022e010c011800f00ea03f409080f308a60fc2079c259029e0aa400884a701e501d60218023001e116403a8a0107e1029e11380f680eb044422c82a9140200460538011056604dc29d824d00e9044622c814f044e092c07bc073040a083426881e281e72a1c09040c985b20b5c09b821c815f054c0cf853b05fd01d605382b3056e09e407a40438046003c03a8043015e039c3618149054a0b740798755023e0322079ca2901e502be021800f015e0c6431940af808601d401180af0cea)))) (q (q (ReplayFast.packedGroup 6 0x1e0468005800e00bc00d800b000a001c0058026800b00140518712801700bc003802909f200c407b803100161abc0258674801723940054031806600241548455006100ce0a48352805300a401e86b8805300a445f830f11ca05240a783590186081429d819e805300a4002803300871acc004819709a208340ba820503321c441c7828f03e601ec37580a100d500ce02188e5013900a61648029001200cc0a7830f075203640cb404382920aa445080fc8063052405382dc804f02543614007801200c422b8027008e010c26a8007046213fc247800504121c4a003c009008613540d881e5000e09ea021c043009e06a43aa404f801200540b48457117e1b0c19883ef02e5010e0f280430ea9011e00480270062011c0278009008e135422b854b153e012e04b800a808f011c0b4827d00de1e0c036840a808f0014388804382920f9a013c02701cd00ce0e7814e804f00c431d80271446025c07540278c76016402180270e6e261408e8033048209441d480d1045a041a013c1cf013e0b5c1f3814f008e009a021c03103620ab405c864c806300c40178043055e1a0a021c0431446012c02888e5068e19d2028c1171446012c00288e5010e1b0a025c14900561a3408b82a90d861e040f380a900a5010e0f2814900860f4c346404389f2052400282c90122094405a83a8806704741648090806300c4019830e806f033c3464033802a00140604031805e05241f3830e805f001431f401b801206cc15281170a790016002809500120014015854b03ca06a422a84d5153e02c4472807d04fe24c401840118abe00d434e400f80d215ea002c005006e00440198738800b002401b8011001e02c400d875509aa0014346827b1262001a002c1170009006e0048037002200bc166813f04c60eac1ac851b028e006c0b840378022193a018c137139900160048149001e00c4154800480670524007810b036a0be41d0824d11d1001602a88c1000a01da017c00f040e098c09f87a905be0ebc474402782960b4c10040118f06003e008811d005e003c01980bd00ae1d54013808900121a3422a81250d8500ce0048011005e009c34680330eaa0cbc3618a110e7100ce0048011040e098c09f81470a2213440c2827a804f0024017854b0022047408b803105520154361804b0136099c2a9814d0339003e0048011018e003c013827b09a2047401b8042801f002400880c70d1a003c3aa811d065e0a5c361402f80220474164803301d6014405e80570606035c1ba80ff05f2072c102895700f600bc07a4057840e098c09f801706450146019819b00e9013e11882f4806f01941064033811200cc18780eb0946047416480370cea035c01882a900aa026c0c181d300e6208410282f8806f03ac01b8083019d00de075821300670b2406b82068023193c10a80ea801f04fc008400b82760352004c033006a003c424806300ae019c00480b1015a000413f80ab00a10026004807900ce003c03180570066082c00580ad02ae19f2004c07900ce003c0318057006600d40d681a1001202b400081ab00e202ec137838d040a057c01b807b009e0a3409c831e80f307940194067801e018c0198035109206b41388a110149018e02d8032801300d442482750012036c0d2838b0125013e0c482e902ed00ce00782870066018c02b804f00ce02b409083670f061bf4346807904720b4409481271292151c09985ef042e2992033c04f001e00cc02b8063050e04841b380ad010a01e437e868d0472058c168816d02c225244ae810f148e166c2e185cf0256019c0408964810b015c04280c8819f19e402c40c98cfa1b7c012408580ae06ac34186e90049013e007803300ae013c031c033001e045c06480cf00c60212067c0c90066003c08b89850d1a02c449880848193003c0198089854a040203ac30300df1be402c40338c7e01bc327803302420d9c03a86330c76009203ac0890c8901be037864e80e321240d681f701a501be3c1800f00660484038807504ca0a2c17f86ef007a081403783ac806700cc4c280e68067023431f80e70342047401980d701c6288c08d864c817f04e40c380c8817b05d410f82f88177071c0bc817505f2064c00f405184ca067c09e8175019d003e0078051012902ae01a8a62812b00d42be81d9007a096a044c0ef02450146007801500a20d9c00180ad002a0d9c00186cb002a0554133876d006a06b405f8151038205bc04a80df0679014600780510112021e01a857b0afa298c0434089802a00d407d8088814723940154089806a15f40ec825a80a30abc028408782a605e43754077813602ea028c05b001d00ae01a81c10af9003e0078783010d003e00780ed01460aac028821b004201dc01580f280ef02241b380f3060601da044c1db07c60a7412e405180a21c4c015c0ab06ce19f408686df005501460d0810906ce022437e86c30db6193c3468079047221dc0108051022a057424780dd0a6a0692044c10906ce022405e810d8d5e009205ec1a1035a02f4374802a811304241b3803f0cf2022433a40f780ee0c0c07b40778cf201dc33a4071823a071c03840ab821a02aa084c1db013e0972076c00f009e028e00780a301e6086413387970391028e075811d037a193c0218113028a028c0fc40eb823a035616480e2816b08b41a6405f8712) (q (ReplayFast.packedGroup 5 0xafc005c05f05d60e7a002c0050da20014007800b0cee000400980b1126200f40038005001219dc00980b1006a13e419786ad019a157c0ef83b90072028400881f902f60634178803b06220b841cc4013838200f4004803508aa13540f88580801f001400586770d8e097c000400b801600ac0028007016206c43c083328017001436386db00b2001400086db001e0024002800703621b1c22a854b0f0626c400c8021001602441828041058a1b42007c00500021b6c0c081b1000a001c004856109aa115408880210122089c49b81d10a0500060028001006a003c1b340018012001c00a80130046031413a8017000206cc022801b0d1a115c3da40238026009c00bc00500260d9c00080310e2600543c181ae8027001400a86db002600cc0028007018a0d9c00b80310d95005e0048005000e1b1c1b3854b0ac220844528783131600840e180910b0a0da41ee80e88027001436d8033002a004c0168028802b00141b38015004602a40218017005e011400d89310d1900be00280170086008c0548367000200c4081800506ce1e0c142815d005d005e02180230152011c00b801b0d86032c3464047800a010c0118367000200c4081800701521e043c180b70209010e00280230db600cc00380050f0607d4115402d800a0712011c00506ce0054002800700460d9c0168043008a006c1148102808b01340034043800a06e40114033800a07fa016c023005a009e00b80f30037006c0674017800a00041b38033000e005c0138247028e07a2019c0f1020500b600286db000a02bc0114027800e0024131809905aa042c1664023800a0d9c00a800506ce009c016802302fe00040198031800e027c0ac81e8804700141b380270046061c0188033820600141b38783005f0a1c04f827100ba095406e4023800e00b4013867b00021e0c017815d04fa099440883b9004500be002878306ce0ba41018287013e04bc022836900b900b60028367005a07d430b402d800a00c43654027800a0d9c00a81f5004e05740c388770cb9009e002802706ce027c016802f0062010c00283670cfa00c604f813f017d00be30082e90cba059c185820e805b0004014c007000a060435688e50042047a013c00506ce027c045824f0316009c0d3818e804f001c00481ed009200b40b281cc803700240b4845701f2055a003c0e70f06016c10d80070012152c31d80e708aa00944d880190016262c16385e3060d002e004898b058e17442e5895d01ca023c03f80e10166006a003c00500b6086c1b3863f000e027c131800b027e144410f81ef03c2095a00dc2e30231002e04f813f04c607a4098820506d1) (ReplayFast.packedGroup 3 0xc00381ef043e003411c894902c6252c08780150dfa1ce4523810b036a170c00f812b09a2235a006c95d0d1a19e434189390032262c4d8810b036a0394009815d03ea003419f4007800a001c0008011007e000c00e8015001e1ce200ac025002a075c374401d800a001c000800b00061a0c007c10b001d002e005878311ca011436140078042001a004c1950011006e0db8008802f0a240044015953e0022009c8a7000d004622a80088017002400380010a96257400584070e721ba4133801d10ed002e0038005004207b40008003021606d445381f5001e07bc10f800b001b01840a2800c801f001c0da88a703ea))) (q (ReplayFast.packedGroup 2 0x2405888e512fa002e13f81330a52006a004c007000a00040088157006e00140008011000e1d6c11a82d1021e08d40018045002e128c39c86c3021606d4004801f04da177a003c0050002004401f800b000e02c43c1849104fe1bf4346816d0a521bcc4a4894b00360c9a003c001000a004401f800b12ba) (q (ReplayFast.packedGroup 1 0xb2c168810f016223940054007800a00040048235000e00d400881c10af2123c1ef82ca80130794003c0050002004401f8003000e08d43ad82d1021e) (ReplayFast.packedGroup 0 0x7e000400880050006002411a800712fa))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h44 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1124 u94 94),(R Z2485 u128 128),Z3823⟩,⟨(R u7 Z339 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2729 101),Z3989⟩,⟨Z687,(R Z1762 u106 106),(R (R Z2883 u64 64) u184 184),Z4101⟩,⟨Z902,Z2057,(R (R Z3209 u94 94) u125 125),Z902⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1171 71),(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨(R u65 Z424 65),(R Z1393 u95 95),Z2767,(R Z4010 u48 48)⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),(R u57 Z2922 57),Z4121⟩,⟨Z948,(R Z2218 u108 108),Z3323,Z948⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z1210,Z2641,(R Z3949 u12 12)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1560,Z2793,Z4046⟩,⟨Z799,(R u101 Z1901 101),(R u121 Z2944 121),(R Z4149 u48 48)⟩,⟨Z1004,(R u42 Z2346 42),Z3470,Z1004⟩⟩,⟨⟨Z290,Z1232,Z2674,Z3969⟩,⟨(R Z596 u108 108),(R u37 (R u1 Z1666 1) 37),Z2832,(R Z4080 u36 36)⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),(R u26 Z866 26)⟩,⟨(R u93 Z1064 93),Z2409,Z3613,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1128 u94 94),(R u57 Z2490 57),Z3866⟩,⟨(R u7 Z343 7),(R (R Z1362 u28 28) u155 155),(R u101 Z2742 101),Z3994⟩,⟨(R Z703 u94 94),Z1799,Z2888,(R (R Z4106 u36 36) u43 43)⟩,⟨(R Z911 u90 90),(R u121 Z2106 121),(R (R Z3234 u64 64) u191 191),(R Z911 u90 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1184,Z2588,Z3930⟩,⟨Z440,Z1437,Z2773,Z4015⟩,⟨Z772,(R u37 Z1882 37),(R u57 Z2927 57),Z4128⟩,⟨Z961,Z2222,Z3352,Z961⟩⟩,⟨⟨Z181,Z1217,Z2645,(R Z3954 u12 12)⟩,⟨Z525,Z1606,Z2797,Z4066⟩,⟨Z803,(R u37 Z1913 37),(R u60 (R u57 Z3000 57) 60),Z4154⟩,⟨Z1017,Z2359,Z3488,Z1017⟩⟩,⟨⟨(R u7 Z306 7),(R u57 (R u26 Z1244 26) 57),Z2680,Z3974⟩,⟨Z626,(R u101 (R u65 Z1692 65) 101),Z2837,(R Z4087 u43 43)⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),(R u26 Z875 26)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2415,Z3665,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1141 7),(R u121 Z2516 121),Z3900⟩,⟨(R u71 Z368 71),(R (R Z1366 u28 28) u155 155),Z2754,Z4000⟩,⟨(R u7 Z714 7),Z1847,(R Z2906 u128 128),(R Z4110 u36 36)⟩,⟨Z922,(R u42 Z2126 42),(R (R (R Z3259 u95 95) u125 125) u128 128),Z922⟩⟩,⟨⟨(R u65 Z70 65),Z1195,Z2592,(R Z3939 u12 12)⟩,⟨(R u42 (R u26 Z459 26) 42),(R u93 Z1490 93),Z2781,Z4037⟩,⟨Z788,(R u101 Z1889 101),(R u121 Z2932 121),(R (R Z4140 u43 43) u48 48)⟩,⟨Z970,(R u101 Z2311 101),Z3385,Z970⟩⟩,⟨⟨Z185,Z1222,(R u60 Z2649 60),(R Z3959 u12 12)⟩,⟨Z538,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2806,(R Z4071 u43 43)⟩,⟨(R u1 Z821 1),(R u101 Z1936 101),(R u57 Z3012 57),Z4160⟩,⟨Z1021,Z2371,Z3501,Z1021⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u93 Z1274 93) 121),Z2689,Z3979⟩,⟨(R u93 Z635 93),Z1712,Z2847,Z4091⟩,⟨Z880,Z2011,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z880⟩,⟨Z1105,Z2430,Z3692,Z1105⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1158 71),(R u121 Z2529 121),Z3913⟩,⟨(R u1 Z389 1),(R Z1389 u95 95),Z2762,(R Z4005 u36 36)⟩,⟨(R u71 Z736 71),Z1867,(R Z2910 u128 128),(R Z4117 u43 43)⟩,⟨(R Z940 u3 3),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3317,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1200,(R Z2616 u179 179),(R Z3945 u12 12)⟩,⟨(R (R Z490 u90 90) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2788,(R Z4042 u43 43)⟩,⟨Z795,(R u101 Z1895 101),(R u121 Z2937 121),(R Z4145 u43 43)⟩,⟨(R (R Z994 u28 28) u148 148),Z2329,Z3424,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z247,Z1226,(R u60 Z2658 60),Z3965⟩,⟨Z580,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2815,Z4075⟩,⟨(R u65 Z851 65),(R u101 Z1940 101),(R u121 Z3038 121),Z4167⟩,⟨(R u93 Z1051 93),(R Z2380 u106 106),Z3525,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 (R u93 Z1280 93) 121),(R Z2698 u124 124),Z3985⟩,⟨Z665,Z1751,Z2859,Z4095⟩,⟨Z887,Z2051,(R (R Z3205 u125 125) u128 128),Z887⟩,⟨Z1112,Z2476,Z3757,Z1112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1125,(R (R Z2486 u108 108) u128 128),Z3824⟩,⟨(R u7 Z340 7),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2732 101),(R Z3991 u43 43)⟩,⟨(R Z699 u94 94),(R Z1763 u106 106),(R (R Z2884 u64 64) u184 184),Z4102⟩,⟨Z903,Z2060,Z3211,Z903⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1174 71),(R (R Z2567 u58 58) u178 178),(R Z3924 u43 43)⟩,⟨(R u65 Z427 65),Z1425,Z2768,Z4011⟩,⟨(R Z754 u95 95),(R u37 Z1874 37),(R u57 Z2923 57),Z4123⟩,⟨Z950,(R Z2219 u108 108),Z3325,Z950⟩⟩,⟨⟨Z178,Z1212,Z2642,(R Z3950 u12 12)⟩,⟨Z520,Z1562,Z2794,Z4048⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u125 125),(R Z4151 u48 48)⟩,⟨Z1005,(R u42 Z2348 42),Z3471,Z1005⟩⟩,⟨⟨Z293,Z1233,Z2676,Z3970⟩,⟨(R Z597 u108 108),(R u37 (R u1 Z1672 1) 37),Z2833,Z4082⟩,⟨Z868,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z868⟩,⟨(R u93 Z1067 93),Z2411,Z3645,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1135 7),(R u57 Z2493 57),Z3868⟩,⟨(R u71 Z362 71),(R (R Z1363 u28 28) u155 155),(R u101 Z2745 101),Z3995⟩,⟨(R Z704 u94 94),Z1813,Z2889,(R (R Z4107 u36 36) u48 48)⟩,⟨(R Z915 u90 90),(R u121 Z2109 121),(R (R Z3235 u64 64) u191 191),(R Z915 u90 90)⟩⟩,⟨⟨(R u65 Z67 65),Z1187,Z2589,Z3932⟩,⟨(R u26 Z446 26),(R (R Z1442 u90 90) u124 124),Z2776,Z4016⟩,⟨(R (R Z780 u12 12) u48 48),(R u37 Z1883 37),(R u57 Z2928 57),Z4129⟩,⟨Z964,(R u37 Z2278 37),Z3353,Z964⟩⟩,⟨⟨Z182,Z1219,Z2646,(R Z3955 u12 12)⟩,⟨Z526,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2798,(R Z4067 u36 36)⟩,⟨Z804,(R u101 Z1932 101),(R u60 (R u57 Z3001 57) 60),Z4156⟩,⟨Z1018,Z2365,Z3491,Z1018⟩⟩,⟨⟨(R u7 Z315 7),(R u57 (R u26 Z1245 26) 57),Z2683,Z3975⟩,⟨(R u93 Z628 93),(R u101 (R u65 Z1698 65) 101),Z2839,(R Z4088 u43 43)⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),Z3158,Z877⟩,⟨(R (R Z1098 u30 30) u150 150),Z2418,Z3668,(R (R Z1098 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1146 7),(R u121 Z2519 121),Z3902⟩,⟨(R u71 Z370 71),Z1369,Z2755,Z4002⟩,⟨(R u7 Z722 7),Z1848,(R Z2907 u128 128),(R Z4112 u36 36)⟩,⟨Z926,(R u44 (R u42 Z2130 42) 44),(R (R (R Z3260 u95 95) u125 125) u128 128),Z926⟩⟩,⟨⟨(R u65 Z71 65),Z1196,Z2593,(R Z3940 u12 12)⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2783,(R Z4038 u36 36)⟩,⟨Z790,(R u101 Z1890 101),(R u121 Z2933 121),(R Z4141 u43 43)⟩,⟨Z971,(R u101 Z2317 101),Z3386,Z971⟩⟩,⟨⟨Z186,Z1223,Z2651,Z3960⟩,⟨Z541,Z1649,Z2808,(R Z4072 u48 48)⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R u57 Z3014 57),Z4161⟩,⟨Z1022,Z2375,Z3505,Z1022⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1276 121),Z2692,Z3980⟩,⟨(R u93 Z644 93),(R u42 Z1729 42),Z2850,Z4092⟩,⟨(R u26 Z881 26),(R (R Z2033 u36 36) u48 48),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u26 Z881 26)⟩,⟨Z1106,Z2432,Z3752,Z1106⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1161 71),Z2541,Z3914⟩,⟨(R u65 Z415 65),(R Z1390 u95 95),Z2764,Z4006⟩,⟨(R u71 Z740 71),(R Z1868 u108 108),(R Z2911 u128 128),(R Z4118 u48 48)⟩,⟨(R Z943 u3 3),Z2213,Z3319,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1202,(R Z2618 u179 179),(R Z3946 u12 12)⟩,⟨(R (R Z491 u90 90) u106 106),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2790,(R Z4043 u48 48)⟩,⟨Z796,(R u101 Z1896 101),(R u121 Z2938 121),(R Z4146 u43 43)⟩,⟨(R (R Z995 u28 28) u148 148),(R u42 Z2335 42),Z3425,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z285,Z1227,Z2660,Z3966⟩,⟨Z593,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2824,Z4077⟩,⟨Z859,(R u101 Z1941 101),(R u121 Z3039 121),Z859⟩,⟨Z1053,(R Z2381 u106 106),Z3545,Z1053⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2700,Z3986⟩,⟨Z680,Z1754,Z2863,Z4096⟩,⟨Z891,Z2054,(R (R (R Z3206 u94 94) u125 125) u128 128),Z891⟩,⟨Z1118,(R (R Z2482 u108 108) u128 128),Z3811,Z1118⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1126 u94 94),(R (R Z2487 u108 108) u128 128),Z3825⟩,⟨(R u7 Z341 7),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2736 101),(R Z3992 u48 48)⟩,⟨(R Z701 u94 94),Z1765,(R (R Z2885 u64 64) u184 184),(R Z4103 u36 36)⟩,⟨Z906,Z2064,(R (R Z3232 u64 64) u191 191),Z906⟩⟩,⟨⟨(R u65 Z64 65),(R Z1177 u95 95),Z2584,(R Z3926 u48 48)⟩,⟨(R u65 Z431 65),Z1426,Z2770,Z4012⟩,⟨Z758,(R u37 Z1879 37),(R u57 Z2925 57),Z4124⟩,⟨Z952,(R Z2220 u108 108),Z3327,Z952⟩⟩,⟨⟨Z179,Z1213,Z2643,(R (R Z3952 u12 12) u43 43)⟩,⟨Z522,Z1563,Z2795,Z4049⟩,⟨Z801,(R u37 Z1908 37),(R u121 Z2977 121),(R Z4152 u48 48)⟩,⟨Z1007,Z2349,Z3472,Z1007⟩⟩,⟨⟨(R Z296 u69 69),Z1235,Z2677,(R Z3972 u43 43)⟩,⟨(R Z598 u108 108),(R u37 (R u1 Z1677 1) 37),Z2834,Z4083⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),(R u26 Z869 26)⟩,⟨(R Z1072 u69 69),Z2412,Z3651,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1137 7),(R u57 Z2497 57),(R Z3896 u12 12)⟩,⟨(R u71 Z363 71),(R (R Z1364 u28 28) u155 155),(R Z2748 u125 125),Z3997⟩,⟨(R u7 Z710 7),Z1817,Z2895,(R Z4108 u36 36)⟩,⟨Z917,(R Z2112 u106 106),(R (R Z3236 u64 64) u191 191),Z917⟩⟩,⟨⟨(R u65 Z68 65),Z1191,Z2590,Z3936⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R Z1444 u90 90) u124 124),Z2778,Z4035⟩,⟨Z785,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4130⟩,⟨Z966,(R Z2299 u173 173),Z3382,Z966⟩⟩,⟨⟨Z183,Z1220,Z2647,(R Z3956 u12 12)⟩,⟨Z529,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2799,Z4068⟩,⟨Z811,(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60),Z4157⟩,⟨Z1019,Z2369,Z3495,Z1019⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1250 57),Z2685,Z3976⟩,⟨(R u93 Z631 93),(R u101 (R u65 Z1703 65) 101),Z2841,(R Z4089 u48 48)⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1999 71) 101),Z3166,(R u26 Z878 26)⟩,⟨(R (R Z1102 u30 30) u150 150),Z2420,Z3670,(R (R Z1102 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1148 7),(R u121 Z2523 121),Z3906⟩,⟨Z386,Z1381,Z2758,Z4003⟩,⟨(R u7 Z723 7),(R Z1865 u108 108),Z2908,(R Z4113 u36 36)⟩,⟨Z935,(R u44 (R u42 Z2132 42) 44),(R (R (R Z3261 u95 95) u125 125) u128 128),Z935⟩⟩,⟨⟨Z87,Z1197,Z2594,(R Z3941 u12 12)⟩,⟨Z467,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2784,Z4039⟩,⟨Z791,(R u101 Z1891 101),(R u121 Z2934 121),(R Z4142 u43 43)⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z2320 101),Z3388,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z187,Z1224,(R u60 Z2652 60),Z3961⟩,⟨Z545,(R (R Z1653 u94 94) u95 95),Z2811,Z4073⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R u121 Z3036 121),Z4163⟩,⟨Z1023,(R Z2376 u106 106),Z3506,Z1023⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),(R Z2694 u124 124),Z3982⟩,⟨(R Z647 u69 69),(R u42 Z1732 42),Z2855,Z4093⟩,⟨(R u26 Z882 26),Z2048,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u26 Z882 26)⟩,⟨Z1108,Z2463,Z3754,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1165 71),(R (R Z2562 u58 58) u178 178),(R Z3916 u36 36)⟩,⟨(R u65 Z418 65),Z1391,Z2765,Z4007⟩,⟨(R u71 Z742 71),(R Z1869 u108 108),(R u57 Z2919 57),(R Z4119 u48 48)⟩,⟨Z945,Z2216,Z3321,Z945⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1205,(R Z2619 u179 179),(R Z3947 u12 12)⟩,⟨Z493,Z1558,Z2791,Z4044⟩,⟨Z797,(R u101 Z1898 101),(R u121 Z2942 121),(R Z4147 u48 48)⟩,⟨(R (R Z996 u28 28) u148 148),(R u42 Z2336 42),Z3427,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z287,Z1228,(R u60 Z2662 60),Z3967⟩,⟨(R Z594 u108 108),(R (R Z1657 u95 95) u128 128),Z2829,Z4078⟩,⟨Z864,Z1957,(R u121 Z3040 121),Z864⟩,⟨(R u93 Z1054 93),Z2382,Z3548,(R u93 Z1054 93)⟩⟩,⟨⟨Z334,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2703 37),(R Z3987 u36 36)⟩,⟨Z682,Z1757,(R (R Z2880 u64 64) u184 184),Z4099⟩,⟨Z894,Z2055,(R (R (R Z3207 u94 94) u125 125) u128 128),Z894⟩,⟨Z1121,(R Z2483 u108 108),Z3816,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1127 u94 94),Z2488,Z3854⟩,⟨(R u7 Z342 7),Z1341,(R u101 Z2738 101),Z3993⟩,⟨(R Z702 u94 94),(R (R (R Z1787 u3 3) u36 36) u43 43),Z2886,(R Z4104 u36 36)⟩,⟨Z909,(R u121 Z2102 121),(R (R Z3233 u64 64) u191 191),Z909⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2586,Z3928⟩,⟨Z436,Z1428,Z2771,Z4013⟩,⟨Z761,(R u37 Z1880 37),(R u57 Z2926 57),Z4125⟩,⟨Z958,(R Z2221 u108 108),Z3328,Z958⟩⟩,⟨⟨Z180,Z1215,Z2644,(R (R Z3953 u12 12) u48 48)⟩,⟨Z523,(R Z1579 u29 29),Z2796,Z4065⟩,⟨Z802,(R u37 Z1910 37),Z2999,Z4153⟩,⟨Z1015,Z2358,Z3475,Z1015⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u26 Z1239 26) 57),Z2679,(R Z3973 u48 48)⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),Z2836,Z4084⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),(R u26 Z873 26)⟩,⟨Z1076,Z2414,Z3663,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1139 7),(R u57 Z2503 57),Z3898⟩,⟨(R u71 Z366 71),(R (R Z1365 u28 28) u155 155),Z2753,Z3998⟩,⟨(R u7 Z713 7),Z1845,Z2897,(R Z4109 u36 36)⟩,⟨Z919,(R u42 Z2124 42),(R (R Z3258 u125 125) u128 128),Z919⟩⟩,⟨⟨(R u65 Z69 65),Z1193,Z2591,Z3938⟩,⟨(R u26 Z457 26),(R (R Z1446 u90 90) u124 124),Z2780,Z4036⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),Z4131⟩,⟨Z969,(R u101 Z2304 101),Z3384,Z969⟩⟩,⟨⟨Z184,Z1221,Z2648,(R Z3958 u12 12)⟩,⟨Z535,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2802,Z4069⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),(R u57 Z3010 57),Z4158⟩,⟨Z1020,Z2370,Z3500,Z1020⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z1251 57),Z2686,Z3978⟩,⟨Z632,(R u101 (R u65 Z1704 65) 101),Z2843,(R Z4090 u48 48)⟩,⟨(R u26 Z879 26),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u26 Z879 26)⟩,⟨Z1103,Z2427,Z3691,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1149 7),(R u121 Z2525 121),Z3910⟩,⟨Z387,(R Z1388 u95 95),Z2760,Z4004⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),(R Z2909 u128 128),(R Z4116 u43 43)⟩,⟨(R Z938 u3 3),(R u42 Z2135 42),(R (R Z3263 u95 95) u125 125),(R Z938 u3 3)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1199,(R Z2615 u179 179),(R Z3943 u12 12)⟩,⟨Z477,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2786,Z4040⟩,⟨Z794,(R u101 Z1892 101),(R u121 Z2936 121),(R Z4143 u43 43)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2325 u125 125),Z3390,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z190,Z1225,(R u60 Z2656 60),Z3963⟩,⟨Z578,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2813,Z4074⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),(R u121 Z3037 121),Z4164⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z2378 u106 106),Z3519,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u71 Z331 71),(R u121 (R u93 Z1279 93) 121),(R Z2697 u124 124),Z3984⟩,⟨Z652,Z1750,Z2856,Z4094⟩,⟨(R u26 Z884 26),Z2050,Z3201,(R u26 Z884 26)⟩,⟨Z1109,Z2465,Z3756,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1167 71),(R (R Z2563 u58 58) u178 178),Z3919⟩,⟨(R u65 Z421 65),(R Z1392 u95 95),Z2766,(R Z4009 u43 43)⟩,⟨(R u71 Z746 71),(R Z1870 u108 108),(R u57 Z2920 57),Z4120⟩,⟨Z947,(R Z2217 u108 108),Z3322,Z947⟩⟩,⟨⟨Z141,Z1209,Z2639,(R (R Z3948 u12 12) u36 36)⟩,⟨Z505,Z1559,Z2792,Z4045⟩,⟨Z798,(R u101 Z1899 101),(R u121 Z2943 121),(R Z4148 u48 48)⟩,⟨Z1003,Z2339,Z3469,Z1003⟩⟩,⟨⟨Z288,Z1231,(R u60 Z2665 60),(R Z3968 u36 36)⟩,⟨(R Z595 u108 108),(R (R Z1658 u94 94) u128 128),Z2830,(R Z4079 u36 36)⟩,⟨Z865,Z1958,(R u121 Z3041 121),Z865⟩,⟨(R u93 Z1058 93),(R (R Z2404 u43 43) u48 48),Z3610,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2710 37),Z3988⟩,⟨Z685,(R Z1760 u106 106),(R (R Z2881 u64 64) u184 184),Z4100⟩,⟨Z897,Z2056,(R (R (R Z3208 u94 94) u125 125) u128 128),Z897⟩,⟨(R Z1123 u94 94),(R (R Z2484 u108 108) u128 128),Z3820,(R Z1123 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
