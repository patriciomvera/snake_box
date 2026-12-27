import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047060606) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 1646665) (lf 9224444023324234498218)) (node (node (lf 918820095555379332) (lf 125359358771296) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390292645) (lf 114912724066449) (lf 7986798647)) (node (lf 100615985504407) (lf 1499191) (lf 16846119067) (lf 3326223)) (node (lf 10805829783) (lf 12819292335) (lf 486445941139210276) (lf 1597575))) (node (node (node (lf 2483101701) (lf 12214460470) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 8560262142083443769480) (lf 8523735143)) (node (lf 1187857) (lf 4228243495) (lf 1769682) (lf 17114816731)) (node (lf 396334361072533512) (lf 9076653869361651925142) (lf 69825364451415) (lf 3260715)) (node (lf 18143888220177) (lf 35738154827808) (lf 4353927054535982596134) (lf 13087473688))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 1925339) (lf 60480119504944)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 120407060603027) (lf 833265998702641304) (lf 53332690051105) (lf 3342663)) (node (lf 106113677910169) (lf 565315) (lf 57731273498665) (lf 13892812828))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 778319) (lf 2056419)) (node (lf 1237015) (lf 3691405331) (lf 15101272279) (lf 3252619)) (node (lf 10738704538) (lf 69823350956079) (lf 6913040483) (lf 3342687)) (node (lf 3615787041520735256611) (lf 15369576645) (lf 7047028777) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 1597620) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 44535120437257) (lf 7315742821)) (node (node (lf 647215) (lf 139653278580836) (lf 647215) (lf 647215)) (lf 130303739076749) (lf 1728595) (lf 17114783927)) (node (lf 118209782210711) (lf 34638307581975) (lf 6241869853) (lf 3227927)) (node (lf 12819095707) (lf 17114325151) (lf 1062977070778040516) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 745551) (lf 69826438291503)) (node (lf 3288604689) (lf 12819243183) (lf 1761367) (lf 7315628093)) (node (lf 119309428072601) (lf 106115288719541) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 53328528777233) (lf 141300197744817) (lf 128108608413863) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 1597519) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 6241787981) (lf 974899)) (node (lf 5570207763) (lf 11215908654132681310224) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 981871590655615122) (lf 12013887643) (lf 436900846807679008) (lf 3260747)) (node (lf 106113677893785) (lf 1614019) (lf 7047274569) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 14362001487) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 1827023) (lf 1859763)) (node (lf 30238650343447) (lf 12148170899) (lf 119311441666201) (lf 3326211)) (node (lf 1302559) (lf 11732417495893667069982) (lf 6913024035) (lf 3342703)) (node (lf 11476983971) (lf 125907840311429) (lf 128108474212521) (lf 1474732)))) (node (node (node (node (lf 1204359) (lf 14362771542) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 3837319128084159971336) (lf 7315693645)) (node (lf 1433745) (lf 1062946280693907596) (lf 1761491) (lf 1144050110474928310)) (node (lf 7896026205551422750854) (lf 531454995955236886) (lf 6241755165) (lf 3277089)) (node (lf 14966841503) (lf 1581121) (lf 1062977070777794724) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 1695949) (lf 140203773452463)) (node (lf 11879456909) (lf 16040452267) (lf 52232641372183) (lf 7248511036)) (node (lf 972878684850667656) (lf 106115288719513) (lf 140202699612375) (lf 3350935)) (node (lf 53330676293657) (lf 141300197695649) (lf 8781695141208057757862) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372936) (lf 7315496973) (lf 811091)) (node (lf 10403111059) (lf 106114751766697) (lf 53332287348761) (lf 141304358772929)) (node (lf 33537319477269) (lf 137451705548954) (lf 141302345441441) (lf 3342673)) (node (lf 123708011454621) (lf 1613893) (lf 7047258185) (lf 100066832859176))) (node (node (node (lf 1207006482650996740) (lf 15301640271) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 129204361732267) (lf 5436448841) (lf 1040503)) (node (lf 47832446984211) (lf 1466531) (lf 123709622395033) (lf 3227913)) (node (lf 2080595991) (lf 12953575599) (lf 15772475619) (lf 10201653272)) (node (lf 55528088969251) (lf 56630687899719) (lf 128108407095464) (lf 1597612)))) (node (node (node (node (lf 1597603) (lf 17047126142) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 128107668906181) (lf 130307833036972)) (node (lf 1433759) (lf 3288719403) (lf 14430134419) (lf 1007707)) (node (lf 18143619768329) (lf 105015642841255) (lf 69825498701915) (lf 3211559)) (node (lf 53328528793629) (lf 35738221944865) (lf 61029808365639) (lf 12080840728))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 1794255) (lf 7449976881)) (node (lf 14026940553) (lf 1450033) (lf 4353854988144777674774) (lf 69826438225983)) (node (lf 87421711769747) (lf 101716973658265) (lf 9371954918371161129118) (lf 3162439)) (node (lf 87046201075363972919820304) (lf 1153027620231053472) (lf 1908841) (lf 105563585773596))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 1062963875027648652) (lf 2056439)) (node (lf 15944596496403) (lf 797232803100295312) (lf 6510288969) (lf 3162371)) (node (lf 3394471143134332141588) (lf 1564735) (lf 1153045214564843680) (lf 3211615)) (node (lf 123708011454609) (lf 11953832472922519257092) (lf 57731139051561) (lf 109962437656616))) (node (node (node (lf 112711552868493) (lf 17046683727) (lf 112711552868493) (lf 112711552868493)) (lf 129204361715875) (lf 5436416017) (lf 8523800679)) (node (lf 10256777044239291965458) (lf 12349513906) (lf 8255168603) (lf 3162383)) (node (lf 6375596055) (lf 106115691372703) (lf 59930162274341) (lf 1474695)) (node (lf 95119098552483) (lf 127008023060679) (lf 4501501009324950700074) (lf 14362706006))))) (node (node (node (node (node (lf 548869) (lf 12215287862) (lf 548869) (lf 548869)) (lf 125906229436579) (lf 44535120453701) (lf 1941613)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119232770189) (lf 123709085524113) (lf 7986667575)) (node (lf 118209782161559) (lf 34638307680295) (lf 1126021967331868826) (lf 3227925)) (node (lf 12819112095) (lf 12819292319) (lf 130307497681093) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 13893025846) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 8560262142083443753096) (lf 7449927727)) (node (lf 2214731785) (lf 7449468967) (lf 14497235140) (lf 2089211)) (node (lf 88520954929289) (lf 9076626847213796245654) (lf 69825364418591) (lf 3178801)) (node (lf 35736342732825) (lf 106115691389105) (lf 4353900032388126785574) (lf 109961363914776))) (node (node (node (lf 22541129293829) (lf 13422362691) (lf 22541129293829) (lf 22541129293829)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 59380607877168)) (node (lf 1204243) (lf 4362477609) (lf 9076798002144061571222) (lf 572022031244836926)) (node (lf 14698127515) (lf 864792845495894168) (lf 53332555735073) (lf 3162443)) (node (lf 123705863954585) (lf 581699) (lf 860263) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 909391) (lf 2056403)) (node (lf 17044108140563) (lf 12282405043) (lf 14564384969) (lf 3260675)) (node (lf 87971467575436) (lf 69823350956063) (lf 7181475939) (lf 3211631)) (node (lf 11208532131) (lf 13490495621) (lf 128108608659657) (lf 125355600674856)))) (node (node (node (node (lf 1204357) (lf 13423247432) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 3837319128084159971396) (lf 893029)) (node (node (lf 1216014783430770704) (lf 139653412798566) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 792728653582860428) (lf 6107619411) (lf 16577781975)) (node (lf 6715326495144419672198) (lf 279253416822489110) (lf 6510321741) (lf 3277079)) (node (lf 14966579355) (lf 140200551833775) (lf 1062977070778040484) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 10846928735012546469922) (lf 876623) (lf 110621361574202983892762670)) (node (lf 5436088337) (lf 16040468655) (lf 48934106488855) (lf 8188166236)) (node (lf 828750302635278472) (lf 101717107974313) (lf 140202833862875) (lf 3244351)) (node (lf 53330676293661) (lf 141300197744801) (lf 131407143526599) (lf 125354526933016))) (node (node (node (lf 22541666230281) (lf 1695939) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 7315529805) (lf 1007715)) (node (lf 3422740499) (lf 97318524526761) (lf 1777753) (lf 9445881521099197104318)) (node (lf 1286173) (lf 104465551409306) (lf 436899747296051232) (lf 3293515)) (node (lf 123705863938201) (lf 1630403) (lf 7047274537) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 14362992726) (lf 110512261243017) (lf 110512261243017)) (lf 163830319898658) (lf 1958095) (lf 1728691)) (node (lf 47830836387863) (lf 1499315) (lf 15101272265) (lf 3350935)) (node (lf 2214846487) (lf 11732696719620923834398) (lf 15504023779) (lf 3252619)) (node (lf 12013887651) (lf 15369543813) (lf 128108541542600) (lf 12215222326)))) (node (node (node (node (lf 1335431) (lf 15033860192) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 3837319128084159954952) (lf 130307900350637)) (node (lf 1695889) (lf 1062944631225090188) (lf 1794259) (lf 2056315)) (node (lf 1253401) (lf 531458844581478422) (lf 12839366271999406604316) (lf 3178789)) (node (lf 1318945) (lf 35738356260913) (lf 1892455) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 1679555) (lf 1076488969238724782)) (node (lf 14026940557) (lf 12819226791) (lf 4353854988144777773126) (lf 2089087)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 140202699612319) (lf 3178821)) (node (lf 53330676293649) (lf 869299194036617376) (lf 9076843046387410583718) (lf 11544002588))) (node (node (node (lf 9740061028098951421956) (lf 15301640259) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277356552) (lf 15906480325) (lf 811059)) (node (lf 12013756563) (lf 97318390276241) (lf 5973401673) (lf 17249059040)) (node (lf 51129505521685) (lf 137450900242586) (lf 1153045214564909264) (lf 3227987)) (node (lf 106113677861009) (lf 55530505183301) (lf 7047258153) (lf 105564391079976))) (node (node (node (lf 95117487743109) (lf 15302516836) (lf 95117487743109) (lf 95117487743109)) (lf 11611234467) (lf 6510223437) (lf 974951)) (node (lf 47832447049751) (lf 1466515) (lf 1008925627905540248) (lf 3326217)) (node (lf 4228112411) (lf 12953575583) (lf 15504007331) (lf 10470088732)) (node (lf 55528088969221) (lf 12027664488512367419458) (lf 1925227) (lf 13423181896)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 7969930299079227113608) (lf 1957999)) (node (lf 1695903) (lf 3288719399) (lf 14698569875) (lf 8523833451)) (node (lf 396334361072549908) (lf 105015642742935) (lf 69825498701911) (lf 3227943)) (node (lf 35736342749209) (lf 35738289143856) (lf 56631493189671) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 123158187999296) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 1925327) (lf 7315529777)) (node (lf 11879587985) (lf 35737416622121) (lf 122610110881943) (lf 572024230805094494)) (node (lf 10671595675) (lf 106115288604825) (lf 1843297) (lf 3211591)) (node (lf 88521357631641) (lf 9445602264933327044768) (lf 7047274597) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 97318121808009) (lf 1695823) (lf 2023651)) (node (lf 15944596496389) (lf 864788446912512144) (lf 53332287234073) (lf 3187075)) (node (lf 3394471143134332141580) (lf 35738356211759) (lf 9445746397715736690848) (lf 3244383)) (node (lf 8265006124671624741008) (lf 11953940561512599404548) (lf 860233) (lf 11274936360))) (node (node (node (lf 95118293049477) (lf 17047347326) (lf 95118293049477) (lf 95118293049477)) (lf 15772016811) (lf 6510223377) (lf 8523800663)) (node (lf 87421443301523) (lf 101167217918116) (lf 4501428942933745877018) (lf 3211535)) (node (lf 6375858207) (lf 140200686117047) (lf 486445941139456068) (lf 12214919222)) (node (lf 99517145063587) (lf 7896134315035445444742) (lf 16040943843) (lf 15033794656))))) (node (node (node (node (node (lf 548883) (lf 12886376512) (lf 548883) (lf 548883)) (lf 99517413531813) (lf 40136939708425) (lf 7315742821)) (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 130303739125925) (lf 1008921229322191048) (lf 17114783975)) (node (lf 100615985488019) (lf 34638307680279) (lf 6510321755) (lf 3277077)) (node (lf 14966595743) (lf 17114325175) (lf 130307766132933) (lf 1105999))) (node (node (node (lf 1409392645) (lf 117659958689846) (lf 1409392645) (lf 1409392645)) (lf 56628540153895) (lf 647245) (lf 8523735087)) (node (lf 3288473609) (lf 7449600047) (lf 1720516) (lf 2056427)) (node (lf 119307817394327) (lf 9076653869361651826838) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 53328528777241) (lf 106115691389089) (lf 4353927054535982366758) (lf 10201194520))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 1679437) (lf 1007735)) (node (lf 1543675923) (lf 3288670225) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 10671579283) (lf 864792845361676440) (lf 436900847076180048) (lf 3195211)) (node (lf 123708011454623) (lf 680003) (lf 7047274569) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 1712335) (lf 2056371)) (node (lf 30238247673875) (lf 1482931) (lf 14564384921) (lf 3285391)) (node (lf 10537353356) (lf 69823216672815) (lf 6778806307) (lf 3285391)) (node (lf 11476967587) (lf 15369609413) (lf 128108608659625) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 1474639) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 3246987285079943315464) (lf 7315693645)) (node (lf 1187975) (lf 1062946280693907620) (lf 5839151123) (lf 16577781943)) (node (lf 7895918115861830975622) (lf 531458844581576742) (lf 53332555702301) (lf 3326231)) (node (lf 12819095703) (lf 140200551833759) (lf 1044961022799544484) (lf 15301927012))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253730) (lf 745539) (lf 140203773485287)) (node (lf 5436219409) (lf 11745452199) (lf 52232641470535) (lf 8188166204)) (node (lf 972865490711134344) (lf 101717107974297) (lf 140202833862871) (lf 3277119)) (node (lf 35736342700049) (lf 106115288670369) (lf 9076870068535266394310) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 14362001475) (lf 40133852274697) (lf 40133852274697)) (lf 468400752277372964) (lf 6241755205) (lf 1007699)) (node (lf 5570224147) (lf 106114751783085) (lf 53332287348809) (lf 9445881518900173848766)) (node (lf 33537319477275) (lf 137451705614506) (lf 123710025179297) (lf 3342667)) (node (lf 106113677893777) (lf 1728707) (lf 57731273269289) (lf 11544100904))) (node (node (node (lf 7379382255801213173892) (lf 15033172047) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 1712209) (lf 1126035161941164210)) (node (lf 47832447000599) (lf 12282388643) (lf 15101272217) (lf 3178761)) (node (lf 4228128799) (lf 11732696719070564040734) (lf 15772459235) (lf 3187075)) (node (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 128108541542568) (lf 12886310976)))) (node (node (node (node (lf 1335443) (lf 15302295652) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 128107668906183) (lf 130307497500845)) (node (lf 1302663) (lf 1062946280693858444) (lf 1728659) (lf 1040507)) (node (lf 18143619768341) (lf 105015777091735) (lf 1826911) (lf 3227941)) (node (lf 18144022470681) (lf 35738356260897) (lf 61029942616135) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 12885549120) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1794253) (lf 1144045712696787118)) (node (lf 10805715081) (lf 16040452263) (lf 4353854988144777773078) (lf 69827243663455)) (node (lf 972878685320454280) (lf 106115288703145) (lf 140202699579551) (lf 3195205)) (node (lf 87045020344130017658339344) (lf 1153027620231119024) (lf 9076870068535266164902) (lf 12080873500))) (node (node (node (lf 9740205143287027277828) (lf 15302418532) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 97318121824421) (lf 13758931085) (lf 679987)) (node (lf 14161240211) (lf 106114751766673) (lf 48934106505241) (lf 17249059008)) (node (lf 51131384602653) (lf 4362575901) (lf 1013431976446263456) (lf 3277139)) (node (lf 123705863905425) (lf 42336097181701) (lf 7047258185) (lf 11274838056))) (node (node (node (lf 95118293082253) (lf 15435874383) (lf 95118293082253) (lf 95118293082253)) (lf 15772000427) (lf 6510223433) (lf 974935)) (node (lf 10256632915856673923090) (lf 101716973740197) (lf 1794139) (lf 3260685)) (node (lf 6375596059) (lf 17114341567) (lf 15772442787) (lf 11275395112)) (node (lf 1315073083908046852) (lf 12027736546106405347394) (lf 7449976939) (lf 1409103)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 8560226109437932765320) (lf 7449960551)) (node (lf 1695919) (lf 4228259887) (lf 14564352197) (lf 8523833435)) (node (lf 396330512580509704) (lf 7010591510958326464662) (lf 53332690001951) (lf 3309863)) (node (lf 53328528793625) (lf 35738289143840) (lf 61029808136231) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 125357211287616) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 1794243) (lf 60480388137040)) (node (lf 14027071633) (lf 3288719401) (lf 122609976533143) (lf 572024230805094462)) (node (lf 120407194837147) (lf 864792845495992488) (lf 53332690051161) (lf 3227975)) (node (lf 106113677910173) (lf 1153027619828400288) (lf 7047274597) (lf 13087506460))) (node (node (node (lf 110510650499205) (lf 17047249022) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289445) (lf 663631) (lf 2023635)) (node (lf 1243006692703223812) (lf 1466419) (lf 6510288921) (lf 3195139)) (node (lf 88521223397517) (lf 35738356211743) (lf 1153045214162190496) (lf 3277151)) (node (lf 2617548835) (lf 13758963909) (lf 860201) (lf 13892911144))) (node (node (node (lf 112710479093893) (lf 125358687682646) (lf 112710479093893) (lf 112710479093893)) (lf 15771984035) (lf 101553310987325458780586000) (lf 8523800631)) (node (lf 100615582834835) (lf 12148162724) (lf 14967070875) (lf 3244303)) (node (lf 3468267126628559306774) (lf 140200686117039) (lf 486445941139456036) (lf 12886007872)) (node (lf 125905424130211) (lf 8486430125394151096454) (lf 16040943787) (lf 15302230116))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1474627) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 95119098552453) (lf 44535120453641) (lf 893035)) (node (node (lf 647199) (lf 126459138850916) (lf 647199) (lf 647199)) (lf 130303739125901) (lf 1008921229322190992) (lf 17114783959)) (node (lf 118209782145171) (lf 30239992635415) (lf 53332555816989) (lf 3211543)) (node (lf 10671579287) (lf 17114325167) (lf 128108474179749) (lf 1695879))) (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 630851) (lf 69826438324327)) (node (lf 5435957257) (lf 11879702699) (lf 1769668) (lf 2056411)) (node (lf 119309428007063) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 35736342732817) (lf 141300197744825) (lf 135805726957799) (lf 13892780056))) (node (node (node (lf 40133852209157) (lf 1695811) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 5436448837) (lf 974947)) (node (lf 3422724115) (lf 4362477585) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 14698111123) (lf 12819194011) (lf 436900847076180000) (lf 3244363)) (node (lf 88521223381137) (lf 811075) (lf 7047274537) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 1695943) (lf 1859795)) (node (lf 47830433718291) (lf 12148170915) (lf 123709622509721) (lf 3293443)) (node (lf 10738704524) (lf 69823216672799) (lf 7181492323) (lf 3309935)) (node (lf 15235063971) (lf 13758931077) (lf 128108608430249) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 1695924) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 3837319124235667931144) (lf 893005)) (node (lf 1302673) (lf 8707655931444491223180) (lf 12470404365078690807826) (lf 16577650871)) (node (lf 7896026205551489900678) (lf 531458844581576726) (lf 6510321693) (lf 3178785)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 1062975421309026468) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 12175328519692063703106) (lf 140203773485231)) (node (lf 10805715085) (lf 12819226795) (lf 47834326425623) (lf 8188035132)) (node (lf 972878685320454294) (lf 106115288719529) (lf 140202833862815) (lf 3326271)) (node (lf 53328528744465) (lf 141300197695665) (lf 9076870068535266394278) (lf 139648178307096))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 468396903785332744) (lf 7315628109) (lf 1007667)) (node (lf 3025491222364862709779) (lf 106114751783081) (lf 6510288983) (lf 9408965512754617893054)) (node (lf 51131384569883) (lf 137451705614490) (lf 123709622460577) (lf 3211601)) (node (lf 123705863938193) (lf 1859779) (lf 860261) (lf 12080971816))) (node (node (node (lf 7379454317793297612932) (lf 15034081376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745468587) (lf 53331750395977) (lf 2023543)) (node (lf 30238650327059) (lf 12282388627) (lf 14564270233) (lf 3211529)) (node (lf 6375612447) (lf 12953575607) (lf 15369789603) (lf 3219847)) (node (lf 1351717) (lf 1630279) (lf 128108541313192) (lf 1409091)))) (node (node (node (node (lf 1597587) (lf 15436513382) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 128107132035269) (lf 130307833233612)) (node (lf 1433735) (lf 1433647) (lf 14698602707) (lf 1007723)) (node (lf 13745439023113) (lf 135802505339063) (lf 53332690034775) (lf 3309861)) (node (lf 35736342749213) (lf 35738356162593) (lf 57731273252903) (lf 11543969816))) (node (node (node (lf 882795696314450053) (lf 13893107776) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005338443943) (lf 1925325) (lf 7449976913)) (node (lf 11879456905) (lf 16040583343) (lf 4353827965996922093590) (lf 69827243663423)) (node (lf 1269787) (lf 106115288703129) (lf 8265145767599913156766) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 1153027620231119008) (lf 9076870067985174806694) (lf 100066027552796))) (node (node (node (lf 9740205152083120300036) (lf 15435874371) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 92919941079177) (lf 15906480269) (lf 549504032302579762)) (node (lf 945853788618670227) (lf 106114751733905) (lf 5973401625) (lf 17248813248)) (node (lf 51131384569877) (lf 173727132655644) (lf 1153045214564909216) (lf 3277149)) (node (lf 123708011454617) (lf 55530236715013) (lf 7047258153) (lf 13087604776))) (node (node (node (lf 112710479126669) (lf 15436734566) (lf 112710479126669) (lf 112710479126669)) (lf 11745452195) (lf 53331750363153) (lf 974903)) (node (lf 10256777031044749778962) (lf 101167217918116) (lf 6376104027) (lf 3326221)) (node (lf 4228112407) (lf 106115691372719) (lf 1876069) (lf 1409159)) (node (lf 1315106069256880132) (lf 12027736550504854511682) (lf 7449960547) (lf 1695916)))) (node (node (node (node (lf 1409359877) (lf 109963377180726) (lf 1409359877) (lf 1409359877)) (lf 56627600613411) (lf 8560262138234951729288) (lf 8523735147)) (node (lf 927837191354318982) (lf 7449485359) (lf 14497235140) (lf 17114816747)) (node (lf 396334361072549896) (lf 9076653869361651925158) (lf 69825498701855) (lf 3326247)) (node (lf 53330676293663) (lf 35738289045536) (lf 4353927054535982596166) (lf 10201096216))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 1925315) (lf 60480388137008)) (node (lf 14027202705) (lf 4362477615) (lf 9076798002144061571270) (lf 572024230804963390)) (node (lf 10537361555) (lf 864792845495992472) (lf 53332690051153) (lf 3293511)) (node (lf 123705863954589) (lf 1597507) (lf 57731273498697) (lf 10469629980))) (node (node (node (lf 92919001325701) (lf 13422420040) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 647239) (lf 2023603)) (node (lf 1243008891726479364) (lf 3691405347) (lf 5973286937) (lf 3227907)) (node (lf 87971467575436) (lf 69823350956087) (lf 1859683) (lf 3318163)) (node (lf 2885984291) (lf 125907840344261) (lf 7047028777) (lf 117659019165736))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 123709085556937) (lf 7986798679)) (node (lf 118207768879251) (lf 12349513892) (lf 14698569883) (lf 3260687)) (node (lf 10805829787) (lf 140200686117023) (lf 468429893160960036) (lf 1105987)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 15772442795) (lf 15436447846))))))
set_option maxRecDepth 524288 in
private def p2470949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a201c4cd0805278e16189e2922f0ccc48b493d85d624f2494c09b1251225634088948e8713bc3a1494f8b7a253a4a5c3cb129524ce175893292470bac4914a1585ce2442476c32f11d9123e1e2848e8c57118c315452988c214a2292c4610a49149e230852687b70f041ed43d987820f6223ec45d08f9243e173890e80db00e4036448788ca121a242c4650909043601d810c822300ec088410f8076043a455c2ad1155090601e82408c6711ac319423f807a08fa121c03d048514e6234853887db0f241f6463588d618d229bc4690a6d0ffe1e583fe87f70f2c1fd43fd87960ff2037c03900dd272e15889ca821700ec0854a138c4228462b085a08dff03b425a435186a2022a1b4c6bd0c7e0af435d863f02f60b1437f8368941f03b418846dd8dba001a506c5151381282e02d825e9413188435e4a07844a093a502c63d0c86187c16288ce9407145436748f3817623ca500c56f03d927fe139834c93fb1a941a649fb886e09fa084c68f02120c824fcc03b007a1e44344832693ef0bac01d803d063927d6035813493e7199c331860093e30bac4f7c6a504ea0d324f6c6950d5527ae30586aa93d305241a749e78a46148446749e58c3618f2387c70f0115100e2a284030965078610e81e0836b022c0da870f8df21db438744c78c5a1b1a260c4c10cba131a4f1c2bd058a1cb61b586ff8e5a022a1a8c7650dfd0d2e1a886650695278633a86771049277e03a815e93bb0d644e0879106e5276e2b5858a93b308242b5858c93af040c261491786420c7c080891693ab186c35e49d381c212d21bbc37906ee027a475c7750bc21e0a1c6c2d711d50e2e1c5838d013d274608181328d9b019406046cb8d9a196436549cf88ea190a4e6c6950d5d272e2fe827e939307e4139828a938f09cc0f649c5827e05824e1c48b0a2e12ca4e0c6950d7d26fe03a81c702cd1b663b686d9000d1cde3b58736937b03b408e46f18ed61bc24ddc6850ae619b2477c32f11dd26e626284c7092e14e24dbc4a5094e124427949b58a1e1aba4d9c33505fd1d363a6842e9363124425149af8cba127a4d6c0ed023d26ae24884e3094126a623b841091e30c8c19082b311e1269e17282fc934b128c33582fc93470b8c17e49a185f619ac251499f81d20394370499d80a2266e23a841293330f444cbc6030b1d265628a84c8932703b4341830e932307341b9498f87e2168a391c2d5059a027a164c2c90e46022a4c6c4db12fd25e626d89788df71bec045498b87e226262b0859e930f01fc149498584720c7a17bc20d066a0bda4c1c21305f9260622a858e92ff11d42a5497d840a20024bdc10706451d1e3a3842e92f306944bbc051024125d6091825e92e708c418f475787ca163a3a4c7570dcb10bc372874892e301fc14a496f87ba25b6271849e92d7014426f811c92a315ac2f2895092d3177c23a841091531a0445449678cf61a5449549658afa192c35649638b8208941264961844a1734127495f85d60dbc1a7436d81160db4396c6ff0eca1cb24aec60b0d59256e1f2849e92b315ac1f085e30b19255e10783eb0b192556080809e92a70d7c1cd495183fa162a3a1c06107c6107a36dc6db0e8610ba4a7c5610af92536163847b0c85252e1ff85e707f5252634a86ac928f0294051839e928b17d42fb857a8d87103c053840a8d831b0c32286c09287192432786be9283192c2bf493f8c9e1aba49ec933013e24ee09d8383069d24ce137893292730f842c449378c4218f249ac13f11b11d163a2842e92670e041a6489d870e2272498c52d0d0e1b22497c27306a524b624884a0920f0bac09d8383120d0dce1b883729257146c35f492982fe244e1a783530306244a493c2cb013d24961c28320924708d41c0831c924313bc096491f8cce128248ec37d06fe027a48dc26703c609a248cc36f0641245e11a809e922b09cc1464913855e027a488c1ff05f9243e0ff82f6921b08e4132490b892a0bcc06b490987f21a2c26249078642241632c834e92070f842c6490184620bb419148ff91f620fa47ec37b0d121b1a47dc5610b7a15fa47cc01b07920f2c20f48f785c60bda1b9c373013d23be11a88ef06ee0c9632f832491eb08c4176831c91e70aa4478c183013d23be1bb831c91db0b3c11a826691d70b3c04f48e983f60bda473c375069d239624984a091c70f842c748e183ca086246fc687098523761688205066a097a46dc667093d236624a80d68e431d9439048d789de04c246ac33706721f4a469c18b02912346311861d119f022c21786fb0ede1d12466c3d10945232e24884c491930ba417c410b830e034408548c78a36151a462c1a30741230e28a86ba9183124426148bf844a168245ec4d710c122ee24884be9173125425048b785ca0bda45ac1ef04d122ce020811e9163022c02b86f90eda1bb2457c6810b42194c18847018e821bae04586eb0e0122b62878546915707a412148a9844a0c32453c491099122663408898914b06c41ce48a3893619b2450c00b002a0862370c00701161b743b786fa8dbf001c37086de913f001c21786df0ed61d1a44ec389013d1c8e37c876d0e45226e0e781bf013d10fe21f801a913308942d086530619225e34180ed09a212da44ac2290c461682449c4b50caa0c3a448c5070a2e151a447c4cf09ba1ea2446c3e1093d) (ReplayFast.packedGroup 6 0x2cd607084c0966719442cf4b318ae219b2597c69d0d752cb61f184a2949b11ec5264b2b81da13444c9865509692ca61f8859e964f11d42ef8640941f08945074b2586be2822591c2c314ad2c861008215087d2c5e17d89a105d20b9c58b4b1f8ad616ca58ec66b09412c6e10689b2963313bc2514b1787d60f2258ac35d1627067c1ce4b118dba2c3e39d83f293ff0bc44ff4b0d85e604fc1a7491985d62462585c3f30e7a1d1a380c5a10b3e088c38083f29613011406d8120960f193c35e495586620ddc18f8321047a2552582c2e3065a0c8a581c48b091a227a580c27d03d92bfe17682ef07912bf616f82e10db92bee076831295f314b445d462f8c5e1b1a57bc22504a12bd634a8af386be19f435f4af18cf6146c35d42b5856a08fa577c2f905fe0ba4173821315db085c3a94aeb820e12644844ae985862312468c6430c7e11ec23988d095cf020c0b34ae585460a7c1264ae38c561902570c5630af52b7e32885a2957f1b6455f4ab388c6117c2af856b156621d256ec7470aca1b7a56dc7bb119d2a06184825094ef1ce45518a81119d09ae2b18a770c3e0af413585f895b301ec0b34ad790b6233a56ac1ad07412b4e0ce80e9023d2b46028840e8e93187c35e45138e92144a567c05108212b3630786aa95971174230854495930ba43eb4ac788ba118c31e4aa18aca2a82562c7f50fde233a561c87110a6233a560c30d147e0c3a55fc71303ed2af62b7858e957701140f982529573066c1ce4ab7834a046a55ac1ef04a52ace339859e95631d8c3154aaf809606840904aad8096094a555c2b907712aa61618aa783620e82552c67710052a8e1b383650df52a860f8857c953f05dc08d4a9d8352152a534c64314d211ec37d4a9b849a00841284a9980a2093a54bc5690b452a5617482fc95270b8c19482f895230bf417f82e306852a3e22e84630c812a361e683cf0cd915e615e82a1054a09342bc863e9517117423085489103220410987fa95130b040d6839e950f05b40b786be950b1c3c0dc4a8388c6118435d4a698c8618fc2398a689503189435e4a7d8fba29f253fc21105fd1836306874694fb003c00c80170ea9279630189e494f7188433c86ba94f318142b1857c94ef187c302863e94eb0ef41db83790e4529ce10d80e1064d293e41b8a4e94e316dc43b4a43801e290a537c36106c61b9a528c80f14a129b61e8857e85570aac3194a6b88ee11bc52d4a698c3e1ce2533c3d114cb0fbc205492b8cf624aa504c6791411298e373873d07e9298634082250b8215842d14a5f8436093a52ec1e70cd9296e28c851f119d29660d7812094af01442ef825294ab048408d804b133d294e022824e9493003c5244a518032005c0078772949f006400b800f0f79293623988ce94970fbc2604a49802e00643a94a4787f216b433384be948b0b0c1cf4a438032005c3b5496980a2136c4b44a3f844228fa520c5150d9128fe10e899e947b117c38083f682b3143c0d581589477061c0688110947301d41454a378cc61282398c2bf0c0e233a1dfc3bf0e621b8251ac2eb04e607e411881ed0cb60c8c18f81010702027c03282d304bd28ce07e80fb0256248c032809e94630dbc1988a2f07660b343918101145928be168833b076528b6175831d06421964346834d04e609024fec27313fa00624f7c2f313de005a515c7a109ae1dba514c01b09ba1e82513c6a70a0522f651388bd0f45289e26984df0f51289626e84d90f45288e26084c30d160ff2510c56d0cd9287e17982f1087928761ee847f08b1286e0a186a712bd0a4650b8291143311542524a1788a612924a5c6a710960d3a494c2eb070a2416351834c91571a8c473485d8cbe241242cc60b0fc503ee179849501f6051406b48558d621ab428485110d2e1d1a428c2f106a5213e09a812b09ca04422dac66b094916c62d8865b0b69212e0a3843c909319ac178884587921292418c26f04e61d1404f481d806602023f8c4d912fd1e2e04a892880371e2c00d47a18ee21e823ebc77b0fe11ef63be87d68ee71de43de476f8f121dba3b6c78f0ed91dae3b9876a8ecb1e343b2475f8f221d7a3aac7750ea91d4e3bb87528e971e0c3a5480988ce252a221c78708851cc63c28730879700fc1e543bf8efe0efa3c0c03d11550ffe23383fe87f7119c1fd43fd88ce0ff23a2c7870e890fde22f83f687eb117c1fa43f388be0fca1fbc3c307ed0fd61e183f487e70f0c1f944438f02110a00cc0190885003e0078442802f005c221401b90a2006a3d0c7a100351fc640e801a8faf20c400d47bd9012006a3b7c84f00351db642c801a8ed71ef400d476590aa006a3afc85d00351d563eb801a8ea71fc400d474b908a006a3a2c84b00351cc6424801a887b10f400d43cb8796006a1dfc3bf00350f361e6801a886710cc00d43c98792006a1e7c3cf00351ba639886e88e5f1cc4397471f8e621c7a386c7310e191bde39886f68de71cc4379442f8ebe10ba003c75f000d1cfe3af873e8dc71d9437146f58eca1bd2247c76b091d1c6e3b5871a8e2b1dac38a47098ed61c22381c76b0e051cf63b5873c8e731dbc3a246dd8ede1b7239ac76f0e691c963b7872481171db404546fd8eda1ce2247c753091d1be63aa848e885f1d2c217408b8df2022a373c6fd0115001e37380068dc71b8c00346e98dd2)) (q (ReplayFast.packedGroup 6 0xb0c3e740b7831223cc154809f016e04b409a831514751d5e10086150ead2146428839e9303184c621485183621e62144c2730026003449782f100fe01d400c8373113a15d442886a5031224f41c78981056e0a243004a3984e6004c006892f05e207e44e48a3900fe00642ba88511302062404f4c438c2a0062620ca09102d30fe2e985df10c530f630585809353013c4d44c3b82c20594057808298730b9417c492f82861a9c50f892e986f1a7428c86bb0c6e151261ac72906ad30a60f782fe95932b2417c490586ea2412564c2ff18522b22619c3eb0b6930c610182fc985f16d417e4ac985ce2b22616c6bf054a1aea615c04b023d30a610887ea84f70dc413d834c90a31a944284c2784de0a2a612c6a71847050c1a74c218d961a1c29b4c1f818a047a60ec4ed1171306e2a385490c3e14145264c1986a21c2c07c4c1791120d7c4144c158c22304e28586b098231a545ce89490d5e184428288ce8e1f0cc419041b78e1e06da607c9431151271e178857303f2271a5b9c2250d0201445b982250d020144454831312c2094416f81f305820aec4cf4c0d82860592605c143144d30262e7864094ef19f453b4b7f80962dfa5f0c04d17c128ce0088a3296170f0c5854a35802628d2157c011055d2ed62488bb48f1715d43c54c07807a00fc2d84be388ce11ac2d849b98a3626e21b4ca8306d12d561638b5494ef2a0c53b4a05958e2812398c3930e61234654788d08807122c20145798ba615e25f0c4db13512eee1e08be294d711845354ba98cf62f825a8c46316a1293622e8a4c96cb11845b248938d06224a595c68316552bee3418afa93cf11844f34a33866628ca52dc46114b52cce33f8b32961711845854b5d80222eea36cc3c10db12d1634e8b5c96070f145814ad790f22b5a56dc7bf15b528d61998a3493fb0bc44fe48f197aa23c2580c5e51751262e15e8b448b7716ec4c5484985e621220acc35502b10abe35382ae94170b4c50540638bd2018a3c5c2f11601023e047878a980b13b44a5497b8d1e25ea5f4c68f17d129263fb8a488b5300f42d4481d88aa2072404c03f10110ffe01f83fe87fb00fc1fe4c0383d209025bcc04b008a2de2600c20b05f52ffe13a8352956f03b42688ab697fb11d42e2840a97f711d4205445188a2056a5fcc22516f9252e32e84a0897b202c5f58810897712f425d841a855f051c1798015001611044a582af06a52fde2e283f116672ccc25b4bf584721a3458f4bb985ae2ee25f9c36f05d60c7a505c20714152fc634781869617146c28c8b0a963f179458f43fb807e0fea5d6cbad00da09925f7c2eb046a0e0418f4bed8cd612fa5f5c5c50c422e9a5f4c499020e13225f3c4770a91263e09f81648b7f16fc2b0898e96d72e745b54be588ee104a5f1c3d307ae227a5f0c51b125619342594bdf8646063418f4bdd8d2a1aea0c8c6c70d8a064429b4bdb892a2f6433582fa97b307ec10583cc97af04fc4854bcf87d62f3a5eac03b007a0c8a5e9c1a50a1e152a016c261005a099a5e8c2d300b6081c134497385da25ca5e7c957179b199c2524adf95be12da0c3c0d1030d2f2e3108af0979319e41b086290d79018e031820f04d12f1e34a8a08978b07ec105875e91d30b9c4744bc38c1625225e0c9cb0d9d0abe157827e977f182c4a74bbd8c721aaa509c67914252eee1778377013e04141904bb980d209a20c3c187021910562d784150b6d2ede27784a6976b13842504bb38a561a843644bb185da08ec19145a98b520ff25d7c2ed07952eb613080b704c92eae34a89b492f70bbc4bd4ba98ad6083c0fe83cb0b65290e172834e8f831f04521432585860e6a18ec32506392e9e1f8867b0a36167c32586ba974b014426d812093030abc15981ec88af115c4c04ba385d22e8619b82f8973f0f8c4d24b9d8d2e182435645078a0e14642a34b9b88ea151256ec56315b92e6607e88d6972f040c34784e511952e5630586b096db14245b644038a2e100a4aac68d12a91b6636c873307b12436199890c97270ccc0808132972304d40c08130971f07340de809e971b0294053864296c72d8c35640a3814e028c2a44b8b95be12ca5c4c13d0a052e1e1f884b28e630d7439885050a162d52398c6af0d621a643984b85858e1cc6307873097070fc425c4b8181da047c0b6899296ff06bc08f46e1844208743704b7d8d0203b426a83f116ed2dee10e831096f32bf437d4b7786222dd632a84b695032a0408f4b7386ba0d6c127825103e607c4160899f0df62dc657e831096df14145b6c6990d5d2dae35786ad089e14143a34b6987360e8458a835b0366233a5b3c2c103660e825b2c51d0a2e233a5b1c64b0af52d8659f857a96bf0f842534b5d8a4219ec31086ba96b70d845acc363119d2d5e1e884a4968b171c5a24b538c0e2d4a5aac2bf0e62233c5a9c6970d592d46312861f119d00be017803504c92d3e23a85c5126d2d360d288ac9697086c2d24b49892222325a3c04f08f22d0a5a2c6230c812d0e2e283f1082103d638480f4942716ec5094b4184262c5a4c5c67b0c42262a59fc64b0d552cf623a854896772824325859e93730e7c360892b033e06cc312861f0d3a233c5348a4d089e1512084c4c1098a26e4335819102112ce61f885a4966f1a6c59b460d86c20afc1cf46058c0a183259bc69d119d) (q (ReplayFast.packedGroup 6 0x3284409471d8e7e1c72589c3631625298e22f8a629943328440c8ca58f6a328e287835513993286346881909ca327e3f489c9926a0bac00689bf1392226c33186a50d4e12941e483e7001d272601d8009007a1dbc4e4832697631a345d8493585d603f449a4c9d993624ec04f4c9b8d1a08f41c08326990315cc6404927924e206264cc4e51361322600780191911325e34f86a100310c8e309858e805b0ccc11c802d163e2ebc1914c95866608e418e4c9387d6128a263c69f098d32463518b0c991f0fac10a858e991b074c0e0809e991713944964c89802e1e8215fc35b057e0e6a643c1c7013d32163188c7299071a8460e4c81847616ca63fcbd50716244a63eca21183931ee1ac861b0a2a1b2a63cc059026931de03381c7026923ce1618b26805b017c1998239063a0c8c01688f3025531d602f813098e716dc40485ae98e318b42b885b698df0044004876c98db19cc33a887e805b19a411c85b3005a2eba635c69f14412f3e11c85e50ad62c7c5e78baf0cd931a6226840a98cf0e14175832698cb08d404f4c6382c205940c080af03b525be248896e98c31a9c60e4baf85de2eba628c09f00ee059a60ec3eb07ca110c609c01700320f225fec0170032003c3b64be396ae15fa5d6c3e50c2a1642492c2eb12492e3e3518b8e974728f42074b8f85d619b25aec177023d2c5e10d8ae986b20c7211fc1e3047d2b56322895c953b225c2944a758a9613dc2944a3b8c06162a497c2c3074121ae248886a8017002c497438d80160e324c0c00b130102de00580b6801b002c0064a3580162d72084c00b021128ce0058b8e92ab002c4aa4a31801629d2007c00b001d005e005801693df002c4f74a17801628ca391c00b0e4527760058a348033002c00c493d801628c21bbc00b06ed23ce00588f28717002c1c5489d8016227248ec00b1239245e00589dc9227002c48b48f1801623c2453c00b1225226e005893c86e7002c1b9409f8016027a43dc00b11350fa630a83e890ef0f9c25343e9842a0fa42c8487387a2129a437c5e50ad62c044ab8bac817f02e405f826690d7138c4464847892e302a2e9c5d30af920de0e7816690470f4420f480f8a8e11242a447f785d60c8a3eec3f117f91f061638ad48f4f0b1c1cf4787814e19023a2c1b3058e0e8238bc47b153911ae19a8c3888cb13cc250443b84160bfa21cc4f3094510c63038a76868f139458b4007800e1c5c0fa400b901e1fdc4fe800a813708344d3400b80161f72036c06d04bd024e3078c1280171fdc005880f0e8a269a005c00b101e0ba42ee809310e6182c355864b142e0bf2049c2e90f0d002e40782e9068e002c04985dd087210ec21886a901361f0461d898310e60ba424a845b85fa12940f783d10b01026e17480930136143c1aa886f106e12542508c1d11b22a4c270810e868f0d1c30588730fee0bcc4c1880e868f024c35689490d2621ec179834f11560d641928836813b183c28886b0812710e404d809302920bcc407809d0f0e21ca04ec093101e026c21c8149018610c421d87c108ca02741aa8ba3106d02762ee860b1542211c22d8b6312ca215401586de8127203c2328245013a024c1a3846b03920cdc1d982ff14760b62235c837058611aa1a3c465087610c4172813f068e0bf462287450c32091404e809305b6229a235c46505ca04fc2ee82fd189207bc5748823049a11ac1a6478793061fda234c6e30e0a037a232c465101d119e370831088cb1e9c17284650f0e119c09f8c5105f9119e2ee84310d4621ec33886590cc6211c233845b0872026c21d84690f82052441880d1106e13244d38a9310d607bc41180ed08d60c44185824f06ce0d945bc478785ca091421c809d013610ec218834d0f0e31840a4801501aa09fc62788730c16269c0f78a9318b2253c43b858717c53186172834d161a0bf4574c09d08762ba23c3c2e5069a10e404e843b086220dc41887c1161a1e1c574c1e50e8a09fa418c35515d11e1e0498245013a0b6c21c809b02921fdc3c3809b012610ec218883100f60a54627861688cb1e9c1ac8465106e0b0c1728439087610c41cf87f703461f0409f874505f9229e3fb8745051911961b7810b06ea21ec17282f906b2119423483a7074a229c43589670ab221ba453c695141221dc2338469114d2fc618f8bf10639317e3268a7a98bb080c10b8c5b892a0f3262cc1e9047d315e07084b898ab0b8c19682fa98a703f41914c518e8a1fda627c213134d161e25284a10b0e00d420c83ec989b0a0c1a94c4b844a0c2a51dc28103fe084451d834a98930b94623c32d05f129c610289b288d71964330846708d6086c1128a70988b0cdc61c4c43895e168a3a2c1ff04221d1261fc1ef134d2f7e24484a4947704fc3a24a398d1e22ea4fec2e5040a0bf24e4c35912cd271e17080e50621229e34588a693230b7417e492f97be2fbc04f43138c16221a185c3130c920c2a493c67b1021191e329864706191d3e36e874f08f91b6601184090db10a2611989c6801b0bc4488827300260034497828913fa0d2c03f813b13221f3c00989c905a6249a4c8c273051227fc3308013001a24bc4fe875705e224444c84a1783de15f24c8c07f0cc6285c252829307a20f740f78c3f187a2052144c28902ce004c178891111e628e44c8819306b21f3c52288048553) (ReplayFast.packedGroup 6 0x184650892c921b32bc40148f1921a22e447842b385660d32470c5bd131121b60ee822c887723a4464843b0f7920ee23184610d81209e1658c2689f70ce461c40b580c202d4413883b10261f8434a835f10da044c16185dd13821af44a9839f02de18941aa81b7128e2ad44d341a9899a17341f88b8a82bf146c2668b9a816b2bd4030881b105e20d40af80b50f721a54287892d1072146c26789cd13da259c5788c2d0a8e15141b385f50352053422588cf016f122c27d40b595ea1df40af892d1072259c1ac8a37094e201417284a1161a0bf41a680b7016a00d447040b7801a19ac3318493092a32941e6887700f6003c13a8353016e0a2c01a84a6994b00343358663092612541e6834d10ee09d40074c5b869a316c1a94af582be01846528af4995306ac639c35507392bd66548caf15ea1fe44d381ff117231ca657caf5102132a640182e505fa1fac0ff821111721f5a652c15f1259226e310889a99472d4459b86bc98b706240a44bed85e6228a59ac2f3027e2ffc00b4aed844a172c2d288af07de2cd2508c225142126e614d829f122b2c1c186491183fe245202aca9b00a91f161018aec8987197c5f6415f80c2057c26188270fc220ec3e2835f06aa0c92261c4e509de057c26584c30f7220e4419851b0a1e2e6a3dfc2250b7d130e030815f09ca1efc265891115ea130a488c1ab104a146c45647bf89961edc3d887bf0f761f0c1af89b882bf057c3fd881318be04a409389a7001a0b941088c5a82bf13940af883912ce0d6440282e505f20bf4094812702ce274c01887bd12221fb20afc0611942328c57a84e50ff20b9417c8129024e0b944d3800d0422057c3b74ca389ca20944b382e506b20be417e812713a61fac00682110fad32864018ba915eb146c57a4c9f983a129263ac03307d9317e17f88c905f20b9c6504c5b82be006a62bc44f0b010ad62d985ad03c60ad2626c0a91975311e535840a82bf04fc06b815f0cc63132600c21105f92f2e30d821b0b612c5e32b86b70b41274e09f8b0d0cc6035a4e4c9830ffd03d610b82030ea902d665482fc80c3312440c80f5016a01841718333121a2724478490d80be00e417d81fb18b61282478c13105f6300401d81fb17b20f24251489b8b42192c53d406180c2204a084cc5f0969018605a833301ea23c4084883f0d2a02d407a8061113523c665280f5129602d419980f5162e23c4080890d00ca32d2486c8f102020ccc09a81c7196923c61998131025e32dc02f88f10cd62bfc2514109821220e426789d2879708e434685e516022432084c2390d1a0ccc081810912f6240463a83ca80c30ccc030441f80d60f842f4841e975f00e409848d7866601ac08188d6962f00ec01e87f6939303f4098497d8b920fc44be49bf97d61d2a4becc57162d04260818108816b31244098c49016a201249ac1770969232e0518250816b312405a44c382960d5449a40b599461ed426184a9016a205c3468c9e898703d4261892d0f85130e05a84c310fe1a344e444c381ea24b205ac4c305d6311c40940618d1e040c08480b5026201841fe44c389860bac17c880509860bac17c88ca926b2eac3e148cb81ea0bac05a88cb126a133c4084935878a204440687b506aa32f2465c0f505d602d4657897c80c301845d740b58d1e040c098812f016a23c2261c4c3065a201244dcbcb1071130e19684c301c2040c408851b099e12d424480f50941130e19687cf0b96203440382eb01ea130c4088cbd06aa1fa43da800d137e24d451b87730012226a261c5930d1e232c24883ef07fa130c28a89c106b20c9c10d85a30ac2223440a4cbd8d2a146c26789cd0a1614145e48bdd1626189c46781b3074232ee0568548939327243fc4cad87c62eda4bec7f90e7f146c65641e985d607a207ac73f01ea0ccc40c82e312fa0bea659c1dd0b452e0e0fc825f05960b4c04f48f7846a097a39fc73f01ea2e0c19988f7040a1fea5c1c8130e7f1cfc07a8907866632ca39fc9070e7e146c27288388e7f241c39f883f099632ec0708103107213bc5c188329977241c39f883f01ea0ccc26584e5107213bc41985c907e22c5e259864d0ca21afc58b85a296b3017c65b812b0376027a483c73f099613bc48380e102062d6428d881096b3205c4058b831021241e07a873f0996139465d8b59120e0d644e04907866632dc4838c6496b32d6443287c903562cf265dc51b175313944084b59900e203440587b510220fc42e481ab174e189c3148ba913862f9c4078b5899730fc42074845879a211265bc065038e04aa643c1bb190d32d65f7809e98cb27dc632831c8d6b192c35a85a099670b8c17c4cb18c4e29aa07acc4901e9300e175834d063e0ab460140f5900a204c39f84cb0602044c4068819102e1f3c2e584e51022146c4b3836309de202c1f884b3135212e424680f514dd32be656851b126a00343b789c9137e002432c889a995b1a5453d4cab8146094a1e2c3c3078a213428d84b28483147425c41e983d209024dcc2c30bba26e24efc011027e277c04f41e9864e07a41a64241864e0d3415682409953080c10b87bc994f0d544da473f98921cfa650c01b04221fea639c76f04221fe24e9c8390a3608e43468c730c9a274c3fb4c738a3608e4346892b0d760d6430d831f0cd231ca39fc73f10092f9e0d48be68e7f)))) (q (q (ReplayFast.packedGroup 6 0xb8c4d184a5094213cc1f183dd03b6269c232821883b70b8c50a82fd03b6059c141892893471a241718663092a124c4d18a5d142a3004546803b007a319a52ec68905c60e141a6893b03ca14dc5e045338eda16f43b24465992e2972086c1810219076e17182f9065a119417182fd05f20cb454984a5006a0f740ed86a10d3e110c66141db806a1a24171866d03b617fc49441db950e14cc0ed808d1a1e05041e44ad78d3e2cc255cc4ed026929061ca81b493c307546468060926319d41f885c90b451cc60b68b5c87ab011c1ea841283f71fac04dc11301361cc433b87f909ae03b43fa86b313c216ac29d87c1057e2d4c1a8875d12621ab4357860f1a2e2b1204dc09b07222ed436b409b8fd6026c08981fb13c21cc639887e893c31fbc3fa87fb1a222292398c3550f66269c613813f1922342c48545ab86ba2ae20fdc7e9013607ec26e87fa83f7124434387fb0b560d5435182e50f6619b44d381fb184e04fc6488353070e2b5a2d5c7f50fde229455383590e6231343518a4081371fa42d589e10a761acc65a87eb0ff203b426b87c11a360afc3fa839d06ba0d443ae893112ba026c3fe4cb59a1a0d5435182e50f660bf46138cb51a31346e0c981a30f6634664d389c51789345e2458af989ee12d2498c64d0d32149c25a45ab8fd212443438af90a5a1a1c35182e512621b1433683870bf616ac319449b85e6126a3f3c6130fcd25fe287897e9a2b30742c74995932a2cf2689c65d0949344655387450e612e261c3827f06a52be62708af88a6714cc5c44d0f82ca02bc0b04bd9840a2f64686c0110012004c3a94d0b8712043a684cb3f0af9174e32585d280b7016c103803699cb125c2988ce496eb1a0c5ba4d0785c20b7c44f4d05870a0c7a5eac2e317aa0cac3ba4d01868a0c8267cc2a50c7d0ac62fe82b10c652a1e2218017150d2a7e0b68a9e98a3203467c48d390d2340243dc4fd11a509f60f289ca84ef09dc13e801910f63142676cc3919da0bf2681c21705f9340642688ce99ff182c4b24cfd8c221ac267dcbc5134d33e640388ce994b32943f44cf7973a1ff2541c695150533d656e857e97ff1a945ff4cf3801a1faa678c81707f22042677cafd0cad32d609f8cb4918f004400487a089a313444634ced840a0d0a675c1a318e52cae28d8b2a99d3198c24a81e912760432673c03302cd3396264810b0a05338e27a8c1c99c30b8c4c14cdf8d4a288266ec6a70cd9336e2b3859e8b8b17142e387d896eb03b45ba899299b3122c25a4cd798b2059a66ac61116b52f2e27b848b0965114e1eb840e87db03b45838bcb06150a3e62c83ed08a60a3a669c3eb094d33461608cbc999f00d41e44ccd8cc6332e35286a7183a127a664c6a7003110ee024843a998f129c2498c1c99470bac4f88c2519113276308857a98ff1a3411c8326960f19f45838992950f003c00c8a8c922b07bc52b416b82d62a1c327830e82eb1894110891482e305d40b88943061d082e474820a836f0e741cd80a9036d2bb63408aec805b1a34016400b85d6002a2e0c6810b812dce3448c7e907720ec65145d98bb22dca0d4c67f03512fde1758c9c913719e444d490d8cf22432478c33911e12b761e38adc979f1a345e7402d8bca00b2005cbd500152d6633f8bf6942300245ac46b58c8a1ad22e0c5c114211efe34187be9707004c5c149d385e6274a63fc33318fd0416177810492770bac49d4cc589de2cb264dc67f0b7d2e3e3448b8e93b317944ec47578ade1d5a640c2eb1935319e3448c66924b1a2449244c78d0a131a638c68518e131d63468c8098b3115463a42ad855a3162661c01707913306032825e993f327c45b4cbf8bba094265ec1a70741276e57e830e8f4f17944ed41ad835a1e9a539ca73023d228e35387790ee6287c4514cbb8c2a184c5284b8b8af62b842b286470e721c64116419b83362e2a65ac1cf114d2cd610889a6931f263c03f8b3498df0b943e48c6f0ffd06de0b781b6995f0f041e3857a994b00340b3816100f604fc3b94ca180a2094216dc26f05b531be0068c6f134e08443b6813f131e058403f8075114e1a9c59acb350d4a005a082c1050272035a523c68b148d327e4648bc498c711c44f34c5f80ca04d262ec6950d79079e0f383ce98af0f0c1e3859e93d3110435289e884171ec4105876a81eb083407a49858d1a26125e2cbc5184f08140fd820b0ea52f163e6821103fe1d525c5c1ad0df5126e09f8c63131e035c03f866309362cd2304c6090d552cee1108b7895eb0ba43a94ad78bfe09fa55acafd1581103620684130b920fda4a9c32b187122163078b508b430a842d0485b8de61d42051c0a3023d21060208262905b1cdc1ec47e78ada162a377c6dd0dde015a05ac44d18ad018605a888510820184416887910b6206457a8ab50a1614144a98889162a2e743f34ab5816a210440c8af500c220b44428953111221e442d8b15173a1abc35886990c221f9e5b48ab50fce2d9c56b4af586aa30e43e58801134e0034108875f092a04fc093c90b024e1282571c6630d4e1a9464f4ad785762b5a55ac33911922f1417f498987c226244ac49a587c226944c4cc5d0945254e17289831001251e3b18ae28877013c37040b5816a10ec409833918bd24363108b3a887702d44a3890d067210ea4a3c805121b02d427d8061121a) (q (ReplayFast.packedGroup 6 0x1acc19b87ad1106137419a87e50bba21d442b83ad00f211b413d8313989e0c4a1d6ca4d04f6183c39c8cb5128d0b6667380770bda220c03e83b10d2e181c355850f0f92285456c816700fe1db40b0814117f901e603e8ce700ee0ec41d783a7066e1eb42f6888309ba2724415878f02d22b4c02082e50d460d3445589ff04de027c060807900e6212c5fe427b8c7a190c31582c50ec61da439c86eb0a1606742a5417586ca05d203ecce7086e01dc1d382e516ae01f41a6407799ce0cdc3d685ed110613744e4882b10ae01dc13d87c9034a143c5a6854b0a2a0b941d684311116146416c4431920a0dd42fe86ca875b220c3d684dd0f922d345fe84f5075a30ac44543ad91061f2428787ad09ba06942a58b4d10ae0b664f6851f089610c213dc077139220ac33b85ed11060b945ab827b17fa239c612888b06b227044b38515108e21fa13dc2d900ee2d5c17289c9105619dc2f6888310ae1e3c2f9827b14660ee41ac8d1b06ea0dcc44580a113821af428c851f110a29dc28589ec85b301dc5ab82e519ce0e8c612834d17fa01f613a87fe80ef17b421a8d1f00ee0b9448283751156325c158813b184101de42b8875139220ac67383370f5a0cd43f286770bda220c26e84451116347c03b85dd0d2a269c0f7807d06b20d941b383b903260a9c578887f092225bc252886507a22672153c6b9183501f634a89c10d7a147c28c861f16a232d4556407799ce0e8c1d683350f1e059c0b08c2700ee115403e813f05b212943b682a70cc6300268fc445139220ac67383370f5a17b444184dd10ae1f240d2850f169a152c1728c2b111627b4283851f08631a5423d843098571454482837505621b2a48ac2e51209239e172814311cd208e0548a8482df03a408d8a9f02de224a2f6cc6f19ce272441583350fca0cdc3d6887510ae1e3c68f8bb507fe21fc076846701b2036c0d08915032a0b9408f82fd008201440f7886509d6269444385ed10462e0a0d0c1a1185524564e4882b19ce0cdc3d680ed0cee0cd43f2887510ae1b8418882dd0caa2bf425b86fb05fa348c15e891488cf03b433b8aaf1a4225ac08e80451a4612dc32a848d08cd348e1fa8a630e7608845b84d2181d2065408d4d1f99ce0cdc3d684cb09ae24b443f4d1d853628f268dc69506ea222a68cc6870d8d339e4648ce685030a04153827e93932a4c4e44d17877a0edc1bc838c941b28342644cf9989e1ffa4e4ccf905c6272267cc83f05c6345c3f2832b19f20bea68bc1a718dd339e67382fe99f308143ff475d8eba32a2673ccd70ffd330619982ed046233045b94cd7842207fc3b64c7b82f20c3a600c2f106992d5e35386a517f92a565ab8b8293030f845db48ff899a11dc2a2449b93022af20d3c2c311fe068c3d68887034e065c40b835516da2e742eb887510ae0e6c24d8511119e182c67c449b973a21d442b86b10c22233c1ad849a91ff0d54497449b989220aa0d4c60b0ba215ea0c8c6730b920fc463d40ff8a76201407f849b0fd903fe40280ff0fda12543358a1518021ef207fc0ff100a14ec41a882f11fe20e433a806103b6206c25084ef1066012441f8a95032206a42528c3905d20b9c0948ce70f7906463428a4f0d3e18b436b8190952b129461c84550252059a0d4c68509de1a842528c390cda04a42b58cd68093178433a822507e206a449889c30b4a147432985690ace191c18882a501e2012247fc4e5094103fe40284cb09ba133c26c8d170f3a20e4419883d0fda124425183d1198a28543de8a9501fe07bc48488fe9a2f132c26784d910722d2441949a987e22f2a262c2bd058a0d4224cc49901fe1312024c9a9119e1bec23786dd00921042688c3bd076a074c1b94c9d891a122c5818bbb1939342e188830d02ee03da416c02b1059341615f809d197a0d745c44cbd96a62db404e88cf16aa32f2609c3e307ba304a317c69f0c5d21b62218019001e005c1e483cd093d0926124886c821319ec0844ce98c46088c2d24cdb809e33561628250998718543098a4e994317346504b79844a312c2e08311054a2de263dc0ed16ea2ccc63d84b889370b9450a8c0109361ef2630c6a518c132e63928356996b0b1415e88ce8c131a5c3044c978d460d3415886c6990b1a5433886bd073618e44a44c838a3612e25f8cbf110b931ae3448d04984f003403f807500f60dcc4228849184a27ba5d7c41d08da19025c7c61d19b52e265b6839b073a065c5aa4b838b9e30f2446c49311192d7630a8613002d2cc625a84b301e6298a54ec6210b8e08944574a8b8d761b0414e8b3694bb08c45c140c78236047c00f80df0192031c32b475d836213741aa850f139a2a9c14e8b6d0d621abc5a6854b1516112c326869702f602b4467835106da0f0c3ae8a9c93f31a541aa8cd116da335435649a3848a07ea49dc6a3161a04fc5c448378d0a20da494c03b175d20de2f885b2846f08dc64244658ffa23ec3ff41db85c6076c17c4219842e08620f3c4eb0941076e0f381da865b12946358c830cd909de0288cb883cf0b8c35983850d46269c58681e71a0627e410cc2030799076e196832b0d120b8c35981db176a0e1435189a7069a0d3c586893b184a079c4fc8ce904ee061c4228bf7006220da0edc1db0922079e25282e30d660e1435189a7171e2c344fc803503cd076e196832b0d12) (ReplayFast.packedGroup 6 0x14452b89611a3a093a08cc013118e106408c87790336004c46380090022006c0d8877d018e11ac47587750f06269c0f78a57049e0a6c0ee4323842615b4191445582ce11544db44198026231c06382770cee0c3c18882a103361de40eec78300120044009801b03621df40ce81af04ee11ac3ba8225147a25a20cdc0c70f12138c3b140c78026002400882770cee1cfc00d88c70ec612a427987e50ebe1004076809703ba225c25a851d018e047c0c981af036206942a0877d0ed6066c3ba8779045a0b7417e877b122a1ae413f422d81da19dc4c9831105420894531419b83621df42358778818f004c0048011003609dc33b873f118e03b43b184a909e6077425a85170a3a225c3f2875f08021dfc0cd89930616193c32982df05c210543ba8419045a170c3ff83bf0dc606bc05387050a96143c063422d87ea1c741164419880209dc15182290f1e0fd4342873b0e7a1cd420c441584ee1dfc3c28b3a8337004c0048011003609dc33b873f118e03b43b184a909e6077425a85170a3a145444b84150fca1d7c200877f06b2066c3c783f50d0a1cec39e86cf0e6a186c20c877516fe01146914419880200fc01e877f0f0a179c58f85b30f1a157c2e786050ffe15ec31e844707b1066e00980090022006c13b86770e7e231c0768763095213cc0ee84b50a3a225c3f2877f0f0a170c20c878d16f215843ba87ff0a660c44457864f05be0b8457e82a5077e1b8c395819b014a029c38283a10236152c0ab80c68a6710043c282a10b3a22c405287868833004c46382770cee1cfc0768763095213cc004801100361f940ee88970b8612d428e8515082a100401f80390f0a0f8420c82a10b3a166c11287750ffe17a445880a5175d10661f0835900260024008875f04ee22bc30d8d130d9d077613b86770e7e004c004801100361f943af840101da122432a848d13260c440ee851d095a165c5bf81af0eea046c08f801f014a029c2a5841900ee089c377853307c21292377c65109121e1459984a507a20f843c689450af6113c58144198ec600fc01e868508322c7c30d8c090f19165e15082770e7e1dfc3c2808b0dda165c08d811f003e1b8402b45978f0a0a843d641dd84ee19dc39f8655132603b418882a10916123432880130012004400d87e50ebe100425c81dd0b2e0894113877501461bbc1df87ff023a047c01380290e3d1ffe39f801f0042008c08d871f8afe06c43bc878d16361df2377c77f153e1cc400f86ee814706bc05146e9929e00ac2bd41dd8542100439f80130012004400d803f007a1dfc3c2878f07ea1a143a0873d0e3e1ba43ba822d163e07743c685cf0c0a15f2374c73d0e820a8413b877f0f0a2dfc10e86e70dd201143984419980e106425247e5880209dc076851b1656320c25a836506ce1954326831115e2167430d878f14c6301c5bf85e70ee9105613b80ed007a198432c86930d461e44578851b1906186c25a84150caa01dc3e4c59d06211eb60d8872c8e571dfc3c2872d06d606bc395811b023e007c36f477b807e00f4638807704ee19dc17c82fd066a07bc3ba82250b960c4412688af0c9e2ef23b6c2770cbe1a1417c8077066a08943ba47698c1618f23b1c779094e12841e8866b0eee0bf40f7898317061e3239fc0130012004439f801b1452133c64587888e7f004c00480110e7e2ed4515473f8012004400980390076132c3bc812d03961dac49483370f7a0d540c98277012a0e741ac835f05ca1d7c351834f0b73052427f84a0862f0ce449442778ef600fc01e803b05d6319c3c88277064e0d6433883170922283218bc03b007a0c5c5828778862f00ec01e8c670f22004c17583270d2a1e243388359007e231c35e861b062e1e3c2d885b70ef216e42af86670ad6269c252878d03de29b218bc03b007a319c3c882eb064e0d6434a8013002200241b787bd0ce21af43138bc90d7e004c008800905d600ec01e832706de1ef4633879106b21dfc3bc8d0d17aa269c6708a8903de1e344f38611129d09de3bd82eb04ee0c5c17c877884ef1dec39f868f0f121d8c26b89f70d1a01dc32e877906561dd42e584a109d612943c183d104ed1d8e60287708e7f1dec347878900260024008801b007600f463387910d1a1cfc03b46b98506059a2f6c6a30d8e1b242f689cb069a0d2c179887a8bdb0054178887b069d0c4e0358103062623bc646445788f60b14321407780ee205a225c07916a62524358850b0e722ac221bc1ab12fd0496646812511dd107e277841e886301ac19d8268875b2d44545863e862713a44e8427b877a0edc16a8372834f0cec688409b886a30340a18031187501de6378077107e026c3f28cf9034d026e1228077107e0d5413d888313920b9441583130f5a068c1ce835f111633b404d431389da23c216cc3551a0909ee67387ff0a7601dc4e482e519da2724415867700ee20fc3c780610672269c35187e519ae084c0d380fb0f922c341c38c8713bd01f617488d880ef01dc3ff40798d321414355407780ee17b467386d3066e1eb444184dd00fa0ebc1d3807909ea1a642828bfd0d56180c305888704260a344b8829505621f2422b8b4d0cb61984501407985b2339c2f68883066a1f942ee89c9105619dc43a885700f2088415e8a9b0626190c31f8473054a341c186407985b201dc2f68ce70da6))) (q (ReplayFast.packedGroup 6 0xea41c6878f82020c722c9c6210b860fc45a585928f1b0a145f945b9866616e2073c0e70239005600a8273001a316a3c4c26104be01a401f44398a3614ec59580ed06ca0d9c25c84b50146298c244840108711e1614283268f0712441b5866c8013002468b431380120c4a092c009024909ee004827a834f00240d347818012278210cc00904311dfe0048c128efb0024643477b8012333a2d9c0090b651de600489a48eef00245ed45b1801216c23bac009191900b6004802c868f00241a3438d80120e323b8c00916811db60048a328ec7002457f476180122c8227cc00909f11cfe0048a8c8e5f0024518472b8012212a391c009143d1c7e00487228e3b002442443c980120f221e7c009079d10f6004843c8ddf002447c443f801210fa1e6c009079910ce00484328dc7002451146b9801224f21bbc00906ed0e2e004838a8d23002444e468d80122472345c00912251a1600488a686e700241b9409f8012027a319c3f3152d11661f384588c6333cc3db462d89c612fa302c4cb094117fe00488448b270fc42e4862116b20384574890c856308dc1a642ab8b260aaa11bc593056101de11b80768bdf1e9c03b45eb906e01da2f3cad700ed11962c9846487db0fb403b45e598fe01da2f1ca4700ed16e64c280768b6f2fd403b45b3931201da2d8cbf700ed16be2c98c0287970f2c03b41e98b2607a215ac2b500ed16b664080768b4f2ec403b459b8b2631b22cbcc9500ed131e26380768b0f2f3c03b457393b201da2b8cc7500ed00b601680768ad721bc03b45338b263102144c28900ed145e580807689f3255403b446795d601da22ac9bb00ed110e4a88076882f256403b4415921201da11ec23d00ed08ce1198076847708ec03b43f987f201da1ffc63100ed0ff63168076877f15cc03b4239847201da1c7c68500ed0dae3458076862f179403b429b8bce01da142c68d00ed09de2f180768487164c3c0422d8b2618ca0f3c593048507762db807682df16c403b412d8b5e01da08cc5b300ed025e2d68076812b169c03b408d8ae201da041c56b00ed01862c983fe807f164c2f5403d8b260ff201dc5930bdd00e62c9869080270b94455400980121de2008c3b9076e0b441a04009811a025c04a81190ee20044009800900c213b418b8277010600e401d812d03961d4c627878d134e07bc0b782e517fe0e44180803f007a129c48f88e5146e0f4440e8c5b08860d3c47d8285143a0e3c41b878e82df025400885b88233020c13b82e502260e441808532810701840b7877d03a209dc29d80130072105c46381dd0f1203b40f3816102961cfc3c282e5134e30e404183bf03de0cd448a834d0eea04643c883590a46264c583830b15ca105408f882304a505be3be81e703ba1e2413b80130072018420b88c701da14ec33b816f0c9e1a5427c8993062205ec150852706d61cbc3b0416f80120044009876b00c200e420b88c703ba1e2401e822d0ea6237462787750f1a05bc0ab89ea845b07743c48277002600e40308417118e03b433b803d0efe1e14004801116da1abc288875311ba1dd4627878d173a05bc06c80db113e0b7c5bd416f84ee03b439f86770efe1e14233811d02de2de20a9c153023d079e0ee878904ee004c01c8061082e231c07686770e7e12d432a831111260d64244822d0da200fc01e829b094207440b384eb03ce12943b6878f18b22ecc6388c1c85370a6c116441783ae0cdc55c41e780c21b440ee878904ee19dc01c801303ce105c55c83b7118e0d644c9441784ee004c19b8335118e283c3ba41e780c21b440ee87890e7e09dc00981d7118e06440f387828537004403086d105ca1a8c1ba8915115621ec364827f8d961a14158422d83ba1e240468097012a018413b8677060200f401c8013001200443c8869513820b9448b86bb06ce186c14d83bf069a020c3b589e910f6052413f8435092623743ba822d082e19b43488c070b0e0bf2116c27700c21cfc33b80130326075c46380ed096a12e40d0811f0caa014411644178c3618843c78c070ad617c42758555082e127a041c097011a004c00481d1134e059c14189fb01050efe04a80110cc6140435281490886074450c8166853700fc01e885d069e19842db8a7b00ed07765da8060823317743ba40c7849a029412740618ef2031c27d82770cee046400980090022006c39f80c700c21d8c272878909de1e0c01f803d0efe1e143ba88eb00921e3c17282fd03de1d4c627878d106e157c3338be282333114063c76300260024008801b0e7e00fc01d88c7018e1e2408c82dd0ef207743af86870d46124427184c90cda14542988b4d0ed6269c14d89150a2e17fc0c9845508850a6e3bc80130012004400d88c7134e1ef40d8851683bb09dc08c877905c20b7c32780c70f1219dc39f8013118e1d8c00480110036165c61686bf06ce0c1405183bf0b36007c01484e3134e1e0c14d81dd1745166e08e804709c61e0a2cbc0c70f121d8c2718783007e145401d849109921a2c03b801302321de416e88c7136e0f440ee82fc823304643bc453399da1dda08cc119134e145e00980090022006c39f88c7018e1e243b184e30f06124401f803b0a2e26520eec29b03de09dc008841911f6077228bc29b03de09dc008868b00ee2f1420cc051140d0a6e00885e10baa077607a878c8337) (q (ReplayFast.packedGroup 6 0x22ba13fc6a30d9209fc1a648e78ce227020ecc1c503b2027a471c6870a5a1b22131c06904c5237e13d83b503b20dca46ec231140121c61aa8b9d10e11a1635381430d09234e0f2877a919f30ec50c8164919b083417a898303de23343f68b230f9923362ed84db08ea083410b820305ea260c0f783290fd61d4c3f787cd0186014452b896915a6093c20982c503361b8407680290239229e1b58491114d22ae1ec889f8e6e13fa39ac73507b1225e47d838e91170fc423a8b43096e12e4023848d0a3a1b7c233482d8c36025a042c08510590b6604282d8889702142254049810a0122442c0851939131604284c49107021465a416d810a05b243dc085197921e6042888490e302144fc4869810a227a42fc08519e921560428b5a906b02145c5443b810a10ea0dbc085036d20860428ab4902f021460c4813810a2cda406c08515b906d604281b48593021416445d9810a17623fac08518211f6e0428b6a8f4b02145dd4769810a2d52370c0850dc11d360428b688e5b02143964701810a1c023a3c08514d11ce60428a848df7021456046eb810a29ba373c08515451b9604288ce8a270214289442f810a10ba36dc0850db51a3604286e48d17021439c4645810a1d32316c0850dd50d4604283508c0b021437d408b810a022a280c085147d13fe042874688cf02143734463810a2952230c0851709117e0428854885702144f14429810a267a1b6c08506d910962db823912f60fea1a3c6590cca1a2a183c0170032003c2ff418d8ca60c1c2d140898ca60c1c498408789fe14043364085831a10ac21484250112021c04283470cde191433886730cea19dc406887911a6208424881db15b6117c42f84e307f2119c316887b194e004c41a445f8a1e222a22ec4910c090d1e1a3868d10e10d1e1a3845d031a10ac21484250112021c04284cb099e26c4469445d88c2117c2528489092212cc4344347831a117c22e83d107c2217c26c840b07c223720c6c18d068e1b444554347901a20d42158429084a0224043808508c611743468ac311be2a3c31e8ab30586180c3ed8347041a238c42f468d88c61174441418d91ce06343b48870831b0634473880d0d1a225c42f84eb118e233443480610fea20d4409881709ae1f6c20f87a48feb1fd419b881309ae1e923fac7710fe9225e406889704261fd244bc68d085610a42128089010e021444b84d311a62336541852d10f10d1e2158429084a02240438085041a225c26984df11a61e9419c8346912f118c22f845d1566102c4cc863c8d1b10ac21484250112021c04286710cea225c43c418d88c2117c22e818d10d2239c47586750d1a132c27684eb0f4a217c1fd8813097210440768051104216dc3ed468d831a23ac43488e7101a118c22e868d106a2acc31e8a8f0c060b0c3fa87db042622042c588130bd2134c42f468d8d1a22ae45588788d1b063447588690cea239c406846108be117434688c710be134c259840b09122332346c8eb11ce2034231845d0c7a2a3c30182b90fea084c1468295046e1b2c34681d90166006a475c8710c162b1c473c8df0b9e21c246fc5c3101a231c46ec5db10bd231e27585b2916309dc04189389107182c441476988c611743b448ab88c2118c455418d88c2118c0c6887911571a5444348a787f218b20c6c4e10922237c34386a30d921b140c682b7013e155c05e8552913b124427084a0902719fc230845f1025225e29688d29117136456548878ce21aea1d6cac7075922161aa8b88905b182c416486f8cf225f20fdc24503f5164e33c859290bb1a0c598419189aa06420b6c16d148105ae0b6816a906f19fc43744198b9a10620bac67d02e905c633e817090570cec42e478189de20aa36bc67f170d1b4e2e38ce88bbf177c66d467b8cf6320a274c33b106d1266274849886270cc41894009865e0022048c0910f0114ee29d86d289e714ec279455b8a761b5a243c53b090d121629d84848a7314ec29c45378a7614da00dc55b003515562aa801a8ab3156400d45578aae006a2a9c553003515762ae801a83ab075400d41d983b2006a0dfc1bf0035070e0e1801a838b071400d41d783ae006a2a6c54d00351386270801a8aa3154400d44e789ce006a278c4f10035153e2a7801a8907120c00d452f8a5e006a295c52b003514b6296801a88ff11fc00d41cb8396006a0e7c1cf003513b6276801a8da31b4400d41d183a2006a275c4eb0035220e2e7863c82330dac1fc8118910308242f748738bc221ca43fc0ed0971204e2598651102521d624884a490e7137c567486f89a62e1a40bc5cb08c6117416186409027117c231859e8ff723ec4b0840514c11f8643988fa8037204c3fd8b350035174e30585d30d55006e3f088130ff6285400d47e1902e1f8440985dd134e12540f78881094a0f4461e486589aa2d0a169c2d30596027a42ec775046a25d447746859a1e1a140b048578666212e07e892490930bbc629484787c217a45e6858c908b09d43098292902f205c40941fb83b607ea41fc33505f120b62e786ad0c9615ec2be809d105a215241bc1d318bd13e60e984f88e1f1994387482b87c2107c4d88060904715bc1e7449987f2126240ec3431871205e4fe87fa8fff138c20a468b86ee1a2a3f2c77502651eb646b803d172d1e9e15785fe8f230dcc1a743a98676) (ReplayFast.packedGroup 6 0x143412f8265057200fc31f83eb132d095610d8235095e0efa084c12b026a0384265810909d9074e4ee87f2824b151c286874a824704940e9825b0666095c091825883c7081c3f441d383a6078c092878d06661eb412e8255040e0b3c0708101071a099c10d87f9091a1fca0f1c1250666078c48d838d06f21e3a12ac31309da09742ca878d0f5a049421f876f08de0b5c12a82ab068e0ea447e84b288df09741998267043616543c687ad0ede1d2c24680e1059d0c4e12e85950f1a1eb44768775066612fc5c980e1071a246c133874b0ede086c246425d8f1a1eb4030859511da1dd419984ef0e862e4c377838d1235074e3c68125066609742ce831300c232b42778b990bee106c23f848706de074c237448786ee121c21989af12e511fe3c6831300c213bc20d83331732120c23f8377135e25cc21f843d10d912fe19984be8bef0ccc5cc81250ef61d8c0f285f703a60d1c1bb834c8bef0ccc34e459d8f1a04942ca859d0bee00fc10487528bef04943c681fd007d16763c68125041e00fa2cac0fd059d151e0fc87f28a1b081c3f944bf91de1f92167c33311de1dd40954257824a0ccc12b806506ee0c72092c125059e0022259c9bf0ebd12be28d889a859f0b3c415448d89a60fc42e4831b8ce62b7a12cc065095d0496092848d046a1dd4199831b0266019412c84af86ee0eca18dc48d046a1dd4199810106360e341d9448d86660ea412f806506ee1232084c51b021104960928333095e0e341d4810104b204aa257c12506660ecc1bb806504be0c6c095448d90560eca237c333076510ee333812c887313842488687097d107e0ea83bf8386027a016c06b11ae107c030802c85b712541e642338906027a05cc3eb00f600dc6068845001e185422c898712e202e416d41198d0a263a019c3bf04660462018c031006630ba105c20b0f690f1627584a68417082c1728301078a0e4467687b2878b1ecc10587930f721a543dd83c50d5a27b41ab8729189e1f1c21c8a710f6110e626b80ed0cee175c61f857d016a19442b1868d0a4212d21e2c60b0f8e313c3d9421d89e227d2105c7b5016e1ecc2768b35142a22e43b5414d86be321207ac4f3094102de0a68c390a36259c1af8367029a02dc1058359099e12a433b83c517ba087407a867b1386038418488d501fe0cdc3c982e5134e274c21c87ab0f92175c28588cb16a110e668182030f4103fe07f87b881eb19dc28d84cf17ba259c18284a9078a1a54105814d016e0d7c07a843b0a16141421c84af0cae23fc2fb83f50e7a13fa21cc3110b3a0fd439d872508de1a2a10ec51b01da028c07a84b88417143c33b851b17ba259c1b384cf0a3619dc0a683650876151c0d284a9078a02dc1af850d01eb146c182836506ce298c25985950b3a250a05bc0f512ce0d941b38677099e146c25483c5016e2f720afc8c9041622da07ac4cf01ea2fac2ed847515e2190431e896110b903d6359853b12ce1adc0af861f12ce0d7c1ac80f50f72087404787b081eb133c28d8b3d0cee12a41e285db0326259c1b28367099e14142858a77134e25840d781ef138a1d1c4bd80f50c1612320a6c8070872202c267869515e2259c1b38365016e0534285850506be146c4ba854908ee224a4bac8070872202c34a8af112ce0d9c1b280b70f6a064c65248938dce1b94392846f8bea0d5c356414d92ce0d941b3835f0a36133c33b89ed0a8e10ec2a285f5036a11bc0768cd90dc902de34a851b099e143c4568bab17ce27b42a2814d0bea11bc05b86e4859f0b3c3ba4439900e10e440a869512ce0d941b384cf15e21f24282850b16a2258430585cf0e8d1f2630589ec887315dc20084390d2a259c28d84cf095219dc0308975112603b418284b90f922bc24bac9670a36133c33b897488730f8426784a90cee2edc21c879891ab23543ce83350f2914364e1850c887710ec2a3497d8106162a286c61f16a2293440785450a1a06d242ec4cf0a3619dc25483c512ce0d941b3864d10262174227815e92f7146c2678961195525d611285cb0966250c182c655060a12d24a1c943062112ce28d865111fe12ca4a1cc43162d23fe325859915e1224e3cc87cf1016107c40a469d80d613bc09a448d8fc613ec3d5443b8156151210ec51b099e19dc3dd85e1091a24ac44986c112861a7434d80f301e20c34151821d087629342a28413089a204c434802b0085123626787bb0bc2146c33b836712ea12d432a864d091a122c1888af1043a10ec4bd847712c223fc2098253089a00ac30f886892f71eec21d847517362d44226841292eb0d7c1b28367099e178428d80ed0612232c0da8b3c9197146c46589618a3631324a8c90f12a1256627684a092ab0b0457b4951919229fc3b549479592200a3c6c32f04721e32319c0ed01d2119c214873d0c6524f657e89db061a039410e86dc92730bcc3c88145013d078636f880d03e20b7c0f04929849e2b4c370491f83e6294a025c04b19a924762f48902922f20342bd4913892a04fc467490d98523422484c091013d0f2e3058b3f0351010e162804304a500b601680fd079524162e48b2891f31454236855291d3073c04f486f86e60d32140c4d30a3621ba047c33505ca0ed41db838d011e05fc352834b116e23a414044bf8a5a12fa478c3f90be1110621a84410c2d23ae11285cb01da))))) (q (q (q (ReplayFast.packedGroup 6 0x2002088c73106d9043604c87970fda1fa40ed87b303461a2405887f309be0b8c4a987cd0bc20144675811f06b20384548832703de297a084cbd905f504164a987cc81fb18a4111836117921ad43604033853600ca065c56f123902c63f489530fda02643cb80cb0f660d5405840cb8f9a1fb404c87970fd20b8c3f781db05fa200434a803506b20d841b180cb072a033426e89ab0ff20a9c57840cd89d602f2065c0bd155213aa058c1a3125e1f3204ccc490fd1019e1fc8415016222ea01ac0350406085c4898752806b07bc3fe803509222a5201ac0670fe61ff404c84cb18720b943fc80cb006a20040ed87eb017e1efc1f887cd16ea0ce43cb40bf8d460e3c2f3845512761dec25240358fe61ff42ea87f903de12941e8803518b202fc47d857f119e059c27686530276061c0e78797013e264c2d687ea8197019c1fd87f90ffa02643f981ef0cce122432e8495178a026c40085d5099619d44b38695138213b435e85210f2e186c028824f043607742b088fb07e2189c10f8657096e032c3d2409b892a2f145ec86630cce0fec3fc87fd0fe60b940ed87eb0f7e026a04cc0990406085c45c87528133019c3f98c3905ca07bc3fe84a10cce198c24a849117b22f141fd80991002076c3f587fb013717ac15682b3047d02663fc87f30ffa175406684a707a2316405f8167039607440e7810d0b620d0a033c1ef0132019c3bc89af0ffa0f44232889706d6200404d87f880cf026461c84ef01fa20043448067041a080c10b83430ea60dd4648406789c61fe42778797013203f440086890fd603b41c78c4b00ce32445e240fd89c61fe404c865d03de026c25283d107c2119204cc09909d6138c3fc896709c602ec4004099813207bc3bc80cd8fc21ff204cc02f1002026c3fc84e30131026e04c896709d5026604d81ef0b661ff425084a7092a0f443bd877f178a079404c86710b0215fc301864b13aa27ca05fc941125502f62508a37094e1254469834c805f026c17286a3017a00bc05d85b300ce1b1c13e834c80cf076c61c838906ea019a05dc1db1872026c17284eb09de02fc3cb83750fda07ec1a1402f85ca026c05e81db187200bc27584ef017e0e9c05d820d068502fe351834f069a04ec0f28537178100be172809b017a16cc05d8c91005d02f6248896f0bce2922017c6a305ca02ec1a681e5005d02ee0ed8c39074e0e24033c69100ce0d0c087824517ae2f12033c33900ce071c4508111124102c60c78538815f091c31f40998bae172c2d987fc81230334076848e80c3108c271806080ef0bac5f88bf280bf02343004037810e140a017c77b094d00b601784ed066600dc032802d013e04040e1812e805b00dc02f806b005e13b401687e900ee22e43b9407781320b4c11a82ed03f209b40f6828f11b500de01784ed066604c45c880fd015e078c199802f09da2e4409a81d5013e04243f4402d805e00b42768cd2805b00dc08184a9066600b41fd880b0b6e00fe2698592806f206401b823110ae1dca01bc33310321a24424803e805f040c25483330122038407e802f005a0fec40585b7091a086c25e8819006e00fe0e98772806f0ccc02f83eb041e00dc12f80b10b6a2dca017c103005e206428d84cf0cea024407084b50c9a2bc435f82eb06b218842dc402f8122040407e83330d1200fc03b809f07162dcc11a89730cd61dcc01784a480ef00fc0488077047202ea03bc8150206024407e84a900c201dc4058c9b043602ee08287e880ef019419984ef0e8610843b98231017d00fe40a81030122040407e84a90666202401f806b09de0a6c05d807718f202be057877281771a24199838b16e625cc3358cc50ee501de277806b017602f420d83d107c623ec3b981ef198100fe081868901220404254803f0fd208e4082809f16e619a403b4105820203f41998065141629743b940af94ba1fa2048c333026623d418e8235020a040c09985970cfe0ccc47a80910ee60bbc1908689024a01940a240918356040c09985970cfe0ccc18e821b00be04ac09884cb09de202c2e480910d120c84332818318ca02bc01b85bf102900de1f5820f006d060e34485c902060fc433f81850d9e186c2d24091820622442cb867f100e0ccc40c80910a362e9c632880f17ce18a431381690dc9041619987b504ae284404f8773092a0412099c333124a040c09982390cfe0c6411a8189020604cc11c867f046208d4199877300be0e0c484812a82670e040c1833302661dcc17788490cde1a240c4c8d903120952099c103066624042d3866f0d1220641c1809f00ca024409984ef0502202a12ac09f0122285a0c1c33304aa0ccc02f81030952249c095818301220e0404f42558716282c3f4410384aa0ccc34781030fee1eb411c4257996e1ed212ac33318722042092c2ef1246049404f80d7070619741904145812204aa005c67300160ccc0a2884b10cd051617780fd11b20ccc3598a17012204960a28923013d042616588f6801704244338255024a002a12ac05f00ca1d2c1768b72801704244338333001608c43a5825505d62dca12ac25507d600dc03987f284ab00fc5e887f280170424433833300161d2c0e9c2ed18d5002e1998265007e097c08488670d120fac01b80b1001504262e1867306661acc31087ad10c2074c3a5805f0212024412a800b0cb6) (q (ReplayFast.packedGroup 6 0x1a8434f877f04ce1a4c4ae87fd136a0792009c7e900261a1c68c816d0d9217ec298896f1491004e01787ed002609f42758125129618ba13ec4eb11ca13ac3bf84a680271fa401787ed05ca004c13f823389fa062c29b41e58fd21ecc05d877882db1a1c248866d03c60f8c4b6412583b2155c2ae852f046502fe1e880bd894e21d4279409b8ca22212033c36b00cd00e630585cf16c500be0b680390ffa02643f58391024a0d641af88010d4609f43f48393161a0b944d38c39069a07bc5e280bd03ca258c3bd838f017e3264017809a84fb02643f580390fde33dc13e828f0546142c282874c85470a3c13e803919ee05b40a587fd0fde257430585cf0d32190c2248512851f00e45ca87fc84fb0b1c04c87eb007233dc092835b06ba1ff44ae860b0b9e192c34c86b10af61134562412582da04943f4426d832e1b92133c4eb093d097620f855482db1ecc04c87eb0fde0b6201cc0990fd61fbc0b6825d0fe600e4352812f829604ba132c4eb16bd09761f083c504ba1fcc01c80530d4a1e5c3ae87b3025f1fa40978359024909761f080990fd60e4443587f9016e20045db80bd18721fa212dc4eb111909662e188d082fb2254114835b0c8d015602a8cbe82e303a40b8851f02f9095e1ec802900460482098c3d10b6902f604c87ed0f2e268c1a140358fd20b944d3803506b202f205dc0990fd61fa40a584eb09c61fe405b8801134e02ec351812f03de04c41c740cd8fd213ac58e82fd006a0d64066425584aa0cdc3f442558392095402984a70fe60f8c1ee8c7715cd095627780530fe5092644d851515d9091e31e829f059108c63d980990fd60b743f4883f05fa1f340f7803500a20c0c127421789b2175433b80b714b60d9428c86bd09fe0a8c314873d138e0c341fb82df0dbe1e94023840e83a7182435586110c89070e5f280ed07a2070a086c10d01321fac02987970cee00e43fe85d501f21fbc305847500f2273c31e829f03a61f340288aa1058a2b4c209862d0c0a0f5c1e986450dba29e412389c683a700e43fe860b021a014c2ea80f908021fbc19a8777121a1284252850b09e60f4425481d2821b00e43fe860b01321fac029879700721ff407c87ef0462043432986510ac2158c59f8217048322743fc42178cee1754076899304820c4425a817b042e0a8422480b5089a104c02682490e36119a086c2310fd202643f580530f2e19dc01c87fd0baa03e43f7857d0af607bc1e883d3021a1fe40768241042e1a5c5ef89910cad090634c848b15f21aaa10bc0ed0cee1a2c3ac82170d56083c289421781da193c3268695042d08c604c87eb00a61e5c33b80390ffa175407c87ef19ee2524356864f0c96193434c857b07a20f4c086868b0ff21d640768217932612d40bd8526841f055c0aa811a841b15bc178866c807300e40da41c390ea1fe201cc09900a61e5c07c8c1d0386200434a820d09260fac1f283d108021864107803914f614545138c0b02161ecc37184e1034a143c4c6420f81321fac32f84f506d61fe4076820f0c0e183c0b587cd08861e9a0b5c5db01321fac33b805102ea047c209816b08f22b12107c0990fd603b434a86ad13da0abc3a984430f9a25ac0ab86850f6508361f584930e463184336856f0f4d078e1738af483870fac04c87eb00a61e5c47281e309c21fe4106838f17f21f340e186d113461fb2106c6a1092614ac281872b0ade083a0f1c6a107a2026402980f9080213cc3438ce507de176c5fd405381f202643f58c8b0ff2176c02981e309da02dc23a8801041a0f441f5849d08160fc4041838f041f1c74196420d80a606d62da84a5092a06d20f1c053163a22e425081b581e61fa20b6c2d90f6503ce10c82fc80a71ff402984ed094e0f445c184ed163a07bc17e87e880a702643f5867701f2322c3fc85db041a182c08987ef016e11d44e780790c7a0a7c029860b0bb60f2c0f18ae10a1603ca029c60b0bb602643f584750c7a1fbc4e7829f089601e405b83d300a6158c31580f3885e1d9a029c3d307ae182c2ed80990fd619dc07c84750c7a273c14f857d03de014c1078b3d0a8a31340b6839902aa03cc0da420f81321fac33b87ef095a083c16382c50fda1f344d987e8841f14745b286050d2e33ba0b6c47501f202643f58677167a12d42a28c4d02aa19540b6830e80a711d431e829f08222e3412580530dda022c0798240841b158464d83f10352089c5c783d107ae129c44284ed096e270c07887a4840713b447241fb8c0616142c1882d0c79078e2bd8ae10ac218aa0eac515106d074e2ea83cb0c1606a423a850515c2158420584ff0e7a0fda07cc4d301f106460c887f8838702643f584e109da1fe40c88796831f1a5c34c84fe8313007c013824e825718fc095863c830b07bc09a41838cee172c45f41458d761af41b38524826b178454c41338302027a098cbbf0ff9026604c8a930fd1019e24884e300cd04ae05682c8821b13844d841058876128207cc45d0ff102c6227857a81331fa408280b10fe602643cb87ed021a1fa409583590fd2137c095836106c601442f0867105c60c043f7813110e2269c0f7824f14ae086c1608393072e1bac4e687f5173a25dc08f80e10e1202d428980c50f0a26a407c41318ffa20c4571812f8fd21ecc4d38b0d0f8904ae67587b3024b00d44d3410d821a) (ReplayFast.packedGroup 6 0xaf4262846708521c4439e804503120fcc12784df12ee00ac4cd8413037218ec0aa8b3e822b08942e58677138e315c0c185c1115e169432585690ace03b407486af0d5a21f4079844f1106141444e40f399422a6c58840ad822e04540c48a81053a10a2024c799044a172c33b85c10f56060c329864b11520c442d2817707de012405687a307e21ea408e843915da230c3d740ad8abe10041f081b3167e18f431f8449015a0a7423e862d0ea101260a285c10f561e7c19387a900921e8c079832d85d2260c00940f387c212942da80f2864f19dc2e581830ca622a4112831102ee159c2b485c10f561e7c2548491064e1414285868b0e0e129468583eb01861e84173c2e718610c9e33b86530abe1eac3cf8b3f0c060c9c0618013191e28543d043279a161c1c38586dd098a2a6a0a2c5c10f56132c0a284d9111e2d243d14145899608942e58677115e169425587a9028a2bb429687ae8647322413ac2750025098e006879c842307bc13141b786ee0ed20d9c60305ee163a08cc21100250036006869502321e7c5b786af16262524230850b0ce20e6c1d081b30a8221542fa8bdc823306dc006c01306aa1e4c3cc800d166a0b9408c85fe836f004c34a89490c060c9c1918793036e0d641af879b19460bac0068685131e01fc3d0816710ee153c22c41b78ce206dc35f432786c23212191c79f06460e741b1887a86471e7c0cb887a863b13ac4724319921e004a189c32300250c263478124860b27f400940cb8922125416d83fb0a2e032a06ac0d509490c0e321829f0c790ace33988e0844700b440142098bd20824218410d8b8e188423a847b08e60434181889b0d821aec111864b0c9a1a6c409859f0d160acc58743038b8e188423a847b08e6146c28f87010ace296c58586d285f7139c496412d83ba23c409642f78426004a176c20100250b5e16d84a085a3082400942cf847a027a165c5db139d0b1e0eb86d107750ace28e8934855f20542ea880a8557141461b8078854f142c56642a388ea1a2c372873b07ee1b0c20880a5004607f40b5428f89ae1174408427d93e2004a133c6710a461afa12ac72f0025092621282390ad5090633e83670dce1b845b84231844a1a0445f88af0ad210a2113c3f117c219fc5be80ed044e08a444541fd8c16273a0f1c8210c09070e34a863d11f21aea0dfc1df03e906d603886f70c8906461c386c70c3617041ff41858e7a119a0afc24502bd05c6168801281470384051416b8782227c1ed40ab809a1044055811e81d70fc436b84b9091603ac372412589c222ea08ec4e10f51043628c8b2e81f3067c0d98604819b0a942d040bb837e23a2054c761002502660fe80ca806b02dc3d44031900602dc408402f88f2190a009c0cd005e1fb405d87f304aa1e5c07c814b01321fac3f4846b0f9a17840288231021a004c0e881670062078c17e81ef006a295c27087f901da2e0408f80a90e71004e05d87f301f202643f5802f0fda1fa4066846b0f9a09543cb80510bc22b4c00981c316fd004e3f4810d019a00bc0a5801319721812086c02f0fda033423587cd04aa1e5c05d87f301321fac1108c3f026903363d9802f0fda1fa4066846b0f99033601787ed0fd20b945d0879701761fcc07c80990fd61fbc066810d034203b4120410d8fde02643f5801301761fcc07c87e905ca00bc3f68ba10f2e033433b80510bc204344bb811d02aa038407687f90922138437185150a5a200434a89ed0d7e1aec184863904a1043602880db02a20bf408f81ef0a0204d2066c05112f22b4c5e980d901b611dc17e86e1030902ee01787ed01321fac33b87ef080226ac3fc80cd016e133c3f4816b021a1e5c076846b0f9a2dfc05d87b3169a036406d851d0dc20c2c188872d0ca6195457e82a5096e1cec0c183f4817726ac3fc80990fd6033405b8801024a02ea0b5c7e913561fe404c87eb019a02dc400810d0f2e049455b87b3017702ec01a40cd89d626ac3fc802f0fda033426b8797163a2e843f440cd82e220044d587f9002600bc3f680990fd61fa406682e50f662e843cb80ed02d6083c4f64171805e1fb427586d106ea03344a585ec82d702643f589ab0ff200bc3f682e517421e5c076860b0ffa231c17b8a9d0f9905162ee8621044a0922097c19d06ce05c2029c1a50fe1004e0098693025d004e3f480130fe6014c086879712ba1ff457788cd05fa30cc0f1412f80261fcc07c805308ea176c3f4810d0f2e2f4c3d9812f134e1ff40f78cfe821b00bc62287ec80a71fa400987f3021a014c3cb86a5028a2004092802f0fda1b4404c87eb098e238c0c8414580261fcc07c85db0fd2043401787ed00a61e5c35280990fd619dc2f987ef0d2a27344a48bc30c1e1ff4172812f05ee1ecc3e68509036a014434583d10eb205ac20980ed0c6e0512086c02f021a1fb20f2cafb060a0c42063c5d70cee08942e08a61138e0fcc39d893d0dba2bf415281f10622031c319416d9612118a009c0990fd6004c400816d09d6138c05b87f880271fa401787ed00261e5c19b84ef05f219ac59681e28027004c0b6c4010fd21fbc01a87b3010a1de43fe4013805e1fb400980990fd61b445a9867709ba2dbc3f784e30ff203b409280bb0f66143c0d28b4d127e152c28e899306220a845264125805e0dd43f64013805e1fb41ba80130cc6))) (q (ReplayFast.packedGroup 6 0x29c10b805683b7076c3e982e5075a0124287814505fa1f8c42c81ef0b9e34221d6c915022a09d41ba86a305ca308c3b6842314f9076e3ca83910eba0d0c0ed80488257072c02440cd819a05ec09542bf857e027443d835d10f109fe1688416819716dc18b823901060a142c389570195094e26687dc831f063c40c420b8a2211420c7c145031d0746276841a831f22240afc421187e2e0a05ac1d10093094c3da820b0f96057c3d880b50da20b9448a837504fe045429781d90091057e0af87b4816b11243e3860b00f21ed42e782530f76113c3db83bf066e1e4c0c78225044202d41d6860b12ca112c05740b589ba173c0f98abb008a29e42e980b515a6220a1d6c25308921f1c30585cf1542082c3e587b507221eec1ab8915072e1c9c13786df01861daa0c7c2530f6a11243e3844f0f6e0efc19b87930cee182c2e78aa107221eec4e3891f0dbe1c9c1ab818e84171ed412983bf06521edc10587c308921f1c0af87b1066e1e4c33885cf0f76182c4f6889d02ea01e4097850b0e8e2814162853f0759057e129833502bd07ee1e88a6503f511661ac8bc688ab11b42ac444f84a62a4c3da444d957a09bc1788c6110de081c10c417982f2047a129c2530f6911260a287b4882711d426c841288871d14372443b9796144c2248c6884a7094c18287b084a71ee42ee82c3072e269c14581ef0ed6094c06181450f8e17743058643154230f42e980b50db110e624887fe802705c4009443183de30f2212c1f705d613e21f4c3e90945108e03f816681cf0364073411785da045a210c3d107f1031e2eb80c7044a247a20fc4eb0837128458e83d8831f1f6c60a818e882b040c412440d8b9a2ca2138c271013d032606486f8879b0f343a54407851631141cb87bc879b0f341e48b1887ff182c5b043f98b6a0f6425243f582322e7a1f4c11903fe0b6a1ecc28b07b20bf21edc2e9023217fa1ecc11905b50e6e342839a841307fc3bd40138412004a1e5ccbb00250f1646f8012877f254400943a9991e004a1cdc98f002502e605c8012872f2cd40094015802a004a169c2d300250e564408012871715cc00942898512004a008c011002509ee13d80128707330c009437999da004a02dc05b00250db64138012868f1f9c009433397fe004a193cbad00250bee1f4801285ab27fc00942cd8eae004a163c9ef00250ade5178012852b1c7c0094293945a004a148c29100250a36499801285172854009407380e6004a138c27100250a1e143801285070a0c0094279859a004a139c613002501ee03d801284df09cc00942318526004a03fc07f002508be30a801284330a340094215852a004a0fcc1f9002507fe0ff801284270854009420785aa004a102c8a918960384525818c8403075c0fbc6b9002506e65ba83ef07d906264888012830b0adc1164183840a004a03ac075002504762ba822f04f207b208ac26f002501ae145801280670dac24c83f900d60a6c01987430ddd03ce103801281e3188400040ad8d361d2202ac28f0f31012e1e183c70b450126009871f07710006025804905f6012c02482250b9619dc2e085a5015a000402a83f101e221f202ac0f3044a172c33b88af02ee04542d280490226012c02a82bd0c5a1d0415c81d706b20fcc258889b07720ecc36883371031015608a863f0c82183c203847d10b6015208ac2c50f0d03c600984ed10220cdc3b840018092172c112811301e619dc4578177030615a432985c1049e094416284c5057a119c385871501e2342c00081f681e319dc2e582250b4a094407988af00260ae412781ef015a060c325855f06b217040258049167212c435d818501e2047408a8866830b20544448115866e0b1a078c4f107c2096c2c78b5d022a32ea056c5cb044a012408980f30cee16944578177015a060c2b4864b18ae012c41c8b3901e212c435d8185085609420c2c42b0c7e190454d860f014e1d3a056c35b0586190412880a7080e02b402a4145989e004a08ec8111672202a08bc49b0025045619b89a10432128a079c5cb113102b63788466811729d42a4404b8096060c32985cb1132089445781770cee01240898013011607bc1098201042a0934262870b015a342c0618772815b05dc05b842a8117012c0c185690abe172c44c8225115e05dc33b85a50b82315c0248113011602dc078842b049a2a6c55f408b8b960914045829d058a18b43a083f3080211d401d8a3b0c79022e593864107e611ec3a086f300a9012e02585c1009220f46228814809717042e5889906b2060c2b385690c96089445781770cee315c180835b182e1a8c40a82e500960d541c9834f069a1f1c009824d153609bc09d81f7013e1c4c050808a80971ab45b786af16ce113c3724049809223ac02584dd0b9619dc62b81148097012411285cb0cee045c4578c570306226402580f301d2192c2b4856709be01446508419015a048415e8739046200ac20984710c761b9428486aa822b172c02482250096045412280f3030622bc2008051194210642af856701d200ec15e81ef08ce004c118873d00561034238858d0fce338c37240f38b9608940258677138e315c0c185a5115e15a407983f301d20af40c24117858608940be8c5700962a6c1184115809208942e58677022a271c62b8183113222bc2d2804b0ad203b407480f30726) (q (ReplayFast.packedGroup 6 0x73404f4127876a0edc13c81d881b312641c28320808b0c14429804510520b6406c411186aa2db40d5850f162a32a435886af06b20d6c34b8a430dca04dc10540d98516036406fc3970ec903661c883d9008a0ba4464837900fb04fc093404587b2128462487ab022206c426e80d905160b8c17e81190bfe030c17c87e309ae138c43e813f00fa038418a811f02362dfc02280df0e060d3c13a86eb12cd135e2798107027e2362088cc4905c60bf40f787ab0fc6106c2758b2310c5036662487ab0eba0d5418087e310a6160c43e84d7118a0aec1608ceb083613ac431805101b204422c1cc490f561d74270841a8aab09d41c4854c870f09d41c3855487fb0ff402f45518a32027a2a6c13b069d114e401887f0f310e7639d874115fa1c3468540e980a2039407480ed049e066c22986e08323117425f417f85ca0a3c294839d05d6200c1aa807b02ce059461985b5032605fc1a4881507c606442e7880b0f9e0aa40288a81148914a617982f10ee50e7633586650cbe0e741ac82eb10060d7c294858300f6059c25085510a9a12fa2c1c2eb100615d640382d88a530e74175880306b60d7c14785ab100e06c45b78aa70a5230cc40a4529973a305434586e50eb2313405289ad0a510e763358ceb073a22940c98c33094216d42b9c4eb0a4d15be028841288970e3c1fe849d089607722b5c49d1839017602e84810181159e1bd84b10775159603d81668aab04541a6454f85d608d45f88bee877b0ef41da81cd06e5151e27080b50a7114ee0e683b28a73149c25341db87220d641af81db100514d6223847e8a6312942508c590aa2059a10fc2f9094a04a429340b1928a18b43228a6b188e152c51e859901610366171835905fa31240f7800d0736068c0288b09026a295c23e811f04360b0406c80e10f0a1bac10f86de861f1594214830e8a5f117424d81248a031264280437f80ca0df61bf837d013d14ae24c837b097d032e1688327068e294424986a70a560a2404180cb082e255c40188a306be0dac40883fb016e0fb44ac87988a570b44193834714a2201c34a84930d4e19c43108a0906c60d8435d848d0a2a14aa0c2c26f030a0d4a247c49109c2126c22e848f0dc514b603a80488a57050c281452798b2059a292c38504f9146603a81668a2f0fc426a840e8a1b180c168858a84a7094c41c4501870a12da158c385056214021a9c26f002a050c1a9450789aa26f2280c275070a063a014c16b0dca011c0148a5889f3186c28a84c489e3186c25a44e7827e0cca26fc3850b5d023604683fd098a077422e83fa83db12bc0b141858cc207b20b6c17502d9058e2628185097d052e65788348103052c040414982960522024c163009105960b28048839f073c02441bb837601220dec1bd009101d603a804880f701ec02441cd839a01220e3c1c7009107260e48048827b04f4024413b8276012209cc139009105760ae804882830504024413f827e012226dc6b30a75133e35986d4899b1acc29c44c78d6618d20c7c6cf031d1316362818e897f1b240c744b78d8e063a25ac6cb031d12ce297818e89631b440c743fd87fa063a1c3c387031d0e261c4818e86ff0dfc0c7437d86fa063a257c531031d12b629a818e86eb0dd40c7437b86f6063a1c2c385031d0e3e1c7818e89571a840c7449d8d3e063a24dc687031d1266344818e891f138c46040c589b60312246c35510f508163408204833717840cd410d8cf20432245c5610dd1079634181e4810f0bbc043424986ca26e2081c1030491121e33f890482670a14099440d8cfe1032209c5db08251136176844c88ff0f0445541fd8ba207f203bc36f00ed0636324818c88fb137c4bb40738d4e2fb202fc6a500bd0056178801480b701cc02d444f8ada113a0f2c4d701da0792081c1030b6e12a41fd404f809e255205dc0bb009111de23383a8883b2e7458a841c88df14ac0c74467845e09cc18340b986aa02e4024441d982a2dbc20e44658c3a188c526444381262d4c5b78b150885118616882eb04de23721c5c4750bb60b441c581fb0bdd09d6351818e836b05640ad802516da2e7460a81b480bf09d402f40c580a22e9408f80c5102d0efe24b83be83b70bac0ed445d8a5a063a019c4ef00651146464876487b319ac1ec40078ba2001c2c08a790f49059e0b38048883b1d3415d86e482c30584024406180c21072227c2730751021e0838491010e035a225c2ad0c01112650d8048841308241f4407f80fe0122211c493077f0bac66e43ad8d2a2bc20a1c14300910e6e26e8113113a22f21b6c11503b20042084c8c9094219ac084431f82160d3a17ac5691965076e14285e51a0104ce18f8321047a04ca087c181113a043a05cc2f305e202e42ff41cb82ea1d1a05cc07b0172059a0c8c2d301e601aa05cc77d03b606440e48213017106460e481cb0efa064c0c841db80f6076a0c8c2eb05ca200c2ad814b042e064440a421781fe1f4a0c8c2e50cca197c3e782c303220e7c1af818e83b703cc1b641d382be1f3a0a3c3f905fa029e1e881ef1705019e3ca81db028a1f8c4d38bc505ea07bc26e818f0d2a1f541cd80490eba06945a68bd30a1e1f4c283851b13da182419481d30fbe184436d87d10de61ccc05380e11216051c10b87d904ae23ec033421788ee085a053c1a509ba1f5408d811f01b6) (ReplayFast.packedGroup 6 0x30e41ec807d19f504a601287ce80b3050c1a74025832200440228059004a0b8c094879f02e6046614582fd023217fc13a8385027e290a094c0591892009602c881d00b200940c840dd85160f6420d84a509de316406e816707b604a417f40dd883613bc1ec821e80e304c42c0402585ca09d40228011072e0f6417c828b070e065c061807d01f6143c0d58355013e02846548359148604dc395815902b60b1c012844501ba01c437a8704832f0a2c4d3839705ca09d410487d70e7e0f34272838f0f7e1dba02cc1910022011402c879900220114403819702e7143c0d5835519522db430483a116ce305415d86e502e606d20cbc2eb070a09d40938525069e0ed40a18a5080b30cf43cc81c5032e049c02c41978a1e0d544018ca90c120d745b38b6d032e0d6c62841c581722d9c403841d100501661d18555075e01d4024813f109e01643b941918022085c3ce8191189220120c8c0110fa601142eb850f105e206c33b8805134e09d417283d9066618242038c3f018603ec04f80a1038a15f42bf81910c220f440cc83e916321394419883907ae100c37086e509fe093414c81e0838b157c2b0838f0cd906462eb850f105e201430483d9134e15f42bf861107a20fa458c84cb09ca20cc456854b107210245b28221049d049e0e383ae811f173c02240398962090200dc49b0321004600d8039050e07d400d803909620904258808f024e0cec13a84b106da00441a681c50cbe0c940e94127896205c409341d3896209d41b6834d06960bcc0a4401b803605be0e98044803701142eb80390962182c00d837b03b209d4146816e83b312c40ec401b808a00e400d80a71005006e053801a820312641bd833103ae0402093c0b50771006e2eb83010962182c1ba81270682075c2768aab0772190c14a846d003507d61ba803883b30ae414a863f096613c2087c4e1021d054e076850709aa054a080c567052a12cc080870f0a55043e22e848f021e155a0b7c1d90771029e258837505ca0ccc0ec83b902de0952042c4b106ea004201cc2bf0672011405383b1060a09141aa81a3022601541d08ceb053a2db45ce88070c16173c04e803915aa123422f8965085e00ac04287310e2a1d9c204840503ea18f417a862a87630afc1d88338878b254c1bc408580720f0404243398672029c1b8c3050f310ce615f80a706720dc4111433989da029c084c33902110dc615f857509da029c0958b1d06e208121d7c555075d0dc60958555070e0b4c04f807509061b32192c46f097d0afe053826d860a20120e8c4410431029e0e887d30f9e029c0228355084200e20e8c37103a2029c022826d008a0d5415f8831007209d41c283d1072e290c16a80d50f410afe02282bf05860d54462879a803712cc00d41d183a20c921aec51119f90afe1aa803907820afa192c371014e09b40224197832e0d74639426d86aa2e745b68cd100720c94497809d100e15e41364371808a057c4024147870a0b52053c0a70fa60dc43ca87cf02fe051c02243b79646202a1d7c387013d029e0228371075e029c1d8c17f070e155404f8075039e059a053c79907f2029c54843af86e201142eb880507f22a441e88430811b0e3c24e808c86e313b420d8370874b09d428043a384ea039a1b8c12b06a7059c0b0807b05e309d407382e9827e1dca156c555070e154211fc32f02460dbc11f854f03b10a1e258832f048305c41e2415d839a06f404f827505aa04541c3834b05e605742da877b00d501160228814847f05c419783b2840b13b429c416f89660a52073c2f106a5037e0a1852d00920dcc143834a816711bc295404581661eac0228c45107902ce022883d05d20cd43f185dd008a20f41748329105219dc19a80df06b20e9c1d183a501ce081434a8c5d0d7e186c28a8a0906e60dc42ac87e308da120c0598863073617c4028841107de05bc156823f00d50816022883d06ea037a073c0df008a20f41ba8045107a0ba419488290cee1a5406f83590d7e145405b887d074a0e8c19a87e301ce138c10288a683370fd416b40e790c604bc05b80e70c060fe402884dd07a231645f2840f042a07bc0cd40e793da143c29383f881bf037c1208045107a0ba419a87e3065220a407384dd0a1e014c5a688630a2a0b9412a80b701e2229c43e425584ea12d41a684bf046e0e3a073c045107a037c12a81d901ce0cce172838681cf011441e82e9066a0ca4073882884ab011441e80df04820ba419a832910520ee415c829501ce12cc25a861b08aa190206fc045107a037c096c0b5083615cc1fc40df825a04fc14580de825b0954022883d05d20cd43f18329105202dc078887d06d60b941a58a43066604541568661098e04b20e5c63f0c3601e4141812f03950a0e13a84b5096e126c1194241808a20f417483af0762090426d84dd008a20f417483350fc60ca4414885305ca09d41c3834d05aa0edc28781a517a61c5c584846d072e1d9406189a7127207bc14180c1008224a21dbc2e5008a20f428c8320876b01fc0b3424185d2011441e8335065220a425883b501cf0f643f180f110a6128444e84cb09d621f443185f107f603b402883ed034225ac07380db04810ed620d83d909d614c2190c7910276027a18ac51509e109561728275069d06de12a81bd039a0a540db42e9916e04640ff84508417)))) (q (q (ReplayFast.packedGroup 6 0x4140718798820b0ca41fa831905ad038e02285d7195e2a840ab8155002219c402a8369041e2c2455786250c3e21a407181aa80f701ec20d879880f7011430585d7002232bc550894913da055c0aa841b00aa05b44014077800e09142f88077016a04b409881050a8e05840b383fb030e316403d80750ae216d43b983770f0a04e4167402f858a00ba082c007002201dc0968799048a04c405a85f10682200c2a3816107f620441f68359076604ec14a4077800e0414022860b00221a544a489ed02aa055c03b8a930f3101de18080450bae00443388391048a0e6c08d847d01c2202c1b4832906de01dc310823d05250416022860b0022001c2eb894913da05540ab8aa1195e04140af8798820b0e6c23e8b09103e05d423140d98c621f5a056c0b5009328dc07380ac800f05bc00384eb00920414008869509f62014403822305b22c9409580d8820b075c19d821c809304240038011099e011430585cf0ce213ac0e1861b0c420a6c144819b00920a1411c81048093201440180d106be0122084c23f008a182c0088391000e13ac4a489ed08d61e6402a8803009a0644144820f016a02b206cc289015b059c253816100f604fc1e44007800e13b4056810900222014016880301b20532056c00709da075c15b84e906e5001e0088045000e0e44006860b073605fc4a48355078a04c44058289015a200c06680bb051a03942708a36815b0114008860b0b9e19c4657894906aa27b434a835f15e606b462e80ad09ee1894289847107a60f540d48653061d001e182800681cb04542d68381030e0d2a066c16702c201ec09f85fe809b011400886710b9e182c34a85610c422f1c0668a7a800f1e64402880b00aa04c411f82891006001c05a816702c201ec1744007808a182c2e78011195e27b434a895d02aa055c28885090236048469080e5009a011c003819716a229dc40681df0bf104c64058045002216ec094c89d102103d6111835f0a6503661aa812b04090346131881110060a3c1af81b88137189c04d40978c36317202ec09f022a0d2a02cc67d0dce2702024c69513821af428a861b0bc5009664f833500cd0046008815f0089004602280110092044c02a80590a1e069401285d71612182c3f88128804b004402c8049004a0e4402e804480e30dec24c817104ea2464175878d12be0ecc0c082b109fa03440a4405d834a143c3f8813080b30044024811300aa011401285cf0c160574122807902d212641bd845700b210042b7847503fa25a41e985f1060618f402e84750b9e182c0ce817900e2036202ec61b07de201c441861d147a025c254866701e901660b4880b04ea0bac02c852512be0ebc52882f1040e01d40e6805c82f306743218549049605e20d5c6e50c0a1cd457041698b9e182c550824502260d044018aa50b9e201c1c881ab0572081c14a8abb0c7e190c1d7816908f60b7437d82a50375057601287cf02e205741a94127833a06bc2a18126837710a409e40498f32012402285d7002206ec2878609100e182c1ff80790382202c16587f107a6066444141c187a22eda0bbc22511520c440bb842b04b106ee01281b583920d4a024c0490f3200943e7817106ea0adc3ba81c1070e045429482f3069603cc0e8814883570dd40ae83b2833f0dd415b4049804a0114047819f0f2a05c413a83750746182c0ae83b503560bcc03887a103de01ec024834900d506ae1a7834d02860c8a0aec37502b9067e01281c90082059c03d871c832f20342be419181c203b421c881082e706f4105415b86ea09d424c832f17de257c175813b06420e3429d413d8e5a276c30241378ac2253c2bd81ef07a230ba08cc49b00f603cc11882150bfa0b4c25684c481f710fc17984e6812706ec09e816080d3071c0dd809e80b705fc13a83af070a0164292834f14a20bc41f3805a804b04dc0088045012606c40bf8113004a182c3ae84dd0b9e156c1e2880704ea0e8c2aa83af070e0b4c0348499074a149407d822d1016044411c829b042101a608980250022011419f8069177e079c0f7878880d3201c2e784dd0c160e3c07d880b02220a6c03488b481f711d459e84f90c79024e09b8011004a01141b8855b012603ec2878355172903ee27d81191015024e2e7860b09b210dc27d880700f207f407d819f0732024a0accb1d0081024e049876880db085410c807500f6090c036413784da0092098c60b00f2173c26e8b611a121824015847f025211cc0d7819d024f091c3214119874613bc250866b05b60ebc1f1805a81f709d423a8b3d0c7a145430d80410cbe131202cc38500b1010609382ac804b0044012811300821f4c0bf87cf00ce0be206cc05114e604d2020c02501f601043ae80108083009407d801102fe0114089804102320de2020c4dd0362044c1a28131093205fc0898275075e137c06c83850a4a03841a7811f0286061c0208051060e202c24083dd0976229a098c80304ea182c40385d7036205fc1618a450ab60d640e5834e825301e42a586090a6a2d82088c4dd00f234242c0857d0a16158c44f825681d313740d885d700a22e9408f80e501d207cc23440fb804a044c0088217014313744028b4d0a2a09d417282f9068612641c2855b097d00960088191004a1e54094807d18921f4417282fd04ea1f541998bc501f6027c050811080fb) (q (ReplayFast.packedGroup 6 0x2bc0088023000602d401981130109008e1c7811309ba000c01287cf04fe0052008c0110045010e001808309c233343c14023800602d40118033865a11ac17383f907d61d52011c0030f9e0e5406f83ca8043000c12d88b1118e0f2a008c11309ba02dc008802510220dac00ac0030f9e0e2c40540118006105c4d587df03062042006c5770005001e06888028007001c001850f0029000e010880701ba00440018021105e0f1c1e08045001a05fc403837912a62a443ea81ef0bae15fa010c0470042001c008804500ce00cc2de804f0086008c4a781f303e2312402c84ef09ca202c408851b075a026c41b404f806600440108067001a001c0d8804713da141428580450b7a122c2b0857b169e0114008800709ba11fc12b86270e660acc1d686fd07e500ce00380110066008403380430046011c02285d7050a252462489ed0a0a013c1b1836107261d1a02cca3700920a3403440438602010a019c02100ce011c1808011008a00340bf80330bae01641ec845a80b3004400680070362137434a805900a2047c07081db1256214454488e70576147c06240598022003402280070bae2a840d884dd13da142c282811100ee07cc1b1836103b6016405181aa8067011c00880070042019c4a4803312a608e40478289019a01ec03e8393139d01f6003801113da142c282867110a2239c62e829f0a3e253441d407b80220034022800703621374088880b03de0a6c03b81db01c2060408f82d3108101de0088695000e24ac4738515009900ce00380330f9d019e0018007042e254c402404f80221a54003892b11ce204428a849109ca275a021c907044500ce0338c9e8043001c0088003008a00cc2de8047004203fc4f680430a16098c06e88030b82189c0274021808e00cc00880030d2a01dc0108263004613ec07a40218066011c03b8003002219c4089817f13da0de4401835f0042189c62e4077808a16f400181371009013e00880fd000e01141af8a61181e296c0278b0a8087000c0228011000e044c0bf8379100602dc2ec80c6806700440018695000e19c402280330bae03fc02389ed154201e4021826301ba200c1af80b718ba239c40885150a3e14f42a084e5009a0e7c25382bb05820f440584043808a000c0088007022605fc1bc880306be02dc5798a890a2a03a40264033808e0044001804304c600440018695000e19c4022802309f62014401835f016e20442728033055e27b4282850b094e2bcc1e8854118ba052c14f839e8087011c0018011000e19c408989ed0a0a142c021817f06f2200c1af812f10a209240d6883a804701f43e74005903a1f3a001c023000601dc3ea4003808a10b421383c1000a000c2eb885f187e201a03bc305100d0166008800709ba145428d854100b2013439d805108fa307c36e40598022001c28a851b0a7e0fdc439804d9022229c40540478c160112010c0070a1614140228561002202dc34a84dd0ce21a3427f868b0e6e1cf402c807b0cae0b7c17086df00420f5c023807711f5008602285bd0022001c05b84dd07e6095c0c688fb0042047a011c39100460134021407b8122032408d4059800e00440d7854100b101de01381208087004400380450d2a137433885cf0c16257415582a7008501361c880768047008c04f80810047033c1c8804d002201ec3cd8007019e02dc02285bd0cf208943cc8397134e0a2c53081ef0f4223ec3fd824f01860fcc011839c81a302dc06c407b800e004403d80b701a1033e0678425013f0dbc13e80e3037a073414a809f051a045433186a705223222071c3b501c6058206ccc8b1021033e06780d90f521e6414583f9135631640b28397027e1e82071c1431911036606780d18392012406e8ba880ef011400380110d2a175c305895d054e2a8403c8076819f001c00880b70f3607240b08565027e0362057c7d108d6200a040c1c903ed01ee4018337128d01de61a8011008a1c84135868c80870d5c0228caf00221c9c39487150d1a158c53c8ae10c3e17e401581be802b004434a89eb0089001e0088007008a0054122860b008601dc27084ed09d617c41fd80af00f615c406680e5017501ee1a18c3901a2201203bc043002a004426780450c161a5400385d7048a106c40282c3015e190c236855d0aa6064c09581cf0a2a0e7c131834515e60d640bf81331005010e022860b00221a540038015008613b4275895d13da098c1aa815502ae11f44194043808a182c008801512920d5420d8804802b005403b81d709da012200ac0cf00ee13b40038201008a182c20085d7002232b40718807100627b42888509008607bc0f980150ee6129c06183d1122d005600a807a808701142eb801102ea182c3388b8314f215f4345847f0ca6010c30286e718f6016200ac435146e005203dc26f00f608c40408218819f01dc10080450c16004400385d709da106c403880b100625244f6814f0a2214240ab8175154200bc25383d1170606a457081f30ca61944372886901de033a071c3d907ea066c24f81ff04de0f7403d818904620206103808080f7110403d8616815b02d40b3816100ea04ec1a08373052a0eca04bc2c700be0d6404b407b8d4a005203bc00700ee13ac03d80ac815f01142eb80110c42253c0578a1280f70e4403d83010802011430580110d2a25244f685110a12) (ReplayFast.packedGroup 6 0x43449b4099800a257c0c381e8812b001440187990f9e2044112800101da07945bf8c4b0a3a0a94396405d802e026405f809f00ba025204cc017010102163308669006e2a1a040c4a50cba12942da86670cc6124c16d80c501a601cc5434063865e026400981710192018c130808117720f3c11a865b1469011604c8017014e129407982da801f0214007402d805a011202ec14301be07340de837300b90376402880b11e61f3a06cc4ab01b1021e1e083c310860e6c057402185de1244043810717d2008406b40db80ce02f2043c087087900d601a879a81671f3c3cc856f101502be2f08ad0800b00140198806809b1364405402f80ee024c04540298d4e02ba008c4db077900160028011005200bc05980c718aa0132059c285065602ca06cc08b060e01cc0294029800a2a4c00840039046000a006c00d0051032e065800281a7113c00140d188c2000a067c32d000503261688002815302a400140c785ee000a062c3a90005030e1938002817f0bb400140b78626000a05ac1b3000502ce081800281630f2c00140af841a000a04cc099000502b6006816a814f211c00140a38f02000a04fc1170005026e5718002812f0e0c0014095957a000a049c3470005024666f8002811f334c001408d998e000a045cc1d0005021617d800281070b3400140819206000a031c063000501f6510800280f709cc00140778b1a000a039c22f000501a61f2800280cf0fac00140598b12000a029c58f000501162c88002806f15b4001402d87be000a00bc3e10005004e2f480028023001400880170026000a013c8050ab623cc30d83a4802f000c4028017005a1f3c14280830552108c1e588b10752202c01184ed11721dcc176823b059a1e2c00c40238ce21a5415382cb09b223cc30382ab0c4a1a2c07c87f10d5224ba010c18b0999005e00188050f3205fc14280830046108c3e7847708ce0aa445888310bba202c1db805103de09442c7821b18c231f40c282da8023001421280030022004e14280830025005625884ab0165004e00182eb04ea108c0a380450cd9004600880030042202c3cc878d0f9e0a14041836f04fa004c1fd80e5098e077410d813503de108c1e58d148027000c24883bf09c2256c528401180221e643c687cf101602fc2b7401180060a1404188b108460f2a002c033000a1e644018011100a004c00a84ed05b2056200ac003009e202c1c788050106136413a80150f9e156c15488f30596186c30184b7098a0ea41c48529086e000c1c780830746228c02c8536802b202c26c82450029004e001880506be009c2768c8519a622e41aa8ccd01ce1dca008c003006e013c00984ed03ae12c4033805300060e3c041801107960ea403482ed05b61dcc336895b093a005a034c0030106163c4be8c1d089616a4046406780060c5c1688171067609a41bf83ba8027000c027880b071e020c00987cf0bba136423a806700e6072403482ed04261dcc069816080e7000c332850f0a8a14a41ba8515075227940c7406980061f3c2ee804f10160e3c04181c9076a01a41e58a510b1e299c2254069800607240498c330b6a058414a81fb028208640f5877280cf000c1c7808304ea0dd433682d50926011202fc4ab093a294202cc003010612442728783094623942b5404f9302000a009c003048a004c40584d9002900de0018aa51006009c276804f006e014e3358c930a51013e00184ed05da084c16d877311ca256c1e58097002d00de27688e50006020c1e5858f12fa307400180830752113402f8c6105b6025433640278006020c05b881109221394649852919961e0a008c4ab08de124c01b40058022009c0018113000a09141a18aee809b000c17b8a90800b044c1828004808f1d740d2850f131a20ca013c003010620140bf8027071e09d43368495092611dc233877307fa0b341834027822620144018023000a1a541af8a89008e008444e880b1022014407689930a0e099c18582e1076e009c370404786be0aa442840238006020c18b895701960e541448773071e01cc23340118022008c019c145000500be00182f7082d008e1c88803051e2a94011802f008e12c4010880b00a200cc027804d1021013e02880ed0a0e068408f80db032a04f2026c113021d011e14780211016014409480ed02a6141c08f8151139900be401828f0a1e2d3402985151016013405b802e80470e440118113048a02b2021c2650005008e0018aa510060a3c0898083004600bc40580510ade25a423a8ad307a200cc02184a909e623942518117008b0f2c24a83a90ee5010e1fb8a3d0e7a06bc3ad808a8067088415e8cbe805f000c1c78aa510060a3c08982450106105c13b8191056a2dfc1f78cf108a62dd45bb851d05421cb2011c5dd051e1a541558175016e04bc15388111356202c4b482a3147a181c01740118022008c01980a7000612c41c7808310061f3c1478aa5062e255c13a83750a52006c25f866d1022145424486fe8067044c01280030a1e1f3c029827f1015008e019802308d61f4400188c707360cb402187df01da0e5c3aa844d0c0627b410789488087000c04184e109220dac4ad839705ca1d543c18cdf1991008e001808310061f3c1478023062e255c2868949041e14a40768043102100ce089850f004a008e00180830f9e0c5c28689ec8023))) (q (ReplayFast.packedGroup 6 0xe00080050012031c00785c30ce61e7400380130fa6107c01e839b106600ec29780510126030c41c85171686293c1f883d1088e13d4255849308de140c5c78077015a035400e80028027001400080090b86003c3ce8007002600f41cd88330a5e20e400b89531035005e00283f10ce603b45be8b75015612e4114817b0e59004e000802d002e0c7405b8a4e8023019c05d871d070d003e00080070f3a003c00880a0801f000410b8033000a0004022883308ea156c06482450f3a13744178007001e126400c80130a2a2cf42a28031033a06bc282850b0c0e1b9414b822d0749006624c849d00f60014000803705d6014c03e83d10922094a009c005000e058c33080d8801f0004002883301921e7426e85c3105e001c19f881b044e204413a849b001a058c25784ad012e0b4c036400d874609d403d811901f5001e0198001000a001c131800d0346201c306848d06c62f1a006c001000e098c00887d3000a002434a800f14f6145420f8005000203c440d85c30cf200f41cd88330612003441c4011860a0022007c005000218841d68047135620e2003c033000a00041318695000e0d1453d8515001e010c01e880b006a0c2401f8810801f000400286790c42170c62b84dd042e0aa402587ce800f001400082630d2a09140038043007a0e6c405800f164a200c068809b019a0a3405d400f800a19e431085c318ae1a5444385151412003c180830910222d141f88487171e169421d8569167e0a84008822a801f0004002881b113a20440768b58800f001400082630d2a18841d68811001205fc59288030196004c003400980022012003c68f09220244010808300520062000c033000e0024007800109620402000c007001e002400284b1004a202c401802b0f9e0894000837504ea186c00d8015802a2042015c33b0071005600285c90ce60fc4269831b031a0c3449883590ca2075425a400f800a0024003800f002a009405882870f9e00ec0028799004a202c40385c3005619cc258803d0a5e20441f88b8f0da621cc057847908e20f4407580590a2a1984295400f800a00940038009005619cc258803d10161e64401852f10220fc40768b7508a6003c5ac402b800a00f429788bc801f0d6418a4009801e00240038245040200d2006c00500a2188462b83f110ca00345a38b8f0da6318a007c0050012009434a800f005629ec2908523000a12a445e85cb0ce6202c3cc83f1168e21cc5c786d30c0a11c4345402b800a0024122869514f614540128007007a20441848034801f021c3cf4009800e00240eb8005001e1f3a008c7190c1e1a2a004c009000a188401284a9117a202c3e7879916b203b4401832f007d003e22c82b68013001400388110f9e1a5400481d70a660d6415b4009800a001c34a8025007a282453d83590a2a13840928a390982130c32c831e800f00ac003800900220094512800f10161e6423a8bd2801f00140128009007600ac003800509320dec012827505d611240f4828d04fa0b5404c854d075e003c0838173052a01d40378433090a0302004c02b000e0cbc038802b02460022018c00508ea170c59e81270a8900ae0028007004a0e44405880309b211d4015811300621f3c4c582250bbe06d4287854b03320d44396870b1152312c170808901ed00c6012880b08ea1364018850f0a96064c0cf4031800a05c4064833b03920adc1be806500ea097c121806a805700143398025101611d426c8803100e170c003879917a6089c40880310f9e02cc4c58051044a177c20c8ad304a200ac21581e280630014003849b019205c4018804d00e602c403d805f03d901360028215043201d403f823706fa017c25b4031800a001c24d8025101611d42e1803d0062180c03980b10c7a017c24b84af0c36063c26483ab06fa042c2964031800a05c4064849b004a01b410a8219074e01d403f823700be063c25784ad04e22942008c3310061003600286d70ca21032003c007009a004401280050b8a19e4403880b0f3201543e780b30d2a11d41558a7b0a3e0a9c04f898b0c0e0032026c005004a0cc401e8b97000a202c1408810804300143478491007a036c05e85ff00d21d8c010810717d2021427e80d6802300940038123144a0cbc26d802510161e6423a8bd3036d001e003804d002200945128005100e1f3c401880b0f3200045e98b4d0c5232c2008c341002209e40b984db04f5013600282450cf200941c888071006202c02686950b92188423a8a0905560a9c5a784db0c820d9c1b2860705720b2405281a7082600343cc404b821a190201ac0050f9e03c440140258086013c0124031800a0dec24c82750b5d00960028061006226ac2cd801700ba143c0128a93000a0b943ca879f0f3600d4000827506ea186c1a78233031e196c05a8078804b2a4c02e81a5111e143c2a58b4d00c61344448851d019e0094025827506ea0e5c16a87d6809700142e18001044a012c2324063800a143c42688250fbe0004031863700f301e4355406381e20012030c46b006326ac02e80610722223c0188799000a2d3440885150a360bac13a8499056100c6447803101290186009805d1356018c4478799000a005c0d28bd31022200c23680ed1166018203cc0790c9e05da004c36f02b60cbc2a7817309b60022016c0c9002601cc016409f800a) (q (ReplayFast.packedGroup 3 0x201c161855b001e202c06e8023004e186c4018225000e0052006c0050b860034004400b80060014005881e801f013c001400d800a000c40387cf0146088c16c817d088602e400384bd0081001e645800380661e640028003000e0d5400686730346201c02a83a119d62db414e88310f822d4c04e848d09fe1cc454f817b0de2007c02b80eb0251003600180070eba1e62003c007001a0e8c0668011010100363cc8001000a000c2ad800702fe06c400687cf148a0d6413a834d069e08dc141400d8002000c2ad8007008a202c006805b1005003600284dd000606c459e8515100e170c0038227102209d424d800d02c5) (ReplayFast.packedGroup 2 0xcc0048003000a00041018006801300142e18009000a000c051800b0002080c27688b9011e227425384a1163a17fc20a83d1011612240fc84d307e2102c41b811d08da145412e40098012000c00084ed100e0b640958048800f13b44ac8043011a199c24a803b015200ba000c0330002001400682450012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470949 : (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) p2470949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h22 h26 h28 h56 h58 h60 h62 h64 h74 h93 h94 h106 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4016 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,Z1818,Z2748⟩,⟨⟨(R Z295 u69 69),Z4147,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1103,Z2050,(R u57 Z3014 57)⟩,⟨Z525,Z1341,(R u101 Z2322 101),Z3390⟩,⟨(R u71 Z736 71),(R u93 Z1590 93),(R (R Z2567 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1869,(R u56 Z2811 56)⟩,⟨Z334,(R u7 Z1146 7),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 Z3143 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1390,Z2394,Z3522⟩,⟨Z769,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3947⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z966,(R u101 Z1901 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z386,Z1199,Z2218,(R (R Z3235 u64 64) u191 191)⟩,⟨Z632,(R Z1444 u124 124),Z2439,Z3651⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2651,Z3970⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,Z1018,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121)⟩,⟨Z493,(R u57 Z1251 57),(R u106 Z2250 106),Z3322⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1562,(R u57 Z2490 57),Z3757⟩,⟨(R Z833 u145 145),(R u106 Z1752 106),(R u60 Z2667 60),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4021 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,Z1831,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z316 7),Z4157,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1121,Z2064,(R u121 Z3038 121)⟩,⟨Z538,Z1358,(R u62 Z2339 62),Z3425⟩,⟨(R u71 Z745 71),(R u93 Z1595 93),(R Z2588 u122 122),Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u37 Z1879 37),Z2824⟩,⟨(R u7 Z342 7),(R u71 Z1163 71),Z2170,(R u62 Z3178 62)⟩,⟨Z591,Z1421,Z2408,Z3602⟩,⟨Z773,Z1641,Z2630,Z3952⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,Z973,(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨(R u1 Z396 1),(R Z1203 u22 22),Z2222,Z3260⟩,⟨(R Z647 u69 69),(R u93 Z1490 93),(R (R Z2460 u64 64) u176 176),Z3666⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3975⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,Z1022,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121)⟩,⟨Z499,(R u121 Z1271 121),Z2258,Z3327⟩,⟨Z705,(R Z1574 u29 29),(R u57 Z2503 57),Z3825⟩,⟨(R u65 Z849 65),Z1757,Z2689,(R (R Z3999 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R Z1843 u164 164),(R u62 Z2770 62)⟩,⟨(R u71 Z321 71),(R Z1126 u94 94),(R u121 (R u106 Z2093 106) 121),(R Z3050 u124 124)⟩,⟨Z545,(R (R Z1365 u28 28) u155 155),(R u62 Z2349 62),Z3472⟩,⟨(R u71 Z751 71),Z1606,(R Z2593 u122 122),Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u101 Z1889 101),Z2850⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),Z2188,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1426,Z2420,Z3613⟩,⟨Z777,Z1651,Z2643,Z3960⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨(R u65 Z424 65),Z1219,Z2230,Z3300⟩,⟨Z664,(R (R u93 Z1497 93) u94 94),Z2480,Z3696⟩,⟨Z800,Z1712,(R u56 Z2659 56),Z3982⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4120,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1053,(R u56 Z2023 56),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z509,(R u121 (R u93 Z1279 93) 121),Z2267,Z3353⟩,⟨(R u7 Z716 7),(R u93 Z1581 93),(R u121 Z2525 121),Z3896⟩,⟨Z868,Z1773,(R (R Z2699 u120 120) u124 124),(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4033 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,Z1858,(R (R Z2803 u120 120) u126 126)⟩,⟨(R u71 Z330 71),(R u7 Z1132 7),(R u121 Z2106 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z551,Z1378,Z2385,Z3500⟩,⟨Z762,Z1620,Z2606,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u101 Z1895 101),(R u56 Z2863 56)⟩,⟨(R u71 Z367 71),Z1182,(R Z2195 u171 171),Z3231⟩,⟨Z626,Z1434,Z2432,Z3642⟩,⟨Z782,(R Z1656 u94 94),Z2647,Z3965⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,Z1002,(R Z1957 u110 110),(R u121 Z2935 121)⟩,⟨Z441,(R Z1231 u120 120),(R u60 Z2240 60),Z3317⟩,⟨(R Z675 u142 142),Z1553,(R Z2485 u110 110),Z3752⟩,⟨Z804,(R Z1734 u42 42),Z2663,Z3987⟩⟩,⟨⟨⟨Z289,Z4130,Z289,Z289⟩,Z1062,(R u56 Z2030 56),(R u57 Z3010 57)⟩,⟨(R Z519 u3 3),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u37 Z2290 37),Z3382⟩,⟨(R u7 Z723 7),Z1585,Z2560,(R Z3904 u26 26)⟩,⟨Z891,Z1799,(R Z2722 u181 181),(R Z4009 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4017 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,Z899,Z1819,Z2753⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1108,Z2055,(R u57 Z3015 57)⟩,⟨Z529,Z1352,(R Z2325 u110 110),Z3415⟩,⟨(R u71 Z739 71),(R u93 Z1591 93),Z2573,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,Z1870,(R u56 Z2813 56)⟩,⟨(R u7 Z339 7),(R u7 Z1148 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z577,Z1391,Z2401,Z3545⟩,⟨Z770,Z1637,(R Z2618 u179 179),Z3948⟩⟩,⟨⟨⟨Z153,Z4079,Z153,Z153⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z387,(R u56 Z1200 56),Z2219,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u93 Z635 93),(R Z1445 u124 124),Z2450,Z3661⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R u60 (R u56 Z2652 56) 60),Z3972⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121)⟩,⟨Z494,(R u121 Z1265 121),(R u106 Z2251 106),Z3323⟩,⟨(R (R Z702 u94 94) u110 110),Z1563,(R u57 Z2493 57),Z3820⟩,⟨(R u65 Z840 65),(R u106 Z1753 106),Z2676,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R Z1839 u164 164),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4161,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1123 u94 94),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨Z540,(R (R Z1362 u28 28) u155 155),(R u62 Z2343 62),Z3427⟩,⟨(R u71 Z746 71),Z1597,(R Z2589 u122 122),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u3 3),(R u37 Z1880 37),Z2832⟩,⟨(R u7 Z343 7),(R u71 Z1165 71),Z2179,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z593 u74 74),Z1422,Z2411,Z3609⟩,⟨Z774,Z1642,Z2632,Z3954⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,Z982,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨(R u1 Z401 1),Z1209,Z2223,Z3261⟩,⟨Z652,(R (R u93 Z1494 93) u94 94),(R (R Z2461 u64 64) u176 176),Z3668⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3979⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121)⟩,⟨Z500,(R u121 (R u93 Z1274 93) 121),(R u106 Z2260 106),Z3328⟩,⟨(R u7 Z710 7),(R Z1577 u29 29),(R u121 Z2516 121),Z3854⟩,⟨(R u65 Z854 65),(R u106 Z1758 106),(R (R Z2694 u120 120) u124 124),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4027 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R Z1844 u164 164),Z2786⟩,⟨(R u71 Z322 71),(R Z1127 u94 94),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨Z546,(R (R Z1366 u28 28) u155 155),(R Z2351 u42 42),Z3488⟩,⟨Z758,Z1608,Z2594,Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u101 Z1890 101),(R Z2855 u120 120)⟩,⟨(R u71 Z364 71),(R u71 Z1172 71),(R Z2191 u171 171),Z3211⟩,⟨Z597,Z1428,Z2424,Z3632⟩,⟨Z778,(R Z1653 u94 94),Z2644,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4091,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨(R u65 Z430 65),Z1220,(R u60 Z2231 60),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z665,(R (R u93 Z1498 93) u94 94),(R Z2482 u110 110),Z3701⟩,⟨Z801,Z1724,(R u56 Z2660 56),Z3984⟩⟩,⟨⟨⟨Z285,Z4121,Z285,Z285⟩,(R u93 Z1054 93),(R u56 Z2025 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z512,(R u121 (R u93 Z1280 93) 121),(R Z2274 u124 124),Z3359⟩,⟨(R u7 Z719 7),(R u93 Z1582 93),(R u121 Z2529 121),Z3898⟩,⟨Z880,(R Z1787 u3 3),Z2700,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z1866,Z2806⟩,⟨(R u71 Z331 71),(R u7 Z1135 7),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1384,Z2388,Z3501⟩,⟨Z764,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u101 Z1896 101),(R u56 Z2875 56)⟩,⟨(R u71 Z368 71),Z1187,Z2203,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z628 93),Z1437,Z2435,Z3644⟩,⟨Z785,Z1657,(R u56 Z2648 56),Z3966⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,Z1008,Z1958,(R u121 Z2936 121)⟩,⟨Z451,(R Z1233 u120 120),Z2241,Z3318⟩,⟨(R Z676 u142 142),Z1558,Z2486,Z3753⟩,⟨Z809,(R Z1737 u42 42),(R u60 (R u56 Z2664 56) 60),Z3988⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,(R u93 Z1064 93),(R u56 Z2031 56),(R u57 Z3011 57)⟩,⟨Z520,(R (R Z1338 u74 74) u122 122),(R Z2299 u173 173),Z3384⟩,⟨(R u7 Z725 7),Z1586,(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨Z892,Z1813,(R u101 Z2738 101),(R Z4010 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4019 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,Z1822,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1109,(R Z2058 u120 120),(R u121 Z3036 121)⟩,⟨Z531,Z1353,(R u62 Z2332 62),Z3417⟩,⟨(R u71 Z740 71),(R u93 Z1592 93),Z2579,Z3919⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,Z926,(R u37 Z1873 37),(R u56 Z2815 56)⟩,⟨(R u7 Z340 7),(R u7 Z1149 7),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z579,Z1392,Z2404,Z3599⟩,⟨Z771,Z1638,(R Z2619 u179 179),Z3949⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,Z970,Z1905,(R u57 Z2919 57)⟩,⟨(R u1 Z389 1),(R u56 Z1201 56),Z2220,Z3258⟩,⟨(R u93 Z637 93),(R Z1446 u124 124),(R (R Z2456 u64 64) u176 176),Z3663⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R u56 Z2653 56),Z3973⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,Z1020,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121)⟩,⟨Z496,(R u121 (R u93 Z1268 93) 121),(R u106 Z2253 106),Z3324⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1571,(R u57 Z2497 57),Z3823⟩,⟨(R u65 Z843 65),(R u106 Z1755 106),Z2677,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R Z1840 u164 164),(R u56 Z2765 56)⟩,⟨(R u71 Z319 71),(R Z1124 u94 94),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨Z541,(R (R Z1363 u28 28) u155 155),Z2344,Z3430⟩,⟨(R u71 Z748 71),Z1598,(R Z2591 u122 122),Z3928⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u3 3),(R u37 Z1882 37),Z2843⟩,⟨(R u7 Z344 7),(R u71 Z1167 71),Z2181,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z594 u74 74),Z1423,Z2414,Z3610⟩,⟨Z775,Z1649,Z2641,Z3955⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨(R u1 Z402 1),Z1210,Z2228,Z3262⟩,⟨Z655,(R (R u93 Z1495 93) u94 94),Z2468,Z3670⟩,⟨Z798,(R u101 (R u65 Z1703 65) 101),Z2657,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z189,Z4118,Z189,Z189⟩,Z1050,Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨Z503,(R u121 Z1276 121),(R u106 Z2262 106),Z3351⟩,⟨(R u7 Z713 7),(R Z1579 u29 29),(R u121 Z2519 121),Z3866⟩,⟨Z859,Z1761,(R (R Z2695 u120 120) u124 124),(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,Z1852,Z2798⟩,⟨(R u71 Z327 71),(R Z1128 u94 94),(R u121 (R u106 Z2100 106) 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z547,Z1373,Z2382,Z3491⟩,⟨Z759,Z1609,Z2600,Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 Z1891 101),(R Z2856 u120 120)⟩,⟨(R u71 Z365 71),(R u71 Z1174 71),(R Z2193 u171 171),Z3225⟩,⟨(R Z598 u74 74),Z1431,Z2427,Z3633⟩,⟨Z779,(R Z1654 u94 94),Z2645,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4092,(R Z163 u3 3),(R Z163 u3 3)⟩,Z997,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨(R u65 Z431 65),Z1222,Z2232,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z668,(R u62 Z1516 62),(R Z2483 u110 110),Z3703⟩,⟨Z802,Z1725,(R u60 Z2661 60),Z3985⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R u93 Z1058 93),(R u56 Z2028 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z514 u3 3),Z1316,Z2276,Z3376⟩,⟨(R u7 Z720 7),(R u93 Z1583 93),(R u121 Z2532 121),Z3900⟩,⟨(R (R Z885 u22 22) u26 26),(R Z1788 u3 3),(R u37 Z2703 37),(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z919,Z1867,(R u56 Z2807 56)⟩,⟨(R u71 Z332 71),(R u7 Z1137 7),(R u106 Z2145 106),(R u57 Z3117 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1388,Z2389,Z3505⟩,⟨Z765,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4073,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u101 Z1898 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z369 71),(R u56 Z1189 56),Z2214,(R (R Z3233 u64 64) u191 191)⟩,⟨Z629,(R Z1442 u124 124),Z2436,Z3645⟩,⟨Z787,(R Z1658 u94 94),(R u60 Z2649 60),Z3967⟩⟩,⟨⟨⟨Z180,Z4102,Z180,Z180⟩,Z1009,(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121)⟩,⟨(R (R Z464 u26 26) u42 42),Z1235,(R u60 Z2242 60),Z3319⟩,⟨Z680,Z1559,(R Z2487 u110 110),Z3754⟩,⟨(R u1 Z814 1),(R u106 Z1749 106),(R u60 (R u56 Z2665 56) 60),Z3989⟩⟩,⟨⟨⟨Z291,Z4141,Z291,Z291⟩,(R u93 Z1067 93),Z2033,(R u57 Z3012 57)⟩,⟨Z522,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u101 Z2317 101),Z3385⟩,⟨(R Z728 u143 143),Z1588,(R (R Z2563 u58 58) u178 178),Z3910⟩,⟨Z894,Z1814,(R u101 Z2742 101),(R Z4011 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4020 u26 26),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z902,Z1825,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u7 Z315 7),Z4153,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1112,(R Z2061 u120 120),(R u121 Z3037 121)⟩,⟨Z535,Z1355,Z2333,Z3424⟩,⟨(R u71 Z742 71),(R u93 Z1594 93),Z2583,Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 Z1874 37),Z2817⟩,⟨(R u7 Z341 7),(R u71 Z1158 71),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z582,Z1393,Z2406,Z3601⟩,⟨Z772,Z1639,Z2625,Z3950⟩⟩,⟨⟨⟨Z156,Z4082,Z156,Z156⟩,Z971,(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨(R u1 Z395 1),(R u56 Z1202 56),Z2221,Z3259⟩,⟨(R u93 Z644 93),(R u93 Z1487 93),(R (R Z2458 u64 64) u176 176),Z3665⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u56 Z2654 56),Z3974⟩⟩,⟨⟨⟨Z185,Z4113,Z185,Z185⟩,Z1021,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121)⟩,⟨Z497,(R u121 Z1270 121),Z2256,Z3325⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1572,(R u57 Z2499 57),Z3824⟩,⟨(R u65 Z847 65),(R u106 Z1756 106),Z2683,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R Z1842 u164 164),(R u62 (R u56 Z2767 56) 62)⟩,⟨(R u71 Z320 71),Z1125,(R Z2086 u42 42),(R u121 Z3041 121)⟩,⟨Z544,(R (R Z1364 u28 28) u155 155),(R u62 Z2345 62),Z3469⟩,⟨(R u71 Z749 71),Z1604,(R Z2592 u122 122),Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R u37 (R Z1888 u5 5) 37),Z2847⟩,⟨(R u71 Z362 71),(R u71 Z1169 71),Z2185,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z595 u74 74),Z1425,Z2418,Z3612⟩,⟨Z776,Z1650,Z2642,Z3959⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨(R Z410 u137 137),Z1213,(R u60 Z2229 60),Z3263⟩,⟨Z662,(R (R u93 Z1496 93) u94 94),Z2479,Z3690⟩,⟨Z799,(R u101 (R u65 Z1704 65) 101),(R u60 (R u56 Z2658 56) 60),(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z191,Z4119,Z191,Z191⟩,(R u93 Z1051 93),Z2022,Z2999⟩,⟨Z505,(R u121 Z1277 121),(R u106 Z2264 106),Z3352⟩,⟨(R u7 Z714 7),(R u93 Z1580 93),(R u121 Z2523 121),Z3868⟩,⟨Z864,Z1765,(R (R Z2698 u120 120) u124 124),(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4029 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,Z1856,(R (R Z2800 u120 120) u126 126)⟩,⟨(R u71 Z328 71),Z1129,(R u121 Z2102 121),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z548,Z1374,Z2383,Z3495⟩,⟨Z761,Z1614,Z2604,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4069,(R Z87 u74 74),(R Z87 u74 74)⟩,Z950,(R u101 Z1892 101),(R u56 Z2862 56)⟩,⟨(R u71 Z366 71),(R u71 Z1175 71),(R Z2194 u171 171),Z3226⟩,⟨Z599,Z1432,Z2430,Z3635⟩,⟨Z780,(R Z1655 u94 94),Z2646,Z3963⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4093,(R Z164 u3 3),(R Z164 u3 3)⟩,Z999,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z436 u74 74),Z1225,(R u60 Z2233 60),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z671,(R (R (R Z1521 u22 22) u26 26) u29 29),(R Z2484 u110 110),Z3746⟩,⟨Z803,Z1728,(R u60 Z2662 60),Z3986⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,(R u93 Z1060 93),Z2029,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z515 u3 3),(R (R Z1336 u94 94) u122 122),(R u37 Z2278 37),Z3380⟩,⟨(R u7 Z722 7),Z1584,Z2541,(R Z3902 u22 22)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z1791 u3 3),(R u37 Z2712 37),(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,Z1868,(R u56 Z2808 56)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1139 7),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 Z3142 121)⟩,⟨(R (R Z571 u28 28) u140 140),Z1389,Z2392,Z3506⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2615 u179 179),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,(R u101 Z1899 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 Z370 71),(R u56 Z1191 56),Z2217,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u93 Z631 93),(R Z1443 u124 124),Z2437,Z3649⟩,⟨Z788,Z1659,Z2650,Z3969⟩⟩,⟨⟨⟨Z181,Z4103,Z181,Z181⟩,Z1017,(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121)⟩,⟨(R (R Z465 u26 26) u42 42),(R u57 Z1250 57),(R u60 Z2243 60),Z3321⟩,⟨(R (R Z699 u74 74) u94 94),Z1560,Z2488,Z3756⟩,⟨(R u1 Z817 1),Z1750,(R u56 Z2666 56),Z3991⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R Z1072 u69 69),Z2048,(R u57 Z3013 57)⟩,⟨Z523,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2320 101),Z3386⟩,⟨(R u71 Z733 71),Z1589,(R (R Z2565 u58 58) u178 178),Z3913⟩,⟨Z895,Z1817,(R u101 Z2745 101),(R Z4012 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470949 ok2470949)
