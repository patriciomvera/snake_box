import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2072596 : Store4 := (node (node (node (node (node (lf 286725) (lf 97318524526761) (lf 7047028777) (lf 286725)) (node (lf 12013707411) (lf 532512) (lf 974899) (lf 12013707411)) (node (lf 990879889489035404) (lf 12396716465226405969936) (lf 1157564758318907584) (lf 990879889489035404)) (node (lf 30239321546787) (lf 8389402717) (lf 117658213859356) (lf 30239321546787))) (node (node (lf 13221666949) (lf 1466419) (lf 62129722712109) (lf 13221666949)) (node (lf 85771907383428) (lf 1630279) (lf 1040503) (lf 85771907383428)) (node (lf 35736342749209) (lf 6241689621) (lf 3326223) (lf 35736342749209)) (node (lf 1384489) (lf 53332690001951) (lf 139649252048936) (lf 1384489))) (node (node (lf 756688309946753156) (lf 64874877435926) (lf 69826572574823) (lf 756688309946753156)) (node (lf 963870386419851410) (lf 8560262142083443769540) (lf 8389615707) (lf 963870386419851410)) (node (lf 88521223381137) (lf 729175) (lf 3244363) (lf 88521223381137)) (node (lf 15771984035) (lf 436900846807679008) (lf 139650191573046) (lf 15771984035))) (node (node (lf 3288473609) (lf 1581239) (lf 508967238281003056) (lf 3288473609)) (node (lf 7969822190145161560200) (lf 7315628109) (lf 69827243663455) (lf 7969822190145161560200)) (node (lf 8338730055520019054755) (lf 119311374549144) (lf 3309935) (lf 8338730055520019054755)) (node (lf 1433767) (lf 1892455) (lf 131955757547606) (lf 1433767)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 132506789159081) (lf 1335443)) (node (lf 1677893651) (lf 12953526433) (lf 679987) (lf 1677893651)) (node (lf 6375596059) (lf 132506252353737) (lf 3227907) (lf 6375596059)) (node (lf 56628540203047) (lf 105181121531399715726917660) (lf 131951865233436) (lf 56628540203047))) (node (node (lf 40134925950981) (lf 1499315) (lf 68726792233005) (lf 40134925950981)) (node (lf 47832447049751) (lf 127008023060679) (lf 8523800663) (lf 47832447049751)) (node (lf 35736342732817) (lf 50583441014804) (lf 3277089) (lf 35736342732817)) (node (lf 468400752277356552) (lf 12913288357932669026334) (lf 123156845821996) (lf 468400752277356552))) (node (node (lf 112710479126669) (lf 16577405111) (lf 69826438291503) (lf 112710479126669)) (node (lf 101715094462613) (lf 8560262142083443769480) (lf 68727664902236) (lf 101715094462613)) (node (lf 123705863938193) (lf 5973401673) (lf 3178833) (lf 123705863938193)) (node (lf 130303739076749) (lf 123709890961617) (lf 1572928) (lf 130303739076749))) (node (node (lf 9731940489) (lf 12953510063) (lf 132507192107217) (lf 9731940489)) (node (lf 14698127515) (lf 13758931085) (lf 69827176546398) (lf 14698127515)) (node (lf 3020202019) (lf 14967087323) (lf 3219847) (lf 3020202019)) (node (lf 35737416622121) (lf 9076870068535266394310) (lf 126458870415456) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 1925227) (lf 4630814725)) (node (lf 1946361877) (lf 1613893) (lf 2007219) (lf 1946361877)) (node (lf 14966595743) (lf 1728595) (lf 3326211) (lf 14966595743)) (node (lf 100617059377319) (lf 139103322218701) (lf 105564391079976) (lf 100617059377319))) (node (node (lf 84122371432581) (lf 1466515) (lf 132507057873069) (lf 84122371432581)) (node (lf 100615582834835) (lf 1646665) (lf 17114783975) (lf 100615582834835)) (node (lf 53330676293649) (lf 4353827965996922093590) (lf 3178801) (lf 53330676293649)) (node (lf 8560118009301034123428) (lf 140202833862815) (lf 138550008840236) (lf 8560118009301034123428))) (node (node (lf 253969) (lf 106115288719529) (lf 132507192090799) (lf 253969)) (node (lf 119309428007061) (lf 1925325) (lf 141304224653533) (lf 119309428007061)) (node (lf 123708011454617) (lf 729113) (lf 3277149) (lf 123708011454617)) (node (lf 1062946280693858444) (lf 9445746397716005191840) (lf 139650862661696) (lf 1062946280693858444))) (node (node (lf 14027071633) (lf 1499311) (lf 132507057660081) (lf 14027071633)) (node (lf 1286173) (lf 8707854109071898083468) (lf 141304359002337) (lf 1286173)) (node (lf 10773096719422698307588) (lf 14967070875) (lf 1245208) (lf 10773096719422698307588)) (node (lf 35737416605713) (lf 9076870068535266164902) (lf 1884262) (lf 35737416605713)))) (node (node (node (lf 10000375941) (lf 132504104607913) (lf 16040943787) (lf 10000375941)) (node (lf 172037) (lf 112713432342661) (lf 1859763) (lf 172037)) (node (lf 1302679) (lf 14698602707) (lf 3211535) (lf 1302679)) (node (lf 127005875298467) (lf 1135030266232520908) (lf 1376296) (lf 127005875298467))) (node (node (lf 92919001391241) (lf 294932) (lf 132507057627309) (lf 92919001391241)) (node (lf 118208171532435) (lf 3837319128084159954952) (lf 16577781943) (lf 118208171532435)) (node (lf 123705863954589) (lf 9076770979996205891734) (lf 3260743) (lf 123705863954589)) (node (lf 8560118009301034107016) (lf 53332690051105) (lf 123157516910646) (lf 8560118009301034107016))) (node (node (lf 1433745) (lf 105565532897448) (lf 140203773485287) (lf 1433745)) (node (lf 7969714099905612644488) (lf 6241787981) (lf 140754468896988) (lf 7969714099905612644488)) (node (lf 11476967587) (lf 119311441666201) (lf 3309933) (lf 11476967587)) (node (lf 11879702695) (lf 15772475619) (lf 139651399532616) (lf 11879702695))) (node (node (lf 1543675923) (lf 2089119) (lf 9445818464107209818288) (lf 1543675923)) (node (lf 720662262378037388) (lf 53331750395921) (lf 141304224686273) (lf 720662262378037388)) (node (lf 92370051022980) (lf 68725987057755) (lf 92369446043676) (lf 92370051022980)) (node (lf 62125695639569) (lf 7047274569) (lf 138553901154406) (lf 62125695639569))))) (node (node (node (node (lf 141839281831940) (lf 106114751783085) (lf 132506789404873) (lf 141839281831940)) (node (lf 10403111059) (lf 4362469408) (lf 1007715) (lf 10403111059)) (node (lf 2214846487) (lf 132505178579145) (lf 3162371) (lf 2214846487)) (node (lf 30239724216359) (lf 6510321693) (lf 123155772080156) (lf 30239724216359))) (node (node (lf 13221798021) (lf 450611) (lf 68726792478765) (lf 13221798021)) (node (lf 1237015) (lf 56630687899719) (lf 974935) (lf 1237015)) (node (lf 53330676293663) (lf 50583441129540) (lf 3211543) (lf 53330676293663)) (node (lf 26940786663461) (lf 69825498701855) (lf 100067101294636) (lf 26940786663461))) (node (node (lf 900803498022609028) (lf 64874877337622) (lf 69826572574767) (lf 900803498022609028)) (node (lf 1253401) (lf 7969930299079227113608) (lf 8523833451) (lf 1253401)) (node (lf 106113677893785) (lf 5973401625) (lf 3260747) (lf 106113677893785)) (node (lf 1053937981860438178) (lf 436899747296051232) (lf 109964048269376) (lf 1053937981860438178))) (node (node (lf 5435957257) (lf 1581231) (lf 508967238012370992) (lf 5435957257)) (node (lf 1269787) (lf 14832771277) (lf 572024230805094494) (lf 1269787)) (node (lf 1351717) (lf 1794139) (lf 3342703) (lf 1351717)) (node (lf 1958063) (lf 61029808136231) (lf 138552827412566) (lf 1958063)))) (node (node (node (lf 10872832132) (lf 132504104607919) (lf 131957033582760) (lf 10872832132)) (node (lf 1946329107) (lf 17248559281) (lf 2023669) (lf 1946329107)) (node (lf 6375596055) (lf 132505178546321) (lf 3252619) (lf 6375596055)) (node (lf 10847144907794660253730) (lf 139103322218715) (lf 138548935098396) (lf 10847144907794660253730))) (node (node (lf 40134926016521) (lf 12282388643) (lf 13429734148749316948012) (lf 40134926016521)) (node (lf 10256632915856673923090) (lf 14362935495) (lf 8523800631) (lf 10256632915856673923090)) (node (lf 53330676293661) (lf 1761367) (lf 3178789) (lf 53330676293661)) (node (lf 92919941079177) (lf 123710025195735) (lf 1409068) (lf 92919941079177))) (node (node (lf 95118293049477) (lf 12282290327) (lf 13503521126143666995246) (lf 95118293049477)) (node (lf 119307280507029) (lf 8560262142083443753096) (lf 8389607532) (lf 119307280507029)) (node (lf 123708011454621) (lf 6510288969) (lf 3211601) (lf 123708011454621)) (node (lf 792728653582860428) (lf 123709890896033) (lf 126456722931776) (lf 792728653582860428))) (node (node (lf 10805715081) (lf 12953510047) (lf 132507192107185) (lf 10805715081)) (node (lf 14698143899) (lf 15906611405) (lf 69826908110942) (lf 14698143899)) (node (lf 3020234789) (lf 14832853203) (lf 100065759117336) (lf 3020234789)) (node (lf 62126769446959) (lf 9076870068535266394278) (lf 131956428636256) (lf 62126769446959)))) (node (node (node (lf 10000343173) (lf 132504104607917) (lf 7449976939) (lf 10000343173)) (node (lf 204821) (lf 5167980613) (lf 2023651) (lf 204821)) (node (lf 10671579287) (lf 712787) (lf 3350935) (lf 10671579287)) (node (lf 127005338443943) (lf 123709890863261) (lf 109962437656616) (lf 127005338443943))) (node (node (lf 92919001325701) (lf 409636) (lf 139104127639725) (lf 92919001325701)) (node (lf 118207768879251) (lf 3837319128084159971396) (lf 17114783959) (lf 118207768879251)) (node (lf 87045020344130017658339344) (lf 9076798002144061571270) (lf 3178821) (lf 87045020344130017658339344)) (node (lf 8560081976655523119240) (lf 1144037465621479582) (lf 139649520484396) (lf 8560081976655523119240))) (node (node (lf 385055) (lf 106115288719513) (lf 140203907735783) (lf 385055)) (node (lf 119309428072601) (lf 1925339) (lf 139104664527069) (lf 119309428072601)) (node (lf 123708011454609) (lf 6510288969) (lf 3277151) (lf 123708011454609)) (node (lf 3288719399) (lf 9445746397716005126304) (lf 1638472) (lf 3288719399))) (node (node (lf 14027202705) (lf 1499295) (lf 141303419314353) (lf 14027202705)) (node (lf 86322065875085) (lf 1712209) (lf 141304359002305) (lf 86322065875085)) (node (lf 95119098552483) (lf 999920078253867162) (lf 131951596797976) (lf 95119098552483)) (node (lf 62126769446957) (lf 9076870067985174806694) (lf 1966192) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 132503030800529) (lf 15772442795) (lf 11074117765)) (node (lf 86321931657363) (lf 13691846853) (lf 1728691) (lf 86321931657363)) (node (lf 1826975) (lf 14430134419) (lf 3244303) (lf 1826975)) (node (lf 127005875364007) (lf 1826911) (lf 126455112319016) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 1499191) (lf 139104127393965) (lf 110511187435657)) (node (lf 118209782145171) (lf 128107668906183) (lf 16577650871) (lf 118209782145171)) (node (lf 106113677910169) (lf 9076798002144061472918) (lf 3342663) (lf 106113677910169)) (node (lf 11745468587) (lf 53332689952801) (lf 1490998) (lf 11745468587))) (node (node (lf 11678236816) (lf 101717040758936) (lf 1144046262788374702) (lf 11678236816)) (node (lf 7969822190145161576596) (lf 7315529805) (lf 140754468831452) (lf 7969822190145161576596)) (node (lf 15235063971) (lf 123709622395033) (lf 3211631) (lf 15235063971)) (node (lf 1450159) (lf 15504007331) (lf 123159664394326) (lf 1450159))) (node (node (lf 3422740499) (lf 1144019870683611294) (lf 9445818464106941382832) (lf 3422740499)) (node (lf 990879889489084564) (lf 62128917192777) (lf 141304224555201) (lf 990879889489084564)) (node (lf 94569074278532) (lf 53332555816989) (lf 94568469331996) (lf 94569074278532)) (node (lf 62126769446929) (lf 7047274537) (lf 138554572243056) (lf 62126769446929))))) (node (node (node (node (lf 1204357) (lf 132503030849709) (lf 132506789404841) (lf 1204357)) (node (lf 7748434236364146507923) (lf 4362469408) (lf 1007699) (lf 7748434236364146507923)) (node (lf 6375612447) (lf 132506252353741) (lf 3187075) (lf 6375612447)) (node (lf 56628540153895) (lf 8389369933) (lf 1277980) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 417827) (lf 68727060930637) (lf 7231862348606289805445)) (node (lf 47832447000599) (lf 179227241021511) (lf 974903) (lf 47832447000599)) (node (lf 35736342732825) (lf 50583441129492) (lf 3277079) (lf 35736342732825)) (node (lf 468400752277372964) (lf 69825364418591) (lf 105564659515436) (lf 468400752277372964))) (node (node (lf 86321394720901) (lf 12416639143) (lf 69826438324327) (lf 86321394720901)) (node (lf 396334361072549908) (lf 8560226109437932765320) (lf 8523833435) (lf 396334361072549908)) (node (lf 123705863938201) (lf 6510288983) (lf 3293515) (lf 123705863938201)) (node (lf 1417261) (lf 123710025212121) (lf 117660629778496) (lf 1417261))) (node (node (lf 3288604689) (lf 1581215) (lf 508966138500743216) (lf 3288604689)) (node (lf 10671595675) (lf 14832738501) (lf 69827176611950) (lf 10671595675)) (node (lf 24741763391523) (lf 6376104027) (lf 3252619) (lf 24741763391523)) (node (lf 1450033) (lf 4353927054535982596134) (lf 139652339056726) (lf 1450033)))) (node (node (node (lf 1089541) (lf 106114751766697) (lf 128108541313192) (lf 1089541)) (node (lf 172051) (lf 141300197695665) (lf 2007267) (lf 172051)) (node (lf 423355959239458838) (lf 132506252353681) (lf 3260675) (lf 423355959239458838)) (node (lf 100616656707747) (lf 123709890977949) (lf 139648446742556) (lf 100616656707747))) (node (node (lf 9740061028098951421956) (lf 12282388627) (lf 13429788191944845393964) (lf 9740061028098951421956)) (node (lf 10256777031044749778962) (lf 15436677319) (lf 7986798647) (lf 10256777031044749778962)) (node (lf 35736342700049) (lf 4353854988144777773126) (lf 3309861) (lf 35736342700049)) (node (lf 101716168335497) (lf 140202833862875) (lf 126455380754476) (lf 101716168335497))) (node (node (lf 112711552966797) (lf 16577388711) (lf 132507192090855) (lf 112711552966797)) (node (lf 119307817394327) (lf 181426532859980) (lf 8389607516) (lf 119307817394327)) (node (lf 106113677861009) (lf 794713) (lf 3178845) (lf 106113677861009)) (node (lf 1062946280693907596) (lf 9445746397716005191888) (lf 131954281152576) (lf 1062946280693907596))) (node (node (lf 11879456905) (lf 17114341551) (lf 141303419347153) (lf 11879456905)) (node (lf 14698111123) (lf 14832738445) (lf 1153061708850118878) (lf 14698111123)) (node (lf 2751766533) (lf 14832853147) (lf 105563317338136) (lf 2751766533)) (node (lf 35737416605737) (lf 8781695141208057757862) (lf 138553498501216) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 132503030833297) (lf 16040960235) (lf 11074084997)) (node (lf 1946329093) (lf 4899512325) (lf 2023635) (lf 1946329093)) (node (lf 1302683) (lf 745555) (lf 3178761) (lf 1302683)) (node (lf 127005875314855) (lf 139103322218653) (lf 117659019165736) (lf 127005875314855))) (node (node (lf 110511187370117) (lf 409620) (lf 139104396091597) (lf 110511187370117)) (node (lf 100615985504407) (lf 3837283095438648967176) (lf 17114783927) (lf 100615985504407)) (node (lf 87046200935750735069642768) (lf 8191327264458147414166) (lf 3211591) (lf 87046200935750735069642768)) (node (lf 8560118005452542083208) (lf 1144036915530088606) (lf 105565330604086) (lf 8560118005452542083208))) (node (node (lf 148437157003280) (lf 101717107875993) (lf 132507192058031) (lf 148437157003280)) (node (lf 119309428007049) (lf 15705260236) (lf 1153060609204256988) (lf 119309428007049)) (node (lf 2617548835) (lf 123709622509769) (lf 3318163) (lf 2617548835)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 126457259802696) (lf 7449485359))) (node (node (lf 7674638256168252833928) (lf 2089143) (lf 9445818464107210014928) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 53331750395977) (lf 141304358904033) (lf 121506572230805)) (node (lf 95119098552453) (lf 1810525) (lf 138548666662936) (lf 95119098552453)) (node (lf 35737416572945) (lf 1908841) (lf 2064508) (lf 35737416572945)))) (node (node (node (lf 13221601413) (lf 132504104607889) (lf 1071986469458690218) (lf 13221601413)) (node (lf 86321931657349) (lf 13423386756) (lf 1108019663920054450) (lf 86321931657349)) (node (lf 1318945) (lf 119861130453138) (lf 3260687) (lf 1318945)) (node (lf 819750800968704162) (lf 69825498701915) (lf 131952670539816) (lf 819750800968704162))) (node (node (lf 110512261177481) (lf 30239925518358) (lf 1957999) (lf 110512261177481)) (node (lf 819742003801809042) (lf 128106595147913) (lf 8523849851) (lf 819742003801809042)) (node (lf 123705863954585) (lf 9076798001593970114710) (lf 3162443) (lf 123705863954585)) (node (lf 11611234467) (lf 436900847076180048) (lf 131953610063926) (lf 11611234467))) (node (node (lf 1187857) (lf 1400987) (lf 1974385) (lf 1187857)) (node (lf 7969822186296669536392) (lf 6241755205) (lf 139104597410012) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 123159866687688) (lf 3244399) (lf 11476983971)) (node (lf 11745452199) (lf 15772442787) (lf 1753174) (lf 11745452199))) (node (node (lf 10134659219) (lf 1581121) (lf 9445818463007429755056) (lf 10134659219)) (node (lf 990879889489084556) (lf 53331750363153) (lf 141303419248833) (lf 990879889489084556)) (node (lf 94569275629700) (lf 8389369947) (lf 100066027552796) (lf 94569275629700)) (node (lf 91880723694654925561987088) (lf 7584161865) (lf 139654083887216) (lf 91880723694654925561987088))))) (node (node (node (node (lf 1335429) (lf 106114751783081) (lf 128108608430249) (lf 1335429)) (node (lf 1220629) (lf 12953526449) (lf 1007667) (lf 1220629)) (node (lf 2080595991) (lf 132505178579089) (lf 3195139) (lf 2080595991)) (node (lf 30239724199971) (lf 8389369885) (lf 126454307012636) (lf 30239724199971))) (node (node (lf 1122313) (lf 417811) (lf 62129722466349) (lf 1122313)) (node (lf 47832446984211) (lf 179227241136199) (lf 8523800679) (lf 47832446984211)) (node (lf 53328528777241) (lf 48384015106068) (lf 3178785) (lf 53328528777241)) (node (lf 468396903785332744) (lf 12913153249393756520478) (lf 117659287601196) (lf 468396903785332744))) (node (node (lf 95118293082253) (lf 12416639127) (lf 69826438324271) (lf 95118293082253)) (node (lf 396334361072533512) (lf 8560262138234951729288) (lf 2072701) (lf 396334361072533512)) (node (lf 106113677893777) (lf 53332287348761) (lf 3342667) (lf 106113677893777)) (node (lf 130304007577765) (lf 123710025212113) (lf 123158187999296) (lf 130304007577765))) (node (node (lf 5436219409) (lf 2089153) (lf 132507192107241) (lf 5436219409)) (node (lf 10537361555) (lf 15906480325) (lf 69827176611934) (lf 10537361555)) (node (lf 2751766563) (lf 4501428942933745877018) (lf 3187075) (lf 2751766563)) (node (lf 35737416622125) (lf 131407143297191) (lf 1835104) (lf 35737416622125)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 131957033337000) (lf 2483101701)) (node (lf 1946361877) (lf 1153027619828400288) (lf 2007251) (lf 1946361877)) (node (lf 1319071) (lf 1008921229187940496) (lf 3285391) (lf 1319071)) (node (lf 127004935774371) (lf 139103053766813) (lf 94569274638376) (lf 127004935774371))) (node (node (lf 9740205143287027277828) (lf 1466531) (lf 139104396091627) (lf 9740205143287027277828)) (node (lf 10256777044238889312274) (lf 15436792007) (lf 7986667575) (lf 10256777044238889312274)) (node (lf 53330676293657) (lf 4353854988144777773078) (lf 3309863) (lf 53330676293657)) (node (lf 6789194545579406164104) (lf 140202833862871) (lf 131952938975276) (lf 6789194545579406164104))) (node (node (lf 918828891648401540) (lf 9076626847213796245654) (lf 140203907735787) (lf 918828891648401540)) (node (lf 119307280490633) (lf 1794253) (lf 8389492828) (lf 119307280490633)) (node (lf 123705863905425) (lf 729161) (lf 3244381) (lf 123705863905425)) (node (lf 1062944631225090188) (lf 8302034753247350751392) (lf 138551351017536) (lf 1062944631225090188))) (node (node (lf 11879587985) (lf 17114341535) (lf 141303419347121) (lf 11879587985)) (node (lf 981871590655615122) (lf 15906480269) (lf 141304359002353) (lf 981871590655615122)) (node (lf 3020201989) (lf 14967070931) (lf 123155503644696) (lf 3020201989)) (node (lf 62125695672361) (lf 9076843046387410583718) (lf 139653010145376) (lf 62125695672361)))) (node (node (node (lf 13221568645) (lf 106114751733905) (lf 15906726059) (lf 13221568645)) (node (lf 237589) (lf 1459208065542299652) (lf 2023603) (lf 237589)) (node (lf 14966579355) (lf 679955) (lf 3162383) (lf 14966579355)) (node (lf 100617059360931) (lf 139103053652125) (lf 123156577386536) (lf 100617059360931))) (node (node (lf 110512261111941) (lf 3355738132) (lf 139104396091565) (lf 110512261111941)) (node (lf 118209782161559) (lf 3837319128084159971336) (lf 16577781975) (lf 118209782161559)) (node (lf 88521357631641) (lf 9076798002144061571222) (lf 3227975) (lf 88521357631641)) (node (lf 8560118009301034123400) (lf 1843297) (lf 117659958689846) (lf 8560118009301034123400))) (node (node (lf 1302673) (lf 106115288604825) (lf 140203907735727) (lf 1302673)) (node (lf 6789122479188201341064) (lf 5436448837) (lf 140754468897004) (lf 6789122479188201341064)) (node (lf 11208532131) (lf 123709622509721) (lf 3342687) (lf 11208532131)) (node (lf 7449468967) (lf 9445746396616225063072) (lf 138551887888456) (lf 7449468967))) (node (node (lf 1204243) (lf 2089135) (lf 9445818464107210014896) (lf 1204243)) (node (lf 121506572230797) (lf 62128917192781) (lf 141304224686305) (lf 121506572230797)) (node (lf 94569275629730) (lf 6510321755) (lf 139648178307096) (lf 94569275629730)) (node (lf 62126769446953) (lf 7584161895) (lf 2080894) (lf 62126769446953)))) (node (node (node (lf 11074183301) (lf 8855301943827497287824) (lf 68727060930667) (lf 11074183301)) (node (lf 83572884127876) (lf 13691822212) (lf 2064629) (lf 83572884127876)) (node (lf 35736342749213) (lf 6241853461) (lf 3293455) (lf 35736342749213)) (node (lf 1035923583082487970) (lf 69825498701911) (lf 138549740404776) (lf 1035923583082487970))) (node (node (lf 110512261243017) (lf 64874877435942) (lf 69826572574827) (lf 110512261243017)) (node (lf 963870386419859607) (lf 119310502109321) (lf 8389615723) (lf 963870386419859607)) (node (lf 123708011454623) (lf 1777753) (lf 3195211) (lf 123708011454623)) (node (lf 15772000427) (lf 436900847076180000) (lf 138550679928886) (lf 15772000427))) (node (node (lf 2214731785) (lf 11946770586) (lf 62129856716849) (lf 2214731785)) (node (lf 7969822190145161576584) (lf 7315497029) (lf 2089087) (lf 7969822190145161576584)) (node (lf 12013854883) (lf 123159866687640) (lf 3285391) (lf 12013854883)) (node (lf 1433771) (lf 128658297348258) (lf 126458199326806) (lf 1433771))) (node (node (lf 10403094675) (lf 532528) (lf 1007735) (lf 10403094675)) (node (lf 990878240020267148) (lf 62128917192721) (lf 1157564759124345056) (lf 990878240020267148)) (node (lf 1368103) (lf 6510321741) (lf 105563585773596) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 7584161833) (lf 139654889193596) (lf 91882494582086001678942224))))))
set_option maxRecDepth 524288 in
private def p2072596 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b9636e85f28947128c275462b8aaa15022f5c4650dca0bfc28c455383ee09fa287c54d0a1d13c627884ef0bd5154616f832885ef0bdc1bf83bc8a9b0c9416e83268a1f143c2a88388874f1bcc28b851d0a9a154c1d383130c560c9416e83888deb048408580c48de70c541b2832486cf0c541bb839d06cd1bc608284e68dcb119423082f70dc91bbe14880248777001c04f426b88c60eec23f4203851e09ac10146ed82d616aa2a4c16b0471141618085050a9104be09781250b051bae0f0819e8dd30ddc1bf85468dcf0bf417a86de8dcb10fc28d464f8952193a368c4a70da11b8e286851f05491b8621b84da8dbf0e741d186288dbb10d416a46d7862e0c922b0c0550ac2112a33ec2f70c5119560f6827e8a431484153456983d6107c3144567897a1a74140827f099a04141b283a700ca155e28985568acb11641ec841c892708a40de8173031a0584249824f016a09c402d8039041e06ba2afc03b061601d22aac225044e14221f8c22f04bd0fb61f6849307e115160e6843105a914de1a9867c8a5712bc29542cd8aaa0b3202ac55500a9000e2af80028a3f159429b451b8ad21952283c5690a0d145e2b38516859b151416640558a3e015228bc51700a9143628d80548007143400143a1895e0e82295c3430a551a2e1a8868a8d3f102434f44ad886612b2337c4ef0cdd18ce12886328d431014350407f81ea01fa356c689099919ce11186d48c4b12dc15483e88a570c4c052832e863f1724130852b0ce612f4356831f0c4a15f218fc4bd063d147628e80548ccf000c33385228d5b1ab42c246738b9214ac13386730b811ab61c3868c8c6f089c112816d0a11141e28380028a5718dc2e486ad0a56098a31bc5c904c218da367c3ff0be518de35685c904c61b3c2dd406f80de18da295c0470dae040407e801f01ce027a281c00302e2140c2b3852a8db7050432c46d3870e1b4a36cc3810d51081610a820500b5187e01d861e8ab70e6c273453f859a112c29f85690ab51b3e02386990dae021c36746d781fa09740e542ed85d60bb40e646d5812608d20afc15f093919ce11186728da7025c35346d18882139224ac49500a9149e02a8133092b145c2b385268677024c35342118422098a19ac335092a0cea28ec55f0a391b3e0b1860e8d9b0d341a8856e8d970bac1cc418584460612364c34d0682176a30fc30b0c3d1b1e02380f88d8b0d0434646c3812e1842360c257051d1afe189834106451af605186b98446129412046ad8d5a1ae235dc0b701b51ae61ba84cd097a17da20ac41505a91ade08c805a86670dac1b483328d6b028c19745d584d609a402d440182d616621fcc5d508020fe42cd45d58baa164a359c16b0d0d1ac604b867e8c63085c31846af891613b2356c2670b911aae266848506450cc618983308d5312f426646a78cb608d218fc223099a0c7c11a46a582e606f40e546a3837a0582350c48b091a064c22a83ea8d3f086c01e81b68d3b12f42734699808e1a6234dc6590cba1a660a081008d2f159c28180028d2b074c2304693832a00fc0db469181f603e41b582ed07311a3e19c833b06320eca346c0970d071a0c11a45478a8e0b3215bc2fd056d18d612781e10c69031e04780c68d17024c0634689890a0c92343c22304651a1611b868389120c92340c0a5095e0902298c14704c5080e108820300b507f60fe853100a9146628c805483a310ec0e8467f86260c9233ec2fb078519ee05d824e8a8315041664679824a0a0233bc0b7067119d604983268ce7182c2c64671843211f22a1c40908f9143e166850f0a85074602681d0895b06fc0e74185895a06120bec093047105de0bb800702f901fe03f836d01dd0446088806f00b519be227866d885e11d2335c44d07b20fa229ec11d050114ce11182408413082402d420b843a082c02d4297859a026414b853d0ace14ca282c5050a7a0b32334c441073e11fa333c5690a0d199615784070555198e25e84ca8cc310540f1845a822f045c1b883b289d70c4c19744e9846a1224193447f89d611fc274465f8902121c273465d808e196231cc35b0c71196e24384cc8cb309c4139805a8caf0aa419e46558a7e0b3230bc2770c2d194e11586268ca306f412f4639828a0362131c2630c71193e1cf84e68c8b097c08786448c9b080402d464b89161362324c395028a0c241ad83d682af06dc0ab81b88c8f08c4117800a8c8b077c02d464385ce0b9426a462f867e0d6c1ac862e8a7314942af85388c83043c147463f831a08ac127462f8c5e176a31ec4a50c77088c11f463984ca016a31bc1db0c6b043c02d4633840e06440db4631840e016a0bdc1b9036e055c0bd462f86260c9a316c383069a0ca2315c31306820c9a314c055059a14642b4853e8227044c04180bc8c4f08b40054625870e13322eac3fb0ba9188e02381d08a4314ec289c0550a261482310c16b0465187e02380748c3b0e042664185830a08fa30dc12f0501186618683d28c2f09e402d461582560a02285c00300aa141c2b485188a13000c28585088c270c6419e4611844608d2307c223046d18360f2827e8a23000c28985108c17025c11a460980ca07fe02a81ff0a63145c2b38530829309740e64139829204e402d4607880a06540db43a181520e84302c32f09120902301c5f107ee17ca300c1f304fd) (ReplayFast.packedGroup 6 0x4ea3b1c4a10bed1d860b682930a811d7e10e847c8ebb0b941cc413b829a04ec02d46fb8066027437d475b83d609fa3acc14100b5181e10486068eaf085430fc1410c3d1d5603984768ea70274005406f8076016a00fc14101c1004e019801301ba01bc00f81ae8ea3026c005466587e619941f5474f872e0b523a1c5f307fb0ff42e9473f88a6018a397c435060611d238fc45307d51a9620086ed0b1d1a5e08b83368cff0e3418c867e8ca301ac020464d8a02136a16cc3bf05b20f0231bc31b07b918be051860b8452093a2acc2930645152e243860a8a1707ec14241a98a2214ea0b2c1550a1500be0b2846503521a5c17d82ff0a2a00ba2a2c3750d1914c604b8324893f0e7c2754095812a08e2240c08d04691186025809d020110e60b68540886305740ce40c7824e031a216c63702f9104e0f8871e87e3150420984e487bb039c1238084834b05ac0d243cf8916135a1b7c1f10c510bc61cb82ed871e0b5216dc74504d709c402d421f8702133a0e7c1cf038d07260498570838f06f40e481c7043e09cc135820508720732135c1c9043e09cc3268275022a0984135429d847202642aa426b87ba166210fc1c7037a072410f821103960bb40b18263028e0404043860f0b75087e10f81bd0392072c0b1822e843f079413f85c8838f06f40e483f101ca071c0e68211040a087c0de83f101ca07243268598838f09ac0e385c884d7001c32882d5086217cc0e481bd07e2039432682438aa6166211ec243090208f20e7c1c7037a07241358163039e1722135c18f045f1a1c2dd41cf8c1a072a0c7c18f039e1a9413981cf040a071c10fc72f0be5073e0de8275031e001c32881c9039a15140e7840f0cc2152a0e7c0070ca206f41ed8199039215140e684b904ea0454263849f039e0aa433083f2839f08bc1ed84b9000e19440048742838f0454108853104fa0c7a0b9c08d0a0d056e1358282822b056c08a85f282b7001c32881bd0392056c133827504f2185c326805d0bea16642e485bb0de607dc25281cf02c614cc31d82830ea6183a0adc0070ca206f40e4873f0e9e11740038651037a07240e2800903ca0dbc0b1815b02e6071c3a883ff0bea17dc250806f03b6087c03982db05aa0e5c08084db05e2021c04f850105220a7411b83b70c5e0f3c32f42db8822107421e84e508c2118c26282db059b0b342ac842c8ea7026404681030e491d461b781730b310dbe0038651037a07241b781ce8e9f001c32881bd0392084439fc1cd06df1bcc2fa418f831e0dba352c1e5042209fc2c8464d8d4a083e107864c8e5f154c2e443dd8be60f742a985ca87bb1cfc2a985d0822b08bc0de825f022a07240038651040a15120e4c1bd000e1944117804d008e0b54131861707ba0fc408a865904f61cbc0f181c9083915160e684390a890bae26b82eb09b10ade01582b6812b02542aa465181d2191c328474d8db216fa3a5c16f0aa91a8e21784da892b06ec0e5416d82da059c2844135892a04d21b7c22f07b605cc351411b84be046c1b74749837e10c4226841c8cff03a41b941c187ba070221fc39f087d15a60fd8568895312a43a34605895e18121a3c4af068d0bde1a582f689270954249404384a2010a33bc4c10cfd018e2598062894712ec33b41c1845e07021b3c4c506cd0d061a084a28cf712ec33d473b89761d22312c4030c491bce21986f28c6713e437043b582ba067a1b7c1df04f50aee1b483b4840f030406f41b182360dbc1d940ed81da08c400482d30e76097a0c8c33d05760cda021c6330322081c02180150361010e02c80430c651d2618d80bb06790bf617e813107851d1e1cf864f090a0cb23a2c119049d0cc605183308e870c7424e474182d21422253c4a70892139239fc4bd0da10b9e173829e8e7b17140f985a68e77077c0e14739895614641d184e68e6f00f40dc473587d60aec1f9473387b211341f9422b84560664127401381b6004c06f4017802e0a7a041c2d30832097c04180ee8cf708b433d47318942139a397c1df03c20582396c2170ba91cae1ba84da86f70dec1ce83bc8e530d341a4c3830d190ad615c82b506920a9a045c08b04691c9e1cb843509b9189622683d90c49132e22683d907d5018e1d784f509d9017e031805f0781108e25f842309951a0611186808e4b060c0c0850a817b046405e4723895618ea0d1c223034609fa1bcc379098213320d1c23f034608ca390c1f50e3f04c414240898a3214342838555011208d238ec51902da059c11385068ad307ac2b48629097e132a03cc07901551c6e17d83c08bd70b9414f443f850611fc32781230262110c21f84c50c5217ac33e82e107791a3e19a811b0d1d1c5e26187168e33197c11f4717898a18a238ac3d9093919f617f867c868f02941a3868109120cba389c12305011c4606f80dd01430504050470d83ba1c32387c4ab0a651c360ae81c28413086c104470b8a3e1502384c48709c907060e0816089c712a41cf84e28cff0df42664343868619fa383c38106750e1e1c386a888a3114423c47058206042c1df4703889e13b2380c1e904fd152e25c83db03320faa1e7c39b079d10ae21582cd0ab10c062a583008dff10fc27244c9870a10942644657896e195a0b2c1650302069237ec12d0a191bee02580248df307b42d846f7860a0f4a379c43b05a9)) (q (ReplayFast.packedGroup 6 0x542e44073826e03e200ac045019e02dc05880cb019a02bc2cb816b0b2e0abc32a85a90cb2071c0238699001603e41c7839705aa0d7421984ad0eae05242058073002902be07780af019e02dc07780a30b1a0b62077c5f7019e02dc05180ef0b1a1652077c0cf016e028c0de804506ba163407741bd867e08ec061835d056206f2067c0cf0bcd05ae2c1808b811605ac38083dc81a319542cb40cf8bee08a406880cf008a0b8e06182e2863b18542c042e3847607020cfc313073e19a4327847f0986131422482e3033d070616c839f06821ca40e0858685b31ca42c0419f85060b640cf81e9054614fa171c123026201e2068c0cf06ba0ac4022833f0476030c06881c705c606f60bb864f073e0c4c26184c5068206f40cf812302621c0403cc7170a3a1534292807881a3033c022833f0476030c06882e38b3609162ca831303db0e7c19781c18e2601ec292871308fe0a0422481310a39034613980cf06ba0ac4022833f01a209c403781ed038203ba0fbc76f01ad07b60bb81c18ede0e7c32780d70986131408e81bd033f0a0c16c83c103ea14120bbc6550b4d034619f8045019e0d7406880d301aa038c0bb80ef073e11fc21e819f04ba197407c419f84be03a40cf41bd83ee0ffc21f419f891a1bcc20e874f0d3505de1398271034e0924077819f02ed069e07386c700b503be2ef83fb01dd05de1cf8176833f097407c81798096002a0bbc2af04be03a418e849d02ee10cc1ef417789ba135c1ba80f70a021afc1de81cd05220bcc23982c481df177c17181f70882056a071c6550b55033e1148177008a0d6415684bb049e07840cf80cf01c61ca42bc40e3801203ba067c4bb02ee093c02281e1033e0ed419f8359055a033c2c984bb038e09cc12f858f00b6038c08b80e90c0201741b3833d0e2609fc2ce848f0622079c393851305aa10442a386e90ab1033e25d8177049e01140f0819f076a0d641fc84bb04de093c0f0817f06b20ab40e3827304be016c08b833d091e05e406780f300fe136426e850108de11b403a417981ae009c37681a682ef08a406980d1008a06f4394857902ee05e20dec0d1008a0d6415680bb02f20704077c4bb04e607b40de80ef04bd07060bc80d301a201140bbc1c7009309cc122827100b605dc0e0869705e203a4080804905a905e60bc83b281df045c30980ee876718542c2417981a201141ac82ad01a612ec0bc8273091e0cf408b83b3071e03ea0bcc2ad017609cc138817900161dac02d417982f2006c07c810101d209741cb82d502ee10cc0e684d7040a14022c6c39f068115ee24f85e282570a04095816083db09fc14081ed025615ea2c5c4e508fe12f41cf85e28a730e0c3584523832a12e4203c64f090a18bc1974045808a1722110c0a30681011602281b704420d720dbc255032a00fc203860d036d088612a8195097202dc33d824f045608841408235023a021c269c0d70066002a1a4c3490afd011602285c88953140426c4045808a179a21cc583011605ac1eec2810647047c094850c82d705b404a408b844e022a055c3bf05b20ddc28d4045808a0d6415883e1067e08ec061816b015e1c4c39480ab0b010a7604682df087208ca0b5c04502d6168432a85b30cb21d5c2a985fc82d70cfc389835905620f8411d80c302d61654055c39f0e8e0d04152853900f701e4055807b046905ae19f835907c20a0438082b1024604c4371874702d6154c171416b8b4e14340b5829d0c410b8e2f087570cb10b5e1cf864f09521afc1de84c3098a0a9416b870a8337066430a858c83331ca40b0c6d90b15025604a8232808b011404240af8e521632034c06909b10216394858480d3137421b8500808b17dc1ae80b70332011425c835d016e02bc2488631033603540424045815e12e41ae80b7092218c40cc8491091a01140e78160808b02dc02280d700d21962022c48f09220f74005848d0cb201143b5810102ee0e3c1cb84d305aa1d240df8743039a10740f2843d02b617ca057c35d016e02bc0ccc0d1013602740cc422b897208aa0ccc4b90c16066400540af8eda034c06a80af010b02140e786d904fe1be42cf4085897202140058659008a040407c836d07320b8c3068074815f131c3b680d306ba0cac19f8229064602bc1ed811502c305dc0b04323845218da057c23b01860c8c380862b044a089c005800d0cb2017402280f901c6141c2918519015e0e8c091810c8c5708cc0b1800b0ed61962191c2290972164c005800d0cb2011408080f906ea0e3c1cb80e305aa0d9c20883d90e2a1bbc1888163064608cc149862a83370d7405b84b904de093c06b819b033209cc042805b0ee700c4005476d86ba02dc11484b904de093c06b819b033209cc02d8069806201a43b6800a84df03341374771845212e40e786590ede011c0a0869901f20e3c1cb80e7063a1c5416a476f81361d4a042c2290162039c04286310d211db607380f88ddf12e424e8659062200c402286ef064505860cc81610382097434b476b828200c4022829b820200941cb829a8d2f0bc407d463181a609be0a0863481770c6c05d8085022e1cea116c22d063602ec34b8084802b005401182c484db039c042413b89e609b412b813b04de18c41474763894a1d8c2dd4769813a1d923b3c09d00621d960a080d88ec709d43b1426984d2) (q (ReplayFast.packedGroup 6 0x1260ca84b904aa02dc33d863f0026002a00dc01b09760b8c00d801f009200e432c4049897617741cf83410146007c12a801504e6037c1388758807f1024035401b8766007c12a8015009200fc03785f100f209c4139805b0282037c051801a80f3095405b80db0c7e1d4a037c0b101360372024c015055a01242ee85f10ba60e7c1a282a3019501ae18582c8809302dc347401f803e00542e385970116160c13980490b5209c40e786590ede01e4050404981a2171a00fc5c90092007c043834d0e5215e404e809b0016073c0a44049803e021c3808721046a1c4c38e8238803f1664394801f068a0e7c11d80c309d61c4c380807b0a4a1c8428e401f8b0a08a40378015015e131c024827302b601ac05881770cb205ec00f40af8336005425d80b7045a02bc32a86d904e216c40c7800b00961d9c02d807381ca01ca057c0b70169012602485df02ee131c1238271031e09cc057800b0db6069a057c0050cb205ec3b4404984e6131c25d80b7045a09c402d814101b200c40058115009101be00a806f0b8e02bc2cb83e10116160c32a876f038e16a2057c59707c2022c2c186550b52071c03c865904e209cc050c141034e1dcc07040798cb209c41398141034e002c01882470ed101be03c859102ae01bc2e2816b015e15fa037c15701920f8400a84bb016e1a3c15680b709760f8430580f70012001c0cb827300b601bc05080de81b712ec05b868f02b6037406d82ac82af01e400a80c90452056c2e2839f0452056c2e28341014609cc0354079802a0f8406481990d9201e411d80c3048a021c1f080c302ae0c743b781c70a92169a0ccc4bb016e1a3c07b860b055a0024003819704e6016c037871081b700d4329406b81ba036c138806b00b505ee32c81150ee5056e25d80b701ba036c03586348177019c1e040b5817602d2064c15b019216441a6834902d7021c1f0809d0136002c0e385490b4903261a6815b010e0f8406487290af2027404d800b038e05260b584e702921a0a064c085018608ec1a6815702b6032404383e1002a027404d817b0ede071c0bb417b89760d341f0827304e2002c02d81c700ba05ac273839b053a0cdc188854c82d7121c352823682b701e40ad80a3016e16342e2415b80f20d3400a824902b615fc04b8383015e0c942e28311090a156c19b415b87c2005405d80b50b8605ac2e24079869a01e205dc27304e2016c037876480f302ec1cf83130d6a02ec3a382a3073e0d0418980150476030c0ad859304e609c4037864f0cd211fc06c8449023a01e40f683c082b7030c11d81578e8e0e7c0cf83408177177400a83e1016a02ec139827100dd02ee05b853d01b102d605b82ad094606c419a40158bee00542f340ab850209fc03281e70269011605d81ae802b005412a8045067e02d4055839b073e171425d80b706b218fc156833d0e76126c188800b02ae0662055c0b50156028c05b83410b8902ae05a80ab0afe056c0bd40cb81960cb20bdc5c5067e14e2055c0b5008a172c00a815b0b8a0d7401f82550cd217341388409036a09cc104805b0c3e05ea03cc4c300f21c14081837f01560c041e041b58066027405d80d7035f04dc02d415b808a0d6415684bb002a0cfc17a815b033315fc1c1853082b7095425d822904e209cc02d863f0176055c3a840cb890a139a05dc0390282035a05ac0b5008a032c05a80bb06b206640cd839f0442056a0cdc6d90bc5056e00a8359007e0954138815b0ede035c0c6c1370eb1056e138818d04e6016c34f858b0d3a11042fd4157813a066a05ac015017606d405880b5008a0d640518157019a006a0abc58d0bbd006e0ab839f007e0954138805b003617841fb8441073e0954368815b037a079439e817f035e124c0ba800a82af0954135834100361784220847e803700fc20482090abe055c0dc801b001506d605d8359008a08ec06181b5038107b60338282836b005412a80bb007e1b6c06b809d0136021c0f68359067e09c4139824d036a0e7c005849300b6169c34f81f58c0217820dac48b0cbe139c11b848502c60c940da8375081212a20f6c0bb002a01141148359007e095419f80c3049e06340fb82d903ea0c4c11d81ec83ef09bc0fb40bb808a02ec043835d016e12ec19f82ad05ea0c9411a82810772197a17ac311090a156c19e40bb845202ea14ec4e5094e111436f41bd890613841f240bb802a09541ae80b70976093c0c68045055a02ec0de800a83eb1ca42c341bd806614f406b419b816e12ec12a824f04de02ec0c684d282d70a8c3a3414987720a0207bc6eb0c15032e36c85f8802b005406585d10b8e033e36c85ce8197005402280cb0bde17a42cb85ed097a129c21c85ef0b2e17a406180cf0bb603c425e84a70d3a0e94077c27f050207d409a40cf8bd217bc25e84a70656159a065c0150336005406585a10db2167a065c015008a032c06785ff0bca18741c086a7090e12fc26086bf053a133a067c33f0476030c36c85f90bc615ec0cf874681970d6400a833f019617fc2ec861d07021a9c24384bf09821aac04687610465032e00a86d9008a032c19f83590bae17e415680b7097608a40e386310ede02ec005804b02020dd4067839b067a0c6434886cb01ee18340a440cf85fa0efc1de84e708fe048c17a84490e2d032e36c86550b6102be1c186c4802b) (ReplayFast.packedGroup 6 0x17d203bc3870be900ae25e84a1001a01dc01540ad89ee1922050c4a100a501361cf83468053105c12f40258ec60092009c0290025003600680a101260132050c6790019013600684a106a202b402983b7009a131c06d409586aa0ab2026c45d00671284050400d89421174050809500a60e542b8814501ea137c006855304fa180435c80a300660132035c1550c1d013606e858e806716ac02681cf00160514019809d02ea18e40354095812a161207ac4df00a61174050800d012a09f42be856b028a0e5430085a301bb01340e780dc8197040c3788487048102d62218183016902de08481070cbe090204ac097001a18442dd400f810e0d5c35d400d88ba0284007860100a615c41218229076e003404a827f03d607ec140825504fa16b425c8195019604d41278103016e0d0439e400f88ba003a065c28104fe0194065401f82de007a078c09902e5011625e8044807f00f401f40ef876e1b32072c1dd086102562638585072a045432c876f0d31003e00780950ae209fc0f2825507ea180c3498742812b0ffc2cc400f8ae2090c13f8097046a121c36884e508be025c11a822504720a0408f827f03d607ec0f981a100aa144c191852d0a7605c400785f1012a06dc15a85d281bb11840054095812a021411a40db808a139c37a80da819f024c1a8823502fa12240678011064d034e09280910189028605085f4801b014c1db844109ca11fc13f8281090e04140fd81eb001a08d2050c0d301420684015c4bd09ca014c1db802b04fe07542b3402b8d520df41c284bd0d3a139413f8281074a07540158608819f089406740ad825a142a050c0a1015a17ea022c4c3098a011206dc4e509ce110c1d340ad8aa6167a022c48500890286069859d0142034c2ce808b0b12014c2b981450ae6162432a86a90b5e0dd40e7876f0159034e25e86a909920df413f82810de215a2056c1cf015901de03b84e6819f155404480bb0a1502861408701014202ea066c03100e9032e08281348177048437e40ad81f604040738178814310b436a40858022155203bc70105020414077406f8c860a7a034c40904121cdc02d406783aa07fa029c4df04fa0092024c011065101162878688804b00942e4402b88460dba012c025000600ac2b785ed01261b3411a84bd067612241be8385047219d433180110aaa0fc2015c61b0db215d2012c003004a15bc04986cd046a08e434184890a9a19d40088555005604bc140402b8a9e131c078838906ca197a012c61b000615c2009c02b0e49000e00185d10bde004c2e08223046a1c4c343801b8132023400d401f82d2037200dc27f050218ec03281d302c9000e00980030b72088c2e380c30a661c8c13f8281046a074c0328103001b025c09a40038006028400980cf003e0d343a6801b001a066a00dc74d00ce04ac387801b014600cc04e804b02ea1d9c0248024803f007c361874c803f033c3a6833f02c2019c00f801b006602740258175008a014a00fc33f06ba0ac400f819a80a7058403380530035019e36c80db0b61006e00d81cf0015014e0ba80248093047409b828300b6079424a400380061722006c39f00921c62001c0cd00ee131c050801301860d3438787230146014c06d80490b4e0b6408a804d001a1dbc0058003006605d4025837501b212b407f811d01d20a0c16a81e503a101261a6839f0196007c1d0874708fe04c415181d701760122029c0cd0e1e028c03b801300a61244245848f066e045c08d40538656033400980c300a60034001837500d1000e1a687230e1e02bc38280ad000614940c3851d02620a0c03383c280a70cac06680c301a616aa00fc39f003e01ba001c5110006141c29280ad00a60144382873909861ba203bc0cd01ca0cfc26380a100261a1c00681630e4607140d080f500ee023418b83270522021408a86fb00150036263800d010a0454026800a81eb055428140e58b56172419f80da81a7088c140823502460264046870f0d0e02b40b48666819b004c26380a10e5203942be85a3022a01340058175013a012c25682f102021a6409b80f500b5011606680d3008a03d6100849481cb0d3406d85b481bb141c209851881b71c4c13f828103ce07c4286851901b60dfc1dc871709cd036e341809902e603462aa81690465032e1a2839f0e62121c24284c3098a08fc1d0832d08fe0f040eb83e3019319f4225853f0ac60be428940bb88fe139c22182f70e2d02be04686d6809b026c11880e704be06fc0dd80af01f203ec02682ec816b1c2411f401b8136006a058c0970d0a0c9418b816c814302842cc401b846202cc00d40a181421722057c10f04f5028600981a30b7501ee03280ba80f31b9c159406f8e8e193c15284c3098a0b5c29a837f0a3501ae025829a80931cc423f84c30ac10096025810101f200941b6875c803f1cc4243823f0e8e0f8c23f401b863609b2009c0130bed005611384808027179c03580cf00d6007c00a801b00921b240cd80130146127a009c19509720954115824f0026189a035c5c900d6006c00a801f00920c741a2839f003e0954291406b802a007c00d804900d6095425c8049032a123424886650e8a078c02d80390282181c070866108b6193420c80f504bd01ae364819509720954035839f080d01ae0ca84b904aa08a416d87450ee200e42d3860703e9)))) (q (q (ReplayFast.packedGroup 6 0x1b7c31485290e360dec099400f84c215b400782750aed043633b84cd099e1aac35684bf05be0a5a05bc3a30e0a02dc065810c81e3135c245817c81b700342b840c9840616aa054c2130b55029e09181310a31026e3aa82108127071c0ea4049815e141c07880490c1d0226098808880f7053410e807480e3055431e406b803a0b2a032c76309c9017e049812d02920aac0a2402381ba008c034405584ea17da028c14f027a016a015c34d070200aa026c0710c2d00b60f880da8033026c30b827704f205040d3401381f6006407e4001809a0e7c1a284a50c0a193c23f865f0152029c24284c5098610f411f832d02fe075c15083e3027203241fa83bd00a2145c02a80650e2e145429782dd0572004c0168001031501461cf84a5068a193c262847f09861814054865f047e075c242832d07c603241de817f087a0a8409c83f5014e014402f82b905ba1504190829500d61422028c051073e0d14327847f00f6121426284c3065a032415283bd0a6a147c28d855d05c21194225407b873e01ea07bc1bb01ed02ae1858262808b011400a80aa805719dc26686ab099e196c25f82df005610aa07bc5d502a603da0f6c1ed03f504fe09f815300b506ce01e81b283ff07cc0e882d4835f06ec0a9813f045105960b281ae81e71abc26b409f83a607da040c1b7045900a6079801905de027c04080ed00520b52038c1ff00e207ea0eac4b303aa1c0a116c1d109b508ae0ea84ec8453016c105817108f501962578064816b12ac05a40b7895602da059c359016503de12880f6800713e40014227876e13fa110c3b706bd085e1db839884230edc187420787aa179a100c3d30bcd07fe1e885e683f70f342f341f787ae179a0a7c14f0bcd054e0a985e6827b04f42f3413f827e179a0fac3ab0bcd07ce1c585e682a305442f341ed86aa179a0f5c35b0bcd07a61e585e683cf0f242f341e5861a179a0f1c3090bcd077e1e385e683bb0ec42f341d9875a179a0eac3af0bcd074e18285e683a30e442f341c789ea179a0e0c3950bcd06f61e285e6837713f42f341b989ee179a0a5c14b0bcd06de27d85e6836b015c13141b182da19b2001c4ef09ee000a050c4f90432042a012c16102e604d2001c763000600940d880a10aed06c600680248037088c3b18687046a006c120416982d2094434f85d4816705cc05941af825a13b2095c12b02da10720d2c15b09f20864217816d08ed068e22186950c79067e1348253051e08742ea419b83de069206bc6bd01ad040e01c82628037040c00d419983b206720cbc091068506561d186f1077d0376204830b01b9024e04985f081770f8405d4095812a17c20c9c66b0be1064632b85f0831f1cd42f841878e6617c20c1c6250be105f626585f082f71a842f84179832617c20bbc3e70be105ce15485f082e311542f8416f88b217c20b6c44d0be105ae1ed85f082d306542f84165896217c20b0c4b70be1056e20285f082af0f842064149880617c20a2c3f30be104e61f685f0826f0fac2f8413587de17c2097c3e90be104b622985f082570f642f8412987c20aba092c3e10559040e081828082430034007411f84ae038c10b8262805700ac11a411b8a8a136a08cc211051d045e130825a822b0994105410b84ae038a084c09707060d2c34140d5858a0354160410789de135207fc05700da081a07bc72d051d00ae00a80990056011621180450cee150200ec01d05d20a7a059c31b01660ce2071c28f029a098a056c0e901fe02b4025864681a7077c20e4025804a1742067c30b08f5024e258871e80cb0cbc19680a90dc5018608586b8801b00342fb827500c21a042dd406180c2038a031c1d304fd018603080cf0be5018630d85e700ca0ebc39f806301260464051827508ae016c27a835100c2034c07b4093891e122c04940f58616150a049c093067902ee19e81910559019633c8064812b10bc2b24093812a0cda032c0650126033c30d84f08127024c03283510d060dd426c406580ca09d405d40cf84fe07ac1408121019d037601e82c480cb09d403280dd0502048413f86730b7a07ac06740dd876e003406e80e3050209fc33b8121025a03d42dd40dd81ba03de339857c81c719cc2db40dd89ea0ebc140811d01c60ebc33f80dd00c503d6052852b047a0ea40e9855681c70e4c37b4061827218641c6806101bb113c16a40bb8ce616fa044c2ff07850216175841509ad019e18a832480cb19cc38385b880c304e41c98618808b0e14022405388321c32022c429099d00461cd852a801b12841a88053076e003413f828100ca04940908011012607a40f3804500cd00461a8809302fa1b5427482250022021404480bb050a01843454085810a05f206dc1e70a190346200817c80cf128427284e70dea019a056c0ff01f6011c32240ab805601de04c816f047100ae0688508801f02841db800d001e16ec2f980db0b0a00ac2fa84f7072a1b8403b85aa81171b0c2dd407789420a0406580aa80570edc015400f8942003405083b700ee15c42f984f70116166412a80db0b0a05141ca80ad0dc2174c2d5834f01560a0408281030de20d04022800f0bb9036e25080a100ee0034045809701b608d413f8281090e04a408f84e503aa0c8c3a581fe811700342f984f7011616141ca86e101c5036e04b823880ef02841db80770056) (ReplayFast.packedGroup 6 0x7240cf85bb0106008c15082b703f102560ad8670812713e400882d5069a10d4048c72b0d1a023e02484da80f30524067405380a605fc0ac81b2808f011c03c4089806a01cc070407f81f2161203cc0fd0b0901de07d858480eb07042c24047808e1612025c04b0b0901ce04e858480c7051c2c2406182861612024c3970b0900ce0738584806305bc2fb402d84ce17da015c4f30bed008e25580b6803f086c0114019843607ea00ac16101650036217812a800701d4001801500ee00342dd4003803e01d400180190b760d341df863d069a05540248063014d007e03a822e80330504394858504fa0dd400f400d8e2600b2001c7290b0a00ac006827d000615d403085f3006617dc30081cf003209dc3b7800b0c2e09e413a818d009600c42df80f901ae0974099825880c300342ba87290b0a018409081cf0ede17dc00c82770016063402580730201018603b8121002a01542df8061005b1a1c016827e8007000c03ac2750281000e03a80030be618042dd806102821ca42c2834d04fa007c1ba808900921d6c28c401f839e01e2001c5bb0c7a05041cd800302ca062434380610c22058c0a087290b0a023400f814d021901e606d80190c2e002c04e81c280eb08943b1823302aa08fc2dd4073831a012c03980f900b6071c0748075019900b63a0802c807315c417d82b107fa0d4c13e80390b3201fc1de83c3020a09842dd84a504ce17dc00080df016a06140918521052601e203fc571007216641a9837f04c216ec252827d04ce17dc06f80cb016a048a01cc2fb05620ff41a9827d034209842dd84a500720ddc1bf83810bea04ec2fb80df01960b340d1403984c216ec252818b0216095c0d0845d04fa0ef41e18105023a099c13185f7044e00e409880df098e068c06b82cd010e154203ec5850d6605d40d382d5071e088c11a80870159017e04d847480a311a423380d4809f04042c2404382e2078409c403b84c600a6185875e80430e3c2c2401381d21612008c05104c6004402f801306c2014401081b900ae07940a981f680270144027802900a206e4008803b03e6017c07a811d063207d400985850ae20754068815b06a2023c06280a30c9602ea014c0510372004401d81f300be03d409f831903ea0dcc2b881d5035e049406880430226192c19e4011807607cc0dc81e3002207d40f6401180be15c41a88029002203dc028401183c600ec0dc81f300be15c40098585011e17742dd80a5018a047400882008053017c2b8803b03e6014406881d48027017c01d81b903e601440ea814b09b6004c0f1820106e203ec01480fc802706e401d81f300a2052c02f81d5059e03d40f280e9002501b60c2859880bf00ec0f9805103aa06e408f819f0b321acc2dd404f83ca098a009c0fd0026013a01dc03b00a300842fb81210b9100ee01d8050809b1004119403b80be06e421784db09ae1244026807d01220a3c036857100fe00ea041c42f025603940c3407f83ce07ac23c847d02ae05b203ec07d00be161405480970a9101f6026859880770244131826503ca11e423e816d0832020c0ab825f007601fc06c406d8186045a026c219037210bc26d807d0ae20dd402f858500da0132048c13f03d2114203ec1510d8101b61a880a10ae1017e0dc81c10d45014616a86dd0101013604886828043099c0dc805f009a00840e881d3013e01b402880da80db115c0ed8478809b10d4010c05f004206e416a81d903e6013202fc02108ba017c0ec86e50372017c0de84da80bf07c42e48617037200840068571029e07fc10040218372008422780f2804309d4083842f089e017c0498095025206e4069847903ba076c02d806d037a19bc1048157058617ac0028021038216141ba81110182036409e405f820e06f40dc844f085e034c23c81dd03b6016c03681110412082c049805f096a096403e844f020e07042c283750279017e20d81dd0372113c21780d308f20824049819700be09d40724197820e07042c281bd06ea06e4227842f01a611e40ee81db00b601b40888209041619bc049812902ae0b0c010827504b2038409ec571032e04f2083c1b90d45034e0ee842f03be0794083805b091a034a079c42f01e504f60dc813d0bb9043630b81bf039900ae086802a828304842fb4133838a050409940ff82e2125c24c817902b604da037c2c1059201bc00b40dd81ba016a03ec07d01fd032e3b1806101961c6a0fbc1f70576081a101c1cf0b0904361c0821f069a109420f83790a3604343ad80a70a6d07f60a585848347068c0fe846483f7102406741f98e4a18f2064c25304d2032207ac1f7040207d41b040e3822a038a03ac307042d01ae03580748047015c07a80dd00460b9a0f8c1e50c2d008601085ea81b7036c2e44019803216aa0e2c20f0b5500a60e28028823304642d540ad815a16aa029c1c500a5073e0e785aa81db071407641d7838a1c320eac6330b55073631185aa83970c7c2d541c7840a16aa0e1c6990b55011e02385aa837f08542d541bb837e16aa0d3c4330b55012e02585aa831708342d5404f838a013a0bfc1c5038505f60e685aa82eb10ec2d5414d886e16aa0a0c1750b5504f6259822a8207040c06b4133839616aa098c39d098a1cc206fc4c30dfd01f606f807d01c101be14c806e825b19f423183c303f2149a091c2fb0a3a)) (q (ReplayFast.packedGroup 5 0x11c4320805a800f13e4002848b02c201740a48011000e0884055806e800f13e402e8263050e01e427c80050916135c02e814908d2014403782bf003a01ec1314005801a0b3c02e84f90292003c2468067025e05c413080050012095c0ce8007053e014401d4009800a13e4071400584c201740a4800f091a04bc0b88067091e003427c8009043200140d681ab0c8201a2002c01100ba052400682cf001e1234097801f08d2005c110806705a605340eb848f04c2124416282e7000a02f419e837104bd007e02e814909f200ea004c171059e13e40a48011033a096c0048007053e007c01484db00820da41638221017a064200fc46b08d20a3c32882c4802f0b0400b82c8801f003402e814909f21364010836b06d2009400f8027007e003c1258190801f004427c819f001e049c26c8375044200d201fc05d0292010c0ce402782d6057a00fc025001a13e426c836906d60174008816902f2009c19e826500b6007c01f8257044100d603782f301de0f0a013c0270d6e015c00f8257017d009e167833306b202f400280b9053e0372012c00d00ba13e40a484d7027213641b6813509320534169816b02e205fc12f400d80ba052427c800d004a0014013803505aa0c0c21a872f0052136c04a817105ca0b14020819f033a135c033c48d091604d201ac42f079e064a013c05d029213e401381770e5e0b54217803a804f01740a484f900ed003602e84f9029200440138173001a00d416a8303086a00a404a847d08ea02a421e85d5009a121c11184e30b6d00360a4815d02ee003439782d4804f05ac02e814909f2009c09c812f02ba122c00682eb05a9009e02e814909f205b403382d4804b017427c8149001600940138077806a0b5402e814909f2019e21a803a806b10bc07840278156052400884f903620b5421a8299012a11f423a819902ee067c11082c0804b017427c81490022060c0b982d5060610d4047829908ea0b14160809502e2009c01a833f00ce00940ce80c7001d019e246808480bf0864033405d80be174c02e8083029a004427c8109004213642488599043205ec03382d3002603b4131825f00c605fc1dd8076810700442e9805f06a613e408d809280bb174c02f836309f2020c049809b09f20044395834b0ec618b411c8293052a059c05880af0d12098c2a08507032a139402e84470a31026e04184f9012e024e01084da8107020c04381c9012e004c030802100ed020e2a4814c80cf095c030828e80bf174c27c801106a6024c21782d102da017c1fa81a508221cac2cc80af010608e419480670ec1020e27c842f09ae122c00881a50b320d4c39580af0132) (q (ReplayFast.packedGroup 4 0x54005807300960224027807f051a01240044011869a0adc01c4007800a15c403084d1034e05d400382d4800b003c00286730ae1001608f8599000a1acc0074005800a0724308800f84c216ea002c0050b3203242dd8223046a025c03e400d83de00ba003c013008e098a002c005001a0042002c72b069a1a0c00c811f0032025c0308087000a1cac26b848b091a003c13e82610b321b3c2f9834d018610442dd8007087a061401880b50262008c09640078b7616643b1841d01ca06140a281370542103c0c78173057a001c2ee40058032001400b8097033e16ec02f806c802f0d3400b40198ae20d440e480178e561a0a008c07509b5003e00782d501020d34048400f81260036130808a8013004c01982d5001606ec025817c800f0cc406c4005805a007c0a6800700ba00140b9800d02920044004821904ae088400780ff0c8e00dc132805b0616005a007c21905a613e40a4800f06da03ac26c817b00b60c2c01e8017851201aa007c21904c6097c02c8053003100260da805d0416007c0a684f904c601e421e804d090e0192003c05d029213e401d805d09f2001c08a807904c5001e27c817108d60a3c087805b00c613e402e826300f210f42a58064800b017427c814900220014245816109ae001c021800900de038c11040098616) (ReplayFast.packedGroup 3 0x217d436980010bea011400380030009001e002800700021b642fa4007805a1722002c0050b9207f400380010bea0a2c0e54007800a17240fe85c9023200042fa82870395000600085c9000b048400d80550b75000600281b70e52003c11186d5000a13e401581b7000215c40038223046a021c12b80610205001e2f9859908021b3c0cd81810c1e04c404c808d001a144421084270a8d000611186d5044608d404c808d0466001c1018000800f01c42814001844608d404680990c7a00040c081a88003001c00281b7005600042b880610bba13e42f986cf030a0a9c00885d306b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2072596 : (runProg 5 (evenMask 217) (s2072596,get4 s2072596 0) p2072596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h42 h50 h58 h60 h64 h90 h93 h94 h95 h106 h114 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2072596 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1209,(R u60 Z2667 60),(R u1 Z6 1)⟩,⟨(R u65 Z421 65),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z2922 57),(R u65 Z421 65)⟩,⟨(R Z704 u94 94),(R Z2034 u39 39),(R Z3315 u124 124),(R Z704 u94 94)⟩,⟨Z919,(R u42 Z2341 42),Z3972,Z919⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2757,(R u65 Z70 65)⟩,⟨(R (R Z491 u90 90) u106 106),Z1765,(R u60 (R u57 Z3000 57) 60),(R (R Z491 u90 90) u106 106)⟩,⟨Z764,(R u42 Z2135 42),Z3390,Z764⟩,⟨Z970,Z2389,Z3998,Z970⟩⟩,⟨⟨(R Z188 u67 67),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2811,(R Z188 u67 67)⟩,⟨(R Z545 u67 67),Z1865,(R u57 Z3111 57),(R Z545 u67 67)⟩,⟨Z795,(R u60 (R u42 Z2226 42) 60),Z3665,Z795⟩,⟨(R u93 Z1067 93),(R (R Z2460 u64 64) u176 176),Z4049,(R u93 Z1067 93)⟩⟩,⟨⟨(R u7 Z340 7),(R u95 (R u93 Z1580 93) 95),(R (R Z2881 u64 64) u184 184),(R u7 Z340 7)⟩,⟨Z598,(R u37 Z1913 37),Z3225,Z598⟩,⟨Z859,(R (R Z2273 u106 106) u124 124),Z3824,Z859⟩,⟨(R u95 (R u71 Z1172 71) 95),Z2594,Z4143,(R u95 (R u71 Z1172 71) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,Z2692,(R u65 Z31 65)⟩,⟨(R u26 Z443 26),(R u95 Z1638 95),(R u57 Z2928 57),(R u26 Z443 26)⟩,⟨(R u7 Z720 7),Z2054,Z3321,(R u7 Z720 7)⟩,⟨Z935,Z2353,Z3976,Z935⟩⟩,⟨⟨Z157,(R u121 (R u93 Z1274 93) 121),Z2773,Z157⟩,⟨Z512,Z1799,(R u57 Z3011 57),Z512⟩,⟨Z772,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3472,Z772⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2406 u39 39),Z4010,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z288,(R u95 Z1374 95),Z2824,Z288⟩,⟨Z575,Z1869,(R (R (R Z3179 u58 58) u64 64) u190 190),Z575⟩,⟨Z799,(R u60 Z2231 60),Z3689,Z799⟩,⟨Z1121,Z2472,(R (R Z4073 u50 50) u114 114),Z1121⟩⟩,⟨⟨(R u71 Z361 71),(R u95 Z1584 95),Z2888,(R u71 Z361 71)⟩,⟨(R u93 Z635 93),(R u101 Z1938 101),(R (R (R Z3235 u31 31) u64 64) u191 191),(R u93 Z635 93)⟩,⟨(R u26 Z869 26),(R u101 Z2304 101),Z3868,(R u26 Z869 26)⟩,⟨Z1187,Z2641,Z4148,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,Z2700,(R u1 Z45 1)⟩,⟨(R u42 Z453 42),Z1712,(R u121 Z2934 121),(R u42 Z453 42)⟩,⟨(R u71 Z740 71),Z2064,Z3327,(R u71 Z740 71)⟩,⟨Z948,Z2369,Z3984,Z948⟩⟩,⟨⟨Z178,(R u121 (R u93 Z1280 93) 121),Z2783,Z178⟩,⟨Z522,Z1818,(R u121 Z3036 121),Z522⟩,⟨Z778,(R Z2194 u171 171),Z3545,Z778⟩,⟨Z1018,Z2418,Z4015,Z1018⟩⟩,⟨⟨(R u7 Z304 7),Z1425,Z2836,(R u7 Z304 7)⟩,⟨Z588,(R u101 Z1892 101),Z3198,Z588⟩,⟨Z803,(R u60 (R u42 Z2239 42) 60),Z3746,Z803⟩,⟨(R Z1128 u94 94),Z2484,Z4078,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z369 71),(R u95 (R u93 Z1590 93) 95),Z2901,(R u71 Z369 71)⟩,⟨Z652,Z1957,Z3293,Z652⟩,⟨(R Z887 u50 50),(R u101 Z2317 101),(R (R Z3954 u50 50) u114 114),(R Z887 u50 50)⟩,⟨Z1196,Z2645,(R (R Z4153 u50 50) u114 114),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1226,(R u101 Z2742 101),(R u65 Z66 65)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1751,(R u121 Z2943 121),(R u42 (R u26 Z460 26) 42)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u121 Z2102 121),Z3384,(R u95 (R u71 Z748 71) 95)⟩,⟨Z958,(R Z2376 u106 106),(R (R Z3993 u50 50) u114 114),Z958⟩⟩,⟨⟨Z184,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2795,Z184⟩,⟨Z532,(R Z1844 u164 164),(R u121 Z3040 121),Z532⟩,⟨Z788,Z2220,Z3647,Z788⟩,⟨Z1022,Z2439,Z4043,Z1022⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1442 u90 90) u124 124),Z2843,(R u71 Z321 71)⟩,⟨Z594,(R u37 Z1907 37),(R (R Z3207 u94 94) u125 125),Z594⟩,⟨(R u65 Z843 65),Z2258,Z3816,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),(R u121 Z2525 121),Z4113,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u95 (R u93 Z1595 93) 95),Z2909,(R u1 Z389 1)⟩,⟨(R Z699 u94 94),Z2026,Z3305,(R Z699 u94 94)⟩,⟨(R (R Z914 u90 90) u114 114),Z2332,Z3960,(R (R Z914 u90 90) u114 114)⟩,⟨Z1201,(R u60 Z2655 60),Z4160,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1210,Z2679,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u65 Z424 65),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u57 Z2923 57),(R u65 Z424 65)⟩,⟨(R u7 Z710 7),Z2049,Z3317,(R u7 Z710 7)⟩,⟨Z922,(R u42 Z2342 42),Z3973,Z922⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1239 26) 57),Z2762,(R u65 Z71 65)⟩,⟨Z493,Z1773,(R u60 (R u57 Z3002 57) 60),Z493⟩,⟨Z768,(R (R (R u42 Z2138 42) u58 58) u170 170),Z3424,Z768⟩,⟨Z971,Z2392,Z4000,Z971⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2815,(R Z189 u67 67)⟩,⟨Z546,Z1866,(R u57 Z3116 57),Z546⟩,⟨Z796,(R u42 Z2227 42),Z3666,Z796⟩,⟨(R Z1072 u69 69),(R (R Z2461 u64 64) u176 176),Z4067,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),(R u95 (R u93 Z1581 93) 95),(R (R Z2884 u64 64) u184 184),(R u7 Z341 7)⟩,⟨Z599,(R u101 Z1933 101),(R (R Z3232 u64 64) u191 191),Z599⟩,⟨Z864,Z2276,Z3825,Z864⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2613,Z4145,(R u95 (R u71 Z1175 71) 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1217,(R (R Z2695 u114 114) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u26 Z446 26),(R u95 Z1641 95),(R u121 Z2930 121),(R u26 Z446 26)⟩,⟨(R u7 Z723 7),Z2056,Z3322,(R u7 Z723 7)⟩,⟨(R Z940 u3 3),Z2358,Z3978,(R Z940 u3 3)⟩⟩,⟨⟨Z160,(R u121 Z1276 121),(R Z2776 u50 50),Z160⟩,⟨(R Z514 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3012 57),(R Z514 u3 3)⟩,⟨Z774,Z2170,Z3488,Z774⟩,⟨Z999,Z2409,(R (R Z4011 u50 50) u114 114),Z999⟩⟩,⟨⟨Z290,(R u95 Z1384 95),(R Z2829 u39 39),Z290⟩,⟨Z576,Z1870,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z576⟩,⟨Z800,(R u42 Z2234 42),Z3690,Z800⟩,⟨(R Z1123 u94 94),Z2476,Z4074,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),(R u95 Z1585 95),Z2889,(R u71 Z365 71)⟩,⟨(R u93 Z641 93),(R u101 Z1939 101),(R (R (R Z3236 u31 31) u64 64) u191 191),(R u93 Z641 93)⟩,⟨(R u26 Z875 26),(R u101 Z2307 101),Z3943,(R u26 Z875 26)⟩,⟨Z1191,Z2642,Z4149,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1223,(R u37 Z2703 37),(R u65 Z63 65)⟩,⟨(R u42 (R u26 Z456 26) 42),(R u42 Z1723 42),(R u121 Z2936 121),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u71 Z742 71),(R u57 (R u42 Z2067 42) 57),Z3328,(R u71 Z742 71)⟩,⟨Z950,Z2370,Z3987,Z950⟩⟩,⟨⟨Z181,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2788,Z181⟩,⟨Z523,(R Z1839 u164 164),(R u121 Z3037 121),Z523⟩,⟨Z779,Z2217,Z3632,Z779⟩,⟨Z1019,(R Z2432 u103 103),Z4016,Z1019⟩⟩,⟨⟨(R u7 Z314 7),Z1426,Z2837,(R u7 Z314 7)⟩,⟨Z591,(R u101 Z1901 101),Z3201,Z591⟩,⟨Z804,(R u60 Z2240 60),Z3754,Z804⟩,⟨(R u7 Z1135 7),Z2485,(R (R Z4108 u50 50) u114 114),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u95 (R u93 Z1591 93) 95),Z2903,(R u71 Z370 71)⟩,⟨Z683,Z2011,Z3294,Z683⟩,⟨Z891,(R Z2325 u125 125),Z3956,Z891⟩,⟨Z1197,Z2646,(R (R Z4154 u50 50) u114 114),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1227,(R u101 Z2745 101),(R u65 Z67 65)⟩,⟨Z467,(R (R (R Z1759 u97 97) u106 106) u114 114),(R u121 Z2944 121),Z467⟩,⟨(R u95 (R u71 Z751 71) 95),(R u121 Z2106 121),Z3385,(R u95 (R u71 Z751 71) 95)⟩,⟨Z961,Z2382,Z3994,Z961⟩⟩,⟨⟨Z185,Z1341,Z2799,Z185⟩,⟨Z535,Z1852,(R u121 Z3041 121),Z535⟩,⟨Z790,Z2221,Z3651,Z790⟩,⟨(R u93 Z1051 93),Z2444,(R (R Z4044 u50 50) u114 114),(R u93 Z1051 93)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1444 u90 90) u124 124),(R Z2856 u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z595,(R u37 Z1908 37),(R (R Z3208 u94 94) u125 125),Z595⟩,⟨(R u65 Z847 65),Z2267,Z3820,(R u65 Z847 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R u121 Z2529 121),Z4140,(R u95 (R u71 Z1163 71) 95)⟩⟩,⟨⟨(R u1 Z401 1),(R u95 Z1604 95),Z2910,(R u1 Z401 1)⟩,⟨(R Z701 u94 94),Z2028,Z3306,(R Z701 u94 94)⟩,⟨(R (R Z915 u90 90) u114 114),Z2333,Z3961,(R (R Z915 u90 90) u114 114)⟩,⟨Z1202,(R u60 Z2656 60),Z4163,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1212,Z2680,(R u65 Z21 65)⟩,⟨Z436,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2924 57),Z436⟩,⟨(R u7 Z714 7),Z2051,Z3318,(R u7 Z714 7)⟩,⟨Z926,(R u42 Z2346 42),(R (R Z3974 u50 50) u114 114),Z926⟩⟩,⟨⟨Z87,(R u57 (R u26 Z1244 26) 57),Z2767,Z87⟩,⟨Z503,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 (R u57 Z3003 57) 60),Z503⟩,⟨Z770,(R (R (R u42 Z2140 42) u58 58) u170 170),Z3427,Z770⟩,⟨(R (R Z992 u28 28) u148 148),Z2401,Z4002,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z284,(R u95 Z1372 95),Z2817,Z284⟩,⟨(R (R Z569 u28 28) u140 140),Z1867,(R u57 Z3117 57),(R (R Z569 u28 28) u140 140)⟩,⟨Z797,(R u60 Z2229 60),Z3668,Z797⟩,⟨Z1076,Z2462,Z4071,Z1076⟩⟩,⟨⟨(R u7 Z342 7),(R u95 (R u93 Z1582 93) 95),(R (R Z2885 u64 64) u184 184),(R u7 Z342 7)⟩,⟨(R u93 Z628 93),(R u101 Z1936 101),(R (R (R Z3233 u31 31) u64 64) u191 191),(R u93 Z628 93)⟩,⟨Z865,(R u37 Z2278 37),Z3854,Z865⟩,⟨Z1182,(R Z2616 u179 179),Z4146,Z1182⟩⟩⟩,⟨⟨⟨Z35,Z1219,(R (R Z2697 u114 114) u124 124),Z35⟩,⟨(R u42 (R u26 Z450 26) 42),Z1650,(R u121 Z2932 121),(R u42 (R u26 Z450 26) 42)⟩,⟨(R (R Z728 u31 31) u143 143),Z2057,Z3323,(R (R Z728 u31 31) u143 143)⟩,⟨Z945,Z2359,Z3979,Z945⟩⟩,⟨⟨(R Z162 u3 3),(R u121 Z1277 121),(R Z2778 u50 50),(R Z162 u3 3)⟩,⟨(R Z515 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3014 57),(R Z515 u3 3)⟩,⟨Z775,(R Z2191 u171 171),Z3495,Z775⟩,⟨Z1004,Z2411,Z4012,Z1004⟩⟩,⟨⟨Z293,(R u95 Z1385 95),Z2833,Z293⟩,⟨Z579,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z579⟩,⟨Z801,(R u60 (R u42 Z2235 42) 60),Z3742,Z801⟩,⟨(R Z1126 u94 94),Z2482,Z4075,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u95 Z1588 95),Z2899,(R u71 Z366 71)⟩,⟨(R u93 Z644 93),(R u101 Z1940 101),(R Z3258 u125 125),(R u93 Z644 93)⟩,⟨(R u26 Z878 26),(R u101 Z2311 101),Z3945,(R u26 Z878 26)⟩,⟨Z1193,Z2643,Z4151,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1224,(R u101 Z2729 101),(R u65 Z64 65)⟩,⟨(R u26 Z457 26),(R u42 Z1727 42),(R u121 Z2937 121),(R u26 Z457 26)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u57 (R u42 Z2070 42) 57),Z3351,(R u95 (R u71 Z745 71) 95)⟩,⟨Z952,Z2371,Z3991,Z952⟩⟩,⟨⟨Z182,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2793,Z182⟩,⟨Z525,(R Z1841 u164 164),(R u121 Z3038 121),Z525⟩,⟨Z780,Z2218,Z3644,Z780⟩,⟨Z1020,(R Z2434 u103 103),Z4035,Z1020⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1428,Z2839,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z592,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3205 u125 125),Z592⟩,⟨(R u1 Z814 1),Z2254,Z3756,(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),Z2486,Z4109,(R u7 Z1139 7)⟩⟩,⟨⟨Z386,(R u95 (R u93 Z1592 93) 95),Z2906,Z386⟩,⟨Z685,Z2022,Z3298,Z685⟩,⟨Z902,Z2329,Z3958,Z902⟩,⟨Z1199,Z2647,(R (R Z4156 u50 50) u114 114),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1228,(R Z2748 u125 125),(R u65 Z68 65)⟩,⟨Z477,(R (R (R Z1762 u97 97) u106 106) u114 114),(R (R u121 Z2945 121) u125 125),Z477⟩,⟨Z758,(R (R Z2112 u97 97) u106 106),Z3386,Z758⟩,⟨(R Z964 u67 67),Z2385,Z3995,(R Z964 u67 67)⟩⟩,⟨⟨Z186,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2806,Z186⟩,⟨(R Z540 u67 67),Z1854,(R u57 Z3106 57),(R Z540 u67 67)⟩,⟨Z791,Z2222,Z3661,Z791⟩,⟨(R u93 Z1054 93),(R (R Z2456 u64 64) u176 176),Z4046,(R u93 Z1054 93)⟩⟩,⟨⟨Z334,(R u95 (R u93 Z1487 93) 95),Z2859,Z334⟩,⟨Z596,(R u37 Z1910 37),(R (R Z3209 u94 94) u125 125),Z596⟩,⟨(R u65 Z849 65),(R (R Z2270 u106 106) u124 124),Z3821,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R u121 Z2532 121),(R (R Z4141 u50 50) u114 114),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1606,Z2911,(R u65 Z415 65)⟩,⟨(R Z702 u94 94),Z2029,Z3310,(R Z702 u94 94)⟩,⟨(R (R Z916 u90 90) u114 114),(R u42 Z2335 42),Z3963,(R (R Z916 u90 90) u114 114)⟩,⟨Z1203,(R u60 Z2664 60),Z4164,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1213,Z2683,(R u65 Z22 65)⟩,⟨Z440,(R u95 Z1637 95),(R u57 Z2925 57),Z440⟩,⟨(R u7 Z716 7),Z2053,Z3319,(R u7 Z716 7)⟩,⟨Z928,(R u42 Z2348 42),Z3975,Z928⟩⟩,⟨⟨Z141,(R u57 (R u26 Z1245 26) 57),Z2769,Z141⟩,⟨Z509,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3010 57),Z509⟩,⟨Z771,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3469,Z771⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2404 u39 39),Z4009,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z287,(R u95 Z1373 95),Z2821,Z287⟩,⟨(R (R Z572 u28 28) u140 140),Z1868,Z3158,(R (R Z572 u28 28) u140 140)⟩,⟨Z798,Z2230,Z3670,Z798⟩,⟨Z1115,Z2463,Z4072,Z1115⟩⟩,⟨⟨(R u7 Z344 7),(R u95 (R u93 Z1583 93) 95),Z2886,(R u7 Z344 7)⟩,⟨(R u93 Z631 93),(R u101 Z1937 101),(R (R (R Z3234 u31 31) u64 64) u191 191),(R u93 Z631 93)⟩,⟨(R u26 Z866 26),(R Z2299 u173 173),Z3866,(R u26 Z866 26)⟩,⟨Z1184,Z2639,(R (R Z4147 u50 50) u114 114),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,(R (R Z2699 u114 114) u124 124),(R u1 Z38 1)⟩,⟨(R u26 Z452 26),(R Z1658 u94 94),(R u121 Z2933 121),(R u26 Z452 26)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z2059 u103 103),Z3324,(R u95 (R u71 Z739 71) 95)⟩,⟨Z947,Z2365,Z3980,Z947⟩⟩,⟨⟨(R Z163 u3 3),(R u121 (R u93 Z1279 93) 121),Z2781,(R Z163 u3 3)⟩,⟨(R Z517 u3 3),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3015 57),(R Z517 u3 3)⟩,⟨Z777,(R Z2193 u171 171),Z3505,Z777⟩,⟨Z1017,Z2414,Z4013,Z1017⟩⟩,⟨⟨(R Z296 u69 69),Z1391,Z2834,(R Z296 u69 69)⟩,⟨Z587,(R u101 Z1891 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z587⟩,⟨Z802,(R u60 (R u42 Z2237 42) 60),Z3745,Z802⟩,⟨(R Z1127 u94 94),Z2483,Z4077,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u95 Z1589 95),Z2900,(R u71 Z368 71)⟩,⟨(R Z647 u69 69),(R u101 Z1941 101),Z3292,(R Z647 u69 69)⟩,⟨(R u26 Z881 26),(R u101 Z2313 101),Z3953,(R u26 Z881 26)⟩,⟨Z1195,Z2644,Z4152,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1225,(R u101 Z2736 101),(R u65 Z65 65)⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R Z1735 u33 33) u50 50),(R u121 Z2938 121),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u71 Z746 71),(R u57 (R u42 Z2074 42) 57),Z3382,(R u71 Z746 71)⟩,⟨Z954,Z2375,Z3992,Z954⟩⟩,⟨⟨Z183,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2794,Z183⟩,⟨Z529,(R Z1843 u164 164),(R u121 Z3039 121),Z529⟩,⟨Z785,Z2219,Z3645,Z785⟩,⟨Z1021,Z2435,Z4042,Z1021⟩⟩,⟨⟨(R u71 Z320 71),Z1437,Z2841,(R u71 Z320 71)⟩,⟨Z593,(R u37 Z1906 37),(R (R Z3206 u94 94) u125 125),Z593⟩,⟨(R u65 Z840 65),Z2256,Z3757,(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),Z2487,Z4112,(R u7 Z1148 7)⟩⟩,⟨⟨Z387,(R u95 (R u93 Z1594 93) 95),Z2907,Z387⟩,⟨Z687,Z2025,Z3304,Z687⟩,⟨(R (R Z912 u90 90) u114 114),(R u42 Z2330 42),Z3959,(R (R Z912 u90 90) u114 114)⟩,⟨Z1200,(R u60 Z2652 60),(R (R Z4157 u50 50) u114 114),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1233,Z2755,(R u65 Z69 65)⟩,⟨(R (R Z490 u90 90) u106 106),(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124),(R (R Z490 u90 90) u106 106)⟩,⟨Z761,(R u42 Z2130 42),Z3388,Z761⟩,⟨(R Z966 u67 67),Z2388,Z3997,(R Z966 u67 67)⟩⟩,⟨⟨Z187,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2808,Z187⟩,⟨(R Z544 u67 67),Z1859,(R u57 Z3110 57),(R Z544 u67 67)⟩,⟨Z794,Z2223,Z3663,Z794⟩,⟨(R u93 Z1058 93),(R (R Z2458 u64 64) u176 176),Z4048,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2869,(R u7 Z339 7)⟩,⟨Z597,(R u37 Z1911 37),Z3211,Z597⟩,⟨(R u65 Z851 65),(R (R Z2272 u106 106) u124 124),Z3823,(R u65 Z851 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z2537 u97 97) u114 114),Z4142,(R u95 (R u71 Z1169 71) 95)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z2919 57),(R u65 Z418 65)⟩,⟨(R Z703 u94 94),Z2031,(R Z3311 u124 124),(R Z703 u94 94)⟩,⟨Z917,(R u42 Z2340 42),Z3965,Z917⟩,⟨Z1205,(R u60 Z2665 60),Z4167,Z1205⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2072596 ok2072596)
