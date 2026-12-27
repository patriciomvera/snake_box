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
private def s2272159 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 155653) (lf 155653)) (lf 15235063971) (lf 1695949) (lf 131957033337000)) (node (node (lf 385041) (lf 117659287601196) (lf 385041) (lf 385041)) (lf 1400875) (lf 14430134419) (lf 1974385)) (node (node (lf 85772108734596) (lf 17046683727) (lf 85772108734596) (lf 85772108734596)) (lf 8855301943827497287824) (lf 1810525) (lf 16577781975)) (node (lf 720662262378037388) (lf 4362469408) (lf 8302034753247350751392) (lf 3244303))) (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (lf 368677) (lf 7315628109) (lf 7315742765)) (node (node (lf 3288473613) (lf 138550679928886) (lf 3288473613) (lf 3288473613)) (lf 792728653582860428) (lf 4353854988144777773126) (lf 141303419347153)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 3355738132) (lf 123709890977949) (lf 141304224653533)) (node (lf 1302683) (lf 1613893) (lf 6644342821) (lf 3227943))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 1712335) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 53332287348809) (lf 1007699)) (node (lf 101715094462601) (lf 16577388695) (lf 69825364451415) (lf 1153061708850118878)) (node (lf 53328528777233) (lf 12027736550504854511682) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 1946329107) (lf 117661166649416) (lf 1946329107) (lf 1946329107)) (lf 106114751783085) (lf 123709622509721) (lf 1108019663920054450)) (node (lf 1270064574955216914) (lf 12953510063) (lf 53332690051153) (lf 3187075)) (node (lf 123705863938201) (lf 128107668906181) (lf 7584161865) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 1794255) (lf 7449960547)) (node (node (lf 647215) (lf 138550008840236) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 6241804309) (lf 508967238281003088)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 6241869853) (lf 8389615723)) (node (lf 990879889489035404) (lf 17248559289) (lf 9445746396616225063072) (lf 3211543))) (node (node (node (lf 4630814725) (lf 10201194520) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 14027432077) (lf 7584194605)) (node (node (lf 3288604689) (lf 109964048269376) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 122610110881991) (lf 141303419314353)) (node (lf 118209782145171) (lf 30239992635415) (lf 139103322218653) (lf 140754468896988)) (node (lf 1826975) (lf 4899512325) (lf 59380608024612) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 13892812828) (lf 40133852209157) (lf 40133852209157)) (lf 10847144912193109418018) (lf 1712209) (lf 1135039063399416012)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 5973401625) (lf 679987)) (node (lf 119307280490633) (lf 101717107875993) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 53330676293657) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3342673))) (node (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 123709085524113) (lf 132507192090855)) (node (node (lf 1677893637) (lf 138551887888456) (lf 1677893637) (lf 1677893637)) (lf 132504104607919) (lf 119311374549144) (lf 974951)) (node (lf 14698127515) (lf 17114341535) (lf 436900847076180048) (lf 3252619)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 7047028777) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 3020202019) (lf 1925339) (lf 16040943787)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 6241689621) (lf 132507192107241)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 6510321693) (lf 13946306041455445885018)) (node (lf 6375596059) (lf 565315) (lf 811043) (lf 3195163))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 94569275629700) (lf 14832738445) (lf 8389501005)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 9076770979996205891734) (lf 9445818464107209818288)) (node (lf 1253401) (lf 531454995955236886) (lf 1135028616763637916) (lf 69827243663455)) (node (lf 53328528793629) (lf 112713432342661) (lf 61029808365607) (lf 3211591))) (node (node (node (lf 9740061028098951421956) (lf 131951865233436) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 62128917192777) (lf 1135039063399170220)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 729161) (lf 2007251)) (node (lf 6789122479188201341064) (lf 101717040758936) (lf 140202833862871) (lf 141304224686273)) (node (lf 88521357631641) (lf 3837319128084159971396) (lf 860263) (lf 3277149))) (node (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 468400752277356552) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 1946329093) (lf 15033172047) (lf 1946329093) (lf 1946329093)) (lf 106114751766673) (lf 8255168603) (lf 8523800663)) (node (lf 1286173) (lf 2089135) (lf 123710025212121) (lf 3326211)) (node (lf 7084274890716363292816) (lf 647245) (lf 7047028777) (lf 3195259)))) (node (node (node (node (lf 1597603) (lf 85772107743256) (lf 1597603) (lf 1597603)) (lf 2751766533) (lf 6241787981) (lf 7584194667)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 50583038361620) (lf 132507192074449)) (node (node (lf 10256777044238889312274) (lf 138553901154406) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 3422855189) (lf 8389369885) (lf 8389607516)) (node (lf 10805829783) (lf 1614019) (lf 15504007331) (lf 3244321))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 663631) (lf 110016824881924623630434348)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 6510288983) (lf 974947)) (node (lf 396334361072533512) (lf 16577405111) (lf 69825498701915) (lf 69827176546398)) (node (lf 18143888220177) (lf 1630279) (lf 4353900032388126785574) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 53332287234073) (lf 2023603)) (node (lf 7969822190145161576584) (lf 1581239) (lf 8265145767599913156766) (lf 1157564759124345024)) (node (lf 123705863954585) (lf 3837319128084159971336) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 13087637548) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 745555) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 16107044943) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 14832853147) (lf 7986667575)) (node (lf 121506572230805) (lf 1144019870683611294) (lf 123709890961617) (lf 3227913)) (node (lf 6644097059) (lf 876623) (lf 132506789159081) (lf 10470088732))))) (node (node (node (node (node (lf 286725) (lf 1105987) (lf 286725) (lf 286725)) (lf 11476983971) (lf 1679555) (lf 1925227)) (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (lf 11745468587) (lf 14698569875) (lf 62129856946257)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 6510321755) (lf 16577781943)) (node (lf 990879889489084564) (lf 4362469408) (lf 9445746397716005191840) (lf 3260687))) (node (node (node (lf 4630585349) (lf 10201096216) (lf 4630585349) (lf 4630585349)) (lf 3020201989) (lf 14027432133) (lf 68726792478765)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 4353854988144777773078) (lf 141303419347121)) (node (lf 118208171548823) (lf 3355738132) (lf 139103053766813) (lf 139104664527069)) (node (lf 14966579355) (lf 5167980613) (lf 7046996005) (lf 3260711))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 1695943) (lf 139104396091565)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 6510288983) (lf 1007667)) (node (lf 119307280507017) (lf 9076626847213796245654) (lf 69825364418591) (lf 141304359002353)) (node (lf 53330676293661) (lf 127008023060679) (lf 9076870068535266394278) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 123709085556881) (lf 110620845065368920025317422)) (node (node (lf 172051) (lf 123158724870216) (lf 172051) (lf 172051)) (lf 132503030849709) (lf 119311441666201) (lf 2064629)) (node (lf 87421711769747) (lf 12953510047) (lf 53332690051105) (lf 3195139)) (node (lf 106113677893777) (lf 128107668906121) (lf 7584161833) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 1925327) (lf 16040960235)) (node (node (lf 1216014783430770704) (lf 139649520484396) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 15772000427) (lf 5570600981) (lf 508967238281003056)) (node (node (lf 47830836387863) (lf 138552827412566) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 68725718605853) (lf 8389615707)) (node (lf 2214846487) (lf 17248559281) (lf 1859683) (lf 3227927))) (node (node (node (lf 10000343173) (lf 13892780056) (lf 10000343173) (lf 10000343173)) (lf 94569275629730) (lf 14832738501) (lf 68727060930637)) (node (node (lf 5436088337) (lf 12885549120) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 9076798002144061571270) (lf 9445818464107210014928)) (node (lf 118209782210711) (lf 30239925518358) (lf 139103053652125) (lf 140754468831452)) (node (lf 1318945) (lf 4899512325) (lf 57181181870116) (lf 3260721))) (node (node (node (lf 40134925950981) (lf 117658213859356) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 53331750395977) (lf 1135039063399415980)) (node (node (lf 3025491222364862709779) (lf 15033983072) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605737) (lf 6510288969) (lf 549504032302579762)) (node (lf 119309428007061) (lf 106115288604825) (lf 123710025195735) (lf 141304358904001)) (node (lf 53330676293649) (lf 1646665) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372964) (lf 132505178546321) (lf 140203907735787)) (node (node (lf 1677893637) (lf 139651399532616) (lf 1677893637) (lf 1677893637)) (lf 106114751766697) (lf 1794139) (lf 974935)) (node (lf 10671579283) (lf 1499311) (lf 436900847076180000) (lf 3260675)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 7584161865) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 16107233392) (lf 1335431) (lf 1335431)) (lf 303139) (lf 1053962173398220994) (lf 15772442795)) (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 50583441129540) (lf 141303419363565)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 68725987057741) (lf 2072701)) (node (lf 6375596055) (lf 581699) (lf 7181492323) (lf 3244315))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 15906480269) (lf 8389500973)) (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 9076798002144061472918) (lf 9445818464106941382832)) (node (lf 18143619768329) (lf 64874877337622) (lf 1135030266232406172) (lf 572024230805094494)) (node (lf 35736342749209) (lf 112163609419970) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 9740205143287027277828) (lf 138548935098396) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875314855) (lf 53331750363153) (lf 1957999)) (node (node (lf 14161191059) (lf 16107724912) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 5973286937) (lf 2007219)) (node (lf 7969714099905612644488) (lf 1466523) (lf 123710025162911) (lf 141304224555201)) (node (lf 106113677910173) (lf 3246987285079943315464) (lf 7047274569) (lf 3211615))) (node (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (lf 101716168335497) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 237589) (lf 15034081376) (lf 237589) (lf 237589)) (lf 132504104607917) (lf 4501428942933745877018) (lf 8523800631)) (node (lf 51129505521685) (lf 2089119) (lf 123710025212113) (lf 3350935)) (node (lf 1335331) (lf 630851) (lf 132506789404873) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 335909) (lf 7315529805) (lf 68727060930667)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 130304007577765) (lf 50583441014804) (lf 141303419363505)) (node (node (lf 10256777044239291965458) (lf 139653412798566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3355738132) (lf 68725718491165) (lf 68727664902236)) (node (lf 1319071) (lf 1630403) (lf 15772442787) (lf 3277089))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 647239) (lf 139104396091627)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 1433771) (lf 5973401673) (lf 974931)) (node (lf 101715094462613) (lf 12282388647) (lf 69825498701911) (lf 69826908110942)) (node (lf 35736342732825) (lf 56630687899719) (lf 131407143526567) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 105564391079976) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 1677893651) (lf 17047249022) (lf 1677893651) (lf 1677893651)) (lf 91880723694654925561987088) (lf 6510288921) (lf 1859795)) (node (lf 7969822190145161560200) (lf 1581231) (lf 9371954918371161129118) (lf 1157564759124213952)) (node (lf 123708011454623) (lf 3837319128084159954952) (lf 7047274569) (lf 3342687))) (node (node (node (lf 918828891648401540) (lf 109962706092076) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118005452542083208) (lf 679955) (lf 9372026984762365821102)) (node (node (lf 85772108734610) (lf 16107823216) (lf 85772108734610) (lf 85772108734610)) (lf 132503030800529) (lf 14967070931) (lf 17114783975)) (node (lf 121506572230797) (lf 1581121) (lf 141302345474265) (lf 3326217)) (node (lf 3615787041520735256611) (lf 876611) (lf 131957033582792) (lf 11275395112))))) (node (node (node (node (node (lf 286739) (lf 1597575) (lf 286739) (lf 286739)) (lf 15235080355) (lf 1794253) (lf 7449976939)) (node (node (lf 385055) (lf 126455380754476) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 981902380672499858) (lf 62129856946225)) (node (node (lf 17044108140563) (lf 123159664394326) (lf 17044108140563) (lf 17044108140563)) (lf 450611) (lf 68725987057755) (lf 16577650871)) (node (lf 990879889489084556) (lf 12953526449) (lf 9445746397716005126304) (lf 3293455))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 303109) (lf 14832771277) (lf 8389533805)) (node (node (lf 3288473609) (lf 12885450816) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 4353827965996922093590) (lf 132507057660081)) (node (lf 118209782161559) (lf 294932) (lf 139103322218701) (lf 1153060609204256988)) (node (lf 1302679) (lf 5167980613) (lf 7315431461) (lf 3309863))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 10846928735012546469922) (lf 1827023) (lf 132507057627309)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 53332287348761) (lf 811091)) (node (lf 101715631349909) (lf 106115288719529) (lf 105784551419033653416149022) (lf 141304359002337)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663461) (lf 132505178579089) (lf 110621361578709332567638062)) (node (node (lf 1946361877) (lf 126457259802696) (lf 1946361877) (lf 1946361877)) (lf 106114751783081) (lf 123709622395033) (lf 2023543)) (node (lf 10671595675) (lf 17114341559) (lf 53332689952801) (lf 3219847)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 860233) (lf 3260783)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 1794243) (lf 15906726115)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 15772016811) (lf 6241853461) (lf 508967238012370992)) (node (node (lf 47832447000599) (lf 139652339056726) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 6510321741) (lf 8523833451)) (node (lf 6375612447) (lf 1153027619828400288) (lf 843875) (lf 3277079))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 92370051022980) (lf 15906480325) (lf 68727060930605)) (node (node (lf 5436219409) (lf 13893107776) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 8191327264458147414166) (lf 9445818464107210014896)) (node (lf 6715326495144419672198) (lf 64874877435942) (lf 1135030266232520908) (lf 139104597410012)) (node (lf 18144022470681) (lf 630853) (lf 59380607778852) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 62128917192781) (lf 1080994218401956012)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 794713) (lf 2023669)) (node (lf 119309428072601) (lf 105565532897448) (lf 140202833862875) (lf 141304358772929)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 1908841) (lf 3195229))) (node (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 468396903785332744) (lf 132506252353681) (lf 132507192090799)) (node (node (lf 204821) (lf 14362001487) (lf 204821) (lf 204821)) (lf 97318390276241) (lf 6376104027) (lf 974903)) (node (lf 14698111123) (lf 1499295) (lf 436900846807679008) (lf 3285391)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 7584161833) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 50583441129492) (lf 132507192107217)) (node (node (lf 10256632915856673923090) (lf 139653010145376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1466531) (lf 8389369933) (lf 68727664902236)) (node (lf 423355959239458838) (lf 680003) (lf 6913024035) (lf 3178785))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 8707854109071898083468) (lf 7315497005)) (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (lf 1450159) (lf 9076798001593970114710) (lf 9445818463007429755056)) (node (lf 396334361072549908) (lf 12416639143) (lf 1826911) (lf 69827176611950)) (node (lf 53328528793625) (lf 109964384813188) (lf 4353927054535982596166) (lf 3260743))) (node (node (node (lf 9740205152083120300036) (lf 139648446742556) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617059360931) (lf 62128917192721) (lf 62129856929895)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 729113) (lf 2023651)) (node (lf 7969822190145161576596) (lf 1400987) (lf 140202833862815) (lf 141303419248833)) (node (lf 123705863954589) (lf 3837283095438648967176) (lf 7047274537) (lf 3244383))) (node (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 1728595) (lf 140203773485287)) (node (node (lf 172037) (lf 15435874383) (lf 172037) (lf 172037)) (lf 132503030833297) (lf 14967087323) (lf 7986798679)) (node (lf 144131132739452940) (lf 17114259631) (lf 123710025179297) (lf 3178761)) (node (lf 2617548835) (lf 745549) (lf 132506789404841) (lf 3277179)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 6241755205) (lf 62129722712109)) (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577741) (lf 1761367) (lf 132507057856721)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 409636) (lf 105181121531399715726917660) (lf 8389492828)) (node (lf 14966595743) (lf 1728707) (lf 1053968771877191842) (lf 3326241))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 778319) (lf 132507057873069)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (lf 1433767) (lf 729175) (lf 974899)) (node (lf 119307280507029) (lf 12282290327) (lf 53332690001951) (lf 17249067247)) (node (lf 53328528777241) (lf 12027664488512367419458) (lf 135805726941351) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 1677893651) (lf 13422420040) (lf 1677893651) (lf 1677893651)) (lf 91882494582086001678942224) (lf 5973286937) (lf 1859763)) (node (lf 1269787) (lf 1581215) (lf 9371950412022486253726) (lf 1157564758318907584)) (node (lf 88521223381137) (lf 128107668906183) (lf 7047274537) (lf 3244397))) (node (node (node (lf 918828892453707908) (lf 11543371820) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034123400) (lf 6107619411) (lf 9372026984762097385646)) (node (node (lf 83572884127876) (lf 16912449615) (lf 83572884127876) (lf 83572884127876)) (lf 132504104607889) (lf 14967070875) (lf 17114783959)) (node (lf 121506840682637) (lf 532528) (lf 123709890896033) (lf 3162383)) (node (lf 11208532131) (lf 876635) (lf 131957033582760) (lf 11543830572))))) (node (node (node (node (node (lf 1161964990027153412) (lf 13422878792) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8338730055520019054755) (lf 1925325) (lf 7315742819)) (node (node (lf 647199) (lf 131952938975276) (lf 647199) (lf 647199)) (lf 11611234467) (lf 6241804357) (lf 62129856716849)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 8389369947) (lf 8523849851)) (node (lf 990878240020267148) (lf 12953526433) (lf 9445746397715736690848) (lf 3326223))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 15906513101) (lf 7584194637)) (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 4353854988144777674774) (lf 141303419314385)) (node (lf 100615985488019) (lf 1499191) (lf 123709890863261) (lf 140754468897004)) (node (lf 14966579351) (lf 598085) (lf 59380608024644) (lf 3326247))) (node (node (node (lf 1122313) (lf 10469629980) (lf 1122313) (lf 1122313)) (lf 10847144907794660253730) (lf 1958095) (lf 139104127393965)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 5973401673) (lf 811059)) (node (lf 101715094446217) (lf 106115288719513) (lf 105785658228184424664121374) (lf 141304359002305)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3260753))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 132506252353737) (lf 110621361574202983892762670)) (node (node (lf 1946361877) (lf 131954818023496) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 123159866687688) (lf 1040503)) (node (lf 10537361555) (lf 17114341551) (lf 53332555735073) (lf 3227907)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 860201) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 3020202019) (lf 1925315) (lf 15906726059)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 15771984035) (lf 5973254165) (lf 508966138500743216)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 1499315) (lf 8389402717) (lf 8523833435)) (node (lf 2080595991) (lf 1597507) (lf 876643) (lf 3326231))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 94569074278532) (lf 15906611405) (lf 62129722466349)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 9076798002144061571222) (lf 8892402629997261095088)) (node (lf 7896026205551422750854) (lf 64874877435926) (lf 1135030266232520860) (lf 2089087)) (node (lf 35736342749213) (lf 565253) (lf 1892455) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 53331750395921) (lf 1135037413930401964)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 6510288921) (lf 2007267)) (node (lf 119309428007049) (lf 105565532897432) (lf 123710025195679) (lf 141304224686305)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 7584161895) (lf 3244381))) (node (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372936) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 1946329093) (lf 14362992726) (lf 1946329093) (lf 1946329093)) (lf 132503030833321) (lf 8255152219) (lf 8523800679)) (node (lf 981871590655615122) (lf 2089143) (lf 436899747296051232) (lf 3293443)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 62129453998121) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (lf 3020234789) (lf 5436448837) (lf 1941613)) (node (node (lf 1433759) (lf 13893025846) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 48384015106068) (lf 132507192107185)) (node (node (lf 10256777031044749778962) (lf 131956831289446) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466515) (lf 6241755165) (lf 8389607532)) (node (lf 10805829787) (lf 811075) (lf 15772475619) (lf 3211553))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 1695823) (lf 68726792233005)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 1777753) (lf 1007735)) (node (lf 396330512580509704) (lf 12416639127) (lf 53332690034775) (lf 69827176611934)) (node (lf 53330676293663) (lf 112163408068740) (lf 4353927054535982596134) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 94569274638376) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 101553310987325458780586000) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 6510288969) (lf 2023635)) (node (lf 7969822186296669536392) (lf 11946770586) (lf 140202699612375) (lf 1157564759124345056)) (node (lf 106113677910169) (lf 3837319124235667931144) (lf 7584161895) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 712787) (lf 131407411994799)) (node (node (lf 86321931657363) (lf 15436734566) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 14832853203) (lf 7986798647)) (node (lf 86322065875085) (lf 17114259615) (lf 141302345490641) (lf 3211529)) (node (lf 3422855203) (lf 745551) (lf 128108608430249) (lf 10201653272)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 3020201989) (lf 7315497029) (lf 8389501035)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 52232641372183) (lf 132507057856689)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 409620) (lf 139103322218715) (lf 141304224719069)) (node (lf 10671579287) (lf 1859779) (lf 7315677221) (lf 3211559))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 909391) (lf 139104127639725)) (node (node (lf 14027202705) (lf 1695811) (lf 14027202705) (lf 14027202705)) (lf 1958063) (lf 5973401625) (lf 1007715)) (node (lf 119307817394327) (lf 16577388711) (lf 69825498701855) (lf 17114718431)) (node (lf 35736342732817) (lf 12027736546106405347394) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707362447494) (lf 114912724066449) (lf 69826438324327)) (node (node (lf 1946329107) (lf 13893173320) (lf 1946329107) (lf 1946329107)) (lf 97318524526761) (lf 123709622509769) (lf 1728691)) (node (lf 1270064574955225115) (lf 2089153) (lf 1843297) (lf 3162371)) (node (lf 106113677893785) (lf 128107132035269) (lf 925801) (lf 3309933))) (node (node (node (lf 253969) (lf 13892943916) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 85771907383428) (lf 16913129596) (lf 85771907383428) (lf 85771907383428)) (lf 7084346957107568115856) (lf 999920078253867162) (lf 17114783927)) (node (lf 121506572181645) (lf 532512) (lf 9445746397716005191888) (lf 3211535)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 128108541313192) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p2272159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc202852e95ff18b438e4afd8d7a0c7a57dc7070e312be60768aaa95ef283418f4af591720dbc446448d860a1c64246831e95e7134453c446380da2bc400d80590452030415084630516104a578c227050e0a82577c287040d2bb610482270452254c00d80d915d7059c0c14ae98d9a1b3c12886710b852b9e17d806504f90cf619e827c946f1b343678a3688fb11f429b84a095cb1c1c39b4ae180da2b82571ca0914262b860ee81888ebf1fbc3af800695bf0ab41964add855a1a2a56dc6c3063d2b66033827c8ef31fb43bc4ad78df619bc2e04ad58306060427b84310a592b4e25884b308fe156a568c0f315572aac18f47c18f820ffa567c21b0bc609c2566c6170e392b2e30b872c9593114c1ec49bb86860af44dd4ac78db6172a562c0ed02712b0e09c8321008e082413a471b8d861c6a560c47709762afe1d38496957b019c1f545958b2616544a64abb8a1e125255cc3c3149217042cb8412956f1b0424a4ab5860a0c72559c109020e2572558c21b12a52abe1d38a84955b0c84555c6c909292aa608686f9065d2a9e0f189be954b0eec2dc42e185e20b8404e4aa3893e0f6249ec2db127a022a550c4d915192a7e16883828eff1dfc045431b84360c6a54ec58d0b692a6e1658382953308844d24a9781ca0c8254ac077054d2a4e04587c30fde1df2532c64714c92a4623b8494951f0b2c1384a8d88a215ba545c12906852a2637688a28f7b1ef41ff4a8783760dfa542c58d0b4d2a0e09284b09503158c09a45e1874e17842d64a7f846609aa53ec1c9026929ee079851114ed29e62d586c5092d29de2658a7493670e9c4d94a75874e126a539c6e9123529c6076849694df0e9c2d34a6d92862152535c0ed064129a616881ab0705299e0ef872b086606223dfc5f90d691db61ff876d0f7d299603b82a894c71afc2d44a618d1a0f4432983b90b95297e14582a6931f07644c74997824a0d0c0aa81590056265a52ec5ef08a20f6252dc125068525d637b897494b316a435f871694af175452ac23d04d508c60768324845708ac006823094a7033c27c816e94a3189438b419d833a293e05d809c949b19ac525c63b0d5529262a58a4788fe12aa522c75503da1622521c1ab06fd2906182832e947f0c144bf4a3d85ce027251dc7070e2928e606c8954946f094c2e34a3585fa0ba404e4a3388d602723dcc0bb056e02723b0c7610f720ffa518c6cb090e169a517c125078612c2516c6590a761ce2515c58d0b5128a6197832d0222090c120895c944f1fcc3b14a2585b211543474a23879217dc1e24a218e0e1c5a50fc60b057e19ea50ec0a501460e0250dc6050c12169a0d1c1a309fa156a50cc4770945285e1eb80a707a11cee18f86c9092d1ce639d86b70e71285635e86c30e6d284e0368a089423077c0f088b093fb0bac4fe49cf83da273a507c2df04e927e627289f8941b1b0c38c4a0b8aa60272504c36b06da0272503c2bd04f9281632c868894071d1c3934a018f760ffa4ffc5f7116525961b88964932f0c444cb49fd844e09d24fdc28706ad27e60f0815293ef05a420949f58f1e0ffc3b9c7730f8126fe1ad89be93e714ec39b49dd86ae066c4ee49f185be02724f7c58b0b5527b629481e113d7119c272858893d317e40fe49e786ce0da404e41fd84fa07f413f49e58a1e15ba4f1c2e704f9278627281e102b1277e18b83150035277615d809c93b7254c42c49d985de190c35a49d789fe104a4e3c4b709ca138c4e349d58f1a1ed63f387b493a70f0c38084b093a31c1c3198716939f1d4c1c649cd84960c441a149cb803627261cc839b07d5271e4d98904938b1bb44e1c305065927064a9889a937f0d7404e49bd856a26ee0cd809c85cb0b9404e49b984fe09f40fe822e936f190c39349b587da0fac21183b6936711dc24b49b18dfa12ba3c8c7f30f2126be31485df0b5926b62ef85aa935726ac17582ef116926ae43a82f9110d26a628884cd0935269e1a582eb04e926962c685d10b55268e23b84bd092d26863a288b0933f13940f68158933b0be435947a38fce1e8a4cdc08b07fe1dfc3f987ba933314440e1856a932f0c4c00d49958c2e1c9a4c9c5270a42104a264c4c911c1264628c8718931f07ac04e498d8bba23924c5c08b00aa1df43f78774931301b415449878f6e1e1e04587730f0d2616104831c9307085418e498180da03024bfc221063925f6101826092f7076c0f7809c92f3185c38d49778a1e1c624bac23d065925ce1d0849692e31bdc497496f85f6018413e496d84360c724b5c047018125a60e4837e92cf11b42c2496586e602724b1c1c306fd25862c6895f842e16a24aec00701161d8c3f9877e92b70c141b788928ed3001c3b4876692b3250c422495788fe12d24aac305063d254e182832092a3163411085a8929f0eb44a6c00707fe252e3b387ed0f79252606c831e928f0b041be494588da0bec3594771800e1dcc3b8494381e60c7a4a0c0a9127f022c16e893d8efa1fbc3d4493b86aa0a9249cc1e503aa027249bc5d10bce23941298860926b17d4129827c926707fc1488931881e006a3b2c77f0f021d943b487630f16001c11a8114925f08f42db86c70659196e121865b0b6d24b6089853d1257128c364832e924f249c494c4c309ae2382493c905098e238a492c5df0ba2245a491c2d106f9) (ReplayFast.packedGroup 6 0x25e6556828b092a082415186c112f116ee0f385bb06a20e343a68b9d171f20ac5c78864973b079c28089bf00da2e7426a8837104a1c1c4c9828b12f20a925cec501172206041aa893b0542185c1048715155a1c1c5c0c0ed106d16ee28087130b7623ec4158b2789aa2c1e07684950d822c1a2ddc52103ce26fc23480650b750e161c28b7693cb0d7c44543858e262ccc1c286ed16d22a243ff8897164d0e164f282f109ca1c4c599838b070a2e044df8b9b888a11042c34b81808200fc4cf44b395f6240a256c4ad0dae12ca4f2c4e50e262ccc4f28b810a6200440208009007e03fc0a945318e2614c44df4b81826205c429385211702201440587ff16ea104c06c817f12a60824154860f05412e6638083c309652e0638989e509ca2ccc280835f137e240c44b8707060a2e5c38a80d902fe185c5c083208a6310042048530972f111422088970b0e0c141978389020605524f2c4e5166611a403180c10b7601b403584f50b0e0e244cf815b019a03fa046cb0f1692048c280808d160a2e5c582850113ca1aec376881f171b03b424a49e5960a1c4c5bc8501164a26fc1af88091006203c40987ff0fee205c182832d065e03b4556849b0e0e1cd401481f50e2a1a0c32e89e5038e2aca592c7130a5e078c1788b9a811b2c3c5a481230a020234592888696ff040c0238152964b0d7c4458707160f189438a408d811a2d223c1c7e70f0513de24f85b8811b1c4c5998501011a13dc1c28b7f008200fc407815902a2133427180d91522203227bc08d16fe00fc04687130a5e2ccc5bc8b7f0082203c3ff84cd0dda2e440a984e3101a0d7c40b853b16490236389852f16662c1c046809105e2018c03680c1084a14b427c818101ee03e400d84f701b21c4c2978b91099a226c558886889ef0d2c11381fd13fa0a842fb897c8247140427b812317322e3401f871316f226fc28084f702462e64389852f05e62c140f18b9b80da2e440c084f9170624ea5cccb05172f21cc40e80ed12a6125424d86c10b4a1c525c6c4f702461c4c5bc852f165e2e325cac7150412185c1544b9384122ab25c8c50101b205fc556849504121b044bc82a8971b0bcc5c689bf0ffe1fdc3fd8b8f81da2ac25c6c5f9137e010c3ff87f704f203b45c5c20912a52cbe17981e313012a263738a88960b133426a882e824713dc091803f00c62dfa091c4f7160a048c439888310ae1bb45978b8b11012cbe1828713165e25d44424b8b86be222c5c2c53b15c9048e27b8b050e262ccc0918b8500821ffc5c4c7fb02a62e1e06c8ab0970b1c4c59982f30a5e26045bf4b83885e14b25c0c20905512dfe3898b79137d2cbe2f98b2e96fb0c144ba4b7b899a12f448241238e2613dc2978b3305e626040988b7909c6048a5bcc401081214b25b4c6eb0dda2262091c35f0e26048c59289bf102e203c29d880c930311ac4c04b058a020be42fc834b04fe08245824b3580da060227bc7130eaa119c1af8b7716d213dc5bc81311666139459a81230b0e018c29a8b2496f314041a88b7b03ce2de457b4b7b85e61d541c64b3585e6119c3aa871302622ccc27281230b0e14d427a85bb164b2b9440b89be8b7b2c9459a45bb818210c4036853089ef1c4c3aa8b6905e6119c2fc86b50c7a13dc03385bd01e603b44128993103113de389875508ce0bcc5b485f90d6a1acc371863d09ee16ec00489be8b77119c2fc86b5085e16ec27283b707d20e6c2de899316f303cc4efc0ed10310ede1cc83b68b7b140457b45bb964a0edc1f744f7885e023404881ef00ca19fc060806d053e01ac2988279081a13dc2de85bb13be1b825bbc35f166e222a5bac041007e1fe44fc87f696e717cc33786b296e322645b7c4bd15a12db610d8a2a96d310042048b6916d705c42984b6988ce0bcc2228b11109217e40f3838d0b0e13941a84b678cd618f43584b6581e62552593c4df164d2d8e1a5838c96c30c144b64b5f81da2a425aec3c309552d6e23b84bd09252d265a4888d069a14044aa80d901e603b441f8821168222c450884e502aa2d660818b57860a1bb41974b558c4a1c725a4cb4911192d4e0d280d696931bb45a3895501da20840338b4896a301cc5a7c229054d2d36039817b1697277c1ab4b49860a0364079883f13f2040c1974b478a022d164588b41899a0c145a04b438d821c525a0c71d161a169418e4b3f8d8a122c2d54b3d84660cb259dc6170a021c7259ccafb11712cde2808afa9417040c50c499786b2228a091c6e50dce1bac3768a731206236c40b8837121a228c2f98b3309c62cbc1e1812502460d1c4cb84b300c609645054b358d661ad4217860b08252cce0ef81ed0a5d2cc60d2809c965f138c38083c3165a14b427b84f5095529ce3738a729573040c251412389ca1c041e18a49165a0fb455c84130ae611a433b812309652cb6215842507c92cae07c815a96530d8c1b0809c964f1d342a8858708d2279a4c6c98d0be2176c4354b2587320e6c1f2498d931a2182591c21515692c860798a90963f03cc40c42e585ee0b9258ec37506ee027258dc4690b0d2c6609281588247048c04e4b179472054258ac06101812c4e36687409623111c22086b2961f14041108b04961b1c64585c6c109252c2623b84a4960f100c206852c960b283418e4b03941a260a580cab5113514ce17b838c8a5f)) (q (ReplayFast.packedGroup 6 0x229c0468aa9065a0cbc4a98109020e08245c7807700da259445c87070e6a2b9429a87bb0a1e1d9a3ddc715092a185c23a82a306aa0a2c4eb4767856207d428385150a8a1f543e987ed0fe61d9c3d087bb000e0ffc10c865f048d1d6e2878afa85c70bd4171809c8d4f12dc268858908d222a2247c06d15c20a9407b80f9091d1826031898087eb0fd4446808d056a200445688a7052a02741768ae1170e216a14ac19b0342061414a80731695118e0368ae108da16240a480c087eb22342318801115a1c4c1fa81e103ba25943ad43f58c1222342318801115a023459c8a31111a1bb4046871311721d6438383f509a222a435385b18a6a1cda1fac7130eb21a0445c87070abe04c418286ed11562294046832d065e2b9439a8715020614d40c982b10c0a1a9c2d8885b12ea08d433187e30fca1fb43f387670f161f5c5a28545022e0fd40718530968b2a4408880f5000d2ce640088ad011a1c4c3ad8a31969a2592304c88d0a1e284445885150a0e118c18286ed100222b445588a5011a1c4c196832f169a040c4b288b90eb21c1c57287350d0214d415886a7115216c442d89750be22a8c302860914612a8e1ff86630f761fcc3f046a789ca119c2c045b18ca608cc40088ad114e16c427084ad0b020f1c3538701095e1b6c2e145b18ca608cc40088ad114e22bc1e284770d96162c2d888b30bea1712231c463154607845a24aa388c62004456808d169a259459c44638dda023428788b11422118c25b84bd0b0622bc29a855115ca22e2231c50f142222c4231885b060a1bb440088ad011a0cb41978b4d12ca22e457285350b06161427284e1089222a445785f1093e2a8c1e882670922254a5a6c06d15c22e3c5a4c0d91715118e0468b49169a157c2314b4d969a2d125c7c18516ef0d541504b49969a2d045a447ab8f561f9c3cd4b4d811a143c5a48463942222c43768801115a229c5768b4d0a6a06a457288b906e2153404e846301ee2b825a6c5830b0a13940a58ae1030606240b4835500ee0a8c209863d08e52d2650888b1100222b4453808d169212dc26884bd0b06162445488af035211a4033809d02b2056c15e811f01f209d4113801a9693284445883050dda200445688a7065a0cbc576823304ea09dc023806100ce17344548aa315ca259445c4aa38a6a160c2c284e108922a8c4574b37897a13544164b33885e10c4152495989aa2562592c0110082002401f80ff02a12c3e10482a094df04942564385886e22fc47d89031056219426a80ed070a28ea536c06702b5264e10d881a92f303b418f43858c56186c298408d870a0d64046495981da2ab21c2c08d06de0e12247c28700350e1659b88b8811b2c3c0468b7710e9048e1828a6c811b14040918b8f0a02048c0468b2514de0e141828b9f15a220642478844870b14041c288df104e201c45e84d501da2e844c9828b169a2e4c15043858a0213441c2882b091f03b453a438589a214041c282eb17421fec402880910061fdc4c980ed0c06126c1d18530870b13442808385100a1fdc4c980ed12f10e162688b9103ce1404247882501da125436087150c2e0e12247cba5174d048e592808d14de048c4498501091e20f4259c0f315ed123e44b87ff1742225c44889930ffe0a2c5a68ba70542185c31e82090bc2227a091ca6f164a023409184d1060a2564268880711be2e8426888df117a264c403828b169a2e9c15086170c7a082447385df12a6123c2d6412394de2c94046850115a212cc46f8807108a048c4738ba111be22f44c9880705162d342808ba70542185c10487150d7e177c2d444b394de2c9428084b315f62d22259c50115a212cc59b876586be2152298caad092a0864105847b08f22532259c35f0a6214042598ba08af71d94045453186be1bb45c885310e262ccc2808bab11f6240c2bd834b10ca1bb438387150bd622fc21b830502622e5c197832d0e6a2b9427082390d06064c4778b5b0222127c1d483d90eca0134045457b871a15ec5cb4bab97221c4c5998ba507092ea636685ca974f264c1458b4d05490e161c289be974b140430b87150d820e9c24945318dda140456883050e262ccc179875506be0cbc0818531100a202c01f87f9102e264c5c887070e6a18f40a986530af21ac2298c2f30eaa0d7c376850115a2048c298885508da1c1c39a87150ca6185c35841238e262ccc179875506be14045c881230c2e1c545d287071205048e179812300da26fc22384410d612e961798755071a0d2c4df846d00da03040c0805706aa24ec150863d045a00644c94a6f964a023428088a7115a200445484d115a220fc4c9828b169a2e9415386170c7a1c5445a86bf0bd629ba5d2c4d104122ab42f283a7168f2cfc2494b25961e140459288731682220a593c6590e691dce1ff87730f3916ee2dd808a879b15a41e684a0964b2c9c0468b79164a2d1c3ff4b7989a213344714b4986be205a0fdc23503f52d1e59285011682203a592c71316f22c944df4b27968e2232583c08b039a16ee3be87ef0f290e16036812392760602046cb0f0a022d24091808d070a16ec4438b27103916ee28085bb160e2e8e26a881f060a2e7e26a894310312c1e5688819160e21422ddc5010b762e3e5ce881e8b7714042dd8b9f05d62e3c5d0c2f1137d16ee28085bb173f1fdc5cec0ed15ed) (ReplayFast.packedGroup 6 0x217a3fcc80d10851fd640887f48fe71fe43f947f1902e1fc23f7c7fb0fdd1fb63fe87ec8fcf201c3f348bd8886288a209c80b08251ebe40487ae873701141cd438f90060e3a402c04312f90f2622183c8878b110c1e243c788860f1a3ecc80b0fb10f0621d83c0877f10ec1df43bd88760ef21e0c39307810efe1c983be877b0e4c1de4413900a104a00cc0190825003e0078412802f005c209401b91a6006a453c8cb0035224646b801a904b209400d48799122006a42fc8a70035210e463801a8feb233c00d47f39086006a3f8c8db00351fbe42f801a8fdb21e400d47e7917a006a3ecc8c300351ebe460801a881b103400d439b8736006a1c7c38f00350e761ce801a8807100c00d43998732006a1cfc39f00351eb63d787ac8f4f1ebc3d3479d8f5e1e723c7c7af0f1d1dee3d7877a81171f6404540078fb2001a3b5c7e70ed51f1e3f387c68f431fb43d0478b8fda1e2a3d9c7ed0f651e063f987808f9b1fcc50047638fe61d8a3c2c7f30f991df63f7877c8e231fd438847818fe21c42045c78501151df63be808a8edf1e0404540078ede001a3b5c76b000d130637a8a28879b13041e645bd962216f2496c6f912592a8e21f8aa28b2b0e5c2ca4a1f897a2a424e4c447143d26d64e489b492c317544b043f5897e0fd255ec4d51589299e2958a668cb71bdc32d4a5f8bf22b9a529c63f14bd29363a18a4c945717445154a238736288a49bc5e5126d199621f866488b310e422c4663887e198a333c43f0ccd152621e85488a8b10f42a24547887a151a22bc43908ad116e21c845a944f17d457447b9888e1ee20cec445033911ce220847288e31104238446f888211ba097c041025d04b6020812c92fb0ae44be425f8086097a12ec04304b9096e021825a84c3010c130455b888a156a242c39d09090ece1cc83b2876b0e641da467b888e19ea33ec4470cf916761cf859c8abb11142ae4559888a15621e4c39b07910f161cd83c48cff111c33f43c787360f1a4c8c17914a5068e22281a2929711a404e47bb8cb20a562c685b682471adc38c4107820e048c259884882470a541ac8123020e2e8c08386a7107a1a9c08381230ecf20643a6c30512f1123638083c30b810fd623b810d0945048e14a8359020e0a54091870707ea12344c8883c8af70f0c55e448d8e0e12321fac74d0d4e20f42bd88510ece20e44aa8afb01c603d4182884710820c74510820b0c36001c4a583f48ecf0c141a589bf065a0cbc0308233020609d45a481508af70c143dd86a7108e2104098876710722ac407a80e30af51e0e3c1808a937b001c51387888af726fc196832f013e08e42bd476786960e343aa89bd10991d3635e86ed128620f2091c295020e0d7c09188a28d4f146456843ff86120c1c10c876887eb141c1ff438581da2bf2083c10706b20a52083c3f5052a02343538445088210dc45f889710561bb418284d501da254c59c88f30b0a1d343aa89030e0e1eec576838515520cb41978ae50e6a041c3b34aed8d4e225c376830507ea20ac26a8295011a03b445f843712a62ce44798445088216143a689030f761d5447d826315d92ce62878abb09361b042d2853095db03b43838305065a0cbc39a8ae5155207d408382b10cb2091c3b3879f09361fcc01487638ec6001a353c3f5052a02343534ac380b209d24e0c7070a611a9e35389be87eb0a5404683f5138228c61ac88969383110422289c10b0a16043a6875509ca138448188ef1462219423b83050dda1c1c365858b0886111c1968975046623dc30085c487ff14541ff4a318dda111422089c10b0212dc2c2875511f6139446f85eb0e9a240c27088ef060a230c1a58aed065a0cbc5728233093e09d402383a707ad270647989bd8a1e2d021fac29506b20fd23ddc32f03262b92144c289054514c62878714891f0e9c1e84463874e16b21fac08d052a1c4c4df806d15c22e3c0c280d901ee03e4104893b0c2e0fd4207848f0a621d54231453180da2e3c298806d171e08245a68321113e1b1c324c5ed0b5114c610489da891f08244e0440f8a1e133455643f586962c54578838d0d42109c00d840f0c9102ee05d89bc852b0fd405980bb052a20044568a0881671eec1fa82b5052a2004456808d0e260dbc1b688b905c60274373848f0eb202cc05f818901b22b9429a85851162143c5c9853093031b1c2d443f59302066c1fa882113ee20fc14a8801115a0dbc1b588b9013a24e438380b11162143c5ca895893030fd441089f7130220fa4fbc0ed13af146457b498187ea0a5440088ad011a0dac1b6809d0d4f01b45c78189030a00dc0b380fc87eb0fd414a87bb100222b40ee8a0887eb0fd43dd448f899a22c440088ad06de0dac1b687590d4e02721fac3f5116a0a5440088ad114e02341b5836d013a01b42478ae1171e185c06c82090bbe1f962d487d58d8e0c821fac295100222b4453808d07ea1eee41f84b38a3212ca1fac36b06da0274036848f030a191431e89f6852b223414a8b65107d0a5644683f5069e0a52298c8ad10020b8c45a88ab114a143c55d86c10e2a185c30d862b054e14c4141885b05da027214ac82101da200445688a7011a1eec15a8295013a0bb4558885a8f7720843dd81ab01da135418286ed065a2b144a9823304ce2b0c42d47bb904203b426a83050dda200445688ab114a))) (q (q (ReplayFast.packedGroup 6 0x1d0267fc0a7014615b25a1cb43092533f617786ac99f707d418e46238e12188c38b4aa9860a2aa267cc213063933de11c823512b933d619885b902060ee42584cf38aa212ac2568481034a04b2678c6f3138533ae1828ceb06f933be385871899db1c6438b84210a0a1ef2675c32d04ca0c72674c2d319cf072c1c14ce583560542671c53d0a6e266a63fc53518fd338635f85a699bf03941924cdd81d2288a66dc77f0ede1d8c51180db063d33664c0831c96db18945b64cbf997e169a66bc61f0f79335651186ca99a7086c2d64cd18bc6086c1354ccf8c36333a5a0c2c91682266c667c7090e2d333632e86571335332e19283ff063d3326015803704f5331e0628114998b173c661c6ef1983196454e47bb8b9e1eea65fc6bf0e291b5636d86d5150532f6228856c997710ac1db4cb98aca1a3265bc3810e7227cc0db81cb0cba195c387899b176e2e442108568996b12b40d48ad299571c346554cb388ee1282658ca1506592f9630c8be4995f032408a4cad8cb22c9c39c870d174932ae387899a992316ac0238c909953288c1904ca78d8a16d2652c5970dc1328e3878732972311545c844c5821a131455486c909452f3e10d8bce9943140c2868bc08bdf0eec2da410188a217bc34640fb81f6002c080453383c614ca63fcc7f0e81327e0db837e993b05640ab8c9b83ba03fa64cc6bb08ee11ec2dc87630f620ef2649c2b91925325e1128320992b1bcc5204c9384060a4251ec2fb147932461d083e6991f0ef4646c7b30f79322e10d85aa9297160c2c4855512953226361873498e318846384c87851e081a642c30b061a1d8a641c10d0665320629d856898ff194c2da4c7d8b4e1b142494c7b8a0e1c6263cc4bf152131de2878b9c98eb146457d42f185e22622639c47b092d31c62c7895e98df19b43584c6d8316064c2b54c6b85620abc1354c698b421b2a633c58f0b4d319636285b898c719ac3a04c618f7a16443b44c5f9082266a62ec2f3020d316e163837c98b31c0c2cc82570b85315e1d7821d14f1315623c849298a71f1422c4c5185a607141c14c4f85821a2a626c6570e69312e28a862b0e29312621c843d0ad1311e1ca8391092531163e18456983b164460e4c4397ee266a4b9c0d912e5310632a85b4987f07143b74c3d80e600f261dc2cb111130e60de8134986f01dc21a4be997c22fa461ac6270f99041626a80dd020a04d2619c6270c3216943e0877108f6037424b4a938d161a3c1588a9308ad30c63298614985f23fc00c800f002e21e2616c535096e11242c04c2b972e190445a4c2988c21612613c6430c8e23ec00c800f002e006a612c6eb1431308e23385849843086c3f24c1f94461ef260ec20d0b51306e0768c1984360c9260bc4550d1930560e0856e976f1a3c5db84550efd304e16a837c97e32fc424a87d197f61f42608c26b004209ba607c7470ea624524d0c9a111713036605891f0e9e2452605c7450e862442604c439087e1a32603c419082e126a602c2d50701300e1ce839f0dc1300621c843d0ad92ffe480874711552ff6226850d0ad12fee24a841d092d1f463b687d10a391f2e5f8877d0f061f2c3eb854508ee268c24a841d0a392fe65f8854497ef0e541c8849697eb2fd445c874311692fd63a38751123d2fce0d9819302692fc623c84ed0929046e29d811a89e711e4281853909e52fbe4de811a97db063439b4beb887e10f43994bb78d1e1a2c2268bb697d32f842d683ad0f992f9e1d0803c97c721945f14be58c4e1ef25f1c00f0032005c3f74bd997b21162343c56d0d0e1ce25f0c6190b1e16a25efc4790a0612525eec68d0aca1ce25edc6570c321a2a5ecc78f0f912f5e0da813497ab0e341b182e0972f22b45cb44d9801e13625e3cbc709612f4e1d0844907d12f4610a8324979f16342ea85a8979b11643b087c2979707240dd884c9793225c00c800f002e217a5e3c12b0ab612aa5e2c2bd04b92f0e10b88809783038c07a894c977f0e9c2d54bbd8ee22eee281850d0f812ee6329868a976f195c3e649f38de227ca593c6ef164d2ed63b787b3077d2ece37b823d0baa2ec62c685b8975f17a41d38a78975b06840d484fe9757190c3954ba78c2e1caa5d2c5390a7e266a563cac709692e8e43f88870c822e3e0078b8e973f11ec24a4b978032005c0078842972b18a42f04b9381161fa43314b91889a266a5c7c01700321fb25c5c6db09552976165837c89b3006400b87f2809f013c26c8a5c930f10ec4c383c0970b1bec33a85c0969b179c434419f833e03540974b4b80da0a825a4c279028e09da5a2c8c911e225725a0c2c90c36266a139c2330662040c0a9827302a92ce63838ae506fe0df438c818d09da15140548afd8f0e1f6a576c6750b2e1852574c38f0f5e2572573c30f050e089c12582070daa0d0c090836b013a01841768274958b23cc26188ee89932b142648826958b131c26e882c951b0c5c18a840c9453018c23580c0852f0a6414b803c94470c1c184876894030164060497d8c4a21b246dc31506ad235e10d883891a70c5c1ab45c58b8a1b542e448cf82da1032465c35f170a240a463c283050e1f6404e48c38ed218c43de48c1854a0a8431e8019001e08b2453c4d715190fd637c83f48037204c00d4891901e229a43cc815112120963fb882490bf1ffc43c48439002) (ReplayFast.packedGroup 6 0x23026fac2b517420de26f9c727085e1ca26f8c04d159101ee0c18187016201ea6f7c00900261f9a6f6c0ef144527ee0b48a8d13f534f60768c971a7a0c82075c0eb18ad037606e8b9e9bd711d424a417d912e05f40f187ff137d37965b685b49bb71d6c4504dd98d66109c356417d82fa0dec6ec82f31b5e22843ff81069bb337641af88a29bb3376c0be8de5031201bc0c18deb11421d446ea8dd89bd71cbc6ed817d1bd62a243aa89670a6a2b926f5c75b113537a610f8a229bcf185c5104de581b237744394de38bca37861d384d11a81377e0b481849bbb08841924ddb8ffe225c4df4dd982d22f226ebc1650305375631d872a9ba701cc1544dd181161fa20becdd102f93726514846b02f61ac4308835682fb2284294889b099a148c2958bc90c06140444a888f06be228c0be887304422aac07a80e3063a1b2418384930ee20eb43e0853914291f764ac881e82fb2284294889b0a4637242958bc9099a180c28087ff112e0bcc3ee81d302fa0a1415247dd85e60a4c45087510d02223c1c68aab01ea03b440f834b10b2086c68f85e70b5616a41d687dc9b9310bc6e44dd186f602326e7c2091b9b14044ac4dcb85060a826e4c5231b8f18ec5e44b31807e0e3415a80b916613716361831c99bb0c9418e8cdd19d9086610c820b0ed1370e3bd87b69b83154427085828b7716ec0e74dbf942a25d2577c3150b32089c5774dbd860a1bdc11e83309b4f0d5c0d48da69b77191431e8c2e9b730a2c31e86690c2936de0b484fe9b6b177c3464db38c2e190c2d48221111536c61a5806102a12fc65fb8bf099330e5464c4b6d87262db2573c01315cd28be3828a2e990f166c64346518886111c2e2464b8c96101c3284cb78a7632da5a0c2d916812a4e6048a928f9710f43e54bf1887a2fc264cc6c51931365e1828a6a874b0e441d24d518d763542378c6f11b21333621f8ccc972310e45c84ce3887a338a495c6f91255131637c84c49ad7132c5fe4c838df2320a4a5cb9b1295329e3788732974b10f45d24c8f8dea329a63dc3451ad52db621e8c8e8a670d1429945d98bb22db2519c7431465317e4238c5e978f1c145e34ae786922b9a4ddcd81137528be2718a2e95871c2c63d4aaf85da2b0a2e9c5d3155d340e37e8d0295071c145414c87862a321a279c70f09e5309625e8c249747303c5d14a8b8e0a2a2a613c7051b2d12362f9848c981f18fc61349a1981e26826d7c75117552e162cb8b84971f21fc5c748bd808a22f21e4c04507910f1e02283c69b5b06240c1807302ce1fc26b6c903001e35b2620c47908f61dc46204dab84060972620c7b70f820ef46204da98bb20b541354da785760de22aec4f50ab92efe2c685d3177d369614583569b4718fc3934da1825e05621d5c3ab044a16aa6b6c9030032005c3f844fb8c7e1caa148c1a909f6156a0ffc35b06ae07fc148416d82da0c5c00a84111ada0d5a653cca709492b0e1148ac29ad734dc6b54d9f896a0f742574c8f8a7614e46474d6b84a617dc6b54d9d8bee170a299c533165134f61098d3c878b01141e24d9b8dbe12aa6ccc6290b9d2ec62e98bb08d37094c2e2869b04ed365e24081290969365622981cb0add364e0b38186954b174c2c68aa499db352c67643a5874a0eac4a64d918a7627cc36084a09b1f06941a14d8d835212d26c5c7070e6536260818b089b0f12143704d858c5208842e74d8380d206022acc741035215626c0c04100860d0a6bfc277005a09f26bec2ed00b235ee114827e98cb31942524d7988d60fa26bbc20f0ed135ae6b5827d00ca2ca2377c6ef0cc21cd26bac42d0d6935ce3838b269ae3194c2e24d6f915e0b444404d6d85760a426b5c03f008609f26b4c6250b9d359e379877f0a7e1cda2e7c58d0b9e16a23ddc6ef0f75359622384450e8119fe305867e9ac7019c13f4d6180ca09fa6afc5970cd2172a1dbc31104ae0d0a015c15500560562017c02f076d357643484b910cd356e188839a9ab3002c00a822c81ab1044308835701aa05ba545c3131515355e53d88ea89b3212426c4d558dce1cda6a9c7511339293e0cb8a4e8b931c042fb83c30b91354623a86c10b6213fa6a7c2bb057a081a096c413002e00641ce839b0ff2154437e84b50956138409642898c7a0a226a6c21b0612036c1904d4b8e12187c38b4d498c66351e1108cd89a8b18cc6a1c2210bbe33626a0c4971a7f1b142d34d3d8b4a30cc23c84968fbb18e43ee8d3b94460c7269cc23304e931862c78c609a6f0bdc5944cef95ee084c11280df1185142e2858cee99af0c9418e80df01de1b0c1838a0d0ed21c5c285851b19ad34d61108633063a1b0c38b49cf86960bac4e74d338c2e34c6280872a95e70e9c5794a339a0228d41b38a328fab0e8406c87d50b5534be68f85a89a5b1334695c51115a134a61a4812102b1349e1a489348333056c0cc81569a4b03cc691c3a709a21cea690c2af055a16da68fc6c712d934763a789d89a2b084c1128a231a29346e06f831e9a330c7436385aa9a2f084c3b44d15863e037c3b14d1381e62b02688c52b0c821cb20e9c1e303a5123633485970919343e33485970b8534361dc8cb283a7074c04e4d0b83060604218807a94672dcc6808a329a130294053868e9a0f077c5b14d058a222562670cce10e2d340e2a887490e81340633786fb0352)) (q (ReplayFast.packedGroup 6 0x97e1438315040e353c12f836f1c010cce15b837b002600344fd80190c7a185c14f828711b605944f881330e260ccc2ec80bb161d0cce10d85ce86570ccc35e832a856f0adc10d813305360adc6fc87d5956a227c31287d50e2d0ade4de8aef05360a7c42d8859060a0a1c4c2894705410a6e577801313b6382c143836d0026276c17183150b32095c103820906de04cc14d891f0e0e179c68f83250b56124438c429b82661c4c009800d13f60a1c18a859904ae081c38189db05361b8c531836d05c60b041b7801512d60adc2e583c31b0d298e143836d0026276c17183150b32095c103829b058208241b789bd15de04cc3008c59056e37f4312896b14c5276e143836f15de004c00689fb053e0a9446089db0c02272462c4a6390da178443049db802600344fd82870b32095c577829f11820a94381836f02661c4c37189db078627242e549db862a16643818013001a27ec00a8d86937b004c0998ba1137a0dec0098106937b004c553496b8bc618945dc86148fbb0a1c14f82a5002600344fd801915da37d23eac5e30c4a298a3b0c42f030910d623b810d09490ed636386b906590ade15b867a8603311c071876284931d7c3ba419f97ba0e02099c013001a27ec099819f1bee36ec48e419f8266004c143829f054e0a94113819f10de2474171816506da383405d80d90301067e1438013053e0a945d082a7044e0804104800d13f607cc6fc80bb056a21b447c88d10602179c05c80bf033e0dbc48f86e70faa006430186150ca61cd436186bf0e1e0c842d485ab01ea038c20f894c833f227c1a686ed12a6036407683b5106504ce0098133062a0a1c4b2809f053e0dcc4f8835706de0d7c00689fb049237dc15382a50412080416080bb017202fc1a6819f10b2276c37680d901da206c1dac151020629020cfc19f04df2d84446419f8bbe067c37486ed113a2bb4622419f8702177c60487d500322bb430a86530e7a1cac280852902f209bc44d87dd020205440ad889309c6067a137c26b14ae254c52088cd1c2909262ef809f050e23f446a88b710de228416a86ed070206ac124826f054e082470b826a84df0a1c18a86170536086c13585a90466162c1034249854a0a8430b82090d1e09c4224896a8267004c00689fb050e0a7c618813315e20a9415086171bee0824490886f0bbe1b9c7038cd30d7e2a4a099cc31178217b4009800d13f60a1c14f82c104de0a6c113820104123844340831503e6092449088d906ae02ec15a81a1060237d404f80bf064e0ed400c86150ca619f43b0838104e21a2c346818b0266189c21a85010a5224542668aad01ea038c4de8cc68ec323642f6868107021a2c3468627086a140429489590eba245441b87270202159436888eb184a28bc486443589f606243ae80d90abe0c8436383090b560ebc1d387630f8a115a1dac00d002a14ac3968189086a1b4406c80fd07420ed453c84bd121a28bc4d2891a84932f042f682c104de08246188271181209ac373829b044e0804708868103e60e0450e81ab0ec2194c32e86591b8a235470982491c2f254c5208e1581ea038c0c58cf69c271e7c3d28be901161c3c5f64dc5853e0a1c009800d13f60ad418080bf0c2a31163ea80188ec330245f086e70d1636d439a8bdd0c4e1afc38785ab07220e9c3b08c449783004c00689fb050e0a7c160826f0536089c10082091c221a040f9886310ba21bc43885df0dce02ec15a830117c202fc3ea80190c2a194c34587350c4e1b0c3878bc1064109be6188013001a27ec143829f062a0a9c30b8df7124209bc43789f102ca0d5a137c6e70bbe235447e868f0d16197432c89190b32081c119825704de304445080a7065a0ccc1c08c8503161dfa618ce110d02004c00689fb050e0a7c18a88b711720d5c0d089f110b637dc15280bb056a0c0405f85df0dce22dc10d87d5003237142cd8c309b8b371439a47d58a5610d43ea81889c23004c00689fb050e0a7c5d08af1054a37dc43785e71a3e381a549c73705aa0e0466882710d1e02ac5f683cf082e15945494cdd8bce247c66e836f116a383c44f4cdd86be0d644df88a303c633744a980d90a020622707c6ed19d5383655888a095df09345774e0b85822e841be885a93e3004c57882ed13e1381e15282a10c2e08242d44dff843621b26fec37d1169173e703836f1bfa21b42e7886a9bfb37f46ff8e03116937fe6ff8501031203646098953113d37f66fe886e9c0f38147038e099c1228ac48b4e099c12304c4594e099ae6382a703c91d0b9e246266eca630e29176655381ab19ba0dbc2ec8ab510b117662ec8ab5113d176670385d91c1133767028cdd1c1a24e266ece05033606ac66e81dd013a38361b58dfd1442383266ece051c123374706c91f1c17304c45c4e09916e301448e4cdd9c0a33746b98e07980a22ca66ec70711f224444688cdd10653816437886d1ad221aa701c5d9116537f645b891d05aa37f2700c86d10e235cc4354dff86fa1c7443782d5123937f643788a114ae24626fcc315050e0d5c0d0829f002600344fd82e31bf223026fdc86905aa244214fc287002600344fd831500ee01b400c89bf12ca166c46d81a114120de46a782bf053e18526fcc287002600344fd8315044e2bc45a580770032166c46d8d4f034202726fbc6470c7e0062460c2a50c8a) (ReplayFast.packedGroup 6 0x1f542b581c901251f5647d8ac7120608242e6810b8a7627cc50a86bf064212442d5409391e623bc29d8ac5041215ac0e581b701261b2418e40938ad2082447d87d509462ab45ad8cc7082e0f345ec407991f61f544798ac712060c3c1938205118e23bc562853b00f21aa439585010ad615a45ad8a1f08ee30945c681cb036e0e9c1d68bd9198d01e6102809308020aa408580790016202a085c20505460a1c154853b117e10dc03987d902ce27cc39c86c10e1a1c3c2518103021620ac07b80d70da21cb42808495092631b466383ad13e9042e45f84370392042c1c0856b0ada0abc20c80ad1335231e2228443184e0814405c80b08120264049840b08020df41bf82c103860a8c15484d900e6231a563c6ff158d339e47d812311fe1f54673887e8ef3014c3bc876e99cf23cc2e688bf086e28fc44b8221063a0c9436186c7130216ac31a862106de009c4818a230f7a2c4629c873693b70b3c6734123818e23ec0918b1113b633b41128d6981ea0c92676cced120628842108707117e35a418f8a231ae6361e27687369ae71c1c45f84371a9d35a667689031442108445f843701c6141c30f87bd144633e43b44d4f8f7a181439a4b1191e6143c091c12315ee1c7438c8a0d0e161c24588831d112e009445f8437138629040fa80c511852e2e5c585ca9a17059c19b80d693b71b9c4ed8749120533ce220844505821aa41c181ab0b0933b610288fb0882111c3a489470d6133760e5878697bb0e9c58640c78b9a081447d8441088e22b45ee88650bea17e417c88f711be1ac43a587550ea2240c47980c711fd311609284b4818f1c1c2c680c70756311262cc2291ba5311645f843719da288c18f4c319016026404987d9118e089c15140c78e0e2bec282858d0dd222fc21b83ab19da352c38b8a23063a1b2c10980c711852f765318bb996c2225a5d4c6cf17512a9e22184450d9a1b4425a4a6386b222b24fdc443088a12dc4fd49db8dce1bb44818aa7112d1f5637286e7158e240a102c8fb040a1f5430b84090816276c5d182170b9a298c2f9846311bd298e10b8a6296671bf467949db8c2e1f5410288ff0b9a232e10d8a58840b1f5430b88fb0886111c2f389db16661d2c3aa8751120623cc47f8bcf11ee086c10287030b82162c2d442058ca21b9c13184430136111c12d82050b821c0446588ee9667185c22084470d660b04179887f042e298c43f82170bce2cca4edc7d504c6185c47d84430812026c5dc8c0f1b762f744818bcf11ee2b5c328859913b6096a5eec8fb08121f545dc8c0f1bce36ea5dcc8ad0bce185c43f8217059628ac47b8b3394fe194252bc35f120527ee5378ac4937b086c13647d591f627ec2048c0f1b761f5443289bd112e295c47b85d10b1a185c2d3871d09222552588c70706de240a3eac8fb13f610246078dbb10ca185c3ea8b110e2e1c1c553890296232c441198b328fab21943ea8b118dd21bb458847d5846623ec4fd8409181e36ec30b87d5117e10dc3a488f30e2e1c746a586c30e16144c18e831f0f82084c112836f0ee2225c062833093f72194205840113f6193a599c9c3112d27ee47d8b3313f62ee443f86170e862f74129822114c52f7604d809906f12f06167899a97731d2c48187511bce23fa588c8f704a6225a4fdc87f11f611042238b11115a0be435985f513f52c4647d887f0c2e088451588f70bea2c42599cb3310fd2c464a38b10966723ec52b89fb93f623da587c3a711bd2b1e3a18d64954f1bfc6b24a9386de225a531ca2b11ed257e68f895e94af17d432849fb8c2e27c61108a2a93b70dbc3ea49bd86de379c481496b8466271246dc701158d1f76280857e8fab288448147618a56148c00c467d8ea6079c29485848bb31ca428084d517190cce15f867c856f363c1b5809c854f0a7c009800d013a0594685429f856e080212fc5e710d908060098287053e0ccc100836d04be0b8c32282a484bf0a7c143820106da27c41b7813300260d64153825f0c2e0a94160837d116622e46b988b48b370c9407a8a22854f0824150821b0bb1097e3898e091c090806199813300260a1c14f820117420a941508b330c8a08244df81e3031203644a9896b113d0806199813300260a1c14f859b040202ec12f822713e20a9c0b2876084bf0a7c09983330b36216c4a38201850e2bc415282a10c8a080412f886c8bb30b8c700459b8b360ccc0998287053e0a94150864504121f522cdc59b04c60ccc143829f058217641538645122e227c6ff8a568bb30b04104837d1166295c446459b8436166a2e7c23d1b51166e09986810fa90cce0998013001a27ec143829f0032166c46d816506660a9c152861504120b045d082e3056a173c2ec867d06de1f746098e028fbb245c52b889e8bb30ccc14388db02ca0a6c3ee45cf850e004c00689fb0032236c0b2829f06660a9417189f10b3604cc2e7886c86670a7c14388db02ca27c419985d9137a216a2ecc5d9066604cc4de82b71c0525ae6b4889c8bb30ccc009800d13f6006431e89bd11690cce009800d13f6006431e8617053e0a1c46d816513e20dec199886d0bb2004c14f813319ba0adc3978e088bb3004c00689fb003218f414f828711b605944f88dff0667004c00689fb003218f414f828711b605944f8859b02660ccc2e7c2b704bf21ac12f82091ad1)))) (q (q (q (ReplayFast.packedGroup 6 0x17d467e4dd38aae1d026e6c0171049371645d88dd1a2e1dba6d4c2c906f935fe240839c9ae7077404e4d7185162bb2096c00f025928de41c8a3710ad3596441863f15a5356e35b8976926b263c49a4d378cf222f2679c2f50c1307743044ced8d56339e05f86ac999303e460147738ee6073a65ac82d0dea20c263dc0f900ae056a622c063185530c6031809c985707740ad44419142110444f4c158d760e9c265849297b3016c1a4825306862ca466480bb02a12f5602d802b02ae02ec01b827497531ae45d44bc784660ee46b84bb981ee210a5d4c3a70bd216aa573c4df15cd2e863a28740917b172c45e85c2973719d42cb85ca96bb261413a4b338a4614ac5e44b318dd21bac4834b298dba094c2e38d7f161d2c762ef85e511cd2c3e1898d5a95cf0f0c5994ae3801e005c00c87f895a7005c007801911212b1600b8019001e1fd2553c66f1a052a4e26f8b5c946b28d44404a8f8cde17cc3554a858be62b5a53ec0190fcd295e45a863b1855294602080450961293e35e896c947b24542948854946f148c31f8be2946b08545474a338cde170a269c4d304ed1d86110821b10ad01e603c8760856f01e415b42a780f20a9a14fc079053d080603c8200853701e414d4a3180f22cc2509c07918f50b9603c82e4941301e46fb48c180f22302099c0790265279e03c8a4e93bb01e469b412d80f204b2299c0790a6526fe03c8cb483a701e40e949bb80f228ca4c7c079147925ee03c8bd4801f01e4007401780f2005a170c07905c1259603c8ae6927301e45d0401980f20062481c079165102ee03c80ba91ff01e458e48fb80f22592171c07905c523de03c89ba91e701e456948ef80f22b8a46fc0791469236e03c8a12917f01e44c748ad80f225ea44bc07913b921fe03c89e690cb01e4504484980f226fa04ec079013920ae03c89388fb3068c25746af8826300a33ec5f7078628da328c5971b71176635e831a888f148423f8db6888b0ee41eb44438eba1caa220c6b714a110662b584190ad910de2408d0a8813040c200c30f068509de1d38a7084b717d43ae4079952601e20fbc3a3092501e620088ef04ee22b403c892310fe0df41bf82d90592102444b87050bbe07dc07680f3086e20ac42488fb0d5e096c23a84b7092507de03c85df0812225c1b7890304ee22b41be831f03ee1b0c36387350d0a169a204c07904ee22b41be82c905b22e6a200c277115a01e423b84bd081203cc42484410926248c43f85df04b7140406c825b06fa0dfc16081ab0802062403987d918622bbc30b8a8511ed11062048277115a01e41be837f05b20b2421bc3a101da20ac07180f504b622fc221843708820e9c46f806707ce139447981b70efe1dbc3b18a2319f1102625e8477092e07de13b88ad00f222fc21b8955063e0c941be837f112e1b0c0fb830900520b64164836f0ed21dbc5f6890287c7072c1d2c2d9070509de13b8a568717115460a4277874a23bc03c8359112e29044e181030466236c55388f70bae196459382410e721b040c9838b081209dc104895314fa031445f8131022e1e2407a876284ef01e408188db088a110c256868104b609d413b83e30bf5102620488ff04b60d2c1c485d910550e2e20488ff00f20b041c589950d150e9651883a5088e20ac0868a40888f102447f8445088219f4424875313f621921d2c49d00f2102447f825b117e110c22388f3158a27cc29d8a2d0d7e1b04386870f0e7223dc1ac84a30cba225c0898111172215a428089c3046619442e685f711be0e9430b8ba90e590e9621b85a90b4e084c1d24ac78ee21eda204cac7120610241af88ac95d70bac0834865888211140f6858484b7096c432440b87761282204cb0f158e240a200c0d90356102420584010a0205cc57584d8961f01e41b7889706fa0b2416c8b0f17372ad44aa8025117e10dc1bf8a41138603140c5895d83ea2572587c36f0dda225a315c62b0e392c0e0398186959718ac28d871c958f01e43128a2095271b9c3768a93120529f6076882a91b7110c222844711b5298e2808aca84b7096c5dc49fb8a022dba4fac50115a123ee22184451889231e079849484b7096c531480b8a7628623eacded06491abe221844514dd0ffe071831e84b7304c03c420580e603e40c4420384321ef2063c20304b502661ff823080f3111c220820511f601e435586af058202643aa80c68247086c1384099813223fc2238441040a23ec03c86af0246251c45682f910ca21fc479850f1605048e47d8079040a110422386af05820bcc063c37d1159026603c809881371afc2db409991f6111c22082050d561d4445689470d5d01e6063812311fe01e42208205088e23ec3a786b10582102420584010126136404c8501070606ac56884b7173502662208205088e23ec3a78cf30d61024e294872a80f323cc26680c70246339c03c88970b9a23ec47f8205117e10dc220844701261ac4393872b05820bbc366850110ca3594481821b15623254678827101ea038c1c08c6d014633da049c0c711f6048c47f8ce700f20dec04d80990e860de203cc8fb11fe08142218445158e01e410480930e0a1f5439685011b9a20ac4fd8125096a12b423a84e3161e124a3eac8f3088610243688aa7178e040c09284b7105603b453e409380f223ec4798ac712060c9c4778ac50a76) (ReplayFast.packedGroup 6 0x12dc1a482530e0616bc24e812509c62a2c1a183b706060df41bf831f058206ac0e580d9165205442fa804700b6006c6fc87e68f1f34ac41f4119823222c445c84b7114a22ac2d783270262386445484e3115e14ec6c88c25077e1ec43db878f0192062c6524e19823222c442d84b7114a22ac5d749d58eba1ca208cc11913a9385e4268d1b1c2238561bf8e13835e06fc3b74e1184321f5268dc3091a35275648a886913aa2134706c0f318312756434837f02e2316c46488f10b5e04c44ea85bb05a60df24eacc5b031a2fb46098739142a1c3418f831d0cc6038c10c87e28b3715ac20c85030f99046608c84e3079616bc25b83270262166c60f8c9f1a5a2754425420381c6107c101831c8b3704642cd887114ba222c40b886519e6304c48f459b896e327c27183cb0b5e0c9c098859b10ce275629d8d91184a0efc4ea80c9998e0454064831e8b3712dc27185af06fe316c1e581b703962ed46c8859b1826382a2cdc8c50b352ed621d8bb48b3723b4440876f042a166c4c14e0b853e24246798db990ca004400487f8991b0e4c37888c4882f14ec4f986f116b615a4386870f077e105c6464ca58ad6106428187cd0e1a27ca650cc3b12c6215261dcd2d170b1d6c42947d58faa0c7208cc1191709307e696885484af095c3944b85896e34b442288391082211c5d742578e5a190c3ae4119896e046446c890110e2081e5d788ea8233139c09282070232052c1db8a728233081c38184e7024a046436985d91c16053c5c2420782321c0c27381250da6176436884b706da081c0a580f701f20edc6c0839b081a156c25a42078da61b3c12b829f040d095e36886d3024a1c0c12b8d8102a2219402b80af0302068c0b3839b0969095e36886d31a16095c3f387ef071e1ebc5d7c5e715d1095e367800910ca01a43ec8189041208ac28085230a561c8c0078db905162c7415286150582194c0cf8a4f11cd046627381250232052c07b80f904ad29ce3ad8be6876f1c0c1db42578e060c3c2008d8104ae300a08cca73029a053c08c8b85970a0a7c3ad837d187621ba5c2c703170a1d6c40a887910ca01a40c4818109f214b4212894701812d1e32182a480eb14ac03a818882331c4c539814d09ce127425b830f086e04642cc8133040f08ac1034ae984360e9c2d58a4f175e163c2c88ca0949f0e9c5a38a76886f0c3c21b4119864e04c45278c5b12da1b0c183830917d62ba4004801d10ca027c0348189030214040ae8c470ec61e243bf81190a7e06dc0ca4ae98d921f9c1be837f142a02a40db856315d20ea42494a4f861e1c0c431885d10c21fbc004801d10ca01a40c481810a02148c295815d17c613cc3018597194a293c23a820909260c741d18c1e9c17139c09287031b0211041a1815104b2095c1b68b85013a015c704c75b10f129ce2738125061e1c0c6c084410686054412c825706da027402b80af14e6300a6fcc5eb08a20b246fc4e058692094c38185f50b8e1b741a18d8f028624d26e0c703061e36044324441827e1102664c30f0e060a7c4328dc101ee33226e0c06d03ba0a7c57081810a4614ac0b38485180632940074be781ee03e443c4ba981ee03e43fc4b85861e04740b380d70bb22b52539c1670301293e38186e110ca11d402b806917ce124a103c257040e321c1aa86bc8fb3077402b80690dcb062401e852b07651af603c81828bb30534220c1dd11ed04a6240812901ae068c61343ab8626120409487d901ad0e16016803b07d10c4618886e90dda22741b78a7286231bb418883ab0bb22da4553889f0dda1764372831116d20e1440f83ab0aa21ffc35e868108821d145d0831f0cf203cc45f883d0a523702523c16701ad0eae37685d907562ea21f1c3d7142e01421d5c6ed0bb20c441c2881f149e21643ff83ab111a1d1c1b3834b1bce0da4172838c8757176437686e506222da4527885907c6227c1c2881f148e224c1d5889a87c71ffc33785f50e8634044c78dd91ba6371c35643ab8bca1ae426b83ab070a1bac374845107c5291e27183c300ce17dc2bd8b8507da108c5e48557148d0f8e1f183a71b85380e31482210bc1370e1e883db0782370c0284dcd801e00646e64ba99752226a700c0f91285356e295800e9753356c4504a8981f2015c4a1c1dd02a517661b783118dd61b9c1c286e5151220dc40b890d024a17640d58dfd1172250c438834904a6380454583430176247c18887f100b62a7c13a82291115250e3738a89070a20dc40b86eb121a17646fe8ba9128537f61b08de692871b9c1c288370bb237f40f088550d7a250a6fec6e7117217640d58dfd180a247a2ecca8906b21b9c375890d070a20dc54486e50bb2247c7008a4f10e12ea62718ba911d5380609288170692094c2fa8bd91c0537f63738385106e1bac4868a89024a205c3728a4f10e20d2412985f517b2380260accf310c9176637386eb121a0e1441b86b90d02176427184e111d61d7448a85eb1bfa0e9c60a8d330b4d176637388b9070a20dc375890d1512049437285d910e20d24129802b1c072a2c1a183110fe1176616a85d89c0326fc58783429bfb1b9c6ad89208bb31b9c1c288370dd6243454481250bb203640a98047159d37e64c383d896e711ac5b94df784320e8c3de4df585fa1ad26f6c42b0a59379e0f481d701392ea610d8ba899fb)) (q (ReplayFast.packedGroup 6 0xc3c10085d917ce04a443c807303121404623825d0a6a12d423f8ad5170605ec4a3893a889732ac365425d9b2a15ac2b487370e7206dc2258661195507363ad8a5d111101e603c81cd04b91de63c681148d4714445b7425d907e22c425b8d2a839b01e442d84b7023222cc2ee813104ba22bc45888b90a7605c41938c25039a216c459821b134a28542488320839b287c2b5856918da331c055878b0f32073212ec8b110b6229445584b709c62ba4454423b83a2060203cc11900f20104092811d027a04fc11d88f1119221a43bc8869079229744418865040201b457088910302148c295800f09ce18fc5298cf3127617f405f8384847708ec60f8079024a08ec0818e21179908ee03c81250082046412e887114ba222c48d88650476139a19ac5231ab5097603c812502060974710886684bb01e4092810304ba04642738e210669097625b83270262139c1e586a280f3046403c88f1119221a412e8779909a1af668d8e11086f316c70a425d922a21a448785dd101e0db412e83c914ba220c1b5886509ce167467989111bf619642fe868d04362f4c4d240a3814616ea12ec30f04ba0524441425d8e0a1764271836b040209741a1814b086e1af4448414994ba21a203cc079183e01e40a488710232246c3bc84e692af14ac6b6477994ba222c40b886504770f2c4808131013e33cc48f82d5180a06dc10d8acf19a22694011823b0ef1052625b807910e2046448d85dd120223642718ae911d501e6187814900f204640988956990f213c1dd88449863258c4254957896e0c9c35746a988760e4c23b853b145a27cc39c870d0e1e19844ab86a88d5f2f3429d8d91184a10ec69686af109d2f36696884a8d5310ec1c084190d520b1c1dd8aa2966b1b3412b4957836e072c54a414980f2139c1e58119096e0c9c09881490402255c351cc8d090a27cc378853b08ee1c34387843b184a1a8c35481b70396316c54accab0f062fec3c68cc6829301e408c84b7064e04c40a4895790d6236e43188670fb311dc29d86e189461abe64f80c90f1a327c39c837f0cc2072c3c1414986da01e427383cb023212dc0a4836b0b3a323435783350a7627cc37887390d821c34387843b0d461aa40d581b70396054406c80f701f22fec3fa866113351abe24286af0a7627cc37881510e1a1c3c21d81ab0d461aa2357c0f701f229743f646a9870210642b682d31799167601f8c30890b29744404149896e04641b6807909ce052c0a6814f02920dac3508485191a0cd4378853b08761ce432986a30b3a0d5414581830302148c295841311b516761b6835702d21672351c2d50bda32da2cec6cf06d6303c30a859d013a23bc679852b001e006a2cec009082608b454a448586da0dac3508339066a167424246a18022059c59a809c866b241c2ee8334890b14ec242459d86aa0a2c0c181810a4614ac03986ae890b0f241ab8169090a1b84350863f0b391a8639687270a0205ec3ae8b5b0ad20a941d084490d520fa219ac9071c160b5432c819e829301e40a6814b096e04640a484e683ef1fb403a8b8e82930db41b581491a16297444088850fda28b40048887013a01a44a38a28829311d452e887d110221dc442853b0bba309439b873909421afc33085b30436042c2d583ad04da09ac63680a5195501e618780790232138c1e3870506860af412e814903ee08ae696883883ef005419a41498e0a01e41a18119057a09746d58d81096e138c1e3814910c22174431870504020db41ab8857013a05740d181691246027c27984b5193e0df443686d108ea0b1468887870032180c3e08bbb03ed052638280790686046415e8dab09c62634382844106860af41198d8109c60f1c1b68357013a068c25a86d1045605240bb89910e521cb43ae86a30d420302115c151008e26f203cc30f029a052c08c822b1a5a20e403c822b09c634b441c814b02320f1c094814d0fde1af600483c70e0a0db41b5809d00d206040d184b50da238943ec422b8296046427183c70252389c11583358e0a0db45ec828712ae0d5a115ce27029a052c08c8079840201be1b68013066a0dac04e822b190e1af403c8169031201bc00c4e278232138c25b898d1c4e38b24abc1a312ae05ba717cd2d0fe538b64b18e2b9082211c57488449c4f052c08c84e3078e053438284b71c4e0db436884b50346156c714c5230305389e1e38129131a0db41b58e270fb20e3c3d78ae90fcd1f6600487d90139389e1168e25801200cc0c0818902d20d54295800f045618fc152872705c61d72711c2bf1179388629d8c249c3f202c4854e1986fe070c5c24bd986fa0dfc16581c310752ca639a87390e0e14ec4854119896e04641a48b29117222c45ec883f1c323872590c51116413876457853b1c37094c381840993e61b0420484a29c33138c53d88a897b32ca445888b902322f64457853b0692094c381840119cb040c6124bd98692094c381812509c62a2c1db88a91086002407c805b17b205442fa80bb116a09d41048229172a21d2594c1190692094c3818b2911e223244078ce5109a37e470c83c51c0a24441a4840102860dfc1be82c1059209d470982090fa93866092840099cb2ca408c8df909ce0d24129812515160edc448837f01f2016c6724b29823237e42738c9f165137e61a4825300ce17dc4a3827c9653) (ReplayFast.packedGroup 6 0xdac04e859d1285046608c853b08ee2ae408c8d91077610ec29d8c25093a176423b8079064e04c452f886106da0dac2ce89f3145a1ce40a986610356166c19fc33f0ad9297e098832713d3364429d86a91849231e3c482370ec504662d7811910ce177419b8867179a0db446389c78356077454d8881040236e2463c8c511da219c03c815302522ba447041438dbe2c3c541413d8b1a17442dc411980f216bc050811906da04a61b5859c823304945218152814304941e38a83052212b203cc0a11172245425b811900f204a4486891b102e0d2423b8d2d09ce21540a180d9027a03e407b849515761fc42808921049627341b5836d0d9a02743948a5f0eb91e4e6c2891e844f089c13a817585be0586176809c828722e40338143023a0d240b087f112ca222c491837d123e0b044f441618242019c40b834902c205d448f8d85111635f4114809d049e09ea0bac12100ce0d244c7833c82c317e41f0891f1b0a222c1148c3c82870d246ad412989c60f1c48a8125069234b442a8df706921c1409289cd025236343f8410b849e09d2050c10b116223244788119121e01e41a488c7020604940908143120a2d7461285410a86314c42680f31a360c7c19289c70d860c1c01486ef0ed22d143c98e1302c20e0c050817498a71744458813118a538c61bf837d01520b142dd4c5382e223c41bf837d015216ec2c68d2096bb241425b880f11c6176c1dd84a5191e1b2436286590b722444119898f16b9231e25b88c911e2243c1318327118e241462980d909ce271c23b849517f638bc54a884d1a36142418f83250d861b1c18380290dde1da43b187bd0f3e197c12285d10b6d2a5607c8a949c5f0d241b5880f049625941b68883013a248c52f891098a70d2427380671ab52ee65148daa93ab1d8c3cf8244918f12dc40788f1121e0d2438284e3139a0f1c47185db118e0364187836b06da027404f8e17092a125c5fd83a913aa213468d850906fe0df418f8595035e34841838b4493ab275454ac0f71121231e1a48705139a04a46c68890821701e41a48119096e042c4008a950a6a14ec4578705024a138c4e683c7096a309c36f8475073a27544634a9582162a540818125184a22ba54ac10b152a20fc5dc8c529af335e42504c53915e12dc5904a95821604644598079177222bc273860980ce20041a48a2d116a0dac2fc8e2d06da263c04e86091371166e3868a9518da062c286859b18a615b2716c05b01f228a40a88dab83a202725dcc11909c60f1c3828079096e385c5dc88c7907e14444634bb986921c141878d8106d60db404e89cd145227545dc4d798d821cda514c06103ba0542085c10b02322f4c0858dab09c630ec594853b19ca28a2594c75b121528a603c84e31452019c1a4836b165229cc0a88d2b83a235ca594c36b04960db404e8a5f16522b9432c891c94531d6c40a49d581f234aa094c3130251042e03c8dab0216010408e81210232138c08186e1027e067a370ce21120d067e4ea853b00ce0d241b5809d0dc224242eb86590a760d24593819f1c220b046b7823304ea259411487f893ab0d244ea836b0139275661286e112121f6632c87388dc3019c2fc898f145207f413f80330ff1042e6d584e3023212dc193813102161aba19fc0ad0701042e0858dab09c60f2c08c84b7067e233447a89070a76105c2808b35142a25fc442433f80f20d246d580670dc2054407c80f701b2042c27184b706d60db419f87d90a761fe40098965013a220452f8999924624223ecc6cd142a1cdc19086c10412125413d85010bf22752370cdab09c612dc09881dd03a21106193836b013a0044004801310121f643fc410b9b5601e408c830f09c60f240338349096e04c46c0834304960af40858bcd1c1614ec220815101b226641b6809d145a268c42883a10bf235e2220c53b08ee0c9c0d5856b0a2214ec42386e082170d0c15e8d8109c612dc220815101b203dc07c87f90fea11dc1b6809d145a12542e8810b0442006c67987ec9b5704646d580d909ce049438284b71c4f0f1c70b84951c4b0c7c1bf85631429385e23a86c10b6212d26d5c30f1b552e9639a86ef0cbe2e92708c6bf0e6216da6d5c0790692139c09287050686092c08c83c7025236ac6c68e2e9c1734b44274dab89ce04941e383491b5637de07b80f9061e1c146c0834304960e7420684b506da156a6d5c4e7078e0c3c6954d8d80b6356e52181509a57049438283491b020d0c220812904960af40a8805b00c20e746c6809c9a170eec6c84cb78ac60dfa650c52315a52f165e2840097a71d6c48c41cd8516185203cc079039a22e44588b838eb622da4a3c0ab160d073603c8119039a245448788f1119221a448987070dde385c48a8869121e04c44a3890511e205c438386ef15ca150c56a4af7813e219256ac37d06fe0b4c2dd4947921e245438386ef11e2127459c493b8346060a0e6c079194201e40e6887104071d6c43741cd80f204640e682028f3333fc13845d987260e54462853b094109763c480c88407097446c8901124224344bb850f15ee1b0c384870b16b6080c38e425d896e0c9c098875b1232242c70f86a91b2107362718079096e073446c8901124223ac4bb850f15ee1b0c384870b161a038c6fb831c839b01e43ad8119039a12dc47e84e311d224641e381250e0a))) (q (q (ReplayFast.packedGroup 6 0xf3461844098b32388a1e6c4c30a7600341a48e1a868301e4006806f06921c0c14d8149068205e61a487030536052412986cf0da622f46c782bf013a01840ee893502b6272433d84430c2205e41ab434196f6094c3818349068214ec204434184a61c0c1a4830f056e363c6648061110224d44cc414984a61c0c1a48125015e2a2c4e68bd5073501be03786cd0da600341a4807902920d041e6806712c50d0609280af06860ee411985b0829301bc36686d3001a01e419c81490a761b341a486d31b023094081836d06d60274716892900c203dc64e4149869236040a4836b11c20db41d3809d090a01840ee82011752056a19cc349146a03dc19c406f80de1c145bd8341064e04c4357434180de1c1400688db00ce0d2403c83410dc2040c40889268883036450f43418e0a2dec00688db00ce0d0422048db8e0a00341a4807911b6241c47283a70dc2268c081836d01b224a6516803f02ad236e3828929001a236c29d8c25020626fc22048db8e0a24a400683490e2601e447089bf074e09742208485008208045d488da937f018401f8864888300341a4807902b20774382813106da1102493c36d02b2067e1b58d7280df01e4006834900de019c0cf892712c72f3429d8c250206250e5218158924f00341a4819f024a01e42008233015e0ee42d8c13d1c15067e006806f00ce0d2414d807904ba0ce40a4853b0692019c1b5836d013a0774672815882930d24033825d033e241a037c079078e02bc0a4800d069201e41e380af053601ba242c90715322202037c92906920dac1b6809d00c2077412e815b02b2036407c810300de202c47089071102176c1d3822114f10526618892702910f365e689290293258c0a4419f86d60db404e81dd02b2040c0cf43398692049451a80af139a03e41cd429b8082010c200425d823a03dc0ab4255877635e20a4cc871b2104ee2cb81cc815f04944df406f861e0a7c6c08c02801b003403c88b110d2203c46488f10d7a21341b6806f11060dac14f8865152a09542d8406f829222c2006c06f099a1e3c0378801001a22cc03c813b115e14ec612810310ca2a2405780d901ee210c14d833913e502be0ee8c250206054c03180af1152062428083368277133442d88a51156250c064cbaf115101be064806f01b21334696883901f203dc3f7829f0275032603780d9183101be064806f10ce130c29d885d10c6003403c83270262364450c810306da0dac12e8861077e16743d881530356329212ec4c30a76286442e8863066e143428183a70bca268c07180f518c216ac1098763193e097219bc477079a2d6a037c0c9040601e4037822a819334b4064406f861e01bc28940c9866e130c29d83270262364450c843b193e316c064878d19d21e0a19bc00d00f20cdc427884b090a250e0928799945e0a445cc4485899a21142f88e2a866f0c3c00680790f321c4c19b836d0a26241c3818d81145a047424288db861e144c432894318551e6659480790e0a04941d5879914ba1d6c46d49c79a3e16aa46dc36b102a222414d887900e62a2404e823b82ca08ea3ccc12501410cde0378907090a1c4c19b836b05360db43cc87f900221a840ee88648f33002c004886512863802037c36d0e261c1409283ab11e60dac022809d03ba054c02b839b026601ba006c079001a22c43cc8869119223c42d786bd109a297454a820111051e66434880f119223c42d786bd109a2974441820104aa21941b5836d0b630774350815b00ae224212ac80f10ca0dac1b681dd0d42224402b83371c01003646d885b138e003445785b101a71a8c41f400d938e236c06985af00f21c1409289bf078e049438288010b5e10045e28015001a09541b6809d0b3a326c0ac42cd859a1e6251ac705024a26fc2898157146a0f1a4e3c8db00f2034c1878513115e14ec1878513115e2004612810306da28b246dc0790b5e034c52f8b7b138e0c9c09888db01b216bc09889e918622ea41008bd11101297e1878705024a26fc6c08bc508020f1c00a800d04aa0db404e859d1939271e03c80d3138e0c9c098830f0a262dec3ad8b2913d221ba51ac05d161d271e03c80d3138d28b60ab815506d602dc04e49c7861e144c26689c710ce0db429d8d91184a0eec08188610252055a4e3c4cd061e144c38985af064e04c42ee89e9179a271c0aa815b008204740238a351287219409980570ff1144e382812502ae055405b88f68a0b1c1c29d84c315f6144c28286ef1b16327c32f899b03960cfa08cc0ad0ad902861b68705014223cc022859a81a70464069885b099a1e3c2d8c0d90b5e03e407b884304022f4443a40d3899a046406c85af01a634b441c80f901ee1fbc100813b86721cdc65b8aaa81a7133408c8145028e04ec03c8327026234b44f485b1109634b438285dd099a03642d7836d06d62f6471388f307720114660809d10a20b8c23580c1006203fc06984af0a6a285446b83208b6304c419384cd13d2046409d80d90b5e01e407c80f70b622ea410084848b631c142668bf70b5e0db41b588f3008a0e6c04e8201013e0ce439b8535174a12bc23a8bfa86731b0c3b083208233046419c8103024a388445743398232133403c8339128620fc07985110d46125445784750d8216c42574943900216bc03c859b014222a468588ae8233133408c459b86da) (ReplayFast.packedGroup 6 0xa7c29e80f90fdd110e380832b065e08cc3618a150e6a14d43298b8a85232e6414889d2868301740ab419981f22c0a069cceb018b066424e8131001a133442c80c50886034a0ccc00d1bb6003441e800d03322262169c6d91b35066600688590ffe02bc1a68a5d10e60a7c069811510be017407c8073033231140ad809d03560a0c6028381113e0b045a3411581ee0d02069c859099a034a057c0af116221a408a884d119223c435e422b85a606fc1c040af822a02bc25b878e815f0454057822a8b6306dc66e4115822a1656458800d113633ac4344115822a1654101459b934a0ce22cac00d022a165425b83cb09c6219c0a3825c8b2b003442c8a41020612dc27388610a0a0a7c29e80f901ee1fba29ec29f074e179442d83410fde0024039853d04ae2cd45708189030e1b440d581d1034605a41c0809d096a0b0414183b911820f44228886c8a7b14042958523149e2f8c1048a528a0b1d8455a44f98ad6251c2b44341862e0d0227bc0f5094f086469d4341823e01e208ac4b7001a02bc45588a5111a2df408a83cb09c622bc6c883bf0f621ecc3f18340822b12dc064c8a511560322057c0af022a138c25b8442890b2b1c1df4443879616bc006825d19d6226220bc21b074e2ac452785ab01c603d428685030d7e0e5c5f58c608813066c1bc4115801a12dc67580d3911e22545d78892815f12dc0068131015e0f2c27180d3022a0972069c0d3120d031644c89e9113902be4c6800d096e1024273849d026202bc46688f515d22392000cd9518da1dfc3b780c50f16000408b4409911e2254449898d15d110061d68b5b084216b21e6c1691c510ed605585ba861b08f42ee8dbf1b7a0ed427b40a1847a25d46df8dbd12e20c2c18681930cc2045c3c4878d01421d8a1d5c63f002e003c3f34119815204621a0c53b13e6285439c870d0e1e0cb43e6823917fa198a19cc3a70b5a293c2d584210a061afc2c78591076a1ef439a82b10f42091a136c32d065e044467b425d893a32346c889f308760efc386870f082e1ec428687cc84ab01cc37242079aaa1ce4386843f172508061d785aa82f301cc0c48181007a13e46f640c5988e1d8c642847b065e031424a4149874e21ea0a3c53b10b205066aa86c3065a3644094c5b30e71045629d89f30de2285436089750d52128a069c13101a6138c44c88670bba02ba069c89310c22634057c23d12ea36f44b883b50b720c3450a843f0cc20e4c29f81170f121e3464280a18f060b4c60840798902291a037c2211a3100360378349001a245426688171202236403c8d2d10aa02bc0a4890d0142011c03388eb078a17941d389b316b60f6c07180f50a021434287850308a23184490891f1b6616ac0bc85f50e4a082434d40af801a24542668d2d10aa01bc1a48817120201e419381311236034c48684770142011c03388eb0bb60eec2508b0907b214f4081856108a6125406c8cc702aa1e345dc82ab0f050286006807900de245469688550692097405080d901f21fc44b28ddd111502861a4815b03ba0952037c00d11722454438807900de02bc08a80a100c6003412a4115921a028452e8d2d10aa205c44585e704360a7c09481150fe203dc2cd4129879611dc2d784cd102e240446c8103184a129429b83bf0f622fa460a891e822b03e40a9836b1c0236aa057c915024a1e6443880a1899a240446c820680df003448a8871102e01e41938131123601bc382890d022a0284475806310c901be0068327117221c448a891b14ba222c2ee8d2d10aa01e4098806f015e243408a80a1008e23ac10d826d04660c3c6c78128815f28d405780f904021fc2037c327001a22e44388915123634b442a8079026201bc48680a111d604540a38141102e166a12ac81710c90456098832710e2246c48680a111d60f2445c8a5d111634b442a8817043626941d083eb182a17f2050c477120213342ee88d9077611f42508b090a7a02841d183a9022a067e18483fe822b165408a88c70b7102862668b5b0ac20f42037c9151a5a21540578871122a34b442a8a5d1116049403787f101f20282057c0f7075501be696820110a90036006807900de02bc407814906722414458819f109a37e468988e2833f094c407834904aa067c0908a95126a089c488892311050ce61298703101e0d2402d80610672047409088910812027219cc703076e0d0c1898890833f203c1a48199033d02be03788b1001a01e4057884d06720d245bd8b79024a019c4a14339921e22c446488f101e60c7c19286c30d921bbc24b802914463852057c00d00f2034c5bd8079001a034c0378905121e22c4057854318a509564078349124d02be1a482551432238c081806702ae38bc54a406f80de02bc5c140d38e0a0ce2057c06f001a0d2403c80af0e060a6c0a48b7b1652034c081880a81a7094c3818349076e0d0c5ea83131c1102be0378c3b00de02bc5bd800d137e01bc0578b2901a6040c29d8bd30bb20d02069c06f001a0d2403c80d30026249a0cfc19f02b50d0670f84a708761412069ca7302ad02be00680790e0a0ce461d406f801a0d2403c806f100202bc0a488af09863872057c00d116602bc45780d30a76130c505853b0986095430488a8815f22cc1a48705024a01e42008233015e04f61dc813c80df0d040378079001a0d24381829b0292)) (q (ReplayFast.packedGroup 6 0x376c0a08c8d040e2ca20a0cddb067e38643ad8c95102a0ce4081805b01f201cc1148a8904b605e209fc13f16ca376a09fcb831bb612dc5c2833f02820ce4004805b01f201cc114813f054d050625b84e70796050459442a7970a0cfc1538338867f1d6c46a88fd0b2a222219cc115053e3822153c22902f106660b485230331096e0d581d1070202741608dca8003000412d86a88523174454e425d899a1794527425b899a229445580af04c604c44e18a4104ba14ec5908d9113e6044c39c82a704b616cc38682b11152173427c8bbb0f4e0ce40fa824684bb29044e1813104ba133418288a5115610241ff814c84bb0c1467d423f847e081c1c88b5a847f0c1418f80f5047d08f6281873905620a42103c53b040e32c2000c6a900021c4c057800d0262133464a8cf10d26040c11e8c8d0b2a081c4408bcd02660cdc12e8ba90ff208fc02d822900e614040a98a53030e06ac0b48381001e0b045324207899a1a4c29d869b028224b46c8873903960eec1588661040d08f63548c9502060004006823d0da61b3436884af0346369a148c7390d262eec14887ad0b6219641c0811905b90a4628687390d262eec55185b10c1108f624e86a9026208f412e823f0a02095a11fc4cd0d2633c464a8c470a7a31b408b814d0f1a08fc3c181cb070202b42b7425d81ea08944a9423d893a1aa42668c9502061a4c6788305000202bc131813104ba0f2c51f8877052222142e8858d048210240a680e308f6043c5fd85050d96072c11e833e881303d464b425d899a1a4c6788c95147e052443b887b0bca0f842cd82250889050629d814104b9000625b86a9015e000420484b7114a22ac1828131093a138c454831d074e084c11283e1029a29021f0c0e318e505363b8876b0ec61e3408b808500fe31b46b3870d17750006057856709ce0f2c3548305096e00040068c8d19e21a4c11984c112a608941f08713179a05340998ba8898333c41198693096e32341e5830501b203d40a683e18d36097449681cb098105360338713179a04cc19b87f9045201cc01e8a5307c20ec413d8ae3029a0f322b3c4e3093a1aa400084b70e2602bc0068d2d192a33c40818233156a08942b388450c9a04cc19b80f90fcd159e6788c950526098c09885670dc2038c23d8abe8acf0e4c1c88c470bca0dfc2b383d08dc31a4c2f284448d2710fc21e87388c9b1c4c4228133066e37bc3f3805b045209540a68a0f177112a61148278888b1114042807f0a7e06dc6368d55197a0e0438682dd0f5a2eea222c1170f121e343c587630f6a08fc12083c10ede287456440018d5228fc000440989ce22bc6c882a78a76270c39c825b0b6627fa12dc53b13861ce420485b3116507de1d3859a8253248c48b4001896e1aa40578263026221d443b887d19e208cc094849d09c607dc43d825b0d9e1b340a485e50b36082410982250002221415385f5110e114453082d91b850a9e13d85c7008e1112000c49d192a040c67883050b5e163412183c70002385c24b86cb01c61c345de425b90f621d46788129093a08cc696883b10fa21dc64a84b704c605242cd8213044a1b843728885080a104423f85231b6e1cb439484a90c9a096c34985c4825312dc2738881079614ec6c8812904b907de43a8d2d10761aa443e8877029605341e6814f19e208cc64a84b7015e098c098849d09c6045443d81490bca166c1048213044a1b9436686d10de222140fb888708a2370c50e83da83ef1b341e68a270bea09e468782fb054e07da378c49d020616bc12183c7000212d4280893a8dcb179424e823310fa21d413186e1110a1c04372875d110e1ca422885011b2a370a372cd110bea343c5c746e18486174c53180008b3717942cd46a9801a1ffc38980af1a5a1aa441e887302660cdc42f822901f201cc5298b3303122b840e886af013904fe09f814d17721abe16f8dca8d5313344468895111e16522eec76313b61dfa2cacc9f06fa0dfc16282cf0ede1dfc2ca850d0ac632ac39b4595955603d4180830d9446083c18e40a18bba0c3405040af815e1652221c44306ad1a6e261853b1aaa1b0c360870d0e1e0cb449684a10e7215b415885b3089f2e443318aa30fd6113c3c3440989721022343c7390e6e1c3c66646618e721cdc32e8d6b1955182634383808bfb11dc23d81168a7b038c5cf4505860a1b2c67882431955110e0d0816e882f132c5744409938636445e38738866f03dc18b816706ae0a2c14184090302060c03b8523002d032631d8ba2818b0c5c0b38da5002d02be06280af02e213343c740af818a216c05780c8843b0c1410d8ab101c603d459f84930d960eb463040c9801a133444681310bce032429a853b115e08744598147082e22a2064c5e7099a22944558737142a1afc386832d065e080411c8235019204440898771177613e2064c4cd142a0cbc0818dbf116622bc14880c881a7322419640c59a5a03140698838847b1c343988de4843b16342ea823d1b7a040c2568203877216e201dc9b500760faa100c21d0401051e1e18b990206110a062c0c5001a080c069886310ba219c6ae853b028e09746aa870d0e1e270c19b8739056214345dd8aa30b6232f21a0c2b10659080e1a080d304050d06062800d069a02bc0698c95022a040c29e88610a0a0a7c3f780f9068114f608a84cd0a0a) (q (ReplayFast.packedGroup 6 0xc4c09346e583d61b92205c6f50815282637a8aa493ff07a46d849e98dfa374a304c6fb173513e63218dba818f0ae4063413390321c4c491881d02660dac33085291052208c2af8381035607dc27c86cf0d9a03644f4883104a627fc2d884d10c122cda4ffc73517da194c32e85cb0b76011457b49e98abe1964593868d0e7230b42d849df9246207440c882906fa0dfc16c82c9035616ec27c8bed01b22b6a4edc9bf0cc21a4c2af837d06fe0b5416c82c910ba16ec5f6818d0d861afc386870f0e72067c18e84090d0a084c3b485a7075a1ef24e4c7130cc2157c4148819103614a416a83810356297440e836b026613e44c980d9159e0c8450e86c30e6a2fb432e85ba937f177c349837d01e60c7c36187350d0a26fa4e1c06104e926fe3d3813e89331b1424c49b3840a217a4ccc309063d04ae020812b01391ed6330855f0f6a235447e891d076e135407683a5150e25d62d8873717e626ca4a1c0ed09aa0c7c11886c9128600a424b49418376039c09a43b78f6a24744ba88fd11aa0edc450878f992a0dfc4aa878f15690ede47e8179123220d446a86610abe0d24129837d06fe37e416c82c9035623a426883b7121604fc2dd818d031628621dbc4e1024a2a2c1db802b10f105e6330855f0cb21cd439c837d06fe1b0c0c682d9059205e418f449f8e723304361870f065e127c2a247b58f6a234447c897504c6150e38387350cc2157c2a1837d055e2ce22a1cafb0a0e14543838ae50e6a0df41bf8543055e166c4a04943860e250a1d2c1c507491ed638387350f6a1c5a27ccdd709f125d64ba8999123916c6386870f0b6126ce39a87370cba1f2a4cccc1310dd16c636085b092eb25d443688f911a2234c4ba88f911a221b435e88510cc220cc0f0883310a2297457d88870a021f2614f87c901f203dc00d497598262174431870715f6312c283837d06fe2fb45a047c9853e1f223c5c78b0e6d25c628a86310e29258e3828a5a92bb185c2e949478c2e1aaa4a1ca2319b61f441d2413f86fa0dfc16c82c9027d24ee00b800f14f90eae43d8a09075524a629286470e55249e3238bc8920b147c26c48db8a521ca2469c37f18b602643e848c1918223b2463c0570181230621f843d194d202e1aa81808fab06342dd47d1836630fa3e4c1830312059c039801a8f6b1a141be47a787220e5c2d347a3905606123ccc1670f32060a04cc09912f11e860148a228f33148429380c48f1f062c153478b98b60dfc0c68ad48f131244192416380ba2caa093c12702c6035a3bdc5f9131e358404e47319a7e1262122c58d077611dc19386cb0e622ec437783070f1a1e8c12246e18d7e1b846bc473188ee0c9c6bc86cb1612150c65746f195c23702372c4e516351b8639885b48d530e4c1cb85b4881711dc25d840a8d37085c6cc467d855e24fa330c72f06f601e2326c0290935182633e88268b631f4455b43d387a60f6c2ed83c0804726a409c802300a9133e320872a879f191c5cb411b8462208203cc079000222c42d88821099e03b445283cf063e255450a85630436046a1e7c001104222c4053c4cf15f10156267849b0ade04e40538c07079e116402a877b0f91181e2958523172d046e09a811b027116c603c8001104216c445845dd875e288a2d8c4cf01da22944ac832112a61b0c3648307061228544f98a710a7e158c55e813500462fba2cdc6231781165643282f51311159e02382788a0b25e46f4823089cf0a7c4078ad3018a139c114893089cf0a7c4078ad3018a294c0398930894f18fc14582a284ef148c6ef4257875a126a11fc50d089a15ba11ec52b040f191c39641f78e2604cc39686470c7e37340b4818500e60a64469882480f301e400081f7105e23c4464891301da2c1418f8707173a1b242838515064a29c451080291446353a0fbc9690eb620d20a6c6c9060e0c2413b87630eee015203cc00100f220bc46480ed160a0c7c1928aab0d922fec5388029144605345e5837e829b1f3c38981710a3a13b450a407980022c142228207000234b44b48819000205344c9821b044201e440e881f03ee0364712414d800220a455a831d064a207c18480d901ea05342ca881b03ee2072103c001160a081c69689df1555081e0008b05088a3124555853d01b203b407a814d1036165440e81f7047e207a0fbc4e70e2604cc1b6836b148613e20a6cc9f19d2316c253876e80f332540818cf104661a4c0008327069e081c18285010e26207440d882d02662cd412b84090da61b4403c820904260534061847b07c220942d083a70d96209c386805f047a09ec29a8d9e80f30c14204881b0d26140c286895303ee03640718491104e01e463085ab104a1734114805f04f5046e3648307061209dc53883af0ec61ddc3c4805500fe046c67f44f98d420624039882489cf1c4c099852b0a4603146e688250c7e0a2c5a844c18e1e2c42222c395072229c441143ff8c0e1c5a006c04d19ed000600088b9122a00344518305120223641d8c31f193e0cfe55a82a781ea038c153433980ce0ec401e420f841e1772153c37d06fe270c05482ad12b9096e182825a827f06bc09f4001801a000444d8305116223c4098825b948233c41be837f063e0ab4054818b02f303cc2dd414185160a9209fc77f0ede34543ea40af8bca351a000c001015e00345c1813f099a) (ReplayFast.packedGroup 6 0x37e458e83d5074e02161be837f1a3202a4109822504421d7c3ca87a9039e021416e404b8bfa001442881e110da0d2446886930abe1b9c02584e500ce27840ad8103024a03644848477097a30942d8844b17e1012e2e885af000a21b41a485fd07aa0f1c268804b12121c14270812515060a6c4e6802b1afd0ed6002886d0d2603cc1be837f0cbe0c9418f81bf035e37e411086c3076a245a307c8d10d7a2974428888703c214a43e4425580d21b9c00285fd0abe20a4419874f04aa20642948bab103a0884718837f063a1b0c5f642558c1e17f2037c5f90d6501a612a86ef0dce0edc2fe855f02821dac429886f06fa0b0403485d10bca24646fc88e880d321bc1a481e1102a1b9c1db836b06da02742368061162a01b40348889137217e4037476b8dce001438389d10e6a0df41bf82af01522fb4398c2dd0f56073a0a0ca5d0e622054429888903c20a7c5f3879910f201cc0c0818902d2059429384f905c6050461747318bce164c57d42558dde17f437383b701e6348c63a88e9102a23f446a84e50d7a21bc2fc82548ddf17f42af8823105220d437787070dce00143c585428de3004400488248ddf31d441a46e1800a227c0798d231126119c44788950d7a0c9442c82210bf2347443946bb8e9e27b2342c21b1a3e13142d483a70c2e024c422465f9a4a0f52307c0f3000a20cc691882708ce20a441186bd064a206c11085f91a3a20722fec6e70cc1164e10d8789098b086c4e3406f93a223a41d3806e88b70cb4197824304822aca22bc53b0989112e32f873487bb221414f80c50fe90f66307835687ab001447343b5964e1bbc49f43a580da202c5a543438efa1f0c22d433d8b2616d219bc31100f10b662308645186d09561a4836d06d6263c45f809d00c20cf40ac42498ed61de2122c6430125081602882130491012e1dd83110dc20912006c04b001904ce3208dc6800b001410280ed02650816543800483f30e441cb89ac8267001426a8bf7000a1b9c26a83a50d2619842af81330e2625d20bcc4df078d04ee0078019180504ce34081178dce1ed2002c6e7000902062ce83e6800b177c34087b502761984294811703c21bc439781331826157c1bd86931246020416c82c9060a2d5c6788103046605e40fc8337053e09541c780050326044c39b87390ff21afc32986590d0a169c3fa83a70b921f9a0fcc23316ae07e40c981130e6e1ce444086bf0ca6196434288850b9205242d341f990ee2d5c1828693000907de0fa895282f3215c19b829f040a1fba040c6810f6a19842af86bb0de204ec49186930e260e040c88179010219740e787350d161a343cb879b0f3a1c34387841b0f0a1f1c3e0851d08ae134462341798d0219842af86bb0e5e1ed40998c1302f21bc40c886930a52045c0f0837b0e620ed405186170d1a1cb432986cf0d9a2d5c6788103046607dc0fc8337053e09541cd85cb0fe909560f0805b01f208a44fc825483f3221445e85cb0b920ee443d814907a907de42b886b069a0cdc14f85c30b961fbc30083dd005504ee2ef86f10cc21aec6098cf116ae0c142af813b05b20b2411988391082211c002819302261cdc39c884b0d7e194c32c8685109e169c2e483a7108904ee37886610d021ed435d8c131072248c678823310762104423855f070206445ed87d50abe05e44278191108e1cc41da80a30c2e1a3432981f70e5a149428f813b09b107de36786cd0b9622f41dc83c307b2211208bcc1310361bc4330855f0bbe0c145ab8cf1046607dc16c82c9022e064c08987370e7220b435f86530cb21a1441885a70b920e9c41341178bbe208c414800581161e1c3c187a50fb61e341a185fd048e00140fa81f9022e100422541f78de2198434087b50d76304c40c8923103a206c67882330bbe14a441188290abe0e045ed81ab032205e40fb88310d9e1b343b987d5810219740e787350d161e5c3878c348ee720a41da80a30d1a194c2e185cb0bee0ee441383d989a20f62398c191076a1a3a378c72f0cc21a043da81330d760dec41e881f03c214a44918873066e0a7c4d9419183162fb4361832e81a7197411c80d2831f06440c78a15065d1aee34980f302662554447813e893f0eb431387308687196424f8b2682f31a4c32c8b270d1a1a2c35487390e1a1c3c20d80ab031a1dca099c6810f6a26fc491866102661aec18783490abe0df41bf82c903561a4c0bc87d50a520db44e4829f06d6252438182531bf21bc414d8343056e2abc06c80f7024a1f9c206840312622b0457149498d262044168809d142a252457049c986fa0b2416c837f06920dec442870304a60b442dd8343031604946128d6e8fab0c3c1a4883b164a213c577836b06da02743818253155e0d0c08e87f282f31a4c0bc46bb8bbe276a168c37f06fa02a43ea41338bbe1a043da89bf10321984294855f139204cc168881d06d60a7c4ef421d86220872107c21f041d17a623b85e88b370b142cd430181ea0c022eac4cb149d118e2f28462856f0c3c15b457b8dee1752213c5f70af5109621284270e5517a635d8c4084db1be413645b18e0e16c20a3c6f3028d105e2f48416889f10fc22743b588720ed250ec39718c128660048bd4856f360415b4a0f853e36b2497c0091c591ade35b8e108bab175449742278026089a505c42f146d15ee271857a824f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2743a484d504b62504223412d950e04b20bcc6d10d9a05e22cdc6d10d9a2a4a1d5c87b0c8e0eaa2a3c46b0f7d05e60bc84b4897f2a1c25f45458c762bb20bcc179095d12fe25f85450e8a151c4b48581919223c416c454792d2302a2a2c0ed097e135455585010e51150e44f8aa9121114764aa889e898b2b4c31d8910897f04b41b7839287ab247416cc37d05920dfc0d9894284db01941f4412d86de09b41ea82d902590f561bf81b3097d0b6622384670e9213541bf837d035606cc160874d111e22540768b9d0e760f5428083a110e6308c16c8b670a9a2f2225fc37d0e9a223c44a889f086b0b244a1412d8abe012c096843716d20dfc1be8ac30366071421a8893089703b4691412d825a111e3a6883c886f1d3444c412d8e9215441bf81ab086e154424e84471a060dcc0964435897e043421a83f5065610ec2a382ad15f90ff61bf837d03660ff221bc5271851096e41589670a42096c096c66b02590ff60548ac316810fce1be83d583762b0c2cd43b78e862eaa1dac74d11350e4e3a688a0868711542b7413b847a04ea186cdf31b8e1c9a09dc41302750b7623c84948277005c09d42d1842e09aa163c8530a4e244a0e4c1c91801095e2868256855f10f412a428395862532136c74d18ee226a0dfc8ed037d096e415852712cd095621d8cb311d909164c7825484571bac65941bf918a266a0ddc5150c6e1c720a0c6310e3902a628a862a80971b9c26a804b019219842af800506fa0dfc05481bb036606fc46a814101da0b1c16285b1048906fe37384d506fe06cc1be80a9009603243838afb14421cd42838515055e18140df41418dce135402580c911aa03b411889790e760c1c014814119b61f441c180a5157906fe0768c4282831e8411840c997d61c1c47e4099943a16aa025c04b0e261b9c26a86610abe001409880c9150e1a4c1be837f015206cc0a0822b058a03b422280988283001446888870a0a0b143b740c980961c4c37384d50cc2157c0028131150e03b422281bf046225e4555873b0052288c20e87cf0a3a13ac607814081331b9c2d887cb0e6d012e3738661000a012c543825b01320324132c221046102660258c5118b61a4c1be837f059606cc43b80990edd096e443886d042a08c2025c6e70cc200141498a871836012a122c6e70e6a091439b425580ca0302122cbf30cf905d60c3818300da225a0a0c851053e14a42af8131088a03b447c85b10e261cb4369817506ae0a0c122801b002220ac0c2807702820312122c00900e61e8a0bac29f02ca059c00d800902ea3162115c13109aa111407687130abe1b9c3a781bf107621f429480930b6237545d18169028106fe3a7864305de1cac6e783d4828313ac098844501da1cdc6a88a71171a2fec5f883af0a3a163c66a87ce821f0a7c43940a3853e1fd2050c069010b03d410f832480d30c343b4404b819221b2003c0a100d2012c00385fd0abe028c37380050d260df41bf80a9010a06443618adf0b7503263a78857048a20e2051c0a100d217f42af86930dce0dfc0c88e3081432d94034408581521cd45f682af0e6101a6025800700d200142fe889f014220f405186bb010a224a051c8a1111e225400286e70a85028663a86e11141001e03486e7000a17f42af85e70d2603240878141014606fc00387350d861afc386870f065a080411a821b156216ac071894e800f1b9c2fe80050bce01a4064810f0abe050405181bf0d26028400386c30d7e1c34387832d04722a8c1d68c8a837f2344420887702e71d3c12240078dce179c34985fd00d20324087814101420014182821b19e22ac42048c6b046a038c59f80070d961fa42c7866281471a4c2f386e7042e0b2c135838104e208e40c880a28283001444f883d0d760a6c449410f8bfa01a406487130dce179c34980050abe297411586e10142043c39a87390d861afc386870f065e0cb4100819304721e0c04587d70fbe151413683f30c721e9a087c6e70abe043c0a08736821f1b9c2f3822b0d26001436186bf0e1a0cbc1968201047208d433187eb0fd21e1c0d7810f0702001c13283910b5505062f3822b0d26001462d837f035e1e0c045877f0fae1fa433183fb07fa163c2a2820102e5032637383b7019205020a3c50718a9028637380a107262eca064c6e718ea1a4c46a88a10142246411583b7000a157c62d837f019206ac0d788e901161dfc27284670fd2051c29a87370e721c34331414791aa1a4c0a385811216140450f80f102e7321413640c98dce0df43498c7511aa2284050817280d317f440f88290dce157c12d404b84aa01a42fe804b05ba06fc042800505a203241a142d186fa1a4c2af8221058a0c741688a14810b00142f284d1074e0f843a7855f076a0914420808487ab24a4253872b012624121dacd19044221dc04241bf800a1b9c07981cf063e0df41bf819f1a46089411086c3037e06bc0648735055e371216ec21b039e0b721a1c74f108a091443d42dd94ba179c3a7800501921a1214dc5e704d30e9c26241cf81e60c920b9c2c7074e134411585e7000a0dfc21b81af0f6605cc1e083d107ae0d0c134841b08c505ce1d38ac102e62d6a064c46709ca1d3c1be837f058206ac4f585870a3e14d439c865301921ac2025c5fd000a01a412a86930e26157c468860f10da0ed40258917033e) (ReplayFast.packedGroup 6 0xa760168917124a2f7c0d88831123634b442780a51a820eb42ca81df0e8e062439587370442086c14e4595836220c46968595109d0a76442886b053a341a0d8c1b112350c6e3b7831b13351996418804b116603b438a4595814a20444aa889d11de19922b1c0f50e7600a419240a5805a245c33e80a481f70a4c40880a30ed620c402588b301f61a12052c4cd01b202942ca41c196ca2272052c0a512361e5c05188310363012c1af88b2814b133406c8311005a245c5ef87970abe23d4466872f00f206c40e0823f0ac615bc288884f06b2227418280a5014620c2052c1391a7a1a3c34480a519991cde47a88cd17c229e43de83af1951158e188802d122e13340d881c1047e1cdc06c8bdf119a11542b08ccd156e1cd218dc1b317c1070626680d90e6e158c24a86c912f21e5c41881c10146213a0e0c4cd01b21cdc2b184950d92126c55b81b117be1e5c0e0831b0622157c3308293005a245c47a88cd0e6a1974666893d083e2eda39bc1b1099a0364016891717be1e5c4668bfd0e6e1e2c0e38831014607044274737805a245c26681b101b22f7c466856d08aa1e320d8c311099a0364016891717be1e5c47a88cd0a7e2ff40d8884f014620c40da81050e6e285438683210f3706cc3de41b18a2206c23cbc0d9110a19941ac889d0f2b08844a9478d97fa1e2e66687388e2b0c7c33fc30506b22272332c02d122e221449188b28b2b213c2888aaa867f138c58c40fb81f6033c0b2817701fa0b8401b8b76845b24e41c640a381ee03e4051402d91ea19fc435821b005a0ff4472402d8cfe21ac10d833f116619943a889190bce23d44668cd7109e34d4442874b12361c1c408822d0642036401686170c7a191438a8ac50a0205a40e98182805b19fc435833f1166199410d88f50ea224644668cd7109e34d4442829f1022212401682f0845b0a7c435821b10221b1c18285a9113a185c2ca8865005b08b40168b2e8ccb19fc435866511ca086c47a83fc8f0f074c3c2c7870719199619f88b30f0a19fc408866510920bf40f18789871a0d461ac83508ccb0cfc45987850cfe21ac40881df0f12221433289190f160d1c44e8ab101b2299c1e68ac51baa18ec39386d310920bf46e4478b8f0e18aa332c67f0cca21aa3c4ccf310911e163c2833f116620443c3c35d11bd1e16427867f10d6086c19f88b310221e141ac862b113a20c41828a968f0b19fc435821b0f0a341441847858cfe21ac19f88b3068e2d8444e467f8ef2227433f8305067e22cc17c897910620d2c408862a8eb70d2c315467f867e22cc3a8874b12321d6c48d454788d602442fc86b30cfe151a3bcc33f06b222ca3b9c06d10910cfe1bd855f06220cfc3978078867f246c19f836f11391dae442881100da23ea19fcc9f060a0c4447a88cd067e0c7a392c7430e491cc630b8a3a835b04240d681348ddf1c1c1af891a8dc7023c05c8da0836306c42b546e193ba0e32332c5e70cc91af60b483dc8d53255444e468583a6061233ec68112491996319821714b1197e2f986690d59195657088fa8417082c183831c81b7036c4cc4283833e0a0a08dc4bd045502ce10d811b116e0c4469a8875100202cc0f08d2b06e2000231cc0670bee09ea31bc71d0e321c242858cee8c47067c07a806980d206ee31181bb15861ef22abc31108fe12ac52485570001047e240811f096118ae1c681e91091183e0b4818702ea01cc5464605915a252a2a1cacb0a85175618f830510e50f3e1e7887485770aec30a43cf8c7e0f3a2ddc209044226ac13f459b81720fa219bc3371171160623586b2867b195419e45438a160df41bf81af1681150614589390549074e1ad81d289a71bec6ce44a38c4a128a25fc6fb1465128e2ef8a58890b12f423b84370a821ef44a687b302220efc2524437897a11dc61284a10222121221ac4a30942044c5da42278496089a1fec3a70996179453c80e301ea02642ea43f38bea2b5a1eac6fb0b8e172c3378600874b094469b42d983262d5a156c1eb1bce000212dc6eb0776176c2dc41c5887e37443324179845205e20d9c2251a2d02662868503092202620d2c5270a42104a0bcc09d10560bb41d240b1830e02c40c1414d981e2e8c31d888682571d0c4db404b809604ac46c890101da3064438814d05b2247a0a6c04b025605344b48915089623ac23385f91a3a0994445414d8dc6012c0958969122a053449088d912022a1c1be837f10aa06cc46d843518190536025812b11b224040a688d310e10536095804b150e215446c88171202098c4bc837d06fe0534361830505820ff40d981c51116228c49f82310e2e0aac1b682090c2e262404e414d809604ac46c890106fe06cc1f9412b86de04ac0a68aa9111e22540bc82d90a8505e60a68aa90ffe0dec098834f01da25e41188c191582256c104885906e20dcc3bd414d825610da096c2ad06f904ae12d896902561604488412b84b612fc09684d507aa03b436886cd0aa21d145d08653057e05e426f859b1362053409584690fba2aaa0bcc9790d92134c4ad414d82f2040c02081a516ae027444e809f02990f5647e88d507a9096e4b4825b025a244c3a180ed09aa2aac280823104422eac441425b893a12fc2a88aa71a0605e40d2810300820dbc12d414d81da0c4426a85d10d5230644bc8231026e08940a6425b8ce6)) (q (ReplayFast.packedGroup 6 0x20040e08305012600fc00980090082004418f80d901e61fcc0f3874d0fee05441a582cc8317062c1bf41a3885211ca049c013002200244488d2d05e2004c0088009034608744488093102a143c0e0853d060a200c404856312ee2c34561871d063a01a4384841f04121fb43de82c304321fea049c093043b070437680130012004444888431006202418283b08127002400880130fe6068c04988911006202410e880d09c6201c1ef834b082e1fea1efc1a30382077c01f8041162d08760e08305130a08740e081a305860b365b087fa8587010c01f89a6843b07043fe821d01b21e5210ec7fd03820bc4004801100261fcc0d181df06f61c4c0988891007e200c404804102a20d2c3fd85e7042a254c07a80e318e2100404c821d184a15ac1668113160e33dc161826a843b070440188090a7614dc3b6871104390f760c4818300ee05a420941a383820c1400989790de1025601383d681270f7404982f100260f7c37880090022224404a804500820fd440684ad0a6a15ac0d581bd0fe611d437e81a288eb011402084b108ea2e320d1c1a30ab613d40c140e981d2325a1fac01307be1bc404980ed18f1024e00983df0de2024c00480111122203417880ed07e9024e022804101261b3436884b08127011402084ad0a6a1404009800900222244025850f100220542438a510e521d44049881287eb0fd40e04487812a011402086d711e61d1c39443f587ea0434540446f82122f5a1efc1c1007e01041ef8a3902a50f7e1788013002200244488045007e01040d583df0ad615bc29a8449095a20345ad83a107ce0e9c40343df8356004c0088009112214443f981df06fe210a1eeca3903810bc625b81c1008a00fc02084bd099a134426a880d101e201c3fb84ad0aa2205c0518801133e07b41a58b88853b1b343a889b683831ffc1b78359102e004c008800902bb210c051c04b000d024e38086fd005a1f6440b405980b212a2016c29d005a243c04988b301461d4c33281ed1022057444e897b110a0bc40e0886a85e300b448780931166028c3a9866510220a5a0aeca3902b90a760ae80d9012622cc178866482bb028c04988b30cca00b4487829d0a52213c079815d05e30d1c354415d812622cc051802d121e1d4c33281ed02ba056c5188154853b00b448780931166028c3a9866510220a5c395886b0c2e086c0d8c5e71a5d028e48c8093116602340d88917053a22141ac80a3113a2d94427429d8c5a024c45986ef0e2d06c6049808d02ba00b4487866511662044522846d10910576332802d121e024c459881102ba24643a981b1110a07044358297869618ac17b88488383024c459867f130506c60ae89190cca00b448784e511ca024c45989cf10d62634134415d896e1994016890f0ac61384483809311ea233404680fb109e01a4051888480d3067c03440a3805a243c3328093116607b4051815d0311029e311831e8127024c48c8d35014d05e62f38173863a1b0c2c98718814f2214053802d121e19940f080a3053e1e643fa80730262001c48d836f113a08ec40883711c1e05e443541619a96142c4aa8ab501de037c31b82130a36253207dc51916dd029e427809309662462049c093110a1994098802d121e001c48d8745014e03ec48b81730c86213c094c9f50e5503ee3328131000e246c0498885005a243c094884f03c214a407d876b031104a647a88cd027d024e0498128814f00b448787450cca204426884bd11ca241c2a886e511f5024e016890f0cca04c4003891b0e8a024c427836f0381024e016890f0126185c332802d121e1aec05788e480f3168424386ca805b00b44358b610ef22272016c0a7106201e4280802d122e157c1888161123224942668ad1109e08e4291852b110a2b1431f81b100020f74145876b169d06c60d88884847325fc11086291301058603c8501005a245c0b08aff1109058638980a7106201e42af83110472000414e81610a5e01e42178293005a157c408829f01461dac1b786af04760984695809d03020bb40308b1516961af413c846f07be0a5a0b0c239053a0c4405388310abe0004459829310220bc4051876b0d5e08ec0b082a885e300b448b88f5119a150c427429d805a0bc448b4239805a245c053883104720a74178c2090c4a249452c429d85d60d2c40882a306b220144e1884884732cec03c41b1902218fc0ae8540814f01e428080a682bb20443b94079899a01e2052c2210fc901e60168925122e08e448c81b102ba0a74696884f12320c442af872f00f208241108885043621ac1758a65014a2044178863f0c1e2b12178cd2d109e0c442af872f00f22044178884889e7077c1a5806709c6056a14ec02d122e2f7c53c83ad0e6d05760168917124a08e448c8d2d109e06c4188855f0e5e01e405288f5102203b407180f51062077c0c1818902ba13cc14e8b3f0132124c1d68a1d0b5218a44428ae110910a76110888500e601dc35e42398a1e2d520d8c91b06be00b448b892503620a7445982391062246c32a8594847303d4071891b005a245c47a88cd10d60dbc16a821b082e2b3c668889d17c2026411a823906021ddc3f080530cce305a32ac6291a851656696884f014a2044442876b053e06246c98d2b0fea08a4357429d836220c448d802d122e34b442780a510220a7431486551109) (ReplayFast.packedGroup 6 0x226c3cb81611162074c08a80690ee622c2058c0b10cfe060a2e7c6250bbe06cc52c4161809620bc0b08349113623c4464818b860a0c4455a831f03160cba153cab5042600946a5871d0a2a0a0a0b0c31106f6012c4178001054e0c441bd804b105e000408a88f1119225540b080d9109a2d6451486d68a0b17e46b144c598ea0452034c0690a0a131418885cf00011a9e353884c8f5718cc11085d114b114164178115110623c44648505037501a6441811511e2232455a821f00d11ea61a58ad88f470f0c08f47a1808a1d021c0c2c9070119861d881c08cbb010c1fa86148ab308844d744e787621d4417c863b07ea1ab21dac65d051f2b744e241b9827204dc0dc8ab282771a0460582f6822b0ed408a83111162198448a831f060a0a9a08ac11510d20ed4489813b01e6213414785590e56148c29584e68ab30c444588661122a13164418a3f054d0bde02283b10f390a3e079884d01b20c441da88b10cc22454489813b051e220c2ac82f70e52148c26245598c2e19046a1891085ef1c8c44182f70822131649184c485ef2b4c0b480b10dad0a3e489863f0c8e0a3c56987230c1d0a3e31f864705ed0456489813b076a306406c80f3109a098c5a6821b022a185c66c411584c62d3418888b10cc22454025882f0e4e1cac36786cd0a4614ac5698115122208e444185fb16fa0a9a08ac6d70cd607742ac8615022a0d541478d8311211e7667686d68e43324c1ab43b58e420d641da4721827620bc390829710d11e663c38347071a0bf4378472184361c823cac35f12290bde6508728827704ec17b821b11621c861ac8b0085ef04ec45882f70b9f0d6444d42f790d20bdc3a6882e85ef04ec45885cf11361e5417b88b102ea1c823cbcb6510991e56188889b060a2cf217bc2f70cf11c86458834b04ea08244a980d901e62134508871f96b205422e7c13b06b222c20bac0610cf104ee0ba871f12260c443308c0d122a012c41785df0f2a08e44268883047a04ec441829f062e22440cc800f1aca17ea09dc9130622198460685df0472220c3ca884d0e3e24541e4804b105e173c39085230bf604ea38fc913062219846068915009620bc38f85df0f2a213411c85cf11051e56025882f01e6073c5b28d230412086c44d88e310d218e61a482530c7105d648983110cc22454606804b105e232447881750e3e361444185cf027e21322e7c29f152a2b8436b417592260c443308c0d1b0a05d44414121925e048404e41758622198448a8175054f0dbc44d41759226012c4178b65109a08f414f8a95054e22440b38317018a148c0ba42a780e606640078a53041208a42e788688317062c153462b87c203d450e42e196fa21b20ebc22d0c56075c170478f802a0a1c14f84428c970a4c325478d81b21472004c00918b91b8600486e0852f002414b4787801237f2116c00904591e1600487868ef700243c2475b80121d6a342c0090d090ab600482ac8c1f002430741d38012074a3bcc0091a55181600486048c570024315477380122baa0bac00902e9091600482448edb00243bd462d801218b23b5c0091bcd17ce00485f28b8300242e042e580120b9239dc00913cd14ce00485328a5f002429747378012263a38dc00912f51c5600488ce8e23002454642e180120b821ccc00907310e7e004839e881b002420647038012272a380c00912610e76004839c8df7002449c44038012100a083c009020d1bc600489028177002405d46ef801223fa36bc00911f50b8e00482e28d7b00243dc46bb8012237a0cec00903391aa600488ac8cff002444b467d8012219233cc00910910276004809c8cef002449946758a321c72338cb6510a119be0738c788cd300242a886e510fd043e087883c8ccf223441e817d113d199629f8bed0ad5197e0728c3884db17e4235826c8ca30ec41618253031916be26a882486471464079871b0645151e2d78546805b197c01643f387e600b21d2c3a500590f561ea802c89a7134c01646398c7200b225fc4bf005915162a2802c8c6f349c016462d9c0a00b2311c5af16611826573802c8bff16bc65a45fb9ae200b22fbcb73005917d667e802c8be724d401645cb951e00b22e4ca850059171e553802c884f109c01645c5917a00b22e1cb9900590cce2d783328b83284c01645bf8ca200b22cccaef0059165e2e4802c8b2b357c016448d891a00b22c9cd0f00591506680802c8a5f26ec01644b1944e00b2256cad7005912a64e9802c84b30964016425184a200b2243c5bf00590936126802c87870f0c01644758ce200b2214c6790059104e33a802c87eb19a401643df8cee00b21eec5990059094e129802c87931bec01643c78e0200b21d8c5f500590bc62fb802c859b16bc2ff42c38e0600b2130c5f3005908762d782608433172c01641c18b8a00b20d2c5c3005906362e3802c8127170401640458cde00b2021c597005901062d783c8807f16bc2fd40138b5e0f1a008c0ed0f2900260e08093060a002400881a5063e036400983dd12fe1ff2009ca43007d004601f81c10dda200c40480110f1e205a008c1c1012601140208011101a1544256874d09c21fda008c04500861824016801103820c1418f80d90dda0c740048171007e024c40188090e9a2dd4403840b031a0a9a008c37f007d00260e08013001200445b287f2807f))) (q (q (ReplayFast.packedGroup 6 0xc6e041831a890b020c242428381060a0a0ddc0830375123e0418be48133020c04c445d8106253222dc08308b504fe041813e801b020c006443f810616c2107c083041d10f60418caa8877020c50e443981062c1a219c0830bd110b60418d3c87f3020c49e43f78106335a1f8c08317750f660418cac8767020c619433781061f32157c0830f810956041878283a7020c3bf408b8106022a0e4c0830ef906fe04187bc82ef020c3b7411b8106230a068c0831565033e041898a819311842c440958bee14ba044c0a3172d007e00f8094810f11a41f3403182ee00c421980fd01a205b41ec80168107074c06788fd087e03241fc83f707e202240438083023612dc25e84cd09a206fc46e83c304c2119c15783ed005e10ac216857f0b121aac35a85530d79046e21d84390236123c46e411b8236033c47e833708cd046e1d9811b09ee095446e411b82360ecc06486b90dce072448088dd008a17941d389470b4d0ece26283b30237098408d43b3887a10ec22e83b3005e1be421e843b07da0f0c2f1445d8192033c47e842b085a1aac35a804508ea240438388c109ee237426f8589033a15fa0e4c26101920fe41fb83f10112021c04186e70dd61bb448081bf112a01141e1848d13d20724377845d0b363762157c26107f20fdc1f88089010e020c25e84cd055e06fa12ac4c508ce0952262c0cf09890956130843d04aa17ee1e184df07c90abe1e184df08ce0f92064c311055e03242fd88f8855f033c47e850f055d03260678685019110fe21f88f88bf7033c47e843f887e10e431285fa81930324480474f8b0602f42bf40cf83a6033a36ac6fd0aa2318a297c5250e550b5623386b4819f033c08dc4f711b9033e29788ab0096001c29788ab019e218c025882907f2020c044808707e20fdc08d81bf12020b545b0889485ab138c1e1843f08721b542e482d511f11d261f683eb0846003a08dc43d0876046a346c5510e8114be1bd843d087e14bc39c8bfe8a5f1a342974745813a1aec3a1c4750d651be626f85e28dcb13940f685888d1b033c43183f907ee0fc40448087010610fc21c85ed0d121a3430b82c10e56140410d82af12b214a44148c5f03da03cc1c68953068e225221bc6f9086d1b86312867488b71bdc22d44358df210d21fec4f707f91aa61bd8772882f13dc20b40d38de6034a0c7c6f3031d09160478244845b17e411646a789c61e8a349c3450dc10ab604882ac80031d44000455f8abe1d5a296c55f0a59161e2af875c88e3157c238455b8abe156a004c587001116162c280088b07160c004457f8afe00222c4c589001107ae0f5800883df07bc00441d583aa00220ecc1d90011076e0ed80088a97152c00445218a42002228fc51f001107b60f680088aeb15d400444e189c2002226fc4df0011139627280088afb15f400445798af20022236c46d001111a6234800888cf119c00445738ae600222a9c553001115de2bb80088aab1554004454f8a9e00222a6c54d001115462a8800888c3118400445278a4e0022292c52500111a163a4800883c3078400441e583ca0022294c529001115c62b880088cd31d5400446098e9e0022302c7450011079e0f380088bef1d4c00445c1811e19e22a0c3f5149500063a1874f00010b5616a8db4855f133462441c98032005c00787ae819f1504004831109ee23742fb82af1052072445581d30b82225418280ed0642088443e82eb019d0abe25b84e3055d17de27b88dd06221504004860511560724414806703a6000421f84390c1217dc47c85df04721a2443e8617099a0bc421e8c010386211c62c89b5078609522fbc7430bee1b5a304c43f08720b046da88f906e61cda302c43f0872181441480cf05820be46da88f8819f13dc46e81d30a5e150400484db03a610f421f84390bbe15a460086890a0206ac0de86170c52211c43e867918b2166403687af0312033c342460586f617f447c85df18120b043ad869317fd17f63a882f90eb514be47c852f0d2624022a0c6930a8117ee2ef86888b8f0f1c1e1818c8a8313dc46e89010e8a150426a84bd105223b433485c68a8310f421d85410b8e178e11588ec8b8f13dc46e88ab009620a448087450aa21b9436b454189ee237448081d3087a0c441b3854104aa170430445418d5224043a2834b09ca019c334860502b623b428080d9152113de2a085eb087610e427b45418bf600242f188630796074c47c83b10d2624040228749128a171c1e281c104a2150404e45fb89ae10ec21c848f8bca123a2f1c43b087217c427bc4d1091d131619b88fc83a716340e94337887a10e4287856883a70c442e881d28393136c0e4422d85f21ea20e9c43b087e16d20b9c63f0bf500061888001066e05cc2fe883682e7012c19b41618436335a08ac6250bc6232a034c4f71995002603488b102c200246fd837c80d31e540048911000a22c408a806902e6131442686fb03a6077c08341d382c20d420b9c1150012244439787130eae01a400288b103ae2c1435381d3045900263cb884d0f72002445885fd122a04540b088690f86086c0b947c380d2058443485f111c633cc36b400986220d7c3dc8797109a01a408a8915000217f40ef80088f7320bc02580690f2e22c4426811503a600223dac06d0cf11e5e07989d7022919fe17682df013905860b088b106b2) (ReplayFast.packedGroup 6 0x4c541824994f61382117c3490e0a04944e683590492210c1898a8b0a26094c2718013045d092618781250692016c0a883110e0a23dc1b782ac845f0d2428984e1024a120406b8c2703420dbc2f4421f852608ba0f9c221177d04861a48120835f0dbc1ac88af0146243200fc36f003b1ba4193826311b2087c1e8890d0776131c68d801d0fe2007c08184a50c561b24077831e803f092c0f984c71a360eec46c834902620c9c13189cd003e0dfc1be8209035e0b0413a804707ae009c124862a803b131c68d83bb0dd223641a4832704c6007402d8a430c56040c0a880d9063e1b1c183825a8c571ba46328c8f094a0ac44ea86c919f50f461a481250e0a27340798d2d0fe20c7c27083030c5600aa10fc34910aa087c48681250e0a27343f887191b19087e42a86e9064e098c1dd83d10d821ba446c80d90e320c7c19281f30d8e0c2410f825b8bde096c15889d48d83131c33e83491b1228a21e8c4c7077621541a4888b12ca1fc438c805b045201cc01e810b04760e843bc809d0cfe0f442248a00823b047433e46a186da027208ec5d90dd2018408e834906de0ab40a880d91a45042e16f810a8cef016c6bd46638bb617661ac88a901460dbc47545c78bfa23a22dcc06709ca05622d9c0611a7114ce0f581d9013910f6266850f08450a9e051891f054e028c21e891e89430b141be443d947e10f2153c2a70879126627084578e9e1b5a227c2e10dad10f61b7889e85c307ac2348008858b0b3c1628176854f2344170891d060a0c74112821312aa352c561819f054d0b864438b6510a20a7c0258833000e247c210801b01f2066403982e1001e01d40ee86d685c305cc529822905c1108607b86d706e20dcc0ee86a0849b0f7412685c684e709cc13c43bf8b0a160c23384e88753119c2c4438789ca29b2198c09f0cf107de383873483930e9c2318d3316b5046623386aa81671bec443400d801a10e42b540ab816620fa045c5010e610036055856a8007115c29d84c3093a1bb42ec892b13e61ce450a811302221b04387870d0ca60cb4250823305620ee42d981c1089e17342b481190392022c21a843d0eea1e9420e83db001a01440018246823314ec37684c313e61c3c24e85d90e721c344958113142a0cb415886c1094216cc22785690466194c1dc81c10b9a044408c8cff07b610740df8491075207dc3b440ab815615a208cc07f0a76130c24e85d913e61ce408c86c10e1e1c34250844f077e15a43d887b3066e1f8c210868f0cc5046629d811884ef00044db41fb8cd21dca078c0f1075e126410041238ed210ec106830b03f503161d6845c80a70c144de8b7f066100c600086810062014c06288b90e56140429483fd0436088443889ab1a0e2e0453b40c580a600c446c872b05f614a420b80c510e1014e01886170c8602bc44540318a6621c41c388b9006209dc280852900a6048c4454533870e22e40188277018a14a21c3c677111608841c388710a660be468385b8870f0e1c17e86788cef23ac33b846b0cf10e1e47580310c7600b460d8b7d070d19de018863b05e600b43b786b110e2194c60d857b070f20dc3cc88a284ef3754018416d88ce078427285888063000417d8bab02da21c401884cf1ad905b617d87290e561b4c30b86410bce35b405880d9184100c617d816d0e521cac45c86d30bfa1e140588387006209da0b6c00105f62eac445804b106e1ca439586d30da2185c3208d6d02da05a40588db706ae03e40d48c930e6e088466c8a2b0b9a12c433b8b4885f7148c4ab40c58c7610442038dd50a02014c44582ef053e031462c87f08247012c41b88d9082e23ac679867d0b7e2df44514053899a14f402588d9044219544bf8a3f04ba1e6c042891f060e228c475876306da1ddc39386cd05f621c41658ce90bce014c09142fb8f060bec1b5809c8f3718ec31f891f0caa222a3cbc0010b0d1e5633a88d90c3e18c43ca88d907ed1e562858d1b01051a0e11081ce854f046c15345b99146365c41b45b58962027200fc31104c6236419382c30e0a176c48684c707760c743638307064a17bc2dc82b1003e27520e2c5df0c4a35020c9c3bb0b1a0e9c2058b09141216d42e98a1707a2064c1588a1b0d060712157c5f908ce0fba0ddc25113c5038631a86210375009626885e5074e169c6f085ad18ce1b142c8802501c2124c3b885090a2e0aba3c1c3b104a6164a108c493093611e423d80f1167e06ee108845c824f047407b8a29024e0272013c029004e0c92050c1bb033e02823bfca0f11151c6607c80f70fe1108e0cf8ac30e322c3438e8a0d0e12107c041831c87d70fb421183ea8bdf176c2f7477d83ca02722cac54d0b35151e53f859483b7076c2a9800885f70bec2a34271992209c23b9c6f103de1a4a3b7c2ef0f7d18061e186008ebb137c2bf475b85c61ac23abc1db03de02723aac22119bd1d4e23383ec8e8b11b400446f983ce14842c242d58bf20b52377c06504f11af639b86b2816305a405846b98a3e1494044462b83d623da2fdc125068e07b40ac80630de117a627e855a8bc7119c13084df078616c42fd858907da2cb401745b18cd207bc0ed87448b370f243d0454396261c9a297c63f124d020e041879a82c3020c0b0418b8106062a153c083054d029e04180a68373020c0dc44f7810618aa262c0830a85)) (q (ReplayFast.packedGroup 6 0x8846ea8dcd0c2e06c41d882f9096216c42c281a908c613f404e882703fe1c8437741b18c12076c39584bb106e001c4108daf0292088430b81b11035076e29f85291032126425d8837000e208430480f303b6150427385cd04c2264c579882683b714a440c85010bd22dbc416853f093218ec25d8837000e20843048993177e209c26f81db0d761ac433687570f1117a6294881901e6126431d8501097620dc00388210c120be416a83d3104d14fe23388270a522064279c50109a203cc53a44bb8c121cbc279853f093218ec1e88a4d07b220b42ff8467104e12ec2ed81928a7f182429f86170c82190c31d81491b9a15344f8859a876f0edc0a445d596ca206229fc6090e5513ce304853f1baa14fc34085d50d9a1bfc39284f3103d1756304853f0baa1d0433986990b0a0ecc1b7881916ca207a2eac6090a7e15342678dcc8a7f1404294881909320f445b7882c89e720cc3218a3f0291126628f849887770eec12544998a4a37321e0c6850aa2166a148c3ad161625c213bc2770291092e3748290832b119c27941918aa21262026c3c1130e1ec4026824b066d063e29f8c6d031e06440ca404380860f1c31d860b043218040d245b98a420b1a2d1c4670dc916760f3852102d21ed40c24483890615be06c80d68acb0064007801707350f761ee839e8a6f012c416421d8dee33d20fec1fd04390b1e29b8525058d14de617852909b1026e374809a8a27119c342857e89e714cc00441cd8d9e18fc0e644ed8a0232fa26ec71b0291132e37a83bb18fe102a179c2f302910b961a582e506ce1daa25fc4c3094b11dc249432d865a2232219c58d074e0eb421942e5871a0da4172448b8146064a167c4810706327c16781d2891314e465144539b2a114c276856c890306dc0e581d2889b140c2494437892611ec23c845c886b18d431085e5074e311c108441f8dfe1bf444c43d9808a1e721e9c3a709a2126a1d9c1d50ef90cfe6848050865b22e400188ae8627339c23840a58bbe0292056c659077a1ecc1898a050d1602b422683d8862718743178b6d194606fa170c2210b5909ee26e842d04b703b46f141af8a6e10da084c1bd0a2203b4182895902122ac4074821313522f7c06e80550ade0ecc3b485a308aa0ed40bb4149835e21cc4aa81491112096c25e888105c221ec20f833f10ad05260d78873060a052425e84d1110221ec4aa831d083e1d820a4c31310ea05244438751035e21cc5b08857135610d20a4c1af10e62d8442b8481060a0c4c43a86ed10ee1a042ef831d063e0824112821301c603b43b88763103a1edc3bb834b052e17dc0018881065a107c119887b029211441e983e3008e0f0401f827a89030c4c4f28874886b2d943a6883b1a0e207220fc31310ea036407980ed107613cc40e4109836a042220dc4e503da056a1ffc681135617e435643d78c4a177c67043d18d0a1b52185c4770bbe289426686ed075a0ebc1e8838105921a2c34782b10aca0cb4185843687a3338c21a43cd8ca6313a1c2c09f0dad0c0629e8763060219344a9436598da0cba1a1c1cb06850426084818f0a7e0652030c52900c10d8e1e680f90e210cfe0d78b6110e50cee2fb872a862706bc4398877031507a60f482fd01810b86268825b835e21cc182825b05c20c7212dc87704b61454211425b84b6038c43b80f50ed206bc43986ed060a0ab4189887708450c4e24485070d960ffc0df42e183ea2712156c7090e1606fa14ac48b0d95092634582490d1101e603c8d4084ff119c272800884eb16944a9425b835e1752015c47709ca0244031802b12e6056a05fc1ed09ca17ec1c6836506c61bc405f82e10aba16220d7c359035d093633482d48497107c20d83da849302b41fc422f86221cd2101c74b06ce1d5c2c241c384660a5412941af835e0dbc44541af814621d20a1c2f1049904f630f86310105047e2a78584823b010c30a40878bf21cdc3b6809d010e26e200fc5f9003d021e235838480c31814394405b8a9a147c2c24037897e011413083c5043100ae04e859d03d6021c0ac83b91b11007e03384e50ea500761a481af024a1c144e680370056138c00e801304a62a2c4b1839b0606016c18f80d91ab500760d7802b003a0d24545825309c6047200ec1af024a1c1400f84b5035202ec1a489cd003a10341b7855a803b06bc09280bb006e0d2400e892f00c2070c05ec0a306de215200ec1af0e0a016c01584e3006e0d24098824f06ea0ad415f896304fa1b742e68219000e00742ec401f835e00ac36f84810692258c12984e3006e176433180a3003d00ae01581ab00c30dfc01b402b835e04941a481590056019c030814312c6093c129811f013902ee0d78705024a0d2427080bb0286258c1278253017a23dc04e85b9023f06a40098a6e817b01840f58158817706bc2708705024a0d240158a1903d60cec47b4037835e0d243828125139a0d64117811f108603e441f8037115209241ac81af06921c1409289cd023e210c01b88a9045e03e441f805b01b2056450c819b049e094c04e801303d62a0c26585111bd500de1a4805b067e08bc01c842709c600dc18881250b1a016c1a48a190176066c119824f04fe02742e680bd04060f9a08fc1af06221c141a48a8b0466094c12584e3027a047a125c359035e08bc07b883f06922a2c12984811152) (q (ReplayFast.packedGroup 6 0x30436d8355028a035a0c6c0210b321b4c18b82070fe61404218822908820ce202cc48510a2028c42a80210226012c40c88390dda28fc18284090392211403382f102e6064442589c5046606341dc8b09020600841e485990dae1cf417685c504f2016436d86dd04121fcc38a856f0641063639e81c082271214025881910721bb451f830508120724422806700420bc4051885502e621440c8884b0bbe210410283850226136411583c90dae2714176823304f20634104858b0d9e26542d4422b80420f242cc83b904562c2429a81030e82121c36b82ed04f2016410487f30e221c54241832082271bb418281130bbe105421285e90e561404215853d07d20ee4115847d06360d04164c2c919720e02102c4e5089e14d42a68cb309b20ee41f541c98042028c42a817310a2064442585df0792012c41c881910820f2c56083a701c62d6c10285010c0a1ca439581c90d9e185c2f48213074a319c26c85330745064601080a310aa0f24025883910320dec38988410ace21141d383e1040a18141978190840b0e9c2ef804b070a11441fe820507b5159e178806709c60f0c2ab83eb09b1121641c8485107d14c61d08426890b19e45ab810312aa036407689ff103108fe176822900d6129c37b82a88043008441f823f1082062a239c2ef05a90d86694802b8056027211fc83d004202f441f403f8cd2168a010c03f10a62104050856704c600fc4298485035611cc40c84d50eca1c1c1b087570a1e00842b58aa10a62175c11f8cc30c362db21b0c567007e214c242847310320d84223447386b61daa1d1c75f0eea13ac02d845d089211cc1d183db013e014201fc03f10a21d4438d856790720d64385403f8d361d1c42a8659007e15ec1ac883c807f1a6c3a388550ba217dc26687bb04661a041bd884110720d6441e8003015a0f2c1d38bbf0ba6114401f82090c520f6c17585668d371a6c41c871b86b220f414b87668d371a6c385cb7d10791a6e38588190d361c3e1a3878709b91c2e13188d704611bee15f85328def17a426c46f3809622e2372c5890b0a152c274452d86f60c14333432f8a3e0b1a0f7c67903de1dea089c113065d0c8e319832288cb11942964237848208dc42c46d5809620d2360c04b104d1abe2a68be283fb07f413e46ad854e21b2265c01909951aa623686d6807300e465d4699911a012c40f4677875e10ca2d6cbe10b5a29e42d586270132164421b44cb802e003c0258824839b16342654149839a0522149c6770291021e14980868217042c0a4452f8a5e0522346c75b029110862108148840f081c0a4467f8ede05220b9c173029119d637d814883af075c0a446718f1e0522336c67f0291016602c81488b3316640a445bf8b7e052214ec29d029117d62fa8148844f089c0a4407b852601ea331c6af029104ae09581488cb736940a4464f97560522326cc59029108f611e8148894f129c0a441998332052214fc29f029113e627c81488c8f381c0a4428985120522322c2931785190e6d781488c7f25940a4463d93120522083c107029118be578814885c70b8c0a4462b95c2052230eca530291183e4fe81488c0327640a4406d80da0522035c06b02910a16142814885330a640a442f585ea052216fc2df029101f6149807c85170a2c0a445ff8c7e05222fdc2930c9d01ce0398148850f0a1c0a442eb85d6052217fc29305fd0a96152814880ef01dc0a4407180e205222f4c64702910a8e151814885530aa40a445d58c7a05222d8c645029116763218148845308a40a442ed85da0522177c2ef029114fe2fb8c0d014622d2058c523016114e637e868c881f13445ee411b823619d2153c2a7116a0d6444f840f0ce1042626a81088a3b13842c14499875e1172207c4b1093220cc07683590a39015635480a102910086076840f0a1e2af4010805489f71404180449989320d2c258c2a71169126624c82a7116a0d643c64499854e22d41ac889f03be05d60ba871e8913029c242c6a902910b963a382e485630ac44e242a18542052222ac88d003a216a20ec5390e1e355216dc70d189905666a583d70e3a2964013841d04260a0a066c159019a056a108c08d107e05b445440ad8b1a19643798cc50cb612241de80ad0f6e1ecc3d6848f0d121a2c22a82da809b11446f882d7009a1a3a0ffc5e5074e084421a8c66836303d462b40c58982031424940a5814a18142fb88370223001c41040a5836220cc41181db103e0c1424c8837096213ec052882d166e2d9440c872b0c2e044406c84010442052430781fe88030c142ef840906222f842008a2b0b521644242411188ee0c44190843f18d2268a065c111019513ee29485d4814b12c441384df014a20845b2881903ce162423486788963029441084d1074e12c439585010a522c7c24d44b1836220cc70181491046185c323863f004a37342ce8818893302941af882083ff14a427d872b0c8e3732052c1b1106602943688823000e20dc09f8a3f1032052429484fb0e56191c6e6854d1b6d076e1ac8821000e0dbc41b40a58e5206c44198529093220646d180f302921c9c30b80a48363182425d8837000e20840ed8daf02921cac30b82210362119c2318826836318240ed872b097620dc00388211b5e05241108617145618240ed872b0c821ca436984bb106e001c4108daf0292) (ReplayFast.packedGroup 6 0xeb421d41b9916a163413086bf0b16009c02c88af065a14ec1618253034a194c6534121804e028c0b981af032222a411081b9147e048202cc4e300ce17e424683c7078601642ab87488373028c45282210622179c2d4820118e218d419280e30982082c22e41218146223401088b510b611542fc834900ce12740dc80410586094c0dd85f312de04845878d8e8373019c2fc81b90ba218b401d8638837316ac1d0836b06da09b404e41af8042028c45a817d026214a40b688a9074e1794452822107c22efc53c85ab01ea162c36385910ec61ddc51f898307c6223442d83b90ca106461d385e501462294110831105c229e42d586210c6a03d427b86bf0b22361c21b417d814606420b9c221004e028c0b9800102fa00840d78323116d06be6968668834f0d64450417d82e6000401380a302fa06464e888b682fb009c0b981910cd200041108d3510de0d641fe817d11d225ac11641918002088405185e718e234d446a88b70cd213341058359018b05c4188817d0a5a2ac420480e301322cfc0624173804e028c45a86830042077c01380a3116a0e2411086ad014622d446880a1123a17dc1fe88e70cf2018c0b9890909c60d640ad8b87113d05ce0018359113d051606686e2826f1ca428f83cf0e4d044e0f08020819f0bac1c640bd8b1215740044031835a02f40dc8d09019d009e013830500620c7a074c46f060a0c84074827b085a084c05e803d01a2033c09b403d838e342455e4031970200c44388b61004d00c60188921007a1e5401081e1028a044c4754145807a009c01889210f2a00840f0826300ce13940a286ad0bf20c14188831d12aa25fc10480d905de09ca0a2c031124205143ca80210d02128c3ac8221032105160188921028a098c3568173004e0c1446c8489031622e20b9c031124200f446c81e103da008426288b8828b00c4490803d028a07843ca8020828b00f40a280670bf2139423382af0012162427a85bd0e6e069c01c8152828b23ac01889210227009c4aa80d90f2a28fc010877f0a02103a018c11304c600c2089c03d004e23640a28113027e28fc0108a3d03c21c643bf4145807a22e44d082968227009c46c813f147e030e14f80208177138c02cc3c700b100c601886ac80a30c1418e8c9f1b52083a01ec0bb1242098c0138327028a05cc01081af0f2e28fc08986cf0da600f430b872b05f60a2c32d861502ca0de419983de807b009c13181450d5a177c2668305081205cc01081af117228fc46c829f0e3204c402888eb00ce070401e8be1074228ac1858427121900f61d0802711b208242d28a25017a072406187f100e600f20e4c213060a0c440d987710ec605dc3db879f06ca24b44e283f1077a0cf412341c1860a10242ef84cd07c216b410981b30ee2070451280bd193e05da0e0c6190c4e0fc421b40518bbe13341d383fd00d20f8410981b30ec61ddc02881cb08a6123c51241af82e6008413181450d5a177c0d788eb074e380c0348047032106be0b98021004e0c1413181450d5a10242ef88d90796019c0c882210f2618a4170832117c216a41d083ad01c61644213804f121906460ef834b004e271438f82330c1e1c620b9c027060a098c0a286ad0812177c26688d901e6144435189a91aae254c24a890d0742084c2198426828b02ec4908031804e00c4093cb65004102ee46c843c804f2364451802710e202ec0938921132e22e4287804b106e007425c8422824f228c1ac81270de620da093c02710e202ec45181451a5a008401886ad0bbe08e43688349053e0db41b5867d0e3219b4093862b0fe21c8c3264145804e228c1ac80bb0f2e307c089c0310d5a177c11c87290e4e17fc17d40bb828a044c451836b004e21c41ac88b90622012c41b8349017614cc25e8173158223ac0c6c4e500ce0d820b9c0d901e6008451e877e828b044c0138ddd01e6008432a80310d59044e0898837132e1bca089c921004e21c445188d90692044c27280670f2a00840f083871a521c6405082268227044c69188ea8227228c01388710176248446c80d9022623ac26387951a6a00840f0877f0a02108a089c0d91146009c4388349070e07840798020804f38340898c130042236448f80311242086c68f85e71a32352c18e85a9004e0c1c31882828227044c4514143899a03cc5ef411386b222e2080c1e70041035e2e885df008a1ab205ec2b1051d02a61da83f90d1d01c633481ee80d3114426b83da80b30bc403381430d4e1c0a02ac19f158602a46678069037d008602c8853004221040cf8ac3199e02a42e781be8043016442980211082214403888390762015441f80a3087a028442a868505de011435486b280ab1d94038883900b2214c42080bd1032035c0f6805481af01645c240bd86b2111a038c5e704c6235c18e83251a32124402c8a0d10a5016602c883d00e20d6441f407180b202f441e405996c20162027c1af08b9013606980050be21344376841d031e229c02782d7009a195c080404f930e013c21c4059890a012c41c881906f6008451f80a310aa0f240b9807100b212f4268884b0ace2112038c0010b3a0bda02cc96b107212140258819147e0c142048021014621540b988510322212c0e4884500b213640c685e90226019c17883c90b321b5c39e8b5705da08fc038845f0b8a040c13e82a50fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00b84cb073e0e6c272893b0bca07cc1e483f3006e04be5f1823305960b42095c609009215c4395410d81da0c9410d82210cfe216a05cc68300410126354804880b72d945e440498c12002c36b809100b602e42c281ab03d60ecc01084bb0c12166c2e8858d0dd2229404f84b701ce0dbc34c81350272043409588af0ca6137c2db88a90652012422d405b8dae182400587130096029427081eb0b0a016c28080c7858e2dbc06940b98a3e14945cb40398d8222a2005c609001619ac0ae400b86de05b431d866b018e0f442a280410c12058c3588555056a027405c8571149a1cdc16683e71976002c01c8529004214040ce812f02a6063a063c16d0ae21824335863b02c61ac42aa82b5013a02e40ce87370d760f4406386ff069a0514335816d0a520084280818e818f184c2aa86090cd618ec0b186b10e6e0f440e3803706de031a0e3c16d0a5200842b885010c1219ac31d81630d62155415a809d0172067439b86bb149a0f4402082cd07ce00e41b7834d02b6063e25d866f025505b63048dd482c7155431d857308da1c9404e86cf0575057631d85428257182429c816311c2057409541638c1214e423381630c7629342e586b10b9a17e402082c110ce16342a185550d1a1aec32288af0a6e1394138416388ce182429c80d302c6080c28988af09ca14da0b1c4670c1214e42aa854d15c6190406286b109ca1aec29b88ae82bb15342aa86090a720f2c1e2815d01a62b8c32084610e4a1aac358868d0bca1b3c16087370442219c1668a7f07a905763048dd509a214042948ad1004104ae304859b0e821b3420f812b0a52049a095c95d0e49034e28f852515c5031630486410a4a1ac406482b50339029e05180270d0a2ad40e7802102da01861b788a0806b20d441180a080372294050400d8dae0bd431e4007862a0c5c003801b004e057418b8315000e006c01386d3001a00d40f0838f0606029a01ac4030e0210340b88879058e08e4044401b801a001c18b83150da6006c18a8317000e003401a838f06060c7c0508423009b0364280862b0dad00d61cd84b7097a1fe42a882d28037018443c400d862e0c54003838f061e217c0958315000e0c5c181838f061e217c0ef80a710f213341bd80350fde0c441cd86d302e204c40e38501018a185c3938a030ea2009c00d8003031e2df406987f9009a00343f3853509c60b4a062c38f014e21e41af885f099a0e3c0138163003609dc10a85e7183a31c4062416382c6009a0e3c7290e5a1d1c3a88617004e006c0b1c5ed1562102410d8cd301c619241d6841d0875029e1bd80a700eb19d40834035862e0c54003830f10be0e3c03a802700061fe401a812b8316210a01ac317062a001c1cd840d061e217c36f86d9006901d603a8317062a001c1c7830f10be1b4c181812b087a21e2095c263071e04ac172801b10860e140e083af074e177c266831d033e36a40e44075862e0c54003830f147e217a01acb59045612d2003c0f9000e081c01a81cb047e091c003836301f21b4c03a87270caa295a03ac20b0f2d00d618781cb047e091c003836301f201d400786d3026214a403087290e5a062401386090a7e17dc30b81c7006a00144528221172a058c4548401069a109c457426d89c604ba128c1710b71091e0e580f9000e08fc1818207114a029c45b423f800e03e4051820b004d08f60518026847317dc3944207840e19e2115c5c10ab5058e29481630e5222a43048b950a7d058e272816284171b5c103c3531b05081604688b6839701cc07c800706a606020ddca3b116d010e33682290541001e3bc81bb040e001c0dd82630ef2010c35681cb061e08843d58ab51141072e23a822a8087077c1878a69147e2232003c1bb00861de40f081df0da61b740e583350e521cb430b8007000222d42c38d8504421784214825109a622a20ddc0070375072e3698199047a003a0ddc1bb03be010c0ee81e10da6181c39486d70f2d06ee0ef81710416001e0ee86d70262001c01340438ef2077c0d581710376072c021820504560dfc105422b8db21b7412883b1034908160218779051a1b740dd8615040a192c103c07303cd08160ef80430ef20a3436e81bb0c2a06ac30b864b00e60c3c1038204841702ac42d420796c21ab4437885b0bbe0f5c52c83830b420b043234205913e228408a88588087072c3bc828d0dba06ec30a81dd040a1b5c31d877903c2077c1878131004e001c00282bd0006010c45742058ef20a3436e81bb0c2a18ec2ff8655054d072e0ee81cb03df1b5c01341e78452198a0e5c779051a1b740dd86150c2e07840ef8131038e001c4e088b6838f17fc31d80071b0a22d20ddc2bf0ef100164468005113d009621a802482fb06bc0be81b986de009a0bec17d13a221ba0bec5df0d5a179443084670ba217343048541014605f20d7ca3f10b105f6304802707b206bc2cd41738b2a009a06bc17310de08840be885b1a5a028c2318cd90caa303401388610b9a097c2e880d707b2119c2cd8a4b035f1904357417d844205f4118881a82fb05f40c8c6550d5905f60b9886f01e60c7c00083050f3221620b9c22106450486341802702e6028c45a817d0042048426684d1115205b6294816c8243009c051817304420c440d781911152048436386c50372216c2f384090642038c04c84c10926) (ReplayFast.packedGroup 6 0x1cac6318b32824f0084110821b0b3a043c21088590dae01ac42f400d847a14d4000859b1a5a008416c8243156a04ac0938397001a067c107400d84120032095c23d0e5e13341ca847908ee11ec2a4820f0fa613ec1db4127860a0c4416c86cb09e22554104823d0e5e34b401080e3001a083c16783fb0f0100362ce800c811f0c1c67c406b811e19b40358229055104863bc80730476060404e82e302d21194463411f8a1e13345868391087904766bb82c4821b0bbc1d8829281ff0a2c08e40fd8d0a009a070c551004d035e18986aa81ab062401040c78cd2178a05ec7510b3a02ce05986788173137c2a58008816711ac6fa40938166041a03eca1f121501ee291802080c70944010405b801623a2024c8bb014100de0b4802080671b5445b40158a961472008c54b0eb9002e00880a5006e147c00582650c85004e4c08a6a802300dc304851f0016190c0f685a3002213841e280130e561ca400a86170d9e1b341a5814b030613f437c869d0d2a024c4b085d310c1004e0098020802b002c01b851f0c121cac1c686bb0d4a047a009c609006e147c005864304420a5c395861719b2179c06b40118c1200dc28f800b03da162423686788017004c00580270d02028c44680110242012409340118026002c01380a3111a029403180110b39004e00580270146031c009800b0c1200dc28f80bd00b61014340812109d2018c23386171a8e173406a85d10bce216c12980b90a9e13f42ba809d048a1bbc019821f00fa005407e807a8173002c30480370a3e1a04090801300c6185c6a3805b017a13a423380d5077e0ecc05c40bd817a031e2ce8062817b031c00580270c1200dc28f80630c2e034c233857f017200dc2a7800b004e1824063801300b6034c23380bd0766351c06ac5cd0ba21d0a069c0a304b622a2031c609006e147c3954013806e152c23f87050026029409284e1095d004e005806301a600dc28f854b08fe1c1430485830afe12ac1d98467002611d412c872b0e521a7436781a480c704c401b851f0a9611fc27f860901aa160c0cb806281ab002c069c4df004e028c22588a880c7160c3a781f080b7182401b851f0c9e002c0138609006e147c063813100b61cac39486170d2e1a9434f86cf0d9a1b942c484df0146018a063c0a50016182401b851f0d020484327405b8016182401b851f0d021cac2ce805b0242029202dc609006e147c39486d10d9a1b3c395869f0d2e167430b81ab0582031c2a584ff0e760b9c159805b12c20692063c38300c704c44578d470ba2179c0d2885b0466094c6418698804b134401240398446038201bc00b006e1a0401c80c70c76182403187270da61cac29484730516196c221816b1ab20b8c15140c78016009c01b860901121ae42674063806e002c01380c70112190403140c78016009c31d8063814622a400584d1074e1824340803900920084079872b0a02126a024c6090a52193a01cc121044203fa01bc0370ba200e401b85e70bca21840318be30c82025201cc0370072139c02486410032003c00b83dd073616742f287e70ca2007c09980110149012601c84e705f200dc2e6860900921ad423085e5127500e62e88037807200da062c217177d018e30480c48073031c304863b0e561c9c369803901aa04341c680d3014a018c2bc84e50d621ad416683f481ab0354063802105e603cc5e840d58072182406a82f3044206bc3cc80ff8462029206ac63b0072182439386d30e5614040638021021a0e345b7886701a602942708063821a19e41ae846d0d621ad41fa861101aa0b341ab80631322054a069c13106a100e617c86090c761cac07f80a50a02031c01080d3007104363ab857d18dd03fe0f68b6281a713542fe80a4818f18242948dd4818b119c130854080930be416a4037806e031438980490c86149416380f3043608c4052834715622f22024c0c5042a08c40528037068e1a0418e832501e614b201bc049012a0124304872b018e07b4294800f0032005c1cd839d01fe00dc2708a8302aa2d645e440c78e260b1c2808017001e006405285af007103160628049012903165f1860905f2012400b800f0032031405285af0c120be416a893b0e261cac28082c701ce29d2062c3591a0e049c5e440498b3a03140248641001e006400b839b073e167430b865112be2f8a062c59d0c2e2542024ca3f026500e60738aaa80170d7c00540378e26140428f80c68017182402480370016149423080c9026a0314069819d0aa2194c02285330d6a12ec01c804b0219016e025885a8073173401c858d0c461cbc02d88af0992064a02dc5ef0a6d002e09580370092002c3048b970032003c00b84cb07320e6c02d85350aa21554571814512761794205813a828b119c06980808277002c01b812b001e006400b839b073e04ec2e48be304d224ea069c673056a1ac202dc00b02561c4c09a82c701a61bfc02d40d3826a18242cd800b0256003c00c801707360e745cb84cb00921d04255867301a6065449d85db039904d6024860908ad04ae0248609025500de2ce8221006d04be00c800f002e132c5f1839b003d00de01b8617145504ae2a6851f08ad00de2ce86410016182434083c90b360f042a68a570032003c00b839f073612b401b83f30b9a04ba024c00b0d0201242a8854d025619042ce8a570032)) (q (ReplayFast.packedGroup 6 0x28607e80a10ba217942f3804502522182050c00b0a02185c0a581d51176046c05085d48237002c0ea80fd085e046c01388e10a02185c0a5893b01f606da08dc1d51176002c2808617029610bc3058045127628ac27581b7044a046a0eac00b0a02185c0a583a70c2e13b20a5c8e90bca13441d38c7c804f03840a580268377135426888268353044402581ba833721bc5be88a082ef05dc0b6809c82b717e42338669133904a61d88153004e15cc0d486bc81bf132c5cb40c18532030206bca3b00f902de0b180b38b8202dc35d80b30b3a1d4433c81d50ca625fc361822e816702dc1308751016500be1f2802f07d902de05b80df001602dc06b84d70ea204a403d872a81bf185c057859c816f037c05b8c1910c102de3a880d701be07741d8800b0d0210140ad819b03be144405b8091057e11c46a940b786f61dac04e8827016e16ec4ac41df8ea201ec0d185b50e51077600588bb068a0d2c4498827021201ec4a982210c85056e34989551125037e06f80d682470d2c0cc838c81bf036407980ed00f6209c0cc815a81af1d44005868106f60774203860309ce0fd431d80df01ae0a042e681df1176218418884cd1a62086c4ac8325104e06c407980e3167e13042498799075a199c09181be83bf1d4400584d703ba18ec20383f501ae17346988c47074e097408e84930d8a11ec2d3803901fd07763a8800b03be24ec26686411a622b440ee41df80161d440ef8019002e003c1c7841717c60ec417c83fd041208842ce8601016b0aa405a847083bf002c3a8864114f607760cb872a8277105400587510e561404218819704ba04ec10482f305510756130858083a722d400588b6838b0e9c26886250bca0714095814703a313dc2d341cf808a1982021c35709fa161405a862f00861c520d0c4e30081008603680208233098408c4117805a02ae60d882080ab00dc27f402d80aa00b445b811700aa00b40554117914a0582016c8b5022e140400584cd0002098c2f3821b07fa33645b088a90c2e2aac446826101e60b0c03d8197172e037c2df859307ea00b415c8ced05fd045e00085e704362e9c66c4055914a306406c80f30342044c02a88b7038e045a0b3c4b7097a160c07088ae822f086c18e8303030603540b38655022e01cc42141a1843630642f68311099a2ad444680e301ea22942d68be1075a03e426081b882df104432d81a102dd045e1438117006e0d5a0e6c167108507260cb81cc82cb059c32d415b806e060a07cc325063a03d4183845c80bb017407c815a81a303445ab405f82ca059c01b866d022e210c02f807303ce02740e48469018101de03b82a8839b01ec5cb40f781f203dc42141cb82d6027208dcd4b07ee346c109811a830b072c04e4171839206dc2c2406f8e6e01ba072c65307760112018c0e5006105be0b8816e804306140104187830e00820c1c1830041072e0ea80208393079401041c78a5200820e0c527004106de2908020835f0744010406d80da00820bfc17f004101ce039802081f303e401041a383c600820cec1dd004106660ef802081ef03dc010407780ee00820cbc52b004105ee0bd802082cb0594010416782ce00820cac72f0abd064e397867a804f1d04013418f8aaa009a0c4c413004d06061b8802682fb0dcc013417786d2009a0b6c367004d05ae1ba802682d30ddc013416386be009a0afc673004d05763358026808b011401341558e7e009a0a9c3c9004d052e37e8026828b1bfc013402b8a6600aa09dc4d103fd04d637a848a82671bd40c9412d8dce1cca095c515052101a62f58068824f179c0be412189ca065208ec479089902fe1a380be822f0c54338410f85f20932077c3c70d4d037e31d865c81970a9c12f40b1854e37fa042c0b5034501fe1d9802080d7153401340578c0a009a026c0ef01be1172006c4611ae9001e02b822100ae01ac028823d000e34b41bd804d00fe0034266856b138a13340fa8301025a120203fc05100d60134696823d06f6003403f8954809b08f46968021099a012c026405780d6014411e80071a5a0dec02b8ab5001901fe11e837b0a0212441db81c10961015e2668085033e0c7455a8307111e1d8c02b87c500fe06dc54f84190ada0ff422c408f97be01861908a790bba06fa02bc31d14461282028c11f11aa014404280a3033e009c0308c9f011d0146028811f009620d469680cb0041014608f804b106a34b4010837b0962045c013805711aa067c0288060800f34b4010811f00960dec0038835016212c408b80271246015e14f842106e22f9c43c86d706e60dbc3bc807300ae22840c0871f06aa010c1a640b1809620d469680210162032e051829f17ce009c210837110f21de40398121031102c646a80850146067c0dc88a105b2023e55a811d06f9001e003806b86de08f2003c23d023e34b401084cd00960dec04780070962248c006806b009b208c5fb804d188d01ae11e872f060a0b6469684cd0bbe0704204806b01620d0c512849104e902c618284cd02ee074c12a87690f220c043eb847b01c6140c2a4815f019501ae15882c8801b00844478699021e108442f837101f201cc0cc86d70ef208ec297806b00ae21641a6841702a231ec1368892800f08f404785351a5a001c00689c4800f0004010837b0d32001c093832501b202c418681330d9a) (ReplayFast.packedGroup 6 0x340ae85fb05a9015602a82210422128c15340558c6602ba015c0a9116e00ac02a81b916ca1a62015c0a9116e0c44017826300aa03cc08d888d08aa11dc25e8497074e22a4272806700560764694402b8692072c048802a823702a445b8b6500ab015c0e381370e561b4402a83ce822b094c0e740a98152146401780f30dc222d44d583d3115203f423385f908e61acc2ea85b102be2e5c03589f702422082054c02f022a03f405482a6823301142fa4115805e04544d588b50e26081408c8821089622a42fc846708e61acc2ea85b102be2e5c0358171030a161208cc8b5114a044c10881670bca0e9c1f081471a3204f41d3814702ee14545a14115805e02a60e288a90e26229410280c300be02a441084d5046204ac062c213044a352c14140a9822603dc0c1402f815200bc079895503722162026c85d018a0fdc10982250a16352c22e804d133103262ff8be2818b146c0a0400f801e13e4035857e815701145668118815338340174097812e02a201cc05701c2009c37d8582806713941d4402f805e00cc42d804b103500ce01780330071029e05288348067012c052811b006500e6055802f822a029c017886f00160642017c0a7022a044c093800b116e0b2c07e803909ca119c01785888073002c10b85e711d203141d3803902a6011406484e1078a09ac11989ef043103260a980fd0016160c06480e100d60f142a38c2e824f029c32a84b0814f0454053886f00ae071c39587290bfe17a4368805517c5029e08a81270436304c258800b0536029c4744127822622dc02b81c70e56185c1e7806b0436160c23184e51151045608a812f024e3522097c1150226046c0bc84e5001212c44be817a801303f423380090b12063c03581c1002e04bc0ae868c82f721742518213044a1c7438b85150e120a0a0bcc11b10ba21842f283a709a204ac0a381770c3e06fc42e8d1907c206ca0bbc4d1074e17940e88de28237086c0bc411782fa060408d80d4822b216c08a88b501fa045c1e58210822f216c454821b177e045a063c2bf02fa0272060c0190afd02a60c7812080ab01ac02a40778bd201da032c0c702e9010e36886d30a3e0bac1ad87570cf22eb4021846900ca030204fc51f06f60d6c3ab81750dca19e40d68449013e02a200ac51f03da00520bac03702db008433c415b85e61b44369828905460aa4142817f02f601b4039809d16a61c020abc1c70e5505560aa85848297161400c86b0827308d422e412989ba068c378411b80da027206fcd3101bd043e0f686690011037e2618c8081732d9445040a186b222844a980d9060a0d2c033841b0006242c2718157020625fc195823303ae08b40ca408d814622dc05080b9011a0c7205cc8b7011a22dc110820911d202e418f40d780da19e2063c1a30cf102e606c82eb12f203cc41a819902460d2c2828195070d028605188b70896348c41a80d901e60d641a5819902ea2282046c305034d018e005886f007200bc06288e8805f002c280802f096e139426f80de805f002c031840708222dac2338039002e028401780410172043c04640b9801602e2050c467001617e40508041011a02e645b80330146044c07e80e10011028600585f910de119c2c685d1014222dc046c669001621bc10b85d1011a0d6435888a105822952050c21708ce0b2c138408d801605740cd80a306b222da017cb2d005d018e34180628073002c46a8501007201141fa80a3116e018c01288e9018e2dbc48540398016235400b8501011a028c45b8669023223a40a585e509a20e9c249849b08f211ec01c8b3e811b002c00b850101fa046447484d1074e1294013890a802f002c0078019002e028c45b408b947e228200bc08b08ce002c2178017003230bc30584f9001e1b9c30b866902b621bc10b808d0202028441a84e5001214d405c84bd121628ac06340b98016119c4b08261018e00bc686890a81430064005801709f210bc617860b0116056c43782170bce185c009408d801610bc00b8b6a8117002c00b801909f2185c05788e88033022c0074017801e002c05180170cd2081200bc00f0c2e140451d8017001e028c27a800b116e00640f6827e8033003c30b8501147606dc00584f311d1005e0db8501002e06ec5684017801e028c30b8501001606a400b808d1069005e23381b7001e185c280800b01ce28ec00c815b01421acc17480168143135451d800b10de119c1e585cd04c2035c51580b901d608340d58139092a099c64c4019857e003c30b85011476002c0db80e708ce005e3ab80b900f9003e00580fd0142003c0af801909ea048400b8b3b0da9005e07e800f02be028400c84f50242002c2338205002e02e400484b70a02023406fc90b16be20d200cc00f0d2e182c34880a108ce03f4217800b185e16f427284cb0119003e07e8027001e06dc4fd86170a02002c38e890a801f028423380fd001e037c359801905fa05da00cc5d50c2e00644b080a108ce03f435982c10c1a054c0d282330bce0b442ea401981fa185c280800b023604a400c411b8142119c21786170a02010408d84e5005d046e005871d0065037e00785d50016028430b850104c217e44b080198e3a21ba00bc16d0ead003e00580a101fa10bc2fd800f04c217e45f18617179d003e00c8017001e0e642b284670d660f9417984e501bd))) (q (q (ReplayFast.packedGroup 6 0x1c4e8800f000e028c0e9800d003a007c48e86ad005a00fc14d88e6807f17dc05f402d8d5a2c8c44f401f8016018c00f886e803b0a9c1ac800b0171003e696800d800e2744007801d001a088411880a6801b001c051800f003a074c016891d0bee055c30b85f70442118c47380bf001900b6131800b00c6007e01f829b11d100762f3822118e200b400f88d1003a20ca00fc2210bce001c638802d009e007c05988d5106a007626d80ed04ae0072027c007009b306c088402d800e028c0168b230031012e00380031216036446a86e70bce13341fe81b101c62cfc04c88e90982124c27183ad0272014a016c01f000e028c016401f800e028c5be80190442001c4d283910dce2f3c31a86170bce31c405188b5116e00043958501099a130429e80f880330d64333400f801e001c0518a3f0cce088400c401d81da023a00cc23103b5003e35680070146003c00588b706b20062007c00f0d5a001c110801d016621bc00383fd014223a200ec0070146216c1d88a3f111a094c161834912de0ada007c6ad003e001c05188b7000e002c000885b114a088451586170c6a18844d28bbf074222a42fc8067003a112400780df08a9003e00386e70ba21334028858d060a254c0718b3f09221b2c2b484c1001e1ada020c34b009900be1758122800f058c003401f86b214b44bf401d87de06841f44009940e07f2003c009000e007c13288208013007c0038221005e22940048041116a00743148b951152019c6c2855917c216a40a982f107420eb41d7858b0b22109c457804b111a0d24129827d079a0692025c95301c6013a020c01f000e08840178263147e223422a849d008222a41e28bbf02290106017834900ce012c020801f005e05a40b58086809705a42f94035809622a200fc007003d009626683a7023a31f42868176803f00240178025003e0a9c696859d17ea00d439581c902ba052200fc009005e015c00f40598a221a8c32f89a912b2037463683af04262fba02bc263114a2bd402ac0ed099a177c074401f80120094017801f15e901461d78225134900ce204819f063a084c0d9845d091e1434028402b833a06bc04e4027958203d4024401f899a177c4528033003e144407984950936009c4a9401f9472208413188a5060a102402488a90186007c421807304520ce430e8b97039200aa00fc31702ca007a019c263114a133441083050812012445480330a221a8c079849b0a6222ba019c033104101461d68c7c809313342ef83a707fa0f8408e8069042606cc3af848f0eea0cfa019c0c301ee007c2ff8032804b00940248008809701644574049916e229421e402f805e001c42d40458bd2032201cc72714161ca2017c007005d00d6393872900f60532019c18901fd00be0dc826e803f072400f8116805700dc0c34027842619da012c0510011007e0ce81ee800f001c004401d8bbe032a00cca3f0ccd00365b0889e8013058c017800900160a9c32a81b9005e002400582a7001a012c052801909c200e40e380f312aa223c09f4019805e0034004800b054e012c052805700320074447801f09ca04fc02b8113038e1cac2c1806b0a5d007e005805711262b0468980d90226071c06a872b010a14bc0358584803b177c5b2818b038e2e9c3d34019913223140c5400f84821172004c00d0096002401a8009005e0064007849d003a022a00cc02f001e022c1a4890b0caa088415380fd003223a4033801f012e01042f9401987962efc07283c500a9003e0178655054e03f4319822113e2118c022804908ce009a004c00d009600bc00480e1004a029c01582a705de03f400c84b7001e06ea015c025001a012c00d80a6804b00bc0068009004a127400e8032804b002401280fd00360a9a012c4e101c2006c153802503d61d12007c46701820b52004c00901fa0a9c0dc801b0065002600481b9001d006602588230846141c28a819f0ac6352c07c821308b9003e29b84bd0096029c411881f0256031455a400980320074004802b0122003a02ec533003a0d240c6402b803a044c02e88e90056179403782a680bb044c1a484e500ce017469480cd044e21e2015c01d097a067c2ef88d50dd611dc1e288e9074e04d45608b5b1a320c6428081b30056123c2cf84ef0d9500ae12981450b4e162c10c86530d1211240aa4009801214642078b55054e2b3423985d88013098c00d82a700120f1401585d1126e073a015c01d00360a9c25e802b0c2e046409985d880330064019c0331141003e153808305de1394233800f05a9024646a813e810723a42f2806e8013044c272800880df12f407281350bea05cc27c403391aa062a00cc0190a32103c5aa82a70066174405580fb11c100ce5aa806e8033044c00d82a7010617442f28119003217542d8803302e624ea041c01b00df0a9c0cf8d4b158600ac30b863108e6046404184bd0266224c45d806e81072264462806f81062ad2015c19f0f4e336438e871703661454156401b8c4a177c3d38158801b0034410802b005e006c00582a70c52177c11080128037006c45b4027812e01ba012c0c7004d0036012800c8037006c015405584a61982012c02f0056015c07e88b71a8a0a9a006c00d116e00bc00582a70caa00aa006c02f0056229438980550a32009445486e109ca019c45a85f908ce025c157806f0e6e) (ReplayFast.packedGroup 6 0x5400580070e0e003c4b880a30022229430f821b1ad225b418382828017002c00b81130022001c05188b7038e003400c40178022001c026800e8023002c08080070146003400880170036024c003800b001a1b9c038867908da01b40f48ae5029e14d4087401b802e004400d80b1046220ca00dc00700160404373800d05e619a433c846d03ee2b9432985350295005e0088007001e189400aca3b0bce334c2488c208023002c007800d06b22d84008400f800e003c051801510b6002c00680170d5a26ac08381ab022601fc08880ed089622a42fc8abd008e0dac34c834f0b76254a00bc01b001f00340058015000e028c45b81c7001e029c0898018801f005400380a3001e2234006800b116e071c0e9885b114a005c1b5801d01a6017c01086a0803b135421686c914e216941184017800e028c00a800f111a002c1b5807e801f001c051801503a6002c45b81c7001a005c00780a70033030c07b8018801f001c2ef80a3002a0c1420488a509aa03b42168d41001e0eb416e8022802f001c2ef80a3002a0c1420488a5001606ac089807f02220aac26a8a6b085a2af41098d0901a1005600380150016040400680a300e900560058101001a005443781c7067605d4022401586b2001c0058101001a00541a5801d01190056005800d014e1d34008c8a1038e0404450833b02ea14ba007c4d50016001c37380ed00260c1421f8078801712cc00a80a71836005405380e7001e003400f8029005a1ab4005866908ce21bc33f801709f2004403e402d805200e2011c4d5000e0374373802312b100a601486ad001621bc007800b002a029c0fd83928053007c00a80a7005a005405380e709aa2fdc2ef801f0796003c01f801306b23504014821300622282016c501001e00b41ac800d001e0cec2ff85e90bee21645e480430e5100b607384d5035a2aa407384d5000e2fdc28b8509001e1b9c16d83370fa62fe41988686803f005405380e709aa00b40208a75003d01060168039802a029c07384d5000e1b9c2ef80dd17ee126c16e849f075e008c556402d802a029c280802d0896007a016c015014e039c26a8bf7005a2afc364827a805b005405380e709aa001c5fb85df001e003447485f7067600fc1ac83ab013e224a00ac4b3005a179c003803901e2003c00680f304362ac45b78af306420d645b883030d8e0c1c18488a1111e224c2d48771001617dc30b87b7113e005404a83bd17923314077816e807300b428b85090bce003c079821b15620c841ac86c7060e0c24450888f040216a422e800b0c32227a016c02d001e003402086e10d5a19a40eb402d801a00b4007403586960bac33c85b3138900b61ac8b6503da2164450834b0039003e00380a3005a003c01c81d301e6255401a40238426008c0034035800e028c42d86e7001a223422a8349097a2b04454806700ba0b7c127810b04fa08241788035064100e65b280fb08a9003e0168007014622942f380f302c2086c57981d3116e22a42728953111a0dac19086c7060e0c2410085a90b561da43b886170742123c3db850916de22bc1de8125198a12a42e183c3001e15dc2a98080805b001c05188a5022213540738c7503a61a042ef802d10b600fc12d80d30fca35041128213075a00c4446836b0072094c0288509009d0146452853d18f20b7422e88af0c06064c2cb404f875a001c05188a50dce036c0114039800e028c0888c750072074a01fc6270c3210b4364830706122e345388509093100e60038979006b1b0c593402d8bbe039c26a80eb1842086c6a686270c3210b44ac83070a121172012c10500470b6c22e401f80b6239a00ec5f7019d006606a818300e60732007c6d10e4d0026356800701460034004885d10de216c2ce875101660bcc007801910c20b341fe813b0d6a082405a400f8d5a1d4400686430b3a206c00782310072065c03d820902b62f8a00cc00710b602cc2668051001a190c280853d0ea21c3c42c8003060a219c2718b65000e216400188670dce216c05985d10b1a00343218751053a167442e8039032e01ec26086d117c60874301815b046e082422e83ad1349002635680070146003400e800914f6006400f8667068a04a4000844b1069007e003844b0221006653d83a70d5a009430b8019116e11540008d31097d002600e800d000e028c4d586ad0012007c016800f0cce0d1409480010119007e00689ab0d5a001c45b88a90222167400080ed001e0ffc00f83248013001c011834b06b2228444980090165008e003800d116e22a444684550b3a000403385f9069214ec1ff863704fa194c2e88233013604b200ec00d000e028c4d586ad003a29ec1fe8209004a185c01140258bca0092011c02301ae0aa2011c3fd041229ec00688b700021cac151828b039100762668007001a028c4d5801d088a0c140118979005b003441a88270bf202f2011c007001a22dc45481110b3a0004084823107fe007e39581c904121844151401d800e000c051800d003a00d41a580b7021a242c05d88e8803b001c001800d014626ac00e834b064e00344d585c70013019c2fc8008803b17442c680070dce028c00688b7115222bc2ce800100ce17e427183ff0ca6092c2db83b9046600ec13c400d8caa0032007c0e7037a14442668022801b001c4e8801d001a003c3aa80a6803b)) (q (ReplayFast.packedGroup 4 0x1684008836b199a1e2c344824903861a2c2b08d2100a1005e1ac80048023001c373800b099a095c20e8003036a0092002c01b0006001c00586810146004445280550009004600880030262002c26684448023006c001800b099a03b402a8059001a006c001800b00aa216417585df00220074009820900ee129c5e4807b00c90046005801b0006003c02a88a08007000c00580070dce133428880f3156e199412b81430716311c66687348007000c19380070016028c006801b0022229442d811108aa009c71088a90206019c1a4863f06d603dc015815080230d64001c011000e002c2ef86810146003400d8017114a216c088800500060c1420488af009222a4056806705e2138c1e180bb078e00ec2ab83eb00e618740444017803600340088017003e08244aa885905d6129c03b8bc900f600dc40f819902d9007e00584cd0bbe2f7c12b8bf717c2018200bc01b001a005c104801f111e217401a8822803f0c6407180070dce002c26685df083a06cc019848f0b1e1c3414a8c66802f03d407180168037002c26685df043606c400b80198612038c19040178016133400385df03f210745f085ad002b0eb407c4011801e20d4450800f0d02002c0038195001a028c45b802f10de06642ef821b15622f84025400f823e002e003800b001e) (q (ReplayFast.packedGroup 2 0xc258859d114a1b9c00584cd0012179c10d81b10002006460c872b01322cfc0e484c10926180c00a400586b2002c00780030012383400180070146199c005800f00062d840044003800e1b9c00584cd0bbe000c00681310036001422280170146216c0768257083a1a0400e803d0026034c6a08213044a) (ReplayFast.packedGroup 0 0x5800f00060024706800d001e001c0518005116e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272159 : (runProg 6 (evenMask 217) (s2272159,get4 s2272159 0) p2272159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h50 h58 h60 h64 h90 h93 h94 h95 h106 h114 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u29 := (R u93 Z1447 93)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272159 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3910,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z847 65),(R u101 Z1889 101),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z305 7),Z4009,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R u121 Z2106 121),Z2859⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4130,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1233,Z2329,(R u121 Z3039 121)⟩,⟨(R Z699 u94 94),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2483,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 (R u26 Z882 26) 50),(R u37 Z1913 37),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z337 7),Z4048,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1123 u94 94),(R Z2191 u171 171),Z2899⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2359,Z3198⟩,⟨(R u95 (R u71 Z745 71) 95),Z1712,(R u50 Z2551 50),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u101 (R u71 Z1988 71) 101),Z2793⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1182,Z2228,(R u57 Z2924 57)⟩,⟨Z580,(R u95 Z1386 95),Z2394,(R Z3258 u125 125)⟩,⟨Z773,(R Z1791 u3 3),Z2641,Z3670⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z969,Z2051,Z2824⟩,⟨⟨(R u42 Z447 42),Z4106,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1210,Z2256,(R (R u121 Z2945 121) u125 125)⟩,⟨(R (R Z625 u5 5) u29 29),(R u95 Z1584 95),Z2437,Z3318⟩,⟨Z797,Z1858,(R u50 Z2659 50),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R u101 Z1895 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),Z4015,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1056,(R u42 Z2124 42),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2336 42),(R u57 Z3110 57)⟩,⟨(R Z704 u94 94),(R u95 Z1639 95),Z2487,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u101 Z1935 101),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z342 7),Z4067,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),Z2201,Z2903⟩,⟨Z535,Z1355,Z2371,(R (R Z3207 u94 94) u125 125)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u42 Z1727 42),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z156,Z3970,Z156,Z156⟩,(R Z943 u3 3),Z2011,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z401 1),Z4089,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1191,(R u60 Z2233 60),(R u57 Z2928 57)⟩,⟨Z587,Z1428,Z2408,Z3298⟩,⟨Z777,Z1817,Z2645,Z3696⟩⟩,⟨⟨⟨Z284,Z3992,Z284,Z284⟩,Z982,Z2055,Z2833⟩,⟨⟨(R u26 Z454 26),Z4112,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1217,(R (R Z2273 u106 106) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u93 Z635 93),(R u95 Z1589 95),(R (R Z2456 u64 64) u176 176),Z3322⟩,⟨Z801,Z1867,(R u50 Z2663 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z871 50),(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u42 Z2135 42),Z2886⟩,⟨⟨Z509,Z4149,Z509,Z509⟩,(R u121 Z1276 121),(R u42 Z2342 42),(R Z3129 u29 29)⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1666 1) 37),(R u57 (R u50 Z2497 50) 57),Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z916 u90 90) u114 114),(R u101 Z1940 101),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2220,Z2909⟩,⟨Z546,(R (R Z1365 u28 28) u155 155),(R Z2380 u106 106),Z3225⟩,⟨Z762,Z1751,Z2607,Z3644⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3976,(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,Z2028,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z421 65),Z4095,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1197,(R u60 (R u42 Z2237 42) 60),(R u121 Z2933 121)⟩,⟨Z593,(R (R Z1444 u90 90) u124 124),Z2414,Z3305⟩,⟨Z785,(R Z1839 u164 164),(R u60 (R u50 Z2649 50) 60),Z3746⟩⟩,⟨⟨⟨Z289,Z3998,Z289,Z289⟩,(R (R Z996 u28 28) u148 148),Z2059,Z2839⟩,⟨⟨(R u42 Z458 42),Z4118,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1222,(R u37 Z2290 37),(R u57 Z3011 57)⟩,⟨Z652,(R u95 (R u93 Z1594 93) 95),Z2462,Z3327⟩,⟨Z805,(R u37 Z1873 37),(R u60 Z2667 60),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z878 26),(R u37 Z1907 37),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2891⟩,⟨⟨(R Z517 u3 3),Z4160,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u26 Z1296 26),(R u42 Z2348 42),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R u37 (R u7 Z1962 7) 37),Z2777⟩,⟨⟨(R u71 Z366 71),Z4078,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u42 Z2224 42),(R u57 Z2920 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R u95 Z1374 95),Z2385,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z769,Z1765,(R Z2618 u179 179),Z3661⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,Z961,Z2034,Z2811⟩,⟨⟨Z440,Z4101,Z440,Z440⟩,Z1202,Z2241,(R u121 Z2938 121)⟩,⟨Z597,(R u95 (R u93 Z1580 93) 95),Z2430,(R Z3312 u124 124)⟩,⟨Z791,(R Z1843 u164 164),Z2654,Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4004,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,(R u57 (R u42 Z2070 42) 57),Z2850⟩,⟨⟨Z477,Z4124,Z477,Z477⟩,Z1226,(R u101 Z2311 101),(R u57 Z3015 57)⟩,⟨Z685,(R u95 Z1604 95),Z2472,Z3353⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2692,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u101 Z1890 101),Z2700⟩,⟨⟨(R u7 Z306 7),Z4010,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1051 93),(R u121 Z2109 121),Z2862⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,Z1235,(R u42 Z2330 42),(R u121 Z3040 121)⟩,⟨(R Z701 u94 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2484,Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z883 50),(R u101 Z1932 101),Z2762⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),(R Z2193 u171 171),Z2900⟩,⟨Z526,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2365,Z3201⟩,⟨(R u71 Z746 71),(R u42 Z1723 42),(R u50 Z2557 50),Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u101 (R u71 Z1997 71) 101),Z2794⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,Z1183,(R u60 Z2229 60),(R u57 Z2925 57)⟩,⟨Z581,Z1391,Z2401,Z3292⟩,⟨Z774,Z1799,Z2642,Z3689⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z970,Z2052,Z2829⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4107,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1212,Z2258,(R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124)⟩,⟨Z626,(R u95 Z1585 95),Z2439,Z3319⟩,⟨Z798,Z1864,(R u50 Z2660 50),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4016,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1058 93),(R u42 Z2126 42),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,(R u57 Z1250 57),Z2339,(R u57 Z3111 57)⟩,⟨(R u7 Z710 7),(R u95 Z1641 95),Z2488,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z912 u90 90) u114 114),(R u101 Z1936 101),Z2767⟩,⟨⟨(R u7 Z343 7),Z4068,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,Z2217,Z2906⟩,⟨Z538,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2375,(R (R Z3208 u94 94) u125 125)⟩,⟨Z758,(R u50 Z1728 50),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3548⟩⟩,⟨⟨⟨Z157,Z3972,Z157,Z157⟩,Z945,Z2022,(R Z2801 u114 114)⟩,⟨⟨(R Z410 u137 137),Z4090,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1193,(R u42 Z2234 42),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z588,Z1437,Z2409,Z3299⟩,⟨Z778,Z1818,Z2646,Z3742⟩⟩,⟨⟨⟨Z285,Z3994,Z285,Z285⟩,(R (R Z992 u28 28) u148 148),Z2056,Z2834⟩,⟨⟨(R u42 Z455 42),Z4113,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1219,Z2276,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u93 Z637 93),(R u95 (R u93 Z1590 93) 95),(R (R Z2458 u64 64) u176 176),Z3323⟩,⟨Z802,Z1868,(R u60 Z2664 60),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 (R u26 Z873 26) 50),(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2887⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,(R u121 Z1277 121),Z2343,Z3158⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 Z1941 101),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z363 71),Z4074,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2221,Z2910⟩,⟨Z551,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2381 u106 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z764,(R (R Z1759 u106 106) u114 114),Z2613,Z3645⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3978,(R Z163 u3 3),(R Z163 u3 3)⟩,Z952,Z2029,Z2806⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1199,(R u42 Z2238 42),(R u121 Z2934 121)⟩,⟨Z594,(R u95 (R u93 Z1485 93) 95),Z2415,Z3306⟩,⟨Z787,(R Z1840 u164 164),(R u50 Z2650 50),Z3752⟩⟩,⟨⟨⟨Z290,Z4000,Z290,Z290⟩,Z1004,Z2060,Z2841⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4119,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1223,(R Z2299 u173 173),(R u57 Z3012 57)⟩,⟨Z665,(R u95 (R u93 Z1595 93) 95),Z2463,Z3328⟩,⟨Z811,(R u37 Z1874 37),Z2679,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 (R u26 Z879 26) 50),(R u37 Z1908 37),Z2755⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1115,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2894⟩,⟨⟨(R Z519 u3 3),Z4161,(R Z519 u3 3),(R Z519 u3 3)⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2349,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R u37 (R u7 Z1971 7) 37),Z2781⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u42 Z2225 42),(R u57 Z2921 57)⟩,⟨Z575,(R u95 Z1378 95),Z2388,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z770,Z1773,Z2633,Z3663⟩⟩,⟨⟨⟨Z181,Z3984,Z181,Z181⟩,Z964,Z2035,Z2813⟩,⟨⟨(R u26 Z443 26),Z4102,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1203,(R u60 Z2242 60),(R u121 Z2942 121)⟩,⟨Z598,(R u95 (R u93 Z1581 93) 95),Z2432,(R Z3313 u124 124)⟩,⟨Z794,(R Z1844 u164 164),(R u60 Z2655 60),Z3757⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1020,(R u57 (R u42 Z2074 42) 57),Z2856⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4125,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1227,(R u101 Z2313 101),(R u121 Z3036 121)⟩,⟨Z687,Z1606,Z2473,Z3359⟩,⟨(R Z833 u145 145),(R u37 Z1883 37),(R (R Z2694 u114 114) u124 124),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z853 65),(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z314 7),Z4012,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1053,(R Z2112 u106 106),Z2863⟩,⟨⟨Z494,Z4140,Z494,Z494⟩,(R u57 (R u26 Z1239 26) 57),Z2332,(R u121 Z3041 121)⟩,⟨(R Z702 u94 94),(R u95 Z1637 95),Z2485,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 (R u26 Z884 26) 50),(R u101 Z1933 101),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z340 7),Z4065,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R Z2194 u171 171),Z2901⟩,⟨Z529,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2369,(R Z3205 u125 125)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u50 Z1724 50),(R u50 Z2560 50),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z938 u3 3),(R u101 (R u71 Z1999 71) 101),Z2795⟩,⟨⟨(R u1 Z389 1),Z4087,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,Z2230,(R u57 Z2926 57)⟩,⟨Z584,Z1425,Z2404,Z3293⟩,⟨Z775,Z1813,Z2643,Z3690⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,Z971,Z2053,Z2830⟩,⟨⟨(R u26 Z452 26),Z4109,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1213,Z2267,Z2999⟩,⟨(R u93 Z628 93),(R u95 Z1586 95),Z2444,Z3320⟩,⟨Z799,Z1865,(R u60 (R u50 Z2661 50) 60),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z868 50),(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1064 93),(R u42 Z2130 42),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R u57 Z1251 57),(R u42 Z2340 42),(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),(R Z1658 u94 94),(R u57 (R u50 Z2490 50) 57),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z914 u90 90) u114 114),(R u101 Z1937 101),Z2768⟩,⟨⟨(R u7 Z344 7),Z4069,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2218,Z2907⟩,⟨Z540,(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z2376 u106 106),(R (R Z3209 u94 94) u125 125)⟩,⟨Z759,(R u50 (R u42 Z1729 42) 50),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨Z160,Z3973,Z160,Z160⟩,Z947,Z2025,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z415 65),Z4093,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R u60 (R u42 Z2235 42) 60),(R u121 Z2930 121)⟩,⟨Z591,(R (R Z1442 u90 90) u124 124),Z2411,Z3300⟩,⟨Z779,Z1819,Z2647,Z3743⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,(R (R Z994 u28 28) u148 148),Z2057,Z2836⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4116,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1220,(R u37 Z2278 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u93 Z644 93),(R u95 (R u93 Z1591 93) 95),(R (R Z2460 u64 64) u176 176),Z3324⟩,⟨Z803,Z1869,(R u60 Z2665 60),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z875 26),Z1905,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2888⟩,⟨⟨(R Z514 u3 3),Z4152,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u121 (R u93 Z1279 93) 121),(R u42 Z2346 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z728 u31 31) u143 143),(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1957,(R u50 Z2772 50)⟩,⟨⟨(R u71 Z364 71),Z4075,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2222,Z2911⟩,⟨(R (R Z569 u28 28) u140 140),(R u95 Z1372 95),Z2382,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z765,(R (R Z1762 u106 106) u114 114),(R Z2615 u179 179),Z3647⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3979,(R Z164 u3 3),(R Z164 u3 3)⟩,Z954,Z2031,Z2807⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,(R u60 (R u42 Z2239 42) 60),(R u121 Z2936 121)⟩,⟨Z595,(R u95 (R u93 Z1487 93) 95),Z2418,Z3310⟩,⟨Z788,(R Z1841 u164 164),(R u50 Z2651 50),Z3753⟩⟩,⟨⟨⟨Z291,Z4002,Z291,Z291⟩,Z1017,Z2064,Z2843⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4122,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1224,(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨(R (R Z673 u30 30) u142 142),(R u95 Z1597 95),Z2468,Z3351⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),Z2680,Z3870⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u50 Z880 50),(R u37 Z1910 37),Z2757⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4045,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1118,Z2170,Z2897⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2353,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),(R Z2537 u114 114),Z3475⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z926,(R u37 (R u7 Z1973 7) 37),Z2783⟩,⟨⟨(R u71 Z369 71),Z4080,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u60 (R u42 Z2226 42) 60),(R u57 Z2922 57)⟩,⟨Z576,(R u95 Z1384 95),Z2389,(R u95 Z3246 95)⟩,⟨Z771,(R Z1787 u3 3),Z2638,Z3665⟩⟩,⟨⟨⟨Z182,Z3985,Z182,Z182⟩,Z966,Z2049,Z2815⟩,⟨⟨(R u42 Z444 42),Z4103,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1205,(R u60 Z2243 60),(R u121 Z2943 121)⟩,⟨Z599,(R u95 (R u93 Z1582 93) 95),Z2434,(R Z3315 u124 124)⟩,⟨Z795,Z1852,(R u60 Z2656 60),Z3813⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1021,(R u57 Z2076 57),Z2857⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4128,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1228,(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨Z693,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2476,Z3382⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R (R Z2695 u114 114) u124 124),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3916,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z859,(R u101 Z1892 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),Z4013,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1054 93),(R u42 Z2122 42),Z2869⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,(R u57 (R u26 Z1244 26) 57),(R u42 Z2335 42),(R u57 Z3106 57)⟩,⟨(R Z703 u94 94),(R u95 Z1638 95),Z2486,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,(R u101 Z1934 101),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R Z2195 u171 171),Z2902⟩,⟨Z531,Z1341,Z2370,(R (R Z3206 u94 94) u125 125)⟩,⟨(R u71 Z749 71),(R u50 (R u42 Z1726 42) 50),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,(R Z940 u3 3),(R u101 (R u71 Z2000 71) 101),Z2799⟩,⟨⟨(R u1 Z396 1),Z4088,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1187,(R u60 Z2231 60),(R u57 Z2927 57)⟩,⟨Z586,Z1426,Z2406,Z3294⟩,⟨Z776,Z1814,Z2644,Z3692⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,Z973,Z2054,Z2832⟩,⟨⟨(R u42 Z453 42),Z4110,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1215,(R (R Z2270 u106 106) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u93 Z631 93),(R u95 Z1588 95),Z2450,Z3321⟩,⟨Z800,Z1866,(R u60 (R u50 Z2662 50) 60),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z869 26),(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1067 93),(R u42 Z2132 42),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R u121 (R u93 Z1274 93) 121),(R u42 Z2341 42),(R u57 Z3117 57)⟩,⟨(R u7 Z716 7),Z1659,(R u57 (R u50 Z2493 50) 57),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z915 u90 90) u114 114),(R u101 Z1939 101),Z2769⟩,⟨⟨(R u71 Z361 71),Z4071,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2219,Z2908⟩,⟨Z545,(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z2378 u106 106),Z3211⟩,⟨Z761,(R u50 (R u42 Z1732 42) 50),Z2594,Z3613⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z948,Z2026,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z418 65),Z4094,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1196,(R u42 Z2236 42),(R u121 Z2932 121)⟩,⟨Z592,(R (R Z1443 u90 90) u124 124),Z2412,Z3304⟩,⟨Z780,Z1831,(R u50 Z2648 50),Z3745⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,(R (R Z995 u28 28) u148 148),Z2058,Z2837⟩,⟨⟨(R u26 Z457 26),Z4117,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1221,(R u37 Z2284 37),(R u57 Z3010 57)⟩,⟨(R Z647 u69 69),(R u95 (R u93 Z1592 93) 95),(R (R Z2461 u64 64) u176 176),Z3325⟩,⟨Z804,Z1870,Z2666,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z877 50),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 Z330 71),Z4040,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2889⟩,⟨⟨(R Z515 u3 3),Z4158,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u121 (R u93 Z1280 93) 121),(R u42 Z2347 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1958,Z2773⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),Z2223,(R u57 Z2919 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R u95 Z1373 95),Z2383,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z768,(R (R Z1763 u106 106) u114 114),(R Z2616 u179 179),Z3651⟩⟩,⟨⟨⟨Z178,Z3980,Z178,Z178⟩,Z958,Z2033,Z2808⟩,⟨⟨Z436,Z4100,Z436,Z436⟩,Z1201,(R u60 Z2240 60),(R u121 Z2937 121)⟩,⟨Z596,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2420,(R Z3311 u124 124)⟩,⟨Z790,(R Z1842 u164 164),(R u60 Z2652 60),Z3754⟩⟩,⟨⟨⟨Z293,Z4003,Z293,Z293⟩,Z1018,(R u57 (R u42 Z2067 42) 57),Z2845⟩,⟨⟨Z467,Z4123,Z467,Z467⟩,Z1225,(R u101 Z2307 101),(R u57 Z3014 57)⟩,⟨Z683,(R u95 Z1598 95),Z2469,Z3352⟩,⟨(R u1 Z819 1),(R u37 Z1879 37),Z2683,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z881 26),(R u37 Z1911 37),(R u50 Z2758 50)⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,Z1121,Z2188,Z2898⟩,⟨⟨Z523,Z4164,Z523,Z523⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2358,Z3196⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),(R u50 Z2548 50),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u95 (R u71 Z1175 71) 95),(R u42 Z2227 42),(R u57 Z2923 57)⟩,⟨Z579,(R u95 Z1385 95),Z2392,(R u95 Z3257 95)⟩,⟨Z772,(R Z1788 u3 3),Z2639,Z3666⟩⟩,⟨⟨⟨Z183,Z3986,Z183,Z183⟩,Z968,Z2050,Z2817⟩,⟨⟨(R u26 Z446 26),Z4104,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1209,Z2254,(R u121 Z2944 121)⟩,⟨(R (R Z623 u5 5) u29 29),(R u95 (R u93 Z1583 93) 95),Z2435,Z3317⟩,⟨Z796,Z1856,(R u60 (R u50 Z2658 50) 60),Z3816⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4007,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,(R u121 Z2102 121),Z2858⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4129,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1229,(R Z2325 u125 125),(R u121 Z3038 121)⟩,⟨Z696,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2482,Z3384⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),(R (R Z2697 u114 114) u124 124),Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272159 ok2272159)
