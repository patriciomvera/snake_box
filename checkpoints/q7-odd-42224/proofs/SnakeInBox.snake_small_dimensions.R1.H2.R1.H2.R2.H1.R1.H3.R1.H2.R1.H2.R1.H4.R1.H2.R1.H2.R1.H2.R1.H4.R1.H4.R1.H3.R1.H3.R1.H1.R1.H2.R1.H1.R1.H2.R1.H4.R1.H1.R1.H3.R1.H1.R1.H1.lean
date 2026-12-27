import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109964048269376) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 1679555) (lf 508966138500743216)) (node (lf 95118293082253) (lf 468400752277356552) (lf 1761367) (lf 140754603065566)) (node (lf 86321931657349) (lf 132504104607889) (lf 140202833862815) (lf 3244351)) (node (lf 7969822190145161560200) (lf 141300197695649) (lf 7584161865) (lf 12080873500))) (node (node (node (lf 2483101701) (lf 16107724912) (lf 2483101701) (lf 2483101701)) (lf 3422871587) (lf 14832738501) (lf 9445818463007429755056)) (node (lf 1302673) (lf 1433763) (lf 119311441764553) (lf 3285391)) (node (lf 47830836387863) (lf 279253416822489110) (lf 141302345441489) (lf 3293521)) (node (lf 10805813389) (lf 5704818693) (lf 131957033337000) (lf 105564391079976))) (node (node (node (lf 7231862348606289805445) (lf 15435874383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 53331750395977) (lf 974935)) (node (lf 9731940489) (lf 7449600047) (lf 1810651) (lf 3293455)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 7315677221) (lf 1409159)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 131957302051020) (lf 1409103))) (node (node (node (lf 84122371432581) (lf 131956428636256) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 132506252353681) (lf 999484)) (node (lf 1220629) (lf 11216124835161333678096) (lf 69825498701915) (lf 3309861)) (node (lf 88520954929289) (lf 69823216672815) (lf 130857454854342) (lf 11543969816)) (node (lf 53330676293661) (lf 128107668906181) (lf 140203907735787) (lf 15033860192)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 1925327) (lf 132507192107185)) (node (lf 112710479093893) (lf 97318121824393) (lf 531476438915366934) (lf 141304358772929)) (node (lf 117108257235077) (lf 8855301943827363070096) (lf 53332689952801) (lf 3211591)) (node (lf 1302675) (lf 140750441808032) (lf 7047028777) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 116561655005256) (lf 2483200005) (lf 2483200005)) (lf 1351843) (lf 15906480269) (lf 974899)) (node (lf 1433735) (lf 11879686309) (lf 119311441666201) (lf 3178761)) (node (lf 10256632915856673923090) (lf 531458844581478422) (lf 8302034753247350751392) (lf 3318163)) (node (lf 14832345229) (lf 117111478853765) (lf 549499634927362146) (lf 13892911144))) (node (node (node (lf 1630343) (lf 17046683727) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 53331750363153) (lf 8523800631)) (node (lf 14026940553) (lf 1958063) (lf 121510733455517) (lf 3227925)) (node (lf 18143619768341) (lf 106115288604825) (lf 59380608024612) (lf 1597575)) (node (lf 1318945) (lf 44535120453701) (lf 62129856929895) (lf 15033794656))) (node (node (node (lf 110511187370117) (lf 139654083887216) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 6107603027) (lf 69827243663455)) (node (lf 15944596496389) (lf 106114751783081) (lf 69825498701855) (lf 3178801)) (node (lf 119309428007063) (lf 11732696719070564040734) (lf 1071984270166769830) (lf 13087473688)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 140203773485287) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 1053962173398220994) (lf 141303419347177)) (node (lf 253969) (lf 8560081976655523119240) (lf 122609976533143) (lf 141304291655872)) (node (lf 117110136348821) (lf 12416622757) (lf 6510215200) (lf 3195211)) (node (lf 1286173) (lf 1630403) (lf 7047028777) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 2751766533) (lf 647239) (lf 811091)) (node (lf 927837191354318982) (lf 15906218125) (lf 123709622395033) (lf 3326217)) (node (lf 100615582834835) (lf 12349530262) (lf 9445746396616225063072) (lf 3309935)) (node (lf 4228128799) (lf 954873085387358340) (lf 1941613) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 126458065109076) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 123709085556937) (lf 1040507)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 121510330736797) (lf 3277079)) (node (lf 17593863946260) (lf 864792845361676440) (lf 61029942616135) (lf 14228185172)) (node (lf 35736342749209) (lf 468414498119122952) (lf 69826572574767) (lf 12215287862))) (node (node (lf 110512261177481) (lf 8486322024707295297670) (lf 1744981) (lf 572024230805094462)) (node (lf 10182728842672787832836) (lf 97318390276241) (lf 105784551419033653416149022) (lf 3277107)) (node (lf 119307817394313) (lf 35738356162593) (lf 860263) (lf 116558433779736)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 62129856946257) (lf 13893025846)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 8265006124671624741008) (lf 7315497029) (lf 9445818464107210014896)) (node (lf 647199) (lf 11745468579) (lf 118761685827734) (lf 3195139)) (node (lf 17044108140563) (lf 34638307680295) (lf 123710025113761) (lf 3342667)) (node (lf 32987496554516) (lf 5704851525) (lf 132506789159081) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 1695943) (lf 1745077)) (node (lf 5435957257) (lf 4228259887) (lf 1794139) (lf 3162383)) (node (lf 118209782161559) (lf 101717107974313) (lf 7181492323) (lf 3219847)) (node (lf 6375858207) (lf 1468220762757857351) (lf 7584194637) (lf 12215222326))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109418018) (lf 132505178579089) (lf 8523833435)) (node (lf 369322658711633939) (lf 62125695639569) (lf 995415378645057692) (lf 3244321)) (node (lf 88520954929301) (lf 35738356211743) (lf 4353927054535982596134) (lf 16107233392)) (node (lf 35736342732825) (lf 128107668906183) (lf 110620845065368920025317422) (lf 1474639))) (node (node (lf 1155085) (lf 26940786647049) (lf 46734747664404) (lf 141304358887647)) (node (lf 117108257235091) (lf 132503030833297) (lf 123710025195735) (lf 3277117)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 7047274569) (lf 131951596797976)) (node (lf 123705863954585) (lf 745551) (lf 508967238281003088) (lf 126456051843126))))) (node (node (node (node (node (lf 286725) (lf 12885549120) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 1794253) (lf 132507192107241)) (node (lf 112710479126669) (lf 97318121824421) (lf 47834326425623) (lf 17114710238)) (node (lf 99516339658901) (lf 7084346957107568115856) (lf 140202699612375) (lf 3277119)) (node (lf 1302685) (lf 106115221553312) (lf 7584161833) (lf 100066027552796))) (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (lf 6644097059) (lf 15906480325) (lf 1007735)) (node (lf 1433745) (lf 1925295) (lf 119311441764505) (lf 3293443)) (node (lf 47832447000599) (lf 531458844581576742) (lf 141302345441441) (lf 3342673)) (node (lf 14832378013) (lf 11953868503918762827780) (lf 1925227) (lf 13087604776))) (node (node (node (lf 1122439) (lf 15436734566) (lf 1122439) (lf 1122439)) (lf 774711505958748292) (lf 62128917192781) (lf 974903)) (node (lf 10805715085) (lf 1450159) (lf 1827035) (lf 3326223)) (node (lf 7895918115861830975622) (lf 106115288703145) (lf 6644342821) (lf 1474695)) (node (lf 1302679) (lf 8486430125394151096454) (lf 131957302050988) (lf 1695916))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 8265082710607389065360) (lf 8188166204)) (node (lf 15944596496403) (lf 97318524526761) (lf 53332690034719) (lf 3326245)) (node (lf 101715631349911) (lf 69823216672799) (lf 130857454854310) (lf 12080840728)) (node (lf 35736342700049) (lf 119310502109321) (lf 140203907735783) (lf 15436513382)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 1794243) (lf 141303419363561)) (node (lf 112711552835717) (lf 97318121808009) (lf 531472590289027094) (lf 141303419248833)) (node (lf 117110136316053) (lf 3691405347) (lf 6510329936) (lf 3227975)) (node (lf 1794207) (lf 1153027619828400288) (lf 7584161865) (lf 10469629980))) (node (node (node (lf 4630683653) (lf 117661166649416) (lf 4630683653) (lf 4630683653)) (lf 1368227) (lf 8707854109071898083468) (lf 1007715)) (node (lf 1433759) (lf 11879686285) (lf 123709622493385) (lf 3211529)) (node (lf 10256777031044749778962) (lf 4353710854812276670486) (lf 9445746397716005191840) (lf 3211631)) (node (lf 990879889489035404) (lf 117111747289221) (lf 16040960235) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 17047347326) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 62128917192721) (lf 7986798679)) (node (lf 11879587985) (lf 16040452263) (lf 123709890928845) (lf 3277077)) (node (lf 13745439023113) (lf 864792845495992488) (lf 57181181870116) (lf 13422878792)) (node (lf 18144022470681) (lf 57729259986953) (lf 69826572574827) (lf 15436447846))) (node (node (lf 110512261111941) (lf 6715398561535624495238) (lf 5704933395) (lf 69827243663423)) (node (lf 46731190542357) (lf 132503030849705) (lf 69825364451415) (lf 3211569)) (node (lf 88520954912905) (lf 1581121) (lf 130857387475110) (lf 109961363914776)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 8264866511433774596240) (lf 1679437) (lf 132507057856689)) (node (lf 385041) (lf 8560118005452542083208) (lf 122060287959238) (lf 141303352131776)) (node (lf 117110136283269) (lf 12416622741) (lf 141302345490653) (lf 3244363)) (node (lf 33537319477269) (lf 1613893) (lf 132506789404873) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 1315073083908046852) (lf 778319) (lf 811059)) (node (lf 1187857) (lf 1062946280693858444) (lf 1008925627905638600) (lf 3178765)) (node (lf 118207768879251) (lf 101167352037526) (lf 843875) (lf 3342703)) (node (lf 6375612447) (lf 954875284410613892) (lf 7584194667) (lf 131952670539816))) (node (node (node (lf 22541666230281) (lf 131955623329876) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 114912724066449) (lf 1007723)) (node (lf 1204243) (lf 62126769446959) (lf 1008927827197329612) (lf 3326231)) (node (lf 13745371906056) (lf 4362575901) (lf 61029808365639) (lf 14362402902)) (node (lf 53328528793625) (lf 468418346611163144) (lf 69826438324327) (lf 12886376512))) (node (node (lf 110512261243017) (lf 1384489) (lf 46734814781461) (lf 572024230804963390)) (node (lf 10182981046450943836164) (lf 132503030833321) (lf 105785658228184424664121374) (lf 3178813)) (node (lf 119309428072601) (lf 35738221944865) (lf 7047274569) (lf 117657945423896)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 62129856946225) (lf 116560447045686)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671490523280) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 647215) (lf 1433773) (lf 999917878962077846) (lf 3227907)) (node (lf 30238247673875) (lf 34638307680279) (lf 141302345490593) (lf 3178833)) (node (lf 32987496554508) (lf 46734143692805) (lf 131957033582792) (lf 11544100904))) (node (node (node (lf 11074183301) (lf 14362992726) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 1827023) (lf 1736884)) (node (lf 3288604689) (lf 7449485359) (lf 6376087635) (lf 3211535)) (node (lf 100615985488019) (lf 101717107974297) (lf 6913024035) (lf 10201653272)) (node (lf 423372451981025302) (lf 1468229558850879559) (lf 893005) (lf 12886310976))) (node (node (node (lf 9740061028098951421956) (lf 131955757547606) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 100616656707747) (lf 132506252353737) (lf 8255283261)) (node (lf 10134659219) (lf 62126769446929) (lf 1008927826794610844) (lf 3277089)) (node (lf 84122774184073) (lf 69823350956087) (lf 4353900032388126785574) (lf 17046757502)) (node (lf 53328528777241) (lf 119310502125705) (lf 110621361578709332567638062) (lf 1695924))) (node (node (lf 1207006482650996740) (lf 468400752277372964) (lf 5704810516) (lf 140754603065566)) (node (lf 99516339626131) (lf 106114751733905) (lf 140202833862875) (lf 3309885)) (node (lf 7969822190145161576596) (lf 35738154827808) (lf 7047274537) (lf 139648178307096)) (node (lf 123708011454623) (lf 876623) (lf 508967238281003056) (lf 131953610063926))))) (node (node (node (node (node (lf 286739) (lf 13893107776) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 1925325) (lf 141303419363565)) (node (lf 112711552868493) (lf 92919941079177) (lf 52232641372183) (lf 141304358904033)) (node (lf 117108525703317) (lf 8855301943827497320616) (lf 9371954918371161129118) (lf 3350935)) (node (lf 1286291) (lf 140750441873584) (lf 860233) (lf 105563585773596))) (node (node (node (lf 1409392645) (lf 13422420040) (lf 1409392645) (lf 1409392645)) (lf 441380253823434787) (lf 13758931085) (lf 974947)) (node (lf 1695889) (lf 1925283) (lf 123709622509769) (lf 3326211)) (node (lf 47832446984211) (lf 531458844581576726) (lf 141302345375905) (lf 3211615)) (node (lf 10537312397) (lf 117111747322053) (lf 7449976939) (lf 109962437656616))) (node (node (node (lf 1237127) (lf 16107044943) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 53331750395921) (lf 8523800679)) (node (lf 10805715081) (lf 11879702695) (lf 123709890978005) (lf 3178773)) (node (lf 7896026205551422750854) (lf 106115288703129) (lf 7315431461) (lf 12214919222)) (node (lf 1826975) (lf 8486466157489704943750) (lf 131957301805228) (lf 14228488276))) (node (node (node (lf 110510650499205) (lf 131956831289446) (lf 110510650499205) (lf 110510650499205)) (lf 100617059360931) (lf 8855446076609906966672) (lf 884796)) (node (lf 46730922074131) (lf 106114751783085) (lf 69825498701911) (lf 3211559)) (node (lf 119307817394327) (lf 11732417495893667069982) (lf 1071984270166769830) (lf 100065759117336)) (node (lf 53328528744465) (lf 128107668971721) (lf 132507192058031) (lf 16107602032)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 1925315) (lf 141303419363537)) (node (lf 112711552966797) (lf 6789194545579406164104) (lf 531476438915268630) (lf 141304291786976)) (node (lf 99516339626117) (lf 3691405331) (lf 6510329888) (lf 3342663)) (node (lf 1794195) (lf 1153027619828400288) (lf 7584161833) (lf 13892812828))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 1695823) (lf 1007699)) (node (lf 1695903) (lf 15906250925) (lf 123709622493337) (lf 3227913)) (node (lf 10256777044239291965458) (lf 101167352037526) (lf 9445746397716005126304) (lf 3244399)) (node (lf 1302559) (lf 954875284611965122) (lf 1941739) (lf 117659019165736))) (node (node (node (lf 22541666164741) (lf 117661971955796) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 101553310987325458780586000) (lf 7986798647)) (node (lf 14027071633) (lf 1450033) (lf 123709890928797) (lf 3211543)) (node (lf 18143619768329) (lf 833265998702641304) (lf 59380607778852) (lf 1105999)) (node (lf 35736342749213) (lf 44535120437257) (lf 69826572574823) (lf 16107536496))) (node (node (lf 92919001391241) (lf 8486285992611741450374) (lf 6107619411) (lf 69826438225983)) (node (lf 46730922074117) (lf 132504104607919) (lf 69825364451359) (lf 3309873)) (node (lf 119307280490633) (lf 35738356260913) (lf 1908841) (lf 10201194520)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 109963377180726)))) (node (node (node (node (lf 1335443) (lf 1597519) (lf 1335443) (lf 1335443)) (lf 8265006124671624773784) (lf 5436448837) (lf 141303419314353)) (node (lf 647185) (lf 8560118009301034123400) (lf 999917878962077846) (lf 3162371)) (node (lf 7822122132367603810436) (lf 101167217803412) (lf 123710025212065) (lf 3260747)) (node (lf 270233571774595084) (lf 46734412161093) (lf 132506789404841) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 14227767375) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 909391) (lf 679987)) (node (lf 2214731785) (lf 1433647) (lf 1008925627905638552) (lf 3195149)) (node (lf 100615985504407) (lf 12282282134) (lf 876643) (lf 3252619)) (node (lf 4228112407) (lf 1630279) (lf 893035) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 139652204838996) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 132506252353741) (lf 1007707)) (node (lf 1543675923) (lf 35737416572945) (lf 1008927827197329564) (lf 3178785)) (node (lf 17593863946248) (lf 173727132655644) (lf 61029808136231) (lf 15033491552)) (node (lf 53330676293663) (lf 468418346611146760) (lf 69826438324271) (lf 1597620))) (node (node (lf 7379382255801213173892) (lf 22542605918217) (lf 5704925252) (lf 572024230268092478)) (node (lf 86321931657363) (lf 106114751766673) (lf 105785658228184424395685918) (lf 3195197)) (node (lf 119309428007049) (lf 35738289143856) (lf 7047274537) (lf 123155503644696)) (node (lf 123705863954589) (lf 647245) (lf 62129856716849) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 14832771277) (lf 9445818464107209818288)) (node (lf 1216014783430770704) (lf 1417379) (lf 122060220711062) (lf 3252619)) (node (lf 47830433718291) (lf 30239992635415) (lf 141302345474265) (lf 3211601)) (node (lf 270233571774595084) (lf 4899512325) (lf 131957033582760) (lf 12080971816))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 1958095) (lf 1040503)) (node (lf 5436088337) (lf 4228243495) (lf 67076518273106) (lf 3244303)) (node (lf 118209782145171) (lf 106115288719529) (lf 7181459491) (lf 10470088732)) (node (lf 1319071) (lf 1468229559387799623) (lf 132507057873069) (lf 1597612))) (node (node (node (lf 9740205143287027277828) (lf 139652339056726) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127004935774371) (lf 123709085524113) (lf 999532)) (node (lf 1220755) (lf 11215908654132681310224) (lf 1826911) (lf 3293473)) (node (lf 101715094462613) (lf 69823350956079) (lf 4353927054535982366758) (lf 85772107743256)) (node (lf 35736342732817) (lf 128106595147913) (lf 110621361574202983892762670) (lf 14228553812))) (node (node (lf 86321394720901) (lf 468396903785332744) (lf 14832804037) (lf 17181958382)) (node (lf 117108525670547) (lf 132504104607913) (lf 140202833862871) (lf 3326269)) (node (lf 7969822186296669536392) (lf 106115288670369) (lf 57731273269289) (lf 92369446043676)) (node (lf 88521223381137) (lf 1486246157188972620) (lf 508967238280806448) (lf 139650191573046))))) (node (node (node (node (node (lf 141839281831940) (lf 116561118134336) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454621) (lf 1794255) (lf 132507192107217)) (node (lf 95118293049477) (lf 128104447402149) (lf 531476438915366982) (lf 141304358904001)) (node (lf 99516071190661) (lf 8855234388183685070992) (lf 1843297) (lf 3227973)) (node (lf 1794205) (lf 140750441873568) (lf 860201) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 13893173320) (lf 4630618117) (lf 4630618117)) (lf 11208532131) (lf 15906611405) (lf 974931)) (node (lf 1302663) (lf 128654538801314) (lf 123709622509721) (lf 3350935)) (node (lf 47832447049751) (lf 531454995955236886) (lf 9445746397716005191888) (lf 3277151)) (node (lf 14832345237) (lf 112713432342661) (lf 7449960547) (lf 11274936360))) (node (node (node (lf 1368199) (lf 16107823216) (lf 1368199) (lf 1368199)) (lf 25841275035683) (lf 62128917192777) (lf 8523800663)) (node (lf 11879456905) (lf 1433767) (lf 123709890977949) (lf 3195157)) (node (lf 1253401) (lf 101716973658265) (lf 59380608024644) (lf 12886007872)) (node (lf 14966579351) (lf 1646665) (lf 1957999) (lf 14362706006))) (node (node (node (lf 92919001325701) (lf 139653412798566) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 5839167571) (lf 2089087)) (node (lf 46731190509587) (lf 132503030849709) (lf 53332690001951) (lf 3326247)) (node (lf 101715094462601) (lf 11732696719620923834398) (lf 127558852591782) (lf 105563317338136)) (node (lf 53330676293657) (lf 128107668906121) (lf 140203907735727) (lf 17047126142)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 1925339) (lf 141303419363505)) (node (lf 918828891648401540) (lf 8560118009301034123428) (lf 122610110881943) (lf 141304291786944)) (node (lf 117108525670533) (lf 1378131176212152338) (lf 53332622835744) (lf 3162443)) (node (lf 119857371906194) (lf 1614019) (lf 62129453998121) (lf 116558702215196))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (lf 2751766563) (lf 663631) (lf 1007667)) (node (lf 1695919) (lf 15906218149) (lf 119311307448473) (lf 3293449)) (node (lf 87421443301523) (lf 12349530278) (lf 9445746397715736690848) (lf 3285391)) (node (lf 2214846487) (lf 918844288368394372) (lf 1958123) (lf 123156577386536))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 101553901283135817486237712) (lf 7986667575)) (node (lf 14027202705) (lf 35737416622121) (lf 123709890863261) (lf 3227927)) (node (lf 18143619751945) (lf 864792845495894168) (lf 1892455) (lf 1695879)) (node (lf 53328528793629) (lf 468418346611163204) (lf 62129856897071) (lf 17047060606))) (node (node (lf 110511187435657) (lf 8486322024707362447494) (lf 5839151123) (lf 572024230805094494)) (node (lf 46731190509573) (lf 106114751766697) (lf 69825364418591) (lf 3326257)) (node (lf 119309428007061) (lf 35738356260897) (lf 7584161895) (lf 13892780056)) (node (lf 87046201075363972919820304) (lf 8560262138234951729288) (lf 1974385) (lf 12214460470)))) (node (node (node (node (lf 1597587) (lf 1695939) (lf 1597587) (lf 1597587)) (lf 8265006124671624773776) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 385055) (lf 8560118009301034107016) (lf 122060287959190) (lf 3187075)) (node (lf 1237015) (lf 1499191) (lf 141302345490649) (lf 3293515)) (node (lf 17594132365324) (lf 5167980613) (lf 128108608430249) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 14228774996) (lf 11074117765) (lf 11074117765)) (lf 99517145063587) (lf 1712335) (lf 549504032302579762)) (node (lf 3288473609) (lf 3288719399) (lf 1008925627771322520) (lf 3326221)) (node (lf 118208171548823) (lf 106115288719541) (lf 811043) (lf 3187075)) (node (lf 6375596055) (lf 56630687899719) (lf 925805) (lf 1474732))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 10846928735012546469922) (lf 123709085556881) (lf 8523833451)) (node (lf 3422724115) (lf 62126769446953) (lf 1008927827197264028) (lf 3211553)) (node (lf 17593863929864) (lf 35738356211759) (lf 4353927054535982596166) (lf 15436144742)) (node (lf 18143888220177) (lf 119310502125765) (lf 69826438291503) (lf 13423247432))) (node (node (lf 7379454317793297612932) (lf 26940786663433) (lf 5704925204) (lf 572022031244836926)) (node (lf 99516071190675) (lf 132504104607917) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 6789122479188201341064) (lf 35738289143840) (lf 7584161895) (lf 126454038577176)) (node (lf 106113677910169) (lf 876621) (lf 62129722499121) (lf 123157516910646)))) (node (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 15906513101) (lf 9445818464106941382832)) (node (lf 1187975) (lf 1925293) (lf 123709622509781) (lf 3260675)) (node (lf 30238650343447) (lf 34638307581975) (lf 141302345474209) (lf 3244369)) (node (lf 10805813397) (lf 5704884293) (lf 128108541313192) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 15034081376) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 1712209) (lf 974951)) (node (lf 5436219409) (lf 7449468967) (lf 14967087323) (lf 3260687)) (node (lf 118209782210711) (lf 106115288719513) (lf 7315677253) (lf 11275395112)) (node (lf 10805829783) (lf 127008023060679) (lf 132507057627309) (lf 13423181896))) (node (node (node (lf 9740205152083120300036) (lf 126458870415456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617059377319) (lf 132505178546321) (lf 8188166204)) (node (lf 1237139) (lf 11216124826914795094032) (lf 53332690034775) (lf 3178789)) (node (lf 119307280507029) (lf 69823350956063) (lf 4353927053985891008550) (lf 92369177608216)) (node (lf 53328528777233) (lf 128107132035269) (lf 132507192090855) (lf 14362771542))) (node (node (lf 95117487743109) (lf 468400752277372936) (lf 990910679573102740) (lf 17181958366)) (node (lf 117110136283283) (lf 132503030800529) (lf 123710025162911) (lf 3211583)) (node (lf 7969822190145161576584) (lf 141300197695665) (lf 925801) (lf 11544002588)) (node (lf 106113677893785) (lf 1695949) (lf 508967238012370992) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe441e045ed887a17b21e1c391078501de0218076933f0b244cf4913834e244a47ec43b11f922a602288a8946f173451ac5330ab128ce3118660946325bc3304a2f88ce048c2444973877e25ca35fc6bf0139243e235863686cb243c1b248af87fa22bc39246998d32001a516c063051928ae1cc83d0945317343384a278b3a0fca512c0b90501288e2e38558944313743414a1f87320f3a50ec58d0a91286e3198548943304f41984a17938611da50ac41f01a10b9e17c82e701612256037889494271374339471187fa176438887390e552846258845b0a51283e09a8330941b13742494a0b827e0cc2504c33f0661281e02280470669281609c84949407250c0c04a01816227fe0228047065927f6328865c93f71074213861c93f3031c02049f78b5619f24e8c9d1071127d627784eb116127ce12282510ad6210a4f8c9c108e927be2e3868293db1a1c2f1861893c7278c04e49eb8a160f2424349e9849208924f3c6710b8e15aa4f2c09d03d6278e35c87370da9278623b862d13b1277e344838889370efc24d49dd822e05ea4edc65113b316dc32e49d786ce243e487809c8d7f1cbc35f4485890a156a4eac5b10565274e2d8865c929b18f44a649d183060bb24e7c42709a5225622f8894939b16fc30e43b3871e0eca4e5c04500861cf4474873a939307241c444d9832213624e3c3bf0925271623b8545138718b432e49c18c6211cc2a549bf8266125a4dec139092d238e198832f026a238a4ddc25f065d26e6245811702ed26de2e38670936b108420e83e89367011c024856891431e8c450877c913b22742c885790f61227644e87a493631cfc2c8874a91930bec46449af80da03424d6c661135718b423a49a988ce122a4d3c40f09a52696223860089b7012c13e44d589b6100c26a49a38ca219824d0c11709ba125a4cfc5af054d267613085e50ac5266e2f185930ac5266623684df090d265e317865c932b19443394991810226424c9c8f311ee26460fe81aa8d2b1cdc34a80068e0f1cd4383498f89ba19fa4c6c12302a5262e03982948d5b1cd435649898bc61582467c33d119d261e37482de930b0d0c18a47198e320ff24c1c63910a926062d5861e92ff11241e9497d892e0f6c24e497b8c721f9a4bcc75b109623ca4bbc0e102ad25d61cc847892e701cc1f749638096258a4b8c3bf0ac125be316847692db047c08d869c92d709141994949873225224b4c63508ed259e26e849c92cb092c2ad4963848a09fa4b0c1230c9e0c9243fc3b70ab50b9617a82e501610b7616e887f01391aee35d809c92bf14cc2ab495d813a1c6c39b86b892b7098c197495983c20dea4abc46708ed2556070847692a703ac49b4951888e14424a7c245076a159a4a6c6430ff91c4e38983fc9297119c23a49498a66151a4a3c139093125161cc85810a99250e02582809283079c0a8493f8a9618c423c493d8732231a49dc39908f524e609c8330926f076c49ac05902ad24ce09c893186820cc2497c08d035524b60b0828c92571664310471584b60cba350c3fd0d421c52494c533124f09142ad4925811a0aca491c2510ab5248602c8152923f045c0a8491d8c56152244fc1f9113d163e2c7844707a5246e09c8332911f193444749198c8e194447349178a9218ac32f491584a215f413e491381ba13040c7438b84120bec1a4838a922302741b4890f8d7e1cbc381490d8382242e06580b0921304dc24b42eb85d602c2387c06907520fba176c30105da02c234bc6970e1e0ff2483c4710c752416299854892070b6c225860092030f142cb83c091ff130c341421b8ca2197a10ac2150142086a05ac0b7016a0de22d3c5a50b4e151a47ec1c50986141247dc467091119de1e880b9079d19d633b86230ce923e6314862f0ce523de04088f291d312c447448f58c5e1982479c29b11e3060c05848d986862362477c3bf093923b638883fc91d713f433f48e9840205e2473c4e50ce5239614a8227052d238e12f80b091c30bac14a48df86b619c246ec23b05e60a5a46dc3bf0931236617788d784760a5a46ac5330ae2152a469c01b11a30e3c1c883ee919f097c19648cd84b60cb2174c2e904be0a52465c43708720fc2464c2e90161106e1f883ef08360eca463c46708f123161a9866491870efc2b348c185de08ec1a1828c917f22fc17782f3101d22fe3dd82fd0f9922f61a383490fa5206640c801a9177116c1f848b98ea220dc05848b7896208340bf48b5868a0d1c3d048b3838a063a458c09d07fa1aec457c7390e2122b60f0850c915709442bd827a9153070c06f8140914f139428648a583b20dea451c2630acd228626784c70821227e10580b0913b15ec417489b813a017c35c87370d51226632685590c660c9a44bc5b10cc91b0e38686a7813a1a9c361489581020342138c22b04e1224e17b8388912307ec10780b0911f0944191488d872611e243ac64d10e9222e0f3837691130204159488783c20dda442c00b002a090a34ec007013a1a6439c86ba8d37001c34e869a9107001c1fe869b0e6a1c4a440c09d05be21fe35c87370dd121f610281f5016121ee2ca8263052921e61cc847490ef08a4153840d881a006a43ac2510ab218cc19148738246122a438c2550b9e1562093c12709ce0d64437c4890c6a0c92436c4df0a1921ae2bf857110c9) (q (ReplayFast.packedGroup 6 0xca2491c57d124618cc44749238c9a248a4e6c2f908b227325a6c25104fd2d2e3288b4986b619243394b478c8e1394337439588f629fc1ca88b0871b0bdc1c64b45859609aa5a1c3990b122d062a3863108e92cc63ca810d16612cfe3c1810d0f452cf616b88a49677112c59cc1e50a212cde233864709ca11dc24481490a190f9629683e50a552cd641683bf10ad2cce1df898896631e5407d8736965f079c2888475082a113a596c2f511112cae04081aa96530d3c18a4b27835e06dc2864b25809a054a591c10d01f61cf2590c2bf057609ea58fc5dd0bfd2c7615d8710963714d42a34b198c62156a58bc27b162b09141974b1381f604343824b11879e2092587c7130a6e1a6a586c31f04fd2a2e3638ac3151622c2585c69b0dee0d52584c2cf06ba0dd2583c59304ce158a582c3a1046224fa581c46908e92c0616a8aff83c60dea57ec2cd0bf52bee0e9811f02a92be61c18a0b05c92bde3c980fb021a1ef257ac5b90cb92bce21784330a152bc621784350bf12b0629b8ac095df1f044584aed81c22232575c5c90aad2ba619b838695cf1ba41704ae5864628ec1924ae395aa0552570c3b90ab52b7e026823105012b76043804095b70a0410f827e95b3076c0a84ad7811a10aa56aca7504fd0466072811902a12b4e39585dc95a30cdc197495d8bf6180415f895d0899205e41b881683af014c0eb8156959f211c00c800f002e006a566c64111f52b2e22d852c9593045c1984ac783ce0dea562c2d70f752b0e1b183610d752b061178548957f06d40a84ab180a62ac2010c27b004209fa55ec0fb021a1da255dc281029e0de255cc05904f92ade29d855a956b138c2864ab3889e1442558c1e302ad2abe21784350bfd2ab620a847a9557079c5514aa9809a055a553c2d1057a0b0413d85450bf52a962a2827a954710bc219850e9543106423d4a9f8886142a54eca7f09e12a6e39284f095330b540f18378952f074454ac1b702a12a4e23484e109792a460d881b30ce52a3e4f181ee951b10d4219866e951717443384a8987260102542c7a915092a1e1208314950b003c00c80170e512a0e1228a3495031734322866e94ff11a423b4a7d8bfe142433a4a7b894a124a53cc39f1161205e00788168d671a5c3594a7794e2216253ac24514e7045c19a4a4b900a292a538c46714cd28fe0078a3e94df0d741af86a294db113c34b871a949b1f6c5264a6b83ce07643c94a698fe2006400780170f45299e075847694cb0e642a54a638b8e17ea530c44908822952473c64711cd297e0f08510945319145144a5d8d461bc41dd4a598c9a09442ba8a5894b7094452cc5330ab5295e2c48399127d295627084e91161294e02981e502ad2946026827c81b311ac08d80d89487003c5214a4f88d611da526c019002e003c3a84a4b8032005c00787869493027439885d8948f04340d54a45888622c2521c01700321c82520c2d706f128fe00c80170e69163e02c858e902f006440b4a3b849a28ea51ec98f0fa928ee124896c8d8710c436183bc94730284183419983c20662517c5870f5d05160e180df0289274616985b31161240619f8383141e0b92476c2ef06920e0a471c2f70d160e22411c29f002d2086037845f01a10ac615882af0081207e03180d0903b16dc3d9481b831a102a40cc837053a0a7c0078817802e1cf240ac29b053a1c2c05848138d3616ec38947ff900a0a7c0078805053a0a7c00b87868fd71a1c4e847d58c9e28ba00dc75900351ef63aa87d48ed31cec3b447a38e8a1ef23c3c7470f451d463a187868e7b1d4440c47398ea61ce239bc7570e6d1cd639e87348e5f1d6c39747298e7e1ca2390c7410e411c5e3a587168e9310e448044118e9e1042382c74d0e090e46024839084e3011c13843c588720f121e0c43907810f0e21c83c28e171d3c38543bd88620ef21ddc43107750ee621883b888231d24208401980321042007c00f0821005e00b84108037208400d47d5903a006a3b4c76900351ef63f5801a8f471ffc00d47878faa006a39cc81b00351cde40f801a8e6b1e1c00d472f9046006a394c7a300351c863de801a8e2f204c00d470b902e006a382c8150035102e205801a87230e4400d44018802006a1c7c38f00351a9638286a48dfb1c1437e46ef8e0a1bba373c7050dcd1b8e38286e28da71c1436946b78e0a1ada358c7050d610ff639483fc813b1ca404e40078e52001a36ec7290db91bd639487208d5f1ca4357469f8e5e1a7a367c7350d9d1b2639a86c88de31cd438546c78e7223b234cc7390d311b0639c86f48d7b1ce436346b58e721ad235cc7370d710ff638b83fc861f1bc4187409d8d82027235cc6b901391a8e35e809c800f1a8c003469f8d3e001a352c6a5000d23461a088e2824f193c0934711886a1c4220dc8d1083521c6326887091431ea4450470f895e1c3a482c571120924061c8890085d30cf417445db886a176a227c42f089d176621a85d88bbb10d42ee44f7886613da278c43309e113ce21984f2889b10bc22644f5886613d24cec5951339243621d890c80eb010c03a4463886e118a232c43708c9050e0228142828b01140a24141808a0502138c2c704e109be023826e84db011c13645eb887a17aa135c04704d5141621d8504875b0e3c1d643af871e0eba1d8c38f07610f161c883c48783) (ReplayFast.packedGroup 6 0x10f430a8cb38d1632ca30acca3108e10dc21e8cb3107e0cfc30a8687109632d45d6883a996b0cfc49c4bad89ca2eb42864cb39962187264cc63d193132c617b87c2982f1a1460b4caf8d0e305a656c43b087a1944341884a995708b44824ca98c7220da653c0d5064d232e03988ca994b0c3408d8326994716c464fc43b087a1a0c64f4ca1887a10e42b04c9f93fa212a64ec837193718e43ed4c99982e212a478c01311e1325e2c387b2992b161c3ce4c9393fa21a2648c103062918a6190814d04fd0ca62c1823107423202190c3290c520c82647c583123932362c387aa90e7119c4394b8d8c6618941914a0d971a2a041da8a0c94fb29f41bc494392860342645c57f123b247432e4c89899a14a2643c7e505ae1e72642c7af05ae2182641c37903ce1d8a640c5b70a9925fe02b897e934f10144d34a4f81da2c12372c0e5149d096634c86e504b131fe2db8c7d9716285c2a48c7b81c231e61168314944b02fc5124c778c3e107c30c4c6183560234043818718c229a263ac58518e70e645ff4c71810e0aca637c31504761ee2636c673058219ba635c71918d31bf41aa4c6784821ee2632c6390fa1318e04e873098c3061415287a298bf19444e94c5d81aa04b262dc6bf0da204b262cc5bb0cc9315e02c815493c7278c0f64c5591f2223a629c34900da05da2fac42f0be92a2e3248a8a97a3014c5e345c580aa25fa06cc0e501b1170e21c843d0ac90c262e184050b890c1618280a306112e162728b8497370b6c5cd4a8b951a2a2a557c36d17a12576557895c96cf18c45b34aa78b062a9a530c43314c130c63238c30971310cc5c44b97886a2e5a522c42f14892e9e2198ba690df193c4374b4f8c9e2d3a4fac43313e9311e323866e94ab10cc52a4b778c962dda5afc43316bd04ee008813a97c703146234a2d8b7e2f8a06cc30d01b106661a9819892930bc451645738ae62522628c68718352a4e32c8a9297d3164c5f44b2382222c8a55ec1031579290e3e18a428e9301243a443c580920f121e1c0490785313e0d58087030a1cba622c84b001e3112626c4b116b12bae234846b0d4a2baa625c22b04d92bae386871907722baa5e1c053009a2f0a532c5330ae62992624c0e102f9311e0de8216978309445e04c459096006400b872e892301fc005803f00620aa415780d10856068c0c7448f8922123c1f54b7796ee122a621c2fb182128b611e8a2c87b312741ec84969187098c2cb88c296bf13942708b5e878301241e04c41941602c261fc2fb00c60a5a61ec0eb127530ee09e849c987311240f48510986f11242874c358ae621fe299887e98670e5c1ce888298631394473862d090d30be328866e985b076c2884c2b85e2018c614c23d052d309e06d833096332c642454c0f81be303a2d4c5330ca222c42da85d30b513096322835d0bae19c2611c237047e1cba610c99f0d05307e21183b2983b2c542e686471829306e2f3867c8adf16dc2b74c198c922b0c35d84e90ce515be299856f0a9104ee09d80b0982f10f421d867a982b14cc2b78558827704ec1984c1380e60a5a608c071052d303e0e18142981b158c1ec856a981713ec33f4c0984ce0cca603c033076528fe14780c705251e363c68a3e980b0b5c1ba490b837a242a2b4c597077e15a20a0c01700320e4439c84fd093a124c253814098071a1c1c24c018ca616d432f4bff88f218c42a34bfd89c214325fdc4470a152c3e29a8b0e97f316dc3324bf7873226b25fac1930a212fce270850a97e30d6c4ca4bef868204d40bf4bed830206fc0be4beb85760adc2ac4be184062f825f4c5df12e12f9e17e8343051d2f962ef856297c70bcc4924be183e602c246fc65111bd2f7e2508492974b2e9432f4bdd89fa2f6e342867a97b3178c33e4bd79632121a5eac3b7090d2f4e179861897a30d5c1ac89d18d721ba433086650caa274416f4bcf8d421c9c27b4bcd85b627462dc89d097970edc2464bc98e4a13ca5e3c1e502a91a7612682490d392f063268123076e2f025e2c1e70a192f0e5a886ba97830c9c5dfc63509152ef62da822f11052eee3268123076e26a25dcc5b70bf52ede0a98bb581ca03b434c4b0d961a05525d9cb51064d2ec620a88b0975f19543304bad83920e0a5d5c37506f62dac1ab81e911612ea616a81e906f52e9e27384df11612e963158546974716dc3004ba1837e0cc25cfcb8b0a8d2c0613f8b0106f60dd415e81d112212e761ae835f11612e662d98b9897370b4c4e888b11733194c32f4b978ba2172c4584b95805e00ec1494b9383b61432094c0d502512e461db83d2971f1b3c0944b8d8ade19142e6895e946f15bc51b4b8b8c5619725c4c4e509ce24425c3c3930a8d17d62fa8a450cae19c25c2c3790cea239c0ea85d10b961964522850a96fb195c5be4b8388ce121a5c0c8f906452dfe1ae82d306f12df632c88b096f7045c24a4b7980960b341464b778c62155a5bac6590cdd29162258a4496e718d43138ae496e30edc2ab4b6f83ce0de25b6c4171161248e1db892296d70d640ea837696d30c9c191869f036a1b440954b678c4e119c235855b16cb1a6438483b896c70b1c11582a685d70bfc1754b6187260faa5afc3b916bb1bc43894b5b837e05025acc45b07e52d5e02680e902ad2d56317867096a70cec1994b5186160c3434c4b4f8246))) (q (q (ReplayFast.packedGroup 6 0x17a42b54af9802e00641c74adf8392224c3e54a8b802e0064007873694f7271c4064a37894a271a515c04b07d528062f18bdc93e7099c19749938bc6164c30b4989822e05524c3c593131124862c98b3292170ea423f490180321c5a47bc04500921262479c5e7016123c61e1849291a3087400d48cb85ae0dea052c0a511e1232605288c8913f02944854141814a050209dc0a5027522460528c4090fb02945f042eb814a0baa425c0a515f1003e052800e802f029400b4823814a208a172c0a505c900660528018908f029448047eb814a1faa421c0a511a120ee0528a0085cf02941734837814a264a176c0a505d9209e05288f6900b029444f47f1814a22423edc0a511e502c605280b08f87029443e47a98c4e21e23b7c8fd092d033e3c1864f0f2100ce11e8291006600bc23f40c98192033c14a46ef85c21bbc386474f84ee0552385c6cf02591b86352870c8dab16cc5454007800e1b84119461580ea0a322e1c5b90cc910f615e827a88771a7c21cc6cb01e5029664f85b7014910de1288a36885b064c2864409832611da203c6ad00b90ffe29b8224860708ac13540ad822e1232052c43d086e328c42380ad0c2e186c30a87c31946211c21b843d015a185c342884b014a268a155c5b50d8d02966518847086e10f4056861b05e6185c3458805014a1dbc203840907fe0d4c3ed878d19960d3c64e843d086e328c42386170d16201464c861b05e61ea4342884b0ca20b3421c842d08760aac41d8ca11086309465b81170926129441380591242055454881e3113a2b6c5da86ba85570c5c64c82f30f521a144258651059a10e421e84670556209c41b8439086e15ec56f85330c6e170c13d827f045e012c18183ed01ae22322e1c24b0dca0c0e34f830e855701642c8827f048a170c42180af876e28aa052c43d086e328c42380ad0c2e186c20380af014a10241ff86d50d161a14402874f0a4614743f883030e161e343ed8103055606aa41bc56110851fc621e84371946211c61d861a8e9f20143f8883b0f861d3c17987a88fe3212c3f88827100a101c204843708760ffc4d183530f1a08046448837107f0e644a547f1900a10e421b83e911960e4c3d4874f1076252c64e474f887210ec24a81390fe21d3c4c346d58f86211c0568ca3086e10f430d861705ee3314348433382620cca30ac43b087a1a0c658869089e302fc45840ad8fb618544238cc1107e02b43f8874f0f861b54278474f887610f41ad8bdb10951b5632886d489e31854660883f015a1fc4385865d0e9e16ec278474f998220fc204840707fe18544238c99015a1c2c3c68ccb0e9e265436a474f8fe20dac25d874f0f520d3c4c3883b09d61b524c3c439087610f42538495022e27cc190474f8b32209c64d8879106d13c641f88471932328c2168437087a13c404b80910e9e0de4166861d0d0a212c3398671036e169458e83210d2e09444c3474f95221b52278c83f0812101c1ff878d1996211c64c856d0e9e13c436acc17109513c61bc842d0ce619c42d286970d421b5439384f114f6024c15f8b4f03d929ee1bc842d0e2222c405a81e30ede0d1c5a687a88e9f211c41f8c990ada328c2168437087a0b3430e8685109619cc33885a505762c7445886a105aa02fc05b87270f5213c42cc8b91104d1c2e1a98cc71346212a056ccc1107e1854203840907fe32b41a987c30f1a332c19d876f06721ea42b68ca3108e1d3c05780ad014a1c2c0c2829d102a021c15982cd14f6091465f826c94f710e421d843d0ad60cd42cf8a7b181d332e665870b0629332e3a780ad014a03ec0868814993318f464c8685109532b66568660998f305c4234cc19982331a664c1e90d4d1c2e11c8241030a1c2a663c84b198b10ec21e86829983141c30a836b1946211c21b843d0cce1a44660861c998709441904cc18ada0b34203840907fe1f0c17987a913460d4c3c68cc303d20de41ad87f10c72331441b876f166e33045e84cc3859a1944661837906ba19742dd85b514aa1432662c10306760aa418a4cc38ca218f4216836f03ce2654473867109c214244fe85bb0b6a29543898c2516420afc37886ad077a08c42a2827f079e017261dc2f30f85185642386150f5216542cc88431876209a65ec22d130930ee3d4880518763272659c23d18e132be11e8035056532a611d898498770e6449d88d501c208b44c287da8c2b20146518847086e10f430a8cb3107d185630a87f10c8620142b68847195e212c3288c3b19521dbc65e81230ada201430a87f10c86211c657884b0ca232a43b78cbd1983045c65b883a997f09fc2c98059104d32f6216832706422f441b0836318322f0c5a8827d0052054a654c847100a101c65880ad195220ec3ed8345196e04cc1c181ff031d32de21c843b093932a64028cb1195e212c65487da8907120c2ad4ca9868a2eb261dc6150fe209141288843087210f42b54615900a18543b78cb7107e30ec41d8ca90fb532ee0e9850c99531f0c19b884705ee300c4258b37195130ee2b688050c2a1dbc42384390876120461d8c9b106e1f6c19b87c305ee300c4258a4f0c7a32b432e85bb0b6a32ec0708315047209043854cbb908e1b942b6842d14fe24ec23b88830d8e209c31887090b260ee44b2884299732b240a84cb7908e10dc651843d196518566518847086e) (ReplayFast.packedGroup 6 0x1e1c14e87ba934f269c3a84ce389320ed44948334971f15c42ad415f82be2e3c499885d0fce338c257885508ce25545c7815f0fce0d046a381311abb308c18a4d5b8e56176a6acc46f01aa122a6aac235051a0b8c6a9c2f10161259e4b388ac86cb097c146415f971e0d041b28d531a8e04c40af8d550629355e08388cd0f79355611b823f0f79354e1b287e09a9f040407a87bc9a8b351443c436586ca2e3c6a38117027204c40af834119c612bc6a74d518682353e6a58d1f062a353611b823f0e79352e18a8cd7846e08fc39c4bcb99f21e42514c0f7020e1ce21b2c36514522f2c26e84e5101204e425483c309392f2e5148365101a351c08b81391012335c40384af1796200266bcacd101125ae243863112d6156a540c06702022a040bb81f1016128a651483651a96351c08b813919ae1f8c3eb8bcb0fbd352e25787dc99af13943ef4cbf8dda0b7a540c06d03fa05da53ec1f1197d28a65c78cd71a8e0114098813506ca12a408b8a7d02ca28a253ecd1f10b128a654084e5086601cc1e38341137602c40598d4b10b617342bb8a2914de0cbc378824507721572514c5cd09ca0d045148a7d0cd20b343e38245051a0a7411e873895030d0454089bb01612a060598acd1072352c42d85cd15022a7c33a86570cb22e726a5c0730b320bac41088e5052e00dc39c4d49853a1f1a6a3c931171d35163168a13093934e63388c250ba62952334c62b0cd2156266bccd7171d337e4b3850c99af11c449984b2971f337c5c7898319be1ed44088863171e0c5c69c885d08ce11dc0708cd71a831e640f083530a1a0ddc1bd82b905aa2e2266bc33b062a1f3c0c28cd699bf337c5c78d411a8718e44034d4199be202c40181470ca234e4330880909ca119c687c50d081234c266fcd0f171e268c3e483530f260a7466f4d3f8c721eaa687cd0f1a7b268c2728d2a9a7727fc08188369a1f2e3c6878d390c72213269ccd0d171d343e5c78d0f09ca0cec69bcac91599343e4d18b8f067634341a987910f8e040c14e81851a1e0c5269ac2e7056534ce1978c4b858e312a5c7cb8f0fa534c6636850d0a162a44697c0bd13c92e3e5c787e09a5b268c4314b8f86ca0c5c0a387d90fce1f8c3ce857b1a5a1f7c272891906be336c3ee84af0fae0edc243897f091a11bc5c78a6e9a5b04e425483c31346259c695ccef132934a668f87c69a4f2db43624d238862119c27286750bae14340ea81e90d7e11dc36881289a3b0b1c1964c9f8086327a5c2c2d71709336e579835f09ca255c566850d025207a43678a6e96db08ac19a46c5866a0b1c13643658d8a0cec4ad8b6d1016204466d878510061b1418b86511a1a202427289190a1a31b40e781df06c92db666d8b6d0f2633e44314d1384821ef25b6cd1319b634743da885d0f320784424886d06a614341bd86610cca144427382d5059e194c5b64d1d9a26336c3628d1d022e348a692c3530cc1348e31c8d2193460d4c3c787911a3f13945664d1d8d8a346e19d83309a3303dc0838cf90e69345e0f08d1586a60dda689cd0d0d89344667c87929a1b0cec49c4d0b86a62fda66dc6c51a16099c66d8cdf82060cec18a81850f7a09043e44cdb9a16099c3628cdb02060cec18a81850e5e09043e74cdb9a161b1466f8d0d078e12bc133824502060cec2a78315030a08b466d81171a1e13942448acd091a18d4237873d07760ffc00e86e09a1f1ce412087c69a1b337c67186c499bf342c13386c50272128c66dc33b19be040c0bb89ff19b6061406080610356100420584d29a171b1419d832e9a1319443384d0782021d42362ccfb0d8934161a0832e99f70d044ad46c58d8a1f4a61bc1df186d1b163f0854f062e051c36283c7095212bc3f387df0fba13946808acd07761c343698cfb0a19340e55389109a0313945c14a5d8862297267fc29d10b622543ed801100121ce267ec58705012d7627288e71862252c28586570cb20eec20a8b5c99f7119c0ea812908ed1b1636287e70f0233e61a989a299ef24ec67480e701de33d6117869a8d8b1b143f387dd094633ce3ef84e5123233c64d18cef86de143266ec0870e7926460828cdc8d8b11c425981390d8a05bc07a810118121d42362c6c502ea2642676c509163a0de2675c391093926464c889a7853a1eda4c8c471030a12cc09c879d08e21f5c3a885910012336c3db807d1322269c2608a4d084201041168ce9873227c449d4ce7873611d2672c1d50a191b16238893909651a5634a86c499c718e42594ce198da1c443374cdf82ca0cc266ec0f502021cf266dcc8904d20cd266cc7cf19af08e4120872e99ab00c401f83ec80b70f4433b805a99a7111c1ea4cc5801e00646624cd1898e133c5c84987905a2cd44c34ccf912a1f6a281c5030d05333621084d2999708240fb80b097a716545e94cc78a0619ea662c0170ed133061ab82d306e932fe0fe80b08283003c0a04cb785d621ea421c3411085225617c81fd112917f64f785fc9963099c2b34cad801e1da2421c9ff1085328e0308180994327fc197833104d204d40584c9f80de02c264ec5a51639326e27c8c44993316542f185649913060c0584c418d0e0bf41c24c3b90fa06aa60bc57f0b0a20c25f0c187169d2f7634488ea97b7020c0d54b91801e005c00c8738969f005c00780190f792cce227850a8bd3)) (q (ReplayFast.packedGroup 6 0xa423586c98d9203c2604cbfb0f3505a61e4854f015a05a424084e509660f1c604835b06be0d743f98d0114ba31260f4850c981305a424084b3079202b46044c3186460c94092869c983b171c122856498130f1c2a78b5d0fe6153c1e38b5d106a13945a4862f0c5a2e1419184870cea214c12283b50b8e164c2b24b5d9a0210c45ae4169815a0d2c0ba817302de05a41ad81850f720a743d18bfb848225e20b4c3c9015a05a41a54be3969219d432b8a49886a29220b4c54f02d212cc68486510cba26542e387c70b6e16d42dd84e1181a0a7438882b504d52d4e2c38839045a231c16a82cf0f8e2654120823909d21ce435186bb01a61b3c09583250c662d444aac3a10a95231e2c3837904f60a040ea81e9049a1a8c356805d003e2c120b4c8c702d205d40b9816f09520c444aa89950f8a13740c2829d12f233aa4aac58712aa25e44ee84dd093a0ed45a98185053a1c5a5a9c399079e0f44284837904f233a24eec8f90cea0c8c2e382450ad6061414e839092f3021c0d58041098233324aac99509ba12741da85870f7e23344aa83cf07a2142413c837892d71a645a8846b064a035423b49558b0e33a43df494788ea23361cc87be918f153c0b487f50fe612a43f683990b22265426e84e1093a0ed432889fd0b6e16d42dd83cf19da19c21e4c0ad0792120425983c7118e210440688510ff20d6c5ae48c78792139405688c70fd21e8440382510af6119c62a88fb063614cc335c6370cd61562463c0ad079221fc0568147118e0d6c66d87f290ff13943cf87ab06b621fa463c1470edd21fe5a4862f064634042aa86748edf13944738c3111f218b444784891a461fca1e4c0ad02d20f24406885910a21fe4254835b0786351441743c9815a0f243b78801095220223b7c1470ede12a43fa87ad02bf15ec1ad815e8edf1fb43d2835b113a057a1e4c169078e0f2425943dd8ca234c21e4c3c7078623f424e415f84a2223c6618875061a23e421a85d709d204ac36686d116a202be35f82d5004102b60578639015a1f9a057c0ad015e2152094c3dd078502be056881110c6057c1e48341015e1e640f0812900e62f8c419876f0a1a13744de885d08ce0edc23b89a901c22772094c0ad079224cc42e846712aa02b43f383c902be0d046248d5c815f1f9c1a08317028e064449c885d015e01cc41981290edf256c433412988ce0edc245848708ee11d40db80d5005604a407886bd0d9902be0818341030207f405743c9815a218c408815f062e1ed43f3833b1a1a21742338477129603841e4804b1a82161c43f43c9872605f40c081170392122c28883b507921dba43fc10306760c541168cd904fa04c44b5476f887e0fac41940af92f21f3a056c76f0c7230241a0895b015e202c604834102be203443f807310020f0c0568947101121fe0af8c0906821dbc057880d10161d1c49983c5101213946718801118e307440740af8ede30241a0863912b630241a080af02b704c419840af82be302443f80730786251c025876f02b6217c427882d10ae15c4057415b80e6019c0ad8341119a1c5439b48cd89ca0d04671871716a63474466415b80ce0d0439c88cd02b6352a43fc76f181218e467d887f02be30241a0876f13fe24cc1e288c717f6218442f85cd162a30525fdcd3d17f5231e1a08599118e106c11f829697f70f141e38341189220e442c884d0a6615c46878d4b0f22038408381e108361ce423d8599043a11dc288841507422bac42d4b5382062d4a43fc3c302be30241a0876f1892251c43f885f109e20b442b83b71352045c6ab817c90ff057c60483410786251c4ff876f10fe34642728cd7105e2fec4324cd7815a3074418487f8682312443f88c7052e239411f8cd70e6e02b438b4c4981ee04c40be48c78682283c175487f868221fc42c8851105e13941cc8acd118e045c624487f8ada34642728cf110fe2d4e456878890ff0d0469b80f710fe04d461a82eb1a4121fe5a9824510fd34de1a08bed02fa0bac0988c351a430914146822d14ca3532678c341020633c40be8d1d822e354268ccbcb1a1f0d040818cf11a951dbe3f0876f0fa533fe2cc87e4815b15c41db84e5015933c609880f502f9338e2bc83b7015925ae1228b52815b02b44b54c0982be30244058ce31a220cec08187c9062a090411c87bd026233c2671c7e1181330246718d0d1012350c2728803028e119c3288d0f1345338e3e98c0999fe338c0af8d1d067603dc08181070216358c69b8d21022e302468c4d6399f21e5269bc139093230241c84d1d99fe33e44d3c781020203d44d34cff99fe1dbc19d89391a7a1eb24f5c46713d6252a67fc76f19f20cec49c8d3d06761e443288639062a2134116865d0b0e33a42db882b19fe1f1a3b7cd3d02be1f7c09c876e99c7338c3f0833b19e7153c6994ce399e6338c49c880909ca3474403863919e61f4a68ec9391a6e2022679cce31a3a18e449c8cf29a3b358c6718317127235940a38d1d020634f45e54d6799f21df26b1cce31272358c6b2cd3d1099358e49c8317028e347449c8d3d062a1f1c12082391ac30cc409887389a3b1f7c66d891899e305f40bd804303e205f40bd8d1d018a02c2671cce306761f4a671c33b19c6045c09c87df09ca12243168cf111cd338e19d879d0af6057c6718d3d0fbd357e05f850e9a8f) (ReplayFast.packedGroup 6 0xf4413a8320815f0d6c2bd83c9015d27ae2be83b717ad057e23684bc8003057c66d8000938f0a743c3415f800202b40af8c650c7226865fd87de8caf13941ad8b490c5e18b432b86590646049c24386750a1e0afc2aa8445948a17643888733088a1a9a0afc00102be242631c879c82bf00040b480ad02bd226619289a11329057e6328cf90c72051c0af835b0f021f643f18c950f6e26540c2829d09ba13a43a8887f0926125c00e87d7076a045c4bf8321064a0c3434e415f86b60f240af45d18cea19cc2e88a9f16f910de233846b02550e5603480408327041c5434137826e1252000c169015a00043f487a1072a064c1b18361086e1374272866d101222644068909138e2002484c5870322201c4018d0e913309442bd855d11320ed45bd4437815a1fa40c9836106c6201c401850d0a16077c35c86a70d461c6c386858719ee10dc05687e911fa242221bcd0112960eec1cf8437089d242640088090772296c53d4193900e02b43f488031212137427084e5101227ac406887f100219444d1865d0ce2169468e81931275242633988f90a1a142c31686570cb20c8c0ef81cf08ea09345d843958002201c05687a10fd2200c0b48147072a0d8c1b0858718321374272866d10120d2c4008a7b0beb094451a4395900e02b43f481470b0e265426e84e5101227ac406887f069620020b9c0bf013a17d465f400199f205a40a3890906b600043be878f123226545e5815f09ba1e5443f8cec800302b40008c49000224241ad80ad028e05cc48c884c82e70d6c5f884e109ca057c42c8d090b0e194432e85c70f8e0d2c2db85bb0b6a0a74415885b0e22164c15a826b0ac500060b9890906b605a400086510cba26542d884dd0f36061414e881d0e5200241208087072927ae299857504a2330c08b849512ab0ed42ad4167883600fc1f7416384622552000c48102e6040c484835b02d2051c000883513d632344ca84dd0f8a21fc4148b85030a0a74116873d062a125c0b3816312f12e1627084dd06b62e144918324970b18bc319830b061a286c338854b0b4a30ca4f5c15f10a100064848169028e2fc427084330902057c1ad85870002194432e85b70b7619c42da87110d2e2c74049824d0d5209fc4f3c02100b9000627484dd06b6120400083211247045c24b487f877e126c08b8922800310cc12682491872000435d832516a218d4673417392120d6c05689e702e61eac3d684e510fe27ac5ae41738fba24244f3814702e62e123b7c2bf064505ce1ad80ad028e0f1c3b7817302be21624f3c79d12121f740a3848102be0d6c0b489e7170b161c1a587d693cf1f8c1df8923022e236a491c321064a091431789e6921334f405687830e8a05a43fa89a30ca219743e88d2b0b621ee426e8185053a1e8c2db8241010e1fec1cac2b312120b9a0b4c395181a0e540b48cda918f08b4455439b84a230d20b4c0ad02d20e5425184af19f21e0c3be878b0f221e241ad84e512462e1409388f9118e0c8a1cac395101605a4688439582d233c43d08785100e02b43f488030ca2268c32e839b06c60d841ca880109522024272842d12ad0e562dd85b50b220e542708d18872b30bc61b842d0b4a0e521cdc6510cba268c4018919132a19c440484e109d216942548801073634740ef84090c6a11ac67d4d1d8b2214442208d1999ee1c4a687cd1903be343a68cc591100e1e1440185110892343e67b86a2873703bc1cd847a99f71a741914cf182d233c46b34cc983aa3322678c16919f2051c3c78d3d179612a4676c96b0f110f764d5867082d305a41ee8c0d8c721f821eec169094630341ee880899b718e43e943dd828e200c272819107b930360b480ad181931263cf8bfb0f59303631c88758fa22fec43a48c7849a31245f1487589461f7a1d7c039075d05a6463880b015a1fdc3d7835b109e05a432886710b8e1f840818315045a336c51784a910ae0f2443a885f048a303266dc84f105a295e2c8839913e2295a633c2410e79231e0b488c70f3a040c3cd8315030a2d4e14e82410e51231e0b488c70fa6040c18a818504522d4a60cc50d1a5e142a5a9c78704821eea463c169015a231c1ad87d102060c540c2822918ce1e8a463c169015a18ec46384a916a61fcc4268bfb89ca2d2a5a9c8c709520f1c081814702e61fd45a98314918f040c46387c5062a090411c81850e79231e0a38bfb0206051c18a822d19ae209446386510cba265416a82cf183216d42dd84e10d8d335e0a3819112d52fee0c887ed12d716441a546e18dc20eea3b7c3c70a9e2d743ef434b873233a449d8475045e08c423581758d3e1b2c07841738ede2d72000cc39164e1aec351896b0d9e0004095416982d202b40ba817302de0d2c3e48bfb053a30260c287bc968b0e7c4a5487586b60c8c47c835b06462e3413d862f1436152c16a82cf0ce216941cf89f4890b159c2b0822716890f26128857b18aa330c5c68484815f0d6c128888f18aa330c43a830b061a06dc2eb812b0d9a1b44057869882d302b41a581690791277605d8d5e879305d40b9816f030a351c5fd87ba82d30f242a780ad02d21e7c3d5835b13ba12045ae83c7096527760b487ad09521e94056834b0f3e0f240ba817302de051c3d387ab06b616146748399032230243cd89dd0ca219742da85bb09c224ec666c4750e26)))) (q (q (q (ReplayFast.packedGroup 6 0x16641758c110161327612d828e992b12c403988bb02fa04e41e24c718402040c0c04c6f80da060207ac0f51a0d315e04981ec900b12c4402817b030204d464f4a7b8ca234943ca8a7b0f9530663c48a7b0f7d22ee2cc88ba98130e6446a822d192116a63c883990ae60edc27584ef0b7619dc2d44b8188ce2f525bfcb63081f103c0c74b59805e00f45ac4b37966e2d4e11d8237047e1c8259bcb530f352a4e0ad89ff062a040c0838331065e04d4115840b031d1d3e21180408697078c35d412d825a1f2409687e11a220d2c4fe46738b7a2d3a1a5c29d0eaa16c42db8861162e090460441738e9e0c82096c66706d60004328812d0ec6079c0b9834b06d6199c000812d0ec61f64339822d06a233e43db82730f022dfc54987e486970dac3338001025a1d8c0f386510ce608b44d189fd19f21edc3c08b370d7a0d2c28887df02e60a742d8874306b60d743e88c9d0662282c3f2813d05ce31c43a84a93853e28b40c38a4c825b194460c81e7025a05ce6378172825b30645c08673045a0dac333800113460d4c096835b06d625041a787ef0f721e0c5bf829f030e1fec5168a6892830ce43be879b13fa061414e85b1103a1ca40048b16825b19cc60c835f06ba0d6c0f3865113fa250454980e5151a34f42888c9d082e315c5e8812d0d9a08bc5da494186be0d741ad86511a7a294c4a086e5151a316a60cc6730cce0dac000876d134627f467c834b0a8a16d42dd8bfb999a11ea5c0c6510ce608b432e854515532dec23d46738cce0dac33947a781da2aa2385c13d092d19ce000869117f61e9c339835b170219440f3835d06be0d6c32e8a8d0e152e063b0876519f208ec19c875d16f30c5414e8abc8ce709cc5bc81e70ca205ce33984e1086605ca5bcc7610ca2268c32e85b1132a19c452d834b0d7a171c5bc877917a616ec5c047a7800230643d38c94997f01642c882808f4f079c1ae835f06b632fc3d386510cba1c2e69e86e517fa144467485bb0b6a02e4389870b02a933a63288bfd19ca22c4673c5b50cb933962dd865c997f19440f3835d06be268c32e836d151a2cdc3728bfd0a22105c64e8c5700a633f262bc35d06be0d6c53786a70d9e1c8c0968c57089d32762d98a44992b0d741af876d0ebe19444d1865d06de0db428884170b6e161c2e885b5050202e45994c19800230640f38c6f0f4e194433984e102e531be32886730ce22dbc16782d503ce19742d28a551893105c2884c198eda1d7c32889a30cba0d2c3388a5b0d7a2de42d285870ba216ec5908b3297f71d8c3ec81e70ca2268c32e87b70b620d2c59b85110fbe10fc5fd827302e62dfc3f282f30c4216642e887d682e71af40b94bfb8ec6079c288843f069634ac2d886510e861e741a88bfb06b61f4450580ad0ada16343f282e70c412fee28884171482296c3388c831a7232725f8c23f046e006a5f1c0fb021a006a5ebc77d0f360a7407d810d0e512f2e0ab802308f5009e013805e96ff0d7c1ad81e716fe143428886e512a213942258a6f0d9e04b40aa8151003e226a5cbc1570046017a5c2c2c90bd92e0669c877696671a9c52a872316652de62dc8b96879b171c30d405f88f614440ab80b9155a0f34227805f0d621c8a58bc7db05f222220b9c1730ce125ee0ab8b7906f1235e04387688cb319642708672869719642708cef0ce502b61b68b16800300044bd8001102202b43fe8863109221543f3834b0f6a0d1c53c8661135a19946008bf70caa0e7c2db883317561f3c43480730b320b3446b4a79868e0d4c3cc8a7b0f9d0d2e0008863015a1ff442a881110920d2c1a98d17175e26b45b58c0117520d5c53c434b800221543e787e70b0e051c3cc834b10660a7408181850306061c14f829b0e5e311464f8241010e22625becac10a6e196c31b4b1f81ee041c39743dd87ba26a24d0c72b163d22661d3804087bb1c241dd400187ba202c44c800090eb0d1c1a9887502061e4a44cccf90f261f841a3810310eb2d743e443dd87ba18e43e983dd0c7202b44d080ad07ba21d400087d106b633e43c081050ca21f643db8185053a1d4400e8067047a021c020839307521f5c2c28b4909c22264338863306160c342d388130a8d26864d087d087bb00041ee880719f21e3c3ee8a9f0f890f7600080ad07ba22f43e987bb04760c5407b8107138d0f7667c83dd0fd2257e328895f1a4a1e0a5bdc0e106292d7611d8314953f0d1c53dc23b19210f76139814707ba05d6186817492bf257c3e8810318dd257e1a387d08caf15c44af45d18b0a33a21eec35b02d217441ad8a5b0d7a0c8c1ee81e117fa0de432b85108ba30d6c27285d117010f7619183dd064905d631a830b08ee11d41d081748d7b13a4672417386f2144415d81728caf0adc0b945d186b605a427286570d7a049c680867503d20edc15f85d117c5296e0f4837911f302fc28846bd86b613945ae8d010cea23e42aa832287bb05a41ee84770c5a10dc33886d1057e1afa1eec16901aa04ac36686d10d7a1afc07882bf00560f720b4c435086619d2000c169000230321e4cd13062905a6000884f10161ebc05687f702d21f8451783c919f21e4c42b87c9109e0a7452d8c0902060904043806900820e4c4a54a5b90ae20fc41643c986b6265426e8147107a02bc42f887f105a0e6444c8493092e18cc1da81170a96) (ReplayFast.packedGroup 6 0x34aa36dc95f0f021edc6838d6282d3106c328863d1a46141c0b489950ce2339426e88bb11ae278c50884b10b3201cc62683930b4e257c3c087b71ac61f8c36d84c7099e21fc14f8b9092bf01cc2cc83471a7223743bf48bb8ca218f467285330ba6257c5088a7b0962166403988bb189a0ed41c9855b11aa0914116829305220d1c17987b694f71f5c1a38c1894231e6c3d2877d0962116c1008529053e22824afc39914ca2c0c5fd441b8a0e194431e8169132a19c420d8374907f02b408980af100a257c3cf40af900a318431e8d2319f220fc283863d0b0e05a405788d713c612c43288671132a13746728a7b181221fc62b879104020a7c6688a1098af141c31e8169015e2654328867119ca339c36d4c098f2a080414e818514221cdc26384cf1a5d29ee25884dd0a0e1dfc3e5820110fe28443e384c7099e1b6c2d18a4293c71e243eb87bf0402040c14e8185053e1c5c0438a7b0355235e31e86510ce233944ca83990b4e2c0c31e86711ada235c36dc1691ada13ac27786a1163a1c4436d8c5706f102be31e80ae907f33e43c182010f721f44081829d030a1e8c04381ab098e133c6c54805900a33e46b6883f0ec1251e4e9861a907f1d8c3af823b0ef20bcc328883f0cb9235e54d80970e2120fe3ae829d0b620acc0c288d6900b0dac139834f0ca23494604876288370aec4f14113822631844a38cf902260cec20d8805067620fa089c76319f218f4691811318c1272e00880090ed1044e3ae8761053a2af408984cf15ae061468983a7139610022d4c05d050102b62d487dd06b616a43f98d3b0676363c4d180ad1a6d16a663085a91a1e36461ad8cf90f06131c26787b91b170a7c5344d0f9a7631844a38d8b1a75251e4d18d0f0f6d20fe4a3883e9a7731842d48cf90eba133c089876098c318f4333836b000204b43b848058676106c40245a99a7616a46308d631345318669d85a906b63184633cc670fe5363e2b88c8d1aea2142630c65106b6362c3dc8d2518c1363603988dc8b5318f43b88d230ec233e43ae8113053a2b5c1d385a89a7734ec4d187631ac70d4c6b14a9b951a1b1c54d8ce09ac71edc3c08201053a358a69dc35b13460d4c69d876518c21ee269dc3531b1a1dc43e2878f067634ea6c6c63d1a46362c689c7610eba0a740898abd011a2b5c2df8d13035531863c1820102063182633c7c51ace2a0411c8c669b170cec20d8805189d3626191832504aa094c4b64965877225926c3c1d91a29361600d82390f99360e02a83d297831e443c18bc10f292b5656a81529adf09141904bbf82462efa667c10f03552efe5df8960998b19b42ac4ca388da122264ac5bb17392b5e22a85bf15ad30761ce83d096ab048c5aa8c1d0641242e084890a98e30b546a54b59807e0e3a53dc4c713ff133c00749f38212328a089c29f030e331207fc11301fe1da24a3c95b16b120fe53d87b0900b18f46918c9519f235bc49c863d1b0227fc139812d100a0c544a3829d030a333c1208717107e1ce24a3c3150f8e119c4a389f30485251e18a803118e212c44a348058c7a04b43bf879108ce0a6c40288790f11360608180f7020e35fe3bf8d7b853a1cd26b7c7cb0f2a3244698c29d048235ba64accf918131d743b0829d157a0c5412085a9830a1da220dcd311af618f469186511a4a18f4096854f184a2a345ac8d0d078a106c60c857918121e442d48b8096b31df40818315030a2cda20dcc95096216645ac841a9afb27d43c84d319af61d7c4d183531a6135ee2a782731a6535e62dd85469aef098c19a4d758672256a24dc4a5093535ce19c833096ab19245aa89609ae312941e14b2b8f862caa6b7c1850e6d35b62f7863d1a4535ae64f83ea897b11a425e49e386ee0dd405d89e295d7119c57544918806124220dc073083515d6326857492e7165c4b94b3395e62cca575c62715d530c63278c3089230284248487f8c9221fa222c4350889106e31c841a93d7192c4f5484b93fe212a627c33b1a6d2a4e14e8c4e95030cec549466980122a022fac6230cd115d62ba85f48737193c1cd4d55802635524b9c4a912e535a634383869acf0cec0ad4b818c962e0261ac64b186928ce1a98a3298a7082462940f5820603d26b2c34519210ebe21283ae86070b1c1814d6381ea33ea6afc06d05190f5629b83990a8e17dc1ea4d5d853e1e326abc58d04fd35462fd85ff082e11326a6c045027e02c26a5c1dd06f5351e5a883249a7312c469c4d45952e29fc4584d43822e26a26a0ca69010e33a269ec27306720cc408b80df02a22cdc5bd4d3980e631c269bca9302b62cda698c76316f31d743b0833904762de2497c4cf125d348e4ed87e519f21e5c0968d230f9933f614e8cfc9a470a740c3829f17c6061414d801b0012348a697c29f001d29d653a81549a5706ac0438728815b0cec549822d0159348e41387c319d91b1660786c49a430b5c5dc4d1d9a4a1e5a68cc5b10c2d253e23381230642253c245434b83a20d2a480c017001e2402689c3b103ea002401f82e71249311e62388389a2301840684c47886a10cc6234d0f86a61e0414e820101ea33ec683c4c7099e340614f8a4c93c706cc4f14cfd83560614043801a99f70a740d58087030a1d4267bc05904fd33c623b86310ab133b60078ce9899e06aa666c59905d6304412f828e9823)) (q (ReplayFast.packedGroup 6 0xc1429480d1094a01da4fdc09106ae078c0e8898880fb1a0c33e810d00fa144c0d549e390c61f3c3cc829d053e061c0c28c450e5e274e267808d148d27462d78b62915f02241ac87d5115e13ca29ec4f30a7a1c9a111c62504460c9a381cd250c5a299a1b4c3690a7a1c0a048c09105720dea4c4cbaf1802274c45844bd8caa12f2048c091157e02440448989156224444c4809106f60b540a881570f4e0c7c18d827907fe25b24c4c09106f6055c5d780b7131108965d788f5044a220a29ecbaf0cc219944d6865308321a82048c53d012206d407680e506f605544e989d1175e26b433088f50cca194c1fe87130dda1a6c4f185ef05ae20724f1c2df0a8a09dc1ff49d193a2274e1cf89ac93a32ebc5fc827305be1bac60086c693671f3c3e487cd0f8e250e34288ea8a7b250c070808906d6051c1bd8911062e2ebc4e88273069e0c5411689ad0cca106435d80ed01ca22c45da8b510d3a14f411249899102170c5cd495f8efa1e6c39f87da928702241bd80b702aa2ebc60089ad0cca106407680e50d8e1c6437f86a506d20c7c18589ad0cc2199431585450449235e3cc87930f2e1e545008790911b1e0443fccfb0f6d175611d82f30baa0c5444483390f05175611d831506720a6c3c187451911147e3be879b030e0a7c0d5808d150914763288a8c8113268c1a98088822701c406840898a3a1dfc28e863d1a4606140c189070c7a04b42388651011203840868913033e1b6c390845b002617543cd8b3705d6166440287b906b62d2433884dd0b8e14a40898c1f0a3d201619c8ccc8bab18f409686db08b60f1c3288ce50a0e35b4558887f132a19c440284dd152e29fc2e387cb0a522c1c25287b90f8e175452e8bbe90ff18f43288a8d0dca2232044c63d030a060c0c3812d011221fc52184cf0356250c39080090f8600240e4863d025a11543288907028e257c11f82eb062a0ce43dc88a905922d2426e89fd0b6210ac30e83930a46252c46b495f8c7a19446728a8d120e0dac0a3879b0b0e262418a834f16c6257a4c4c03f13a610aa4afc01d066a045c0a8815501ca012c54488ba928718f4096801305421f0a4a0c6370a7e197243fc18301120614152887f0e41235e24b87c690ff007400485a30ca218f409682a30f8602c40d580b308c21b9432e887f11ae1e6c175881e91af18f43288671132a02cc00e8ce5151a161c45d88cd0a8a019459080d11a8a0b3455d487f8ca218f432e86e519ca2a34483812d06de36445378b9d0d362c0c29b854511ae34f43cd4089830a060c0c3887f0106022439082a1014921fe521887f001201f415180b090ff0a9439045d58ce2175c15f85d50642048c54d451f894a1f1c28f804b13191b6e466847a8a3f12941f687c7076a2efa28ecc5f0db618f469189070a3a1df411d82f305660a6c14f808b1af600440c4818d016202143c6408b801201fc04580b103161e3228ec63d0db61944672878b1a4604b42c38a4f10fe35ec00880d301be06240c688bb05ce0e4c1cc878908b62504159822d05360a7c058878d016610ac32e85b50a7e235c4ca867109ba171c59089fb0c3635f428f851d0b2603440948494928300444118085053602c243fc5870c7a1944672878b120e04b42838d6d06d60024120894105660a7c16682e7035a070c0c5878d12860384372865d12ae11dc44685b508d221fa4a1c24104e6051c18a834f066a091413f804b00b201041d387889283002403f808b053602c40c58d5c91af18f43288ce50b0e293c45d836d111a0a0413d847300a618dc53782210d3522ee5818b0f0a962ef42a3488d95620d6c1af835d06de05444ab8c5a90ff201454d46db98be18f4691890706d6051c43f81850db62cdc0d481a705660c541798941069d1b6e31e86e5025a0614267829d120e11c432889fd151a068c0d48183107e0ecc1c88587149e33942da888d132a19c426e85c711ae15141cc8b210e2e1b6c22d8abb059a0b541b9861d13ea147439c83eb092a012c4c4488d8c7a04b40c284cf098e0db414f841105ce0acc40a822d08c2250a43fc29d0c7a348c483887f030e060c0c2883f166e1ca451682f311120a7c208881490ff0a74483863d025a22ec1ad835f06ba0dbc44680e10306061441f87a3140e06140c1887e911b18f43288a8d053a241c0968ab102a2055c49a804b030a060c41f83910e2e116c4ab873918b61294235888d07d522ee483814712be201431e86510ce2171c14e812d08e2061c0c18185107e1cdc14f88bb082226cc56b8593076122ee0c1883f030a18f432886710b8e265426e827305ce22ec0cf81a5102a1184068861b0a520f9c03b495f8c7a19440c2829d120e060c41f8ce50b0e0e4407680e501c219c44ca8a8d025a22ec02188d707260e6438b89fd08b60fac2da8545094a2c8439c89f500a60b5414048d79606169c587871319ea152a45dc185030620fc43fc29b1656205241fc009010e090469a48058c7a19444ca8c250db718f43288a8d025a141c5588a970d7e1c9c4ab8a9c879b0f34337441b815a31843b88cf90f1e08043e287dd02060a740c2873d010e06ac26384cf103105a61a385991b19044e22d85990c3502be3f183bf0fbd02b641f80ad022602bc4028c6119f2106c31e8d2302d216144f186db0f3a1e6c3be829f17ae080414e88a1030a) (ReplayFast.packedGroup 6 0x31e26188b281230a8415280190f8602c42678bda8017031c048835306de0224005875b0f9e1e6414e829f0536061c0c281830e5e3114058810d010e09044f1886912a22264419400b8122031c283835306de0dac305877f053a0a7c14d800b0f06143426e86830cfe1a4c2f186050c1e022c39a80dd01be1754693408b8482022c159400b86b20d5c04883530c161dfc14d80c70a0e11c426a836f06d624bc00580110312063441180b10826021405986a70e46143428884dd087e1a0c33f86930bde1814227842b078e0ec2497c3530efe0a6c14f829d0a0e0dbc1b587350482022c28684dd0d0619fc34986050c1e0aca305c0c701220d4c1b7836d125e274c14f829d030606140c3850706d627fc305800f13c60b1e34982c70cfd182e14e8185030e141c23887a30722281c3ed8401071e020426981ab018a0334510858715c6143402c84dd0e2e1a0c33f83ed0c161a4a510cb370e520ce418a49ff81c22cfc1898cb89133019444c49e38b7e20fa4e9c091125e031c283836f06d614344afc4dd12bd2746070810d1367255c39c495f85360a7c14e8183030a061c341867f0b8e1a4c2f186050c1e20fc39b8575166e22244928411016124be0488183030e031c1b78089125e1ee4503851f016202cc1d3821d04560a945b68019065e045c20983390f36161c0a880e501da2ed438e81551176143428880590372340c22743a7933e0e9a497c0910306031c1b7835706b2147c497899f14421432497c013043a02c405986bb12232ed406c8bcb0d31147e16483a78d060b1e26e8bc4818f02441a98089018e1d6c43187cf0f320a7410cc29f0536061c0c2872f188a1f0c4e940c781220d4c1b7836d0112051c06382190efe1e0c3c9829f0536281c1638791181e0cc419a833918961df43d383a70d0619f447f8a6f09ba0714342878d01a62b340588797082606d4059858d12222a9c45d43a78b8e2a22163c4fd11d61a0c34285c70bd61e5c6ba8a7b0ef908661a98187030a060c10c87c90eaa1fdc14e829f053602c457b87bd169e0204120831506721ebc5178ae30096016402083a7105908660c2818706a60224238836b028e01f414e829f0536062c50387db0f8602040d0848108ce19046078331066a0ce41898245189606ac2a788a11296255c37285870f4e2b8c13d8399029608bc370848a8343281c3e18187148e147c27e89ee83171d143e189d080fb1ee4503818b0902303c19a82c70f8601f20c5c18706d624bc3e389b309fa033e1648682818f02441a9836f06da02240a3831706ae0d6445480c70efe1e4c14f829b03421e4406784670246062c00880d3031202c405986bf0e4e2b342798b031486008c0aa418b81220d4c063836d028e0c5c454877f0f260a7c14d81a10f22048c23380cf053a0d641ab836f01121cd4004801d0482022c56680d9148605440aa80b301c2012c02a80b100821e240c583a70f19068627e88eb0d061a142e385eb0f2e126c3c4858b1771031e0a3831711520dac0c381850306031c0cf81a10e9e048c4f1829d053e0a6c10c8091018e051c044831711521d3c091864f13c60a6c14f829d08ce06140c3835906ae0d4c1b7836d040a1f0c5668009082203640a8815501da290c02980b912be2cdc516801b0afe2e8a4f1c8a90e9e060c3e48205159a13746108013054202c23a7c1a1033e060c0c2818706d624bc14e829f0536278c10cc7550f7a2d3c10c889f048203143a7888893c71f0c00480490e7213f44758523092924be3e487c709fa1a0c164899f00261f0a063c091030606140c3835906ae0d4c1b7847113c627fc14e829b125e1d5457b87bd0162021c063492f81220dbc1ab835913c627fc14d829f0c9e048c2338183030e022456680d902a203840768a43016602c4497841094871afc35186bb0e4e1a6c5a884f30446284632a863693ff048c56684dd01b205440768c21043a0a84052869b01661a8a4f1c183030a061c0a3831711520d4c238836b01b2278c14e829f053627ec3aa8af70f7a02c41208979062a018c1a749fb8282133c0468a47035613f40868cea93c71f243e384fd0d060b242d7899f1486004c10e84cf016202cc22b86a30d7614a434d8bb5094a055c02787be8123022404881c903b2079c4f18089012207240ec81e706e2078c0e8814713f6244415a82c1057a27fc2408c0f142229ac3c18331066a0ce4625877d15121a0c33e84dd0d0a2b343cb8149029a163456a4a898bc61e5c53dc58d177129be34188ff116528460c3818500fa0a7414f89d1140e1f6c198808106720c4c0d58665135a28445178aa50f5d28464508587154927463fb8b3f1a821e8a03ec183030a1f243dc8a07066a2db405889d100fa1c824ffc1c903b2079c04481e308e20dac0a3851f14d61dfc3c18791053e13f447586830d0a1e5c2f58baf1732170c6ba86c70efa1c742c68b0100b2354228fc187030a060c4d9829d053e284450387db0102147c57b87bd018f06ac12089cf12f2031c444451f830e06140c1829d053e284450387db0102291c475851f0d0a2ee45f1801b13fe33f2523c73917220434674451f89fa23ac34186850bd635d464b858d11422f5c28f4a118fee050459f892e9367060c3e489b30f8e1ee42f784fd140e1a0c05889d10b5e267c1978a43001a0ce426784570106))) (q (q (ReplayFast.packedGroup 6 0x3b4478871d000e25b42e882d3089d01f61d387c880ef06440488077053a061403e829b053e281c0c387c3104e020c0d584cf1142003c2c380cf0d0619fc2e386851a42006a067c29f099e003c0c888a1030a0a74005814709ba13f42898a470d8a19f44ab8acd0bc60524520801a81070da40c183170a0e0644044847106d6051c18989ff06620dcc0a18481034101f60c2829d0a0e0644005836b028e061c14d829f0316190c03e8b29045a090459b87050b0e03645278a9915ca18bc1858a1b19ca1a942db85b50e32006c25e8685131d01f60c8800b01c22f5c5898587149e2a6430740778a0e02240a3807d0a7a02441b581470f72069c06787c3030e308433f82a503060034342801901620c1418484cf0106115c29480d108560f8c03b40918a0e06441b4808908e20dac0a38091053a061411d8141062e0ce419889bb03060a7c41d8315022e050c04080e1090205441b981a0882313f445941a5899e131c20841418122069411d8185053a09cc28381910016051c0c3818311520a6c14f818b0282002420884cf011a28b40d5801b03921d3c2db857f01b2048c4b081510616286c07680068283002c05887c305e2020444481ab0b62133c0a0865d0c5e25820d2c313034908ae4ae83a1089a0c8c5a8871c834b061414e8191167e0434070823b0a0e002c0a381870306067c454829f034a010c0238411051a25ec1498413145a0b340e881e30ada2f8c4fd85b7024624f44ae8320834b0a7c14d829d080220540a082f1127a222438b80a598221702048c14701220ce41988183030a1c540a184fd184102460c2853d0f72069c06781a51842029405081870121069e26e84fd0faa1f1a0d2cb530626043439080e10a7a1b6c070818704560a9415080190306069c0d284510162304451f83090f9a15b421585b707262ffa478c64306420c946a382b70c5e1bac32e85f705bd231e288847b142e055c01185f700bd183e5b9847680fb0c5c03e42eb85d60bcc29ec0110012004c39044f3853a0614200829b0306354c659406380c608f40204369811214f442484f306d221a2279c4710c7614f40448849001623c43da860f09e61f3c0e881e301c2052411d8989062a0dd415b833906421ff2279c0890a7a23c43da88491512219c463879909e6218c3e7823b145a255c42e8bf7106628dc5f48c9a91e3022429e8849001627ba2afc4b711e114f652189430c8213cc23380890c1e07442af853d159a052423b453d975e14f2521c9431072290c1b4885a9487250c41c8a8910b213cc42b868517b128861dd89a8930f306c05849439286261c2798a42930f250c27e8987144221944208368930f002c2b8860f03a20dd45d789870b6e170c5788b9a930f211454449438902250c279883d1512217c5fb89869513002c31f85330ae2183c0e881e306ea2fac4c44a43907a0da44304a21946e305c5108bf7106128862db8af106d127be30781d103c62624167837487ff08bc1ff48b391661272479c49d07b20f0a463c1d90c1d22ce6b88496915f01c41f6436980160da244cc4dd1599222e18687258616220a1b4c37706ea07441b4460f80160dda279c00b11150da62e18baf17350b262258510844716bc16485ea80170224111800b0fcd0b1e22c829d05f216fc0c2892509221ef2111c00b09e61f841b582c7001613cc3f087d90e86088c18b836906a61edc3c0829f0fb60a740c38185149a0be43a884590b7e1244444455f886624ba0d8c1b1157d13ce00584f30e860d4c3db878105361f6c14f829d010206140c387c3149a1d44267845719f600f4017842b055a0342279c00b0fb2141c044855f0fca183c5d78b990b861b1c3928703173613cc1bd8acd0292255a381c1b503722b32307c00b0abe1f943ef84fd0d06171c544800b0e860b3464387b70e061e043ed829f053a061c0c28205010229343a88457103d157e005874304460dac0a3868511e6302c475867f0cfa028423087df09ba178c2f085d5159a1f8c5268117036a0edc3eb855f06f622940e487810106044c2fec3510661157e05982b91441088e005836b11320db41b783530f6e1e043e8829d030a1d4411187e10a1a137433f86930f6e021c33f86830c0a178c30787e319660acc463879c8447226400587d10abe1f94283835906ae1f641b7836d044618b432986550cb611d445987df02462b3445784dd082a17f2459c4fd13de22ca111c3530f021edc14e81850ea2157c3f285070c8600743ec8089151a1f7c2338123159a26a40a8815509ba0394111868314861c242e380b900aa17fc2bb83ba951b157c3f284fd0d06171c544c5b7116715fc2fd4899801622643e8835706b21f6445987e09133002c3e8800b06ae0d643ec88990fca157e34288eb147a1f7a1e5c55f0ab20f2c1dc4223976a2d44111863694f720e44584a218fb226224e9c3390e2a08ec57b8314925f10c45c1883886d3079c56382b906d206e4286436981120da2479c6850cfe19f428088f29167079c2888ac7175e19844d680bf0ca62ec244cc5c3175e2e645cd8aff1161044e17581128c1704f46b9400b8016182c391caab1079182e0448849086210cc2ea883907f60fe41fa809b0132025427e868315de182c381878a8c171d340c3818503060b242d780b10f860a740408b1319da1c122eac6411705) (ReplayFast.packedGroup 6 0x359c3f4864306d213cc13d88ab048a0924406856511060ed41df8999101113ce166880306d2186c21f850b0a2206cc05d869d03d609f420386d8844b040c0348241107e07c44bc414f887a199c66d88070322200c3b385870dca22ec29f8545084a089412382e1050213cc2278a6d0e3629fc35c814f156913ce28881d309e5091e37486ed0d721bd40e98ab2844b10943728097048e0adc13e84f3089e1c743608355044913ce2858511029e29fc4ab8bce848f1094372827b0502091c441869b14fe1c7c0a78ab2887b336c40385071006204431e865100021d9c3728587149e339416385b7052622ec2a2842509e62c8433882b9087913ce5998a55197510960f280530a2202fc140429399ca0e6445d40518b22190412883b713d6052c4cc855d09ce18cc29d8539171a0c9c160812500a105be0398597052505760b7815d09310ece01c8425076513c6099849880a325fc45886bb08821a6402883d289c704c4504449b864e0c8c0da812a88af33042e1844d06b20a82226cb99175e170c4588b9b1a9510460ac80db16b50f8e1d483a515f10f6e32087de87af01545e343d5876a28aa1e5c12308ce122c3ea832712c20924128824d037229741dd8053176e1c221d3c57d19ed0da62e385e30aea20321a5c987038a19fa189c251198615d419382c117850c1645f8cb285bf1b041aa42db85b20b4445842c78ca6339a155c2230cf90a96272848c85432ebc1ba8377039a2e6a13bc78704721eea115c467159a121c09286e08433096c6aa40d781ae18da0e8c1e706a62b1c15c8baf0cca19845c985111546105c32981b909e1069e328835318e22ebc64a865e8343159c2b585e30b41062e113832e82e7082c6658000829719041db85790ab5050e21a8c630bb5022631c87b681070a6c2f5407d84c6326203bcbaf0e25002e04480770fce01dc1b4808900160d4c3cc400b811201dc424800b0f9e0a7403e83170106218c0f38091019e1ed42c38a4f16de2a643728bc5059e050c2da85bb1a8a2e9c0d0818b02a9050e00581e71482161c50b865d15822d0c3168bb50e3a2cba067c33916b9024608680fb0e5d022e5c58b87008101f603b80890f9e212400587fd129a020c43181e701161e9c048830b00f9022e04480770ffa051c3e7808310c62f1426e800b14b6079c2888379053a064423887b5019e231c11d80ed11e2045c091885d092e061424e84b70e5e0f5c1ed8adc81070a743ad821880ef01dc1b4800b06a61e043bf808305360a7c14e81430efa052c535879306f229045e282cd0f2e1374341867f0bc61814693808b01be1cd20a5c00b06d20d4c3bf81430efa2a643c5814702961e5c520858d05ae07440b9814f04fe2b6c5da85b70d760afc2fd417386d20d4c4f0879682970a7434288eb0cfa178c3624143867235d4198832f0f2a037c122863f0ae214cc5118a6e81070da41a9877f0f02002c23881470f06190c0a182730476020c535879306f22f1416688c714b6144426e80ed11e2045c0918791093a125c1da84b712fa23bc1ec8795052215c449441438f06190c3c5836900161df454c8587149e01f4186830b012207441b9869d0c51024654c8379059e25b40b940838a0e0da41a987830c861e2c005808904e602440a180e501da05246a38321064a0d2c12a814b0b6e15fc041414b8f2a1e5c46b8595129d050e1b483530f060244321800b0296069c1b4837303c607441a985070016045c091879109fa09dc2db814282971e0c321814b034f25a4192414b8f2e069c3c1409186d20d4c13986430f16002c1bc809101ca03b415082db05a616dc2bf808312c20c946c48791022e052c4b6879509fa0f5411542a186f21e5c0d3832102aa351c15b80b50dd60b7a0d3c11702461e44500841081230da41a9800b06f209cc28386430f1602240ab8151016a045c08f81230f2213f40d382d30d7e1c9c27a84bd179a0a8402780910f110a863c5827318ea226a13bc5770b161e54115c49b0f11069e3c588d711020aec15b8b8d06460f2c31a870908f2008c5a841a1859e1b9400581e714822f1413c805913822cbc23a871f0e3a1c6c1cf869b0d722b0427182aa83172c9c62d41438c02190c63a8bff155a08aa048c4a5092d020e1858007143501f60058a9915c901de238863b00ee01f41b58a07030e0244041818b09ba1f6c14f8bc50285062e341867f0d26181458b85e3062234ca0a1c36b145e2d3c1638693190a218433e85b714c5020e0c889d303ce020a048c7c903ce020c0f381830016147c3e083a70f3602c42c3821d16da0a9452080b3022e00640a88413149e03945da88bb0a221c741cc844e8107061418b819106722d4c38a89ff062901f603b807d01220a740c8836b028e06140c581e7010627fc0a187a283172bdc3de814384822ca2048c07d00ee02420a0c04901b312743a940cf8016038457b81e7118e0de2048c0cf01060a7c14d8183030e061414e81910e8a2cfc3d1809114d1033e14f829b0306061c0c2829d03221d5457b87bd169e0246058808700c6108c279408386d6257c5e2407d80ee0dac0a387b901060d3c3e481e700160de4321807d04520c54070815708ee18d41918277118d020e3dc827300ee1f24391853d030e060c03e821d054a0a8400c80b1082602cc06c81e700160de446385111222)) (q (ReplayFast.packedGroup 6 0x268213ac6530b6619720f7c1ef02d6020c1c0837f068a1ddc049885f054e1fe43ab81ad15f6012c14e829b01620344042807f10362a2a0d9c5f90c02177416c87330d4e074c288411980620342041c16b068a024c15387f9010606cc13a81ef10be1ddc3ca8b9309ba2a2c25c81190cfe219a08cc85f0f2a1ddc0ed8511087e2e4c33389fd09d21f2c20b811884eb06cc0c38a8b03df0a7c3e541b38eae06cc0f7827510ca1fac0f98203130d09d60f785ef055507be433865109e6020c0f7809310be2b7c28841ef880a10fc3e582f7170a18720d9c413080a020c15387f902d60d143bb809310be1e540ed8b930a2210fc4c7886713fa2ff427487cb023306cc08c88648367194422586d482330bdc1c4861d0bda028c0558212810705ac1a287770126217c08c840518be219c0d98795172613743e586810b7e020a0d9c413108216c432e86550ca61a5c379866506d606441aa4119823216c44fe89f710cd046654585b113fa219c261867e812705ac1a287770232216404986bf0f29024e04988650d161d5c103838903060bb208cc16b17ba219c15387f90c86144c08c86710b8e265426e809310ca1a2c1a187b1068a1ddc0d981c906fa081c3ca81ef08b6317c30e41ef878620bc02c815503de045c428849f092906ce04981b310c904662ae82a70ff22f74433836306c205ac049886506861ec41a2877710821d5c08c8275040e1e5407589fd03ae11ec53f8419058e22c213ac4a508b61a2c1c4852f09fe0bb20f7c0eb02ae07240d9c8e30f9504660b582a70ff2024c432868b06861ec41a28777105e227402c8119063e09fc16683890392081c0ab80eb0f2904660b583450eee0d0c3d8882f00b22b7c0aa409382d60a9c3fc83450eee024c091855f10b1024e08c86c302d60a9c3fc83430f621634283836b108209d40f78093064209340d941ef854e1fe40b5864306861ec41a2877702a2055402c8053003e197c4d4855c812709d408c86c302d60a9c3fc864306861ec42c68507068a1ddc1b588410aba1f542768327061617fc04982d103de00845a886d689db0af412485fe84eb0464361816b054e1fe432183430f62163428383450eee0dac42088590c72214413a84ed064e0af40d9815102aa1e9c02980e50d3917fe54782d900a602f40a986010bfe2ed42d9866d15a513b6283836b10820c645ee886706c22f0c13f815501762a3a13ac50706d621041928321049a2f0c0aa81b3951e0b6405e8ba2823305ac15387f90c860d0c3d883450eee210408f827510b218e42898bdd10a22bd4433836315222654338832502321e9c27685cb0e4906c608f8151036206cc4374275854e1fe40b583450eee047c1a187b10b1a18e442885b70faa1c0c0d989610642055413a8a1a8d8705ac1a287770abe216435fca710ab9197e1dd8a5d0e1209345d9455f8a26276229cc11f03960542289c65117ba219a208c7110ce10f6615b86c2848f038423d416b848e157c3e58513054e091c65484110eae14e443e87950c7221443f8885f02d61ddc07581c914ee055c61e850d009620bc26e83d911b114e61c2816b0a26028c055865f062a1f2c35f853904251afe0c882991661197e2be824682d7091c28982a70f9632a40b582711181091e28987570f96091c3bb863b8536332a2fbc68710ce0b1c52a42478f96144c3ab82470f2a149614d887c848f18e442887b1054e1fe42c38a4f0a2607241b5884101d6055c0eb8151126a012c0918a3b105e216431d893f04f60e4c1cf82cd070a091c42f84a50d161494513424794ce14443188b730a920ae42fb824705c118ee07589c508f5144e1c185130eae219411185b713fa1f2c43382e5038a1a0a29cc68b0d1214e4433455f85de1f2a29cc9db10c9144e17b87ca89e72764432440f87421a6a153c513054e0cdc20784f304b60cc460781310a722a02279cad10a250a9e2898337143213cc153840f8a26312c56842a78a260cdc50c8ad10c7218ec3ab871504be1cdc32f810d006a02961988d4d141623241c1820f0e2a2864207818f018e0a9c201855f014a0aca32fc9850a2518ee65a85128c5318e420d40ad801602b2289c80d0a26183e3bb800b0ab9144e19d85130f2a040c6b384f30629144e40681dd0f62144c2bec23b0f95144e19d85130aef03dc18a4513901a0cec0ee87b10e2a144a2aec63910a107460e88d168a7308fc39b44f389e61f2a28fc34104b6357c4214513862a041c39b44f58222040c428800b0eed13ce12082390e6d10f60438cce83bb13cc0ec877703ba073427a843d10a113d61a9858710822624167837506ae0af43f187f904f608b454044f386a62ebc6008587108210f44288d250cca18ac2dd87190d6e31c40b1807b033510f631c87e2880f16dc2c08546829f336c403814f0322200c32e862d0ca6195423a8665073e31aa0a7c7bb19b6201c401814f0b22335c3b38bf7149e196c3728292829f16dc2da84070b76053a203c58719b6201c1d08369846208964f8893e829f203c400843d0cce1f4c2d88cdb100e141c0a781470b0e089427987e906d2164c203880c89e70cec6b38c9103161e1a203c57504a2101c117854516ce11d2203c25111562c8413e85db016e101c396436999b6201c3e988010b0e141c2d88225028e10f40c88803053a1e1c06988bb0a8a) (ReplayFast.packedGroup 6 0x1ef406c814d068a04b41c984ed0e7a049c0a3804900861d340228177062a072411685110a1a0b1c21f841509ba0e641d081410e96255c26f83ed01ce1c4c2b6844b166d0366276815d029a004c00880090e7a04b420287bd024e1e1c3a188ad09ba036423b80e103c2029c0c8809f042e010c0228177068e1cfc0ba84b3078e1d4c26f8511082a1d340498353058e31c453641758092011424e40d98092011423380d8825b004c008800909da1cf43de81270092011409687871296259c3a9412d8026004400484ed0e7a26ac0098011001213b439e8127008e010c3a687430e42230439f858719ca11ec07380ef1175049e093814d0012004400984b50e69049e009800900221ef4202874d0f0e049c1ab83590abe04b43308baf0cca194c20c8bab11620dc447c412d8026004400484ed0e7a1e1c202814d0c86049c2af87bd09ea11cc2ae835906ae04b439a814702ba1d343a1853d06de05d454f85110a1a1cfc20a82c70b0e25ac5be874b09521d4c26f88830e261b1c5228d590de21cac2ed8575077513d6009800900221ef4276873d00920114518895709e915760098009002213b42ae873c8abf004c00480110f7a13b439e8049008a252c4d684f58ea60dbc66f4127880a190c009800900221ef43c384ed0e7a05340a38a5b02ea0c941918127164e13d42aec02b0ab9049e0938013001200443a184ed0e7a1cd40a6815d12961d4c29e84a9153e1d2c52b873e8abb0e8423d44f58e86002400880130e6a10143a6855d08ee11ac27a455d8e86002400880130e6a10143a680d509eb1a7439f8a9f0a7905d60ba8404824f002400880130e6a1014276873d0f7a1e1c3a1814d01ea296c0a3815d0e9a08b418a83470e7e08c44b5874b09521d4c093894b186215144cb44b583fe010c00980450e8603d41a28176816f09ec05b827c88971014356869b049209ec13e80b700b9053605480a7013e053431a8743089611dc14b444b829a004c0048011096a1d4c4e5815d0896128439e8405061a03b431a8a67001613d2225c743089605720a6c14d002612d400480110f7a01140a084dd0a190f6602c8cbf122a0f6413e414d82ba1d0c0a6844b8c7212da0a6c7430026272c2ae814d080a046c00480110f7a079c3a381d303ca12d43a9864302ba1d34250873d08961cfc2c3855f149e08bc34e8ae512da0ae413f455f880a1d3413e8a4f1475112e021804708951576009800900221ef44e584050c860c9419384b5057a1d4c0f381d303ca01243a68045093a23f433389d6896b057424084ed0969152633f860d0d05144e482802d0a8d05760ae88f70ea505763a1809f0152029c0ae82978c7222e20aec01302ba272c00480110f7a004c0048011080a1f54272872f052e28f227ac40509e70c2c58588f4852f002c3a3840512ae004c00480110faa139439784df09ce252c07280ed02461d343438759167613cc4b0862f0616197457a829689e7002c3a380130012004439786870eb2039407684050c861d344eb82bd064e18cc18585b70afe1524553800682bb0024276801100860114279817901c205fc009873d0092255c0ae875289e7004c008800909da1cf43de8049008601140e4850d0a22137421f84950ea6252c1c983eb07321d2a276c6390e85115e2bf8758889723043a04405940e1d121c0c01300120044056873c86ff1a2c565437d8cfa19fc4cf8015018d0b7e17e838885b3258c19642d18c76211a155c5070d250a9e32a8712852f16cc44141dd822e28220d9c06d108505966658165119d05ae0398349052d000600087e281071a1c1c588428003020c40687570002217c0d9886503ba1e540b5814704021f2c14e81850c72106c39b8867010e1a141a5846105f234420eec083101a0a9c0ee87b0854f020c40683530c7221440058777068e28c4070857d062906ce2ae8083101a002c3bb800110be0a9c3fc884101261e5427a82010f960a740c28737030e021c0d584cf053e2a2a049c35308ad000604182a70ff2024c321850702d6000434982aa82d7020c307880c812715740d980930106203415387f91082002c33087770ca619544d683470f622dac5d48665083205ac5d541b3810620341a987950f960a740c281870e6e0a7c0c189e31515024e041880d01260d4c3ca87cb09ea34c418a40938f96024c041880d054e1fe4420863910a2002c33087770ca619544d68bf7073e20bc5b581690f622ea40b5c2cf1161024e041880d054e1fe4420863910a219843298655135a0e7c5d54083810606cc432868710ce194432e816b06861ec42c382a70ff205ac32183450eee024c42f80830366219434388670ca20d0c3d8884105a20d841268c6d0ce20c8419184e10b4a0aec08d830b004209fc441814d18910b460b583450eee024c42f808303662194343886713460dac42082d103b607940e982df0d750b4615387f902d6190c1a287770126217c04181b310ca1a1c433865106861ec4288850d082e138427485b50bee111402980bf161a19c20d9c1b30f9507be32a865c836706cc32a89d8836709d40b5809310be0d0c3d8858d054e1fe432188410366093416880210b6e18042fd84430582222c19141b384ea17bc041809302d61a3433383450eee217c1a187b10b1a210416c81ef087e16dc0d942d9948a06cc2dc86c705b6))))) (q (q (q (ReplayFast.packedGroup 6 0xf244058c7100ba09f4122824b077d0f2617b8345180506761e4822d01d61f24005880b05ee067403c82b30b62165a1e4c0eb079215b4005880b0b821ebc41e893f073e0e840ce891703ae29fc2da86b300f506764d188630d0e1f2417b89c903390f26005880b1346218c34387c905ee17043d7883d145e255c42b83c9011e10146638c770ce50f2631f853308f6165c20c85b10b6a177c30c824b1445056640587c907061a4c6b3833115a2056413283c88c231a4c12f892d119d17a65bd8a308b8317a440587c905de1f841a183830bd2202c3e482ef0fc20d0c11d829b05a202843ac8ca9018a030c46c82b3053e03741c2818f0c22100c2e047598f9217a44058191053a1f843e48af719511d5e14d82f1016117a63f0875710c217a43ba887517f11d5e2f487750f921f8431c887502d2213c3aacbf710591d4e1a0815a8e9f166460945e980163034427437d8d0e31442f4837c8ac308dc12e827117cd00561338ad0801b003400a89850c720452104c20918dd01f61a0807d0ac201cc1e045e98bfe17a23a6c33d0acd176e16085da8e970d244c5474783060b920fbc38503ee0bb23a2c37f09e119ee047867a8e870b4c1ab8378825b09c409647418d2605fa39fc33f070d1cee1a487378cbe1cce09a832c8e4b02cc05847238682159a38fc29b016119a63348703826a02c237ac387058a06fc06580b08de70ed41bf887310b51ba61c3838503ee0b92370c2af0b62324a168c0b1037a0e0a157c309055d002600482d082cb00240b2452580121492052c009014905ce0048172869700241a543e380120f8a36cc00914f91b560048b588227002408946c580122012361c00918211afe00488368d27002466545618012158232fc009119118ee004889e8c1f002444845ff801221f22fbc00910350b9600482e4871f00241c7440b8012102a2f6c00911a51036004840c8803002420045eb8012211a2f4c0090fd50b9e00482e685db002417645e5801224322d6c0090fb502c600480b08853002443b43098c721f92157c80f0fca0abc18482ad05361792157c8530b6210a43cb87cd055e19743168a1714ce03843bc8345062910a62d68187139e2b3c214830900120a7414d8be31875179600487f113bd178e1dc8ab68bbf293c53f86e5110516e62db88528b67002420e8427010e060c17282b305361244058459f89d22a44286459d80161cf431c87508b37166422f88ae878709c41e1459792de198a2a7c5b70447270c43c40a58a9e02920b7c54f044500060b780008b2b153c479407d80fa00022c9c54f178115f65aa80008ad735dc00045699aea00022b3c95b000104a62a78128890b12140004565994200022b1cbd30001158665b80008abf264c000455d8bd2000229ec9210001145e658800089eb25cc00044f391860002276c8ef000112d62b48000893b25c4000449597d2000222bcbe5000111465ec800088972cd4000440593da00021f2c99d00010f162a7889c8787228c00043bf933600021c0c8db000109a6134800084c30984000425d84ba0002133c26700010dfe1df800086e3179400042978bbe0002131c263000109c62ca800084df165c000426d8a9e167a0d2c593000106862a7827082eb153c137415d8a9e09b20a6c54f0bd505062b58000825b159400040d98ac60002054c5670001029e2b08000813f153c435408f8bc60002024c54f0789011e2a785ec808b153c2ce40438a9e166a009c54f0785004643d800080131d0c04f80a9014e0a5c06c8049008a11c402387530012002c39d84a7092a13f41c0875a8013011c3a980d90e9a004c004804500221d1c02189cb011e1cd4103812d01ca03b40a6814111ee129428b86510e960e1c2c2834305261cfa0a6c753002600240088bdd0e5d04b63a380090022004c047873501b2081c0238753008a050447b8517094a1d2c63a85b707121d6417b8720811f011c02280110322031c0a0404380860114253820d068a05fa023c013002200240478787008e049e00584710835011e009800900221cbc047878700161cec202812d0e6a2af4021804501b208040bb83470e7e049c3a58049008e0e6c0d08756825b03640938d0b0e95049e005873b080a0124021874d0026002400884b1024e1cd404983530eb226b422d8b60824f1cec0218013008a2af4474408f88ce21e406c812d080a004c0048011024e1cd425a89cb0faa1374103874b06fe1d641b584810e9a27440d5808f07ca1a243ad8651134627f42758af50b6631aa047c405002600240088735096a272c4a5839312ae03b4372874b01b20dac321809f0092010c1f68451011e23640ae873e825b252c1cc84050c8603641b58127002600240088735096a272c09681a50dca252c4ab80ed029a1d6424089d102ba16dc39f8cbd123905361c9814d07321d2c0ae85990e7d057620284f3079505362028049008e05343a58bbb02ba1d5a0a6c0490086116c1f6412d880a004c0048011024e1cd425a89cb0faa137406c82070092011c2b6814d0e7e04b42bd858d034a1d5c3ac815d8bbe15920a6c56d008e010c1a1829505fa115a096c73f136216341bf8758824f29c439d80d900860114106834502ee22dc070893d0e9503663a1801300120044276873d029a057406c80e112ae1d4c254893b0e95036600980090022) (q (ReplayFast.packedGroup 6 0x25445843fd812a0ff2305c0950d2d179604a86a08bbf025436345a3812a1c622cbc0950d4d157e04a86ba813b025404e451d812a1ae222ac0950e2510d604a86a2886702544094431812a25b20aec22702b910be22a853087f702ac51c43f98e8a1cfa0d8c45d07d5054e04a812303620c4c0a943f5812a161c4b782c719ca177a1d6c2e7056508fe0a68103013e03ec08689c6829b040c04f800b021a03ec14e8768813f1d8400587ba8137026c1d683f5012a119c1a1863f066226ec568825b022e091404f8acd08ee11d426e84df01c200ac18a823f05061a0c1c185c7029a07242ac85a3081a144429d80d3082a220a1d6c3ad07eb06843dc8ca911820a7406e802f0f450eb604a809b0ae22b44122825b068626ec31f83ad10b614cc163860f0c16156c00d8bf1187e010c1e383b90e122dec53f8a1708f6106436343ad86860a5e4f08c7b0add026e1a18c408133091456840958ce610d43d78835086210bc04a86b31049025604c809b012a1ec43bb8824812b0a5c28e87af106a189431e8095109220940478585073234642a342978f5e20d4218842f0ada069450f8824813710c4217839315e6026c2b681a51621026e28e87af106a026c1d68c07052e0fd430f83f909621db4005880305ee1f021fcc7af106a10cc21883f106fe1d521fac08f0b560fd214bc51d0c2e157c14b83f590921c143288c4709f20dfc2528492813714743d788350842108c30b8621011e0dc44248651188e1bb441284a50a621794293409995e6116a04ac1a507f60fe41fa809b0132025431e86411092165c53d477795e6116c0d287af106a10cc497877586fe12941f4451d8eea2bcc28e84348eeb1ec44128af30c7e0fec04a809b01320fd41fc864114f60dfc32187ef0c7a21243d78835094a1ddc3448a050ee91ec63d786ed10691476342851c892b116c25584f906fe12541f183e88eef0fec1fc83f50136026404a863d0c821ddc42446738ae214cc31f86728eb711542658526886b211421a842f0b6e1d6a3d7c6390fb1147628e88488f2b0dfc5ef47938a560334293478b88b618823bbc4fd14f51dd6401800b0ed9193e31e866e8c9b02c417683710c3d0c4e326831285430d4c15044858c921212115c64f045519163228ce28c230d243084745867e07da323c64b17a90a9632382a48227028408946af8b321aba104c34904111a46254874482e7028c0b9468d895e242a283c5070d1914be28386908967141c25944b78a0e12da109c5070425085e283821689af141c26b44d38a0e134a231c50708c511962838464842b141c10a45058a0e141226ac50709a9025e29780968a5314a404b452d8a5a025a295c52b012d149e29380968a6314c404b420b8416025a107c20f012d07d60fa809683f307e404b41fb83f6025a27cc4f9012d131e2638096898b131404b420d841a025a24fc49f012d148e2918096894f129c04b44a5894a025a258c4b1012d118623080968a33146404b45218a42025a22ec45d012d116e22d80968a2b145404b44ff89fe025a28dc51b012d1406280809689f713ec04b44fd89fa025a22ac455012d132e2658096899f133c04b46858d0a025a266c4cd012d08061008096840b081404b468b8d16025a256c4ad012d1a263448096840f081c04b44ab8956025a382c019002e003c382475b8afe17e23acc37f01511d562ea88388ddb10c421786b38b0a287a357c2fd0e9519ce21884350aad1706288850d017e2e9a242c6710cde0d844fa42938b8e15d204bc7e10c72025a0acc5b7191d025e04b85c10f5e21842c684850f26025c43085b7109e0564405800b0eea1f2414e8d4f0b821ebc41e865d0c5628742a3822d07260e641cf882d0526034c3de80870729121604b886102b2202c153c5b71189056604b8861109e17043d787c9107a0a740ac87bd0bee034c41184130b1a0a4e2db8ac106520b1c32e869b054d056642781590f261f2404b88610fc2090414989e0855b0d140c9429381c203ac18a83450ee905663e4815905360a4c596818301610a4e3e4829d030a1ef414d829f0a4a0ab414984c1139d05663e4829d030a1ef43e4803b010e14940d585b302b10a4e3e48087035600bc0c18187016228545a74097812e1e4c3f087c9053a06140c3829f0f7a060c4f18b4e833b1e9c49a80e5052505663e4829f17c1025e42785c10f5e1f243f0819d06a6202c17b809710c60f24343877508a20e14075863f0af60cdc3fb82510cfa171c67840978f9206741a9880b05ee1f8442785ef0b821ebc328863d012e15ec32e829d090a051c1a2815903261fdc3de853302c609442ba80f70bae0c5414d822d05a22994455827d01660b8402e86af0dd912162e087af0af620f43ba80eb14e211ec20c844b88ee18c453f847b058e0e642ef86c70823092c3848ae0812f18f4328884f0bde3394163844b0eea03ac5388a7f19c22a6c0dc80970821112e3e4819d06a6202c17b87e1109e19442e08a2f053a18f43d7883d068a064c3de80d301ee0a6c34982d1089620b449d80ef0525112e0ce87e106a6202c1a283150f920bdc0ac884f0b820f1c0d28485076a112c41080c108ce26e20cecd2d109e06743f04597811e12720cec19d0eea1d541e385c10f5e1f2441e8a31135a19945d7866101de039c20c86530d8e220c51785450d56) (ReplayFast.packedGroup 6 0xaa42bf8c81073205dc161806f0f1110a663485a285870d1418a8145058605dc3f0803108510e36345838d0efd11162c3865119ca25043a243f788b6185a092c46f024a122218fc349102d053e0a78784863718e43b8415f8c861394617891906c6139432183611016147438d850b02be0c6c152848713320c7c31885cb089e0fdc5c784448637139418d836106c629742a985510aaa120a40bc2fd07051b1e40b87d702bf19445a3891906c60d840af891906c20d8c1ad84e50c8627f4286880b0a16169436384410246328c312415f8ca2139461b89fd0a161694220815f0c49205e1e3891906c20d8c2728815858e27f440585b70b762cca406c8b50ece0d0c3af480b901614322e5c5cb148a142a2ecc5a50bb119ae28e8ae6863718d418d84888907120c193455389ca18c42a984868907120c33545538c56154c5a3480b817a142a401c2d51699178e3e7819f0f3110c6091811f086a10c437885e28fdf2d446a383230236092434c47e1831202c23a3c2c70a4a16ec30784548d7703bc582460f8d361c14117830b13d114961638ac10cba18ac2a38163073e1cfa20fc2f500fe0aca0cfc29f0e8e14940cf841f030e311220fc29d011a06140c1872f007600bc159829b083e034405845258c1e1494549460f830e311414e81850b661cba2f8c23114a1091e4dd860e812313343cc40019306091c3e780010ef6002c4088399106617c43cc8ca9053a02422f8c0010ef6002c408834301d6285c2db87cf117e21a411d829b05a2166462145a78afe16dc5ff43cf81d611ea123c0010ef6002c408847b01c21f8210ec68b0719050e1db853307322e044d48c350aae15cc33b83cf036e0afc2d385f102850006123883300e6200c1c9880d0fde1fc443480010c7221541d0839f1016038458f881512ae11dc10e853510ba1aec27a480b848e20cc406800110151fc62cc845b07e51fbe1238833101a18e442a880307420e7c03987ef068e1fc4163881517da06040b987e1042d20560708b1f14fe11dc10e846b0e7d203612388330c722154254885d101a255c070880b868e204c2db880a902731e448e480d848e20cc2bf880b90d205a43e74803848e20cc31c88551006202c000c34700e615b42b8857f10d220343f7800104ba2c7c5f6818102e602c2000c57f10d215c42b68073068e000414a8c2305d603dc5f6480d84c22382405c4a9100b252c42e48038c7221541a387f988ea11ec0708c7913811fde1cc8b40848f18e442a8399048e204453c89ac8fe32a7c3e742478c7221541cc87cf0c7221541238ca888af09c413184568fdf0d1c31f8641129a098c48d885c8fd70afc0a147e38bbe356a3f0cca90f9d1f6e54987ce85270a4c33e47cb8af22dc23e1c20501611f0627d867a8c8b1394322407980f21f123bbc343070a0e1c0de865e8cf30d0c1c2838703f6197a2dcc23b0672098c13882f3051d0c06179892a818b07ec172838480f3031442a89fd00f2201c2dc82f7071219e40fd83008cf301e440385b905ee0e240e48511082e16c42da8079100e16e417b8777018a21543e086790fe619441c481bd05ee0e240e486490602084c5fe80b3019a177c33989b706210c06180871e8eef01e440385b905ee14941c445b98b721dda3e0c3450dd11dde06287768cf30cdc1c3838517420b9203cc0c510aa01e40cac5b913f901e606288550ca2106c03c87ab032a1e3c14e865d030a16c439e8183107d06563e18d8680f308ec17987c10f1e0d4c0ec86791b0e0acc1ad80790fe6033c07081948f83194432e81850b6232cc3e546798b620d4c10d40c5818a19fa1d6c63d13290c46173861c841f07ec10780b0818b0c440e284c30a0a0eb426e829b016219e440388550ca203140678b490fe5031631e87ab132a1f0c3c787c1018919e6172820f07110eb648980dd018a063a188c67d09860a7c40b81c5053602c4042829d09ba19e43ed8807075a0904154873d0fc2037c3c7835306210eb6261829f102e071414d80b1010a0a741d6818f0e7a031459187e1084227e21d6c4c3038a0a7c40b829b016202141d6885309ba1f6c40380dd030a1e3c1a980930fe6033c54087ab167a1dc21d6c63b07590c462e3822d04761eac64683110fe6245c2dc857508a10c4618883308fc303140c284270e7a090415947db85ca0e2414d86930bfe02c43b8878f1726083a3ecc0c50f891f2e14e873c8f17116c1f8463b8b7e16f440b44238b321e2a158c4fd0cfd031614e8b23030e1f240c2873d0482021c0c188190c760acc211829b05620314058463b853618ea3e4c29d0356061466e47c386a630040d347c1899e131c40c47bd8c821f9c42e8d0d12991ec622d81a5094a0dfc32687750a620fc44da8c068c9b1a2c10781fb0c9912561bf8bdf034a1252180c20f06020e223d7c3a30e0e11523bbc9fd10a91db626684cf098e025640c87c480ef025403b419d812a0672225c0950895024e04a809280a3025402842db812a0b6a189c09506251d5604a8a6c889b025422642a1812a0a820d3c095034d1d1604a88ba8e7f02544414719812a2e72389c09511011c1604a8b0e8ddb025466446c7812a279235dc09515d50b7604a82dc8d73025461946b3812a2e6a34ec0950d391a9e04a8baa8d47025455746a1812a275a34bc09515c919ce04a8ac28c4b))) (q (q (ReplayFast.packedGroup 6 0x359c59b415b813e0cec3dd831501c208fc3bf83531461049e3db809f06761efc093879b02b60c5407086da824f1efc3dd8127013e0cec00886410ace16140a141b386fe0e0424981c70a09044e22f811283630e0c1c28507041d02a62cc80a882e7117c66a416585e61d3a09ac9830f6a032c09a81b30362161c19d836b062e343442e8641129605cc0fc883302ca045c4d483b5162a0e4c2c3827f00960fac648843f14be1e620b2c33b05b205920d8c0cb0f6a04d40d9833b0f7a07e44198d0d10ba252c1c9817f06621ef419d8117026226a41da832f04d20994397806907de0fac22d804482ff02c464f820b036205fc1da8d4283f30cec1cc894b127221720d9c1b3073207e4253880483f306cc1e384711a1a12ca0d9c33b062e20cc25884a910ba05cc648879906a625620bec4e7174e147429a86a902c601720b9c2cf05aa32443cc8d17171222b209ac1351a3505960be817f020605cc10b415b845a295a09ac13119b1032e19d8a0e80fb0d0403e88430f6e032c09a815a8197210c3db807d041601b406580110fba119c1a084b10fae04d40bb80e112e904d60368341014208643ab820b02620a143a88263185601fc0fc80d081970d04065810901f21d440d98165026a089a0fcc45d050d05960d980cb021203e43a8807d095a0d040bf81f9044d033637385a2819701f42568341019601b406680b1026a07e40bd40cd8196019c1a0825f0f6e0a640b240cb80fa12b41a0817d17da04c40668283068201f42568bed0302082c05882090f6d03262ef8bc8815301cc258878a80fb00444988135022e01f43f380cb016208d4064826301520ed41524235802201f43f384e50c8224c408b83410469032e008807d0fce13943208931026a04c408b8341019608d6244862d168e1c8c32285cd19fe1f5a065c01109020d04065807300ce0f043eb87510c8a145a065c25f06820a543ab87b680fb210c03e89310192098c06540c9802208d449881310902012406487d7186a0914065c2850f6d03260368341095e1c3c1f8875104b6032203ec011046a24c409a813109020d043a4807d00e612bc1378843019627cc066c2270ea1032e2578073019603341f58393075223543a8822d0a3d01f600886410ada199c4988135022e12041a087d705121f9403e82eb186a0edc1228b77091a139c42180b300da1d0414685a519550a2649885ef00861edc1318843050b04d4098834100da252410c8750846b210c0a389310fba004420d87e70c82045c09883410e2a1d4411a87e511f6137434185c70f6e25241228c1504c508d642180a3028e24c43ee801108361f9c320813509020d0403e80490ae2050c3eb859b007e1b0a113c2190f6d05be2b88a3482cb0ccc3a8415b80da082c0bf401192663524008410788c20342008c34102b61f1c083834103661b541c78011051a1ccc3ab40118f8e06cc0088107007a0d04104826302ca1e4436c8229030230ac1f0804282cb1f1c11381b30022098c0c88039818e05ba008c10700720e4c1a082f3002215c429989d50a8d041e142885b0f8e05941a087df10863584083828882cb08d40b242858f8e1c8c2f782850682010c03987df141e086451480ce851301fc03142858682210c050806d0f8e086461587530e7108a61a08668844f00dc404885d028e18a43ef420985c60d920b7c16f0d0505860b0871682cb147c17f884282c30a743df408380ce30a201bc289006e0a2c1a0828502c20e0a01bc341044e246c01b828902ca185c09882290106038401d89b2810705941a08229006e0ba430b8131022e089c3a68289045a082435780830b9608f417d87c6841305941048341030207fc1448617026208a436a82e90e9a012411387330cbe0a5402183eb08ca100c0c7422984520a2217dca651a3e20ca174c341041a089c3998610850f11840214283847a1eda113c28904be1a4c141403786820a1c1748693044e0bec01b873d02620cb414482838506154a01bc28705f60ba434982890e9a0d0401f803b006e15e42aa81350272197c0588049103e0e2c29084b30b361a3217dc22705121d341a089330e361c0c01d823d0af2045c09a865f052a09143e382fb0f7d089e1448341044e1cdc472470385121c0c141873a8e071c6c1a08295048a1c0c3a689330e721c5c1a08ac905f51c6e3a6893300921c0c1748693068212bc3878bef0bda197c472428785120a1c68246178682185a346c049007e00ec11e87c5095e1a3438d820907d61074232474196321fac5bb471b841a12b40c04703826203e42bc4617919e1d022bcc341119e1a4c0bb428585120d04142832c85f70edc2bc863f16310a260b282fb04be1a4c1a0861702fe0a241c1461785f6097c3498341026a184632f83828aab1a4c1a082090e0605ea17dc3410e7615520b2c16505f6210a0b2c1650aa5172e39c87170c8a1cba2aac6110705154e1a083828aa3082c0fc80b0890f0a7c567425d84ba1d62242c4ab0907116c29842c385861e0216fc68b05bd0b0e161875d02be18e43c7800b0efe27f409187850ca216c42db87970d160bdc33c83890efa07240aa805300b21e2422d85bb0b6a18742e3848485871e041618785071b051c31442c382be1e041a2820d071a1e5c24083170c721e3c16180e112ad0b0e1a283830c721e3c18a822d028a) (ReplayFast.packedGroup 6 0x2e92133c1cd0c49099605f875484bf0d5c3b742438b8e2bf20ddc87104aa0d5c5c641b1964e0d64192418983d20b220b8c9e71aad027e08f84e90375008e1d1802b0046055a044c8a90701017e2fc82bb05b900c60188088809f1614321815f14aa0d84270867108aa0afc2eb86f1194a0c8c1de830b0d361ae402783d080770b1c32e85bb0b4500c63db817106d600c43dc809f0f3600ec0708643036208b4014822f048611cc1cf85430a8a017c34d8315068a1d8407580e50c6e062433140e58ca6195422a405f81ca039c02f8760848700ec0d88029013e1e6c2c3823f88ea082e318846b040d06c604f879b0b0e00ec4e08475013e1e6c2c3891d119a0e641cf803b0056027c3cd858700621ee432189c102e216dc2da853f0f9a082c0d880e501ce054c3b0877f0ca20d140ff8d690f9d06c604f879b00621ee412682490f9a06c4321869b0d4a1cfc396870d0caa17641dd863706320c7433889a90f9e14f43e3420b836223342db87cd034a16c41cc803b0056027c3cd858700621ee432189c102e20dac0c5827b04fa02dc16684050f9e11144d18b5103121aac075805c836305c41b580310f72027c3cd803b0c8609442bd818b003e14cc2ba820708e60e7c0d8856f1156241405b8b210b6a0b8437585df16a22842103cd790e8906c601887b90c8600ec04f879b04a215ec0c5801f045e1a6c380857502e20dac2a289fd132e223c19381b505820d9a00fc01f005209f20c5c30d194d05c601887b9013e1e6c3dd858702e22c0c23a863108d6058c3a34171813e1e6c0c584710016106c3e780310f72190c1638587007605c4015839f119a063432e8ac10c5e195439f83fd01aa1cc4192832706da0d5c12282510bba0efc2fd87cc831b11cc015853f0cb6054c31b80f106161a520c5c4710016106c3e780310f72190c163858700762ebc33288f5135a16dc20c802b0f9a168c3a380d5064a0c9c1ab835904a211442cb8ba90d0905c601887b900760d4c07780e7175e161c3a3409f807600c43dc81710f76027c0c5809306a634943e68baf0cca26b4329841907262334039818d09621fc20c6c5e50e4e11c40568887115a25645b581e106ae170427b418b813e0d1c13980e1031505c601d80e1068605c42db857f102505c61a18273007603840b8818b862a2cdc0c2877e831300c43dc830b161505c61b588bf0f9a0d0c139803b01c200c43dc80eb0ec2062c3e78385130a1a2c59b815f031a1f1c0998c5305a2062418f83e50a0a06842ca89bf02e20a520c5c36b117e1f341a18c028077285c2db85b50075054e186890e807700ec3cd80310f72161c5828a7f08ee11ac3a3403b831611c401d80310f72190c53f8aa108361eec22a81530d9e1f343b085b1117e1b6c11386af02be11dc122846b0935062e3e787cd007600c43dc864314fe2a8423d847712ae11541cc83a10c6a11ac3e386cf0f7e1a6c24d80310f72091412482530f36023c25a41538c6a0c2c186840f08f1017e6b2877e807716d453f8147013e002c2d881530f3616dc3e688bf0076089c36d403b954216dc0a9803b0ca20ff437d800b08f619841d0805f03b60d520a9c5b700621ee401d8aa108aa1bc42ef86430f9a06c40c5893d0246054c51041b18b0e2c1432183f514a60c2c33986968317051c04f868b0f8e161c01887b908e2190c23d844b0f62233201dc5b70f9e1f340a3837d013d00c601d8031066e1eda01dc03103161f3c01d81fb13b61f320c5c7b7007600c4344817395a2093c198403b80761efc044803102e61f3c3db8ad10662093c343854f0f9905ce198817304861d820b9c32f048a08fc01d87bf045a02240ae879b14ca098a0aec591157100ee018815d0ec200dc3cd823f045a00ec3e78587123a16dc1be87cc807700c40ae87610076090c504415d8662051c607823f045a28640c5872102ba0dfc279879b065e0cc41348d4d02b21f340d2817282bb18fc24083c7047e08b4018836b036209cc2bd832f048a057413d80b7056a14cc48285590ab617cc37783b88363286411f8b370f6d00ee1038031007607e43e7403b840e1294018803b0d161edc11f8a190f9a1944333822d00622b4459b82450b1a09ec50682cd04d206c201dc03b0ec2022412f8030840f00ec3e38761006207ec3e6820b011200c4344838714e2081c3bf41fb8d160e1c0fd838484bf0e1c1c281c9041e081c162877f065a03ac48f403b847e08b40448031006e12c465a820d0f361f1c320825f0d161f342c68383059a0fec1328307058a0cb40988a03047e00ec0c5872084cb119c25880a300de05fc576818084bf08341c3423f847e1edc12ecc27062908fe11f87b6849f1bd41c241fb83f60bb2121c089022e04e4694423f862a0cbc11f877f021a1c8438a8cf304cd08fe18a80e10112090c3e38467047d090e0c8832f14162dfa11fc477011108d63458ae8844f1a2c21141b3894206ca105c9db0f9d07e634482b0838f091451a8262811302243e240318f6e00c431c87c482fb099c0d2875882b7175c127835d184a17d433a412784de0972018c7b7024e0f1c04f833b0f76002c238815b045a071c13988850836161c3e78d0d065e062c19887c7048a090c36a81170c82119c5a280b704f609f40188acd09160b3c56284dd02fa0ed43e6854909620faa0e3c09f02b6)) (q (ReplayFast.packedGroup 6 0x3b6159803081bf16f401840c7847200c2051c2f1006101a61798030808b0bd4018401590a6005400d877900d2203c05287b30b0e00c402287fb0176028c3cb40bb86a61aec51880e701bd028e10080ed098e133c2434045814a1ecc2c3833b141e31f4686885b0c82252c1c983990a8a20c4258817f0146159419780450092091426d83ee80d31de400d80690ff608342f5803080d31de423488690ca2339431e80a50f66161c1a289fd00620ab40348369014a1ecc3a280bb01a603846c2831480d316d43bc80a50f660e841cc853f1062054c03485e50e7e1b4418582490c6e119c24d4069896200c4156820d068a29fc0708315051605ec6c2806f025e1c7a00dc01b101e1de41a280a50f66161c3fc839910620e8422282c700620ab4034895714fe11dc42d845508d61a6c06388d080d31de41a280a50f66161c63e8031055a1fe41cc88310742038418a8d8501a6031c42d84e300d21fec06fcbaf0e8d031e05287b3196a1a4425484f107521fea034c4730ef20e64418806901a6138c3fd818d018e102443640698c7e1904348885a80371de405287b30112037c018807706a61e5c14e8185003600741208087047e0e4c1cc804100d220c203bc2c7088a2fdc33289ad17522ebc03b87550a8a0e842ef86ad0a2207a402e82cf0501037e070810312de3472044c0a5192d005605287b310a6002c40780890ff60cdc15780310b0e293c00a879701d629c405d832510b6037c19881f9022e2b6206fc39f14e2216c005880f014a1ecc43489fd058e151419782ed109609a4107401590a6002c40780890ff60abc01883370662005406f838a855f029442980890ff6002c407833719e5052631f857b0bbe1cfc375824b0ab202dc13d8b2105c102ee10584788113214c05287b301120c9405287b30c8609442bd8ca50aea05244478b8d06420c2c2ad8123023e0ee428e8709057602ec34c4149814a1ecc32182510af615d416081150246047c14480bb80161e9c01080bb0cd504561288ca5064e0c2c08a8bb5164a1a6208ac2c10dfe1c2400586330ab60ee43ea866d03720d9a076c59b19f9022607680a50f66214c3218147055e20c4182885b094a0c5c04440ed822a214c07682af106103b643486430ca2167c07684770c6a0c22076c15f10b61b9432880a50f66190c2cf80ed065a045c0a4850d09ba13b2196cbd10d3a0cb419042af814a1ecc1928852822b02943d98853022a1e5c157832510610abe00586430de60aba184c6e50c8602943d9800b0b0e293c22282fb0e8a1514212869d0a421a5a157c80f062e02941578187030a060c181855d159e00c414e82e500360904492430582460f2c4d4830b061a0eec1ee8709131a013434c411590a603ac53f86e508f6031e05287b30b0e0e843a340a5860a1e5c05280c70ef215e408a880f0e9a1fec321830910a603ac3f28a170a72255c5508a7f12de145c43482c7153515e61828797018e1de43f281db04e618e4429823b81d62e5c23d41158b12031e06387e4814b1f940528779018f00c41a3823b03260c5407b829d003502963f280a50af2203a052c147060a0d0c2d28315014a18e4070885312ae216c06e81a11152031c08a85951729029618a825d0c72045419889bb006a029460745ad853a00c22d2c23b0061166e14e8be28af3002c2cd4081810200c22b7c5ad00610c162b7803106d61b840c2829d060a006a2b7c56f0ef215e4407459b8c72214a2c4c7790af3002c18488528adf1f942b3ca9f00610a6e14d80308aab03dc654423d847a00c22a9c7e900221e82029c05313ba2c322a4c8930061150e3ae81230f2111a610686890a8510de23484370da6168a2a1c345070d14ee319853b16d10b9e17380308a7b08341a2821d843a00c229ac551085d149603c87dc886b1ab421a452184f602dc15c866a8a3f1c2438686990b2e007c529418f8bee063a28ec3a700422d9228bc6890cf11416205876689ef13e429544f3959a071c53944e988b6069432644e7876e0fea25ac5bf0061123620787710c7e19043b9848d0ef218f43bd808f09421ea43b544b3939a00c2250c1a50939123631189d88903090401844658c860632222c39f13563392207c6390ec5102e3148762880b180415d85f88807225401843fb8c7e195a1bec45b06f90c46188803087eb01f43e843f189d225fc2cb43dd82462ed41ee43e7897e025a1f0c34507060a6c34943d18032003c00b8390877f1dcc005884c87530ed452c43a38802102c269438b97c62a1c00d43818b1626921bec551012d0db62c287d686cb061c680429f853e00c21b1cc6d1016157a1b0c63d007613846368814865b19241b186730d3a2eca192c5890732293c11f43198b6e269217bc2f700610c1e03d86b70b450bfe4058c6d16650bee37282ef83de1492176cc2d01d629fc174c4250ea90b8e22d81a50ee901d61f3807485bb32a401842d985de00c216ac0fd0e5d02f602a83d3017a0552090c3b70c8e123423681210c490b2624f8492858b01f43b142bd89c22dd20f4c1d503d2157a12bc2bd04ad0ac60fa87c2854b1b3424d42998d8e1f4214ac2610e95027e0e98363013d0a2e258820d03010a262c3864304a215d452c8ca507721c243f7869916a20b041178327016e10c2143c5ef117e166430c42858d0e1142141c5b70afe) (ReplayFast.packedGroup 6 0xae0228382801b026c4ed8781013603c43c2800b0eba01343c186430b6e15fc00681ef1206197413a8c7d088a18bc1a385a303621df416d859704be17ea006c79901e21e1404d800b0eba1e0400683470efa0b5c2c6804d0f06190c2db85fb0b8e03dc34184dd005604943c840f7813603262c680c78b6e0bba006c0f10f0a002c3ae804d0f02064c006877d0b4a16b4063400d81361e042db80c90afe1e0c16b8ac1065217ec2e38683001a1374015822b0f2103c63c0809b01e231fc078878106860d143be875d036a026a078c57f013503262bf894518f631ca060c26f00e6049c34885ec81371e5c060809a818f15dc39a40c1801a1e5c06082850f310306328865d0f02031c3be83430b621e5c17e800d04e216940bf83e501da030416840c78f2e031c078868b0f02003417b81fb07120d1427480c881e31e0406380f706d61e5c07887990ca218f44d1859f18d20d8207bc58707320c943fc83450eb903c6006828481931d741928788818f1e5c04dc00d08e21e140568799011e0a7c04d84d5018e1e340428683038a0672042c4b5025e1164042861b085603b40d2803f0761031e3cb8785001a11c40568799011e23fa04dc29f011e1a1433d834b09f612cc3c640778b0e002c03b405184a215ec010827f111e2d4436b86cd0d560c34661800b06f202d40d781ed00ba0144095401b80d2108a006c00d0f0a002c3ae809b0f061e0406383470efa09442bd801b0c7e14cc2a3851315820e7c06486550ca625bc0c5873e8193006c32e40c780361e04062c57118f9026e0068785001601343ae402b89ba13f45a58798803700343c2800b0eba00ac3c0801b0efa026c0268782813715ec32d863f0a66058c0a98747040e119453f402b8f0200343c2800b0eba18fc33089ad0c5e19543298a3108321794015804d0d9616dc07887830f2e03541938bf704a21e240b4877c80eb06dc064404d8f020cec6b385ad0326283c0c7401b8b4a0d1c18a8193009900363c0800d00360d0c19b83450efa1e0c3ae82c3064a112a00dc01b13fa003200dc01b0b6e1e5a00dc01b0eba17bc006878106d615c429985b50b760bdc03a82dd062a1df41168481018e293c39a80d3029207ec1c181c917f901d60708a7f07fa1bec070836b06aa28c200dc2f70035013607b8d7e80370d9c3c0400d801a1d7408a8799018a1e0417882970035003608a8799018a1e04006878301362b44198877d0af6093c3438234801b01343be8317028e04543c082d90b4a0b7400680e112ae285c3c885b101da0a740d08735051a0a3c06d8129018201d424c404d8f3203142bd804d046b1e5c0dac5b705f504563cc80c50f020d0c19b83450efa1e0c3ae85750b8e01343cb829f167617242e781150a061a0c3c684dd0826143425e81d30c4904563c185750af61d7431f85930a860452062c7810d1203141a183370efa0a4c3c14115822a330a062c689018a0e1a0d9c44902ba32fc15b866a833b0a6c05840b785361a4a029c08d03550136048868708a20bdc048868706d617bc2ba80b700a6013205bc5c704a209cc2f783c700b20e9c1368afb057619ac30f8c770166118a029c6430af615d417b80910d0e17bc2e3825106d602dc4478327036a0b041c486810d42072426e8052816f094465286330616156c05b8afb04fe0aec28f866b0772048c5e840b784a218cc2ad830b0c6a329413c851d0246122466181b9062501362bd82510c862c8413e80b704f60134170843117661baa048c091033a079c40881db0bc502463f3819d03661ed404888110d16161c0e4863910aa293c1928833084a1e6411a8a710ffa217414487b08123072404841b3833a07240d98811012307640488799001621543ed85ad05ca0b520d9c19d03920b7a048c00b03b2024442a419d858e067421e8511082e105432e862d08ea06ca0cec5ef0fce10f400087b5033a06cc3d385110dca1cfc2c38325045e0ba20d9c9830fcd067621e87e7033a1ff428684df10ba18e442a800b14fe20440708337062a031c2408a190e5d067625c843d0fce00043da86550a1a137c25d8587036606744c141b390ba10f43f380010f6a20cc22581b310aa002c53385e31021112e2c3828904a217c221ec7e70c72215421e8799084b002c212443d8fce00043da80eb12ae24d423b847b10ba20cc313839305c615ec1cf844a884b067c40841f783ee0e1a20fc45909a5094e129824b0f3d0fbe3b5800b10510f8605287b2871700641c543dd8ae215fc17c80148797161c1cc8744879311ac073847687771fa43f9800b0ec90ea62db8b9e8717005c00783698b3a1da207fc10b01fd00c62aa803086cf0f84018436586ca00c2041c08300610826104803082cb059401840c5818a00c20cfc19f00610cb631d803086131f240184301860200c2182c41f00610be62dc803085eb1ba40184193832600c2156c2ad00610bce3ab803085e30f240184009801200c2176c56300610b9621e8030856716cc0184219843200c2067c0cf0061018e0318030855f278c018416982d200c2154c6bf00610a766578030806700cc018428b892200c2134c949006109066158030847f1ffc018423991da00c20fcc2e50061063646c803082ff2374018407f80fe00c20bdc2a9006104be17c8030810f021c018408d811a00c2042c0850061)))) (q (q (q (ReplayFast.packedGroup 6 0xb4e1da837f10e62022166c00d01610b1666d810285870814145852c8577037c18842b5840208a2158c5c709ce023a157c4b51495084e22d84850b32149c0e0808d05d626041f141918322084a10bc191042d0aa60c884d6842306441084215832208520fac19109a900360fa800c840b0814006428d899e0032145c4c7001907c60f8800c83e707cc006408181020032043c08700190406080800c821f043c006410d821a0032101c203001907f60fe800c83ff07fc00640fd81fa003207dc0fb00190976268800c8347068c00641a983520032120c6670a0d08ae333852e808f199c02340018d060002114c67d0001089e34080008433140400042098d120002100c5e7000106ae2f08000811f023c000419b8d0e00020ccc59f06c505c62c68170830f16441ec41438c96050a0c2c64b0f95060e2c58cd282f7160418c417389620df209fc33704b902b617e822680c701fc0314011815a0042081c011100d03d6266822b0cc9015e02b880281430ac4006409589960e2a046c4fb000101de09f84ff092d0186262838a80870cdc0b9403981420bcc03f823d01d90076008800b003a189c246847708ea28cc0708393001a06142b785ad05521d44040806106ca010420e828a803b0044005803906a600343b185ad05261d4402182c7003a07bc03b85b7048d01de2d680f505361b6404a887e80871114008401d80720d4c006801100161d8c2d680f50b46010c1498751010e060c03b82b5003a1b640d54077810e1bb42888379087e0b3414d86d91a2202c200ec03906a600342d680110016168c14987510086177c3558763056a01dc04a801d048e023428540958db2021c0c180b105ce061c20f8d10811b13741b585ef1ada0aac03ec67f0001007601c837306a60034008800b0ec616b407a86d910fe296c21f81850ea2007404381830162061c0308d1109a604bc0518421048e1e74020858d088e08b42d44077802200e41a9800d0b46010c52d800b0ec614441bc82cf05a60adc3ce875500fa1f44191863510f1010e008800b0ec616b407a836f030e0a7c288850d149a10fc0dc808d0306010c15a86d9030a02c443f840108420184688817b0081010e2cb80b3033900e600886610ca62ebc33289ad0832168c01c80430fa22dac1ab86a70dda23e42cb40438022002c3b1866500fa1e742db8077002100e63308baf0cca26b4317865308320ddc1ba85df0072002c0f482cf0f3a0b143e8403986460adc0f4401186d602543b88011007200343ee852502060aac100876d061100e60088247012a1dc40498c670fb9004600887ab0576000401c800d0a4a1a14012c35303c231c40cc819b004a2ebc6008c59060d00e615d80010a4a1a1415787dc802302543b8821900720b7c12382d9002216b412380690e7a019c11e81a105190046034853306820044104873d00ce08f41468165048a052c4144039812a1dc410c82d90bde0b0c3f98209008617bc15d8039000108261a0871480870d0439e899100ce08f40438209008208a436c80a30482207c1ef804285b31f741a382d8843302543b8821905bf0d1c3ee42198432019c16887dd05b316942bb42198432091c138817f0fb9086610c82c30fe50b56034827101050b462d6873c84d3060c00642198682098c4218333014201b413482190e790b0e3ee856701260032160c23d00810256160852506d60aac3ee82d1030e0b0c04a42d1848e1f7415d8001001a0d4c04987f305a22cf43d542d1819e15a406e80388587133c3ec42c18a4a1f7415d80010d0a074400682af8b5a1f640c284c10e7a134c0c182ae85770dac33385250d1e17bc29782470a4a1a1400086510fba106c0a382bb1a4a003215dc7d9098e133c159c29f07150a863428000852f13f40004293830a0032144c1ab00190a161a281f684ff1a2c3d8427b866e07ea13ac3030eb1093e046800c848f00543f242358ca22d1a115c35300190896264800c8417133467c800c83db061c00641b7867a091a0dac56b0bf906be2568534833f0064007801707162a141c880a8831f0f843d5854f0f4905de0a787a082230444006414d829a1e82029c449009d009e0bb87a10ebe014c0068d3f03b603ac0cb847b13c2009a029c29b0b5a0a7c0c88187030a17fc5eb8a850e520acc02941778ebe05360058d3e82930e643fc41358f820002095c20100190416082800c824f33042e1844d06b20a82060c4a90181000600087e680df13340064001930600043da858700de20cc092c3990123089423a8231041501be09388110b5a049431c8091055a1cbc1a28b1f05361a4c3f0806f030205dc25481448123215400087b50b0e1dec0488869033e0034094c3c9018d049600087b5024a260a093c0010f6a161c1b5863910aa002c3bd812710d204a4006814d0b6e16b40ac8b9f05de08b41c980d30e5e021c1ca4129824e21a4000863910aa002c3bd813501261ff2093c63910aa0004005877b026a1ff43da8587024e04a405d800c8253002c3bd836b029a08043ed84cf098e0a7c622412780021ed42f7863910aa002c3bd807706a60034201856e824b0cdc092886905ee02443bd80b70705049619b858718fd03c61b58349116a1e72006c00d01e21e3a08ac0b7047103de345820f0a9103c631c8780813706dc0aa407582b62952026c0750915) (ReplayFast.packedGroup 6 0x34343f44207852e01f206ec4b10905014606e8051029b1d7c0a2c14d0f390376028814501ba040c31c800d01ba1d8c081806f111a067e07e810f0b5a16720bcc29b04d202c404082050512043c0dd40dd80161d8c1748081040a05e42d6828901ba04341b4417985160a34159414580a205e43e982fb028a0a84145828d001e0c640d581411012252c1cc880108b60c4410c8226833b0a84298852b08c2086415a80b08327023410082bb055e0c420bcc193101d05160a2800d801a08140ce41458b5a04c616c82e881a30c8c332405180a2040c31c8105040d0146098812b08e201440bc84b1028a091c40e80d0828b0a8422d80970a620864046828d001e067c0d5831081a304ac2bf879d191608b414d82e904d2327c040845d028a090c068417980a21e941cc8445160609ac19483990b0a31d42a681790a8d09ae1cc8b030b0a11c4123881d128a101c2d38179963600a429b860b0dbe08ca028c12b00a20a840bc84b108b614c404b800f04320b9c1888201193e0b840584179920e3604135822d062a0cec194832d0fda15cc0bc432d81e60a840bc82e904da1184097861e84d709ac194c5b1054205e4174826d08c204bc310426b920a05e604782a1045101462388131048e01441358159045a16dc16b85870bf6171c0a2cd81062a0cec258812b053609a464f8179028a0a5c000426b934e081e095888d05160a3414f8a4c837716b4149875080a316dc16b8587028e16841038d8102b208b418a833b06521fb414d82690b5a17ec13580b10b8e02cc06c8251037601440b8835908690ca62db8b42840f16dc2c387f70fad04c63d0812b0fa6360431c81030326203c15082070962116c0988531012e1fa4007821901e60c42103c80107321e842c3809082c718c42358163040d064e3e98639020616dc0c9866484ef0a2411bc29b04d208da0c9c5870b6e0c8a098c33b1a36064c18a813104ed0c8e5cf865d058e0e7c32a842885eb066c17a43098b6202b2109c01b00e6003c10987f0860708640b942ff88b612c4114807d040206ac10c808d07c635aa175c13905e107c60fe81f103390ba6134819c8593080c0f9819c80ff020414481ed0526134c03f82c8859709a40fc42c98b5a0e8a062c06f095a0414062402b868a0a6c349802b0fc1093e32884e1030503ce2e38328800b097412782888007000c00280f28493092439f4275834a09d214ac20301610a3e03b86c4830f061c1dc4237810202c20dac4ef09d6165c01d418b843201f200fc57b04a2062c00f8187077214ec2ad41878e121c345a886d30935060e2cf82fe82df10fc28483cc813b167c24c849709ba19bc636880b013a2ccc39883c70026176209bc4a7043204da091cd810629047e02c811b023e048c13e8187183a1a7208cc3b907f503d602c818280ff01fc213841d023203b2032c06508a6034206ac2950d25031617582e8809b0dac1ad81b50fa1006620a87ae802f08dc64e400f98be0a84147800f018a16ac2138a4c801f0a840a082a10592109c00780df1721003e06f804d08b60a84213800f0ada184c0d28599150a005c0b78388802f14cc21385b10632292c2588905045e08c4526854701ea19741638079073e136432a89570e7e04ac06a8899012d003e00c8017001e0e3c1e8845b0c3e0fa417b84b1063105fe41484c512010136150804d0ae20872026c0df009a0a84213817f12020b2625f822682ff013406287d6809b0134150817f07320cb4147c4bf00f905fe2d88b410a49050614b8226809b013403784c5084e037c1e8800f0032005c48081750e72225c1a98a4d149609ec0a0839b14d1013603784c50542109c2d880df07a2003c00c801712022a140ba87390b0a05fc331862b0c5a194c32a8547009a0876047822882ff0d4c5268a4b068607ea026c641076e0e5c026864682eb0a5c164416f8d161454191820e8283037c13d8427098a0f4406285b113fa0c240a082710605031606286090c0a16c44fe8201041e0e220b6c80d0aea1d92062c639018a05b41a3833b0b56171c213816f02ea0a2c5348575150905d621384c109b105be2d8817e82db16ac30284270b620c64262828b00f205b43b380eb142d05b62d888c4818b05b413d863902de18142d88079002203120b7c5ab0c0a109c2d88a4b098a01e44fe80c5818a023a0b6c6090b56180c21385b102da05d414782450596087418c84c50776190c2e389fd02de023a0bac16d0b5618142e384270b6205d410e8319098a01e41dd83330f4215d40bf43338b8e002c008875f065315d4047416d8b6205b40bac9fd040105b630486030aa205b40ba828f8b4a0a3a0bac53d0c0e16ac30285c7084e16c40ba8097097e29a45428a4b0aea0e3404741758b8e12b425384b100f227f404783c502ea15d42b987ec82eb1eb40a187a482db16c40b6817502ff27f4047416d8aa2181c3028603084e16940bf8315021636040b683e709b10876107821c86130a8409a83088647080411343198716292a189c45b034a0fca184c3d1014d0c1e31e864f18da30dc52442fd872e189217dc63902050bc624f8297092d0b6616c808105110bbe0d283f685d70ebc14442e9820a01bc23f42e589ba01f2038c07108ba0b8604080d085bf09a414982f30b5a1e1c0358087053602c4102845d01a10b6608680fb0f0d)) (q (ReplayFast.packedGroup 6 0x102439f886d003d02ee2c3829f034a292c30d84b90b622b0439f4041801e0174030810300820054049c0930f3e01c422281e106a6345c1638511175e0dec5b58357017e1892049c0150206022e22282c700e207841a9851117ee2ebc5d48754811314cc1288a5902a6061a038c2e90b5a04bc03f80fb021a36043b44041801e017403081030bde01c40c7881d0ebe1e7c049857f191636041168b4105360ba42d6839304d2327c040804105261ca2038c061020601be16b85830a9e16dc22282c70cba07bc0c485fb01ca177c3568171057e18940f4850d03722902030c10302ee1e843f483c90192064c00a405d801e00743e9401b8afe0222007c01b001d0146265842e8037082414d820f0712062c0fc400f801e018402e805100e218e40a382a7014a0a840a0801b0fbe029403787d680e301b402e406f856208a2036c06f0c7205e2030c05d081e003c028806d00c20fd2036c63900b90186007805100da0d4c03082a1024e0292030c00f00da0d4c02e80510126029403087d7026a3164299801302ea1f7c0a58c01175e061412a87e280db0174028812b01760312030c4ad0425006e03080df003500e601c875080cf171c000405d801e040c028806d00ce01c404580a5033a169419c8a0b13761b0c02e83ee8117019c0078103001601440368071033a0a9c5bc40718206041c07380a480cf0144007806d052e129c4df8207054202942db88c50b6e15fc0b985ad0ea204040438067047a022a036c10300da0a8405281130b6e088c1f782a700e1041e00587650126041a089c2a702e60532036c10300da0efc089864102fe0294034819d06720f7417c814307de166422d832f0c3e171c0e3419d80161d8a0bfc6410afe08a403e85c709ba13ca089c10300161d94083835301262fdc33280a507de16c400d410780161d8c2d28107014a01a417482050102044c07683ef0b62088a083c5b704460fbc038c2e9040a028c038406d820601b41a981070b4a0d1c2f4410780da0d4c5fc80a500d22fdc33287d70b62108a036c173029a0294174806902560204036810682e716941a38122829b16dc11187d7017704ac134829b05e602c4040845d135d003e3e98639001d0256400805d87322aa2007c10300ba014400782a1014a05340818051001e0a84052808d8afe02543e9400f8fa6040c02e80510176203c0a8880108b6006c0b4800f01be12d43b38a4b01d602344ab8527094a20220a8c273073203bc1e7876681df16141cc894b028e154c321822308ea11ec58183c90b6a16ec31a80ef138210cc2ef821f054902ee3e9810300ba014405d814d8ece04de07589e0817715fc04ac273116a31fa02ec10300a20254150805d014902560288095101e22fc3e981371002166422d801b0c3e003c05d41378206169411180dd8b62030e11b80ec8177037c25a82011496023416182cd0a590256081805100bb153c16f880080a301740a6805d0f42014404a80979212040a04ac09505420a9c1f04095812a1e7c3ce833b1a1a359c3d68b3716f6255a04ac35301262fdc1f087a50962116c113817305ce19942d881370c3a0a5c04681ab0402012454285511ad6108406e405d812e01740bf80510c7202ea030c4ab08b602543ad80610a4d02560468095018502ee2c3835102a202ec3f282a102820f6c3e88229065e171c541808e82a30d4c0a88c5918e22ebc60087630c4a0d5c6c3417f80ba18e404b805d00a202ec3f282a1095a064c3e882eb04520ad4047855100920bfc0d58471033a132c262817f05622e420c9c0f3045105460e683591a2904d609a829f056a293426581ae81770d4c6008baf18e20a0c60288cb0b862a9c133405d812e0144081800b01760a9c3bc82a100ba025c081800b01760144153877901cf0a84103405d86a6161c5fb800b077e255c4a586610cca039c077839f0a8a195432980e50e7e1ab4638805d04fa08a4125808e8177054404b805101760a84153801481770544081809700a20d4c2c382a7048e02ec258845b044e05cc31f85330cca16c417383110b8e08042a88557193e02c41da83eb076620820b9c08f112e0bba05dc3530b0e2fdc05d87ed067608a4679808e82a3025c028815106a60a845fc824682a3025c0288151052e040c1a98bf70fae19945fc85b1026e091a0a8c09700a2040c0a8835309622fdc3eb415182060d4c5fb87df129619943eb8bf9072616c4123813708b6089c26e83110baa08041da8d6a826f116c113817304020c42061c48508b60704108808d018604dc0d5831907c612d42154141852e0bc424f875b02820c6426281c30a561e4c10841418356050209bc2bb09660c62063c4b50631025e02880c70ece0b1407589e1101e0a844ab8809052e0c9440084a513c2203c4ab8809064a200422d80970392248c0a840c78fa618e402887d30206064c150880f0b6e153c40080c7026e10fc22e85b70b0e0a6c5cf865d058e1804058839f0caa06b416d40c78b0e255c07380c6826f202410c8809100212c42c3829b173e19741c9839f01ca1bc41dc8a5906fe04dc6b5419380a2040c12182071012255c073894b0732200406484b1101e116c06e82270a4e064c2a8424380a2040c103880912ae039c4a583930732200425880c9101e003c22d82270622080404780491ad5089e05583028433) (ReplayFast.packedGroup 6 0x10400d83e10b6e01fa013c343004d01060cd8041004d00ae000804500b2018c01580430ef202c418d404386d6066c17b821d008608a41c285c702d900ae2c38345055a0bd403085b718fa18e42d6802b0e79018e022800106d62034031801b07c216dc0328c7d0635019663f8639016e021a031c36b101a066c3bb806280b30114000836b00b2161c00e85b700ca16dc2c380d1063501961a28123045a247200ec04500020074030c63900290166022800106d62034052801b07c216dc63e80590ebe1dc408882dc80b305cc69f40458002003c030804503b601642c38b57004a2e4c26e80650fca16dc033c951003101960cd807c80b3003c022806100020dac02c87e5005b076c4a8813700590166000819b001e018402282e51725011600780610002019c2f7857f0b6e024c13981ef011e01141e380f5088e05ec2c783970b4217e403284470afe16dc0e9809b00b101962e383b505b6172405340458fae07b414f82e9149a06ec02280810406019204dc1d30c02143c13c809a811f09cc0a3834d011d024e007800100c2019c2bf85b706d601fe04985b70afe03440164067803a1f92030c001001e028c03f876305ea1f9403085ad0b0e056411885b703de0b1c03383a880c302943f2858706d60182047c2cb011d02960cd82f7070901fe3b180a30b0e003c000833f00fe1f4416385ad014a1f942db8159075207bc118806781621f7405980670fae0e044a88397039e0b6a033c393078e12bc3d7847f0826110c15485f9097e019a059c0f902121d42058c587025102960cd819280ff028c2c3800106d601fc3f280618b6e2b040ac822d046216dc0f782c701a22fe41d487dd07260d5408285ad0dee1be434d85e501a60e5c3a880610fad01fe03f800081471d8c00081150f39023e1648382810f08e43d5407f83fe066c2a44071808a080c03f406f84de05aa00ec2f70039018e0fb875e80bb01cc137818117da197c06a404186860e1432f81f3070d00760cd82b5071201f40e08294801701543124001810e00740058103001e00040e886390b5a0ba40f6806f053e29340dd83ab00c500760438001001e010400e840f04e60174038808d8c720fd2038c35303c20dec68b82b916d623e4389405d82e6017200ec103003a01c42d885b50b7616940528069011a030c0f0835312b214445d78264811b0e645fb85d1127611d45818353005211ac364845480e3040c00e80a5088a088c0f78665058e0d4c1748071016607243aa85108083021c00780410001021663e81028083010420780410afe16dc081801d13c203842228c7d0cca19740f782c7067206241a9862f0c46177c3b282e90362028c03f80850abd01062bf85b7011e02341538173020a1f5c03980410b5a09741128a4d08fa0a4c20681a9058102362db81ef02f625440ea83730119023e081801d068e31f2046c5c30d65021e000808d19b6023a02fc0ed0102021c0d08614805b16dc0f7857f173e2474163802d0f5e006422181e503a6017c3004093888e101422385b703de15fc2888b9f058e07940e982fc811f003c00082730206024c047809583b608ea047c1030fa6029404a856d07ba15c42c287e9011e200432182d3014d025608188bf0fa6169406e80d0812704dc2db857f01a102361398767011a040c3e985a5116a042c18a4041820a0102046c273011a02943e985a5116a022e0b48094810b07243a14061810e0e52020c1f104ed000600080410289016602c8a7502b90106000804100c207440074061800201040058103001e18e40f3800b0206051c1a88061028e0ba46798331053e045c0aa81ed181e012c02c838b0fae114c1d2848f0f2901860f387d104d20ba4059808100c216c42db85b50b761f94288850d01e60b9c21f80ed0c3608b404287d70eaa069426f844a810b161c02c811f02a901862c381e700162b04030891d04620062037c0fd021e167200cc1ef0a220b1c00c8b9e80c3079c2c3800b00b224d40aa811b023e08c421d40418002003c0bb87d305f600960ed8511058e03ac4a98137088a29fc0eb87548003000431c879d000218e402080010ec6003c012805d820a07c414f800503da2932020ccdb0003010400087a10ebe0174627801d001d01763d0800f03921e7c04581f101660d4c68b86a306f50006030805d0082003c0e48103003a01bc2c380150a22143421f84dd010a085417485ad0122000414f8081072601f430281a3052607b42158cac810b072428684dd0a221114065808501620804000406180c201040e48103001e00742c3806f002a11141638511087e024c1dd834f0666022c321809118fa02cc09783990b621d541f7861b10da29fc00f81a4812707242888445010a022e17481bd042d021616380b303fa0d4c5d78bf70ea9018600787d301760182020c04100ba003c042875f189e0072042c04100ba040c007801d00de022c00a405d8ece1e842c3800f020605dc0fa87d306761fe42228c7d07420e641e482c70b6e200400a8cf3011e0212020c04100ba02ec081800f055617bc04940bb8206003c0bb87a10fd20aac0fa858701e617bc222809107921aec1638399100202142ba82510176176c396872b0d362d441ff40bb911e032447a4085853602140e28000810b0b9c058845f010a02ea064c3c90c86223c31a830b08ee))) (q (q (ReplayFast.packedGroup 6 0x177c39f83930e122594171400380da000c0138001005e18e43e9821b18b216d45848c71175e000431281a7039a3452018c5d71a1100be1a98cda804f001431c800f0fc9004e4fe80008007000c002c9db0001000e48483e1000201a431e8003095a001422d859900e602a43f883b507260e94009829f07a213141f28551098614a2009c5330ae223541168927052100160018013000a005e4d18000800b0d4c0024013802e336a002c12b0189000e00b83e100d2000c22d8599000a336c31c80010c7a19443e8835b1a12171c4a3400587c2000c2cc84ab08b6000400b850500d20c5c00280270c721f7c0098263041616b4019859d052633e4000402787c2005c0018005062e1664255845b00d2202400982f90fa5004e000863d0ca214cc2b8804907d20e4c46a85470b6216d42dd861b0b8e34242ac866f043e13ac0668256800b12ac00285a5051d001624a85710a661664255845b000218f403487d304160012005c5c70231001614f8005076a156c1228335006604f42d68390800b12ac5ef83e909f20f8a001c01707c2001400980030c72002a001c0010a0a11c400140138c72004c138849f000218f432887d30fa22d241ad84dd1a12125c2e381171ade0362009c013093e22a424c400b84e20f0400085050fbe1f4c3e8835b0af9001600b83e1004e001402082f904e201a424f8263000218f432887d30b5a082c01980370ea10016000850508e20014001c6390fbe15c400085330ca21f4c3eb8c25076e06142e9802f13fa19842dd800b0cda13ac0da85e503c602d405e86770d96055c08e80030d71002e0008533030a174c1db86510c7a15c461289950c8e04841b7846f08da015433b85e502ae0e7421c40058062000431e80130ca2127c24c8493022e137427c864f132a31b42e98639000214143e987d706be002c14f8319033e0012005c1d906a631640aa8baf001500c600985230a36124c0184027802e0f8401a8457004e00f4020c3c1078500f624f80510632131427b402787c2005c000803504c60be4282863d0fa6009c1e0812d0b8e0dc468480a106ba01341af8353114a06fc3928712804f127c01a826305f209c4000863d00d219443e980270b5a082c0198391006f04f4385804d142500d6000850500d219440098035006e18e42b880010c7a14cc32887df0fa61f5c61283b7030a171c2e989fd0b6216ec30e843f07a601540da8120805f076401740378002127c02880770932124c26e84f90c9e0c642e382bb08c20a8c6a640358002004c0348651004e00c600085050c721f7c0e480010a661f4c3eb83b7030a174c006802f800215c41a98d1518b22ebc1bd8719017e360a013c001093e01dc24984dd0a3213e432785c70c3a0aec063401787c2003e14d80f6800f000432883e10c7a010c00380170f3a009c01487a5001e1e7c018865d0b6a16ec0c184e50f5a28641bf817d034a0bdc59b8729062a00bc01e803507da03b430384a080630004328863d0a6615c432e85b50b76060c5af80990ab5003e00080290f4a0f840af800f00361eb200bc007008600043ce80f100521e9400b879f1a1a1eb40ee8d1e805316140a44017800e00040af87ad062e010c3ce80f107c20f1c13a800f862e0004328863d0a6615c432e87f90b6a16ec0c183a116be093c0a9855b04a61cfa003c043000219440088007001e0e645fb893b1606038401d82dd0dfa1d8c61e8354801f00040088043000e19441f0863d001e005c3eb87ed096e0be4009865d0b6a16ec0c184dd09ca124c415401785ee166400b80290e9a1f4416e85a5068606342b080e117ce01ac3d1826101b6255c02087f480530004328863d0cba16c42da85bb03062d7c1fd85c70bae186c52a843f1671005e2cc82f70ec61d942d28343031a005c62186c500d602ac09d8768801f0f8417b8001062e003c3eb876b05ba16941a189fd012a16c402f810d01f6158438b400f87c2003c04a800113fa16d422289a30ca218f400ec24f0089003e2cc800102be0c5c17b87630ee60b742d28343031a00bc5f381a1003a098406d8040800f010c000865107c218f40a38349006e003c01885850732174432e87f90a8216d42dd87d10b3e252c49d84751606054c0148635086e00ec2ef80070d621c240cc821f00b60cac66283bc80631f5c156803102c1003e01b834905ee000431e81690b3201cc35781650fa2020c472824502be1d443ef86910952003c299895502cd010e000865107c200443d087d300860e645fb815116060116634803a808716940008011008a1414115880100861fa417c833907ba1b1404280ab0b620a1c2d780468087000431e89fd008611142d885b503ca093c2ef82870ce6171c68440458fa622f42d2808a808700044fe85110b6210fc18040418d8625f40e08382807f1fa46868808805b2fcc312402b917a13d425480c1007a017200ec75f0ac21da200dc31704e9003e2b8836d018201bc01f84f48003003c00080450056006c2c3801d03b62d5c01685b7026e019a016c639005900662c38c2d03b62d5c49b8a53003216ec227871d0d6a01ec0cb402d802a066c0128524803b003c0008045003a18e401680e1022203ec08689e105a100b603882e8803700ac0008045001e006c02083e106d600b2020c147004e029200dc00f00020114015814706d6) (ReplayFast.packedGroup 6 0x27f422085b51726014c63240138ebe1d8c16e856101fd004600680030002076c5c988a700290036009800d003a004400180010ae2005c0ad85bb0b6a16dc328801f187201d467783ac803f000c00086bd0c7a2ccc0c18b5f14b619b41fd4011801a00440108317000e040c01280110b6e0f8400e800d0b6a16c40008651000608ac00381030816079c612850d0a2210fc53086390f3a0c043eb401d801a00442dd85b50b6e00043288021062e000c31e80070206007c00e85050c72005c013836f00521f7c2518139013900a600188a70001009e00086510006239c1d687df09ba128c4de401d8002000c0f388a70a1a138400e835d059e2dba00fc00d0022008418b80070206007c012c08d004d007e0088007020618e4001800d0002102c31e80110b6e0f842dd85b50b6208ac3ce82ed003e171c68482bd0e32013408b83d68043004c01085710022000c00381030b6a16ec012814f18ca00040ad800306b6296462a8a5500ae2d7a012c0010022009428285bb0b6a00843288003004e00340b987d106b60eb46128a5b14a9009600885b7004200043288003000e040c0a3800d184a18e43e8835b013e320c52d8712804300044fe8003002200940a78007020631942dd85b50b6e000431e80030b0e0d6c6848659163a1c4422a825f049a0c34010860e804b004c0088001000608ac2d885b707c2009428280110002000c115863d004e0bb40b985c70fa6237c3e84027800e004404b40258b62001c00881030b6a16ec01289090b0a000432880030c7a0bb42e38d09046a193c15e84550de20ef42e2804f0e321fa2012c0110b62001c0818909003f000431e80070022040c00182ed0b8e08d4617801589ba18e400a401d800218f400186510cba16ec2cf82c7007618943698bd118ba294a00ac7df0f2a1f5a008c36b001b000432880030c7a19844fe82c706aa16ec37c86c1001a1792005c79d0fbe00ac3eb4007800e09cc00084710022000c005801502ee009428240158016001c001801d004a000c00086510c7a001c2c3801d003e0bdc4fe85bb0b6a16c44ec8763024a16b40c184e50ee6005419b8383141628640c8876909020c1200ac0030002001c2c3863d13fa02442a2812507921aec328859f0b7616d433089d9002a1d9200ec0070006000431e858713fa16ec2da86510cc227642388011024a007200fc0010ca227642388246801b13840cc400b800e09cc00180010ca211c40088147001605dc3e9863d13b2161c4fe86610b6a16ec35d81250122060c1e485450b3e139400a803e800f0004328847100062764003400b828e0004328847113b20034005824707f20a1400180010c7a0f242c386bb0ca2167c4fe85bb0b6a19844ec87d1024a007c00ac00f0029002e0a3800a801b0004001824105ee003419f8bad06ce32d43ef400d8006000431e81470ca2161c330800b07921aec17b89fd0b7616d44ec800d0fa20ab41a285ad024a007c12787050f462eb43f6800f005e1a443fa400d8006000431e83c90b0e1aec32886610b3e27f42dd85b513b2051c0af801501c200341a28315005208b4007400d828e0004328800d024a022200aca7f08ee18d421b8249064d003e0018001085a2fd42708a250ea900363ef812501221f5c1c980af034a12a41f4860d0939002e00180010c7a19442cf866113fa16ec2da847100220d54001800108e2004437c86fb0bca1b742708bfd101607aa001c00f0002000c00887d3001a002c09585ad02620a3400a401f8b0e08c42a0854502c61d1406b8478801b00040018011001e003400587d30b5a04c4146828b053e0c62006c00b0019003e0018005001e091a00ac28b047d002e00580030fba00040058003003e01e434581948017007c00180010066009c0058587000a005417b868b04f627f42d885bb0d7600d43b280370ed60f241e5403788b6187431085c70aea069201ac00b0b0e000400286bb13fa16ec2da86510c7a03ac53886e514fe24ec382802f153633840e58a948017007c013800100060044005880d000a00d2005c037078e000400f800301d627f42d885b70b6a16ec1f08a7114fe0bdc345845b015a1eb42ef861d04fe1c2400540378066009c00f800113fa16dc1f0868b0eee1d7c61e87a4806b07ec1f04027806e161c0008033003e18f40028035004e27f41e385b50b761aec3b187e5079203ac2748533005d00de00f8033000a0f84000803513fa0c243ce40358ec630f43eb4033803e000c019853d000a0052019c01f041a009e00f80050fca1a2c2a4401f804e000400180110206007c3e987a1028e20342d280ef1002059400283e0803f000400180110fa600140008003002a27f4001810300021944008863d0b0e1aec2dd85b5004e051c1e483cb0e8a20041c9853f0a8a12c422d801f034a0b8c18983e91012012c1da8467050209f44d48637056e088418e8258803f161c35d83c90e8a0e4c1e580010ca218f401789c10c6e007c110827d07aa156a00fc63d0d3e1cfc18784bd09d6007a017c95714fe1cfc2ef8410804f000400180110fa6000400180110a0a009c3d085a5020627f42d885b707c222fc0a880ed14e220041d9829b053e202422d859905c6011c30d40278006040c00080eb002218f42c3813712ae27f400a88090b6a16ec52783250dca29fc23d88010e0a)) (q (ReplayFast.packedGroup 4 0x16ec328863d0b3e0b1c2c382730fa2057c3ef84a3013a045c00d87d7060e137427084930076177c1da897f07e219cc12683208017003c31c87d100160014001800113fa16ec32880f10c720b1c0af87df0f3a0f840088013002a072418f4015800600044fe85bb0c7a0b1c5fe850d0a22177c2248a610ce600c2009c5330006000431e87d703061abc5af89268023128c00180010c7a0b542d6875102660272005c5850ae2000c00082990015003e003801302061f7429280030ee20044000824105ee001c0818001001e27f43d585b1019e16942d6829d027e1cf2009ccdb081e0044009800f8002000c0068c2d13fa0b1c20b800e80270004001800d03b618e43ce833d13fa229c19785b10fbe096c0db8a190071004600382c5001a000c0008651000e001400887710fe61f740ed89fd0a2216d42dd8b9317fa003c02987550f5602e44bb82dc8023000400889fd0b6a16ec0098c65081e15c4000863d00060034002865103b614442868bfd00a600ec37184550e0e000c00681db0a66001c0008b5f0eaa008c2ad80b90a96087c0ab80e904650046000801113fa16d42dd8013881e003e0018001001a18f44d18587000a194400381db00322d5c2888bfd0b3e038c39f822f0366003a008c00d00060014000865107c2004c0ed80110a22) (ReplayFast.packedGroup 2 0x1800119f20032001c005001e001c08187dd0a4a0004001824105ee0d9a002ccdb000a0024007400599b6003c0068003000a0004328863d001609cc4fe82c70b3e16c42dd86390fa21f9400882f714b215d42eb8013078e005413681df02de00b2009c003000218f45af818280230034001800113fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h60 h62 h64 h93 h94 h95 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z287,(R (R Z996 u28 28) u148 148),Z2170,(R (R Z3262 u95 95) u123 123)⟩,⟨Z477,Z1228,Z2418,Z3609⟩,⟨Z598,Z1651,(R u50 Z2659 50),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4096,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z825 1),(R u101 Z1936 101),Z2911⟩,⟨(R u71 Z320 71),(R u93 (R u85 Z1060 85) 93),Z2251,Z3324⟩,⟨Z500,(R (R Z1362 u28 28) u155 155),Z2478,Z3694⟩,⟨(R u77 Z680 77),(R u50 Z1732 50),(R (R Z2699 u114 114) u124 124),Z3984⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,Z907,Z2022,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z361 71),(R u7 Z1149 7),(R u101 (R u77 Z2311 77) 101),Z3388⟩,⟨Z540,Z1428,(R u50 Z2548 50),(R Z3902 u22 22)⟩,⟨(R u71 Z740 71),Z1813,(R (R Z2800 u114 114) u126 126),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z178,Z4149,Z178,Z178⟩,Z950,Z2057,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z440,(R Z1206 u22 22),Z2385,Z3495⟩,⟨Z577,Z1571,(R (R Z2641 u113 113) u123 123),(R Z3941 u22 22)⟩,⟨Z774,Z1858,Z2834,(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,Z801,(R u101 Z1896 101),Z2889⟩,⟨Z291,Z1002,(R (R Z2193 u44 44) u171 171),Z3300⟩,⟨Z481,Z1234,Z2444,Z3644⟩,⟨(R u93 (R u77 Z637 77) 93),(R (R Z1656 u94 94) u95 95),(R u50 Z2663 50),Z3968⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z843 65) 85),(R u101 Z1941 101),(R u57 Z2922 57)⟩,⟨(R u71 Z328 71),(R u85 Z1103 85),Z2258,Z3351⟩,⟨(R Z514 u3 3),(R (R Z1366 u28 28) u155 155),Z2483,Z3756⟩,⟨(R u77 Z687 77),Z1753,(R (R Z2722 u21 21) u181 181),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z2029,(R u57 Z3012 57)⟩,⟨(R u71 Z367 71),(R u85 (R u71 Z1171 71) 85),Z2362,Z3415⟩,⟨Z547,Z1437,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3914⟩,⟨Z758,Z1819,Z2807,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z182,Z4164,Z182,Z182⟩,Z961,(R u57 Z2070 57),Z3225⟩,⟨Z451,Z1213,Z2392,Z3545⟩,⟨Z582,(R Z1579 u29 29),(R Z2645 u123 123),Z3947⟩,⟨Z778,Z1865,Z2843,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R u101 (R Z1904 u69 69) 101),Z2896⟩,⟨(R u7 Z304 7),Z1019,Z2214,(R (R Z3313 u124 124) u126 126)⟩,⟨Z485,(R u122 Z1329 122),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3663⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z880 50),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u85 Z1112 85),Z2267,Z3359⟩,⟨Z522,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2487,Z3824⟩,⟨(R u7 Z713 7),(R Z1762 u114 114),Z2753,Z3994⟩⟩,⟨⟨⟨Z157,Z4135,Z157,Z157⟩,Z926,Z2048,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z386,Z1189,Z2373,Z3427⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2600,Z3922⟩,⟨Z764,(R (R Z1842 u44 44) u164 164),Z2815,(R Z4017 u26 26)⟩⟩,⟨⟨Z186,Z969,Z2117,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z461 u26 26),Z1220,Z2404,Z3559⟩,⟨Z590,Z1614,(R u60 (R u50 Z2649 50) 60),Z3951⟩,⟨Z785,Z1869,Z2862,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z809,(R u37 Z1911 37),Z2907⟩,⟨(R u7 Z315 7),(R u85 Z1050 85),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨Z494,Z1352,Z2470,Z3670⟩,⟨(R (R (R Z675 u13 13) u46 46) u142 142),(R u50 Z1726 50),Z2692,Z3979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,(R u101 (R u71 Z1997 71) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u7 Z341 7),(R u7 Z1137 7),Z2276,Z3382⟩,⟨Z529,Z1422,(R u57 Z2499 57),Z3868⟩,⟨(R u7 Z725 7),(R (R Z1787 u3 3) u33 33),(R u62 Z2767 62),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,(R Z943 u3 3),Z2053,(R u57 Z3117 57)⟩,⟨(R (R Z410 u13 13) u137 137),Z1201,(R Z2380 u126 126),Z3471⟩,⟨Z573,Z1559,(R Z2616 u179 179),Z3932⟩,⟨Z770,Z1852,Z2829,(R Z4023 u26 26)⟩⟩,⟨⟨Z247,Z982,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3245⟩,⟨Z470,Z1224,Z2409,Z3602⟩,⟨Z594,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2655 60),Z3956⟩,⟨Z791,(R u37 Z1879 37),(R (R Z2880 u64 64) u184 184),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,(R u101 Z1891 101),Z2886⟩,⟨Z288,Z997,Z2185,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z478,Z1229,Z2420,Z3610⟩,⟨(R u93 (R u77 Z628 77) 93),(R (R Z1653 u94 94) u95 95),(R u50 Z2660 50),Z3963⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z827 1),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨(R u71 Z321 71),(R u93 (R u85 Z1064 85) 93),Z2253,Z3325⟩,⟨Z503,(R (R Z1363 u28 28) u155 155),Z2480,Z3696⟩,⟨(R u77 Z682 77),(R Z1734 u33 33),Z2700,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z913 u114 114),Z2025,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z362 71),(R u85 (R u71 Z1158 71) 85),(R u101 (R u77 Z2317 77) 101),Z3390⟩,⟨Z541,Z1431,(R u50 Z2551 50),(R Z3904 u26 26)⟩,⟨(R u77 (R u71 Z742 71) 77),Z1814,(R (R Z2801 u114 114) u126 126),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,Z952,Z2059,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨Z441,Z1209,Z2386,Z3496⟩,⟨Z578,Z1572,(R (R Z2642 u113 113) u123 123),(R Z3942 u26 26)⟩,⟨Z775,Z1859,Z2837,(R Z4029 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,(R u101 Z1898 101),Z2890⟩,⟨Z292,Z1008,(R (R Z2194 u44 44) u171 171),Z3310⟩,⟨Z482,(R u57 Z1250 57),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3645⟩,⟨(R u93 (R u77 Z641 77) 93),(R Z1657 u95 95),(R u60 Z2664 60),Z3969⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z849 65) 85),Z1957,(R u57 Z2923 57)⟩,⟨(R u71 Z330 71),(R u85 Z1105 85),Z2260,Z3352⟩,⟨(R Z515 u3 3),(R Z1367 u155 155),Z2484,Z3820⟩,⟨(R Z704 u94 94),Z1756,(R u101 Z2729 101),Z3990⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,Z921,Z2031,(R u57 Z3013 57)⟩,⟨(R u71 Z368 71),(R u71 Z1174 71),Z2366,Z3417⟩,⟨Z548,(R Z1442 u124 124),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3916⟩,⟨Z759,Z1828,Z2808,(R Z4012 u22 22)⟩⟩,⟨⟨Z183,Z964,(R u57 Z2074 57),Z3226⟩,⟨Z453,Z1215,Z2394,Z3546⟩,⟨Z583,Z1606,(R (R Z2646 u113 113) u123 123),Z3948⟩,⟨Z779,Z1866,Z2855,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,Z1905,Z2898⟩,⟨(R u7 Z305 7),Z1020,(R (R Z2217 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨Z486,(R u122 Z1330 122),Z2464,Z3665⟩,⟨Z664,Z1712,Z2679,Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z885 u22 22) u26 26),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨Z334,(R Z1128 u94 94),(R Z2270 u124 124),Z3372⟩,⟨Z523,(R (R Z1391 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨(R u7 Z714 7),(R Z1763 u114 114),(R u62 Z2755 62),Z3995⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,Z932,Z2050,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z387,Z1191,(R Z2376 u126 126),Z3430⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u62 Z1516 62),Z2606,Z3924⟩,⟨Z765,(R (R Z1843 u44 44) u164 164),Z2817,(R Z4019 u26 26)⟩⟩,⟨⟨Z187,Z970,Z2126,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z465 u26 26),Z1221,Z2406,Z3598⟩,⟨Z591,Z1620,(R u50 Z2650 50),Z3952⟩,⟨Z787,Z1870,Z2863,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z810,(R u101 Z1932 101),Z2908⟩,⟨(R u7 Z316 7),(R u93 (R u85 Z1051 85) 93),(R Z2221 u123 123),Z3321⟩,⟨Z496,Z1353,Z2471,Z3689⟩,⟨(R (R (R Z676 u13 13) u46 46) u142 142),Z1727,(R (R Z2694 u114 114) u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,(R u101 (R u71 Z1999 71) 101),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨(R u7 Z342 7),(R u7 Z1139 7),(R u37 Z2287 37),Z3384⟩,⟨Z531,Z1423,(R u57 Z2503 57),Z3896⟩,⟨(R (R Z728 u13 13) u143 143),(R (R Z1788 u3 3) u33 33),(R u62 (R u50 Z2770 50) 62),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4143,(R Z162 u3 3),(R Z162 u3 3)⟩,Z945,Z2054,(R u62 Z3167 62)⟩,⟨(R u65 Z415 65),Z1202,(R Z2381 u126 126),Z3472⟩,⟨Z574,Z1560,(R Z2618 u179 179),Z3938⟩,⟨Z771,Z1853,Z2830,(R Z4024 u26 26)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z992 u28 28) u148 148),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z472,Z1225,Z2411,Z3603⟩,⟨Z595,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2656 60),Z3959⟩,⟨Z794,(R u37 Z1880 37),(R (R Z2881 u64 64) u184 184),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,(R u101 Z1892 101),Z2887⟩,⟨Z289,Z999,Z2188,Z3298⟩,⟨Z479,Z1230,Z2432,Z3613⟩,⟨(R u93 (R u77 Z631 77) 93),(R (R Z1654 u94 94) u95 95),(R u60 (R u50 Z2661 50) 60),Z3965⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z833 u21 21) u145 145),(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨(R u71 Z322 71),(R u93 (R u85 Z1067 85) 93),Z2254,Z3327⟩,⟨Z509,(R (R Z1364 u28 28) u155 155),Z2481,Z3752⟩,⟨(R u77 Z683 77),Z1749,(R u37 Z2703 37),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4124,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,Z2026,(R u57 Z3010 57)⟩,⟨(R u71 Z365 71),(R u71 Z1161 71),Z2356,Z3412⟩,⟨Z545,Z1432,(R u50 Z2560 50),Z3906⟩,⟨(R u77 (R u71 Z746 71) 77),Z1817,(R (R Z2805 u114 114) u126 126),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z180,Z4158,Z180,Z180⟩,Z954,Z2061,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z444,Z1210,Z2388,Z3500⟩,⟨Z579,(R Z1574 u29 29),(R Z2643 u113 113),Z3943⟩,⟨Z776,Z1861,Z2839,(R Z4030 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,(R u101 Z1899 101),Z2893⟩,⟨Z293,Z1017,(R (R Z2195 u44 44) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨Z483,(R u57 Z1251 57),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3651⟩,⟨(R u93 (R u77 Z644 77) 93),(R Z1658 u94 94),(R u60 Z2665 60),Z3970⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1958,(R u57 Z2924 57)⟩,⟨(R u71 Z331 71),(R u85 Z1106 85),Z2262,Z3353⟩,⟨(R Z519 u3 3),(R (R Z1388 u89 89) u95 95),Z2485,Z3821⟩,⟨Z705,(R Z1759 u114 114),(R u101 (R u85 Z2736 85) 101),Z3991⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,Z922,Z2033,(R u57 Z3014 57)⟩,⟨(R u71 Z369 71),Z1182,Z2368,Z3424⟩,⟨Z551,(R Z1444 u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3919⟩,⟨Z761,Z1831,Z2811,(R Z4013 u22 22)⟩⟩,⟨⟨Z184,Z966,(R u57 Z2076 57),Z3231⟩,⟨Z455,Z1217,Z2398,Z3550⟩,⟨Z587,Z1608,Z2647,Z3949⟩,⟨Z780,Z1867,Z2858,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,(R u37 Z1906 37),Z2903⟩,⟨(R u7 Z306 7),Z1021,(R Z2218 u105 105),Z3317⟩,⟨Z488,(R (R Z1335 u89 89) u94 94),Z2465,Z3666⟩,⟨(R (R Z673 u13 13) u142 142),Z1723,Z2680,Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨(R u7 Z339 7),Z1129,(R Z2272 u124 124),Z3373⟩,⟨Z525,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨(R u7 Z722 7),Z1765,(R u62 (R u50 Z2758 50) 62),Z3998⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,Z935,Z2051,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z389 1),Z1199,(R Z2378 u126 126),Z3469⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1521 u22 22) u26 26) u29 29),Z2613,Z3926⟩,⟨Z768,(R (R Z1844 u44 44) u164 164),Z2821,(R Z4021 u26 26)⟩⟩,⟨⟨Z189,Z973,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z467,Z1222,Z2407,Z3599⟩,⟨Z592,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2651 50),Z3953⟩,⟨Z788,(R u37 Z1873 37),Z2869,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,Z811,(R u101 Z1933 101),Z2909⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u93 (R u85 Z1054 85) 93),(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨Z497,Z1355,Z2473,Z3690⟩,⟨(R (R Z678 u46 46) u142 142),(R u50 Z1728 50),(R (R Z2695 u114 114) u124 124),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z343 7),(R u7 Z1146 7),(R (R (R Z2299 u13 13) u46 46) u173 173),Z3385⟩,⟨Z535,Z1425,(R u57 Z2506 57),Z3898⟩,⟨(R u77 (R u71 Z733 71) 77),(R (R Z1791 u3 3) u33 33),Z2783,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4146,(R Z163 u3 3),(R Z163 u3 3)⟩,Z947,Z2055,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u77 (R u65 Z418 65) 77),(R Z1203 u22 22),Z2382,Z3473⟩,⟨Z575,Z1562,(R Z2619 u179 179),Z3939⟩,⟨Z772,Z1854,Z2832,(R Z4025 u26 26)⟩⟩,⟨⟨Z284,(R (R Z994 u28 28) u148 148),(R u122 Z2160 122),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z473,Z1226,Z2414,Z3604⟩,⟨Z596,Z1649,Z2657,Z3960⟩,⟨Z795,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2883 u64 64) u184 184),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4070,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z800,(R u101 Z1895 101),Z2888⟩,⟨Z290,Z1000,(R (R Z2191 u44 44) u171 171),Z3299⟩,⟨Z480,Z1231,Z2435,Z3635⟩,⟨(R u93 (R u77 Z635 77) 93),(R (R Z1655 u94 94) u95 95),(R u60 (R u50 Z2662 50) 60),Z3967⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z840 65),(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨(R u71 Z327 71),(R u85 (R Z1072 u69 69) 85),Z2256,Z3328⟩,⟨Z512,(R (R Z1365 u28 28) u155 155),Z2482,Z3754⟩,⟨(R u77 Z685 77),Z1751,(R u37 Z2712 37),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4125,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z918,Z2028,(R u57 Z3011 57)⟩,⟨(R u71 Z366 71),(R u85 (R u71 Z1167 71) 85),Z2359,Z3413⟩,⟨Z546,Z1434,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3910⟩,⟨(R u71 Z749 71),Z1818,Z2806,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z181,Z4161,Z181,Z181⟩,Z958,(R u57 Z2067 57),Z3211⟩,⟨Z447,Z1212,Z2389,Z3506⟩,⟨Z580,(R Z1577 u29 29),(R (R Z2644 u113 113) u123 123),Z3945⟩,⟨Z777,Z1864,Z2841,(R Z4033 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,(R u101 Z1901 101),Z2894⟩,⟨(R Z296 u69 69),Z1018,Z2203,(R (R Z3312 u124 124) u126 126)⟩,⟨Z484,(R (R Z1256 u26 26) u29 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u77 (R Z647 u69 69) 77),(R u101 (R u65 Z1692 65) 101),Z2666,Z3971⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4109,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 Z868 50),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨(R u71 Z332 71),(R u85 Z1109 85),Z2264,Z3357⟩,⟨Z520,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2486,Z3823⟩,⟨(R u7 Z710 7),(R Z1761 u114 114),(R u101 (R u85 Z2742 85) 101),Z3992⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,Z924,Z2034,(R u57 Z3015 57)⟩,⟨(R u71 Z370 71),Z1187,Z2370,Z3425⟩,⟨Z557,(R Z1445 u124 124),Z2594,Z3920⟩,⟨Z762,(R (R Z1839 u44 44) u164 164),Z2813,(R Z4016 u22 22)⟩⟩,⟨⟨Z185,Z968,(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z458,Z1219,Z2401,Z3551⟩,⟨Z588,Z1609,(R u50 Z2648 50),Z3950⟩,⟨Z782,Z1868,Z2859,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,(R u37 Z1908 37),Z2906⟩,⟨(R u7 Z314 7),Z1022,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨Z493,Z1341,Z2467,Z3668⟩,⟨(R (R (R Z674 u13 13) u46 46) u142 142),(R u50 Z1724 50),Z2683,Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,Z892,(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z340 7),(R u7 Z1135 7),(R Z2275 u124 124),Z3380⟩,⟨Z526,Z1421,(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨(R u7 Z723 7),Z1773,(R u62 (R u50 Z2764 50) 62),(R (R Z3999 u22 22) u26 26)⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,(R Z938 u3 3),Z2052,(R u57 Z3116 57)⟩,⟨(R u1 Z395 1),Z1200,(R Z2379 u126 126),Z3470⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1558,(R Z2615 u179 179),Z3930⟩,⟨Z769,Z1846,Z2824,(R Z4022 u26 26)⟩⟩,⟨⟨Z191,Z976,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z469,Z1223,Z2408,Z3601⟩,⟨Z593,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2652 60),Z3955⟩,⟨Z790,(R u37 Z1876 37),Z2875,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),(R u101 Z1934 101),Z2910⟩,⟨(R u71 Z319 71),(R u93 (R u85 Z1058 85) 93),Z2250,Z3323⟩,⟨Z499,Z1358,Z2477,Z3691⟩,⟨(R u77 Z679 77),(R u50 Z1729 50),(R (R Z2697 u114 114) u124 124),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z344 7),(R u7 Z1148 7),(R u101 Z2304 101),Z3386⟩,⟨Z538,Z1426,(R u50 Z2547 50),Z3900⟩,⟨(R u71 Z736 71),Z1799,Z2795,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4148,(R Z164 u3 3),(R Z164 u3 3)⟩,Z948,Z2056,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u77 (R u65 Z424 65) 77),(R Z1205 u22 22),Z2383,Z3488⟩,⟨Z576,Z1563,(R Z2620 u179 179),Z3940⟩,⟨Z773,Z1856,Z2833,(R Z4026 u26 26)⟩⟩,⟨⟨Z285,(R (R Z995 u28 28) u148 148),(R Z2165 u105 105),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z476,Z1227,Z2415,Z3608⟩,⟨Z597,Z1650,(R u60 (R u50 Z2658 50) 60),(R Z3961 u22 22)⟩,⟨Z796,(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
