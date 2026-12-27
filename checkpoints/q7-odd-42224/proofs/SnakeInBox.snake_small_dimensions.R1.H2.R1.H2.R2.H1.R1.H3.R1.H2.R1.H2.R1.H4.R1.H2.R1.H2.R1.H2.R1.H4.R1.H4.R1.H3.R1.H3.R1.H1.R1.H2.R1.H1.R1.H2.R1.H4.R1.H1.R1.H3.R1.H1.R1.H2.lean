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
private def s2289659 : Store4 := (node (node (node (node (node (lf 286725) (lf 101716168335497) (lf 123710025195735) (lf 1597575)) (node (lf 1187975) (lf 1499191) (lf 7584161833) (lf 126456051843126)) (node (lf 18143619768341) (lf 7896134315035445444742) (lf 141303419314353) (lf 18143619768341)) (node (lf 106113677910169) (lf 132506252353737) (lf 3326211) (lf 106113677910169))) (node (node (lf 2483200005) (lf 1062946280693858444) (lf 141302345490593) (lf 13892780056)) (node (lf 10805715085) (lf 106115288604825) (lf 7449976939) (lf 15033983072)) (node (lf 7969822186296669536392) (lf 8560262142083443753096) (lf 549504032302579762) (lf 7969822186296669536392)) (node (lf 2617548835) (lf 1761367) (lf 3178785) (lf 2617548835))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 7315431461) (lf 126454307012636)) (node (lf 1677893651) (lf 11732417495893667069982) (lf 131957302050988) (lf 16107044943)) (node (lf 1302559) (lf 5436448781) (lf 8255283261) (lf 1302559)) (node (lf 95119098552453) (lf 15101272279) (lf 3227973) (lf 95119098552453))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 130857454854310) (lf 12886310976)) (node (lf 47830836387863) (lf 1614019) (lf 132507192058031) (lf 47830836387863)) (node (lf 53328528793625) (lf 1827023) (lf 17181958366) (lf 53328528793625)) (node (lf 127005875314855) (lf 123709890977949) (lf 3277151) (lf 127005875314855)))) (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 140202699612375) (lf 14362402902)) (node (lf 1302663) (lf 531458844581576742) (lf 7584161865) (lf 109964048269376)) (node (lf 17593863946260) (lf 44535120453701) (lf 9445818464107209818288) (lf 17593863946260)) (node (lf 106113677893785) (lf 8265082710607389065360) (lf 3227913) (lf 106113677893785))) (node (node (lf 11074084997) (lf 4228243495) (lf 9445746397716005191840) (lf 131951596797976)) (node (lf 14027071633) (lf 105565532782744) (lf 1958123) (lf 13422420040)) (node (lf 1286291) (lf 876623) (lf 974903) (lf 1286291)) (node (lf 11208532131) (lf 531476438915366982) (lf 3309863) (lf 11208532131))) (node (node (lf 40134926016521) (lf 97318524526761) (lf 59380607778852) (lf 100066832859176)) (node (lf 1946329093) (lf 35738356260913) (lf 69826572574827) (lf 123159664394326)) (node (lf 4228112407) (lf 15906513101) (lf 884796) (lf 4228112407)) (node (lf 56627600613411) (lf 123709622509721) (lf 3342663) (lf 56627600613411))) (node (node (lf 95117487743109) (lf 8855234388183685070992) (lf 130857387475110) (lf 1695916)) (node (lf 10256632915856673923090) (lf 4899512325) (lf 8855513644349823500462) (lf 10256632915856673923090)) (node (lf 35736342732817) (lf 62127843418185) (lf 141304358904001) (lf 35736342732817)) (node (lf 8486285992611741450374) (lf 123709890863261) (lf 3285391) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 1843297) (lf 17046757502)) (node (lf 927837191354318982) (lf 101167352037526) (lf 132506789404873) (lf 123158187999296)) (node (lf 88520954929289) (lf 468418346611163144) (lf 974947) (lf 88520954929289)) (node (lf 123708011454621) (lf 6107586579) (lf 3211535) (lf 123708011454621))) (node (node (lf 13221666949) (lf 1433767) (lf 843875) (lf 100066027552796)) (node (lf 3422724115) (lf 499741) (lf 893035) (lf 131954818023496)) (node (lf 1794195) (lf 1794253) (lf 7986798679) (lf 1794195)) (node (lf 2751766563) (lf 122610110881991) (lf 3309873) (lf 2751766563))) (node (node (lf 9740205152083120300036) (lf 132503030849705) (lf 61029808365639) (lf 11274936360)) (node (lf 10537312403) (lf 35738289045536) (lf 69826438324327) (lf 126458870415456)) (node (lf 1319071) (lf 8707854109071898083468) (lf 572024230805094494) (lf 1319071)) (node (lf 56628540137507) (lf 14564270233) (lf 3293515) (lf 56628540137507))) (node (node (lf 112711552966797) (lf 3691405347) (lf 7047274569) (lf 16107536496)) (node (lf 118208171548823) (lf 13758931077) (lf 508967238281003088) (lf 118208171548823)) (node (lf 53328528744465) (lf 53331750363153) (lf 141304291655872) (lf 53328528744465)) (node (lf 468400752277372964) (lf 53332690034775) (lf 3187075) (lf 468400752277372964)))) (node (node (node (lf 1089541) (lf 1925295) (lf 53332622835744) (lf 100065759117336)) (node (lf 5435957257) (lf 12282282134) (lf 131957033582792) (lf 13423370312)) (node (lf 119309428007049) (lf 7969930299079227113608) (lf 1007667) (lf 119309428007049)) (node (lf 123708011454609) (lf 1777861) (lf 3326223) (lf 123708011454609))) (node (node (lf 1237127) (lf 62125695688745) (lf 6913024035) (lf 10469629980)) (node (lf 369322658711633939) (lf 69823350956079) (lf 893005) (lf 15033172047)) (node (lf 32987496554508) (lf 1053962173398220994) (lf 1007723) (lf 32987496554508)) (node (lf 335909) (lf 999917878962077846) (lf 3326271) (lf 335909))) (node (node (lf 110511187370117) (lf 132503030833321) (lf 4353900032388126785574) (lf 126455112319016)) (node (lf 10537312389) (lf 140750441873568) (lf 110621361574202983892762670) (lf 139653412798566)) (node (lf 14966579351) (lf 778319) (lf 572022031244836926) (lf 14966579351)) (node (lf 10847144912193109418018) (lf 14967087323) (lf 3342673) (lf 10847144912193109418018))) (node (node (lf 647185) (lf 4026941476) (lf 7047274537) (lf 12214460470)) (node (lf 6715326495144419672198) (lf 1468220762757857351) (lf 141303419363561) (lf 6715326495144419672198)) (node (lf 87046201075363972919820304) (lf 123709085556937) (lf 3227907) (lf 87046201075363972919820304)) (node (lf 97318121824421) (lf 69825498701855) (lf 11275395112) (lf 97318121824421))))) (node (node (node (node (lf 286739) (lf 97318121808009) (lf 140202833862875) (lf 13422878792)) (node (lf 1302673) (lf 34638307680279) (lf 860233) (lf 131953610063926)) (node (lf 13745439023113) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 13745439023113)) (node (lf 123705863954585) (lf 123709085524113) (lf 3350935) (lf 123705863954585))) (node (node (lf 4630683653) (lf 3288719399) (lf 141302345441441) (lf 117657945423896)) (node (lf 10805715081) (lf 105565532897448) (lf 7449960547) (lf 15436636262)) (node (lf 7969822190145161576584) (lf 647245) (lf 1040503) (lf 7969822190145161576584)) (node (lf 6644080675) (lf 52232641470535) (lf 3244321) (lf 6644080675))) (node (node (lf 40134925950981) (lf 11215908654132681310224) (lf 59380608024644) (lf 131951865233436)) (node (lf 1946329107) (lf 11732696719620923834398) (lf 131957301805228) (lf 16107823216)) (node (lf 2214846487) (lf 7315497029) (lf 999532) (lf 2214846487)) (node (lf 94569074278532) (lf 14564384969) (lf 3211591) (lf 94569074278532))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 1071984270166769830) (lf 1597612)) (node (lf 47832447000599) (lf 1630403) (lf 140203907735727) (lf 47832447000599)) (node (lf 53330676293663) (lf 1958095) (lf 140754603065566) (lf 53330676293663)) (node (lf 127005875298467) (lf 14832853149) (lf 3318163) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 8560081976655523119240) (lf 140202699579551) (lf 15033491552)) (node (lf 1433735) (lf 531458844581576726) (lf 7584161833) (lf 12885549120)) (node (lf 13745371906056) (lf 40136939708425) (lf 9445818464106941382832) (lf 13745371906056)) (node (lf 123705863938201) (lf 8855378520966094717072) (lf 3326217) (lf 123705863938201))) (node (node (lf 13221568645) (lf 7449468967) (lf 9445746397716005126304) (lf 139648178307096)) (node (lf 7674638256168252833928) (lf 4362575901) (lf 1941613) (lf 13893173320)) (node (lf 1794205) (lf 1486246157188972620) (lf 8523800679) (lf 1794205)) (node (lf 1351843) (lf 531476438915366934) (lf 3326247) (lf 1351843))) (node (node (lf 40134926082057) (lf 106114751783085) (lf 1892455) (lf 105564391079976)) (node (lf 10182728842672787832836) (lf 35738356162593) (lf 69826572574823) (lf 126458199326806)) (node (lf 6375596055) (lf 15906480325) (lf 2089087) (lf 6375596055)) (node (lf 30239724216359) (lf 119311441666201) (lf 3195211) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 450611) (lf 1908841) (lf 14362706006)) (node (lf 10256777044239291965458) (lf 1459208065542299652) (lf 9372026984762365821102) (lf 10256777044239291965458)) (node (lf 53328528777233) (lf 62128917192781) (lf 141304358772929) (lf 53328528777233)) (node (lf 1384489) (lf 14832738461) (lf 3309935) (lf 1384489)))) (node (node (node (lf 1597587) (lf 1433773) (lf 53332689952801) (lf 85772107743256)) (node (lf 1187857) (lf 12349530278) (lf 132506789404841) (lf 126456722931776)) (node (lf 119307817394327) (lf 128107668906183) (lf 974899) (lf 119307817394327)) (node (lf 106113677861009) (lf 1522266157846519826) (lf 3244303) (lf 106113677861009))) (node (node (lf 13221798021) (lf 1958063) (lf 876643) (lf 105563585773596)) (node (lf 5570207763) (lf 35738356211759) (lf 925805) (lf 139651399532616)) (node (lf 119857371906194) (lf 1925325) (lf 7986798647) (lf 119857371906194)) (node (lf 2751766563) (lf 122610110881943) (lf 3326257) (lf 2751766563))) (node (node (lf 84122371432581) (lf 132504104607919) (lf 61029808136231) (lf 13892911144)) (node (lf 86321931657349) (lf 35738154827808) (lf 69826438291503) (lf 131956428636256)) (node (lf 10805829783) (lf 1695823) (lf 572024230805094462) (lf 10805829783)) (node (lf 56628540203047) (lf 123709622395033) (lf 3342667) (lf 56628540203047))) (node (node (lf 918828891648401540) (lf 3691405331) (lf 7047274537) (lf 17047060606)) (node (lf 118209782161559) (lf 918844288368394372) (lf 508967238281003056) (lf 118209782161559)) (node (lf 53330676293657) (lf 62127843385361) (lf 141303352131776) (lf 53330676293657)) (node (lf 468396903785332744) (lf 69825498701915) (lf 3219847) (lf 468396903785332744)))) (node (node (node (lf 1409359877) (lf 1925283) (lf 6510215200) (lf 105563317338136)) (node (lf 3288604689) (lf 106115288719529) (lf 128108541313192) (lf 1597519)) (node (lf 6789122479188201341064) (lf 8560226109437932765320) (lf 811091) (lf 6789122479188201341064)) (node (lf 8264866511433774596240) (lf 1777813) (lf 3178773) (lf 8264866511433774596240))) (node (node (lf 1368199) (lf 62126769446959) (lf 7315677253) (lf 13892812828)) (node (lf 1220755) (lf 69823350956063) (lf 132507057873069) (lf 15034081376)) (node (lf 10805813397) (lf 1679437) (lf 1007707) (lf 10805813397)) (node (lf 2751766533) (lf 122060287959190) (lf 3350935) (lf 2751766533))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 4353927054535982366758) (lf 131952670539816)) (node (lf 1237015) (lf 140750441808032) (lf 132507192090855) (lf 139654083887216)) (node (lf 1318945) (lf 909391) (lf 141304358887647) (lf 1318945)) (node (lf 100616656707747) (lf 1810651) (lf 3227987) (lf 100616656707747))) (node (node (lf 647199) (lf 4026941460) (lf 57731273269289) (lf 13893025846)) (node (lf 7895918115861830975622) (lf 1468229558850879559) (lf 141303419363537) (lf 7895918115861830975622)) (node (lf 88521357631641) (lf 132505178579145) (lf 3252619) (lf 88521357631641)) (node (lf 92919941079177) (lf 69825364451415) (lf 1409159) (lf 92919941079177))))) (node (node (node (node (lf 141839281831940) (lf 128105521160357) (lf 140202833862871) (lf 1105999)) (node (lf 1433745) (lf 34638307581975) (lf 860201) (lf 139650191573046)) (node (lf 18143619768329) (lf 8486466157489704943750) (lf 9445818464107210014896) (lf 18143619768329)) (node (lf 123708011454623) (lf 132505178546321) (lf 3178761) (lf 123708011454623))) (node (node (lf 4630814725) (lf 4228259887) (lf 9445746397716005191888) (lf 123155503644696)) (node (lf 11879456905) (lf 105565532897432) (lf 16040960235) (lf 16107724912)) (node (lf 7969822190145161560200) (lf 876621) (lf 974951) (lf 7969822190145161560200)) (node (lf 6644097059) (lf 52232641470487) (lf 3211559) (lf 6644097059))) (node (node (lf 22541666230281) (lf 11216124826914795094032) (lf 59380608024612) (lf 139648446742556)) (node (lf 1946361877) (lf 11732696719070564040734) (lf 1957999) (lf 17046683727)) (node (lf 4228128799) (lf 14027432133) (lf 8188166204) (lf 4228128799)) (node (lf 1368103) (lf 14564384921) (lf 3227975) (lf 1368103))) (node (node (lf 1207006482650996740) (lf 132503030800529) (lf 127558852591782) (lf 13423181896)) (node (lf 47832446984211) (lf 1613893) (lf 140203773485287) (lf 47832446984211)) (node (lf 35736342732825) (lf 1712209) (lf 17114710238) (lf 35736342732825)) (node (lf 127005875364007) (lf 15101305037) (lf 3211631) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 8560118005452542083208) (lf 8265145767599913156766) (lf 15436144742)) (node (lf 1433759) (lf 531454995955236886) (lf 62129453998121) (lf 13893107776)) (node (lf 17593863946248) (lf 468418346611163204) (lf 9445818463007429755056) (lf 17593863946248)) (node (lf 106113677893777) (lf 6107619411) (lf 3178765) (lf 106113677893777))) (node (node (lf 13221601413) (lf 7449600047) (lf 9445746397715736690848) (lf 92369446043676)) (node (lf 1204243) (lf 532541) (lf 7584194667) (lf 117661166649416)) (node (lf 1302675) (lf 1695949) (lf 8523800663) (lf 1302675)) (node (lf 1368227) (lf 531472590289027094) (lf 3178801) (lf 1368227))) (node (node (lf 9740061028098951421956) (lf 132503030849709) (lf 61029942616135) (lf 13087604776)) (node (lf 86321931657363) (lf 35738289143856) (lf 62129856897071) (lf 131955757547606)) (node (lf 6375858207) (lf 13758931085) (lf 69827243663423) (lf 6375858207)) (node (lf 56628003282983) (lf 15101272265) (lf 3244363) (lf 56628003282983))) (node (node (lf 112711552868493) (lf 417827) (lf 7584161895) (lf 15033794656)) (node (lf 100615582834835) (lf 13758963909) (lf 1974385) (lf 100615582834835)) (node (lf 53330676293661) (lf 53331750395921) (lf 141303419248833) (lf 53330676293661)) (node (lf 26940786663461) (lf 1008927827197264028) (lf 3342703) (lf 26940786663461)))) (node (node (node (lf 1597603) (lf 1417379) (lf 6510329936) (lf 92369177608216)) (node (lf 2214731785) (lf 12349530262) (lf 128108608430249) (lf 131954281152576)) (node (lf 119307280507017) (lf 128107668906181) (lf 1007715) (lf 119307280507017)) (node (lf 123705863905425) (lf 14832836805) (lf 3260687) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 811043) (lf 13087506460)) (node (lf 3422740499) (lf 35738356211743) (lf 7584194637) (lf 14362001487)) (node (lf 1286173) (lf 1794255) (lf 7986667575) (lf 1286173)) (node (lf 303139) (lf 122609976533143) (lf 3244351) (lf 303139))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 4353927054535982596166) (lf 117659019165736)) (node (lf 10537345173) (lf 106115221553312) (lf 110620845065368920025317422) (lf 139653010145376)) (node (lf 1302679) (lf 663631) (lf 572024230804963390) (lf 1302679)) (node (lf 10846928735012546469922) (lf 1008925627905540248) (lf 3178833) (lf 10846928735012546469922))) (node (node (lf 253969) (lf 4094058517) (lf 7584161895) (lf 105565330604086)) (node (lf 118209782145171) (lf 1630279) (lf 508967238012370992) (lf 118209782145171)) (node (lf 53330676293649) (lf 62128917192721) (lf 3162371) (lf 53330676293649)) (node (lf 468400752277372936) (lf 69825498701911) (lf 10201653272) (lf 468400752277372936)))) (node (node (node (lf 2483101701) (lf 11879686309) (lf 123710025212113) (lf 13087473688)) (node (lf 5436088337) (lf 106115288719513) (lf 131957033337000) (lf 1695939)) (node (lf 7969714099905612644488) (lf 8560262138234951729288) (lf 811059) (lf 7969714099905612644488)) (node (lf 8265006124671624773776) (lf 14832672917) (lf 3195157) (lf 8265006124671624773776))) (node (node (lf 1630343) (lf 35737416572945) (lf 7315677221) (lf 117658213859356)) (node (lf 1237139) (lf 69823216672815) (lf 132507057627309) (lf 15435874383)) (node (lf 14832378013) (lf 5436448837) (lf 8523833451) (lf 14832378013)) (node (lf 303109) (lf 118761685827734) (lf 3178821) (lf 303109))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 131407277777095) (lf 139649252048936)) (node (lf 30238247673875) (lf 1153027619828400288) (lf 140203907735787) (lf 30238247673875)) (node (lf 35736342749213) (lf 1712335) (lf 140754603065566) (lf 35736342749213)) (node (lf 100617059377319) (lf 1827035) (lf 3277139) (lf 100617059377319))) (node (node (lf 647215) (lf 3355738132) (lf 925801) (lf 117659958689846)) (node (lf 7896026205551422750854) (lf 1468229559387799623) (lf 132507191877809) (lf 7896026205551422750854)) (node (lf 106113677910173) (lf 132506252353741) (lf 3260675) (lf 106113677910173)) (node (lf 128104447402149) (lf 69825364418591) (lf 12214919222) (lf 128104447402149))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 140202833862815) (lf 1695879)) (node (lf 1695889) (lf 279253416822489110) (lf 7047028777) (lf 13087801408)) (node (lf 18143619751945) (lf 1646665) (lf 8892402629997261095088) (lf 18143619751945)) (node (lf 88521223381137) (lf 132506252353681) (lf 3211529) (lf 88521223381137))) (node (node (lf 10000343173) (lf 7449485359) (lf 8302034753247350751392) (lf 126454038577176)) (node (lf 14026940553) (lf 101717040758936) (lf 1941739) (lf 17047249022)) (node (lf 1302685) (lf 745551) (lf 974935) (lf 1302685)) (node (lf 441380253823434787) (lf 47834326425623) (lf 3227943) (lf 441380253823434787))) (node (node (lf 40133852274697) (lf 11216124835161333678096) (lf 57181181870116) (lf 11544100904)) (node (lf 1677893637) (lf 1581121) (lf 62129856929895) (lf 17047347326)) (node (lf 6375612447) (lf 14832771277) (lf 999484) (lf 6375612447)) (node (lf 30239321546787) (lf 123709622509769) (lf 3293511) (lf 30239321546787))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 1071984270166769830) (lf 1409103)) (node (lf 47832447049751) (lf 5167980613) (lf 140203773452463) (lf 47832447049751)) (node (lf 53328528777241) (lf 53331750395977) (lf 141304358904033) (lf 53328528777241)) (node (lf 6715398561535624495238) (lf 15101304989) (lf 3244399) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 9371954918371161129118) (lf 16107233392)) (node (lf 1695903) (lf 531458844581478422) (lf 7047028777) (lf 117660629778496)) (node (lf 17593863929864) (lf 468414498119122952) (lf 1007735) (lf 17593863929864)) (node (lf 123705863938193) (lf 5839151123) (lf 3162383) (lf 123705863938193))) (node (node (lf 11074183301) (lf 1450159) (lf 9445746396616225063072) (lf 11544002588)) (node (lf 1543675923) (lf 4362575901) (lf 7584194667) (lf 123158724870216)) (node (lf 1794207) (lf 1679555) (lf 8523800631) (lf 1794207)) (node (lf 1351717) (lf 531476438915268630) (lf 3244337) (lf 1351717))) (node (node (lf 9740205143287027277828) (lf 106114751783081) (lf 57731273252903) (lf 109962437656616)) (node (lf 10268876947) (lf 35738289143840) (lf 69826572574767) (lf 139652339056726)) (node (lf 423372451981025302) (lf 15906611405) (lf 69826438225983) (lf 423372451981025302)) (node (lf 56628540153895) (lf 15101272217) (lf 3260747) (lf 56628540153895))) (node (node (lf 95118293049477) (lf 417811) (lf 860263) (lf 15436447846)) (node (lf 100615985504407) (lf 13490495621) (lf 62129856946257) (lf 100615985504407)) (node (lf 35736342700049) (lf 62128917192777) (lf 141304291786976) (lf 35736342700049)) (node (lf 26940786647049) (lf 1826911) (lf 3252619) (lf 26940786647049)))) (node (node (node (lf 873787397950718084) (lf 1925293) (lf 6510329888) (lf 11543969816)) (node (lf 3288473609) (lf 101167352037526) (lf 132506789159081) (lf 139650862661696)) (node (lf 119309428072601) (lf 8560262142083443769540) (lf 1007699) (lf 119309428072601)) (node (lf 123708011454617) (lf 1810649) (lf 3293455) (lf 123708011454617))) (node (node (lf 1122439) (lf 35737416622121) (lf 7181492323) (lf 109961632350236)) (node (lf 5570224147) (lf 69823350956087) (lf 7584194637) (lf 14362992726)) (node (lf 32987496554516) (lf 1925327) (lf 1040507) (lf 32987496554516)) (node (lf 2751766533) (lf 122060287959238) (lf 3277119) (lf 2751766533))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 4353927054535982596134) (lf 123156577386536)) (node (lf 10268876933) (lf 140750441873584) (lf 110621361578709332567638062) (lf 131956831289446)) (node (lf 1826975) (lf 647239) (lf 572024230268092478) (lf 1826975)) (node (lf 10847144907794660253730) (lf 67076518273106) (lf 3211601) (lf 10847144907794660253730))) (node (node (lf 385041) (lf 4093943829) (lf 7047274569) (lf 13087719478)) (node (lf 118209782210711) (lf 56630687899719) (lf 508966138500743216) (lf 118209782210711)) (node (lf 87045020344130017658339344) (lf 101553901283135817486237712) (lf 3195139) (lf 87045020344130017658339344)) (node (lf 468400752277356552) (lf 53332690001951) (lf 10470088732) (lf 468400752277356552)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 123710025179345) (lf 10201194520)) (node (lf 5436219409) (lf 101717107875993) (lf 1925227) (lf 14362894422)) (node (lf 7969822190145161576596) (lf 8560262142083443769480) (lf 679987) (lf 7969822190145161576596)) (node (lf 8265006124671624741008) (lf 120960776175764) (lf 3277079) (lf 8265006124671624741008))) (node (node (lf 1122313) (lf 62126769446953) (lf 7315726373) (lf 123155772080156)) (node (lf 1220629) (lf 69823216672799) (lf 131957302051020) (lf 15436734566)) (node (lf 990879889489035404) (lf 7315529805) (lf 8523833435) (lf 990879889489035404)) (node (lf 95119098552483) (lf 122060220711062) (lf 3195205) (lf 95119098552483))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 130857454854342) (lf 12215222326)) (node (lf 30238650343447) (lf 1153027619828400288) (lf 140203907735783) (lf 30238650343447)) (node (lf 35736342749209) (lf 1695943) (lf 17181958382) (lf 35736342749209)) (node (lf 127005338443943) (lf 15101305051) (lf 3342675) (lf 127005338443943))) (node (node (lf 1216014783430770704) (lf 4026826772) (lf 7584161865) (lf 123157516910646)) (node (lf 1253401) (lf 127008023060679) (lf 132507057856721) (lf 1253401)) (node (lf 123705863954589) (lf 132505178579089) (lf 3285391) (lf 123705863954589)) (node (lf 97318121824393) (lf 105785658228184424664121374) (lf 12886007872) (lf 97318121824393))))))
set_option maxRecDepth 524288 in
private def p2289659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c00b46358c16198a30ec5f50c3918062fe864c8bef17fc31a45f38c1217ca2f8c60d0be117be2fb85ee8bd318442f445e38bf2178a2efc5fb0bbd177630185dc8673181c19c45bb8c0a16ea171c03d05c50c161af830486030d7c180430386be0c0a2edc6070bb50bf61ab82fc85f70d5c17d42f986ae0be219cc6010671005600a83388017002c19c401380260ce200bc6a5002d198e35080168c3b187400b464d8cee005a31ac687002d17ce34f80168be31a8c00b45ef8c6a005a2f4c6a7002d178e32680168bbf198c00b45dd8d32005a2edc69d002d16ee34d801685c70b8c00b432f865e005a170c2e1002d16062dd85808b7316ec2dc45b38b7616ca2d5c5bb0b55162e2dd858a8657178c195407f8bc601fa2e3c5e30b8d00162f48004872717bc1c945a78bde169a2e2c5ef0b8917462f987328aef17cc2bb45bf8be616fa2cec5f30b39163e2f8858e8727176c1c945978bbe0e4a2c9c5dd07250cae2e8832a80ff165c03f458f8b1e01fa2bec59300fd00162be80048b031604002441d86c21072394c29f0e5112963d784a48dbf14d436f45cb86b6172a370c5330dc11d1e1e887468e8311bc3a0424f8536093a26bc35b09ad0dde1aa837689ab0d6c26a44d986b613621ffc35907fd1e9e24987a687170d741c5438986ba0e2207dc03901f503f601c80fc81f300e407c41e9807607a2274c36309d1079e01d81e6881f0d8420742f385c20bca275c36309d510361b0840c860b0b8c182430185c60c02181c2e3060515661b085588e1b00e438647fd8862115a3fdc50f0a8d1fe62b5840508511fde15887a8863b0bfc18e45958b2a01fa2dbc5b705811fd6071828c8fe712fc11045778aee00123f8c3ef0f411fbe04f82428fdb015410347eb8996154a3f4c1cf03e51f9e1f785648fcb147422247e3888a147413e43c7880a0e041e3842489fb101c21584fd0ac5093612f824d0121172e19584d50b9617cc2f247e181de0a523efc03900760a623eec03900760a423edc4dd0abd1f6629b85428faf06e430a47bb8f760b6a3eac3fd07f61c3a3e9c4c50ac916862d0807e8fa301fc0bb85a18b1e17c42d047cf89ca157a3e6c56b05b51f2e25382208f93036c01f811c8f8f14dc3e2c4b30a851f0e16185b78b6e01fa2cac5e90b291f0614283ac8f7f12ac11047bd8956150a3b7c5230edd1eee09387448dfb09ac37e467d8a4e14a433e47b184d60a22252c7b109491ee624884df0a151ede13586f88f6b06e413e4729852a0a4c07787288f67077414944a58a1614341a784a506710f661ec83b68ecb148c3b24467807600f4233441d8ad6107420387450a111ec617082e3062d1c6e130871a8f5f0d8c1ae850a8f5b0dbc27b47ab8e6e09e23d4c5370a8d1e9e0ef84e108c11e9639b827a8f470e341f883a88f4314dc2aa479780d61e5a39dc7350e761e5e0c3813e8b9b1a44345869509661e5c1b7836b08fa17342a145758be215d400245cd8a2a14ec29c844508860cac0de85cd05d617062f785c08f3f0fbc2b0479d844613ca3cbc69509661a442b9847d09e213143cb84148f370ac42a4479980c6083a3cbc3ef07ea157434b45898bde16223cac5490f27150c13b87508f23137c22f478f85361c7a3c6c2ad0d2d174e2e9832a8f17031413d478984d60a323c3c2ad04f11e161b883108f0718443638734863b018c18e478185fe117a3bfc0df01ba15ea3bec1b90ddd1dee0e282968ef3038c29a828a8dd30bdc22c424b84b6092c048424384861ba403f45918b2201fa3bbc43108a91dd6062827c8ee70784149477182da0b4a3b7c5290d091db62e6832a8ed703cc14a47698096043a3b3c189027d1d9629286d88ec703cc3b0c29f05291d7e0d7827c8ebb056c169475b8222081a3acc4970a19173e0ed82928aff0cac2bf85ce8eaf071422c475580e208823a9c04b02151d4628a84448e0b060c382474f86de0c4237ec5330df91d3629685370e591d2e0e7847b03e50b1603f82c50b6f16542f485b68e9312cc2a2459b800a032c2ba85f10b35094612880908e8f0164177831c8e8b099c12980908e8703cc39347418862111239fc3dd0ac91cf629b85448947128425184428ab3055c1ee840e8aaf156428785568e7701ac39a473989c6094428547378a32151a39ac213024e0242399c5cb06551cc620285608e5f062c08e472d87ea15521bcc379085d1cae10781a904211ca60ee80908e4f0bfc1de472583b6081a391c43108de111a390c01705c20b8c18e471f83ba0a4238ec1db0521093e12781dd041d1c6e12780908e33065c08e471785fe119238ac71504aa096434a47158cc2098c338471387a2033c090471182ae04ca266c4cd098e1c3e03f832b0b2217cc2e54479839e11e40f8470d82aa02f407c470b87ea105a384c16505a51c1e0f084648e0b0654048470380fe01442c785f10b091c0629984570a3a0a322ccc5c90b0701fc2c185988dff097416d46fd839e0a2237dc1af04f11be60dc82788def05cc16746f580d60882379c16d059d15ee002807f0aee17cc2c84579800a15ec2bc46f184d609ea377c26b04f91bb6002832b0af217bc2e646eb80fe0914374c58f0be216b2373c18f02fe0242372c49303c2083a371c53501c60eb2370c1d3099a115a36fc0e707ee0ad41d5851f05151b7623e846f0dad) (ReplayFast.packedGroup 6 0x11c3c244c1801a1c7a199c4c10666130a2bfc3590afd16b612088a085930b242d644cd90621332478c5a111e124be155877089fb15b427e46a7805a1a9a44ac35911290dd61aa837491670d64459488b8a6a222a3eac3590fa91c7e14f871e902b0d6440a488d8a62223243dc35910f5245e14d8916925b1b1438746398c721c3a3aac4bd0ea91fb612b87ec922b15a448a469f8d3e1dba3c0c4910f01201e3348806860b00f41824303807a0c0a461c13f00de04a42f440298d8e002c014421f808a0104461421d87be0f9400a413d85d206f422340298d8e005400985e8801301a400480330052087410f80ab06a204f4099488d911a0eb23f6c1c10fd924ae0f08717892a1c5a43dc3f507e621ea180c03d060124a607a83be924f0dc40ba841a8dd30dc420c447188e210c4374492585ce0ba43764923855a186a285c5370aa10e26282850b069202a41c4492184ae01540e08210923f21741d6491d83c20a5a07dc0bd01f5245e14a829303ba245c13081550121246e29b87ea923312cc39e491791c20b5248ac4e30abd244e259846c922314bc41c8591121f0fe42aa446d886211b4222490d86c60d842ae490b80c6084207dc15501f50c4e230831308d1201620185608b9b1734347463b8c762012484c1b904de030413e45938a7212c42a2453d8eda164c29e852090b310cc42c490781da1c4a482c0f3078a0ef2481c4b30a9124063d281b5037a030c33b48ff856216f606287a48aeb15d42de82ea91fb0ac43d548fb89ce157a47cc1c5041523de15b87a091eb0a7c077812282a704940a9812091e7111c222834305d523c6112841b082e027c0a6857c91df089c111845691db147437c48e5836a06f435088e491d7030c13d48e984f2147422348e7836a15e2472c27b018615da122c1b9048923860c688e08f03136c3c0475584b21d52471c517075523860be809091bf0f0c1db48dd812e026427b48b19162151246dc4050ace157246cc4df0abd235e04c80950831235642e83a88f1709ac3c548d385ee0ea2468c26b04f1233e12c85048fc3068413c45ad85660ad42c785ad0a8e152429d87e1048923361358778919706d413c47e1896e1f82464c2f7075d231e0b8810c918b072c0e3857a81f3056407c48c390ea1642460c51f075922fe43a828c917b0adc29787b0917309ac45c82cc917714ec2a348b9851207b413c48b782b60b5245ac2cd05a6220c15981750e1d22ce1fb83f10e1d22c628a8442915f09fc13c80c70d4122b62c8857d0aee1a84060827a8fcb1f9413c48ab896613da454c1530529229e44c8442914b02a418c48a38372112244fc1af04fd12be257889e914308ec3f0870f113f14e42a2489d815e03a244dc46d0a56132c3bb48998a2a150a44bc0230b3522561fa83f70589078e0f1829891270dbc20c44b585560b3a256c4ad0969224617486a0911f00fc188488d8a361152404c53f0aa10dd61ba88089117038c3bc851f0755208e0dc882291130bd41d7488785ee115216fc26105bd221619f870e91070ad4440c163059d0dee1bd835090ff06f413e487d8a5e21f2128c26504a121f613582b7051521ee17c85c50ed9166622b8455039a166417c48798a32154a43bc38d071e1bb243ac27104e615da439c405076d21c629b886f856e14bc2aa486d8a5a0fd42a8486b81ea1c9a434c23f0e11219e0b8841a899b13dc279837506d61332039c073027d219617f879090c701ac09f48618456089c0f8485f8866110a42ec51b08b1216e26e855c90b31db421a85788b6308dc15c82cc83eb164403f85770b62091c0fa4857847a21560b782d290a7058406f810c90a3012c188484f896e150a426c35506b21052081c10303e5212e1aa835b09e106ce21a81b2909316b412344fd85b613f43a248478512200c145484582de15f2421c041037607da420c15f059d07d60fb81a103e920fe36180150016004c00b483d81b60a5241dc17305a520e615f82bd0b211f8e0dc87e2836706cc222483782c220d60a481089067012c0f9483186aa0d6c27a45a186aa0d6420c4147828a051c2aa41798b4205e2417c35b06b21542416c653105912d625a876c905b002c00a80130bc520ae265852b0aa120a625684330889209e06d8298901b1a3440648058016201240dc81b0abd207e40f83bc904b0ae415d857c904710c42398444904319ec00a800b0026180240fc0f7081e0eda40ec2e5088d206e26284f28e5b14b439647eb8a561faa40cc57d0b8a0bea40bc533039e11cc2188458902b0fcc1fc870e902701140b8810e9023012c24681f6901f01040f940b981ba02e2403c00b100d203600a8013001617da405c70d077520261b5870e900f004c00a85de900b005400985ee9007072c0e3877e90030d5c2cc82fc8fff139422f47f3890a195a07ec155017a03f23f0c23b095e1c3a100c1c5051a036c08e8201023d1eee2dd857a8e3f033c076812d02361c7c02e80908f5f0a7416a87e104951cce12a82a105a91a9e01987f28d4b09742b682da8d47085c00946a184da09bc2bc469f8a461d940f185e88d3b0154055457f87e60fd42e9857f0b26160421a85208d37049408d83c501f91a660dc862c8d0f09ac14545db842608542ed80908cef15e425c876c8cc71a3410b800b0d1a085410b80130bed19362b487ba802f)) (q (ReplayFast.packedGroup 6 0xde22dfc00b002600542f944878026002c00a863483eb149424381f50b1323fc32041f5890e254434f82a903ea245c36941f58552257c29488ff0b1207d431844878d3e149415484870da21fcc48b86bf0da5121e34f85290a4a0aa42438681090a19bc35f86d70ad2245437f87df0e89121e34f8529055225444af85890c0207d615482c7122e121c4a486c10d62176c02580c7018207d22c4c511060e0f0c17f88650e4e0edc242894901b60fbc2ed80c70e3e162422285bf0972175c4b1c3770829257e29389170d992576272846892b31aac00549538026005417049178ad22362435c013002a209e00585f0903f0314317469f8a461b543b786c505520b1c28889510d3e1acc247804b037204f448481f583ee07cc0e28223104e07d234fc52312a21b6c47f86450a4e1b3c3b2876f07860bfc248886b103e11941f185db0d3e02fc48b495189161afe28886be8d570fac35549418606244626f88da8a07137c248850287670ab413d42a98a1e0aa4499864a8553244407f82a90a22144c29285270a5224a4349868f0cea06e424285db017e09e4223844505ca12cc34a862109be0a542b283b3073d24a615685130df121962488864922f0bbc1cf49118a461974486c5230a261e3437c48f3807200f41de48e189c60242465c149021922de11288ac90ab143c3a447ef89be11823dac1b90c8d03e607c83b68e3723c4167407580ea1c6a10ec07504391ebe03a89168e8b01d4470425180ea094227ec07509f9002e03a800a802701d400946a380ea1a8a260c0750981092e03a824a802b01d400a473b80ea1eba326c0750c991ca603a8728849b01d4126473580ea1cea382c0750e891bce03a87048dcf01d439a409180ea0242363c0750dcd1b0e15686928d7f06e435dc4b308891ade15686608d570364346c2f1073d19ee15882ad0c6519a60da86768ca70704105802b004e0e7a0fac71f021a05840fa4621856218cc330860787c60fac33145db8a261ed22c4c51111e51406120885489df05d412082d2896f0a6c1494363857e1fba1b0c1a10af50d7e25b854880eb2544259807486bb13bc13f41a7886a069a0f3c1ad03cd0cd606d83ae80eb0d8c1ae89530d8601d42818507066a254c361835d06c601d428185670d8e1ea44a986c306ba0d8c03a85030ada0ab43464337837207da14bc0ed052d0cd61b083630aca25742b8427585561bca027c04f0b1215f203ac27500e90cb635088cb0af109d615689590a8d023e0ba8582810f073c143407588d6254c361835d06c61a3403a86530926125c13186bf0d5614242b4856d0d8e1aec21886530d1a0cd419b832d04ea04f433487f70c76023c043835383822502047c525015a023c13e81b50aee14dc1a987d9097212c42bf87a1127e105c20a8145013a1642047c35f06c209ac33d829b125222da043c607011e021c2ed42758a6e10c429283530fb2151c25c84b1027a09d413b85210e4602cc2bf87a1127e105c20a8145013a0c244b3883908b207442bb40758d1a254c361835d06c601d44af86ba80eb01d433d85290d1a11ac361890d0d8e14dc28089630c422444071846b0d1a01d433d85290d862434363853712c6188448880db12d61ada488c353051a0a1c38f82bd057e244410f887503e6008408549638d8601d433d896312ca1ada4b5c35f06c20efa4b2c52906be0d84135828d01b60f141dc49638d1a2434363853708d614a439682bd04d60a344b186bf086214841d3c3a708b1258e07f846b0a521244355853706a609ac3be895b037223f41468043009202bc488859d0195140603a867b038a073c28086be906f0f141db450186be0d8c23440758d1a1b0c14085010c42258c35d89650d6e149c48686c707ea25643a6893f106e03041fa846b12d601d40228171058210642da809f126207da4b5c3f512ce25a60b0841692cf0d4c2db483786a6204c41b85b692cb11ac34685010c42258c35d868d12a61b0c1af835306ba0d841b183b7077e0f0c06d86ab00961d4c38f810d02c20304063895d0a1215a436381f50f5209dc0fb822303e5258e361835d12a60d8c4af450192a61b0c1ae83630a02257e2b6895e8a03254c361835d06c6257c35d829d0a0215a43638961116f22dc35b4961853a1daa45bc3f5116e105a4afc50912bb0974334495b837207ca486c569121925661b083630a6e15943634957815e0a324aac27301ba0a324a9c4ab12a30d841b185650fb21b1a147c4850cb50a1e1478513050d253e15687a8890312043a8494d8a3a1444144494b855a19d21cdc39b027d25260dc865a86a30fac1a847518ea2150a4a3c2ad0e7925161f38426927b0ab42a4493b8cae08fc36944878902121c358444989661122408c50f0a891e16024878489df0324350446d812e043a11cc53f07e61544277841483b3122c025881103e611b422481b304720ba42bb85a503b11806300867b0bfa2384109865e8c0324ec32f860100e201bc49e4601827e036406882150c0124f6095893d1041250e2b4885a928301bc110493f8aaa08b42a8493b9276085c32f493d8252086c300493b87d60f8c4104067831a019c09f40eb8b2a167c07548af855a22ba49cc93303720ab449bc51904f124d625c854892670ab42a34931836e06c42bc48a188fa13d238fc045118d1a9e17886a68987) (ReplayFast.packedGroup 6 0x24237cc5e9042a19ca305c1dd040d0f2e1e581170da201dc14f876101b603cc077811507a21b24348860b0d5e11dc17b83ad111a147c28d84cb08b21b4c0e28251040e06bc3c345a58aee16940ea45db838a11c21e5c117129e176c1f783f50d1e03cc1e58303077d176e4a781170d26176c06d80f30d1e0f4446486888dd30ea428d877b08b11afe02b80d30d7e046c0bd80908d7f01740c3811a8d0705ec38b4623842a19aa2edc76100ed171e3ee85db052116c60ad84168b471a3c1fa859f927e105c20a8147013a1f42287c77107160e5c38d44b791ae07da1e4c3f7075d07a6155838b072e16c41e441ad835a07a2216c2f70c6d06b60d6829883d30a6411881e8871314e444243798a6e154a08bc11700ed0d76057859a82ef0a7c1494117853e1dca03bc1170d2e01dc0b5c7f70c6502d60b586e880ef0d7408b86910d2e192c345828101fe04d41e283d10d1e1a241fa807708320dc41bc83ab016a05240bb872c816b02d42cf85950a6e24fa1bcc51f071e09ec13c81b70362166a0bbc5370d2d01de24783f50d1605dc03b814311c6051a03bc0770fa105de04d838880ef01dc49f81770a32145c2d1827b04f20eac057893086bb19ec08b86b70c420de208bc11706b90f261e482d3059e08f441243c982ba05a42be439792620aa21c5c26f11d50e26024833686bb253c36a42c58b8e16a208bc3d1022d03a615d8880816b227407480b504f508de1ab8818822f0a0408b867b0f521b1432e86b30c8a05b420b8771059e0534493823705890aa61ae8278822f253c1cb867301aa08543cb88c3022e0aa21bcc0d50fbe1cd2154c7dd0dcd087606680d30be507960f28298814f087440e85250a521a04053862712c2087440e85250a521a04053862701e61d84154431d836a15da16fc29f01e60f14482830300c61c4c09080d70e3a17c2154c21d0a4a19640dc890d0d25087629480a70ede08741bc82a90cfa1864324840507920c74488868307120a842b581970ff210b41a382df07150e261548529129621521bcc21d0ede14a405382a90cfa1864324831d06f20a8425b86830ad2137c131849307120b7225bc52905520de428784b311b615121bcc5290552252c3fd42a98552078425b82a906f2219415481e106f21dbc053850f12461d2435f862885530de410e80a70c2a0aa44b0864a86f3029c29383790c45144e3f98560863b0f2c17f8063092a0c743ff831f068a208420483b686f3149c10e865503c20a7c1bc85cf01da17cc2eb87ed0cd50876289821d0df21f5c29488db8562180210ec21d0fae258428788db0fae1dbc3a4895e91b7087429387d7053a1f743b582b10c7a19ac0c4873a843b029c3b787d70a52186410e850f122e1d24314421d8562184c30b812b042a085c09487df0e52187410e86e68e53002c00a87288faf24a446d87d7014e0f1430d48db8a4e24a434747d78fae14a4293851312521a3c33a80f3037209e433a867b0d6e08543ef812911b617da486c5130f0d236e37388cf81a6014c0c3811c8faf07ac05387d7014e144c491827890230704339476f9022148c053862b0a4e1b3c4b0876e90cb03cc1bc48118a46029c31585270d9e1dbc079890d06f21972402c3850f711fce20580908fdf064c0c080908f9f017c09247658926233a394c0130c3908ee159823b05991c5e0c380908baf0a7c3ee87288b1313141f785628a23014c09244a580be061c0924379853e24720ecc4090ac1029e2c480a706f215ac0ec8731103907660ec80a706f216242eb87f30cf90c3e1e0819107ce1fe2053c0a70a4a14a434085890eca207420281d907820edc47983bb060603dc1878567092e0e04128842507be1292187c0a70a4a144442a86d6814f029c3b785110b12143c294867d0e92244434140a7861e07640f085110b12144c38b87cf09be215405347cf83b20c3c28881e10e2e162428988db0f9e029e13d8671018a029c32147cf8a22215238bc52703b2143c3e741f587be07d236dc49309be118a187c5110a46149c36781d903c21c5c35981e10a1e144c24187490db619cc249825904f2204438381af08820bd418745118a22149436145118a2214a44a545118b12076429180ff0f1a144433d86b7014f0f04479840507820edc0f083bb01ea03dc2b283e709ce117404886c704ae251432980a705c606fc1054589900a14940ec87ef0a521a042c487af85361f743d7481d8a4a149c36548058a521fbc47f88050c031804318480583b21fce0f084b68fdf0de40ec85250a4e14a415486930d1e19d40f0892b0d121dd434884830d2a15cc259836f09e213142af430f841600fc18747cf8e921b343bac4930fdd1afe24984df08c60a64356c3b50ac9144629385250a211a7e24a84648a2319f436581e10a21176e0ee80908a2303ec14c437983b21dbc3b281e1096e148c34b82a98a1e24ca0ecc1d9055223fc31685290c92191c10b81290256049c10a82130bc620b43ef8091043b03641f5806683eb0f941e0821d0016004c17183b683b30aa40fa85110ad61cc429485270a4a15ac40286cb0f9e06e42df85db018a030431e819106f21ab40ec895e8a2307d42918513037214441f387750c89144629185270d9e0f0428841d989660762288c4850372144c13e8511017e20741cf45d78ad61cc21bcc3e5079a))) (q (q (ReplayFast.packedGroup 6 0x1644135827b11a20a3406380c1034215da1d8c3b1110a0c0a0b7c16f0cbd1cc639886670cda227437b47318cce19ac33680e302e60ffa33ec2b5108105be0b782ad0cda199c37b883b05921e7c20c416f8e6219f415686670cbe19ac13580e304f6031c466828d11a20acc15a81a1115a05bc28083ff821a0b4c167809705660ad437543c78a2e14ec1ff83aa83eb1014439885b03ea0f1c4a047cb80de084c00382f107d6015409f815101211c760e0806f0e391a9e03780350f961a9a38ec05b0e391b6e0f086da91730fac1f18486915722ec3b6489d907613bc1644873878221ca44bc1bd11cd1d6601e83bf0c110f861f483e1067109461288259001a001c00785de89470024251405580aa070401a4385870a1d623eec6f10cfd14d629a87dc878f159c1e3488b8c1a1b9c33744a9895208cc27447f982ae0f74206425f86fe097c3fc488589be15920f1c14d03c520d60a288349103085c27448798d6a1c3a438c5670ac2157c20388e08e230f7438844f989f215ca432c7e7082d1b1e23e88aa88471b1c003803d0be610143988423077121762b2873f0e2111b623682d2905f14dc417443b8a4210ec2a1421b8436177a42ac2150be1211643a8520904b1ef42834821801a001c30e481d8dd21dbe0dc876e85130a2414581d303a21dfa40cc3f51115204633782150eed1ffe0e282868ffb10dc22a47dd81c61f723fdc0d9027d1fce0da81bd055a1fca3fcc4bd0a191fce13d89470b2622ec13786768fdb034406c86348fbb23043bc477b871a0eaa0f2c0e30ef6079414347d780660b82288c0d70a211ec606880d90c391e2625c84428f07078414c477b8a5e21e43bc4777825217c2299c143028e1464145413984ee04e2004c3310011058e299816280cb08940324557909a155a004c08300110db61ad836c82d714c40b54621855a188235fc215118511ce00386be82c711cc0b14713801e1c4a343c0a70f1111c629884708bb7029c343434d814e1ec2118c34d0bb5079e11881e68e6b146413d472580ba081a37ac26f04f503de01c80f7012105a60b482d2896b059425a45cd90ea0a2a2cbc87d059e1bc42e688d082bf057c2cb45d982be21122e6c1430271172e02e81248b8f12ac3a0459782de16422c6c04b091e07da2c3c4b10a8515ee0e5821e8aaf160c40a85d912c5155611484568a7f235c08644a38dce097c37a43618aee161c0284341812e007445640e98a7e0fcc2aa407781d21a5c03b86850f1a1b54362826b04f6220c46885470a92164c09c853b09720d0209cc0210d0e02bc09c43418ba222d415982cb0b96164209cc2cd059e1ec404d822306c103a6074873481e706bc46840e980ee03a433a80f302721fdc31985c70cc104e61e283d10d1e1a2418083f50e9a142c09c84c50d261734249845e8553120c251413988ee0bdc1d783a9050a217209bc5810b2d03a603b8725055a09ac15b827b117a21f42ab80e9059e0b3446880af02ea088c0d080210af503262c8857d11ca0aa2032c41b013e163c2c68137027203241a080648c9311bc3bb45cb813e106a2abc35b06b2155a0b5c47b05ee2352079c94f01e605aa1ebc38d07ad03ce03b894f01e6192c33a87b70d6e171e2e38217025625622e3c129042a17da1b6c37509aa172c2f6836d0b05167e0e3835c82c7073c3fe40f381e6058c32b863f0d221ae40f4416381e6167c0b5408f82c6023a079c07701e619fc32b85c70d2103ce1e2859f0d1e03fc34583f5026a03ca2cfc3c500ee1dec324859f0ca91dee39285c7856e171a392c94b0f51176e01682f28b8f0ab445c459f87ea21c22a6c2150a1f04a431a4419813610620f2c4c5038a118a090c5210a9a115a079c5370b3d01de287829f0ee603cc34b80770a1e171c32282ab0daa05b414f85db00c61d8c18282d3046a048405f80cf01ae09fc2f481af0e490486031829f0c220484092815301da0674054831905de19cc0f285e88bb71b6414f86b30606241436785db0525171e07980770a1e03543b080ed0ce61dec02b85c68ef70a7c09281870f05143e079865d0d2e143c3bd86448a1f1b540b682ab0a1d1e1e1cb88f08ef703cc3c6877b060e12140dc88ed04f209fc223844504da09bc011872c8ef703cc3c6813501fe1acc24781b911da09e413f813d0e8709b4137859a8dd309e413f826d04de225a2e3c2150bd1168e076829483cb076c38940f38e6a03cc14f894f0ee605ac34985370bfe03cc14f80770ec60c1434783f50b4606b407680ef0d12079441586948b470a7c1fa81ad0d12018c091818702f6171a0f2c063092e09443a381e4866b00dc09041e58e561c820d6c47705ee0cd437440f38e6a253c0d6864b01e605aa0f1c149075503ce349868b00ee03fc09a85370b4604a42ff868b050203cc1de874303ca0bd41dd868907de123c2aa893f0f0a16dc0f1814105c6233c048476f91da111a0d6c1ad0e6b253c348439787160e5a0d6c94f0fee14dc345844b01fe168c07981ac8e5b0d0c2ba4419813e106238ec2ef00691c5e25385be879717dc10a8660841b112c0d6411788de116203bc3cb022e01dc3b186cf0ec21b641e886b305ee11dc308829f01b603b40778115075a146c22c81c5041a204438b420d8c22081c106825109311c6e1c780af07591c5e2f486730e2706fc103824904ae) (ReplayFast.packedGroup 6 0x82c2b084f90ac90c3e0b2826b001e001c0068635006e00e41f7830f04f602fc2d8811c861f00dc00780070072003415885ef0577035408e82b983121ec2129c03d007611a20b2c7df0bf902e601c803b053217f416185b50af2030405c40cd8c0a14dc26587eb09e20d8c27940c98a5200f401c87790c120f0418783b90fe21842032c0650da203240668693032e21dc276866f02ca019436880c9019a1a4c0cb87330f79059603288630da1033633780650da203240b2818b019a0fa20fac78911a1078e45d84af0db90596337816501920194368860d079e0f9410a81e30be2033c0968213017a16243798091023a017432c41e381ae1a320b2c16503ea078c03286d10ace084c440856483c70b1c36181e282cb05940fac3dd1139059606480650da20f3c0b286d7058e1b0c0fa842907be151c435885b0ff907d606480650da2183410986f283c71ea436c41658c820b1c36180c900ca1b4435e860d02ba1a04257835f1176084c3b686f3072e196410b84c110d61c441ef84288193094c349862700ca1b4435e82b90dae0aec32080c90ace1b6406282ad0fe609fa064c6bd0c4e094c34982ad0576190406486cb00ca1b4415c86d703ea059436c40c9818a029c384827b096a089428f81e301910aee337806506821b4215cc0650da2189c15c80c50c820f9c15d866e85731cd4129c2b90dae0194368886304a611fc32c829b0d02189c37880c50c8216f433742b985721b6403286d110c61ea220ec26305b50ae603286d10c1a107415c819910e1107603286d10c1a0f941ef886b09ba250c20e84bb0cdd0ae603286d10c1a13f2129c0650da20ae4431865908fe1b5c313860d0b1206e4349856d04fe0314129864088ff019436886bd10c612bc337847f0d2616f432088bb0dbb0d7c1cb876c8b7b019442086d088ff19bc313823f10d211fc16942b980ca1b44431890300ca1b4443186270c1a16f428c827b018a19041f382b90cdd16f636b80650da2218c31386dd095619bc12c86f50b7a190237ac21506a61dda36ec0650da2218c2a2439d872a0e74092406580ca1b5c48186dd0562190437a866e8f7b1b5c25987bc902301742eb47bd8cb21e1e0dc85a08dbb019436b878709661b7413b85488dbb019436e86d709661d423c3c7870c821ef4306866f0e4a20ea3dec0650dae1cd636187350e910c762be831d0e1d1e1e03286d709661e6a37dc7ef02261e3a108c0630542084218ec89710510b7e377831d1071034e44b876c819b0334069885480cb1834032869305be19640dc88fd0cde1904392883b0deb0fac1f1889c89470f141dd425385b2094c3a242df80ca0b7c32084a30cdd0b7e16f80650d26098c47f862705420b5a16fc0650d2615a436c82df0f51128e349860d0e4a08543bb84ed0e621fec25e84bb07c621aa16fc0650d2615a436c853709da0ac4320866f042a0b7c2f887bd0e610b7e15881290c81019603282c70d85019635e80650c4e1bec06286410c1a19bc44581290dea085425e837f094617c2032c0650f5606bc337881111790196320892f04ea08940b6806505be1e1c32c42df8d02175c16f80930d96225420b46fb84f609b413f81730212043c16782d30292025c00e88b680cb220c37d8641125e09d435e864102da019237dc26b0cde204437d88bc902319bc0378810917b18340958127049a088425e84bb10d522be220854887d3085409485f1025601bc09f83e9113b085c435415d855e0572442c53b0a8521de36b86a50cdd21ce17d82370b86072c45f472584261d12129c25305ad076e14f81db0e4a175a431c2b10d8619bc320884183220f9c41dc2150eee1fee03787fa904f0314400c2b10de11ff629b86d88deb085410b81290256209a2c4c2c703721b0c3d5447f82e61b44320834187ce0aee30682b9842a1b9c09487fd01b217c20b2c165018a12d413d82d305760ae4136827f0682043a236c897115d0326062816508da032222dc4b308fe110a21cc52508ee0bdc2c4416b82e2011420d809f03ed03ae40081cf01d5010e2478527039e0bdc0b583c70f46116c1fb851d087210dc4a6828d045a0394021460781821bd22cac661042a16543038661042a20ec24281b90cc205443a8812b00de17fc25584b30d2a093411082130cc602441bf80088c0f181c10a813f00de20ee09485f68ffb063c43147898a92151c29c88bb1201010e3c2870f0b220d9c2bb8043062116b6290813d02d30e3c1c68877124a1e220aec23b06be05a415a815c82d312bc45d835f0e1e16b40b447e785de0bb44a947b1855a17fa3cfc047118d087e3f383ae810f073c0438163051a08b410f458981c622342c483ae8e631c541a941ed83da0a322c3c5390b0d1c4e254855e8def1ec410a86168cfb0fd41d74597856e165a263c4c70ff9057645d82cd059e05742d645e188fa11222d0c9370a89165606c80d10bed14060ed8712871305cc20b814d0b42106c15685490712151a19ac03906690ffe23785f08297052c2ed43c78a4e0bdc23b845887630514465416f8cbe05bc1d882ad0a5219ac07186670a961cc433e84110ace19c4280823b0b2a17841e3854687630ab40b782c70cce1e7c2b9866d09da05cc16986f707fe0b2406d841907de0eec1df83c307611e7e2b38405078219c41dd80db0cce14a4280867d0476)) (q (ReplayFast.packedGroup 6 0x1e4403242878e4e01920efc1df00c909c617f806484a7138403241ed89ce01920f0c4e500c905d626d806482cb0784032414388ba0192066c49300c9032e24a80648193112c24d40b989220192045c44b09d1021e23480648103118c032403d88c2019201dc46500c900e622f8064806f137c032401f88960c1200ec44b0931003e2258302801b1b94032400782ca0074135801f007a02041f082ad04f602fc043800f000e00340b285290c0a007c00e803d055a165c2f4826b04f206bc1638281011600ec01b803902b6062c1698821054a08d4211820701c607b42fc4081842e17ea01ec00f000e00342f78165003e0aac05c401f801e001c00680cb054617fc0b2826b003a0a04045803d0076003c003800d0322177c040882101920414352856b0c1e184415e8217096611f400f84eb017e11a43be80cd00c9041616d82d904aa0a9a040c3cf01aa0202065c5fb02ca003c00e826b04f602fc003800d0bfe04142f781910195041605f8037007203142fa83cf0e3102260a182ce810300dc01c872e803b020400e800f000e003404482b10bde177c06a81890197085c00fc01f027e04ac0388338811302040b2826b003a003c003800d0502022401b827b017e032c2f78189061e1a6a065c165017309ac13c81b502ca09ac13c827b004222ec1c585490a8e14e43028676810302042fc87b10f6e0592040c00f000e003431a81650a52020400e83c50c1217dc36f826b07a2180c07f860503d61ec413d8279027206bc01082b301720b4c49781750b2215f42ce85a70196000c057871b051a0bdc0eb40b983d6059401d80370c0a08d4164820b04820dc404b846b0c1e0c4424982ba810f04fc095833900e217ea00fc3e307d60ce200ec16504d6007c007801d000e003431a80390eb20fbc20b404180961fa200fc01d0c1200f401c83bf003a182404083c30c060594294800f1042010408086ef035e041406e8007001a18d40b385ef02e617fc0b0817102b600ec01b801f069a021c2fc80b9041609542fd40b982ca0d340d0860508d621fc14485810c1a172424982fd0e9e183a043c1650c0a06dc401401f810200743048165001e001c006801f057a17a420485df042e0ce41f580710735007e2ac8605003d01060078007001a18d441081650a520a2c146801d045218240b9816102e200f43028039077e156400fc54b0f8500760078007001a05942948635104202041d083d504a6038c00f83ab003a04340b883f702ca038c2948041010e02e4146408784d60592020c8cd02c900760078007001a18d40b285291042038c04083a107aa007c1d583f70dc60c1c0208779050e14741388273010e17e418982c5055200743dd817106350b1617d82c503ad0c4e0b281d306261832043c1650c0a15ea020c00f000e003431a81650a522084071808107420f5400f83ab07ee1b8c18380870c1a0c4c2fc871f008221ca189c03d00761a7a043c00f000e003431a81650a522084071808107420f5400f83ab07ee0fbc37182530bd21814154808708620074189828d0e0209c41398875045a1eec19a815f0637026420d43138bf20c1c302822908a61c0c04b809909ea183c24b8399007a00dc18d82d18ac213ec2b242a98896003c003800d07fd007e0b28529001e001c006863504a617a418380e30a3e0e3c3bc828d003e0fbc1fb83a305a205c4086809701320aa403283ff0fa62232154c0810552131426f88a10c1d0b4611481650c0a163c2c280b90212043400d88c500a102e630282290171007e0b285290a3e1de4071828d04520e341c7851b001e001c006863504a617a418383af05a2113c0e781d106260d043dd801d021600840118446803b007400f8446868320d41d8801b06c10c4e0b8853e85a308a41838081001e001c00686350c0a183417d85c90b8a16ac15484df0c1e0b440eb81a108fa12b422242d18b8a172411481650c0a1c7c0e3857d0b0201041d842a980760c4a129c30702ca038c1fa88190cfa0eac15e82bf0a3e145c146886d08a61314306823708ce1c7c24a85f8817305cc3e14081810223cc304408182ca14a400780811042001c00686350c0a038c05c81730dbe042408684170836006c1f8809904a60a1c2e682d104461642129c16505660e2205cc00f010220840b280e30a52001c006863504d6233414682290552094c03281d101720e3c19a814d12d10cd630287c3058605c42da8109021a006c2bc40b982ca038c135828d03a2233411483ab07ee02e4184c0c710fd094e0078007001a18d40408821055217a40b28529119a038c135828d0452181412984df0c1e0c2428b83ab07ee0fc429c87c306ea219a184c00f000e003431a808110420aa42f4825309be1f1430742a982ca14a446680e304d60a3411483f50cfa0afc3858415075605c428b838d10da114c1b6823706120aa215dc2f700c90ae62b48560833b037c0b081088103003c003800d02ca14a401b80390102184403b87f70bde03540c4811c81030594135800f000e0034040827b033a0a8e15885ee833b00dc01c82ba810300dc00780070072003405f811d01020ac415c85ee810300dc01c80bf023a0cd40b2808901020a8c0ce830f85421edc2fc42a382ca09ac13c81af006e00e405f811d02b60cd4187800f000e0034140803b031217dc15182d3046a) (ReplayFast.packedGroup 6 0x6e441786c5080e0a94181834f049a12ac35b85a080f70e041d2840104e20b14223831680f30ca4193832300fa01ec03c85230a4e11ec362417586a20d6c0cf833506aa0e0421283df05f60b140ba86b50ac6149c2564355847e1aa219ac37d07ca10920cfc35b06b20d5c1aa83c1079e0e9435a861f0d520c042938483033e0ebc417831101c61b140258679066a19420cfc483033d0d6e360828986b60d542598288895b20bc36244a984e2237a253c40510b5067e298835906ae067a24cc3810a1911ee2028878889f14bc22741ad8a5606b2075c35701d505be0f5816e828b0514299404188f60102050c2a10141060614e8180890f14c446944818a5a19f2168c49705a111fe1508498882310442b74427882215c21f6c41107d9103e208840e881b10442064057884e015a215c42b00ad10a62148056884b109402b442f885e015a0cac19500ad06660cc805682ff05fc02b41838306015a0c2c18500ad1006200805687bf0f7c02b4197832e015a1e0c3c100ad0f4e1e98056883f107c02b4387870e015a1c1c38300ad0e061c080568843108402b4407880e015a201c40300ad1016202805686fb0df402b43e587ca015a239c56700ad0f9e1f380568317062c02b418f831e015a1eac56d00ad0f3e1e78056879b15ac02b41918322015a1d2c3cd00ad0e6e1cd891507d10bee00a8013001616ea144c47d09e100ee138803a847f08fc24484b3109508fe4268057047e194418383510d8203341c286c505f60c04144423f860e0d5c1aa848f06ba187c188803f014e0d641ab83850d8a213402b83cf047e0ea41d7851f01b606e413c827d055a02fc38c868a870b029c417423f8d6a0e143608831046a08fc34581970f990e16202856709350d762478850833f0ea428d819e86a310c4053846f033d0bc612c866685a3098c23f419f86ae0d6c22a415d8836105c04f88b282a30d9c20d40f384b21d541a984bb005102a641a890e80ef0e9429040578cda015c32b815d0da6029c054830f0c7e085c1ae88b900de1fec0958385090e1fe435582f106a203cc1bd82d100ee0f52054c0570cae19b4187863f042e0d7445c806f0ff604ac0a88385090e1aac1a880f3078a02a40cf444f8aa6154415e87d4870b0574369866d097612f42434247813616bc2ec824686271c8c3a5830b102d0c3e0dc88fc83c712cc240415d83c61a44336830f056218fc10a815d0a1e112c3fd415d8cda0c3c158815d0c7d0c3e02b865709661e1a0f1c0570cae13b449d86b9061e18fc15781e2861f19b410b8347042a22e403587ed055a1d7409f419b83721eaa050c3f103ba1d6c3c7408b870a171c1874085922a113a02bc0570d2211cc25484a70536021445485d70335021602b86910cda0a6c12a82d70626085c239863f010a064c0508625018a12b436a8569052a022c05e885c895b11cc31f82b10cda015c34882550e7a12ac44f8220894f12a402b8691094e0fc4109866c894f19fc23984a70c7d12a6239863f0562015c348866d04aa1ccc16a8625053603143ee44a785621e2c312447380ae1a44079866d042a04a431a87fb02bb085c45c40f3889619b202bc66d094e1894079815d01aa0d740e080570d4e049c12bc21304ae02421aec54d0cd9057605382c7094e189403b80f30da61ae431f857302ba19fc14f8293067205920fac29f0b4503ce2538625055a11cc14f867f01e607d2044c26b014e234413d8089051507d6253862508e60a7c33f82ad0cda096435c835d03ea18fc10a81290c6a015c03783530416049c10984ff0122108c34e435d894e1894239829f0cfe071413580a7055a1ae4468827b004206d414681f506b911ce25386250cda096425684a90d5e11cc33f82930ed611740e284710d9111ce05384ad094e1894156866d0d7209ac0fa863f042a11cc06d828d038a04a410380570c6911ce3368215025218d41098472895b129c31282ad0cda06bc0df81c10c6a168c468867e8953125c48544a78d720d86156836089370edc2b1800f006d12660c985ca892b0a6c1894493845a135a16ec2a103120b72248c1c5007511fe150879888f3049c125418185ae06041a7446b857a133c3ce834c88d30a7416c44678542119603a846381de0a42230c2d508bf049c03a445d853e0c4a09cc47301de0242044c0890271013e0e7826b014e0a3437e814908f2256c1128097009d0cce1998694800f001c37d444f800e144a225c0070e49111e00387e68847001c34143ff800e1f5a1f8c0070fdd01d6003807487d3001c3a2424b800e092a170c00705c10f860038720865f001c19743b9800e1cea1cdc0070c990936003824c869f001c3824347800e1b9a048c00701210cce2538347025204ac093883f069e0ccc1ccc017072f08543384333800e0364033809104260cca1a3c64309561e6a004c007068e0d3c037812704960884109800901210d4617883508713180433a437187f2051c20b4363855a16ec1b0c5930c0e1cdc2a3854904f20c2429d86688547033415140f981f20ef21a0c44b09510ce6225871280cb1dd403243358db601920f2c1e500c90c6e3c1806486271dcc032430f900a0192182c76500c90c0e281806485ff257403242fb92220192164c8fb00c90b163c080648577236403242a98f4e0192152c7b900c90a8e38380648513)))) (q (q (q (ReplayFast.packedGroup 6 0x1b34066866b005e044c0fe81c1052e17ca089c02f006a001c347829f03ea048c40885f30c7a033c10e806f00aa03ba017c1bf005d0416335845d09da017400e8063053e175c0418501020a07d42f9806900a9017614f85d7010601743358501124207d42f940ef853e04e201ac03502a618f433587610252085407785f304ae1aac1a9812b0e2d00d60a9863d01aa0a7c3b081290226045433582150be601bc0e087fb073a00d20a9c7f70d9d048e14f876b032a2044155846f0a4a0a7c13d80bf04f206bc091877102da05dc11a8515040e071422b84c510c9048e408829f079e054c09141958a3205de1558546824720441e7829f024a065404880cf0cd5046e27d83c7022308ac2d240cf8492182a050c3410ac900be0ed82650bad001e003802f04060a7c091811105a900be0bb81a9000e125414f87630356033c01781c10236036c0778075041e071433580a10cc906a6003829f0352119439540cf800e033c0fc8466819f06ac14f820f038a033c24a87630be6177414f883d014106ae24a8763003e033c12783f1053e0f443a388f507c201d43954177800e07f40bb41a583560ffa076c29f0359033e07680cf02370a7c3c783f10235048e003829f03f60a42082c0cf01ae17ca050c2f708ee149448f4007800e02840ee83f1053e041409181ff05a9041605081dd07e20a7c077807505a9028614f84670141001e00382610bad001e00381048143028416a4105853e0b52040c2ad020a196c49985190ce209e413d80bf0102190c0c2c38b0a9104160f582ad129204142d08343096209e428186a100f1060e1a1833f061905e6100815b832a060c04841058cb60a3c3b740cb8a26190a04cc3830121020610a8129002e1f2c0958217107d016606b8059023901161d28381085d00fe05a803f024e0d3a01fc3d509d5008e05a80230c26038c43e85db0c660afc15e844b0182031c01f80450c5a02041ea810509c2061404882130c5d0206011861301c6056c08680b510fa18cc2ed82bf057a112c06080c7007e011431686870a52190c23e8179012e026402384f50c6e13142a784cb019602020bcc23f0af2069435d415b816a008c30980e310fa18cc2ed82bf057a112c06080c7007e0114316815b02f2026c04e81050d8e190a082c3d5083901163098687050207ac1ad82a7008a04340ad809b05b207dc1ea848b0c8500fe0118613016a038c43e85db057e0af422582770f6e008c30980e30d0e06842ed82bf057a02d443e844b018e09dc1ac81af038a18cc3168105021a00fc02386370c5e095410584970649041605a80230c26038c2ed82bf057a21f422582770c660a040ad862f020a0f54192c9190c85008e05a80230c5a0c94319867b09bd0c960cb87330c5d008e05a87b70efa02fc33d8197090a07ac34c826b01fe14a41e7852d038e14dc31783250046166c059843a864b112432183d50dfd0a1632184790ce10a0e25b8532846f0a841eb41218dee184a08bc5950c6502d629483f50a161d3415f83f50a520af425b82a50baa105405a812109020ea43d182850a360dd41bb8325022e0db2090c3f505060af415f8237074e1134229812087af098c16a40b58a6e21b43a682bf057a02d43a682bd057e0adc1fa85290fb2105c25b8415094211ec1b380e30ef60c9a05ac53707ea02d43ec841509420d9c1eb83268a3f161c3ec84b7096612e42ab44b78a7a105a040c1c5050a2224040437589920dd420a4451894213521d5c3f50a5e12da146c2a510910a0e28f828307550486090828c874f0fd428d8451075104861d3812088a31454228886c8a7b027420a453388f6105a297c3f50831137e15b80888897042426f810a84b71684258827911d2224403c4095812a0d520dbc2b1027719cc0048644805306dc06386ee804f096c03482208013085c23c80090276009c0958028804f08540388129024e17a401780270442084c1a480ab01210026004844b0d7d00260958029042a04a400485e8837706ec407452d84d6256c3e4828c8a570e040c583d3085d144e3cd88fd071712e425882b111760e2c069450f85ee1c6c2cd4321892e0e041904503804a008c13f44ff8966226422d44fd8d7e19ca27dc477110d13e60c78090835b0fd40d6424d849a14220ccc1850332024218fc381063d13ae0c882da89d30bdc23881c5111e081a24cc4970931139e202856080c3018410544e587ba103a03dc27111be02e403d44e18332099c16d42eb85d6170414444df812a05e203cc0791155034e03c80d2848f01e4123408980f202221b0c07906c1013e03c804e85bf01e416f431d80f20c72021c079008505a603c816889b701e42d644cf80f21bb20afc07902bd130603c86ea83d301e40f444b580f22162047c079011d12b603c85b688f701e43e8424380f2090a234c0790a790e1603c892486b701e4462435980f222b21abc07911690d5603c87c286a301e42cc417980f205e2195c079108d0ca603c8838864f01e4387432380f20caa181c0790ba10bee03c85d285e301e42c142c580f2164203fc07900fd0a9603c858e851301e43b6423f80f215f20cfc0790ced060603c877e82eb01e4381407d830211a203cc84d00f20e14362847306b501e60ba8079047e0d4414486a90d820e0403e865105e20a94256407d847e1aa41c0835100f2) (ReplayFast.packedGroup 6 0xf5433989470cc100e61e08401101500ae018865f0a520194338848901660c1c01583010cd612cc057804d079e0e7c172845b10be147428a8039098a13c41b2836906e6113c33981ed02b6015c2ad842e80730f3c018865f0a5200e4043849d03be05e2026c0310cbe14a4015866b00ca19c424480b3015e03fc27f84b3091200c432f836f09e21eb41138885016a0b9c026843309b20c8c2f5404d85ce0ba425984890062197c294836f09e21eb41138445009a1054018865f0a520e8c072809b083503961fb88b3058a14e4422404d86de13c4113831111ba07bc0268585054a039c1e440af886211c417b845b03a2131c17282e9073e05a41e783ad0f4603941c24065805619ac07f80310cbe14a4135803f0de209e401081b5024619cc0f981c50a8e164c29d81430c5e166c1cd80af0cc2176c1598064828700842a480c3033d048e0da84830a6e1cf42c9843d09b500fe018865f056206a435b862f007e19ca015c3c5060e00ac33884b301660e7c172823108b614543cd87490c5e1d9c35b402b878a0c1c0a180b3073e0b9411882f30056048c0d181ad035606241f8862f122a0ac43d486728357047407881aa8327064c13380aa82470c1c1e28483028602cc1cf823105ca048c1b28387061a0bd41de83b701e210040488219100d050e1e2814301660e7a0a1c331060e0f14172823106960d140598123034613fc33881ad03b60eec1db80f1001e0d3c28481430a19076e0d681db02ae103a0edc0310cbe102c0d489150f6e024423f8646835b00c432f826b0cc21adc28983b309be18bc03c8672834700c432f83c5090602cc135852903ea068c1f781f7035215a447485930a8e06b433085150a2e022411481da83ef13fc33841a3860e0edc17a800f061a0dbc0d1867083eb19cc21387f70ece18ba0d1c0370ac9048e0d1812300ae062c0e6c5130c5d048e018865f07de101421086730a6e21bc33083d50245068e018865f0a52109421783ef080a065c33988f70cc1048e33887490562048a059c0310cbe02fc06a88010c5d01963da8065036a06e40d480a7016619ac17b83ad071e068a059c431060e003c0da81b9090606a4018865f04d6029c0fa856908e61bc42a386610346073405985390c2e0f141db83ef115e076a0fac307035200c432f826b0abe13742b0840904f6201c1f5807883e706b40d4c2b1035218ba0d6c0310cbe09ac294827b004206cc2c981b50a8e14ec0cf8548834700c432f826b04f6008409a81cd0b3501e615d86650062197c294826b04f2068c01080bf026a003c23b81ad0cd606d403c81cf03a6191c0e686170b360f14059839f077a0edc2c982e501e20fbc12882dd0cc210c40edc5210a76110c25c82fb011e105a0e6c647006205bc1cd866080f311dc135852904f200840d986870b3615e40808151039201e42a284370942115a0d6c0210062197c294843905ee1c6c2cd81a108e1068e09a847303b606b40d18664835b06b43da41a3804207cc0d081a309ce07320d6c47307ce00c40d6852b0cc205bc30b41f38062197c29484e70cd610e428741db88e60aea0e6c3c70cd5072629c853b051106fe00d802103e506ce139895682a713cc0a984f083570d3c16d41a987361ada0cac37d100d05de194832a82731f1c3384123827e18ba077c48f106501f616b82d9045e0fa2018c139032a048c339853702ee19c401880a70c8e12143da84b909620c3c317812b035201f433281ad01de19ac43683ab10c20dc42ab40ef878603ba03ec4b1097214dc01880a7058e0a0403e81ab0cd60dc44b08617009616340b581f30446205425687a0835714dc436874d075621841b884ac80fb00c41ea84eb00fa08d42c686168353029c09181770ce606543da8647061e18bc25884850a6e10c439181ab0cca06a409e866b08e2072426d816904de234c1fd8384835710c401884b1097219c424281230ce614dc0538307035a06ac33589610c2e05ac1b8855709a60d420d6c3d503220f9c02241ab8a6e21b41fa837109a6147a0d4c03112c2185c025858d03e607140e481cd0532036c3a9810d018e03042bc8246832b048c3ec867282ef048c3e3867282a7027c1214123824604e609c80308247048c3da867103c6191a09cc0070f5e185c47f862e824700c41cd862f11fe185c18780070c8d00c601881b90d6e1eaa08dc43108ae23bc11482cc822b045426b40318062185c1b08660822b08b411382cc82270be422a845904560752088c6070b4a09b43f040318c8e00c422e410584f223a43f2826d04de140c39640318c8e00341d0801f020a1994031829f0b46175c2e780310bbd041635b80a70c8e0034241828102221474136826f027a046c0824111814e191c006828104f609e401081b5020a10c423882f709f61c6c088410588ba191a077c271050e0edc0ac840e819f12cc24689090366228c41488850709028605b80e30725017620c8242806b0b5416b84110331007624b801c80630f4417788a50a2100be2d582fa803b018c1e9831e801b1d8c311829f0b4619ac017829f10220ffc170800d040e118c12b400d8cd62044006802f00620a7c0678165006a18f421180ef024a248418a801c806b19ac01a8811001a059409a802d8e220282006c02f005a0b9414f8259001a11bc21887bf088500be14f805d020a)) (q (ReplayFast.packedGroup 6 0x125c04581af00c1030e25e800481731ea41638922815f13dc11384f0813b14943244099849a001204bc0150016004c171409589121eb2046c2f70a52145428b87c1078d021e17d85b9058101f611c888480bb0dbc18183270b860bf4188809700b9019e10b800480bf24fc25b82c480bb12cc3d6404784ba0012021c25f0009010625b893f0aad00fe12a80048077011c188809d021900e61f98808806308b42aa402184520752008c17f09f1001601c81cd0022198401f86650076185c0108031000a19c40d48672806300fc332803906de1224018865f0042073400886610076185c02084b3015e1eb42788793044e06740878047048500e60e6803f0cca0f9c00886610072010c0e681290435010e1f380d900ce039201fc04300ba19ac018865f016a00840088661056200fc31786710076185c46680e30d0e08a402f84b30f26067408480950215017e02e866b004200fc23e86708087017c021867300ba19ac010803f0271010e1d280210022198401883cd00860234158862f0076064427582d900ea0a9a02fc02107ce021a02ec3c3039a00c4008866100760174095807d024e1c3415383bb08be0b6c27583e9081e08cc2af405d8042021c04c80110cc202e433985690ce20084018865f0076185c09480f90e1a0bd413883bb08ea10c440b891309660fbc3708277110a067402e805e8173026400886610062152c289862f007602cc4054099802219841e683d5027219ca019c161057e00ca03cc1570819010e0cc8429085e101c04c402b89da1c5424b8504804300844818670804313b4018865f04d609e40d7827b00421ea433980110cc21ed438a84970422185c062839b0c5d00863d486730042240c33880110cc215a415d4021920600c432f86650de21ea433980110cc219c42b48021005601e440f86168043004433087a90ce619c42b480310cbe09ac33282790de2008402183e507be201c24f84a709ba19ac00886610ad211dc0da855d07de121c28d81688087004433087a90ce619c42b480310cbe09ac332847704f21bc401085470a7214ec1cd862f018a030c30b80d300860cec33583ed078a102424d4043835e004433080310cbe14a4021847105ee191c0d087a30e2a0a84267836709d102962bb817680e712cc23e88b080230ab4018865f00220b4c2c980a5056e19cc15981cd0a8e152429d84b909660c0c1ab867102be11cc1f386170a5600ac3324011814a073416580b9013e004420d83e680230734018865f014a0adc33980b9047a191c0b7861701aa090433882cb046a14a40158665092e01cc1e8806311e21bc44688897002223e40d940b9920600c432f80a505660ad43db84c0814b00c432f82ad011101ce1c084730e72056c022405f88ea1332029c26b0d0e0d340a482c5047e15dc44b81a68067037c1fc814e802300440d2839e80230e7c0198011038501060f587b5006200ec30b82a70b1a010411a819105a900ee05282a10c8e033c06a818900a600ac1cf866505ca0bb417781b90e4600ec08e805f00e500ee06d86650062197c34381c501fa00ec0f180b90ce1014e05282a10c8e033c06a818901fe0b1c09a83e707c60fac4038053023a036c073866b01e2036c073866b0062197c2ed8687038a072c0e78101076e0bfc20741018062197c24f82f504e20ed4332848f0f0a040433987d9057e060c40a8282820307842b240e78062197c29480b50ce61a1c0e281cf05fe078417a821e80a704a41f583e3100e0394029821a81cb049c10c8090814b02940c480d5019e00ac1cf866505de0bb42528072814b03940c480d5019e047c07880db024a00c432f83e707c60fac403868705b2071416a8075069e0294323841104d2073c0f686ad05fd03960c480d5019e047c01880fc819f06241e883cf078a1994180802b07c60fac40380e508c2033a072c2a1019f19ac32380310cbe02d4021867303ce0bfa059c15709c902be0b9866102ce18bc0b0817109060014020867303d60e6c33884b306de1eb4025c4f1044e090a002c0310cbe01040f580af04d614a418480b50a6e161c2a18371096612e4338857f096e105420b893f0f42142c17882c5009617b42bb800508a2074434340af84d614a400180c112aa03740ce83b30bb61e7c11482f100fe0d542d4853703ae10c4290839100cb161c2a184b905f5012e1358309008e041c16f40058062197c13585290612120c06e804b020201942bc8005030207242a381a90ce624fc1f984b508d10196018865f04d614a40da843504f211140d484b10a8219cc2bf8416809700c432f80dd04d60c24294827b0dde043c0d481b5112e104c3398181039224fa020c0310cbe09ac18484830c8e1ed43db804b12b6242402080cf10a6071c2bb835b0ce2170c261803f05f901362d3823e807300ac30b8483007219c4259804d0b261d243f286070a2a14ec0da838508b5013601c86710966120c15886b70c5e1f1c33983cd09d608d440d40398062197c135802b0c2e0c1c02680650cd60f0405782b10d6e18bc1ea81910072065421740af89720c24303832d0392151a032c4b9096200c432f826b0a520c24241803f0c0e09e419681b5087a072426d404d809a06b405780650cd502be01880390782201c19a837d080a10bc33981910e7a021e158862e80cb00fc2a4404d88e6) (ReplayFast.packedGroup 6 0x9a003c1b1038e1bbc0818686800b001400c865c800b0014003818b0a26004a003c005000e034c37880bf0a2600d400940058a26004c00280070a26004c06981eb001a2344058810f035e04a42f4812b01e500360698007117613bc11d8883095e0d7c496400780a2001c34b80d30032197434280530c56003402e86b300c2004c2a3816d125e09d429c8151044a0572030c0530c56035434280190cba0a7c0878129020e17a40c3806b024a14441ca805480bb006432e868500a618ac14f8063120e144c00980d502ce1be2029c0070d2e034c08a400780321a1432e8007004d0146013805101a61e92028c0bf0a26004c0c5803587ce13f2016c3e70025006600c802782be18aa00cc0190a2603fc163878d0372121437488e88033144c09d40158322004e009862d0032190c34c81e28027004c00a861302de04e2011c4c900b9005600c8013002a125414d8293007e077401a8295017a00b200ac0ff0e1a18c401380190c86004c01f80150c8a008c31e83c107760ef41ee871105ea050c05d889b07ca0a1c1cf82e504620d2c07585e0802b006400983cd06720052013c6310032190c23e80270c8a12cc02180510f2a0672028c0190c86004c03380fd096622140f5847d058e054c26280790aca1cfc20587110c760244056833b01260c72021c0f909e6088c112834c804f03fc38686310032190c00981eb08fa0b1c2a58023006602cc31e83bf07760bd41e1863706de130c259846b048613da00cc013058e010c322853701fa01b403f80270c26006402885428033014c316807f004e184c0878013003201841844053802603f4036807f004e184c02186450a6e148c27682c7090a021406381bb1086204c0548052810b01fc0138613002603f403680430c8a0b1c02880d680ff010c3d4864480db0f540cc80ce80c317bc08880bd00fd010e036803708de1314021863d0a4e10c422b81c5002601843188293053a0a6c07d406180da00dc23784c5008618f4293843108ae071404e842d09c6022400985690a960b1c135816303a60744316826305a2184c062877906120184048814106aa0b0c0b885b5021203042bc406d825e004a021c0130ad20aec2af84c5013a0bd43ed81d90c7602141bf8267008618b434c88230e4612ac172850d01920f0c18c80a3019d010e00982630ad21f6c0468409010a18ec16b80c3008601b41028122811b0ae400940898026011c0098569023100561e682c90261004e044843108de149431982ad0b26004c08688bb126a169c17d83030b6617943d487370a9209e425981b9036a026c018808d011e0d5c20d809f0235004e31982ad0a9204cc31982ad0b260224218846f0a4a12ac25984b90c860bec18187a9033616ac2d985e50c8a0054316809b08e606d404684e7025a0a0400941338c660ab445d4089811219ec3d540898c6604cc33d80890c62240c0bb40898c661bc409980a701120acc0da8155021905de3168165035e190c066811d04120a7c08a861282ab169c44b81d7036504ce0f5869882630f340cc856105b6101c09a412f8ad2157a013c0270cf504b608e849882330b6c07e819880ff0a6c14a405384460a32028c2b1097212c42a084b3014e0dc401c826f0182242413e843d087e1104290838f072202dc03283030212042c2c585c300be05c420980510c720c3417e84d30062154a01cc0a706e2046407483f3007208b402f84b700fe15dc25685eb00a6074426a411985121a840538371060615fc02f40d7890a1e4c3f1402785620b1c0b781010712011c08c812f07b604c416d810f025a15a42f780d30046035c31e83c501fa0e7c04883ff004d04b615884ab058e05bc0808389008e08dc16d862d0ad212143be80d3114602fc01182e50c7a0f141cf411982320ac4163816f02020e2402387110266055416d856901a6008c251863c82330ac4163816f02020e2402380bd025a05dc03380fd0c76024416d82d506fe0f542b481930166034c08c8023077618f20bbc12d028601b40b9c0fd012105be07e83f082d303a41f9893f095904ee09d869682bf034c47f8645022a00160028696822b181c08a411b856a0acc260411588da0432088c2c704d60e22086c547126a072207dc0fb041903ae0d781228163032c32d409b814e11bc21882cd059e23bc04d8244811b124c0108456802b029c23782ad0b2610c4468872304fe09e4281826d01621a8428985770bce166c082811509f6046c04e845702be0c2c08882cf021a0ec442b80ea8013005400440138c6e18f4318843108de029c135808d09b5002e0b883288013004c00583630c390016004800482cf1c740024027804e0012079c0f30009055e12b8004829f0c14002405580aa00120a5c65300090526331800482871a8c00241398e66001209ac24b000904963cb800480d301a4002406f80de0012038c071000901b6036800482470884002411f8976001208ec259000904061dc800481970404065410f842a0012035c06b0009041e1a380048203020400282c7066604a410a8731002d0206040869481fb084c00240f9845608b41a640f1829a052a027c1cf009e1df2073c18511f903960e0800481bf19d4006864a81a706dc3c640cf8dfe0012062c61301c618f2027c1b9037e013a05cc0670e5101e639f80790ac9022e05c861a80c3))) (q (q (ReplayFast.packedGroup 6 0xef2026c0cd060200140458125009a012c15b81e4809b001404580cd0cea09ac248812c8093148c344868f0cea0bdc04d80e30091004633a882705520042004c0450162002402c8165019a0014045811d07820d8401dc513021e00b40a580f880130a04002808b0a4614dc218846f001204941b08689013604f417b84d309a21f6425c804d07f604a4144803b0d4201da026c2f70a461e8424383af071a03840434009809a0014291808b001e14dc1e083bd076e036c1f78401127e0d84289813100ce02fc038800880b30c04151404d8a2603ea022c045016101261d7854f0a69011607e806c807f09ac00285370a4610c429087d90b0e12e40998041051221ec050809d0a9e0a2a014c3d901760eda00dc3d5002a00b4022401792aa03740eb879f0099001e291826b000e00a40524013857a05d2002c00511fe004c0248013002e050c00980d3002600fc14d810f00a6019c03f882d0036178a01fc0050026005c02781af09da03fc153803f021e035c035812300ce12fc1a4869d0155013e259847d0ea1005e069813b05b6027c087805300ce01fc41f80170037035403840058026001400d81b911fa012609d80a28037004c00d85130131006e002830f000a06e40f1800500260a740dc80cf022209f405f801b013e01c403380a900ba20fa00dc00500260a741638389009e04440678059000a06e4242827d00260b1c16d8235026a011c0f8833702821ac40e5801b00920d540394059819e047c04782db00fe04d41cc815900b1013e0dc8485009d00162898013000a024c03a809f012a185401f80a381a60b5204ac0b10966033c05880a701460b5432782350129029e06781388127004c04980998242034c03880530171024e00982a1019e0034038809900ba019c416407580ea0b5c01f861480eb033c16c4073869a167c2ed404f8626013a02ac7b3011204bc03a811a80970d8430c402581a203640484013804a01cc002804b00260ab449e843f0f55004e065811d00aa24f428984ab055a004c0824055819604740f5893d0972015425582ad04b6004e0d7801280ab05b4157877104ea105c4938225029a1302025c025055a240a012c0730096032c05380ff11fe009424180670d12024c062805d0011009647f80ff00aa0092049c06700a6035c406844700d6030c1bd40258d12032c01284ab00ce014c06b880d088e01ac062837a804b161c44288a70ea20094175833b00ce014c004405591fe043c02a84ab00ce014c06b880d00fe020c197404b800a01cc05380af03d612cc442847d114e1d442c3802505d6024c1b5817102c2012c27b40af800a12cc23e836f015e0dbc259888508fa106c453858702e2058408640a78a26029c30d40a9801a0262053c00d027e0264038805d0291026609f814480e701cc1b081068127221420d8587022a229a039c1070126185403980530131028e00683d1027e1f3c06b4099801a019c09f80711059024e49c8106806f005416d4005800a029c07e819905b6049c09a400581260d840028513005a048406b806b0131001604982ad000a240c0658073006d026607280788127144c042c10f005a03f4044809100fe01ac07285f701aa01e202ac10f0ea2229c2a18587036a06f417282e70a76133c05685f701aa015406b40138256048a002c0130c960014039c2af01cd004e1878005800a192c03983610c2900160028485055a06e41b0881c800b051c039861b037200b40098689000a12ac2c6823501f6021404983c101920494215836506ba0bdc0594093810a10bc2148387015203c40484013805a02140228381074a004c07284250122024c05180f301d602620a3c1430d2903ee00980e502e501ce08383cf01f60b9401b8081055a01ca01bc02d004e02140228102800b1d0401b80850009051603c812b81fa022409541438372078a09fc0d101b205ca06bc08902e5034e06980d702e504ee0448134820700b41e7800d020504ce29b83f3008101c6062807100f104c62258147021104be0448090825b14a43fa412b80d60242094c3fd07f60bc403241278152023a020c371008102ce01b80b2824b0d84347411f806e027c002411b81a60b52046c361055a06e447681e9011a04f408241198a3a04f2081c10301f5045619e82ea820f041c325400980122032086c2e7064d041e1878116820708c403c40fb801a00b41cf40bb877a056405d40f980fe17da055c07f065d016e044807f02ae043c2fb805b00de03f404880e5070602aa079c11f013103c6051800481930e9420f850901921432075c0c3101903260648036802705fc00940e5831e004a06cc17b0025035e0be801280d701ac009406f80de004a06ac0d90025034e0c6801281a3061c00940cf8312004a063c0d1002503161f58012817b152c21340bb8a96103a002c55f000902ce2b180048153101c00240a7879a0012051c4e3000900de01b8004813f15a4002405f86e2017a04dc53109f501a6023828480b30f4402c405580d20152008c0110025024e20180048107020c0ab806901ca048a047c5610009023613f874304f102260938012810b11cc002407f8252004a03cc13f002501c6038801280c314dc436405d87c6004a029c12b0025014608b864a806b029c07881451125009e0c58012803300c40a68152801b03540094005800a) (ReplayFast.packedGroup 5 0x1a8405680c104fa06bc01140018862000409e81128027001400a85370a46001c163801d0a86161c05884ab0972011c00580130906006c00b80ad0182008c137875e8047048c037810f0bc5006e08c83088027002400280410c9e002400283ef07ea12a432a400b85360152003c007002a0b1c1c480038006006413580050a6e148c00484310a4200fc18480330fb2161c00b84b901ba25541c8879f03a60c9a001c013000a002413583090066148c0058003002f001400485370fb2161c25c803880070024002800301ba005c15e85da80170014004826b061214dc29187d90b0e12e401c81330182037418181090016176a009c005001209ac1848033016a14dc291847d09661d2403e884f0046013c13b81b50025001e00280150012121416381b91212001c1c440138012001400d80dd0212176c08581710025006e25a85750885001e0b58006802b026400a801b0131008e0028537001212cc1b7807d0086213c01a802309e1006e00d80cf001a01c4013802f078a014c03385be804f033c0068071000a002402e8067012e16fc1e280288037002400282c7016a0e2200ac0cf0201002600489390a26021400d8015032e00b41e7803a80370c3c004401580120114187802d002a00dc00d83a5072e009c06a80c7073100de004830f008a01a401e862907aa00da01ec069002a0024033803707aa1ac401e80bf00e2014c41f40458286002201ec1b904fa12140dc851d0b1a03bc3b4813d04461a84123403b801a00be087802780f20e7c037807f05c100863ec800480130074004401f80f201bc07c401d8f8e001200cc0050a4611f425985370862132c48d8019105500260048011855a007a004c009008a192a004c0b1000a04742918009079e00441c0849700c6007419082f505ca0bb40108067012e0f7c154815b07ba015a010c43108de1c8c0d787570415007e3d480048023002428980270205002602280b1023a00241c084970022007c00285230a6e012c15b8379098a209200fc51300b50046002804501160d840588045001200441408497074a0e0408e868f003e059401d401f800a148c29b843108de007c18b82e50e46110c25584b10972141c262837908ae15440d083fb005e0082008c07b08de10c424b83a507020014291811d0a2600b4033801105ea11640e28299029603d408782e280230e9446f83170802111a004c04501620024008804d000a022c21883610091004603680cd0782001429185370022012c43782b707de0de41dd84c501b61ffc01e4011823a01b4002808b021e00442898059055201fc044809105c60e1c035869c80db003c02cc3c10e1a)) (q (ReplayFast.packedGroup 3 0xc1c09e800f06e20034018828307de20da006c005001202d4291834d0bb603a40e880b7026d002e25c84b10956001429180090d1200ac262809d10f6142a003c001000e24e408b4007804200040028009017a12ac25980b10006022c00687a9055a01440878621029e007c1298024800700041b080030ce900060028537002a0024291800705020b1c00084850372242402785430b0e0dc40b58017097205a41938843044606ea000c0050a6e0024291800705020b1c0098371001600041f984b702d100060028009002a148c2378537058e150c25c84ab0b0e0064058804700ca0a2418185ab0b8a017c1fa8001002e) (q (ReplayFast.packedGroup 2 0x240028039015a09bc060827d035e048c03783ca800f00040048051000a02f40a784c504a600040048051000a0184347810f063603dc07a80830bed000e010800708de00040028003011a045a001c0010966001c2378431000a14dc00480bd0a4602c4001808b0f520ab44a58051016a09ac34785210016) (ReplayFast.packedGroup 1 0x287f70042004400184ab000212cc040800708de10c40048051023a045c25c84b1000a14dc05e8281001604f4006808b01da037a006c0010956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289659 : (runProg 6 (evenMask 217) (s2289659,get4 s2289659 0) p2289659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1288 26)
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
  have u106 := (R (R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124) u126 126)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2289659 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1004,Z2409,Z3914⟩,⟨(R u71 Z319 71),Z1341,(R u50 Z2660 50),Z4045⟩,⟨Z547,Z1813,Z2903,Z547⟩,⟨Z790,Z2054,Z3327,Z790⟩⟩,⟨⟨(R u1 Z43 1),(R Z1128 u94 94),Z2471,Z3950⟩,⟨(R u71 Z362 71),Z1437,(R u37 Z2703 37),Z4090⟩,⟨Z596,Z1870,(R (R (R u57 Z2929 57) u58 58) u185 185),Z596⟩,⟨(R u1 Z814 1),Z2170,Z3469,(R u1 Z814 1)⟩⟩,⟨⟨Z155,Z1202,(R u50 Z2560 50),Z3975⟩,⟨(R u26 Z443 26),(R Z1574 u29 29),(R (R Z2801 u114 114) u126 126),Z4124⟩,⟨Z705,(R u37 Z1909 37),(R u62 Z3167 62),Z705⟩,⟨Z902,(R u106 Z2250 106),Z3635,Z902⟩⟩,⟨⟨Z186,Z1225,(R (R Z2642 u113 113) u123 123),(R Z4002 u22 22)⟩,⟨Z500,(R u101 (R u65 Z1692 65) 101),Z2839,Z500⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3260 u95 95) u123 123) u125 125),Z765⟩,⟨Z952,Z2359,Z3754,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1018,Z2420,Z3924⟩,⟨(R u71 Z327 71),(R (R Z1363 u28 28) u155 155),(R u60 Z2664 60),Z4067⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1819,Z2909,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z796,Z2059,Z3353,Z796⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1146 7),Z2484,Z3956⟩,⟨(R u71 Z369 71),(R (R Z1446 u90 90) u124 124),(R u101 (R u85 Z2742 85) 101),Z4103⟩,⟨(R u93 (R u77 Z631 77) 93),(R u37 Z1880 37),(R u60 (R u57 Z3003 57) 60),(R u93 (R u77 Z631 77) 93)⟩,⟨(R u65 Z840 65),(R (R Z2191 u44 44) u171 171),Z3505,(R u65 Z840 65)⟩⟩,⟨⟨Z160,Z1209,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3982⟩,⟨(R u26 Z457 26),Z1608,Z2808,Z4140⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190),(R u7 Z722 7)⟩,⟨Z921,Z2256,Z3651,Z921⟩⟩,⟨⟨Z285,Z1231,(R (R Z2646 u113 113) u123 123),(R Z4007 u22 22)⟩,⟨(R Z514 u3 3),(R u50 Z1728 50),Z2855,(R Z514 u3 3)⟩,⟨Z772,Z2023,Z3299,Z772⟩,⟨Z966,Z2370,Z3823,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1022,Z2435,Z3938⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1388 u89 89) u95 95),Z2679,Z4072⟩,⟨Z577,(R (R Z1843 u44 44) u164 164),(R u57 Z2920 57),Z577⟩,⟨Z800,(R u57 Z2083 57),Z3384,Z800⟩⟩,⟨⟨(R u65 Z70 65),(R u85 (R u71 Z1167 71) 85),(R u57 (R u50 Z2490 50) 57),Z3963⟩,⟨(R u1 Z395 1),(R u62 (R u26 Z1519 26) 62),(R u62 (R u50 Z2758 50) 62),Z4110⟩,⟨(R u93 (R u77 Z644 77) 93),(R u101 Z1891 101),(R u57 Z3013 57),(R u93 (R u77 Z644 77) 93)⟩,⟨(R u26 Z866 26),Z2201,Z3550,(R u26 Z866 26)⟩⟩,⟨⟨(R Z164 u3 3),Z1215,Z2606,Z3988⟩,⟨(R u106 Z473 106),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2817,Z4148⟩,⟨(R u77 (R u71 Z733 71) 77),Z1957,(R (R Z3232 u64 64) u191 191),(R u77 (R u71 Z733 71) 77)⟩,⟨Z932,(R u106 Z2264 106),Z3668,Z932⟩⟩,⟨⟨Z293,(R u57 Z1250 57),(R u50 Z2650 50),(R Z4013 u22 22)⟩,⟨Z526,(R u106 Z1756 106),(R (R Z2880 u64 64) u184 184),Z526⟩,⟨Z776,Z2029,(R (R Z3313 u124 124) u126 126),Z776⟩,⟨(R (R Z992 u28 28) u148 148),Z2383,Z3866,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u93 (R u85 Z1064 85) 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3943⟩,⟨(R u7 Z341 7),(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2694 u114 114) u124 124),Z4080⟩,⟨Z592,Z1866,(R u57 Z2925 57),Z592⟩,⟨Z804,(R u122 (R u106 Z2157 106) 122),Z3390,Z804⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1189,(R u57 Z2503 57),Z3969⟩,⟨(R (R Z410 u13 13) u137 137),Z1562,(R u62 (R u50 Z2770 50) 62),Z4118⟩,⟨(R (R (R Z676 u13 13) u46 46) u142 142),(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3110 57) 62),(R (R (R Z676 u13 13) u46 46) u142 142)⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z2218 u105 105),Z3612,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z182,Z1221,(R Z2618 u179 179),Z3994⟩,⟨(R u106 Z484 106),(R (R Z1655 u94 94) u95 95),Z2832,Z4161⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R (R Z3236 u64 64) u191 191),(R u71 Z749 71)⟩,⟨(R Z943 u3 3),(R u101 Z2304 101),Z3696,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u60 Z2656 60),Z4039⟩,⟨Z540,(R (R Z1787 u3 3) u33 33),Z2890,Z540⟩,⟨Z782,Z2048,Z3321,Z782⟩,⟨Z997,Z2392,Z3900,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1008,Z2411,Z3916⟩,⟨(R u71 Z320 71),Z1353,(R u60 (R u50 Z2661 50) 60),Z4046⟩,⟨Z548,Z1814,Z2906,Z548⟩,⟨Z791,Z2055,Z3328,Z791⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2480,Z3952⟩,⟨(R u71 Z365 71),(R (R Z1442 u90 90) u124 124),(R u37 Z2712 37),Z4094⟩,⟨Z597,(R u37 Z1873 37),(R u60 (R u57 Z3000 57) 60),Z597⟩,⟨(R u1 Z821 1),Z2181,Z3471,(R u1 Z821 1)⟩⟩,⟨⟨Z157,(R Z1203 u22 22),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3976⟩,⟨(R u26 Z446 26),(R Z1577 u29 29),(R (R Z2805 u114 114) u126 126),Z4125⟩,⟨(R u7 Z710 7),(R u37 Z1911 37),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190),(R u7 Z710 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R u106 Z2251 106),Z3644,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z187,Z1226,(R Z2643 u113 113),(R Z4004 u22 22)⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),Z2841,Z503⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),(R (R Z3262 u95 95) u123 123),Z768⟩,⟨Z958,(R u106 Z2362 106),Z3756,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1019,Z2427,Z3926⟩,⟨(R u71 Z328 71),(R (R Z1364 u28 28) u155 155),(R u60 Z2665 60),Z4068⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1822,Z2910,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z797,Z2060,Z3359,Z797⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1148 7),Z2485,Z3959⟩,⟨Z386,(R u26 Z1512 26),Z2753,Z4104⟩,⟨(R u93 (R u77 Z635 77) 93),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3010 57),(R u93 (R u77 Z635 77) 93)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z2193 u44 44) u171 171),Z3506,(R u85 (R u65 Z843 65) 85)⟩⟩,⟨⟨Z161,Z1210,Z2594,Z3984⟩,⟨(R Z462 u42 42),Z1614,Z2811,Z4142⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z3211,(R u7 Z723 7)⟩,⟨Z922,Z2258,Z3663,Z922⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1239 26) 57),Z2647,(R Z4009 u22 22)⟩,⟨(R Z519 u3 3),(R (R Z1734 u33 33) u42 42),Z2856,(R Z519 u3 3)⟩,⟨Z773,Z2025,Z3300,Z773⟩,⟨Z970,(R u106 Z2373 106),Z3824,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 (R u85 Z1051 85) 93),Z2444,Z3939⟩,⟨Z334,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2680,Z4074⟩,⟨Z579,Z1852,(R u57 Z2922 57),Z579⟩,⟨Z801,(R (R Z2086 u33 33) u42 42),Z3385,Z801⟩⟩,⟨⟨(R u65 Z71 65),(R u85 (R u71 Z1171 71) 85),(R u57 (R u50 Z2493 50) 57),Z3965⟩,⟨(R u1 Z396 1),Z1558,(R u62 (R u50 Z2764 50) 62),Z4113⟩,⟨(R u77 (R Z647 u69 69) 77),(R u101 Z1892 101),(R u57 Z3014 57),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u50 Z868 50),Z2203,Z3551,(R u50 Z868 50)⟩⟩,⟨⟨Z178,Z1217,Z2613,Z3989⟩,⟨Z477,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2824,Z4149⟩,⟨(R u71 Z736 71),Z1958,(R (R Z3233 u64 64) u191 191),(R u71 Z736 71)⟩,⟨Z935,Z2267,Z3670,Z935⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1251 57),(R u50 Z2651 50),(R Z4016 u22 22)⟩,⟨Z529,(R Z1761 u114 114),(R (R Z2881 u64 64) u184 184),Z529⟩,⟨Z777,Z2030,(R (R Z3316 u124 124) u126 126),Z777⟩,⟨(R (R Z994 u28 28) u148 148),Z2385,Z3868,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u93 (R u85 Z1067 85) 93),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3945⟩,⟨(R u7 Z342 7),Z1425,(R (R Z2697 u114 114) u124 124),Z4083⟩,⟨Z593,Z1867,(R u57 Z2926 57),Z593⟩,⟨Z806,(R u122 (R u106 Z2159 106) 122),Z3412,Z806⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1191,(R u50 Z2547 50),Z3970⟩,⟨(R u77 (R u65 Z418 65) 77),Z1563,Z2783,Z4119⟩,⟨(R u77 Z679 77),Z1905,(R u62 (R u57 Z3111 57) 62),(R u77 Z679 77)⟩,⟨(R u50 Z880 50),(R (R Z2219 u105 105) u123 123),Z3613,(R u50 Z880 50)⟩⟩,⟨⟨Z183,Z1222,(R Z2619 u179 179),Z3995⟩,⟨Z493,(R (R Z1656 u94 94) u95 95),Z2833,Z4164⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),Z3245,Z758⟩,⟨Z945,(R u101 (R u77 Z2311 77) 101),Z3701,Z945⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2657,Z4040⟩,⟨Z541,(R (R Z1788 u3 3) u33 33),Z2893,Z541⟩,⟨Z785,Z2049,Z3322,Z785⟩,⟨Z999,Z2394,(R Z3902 u22 22),Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1011,Z2414,Z3919⟩,⟨(R u71 Z321 71),Z1358,(R u60 (R u50 Z2662 50) 60),Z4049⟩,⟨Z551,Z1817,Z2907,Z551⟩,⟨Z794,Z2056,Z3351,Z794⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1137 7),Z2482,Z3953⟩,⟨(R u71 Z366 71),(R (R Z1443 u90 90) u124 124),(R u101 Z2729 101),Z4096⟩,⟨Z598,(R u37 Z1876 37),(R u60 (R u57 Z3001 57) 60),Z598⟩,⟨(R u1 Z827 1),Z2183,Z3500,(R u1 Z827 1)⟩⟩,⟨⟨Z158,(R Z1205 u22 22),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3979⟩,⟨(R u26 Z452 26),(R Z1579 u29 29),Z2806,Z4130⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u7 Z713 7)⟩,⟨Z917,(R u106 Z2253 106),Z3645,Z917⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1227,(R (R Z2644 u113 113) u123 123),(R Z4005 u22 22)⟩,⟨Z509,Z1712,Z2843,Z509⟩,⟨Z770,Z2011,(R (R (R Z3263 u95 95) u123 123) u125 125),Z770⟩,⟨Z961,(R u106 Z2366 106),Z3820,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1020,Z2430,Z3930⟩,⟨(R u71 Z330 71),(R (R Z1365 u28 28) u155 155),Z2666,Z4069⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1839 u44 44) u164 164),Z2911,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z798,(R u57 Z2076 57),Z3372,Z798⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1149 7),Z2486,Z3960⟩,⟨Z387,(R u62 (R u26 Z1513 26) 62),(R u50 Z2754 50),Z4106⟩,⟨(R u93 (R u77 Z637 77) 93),(R u101 Z1889 101),(R u57 Z3011 57),(R u93 (R u77 Z637 77) 93)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z2194 u44 44) u171 171),Z3545,(R u85 (R u65 Z849 65) 85)⟩⟩,⟨⟨(R Z162 u3 3),Z1212,Z2600,Z3986⟩,⟨Z467,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2813,Z4143⟩,⟨(R u7 Z725 7),(R u101 Z1938 101),Z3226,(R u7 Z725 7)⟩,⟨Z924,(R u106 Z2260 106),Z3665,Z924⟩⟩,⟨⟨Z289,(R u57 (R u26 Z1244 26) 57),(R u50 Z2648 50),(R Z4010 u22 22)⟩,⟨Z522,(R u106 Z1749 106),Z2859,Z522⟩,⟨Z774,Z2026,Z3310,Z774⟩,⟨Z971,(R Z2379 u126 126),Z3825,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u93 (R u85 Z1054 85) 93),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3940⟩,⟨(R u7 Z339 7),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2683,Z4075⟩,⟨Z581,Z1858,(R u57 Z2923 57),Z581⟩,⟨Z802,(R u106 Z2154 106),Z3386,Z802⟩⟩,⟨⟨Z87,Z1182,(R u57 (R u50 Z2497 50) 57),Z3967⟩,⟨(R u1 Z401 1),Z1559,(R u50 Z2765 50),Z4116⟩,⟨Z652,(R u101 Z1895 101),(R u57 Z3015 57),Z652⟩,⟨(R u50 (R u26 Z873 26) 50),Z2214,Z3609,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z179,Z1219,(R Z2615 u179 179),Z3991⟩,⟨(R u106 Z479 106),(R (R Z1653 u94 94) u95 95),Z2829,Z4152⟩,⟨(R u77 (R u71 Z742 71) 77),(R u37 (R u7 Z1962 7) 37),(R (R Z3234 u64 64) u191 191),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z938 u3 3),(R Z2274 u124 124),Z3689,(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R u26 Z1294 26),(R u60 Z2652 60),Z4035⟩,⟨Z535,Z1765,(R (R Z2884 u64 64) u184 184),Z535⟩,⟨Z778,Z2031,Z3317,Z778⟩,⟨(R (R Z995 u28 28) u148 148),Z2388,Z3896,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1103 85),Z2463,Z3947⟩,⟨(R u7 Z343 7),Z1426,(R (R Z2699 u114 114) u124 124),Z4084⟩,⟨Z594,Z1868,(R u57 Z2927 57),Z594⟩,⟨Z808,(R u106 Z2161 106),Z3413,Z808⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,(R u50 Z2548 50),Z3972⟩,⟨(R u77 (R u65 Z424 65) 77),Z1571,Z2795,Z4122⟩,⟨(R u77 Z682 77),(R u37 Z1906 37),(R u57 Z3116 57),(R u77 Z682 77)⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z2220 u105 105) u123 123),Z3632,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z184,Z1223,Z2626,Z3998⟩,⟨Z496,(R Z1657 u95 95),Z2834,Z496⟩,⟨Z761,(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u125 125),Z761⟩,⟨Z948,(R u101 (R u77 Z2317 77) 101),Z3703,Z948⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u60 (R u50 Z2658 50) 60),Z4042⟩,⟨Z545,(R (R Z1791 u3 3) u33 33),Z2895,Z545⟩,⟨Z787,Z2051,Z3323,Z787⟩,⟨Z1000,Z2401,Z3906,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1017,Z2418,Z3920⟩,⟨(R u71 Z322 71),(R (R Z1362 u28 28) u155 155),(R u50 Z2663 50),Z4066⟩,⟨Z557,Z1818,Z2908,Z557⟩,⟨Z795,Z2057,Z3352,Z795⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2483,Z3955⟩,⟨(R u71 Z367 71),(R (R Z1444 u90 90) u124 124),(R u101 (R u85 Z2736 85) 101),Z4102⟩,⟨(R u93 (R u77 Z628 77) 93),(R u37 Z1879 37),(R u60 (R u57 Z3002 57) 60),(R u93 (R u77 Z628 77) 93)⟩,⟨(R (R Z833 u21 21) u145 145),Z2185,Z3501,(R (R Z833 u21 21) u145 145)⟩⟩,⟨⟨Z159,(R Z1206 u22 22),(R (R (R u50 Z2565 50) u58 58) u178 178),(R Z3980 u22 22)⟩,⟨(R u26 Z454 26),Z1606,Z2807,Z4131⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190),(R u7 Z714 7)⟩,⟨Z919,Z2254,Z3649,Z919⟩⟩,⟨⟨Z284,Z1228,(R Z2645 u123 123),(R Z4006 u22 22)⟩,⟨Z512,(R u50 Z1724 50),Z2850,Z512⟩,⟨Z771,Z2022,Z3298,Z771⟩,⟨Z964,(R u106 Z2368 106),Z3821,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1021,Z2432,Z3932⟩,⟨(R u71 Z331 71),(R (R Z1366 u28 28) u155 155),(R u60 Z2667 60),Z4071⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1842 u44 44) u164 164),(R u57 Z2919 57),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z799,(R u57 Z2080 57),Z3382,Z799⟩⟩,⟨⟨(R u65 Z69 65),(R u85 (R u71 Z1158 71) 85),Z2487,(R Z3961 u22 22)⟩,⟨(R u1 Z389 1),(R u62 Z1516 62),(R u62 Z2755 62),Z4107⟩,⟨(R u93 (R u77 Z641 77) 93),(R u101 Z1890 101),(R u57 Z3012 57),(R u93 (R u77 Z641 77) 93)⟩,⟨Z864,(R (R Z2195 u44 44) u171 171),Z3547,Z864⟩⟩,⟨⟨(R Z163 u3 3),Z1213,Z2604,Z3987⟩,⟨(R u106 Z470 106),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2815,Z4146⟩,⟨(R (R Z728 u13 13) u143 143),(R u101 Z1939 101),Z3231,(R (R Z728 u13 13) u143 143)⟩,⟨Z926,(R u106 Z2262 106),Z3666,Z926⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1245 26) 57),(R u60 (R u50 Z2649 50) 60),(R Z4012 u22 22)⟩,⟨Z525,(R u106 Z1753 106),Z2862,Z525⟩,⟨Z775,Z2028,(R (R Z3311 u124 124) u126 126),Z775⟩,⟨Z982,Z2382,Z3854,Z982⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 (R u85 Z1058 85) 93),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3941 u22 22)⟩,⟨(R u7 Z340 7),(R (R Z1391 u89 89) u123 123),Z2692,Z4078⟩,⟨Z591,Z1865,(R u57 Z2924 57),Z591⟩,⟨Z803,(R u122 (R u106 Z2155 106) 122),Z3388,Z803⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1187,(R u57 Z2499 57),Z3968⟩,⟨(R u1 Z402 1),Z1560,(R u62 Z2767 62),Z4117⟩,⟨(R (R (R Z675 u13 13) u46 46) u142 142),(R u101 Z1896 101),(R u62 (R u57 Z3106 57) 62),(R (R (R Z675 u13 13) u46 46) u142 142)⟩,⟨(R u26 Z878 26),(R (R Z2217 u105 105) u123 123),Z3610,(R u26 Z878 26)⟩⟩,⟨⟨Z181,Z1220,(R Z2616 u179 179),Z3992⟩,⟨(R u106 Z481 106),(R (R Z1654 u94 94) u95 95),Z2830,Z4158⟩,⟨(R u77 (R u71 Z746 71) 77),(R u37 (R u7 Z1971 7) 37),(R (R Z3235 u64 64) u191 191),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z940 u3 3),(R (R (R Z2299 u13 13) u46 46) u173 173),Z3690,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z305 7),(R u26 Z1305 26),(R u60 Z2655 60),Z4037⟩,⟨Z538,Z1773,(R (R Z2885 u64 64) u184 184),Z538⟩,⟨Z779,Z2034,Z3319,Z779⟩,⟨(R (R Z996 u28 28) u148 148),Z2389,Z3898,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2466,Z3949⟩,⟨(R u7 Z344 7),Z1428,Z2700,Z4088⟩,⟨Z595,Z1869,(R u57 Z2928 57),Z595⟩,⟨Z809,(R u106 (R Z2165 u105 105) 106),Z3427,Z809⟩⟩,⟨⟨Z141,Z1200,(R u50 Z2554 50),Z3973⟩,⟨Z440,Z1572,(R (R Z2800 u114 114) u126 126),Z4123⟩,⟨(R Z704 u94 94),(R u37 Z1908 37),(R u57 Z3117 57),(R Z704 u94 94)⟩,⟨Z891,(R (R Z2222 u105 105) u123 123),Z3633,Z891⟩⟩,⟨⟨Z185,Z1224,(R (R Z2641 u113 113) u123 123),(R Z4000 u22 22)⟩,⟨Z499,(R Z1658 u94 94),Z2837,Z499⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3259 u95 95) u123 123) u125 125),Z764⟩,⟨Z950,(R u106 Z2356 106),Z3706,Z950⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u50 Z2659 50),Z4043⟩,⟨Z546,Z1799,Z2897,Z546⟩,⟨Z788,Z2053,Z3324,Z788⟩,⟨Z1002,Z2406,Z3910,Z1002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289659 ok2289659)
