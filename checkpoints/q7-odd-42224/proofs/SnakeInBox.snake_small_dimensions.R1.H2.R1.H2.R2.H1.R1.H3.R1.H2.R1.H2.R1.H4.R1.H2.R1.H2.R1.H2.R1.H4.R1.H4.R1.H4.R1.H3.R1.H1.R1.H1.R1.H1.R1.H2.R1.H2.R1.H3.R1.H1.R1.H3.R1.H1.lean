import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2479482 : Store4 := (node (node (node (node (node (lf 286739) (lf 16174686353) (lf 140202833862875) (lf 141304157569248)) (node (lf 3288604689) (lf 55531042054213) (lf 495452590436827174) (lf 3178833)) (node (lf 1302559) (lf 7315529805) (lf 132507057873069) (lf 131952938975276)) (node (lf 1908913) (lf 47834326425623) (lf 9445818464107210014896) (lf 17047347326))) (node (node (lf 1122439) (lf 103916399583387) (lf 436900847076114464) (lf 3178765)) (node (lf 10403111059) (lf 7822338331541218279556) (lf 7584161893) (lf 3342703)) (node (lf 14966579355) (lf 1695943) (lf 8855504637150434525356) (lf 1597504)) (node (lf 59926672416811) (lf 123709622509769) (lf 17114783975) (lf 131956428636256))) (node (node (lf 86321394720901) (lf 4362592315) (lf 7181492323) (lf 3277083)) (node (lf 14429708439) (lf 468414498119122952) (lf 7449976939) (lf 15033491552)) (node (lf 10805813393) (lf 132506252353737) (lf 140203907735787) (lf 14362894422)) (node (lf 4228259887) (lf 14967070931) (lf 8389607532) (lf 4228259887))) (node (node (lf 647215) (lf 140200551866543) (lf 130307497681093) (lf 3326257)) (node (lf 120409073868947) (lf 745551) (lf 62129722712109) (lf 125354795368476)) (node (lf 827427) (lf 14698602707) (lf 508967238280806448) (lf 139651399532616)) (node (lf 1450033) (lf 68725718556701) (lf 141304358887647) (lf 1450033)))) (node (node (node (lf 1335429) (lf 102266595197074) (lf 140202699612375) (lf 3219847)) (node (lf 11879456909) (lf 1459221260487196741) (lf 9076870068535266394278) (lf 3211615)) (node (lf 6375612447) (lf 7315628109) (lf 139104396091621) (lf 13087752250)) (node (lf 58827831877675) (lf 47834259308566) (lf 9445818463007429755056) (lf 126458065109076))) (node (node (lf 1122313) (lf 855787295844221098) (lf 141302345490593) (lf 3260687)) (node (lf 945853788618670227) (lf 56630687899719) (lf 132506789404901) (lf 3277179)) (node (lf 35736342749213) (lf 53331750395977) (lf 1957999) (lf 14227767360)) (node (lf 486415151055323148) (lf 15101272277) (lf 8389615723) (lf 131956697071716))) (node (node (lf 112711552868493) (lf 4362592303) (lf 15772459235) (lf 3178789)) (node (lf 1777825) (lf 119310502125765) (lf 8255299691) (lf 16912539772)) (node (lf 1008894837821505680) (lf 8265082710607389065360) (lf 140203907735727) (lf 16107724912)) (node (lf 4228243495) (lf 53332555817045) (lf 17181941996) (lf 4228243495))) (node (node (lf 1433745) (lf 35738356162593) (lf 127558718603460) (lf 3227973)) (node (lf 1286173) (lf 1695949) (lf 62129722662989) (lf 139648446742556)) (node (lf 3154436131) (lf 1744981) (lf 141303419363565) (lf 14362992726)) (node (lf 35737416605713) (lf 1826911) (lf 1153061708850118878) (lf 35737416605713)))) (node (node (node (lf 1335443) (lf 311318) (lf 9371954918370892693662) (lf 3285391)) (node (lf 14027071633) (lf 125908377215173) (lf 9076870067985174806694) (lf 3342687)) (node (lf 4228112407) (lf 13758931085) (lf 139104396091565) (lf 116560715481146)) (node (lf 129204227498147) (lf 9076798002144061571270) (lf 8188084306) (lf 123159664394326))) (node (node (lf 1122437) (lf 855786745484361882) (lf 1153045214564909216) (lf 3195157)) (node (lf 151738242007058) (lf 127008023060679) (lf 16175145191) (lf 12483354682)) (node (lf 53328528777233) (lf 62128917192777) (lf 69826572574823) (lf 15435874368)) (node (lf 130303739125901) (lf 1794139) (lf 8523833435) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 69823350956063) (lf 15772442787) (lf 3326245)) (node (lf 10404368998033204142098) (lf 7969930299079227113608) (lf 16040960235) (lf 10469507100)) (node (lf 811043) (lf 5839167571) (lf 8855513644349823500462) (lf 13893173320)) (node (lf 16040468655) (lf 68725718605853) (lf 140754468831420) (lf 16040468655))) (node (node (lf 1433759) (lf 4362469408) (lf 61029942616135) (lf 3260743)) (node (lf 414348759850500108) (lf 1925327) (lf 62129722466349) (lf 109962706092076)) (node (lf 11745419427) (lf 119311307530437) (lf 132507192074449) (lf 15302516836)) (node (lf 11215908654132681342992) (lf 53332690001951) (lf 1148553160883421374) (lf 11215908654132681342992)))) (node (node (node (lf 9463472261) (lf 67074370527258) (lf 53332689952801) (lf 3178761)) (node (lf 188435) (lf 117111747289221) (lf 57731273498697) (lf 3211631)) (node (lf 12819112095) (lf 647239) (lf 130307497500845) (lf 126456320278586)) (node (lf 129205167055019) (lf 9076798002144061472918) (lf 1859795) (lf 138552827412566))) (node (node (lf 13490069641) (lf 139100905906333) (lf 1859683) (lf 3227927)) (node (lf 5838725143) (lf 1646665) (lf 15638241481) (lf 1105999)) (node (lf 10625756950164884652048) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 13423370312)) (node (lf 1062952877763674252) (lf 6241869851) (lf 114248139091603012690067514) (lf 139654889193596))) (node (node (lf 385041) (lf 69823216705583) (lf 7315726437) (lf 3309867)) (node (lf 120407060603027) (lf 8560262142083443753096) (lf 1071986469458690218) (lf 13892812828)) (node (lf 12013854883) (lf 5839151123) (lf 62129856946257) (lf 125357748158536)) (node (lf 12819226791) (lf 68725987057741) (lf 69827176546366) (lf 12819226791))) (node (node (lf 1187857) (lf 1859779) (lf 495453140528414790) (lf 3244363)) (node (lf 103364831715482) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 117659287601196)) (node (lf 1450151) (lf 14295908548) (lf 132507057856721) (lf 16107823216)) (node (lf 16174686383) (lf 105784551419033653416149022) (lf 141304224686305) (lf 16174686383))))) (node (node (node (node (lf 17314365458) (lf 1080961229026328720) (lf 123710025195679) (lf 3162371)) (node (lf 5436088337) (lf 55531042086981) (lf 131407277777063) (lf 3244381)) (node (lf 2214846491) (lf 5436448781) (lf 139104127639781) (lf 138550008840236)) (node (lf 127555161342088) (lf 52232641372183) (lf 8892402629997261095088) (lf 117661971955796))) (node (node (lf 1237127) (lf 105015911276699) (lf 53332622835744) (lf 3162383)) (node (lf 14161207443) (lf 8412634141899923931268) (lf 62129454227529) (lf 3252619)) (node (lf 14966841503) (lf 1827023) (lf 9298240007368015970476) (lf 13422362688)) (node (lf 7315234859) (lf 15101272279) (lf 17114783959) (lf 138553498501216))) (node (node (lf 95117487743109) (lf 35738356244527) (lf 6913024035) (lf 3178785)) (node (lf 963857191810515078) (lf 468418346611163144) (lf 7315742819) (lf 15301927012)) (node (lf 15100813469) (lf 123709085524113) (lf 132507192090799) (lf 15033983072)) (node (lf 7449485359) (lf 14967070875) (lf 8389607516) (lf 7449485359))) (node (node (lf 1216014783430770704) (lf 140200551866527) (lf 130307766132933) (lf 3350935)) (node (lf 837756402579759250) (lf 876623) (lf 68726792478821) (lf 126454307012636)) (node (lf 827437) (lf 14430134419) (lf 508967238012370992) (lf 14227767375)) (node (lf 35737416622125) (lf 68725718491165) (lf 141304358887615) (lf 35737416622125)))) (node (node (node (lf 1597573) (lf 4228177943) (lf 140202699579551) (lf 3227907)) (node (lf 10805715081) (lf 117111747322053) (lf 8781695141208057757862) (lf 3244383)) (node (lf 2080595991) (lf 14027432133) (lf 132507057823949) (lf 109963645616186)) (node (lf 10994736874783114616866) (lf 51682885550102) (lf 1007715) (lf 131955623329876))) (node (node (lf 17716871177) (lf 855787295844221082) (lf 141302345441441) (lf 3293455)) (node (lf 237587) (lf 1468220762757857351) (lf 128108608659657) (lf 3309947)) (node (lf 53328528793629) (lf 62127843418185) (lf 62129856929895) (lf 14362001472)) (node (lf 97318390292621) (lf 14564368585) (lf 8389615707) (lf 138553766936676))) (node (node (lf 95118293049477) (lf 4362592287) (lf 15369789603) (lf 3195173)) (node (lf 1777801) (lf 110514274869385) (lf 7449960491) (lf 17046757502)) (node (lf 1335331) (lf 8855378520966094717072) (lf 140203773485287) (lf 16913031292)) (node (lf 7449468967) (lf 68725987057755) (lf 140754468831420) (lf 7449468967))) (node (node (lf 1695889) (lf 4362584112) (lf 129757741859012) (lf 3342661)) (node (lf 2214830107) (lf 1794253) (lf 62129722662957) (lf 102266124582956)) (node (lf 6912532515) (lf 6241820755) (lf 132507192107217) (lf 15033172047)) (node (lf 62126769446957) (lf 53332690034775) (lf 1153061708850118846) (lf 62126769446957)))) (node (node (node (lf 1597587) (lf 1531963) (lf 9371950412022486253726) (lf 3293443)) (node (lf 14027202705) (lf 117111478853765) (lf 1908841) (lf 3342691)) (node (lf 6375596055) (lf 1062963875027648652) (lf 132507057627309) (lf 117660227125306)) (node (lf 129205167038635) (lf 8191327264458147414166) (lf 2023651) (lf 125358687682646))) (node (node (lf 13490004101) (lf 103916399599773) (lf 1153045214564843680) (lf 3227925)) (node (lf 1237015) (lf 7896134315035445444742) (lf 15638257865) (lf 1105984)) (node (lf 53330676293661) (lf 53331750363153) (lf 62129856897071) (lf 16107044928)) (node (lf 846773498580123788) (lf 6376104027) (lf 8523833403) (lf 139653412798566))) (node (node (lf 918820095555379332) (lf 4228341807) (lf 1876069) (lf 3211559)) (node (lf 10404369013426501148690) (lf 8560226109437932765320) (lf 15906726115) (lf 13087506460)) (node (lf 2886000675) (lf 6107603027) (lf 9372026984762097385646) (lf 116561655005256)) (node (lf 11745452199) (lf 53332555767885) (lf 2089087) (lf 11745452199))) (node (node (lf 1695903) (lf 1614019) (lf 61029808365639) (lf 3342663)) (node (lf 88521223397517) (lf 1794243) (lf 68726792429645) (lf 11543371820)) (node (lf 15503515811) (lf 118761551708356) (lf 132507192074417) (lf 15435874383)) (node (lf 11216124826914795126800) (lf 69825498701855) (lf 141304359002353) (lf 11216124826914795126800)))) (node (node (node (lf 13221568645) (lf 67074169061402) (lf 53332555735073) (lf 3211529)) (node (lf 221203) (lf 125907840311429) (lf 7584161895) (lf 3244399)) (node (lf 14966595743) (lf 778319) (lf 139104127393965) (lf 131953878499386)) (node (lf 129205167022243) (lf 123709622509781) (lf 1859763) (lf 139652339056726))) (node (node (lf 1646729) (lf 103916332482716) (lf 6913040483) (lf 3277079)) (node (lf 1252047977422446610) (lf 44535120453701) (lf 16175145161) (lf 1695879)) (node (lf 10805829789) (lf 123709085556937) (lf 110621361578709332567638062) (lf 1597519)) (node (lf 1062952877965025420) (lf 6376087635) (lf 2072701) (lf 1062952877965025420))) (node (node (lf 647185) (lf 69823216705567) (lf 7047258181) (lf 3326251)) (node (lf 120409073885339) (lf 647245) (lf 1941613) (lf 116558702215196)) (node (lf 1017911383730471075) (lf 14430150867) (lf 62129856946225) (lf 126457259802696)) (node (lf 16040452263) (lf 53332555702301) (lf 69827176415294) (lf 16040452263))) (node (node (lf 2214731785) (lf 1613893) (lf 495453140528414758) (lf 3260747)) (node (lf 846764701413228684) (lf 1679437) (lf 110016824868412175078228012) (lf 123156845821996)) (node (lf 1368201) (lf 14497259716) (lf 141303419347153) (lf 16912449615)) (node (lf 11879686289) (lf 105785658228184424664121374) (lf 141304291885296) (lf 11879686289))))) (node (node (node (node (lf 1106053) (lf 12550824099) (lf 140202833862871) (lf 3187075)) (node (lf 5436219409) (lf 1459212463857270853) (lf 131407143526567) (lf 3277149)) (node (lf 2214846487) (lf 6241755205) (lf 130307900350637) (lf 139649520484396)) (node (lf 1400875) (lf 51682885648454) (lf 9445818464107209818288) (lf 123159530176596))) (node (node (lf 1368199) (lf 105015911211163) (lf 53332488618016) (lf 3211535)) (node (lf 12013756563) (lf 8412670172895966150788) (lf 7047258185) (lf 3187075)) (node (lf 8191210140627843104918) (lf 1958095) (lf 9298226494919463764140) (lf 647232)) (node (lf 3288702989) (lf 14564384969) (lf 16577781975) (lf 139653010145376))) (node (node (lf 95118293082253) (lf 35738356244511) (lf 13060772241828668530722) (lf 3244321)) (node (lf 1237129) (lf 468418346611146760) (lf 7315742763) (lf 15436144742)) (node (lf 123705863938193) (lf 132505178546321) (lf 140203907735783) (lf 15302418532)) (node (lf 3154468903) (lf 14698569883) (lf 8389492828) (lf 3154468903))) (node (node (lf 1187975) (lf 105015844126878) (lf 1062977070778040516) (lf 3178821)) (node (lf 981871590655615122) (lf 876635) (lf 68726792478765) (lf 131951865233436)) (node (lf 160535408902178) (lf 14698569875) (lf 508966138500743216) (lf 14228774996)) (node (lf 62125695688749) (lf 105180088500219139439820828) (lf 141304358756543) (lf 62125695688749)))) (node (node (node (lf 1204359) (lf 507942) (lf 8265145767599913156766) (lf 3252619)) (node (lf 14026940553) (lf 125907840344261) (lf 9076843046387410583718) (lf 3277151)) (node (lf 4228112411) (lf 15906513101) (lf 132507057823917) (lf 12482895930)) (node (lf 102816082665643) (lf 122610110881991) (lf 1007699) (lf 138552693194836))) (node (node (lf 9731907717) (lf 855787295844155546) (lf 1153045214564909264) (lf 3326223)) (node (lf 696339) (lf 1468229558850879559) (lf 15638257893) (lf 10470088732)) (node (lf 53330676293663) (lf 62128917192781) (lf 69826572574827) (lf 15033172032)) (node (lf 130304007577771) (lf 15101272265) (lf 8389615675) (lf 139653278580836))) (node (node (lf 112710479093893) (lf 8523358271) (lf 15772475619) (lf 3227941)) (node (lf 118757994446984) (lf 119311039013061) (lf 7181459499) (lf 94568469331996)) (node (lf 319523) (lf 8855446076609906966672) (lf 140203773485231) (lf 17047249022)) (node (lf 7449600047) (lf 53332555816989) (lf 17181941948) (lf 7449600047))) (node (node (lf 1302663) (lf 4362584096) (lf 129757943210180) (lf 3211591)) (node (lf 6241361947) (lf 1925325) (lf 68727060930637) (lf 11543248940)) (node (lf 6912598055) (lf 6241820741) (lf 132507192107185) (lf 15034081376)) (node (lf 62125695672337) (lf 69825498701915) (lf 1153061708849987774) (lf 62125695672337)))) (node (node (node (lf 1597603) (lf 34088820228122) (lf 1843297) (lf 3326211)) (node (lf 7674638256168252833928) (lf 125907571875973) (lf 62129454243941) (lf 3244397)) (node (lf 6375858207) (lf 1695823) (lf 139104127590605) (lf 123157785346106)) (node (lf 102816082649251) (lf 9076798002144061571222) (lf 2023635) (lf 126458199326806))) (node (node (lf 13490004101) (lf 139100906021037) (lf 9445746397715736690848) (lf 3326229)) (node (lf 2080563219) (lf 8486430125394151096454) (lf 132506789388489) (lf 1597575)) (node (lf 53330676293649) (lf 62127843385361) (lf 69826572574767) (lf 16912449600)) (node (lf 1062952877965025450) (lf 6241869907) (lf 8255266875) (lf 138554572243056))) (node (node (lf 918828891648401540) (lf 4228341791) (lf 7315693667) (lf 3227943)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 15906726059) (lf 109961632350236)) (node (lf 6644097059) (lf 5704933395) (lf 9372022478413690945710) (lf 117661166649416)) (node (lf 12819226795) (lf 68725987057749) (lf 69826438225983) (lf 12819226795))) (node (node (lf 1695919) (lf 1630403) (lf 61029808365607) (lf 3162443)) (node (lf 846764701413228684) (lf 1925315) (lf 68726792429613) (lf 13892943916)) (node (lf 15503581351) (lf 14497259730) (lf 141303419363537) (lf 15436734566)) (node (lf 11879702701) (lf 69825364451415) (lf 141304359002337) (lf 11879702701)))) (node (node (node (lf 13221601413) (lf 105016045559987) (lf 53332622934096) (lf 3227913)) (node (lf 679955) (lf 125908377182341) (lf 62129454243913) (lf 3285391)) (node (lf 10671579287) (lf 909391) (lf 9298240007368016167116) (lf 138550948364346)) (node (lf 1053937981860438178) (lf 119311441764553) (lf 1728691) (lf 125359358771296))) (node (node (lf 1155085) (lf 138551150084252) (lf 7181475939) (lf 3326231)) (node (lf 10671546515) (lf 57729796874309) (lf 1080992019110461640) (lf 14228185172)) (node (lf 123705863954589) (lf 132506252353741) (lf 110621361574202983892762670) (lf 1695939)) (node (lf 3288719403) (lf 8255168603) (lf 68727732019293) (lf 3288719403))) (node (node (lf 385055) (lf 8523341871) (lf 7315693637) (lf 3178801)) (node (lf 102815008776339) (lf 745549) (lf 62129722712165) (lf 117658213859356)) (node (lf 368675) (lf 14698586323) (lf 508967238281003088) (lf 131954818023496)) (node (lf 16040583343) (lf 68725987057693) (lf 69826371108926) (lf 16040583343))) (node (node (lf 3288473609) (lf 46734412161093) (lf 468430992672604198) (lf 3293515)) (node (lf 103364630364300) (lf 5436448837) (lf 132507057873125) (lf 125355869110316)) (node (lf 1908903) (lf 1761367) (lf 141303419314385) (lf 16913129596)) (node (lf 16174686381) (lf 105785658223678075989245982) (lf 141304291885280) (lf 16174686381))))) (node (node (node (node (lf 1204357) (lf 12550824083) (lf 140202833862815) (lf 3195139)) (node (lf 10805715085) (lf 1459221259950293061) (lf 9076870068535266394310) (lf 3293533)) (node (lf 4228128799) (lf 7315497029) (lf 139104127639725) (lf 12482773050)) (node (lf 32438613270563) (lf 51682885648406) (lf 9445818464106941382832) (lf 125358553464916))) (node (node (lf 1630343) (lf 102816351084699) (lf 141302345490649) (lf 3244303)) (node (lf 14161240211) (lf 1630279) (lf 7584161865) (lf 3219847)) (node (lf 1318945) (lf 1712209) (lf 9298240007367613317292) (lf 1695808)) (node (lf 7315267629) (lf 123709622493385) (lf 8523849851) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 69823350956091) (lf 15504023779) (lf 3277089)) (node (lf 1319049) (lf 114912455614661) (lf 7449960547) (lf 16107233392)) (node (lf 15100813457) (lf 132506252353681) (lf 132507192058031) (lf 15436636262)) (node (lf 7449468971) (lf 122060489244826) (lf 141304224653501) (lf 7449468971))) (node (node (lf 1302673) (lf 139650795946142) (lf 129757943210210) (lf 3195205)) (node (lf 981886983952621714) (lf 1486246157188972620) (lf 68727060930661) (lf 138548935098396)) (node (lf 1368103) (lf 8043744303020015894674) (lf 132507192107241) (lf 14362001487)) (node (lf 62126769446959) (lf 105181121517887267174711324) (lf 140204310388927) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 507926) (lf 9371954918371161129118) (lf 3260675)) (node (lf 11879587985) (lf 112713432342661) (lf 9076870068535266164902) (lf 3318163)) (node (lf 6375596059) (lf 15906480325) (lf 139104396091597) (lf 13893058618)) (node (lf 102815948431523) (lf 122609976533143) (lf 811091) (lf 139652204838996))) (node (node (lf 9731907717) (lf 846779546229620890) (lf 1013431976446263456) (lf 3178773)) (node (lf 696349) (lf 1468229559387799623) (lf 132506789404873) (lf 11543830572)) (node (lf 35736342732817) (lf 53331750395921) (lf 62129856929839) (lf 15301640256)) (node (lf 103915460059277) (lf 1008925627905638600) (lf 8523833451) (lf 131956831289446))) (node (node (lf 112711552835717) (lf 69823350956079) (lf 15504007331) (lf 3309861)) (node (lf 1269787) (lf 8560262142083443769540) (lf 4501501009324950700074) (lf 102265050841116)) (node (lf 352291) (lf 1728595) (lf 140203773452463) (lf 13422420040)) (node (lf 12819243183) (lf 68725718605909) (lf 16980476092) (lf 12819243183))) (node (node (lf 1433735) (lf 35738289045536) (lf 1892455) (lf 3227975)) (node (lf 6241394717) (lf 1794255) (lf 68727060930605) (lf 13087637548)) (node (lf 1324114368627269666) (lf 50583239802948) (lf 141303419363561) (lf 15301640271)) (node (lf 62126769446929) (lf 69825498701911) (lf 1153061708313116862) (lf 62126769446929)))) (node (node (node (lf 873787397950718084) (lf 67074370527274) (lf 53332690051105) (lf 3350935)) (node (lf 1204243) (lf 125908377247941) (lf 7047274597) (lf 3309933)) (node (lf 10805829787) (lf 663631) (lf 139104127590573) (lf 125356808634426)) (node (lf 129204361715875) (lf 9076770979996205891734) (lf 2023603) (lf 131955757547606))) (node (node (lf 1187977) (lf 139100906021021) (lf 1153045214162190496) (lf 3211543)) (node (lf 5838659603) (lf 8486466157489704943750) (lf 16175145189) (lf 13422878792)) (node (lf 10625612834976808796176) (lf 62128917192721) (lf 69826438291503) (lf 17046683712)) (node (lf 1062946280693907596) (lf 8255152219) (lf 8255135803) (lf 139654083887216))) (node (node (lf 253969) (lf 8523341883) (lf 6778806341) (lf 3309863)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 16040943787) (lf 10469629980)) (node (lf 11476983971) (lf 6107619411) (lf 1974385) (lf 123158724870216)) (node (lf 16040452267) (lf 53332555767837) (lf 69827176546398) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 1728707) (lf 61029808136231) (lf 3195211)) (node (lf 87971467575436) (lf 1925339) (lf 68726792233005) (lf 116559775957036)) (node (lf 1035923583015338118) (lf 118761551708356) (lf 141303419347177) (lf 16107044943)) (node (lf 132503030849709) (lf 69825364418591) (lf 141304358904033) (lf 132503030849709)))) (node (node (node (lf 107761535877253) (lf 103916399648923) (lf 53332622934048) (lf 3326217)) (node (lf 1812127763) (lf 8412670172896167502018) (lf 7047274569) (lf 3309935)) (node (lf 12819095707) (lf 1712335) (lf 9298240007368016167084) (lf 139650460008506)) (node (lf 1417261) (lf 14564384981) (lf 135255098540210) (lf 126458870415456))) (node (node (lf 1207006484530069517) (lf 1564735) (lf 6778806307) (lf 3244315)) (node (lf 14429642899) (lf 468418346611163204) (lf 1925227) (lf 14362402902)) (node (lf 15100813471) (lf 123709085556881) (lf 132507192090855) (lf 14228676692)) (node (lf 3288719399) (lf 6376087579) (lf 68727664902236) (lf 3288719399))) (node (node (lf 647199) (lf 8523341855) (lf 486445941139456068) (lf 3244337)) (node (lf 120409073901723) (lf 876621) (lf 68727060930667) (lf 123155772080156)) (node (lf 6778363939) (lf 14295916691) (lf 508967238281003056) (lf 138551887888456)) (node (lf 8781505959783715651750) (lf 68725718556749) (lf 141304358953151) (lf 8781505959783715651750))) (node (node (lf 5435957257) (lf 55530505183301) (lf 495453140528185382) (lf 3342667)) (node (lf 103364831715468) (lf 6241787981) (lf 139104396091627) (lf 126455380754476)) (node (lf 15637733513) (lf 52232641470487) (lf 9445818464107210014928) (lf 17046683727)) (node (lf 132503030833297) (lf 123710025195735) (lf 141304291786976) (lf 132503030833297))))))
set_option maxRecDepth 524288 in
private def p2479482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a20dcc235032606e2452c447095a119a110c13f0441228e22385a5056212ac24648a189de1f9244fc58b0b81227627385c09137046c04780768c5f000c05886030d4a18ba44cc29706e5225e1ae8378912b111c14884ab08d1224e36a84a70dc9224614e8468911f150427f857e911b14fc226848691170ffc1b0839091130934135488786ba0dca442c1f900ed220e27e844908c92206019829305a921fe00e80cd10fb0e3c168487b868a01da43cc347086919d604781d100ed1816302867505cd1f5610787d5041921de0f78875866e1592439c2b709660aca438c22b078617c2437c5a70b8121b603e807b04dd21ae26084c708bd21a61a8838690cf0b0403f82be90cb16cc10b48638a9207e42c3486182861cb242fc257041d21761d6884290970634425485b8522119242cc44b08cd215e33b82e690ab090410c485389661cc2428c26104c601da427c72f0a121cca426c5f5080a168c2f6484b81aa01da424c18f045d211e11f822a908b0d6c1ba48438286033230bc6170cfd21061f785da822f045c419c22b045e0464419483f83ea01da41ec59906e920ee19d843690730d041d68436906f1b7c37386e90bea173241ac207040a005a419c1d500ed20c62238464905f145c233482d888e11a2415c50908cd20a618785c8904f15142f546718d3a19c2412c2b10b4a0e5a411c5a709ea1702410c5ad0b85207e2c98466903b0a44234481b82e2060a40cc017102f09cc13a82d4902b073c08c8076902714442e5481186ba0dd2152c2d705aa0c2c152480f87c21712406c6ed03fa1cca405c5170b95202625c81828807100c1e3473f8e7e005a403c59906e5200635e876500ed1fd61af80a88e131c2435880168fc317d439645738ae61d623eec4750bb11f0e09080e48c5b095c2ed460d8a6614ac304c06305ce189435386768c0f0d6c1cb4573896e1d722b8c133083d15b622384ad0911159e1ae859e82bf0d6c1c840c786be0dd2045c15f0a921514045872309261fd43ad85410aae1adc3a887390e9e125c3ac85670b2616542cb85e7018e0904385856d08d2119c187850d05f20f1c06f80db00ee08f401b8229100a060a2b3c15f0a8a1c8c3ad85570e9e17b411f80c68443051c03b40c7818e083c106826b04da0264082816d02d607a43e941af808a06ea080c0630c2e18b2063c20f04da04143ee408b8fea1d7c0af85450eb61524294808b018e08fc35b875102021c2c13181ae8203155c08041af80ee01e43a7820f041a02640b6816b0006181c25b86090eb21894336843b00c611e405c82aa818f057c04585670ae615c43fa875f0a8a1d6c2a085490a52155c3a785ed018e1c2c2d6872304821704107821704da04140d187dc82ff0f7420f40c78eb6155c25b8759087611ec0b6817f02ce1c8c0b186f10d6e1d443a780c700ee01e40d787c30daa05040228094835f180c30386050c12197431281f300c6092c13540c782c61bc42cb85930d6e1d4439c874f100208cc36a80af0f861d4c305860d0cf2088411880c7035e007c13d829908be0be427984e307620b9a110c8010442037c0db87e1009e0be2400c22b045206ec06e80df031e0be4027801682ff12dc3ac817f02c61bc42cb85930d6e1d4439c803700ee00c43f0818f018e005c06e822a8fc308c40ad80dd002d031e2cb85950442063c00b80bd0151022e0af85490fc21c2c06385ed0b2a022a063c6b70ea208fc1318077041a059c10080370305022e3f0870b0fea1d7c0af85450eb6152429486b70ea2165c2f38801024e1c8c13881e1011601dc08b8231100a031c0c1480582ae05da045c0910116162426d85c10b1611ec401c167030520062c985291002162c2d485ab08f6059c2b681831006171406588048adb164c0fe856d0de2119c3f8480586ea10c43a983d50ead200e35b87510e9e136c233875902c613cc37882e703fa19e42c481830c1a0234062860b00ee1f0c09280d50da9200629485c10b86136c23387590876058c2c8847b0de20dac0b381fd0ea6060c06583748fc31fd43af815f0a8a1d6c2ab85ad0e46090410782170432170408581a30fc1040611f85ad04261d3c391826502021f7410b85c1034209aa3ffc2410ff51ff61b2859e8ff704cc13647f980061fde306860a8feb172428885090fe21bc23f9c1e103051fb628485c88fc7019c034826482bf057c3af87e30de21fb428487f182c61d623f7c00305ce182c35186788fdb057c2e4875e82bf057c39147eb89b617023f3c3470402161a0afc74f0bd217bc11f85a30eaa16843ad87e30de2057c3ac85950d6e1d4439c826b03c212dc2c0858709b6142c27e87e70b82171417c85ad078e1c2c08f80db00ee1b541a383dd0ead057e27a843b092e117c2e085c502be16a42d58305041e0b9c05b867f0fd3000c30b86148fcf098438587e58b5a17023f1c5e9033e16843ad85a30eaa17bc11f85570e9e1c8c3ee80b9041d1f863a787dc8fbf07f42c047dd841a09ac136816d0fb702043ecc06303e61f5e31186a50cb91f560b6816b016e1f4e03186250fa3182430380028f9f051409e807685eb0bd400b47cd82da14cc23d47cb81721f26125820e8f8f0cb41ed84248f8b0f341f5841e8f87058405580028f830a441b947bf8f7e1e9c24d87a88f7f128424b87ae8f7b09043ddc1eb04d5) (q (ReplayFast.packedGroup 6 0x198c31a461f8cc6187a173c68f05cd018e347806280071a3c001467d8d1e1a1a307c69d0c1d195635186548c9b1a8c32646398d4618e2319c6a30c6519be351866e8ccf1a9c42b46318d4e199a315c6a70c61188e35286228b731aac2dc46278d5216e2173c67d05cd018e31580628c47188c03146138c4e018a001c6130005183e30780028033006443f4677863a19da08bc073022d0a9640b82a491ef168447b48ed895a20c244dc35d078d22061d588808373141c0dc488f8be6223a439c27510e514ee18e853a86730c5c19c4539863a14e229ec31d0a790ff618d83fc87f30c6c1fc43fb86360fea33ac3250ce92016191889a854309cc150434b863e0d2a1a4c31f06910d3618f834c8187008c06141d383a620122a8c3250aa105de0128176881f0c8c207436784ee0d9a14fc273053d0a8e13982a28aa70c942a944138646104a206c323081910461918410856f09d415b42b384ea0aca2aac3250aa90ad613a82b4918f075c476469386460c7c3494861868601da41fc5a50562121a41cc2b1118d20d631d86298c52018a416c4ad105920562c9846a83bf05d40ef47f78b4e185a349c42f0ed919fe1f485f08c2f0f542df461585020afa305c08f1029180e00181650c061a94324410b8216089605786d0836310141a083a1085906ae06b822a821703a411281ab0e0e1c942d6882106d6042c2c841ab8e421c9c35981b103561334047813b107d06ae11981ab009620d2266c23301fd07fe0ff81f700ed042e05681510006182c351863f0c2a198c33f85ad079e0f7c08582e704aa1334068821a83631c940d887070c2e1ccc2d68821113a0f3c1ef80ad06d616442e08151118a137c222c003088a185433186928c2f1fdc430872d0b5a03a4392872106d220844948617079e0f7c12b80ad06d6014402587370bee16442e0883908aa231426d82a10e5e1cc4425c4a908d9185e2d680f7019e086c2e0818509b606da0d8c6b30e4e08cc0d88141027601dc0c6822d01e606ca262c18f045106c635987270e42185c11984c51096012c0d88835906a08a2425c23301f6212c0d944c5846606ec0228233037606d4454804b031a063c0c9883500ee005c17c80d5017a0d940544225844a08fc07484c512521c1a498c19102b524a641083cf02151fde1ea8820898b073c35987270e42131432dc1fb00ed13161198119023e03ec0d5804b106a08ba085c5ad041e085c10c814f013e042c23ac0d100061fdc31f4225898a24c411286b30e4e16ec23a8143028221442fe44758466089435987270cb611d4471885088eb08fc2dd85fb0e6e169c106820f11ca176405984748cb71acc39385bb0bfa185c42844c5847e1c940cf83cf07be196c2628706921f0d0c217465b87aa21843968225047e1acc39385bb041a083c30b80b310a21cdc2fd85a711ca176423ac3e90cb611d233bc2e70a7219dc35386988cb70eb41a0842e88eb14a40b386b30e4e1c8423a83a3072610bc15a857d0b4a0e542cc848888eb14a40b386b30e4e1c8439582b306a2164421c84750e6212c424544c5898a083230bc23311c5089630b8225082a24dc49842258c2e08fc35987270e5a20843838225024e050408c842510a201dc193873703ba169c2ec85bf09b615642c28732844b08fc396820d02ce185c410870704661acc393872106d2089402880450096196c39988510e6e169c47285d907de16fc298872b09b6139c398872f095a228c494465b847e08340b386b30e4e243c0c1803b01f20d2406a858703ba01da112c23301f608940d94617847e1c940cf83d5079e0f7c10684c5126e1c1a262c5ad042e17040a781c5098a062c17386170cb524de11988610e5a08fc35987270e4224dc1f4812311ca1cdc13088e300ed24de119843108660eb447180f901fe036c1128051036a0be4280834a8d631c3c3584935846624ce0c9822892632084383492f89a2135449785ea82b305642cf492f8b2e08a2492c92500c524b62d185f0925714a4248492991520a84236492780c604dc492c6230d4a190a491c50d08d9243e25b890f0e5d2486294856287330c8c18f843487270e4c2ca83988c971a9c32546298d3a18a248fc20b071124760c6822c9237011407a49198046008442e86ac922f12bc2a28586922b02cc108491386a20dba488c23f0451243e2e2845d11fd243605f83949217126c253875a92130d0c21a4907896e241627e89038892119a480c325063e161a47fc5c311fb16341b748fb86a20e2247cc3310ac923de0ba854f091123d625a846491e7169c2e148f181660e52477c44711b51ac6358807691db135c0ce48eb831e06ca474c18f02b5239e1ab83eb070923962d385da91c701140a080fe91c31a9430180028cd31a8c33448df847e083246ec1bf04191876351861c91b716842a2848691b3143c2e448d78b5a23561ee85c291a719fc17348d189a2161a467c4db0b9d233619982c2919709b4120871e9193139c2e248c780760b52462c44108861fba461c281115d230619882c4917f0aa423e47d783e21f5c03146258c4a018a45ec1eb116922ee21d8478917302fc05448b78482083245ac13304e122ce254846691630cc421246798cf20b9a457c43b08bd22b60f58270915709041354685824e09c233dc6850c230b9c308867a915301440dd48a7852a) (ReplayFast.packedGroup 6 0x19543094a5d838606fc23d4a5b8bea172252cc4b111b5295e2f988278b42209a527c161149d295605587f894a705843fc4a5182c607ca527c0ab0fa1293628785ce8a7f14fc226883e949714fc2268488915307f44544a49888e1434233487b922e291443d407f80fa01fc2b248ef895223ba511ca230b81291e20285f70bd128d651f8a470b8617142d484f71469291e1e583d9144d29162a285a10bd2048c2f54a43816e0aa43fc815108f9290603f807b084524fe25d85868cbb092412581010c46197449f83cb07b2287c46981f3147f16a427285c0927f188c32e85c30b8a16a42d5893f0c1213dc0f94a3d89ce21ba51dc3d90c1124fe276893e94731a241fd4a3787960f6433349598562256251aca31144d28ce1e58a318b56170a517c3d9145b13b42e24a2b8b8617041848a29879619e2513c26b04e227bc12481350c1128961f883eb0c11288e2c5845e944309ec1bc4a1d89be287250fc1e7127e182450ec5a90b81286e148846c943314d42968608942f12742998562942b127415482c29427125429888ba942313242c84a0f84f6117a506c4190ac5282e1988422941307bc1384a018b5e2802503c35107092816126820c92ff13744bf4a0386b60dca500c5b10c1127fe2c7847893fb16c42eb49fb85260dda32cc3370cb127e6275855e93ef16344ec49f58a12172a4f9c44709190e5605983e9072920ae25b882a93e30eac1bb49ef849627b6096826c910b18ec05d44c5840a13120d5c20703550806100888493d7093410749e98cde19e24f3c59d06e921862188437080e21824f2c35706b21fba4f1c3270b0527860cd815a93bf0a44403846893bb10140af49db8a9a17aa4ecc3ef0bad1a061c286810bad275e22f858f06dd131e26385908c1b15942af8337065a18324eac25504a6184a4e9c3d50b8527460828113083d040e122810304d9273e1938436939b0d542c84103820608624e5c53d0ac527260e18676938f10f422f49c58b1e11f234bc5410bd110fe33c843f0ff113e627c82e70d2d270e3d4879d0bee1eb24e0c1510b2119ee33d83e4937f0c5c18d841c937b0c5c18e855c9377111c255846693731bcc30449b78ede18224dac3610b3d26ce225846a9363012c00f49af84aa083a4d6c6990a7926ae3be80150016004c36947418eca1d024b0c9a512c126a64af850f0e65269e288851b13452696284851513471de400a800b0026005a4b0c7a90ee2143c00a800b12c12656288899493431c0428486fc933f1b9428486e0933b097c12e8624933704c421247e18fc21cda4ccc9990f6e17e43d249998bea17cc3d04997862e0c742b149958a2e1ea24c9c27704f2167a4c8c3170636108a4c7c32d07a610724c6c7370be61cca4c5c5170b9d25ee2d9811312f5262608381090bb5261e18e831b0bad26162d983f312f5260e2d982590a6a17624c0c529091124ae0b3892a92ff13a433c497d8a62175a4bdc25b0bb523d614688f492f30a34255846492ef140c2e741a9830a06a23a0c00b0e8125d62af823f0a5217aa4afc72712bd254600589508d030a9c294848686730ce430286808aa313442a849738b6621024b8c5b312d125be1e483d311a525b6123826a92d70a9c15f49698a6217624b3c6130cde0ab24a9c00b12a52596193856492c71bd4380850f12af002c4ab496180261a924afc0150026002c35e495d8b6a085a4acc393072e17844ac495b80c61a7c29c49598b32121a32cc32d0c11062e26580030cb2062a4abc013002a1a724aac4db0ac9254e00a80130e11254600a80130d4d1d0600a8740929f0efc23a494d83d615924a5c46908ce0c3c15049498b42152c243411d823a02840614947846601140d949458f3a05844a1c76b0fa525061a385f7086d24fe0f384df0c1124f61a385f70b111a460b38211016605ee0bd80cc835f08cc0d743f98b4e2394136826b0b8604241d983f901020404348493b8a96113426c49398cc61f4a49bc20f016603322f2c4370bca10ba499c35d08020f1a28ec29d0a3a06ea494c2071266004a1cac393072a169415a487f8892167a43ec87d085d21ce103820505e5215e3a2822a902f00bc04a440386ba037c20147f5887a16423a6c59704551d2e10387f48e93081c1af80bd01ba02a23a3c5c50b820f441f185a90cf1164e102822e891f16741bc448b8916164c247474581c20bca3a1c765031e064c005874180261ab239fc59d040a1cf613983788e7706340c7868700ed1ce600e80528e4323843fc86490cf213cc0b24019874a006208bc06d022d005e36380168ddf1b0439046d38d921bba35ec6b30da51ab635e873e8d571afc35546a98d8a1aa2353c6ad0d4d1a9636186a48d471b2c351469d8d5e1a72347c6b70d1d1ad6190887285f31aec17c46638d72198a13ac02704e9074e01281d2856f0c8415b42b386420aca15ac32105691a1e35d8686855f0c6415742ad86320ab2155c31905550be635a82f8802b005417c400b80160be2009c01305f1005e3a480168e431d0c00b46ef8e96005a369c721002d1aae3a080168d531d1c00b46a78da6005a352c745002d1a8e3a680168d3b1bbc00b468f8e72005a343c73d002d198e39d801685e70bcc00b427584ea005a13bc277002d09ce139801684f309e400b46618cc61982328c6630ca118f6331863c8c6b))) (q (ReplayFast.packedGroup 6 0x2aca51dc323064a28ea4a9c5770ef20c9418f81790afe17cc3c087270d77160c0f088888aef1c9c2bb877d12a61aea52ac2370ba1254e18f8179064a1de42fc858503c2254c13546bb8aee1df439386bb02f21db42e782ef05e20ba411a82390e1e1ffc4a8409b930a091c2d9821904d609b404d8a768d771de435d86f4904709343c046bb82c61aea2bbc7270aee208c3b6495386460c9411f824d0f0217dc2f74823862a208c3c085a7049a22242ed85d910de23cc13684c103860c241d9898901021822411c1790ef20c7c19183250bee16142f781e1159115de39385771045244609a810090471de424984b7096212ec3b887750ea210ec18a8a6d13de208c1e583d9144e234c3338a5d0d121a64080853b026a021423c842305520ff2411c9ef14da10ec18a85c50b862a8c27985ab0c122974513473b850223fa2bbc4150b7605e43bc831f064a174c2fe85770b091aee25b87708aef12dc0fe877110461bd2035c6bb00e601ac39d81b48a4b0e7c0af41798ef21494286877105de2694561857709b605e457687751222125c21d831505de0bc417485c102c216b42d585a912a6117c2e28233060a254452a8678922314343b88aed0eea125c21d84db062a0bbc17882e90b8216b42d585a912a6117c2e283050cf209ec0b087f906da02643b2820f091e24420bcc77902f2059c3bc85250a1a1dc417789a51586136c57583150bee1db42e085c514da16ac1ec88d302c21fa4579c099042124060f4860882f305f40bc89008a4b1bd43bc8af30a4928ee11f85f08a4b1bd417882e90a4a1df439384db14752bde33381e303d2189257ac291059d2bce17782f115dd2bc62e982668aef0bbc178857712c62bbe0b189608aef136c3bc82f105d21df42bb86f50a4a1c9c51dc4b7062a0c7c1928aef03c2078c0f4858710de17142e08a3f0f0216ac2fb876d13de28ea577c8890f022b2418a8323064a17bc2fb8a350ed915de57787790aee06b42868771087611bc26d8af1092e117c13d81d30306032c1bd4af18a1a1d943b8843b09b60c8418f84970932117c3a8827b00760b4a2bbc77d0ef214343b88aef09b615dc39384930876067c3bc831506460c9425d875108be09fc2e0886f14da16ac3c088d30bde198411f820d04da09ac0df808103e52bbe3be87750ef2136c2588aeb143e059c19183250b42237c2f84aed8962287a575c86f0f012ba611b85cc95cb07ac4444ac9847e09aa32dc3d50b89182e05687d08b27238430c41d982e62b2207dc233098a003c0ec85930c16073c07d811f0cb5251e2d3884081f708cc07d48498a0a2b920ecc18f001e00244248233040a014402281d88b27063c0078009109208cc10288eb128e01440ecc01508a2164c0ec811f00ed2b9e28d850700292b9628c801495c7095c1064ae18472262a424c23301b621cc4244adf853a123a0d1c21b0346170256ec0db01f52b6e02581ba95b3176c0e685d695af018c34f4ad5831a06ca569c0db04552b4626a8228921b0d8c4864acf89e62b361ec85c49357142c27e89aa924b249409c4acb8cfe282a564c205089e23a2563c23304552b162a485809303059c4c04ac38a2614044d54ac181b603f255fc0db078d29862cc84648a3b0a6428e41d5801a07524f0c45113c1287e19083250915149e1ea88f28a3f147c1768526932f07bc50f460d932e1832512c99114c1147600e851c94330c7450c4659862e1962430c31b14490e661cc886090fb0e8443e4a49895229224acc5a112b12af63bf860891871b5c30448a98a2622a239fc2070e7d126624c88c2951712e45454a478b46291a459c4471165278610289e092f3111c4bc48f58a1623d245cc3631171258e4d28962822f019c08b49a78752215a29fc4af0a7d212e284884a934b141c4d349a18a0626924cac99513412526226894892af1bd44ab49538e1e254a39cc3110e711ad601386b4856f009c15b42b5804e0ad255dc23301fe03e402580d70d4511162de859102a223142618444902b171447f84db04f6205255cc26b04e2090c09a8612955f1e040058aae956f064c1174ab5826622c2465c13311952ace0fe8582893b0cc424e82be95630cc415f4aaf8f02005400986a290af16541ba41d581c2081c008800705ee215c0ea822e93ff127415489fe955b020c040856093ff27fc1c44a0f89b6283a555c4b908c927ce25689f2955313bc3d542b3804e0aca553c2370b9d2a96227817309112a8e199813508492a861998422917f126421d88be953f29b45154a9d86660b1254dc27f0fdd2a661f788410b1a0e1254bc5a70bad133e2958189099d2a5602080f4952717ac2f4812308192a3e14e8a8e95230f742e24a8f91222a362cc8378951700d414a82d2951305743fc4537849e14dc2ec4a8789b621ba542c5290ac12a0e294848a95031ca40f586f694ff1cc40f586fe94fb0ac416a497184ae25c20eac1d5033929ee2a485ea94f3267431283f30bb529de09a8269042e053c0de87d294eb0eac1bd4a738b4e23524a8c6d912a129c612685da83b307540ec815a936b168c4da4a6f802a004c00582f90412264a536c5a909c61702535c331083910fe21e843e94630584055872087a30f445184a69879a0fb420e4a6791c219941424a658a8a17c2531c4bb100529860e08425083e021408a861294bf) (q (ReplayFast.packedGroup 6 0x11c07f402d805a050406647cf8be61f3a58cc327057d15fe284857e962f0a741bb4345868a245a58ac4ab05620a3416a4b13881217c2588c29d08d52c3e25684688fbf12c43ef4959881217a22bfc4470952212c41f857f0b0220a4049834885d312b41d282b10076228c4ac82d502e602fc1744b0d873e2112191c24906452c2e0a080769613002c00980150d492c1e0c9893a960b08d42e54b0380061a7a580c6fb0a0e24a257fc54f0d69055e0ab84d895fb15fc04985808f9f23bc284884b05660b1c3e74afb8a2e11aa43fc87f10a1272626089c89507059c1538a8295f317d42f446b589221ad42444af5894e0afa576c54b089a12420cec51b03392bae281846a95cf17cc2e64ac994fa1ea4252875c95170c1415f4a7d894e12843ac4a6f84f6225a523c85108d128ee11b822a93530e8421a492d8016004c00a86aa9253004c00580150ddd22be45180250956111c1b188a704ed21ee00980150d51214614e829705f22126009801504e520ce009801500161aa2411c5150b91205614b851908d9202e2a28a468f9f1514257857e8f030a4c1bd477d8e6613fc4d447758be61fb23b8c54900ed1db613d82c48ed3136c2e447658a8a12223a8c23910151c9e1f48a0a8e1f081c37746f5884a0ecc1fe431586b60c52035c06b15cd1b66035884881f701ac07d469380d629ba343c06b10f508060358200801701ac005401380d6004a2eac06b12510056035801489d701ac42841ff80d607fa110c06b04410f36035883280ef01ac03b432580d61f3a191c1e704d500d601a828f14f90c8614c837a863f09ec1bd4315873a1f02178c361157d0ba614a827282f32654381850d0f6903be148837a80eb107c17f842280e712c42ff406b80d601cc1748ac90e1e1c9c03a877d02f203bc2e78237046a1b6437a81eb04e2049c09983ab0d250ba60bc849b09421dd444a877081df136c18f876d00e60ae4564870f01de01ac1b4872702f221dc190855f0aca073419682e90ee20eac51d42e989b61c9c11f817900ea1df42ab831505e20c8c174832508a6148411a85cd0bfe17c42d0824b0eea189421d8631050a117a190c727047e01d43be81790aae0c8c19281eb0dea08d42e685ff0be216541d58374863f01cc077806b0e4e01d43be831f06460e9c3b2407395921c3c39380ef00ea1df403581790ea2129c0398771064217342e7898b09b61bd40f5856506621a1c3b6432182f201d43be8237046a1b6437a81eb04e222d4093876d07521a4a039cac90e1e01d43be817900e6136c27586f505df08d42e7407380e60bbc36c832102c61bd2177c75101de01d43be872702f20c7c19185d5079a10bc21681270bea09c43c085cf03d6091c37a82350e1d01ce229875101de08fc035872700ea1df40bc855705de01cc178831f06460ba429083210db217541e6842d06ea171c2fa859d06be1e04072824704561c3a1e6c72702f21d4425380ef047e0c541918325079917563938179094e03bc11f806b062a0c8c19283a9079b1db40998877116a0cc43e388b11416079c2ae83cd022a175430487810a5617c42d08774864303bc11f872700ea1df4191832504720c8412687810bea17ba190c06b00ea1df43a880ef047e05e42ab8323064a1db42e685ff064217c43b485950b420de43ba827b093b0aa424e4765885a1a1e2fa882280d71c9c0bc80750efa1d9403586870f761bd411c80af0db11a1e03a877d04821c3c05782370db101ae393806b0ed203bc11f882306430c8c192892c81df05e440a872680d701d43b28ac90e1e1c9c0bc877d06a22a2c05786d906420dbc3dd86f513161dc425080750efa262c3b8826b04da078409380ef01fe012c343806b03b2136c4578774864302bc36c872702f209ac0f586f50e4e01d43be832113161dc2190c20f017202cc13d817906420c5418f82810ea200ec169885d09661db43ba87d5026a07bc1374a8b8eca2b24387823f00ea02bc36c81ab015a1c9c0bc877d062a0c8c1928aeb0f0217bc2f885f50b420924125876d0eea126c504862515161f42504c13514112a2e190831f0296053422181610d0e11f43b882a915161d42575c24d0e4d053e0a7821495931c9c0bc8241102b09ac0f781e71029266e19b899a95671fa43394a3b86420c7c25c8af480eb01d43934a1f8b8213b44d3c21904d6040c2e183b9132d25a603d82c4888b0aa41c2407580ea1e0412680750f02169c0bc89690eea21bc10684e702ce1dc42568a1e81df049c17782f105d203bc4a880d7046603e203ac179088a079c0f781e1062a20541258a3b0cba189430985a10b461db43ba8769093601d4108814d0fa202b44d3876480eb1dd403a820b0132290c3e887510296058401d817710121dc240ac31504da083c1068099020a1f4e0a687d2888b05e42dd8557062a0c8c192826b04e208fc124824b147617bc2d085a30c021dd43b4841509362acc0418565134e13b427387650ee202b41a88815079e1112559c179143a0c5408086290c8e04e41e880ef145a234a53bc04b01f928d6276895387c617123bcc04b01fd1aee2c6897c8aef08e42e74179864a0c7c0bc87790aee15fc4a985f70e4e1e04192831f02f21aec3bc495392a61df4192831f02f21de42bb858314ee1c9c37a876d03c20c5451a4a778ef215dc0bc831f064a) (ReplayFast.packedGroup 6 0x1b2413380b3005907ce0578b5d03e6032433841f3875e0ae40f98b4c8ce32cac29a809b0ef2099a04dc527013514d612685270ef62e6c381409b8ef6026c38e4267815203ec29386d282d3036c53b407380e605a4394853507de09343b1820f0cee026c05980b9026a04cc38886db140a2a642ee823708ee072c4ad87bb0dee099c33845358f0609343b1809b0e2227ac3fd80b30db608dc05486710dee026429a467181f61ab4002802d8062012c01680cd024e04ec137807703c22b520b4c1690e4a214c05786d1015a08e411b86ed0e0e057412b885f12e619c2429c16910a62c9c376485396922dd241ac497117505a60b483d3049a09b40968135082e29c4502886d0bba20360e58a0082d305a41f9c24d07e6083229ac26b13de07a40f1883501750fce126886d07de19dc0f987cb165e177409a82a9039614d44ad4169849a21b450289eb015a274405d86710c7605a4314813504de0896042842483e709341f789e9165e177423b820c80e701cc0f987290ec6093404d87110ff608d436d80fb04ce0fcc35641f380e607cc11283af0e5600ec0578b2f0da2214c11c82570e0e03ec13386bd009629dc00f81b901b60a3c4af42258e4a067c1be83a50e46089439784a5050202bc0b086d1047202b400187d10ce2195c107885f042209744ce870702de0ccc43380fb04ce126416284770d7a136c03e804b0ac620340dd46718fd2183c3e8863b0176017402b89d114f216bc4b7422595c208920f9c1f3075e01cc126886d057219c433b89e90f9604d43ea467180762d045b280fb04ce1aac025801f03720a3c49680c916f907ce1d2837d049a01cc057886d03e61b5404d82390ce107ce50289eb033e02b40a6824d10da07cc00184a50c9e0592436c31d06361772338c6d50e1603ec133868f07e703243bc41f3849a19c402e805707e604b44e88a71141609bc2d781f30cc225ba338c0bb0c6e18ec31c87d10ce205a40b582af0c2621b4466407380e61ca437b824d13d61fec04c87f382ba18ba039c0730fe6292c1d7872b169e2dd2429c3ef041a1774541847710a52d3e1f78869017202bc3688b2f0e4a12e4541825704ba1c1c5c08b4e95070fbc10685dd150611dc3984a4b96ea292c12b8707015e2dfc3684a4b841e292c5bac1630e5d292e1be80af0da202b40ae860f0c7602ec4c289d117021c1a3f9ca4b075e00ec12687f309762e6c3dd877694970df4126826d025a02b44f580bb02ba1f4431b48cf8f761eba3f9c24d140a09ac0b387f280e71bb41268a0516ea0e9437886ed049a28145ba8167015e1b34379809b0dd608dc5d086fd119e292c37f82eb05ee0d8455f85cf0b9a0e3429080730ad2122a5d0c6ed015e1b34379809b16fe1baa5bac3af0df20ae41f78b2f16ea27a2525c167119e1bfc2d28a4b0bfe1732525ca4d0962292c4ab4b7d846e2df2467c8cf09312e7e03b8b9d83ea2b525cdcb3104d6078c0f4862502ba182a5ccc4ff125129ae1f78a6a872b0e542ed4b9781f608cc2ce835d06be09dc11483210326002a5cac2350b3a0d741af8b890326173c28d8950971308a45c4822e9727113c102859e8cef0fbc1268a710b1a16bc2d8820d0f960e142ee8423039611dc197c6590a7219dc350832f02012e46107839511c92d462d3824d11e62d44538497d8a6225f24c7ca191402176229ac5dd0bb614d44c78a00971f0d441aa80ba971b164c0154b8b8472204a5c4c11f01c92e1e06083928ffb081c3fe4a83841a2cbc54185dc84cf08dc10380d7035608bc0c6826701f12ade10380d7156e004a5c2c23713152e061ea8b8091e3165c2ce88f1041d24ae106892b0bb92dbe0e5820c806700cc5b74911825a24425c1c01d05452e0639a8b7f846e2d225a7c41f169e1072054c207017e02a2559cab30559099e08c826696fb036c07c4b7b810624925bcc51716092d7e0408b5e93d32cbc4208319055a16bc2d889e90cda0f4c333495b94e217742d7831d12b52dde37e82810de12dd623b85dc81530d8c0544b73829a18ba51bca370c492dc623b856296df0a544d8497d88f6162c4be46bb8d760e1a5b6c5290d692d365a98782965b2cb45a64b6b80762da614884b905a92d9e154875296cb1d9c04d8712830b06140ad4b2584722c942bb4b2182220e1a1e2c7350b4e1bb451f8b2110dd0d9e1e28366969703545a54b6380ea1f1430442cf852212d41674b6187de0e1a5afc08508452d76293873496b70d6404c838896b3053423e4b5784da09ac04081e312492d560a6894285830aa4160473d84ee1cf25a9c5270f312c2e09d8b0a96a3105c136498995b2107c20e8989169f020c4934b4d8db629cc3c64b4b827603d25a4c5cf0b9a14242ff4b4787e20e2a5a2c07b12492d0e15486d496831b740578782964b2c942e64b3f83d209c248dc00d01ae246c03b4b3d84da04cc59586da967708e42e64aa182622a8259cc5cd01f217fc2e780db0aae1df259bc129025e184a59ac23513152cce20f80750792199a598c25113d92cbe1f78a0692cf0c644b349e987de210454c8913083a16bc2d882ad05fa27a2596c0af1657149c3734b27964e1732590c4ef16412ca602586ac964f173c592c5110bfd2c8e02680fe96432b6433b85d6963f0d7455f429b8536007a58ec61d005502a606b80a896370b04433802a808f)))) (q (q (ReplayFast.packedGroup 6 0x2a6611b8adc8ba308d42e849fb875627ea541c233156d29e62d18b1292b3168c4ac4a778b422bb20bcc45302f129c62888ac2935714244d549eb86222e0a417c447105d2676370898b0d9926060f787db825e09c21fbc3f7049a1dec338c9eb07f3260413643f7933a1ddc12685a70bb2214c20a83f704d6070c1fc43f791e60f3c1ef85a711ca1764135826d07ee070c33887da933b09344ce4a4f816623ea4cec5a70bb226742e049b181f626c2525c46712961464282800a93f3144458249e989b612624ecc51512ad27160848924936303e407f80d70096005a4cec55b04d5054e0a9816e931303e402283cc93030414133497381f6005a4b6c1eb13f125a6041813892130eb4484495b80fa0b0a4a3c351088924ae1e785c292030d0c03b48cd83c619c245dcae313021762429c5d30059211600e82a0901b14342c4480581b621cc11547dd88ba0c1c27c41c9839211ea3e9c51b12bd1b0629485828cef14542e74671947e2402320c669050917462838193036910461e9832d08490fce28d85ce813727bc57b8a26805b104401687370f4a026c3dc83f30ba20f741ec83cb0dd21dfc4f7826704920904340871f04661c122e8c3f30f4a1dfc4f788210b861714133871f0b5216ac12485d10e0a08cc33843f386d21e9432087ad07e60f741ec83cb0dd21dfc4f7816314da05841338705144e199c31782490482078432e89970ca61a2404b809d01321c7c5af87b7042203ec1fe816702de1a8c1c480310552060c25d876087e719043d687a50efe27bc2e185c514da099c2d584f307e519063d2877f0cee0f741ec83cb0dd227bc133823f0492090438f86810c821c12340c9ef147e240451346778efe27bc41085c30b8a1c7c2d485ab0ba21c14133823f04921904338c6e9026602ac01f82708c8303ec0d586a30c4300c414e89b084cf083c04c82668ba3069c27b8a26882300b43d2809b0f1e1cdc3dc83d50efe02b44e988ff13de17142d485ab060e099c1f9c667144e092413482250c49026e016873701361ba420882410e3e092412587a50efe02ac18183f30e0910463fd87a4813700b404d878f0e6e1744120871f046e17342e785ff0a1e13fc557881116fa036c44d839f027610422e8c77f0c4221142e846218efe0e7c2e8c79b041e1f2c05b8266813700b439b87a50efe02bc37489ef015a099c11f824904821c7c11b81ab06061c1407d809b0d4514d601d828f003d0c0e0ae87d10c4a04d459f426784d609b41068081037e1f4a04dc04b037205a455788a90a3617fc2e8402d813600b418187a30e5a099c29a879f0b4e0934360820f11ca02cc320879106fe164421c88570c4119061ad8825172114d63b585a7049a14d410788e50a6e0dfc1fc4621849a28142ec816716d914d612685910fba28121e2c26b04da0c8c040812900e50ebe0b98182871705cc13a4303805a1cb404d83030e2a16cc133838b005a1cb404d824d0ed603a44228b250f221bec53883f716ad0c0e016872d0136099c181838b8dbe09341078a0504d609b404c814d037e04a40408942860708dc2e688110b9e17fc2878b9884cf09341cf8791041e281405b80b904d609b40df808116a907ce0f5896c834b1124575409b805a1cb43c2824d0ed6083c502826b04da06fc0408105015e2492016c09b005a069439a85a70d661c940f9838b07de29cc3688947131208fc12b83d907961c1c1bd826705220a4c39780f101f608cc0d5827284cf1cd44a382570e0e097c11f85a707de2b644ec8a730da21c8c1818731078a07641198266871707cc422872a83e71cd42d386b30e4a0e7c1d58a730e561c8c36883ef1312251c54b8ad907b20f2c11f825704be0c0c38383c501f608cc0f9837904cf1c9413d82670e5e12941d7832f0c1225a42114267853a06ac35e41f386be0dc413b80311361069604d81a50e560fbc01681f30716095c38382670e4614d41a783748a6b00ec1c282a716d21cbc0b186ed07e708d4593426781360e2c12e825f005a069439581f307de1c941338303024e1cc4505807508461ccc199883d06ea12c4500834f0b2a1a021c5c09b034a1cac1f78725041a083c42085dd02ce02e42c685af0b6214a40e58385054e11dc398832f0916108c259812704ce1c8a0f9c1f3034a00b41d582b301361c8c39583ef0d661c941338127141601d42118733064e0ccc1bc827b0716095c12f825d06061c1c0808a010e621a844ec84b10a7214a41d784bf09161cbc427885102e605d414e85830e8a20141e343af894a21aa1c5c3ef041a083c42085dd01722032133c09b034a1cac1f78725005a0da4133825704be0974383838b0da22a84055862500e61f44397815d169208d4376438b846e2ce2181c49f05520e2c1c2820b1389099e1f7820d041e17740a680b70172072c31787d1154218920f9c1a5005a0eac159809b0e461cac1f7872506d216641a7859506e20e141c382a9016e02e4398892b04ba2c3c39781610c5e2a8403941a5961a00b2078c1630dd9034e2838235032606e40da81fb00a5026e0168369049a28144f587fb01322dca039ca4f0c4900fe21280850c52188c320862101a603c418181a5007d00b6039802d0e522d443c6402d805a01cc5ae8b2d0a6a08cc04d402d80e62d740f9802d07e62d4a016c535049a2cf4293809b13d6) (q (ReplayFast.packedGroup 6 0x2d2c0ff81bb0a26140441947dd93de155c3b980af0dc602b4133824906061bfc5d387b113a60f5449585a911fe1f742e2461f8c3e1a825fcc5f30b912fde25a885a8b7f16ac1e585be8c5b16cc3164bf586820e9c1674bf38b4617aa5f8c24117df27bc13348598a1a2cbc06388590d51297e3b981038b5a0904455826d041a085c08181bf0102297c0a94bed8206099a5f5c24d0ab52fa643687b297cf136c235487b8b860c245c0836b17a9128e1488a7480d71ebc39885cf09461d6c1d58781018e1aa41d5881106f601ac148883b8dfe12f60b187a68947136c2538331129a1bfc283851b094621ec15c85570016225c40889eb0036173c1d485210f3e12f4198883b03c206cc0e9818290f725dc14e88970015128e251897710f620444c583a90f3e0cc453f883a89470ae436287a70546128c1bd889706f20ea41af82770f3e173c592833109b629fc2b2483b8b9e136c253856486e70dcc4d981a506ba20ea5dac3690ee61b14371841b0f62225c11b897706f219dc00585950e7e264a20dc4ef143a17042e285650b56106c5da4be582ba1f4413582710646041c3124be389fa142c0054b4d8b862d342e04a1f8b5a287a5f0c7730ce12f7627384a308bd2f562618590970302b45c04bab8b5a208453685c1061219ec22a8a31876a164227ac5c509ea170c2d483d114612d9651f8b65125619e2445c3610722222c204802c961f0d8c05f839695c71644501c35906ae279454d8b0e934b136c23345d981b603f4422804b10e502ee108820d022202ea12cc2590bb1219612c82570bb3217c57188650bb202640a6818a8fb70c8c51a87db04962f523edca1d07a228d430489970fb52126149828b10910e2e3e1822c83b72f840ed83a7107a0dd42ca835f06f60a44149828b0b3a2f742fa85c909a20e2c2f584d5074e0dec148881117560a4c13d837506be167441e89a48717124c3df8949071612224d2c23f09b6269437e89610f761cba4d2c45f02c610ec34e89a50dfd076e1d3837b05160dd42ce8bdd05260a441af883d17c21eb43518a0302c61c140c8893109b2076c0b9855294070e9c41e83750b3a0dec13d829105162f745f087b705260d7c35184db09aa1eb44d28be30f6520ee28a8bde88270e9c414883b06760dcc501841297c710ec24a845e975717d45d5850717bd1f4e3e986ec97c30e9c2fc85c911b213fc4088bdf85f20054005801304e609dc1b94bdd90220dd42ca8992872b095c1ca49c98b5a16423e9c5070fa50e361c682b28ab7169c47285d904d621bc2ad89c8882710b408d8412967f041c5a2425b8b82170c1848b3f09f10616106821702ce0612087c25b0432043c2ed4bdb8abe15942998ac297b3069c2b14bd7947e17141ec8678967b14ac59e4bd587a209ac1368129132d2be62008af8951b2a34235425984b2085c0e385d897a712c43b2c5a10ec92f4617582f70a412ace1a88869070a02dc5594bcf870e0e1405c89668baf175c2ee81c1140129865308378901b12dc4064aff82ea2bfa214c5f1085217aa4d3ca6d147e1bf20dec5ad134d06862d685c1042e040c13581bd03421f625e6c113041d2f2e154849f08f9263e1958335131d29962d1838d14ca0ad256bc31d15ae14ea5e4c24903c609aa5e3c50b0b112f1611f87ba978708d42e648e98b3a16644744bc18466012c5ce800505322ec424780ff022e01da5dfc3e916bd1476119804b003e14740c981b2920714144814bbd87ba22c25ddc28d13252ee61ee8424976f12ec1488922968321445a04bb585fe19ea554c14d0c0527761cd89dc92db07ac4b68aa90abd2ece2008abe934b05cc0ad408781fa021c07c4963934a258c27f8700902717cc4094bb1805e007a209c3c108252ebe0df826a94f701dc2758a7a911f12ec447490f8742243a192c5490ad60c9421949619342258427f87a88233046413241b18bee06c24d4c5f7068210144d44bad82260fea4f4c9e90f252eae28d85c89753126c23d4ba78be62e2a5d2c3190636281a5d1c1b900152e86120871497370cdc2124b998ac6108c294867e972302cc434499385f2004c4c94b8388120bc25bdc31b16f52e0649587ee96ff1d9c3044b7b86322dce503876696db17dc2f685eb080e1dc23e1c3c30f852da62b7860096cb0f7c5b1c4f70b892d7627985c496ab0f7c14188fe945b0f7c516492b8b5624aa5a9c9870b4e1dea0c3c18710c926260b8815a908b262407e431186222112338c24d0ce12d464c080729557136c5554a838dfe03ec54186a8969f081c13a49c990de23cc18483b313912d361e58b4989ee13944694b418a16119259fc4c1167b110423c43958b660e5442f4b3987660d5c1c24b3381860332597c29d06f52cb601581610b252cae1ba8b2786f60d744284b2580d6173a589c49f092e1d62587c4f308bd0d9e06b86a8814f029c1b34993801600544c9486d849a21b43384b059586159257bc105041d2bb626d81a8905f12b44174aeb8d8a238c03b4add846e08d436649c584da09ac04089c4834716b40d144cf89c2133a41cc4b3107100fe0e0803e95b326445b1498f90da263a197c31d065d2b564c88b32936308cc4d84ac3862e2dea069c2ed01a5246e119891a957703ec55d44cf8b6a133a0b4c23302d120e61d28838806b12cc01a4909828e242255bc23907e5) (ReplayFast.packedGroup 6 0x98c40f8b6c864b01ac3cf85f70d8a13f42858833176610042ca83250bd10cfe2fb8201127a1dc42c040a180d61e7c01b814302c61bfc40284cc80ab1ebc05086ff178a21b402a87b285e302b45fe40558f5e01ac07787b1006e03a405086ff14fe0c8448587bf09260cfc01d806b0f3e0eb40a1885d06ce0bc415b811d01860b5c16a806706760152178c06b0f3e050c20282f110660cec146887c86cf01ac3cf83ad0152028c15b8bb305ae0cec419433f8f5e01ac07787b1006e03a405086ff14fe0c84485803b0f3e0eb424986c5067e035c054820710ba0adc11880bd05ae0664480433f85da1ebc03580ef0f6200dc07480a10dfe29fc190890b00761e7c1d687bf0926050c42e833f00ce035406082b705aa015614a805501ed0cfe3d7806b01de1ec401b80e901421bfc53f8321121600ec3cf81430d8a217406185a3080a17c42a6890f00ed0c8627787bb04a309c42af8565020e073456140a1806e01ac3cf814306cd00de0778037047a1b8c0508a6900d61e7c1d482510f4e12dc42c425181de1ec43b981f394da0f4405584f502c20f8c3f740a183e61eba01bc6e314d200dc37f84bd0dc600dc37f8321014201ac3cf83a90d8a144c0638205089608a411581950f8608842188251085d0c8607787b10ee6100a128c57d0af6119a050c6c5047e0e2c3d984eb00d61e7c0a3823f0752250446740378dc603bc3d8806b0f3e1b141288037047e29a41d4841309d6051c19f85e4806f29a4035879f0d8a0ea426283210d521d24103822904560634050822100ee00dc066451380d61e7c1d48b2f018e1aa2128c6e304a22fa4035879f01de1ec43b985f708071f6c3d7438b81de156c3d842518dc601ac3cf8a6907520944201875b0a260e2a3adc06b0f3e0ea43ad8513828e10da201c2510dc629a4035879f03e61ebc07787b10d8a0d1c289838b80d61e7c362838b08060f0c48e8076871720cc2ea8193071509463718a6900d61e7c1d481f30f5e0944218806b0f3e0ea43628221031a279c114425180d61e7c1d482510eb703bc3d886c50a2708fc27584138ab61eca128c14710f107ce07785130f6103be0f980ef0dfe08d4035879f0ee617342fa86710f6503be25e878900d61e7c1d480ef00d61e7c3c483a9018e2cbc354814b082617e43d781eb0bea1ecc0f987730eb6242c13887bb049e094440e8ac3168a1db45da481d81561fe459b44138f1201ac3cf83a903e61dcc57485c90dc6136c43287b314b61ebc40e87a7139e01ac3cf85c90a060ea420987c106ba20ca40ec7bb049e207252dc06b0f3e17241d488d909fe204441948658f1201ac3cf85c909b60ea42e981db139e1ebc42b8864939f01ac3cf88ad1216049c4e7894c90cb01ac3cf86c511b213fc52d88328f1301ac3cf878910da1ecc2fa81f3015e2ba437141f38e3221940f985c90f7a2a4c3d741f38e322194035879f0bea17e43d981f30f5d2a4e28484bc94b7100457c85490ad60884219486590ca1ecc035879f0bea1bfc3b98a930f5e296c28b87a70b9a08e412083c50dc5296e43287b300d6296c3cf4a9390ca1ecc035879f0bea1bfc28885c894d707dc5624865848e09662d98258903b09445a847958b662192289c7730fb61b8a08bc07b058501ae08b87b10f2a1b8c40e87a702c61bfc11c8b9f0f12045c3d8851300d5045e5cf87890a261ebc40e87bf0f2a1b8c3d384e702c61bfc437889d0f66162c2d6845f0e3209ec1198367100a123c08b8b9d15d51e563ca8a69815e1e2251bca530c251e565868795146e0eac549875a8baf0cc45348a6b07de0f6c2118aa1025628642eb856295271dcc28987af103a1e9c3988a83826622d45048a0b03ce0fc40394a378a261ebc40e87bf0f4e1dcc1bd827b0e6204cc05587c70f8a294c21f897f08bd287e2738a90935b16fc50e886f0b8a0f6433389ac903b30043d88b9f0f12144c3d787730d8a1cc440e829d05220a5c3ad8bff033e282450e8a1f047e28dc38c873f15261b8c1198ad315052a4e0998bbc946f09141218a371041287e28987af0e622e7c3c4881d05222ffc60087b10ee61fec1368a1f0dc6049c38c836784660d9a40ecb9f0f12300428984150c021ebc1bc85990b2a0d741ad881d0eb6242c198802d152614a45f3855c903b12e440e4c01973e1e24600837b06f2166457d83ab17fd30063988b9f0f12144c3d7877304f60a443ad890b06620b145ff8b3515c21c6437187fb048a090c5048b1d0c252ffe28987af0e62242c3ad8331082a1dcc37f8a7f0f7625344568563039a1384488802d0d42174c29e4b6b87562daa5cfc5130f5e02bc37184150ee61b14398802d17fe02b44f7832306062fc437f871911c620145a58b9e97ff1cc405786e3015a144c3d7877313de0c8c1818bf10dfe08cc38c4bfd95122d925f0ca530cf10d9e07d80f90ef20d9a4efc0d5147520ee1d589de8a271cc45f087b30a2617cc5fe86e316761fb441d4bfd8a2617cc4f787730ff60924120871917861bfc5fdc0ab0605144e4f787730f62297c28986e3116a04cc3fd87dd87ba02ac1e8803e8a27297c38c87dd0f1227bc2898bc9097a1dcc0ae84b7120a2a3c181809701321aa4108844b02de11a4233865510a2136c1d88bd68a271bfc28988058dfe08cc362804b008a014454184eb1009144e11986c51582))) (q (q (ReplayFast.packedGroup 6 0x258c0b18960800b00142ec46e3800a2122365c00516150e5600283948d93001453d46c7800a2112362c005172d0ba600282e889eb001427a4399800a0e62100c00504011b0e00287448d7f001443946b9800a1cfa139c00504e509e6002827885e7001417946b7800a206217ac00505e909de002827689d7001427541ff800a07fa33ac0050ce908860028220879b00141e64077800a01da1dcc74701562a22189c7a90f1609ec1448897034a0bec4d141a38b5a170441081a307722d2214cc29906251ad635686b3800a1cf201bca59006d1ac657f80368d5f2f4c01b45518eca00da237c46f0aa11aa645d80368d0f223401b4671954a00da2f2c82f006d0ebe1d780368b4b2e4c01b42e985d200da2d0cb15006d15b62b680368aff15fc01b457d960e00da1a2c345006d15ee3ef80368aab22bc01b455394ee00da2a7c7cf006d152e40580368a8f20b401b4545907200da29fc6b5006d00d601a803683b3076401b451393e600da285ca49006d13d6343803689af20fc01b44cd904e00da25ec831006d12ce29f8036896322cc01b44af94ae00da256c84b006d12ae5228036895323bc01b449192f200da246c9bb006d122e49d80368913252401b41df83be00da243c8f7006d121647680368907245c01b447f91b600da227c8a5006d113644a8036888f228c01b4429904a00da0bac175006d05ce0b9803685630ac401b44138a8e00da201c483006d0e4e2a780368717152c01b4367889e00da19fc5a1006d0c962d2803685f312c401b42b7895a00da15ac4b3006d099e2558036846312bc01b41d388de074a0bbc46f02ed05262488036820b122c01b40e5891200da037c48d006d01b6243803680d711bc3df40658a8a00da028c46f0aa500fe2428036804f113401b4025888e00da011c46f056d00862378554801f11bc15a400d895200da002c6b9001e0014006803f020a1acc01080230ce21a8c012802702921abc037806d00ca1ae436482f100d5009e11980e4804b00fc0a1802080471acc35c80230ce21b2a011c03f004e008c01286bf080a0e8c1c94025804e009453b80370ba612fc02841498bea2ba2028c021007e01bc036806500a20524035c06b1001052601080e90d6600fc20a86b912321adc4a382a9093e04241338249167e2b0c1614051804203a4359803f0d72003c002800d04da09c4124824b00d61ab448c86b70552127c47d820b148611fc34d861303de14ea010c6b3007e01bc036806500421ae40078005004600343538671015e1a8c40083a9019a049c136823f00a2215c214405180ca001402882ed00a61acc006800f0d4e0084011803f00de01b4057880107520334093827103c21ae433886a309ae13442a081b70291014601f81050d660014006800f0d4e1ae433886a300ca01bc03680af10020ea40108023019a049c136823f00a20be4499837b06ea21442ce85950d8608c421481f3118e08d436442f993ce08aa0cec3350ac501ae1d4806a820b1acc0078005001a1c2435c82410137099c107810504d901ae010802310850146036800d013500fe007800d000a00fc35680af001e001400686ef007e1ab402886c907aa1ae435e806b0492092c0ce89d3125617142d48307144e18241348224833b003c002800d033a1bba035c00f000a003403586ee833b00fc35683d511fd01ae007800d000a1af435c8bee80a3003c002800d0d4e01ac064800f000a003437786bd007e1ab435c80510d5e02b44f7826704920c0a028c00f000a0034377806f00da019411c80ff00a206743588b7d05f2141c177419d801e003400286bd0d722fc2072c0ff01f2014406d82f8807f01ac1cf86bf07561adc0078005001a1bbc037806d00ca009c01286b90d7a00b43e580e504ce2fc412486b1033a1b2401f86a704661abc0b183030d862d6c15486c50b4227ca01fc6b917e21f2c1338133116a1f141ee803e833b01b4032806f0d722fc435882670492003c002800d046a08dc3578bfb0d4d03960078005001a1bbc035839f0d7e1af43e583ab0d6e0da435c819d0d92099c12480e504e222d409a86250c2618ac32a80b1000202645ad82bd84220aa40b740e5804a008435c81e10cba060c0f7833300fa124c36382c3096203920cec02d001e003400286bd00d60eac35b86ef0b9e2b9c26d86c70662129c4a6869d1316141c28d82f90546225a01fc0ab007d03be250856281cb0aa401b409b90220392035c02100460334007800d000a01ac35686ef004e008435c8023024e03bc056841f084a0fa419383930d7e1af4016835112260fac13d82fd05a21adc14088b1057a0aec36186c7096e23bc49180370d5e231423c8a11013503be093800f001a001403586ad0dde0f5c1ea86a70d921af401680ef0eea2b840a4c6c7115a1aba077c00f001a001435686c3015a003c002800d02c6058413689ef0d3a092449c8ba714121b1a035c02d0042008c066806d00ca05240108023019a049c077800f000a0034377806f00da019401286b90d7a09c45f8826d03c21ac411f818306ea16742ca806b0bda2da42f840ef961a01b4408840c814302641c3406b80de003c11b85cf04522b4c568819d05f100be0178182806f1cc407787b1006e297c38c40558b5a17040b0887a806f2fa402a806b0f3e00dc36280a10f4e12dc192833f00ce) (ReplayFast.packedGroup 6 0x141c2be4329884a107c04288608583036c56341f58d8a0dd20f9c32907b210920dac1fd11522b6c2808aae835f095c354418591e60f2c1ec8b31119904be5f084f88197095c0c240c5867e17b203dc1fb03ea01da008c72d025e01ec2dd873f002203140658233035e00c4025851d16962e740fd8076835f04bc11980fb0c861bbc06b8087079a03e2065c07b00221e843b587db0dbd03163c2802d00f600443d0873f0ed602b450e892b145a19e43268a53018a136c065807b00221e84056876b143a24ac516867914a61e7431c86690b86162c3f7814d0176244c13d828717961212065c12f00f6067c2de836b13820592062c785025e01ec40786df01f608cc47184eb03561bbc0258779173a1b2a008c12f03fa1cfc01681f3096e248c286801101961e140628295015e1b7c07d80290ddd0316062812e819704bc25180c58ee6142a014c233035e13ac0d54011825e07cc25b89230e7e1dac0088bb7052a1e1404d80af047e1b7c07d823303561bba008c029025e07cc28684b7124607f439f8757018a004428581d302ee06d40db806904661ce2062c12f03e600a425b892304f6143401681fd0e7e1dac04d8249049603140e980650952160c1538b18818b04bc0da81b70466007436f87390dde02ac03c814b128500a609781f3096e143440f892304f600b40fe873f0ee2060c01480310076032c062800f05820e5c58788e904ed0b063ab849f05821e420f9c76b03e608fc04d41f38f3a01ec09781fd0e7e1dac3cf81f30dbe03ec11981ab0dde00c40258adb03062d2c5ce857900ee1b2c40b479f8f3a01ec39f802d0ba6155c0b3879f0df605d43d247a782c229b40f9862f0b8a0f7c5c047a580f604bc3b581f30dbe08cc36581ab0ef21bba3cfc49708760584106821108f629b41248099160614ea02ac05517551bee1b381730d5d190625085c10b16117c2e28a350e8e0f8432045618972229a1fcc45f087210ec01b432187c62d8a16fc289163504be37d83f9064204bc2b0879f0f0a12dc229855700f62c343c8802316d61d5c24f82a902ba2d6c54487d10c5e238434d861b0cca2c6c13d828908d20b7c1f1843911e611e43d1c1cd0a751e7e03d876b05e11586190812f0df601ec2b087a50b4e1c562e084db0961158601284b700f61dac254877102ce084404c815d05e21fa43c281a31122113438a890508d2190c15989b510a104be09786fa86431bec1fc872d00f61e84277823f0ed607ac1258249005a15840f5849b0fb60c822b0c07b0b7618043d0876b067e17ac3ed85290ac22b0c1384789889609e21fcc76b041e0fe43964773893e1d5a3b8c00d004a15423b2c0250b3d1d6e1588b0e8e8b1664235457f8be615fa387c5090961090e03285e8835b079c124826e829f0be408240a78522225a03dc72d0f4601ec05386fb005a1dd4097c1630f39029e2888bf9005901ee05387a300f604bc36f873f15d208dc2ff85cf067e053c37d81630f3a25dc3a2414f8f4608dc3ad412f80f61e840a78715025e179437d89810f761d94121815d0ee104be3d0876b0f3a0f1405589810eca04ba0a7c07b029e17fc0d682ed05ee1c3c3ce81630df62c04177470f8a06113a0d6c33f035a0bbc37d81630f3a0adc01284bd11221c3c42841ad867e1e843b589810e8a1e741e280ab0646092c4a2403f867e167c438822b045200fc1c980df035a00be01780768e8b145415b8025112224a4387c6430acd053e3d085c909b62f0c37d802d067e1c3c25384a10eae11343ce407b8e8a1e8403d86fb0aee1b7c4c085cf046a1c540558b0d0f221d940a78243128a250c251814d02a22f2c3ab414f8eca2604135826d03ce03ac0a789428ecb0914094826c825f090c4a2407b8f42058c0f587bb0f3a09c4083812f0dbe173c11b871504861d9403d808309462c343ab8a150f211d963b58924825f1dac09787648ee302ac4a1476583d602ac5f247458f42126c3b584db0e8a1bec0b181eb0f761e74138855f0aca041c28185150a560734041892907620d74304832b0eae1d461d587c08e8b136c3d0849b033e145c28d879d160210ec537845e8e1f07ac4ba87ba814f1e8c053870f0b91073e03282f9039d1c3e3c280af0dbe1cb43d180a70e1e1e740b18b3b0df51c3e3a885090df61e842e681eb046e2e8413541cf8bd617a42c08afd024613ac0e782648aff01942bf854e8d8f140c2e440a7814e1cb2321c2050e1d029e3c287a310a61e944cc8745067e1b1c3ce80250bca1bec32184a70eae0ba43dd823f0eca167c0538ba1015e28ec36f47658a8e113c18782950a062e8435f89288c8707ac3dd8271015a041c057815d089e238426d864312d21592363c7850e8a1e8c42987a5015e058c36f86fb156e1b1c39f86fb01f6081c377816900162c042be46c78f46214c0b186fb015e1b7c11c87a50e7e238c36384eb01aa08a40c680768e8b1e8c3c287450f3a058c37d87650e7f1dac39f47658f4608d405786df0eb72adc07d875b0dde035c10386c68eb7012c0b48ba28e8b214c4cc87450df61eec5d081eb04e21eec0838785093602bc5ed84db154e1b7a3a2c785015e2b8436f473f9742026a0cac205032a262239ec011031e03ec5c4451f833e147a398c1630e011c6637f822b0e02258c26286c28e130d6c192859e8dff081410380168bb3)) (q (ReplayFast.packedGroup 6 0x2a7a2ffc05b153517f602d896e8af3016c4cb44f980b628aa255c05b144d122602d865c88ff016c4f2444780b62752205c05b0c110f9602d84f88783016c33d42e780b60b9a1d0c05b0c090c7602d86108637016c333431980b6234a080c05b02010c5e02d862885d3016c312406380b6018a171c05b0c450b8602d867885b7016c309423180b61c820fcc05b0e8d079602d88c483b7016c3ea41b1867a10da092c86d12bd030625c868e80c30f042cf405f8a6607942b1405b8182016c3b7831b00b61dbc118876306320c5c02f81f90e9d017e02f82310ec6076c3bd81250681017e0ed805f0e9e18540d884830956080202fc05b0ede08c42fe876280b717fc13382e305c20b6c030805f00b60ba45bf83250562111c0b9831d07421aa43bf8489080a0e441b0836304ee00d420542e984622e943b141b185c6016c03082db05c2017c18e847f0eee0f944db81b10e9e08c43b181db0bf62e945bf80c105d111fe0ed84650c290c760ed877b046204943b142318bfe08c4321876f063a0a4c2bc83670cc60eac063431d846216644f842318c861dbc118831b87ca1dda118c67d018206c43a782310c82076c3bd831b063a2a5c4c8877f024e11fc2a882c90d2119f653a85fe8c8706c43a780c10899190632086a90efe119432143e583b61dec18e831709ce0f92320c1db0cfa06c406086410e9e1ddc1a0868309061852341c1db0402101c30a467d8bfe190c1d4864e8af3125c21d85788c9f0d042164649867a10b2321c7770c830b8c17082db00c2017c02d81b101821d3c32089bd094211344db464183621d3c06081db0ef60b8c17082db00c2017c02d84db09ce26dc133802510b518565a9877e812310c4048842c8c0310b42b583750b2a17a22c4c3410b1117fe0d8874e8bfb0c6418b81f88bf30d9c0b982a48bef0b5c16a830b001517d620285e88b43139c320410f8b66043a2bfc10715ed15f61758b408a970e943ad44fb896e248a256c3ab0f01105620a85fc890310542ff4435882a18021a4c41506910d3620a834c881f1054207440d882a1032008c435002110be2178010886710cc008443188620042216c42d002110de21b8010828f051c008413d827a004209fc13f00210ffe1ff801087370e6c008442b885600421d1c3a300210e861d08010875b0eb40084347868e00421a1c34300210d061a08010880f101c008440188020042202c40500210cf619e801086770cec00844658bee00420a1c143002105160a28010884f109c00843a9875200421f3c5f900210e9e2fa801087330e9c008402d8be617e401642218a2a12420edc1b10e9e1c94110803b005a030419f81db056a0c6c18c844d0ec602bc50386d70ece0ac41d282e90b42222c2448ae90d25088611085f507310886110839990da1dfa110c1db01820f9c01281b10e9e0ad424382210731102e00a80130016198a1f3c1b10e9e0c6c18c83e683b703040d8874f056a1c9401d81db0e1a090445581e1068b200c10641db83621d3c0ed80c1005a1dbc18e831708160d143bb84a102c6157437984db05dd0d1625785f3068a13aa205c31d062e07840778777095e098c10041db8d52076a1f3c3a1074e1d9c503876287cb12842ae42a5864a0ac403741db83621d3c0ed876306360c645b981b10e9e076c01d83ad0efe17d4060833f056a0ac42a28405109a222c24482a5051e24242758692836306c425380c106320c5c4de84db089e1dbc22e82be836306c400882b901821ddc17c86a90efe01942fb87e70a960acc0828175095601da0d8c41510a60c6418b81b104f60f9457a877687cb03041f384a50ede0f9425843e7836209ec18c8317057d0f963bf80c100ca06c420a82b9095215fc3b884fd05661dec0b381250ec6214446f8a7883630c6c0d8876306320f943b38385069e0de20d8c319062e06c43b781f9894a18520d8c0c1056e04943bd8025063a0c5c25684650eee136c253855c824b0f544df40c185b60c6c18c83170182163c21d84430ede06c43bf81f9002204943a7849f088a1d9c15f84810ef61dd43bb840b0512199433488e10d060b8416d831b062e107405583e6890309ec18d8317083a0f543b183e586b60de2092c1f900220c6c18b83e50ec604943bd83d5083904961f28763081604943bb440b83f20044060843b0ede0c7418b849b137e158c1eb83d50dae1dec57086f303d61c921f2c0c108761dbc2c58439063a0c5c14883e50eee126c555855c87cb2fdc26d85090b821dea0fcc0c108761dbc0fc87770c8603040d8877f0886163c02d831b06320c5c007874f093e11143b385a313ba1d8c0568b8d058507e620a80c10876110c2c5831d062e126c39285630aba07ac17182e105b60594324864f0c9a238433e8695015a02ac1f285c309f506c6060858b130d0496060843b0ede10e441540c181821dbc24b8578818303043bb849b0af1030618e83190af2120424f81670e9e03042e98643005903063bf80c10afa1d8c0d88b7a81831dfc00884b70e4a1b140f081f9040222d436b86cb04d608fc0f0883b11561d8c3868b7b01aa102c06081248d8b00ec0c14643896e0eb401d834105ae008c321877f0d5321b43924643868217dc4318221135115f65fa8315004515e618c831d08f114764c88a2507b228a2242c12f0fc90f36540878a872f) (ReplayFast.packedGroup 6 0x28143db41f98dca001438081f9166a1ed20fcc00508a6180c01a84a30eba114c26d844f001e0f4424f8151029a2f2c23d87970ec6168c2b88524806b17140fc83dd0ff20ea40a58375018e2cbc13b40058e021ea401a87a70e3600143da809b02c208fc027878b068a1b94097c12f0fa90d1607d82330356005c0258bc11582268c0c981b3045a035403d404f82c229b449580ad0e7d00163d3871b0e02013c37282350aee00142ec404f806a1e9c38d804f0e0208d43d480af01361e2c11f824d0492092c4cc8073116a078403e80850ba20fcc17789a30e32225c256827b058a1d72027cbc30e0100d6564804f006a1c6c120849300760d140f08685126d00d602780350f2e2b2403584930f521c040ec803b06c21b94057878b0156294c25680170e9201ec0c1816702ea01dc03c8211041a02e420bc24905b50d8601d823310da1edc14786b700962d2c5ce80c30d960332147c233035613ac13082630282246a027cac9075600d43cb8ac900d6124c3d487010f1602bc43686e5075a1edc19f828f0d621b2c20b871b03b208cc3bc86ff046600ec1b0823f058206ac49a804f13450d86106816706c1105e252824102c2116c1368ab3082e244a147c7970f960cfc380859b06ce009c147820d02ce0d8438d8477115510a60df864286c30d8427581fb0edd0d861198ac7035608a406a8017031a01ec017428f807608fc120871b04660b040d58993009f005c147804f003d00d656483a5092601ac56482b1064a00d421480b306c2166c013803b11160b544c94361854a059c10840358bf216641b0836304ee135c01a800b10da0e2c3db447784da06fc040864287df083c05c862885770e6412fc341086d09761d480c680af0fbc15d836908ee2a5c5398057049a097c12e838507b20f2c43784c1063218d405880a1813a028223bc057049a01d439a43858612185420f42bb80ea015c126873500ae0934293872881e3281c48982bb083901d602b824d04ae0e1403a85d30e0e03c423b873302c61f9c37640f18e0e08d43768163096101d6078838500ae097412f8257049a0fbc2e9855700ea200419b84230aca04c426d87070902295436840f180ae095c126870700ae09341f783850ba614e407884b18e661cbc42784b08a73124c25384a10e461cbc2f2883b0dda1ca40ae8ab286130c2420f452d804a119a03ac3ef0a72259c5e788e713ee14b450c865900ea10741ed86148a730fbc2eb8615141511de3eb873313ea1cba1c2c05704ae09341f783850d76126c105897c870b1c1c2e983850fae1fb439943858ba61cbc078c7d7178603c2197c5090b9d015e1f7820f1082177405c858d0b6216bc294820d070a059c0e582a708ee04141978493083a015c1718bcf0c4a1864182802b0589015e1f788410b6217742d7820f017208340e5858d070a11dc197841d02ce14a41538105092602dc02b8a41058a0c14170814d0ff10c26041841c80af015c1f788410bba20042c685b10b5e0e1419782ad083a19b4337831b0d360c242b2853890030fbc5af47ef8b9e2bb411447e7805a27e23efc27b05021e3c1d4837a8fbb0cf415047db8506199a3ecc34102860eb421b47d7805a12023e7c5bb0f9d1f562e0858b0b5216ac22f85c5101e02ac18285ff14cd1f3e3dc81630e0a1f3c097c4f309c6139c1e880ab025d1f3e3dc81610faa1d842d087cf0f6d1f5625285c10b1616a42d5845f015617fa3e7c7b9033e0f4438280af0f1e02ac5db87ad02c229b439fc2310e7d130e2d485c1098613043d843298b8616a419447c596b618ba23cc2a908760a044a388fb117e11e424c8867057e044c0e5886b0ab22b5a3e1c4bb06820b623dfc7b307aa016a341c0ad1511016e2ab86ef0f7224ac05687b307c20f7c374814306d6016c544868280b7155c3828abb0e3e16b43f28bd500b51ece056892b0b8623fc2e285a9060e0bc409746ef805a1fb2185c24904d50b5616b830b05a9091e12385b30ddd161610085848f63127c15484788f5f1c443d3c24101351e960a28076891b140c246441b8e4a106c13847a18cf22b323cfc401048515c61f485710809091612289ec8f3b01942bd41ff83fe16123c8c24908151e162f98ae88f030e9c2e6477f86820b5a3bdc34700211dde01080690691068612088ab04da02040d04589897616223b9c5a3080a17b23b7c03903051dae5298455013a16423b3c0fb01f203fc06b8b288ec70c2426083e48eb70f9c3f64757920a291a3a7c35d0f81090e19f8242850b0a143a3c66905c11216294806c80b7016c242418580b60612097c05b025d026e02d809a8e7f016c3d3405580b601522d0c05b0b410bc602d82f08e5b016c5a645d780b6175a392c05b0fb51c8602d881c8e1b016c4d646f380b61f72081c05b02051bbe02d8bec8347016c0d146df80b628da20dc05b08350ee602d83b88daf016c54146c580b6280a354c05b17011a5602d8bd68d07016c5b2468180b625fa33ec05b15c5096e02d825a8cf7016c59f433980b60ce20d0c05b034106f602d81bc8cf3016c5a4466780b61fba1e2c05b0789198e02d89c480e7016c039430380b60c0a32ec05b1199190e02d87d88c83016c340462980b62d5a312c05b140110fe02d843e8c47016c488461580b6249a309c05b1249184602d87d68c13016c55c460580b6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc429082f7024505f638084a706460e9c19887cb14120b1458e82da829300d43808063161a1be41bd83a90f4e1b5c56e86ea8247136c2e3855d0a5217a42f581230819018e2618705006a1c042538b0d0df217342e783a709b60cc437687cb10ee23e42ae81e705b6018c30e869f00ea09ec1bc802b069e285429e84c90fe901d622f89c7087614f201bc3a906f617241ba85950b322044414895709a205240be806c806b00d42ab82b9161a0acc37c86ef005a1bf425280370e0a01d41d48576806f155c2e484db12c6225c13d83f8806b2c3437c83690e0600d437e81610c221c141a28167006e031453685ab04621b3431780990dda083c11f8249063d08c61188a90806f2c3437c8703006a1bf425286110e0a058415c82b3075220f41bd827b08ca0e3401b86cd055202ac2c98b1a8c23058425285a710de29b422a867c806b1c0c15c8b0d05661be41b4803509861c1430884a8898721b43764035961a0ae41598557006a0034254870514e60ea41ba837b1022165414b868712ad00d62298b0d0df2127c154803507a2130c29c83e48c0f1c0c376812f10da1b341c68704895f168c20284650d2e0194324895912ad0c7e15c831f00ca0be435781050b320acc5328374863f058418f86f905520e241ac8606863f10ec15c800f02c212942d184af08ca03143768607013a16a41cf815f07d20c7c31244af85720e321a2c20d047e12bc1a28702895f129401684af087622fc23d86f90a522fca1a2c1610dee12941a280c50c4216a42d587d5046302ac118434585720834108823f0166105c00788bf068a1be2303c47101d218ba1c6c4710dee1a141c681670c0e08321c6c06505f21abc082883d071a090a342c6f101d211c437b8611161a1be2312c5910b56117c27985bd0632188c20f462195e618ba308c2a916b618bc0a681f2868b168c1a24607847e13321b5c36b0b2117663a3828688e302b423885c30f6623fc2e2892b0b1616a4516827b09b6139c33382e10dfa0534334863908da0a1c05d8bcb056d11c623880af0d9a02b438083d506d21bb42ec804f10da1f6430187050de20534106823f0ee613340f986f888e30f3c1ea83df06d602bc0568a1d0cce0b84173831b029a054431c869f0d12083410880bb0b2204442d385bd07f6281c3768579064609c42058ac3155a1594238853c8bf316a42d582e08bbb157c2ae80850c2100d605580348bb31bdc376802d0e060f5443684650e0916be0168ae88907119424145778b9220444b14567856a17e220cc4650ee5105e23284cc804f009c2cf43ef8a0627621b0c4b914350d161cd8606862b009c26c42bd89760af2189c40108650b7e1538a4e85a70c6c51c42bd80760eb43bf41f985a611b4193895483e72f2c45f84430c0501562ec86b2800b01543da800503f207cc2e4886d133107e600283ef07521e2a0f9c0550f6a0fbc3c58577102225820bfc02709a21c2429f400582fe01543da85af07de1e2c00286e5161a128c57087970eba1c040f981e313de116c32a861d0cd2114c0ae87f906262c6c04c82bc83e705fc02a87b50b5e0fbc3c58ae10e022c343cb84a30eba114c138826b025a04d420b861d0cd205743fc831300560d64162809908320e1a002c005034f02ac45a815d0ff227bc22d417f8b5e0fbc3c5817f0eba0a44249845300aa1ed444b896114c105fe0bf84930b5e0fbc3c580550f6a127c012889100ea1e9c3db871b067e07e437f856682ff124c2d783ef0f161e5c1ad817f0eba127c01283250b3e224437f836082ff0c543cb405580aa16ba062c5c109c61dac27c405580aa16b4062871a80ab0fbc3c580550eba12e414887eb08d901561f7878b08a601542e183d90b82136c227849f161a1e5c26182a909f219a430e82de818b05fc062875c82ff0fbc251878a818b169c3db85ab0b1a05fc37285bb00aa10d41f7878b03e604b41a2870102ba069c317826b013208fc5868797070e2d6c1f482a901890d16310828f12e5069e0d38acd0cb907ce2d5805507de1e2c138826d03e608fc0e083450c821c020bfc05507ba04cc2e182710ff616b4379811502fd176614e8a8c8a730c1c18082be80ab0fbc3c5805507522cbc063837b10221acc428853902e2175e34885b1828e04fc03b453993c2068438d40558a721ea456481630e0204bc3728055028626c438d45af8f5215de0b18004825f0584097457186be09da29cc00507de1e2c29c8571089a058c3d44571800a0fbc3c5816300462dac3d4453987de1e2c1ad83a902c61f043d443ef87de1ed417880048a4f0f543d943ef87de21b44cc800508df02b40ae87f913de116c1358271026a105a1f7c86d07de02bc372846f015a173411b871b08ef09140ae87f908b61822237cb3b0e010fbe3db85cd07de100423780af0dca08e4398446f92c217221f7c7b709621e5c1f785ed0bde0cfc2e485d908de02bc03484770dc90fbe11f8005015e0fba258c5a307461dcc2f48091096210c211dc19f047513062f485ed096313ac0ee811888ef10041758143086610c41d6834a88b707a40f182da83f3124c4d0852d08ce11b440f849f0b3611245dd875c800b0d840fc878b015e1b940028701170a1ed43d983d5028626c20fcc1f906c31e9c38d41f983f21c0404d823f068907e600284530dca02ac30181f9029a) (q (ReplayFast.packedGroup 6 0x1b3405489a707a205f40aa87250e020ae411883dd026610942e282710602021419c4231873a0d042328405085905f601b823082ab00dc381815502f9076e1a0846510c616c415d417f847e093420b870482ab1b340aa86f101521bf401b87030e4a1c040bf83dd03b608fc126870508ca133424b812e83b700dc38187250e020f741a0839904da049c15d842f08ca0fa4472870482ff1be40aa86f1006e1c0c05486fd0e4a05fc0ed826b04da020409488dd0c85076e01b87030e4a1c0411f824d0e0a11942668023057905fe0998a910ff609c427982490651055601b870301521bf4252812e815300dc38184710dee0d3c01b870308e2128c37b408787321d3a01bc0870b2602a41f783b1006e177c3d386eb09b605fc4368705015e1b345c186f90f960554012833f17061ac43658b7c82ab126c30640878b2602a41f780370f4e1bac1e2817f10da1c140f780af0d9a2e0c06d86f90f9605540ed808709d5076e06d8b8315a61d342cd8b7d0d96076c358415582fe079c0f780370f4e1bac2c980a907de21b438283c5015e1b345c186f90f960ba432580db08a608fc423874d0b362df435f81650d9615840a681510d622f2c37840b58992131a054c0370bbe164c26d817f10da1bf425088770152126447c82810662079c4e382c50aba14f430f802a8153177c2c984db02fe1bf42508877006e02d421e80a90abe09bc264852f139a1b7a054c6fd006e0584305817f03ce02d4378859301520c3c2ef84db0dfa128443b866d05d21f2c37c82ab167a151205ac6f10b2602a418782fb0bbe136c0bf86fd094221dc01b842b03ce0fe40aa82e90f96092c24586f9041a083c2fe8545016a05ac3f4415586362b541a983bd015a182c2c88155090910ae05482fb0bbe164c26d817f0dfa128443b803710da157c13784d305d2040421586730d4215dc29e44d384922dba137c12d049609ba215c1cb06360f24245860b020210aa054c17f0dfa155c2c98bd1006e177c26d886d0e0a255c25f84d109a602a426a86f90aa6059c30886f1056a135a308c4a110ee23e457981e70909135625088770f96135447c828103ce244c08085fc89ab0d4425088770c22244c1e9832309a918461a884a110ee0a0c26a824903ce2dbc2af44d590c22f3a054c4bf0bbe164c26d817f094221dc01b8499098610ec22f827b050602a437c87cb10c20b6c0508a5281531bc40bf84c30bbe164c26d887706fa02a423e82ab0ce60404125820c815300dc0bf886d0e0a168c2c984d109aa177c3d386eb078a155c0b389e1007602bc36680a90d3a007c02084eb069a08b42f880f30031154e37e84a10aa60a9c15886f116ee2ac22efc7a70dd600dc1e2886d0f021c122c9c0370f4e1bac0578add0b9d15de21d821108fa0aac05b8484866f01e40f78135066e13ac5cc44c382da0924106448b93a21f22242c211041a044436f4463826a2e6a215c6a102d614f21fcc269013505fe01b87a70dd605fc1e2c0af15b905fe380886d15ce1c1201bc6f7006e05fc016870082ff1bdc0bf84a3069f00d4378417f8aae1bdc1a7817f0a4200d41878a750de105fe1a784d1006e171c37e85570f4e1bac1c686cd02fe165c2ce8205040e0dd434e848f0526007437880ff01fa049c2158223159612020bfc6fd0f4e1bac01b834f09a6171c26d84a115a208fc107820d02ce0f142cf817f06b610ec37c845f017209ec0ed837b10ee0ea21e2c0370b2a177c3eb837187520dd21a7c6fd0f4e1bac553838d0d9900de2e4834f006e1bc21a7c34f0f4e1bac57486cd06e20fbc37e838d878a2604191824b00e50dc61a7855705d60bdc1ae87510a410d3e2e48963006a1bc41d58810868b2a8c321431f846e1e020dec5ad048206842e084ed037908c6381817d88e21bda073c00701cd055e12080ad13de09b4529808105b5048e1c585f0811b16b406240678b220ed42e14035961a1be401a8701094e00dc381817d00ce0ea402b83310e0a023413d829d06e20afc1548025067e167c35c86eb02061bb2046c12302f9019e0be80350e02129c01b82b9161a0acc37c8b2f107a0dec0638375102209ec14b869d0b2a2144033805706621c1415f82a90716154c031815680cf1c0c380806702861bb439286cc80cf1a740a587010df20da4118834b00ce02345994231885e0fa405086ed0e4a18ba0bec0350e0200dc38186fd02fa0ea41bd827b17ba162c44e417d961a1be401a8701094e00dc381817d09ce129c198855d11f2070c386419b866215740e182c300fe00ac30c82e301722d1a0bec43b117e0aa45ee816b167a09ec1bd86c507520e2447380b70bfd048e01b8703006a1c042538a1d161a1be41bd8379075216641a7833108d6136c2e288f90aba0f640e1870d088a285403f8860806f00dc37e8123112e0de41f7874482930ea440841238246130c3824123824600dc37e829d04f600d438084a7161a1be41af835d0d3a0fbc42885c9074e0cc437682bf0f4e0aa4375819b0915048e01b86fd053a09ec01a8701094e2c3437c837507520cc415f82a9067e1d9435c86eb0f4e1bb2031c4db08c61184242855c806f1bb42618705006a2c3437c80370876018c13d814880c71c04253817d0ed2117a01bc0350e02129c03184c30e0a114c15c8b0d05661be419f814904f605f401b85c91052) (ReplayFast.packedGroup 6 0x188c26746f7892e10ec135826d14ba0204528467d8daa1b7421d8497087a19f2228c23f01350646228819109b1154e4e889ae806b154c01a46f595c200d20ffc1ff00690a3e147803487e70fcc01a46f38ece00d2378c7e700691bb64fc80348dd71e7401a4397872e00d20dac1b5006900fe01f8034879b1cf401a42c1858200d20cfc19f079901ee03d8034805300a401a41d983b200d236cca6b006915ee2bd80348daf2bec01a46cd964a00d223ac47500691b1640680348d772e7401a46b1902600d2357cbc300691a76481803489f713ec01a4697974e00d234acbb700691a165c580348cf32b6c01a4663966a00d2324cb7900691906525803485df0bbc01a45e58bca00d2314cab7006917462e8803481a7034c01a416982d200d2312cb95006900ce01980348c432e1401a461f967600d230dc8150069142e285803481f703ec01a461194e200d2304c6d90069181e55d8034898b131401a41d5833e07522fac743006917562ea80348217042c01a45df91d600d22edc8e3006906e60dc8034808b011401a4043808600d20fbc1f70069064e0c980348323064401a4523833e148a283c5070069141628280348a43067c290404b809600d20c7c18f006908e611c80348407067c10141b7836e00d2024c0490069146628c80348a37146c01a41bb837600d2280c5010069144628880348a2f145c01a4235846a00d20fdc1fb006907f60fe8034846708cc01a423d833e08f22ecc5a30be9171e27b8a890bf111d6228893085cb0014399419784ae0b9208ac663022a0b4a0b8c0ad08e9056e2288171032e056a0c6c18d0069072e0e581cd041906ce0d980348b430c942a582b100760ad42b388810d6d164e2738a6d006e22742d085c5060a16ac0b086a9078107d60fa80348b1f0d4c5c7863d0631108e37a842285872d0c36e42af8aba158c340866f0c3a0abc161807d0055131e32c8bd9098d091650482450c12079c16d43ff87fe10c20bfc1ed02fd16160f588ad0f76049c11f84330bde0c9c542455b89fe172229bc33d0b09093e23284050485061612785a7030a1cb43118270849f169c29b824f0ab505f6288817c8aef262c01a45538b9e0fcc26d8507024a117c13d8886865f173419784808a1b143401a452f8d7e167a28ec253041a071410a41c38386159226bc4e709420cc425781c383861572183c92b0b86171447f85a9060e1762008c341002112c620284b089ab12dc40f401585120afa009c0150016004c13a44cf947e133a269c36704f1133e39685ab0f4212aa266c2a90e55131e32c855c8883110426744af894e23e2242c3f1164111c613581e9147e18a408083d10cf2254c18c41178106045a21ec2a90b16163448f8bca88570d04232842c88332f2427781eb094e1c9413888f9160900462d8801087f328cc1f7cbc90c820f645b143ed8b1e11121e1c4eb0be10ef6130822886530d6c194435786ae16441de8444877704545e643b58ff202e416d439d90da11e20afc39b02bd0e561dd83b508390dbe1de83b708390d861f689fc86ab04b409a82e8869f0f241b7434586de0d541a98666839307340e441cf867e073a194c39b072909be5448694827b04f43d2415586821f72053c637017502760aa80a70e4602742e4802d0e66129c1bc827b06ea2c341d4872b066209ba0aac09d08a60da42cc835f0b920ca40cf823916221b4435e80ab02a9029e1b0809d8a0614544af80a70a0614544af83690a2e0274368803508a6213c26d88110e460ea41ae837904f6129c19880ab02ba1f44162861b067301fc015433580ae1caa194c09d0da200d42e3817d0e5e00b439983610e46129c0558b0d0e5605742278a8d0fa20aa413d861b1635027601a809d0e521c8c0b184a30e5d08662d9825704310c060f68874813b027439442fb82c61e1a172c5b310be08640c385db130a027c4a7409d806a02741d4881105ca1ccc3be802d0b910b961d4837b10222c34395825d01d2058c3978b2f10a21acc281814b0b921f8422785310c5e02644ff410d85ca06242da821b042e043423a426f857e0aa4227409d857203a4586872b05662dd437787330662129c0ae862f013202745ad8b6105521cdc19f844f00c6151a065c5b3019506be2d981ae83b725dc5ba417f866a15920bec163006904861e18121081900d601a86ec82ab052c30140a98b4e21bc27184f311e61dac22a8a3105c100de27384a1144500d601b87030152269c01a817d02aa0f641e584aa82ab05f401a80370e0602a44d3847102aa03a437e817f0e02227427384a10b56159417f83c082ff00dc381803504e2049c04d824d0e0a11c437b80a90dfa11940bf82bb092e181a0bec0370e0600d405489a70136093438284710dee055437e85c30b8a16ac27984e709561c0423287d9069d00d601b870308e21bdc04d824d0e0a05f40f7870104d2078405489a70dfa00d437884bb03b600ec28e8a530463200c579417d806e1c0c05489a70136092412586fd02fa227427384a10b1616ac2e2845f060a26e20bec09b0492092c3214155815200dc38186cd07a2269c0aa8705049a169c44488f30ab609b429b83e3010204a42054155806e1c0c0be81550d9a1c9438085a304621bc413787fb073612bc202800f02bd09be392823f0496092420c83dd068a22d2118c0370e06))) (q (q (ReplayFast.packedGroup 6 0x37c01786db1442127201ac6e5005e1b6c02a86e101be10ec24b86e9090200d4509839b07320b0a0abcb4307110416504840a80ab0414368802f0db6114c06f80550dca143425b84fb09aa119c14e8599089609e43d380970d9e180c37c816b122903860b280dd800202c202ac0df0da204143d386cf00aa026c11a86e7049a1ba406e8a1d005e1b6c2518a8d04f6055c1ba835b01c21b720abc0df005e1b6c070839f0db9038636a849b005e2d0c24e843d02ae170a06ec02f0db6136c28c85050b8225441ae837909460a7423086d50d7e26d421e86dc80ab1b443d386cf020a00bc36d809b047e131402a85190a0a25441ae8379053a13e202ac105098a00bc36d80550093081c114822b031a038406e80770baa01ec02481ba839b126c0d1c1eb0835055e59c83c105fe2a2a082c1050dca1bbc373815707f21b420abc02f020a1b9436d83a9096e00bc36d8b2f018e1a9c22588110ead0416368802f01be126c0f587bb04e2106c09381070dce04140d1815711121ba20d1c6d103d6037c24d81a3039a158a0d1c02f0db60cc40d141cd8da228240e684e109e21eec0f58271020e037c24d85330ab20d54461863108a600bc36d84a30daa00541b7839508e616420e6c0df0da207ac13881270f76041c24d802f08361b9c08286db0abe14c4374815711f2068e25186d482af0e9c2e441058936136c28185150abe15944a885310a6614ac19383b10dd219641d3831281bf1b4401786db01be04140ae81630dc2113c15b8025089a136c44886d50d4e025c3fc815703d61eec25382710aca157c0838083039a0b6a0abc10501be05740b186e1004a00bc36d82b711221a9c04b87e9089e1b944cf87570dce08f40d181d50d9d04e626d82ee820b00bc36d810502721b84226850b112504e609c86e9020a124c01786db0942129437286d503fa00fc3738157075620f20abc4870aa213d40b3846515e61bf209cc10502721b4412386cf10de1b9c33186f10dc2128437241398926136c22c852d0dc1041609c81050dcd04e62f286e10da2044c37287a702ae1b3a089c6f1078904163688beb020a026c37486e1047e09240b081130dca105c09c860482af058408986e7046a026c191824b049a20dc50482db02731954529816f15e5044e01784e7113a29b401b85c50b1a16ac18283c106360a1426b8a0906aa1c3419882d3055d041606f802f0db6009415b844f0bca1a74448861b09b61b9c4a8857110de1f9437486cf067e14ba06fc6d1078a1b4406f81050dd20cfc0b9802f0db60764089835b0b49044e19f802f0db6058c370844d0566144a082c6e5048e1b3c57281d881bf1b4437d886d0dd1016627781eb125628b450e826b04e2196c18e82e7020e191c34f813900b214f455640d1856a00ec2b3854b0d6d00be01780d10aae037c37483f70da1037e2e986d1005e1b9c06880ad1256287451682e114a60b9c34f864d05e2044c1918165087e14f40a6820d0422092c2c78579081616441388083155a158c2de84a7060d034601786e702261b9417c86d110da149c17886e908ca07f420b86eb00ca161c26d83470fca13ac367402f81a2044c368802f0dc2179443680ad0dd2057419f844f0ff21f4426d899f0a2a140c3dd81eb12a20c8c125827105b60d545568079080214a41e1402f8da2044c0b1886d0dd200bc01fc02d0a22073a017c6d101a2058c089886d0dd20e5c017895101a208d41f9402f81a21b4437284a110da1ba4089833f05aa0e9c19b8163058a1b5401d82b5072e055c36e87cb03b208d42428167007e0a9c50383e9020a17c41c9802f045616741e3402f81be1b0c03d802e820b034427581fb030500fe19f806f020a178c01f4485841a084412480b70dbd00fe0ec82350b32166c11582ef007e1b0a16ac0d102c61aba0d6c1e7141a06b2162c0d1022621b437486e5067e08d405682c50f01055e089886d0dd20cfc06881570daa02b416283a709610b1614084a1066e0cc459682c482af0ad401d83a50562222c16a895081a3055c08980d10dc208ec2f240d18d9e044c36880ad02c2294c001863f0cae0176120820d02de017428e81c501a216dc10b42d78b6a1fd20abc6d110da1ba42e683a715ce1b9436787bd11560c8c0ab899c82271614368886d0dd2044c37384850be60b5c4f7824104921b3c05683030dd9161604d86d0890b1b4437287a70d9e1b4416b89ef0646282416d81130dce02b41818a53046a26721b5c1fd0b110b5e36882d70dc2058c08986e710da1ba41d3836a878b1e9c367436b8da2044c37387a70b9a0f1436742d78da202b408986e710da1ba41d3882305ae1fb436385c90dca254426d84010b090b5e22986030c9205ac45b86ce85a709c413681c1090a0ba2089c6d106d6170417880ad0b8a0f7c2fc8a530c9a05940a686e10c7224ac32d8211017602e41be811300460eb401d84b9057a0b5c3728327093615e42b241138da221b41b586d51686251c47d85c50b8224ac08983df0b520b4a1b5c36b0f6602b42e184e709da137c2c585ab060e17e43338639029a2f2c05d436b8b7a0f3c1ef80ad03ca0daa2e3c1dd0b6110fe0a8843f0c0513e636186bf045509be1378a3f1512171c27c4413882605d42b64701867a2f1a37fc17d0b911bf652986058c0a2b3c2fc46f9840e1d2c070887e899f) (ReplayFast.packedGroup 6 0x1cd415782f10e52058c519872f162e09bc1cf80a10e550abe39a859d06e20a6e1788728848f05a45be82371646002c0ef823703b5088e49785ca843f03fc10f80f6843b13ac10e82231529077e119804b02d203d41138b4b030301ec0d941698d960abc0b481430302058c39781d187f21eaa0c0c1690302050c093859b03a2077c0a181690b3606040e880310352002c2b086cb0b3a165c20984b7001e119c54780c909b6222c55f83e903ea196c3af89470f3107d61fc878c83a300c40d4873503a2155c25b8a8f0a4e1ca20e8c7350e6613bc291846b053a196c39441a9809a0a6a0b4c1810286049c2ce859b046e05a457481a9005a1ccc5ba86770ac2002c3918727157d06a60c0823702d2049c0d48a4d03bd06a611b81810b9e136c0b481410286166c00580db01fa00f40e8882b05ca0cbc0f584eb035208b20e8c2370302173c0b48141027607420efc8ad05c907460dd81d10a4105a60b48629001507462cb85f30d9106ee436803283031b2c0dd81d10302165c2cd817505f203920c0c18103a21b2c0cc859b037613642cb81750ada0ac20c0c6cb0332166c0dd84d90a0e140c0e881410b2e05d4072818103ea00ca0c0c4eb0302077a0e8c6cb0332166c0dd84d90282049c2cb81d1006613ac4ed82470be6140c28382e5115a2dd2123c6cb033205040e8803309d6050c09d82f70b2e06ec1e1840d161a276c2cd824709b10ac628f82af8466012c35d424789b60bdc21a850117c6091c142c1630f55091e0b1865b0f0d074636581990b3606ec26c814303a2091c26d886d0e6a1fdc39442478a06141c0fac86d16e9074617b813b0286174c20786cb0332166c0dd84d90b3a165c4fd800f0a4a074457484ff0901074626d805710de1e620ddc6cb0286150c26881d10a9a00cc2408ae9037621b439a872905e208cc33c41bb8b3a03241ba4195850a117a094c129049609c41e883210cb9055e1a0848282532f24136812908e104263cf803281a30e9401d84bb09660c9415880d1111617da041c143005d016e0188274806700cc0ca808302ae0b9408487ad0376016c3c741bb8752241c5954109832a1ee40ab87cf005e050c15787368107155c2fd4033832a1ee40ab810905ca00cc3d680370fbe164a019c1950f7204241728453010600cc01d80310ec206ec3c787370f4e026c392871f047e092c017841903e906ee17880af015a1cdc01786030f4e026c0a5871f047e1a8c11981aa81070b9422981950f72055c1d683a907461d843c7879b094e0bc405687370c061f2c50e892b145a0c8c0a682e70af2102c0f9869f04e2020c4e5403382120b940dd81950f7200cc06680b30e6e083c3d3872504961c7c01784190c0d00ce084873700661d8205ec2950a8900ce17281bb032a1ee425181bd0e4a1e3c38f802f05e21a44019880901f6033403d80bd0d4506ee0ca87b902ae050c01787250e6d04260ab81950f7206ec0a1802f0f9e1eb42ab813f040204243c783a9048d06ee0ca87b902ae06ec1d4878f0e6e016c15787ac8377155c0ca87b902ae1cdc15787ad02121e3c48381b103750abe3e781630f4e00bc303871e848f155c25b81090e021e3c48381bb90222aba0cac1570376266417281950dfe1eb20ddc1950f5a055c39b87a70e3e0e340b1802f0286181a0cac157032a140c28a8aaf029206ec17281950a2e1e3c2818515155e1cdc0f587bd0e3e09c4057812716fa00ba0cac1570b92173c3f08247032a055c1d4825d165e1a8c4d9881110a106560ab85c90fc2112415783a904ba2cbc35187a70e3e06542eb89e0855f055c2e487e10b9e091e123878e85170e94068c32501a1091e057802f046e1e9c38f41bb8eb6055e0ab87b903761eb412386ef05c9091e12381570f721cdc3eb81eb0f7a22d438f827995d200ba123c1bb0f5a055c3dc86f5005e1cdc33188ca847b02b44f78323060507ee0b08a530fd21f4416d86730ca6092c24587cb041a17f41558b3d02dd073e25080ad02c2294c3f481cf10ee01540eac9ef05b5073e26e84e90bfa0d120ddc1570f72058c39b87d70c3e173401782351195026604c820e82af055c39b41b58cb6139c293415787f206ec3e7802f011a055c38f809b05ca08cc07d823f03561a8c0258ac1036906ee2dd87ad146606ec1728527096e1e3c41d8737082a0fbc48384b70a1607f4286861b0d8a1ddc2c041bb8e6e055e5198a09064627bc50e8a2f1579044e1ea865b09da137c519831b060e0c8c1aa88b082131efc3db40df82121852069c6f5005d019e00e848e80ab072c2af81bf0382083201ac27b12d6018a017c0550dc2058c02a86e101be10ec24b86d1006a29b40338a33159e0c64330802f0b8a139c37b81c90c4612ac2128085091100be02a86e1159e28cc302802f0b7a1daa017c0550dc229b406f843b092e00bc36d845f0b82294c13d82850b1a02641bd82b9073e055c36e406780aa1b8401a8a6d01be10ec24b802f00ce034c22f85c5060a0f02069c03500ce015437086d114da037c01784db09ce13cc37283c1063223cc33086e90dee11940b0823f0ee60dac33e406780aa1b8406f843b0b56019a01ac6e70da200d408986e4806b1b9c01786db0da21e9c36786250aae08d435780350f0206ec4f883ab13f60a2c40880d312a106ee01786db03762c3436e41bb8daa)) (q (ReplayFast.packedGroup 6 0x1ab2020c03f000a099c012886d00660cfc2b0806101121d0402086710d5a0d9429787ae811300fc00282670d3a009e002803f091a001401f80250ac2099c4368033067e0e2c33886ad090e1e340fa81030b620eb4388803b040e009c05180cc80c300fc0028267044212441468519061a00ec16c81f5075901064368033067e00fc020851307160014012856104ce121c2ab82eb0f5e1afc2cf806106ca1ab4227846903b20b2416582c70a460ebc1018089011e2a6421788bd005d010643680330716001401f80250ac20cfc0b986ad01221d041b280408123099c012828d08d1018e01f8005004a21b4019833f0ac2159c35685550083167c1038040800b1d4c4368033007e04bc0a182e5094e009419f82b7000a0acc036852900c6067c4d2855e80c71d4c4368033007e04bc0a182e5094e001415982b7004a0cfc2f28547089e19043c684db00c60ec43928a1d0b8a0cac1e0400590da00cc01f82b7004a121c09785b10ea6050c17284a7074602443c680f5037a1c943888641129600bc00289b481230e9c41183ff01221d020a1c4a9049e0aca097c75310da00cc19f803f025e0b9419884a70a8e00d4227412f807e21b401987710a16059c09781e90eea1e34244820c825f21b401988b5115600bc38887850f1a2f24267827081eb068c3c6403f8f0e058c01f40d1831a0ef201fc787007e125c21d80d101ea0b940fe87a70e2204bc07d82330d5a00c40258679141e007a097c7a70e2200bc09786f10f1903d63c3803f01a210ec24b87a7071a1c44017823301f61ab4018804b1696007c507817c81a3034407a82e481a3125c43680330f4e1c44147802f025e1e3404d8511046a08fc024403f8f0e034404b80f5007e0b92068c78710da00cc06882e503fa0be437d803f0d5a00c411840d18f0e03443d38711071a076401786ad0466012c0188b4b003e05f4187829e807f21b4019803f0f1a026c11f8a530c0a105a07ac86d00661e9c1c681430e21034606882e510da00cc3d3838d0e2200bc0ec828f04661ab402586bb169614d4365818101ea036c2fa40d1857221b401981fd02ae00fc068878d0f0628cc5368605159e0584333866f055a2d6a0c9c193062906a62328032810f021c1cc8291068212d41678883002615f42cc8898833308cc3794189880a00ca0bec07b0cf105a61d585a0823b04740664143851e00ba091c0ff005d044e4b089ab0f69033e00c875e8183172428a850300d502461c585d880cf110c5ac401980ce05241f387ed003200cc045886d01221ca2033c01900660f9c03388d9024902460b18091015e00ba048c3e70d09022e436872e80d70ea45ef401997f205f4287850900d6019c1f38b0908021804215842d0862024406087870eb20c9c2758019098101ae03383e700d610043f68bf90a1e044c288406b87ce01ac193833d068e0d041d4808b018213ac02080190bd215ac5fc4019847e0f9c3f6824300ce16542f385c90032136c28884990e2e127c154811307620f1c067820f041a085415f80b702d6062413e86668227058c58440c18bde15ac2e4406b87ce0324219406787ce156a020c7af0e5100661f385d900321d54033804080330d044478019075a10aa00cc3e70bb2100400c892c80cf100420383e70bb2019c496850f0a6d019e27f8bf880830f9c2ec82430fda27a45fc401987ce236200bc205040e00140208019000a081c1028017063e1b4a00bc205000a081c00c859d06e21ab42e982730b3603a400b86bd015a0c8c4958a2d143a0c6408a86a90c7a05840a686a50176151c23489470181005e1028207000a00642ce83710d5a050c2cb801708ca0bc411985db01f203543644019840e081400286b5040e08140028019008300cc43686bc803300641198207040a00142cb859b00821b4c35e804d836a044c293404184e61ac436b80170d4a1af42508337039e0a0425080ad064607ea00cc207040a001417a82f305e21b4c11b8019002e00b457785ca803308140028207047a1af2002c1df000a00640b48b7d046e2c8c0ed800a803300140ef801902c62b7c397401983be001414d8734800b077c033859d003205a42cb859b157e087c026801d0082002c002846b09fa13441e18199006500162ce8abf043e013400580410b2e21b4019821d02460f0c294854100d625b4002406780ce08dc061c7810375019e0dd816900ce2df411b8b23001600642cb821d0be213442e740678032077c0b4859700ce21b4019821d0bda17c421a856f0ad2166c0b184670f0e0bc43d5406783be00640b480670066015c12680c3073e23c2061c033030a1e62033cb1f0b2e08742f685f1086a15a42ba85410016013414c40198032019c0b4821e8033077c00c80c305f60bc414240c383be0064123822302d2087410385970b360abc00281eb01861e3420d84a70ac21d4a061c23d05e20fa40748405080e1004061879910d222b405c83230c2601e401881a900ee0334005842713b50abe0b4859b043e007425b8468844706ec123419995ca001200cc169046e2df4591800b003213fc5534019848e06ec0b48237003203fc11b8169008201dc06a80f8803308dc0b4821d16fa2c8c00582230bc21e0412381df05ca07ac2cd806900e206641a6840d09b2136c28180ff00322b2447c87f0848f0fa40ef859d048e) (ReplayFast.packedGroup 6 0x4d4138808500fa090c5df82450066060403b87491772009c06a84c5044e1a9206ac02701aa08aa122c59506f20dd413d83ab16262a743ac424380ca055c11ecbbf006508ee4f7824905d2192c315848902ca22d406e4239841a10a41354045808a01da119c2e909e2138418d420b874606b45c341c9892e10ec0e482b9001e058c436823308f222fc154824b041605ac1c4835914a618bc16d88b50666256a119c86d0f32054c118824b002e0e7c2928b0f07d208dc0938133004e08cc09786d2846f09c45058b5f0c8508ce11f84c50463090438e422983421eaa113c04b03fa06cc11380fc842b01b40fd82b2825f012c09141018ebe1cd40978a090266130c4f78073020219ac10a421f831a08a210ac78d066208743e38015161a0aa43cc420f8ebe1eac25c8025041e0a943cc84a300761e3410a83ad0e6a21b405781570106087a111c2a7149e0332107c7ab0ebe088c0ba84a3041e175a111c4a3041e0eb210ec4a70ebe12843d584a30f1a126c05e8799007608741d6873510da055c05780830d22087e06682df0a2502f605e828a843b129c3af84a10f560856251820f80021cd2100c20106f5080e1d481d310221b32064c9eb0192048a100c9eb024507ee0c481530389057e0c4815302bd004e0d4810902ae004c0364009801208220acc36702b1053e032814e83eb27ac07e41e98322100c23a4129804e063c09480db045d077e0b181d283b7035c35e414581b603e204ac145007300e41a1804501290756100893e823714a4032843b0f6103de1a082bb097610b408d805d0402234437140e981d208ea029c0e900a5038e07480e2805f03dc01740fd81fa00ba07cc0f9005d074e11c802e828b0514017413b827600ba022c045005d012e025802e8283050401741cf846e00ba06dc0db005d035606a802e81e703cc01740d981b200ba06bc0d7005d072e2e98480838f174c20a40518ba60142010c5d3004100ce2f88032838b17a401941bf8bda00ca0dec5eb006506ee2f78032835b101c01941ab871600ca0d2c2610065067e131803283331024019418b872600ca0c0c549006505f62a0803280cb019401941778bc200ca0b8c5f30065055e19f803282a7168c0194151815e05c20a1c4a7118100461d68010827b0d4c1a7412f87ae2ad2094c2050799044e0fe86c48087010c5d8410588a6044a081c50d09a903fe0e28152800b001439440fb8e6a0064172409f8b5a090407d820f013e215207dc8b711422aa207ac1c70315038612286330c9a0382078c5790955034619181d4814704f401740918cfe00ca02ec401006501363d48ac9034501061d38032807f02ac333402985da15f2000c00108de0012000c005000200a420f812d015a1074184803f041a09241aa82db0c6218e452980bb01e2244c17e8286807f0534305835504922eba014c017000a02bc01781bb0d2e0b940268005037602bc017836d0d2e00fc0e782e4802f001423780170aae00a400280af00ba1c74056804080bb001405780a3005d005e002802905ca0fdc11e80af005e005c38e804d848a02b402640018052000402e871d000a02bc0178091014721b400bc0fb0466005c019828f01a21b4c365804b01fd024600280ad07760c0c030830a800300140dd802900ba000404882e5047a00140dd80af005e028c01fc2390aee1c5c00b80d1007d028e1dd84a1039e028c07a836d08c503d630582e88147072c0d64091800a028c10682490121028e0dd83e9005a090c0b68091877606ec057802f015a0c0c34b403f8aee1c5c00b87170bb600fa023c4431751000600280af005e057411c80010d620b92000c005029a083411f8211077605440b0815d00020174057802f14120c8c18b88850472174c1f4835107d6164431384bf09922ea419f85f10726179438b8017007e1b2c16080471611017600280ad00ba0914026c04d0ff1017600280ad015e11dc020c0410c0601360a688b68083058452980030c7e197c32b82410dee017201fc07709d6277a014c04d0009006e10681bf06a900163d7801b000a00fc020802905ca126c26180910c4208dc33b87bb13de282411f82db002e2b4c30e87410056112428181a508ce09ec25c88c10ea5024600d800509861e34047ca2f143a28cc4f781048053010401f886d0066023c28681fd01f608cc01486790d59023e02085af0f1a0fe400d4041800a006c017803f116a1fec4f781e1049202ac03080410936127c17286430ea6143427d807900761ce4404808983a606da030ca8908b5010600d802f01561fec45a8005007e114c301844302d611ec29480410cc61e32020c23f003604cc01f886d00660f7439284890b8a0b9404284db0842135433f401b80821e343d78005007e21b4019806100360b94392809b005e08fc11980fb03561ab402586bb027a066200dc4b708ca14340fe84fb06d61b6438082a10012006c0bb818280c301043c6809b00c204a4031c15d04921c82030c86d006601043c68005039a0b94232809b02ba08fc31787730f06008c5ad82bd16cd010643680330f5e00fc1d380190c920b940cf832304e20574390831f005d009e119802e800b00fc436803300c60104172854f0f1a001438885ad0e29001602082e5007e142c4368033007e01041728005004a23d419f80270e821ff401285610df6)))) (q (q (ReplayFast.packedGroup 6 0x1a3417086550c660c6c0b084ab13de227c058809b00362bcc0e087a3046e05bc3d883fc803709a400d4061808600bc030803c810316f40624043805e010c01e4079884a136c4f140438e6a030c0218079000a020403ec07d05c9020639a808d0e0d01f60138045044e1ae2021c079000a1cd42ab8435143e139c3f287070942010c39184af00fa0204042c0550afe1852021c12907560dd42ce8571010a0a4c021407d804e0cc4505855d07d214a40228597038901e60da8734809b06ac0c94045809a0112035c0db01f9018644e88c9013616ac2d483d9049603c2027c4390876055c2cf404d8282021201bc157035606f2017c03d006e013401780410b92136c030804f00320b941d481eb094222b40938965086d013e02085c90a36141c357804e80c301040ef85cc805f00f40b1804d075200dc01e802f00c20e3417281a900f201ac0af81fb001e0192035c75f071a0b943cc82b30236058405587e90d4201ac38e8231116e059c0a7843b02da1ec429d80e112b901ae0d4806b034a067c03b8347011501ae0d488570379018601b804d0752020c4f3809b047e08c404a80270131013e071806a809b00f40b1804d009e054c1d1806e809f00f401b8005009a00641728061015e026c3d381d3010608fc389812301f2131402580d70d550136031804c802306a4008404d807a00dc027818902a60014026807d03520b941c680ad01360c8c529823f04960b6c0f7803304e214a456180ee80fb0e8c0c4807d05ca01e40fd81090302019403b800f041501f60c483a3071a01f2026c04f000a01340d480f305c901361d18189000a0354172864f0212013407b83e10e7606843854109828e1dea07bc3a3031201f206ac00509ce06241d1880f00fb020c218404f800a013c0d4807d05c9025606a808500f6025203ec0f30f3201861a884a1071a02b419187cb14a60b6c0f7813f08ba1a0422a80611225013e027800480c30edc2c8404f809e1e6403082e501ee01e60fe83ad068201f42c44061871a01e4172806101ef1d7c25280f680c3020c1d6806081ef046c1ce857b0212184203cc7a701361c740568a53047e092412582db00f207bc04282710b2e2b0c0de852901dd0216013821f010a01da01cc0270106087c042807b007201da079c0ad113a28b452985f880c7058c01e4037807a058c01b40118682019400881d4809b06240a981fb009a06fa01bc02f0e6a010401b80630b921abc3e980e380ba226c1d4825d01c500de002802f0e6a02bc031402f807a030c079803d075200bc1bd82e504f600da053c31b029a029a079c03d000a2d540b08a6d0d51039e04180f88187030c0558a5307a229b4170403f87a200fa070c4cb0a75030e1f18b5c811707fc03ec61100ba10b2038c17d03f50046038801080df01040c481fb0862171c0df40638082074c2e6402f87520dec04181a9057606c4218809913d60a8c0d6805d004e039c01740618352097a022c21f010a0114091404d83ba067c03b403d8e5e018401e87ab07f21cbc030803d0f56013403e87a8809b013401e87250f550186045872f007a1eac02680610e4a270a030c04d00de0184031406f80de1e1c1d480c301c20dac01d80f70f850386061804d0eb21144070815302ae1e4c58982a90156019c30140e1837e06f41f481890a5201943c983ed0f61030e01e87ab009a1c943d4406f815e0132008c1ad0021013604580c30e5e013401e81d0809b038404183a906f601343d489c3057606c421889eb0546062401780310239013606180e10e5e00f43d583a9107a0dec04183690aae07340d1804d02ae124c0b487bb0d2208fc29f806f037605dc163842e81c31e1c01e87ab05e2030e397886d01e61c5c397812101e61c5c39780c300020da40704121807a08a2079c0c3007a009c0d98141027601dc0d2818d01e608b40fb8675086a04820d9c12903c503ce0c6822d01e606ca061c72f08a2030c0418027098a078e01380f90246035c11541bb94fa126c1d68157086210dc0de805d067606ea061c717007a1eac04f81a081330ea4100403d813200b43d482050e5e030c04c802d0f5200f43de8716807b026401687a901861cbc0f380010f7608fc456812703d6073c2e7812309b600f411d87ef0756279a04cc5cd0186078c38b80e90e5e09040f3800106d2030c0ae80990c5d078e061872f03ce09e412181e30489018604d824b01560182122c0ab13de0c0a121c1e70e5e22d413c420581861cbc45e81e783ce1c5c3d3872e83cf079c39780c300321ea40f5806384e2018c04d41e78e5e21b40208278827f094404d40c38e5e030c09f81e70ffe1c5a0f3c72f027e000411a83f301860814016813303ce0eac13881e11022174458441e78f5202bc0998759116a22c404d81ef03ce0f6c12582db0cd21874144802b02850816357871701861cbc3ff813f81861cbc4368041040a1e1c1d4825d0b9a172411a85070a362c241ae805d078e038e218813f01c5081605780c38e5e074c061800106d20fcc2e78507132a2c244088897075607d406d80e10e2d030e0e980c30e5d04a6102812884771ea43ac8ac911f106ee0d58b08824306ec0de8153024108ae02586a4843f067c06a4085834a087a03ec55713de01f4135826d010208e203ec86d0aae068438b85270b76005c11f823b00f2) (q (ReplayFast.packedGroup 6 0xb9404380250226000c0b8c7e500d61c1a043c157004a044c05b80f703b205c43fe827280e701742184071969e1c2201ac0910152264a006c087001900a619884a70226009401a401380e60b92006c025005201940d4800d002601c4159408f8226055c012800d02f201b2035c323011d013e027806a829f129c0d140d5875200941b881490b3a15c406a8171029e07a20bcc113004a03fc04c84d1011a148a0b8c09901c6032201ac0ff006a02620b7c4db01fd000e4d2800282d31e2400140bd817a000a00dc01b041d027e00d809e81a7034c00140298052000a060c0c10005021e0438002820b04140014035806a000a0b2c9070005058e2f28002802b006c00a41038206000a0b0c61b0005053e3048002828f07e400141418dde000a09dc7650005027604e800282731d5c00141318036180a091c561000504862518002823f006c0b2411d8442000a08dc70f0005044e15b8002822315b40014025804a000a084c4bd000503fe227800281fb006c14440fb8a26000a07cc44d000503de2a3800281eb2f8c00140f386e6000a078c01b04b503be089800281c71a7400140e189f6000a06cc6950005035e597800281ab2c9c00140cf9296000a065cb17000503264288002818b05e400140c392ee000a05cc01b07c902de4488002816b006c2b940a98a06000a04cc4690005025614a80028127006c14340918a2a000a046c2970005022e14e800280ff119c001407b88da000a03cc44b000501de224800280eb14340014073896e000a031c4b90005013e0018a87089d00360018157004a003401480650d0e004a017c50b0005006e2298003809e00bc39a80770036018c00186f103961aba035c86d0e69006e00d8005000601ac4368063021501ae001886d00d61cd4031807300ea01de383800300c61e5203ac1d30252012a039c08300d7006c029c0af0009010e05b83b4807b033c3ae401b8086000c01e801b147a000c1cc806310da1cd412e84ad0d7a080c02987070d7a25c426989e70195014e031800305de08d435c818f098a146c117811f00f62bc42ef806900a5006e021803d0036000c2ab8ac90752018c436873500d60bbc3838003007a260c2d9872304ae0ca442f862d0e5625ec1bf83f5070616444c78457057d01ae03188110fa5012e09180f90096076a027c86d0005010e017800310da03ea017c003015200f200fc1d70041006e51e800280172c3419a400983e602ea001c0630036000c172851102e21722001c00300120e3401e4009801600f424a843b0036074c01785cf09b6002422f85951441002e00d803d02ae00bc250800983a6173c28384db07e600f4005869306ba204444b827b08be013c1d581f505460364004400b803e011400586b8805f000c000802e803f036c02280fd00961afa001c01b0006263417285110b91000e021801b005e00f40358073000610ec00284a10f9a007c38380ab02c2294c32f807908be01d4533832d07b615944cd81f080eb10ec1ab87b10a5617fa00fc4a106fa008c2ab85bb042608d41f9801f0e460eac01d81390876117c13d82d1110e0d3404985d112bd007e21d8357093a1ec45e5827f0a5605ac173847f0b721642001c005003e1c1c25080ab02c2294c001869b0cae01e402a807702de084410680b9088e177409880750f8e299a03cc4dd09d21154340847f0b6e164203bc33100aa15942ae816f033614f410883810169007e2508235003e0fcc4af85cf112e204426d827b0756271c39183310286070c2b2855d00fe14f40f886610d4101ce0218005161a1caa035c01b008600140e985cf0fa6225c40883ab0191010e017803d0086006a030c9d107e221a2026c141027601da021c0af008610ec026872300c21c1c05681610fd201ac1a882d70b2217f42db87db122501ae25080ad02c21fa43398a530d1610ec3e682ab106a2cf407a85fd0aa60e141fe83bf0b6e086a030c1d30252018435e804b0a6a06e4035895e80c3074c02dc2070089010e05780430e0e128402680ad02c2294c3f480030ce6195c156805b02de03fc02a8253042e16dc340405b8c1e18ec3f48211041a02ec0888b8f11ce0b5c33386810bfa0a0c4eb404d89420a04056813d0286058452988e10d02186419c404383a604a402282070b9e1af43e9804b00d5007e283804c8037010c017803d0036018400f82e503fa016c039849708760b9404d8161015609240e487f90c1e1d7c34d863b007612ec0c18167042202ec23e847b070202d429d407380ca055c09980790ebe05a43cc82710f961fec11f8249047a01ca03cc133116a026c0e0823f0496024411b405b83fa0da402d809b02c20724317875f15e600ec531405b86d20be402d401f871a0da43d3809b064627bc50481610e3a0b6c31781290caa025c57986d302de012c01881c9003e0a4c3af40618086005c017401b808600bc01e8061002e006c24b8493011604cc1ee82e500ca07f403c8a9081170b9424b849306d207f402dc1610c5e055c0328671012e2bcc0b3814f00b6060a00dc0170116006a040c13304e21fec0e083dd13de0894321401b811a020404684f309c628cc18d809b0956122400d8224811b0da42e285c107b20f2c2c585a90329022e0458081154613cc2718a3313de1e4411c408b95220da42e28a6d07b216fc173869f063a) (ReplayFast.packedGroup 6 0xae1728013001605241d481650272032440340258772139427b815d007d0056001800b075200841b48b0d06e20dec395835f01ae09cc154814b0f89002e00a8025001604cc45680250016005400180ab0266126c13881ef04da07044f78131062e05ac033863b008e084405d852b07062b62005c0250042000c005873509360274001800b0e6a0cc458685cf0e56136c154819b0ac9009600a8025034e0b94005802c804b0b940a0800305ca0364007800b018a1d7c009810301c201fc046802500ba1e641cf888a802b0da400a804500722c3409081eb04e204d409683230c460d54171866b0c561864058802b00a60b7407e81430eaa0fac0504039808a00541b48a0901a218cc3268038808b0b940a0800b05ca012400a80450026000c005886d013627bc02b82490f320c0c1548b5a809304840a0875e808b0b94090800b01a61d7c02e8b0d0f310056001800b00421cd424f80d3161a1cac0a082a90e660cc44738b3d093a017c00a84f1060a0c0421280df0839002e001800b09360da40228a1d145e28cc58681a3002b0da4010872b0742199400a4045801601ac022401580060cc400a40458b760084090804506d228745178a33063218d4328803981ba047a010c1210e45002e01083f900420204010800b05ca016401c804900bb000c154849f00ea004c0fe80e104f601fc15f8439064e1b043d8404985ca01d406c80b500fe06842cd80170e1500e61728075002603843d3809b0072022c389823f0d56009c024405980060364007807502a60d6c1cf80cb161e20441bb8273019205f40c8402180160b9400980211466000c090872300ae1cac1548b5b04dd015e0018121001e054c1ad839f01962c3c40881690271008600181210e46127c009807501c205840718039011601fc4af86bd0b360ec401083dd11ae23542e287070b521b0c05c88b9099a14e2010c0030026038c0b0895f07620484391807d0e0e2c342d684cd01e1002e2dd81c70016061401082e480a7000c0f5849b13de2824119860c809f000c24d81eb09de22b4135810717b501360a680ba8097000c49582e10c9a019c08f402d805a1cd2010c0030aae004c03a80ef01c207f406c808d02ca16041a48069004100b604e802d0b9900460088a06808b000c198849b02020f745178a1d146623544cd84250b1604ac2058a5d142d00e603c807e802b0aa400a402f800614c41b0849b130a260c22084c6804b166c03b8992802f009c0224011975a23ea001c0170022000c02080370032015c012802f04ca1f8c08c81ad086610c41a582cd01ed0096020802504f100de04885c8805f01040ab81bf006e01743494003802e004400181628053051404340038006001443680af00521c1c12b8219030e18b408783bf02a100a60e785cf010e036c07340258006014a008c00300a6004200dc363025209da008c01702260044027801b00521cd43af802505ca08740f588ad013604fc124824b0cf6136c561876d00f500a600182f1000900960ab802500ca06a410a401b80ae028c089801b0e6a1e9c025871c803700a4001802f05ca001400d8a2d125600e2025c0270006009409780ce80730c8c50e84a701360c6c12586990af2102c29e819c8053000c08580048037000c0028723064602b4516892b143a045417086a90cde18e40a682ad140e02ea008c003002e0ae4014815700ae028c0028039075a00ec05e801105ca006c0258003000a013402c8691044603ea02cc09f0e250136383872b0b5a0d442e183cf07be02b421f89c880730ae4089802500720044172801b00060014025c059053500e601d83ad025200e410381230d6d00a6001801710da1cd4014870704ae0a6c12c4029800621b439a80830536009c0ec804a802f000c0028017011e02bc001800102ae01340a0872300520b92026c05702c6000c0008005009a073c056870702ba02f407b87e9021a1cac13d85fd1225013608e8003000a02f4395804d122609ec07b404d809a058c001800507920f4c061895f028a1c1c34180ad05c2057408640a582820b92047c0030002001401287350226026403f827b09b60f5447e861680e30eec12a8af71415015e0ab818b011d005e00180170002015c3958325000600140128113015e06bc38381cf0236072c2e640178006001400b87350b4e05bc30b406d84f601ea006c7a70e15000e038800301f22c341598157004a044c05b80fb00da05cc0d5857102760034064810901221ae4349400d80e2055c0018025022602dc58680f9056603ec0b98571027601b400683690d7e0bcc04b80a5113605dc2e680e90fe501c60018071029203fc043c09101520492038c00d00062c34090814105ca072c043827900e1021e17285cd117a0272038c0570eaa1c4c0cb821901d603b4458400d82c6000e0278071000600340ab80870b6205e4047c1750221021e0128113016e048400683a902ae05e40478099022219c41598273017e05ea006c2f9001901c6001804f010e1cd403880d58f4e1c72043c07101f2021c17284ef02e1021e0ab802500ca0be403680e505660e7c1ad870902b208244868199027101c60438157022605e4038408782ae019417c8071804a01b409080b70ce201c415940038006021c38e87a70e69021e02780868007000c0128113016e0352001c04f005e))) (q (q (ReplayFast.packedGroup 5 0x24340138129025e006c13a8390802700740098015000e003c00280030106008400f8041006e1724054895f076201cc34183ad0d160064391401f8106007a010c0830e560e8c00f815300dd007e00189710e0e073c01485ce803b004c00a8007000a000c05680af093600741be8023003e073c38384410d0619140ae88e10fd219942fe891300c2008415488b1022e04da010c00504f61c8c04980630076051c20881ed026d007e00e85cf09b6000c002849b06020d4402a868302ba010c16d83bb070d00760028003015a0074057849b0d06057434588e10fa21fa4332866d0c6e02ec0b3816d003e1c8c1988021039e1c1c03882db084607b45b881168043000c00283310b9e030c26d809112be05fc2ae83b1010a14ac20882e0803f000c002868b09360ae4031803b0556060c59e81e10bfa007c0e787070aa60b6c1c2830107fa13c4049813c803f173c06184db0122257c2b283b1065a0b8200ec005015e155c0e585cd039e00bc3834013802a0046069800f815e0012005c02700b5001e0528009002a0004005800700060014436809705ca004c00e800f0042009401e8799093e0aa40ae88e10fa218643448b1b002209ec1d8810500f5001e00480150002002c00382e510da06a400f40258746054c587401f801203840aa80ee802b1cd400282f102160012005c2e502820024005801f00020014001886d05ca004c00a814b003a008401e849f015e00943cc8683015a0d4415487cb088a1a2c47083fb0c320ec458d810500d900560018005002621b41728015004200f4369849f015e057434180ad0d16238430c80250f320aa458d801104f60ec407a807a804b020c0d483a3031210c2010c2f1000900561d6803b002a1ada00fc735000a0bc4005401d800606a41a083ad057a10b40c4802280330aa4008401580620eb404a87c2801b00143aa870b06a22722005c2e50282000c00482e500ea004c0fe80e100160034139815501de160c0d4801500760eb415e881b004616c4066838f085d0056004800306220a840db82ed003d00360018031003a02240c1400b800a002400085270e6900160028009801a000c005814907520dec064801905ca030402083750b2a279c01a825d01ae1acc004815b00a22b940c8400d8006048400780090056126c0058369098600343af886d0136057c12587990552019c5ad87d10c5e2604174400d80560024090800b02920ea41b480c701ae0dec4f386b30192056c2d8869113c211d40a7800c8013002400583a904ba035c35e80f30292032404e80c28013005439a80210056287451a83d105c218e43268003004a047c055816b0011) (ReplayFast.packedGroup 3 0x2400040038986000a00fcbdb000500764348004803702b40024019942a000a00bc9130009005624d8002801b004c00a80d50012000c0028013000e126c1be8001010602b44368a2d1256287435481e5009605341548ba9001a14cc1d6803b022a2e44066400b801200540098001010621b40138129025e005c00586d2802f00240028003002600040418027025e001c436812906a202b4516892b03ca164400b859b040e09cc04d8099087a018c3474015800a001c05680150f3228b44958a1d05c218e402687f8802b00240098001010621b41d18189002a004c06a8005000e02b4516892b143a029c098401582a6)) (q (ReplayFast.packedGroup 2 0x542e484db027d00160088003801e001c00a8013000200243dd81eb04e2002c0278107003e138427881270036000c002815d0cf62b0c17087e9003219ac3af8093075a00ec00b80cd076602cc00e400b820e08fc0f5886d003e13bc3cc818902a6000c0198ac312410026007800b0019001634180048003) (ReplayFast.packedGroup 0 0x1e004c003800503d6000443680030082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479482 : (runProg 6 (evenMask 217) (s2479482,get4 s2479482 0) p2479482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h26 h27 h30 h33 h44 h58 h59 h60 h64 h84 h92 h96 h110 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u76 := (R (R (R u92 (R (R Z1443 u90 90) u91 91) 92) u96 96) u124 124)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u12 := (R u76 Z546 76)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479482 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1227 84),Z2411,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u7 Z342 7),Z1726,(R (R Z2620 u59 59) u179 179),Z3689⟩,⟨Z705,(R u37 Z1908 37),Z2783,Z4013⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2185,Z2907,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1481,(R (R Z2459 u64 64) u176 176),Z3372⟩,⟨(R u65 Z424 65),Z1760,(R u60 Z2658 60),Z3825⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1997 71) 101),Z2802,(R Z4066 u96 96)⟩,⟨Z1080,Z2254,(R u121 Z3036 121),Z4149⟩⟩,⟨⟨Z284,(R u27 Z1554 27),(R u57 Z2499 57),Z3446⟩,⟨(R u76 Z526 76),(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37),Z3926⟩,⟨(R u76 Z795 76),Z2054,Z2834,Z4088⟩,⟨(R u7 Z1137 7),(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1594,Z2573,Z3551⟩,⟨Z644,(R u37 Z1879 37),Z2757,Z3974⟩,⟨(R u26 (R u18 Z873 18) 26),(R u121 Z2102 121),(R (R Z2883 u64 64) u184 184),Z4113⟩,⟨Z1182,Z2348,Z3245,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1282 u90 90) u91 91),Z2420,Z3320⟩,⟨(R u71 Z363 71),(R (R Z1737 u2 2) u33 33),Z2642,Z3752⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),Z2790,Z4052⟩,⟨Z1032,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2911,Z4135⟩⟩,⟨⟨Z141,(R Z1495 u125 125),Z2471,Z3386⟩,⟨(R Z436 u74 74),Z1773,Z2674,Z3870⟩,⟨Z761,Z2022,Z2806,(R Z4070 u96 96)⟩,⟨(R (R Z1100 u30 30) u150 150),(R u76 Z2262 76),(R u57 Z3110 57),Z4154⟩⟩,⟨⟨Z289,(R u27 Z1558 27),(R u121 Z2519 121),Z3488⟩,⟨(R u92 (R u76 Z591 76) 92),Z1846,(R u37 Z2714 37),Z3936⟩,⟨(R Z808 u96 96),Z2059,Z2841,Z4096⟩,⟨(R u7 Z1146 7),Z2330,(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1614,(R (R Z2591 u82 82) u122 122),Z3635⟩,⟨Z652,(R u101 Z1889 101),Z2765,Z3979⟩,⟨(R u27 Z928 27),Z2117,Z2887,Z4117⟩,⟨Z1196,Z2382,(R Z3258 u125 125),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2433,Z3324⟩,⟨(R u71 Z369 71),Z1752,Z2646,Z3757⟩,⟨(R u7 Z722 7),(R u101 Z1938 101),Z2794,Z4056⟩,⟨Z1056,Z2217,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4140⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z1499 u125 125),(R Z2484 u110 110),Z3413⟩,⟨(R (R u10 (R Z462 u2 2) 10) u12 12),Z1799,(R u84 Z2680 84),Z3908⟩,⟨Z773,Z2028,Z2811,(R Z4074 u96 96)⟩,⟨Z1112,Z2276,(R u57 Z3117 57),Z4160⟩⟩,⟨⟨Z293,Z1563,(R u121 Z2532 121),Z3496⟩,⟨(R Z621 u5 5),Z1866,(R u101 Z2729 101),(R Z3965 u96 96)⟩,⟨(R u18 (R u1 Z821 1) 18),(R u57 Z2067 57),Z2855,Z4104⟩,⟨(R u71 Z1165 71),Z2339,(R (R Z3210 u110 110) u122 122),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2600,Z3647⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 Z1896 101),Z2769,Z4005⟩,⟨(R u84 Z944 84),Z2145,Z2891,Z4121⟩,⟨(R Z1203 u20 20),Z2389,(R Z3263 u125 125),(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1470 u25 25) u30 30) u157 157),Z2444,Z3351⟩,⟨(R u10 (R u1 Z389 1) 10),Z1756,Z2650,Z3820⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1971 7) 37),Z2798,Z4060⟩,⟨Z1064,Z2221,(R u121 Z2942 121),Z4145⟩⟩,⟨⟨(R u84 Z186 84),Z1546,Z2488,Z3425⟩,⟨(R u27 Z512 27),Z1818,(R u84 Z2689 84),Z3919⟩,⟨(R Z780 u12 12),Z2034,Z2829,Z4080⟩,⟨(R Z1127 u82 82),(R u37 Z2285 37),Z3129,Z4167⟩⟩,⟨⟨(R u7 Z305 7),Z1568,(R u18 Z2554 18),Z3524⟩,⟨Z632,Z1870,(R Z2748 u125 125),Z3970⟩,⟨(R u65 Z851 65),(R u57 Z2080 57),Z2862,Z4108⟩,⟨(R u71 Z1172 71),Z2343,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z1172 71)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3665⟩,⟨(R (R Z701 u74 74) u110 110),(R u101 (R Z1904 u69 69) 101),Z2776,Z4009⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z2168 u74 74) u110 110) u122 122),Z2897,Z4125⟩,⟨(R u84 Z1215 84),Z2404,Z3304,(R u84 Z1215 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1232 u96 96),Z2412,Z3317⟩,⟨(R u7 Z343 7),Z1729,Z2627,Z3745⟩,⟨(R u7 Z707 7),(R u37 Z1909 37),Z2784,Z4015⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2188,Z2908,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1485,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3382⟩,⟨(R u65 Z428 65),Z1761,Z2659,Z3854⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z2803,(R Z4067 u96 96)⟩,⟨(R u18 Z1083 18),(R u76 Z2256 76),(R u121 Z3037 121),Z4151⟩⟩,⟨⟨Z285,Z1555,(R u57 Z2503 57),Z3469⟩,⟨(R Z545 u91 91),(R (R Z1843 u44 44) u164 164),(R u37 Z2706 37),Z3928⟩,⟨(R u76 Z797 76),Z2055,Z2836,Z4090⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1595,Z2579,Z3613⟩,⟨(R Z646 u69 69),(R u37 Z1880 37),Z2758,Z3975⟩,⟨(R u26 (R u18 Z882 18) 26),(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184),Z4114⟩,⟨Z1184,Z2349,Z3246,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1358 27),Z2427,Z3321⟩,⟨(R u71 Z365 71),Z1749,Z2643,Z3753⟩,⟨(R u7 Z716 7),(R u101 Z1932 101),Z2791,Z4053⟩,⟨(R Z1046 u5 5),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2923 57),Z4136⟩⟩,⟨⟨(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R Z1496 u125 125),Z2480,Z3388⟩,⟨(R u26 (R u10 Z446 10) 26),(R (R Z1787 u3 3) u33 33),Z2676,Z3871⟩,⟨Z762,Z2023,Z2807,(R Z4071 u96 96)⟩,⟨Z1105,(R u76 Z2264 76),(R u57 Z3111 57),Z4156⟩⟩,⟨⟨Z290,(R u27 Z1559 27),(R u121 Z2523 121),Z3489⟩,⟨(R u92 (R u76 Z592 76) 92),Z1848,(R u37 Z2716 37),Z3938⟩,⟨Z811,Z2060,Z2843,Z4100⟩,⟨(R u7 Z1148 7),Z2332,(R (R Z3206 u122 122) u125 125),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2592 u82 82) u122 122),Z3641⟩,⟨(R u10 Z653 10),(R u101 Z1891 101),Z2766,Z4001⟩,⟨(R u27 Z932 27),(R u10 Z2124 10),Z2888,Z4118⟩,⟨Z1197,Z2383,(R Z3259 u125 125),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2434,Z3325⟩,⟨(R u71 Z370 71),Z1753,Z2647,Z3774⟩,⟨(R u7 Z723 7),(R Z1957 u110 110),Z2795,Z4057⟩,⟨Z1058,Z2218,(R u121 Z2936 121),Z4141⟩⟩,⟨⟨(R u76 Z182 76),Z1534,(R Z2485 u110 110),Z3415⟩,⟨Z493,Z1813,(R u84 Z2683 84),(R Z3910 u96 96)⟩,⟨Z774,Z2029,Z2813,(R Z4075 u96 96)⟩,⟨(R Z1123 u82 82),(R u37 Z2278 37),(R u57 Z3118 57),Z4161⟩⟩,⟨⟨(R Z295 u69 69),(R u27 Z1564 27),Z2541,Z3500⟩,⟨(R Z625 u5 5),Z1867,(R u101 Z2732 101),Z3967⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),Z2857,Z4105⟩,⟨(R u71 Z1167 71),Z2340,Z3211,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1692 65) 101),Z2606,Z3651⟩,⟨Z680,(R u101 Z1898 101),Z2770,Z4006⟩,⟨(R u84 Z947 84),(R (R Z2164 u110 110) u122 122),Z2892,Z4122⟩,⟨(R Z1205 u20 20),Z2392,Z3292,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1472 u25 25) u30 30) u157 157),Z2450,Z3352⟩,⟨(R u10 (R u1 Z392 1) 10),Z1757,(R u60 Z2652 60),Z3821⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1973 7) 37),Z2799,Z4061⟩,⟨Z1067,Z2250,(R u121 Z2943 121),Z4146⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z1547 u90 90) u96 96),(R u57 Z2490 57),Z3427⟩,⟨(R (R Z515 u3 3) u12 12),Z1819,(R u84 Z2692 84),Z3920⟩,⟨(R u76 Z785 76),Z2048,Z2830,Z4083⟩,⟨(R Z1128 u82 82),(R u37 Z2287 37),Z3158,(R Z1128 u82 82)⟩⟩,⟨⟨(R u7 Z306 7),Z1569,(R u18 Z2557 18),Z3525⟩,⟨Z635,(R u37 Z1873 37),Z2753,Z3971⟩,⟨(R Z859 u82 82),(R u121 Z2093 121),Z2863,Z4109⟩,⟨(R u71 Z1174 71),Z2344,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1712,(R (R Z2616 u59 59) u179 179),Z3666⟩,⟨(R Z702 u110 110),Z1905,Z2778,Z4010⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z2169 u74 74) u110 110) u122 122),Z2899,Z4128⟩,⟨(R u84 Z1220 84),Z2406,(R (R Z3312 u96 96) u124 124),(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1279 121),Z2414,Z3318⟩,⟨(R u7 Z344 7),(R (R Z1734 u2 2) u33 33),Z2633,Z3746⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z2786,Z4016⟩,⟨Z1023,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2909,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1487,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3384⟩,⟨(R u65 Z430 65),Z1763,(R u60 Z2661 60),Z3866⟩,⟨Z754,(R u101 (R u71 Z2000 71) 101),Z2804,(R Z4068 u96 96)⟩,⟨(R u18 Z1088 18),(R u76 Z2258 76),(R u121 Z3039 121),Z4152⟩⟩,⟨⟨Z287,Z1556,(R Z2511 u33 33),Z3471⟩,⟨(R u92 (R u76 Z580 76) 92),(R (R Z1844 u44 44) u164 164),(R u37 Z2710 37),Z3930⟩,⟨Z799,Z2056,Z2837,Z4092⟩,⟨(R u7 Z1141 7),(R u101 Z2320 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1600 u91 91) u96 96),(R Z2588 u122 122),Z3632⟩,⟨(R Z647 u69 69),(R u37 Z1885 37),Z2762,Z3976⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184),Z4115⟩,⟨Z1186,Z2351,Z3247,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2430,Z3322⟩,⟨(R u71 Z367 71),Z1750,Z2644,Z3754⟩,⟨(R u7 Z719 7),(R u101 Z1934 101),Z2792,Z4054⟩,⟨Z1051,Z2201,(R u57 Z2924 57),Z4138⟩⟩,⟨⟨(R u76 Z178 76),(R Z1497 u125 125),(R Z2482 u110 110),Z3390⟩,⟨(R u26 (R u10 Z450 10) 26),(R (R Z1788 u3 3) u33 33),(R u84 Z2677 84),Z3898⟩,⟨Z768,Z2025,Z2808,(R Z4072 u96 96)⟩,⟨Z1106,(R u76 Z2267 76),(R u57 Z3112 57),Z4157⟩⟩,⟨⟨Z291,(R u27 Z1560 27),(R u121 Z2525 121),Z3491⟩,⟨(R u76 (R Z594 u74 74) 76),Z1855,(R u37 Z2719 37),Z3961⟩,⟨(R u18 (R u1 Z814 1) 18),Z2061,Z2847,Z4102⟩,⟨(R u7 Z1149 7),Z2333,(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2593 u82 82) u122 122),Z3644⟩,⟨(R u10 Z659 10),(R u101 Z1892 101),Z2767,(R Z4002 u96 96)⟩,⟨(R u27 Z935 27),(R u10 Z2135 10),Z2889,Z4119⟩,⟨Z1198,Z2385,(R Z3260 u125 125),Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1468 u25 25) u30 30) u157 157),Z2435,Z3327⟩,⟨Z386,Z1754,Z2648,Z3813⟩,⟨(R u7 Z725 7),Z1958,Z2796,Z4058⟩,⟨Z1060,Z2219,(R u121 Z2937 121),Z4142⟩⟩,⟨⟨(R u84 Z183 84),Z1535,Z2486,Z3420⟩,⟨(R u27 Z505 27),Z1814,Z2685,Z3914⟩,⟨Z778,Z2030,Z2815,(R Z4077 u96 96)⟩,⟨(R Z1124 u82 82),(R u37 Z2281 37),(R u57 Z3123 57),Z4163⟩⟩,⟨⟨(R Z296 u69 69),(R u27 Z1565 27),(R u18 Z2548 18),Z3501⟩,⟨Z628,Z1868,(R u101 Z2736 101),Z3968⟩,⟨(R u1 Z827 1),(R u57 Z2074 57),Z2858,Z4106⟩,⟨(R u71 Z1169 71),Z2341,Z3231,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1698 65) 101),Z2607,Z3661⟩,⟨(R Z699 u74 74),(R u101 Z1899 101),Z2771,Z4007⟩,⟨(R u84 Z950 84),(R (R (R Z2166 u74 74) u110 110) u122 122),Z2893,Z4123⟩,⟨(R u84 Z1209 84),Z2394,Z3293,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1474,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3353⟩,⟨(R u10 (R u1 Z396 1) 10),Z1758,Z2653,Z3823⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),Z2800,Z4063⟩,⟨(R Z1072 u69 69),Z2251,(R u121 Z2944 121),Z4147⟩⟩,⟨⟨Z247,(R (R Z1552 u90 90) u96 96),(R u57 Z2493 57),Z3430⟩,⟨(R u76 Z520 76),Z1830,(R Z2694 u124 124),Z3922⟩,⟨Z788,Z2051,Z2832,Z4084⟩,⟨(R u7 Z1132 7),(R u37 Z2290 37),Z3166,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u27 Z1571 27),(R u18 Z2560 18),Z3545⟩,⟨Z637,(R u37 Z1875 37),Z2754,Z3972⟩,⟨(R u26 (R u18 Z869 18) 26),(R u121 Z2096 121),(R (R Z2880 u64 64) u184 184),Z4110⟩,⟨(R u71 Z1175 71),Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1723,(R (R Z2618 u59 59) u179 179),Z3668⟩,⟨(R (R Z703 u74 74) u110 110),(R u37 Z1906 37),Z2780,Z4011⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2170,Z2902,Z4129⟩,⟨(R u84 Z1221 84),Z2408,(R (R Z3313 u96 96) u124 124),(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),Z2418,Z3319⟩,⟨(R u71 Z362 71),(R (R Z1735 u2 2) u33 33),Z2641,Z3747⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),Z2788,(R Z4050 u96 96)⟩,⟨Z1028,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2910,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1490,Z2467,Z3385⟩,⟨(R u65 Z431 65),Z1765,(R u60 Z2664 60),Z3868⟩,⟨Z758,Z2011,Z2805,(R Z4069 u96 96)⟩,⟨(R u18 Z1089 18),Z2260,(R u57 Z3106 57),Z4153⟩⟩,⟨⟨Z288,Z1557,(R u121 Z2516 121),Z3472⟩,⟨(R u92 (R u76 Z589 76) 92),Z1845,(R u37 Z2712 37),Z3932⟩,⟨(R u76 Z802 76),Z2057,Z2839,Z4094⟩,⟨(R u7 Z1145 7),(R (R Z2325 u110 110) u125 125),Z3199,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1604 u91 91) u96 96),(R (R Z2589 u82 82) u122 122),Z3633⟩,⟨(R Z651 u69 69),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2764,Z3978⟩,⟨Z917,Z2112,Z2886,Z4116⟩,⟨Z1191,Z2354,Z3255,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2432,Z3323⟩,⟨(R u71 Z368 71),Z1751,Z2645,Z3756⟩,⟨(R u7 Z720 7),(R u101 Z1937 101),Z2793,Z4055⟩,⟨Z1054,Z2214,(R u57 Z2926 57),Z4139⟩⟩,⟨⟨(R u84 Z179 84),(R Z1498 u125 125),(R Z2483 u110 110),Z3412⟩,⟨(R u26 (R u10 Z459 10) 26),(R (R Z1791 u3 3) u33 33),Z2679,Z3902⟩,⟨Z772,Z2026,Z2810,(R Z4073 u96 96)⟩,⟨Z1110,(R Z2270 u124 124),(R u57 Z3116 57),Z4158⟩⟩,⟨⟨Z292,Z1562,(R u121 Z2529 121),Z3495⟩,⟨Z599,Z1865,(R Z2722 u181 181),Z3964⟩,⟨(R u18 (R u1 Z817 1) 18),Z2064,Z2850,Z4103⟩,⟨(R u71 Z1163 71),Z2335,(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3645⟩,⟨(R u10 Z665 10),(R u101 Z1895 101),Z2768,Z4004⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2890,Z4120⟩,⟨Z1202,Z2388,(R Z3261 u125 125),Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1469 u25 25) u30 30) u157 157),Z2439,Z3328⟩,⟨Z387,Z1755,(R u60 Z2649 60),Z3816⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z2797,Z4059⟩,⟨Z1062,Z2220,(R u121 Z2938 121),Z4143⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1536,(R Z2487 u110 110),Z3424⟩,⟨(R u27 Z509 27),Z1817,(R u84 Z2686 84),Z3916⟩,⟨(R Z779 u12 12),Z2031,Z2824,(R Z4078 u96 96)⟩,⟨(R Z1125 u82 82),(R u37 Z2284 37),(R u57 Z3124 57),Z4164⟩⟩,⟨⟨(R u7 Z304 7),(R u27 Z1566 27),(R u18 Z2551 18),Z3505⟩,⟨Z631,Z1869,(R u101 Z2742 101),Z3969⟩,⟨(R u65 Z849 65),(R u57 Z2076 57),Z2859,Z4107⟩,⟨(R u71 Z1171 71),Z2342,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1703 65) 101),Z2613,Z3663⟩,⟨(R (R Z700 u74 74) u110 110),(R u101 Z1901 101),Z2773,Z4008⟩,⟨(R Z969 u91 91),(R (R Z2167 u74 74) u122 122),Z2896,Z4124⟩,⟨Z1212,Z2401,Z3298,Z1212⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1479,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3359⟩,⟨(R u1 Z398 1),Z1759,(R u60 Z2655 60),Z3824⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),Z2801,Z4064⟩,⟨Z1076,(R u76 Z2253 76),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4148⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1553,(R u57 Z2497 57),Z3445⟩,⟨(R u76 Z523 76),(R (R Z1839 u44 44) u164 164),Z2700,Z3924⟩,⟨(R u76 Z791 76),Z2052,Z2833,Z4086⟩,⟨(R u7 Z1135 7),(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1572 27),(R (R Z2562 u58 58) u178 178),Z3547⟩,⟨Z641,(R u37 Z1876 37),Z2755,Z3973⟩,⟨(R u18 Z871 18),(R u121 Z2100 121),(R (R Z2881 u64 64) u184 184),Z4112⟩,⟨Z1177,Z2346,Z3244,Z1177⟩⟩,⟨⟨(R u7 Z341 7),Z1724,(R (R Z2619 u59 59) u179 179),Z3670⟩,⟨(R (R Z704 u74 74) u110 110),(R u37 Z1907 37),Z2781,Z4012⟩,⟨(R u84 Z1006 84),Z2183,Z2906,Z4130⟩,⟨Z1224,Z2409,(R (R Z3315 u96 96) u124 124),Z1224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479482 ok2479482)
