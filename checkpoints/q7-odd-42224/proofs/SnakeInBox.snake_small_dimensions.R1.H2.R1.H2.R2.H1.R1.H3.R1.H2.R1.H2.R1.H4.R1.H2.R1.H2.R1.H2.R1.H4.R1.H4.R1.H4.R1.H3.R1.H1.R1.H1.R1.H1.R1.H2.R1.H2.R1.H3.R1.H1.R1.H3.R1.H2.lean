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
private def s2424421 : Store4 := (node (node (node (node (node (lf 286739) (lf 132503030833297) (lf 140202833862815) (lf 3293455)) (node (lf 10805715085) (lf 1153025970829394080) (lf 9076870068535266164902) (lf 14228185172)) (node (lf 103364630364300) (lf 1053962173398220994) (lf 139104127590605) (lf 1695939)) (node (lf 32438613270563) (lf 47834326425623) (lf 8523849851) (lf 32438613270563))) (node (node (lf 1237127) (lf 67074169061402) (lf 53332488618016) (lf 3309867)) (node (lf 12013756563) (lf 112713432342661) (lf 132506789404873) (lf 14362001432)) (node (lf 14966595743) (lf 909391) (lf 69826438324327) (lf 131954818023496)) (node (lf 3288703019) (lf 123709622509781) (lf 17181941996) (lf 3288703019))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 13060772241828668530722) (lf 3244363)) (node (lf 5838725143) (lf 7896134315035445444742) (lf 16040960235) (lf 125354795368476)) (node (lf 10805813393) (lf 132506252353741) (lf 1974385) (lf 16913129596)) (node (lf 4228259887) (lf 122060489244826) (lf 1153061708313116862) (lf 4228259887))) (node (node (lf 1695889) (lf 12819325087) (lf 129757741859012) (lf 3309933)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 68726792429645) (lf 138550008840236)) (node (lf 368675) (lf 14698586323) (lf 9445818463007429755056) (lf 125359358771296)) (node (lf 1450033) (lf 105181121517887267174711324) (lf 3219847) (lf 1450033)))) (node (node (node (lf 1335429) (lf 16174686353) (lf 140202699579551) (lf 3211543)) (node (lf 11879587985) (lf 1859779) (lf 7047274597) (lf 15436144742)) (node (lf 4228128799) (lf 6241755205) (lf 9298240007368016167116) (lf 15302418532)) (node (lf 102816082665643) (lf 51682885550102) (lf 8523833451) (lf 102816082665643))) (node (node (lf 40133852274697) (lf 105015911211163) (lf 141302345441441) (lf 3244351)) (node (lf 237587) (lf 125908377247941) (lf 16175145189) (lf 16107044888)) (node (lf 14966579351) (lf 1958095) (lf 132507192090855) (lf 14228774996)) (node (lf 97318390292621) (lf 123159866687700) (lf 140754468831420) (lf 97318390292621))) (node (node (lf 112711552966797) (lf 139100905906333) (lf 15772475619) (lf 3178833)) (node (lf 2214797335) (lf 44535120453701) (lf 1941613) (lf 139648446742556)) (node (lf 1008894837821505680) (lf 132505178546321) (lf 508967238280806448) (lf 123159530176596)) (node (lf 7449468971) (lf 68725718605909) (lf 17249067261) (lf 7449468971))) (node (node (lf 1695903) (lf 140200551866543) (lf 61029942616103) (lf 3342703)) (node (lf 120409073901723) (lf 745551) (lf 132507057873125) (lf 12482895930)) (node (lf 1368103) (lf 1744981) (lf 8188084306) (lf 139653010145376)) (node (lf 1369155862660497452) (lf 69825498701911) (lf 3285391) (lf 1369155862660497452)))) (node (node (node (lf 1335443) (lf 4228177943) (lf 1843297) (lf 3178785)) (node (lf 1204243) (lf 55531042054213) (lf 7047274569) (lf 10469212184)) (node (lf 6375596059) (lf 15906513101) (lf 9298226494919463764140) (lf 17047249022)) (node (lf 102816082649251) (lf 122610110881943) (lf 2072701) (lf 102816082649251))) (node (node (lf 13490004101) (lf 855787295844155546) (lf 9445746397715736690848) (lf 3195205)) (node (lf 696349) (lf 8412634141899923931268) (lf 7449976939) (lf 102265050841116)) (node (lf 53328528793625) (lf 62128917192781) (lf 132507192058031) (lf 15034081376)) (node (lf 846773498580123788) (lf 1794139) (lf 69827176546398) (lf 846773498580123788))) (node (node (lf 385041) (lf 4228341791) (lf 7315693667) (lf 3277149)) (node (lf 17593863946248) (lf 468418346611163144) (lf 68726792478821) (lf 11543371820)) (node (lf 811043) (lf 8855446076609906966672) (lf 141303419363537) (lf 138552693194836)) (node (lf 12819243183) (lf 53332555767837) (lf 141304224686305) (lf 12819243183))) (node (node (lf 2214731785) (lf 1564833) (lf 495453140528414790) (lf 1105944)) (node (lf 981886983952621714) (lf 1695949) (lf 130307900350637) (lf 123157785346106)) (node (lf 1324114368627269666) (lf 119311307530437) (lf 1859795) (lf 139653278580836)) (node (lf 1450159) (lf 69825364418591) (lf 3178761) (lf 1450159)))) (node (node (node (lf 13221568645) (lf 1531963) (lf 53332555735073) (lf 3227943)) (node (lf 1812127763) (lf 1459221260487163973) (lf 7584161865) (lf 13422362648)) (node (lf 3468267126628559306774) (lf 1695823) (lf 69826572574827) (lf 117661166649416)) (node (lf 1053937981860438178) (lf 9076798002144061571222) (lf 8389607516) (lf 1053937981860438178))) (node (node (lf 1207006484530167821) (lf 12685107357) (lf 7181475939) (lf 3227975)) (node (lf 47830433718291) (lf 1468220762757857351) (lf 8255299691) (lf 13892812828)) (node (lf 10625473221738958618640) (lf 62127843385361) (lf 140203773452463) (lf 15436734566)) (node (lf 1062952877763674252) (lf 6376087579) (lf 140203773386943) (lf 1062952877763674252))) (node (node (lf 1216014783430770704) (lf 8523341871) (lf 130307766132933) (lf 3277151)) (node (lf 10404368998033204142098) (lf 110514274869385) (lf 62129722662957) (lf 123156845821996)) (node (lf 12013854883) (lf 6107619411) (lf 9445818464107210014896) (lf 126458199326806)) (node (lf 12819226791) (lf 68725718556749) (lf 1157564759124345056) (lf 12819226791))) (node (node (lf 5436088337) (lf 1548449) (lf 9076870068535266394310) (lf 1597575)) (node (lf 88521223397517) (lf 1925327) (lf 132507057823917) (lf 138550948364346)) (node (lf 1035923583015338118) (lf 14295908548) (lf 17114783975) (lf 138554572243056)) (node (lf 11879686289) (lf 123710025195735) (lf 3162383) (lf 11879686289))))) (node (node (node (node (lf 17314365458) (lf 1450129) (lf 140202699612375) (lf 3326223)) (node (lf 11879456909) (lf 1614019) (lf 9076870067985174806694) (lf 14362402902)) (node (lf 103364831715468) (lf 5436448837) (lf 139104127590573) (lf 14228676692)) (node (lf 58827831877675) (lf 51682885648454) (lf 8389615723) (lf 58827831877675))) (node (node (lf 1368199) (lf 549473243359428634) (lf 123710025179345) (lf 3178801)) (node (lf 945853788618670227) (lf 125908377215173) (lf 16175145191) (lf 15033171992)) (node (lf 10671579287) (lf 1712335) (lf 110620845065368920025317422) (lf 138551887888456)) (node (lf 7315234859) (lf 119311441764553) (lf 140754468831420) (lf 7315234859))) (node (node (lf 112711552868493) (lf 12684992669) (lf 15504023779) (lf 3260747)) (node (lf 10256777031044749778962) (lf 8486430125394151096454) (lf 15906726059) (lf 126454307012636)) (node (lf 123705863938193) (lf 132505178579089) (lf 62129856946257) (lf 17046683727)) (node (lf 7449485359) (lf 53332555817045) (lf 1148553160883421374) (lf 7449485359))) (node (node (lf 1302663) (lf 17114325179) (lf 129757943210180) (lf 3211631)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 68726792429613) (lf 139649520484396)) (node (lf 827427) (lf 14295916691) (lf 1007715) (lf 126458870415456)) (node (lf 62125695688749) (lf 1826911) (lf 3227907) (lf 62125695688749)))) (node (node (node (lf 1597573) (lf 12550824099) (lf 8265145767599913156766) (lf 3195163)) (node (lf 14027071633) (lf 1613893) (lf 57731273498697) (lf 16107233392)) (node (lf 6375612447) (lf 7315628109) (lf 9298240007368016167084) (lf 15436636262)) (node (lf 129204361732267) (lf 423386199232135190) (lf 8523833435) (lf 129204361732267))) (node (node (lf 145137145610249) (lf 102816351084699) (lf 1153045214564909264) (lf 3277119)) (node (lf 696339) (lf 117111747289221) (lf 15638241481) (lf 16912449560)) (node (lf 14966841503) (lf 1712209) (lf 140203907735787) (lf 14362001487)) (node (lf 130304007577771) (lf 119311374647496) (lf 2089087) (lf 130304007577771))) (node (node (lf 918820095555379332) (lf 1135011022429847708) (lf 15504007331) (lf 3227987)) (node (lf 1677910025) (lf 468418346611163204) (lf 62129722712165) (lf 102266124582956)) (node (lf 1335331) (lf 132506252353681) (lf 508967238012370992) (lf 125358553464916)) (node (lf 4228243495) (lf 68725718605853) (lf 141304358904033) (lf 4228243495))) (node (node (lf 1695919) (lf 140200551866527) (lf 57731273252903) (lf 3252619)) (node (lf 120409073868947) (lf 876623) (lf 139104396091627) (lf 13893058618)) (node (lf 3154436131) (lf 6241820755) (lf 2023651) (lf 126459138850916)) (node (lf 11879702701) (lf 53332690001951) (lf 3293443) (lf 11879702701)))) (node (node (node (lf 1597587) (lf 507942) (lf 53332690051153) (lf 3178789)) (node (lf 188435) (lf 55531042086981) (lf 7584161893) (lf 11543085080)) (node (lf 4228112407) (lf 15906480325) (lf 9298240007367613317292) (lf 13422420040)) (node (lf 129205167055019) (lf 122609976631495) (lf 68727732019293) (lf 129205167055019))) (node (node (lf 13490069641) (lf 846779546229620890) (lf 1153045214162190496) (lf 3227973)) (node (lf 1243039678521868306) (lf 8412670172895966150788) (lf 7315742819) (lf 13087506460)) (node (lf 53328528777241) (lf 53331750395921) (lf 140203907735727) (lf 15301640271)) (node (lf 1062952877965025450) (lf 6376104027) (lf 69827176546366) (lf 1062952877965025450))) (node (node (lf 647185) (lf 8523341883) (lf 7315693637) (lf 3342685)) (node (lf 1269787) (lf 468418346611146760) (lf 68726792478765) (lf 13892943916)) (node (lf 2886000675) (lf 1728595) (lf 132507191877809) (lf 139652204838996)) (node (lf 11745452199) (lf 68725987057741) (lf 17249050865) (lf 11745452199))) (node (node (lf 3288473609) (lf 2105535) (lf 495453140528414758) (lf 10470088732)) (node (lf 1286173) (lf 1794253) (lf 139104127639725) (lf 125356808634426)) (node (lf 11745419427) (lf 118761551708356) (lf 1859763) (lf 131956831289446)) (node (lf 16174686383) (lf 105784551419033653416149022) (lf 3211529) (lf 16174686383)))) (node (node (node (lf 13221601413) (lf 34088820228122) (lf 53332622934096) (lf 3309863)) (node (lf 5570224147) (lf 1459221260487196741) (lf 132506789404901) (lf 647192)) (node (lf 10805829787) (lf 663631) (lf 69826572574823) (lf 123158724870216)) (node (lf 1053944579064430763) (lf 9076770979996205891734) (lf 68727664902236) (lf 1053944579064430763))) (node (node (lf 86321394720901) (lf 16980091067) (lf 6778806307) (lf 3342663)) (node (lf 2080579607) (lf 1468229558850879559) (lf 7449960491) (lf 116558702215196)) (node (lf 10805829789) (lf 62128917192721) (lf 8855513644349823500462) (lf 16107044943)) (node (lf 1062952877965025420) (lf 4501428942933745877018) (lf 1153061708850118878) (lf 1062952877965025420))) (node (node (lf 1187975) (lf 8523341855) (lf 1062977070778040516) (lf 3318163)) (node (lf 87421711769747) (lf 128107668906181) (lf 68727060930637) (lf 125355869110316)) (node (lf 12013887651) (lf 5839151123) (lf 8892402629997261095088) (lf 131955757547606)) (node (lf 16040452263) (lf 68725718556701) (lf 3162371) (lf 16040452263))) (node (node (lf 5436219409) (lf 17248526497) (lf 9076870068535266394278) (lf 13422878792)) (node (lf 87971467575436) (lf 1794243) (lf 139104396091597) (lf 139650460008506)) (node (lf 1908873) (lf 14497259716) (lf 17114783959) (lf 139654083887216)) (node (lf 16174686381) (lf 140202833862875) (lf 3211535) (lf 16174686381))))) (node (node (node (node (lf 1106053) (lf 1974449) (lf 122610245099679) (lf 3178773)) (node (lf 14026940557) (lf 1630403) (lf 1908841) (lf 15033491552)) (node (lf 1302559) (lf 6241787981) (lf 130307497500845) (lf 14362894422)) (node (lf 10994736874783114616866) (lf 51682885648406) (lf 8389615707) (lf 10994736874783114616866))) (node (node (lf 1630343) (lf 105016045559979) (lf 123710025179297) (lf 3244337)) (node (lf 204819) (lf 117111478853765) (lf 15638257865) (lf 15301640216)) (node (lf 12819095707) (lf 1695943) (lf 110621361578709332567638062) (lf 139651399532616)) (node (lf 7315267629) (lf 123709622509769) (lf 17181941948) (lf 7315267629))) (node (node (lf 95118293049477) (lf 16980091053) (lf 15772459235) (lf 3293515)) (node (lf 86871553228934) (lf 8486466157489704943750) (lf 16040943787) (lf 131951865233436)) (node (lf 15100813469) (lf 132506252353737) (lf 508967238281003088) (lf 17047347326)) (node (lf 3154468903) (lf 68725987057755) (lf 141304359002353) (lf 3154468903))) (node (node (lf 1433735) (lf 17114325167) (lf 1892455) (lf 3244399)) (node (lf 120409073885339) (lf 647245) (lf 68726792233005) (lf 13087752250)) (node (lf 827437) (lf 14698602707) (lf 1007699) (lf 131956428636256)) (node (lf 62125695672337) (lf 53332690034775) (lf 3252619) (lf 62125695672337)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 9371954918371161129118) (lf 3244315)) (node (lf 14027202705) (lf 46734412161093) (lf 7584161895) (lf 16912539772)) (node (lf 2080595991) (lf 6241755149) (lf 8855504637150434525356) (lf 16107724912)) (node (lf 102815948431523) (lf 122610110881991) (lf 8523833403) (lf 102815948431523))) (node (node (lf 145140366835721) (lf 855787295844221098) (lf 1153045214564909216) (lf 3350935)) (node (lf 237593) (lf 125908377182341) (lf 16175145161) (lf 17046683672)) (node (lf 1318945) (lf 53331750395977) (lf 132507192090799) (lf 14362992726)) (node (lf 130303739125901) (lf 123159866687688) (lf 69827243663423) (lf 130303739125901))) (node (node (lf 918828891648401540) (lf 1564735) (lf 15772442787) (lf 3277139)) (node (lf 18143619768329) (lf 360328107062231048) (lf 68727060930667) (lf 13087637548)) (node (lf 319523) (lf 8855446076609906966728) (lf 508966138500743216) (lf 126458065109076)) (node (lf 7449468967) (lf 53332555767885) (lf 17249067249) (lf 7449468967))) (node (node (lf 927837191354318982) (lf 1144019321196232862) (lf 61029808365639) (lf 3187075)) (node (lf 837756402579759250) (lf 876635) (lf 132507057873069) (lf 116560715481146)) (node (lf 6912532515) (lf 5704933445) (lf 2023635) (lf 131956697071716)) (node (lf 11879702701) (lf 69825498701855) (lf 3326211) (lf 11879702701)))) (node (node (node (lf 1597603) (lf 507926) (lf 53332690051105) (lf 3227941)) (node (lf 221203) (lf 1459212463857270853) (lf 62129454227529) (lf 12482723864)) (node (lf 6375596055) (lf 13758931085) (lf 1957999) (lf 13893173320)) (node (lf 129205167022243) (lf 9076798002144061571270) (lf 68727664902236) (lf 129205167022243))) (node (node (lf 900799099506311300) (lf 855786745484361882) (lf 1859683) (lf 3342661)) (node (lf 1237015) (lf 1630279) (lf 7315742763) (lf 109961632350236)) (node (lf 53328528777233) (lf 62128917192777) (lf 140203773485287) (lf 15302516836)) (node (lf 1062946280693907596) (lf 6241869907) (lf 69827176415294) (lf 1062946280693907596))) (node (node (lf 647199) (lf 69823216705583) (lf 486445941139456068) (lf 3211615)) (node (lf 32437673631771) (lf 114912455614661) (lf 68727060930661) (lf 116559775957036)) (node (lf 6644097059) (lf 5839167571) (lf 132506789224625) (lf 123159664394326)) (node (lf 12819226795) (lf 53332555702301) (lf 17249050849) (lf 12819226795))) (node (node (lf 5435957257) (lf 17248542881) (lf 468430992672604198) (lf 11543830572)) (node (lf 6241361947) (lf 1925325) (lf 139104396091621) (lf 126456320278586)) (node (lf 15503515811) (lf 14497259730) (lf 1728691) (lf 138553901154406)) (node (lf 16174686383) (lf 105785658228184424664121374) (lf 3178765) (lf 16174686383)))) (node (node (node (lf 107761535877253) (lf 67074370527274) (lf 53332622934048) (lf 3326247)) (node (lf 10403111059) (lf 117111747322053) (lf 128108608659657) (lf 1695768)) (node (lf 10805829783) (lf 647239) (lf 62129856897071) (lf 125357748158536)) (node (lf 1053944579064422562) (lf 9076798002144061472918) (lf 8389492828) (lf 1053944579064422562))) (node (node (lf 95117487743109) (lf 103916399599773) (lf 7181492323) (lf 3162443)) (node (lf 5838675991) (lf 1468229559387799623) (lf 7181459499) (lf 117658213859356)) (node (lf 123705863954589) (lf 101553901283135817486237712) (lf 9372026984762365821102) (lf 16107823216)) (node (lf 1433647) (lf 14967070875) (lf 1153061708850118846) (lf 1433647))) (node (node (lf 1302673) (lf 11732696719070832476190) (lf 129757943210210) (lf 3342687)) (node (lf 102815008792731) (lf 8560262142083443769540) (lf 68727060930605) (lf 126455380754476)) (node (lf 15235113123) (lf 12470404365078758055954) (lf 9445818464107209818288) (lf 138552827412566)) (node (lf 16040583343) (lf 68725718491165) (lf 3187075) (lf 16040583343))) (node (node (lf 2951695242168969035784) (lf 2105505) (lf 8781695141208057757862) (lf 1105999)) (node (lf 103364831715482) (lf 1925315) (lf 139104396091565) (lf 13423370312)) (node (lf 127555161342088) (lf 1761367) (lf 16577781975) (lf 139654889193596)) (node (lf 11879686289) (lf 140202833862871) (lf 3244303) (lf 11879686289))))) (node (node (node (node (lf 1204357) (lf 16174686353) (lf 140202699612319) (lf 3227925)) (node (lf 14026940553) (lf 1728707) (lf 62129454243941) (lf 15301927012)) (node (lf 2214846487) (lf 7315529805) (lf 139104127393965) (lf 15033983072)) (node (lf 96218878664867) (lf 47834259308566) (lf 8389615675) (lf 96218878664867))) (node (node (lf 1122313) (lf 103916399648923) (lf 123710025113761) (lf 3326257)) (node (lf 5704458259) (lf 125907571875973) (lf 132506789388489) (lf 15435874328)) (node (lf 14966579355) (lf 1827023) (lf 110621361574202983892762670) (lf 14227767375)) (node (lf 486415151055323148) (lf 123709622493385) (lf 16980476092) (lf 486415151055323148))) (node (node (lf 112710479093893) (lf 16980091037) (lf 15369789603) (lf 3342667)) (node (lf 117658348609670) (lf 1646665) (lf 1071986469458690218) (lf 138548935098396)) (node (lf 15100813457) (lf 123709085524113) (lf 508967238281003056) (lf 117661971955796)) (node (lf 4228243499) (lf 53332555816989) (lf 141304359002337) (lf 4228243499))) (node (node (lf 1433759) (lf 17114325151) (lf 61029942616135) (lf 3285391)) (node (lf 102815008776339) (lf 745549) (lf 110016382146554406048989228) (lf 109963645616186)) (node (lf 160535408902178) (lf 14430134419) (lf 811091) (lf 138553498501216)) (node (lf 1369121227842879504) (lf 69825498701915) (lf 3260675) (lf 1369121227842879504)))) (node (node (node (lf 1335431) (lf 102266595197074) (lf 9371950412022486253726) (lf 3326235)) (node (lf 7674638256168252833928) (lf 55530505183301) (lf 62129454243913) (lf 17046757502)) (node (lf 4228112411) (lf 14027432133) (lf 9298240007368015970476) (lf 16913031292)) (node (lf 129205167038635) (lf 135804653084887) (lf 8255266875) (lf 129205167038635))) (node (node (lf 9731907717) (lf 855787295844221082) (lf 1153045214564843680) (lf 3178821)) (node (lf 696345) (lf 7822338331541218279556) (lf 1925227) (lf 94568469331996)) (node (lf 53328528793629) (lf 62127843418185) (lf 140203907735783) (lf 15033172047)) (node (lf 130304812884109) (lf 123159866671304) (lf 69826438225983) (lf 130304812884109))) (node (node (lf 253969) (lf 4228341807) (lf 1876069) (lf 3244381)) (node (lf 2214797321) (lf 468414498119122952) (lf 62129722712109) (lf 109962706092076)) (node (lf 352291) (lf 8265082710607389065360) (lf 132507192107217) (lf 131955623329876)) (node (lf 7449600047) (lf 68725987057749) (lf 17249067233) (lf 7449600047))) (node (node (lf 1187857) (lf 1564861) (lf 61029808136231) (lf 3219847)) (node (lf 981871590655615122) (lf 1486246157188972620) (lf 139104127639781) (lf 117660227125306)) (node (lf 6912598055) (lf 50583239802948) (lf 2023603) (lf 138553766936676)) (node (lf 132503030849709) (lf 69825364451415) (lf 3350935) (lf 132503030849709)))) (node (node (node (lf 873787397950718084) (lf 311318) (lf 53332689952801) (lf 3211559)) (node (lf 679955) (lf 1459221259950293061) (lf 7047258185) (lf 1597464)) (node (lf 6375858207) (lf 15906480269) (lf 62129856929895) (lf 116561655005256)) (node (lf 837765199746654370) (lf 8191327264458147414166) (lf 8389607532) (lf 837765199746654370))) (node (node (lf 1207006483456327693) (lf 12685107373) (lf 6913040483) (lf 3211591)) (node (lf 1677910035) (lf 56630687899719) (lf 7449960547) (lf 10469629980)) (node (lf 53328528744465) (lf 53331750363153) (lf 140203773485231) (lf 15435874383)) (node (lf 8707709976289488486540) (lf 6241869851) (lf 69826371108926) (lf 8707709976289488486540))) (node (node (lf 647215) (lf 69823216705567) (lf 130307497681093) (lf 3244383)) (node (lf 50031738707987) (lf 119310502125765) (lf 62129722662989) (lf 117659287601196)) (node (lf 11476983971) (lf 6107603027) (lf 9445818464107210014928) (lf 125358687682646)) (node (lf 16040452267) (lf 68725987057693) (lf 17248952545) (lf 16040452267))) (node (node (lf 3288604689) (lf 1548465) (lf 495453140528185382) (lf 12483354682)) (node (lf 6241394717) (lf 1794255) (lf 132507057823949) (lf 131953878499386)) (node (lf 15503581351) (lf 118761551708356) (lf 135255098540210) (lf 139653412798566)) (node (lf 1450157) (lf 105785658223678075989245982) (lf 3244301) (lf 1450157)))) (node (node (node (lf 1122439) (lf 67074370527258) (lf 53332622835744) (lf 3244331)) (node (lf 12013723795) (lf 125907840344261) (lf 15638257893) (lf 14227767320)) (node (lf 12819112095) (lf 778319) (lf 69826572574767) (lf 126457259802696)) (node (lf 1417261) (lf 9076798001593970114710) (lf 141304224653501) (lf 1417261))) (node (node (lf 95118293082253) (lf 139100906021037) (lf 6913024035) (lf 3195211)) (node (lf 5838659603) (lf 127008023060679) (lf 4501501009324950700074) (lf 123155772080156)) (node (lf 15100813471) (lf 132505178579145) (lf 9372022478413690945710) (lf 16912449615)) (node (lf 3288719399) (lf 14698569883) (lf 1153061708849987774) (lf 3288719399))) (node (node (lf 1433745) (lf 12819325103) (lf 127558718603460) (lf 3309923)) (node (lf 120407194837147) (lf 8560226109437932765320) (lf 62129722466349) (lf 131952938975276)) (node (lf 1017911383730471075) (lf 14430150867) (lf 9445818464106941382832) (lf 139652339056726)) (node (lf 8781505959783715651750) (lf 105180088500219139439820828) (lf 3195139) (lf 8781505959783715651750))) (node (node (lf 9731940489) (lf 17248428193) (lf 9076843046387410583718) (lf 1695879)) (node (lf 846764701413228684) (lf 1925339) (lf 132507057627309) (lf 1597519)) (node (lf 1400875) (lf 52232641470535) (lf 139654554501334) (lf 1400875)) (node (lf 16174686381) (lf 123710025162911) (lf 3260687) (lf 16174686381))))))
set_option maxRecDepth 524288 in
private def p2424421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231a469c49f0fb123461b083c0904713cc4114807850a201a292c3210a490cf618d833c8a470c8429145278642149a1fbc31f07ed0fce18f83f287eb0c7c1fa487d865221f2157c283055d00d600f8034869f0c8c1a7435186460d421a6c3230699031601080c4818f0084063479983a61e6229dc3290a7505e60118178881b0c9c20642b185060ac229ec3290a79103e193840e88170c9c20542c5850a0b12160c285058114fe194853e85870a14161487b83ae21ea400c32710010276010809c845302c411488cf815e1a42466c57d057e11e2465c355017a0e122ffc5ff00b1231e2e688a0845308a445ec0af0d391f5605e8216897b127c3ea436b8ad61182114c22906d6231c12182810b9e03cc25e85e304a622f2464c17703bd231e12680f3117a178a1b5c2290bc622ec3e6872f06d5178e0578694845308a42f180af0d2d08a611487c4897b1d0c25e86fa918b042c20d48bf87c6170a3eec3cf0b291f0e14882ca811302243e14647888e057a2f1c6470fba178a114c03f0451176e00181670bb619b4309436b87b20f24055836b0b0e15a42cb815109661e3245cc3fd068a0e9421547dd847a22fa323c23d036606ec0c68045002e1f742f6c0e1045d154e200842f0aa6170225ec5870f9a0dac25e85688bc708f408141ef840207bc03644bd8156054400185e30cd618342f6862d0c8e161c1e483d911720bbc12884bd01b20882461c49b08c523060c6822c917f01140d687dd045922f63e683c9117122ee1e787cc83f307e403648b98b0e085410e821f029e026408685e581b2000c2f2860c8c7f0bbc291863f0cde198a114c23d01fe08a40d846778dd619da45bc18f045922d629585bc916716042cd48b1815e1a4a457c4c1098622bc2de489f847207d444f48af8ade08b20fac263047207d42e6820901ba08c4117856f041621ec2de46118b9a14bc2ac413980b204e42fc866d0c2122b62be8122915713e4231439d8a6a16f21cbc3970ada0e72454c1690425206e12e881b00b117fe33385fe914f08441c348a589fe1572159c2830565228e1268280914308dc44fc26305012276250852f0abd226e0968280913300cc0474897816a085a44ac16910d9224e25484629123123424c871e83e3080c0f8488f89522236274888b888a1172444c3290646157a443c4dd0b3922162b2836e89c7138c26e876c91070cd42a648818b021662433c44310cd19de33b806c90ff02d41f1839890fb110c222853e90f713140cc4879831a06c243bc0e101f921d61ac83e5070521ce2c085b490e319b42ed80028c6719ac319486f8b7e21b6126821290d706fc1094869837e151a433c5790a5e11e2432c579089615da431c37906f60d7c1d648618b0e217e1eb859890bb191c177485b8992167242cc4c90b4d215e2b6837290ab0d7c429c3a306e921461d3837a909f0cdc168484d8ae2120a425c4d50b39212621e843f0f19211e05d80b70bc1211619a82d290870f8c1cf4841817a085241fc2b708e920f60fe81ed00d9188e0f3862300b117ee2fd8058907710dc2384839824e03c241bc17f043920d628388269067126c22e4831866a1082320c64105dd20be12385a8905b05fc110482b82ca1dc2414c3170205194610285608c8719442f4c2ef0bd2190a413c04903752096153845e904708fc0c781b89043110c24f845c903f110c2be82bf093a11fa40ec4dd0f0d206e2ff86670c55206626a8596902f02240364605800602cc2ed866d0c092056154837290270d841bc481188860a8c24e845e901f0ab422f480d89d2202e222845a841308240fa806c8c7b0d2403645dd8bba18f4177480986761532403c2c5094a0b02402c5810b2d0776260853d03ba075c1164803896212dc22a4801824e0ef420647ff86aa0e123fec2cf00ea0b2a3fdc58d043907ce29981f30abd1fe612982148fef0a8c22d47f58a3615123f9c5c90b451fc615f839e8fdf18fc17747ed831a08ca3f5c35f06e91fa628d854a8f8b097c3e247e787d216d23edc22f0466047c3ed47e58ae20dd23f1c2470b491f86132826700d91f7e1e784208fbb083410580168fb7075403647d98886116a3ebc50308b91f56221845e8fa713d422e47d1862616823e7c52f0b790e6e15f857d07351f362c385988f9715ac22e47c98546117a3e3c17302f91f16130806c8f87074408f806c83e307c403647c184c608ba3dfc4fd0b45182e1b083748c131824337860a8f7b07dc10286de8f7712ac0be47038e06005a3dcc57106e51ede340872900d9028e1b180a28dcb1b9433b80168f6b08142ac47b3840a157a3d8c12701dd1ebe12985b48f5b016417785fb0cde18fa1b8c57106e2117a3d5c35f0735048e221849f08f50276091809d01891ea61f4841c8f4f0d7c1cc47a589f208040dd80850ac11e8e1af83948f43009c068479f80b200b42fc866d0be11e7601f81ba8c0718ec2f7c0590bde180a3cdc3d708391e660ab81788f2f153c2174795869610ba3c9c0030bcb17942f1479189ea16823c7c1650e391e3600182ef0bc619ac320478b8992165a103c34b040e157a3c4c0030bde17b2043c08702f91e1e2c385968c4717e433686228bc301642fd85df8bc2177c00142fd85fa005a3c2c0bd070d1e0e0b7851d08e51e0615183728eff1dfc3b5848d0ed91dfe24984890ee5) (ReplayFast.packedGroup 6 0x205a240c57d094a0afc24041d983aa07640af49418af625024efc327065215ec2dd420f802a004c0058301041e249a4eec58309a2165a4edc6410bfa16242b449d9866a106a21dc439087527560568694934315e44ea43cb879626823e7c3c707ce106a31ec12b0af21f3c10482650c79275e438862f0529275629c82650b79274e03982d293a315e43e749cf82c61e4a4e3c141138d273629484491199272e294844908f527260fd8826938f04ec03649c5888613e422e463d913a04ac31e49c380e601d42a648678936219a4e0c99b0b2d26fe1fe85cb0b7504ae29785790b7604ac2de49bd80ea01c420f49bb81be0f024dcc4ad0abd26de01982de936b160c26985969367135440249b180be00d24d7c0bb021203424d6c2b7071126ae1d983de935302f406881091081269e05e80d0915322a423f49a58886111c0bc49a3878a26862c28598933f0f4c26d859c933b16642cb830b078a19024cdc56308a926662fd80a50bbd265e1458378932b13342c1859693270a8c23149918a3e14643d6498f866a123c3fa428d851a0b2a4c6c48f056e0b424c5c4870a3620ea4c4c8f90ac611c24c3c335083d26062c4898092230d541c144cb899624424c2c35f06e5260e28d88f90b6e162447849818b161eb24bfc56708e125f6224857692f7162c2d848e78676239a4bcc56512c525de27a85a292eb110c23f4973816a0f8c46a47d389521f4a0e9c235045a08e4077415783a6055a460c20b118117b610685ec82af055c0cc4971857218e4320496f8aea0dd24b6c3fb085925ae1ac835b0f1922960ca815e86870a5430085f2840308041a188a48f730a8c3dc845e92d30ff43d149678a6e16f24b2c1ff04860a024b1c3e90b61258622a856706dd257e10f809912bb087410f84b501b2183c42e495b896e15a24acc251049e17aa1edc3db11011e760fe879c92af0ecc43949558872115249ec0bb127910ee320843b0f25254e0ff822892a3094c2d9466184a6088a273c4e705de19824a7c221043a043c06c494d826202ec06846438a3216ca1efc64307bd252e086821e9293136c2ca494786360c7c20d494586360c842a249438da21eb24a0c3650aed1fc62be87f08aa70a042a98208927f111c230493d84a2085249dc6630a4d24e63a080150016004c34047058e521c1227dc93509f524de27e850711d524d627a850111d71cf400a800b0026005a27dc76d0e6a13ec00a800b11d524a627e892892671b7c27a86da92631b1427a86c0925f096c12c85fa925b04d421048fd8a9a23f419d85fa925717242ea87689253140c3b64927850e0a242bb492586360c7c20f49238b921d0a490c5df0c2d247e2ea85d30ec9247639785d10e75246e2e485d30ef5246628185a687770d5c1e183e70775042e084810b0b69245e190831f0b6124362c683ed121923f62a68547066223f248ac58d04aa147c2d949138a2a11ea488c4d70c81243e28d85b0921b095c2da490b853e127422d490981a60f8c1e0490789de169a382c00b0e09241612685150b79238600588e09207163447c490188f211fc0ed853c91ff0cdc19688f091fb146431848fb856a0b2a47cc51b0b6523de2f586390575238e00588e291eb09143df48f3899216a2478c3e707da1eb2426c84d073d23be12285a491db1b4c36f84fb0c13002c30448eb8026197a474c0d301f9239e19887ac91cb12ec310c0030c420612304c013002a1932061c09901b2182406148e3802a004c37248e1802a004c3334705802a1c1246fc65907e50ee61dc85e491bb183406c4603863a180c15e48db8af214d423c48d9847a00fc0d845e18c5a178246bc2ad0a1206ea45bc20d116e004a46ac397073215f416148c7888a15da44fc20d04160bea403c31306f11c3e383822e805f00bc04741ed846e07b40fe870e8fdf15bc117479987ce0fa442e85e90bfa1e24388c43b0ad11c3e3e2806d01ba08c2386c59d0b2e0f2c1ee85830c811c2e10582328e1315d41bc447d88fa15ac240470781d60bea382c0130ce51c0e2ba820b0e030a0c1bc46ff83120634322806c8dfb006c02546b390e21e4c309864109c2059a34bc5cd113d005e34580168d0b1a1435946818d1a1a5a337c6710cdd19ce34087028cdb1a0c336466b8d1219aa333c6730ccd197e343865e8cb71a3c32d464d8cea1932325c67b0c951b361928806860319fc180462d8cfa18b2142c025050919e60118798858b0c9416242c1864a0b02161c3250585191633f8644857b0c7415e42bb863a0aea15cc31d05710c0633c8300802b0054180400b80160c02009c0130601005e38680168d671c1c00b46978e1e005a337c697002d19b638280168cd71c2c00b46678d66005a32fc709002d196e38880168c9b1b3400b464b8dfa005a322c701002d18b637f801685f70bec00b4285850a005a143c287002d0a0e141801685130a2400b46278c5a189a30ec62d0c39183e316860e85df196c17740598cb60162001c65b0005179e33385e686bb19ac1ae46198cd6186230ac66b0c29181e33586068c7319ac31c46318cde1fba300c66f0c6117e633685f88883197c220435d8c960d722fec64d06b90bbe32282ee80b3180402c45f98bf201622f5c5fd00b1000e2f580028bcf179c001489f918e227a0fac1ff03e918fe190863e83bb0ca40ee48c783fe)) (q (ReplayFast.packedGroup 6 0x1cb405a884d0e72170c481874485e305a434e83230dd60bc43ea872c85e30c94193832905e20c6404e82f9073e12942b888cc864706743a08a6104250c660ce8741064a01a4193823b045e15d410680c5073d0be60ce8741064a0bdc0348323064e02741cb839f06ce0d7c0778a4b075d0bc60b482f700d601a4193832902f219e400881590b86074c52c8744833b2954178819d0d390bc652687450dd6295411c8a670ade28fc13185ed063208e439e85910a8219fc034806105f20bc439a850902ca1b4c0fb8a5c863329343a2857b0ada277c45e87290b221cf42a0867f00d2018417c82f106321bfc287836b05460eb41ba4319949a1d142bd856d13be22f43948325064627dc15683ad06ed06764ef87310e7a0c6403582f90432161c4ca85990b2e0f4c1e284c909ba217436981f7048606cc0ce814b14eb02943c44a738b0e206252ac9df0e6222f43948a4d0e8a1cf403086b907ae21843758a670ada167426484dd06f21b4c37e81f7046e06ea4efca4d0e8a173c34e8a4d0e8a0c9c19485c1049a21044ef872c949b295453c8a75149a1c5453b873914e61fac3964a4d864a0c8c2558a4c94eb29e439e85410b56164453a85d907420e9c396871514e629dc39c4a7d83ee08a253cca790e6929ee26a87dc94eb22f42c0873d06321ca453a872d14f21cd434e87eb07420e8c3988715066a126453b87390a361fd448788f90a96137426d84cd07da0f9c12c86230c8200a4319829b05a529e64d9873c94eb160439e8a750e7229dc40c873494ef160419283290886127c23c878b0f9529d653987150e7a146c2c08323064e258c39883a7085529ce39e851b091a160415b897f08ee084447c4a7180e20b4a537c2b7070529b6022810094d7006c1bc4a6989b60f742ce4a6785f20bdc17888e3064e0ca413185c294cb071c3104a6389ba165a426c325064e0ca44264a61864e0ca4126825314921d1252fc0450205296e2b2890e911309242d3473d86520c8c444873d14b608142ad4a5d8376011437f4a5b91121cf419183290952128c10287350e7215742e685d70ba61d1439887410b0222041e28437063205944ee85970ad2058c04b86b294b329143754a57870211d2528c093042d293615182dc91130bdc17c888911da059427d48898e7a0be4178874114a2144452684a9040a2222526c4c9149929465288a570e7929362e68a4c94af13e439a84370e82132418c8a5506d2122422a859d0b2e277418485850c8218cc14a831908aa165c4ee81630b0a2804052869c94ab22f43944a53816e085a528c7410e721cf426484a3149a28540b48327065215e443685c2909b15f44264a4f8b0e1e2a526c8050e89292e2ea8145085d29262e485c0948f090400489e904e609f4460806105e2013408149e98482169243fc5c913d11fb619a8544889b0f3c2ce41f98e9602bc35241d990fe16d20e8c8710be1022611e88c1001e0764226808903a21fb409281f891b316043f347ed847a03fa385c4f1148d07660c6800f00121fb411e820b009200fc0ec444d831a003c00487ed047a082c43c88d90092076600a844d0e160764092806c948f141400a408181fa0404040804c948b094c1094a43849224623f6c23d01ca227c3f64a418ae20d84230845d09560aba2a1c58b07ce16c42a1841a947f098c116425f84be08c251ec30f06f50c462af83110ab128ee1bc8863094e28620d1c2210346165a51cc24d10e528de254817c946b08141404a338b9a14ac2e04a31808a06ea517c5b5039e16c20c9c25f032608b2516c189036128ae072822e9453130c116403b828200ec0814a2789c20f4c2ce4a2589ee13a449c4a238a0a1182489c1691225288627f84ed1271287e0728100943b063c2768529098d286e07283c0943315c422d48d78556235a427c029109d1c3e006870e914b11344524a178046009423e4a15864a0ca423e4513879e2202285c50b05ea144a3ccc31f0f31154e2eb855291af006c46b48ff863e23fa4c8c3211321239e18d88e691e30c7c4784971863e25c24e2c49b138918f62e2863c939313fc4e44703841a1c0a4fbc4ab13ed27ae2e689ea937f15ec4df4833888620ca452c20b11490eee2c583ba9217110c485479d84861e72476c93711d9273625089cc918713d4461493789e624da49ac4ef126924ce494893291eb174c47a48db8892236a304c6d30c11238e37588e28dfb0c5437e46cd804a1b32162c02505890b0e01282c2942708f408180fd008a038432d49ed8e8a002c4f64a11866a123c1654a0f866a0b2a4f6c745002a004c32d470f81d60834008800705fe1c3c4f68232941b097c0cc497f891e0adc1a8c97f070d0a9e25582a713ee0d44231497187d20f9c4b84a0b8956116a405c2a30956202a4bac49f12e9282647786d485830094160444b889605d423d4a07866e107a41fc23d01c20402245c48b086e20fa502c9dd1339280e19b82d294030a3c3c649ff8b0216c225fc517030612fa4fdc2ad13f527f61eb859c93f7203c4fcc57106f127de01882a705bd27d60b0879293e71374402435186220d424f8c4c910090b8615f82e093df094c48149ed83aa06624f5c2650a6616f24f4c329064e16ea4f3c9790709121e21b848708e527961fd85be93c702c44f0c0ad0d3d23862c0885e902f1ae4470411b8236) (q (ReplayFast.packedGroup 6 0x2b6e320858513392b664da859d07a62b5e3208ad5814a27d255fc58507a61e324ddc14d0bb525a61d08968880f101c4dd42978e220a5a476c269045a075c2e144eb926e23b427586de926b0d942018abe89f724d427d84eb0ed92b4e20385be9173172c45c4ad1891a11ca411c823001520a641485a68a7713140eb853a924f0c040098926959f049c1de840a95970c7c5654acd8e561eb2226c4dd08992b2e18e89110e55226610488988f630ef43d843d987b22b2a01bc037034d2b2e272859c959313842ce4a9f8b0a2a7a0c0c9170b021cfa0b9c1810ff5057e0b9815e958f07342d94aa395460402157c315055d2b16000817095870034002866e9583084c10a816f02da211a505c4c914152afe1cf809d07812af64028881136a0c2c1ef4abb89ca134c42e4ab994b20de255bc4f708b52ad621e847095670edc1ef49738b1a25cc3fc4ab186b20e12557ca59020519a61d983590705187624884890e3912ee52287fb0b66073425d8aa50a4618743344aad81c219aa493c00b002a249a083c10704292a962c68aa51489043608682148faf127c3eb48e991d2087a555c241047e1aba0d1c587034512fe26784be86670c841994aa7847a2a9a509c089142512fe2c784be94db08f453642a1894a0a82520c2f314812aa61248a8e937f15ec4df47d18af61f421cec5790739214e2bc885285e3113c1784a2189fa2882512c4f51449296618a8a588faf110c3eb4aa781122a9a304c5010c111c2e009800b0e152a9e07e810301c2011400b4aa5843a19760a9817087e719741f94aa381fa00fc1934aa186aa29ba54fc3c90b312a7649e895c9227291448985b2896f12dc31f42af80360aba54dc4f90ac12a660eb853e952f14042d34a95937a0342549c35d0ad12a463198294951f141c2d34a8d8bbe17cc0164a8b8d462a260578748950f162c1f385b49313146c4c44a8582ea05f2426c445109929c6538841e9507125c4014a6d81ca29b241dc48910752a0630e8a7f829a05c253cc51b0b6d29de190831f0b6d28b60f58a2c94cf0fa44ec41d983b208524b9c9730b6929761168a5d0465298610585768667239c291863f0cd20ccc2f74a4b8a36292a0e8c1d100551efe12487be94bb04940774a5b81ca002a52cc01b05610dae1b582ba94ab039407e4a1d80ee2872526c5690b5a11ca525c4730ac6243a303ca5b070902ce30380b294930d4c1c14a4782fe057a51ec2a3094e0b7250ec07b083d28561ad8093070d28460a684748e030a1c3804a07856e1ad209ac135140d23de18e88f6808f011c081495f86c2286a4a5c94b12bd27de16787fd0055271e4e385be93cf1b8412186c693bf0104081492d8016005449642d58b8a0b52046c4f50119271e204806c937f100c2e148c3855a11823e8c4030b750236221849b118623342ab85590fa202341a7492d802619ba45ec00b0026005432f4715811a156216ac86709ea230c16082d50e2922de126851507c61702366c4830d9a11ea43fc4990595214e29a844909051fb628a84990fd92136277846085af0dd416b8378907b0c2416547e18516204a3edc74108bd1f1651e84328cdb002c00980150cd91d16009800b002a1a123a0c2ad05520c0439ec013002a0a0a39cc013002a002c3354735815a1aba398c5c90fc51cb6154850508c51ca629789be8e2b14bc25085568e17005432546ff8b8a1e42375c0ad0d851b4e297847a8d730ab4333469d841a1a1217bc42107660fda0f8c35f05ed018603081f08d2f0184385408980c2022208dc0610235083e030820e8cff01844e3463d80c218f22a9c0610aa5002e030800a80270184009464580c222da284c061107907b603081ec802b018400a448780c21f820fac06103e90ca6030869683df01840f7420980c20822193c0610fb50b8603087c480db018403642a180620a84170432589e627b2191c1630d650c66221890712010be62248a1c85ef0e8c3c042f192661b8427c8778854f0a8c1bd426d8eae140c36b419d883a0c1420f40a7891e0adc05e8350813f08fc2d34069856e2842030c19d0e82018412680690e8a21fc2bd872d10821a72035c33b125901a6030806b00d216ac1368061033a1d04139869d13d20a9a030c19d0e8201842b6809f0e8a1a7405385d505e21cb42bf80bd042e05a450a84a505ed0bc634e80610e7a027c3a2857d0e7212340ce8741014e175439882f10ada169c26487f5066a1c5442980af0e51029e34e82f1033a029a178c19d0e82091c153c0ad0d71031611d85a4813f06743a0832706522922030c19d0e820c8c375823b00d2018404e80c5013e08ba030c32314ce1d140ce87410dd608ec17883250652018439c884d142a120c2528571054e0bde396869d0e620eb41f488cb06ea1ca2030c2f106461bac5338745090e1cf428d821702da018439682f70e620fa44f342f7864606743a086eb04760a9e2ea85a4814f16943a040618d3a06743a0873d0a820c9417b806900c20c9c1be8319072e0e7c17c836706be0b1c1d280ef0e52291c0538645054e1e2439a863b0572262a243c69d033a1d0439e8541064a0bdc0348061064e02f405b872d06320e5c1cf884d05f20d9c39c82c7074a03bc28d8a470c8a0a9c39a898b090e0ae40b6836b8f1218ea191c2f1033a1d0439e83270652298434e8841042a) (ReplayFast.packedGroup 6 0xe43b186a700820514375404180721d8c2eb804104ee0fec203873909d213b4594440789ee13fc59442778f2e1702020c0390ec61a242a982770bae01f43a684070cc6100402087390a5616f42ae856d08460dd2020c0390ec6175c3538689068215842ae853300da05ec02086ea8cc700e43b185d7146610bc1a08738880f01f43a686a700721d8c344836107f617043ca853300da101c37544d98d8608e437a449580721d8c0a2849488831a9c2c380ad06d200e439b85970b32265426d825787be0ed42b4815114c902e62c687fa807300e433184d90ee900e6331877500fa1d3401c877304ae1dfc59d86c30ed61cdc344816502c61b74124873103ee1ddc41a85a709e61ce41d8881316420a2c37a844108aa245448683310ace02e447e89d30c45198e01c877304ae1dac39b84d5166a26542ce816307a61e3405286a689b32cec36182570ed600e43b984c909b2222436e444180721dcc39b895508aa05940b185630ace02e419a82d30a9a151403981c311e2261c085862281731c7c42a875907d202e435342ef879e212a09ac3350f9e299c1f483d5083e04d4097899115f2152a12bcaad0eea095c36182ef10c21bd2177caad0eea095c361807d0e9a1a242208379055a0aa4381885f05de160459786dd0eee08dc51f87c11182063c59944418d8615c42ba836106c60bbc36e823714ba063c39c874114450bbe1eb8039110e1dca12bcaad0eea01f43a6844f00721dcc39b825705461c241bc86a70ae20d4c2b6836105de1bd422086dd09ba2b5459a8b0688831a2424a81410cfe04ec1708189163d0bbe3e6858707a60f144ca856905de05442204257955a1dd403e874d089e00e43b984110e6e1a2438f8891066a20fc36e82430cd61bd43e6858707a60f144ca899d10ba18c431986390c4e0a6c16982cb057a095c0de867f01fa034c10f81c70441095e33189951276152c29388d904ae16bc4de85fa927701cc0f3483f89ba15342a281e3166a2654402859d07a618c449d466b84721a24586883f01122c3c3354495847a12523e4c4ab0f912ab603e874d00721dcc54e86dd16761b0c39882470eee241c42c8a97127e1ce4040881301a6039415186f50e3e22442c68335044206842a64a9d848a24624e3c93f105f0394040460d93ea2c8a2fbc9cf0c8115560b88212892b022407e8a5f155907d62bd8487138d00e60fa87750072059447a86dc83eb00e439b8b3b0d861a9c0b180a50f2628144ee8abf03e907a6052849481b319fc581818901f206da01cc0390e9a01f605786a680731a9c3b58b3b0d8620bc3ba873703ea0f1401c84c909f22b6436e403996761b0c3b5882f0eea1a9c03e81f5078a0f4c05283690a82104439b80390b9a1ddc2c0880515ae139c25784b1096612d44ff896307c60fb43ac835f1526183406c82210dea286c3a08a3a80fb1cdc11c82430dea1b742c38ad680731dac59d86c3105e1dd435381f5078a0f4c05283690a821cdc34485550eee16044028a9d049a2b5c36e84e712ca12c4259812d0cfe27fc4b181bd07da104c3ac81f10e3e2a4c2fb86250bd600e401481e900f92b5e56a8af6953b16041e283d30e6e16cc2588ad709cd155605286c30e6e15541268263165e1bd454e85968aab1a24102855483eb1a2444085990f9a16743bb8b2f0dea13242e6823903ea1552417c4f50ba620ba59dc0ad0d4d2ce62e285a0966f129c3fb4b358b0a0f142ca4b338e0e1ce23d7c58d0f5d1556140867f0a6615642ae85c107c6155244dc58714c61b722aac32b0aaa226c20f48ed881623b2598c345074e28f225dc58d09752cbe2c385810dea098c3bb4b2d8af616f2595c23d160603fa594c6dd02ca1daa49fc907055a204c00546978d2e24fa24ac9cf14090dae26a849508a902e61c2838301720daa45bc491056e22da4bec57912f92146151885094cb1f342c38995014a165c26d83df076e0884532821e964f161c3e689dd0b2e0c2c1ef8451164b0ed42b44b23936a0f6454f864090730ef441c42b380360c5415945a3848a168a590c0e502022a8c022889e91cb17244f447fb8392094c3fc8a450ff616cc049814d11c91cf6152829d0e792c7e2bb836303a52c7630d817092e7094c4b949518b1a254258dc5870ad126b61f189ac963300a409b80d0871b0e341604b17824e08ba45bc0bd10820d4445b83889463067c3de8a30962b08b429d85bc96270d242af4b1187d20e22587c2ad10c5291e109821d02d2291a586c089009200fc02282e10e021c0c51586448223095c10f81110b692c2e16f832b0a952c260d2854a960f26d4582c59d07a6190255ac517156928a61708a28960708f433f818904bd2abe4fc846084ab0e9c0a28aae844b06541164197844a07540cb41c984aa08740e485b29603246c2d24aff89461b4e2bc86d295fb0e242d783508fff0bcc17f850c86ab0d543ff8383017e0daa57dc3850706030447b4af98b6216dc0e0898095ef26d44ce4a9b89522a6a57ac9dd136a1b6a579c66b0912197a578c36306c203c2577c11504292bb615b849108e92bae184845495d315ec4b488b90e520b0a573c4f70ac12b9607d88390859007611e8045003a235c0c781b0911713c44454ae387ae20c20bdc17b011d2b8625682a311552b7e3a08460956f1d0455b48439086261a56ec56d06f1)))) (q (q (ReplayFast.packedGroup 6 0x3c56180750d0605241d1867b06be0da4002800d0d0a19f434680a50592007c01083d3078a164c56b81e9132a19043c6815115250086012800f000a0084006841d11020f8c32d857b073d07a634580a506d219f41e983c50b2607a434384e7106612cc25880390ad212442fe847302da179a00fc0a50046007c33e800f000a003459a85970b3a0a5456c858307a61a2c3268641139e1a1c0fd8a368593029433e800f000a00342648b350b2e167414a8ad90b060f4c345864d0c8213e42204295804a00844c383e3073e15f42bd8039131e1a3a13dc00f158603240078005001a1a145618215042e072c0988137014a05342f04075801e00140068685158605241be83ad04f60ea405e82c9070a01d4068813707d602f44208397042d01d60078ac31082003c002800d0d0a2b0c05e814906fa0eb41d482c9070a0f941f1878504f6196c1b482c7049a01d434482bb0af218dc31c85c30c021454297868b058e0094011867d094a25d423f8687086a124c26584550a8a0c0c14a4075801e00140068685158602f40a4837d075a0ea4164838507d60f8c3c2827b0cb60b6c19f8687042e10dc12682c70cfa072c237879f0ad204dc03980750842152c34584ad05be0a2c22a84c90b262ce434642df804a007c16f8add0b7e15442e1433f801e2b0c05e814906fa0eb41d48005001a1a14164878505b60e141f582c7004a007c33e82a3042e072c23784ab0f3e0b7c0398b0b0d1628ec1bc84e9067e108a16dc46b042d0b260078005001a1a1413d865b058e02f41a98841042e0b6c1f5837f082604dc068807300ea1084164803902da120c57984d985460de2241c56706a619f41a8837905160a8c343880308aa0c2c4b542c9829200940118579059225d428a852f0d0e1a2c20ac4930a95104e0e5867d0bf217c41cb802d01a10e5e33e81cb0bfe18ac0078005001a196c099841504ba199c39887cd0d190b6e42080bd042e072c1ad800f000a003434282c707120b6c0b683590bc22a344d74359826e2a5216dc1cb058e0aec540863a8593285c16d837884f702f41f48b11070a159410b896308de145434484a5142d05260a4800f15860014006868500ca018c02d8025004209ec341839707c6107409681330cce0d642bd868f05921ebc11c867686b300940078005004200343d583fe8593200407e427b801e2b0c05e8149000a00343428841042e072c13d865b059200e40b680ad0cce1cc434687cd06b20d6c209811702621072209c25d0f2618a21acc0bd042e05b442081cb070a0fac13b42c9801e001400686851586052413d865b108202f410b81cb049a016c0328063046a1edc33e8579059214bc34583590aca0e141f183eb07ca16fc2e4868d0f9a160c40d88e7026e10821acc00f000a00343428ac3029209ec32d837d00b6019403182350f6e210412682c90a5e1a2c2bc80250046214c305840b060216fc2e4868d0b2a135434382a906f50b262bc802500461f94241427b908202f410b81cb07d22c4412d87a908360e1409b856506b2258c28a846f0d120ccc47b8a170a320b24541868b09361a1a11ac00f015e2b0a0a4c00f15860014006823504f605242b6837507fd09ee42086828293003c002800d1586052430583fe8293003c002800d0d0a2b0c11a8683017a018c02d840b029209ec20984d90482040c2d38317060213cc02644d9801e001400680ad0ccd104e0078005001a1a1456182350d0602f4031840b029209ec12684130d1909ee1268063001e001400686e501e21fe432d84bb0b7e1a2c2e4868d10c2161c3338a6301fa0556121864c8293003c561823500c6102c1268005001a1a1434180bd00ca016c33e812d0292034426c86e501e21fe410b865b0b7e172413d868d02020f3c1e983c50b0e1edc1bd8375062a0d4c1078569095e0554052878c89b3018c205824d0d06003c002800d0d0a104c34688e513d21a3c2e983e91622096c12c868b137a181c4c388f688270194031805b004a008c0078005001a0f3c3db87e506f60dd42ba835303a60e1420983e90cb612ec2e1868b0a761454262847f0e82121434384d50a8912ee2e685be846b003c002800d046a0ffe0578672846b0094010839707c60194031805b0f5626142be857b051600e4347840d10021ebc17f8677046a21cc1ff85b50b6e1a3434582130ac6125423484c909ea115434342358ade0194007824d0fde08d411b8198892b08ec2d34441939e1a1a211c36106010ffe2be857b007229e4347427784ba18a4052879280fb02ac30640418b7a16fc020887b045a08c410687b08083004410587b1045d00e6020877304ee1dd403e874d0d4e02b436180390dba110424a86f4807300e43b1827700821dcc35380ad0d8605143ba83ff01fa034c34484dd14c6068c4028b2f0dea1ddc06e85cf080f018414043ff8472090c44d86f484ef1a9c01c87630baa02b43f186c2808300e43b18041028a2cec361404180821ddc01c87630bae1a9c13b83ff0eb2081414080bd0d4e1fe405684d887ff09dc01c876300fa1d342eb80410eee1a241d0842d07c60ffc10482810d4e02b436182390f5e1bd213bc0390ec601f43a685d700821ddc2a08689049a09dc1d0843306960b8425d86f484ef1d6412688410d4d010601c876300fa1d343538041049a2ba442087588083) (q (ReplayFast.packedGroup 6 0x2aa404483a90d0a0384106868687530114536882283ab02f43fc41ab82ee01b20afc0d9154d0576105819102bd007600e815d03550046008818d011229720aec6f7003a0754283850b0ae2169418b815d075208cc11786a9141a06b4366860d815a1b121d4c67d075105760ae82730459142e00e86f703aa183435483170e7618ac0cf850b049a0b8403788410eb62b04203462b82ca1b7a285c317045e1b7c27588c10cf9141e17f85070355101e1af82c90aed0c5e105820d002d07560ea831705fe101c283c4eb02ca13ea203c407055a006c28581f70361101e00384070e1200ec361440785fe1c2452e431783aa06ac2d28273045a15d41188379100e0ab400d88eb0a1a03a428481b083ab06ac2618009000e101c17983170626141c0cc806703aa18ac0778709045d18ae31585a4880f130c47583610cc61b145358a1e83571dec4f88778803b132437b82630cee19ec0d585c90b9e1de43b2801d080e08bc2ba86d313fa1b12369c4c3100e23ac28781ad143d0016002895283eb00140fa40d9800a0362366c00516551b0e0028a288d4f0014590468f800a2c0a346c0050e791a2e00289728d13001453e4687800a2a8a341c0051131046e002811a8cff001433f446b800a11aa33ec0050e0d19c6002889e8a130014284466b800a1c0a141c00505050a26002828885f7001417d42fd800a0bf2143c005050d07b600281ec890f001446a4229800a08a2212c005090d0ca6002832883df00140f74209800a0822193c005064d0b8600282e080db00140364407800a130c3b282630456101c2f68a2b01ba23ac18b8313084a005c0c8867f020510960028263145600ec03683790ada0d7c47644078d8a1de41eb885a803b17243bc8263099228fc118856f0aea00742e184c1080e19c4362440781ca0ea200eca3f041a082c00b82630462049c3d88709000a0ab400c850b0a120072030c00500c106ae33d8263115e06ac51f82310ade15d42df83bd0753201c47541ab84c606ac2e085bf0a760b6a0d5c2630cf619ac45783bd11d60c4c1bd800504c619ac09381ab084a101a0d5c2630cf619ac1de83e304561d94567857b06be007c2bc81d703560ea443d41ab800a24dc0d58779050204b433f879b0d8919ae00282630fde08bc2de820b10f606b4595866a8cf71d3c05786a88cf317242d246778dee08ec3bc82390d8a08dc36f84c90e7619d638680a913e919c62e789fd0ec918362d384fb0eda0bcc49f89291266183437b86110cd71b14331c0ad0d5118f60ba81fa8c1b1aa405686c5033e091c306806f02ca1db43f18a97127e0134315c27d02051846120882e8c1b1cec05281610f1217843bc80ad0d8a091c580858d022207244cc45e18b0e165c3e681a3076e2aea085c3ed021610722cac3a307290c8e4ee80a502ca16642ce85850645164e00287008aff12b41a489b68afb14cc13285c088cb119454c453b88ca14ea01cc97d007115e62328b148aa72bfc01c45518da600e229fc8ad007114e648980388897112c01c45358fae00e2298ca850071048e0918038811b023401c439d873a00e216ac2d5007114be3948038897b12f401c452b8d9a00e2150c2a100710c6618c803885f30be401c45298fe200e2240c481007112964ba80388947268401c44a1938a00e224fc8a90071127646680388937274401c4483920200e223fc7d9007111f64e6803888f7272c01c4479906600e2095c12b007111ae31e80388893219c01c4443921600e2220c6110071108e46d80388827232401c43ff91a600e21f2c89d00710ea643280388737208401c4397902200e21bfc81f00710cfe1cd803882ef05dc01c417582ea00e215fc2bf00710c562988038860714e401c43018a6a00e216fc52900710b6e2bc8038859315f401c42c5894600e2161c49f00710a56252803884f7127401c4255894200e211ac4650cf105e6232817883f711f401c41e988f600e20e9c47f0071055623c8038829314bc01c4075889200e2032c4430071018e23282c480b7119429f402588ca0b0a011c49b00710086232857e803f098c596400f89d2155a006c1f7050100160078005001a00940118005001a003c00f80750cce08e40a2806500c6016c07e810301ca2b0c0a483a10d0621041268021009a0bd418a81990e12074a010c00f003e001400680750cce2b0c052802302920e8434180bd042e053443886131082093411c814501fa0394031819f0042063c0e9870904aa113c0b34149801e001400680750cce2b0c11c814501fa0394081806300b60dec3f583150d060c040268841031e09344b781d28047003c00680050046009611a86728047003c002800d0dca0524002800d001e01d43338369003e104401280230cfa0e9c1d08ac30cf61a0c05e88410ff2093432d87310b9e1a3445b85870d12165c59388530af2132434389e508862b7a0a4c01f000a003400786e500ea199c02d87eb0d062b0c05e87f90cb605142e7842d0f8a25b441c8ae501fa090c0264075815a19c2010c10301fa01240728300803f003c5618005001a0ffc13d80750d06003c5618149000a0034342867d06be0e8c33d81e9015a199c123868d0042007c2c98ad702a907a603a868302920e8c33d835f04f6003c002800d0d0a07a42d384c9052a1a2c27e84f50cea059434341e984f6) (ReplayFast.packedGroup 6 0x10fc39985250e86074400c83db0e261244537872b059618a439f86ff0e7617dc14d862f0c6621c432782e905ca0c7c18d841b01520f82314c28b063e0c6c20d83cf0e4e14e61af837887b7074400c831f063614e439383db0e7e0f3c20d43db8a721c9c2fb83db0e7517de0e880190a4a0c8418d848d128e15141e784c90beb1cfc49185a08a730f2421b87330ac610d4190831b054614e439d848d1416151229ccb37099213d42cb873e83a30f2421b87330bea1cec0e88539015e1a6a0e8c3c90a4a1d0c21f856700a60c7c18e831b004a1c4c2488a6f0e5615ec4b48727015e02ac0e882d08beb123418e869b079210dc399843f05ca0c6c0578a750e4e18d4428829b05961c4a292c3c90ac6245a1edc3c9086e1ccc21a87d287930f6c399848907910f6e1ed873b091a0f221edc3c909221c4c1ed81810d36174c292897687b71d0c2fa83db0e4e22e456545f58e86173434d8019063e0c6c4a3841f025a04cc3c886b70e7e0ca41e786e90e4e1e1c15184c9147514e61ed87268a4b091c23ac0ad0d6d0f6e59881f100c50f2618e832108e10ea64ee8b04864b2224554832487270cb41e984208703094c29c430d815a1b2212bc5f709cd09061298a4683eb27ac0fa40198cee0904378825700320bf6121867f0d1e03e4516425780320224121887707250906351801901e6067c120872f05fa1d942c3859709b6133405782570f990bf618683c90ed2006412181f705fa0a0433f857d048204ec2c386a301e624f41c0817f031608841d48755081602f41d88217014a128c0b685e48753006420183a8870300640fb8243061a0bf4140867f0a0e1d841e487690a6615f412085870826077c244843702d215a423a8217139206cc1c084ed0eaa100c3a243d9842608740b4817f03bd0f26120830d0032090c17e81f7050219fc2c380f30e5e094c3e683db0eca141c3b0880509c213441ec82150792252a283c4f9095206cc0eb855887b71a8c120825310821d542c389ef059226cc3b08065058614e217ec24107b6006412181f7036606c4264803f084a0bf21edc24d0482161c41b430d84821e1c12085870d46006412180f303ee1cbc26480af0e920f6c3b081b302fe0c3411087650b32136c2668ab287b70904079872f09aa138426887650b9a1da41ecc7cd13561eba1c9ca5f0d090c8e24984d5015e165c0b1856308aa0294191830913ad0e4615184ab13f2117a0dcc18f09e206e2186c0190952223457084f9115611744fd87410ae215cc223828306ea038c1d680a307220f020cac5cd13d6065402041ed894e07b217ec8050ed10a262558824834f160412983db0ff2201454f83d91295065633f832880a3065417e40198db200641268051034e12a4186874907261da414487550af6223425d84030d990e4e00c8051034e094c35f86f085131b6402881a705120c343a484a90ed2173435188b703da1c6a1c5c1cf0a490c36120872f00f90a2602881a70db2090414487690b02165c26484788513019425482410e5e11242a88169042e024c0b0807d0f121d242f0880f072e1bc4446845f0a0e0b0412ec9410e81069e33d86d880a31a8c12086d90eca137400c824d0e5e05943b080af014a2b540b087490f1218a4028848d0b2e20142f085630aca160c2c2878d0f061674184830504ba15140898117042e11bc1c5875503e20b2c38d405184821b643b281650ec213742c8872f00ca0b0c1cb839b101e117c189850f100a178426087690de20b6c2118507118e170c1c982c0806f111c144401984821b643978215042600dc02880190ec90146109816d042a137424685970cea160c2c280930f1a01f42ce83050c0a15340f28ac08033090410a8213006e05943b0816d02d21cbc10284a902fa1a8c42080b715821d543c4806f00a21da440284c91576118c1d88019006a0a7c446874480a317342bd842503ea14cc3e889670a660c443a240378c7e058412084dd0e5e024c00188710c3617d40b8805103c6071433a81a7006e0c342ce463f82d209043b287010ed21604563863e8e0319ec2a8c02300ca154231fc58110e616cc4da8881100a0ecc185863e8d7f1a8c05686bf04722a24254888d13f61b34179882e8d9b1d143a084f7147507b615187b906e20de20d4c1ed0a1206a406e86cc811b171404646f589ea11e2375c1490b751b0e16281fa8cc70e8c19f42418ece2a2c12086630d86169c12386768dcb0bcc4e346dd884a2b4c03646c385e61b64361854105fe143436e84c90d46058405280ad0bbe204c35f8617055a1cc430887690de21a1c12989ef15491b7624c871b0546204a361c765123e1e4433d466384821b6454587670d8624ac48f86630e8a05943b082a90a020de443184ab1431198e331816513de1d8437884ef09291b0e35187e30d85198e0b286630ec11b4e277880a8a5b14b403642418ece091435185a51256090433b46c3815a1afa343c2590a3e21a410942418ece2a2c47a87650d0e07dc12288350e8a290c44487610992124c16a876711ea290c3b0876502c610dc12086f1122a1a7652287f902e202dc490468789e6222433bc6770d7d19ee0b287608cef02b435143a993921d12120c76704820ea2331c4ef07350b563f08454811b052404682d48c570b84117450b816202ac31083b90445141e105869c8753))) (q (ReplayFast.packedGroup 6 0x148a372c3e914391b6619088de8da311e43da46cd841a18ac073806c8373063c11b84f1088a06e40d9846103fa1bf217ec2fd14251afe03281e88d6f174c3c8877102ca1efc37146b38b06165c259c4b30962116a351c2b7142a181234dc06104060374315468f815627d2342c5d30f211976264839a88b7124415b84708287050c036430f88b60c3c2ab4055874a0152288c2e10459110609d82610501015e22081490622157c288834b084a0e7202ac34507fa01542be8057003107ce25681f28c3f01bc2fa4185830a187c30c865c872b0ff41ca41ef83de1572341c13f028e01b233dc4ad0ab1014612682530dda08e451585ed045a01443824677847205141404675828a10ba2b0c4ad0ac1193e2bd83fd0b7d1906019817c8c7f273c22880970ad10f6e18584b107b518c62c088f88c5f0ef420645d1868a11e40a3813f0ba1165644687da85bf0d843c042dd86be0b2415f859504aa0b72007c2df001d18b616d86ea8c5315ec4634623920e2a5c00943d185460f44409801288570b241af842a87d718cc1504343868600b21adc2b7070e0e241ad83eb0f2609ea1d4c51502a9014e02983a88c23014c56d425780a6095a191c0530645069e02981a680fb014c03e413580a604d22f0c0530bc117fe0298b068997014c26545fb80a62aea2fcc0530f1917de0298abc8beb014c56045ef80a6260221dc053087504e602981388bd7014c31145e980a628122eec05313b517660298a008baf014c4c1452580a6267228ec0531331139e029896a88fb014c4ae442380a6206a20ac05312b10f96029892e87bf014c3d643db80a6139a1dfc05307bd0d9e02985dc8643014c2f4431f80a618c218ec05310b90c6e02985ee85d7014c2ff42e980a617ea02cc05300b10b9602985f88543014c320427b80a617aa103c0530d650786029884883a3014c42341818dda27bc3a7412b877e15da046c51d03c6152a02bc13f00d9014e0e8805280ab0d1c0a3801880a7014c399820700a61ccc0468727063a0c6c02a85250e25015602a808d0e4e078439f83db068901560f080550e26060423e83e50256082202ac0530e6602342eb872680a7176413d82eb05d20b9402b805500a60c7c56682c9057e0dfc0ba8321074a17d43a1842307fa0e541b28367050e0a8420a447d83c20c8422981808643078439f808d07b61c9a046c5d9011a1cac18fc5f70d3502361d187e50119081e103873a84bb0a942b6836306c20a1c34682df089502362ec869b011a1ccc103873b03a217d43a1831f063a09540a4849d07921caa046c08d0e2607441cb403986be00e4032825c840f078439f83210636135410342dd868a0ca41fc82bf08fa1a3416e45f7863e0c741e4418183021d0a2fac1e1030110ae15f8594811710b4045842a8ac30d142b045d9811a1c4a2ebc31d063614922eac42b086604840a385d180da082418a855e839316340e441118b1a0442084c109020d173e48c86e48b970bcc30845c785e62ada0cac263032916a602e86828afb17342be4431895222aa208c4110bb10ebe20883ae875b10441d6434f88220d3a1a6c41106991036208840c88171044205401988620062217c42f003110b62168018885710ac00c4433886600620a3c147003104f609e8018827f04fc00c43f987f200621d0c3a1003110a62148018874b0e9400c434b86960062213c42700310d1e1a38018868b0d1400c4401880200621fdc3fb00310ff61fe801886830d0400c452f8b9600620a1c143003111e62eb801888eb174400c446b8b8e0062229c5cf003105160a28018874f175400c4329874e006200fc329028a173433f857d13d615bc11c81410c5614cc00f8ace87a313bc3fb41e1811a1c4c0e881e107a20e5c39343d183a2023438981e108a6019414a83d1003217542d2824701621ada1e8c31f063a251c48883d10e561adc16482bf048e16942e485d30905114e0328295063e0c6c27789070fee168412387270baa1adc00c83d1083511262808442882b0054009800b0c5907863998321063611ac374844903c2081420a873a8893114c00c808d0e260744224823b0e660c8418d849310b21512235c45300321ccc0e8808d0e26059436881f7048a11d4224c73b08d611243a1447586420c6c24989510a8a248c4794453811a1c4c18f831d08a60e941d3872b12221c9a229c69b0e660234389847908a611d223cc14508e9114e2ea83210636091c21985a9068a132439d82078926151207bc2c9057e074a046c08d0932074418e831b128a13241cd873308a60b2a046c08d00320b1c0e8873b058a03dc3a181490b96081c29782c103f605dc095806c81ef1cec0468181123a06043c8873311ea0594368408d811a03dc39d82050893060448b8a77124a174c2c6824d025a0a0411d86e881ef17d42648181122e163424a86e8811b0c7418d80f70516023443f873a811b074422484970e66023423c444981ee0a2c18e831b059502363a181d1029203dc20882c7089202342a884e905821cfc0b483db0e4e1d0443689be81ef074407b84bd0e6517d624c894481ef0c8418d849701ee1cec2a284c909aa17d207bc925025a0c7c18d841b0e8603dc35b81d1058a0814398832908821cfc52786e88a4b125c3e143db879e251a1e4c0bd07110746172831f063a0c6c1e48567086e) (q (ReplayFast.packedGroup 6 0x21cc51785b1083e096c290833712850f6e47086e287ab0d841ed438f8d261d0401c86e303ba1b842c0832d06c20aa416385410a1e0e6c010851b121e25441f186cb0782286c04e86af090e0e840998ae283bb0cb42b780390dc61a4c163838f0d96149c05f85a70e1e1b7c26481dd07f20b2416083d487f30d841638021131e0f6e1d083f911a20274243438f8d26094c42086d70b1a0d84163821f01a623441c7868a865b00e43718361055a0a2c349849b07b61b842bb84570b4e0cb4293c0ad15550f6e349828b055a0d8401c86e309360ec422785810a4e1b2c2bb8065088e19f41e083e30b32165c2d8890f07b5149e3498581058e094c3fc87af108202d41f186d7073e00941c0c06505860e0224dc671065b1b2c12988410dae163410a8a450b6616d405a832d039a0f8c1e0839f01a60ad433087fd02a6074201cc60b0072126c16d84530d7d126e349860b07421b5c1fd8841049a114c2df403986c20ab414582c7075a100c2bd83c1126a0ad40128039014219340ac85510dbe119e24c8a0e8753132422c8457075215120fdc2db02a9024e22a8955086e149a02bc8b10daa015c04981690936084a049c149058a154c0fd87e5071a18b202bc6cf00ae03cc458849101261b5c2bd84670d2602942ed83ab003e181a233c14d02a2084c4828472812722dc15b8a150c0a0534214405781e622c436a852f00ae17c436780250c9209341098215029a02d404984670c0a22dc36b46498d4605340a8864f0c911a8e32786d7116e1a8a35fc3a10dae22dc34940578a5e126c29785410b22084c0b485510f7a0b1402b464995da1b5a233c57b08cd18d60e581708937093424d41df862a077a304c5830b0a0a82303c5870d950db61b685688b5b151c2d685448ac311e42b044d986be0e8c26c45f188f2051416645ef8c62146c48781170b6f151c2a281c10b5b01ec2f545a98b9203122b3c3a1130914de22387c88a4714bc24d44d9857e0cfc3d1812908190d7627786088137026c05e835c896f0e8c0124349869216a2234c4ab1325119e1d087aa825704ac1e0444187f610ba214caed091610fc2ed43838706164a20ec5770b860d8420543e98492204c2d282b10852297a1d5c59709a218fc292439587420d7c2bd839487070ab4557435986c60a1a1aac829124d047e1a3806c811715ec1fe842d011616ec08f853700d90cf6057874e866705a410b432d82d2121428a846905921afa172c42f085a0d141d542d786960b82166c329068a10ca15dc479028a0814153844105c20d2c2178a55081d0a9e23c8a3485331a4405e8217029a085412d82590056147405786bb02d21fe4358829901a2009c01486b506520a9c36081650d5e08dc0fb80e902fa1b1c25682cc853300ac34880bd042a085c12d8259015e053453a8635014a177c30b81710532147435d824d0ff21ac409680cf00f20aec5038329054e1b040b286af046e03a400686c708f20b364d986c485770e2416685af0d6a0d44194848509121ee4360429985760e241c385af0ace0d4422d848905310aee14586bb140e04d6194837a81d30e9c2d2405981d208c2015c02b04b2096c1f4835513fe04d415d869f017a0d6410b838900b211bc2f842bb8a260d5209ac35511c20fa44ff802b04b2096c1be841d05760b1c1d6837b05160cb41f48499066a29c409a42bb86aa10741f489ff0b021a6415d838305ca15a4352835309b10aee1f4841d0d3200ac1aa89ff11c20aec37482530d2a1a4403782d7078a160412c825b052a0cca16bc2b514920b5a199c2390a2a07ec199841f025a03f406e81aa8667119c19942bb84b2096c1f4833d027221d40ce82ba883b0fa41aa89ff00560df405e841d070a0b1c1a984b686ab0d5401583e906fa1aac05e88cb070a1d441a9856512c6107416384b7875a0dd2236c6390541119e2588596883b0fa405e835907120cf612c825b11ee0e0c233846f08d90cb61f4802b0b5a096419683c507a60dd41a98a6f096e15a2196c02b04b2096c1f488b3083a1ba420d84b102720cb405e8ab107bd0b961f4802b07061224236821108de0e2215dc3e905ca0c6c4c883df0c9218ec290833d0576107c58880bd02710f5603282c3101e18f417d43558056094c303852306aa181c2db802b04b2096c12983d50dca0cec2a684c9092a1a521aac6070056094c34a860707d216dc2f786a90932124c34c86a50a6a0e5c349869f02c20d522f7c23b0bde059447a86928dd31ba420e461b80ca11721eac3e9026a23dc57d887512f214644c888e7033a106c1ea8138826b0fa409a8139130d181e1f480bd0056085c2db825904b60d6402c85f18c3629fa2dbc3e90b6e02f41c28389042e1594237896288db17c410b438387d2159c23683828be3295c52645ef8ba625dc352446d8ac611b44b145b78056094c1f485230c0e12341088a4a8a471a5411d86a90183174c2d240bf89ea169a015c84107d208543f385b7018215942c585890a2a084c1c18169039a0ad423781fb0666121420d80bf05ca2bec2f785f1061200ac16940bf87d21f9c2c585b70b1208540608213039a15941c1846f0666106c0b48515056a07ec24280bf0a4626f41698309054205343c946e980f2106a291c04f07d21f9c2db86e50aca162c2c4838306660aec20d86370c720c7c332830b0a9a) (ReplayFast.packedGroup 6 0x163414889ef0ff2084c3d7890d122a25440b283e70a32030c111815303090a4614c86bd04a6163447c810d0ff2084c3d78951016e05a428a851909021ad41ed8291051e1e62158c76d0ede1b042e987e2853b0fac14d407980520b4403c80d08513045c577428787421e8a08cc119063d087610e842084830f9c4bd421d8766107a0c9c3c306dd050e1d0868a827b27d42ff410f827a050a040c715069d01461238051000e007c08787310e4a1e3c4838a97032624fc3a080810b9e034c37381ed8b1a094c10f410f821e03a20c1c1e51011043e028810f03060a8c0c94183803e01440c1885502ca1d5a0c1c731003e00ac41541818d5a05ce01586a0821f014414e87e305ea0bcc1bc87090ada09f41aa405180a21d3c12385d312ee08943a54051848e001c00f85a5021e17243a983a70a82091c38b84ab00a200ac3a382c9057e0c62028c5c90ea6146c2468247152e0e9c2a08717005606040b9816f00f62624238824d086a17b414486730416014203dc51b057218ec31c81830fea151c03d83310636096c2eb4183899e137c4b8897b054105ce28d8a4b042611cc23b83e707da096421e88e712e2137c2a2415980561d1a003c01f000e1f8c2e485d3074e1d4c3a78499066a05943a5869f021a05840ac84c9034a1fa41cd41598d0e15340f2851c821f05943a540998b1a1fe410f81730b6a243404c83b8800f091c00340f185da060c2c78221043a043c2f2408385960b3c19780cb09ce0e1a003c0e90b4e0b1c3f180f1000e24fc040890703261d0407185930b96115c22c85d3003e07b4081804d00de020c03f814b09921cc40be815902ea0a1c00e8b010b1a0902143c335091e0a1c2478335131e0234356893d0a390a1e3fa86fa83db09f43f14193927e241c40983790c46005414340f1862603c44034007858e1f8c2e987ff0a1a001c24a40f183da0dea003c4c109860b1c3f1873114b20ac40818101000e04ec33f827504fe0fe407881930ade15d44b7809d075a0e7c012841286130ce42a6422582ca007a0f6c35f075900ee0a280fd020600ec06e801b00da1c240c941dd84160892093c347085d007e00f88b10da90436098825b0219047e129858d043e24243d7408b877a049c205405789aa10dc2ce8b3508aa0f4c548805280731a0c21684330802047a010c5410f7a19ea00fc0210dc6007c1b986e0803f00e400f86df00ae167426484d508d21b6a02bc01f0dbe265401c83910db6206424d81630b0a0c242fc80a50d25007e01c81ed0072008437186db15ea1a4c05680a50d5e273c00f85f10c0e149201cc0210dc60f54370805700421b8c04582db0d9e1a4c01c845303ba0e74180824d0b7621041fe86d680731b3c1ea86e10d2602944ca808b0042268c1ae80390db6058c2ec849a8073161c36585650d261b8c16d80650072101c38482ad0cd50d761ea86e10116165c40c84c907361b6a045c3d50dc21b3c01086e306ba022c229869308fe1366145849586f614e41d6408b87aa1b84367835d00421b8c34980ad116e1b5c1af808b132e11fe24880a509362114065841c81171a4c45b86d706d2077435f808b0c910d761ea86e100421b8c02bc6df0b9a015c1ae43d580421b8c1b9c73106bb1abc056869280431384370802106ba1b3c24b849907a90d7624285ab092a0d7436d84930dbe11fc01586d70746182c1b9447f8ba61744166435d854611fc1ae82df005607c436b4495891a12241eac6df0d0a1b6a1b9c2c909b1008601084e10dc2215436b802b074e169411d80b90d95008627086e10d9e00841b983d50d261b2c29385a686e7132436780210db6058c27086e106e60f5434982ff0d96149c05289cf14ea13ac2d286250c761a1c1d3802b066a263c2a682bd109e079a010c6cf09c21b8405c86cb092a0d7427780211025138622886db100a132405c86cb155e0aa41568693015a0294357823901020384326814b0bb511462c0880509a21384440863f08a22c9415044b986be0b240ec449b89aa124c4e0446b86be0e841ba441d9376085a16fc32905bd046625c895a821b02ec08683ed023100661a2801887f3049c31743ab8b0e0eaa1c2c545038617aa1b5c385022e0fd20eec3730dc21a4c0ee86db07f21b7c57a8819014a158c2c281630bb20daa1fcc3730dc21a4c0ee86db092e15041fc84e109a202944e7845104ae18242b483b50b310fe637086db0d260fe42cb859d0612266a1fcc6e106d22bd42cb859d015a16141df43738d26077436d83f90d96149c2d285a70ba61b7c286831306e611ac2b386e308de1b5a1b9c3130992125c16383350a8a14541b9835f100d0dce34986d7075a00ac420885706e61b8c12685710aea107458b85c288df00ac1d343f983ba0f521edc1cd092e2a0c47f82d3059600a4237860287ab1b6c34980ad0d5e125c16387310dc6094c52287f912a21ebc42081cd0dae0d7c34583a101960de414582d3150623fa1c7c5870f162aba0eec0210a720772196c44714c10776010869306f20d4c2b680398dae02f416382c1042e0e1c0b482b709490086349874100721b8c19681dd071e1b7c01082c90dae210401582530d961cd415dc2390575008637186e10ade008405c86cb0d261b8c16383d507b604cc357895f04720f8c51c8a2a87b71b8c2c083b107260f6c357895f07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4a03fc25d05c61dc421a84f308f208142548341015a1b240a289fb08d61d7c06f80fb009a01fc0be81690fa90d061a08ae681bf12a44fd84f901be036c32d84470b2913e623584a913f60514102847915e20de427a83bd01c619d432d834b00da00d43e344f5895211e42078741085e13a41a5852d0da113ce05686c908d60aea21ac2e30ee20c3416ec145052211e4044843505ba03f401f8125095e01b2171c47902ca0f6c3be80ad0d92051404482fd086a1bec126858711d10b760a2808902050976163834508861dc4256825d06fa0b742448437014a058c0b285df052218dc15c84710a2a11e42af425d84ba1d7c194834500c60b8c01389a684bb0ca409a825d06e9110e1948345094e0a8c51e82df03e220344f6806309ee110a278c0a5139e17a4513860889db038c07d44eb90fa156a273c6ab09c702bc3a844e1831601b20ffc4b50441025e04b85fc803f23bc00f40d981b2007a0cfc1ff003d01460cf8050800f067c00344c39486007a17ec2fd003d07be0f7801e897f2a3c00f41b98372007a1f4c3e9003d06560cf81948023004400f4325864a007a257c507003d0be617c801e800b001400f400d801a007a250c835003d01060cf8040832f067c0cb448f8d4e007a240ca9b003d11fe516801e88fb222c00f44318862007a23bcae1003d027e04f801e88df14d400f44698e5a007a22cc4a1003d115e510801e88ab230400f443d833e1c3a0abc19f02ad10d64b2801e88171e7400f43eb8c8a007a1f3c509003d0f6e47a801e87ab235c00f42298452007a1e2c879003d0eee450801e8773067c43d403f807e007a01ec03d003d062e0c5801e835b06b400f4187830e007a0f5c1eb003d063e0c7801e867b067c28741af835e007a197c4f3003d0c5e278801e808b011400f418d831a007a124c249003d07de0fb801e809b067c0264199833e06620cdc19f033506d60da801e836f06dc00f40498092007a021c043003d0bc6282801e836706cc00f41bb8376007a125c19f0495090e276801e847f13fc00f423d8a06007a0fec23f003d057e0fe801e8113090c00f4047847a007a00ac6a9002a183201dc4e513ea182200ec2a3100a132450c8284802f093430f82e0802b1aa419e80150d5208e410c801d0b4e1de401d8317002e1a6c023801f03ba19dc12688410789011e11c8219003a057a01dc2391462007c0ee8145007603f40238a5a802f005411c8219003a169c3bc86a904e609f42f68089003e005c02381dd0076296c07e41dd934605840528a750bf604f200bc015047209cc2f6827d062e005c1168a2b045e07740c888eb01ba277c0364089811228c400b401586d20cbc12380510fc6005413e875b0b4e0d7c0cf859105e20ee2197c6f70ef21aa4197801f0bc2058453a432f8d5207dc121832f028a03f406983bb078b11ac3ad43bb908207b4126877b08a60a02197c24303ee067c2c386a901e616644d180a507a624f405c87870ef6132423e8257146206cc413824d095e2774475876d14820e6c1c883750a7626fc1d642e789c6201204cc25301310a5e344801e8313062400f41cf839a073c10941b18362007a085c35707ce162c17385b10a3e0eec085832f03262764374827b0c02025414b8792875f162432143538b922cb439886bc823302f40f38421043a195c32a83d3079e026c08c431f86be0e842bd83fd07310bde34880bd0d7909b600f875d04da0e9c2d142458d2e007a0f3c2f7083d01ee21b851b13161e0c12082b900f618ec31c8627099615142a3833b03cd060608885ab030216341298165003e09141b488ef06be174c354849306a61a6419a88f90f5e24542d98a8707c6146410a8213016a0e7c15a82cb051e0c7c3cc861715890d4e08885ab03020d7c129858d07460762122c165003e044447a86a904a616342d98519121a24543d7869f0b56060410a80b5048a0d4c388850a848b1ebc1f182530b1a23e40ec8529075d08964738b0906dd070e54e801e82a7137c1b74127895a1902088c3a70b42089435485a5048e08ec12286910d2a007c08886ad02a61a9428084ef125a0fec093816113c602a42358391102623442ef86a10d320a2c06985f30c2e27dc0e182b705b605c4437412787f6123424c84a305b61a6434181270db9044626482250d52072408881650d4a05844f180a90722177c34c82e909320c260f28308844b089423a85a0844b13d411286a4861f008c27b830e8403080400f43b990aa2ae4081428586521e02112c4fd04490986487888107660efa127c4f9003d08de3388576838b1e9400f41c3849e084c0e2821a835315340e1854480b3098402c40d98fba06a426480d9045107fe0ff823705010056237891a80270054005801305090dce26e854686df239c2a2435d887a12fa1adc49911050d5615b85630aca229c5764339878a150c59a43318b02147c2d981c10a950bb61e9894880e30cd418f83df0c6e0af43fe82d100e601c417687df05390cbe51786e905d10c66455801e85eb098c2de42f3856e213c3ea80bd02da05bc1ad42ed89aa220a148c1ff003d088e11b801e830b091400f40c381861b1c2c388190d81030e36080c302a7091411240c38d82030c33c86c88187030c14c86bd04a6240c4a885150d22084c0b48481028602bc35d414386be050a061c2530532) (ReplayFast.packedGroup 6 0x662e680010d82233c35d857d0b821a0c28a81491076007435e8a070652006200ec39500aa0092000c8cf0d760004363801d0d0a1b141c886b500ba008c2d0803b0b92146c3644023919e1aec04b80010d8e02141c886b50d0a1b14011833500ba126426485010b3e263c2a288170d92145440987d1051601a435e402380021b1c46786bb010a1a14362805f0d62007402e835d07221ad424c8161004611ac28086bd102e281c4098a150516020c302405d80021b1c46786bb010a025c34286c500be1ac41c886b50932033c1cd84bd0b3e1d0402e86c9094602fc19583350d06110205fc28b11f60ea204bc05f0d6200043638085003a113c07485a50b4e1724264850112621b2440b890d122a0ec404b848d0a360d741b7409780021b1c2d385a50b921b24227893100be0174358405f80021b1c46786bb089e08ec2d480e90b4e02fc36484c912620a6435e81f10d6a263c02f408580021b1c46786bb010a1b4c35a4085919e1aec00086c7003a13bc44786c50076008c04284c5109a0e6c145851b00d21b2435e87f306a60d7c314815b032d021600086c709de111400e84c70a2a021435a803b111e1b12042c0010d8e233c36986ba8077008c24c833516121512011c3a70b41007600081c30d8d000600080eb003a008c36284790522093c25780848047265400e80eb0002233c0fb80230d62161c2cc859706160efc26483b7105a06ca011c01d03ee265407580230002233c01d84c909b606cc0c4868300821b242c082608083114c1dd403b8046123400e80010076114c020403b8046123400e803b00831b242c085ee8077008c00e800104c6193c35e803b05761ad201dc8cf0d760a8c194824506ed0076011801d0f0e1ac40758001119e1aec2cb88050aca1b24229804104c6193c2b686bd050a0bdc0cd401d82a2007401d8598803b233c00084e509a6137436280d70d62132407580230d760efc1d983b5037204f4364801d012e1ad209ec479119e1aec0ca864f0ad61af459b813c8373093413188730d910546052869081af1f342f081a302c20efc06b878881d7008c00088cf0d7603ac36481b905160a8c35a802509220e5435e8a070d66054416587cd0b3a166418386b1142a18244fa82228373233c35d81b904460e3c35841b9800203ac36484530046164446786bb049626d4131864f0d7a06e42ce837b06f20e441b886b5140e12140a841b98992137444986c481d7233c35d8805099203ac557401d894e0072075c881100a008c00088cf0d760a8c35a849108d61af42598a0702a1025e537846b0d79008e00088cf012e1b242c081b91102201426480eb0446008c2fb41b9812e1b242c08001119e03ac0dc8881100a17dc264802389ba0ecc36285b10046145436841b9919e1aec0dc857506c20d8c12280110d7106e604b86c900ca033c00088cf0d760cb42bb820d0cce0a6415685670d79025e00080cf012e03ac0afc4530082128c07d40978002114c2518001019e164404b80fb01d71ac432e8786812f114c03288cf0d76092c13182c30736148c1ce845f05520cf2000c8cf0d76113c12e82dd0d6a00040dc80eb049e0bc440b836102be025c06784bd00ca0ab411b415f85ba1ad412e80eb049e1b1424c84c9066a151428a835b119e00040dc82f1102e2cd42278263137e1af4160815f058601940fd415f866a15140d4851700d226344e1829d0bd60f4c462839281d70974000822303ee0b7435a88cf0d76113c0af839b03660624042809704c603aa04bc6c5066a124446786c90b021fd419c890f0a360cc417684cd0a9623c415080730c660a6c422408583ee06ec21884a90dfa071422e80850b9a13aa000c6b10b0e1e2c16e86b504ba113c1cd84910d62161c46787870f9a268c185800103c2176c2b4814d085211cc04b84b1064100063c38587000202540b381ff0c2a14920afc223031a082c288815f03650b7612e88cf0d760a8c1bc8245919e1aec2b8836106c6091433388c305e20c5c40b42bb916e1a4212ec1dd0d21095e0b286c080ff159c03f419b940e0e1a075c38301cf0834116822f031203ac073806d07d60f9c021c0430375054633483bf060a20f209eca6f0d6904ce1af866281f7098c22986830b7e03ec1dd404184c6114c02040fb88020f9a06dc3150312104a067c2db05921b2403fc2990d79017e161806505921b1425e839b051613bc24182b5057e119c35a405d85321af4164858d0702030a026c1510876176a007c04d0ee201fc00781330d9204f43be80af0ea6077423b825c809b003c09e84f10ef9003e00782e30ee1003e23c80af0ea6110c392807f040a12a41a080ad0d920b7400780a5111e27d406780c913da195c235821507621d7c4d782b707ea0e22007c0af0ea6110c05686c905ba12a44fd847900fe04b4026805f00ba0d2c219842f001e0e841c6840f0ebe0aec06383bd017a066c06d865b02ea191c2b784a481b7028c2b783330949013625489fb08f208141a08443006a0134298865b06b20dd427683a106f203ec06d84f480ff01fc09e877d015a02bc3648753014a268c2a080df05fa1bec3c387cd07a6095c268877108ee1c941c9825d136a27d4308425d895208142188089049e1164154888f081606cc1a784650ab504f635b830c81bf04f44da89f50076149203fc07f015e)) (q (ReplayFast.packedGroup 6 0x2123c24700010126024800081cb039400040dd81ba000207cc0f90001038e071800081c3038400042698b561042133c5ab0819016e2d5805a84cb16ac29e400f8b86003a131c5bb001d09862df800e84bb16f4007425b8b82003a12bc401001d092e229800e84930c04007424584d2003a113c26b001d086e133800e83ff099400741fb8806003a0fac409001d07ce181800e83e3098c00741eb8a66003a0a4c149001d07662dc800e838b173400741c18b8a003a0dfc5c9001d06e616d800e834315ec007419f87461e9a0cdc25910d5065e1d3801e832b1264422419380ca0c3a0b7c35703250046105801082d708142b0415f8522120206ac44501a9033e22780ce82b706144f341518a96151c19a84dd0e45042e085859c821f043c0004145917e003a09ec3fb001d049e000848f0d29047605485f8823710fc5684047808e0002085c4c90c35004e16f832905460d142538a3d101a004c2e38571102904161fe800e8207137c2a64007815a02bc003800081b3160447080d881f70f0c08540d981b20002040c0810aad03ae08180008113000404480fc81ab0c5c46140cf89f628943bc40c380761c8a04ec1890d06003204bc43f1421024e05e8746810b1bcc0ea8756807711d408887e30075020e08e846b018d01fe225863d05920b02038c0ad022101a6123803a80bf01f4355405d85c208c202ac2890212261a028c4b50c4100f60448000801f1ab4057805d0ea6003c028844f00aa1ab40568001007a0ca43058324801f1ab4007877b00ba1df419184d50936165c14785850b06058c05285f880bb1ab405780510ea6015435680a508d61d7c05e841c80a31d4c02a86ad001e1dec028877d09ba02940b087930cae11ac3af8841017a165c2b2858506d5014635680ad00a2000202ac6ad001e1dec02a8493091a12643b8872500ba0e5c3a9405d815e1ab202ac6ad001e1dec05680a5015e000402a877d03ba268c4ca82fd0df6161c3c3852505da081c026814d00af1f5454940558d5a02b400080af00a21ab40578753015a0004052800f0ef60924261877105fa273c37d8665127a169c19284c91026010c14580930b59014e0ed817c8083078c0f281a1082a0ba406a821a807b1dc40b28249007a01242508103020207ac08d403d864a0fa4305403b815a0002017c4c30001006e0a2800080331aac420875c80031a4400c86c50002030c358803b0446233c35d801b049a098c01e86c90532005c35e80cf06be0e840ec858101d21b1a00dc03b003600ba01ec0190d8a00ec00080c30d621b0424988cf0d76093413182e10d9201bc14c810d075e2a1c00b8213042a1af405a80b706be198c35a83350046135c1ef816b0bf100be00c86c50002030c35888cf0d7607dc11182310fde06240c7818d00820834333802f01d203ec1ea807f0d9100be00c86c50002030c358822304620634020820d0cce063c0c48575119e1aec1ba802f075a0a94384402f8aea233c35d837500321b140fb83a30d6a014c40b834d078210141f1806d130e00f4096802e80a7233c35d82ab0e11010600c86c50002030c3588223045d00e628c807080370064362800101861ac436088cf0d7600e41068227041608ac333816503ee06c400d870880730064362800101861ac43608039019e0594111822d0312010402a86c70b4a027c2e484c900a61b2202ac0190d8a00043608493019e233c26a80530d9215ec35e82f300ad014e00c86c500021b042498299131e01ea020c0190d8a000406186b1044607dc3608493086e1e0c07486830d8e010426a86c90c62146c12d85ac8073027400086c10072059400c86c50002030c35886c1119e1aec0fb822300a61b2414c86bd06be0e841cc87ab077a1ec415a83eb13160cfc1bd8a59062606ea029c01908a615e40af403980321b1400080c30d621b0401c86c90b521b1c26a8b35014a273c0294043839e151c0df81c1042500e604e80190d8a000406186b10d82124c46786bb0b560a6408683f90d7a0d7c1cf8399056a0e8c35a833502ca213c01184c909aa027c36340238d0e17ac2a6401d88f21a0c0cf401980021b0401180010d82006422886c88033000436080190086086400086c1007205242448515003a1af421b847302d220ec50385330b5605bc0b682050d222104093806d020a09da021c6b10756010a01cc019003a173400086c100721ac413182f50b8215bc045822f02ca088a021c0010d82008e363816507b5007600e82050af6173401188b50976100c0fa881700721ac401d8223047e010a01dc00104ad00e600086c102ca00e2011c24d042900762bd88cf0d760d7c2e680b5003a008c2e08399073e12dc0a440238b9a15ec05a801d116a081420188170046052416283108047000436084370912173405a801d0812006434880230a2a14cc239806d00de08442fa40398032000436083db07561b1a011c57b06fa0004360835305ea1b1c1d586b0803b08142bd85cd119e1aec126842500de084c0b4801d080616e401c803b004a1eac011869080770814162831108f6205a01cc4ad1625008e1098169119e1aec1d1838d0bea1b0a00ec57b06be0e641cf83a3004a18b200cc8cf0d7600641268215016a0c7c17b4019919e1aec00c83e307fa1af417b8389003a281c291401d8b9a0ca41a281f30071) (q (ReplayFast.packedGroup 6 0x71c06941478496051c0b281f6828f05941004105820a07fc0a3824b044e07640f8800b002a091653989d4844f0d2c217421f81121a52082c00b020a02b40ecc00b04de07fc0a381650535041613781d903fe051c0f886950b0e206400a81650209069e125823901ba09842b7831481eb006c11c828081df07ac0d340d38496088c04e822d0462083407740898b0e087c2cd80d301ea02220cfc0b5033e1d42100c01b007a0a02082c29104960a0410d81ff06960804135842f027a24b2041c3a1020a067c041842c83f3092c0f8800c83db14540074047808e089c17b806c83af059400541c9892600520e3c13d04c1063642087d5017a09340b4825b135a1b0a051c0a30152273c1e589dd054103fe1e5811c81470f74564408582221aaa028c24501fd00460e282550601002e165805100161dbc00881dd0d490146051800b0ede0044352801b00a20da40c68479059a021411c8881100a0a9c18584d3049a255c1df418d80160b9c3b740a380161dbc00886a503ba1a94008824b003607e40518541040a0b3438e80dd0de606340b080a513ea03c402e8665004a06641438756833302f442082b707160d4202ec205058a01720c6c4850c3a017206bc78709ca134c06b40dd803607c411c82a68147006c125876d00161dbc008881d0de607c411c80fd05020374030405d84960662028c74b00161dbc03e801180a209f405180110de600f407e80d303d90046028803d002209d4199401180a2028c139800b04d200f41898277052200f445e818f048600440db8307007e0172028c0a3053201440a0813b00da00f417081890462031e07c847e80a3002c3b780a30b0200f406386f30d4a02940e4880501fa034c0288220818f0cfc01e828106220f9c0c682668147028c0e2876d007a09cc005876f038e09d413f814102761a94036829d0de6161c17689a3014a26542fc831d029e183c4a740a3838e050409d806d07ce07fc005876f066e1bcc0fc803d0f0e13240dd81b301f20124022818b03ae061c45e825b0cbe09740fd856f018e028a0e3c00b0ede0cdc3798587007a1a9405280fd01a61e1c10f8221038e01460a78050866f00f40f8845506220cce0a0813b07ce0c9e036829d831208c407c81b084e70a74125847906661d2c13986f304a60cda139c273003600f4193427384e60a7219bc6a50eda002c3b7858113de0cda19fc03d05360b82199c01b06650c9e22a8311808e03f407580e106210a7601e801b001a006c14e86f306661d2c193824d067e1db416686a51082050c3ab433f80161dbc00d829d0de60ccc3a58327049a161c47c86a5066f21043ab83a109710cce00582970edd0c9e01e8323853607fa14ec01b007a0a6c170800c80170b2c19183a7037e00ac3ab8333064606fc005829981721bca04fc20b0531002e123809f097e0cbc45e80e5035a0504193800b0ce106b6072829d00020b840d6823086671a94057874b000e215438e4331857e0b2414a81d302aa05dc2608264865b0504315432386461692192c1f104b90c8e165824686430764217431f8502109c2ae431584b608b4130853b0371022e12d825d0342022a189c04901d50c46022865e861f123428d8372861b18ac06e806c833305242af834b06010216379859103321d2c0a18084860b05040364227844e0c1217bc24505ed0c1e02380e501c222f432f818f008a06da182c04701ba08ba180c1b903fe0c020fec25700c104060828260801707f425f80450b4e040419780e500150c0e0a4825c85b701940dc861b067a09240aa82db05810c060a481c504b90bf605686aa85ef062411642e38ede0b8c39142f5891a126439184930ede0b8e355839709c507360548161023a1e4c1e3806b04f5056e126884080071dbc001816503ee1c8c06587510d5602b40ad80b90df20734015875d07460b3c0d8818f02020dec072868c859f056c01f804505c21154340820d01c218aa0e6c15b0652006c07580fd12de0a6402280e10d01000e00180cb815e1aaa001c2e300060df43b782c70ea21aac05281630f1218ec15e85df02ca02b40ad82df109e04341f2851d0426085454381cd019616cc16785890bb1000e17186ab0ede1d740528841017a058c12c821700062c72171c6ab0ede058c0b28751014a02b44e785e70bbe056c171875d10820adc05e807907c90b8e0568437058e0df417a83e500520b7c09b83371406087417142df8742006c16f42f586fa10dc2fa802908d62a1c50182e3851e177216fc37b14b203aa16ec68101c203f216dc1050342098a143c10503420a1a159c1b904b907fe10d81ff00d9069e256834508f21eca0ccc76f034e1bca094c3a30251019e2bf827905660d2202cc2ff00ce066402c428582660a1421542b187b605942e987910b22150415885d30f220b2e05686a48577091c2d242ab858a194212ac25516250a963388406833f0d7c1d081a1020a067c243429d807e000214dc03f01d50a66023818d00220394119426781ba08c2094c133085604a43058266850b04a4133427781ca03f2019c033068e00fc0474209841226e2135c24303dd03fe0f5825c81e714540a4843708b5012e079804a81df03cc07740ed81e603b2000c0ff00010406080800081fb03f4000413b8276000201fc03f0001011602280008283050400042398472) (ReplayFast.packedGroup 6 0x75c00f85d30d52034c0158185004601ec01cc859131d008e002800100c601c40eb801f0ba61aa4069802b0d42061400181290d320cd402a87cf10b2001419a80010056075c2a28039004501c600280010006018c47086aa80c702b400140398a32270c03140038006028c055800b0072001424980b702c604dc0988043013a01c205bc001001600e400280030146124c086809d0016058c00080050926075c086804300e216b4052833b0bbe107c30b85af0aa902ae00181d7007a2162051c1d707b60052001c00b019a000405184890005028e01c80cd0002028c37c8951148a073c0a6869c8147075c01e82cf01d604ec0a0847f00d9026e04d88dc805b00f409d814107ce0b840368189005a06da01cc03903ae00f400080a3097e0f6c2d386a9065e24b44f781268147000400584510d5500e60eb803d000a00040058039097e169c015832f0d4224b41648181024d018e002833500160b440ca82bd051e11b201cc6ab0002001401586a103ae07dc00e869f001600f40318699092e0eac34a80390d520be4033813b028201b417080da80cf0c4c03380fc807300042c080050016135419a833900860bb402a80390a89018e0eb803d000a000403183a3052a04ec0a087e5035603da033c0e5125900761b4801d014602ac000800b000a124c07d89cf028e132c21c858906da255200ec0010b020da4002800b14f602da002c001000a007403380bb0ea1019e00e800503ae0e9c5044005818603e400d81d700ce001400a406780ce030a07cc01d13c5030e0578084813b075c000800b086e146c3c185ac80eb030c390401d80ea002c00e8493013903ae16780ea813b00040eb8197000501d600e806780ea002a00ec0cd002a00ec0eb8479052200043558067023203e4235875d10821f540ea824d02d21be400e809d03bd03e60eb800b00761aac0008723023210dc07c875d017a0adc22d88410b5e0e2208cc0ad007903e605682de80cf02b403340cd800202ee228800a816f028c2898000814700540eb80a307b61d42051c015015e075c1ed86aa813f01b40c4823080eb26cc00040198df2094c0a1801880e30ba413d85df0c3205c4529406788f2006c1664063850a10ac027c3bd01f900860988137083204e2000c021015a0002016c0f9046100860058067004200040eb802d09aa124c1778a730086058c031804f051204c44a6819d130e0d0c24d40638b5a018c09b833b13860464068406383a20642016c015038a0eac038812d02760504138806d03d6096c1f1841f0656050409d806d03d60a440e2855d047e09ac138825b005a238c0d3820903f6018c373818d0ddd01c614881c5007a0c8c140400180420004051800a8003019c01081d7007a002c0fb83ab0d2a07c404f8051062601c4106866f008a000411581b080e308bc11680e5031e24b2028c1f1007a04ec0a08326805b07c401e81c500a200342b78141008d008601080ad04021aaa010c00b03de080403386ab00420714069877903ae00b40388335014a058c2ef861700ea085c31a821480eb02ec0b180bd016e273c2ef86570c6e079c15e80cd05a101c639182950266085c10a8169039601d40fb803d014a01c4068802702f901c6096813702620c4c07580fd05d224e402280e30bbe052c340402d83de080400586ab00ce00840e280d30ef20da421b8783005a058c0528071139e2c64108851d01930a244c340b5816a0324421402d886e1e0c0b180a5139e177c2f980710422062c068804f0059084609b8131033e0642038c0bb0192062a010c1d703de0804033800b004207a409d814104e201c403641e9807a0c8c006402183ee00f43558369086e12240ec800d025a04ec0a0806d037a0a7437c893d00421de40c5c163014a29d43c9851d0ca60cec10e842109962bac1f04021807a07dc21b84890d5607640068141027601b40f5825b00421c8c012818d0eba07ec0c540218042132416a845680eb06e403a824903d108060eb81fd837e007a0f7c9e30242139a0ecc24d0c3e07fa0c5c03d08ae06ec0d9803f009207fc49c800d031604ec036401182920a4400841c9837e1692099c0b5017a04cc3ae41c782760c120d7c69903ba1c8a0d3c1410601067e20a85f48323108c10a408b840a07140f8823900a20a042b787ef028208b4045830d03220ee2090c1bf057501460e281f104720144140826102420c120bdc0ad0d3105960dc836503f60afc1cf41478156058c4e785f909960f34149896082730e142a641098086042409c413f83720c0a038c1f30565019e033813f00e2091a09fc24b0b4a019a082c24b034e07f407a41018f060f7a069c1c90015019e00580670d56034c056814681e707dc10040d3849a019c35588410eba0854057819e80cf002c09f8015020a0594102824b0402019c341827903d6096c18f813d048608fc056892c80cf092c10282010016034c4ea858700ce03be0d0810080cf0814125820100ce096c0798345085d019e02e800b040a092c006820113aa0f8c03381eb01de02b4350869907b20adc24582110711019e12b805d00c60814125806d0696071c0bd80f30652019a079c00b015a1a84079869882f707bc2af81af02f5071e1a5824b0865034e125820501a603d209fc1050016051c122814701a705941258223013a0034116813f0ade)))) (q (q (ReplayFast.packedGroup 6 0x34603e80a0810300f43c5808080cb002c0018065000e0344061c0c30ea1034611c801b00fa001c4f988050e9e132423c82a705ae0aaa032c2390036001c0fb8081020a04ac05f80d10045017e057805e8007002c0328063021e0b1c001801d006601f400380a181ae1bb2019c24b03ee03cc01981fe80cb002c00d80e30356019400a8479068a05ac26485d5074a20143ae808503aa1be2032c1ab00ca0b1c00189f3052d019600380650dda1a7c129884101421d1a071c0e309920b1c402800281c7002c16380e302d600544f9800281c7006c003819d03ee04140958003017e03461148704817f08e406740a185920afc24f409385620052015c12701b60a2c26483cf110a1f72005c02b0016001c4f1812080d30a241288107130d004604e80cc801700ac008800b037201a403e875d00060b1c160819502d2085c05e86aa80d3018c03480ca80c706e40f980628017002c0d58093002a113400182f5066a02fc26480a0817f010c0c185450a2a069c0b48213042e044c347827a8143137c267868f054203b40b74093829207140d38895027d002e049800b002a032c1e78297025a02bc4188698812706ac03282c7093a07cc00180698162071c14b4011800e1d44008800700d2268c06f80a9012a08e40d186ec80d3001c01e822310c21bb2008c007005606e403487470022268c06f8a51142a05a415a8194802306ac0dc800700ca004438b82c10102002c0aa84c90fda0052008c1f7000e1d1c0dc806500221a7c00a88410126085c0b481cb027206542958027056a0b6428a89a901a20f241048137082e13242f5854880d3001c0508069002a06e4003819d09920414095870503f602fc38b8499066a1e1c2a286ed0a2a07c400740bf831e05940b4889680d306ac0dc80070292071410283250ab2293c376402b81c601a401580af02e500ae07182b1033a02fc0158211099201a400a80f509320cd402a80fb0086060c2a28603051a264207ac0af0d3101a6158800702b21d3c164819d017e01a438b40ed85160332074c0b90dd9020600381f701020822071c007033a132440284e6819f03940d6809f828204ec170809e818b001401e40bf80ca0cc2051c07d0143077434f4083828e020615781ba80c705dc0914023820a04ac49c401f848e169a00cc0eb0929001e00381b900ca006400f892b0b4a168407c8129018a091c107813d0046098446881250105007e02e81b900c6007c34c86a900d30cd424c808080c701940d58143036e079c0e7866e80bb01a40e4401f8382053200cc0070032007c031401980ba001c0dc81910e46006417a8335010306ac032815a803306e40328779038a052416281930102098c0aa80cf03f60b02003c019000e01fe088806901d1001e0d5801900ca06440d8818d01b6005400386990056126419a807f0d41001e00c818d0356019406d8129030a06440a1820d06c20194015811f000e1c6415286e680ff0b2405f405d8b220172036c0a300290176036807f0032007e12581910356017400f406d80fe0064031c06d049606e403281ab0286018c1b08023027a19c413083c10436020e05080ec80db092c0c881b900ca020c16081ab0286063403681d302ea0a0a03fc01900ca064407a81dd1346037c0d58143012219bc03f814901c503d607a83d70356042a07ac00b002a268c4ca899f06ce184c0c880650356050c036818d02ce052c14140e3835601940ce8127098203dc19e4063824e062c0c2401981c6018c35580f5015a1de40c881df0036006411c819100ca06ac0a1819d024e03dc19e84c100fe0b720efc72305ea019401583350eba0b240d5815b833a02fc09340f580c61aac07180ad00ca0b140ef8127032208c423c820501e9013e1b0823901ca013c1e040f58d5611ac00c875d02b603d2118c0eb06c2019401580990eba1be4164823681fb08e421e40e38016018c35580e3015a03f2071c19101c503f60c880650356050c036868081c700240d581f7031606ac03f853113620992036c18d0356062c0c281f700ca050c01e80e301fa04ec0a0803500da05dc0be4001934a000201bc0370001000e00182e2805f00bc00040d581aa0002009c0130001033e06780008217042c00040bf817e0002115c88f0001089e1a08000842b000c1364211847a0002106c46f000108261ff80008403230c0004193832600020f7c4690001070e0e1800083cf14dc00041df8b2a00020ebc0030bb507461c88000839f0f4400041678006059a0dbc449000106c637a800083570b0c00041a78a7e0002091c123000101960328000833b0e6c0004195894a00020c8c3970001063e1bf8000831b12f4000415f82be00020c5c47d000106262188000830b1d0400041818f9600020b8c9770001058e4838000829b1e440004147863200020a1c80f000104e63dd8000826713a4000412b862e0002094c4ef0001049e22f8000823313dc000410585e2000207cc501000103de154800081d70ab400040db88ba0002069c4610001033623180008177111c00040b7888a0002055c24f0001028e2548000813b0a7c000407b85460002038c4ab0001018e00089f10735008e09e83610255007e000806508be0aa416d401d83e20412005c4590001000e22780018006007400089e0800b238417e4001800a0004005806300e2) (q (ReplayFast.packedGroup 6 0x1b40c4815f0ab2089c145832b06960b4c013817d046a076c0bc81b50012012a005c01102f5001600184dd0b020c3c47c890f1166078c0f2811707660c6c1f94001800a002c0008121000607f4246801102f60cd404680a9037e01740b085a50f26177c11d869500d20d7402081030399002e0008005000600442468017001606bc19a808d001e1aac26e899f132a268c0c1810901920f7a007c0030022123401281dd05e61d740d0801f0df207c4007401f8006077424682f30eba0cd4046893d015e05843a8851d06be02d458c400f8006004424681dd05e61d740d08335011a086400f8987043a0f8c14483f7001e196428a82eb03ca054200fc003026204dc21185f4802f000c24682fd07ae05ec4cf885f132a268c03588310ac604bc080400b83ee00f400580170d5600840dd801f007e07fa010c03d03ee132409587870d2a0144033401f807a07dc0d9817f003e006434a401f8d56161c4ca88bb0a4a088404a80b2802f000c19a803d03ee12342a08011002e07fc0378141007e06ec26481050a9a06a400f834d0bd6023c09881150f41005e0018335007a07dc2468541002e0bcc3ae81a100421324011854503f607b2010c003034206ec0d9803f009214ec00781fb03ea138449c401780060cd401e81f7091a150400b82f300421bbc0d080290992151400f8515028900a600181a1037606cc01f80490a76003c0fd81f509c2238a010c003066a123400c84c906b6010c2a28515003e0f8c144800f0bd615bc0378046803f000c19a848d130e008420d4019807a11540fb81bb01ce011401b828301a5002e00887230d32005c37381f10015005e0018587015e1e1c4cf8995134602942928207009a05b402b400b807a07dc008800b020a04ac067870a801711540dd80e7008a192a000c0150562000400582fd134602a406f400b8002005402f8011000206bc002800b00061d4435580110922022c37c80a502c21e4c0cf802909b2280a005c08b1346077406f8695012a068a000c00106d2278c00340018022001400389e1002a071414880ab00da057c0f7855901b60d3c0f58001010d001e00a803d00da00cc0034005800a0064008800b0006146c246801701e9002e0e1800a8033001400580b10061002e00180050022006428d848d00e2031400583350a96007c02a819b0bd5007e03b87df01950066002805f06d20314003c011002a0814003400b80221c8c06c807a800b001400580030126123428d8011038605ec00bc3351612263a005c005048e01640018005048e004400580390e2d002e0018011048e00bc00f801902c6018426480f9131e1c2c3738671009d001600287510146000c3a8801111c2160401e80e903ee00ac003854111f209a44514007802a01b40034005802e0014001854104d20044038803d03ee01cc391898f13de132400586f880e7000c0fb803d0a36090424680110b0218c44ff82ed049a0fb400681c7005606f42d684c9099a06cc47388f1030e152c04080730516280c03dc0b90dcd01c6001848d0a3627cc0a88723034a263a015c1c7018e00aa00bc005002d013e072832d009d005e00a806d006601c40ee80170472026437c407180221aac40281610992181406d8091003200da00bc01500da00cc0ee80990df2000c0088019092a19ac00b80f7045a08bc11a80e101ca1a0445289388067000c1028011007a02ac0c481bb01d606cc01f8235006a05f2018c24700b10046008807f03a2004401881210066004402e8031806207440b980af02b100c61be803080c3000c28d8241091a243448a835d0449016606080148063074402c89e300060044123806100e227bc34a80310b4e058c07c892c80e301841638003091a146c120810d014a058453a863b057226242388ab504b2054c0f040618386004202cc01503a200442e9817113c6091a019c0b10d3d00b605686a08027010c2d640118026278c00840138066004c00889e300e2004403d83d70b3a132406640118022004e35581d109c50046008802d00fa006c009801509ba20142cb801d0b0e07443764013802605ac1a28479099204cc08c842f0e0a201409e402d80360a5c016403380f604d2016c0030036016400a848d0066160428d86310b62045c01684c90b6d00b600d803300e2033403d802d01d10166055816a8023004404d80cb079e1f342f140118022026c0658369014500c600180e501fa0bfc03882390106016417d8061006205f40bc815704bd020e07282ff00e208e405d815d04160c34101864102ae08ca015c239013d004611c8011059e000c03881f7078a11fc0bc817d0c8200c436686808023026c0fb8011000601c411c802b0ad615cc04180e50139026e0e880030ea21a7c0ee80b70dda161c3e6893d134602941e981d703c205b40a78b1b042e026c11040b78ea21a7c0ee802c813b08cc31582350c8100b6008809d0ad615cc0168082802301c40828010805b00f407280cf045e00b419f409d80e2062c01e812701b602740678704810715cc05b892681030de42b683790e1215c41b0835904020354082892680170b3c0dd4003801601fc0014065874e0aea003c0ab0105000e001800713c5018e082812b017e1c12001c00b0006001c03180c3003a0342031c00b0496018c08781e88007019400180070016030c00385810102) (ReplayFast.packedGroup 4 0x14008869902f6002a007c1ff06960c842af400b8006004400d82050496089c0ec822b0e16001e09e825b04c210bc2a78180800b0014000800b000e000c28d80850006004405e80ad12fe01943914007801627cc003400b800e001400a80030002004403682050016021403a80bd09220adc57e8840801711e42c088050992156428a85b107de201427289b5110201f40b0811d077d001e0018011000a001c00081970a36002c04280a70e45002e0018005000e000428d8581121e0fbc005899514d20a8430a800302ce05b408d400b8006160448783f107de000c00d851b052e123400984cd09b60efc4404007802a001c14880ab000211e4008806d0312057c2ac834b13c6000c075822b006a014c02d4005801600040078017000a1d740168064802f000c350851b042a160431885b1022e02b400182150c620934246851b13de004c37784c90031003e0058001001e005c4f980ad0109005e032846b13e6139a007c00f13c60004235400f8002002c0cb846b09ce000c0fb801b0b0208a447c824d01d2018c00c400b8012000400a84790076003c3ae806d040a002a007c00900020054235820500da11e401d84e7001716042cc8805136a0c2c26485590a2a16c42d983b3022e1b62004c003000e000400a800b0922000c14880ab08f2))) (q (ReplayFast.packedGroup 3 0x2c184800f001a1a52007c0010039003600185f506aa004a005c011003a1b9a004c0030002006c00880050496009401e81f9001a0a5c0fb824d03fe00fc0dd84c9043e02243768841050e1bba003c003002a08140008005049601b41138009002200940058007001e0a1c4f1400f8006124405880ad02c21a7c35080a9056e177c11585f3125a1f844fb400780da005400d8007040a092c0074007802a000c125806d040a089c077816101ba006c2488007056e28544fa8665002e03c40cc860506d22a841f182e4802f000c2488695136a0662003c0ef0456001c33640138006009434a86ef015e0a1c050400b8002) (q (ReplayFast.packedGroup 2 0x40038085002200140128065001e1c8c37c8491001202bc052875102c20a1c3c9875d033e0adc05e8078801300040028007010a002412580f28013076400140078006001c246801100020014012800914d226544f1828702f602b435082b7012e03fa004c003000e12340088001000a002426e881d0b2e) (ReplayFast.packedGroup 0 0x2001c04280ad0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2424421 : (runProg 6 (evenMask 217) (s2424421,get4 s2424421 0) p2424421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2424421 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1224,Z2418,Z3388⟩,⟨(R u71 Z362 71),(R u96 Z1656 96),Z2645,Z3922⟩,⟨(R (R Z703 u74 74) u110 110),(R u101 (R Z1904 u69 69) 101),Z2796,Z4084⟩,⟨Z1028,Z2185,(R u57 Z3106 57),Z1028⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1472 u25 25) u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u65 Z430 65),Z1751,Z2679,(R Z3952 u76 76)⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z2817,Z4110⟩,⟨(R u18 Z1077 18),Z2250,(R (R (R Z3205 u110 110) u122 122) u125 125),(R u18 Z1077 18)⟩⟩,⟨⟨Z288,Z1536,(R Z2511 u33 33),Z3665⟩,⟨(R u27 Z512 27),Z1813,(R u101 Z2729 101),Z3974⟩,⟨(R u96 Z798 96),Z2051,Z2859,Z4129⟩,⟨(R u7 Z1137 7),(R (R Z2325 u110 110) u125 125),(R Z3261 u125 125),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u96 Z1582 96),(R (R Z2592 u82 82) u122 122),Z3816⟩,⟨Z631,Z1868,Z2770,Z4015⟩,⟨(R u26 (R u18 Z869 18) 26),(R u121 Z2096 121),Z2911,Z4147⟩,⟨Z1182,Z2354,Z3320,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1228 96),Z2427,Z3424⟩,⟨(R u71 Z368 71),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3930⟩,⟨(R u7 Z713 7),(R u37 Z1910 37),Z2800,Z4092⟩,⟨Z1051,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3116 57),Z1051⟩⟩,⟨⟨Z159,Z1487,Z2480,Z3609⟩,⟨(R u26 (R u10 Z446 10) 26),Z1755,(R u84 Z2686 84),(R Z3956 u76 76)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),Z2833,Z4115⟩,⟨Z1105,(R (R Z2272 u76 76) u124 124),(R (R Z3210 u110 110) u122 122),Z1105⟩⟩,⟨⟨Z293,Z1546,(R u121 Z2525 121),Z3689⟩,⟨(R u10 Z547 10),Z1819,Z2753,Z3979⟩,⟨(R Z806 u76 76),Z2056,(R (R Z2883 u64 64) u184 184),Z4133⟩,⟨(R u7 Z1145 7),Z2335,(R u96 Z3294 96),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1594,Z2601,Z3825⟩,⟨Z641,(R u37 Z1879 37),Z2780,Z4054⟩,⟨Z917,Z2117,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4152⟩,⟨(R (R Z1204 u20 20) u32 32),Z2388,Z3324,(R (R Z1204 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1358 27),Z2435,Z3469⟩,⟨Z387,Z1726,(R u60 Z2655 60),(R Z3939 u76 76)⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),Z2804,Z4102⟩,⟨Z1060,Z2203,Z3158,Z1060⟩⟩,⟨⟨(R u84 Z183 84),(R Z1497 u125 125),Z2486,Z3633⟩,⟨(R u26 (R u10 Z459 10) 26),Z1761,(R u37 Z2703 37),Z3964⟩,⟨Z765,Z2025,Z2839,Z4119⟩,⟨(R Z1123 u82 82),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1123 u82 82)⟩⟩,⟨⟨(R u7 Z305 7),(R u27 Z1565 27),(R u18 Z2548 18),Z3746⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1843 u44 44) u164 164),Z2758,Z4006⟩,⟨(R u18 (R u1 Z821 1) 18),Z2061,Z2893,Z4138⟩,⟨(R u71 Z1163 71),Z2342,Z3304,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 (R u92 Z1638 92) 96),(R (R Z2615 u59 59) u179 179),(R Z3896 u76 76)⟩,⟨(R Z651 u69 69),(R u101 Z1889 101),Z2786,Z4058⟩,⟨(R (R Z940 u3 3) u20 20),Z2145,(R u121 Z2942 121),Z4157⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2401,Z3351,(R u96 (R u84 Z1213 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1447,Z2450,Z3501⟩,⟨(R u1 Z398 1),(R (R Z1736 u2 2) u33 33),(R u60 Z2664 60),(R Z3948 u76 76)⟩,⟨(R Z728 u143 143),Z1958,Z2808,Z4106⟩,⟨(R Z1072 u69 69),Z2219,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1072 u69 69)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u96 Z1529 96),(R u57 Z2493 57),Z3645⟩,⟨Z497,(R (R Z1787 u3 3) u33 33),(R u37 Z2714 37),Z3970⟩,⟨(R Z779 u32 32),Z2030,Z2850,Z4123⟩,⟨(R Z1127 u82 82),(R u37 Z2291 37),Z3257,(R Z1127 u82 82)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u27 Z1571 27),Z2579,Z3754⟩,⟨(R Z621 u5 5),Z1848,Z2766,Z4010⟩,⟨(R u65 Z851 65),(R u57 Z2076 57),Z2907,Z4142⟩,⟨(R u71 Z1172 71),Z2346,(R Z3311 u124 124),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 (R u92 Z1644 92) 96),Z2641,Z3914⟩,⟨Z680,(R u101 Z1896 101),Z2792,Z4063⟩,⟨(R Z969 u91 91),(R (R (R Z2168 u74 74) u110 110) u122 122),(R u121 Z3036 121),Z4163⟩,⟨(R u84 Z1220 84),Z2409,Z3382,(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u96 (R u84 Z1225 84) 96),Z2420,Z3390⟩,⟨(R u71 Z363 71),(R u101 (R u65 Z1692 65) 101),Z2646,Z3924⟩,⟨(R (R Z704 u74 74) u110 110),(R u37 Z1906 37),Z2797,Z4086⟩,⟨Z1032,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3110 57),Z1032⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1473 u25 25) u157 157),Z2466,Z3545⟩,⟨(R Z436 u74 74),Z1752,(R u84 Z2680 84),(R Z3953 u76 76)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z2829,Z4112⟩,⟨(R u18 Z1083 18),Z2251,(R (R Z3206 u122 122) u125 125),(R u18 Z1083 18)⟩⟩,⟨⟨Z289,(R u96 Z1540 96),(R u121 Z2516 121),Z3666⟩,⟨(R Z515 u3 3),Z1814,(R u101 Z2736 101),Z3975⟩,⟨Z799,Z2053,Z2862,Z4130⟩,⟨(R u7 Z1139 7),Z2330,(R Z3263 u125 125),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1583 96),(R (R Z2593 u82 82) u122 122),Z3820⟩,⟨Z632,Z1869,Z2771,Z4016⟩,⟨(R u26 (R u18 Z873 18) 26),(R u121 Z2100 121),(R u57 Z2923 57),Z4148⟩,⟨Z1186,Z2382,Z3321,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1279 121),Z2430,Z3443⟩,⟨(R u71 Z369 71),Z1712,Z2650,Z3932⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),Z2801,Z4094⟩,⟨Z1053,(R (R Z2196 u59 59) u171 171),(R u57 Z3117 57),Z1053⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1490,(R Z2482 u110 110),Z3610⟩,⟨(R u26 (R u10 Z450 10) 26),Z1756,(R u84 Z2689 84),(R Z3958 u76 76)⟩,⟨(R u71 Z751 71),Z2011,Z2834,Z4116⟩,⟨Z1106,(R (R Z2273 u76 76) u124 124),Z3211,Z1106⟩⟩,⟨⟨(R Z295 u69 69),(R Z1551 u90 90),(R u121 Z2529 121),Z3701⟩,⟨(R u10 Z548 10),(R (R Z1839 u44 44) u164 164),Z2754,Z4001⟩,⟨Z811,Z2057,(R (R Z2884 u64 64) u184 184),Z4134⟩,⟨(R u7 Z1146 7),Z2339,Z3298,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z332 71),Z1595,Z2604,Z3854⟩,⟨Z644,(R u37 Z1880 37),Z2781,Z4055⟩,⟨(R u27 Z928 27),(R u10 Z2124 10),(R u121 Z2936 121),Z4153⟩,⟨(R u84 Z1209 84),Z2389,Z3325,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2437,Z3488⟩,⟨(R u10 (R u1 Z389 1) 10),Z1729,(R u60 Z2658 60),(R Z3941 u76 76)⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),Z2805,Z4103⟩,⟨Z1064,Z2207,Z3166,Z1064⟩⟩,⟨⟨(R u84 Z186 84),(R Z1498 u125 125),(R Z2487 u110 110),Z3635⟩,⟨(R u10 (R Z462 u2 2) 10),Z1763,(R u37 Z2706 37),Z3967⟩,⟨Z771,Z2026,Z2841,Z4120⟩,⟨(R Z1124 u82 82),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1124 u82 82)⟩⟩,⟨⟨(R u7 Z306 7),(R u27 Z1566 27),(R u18 Z2560 18),Z3749⟩,⟨Z599,(R (R Z1844 u44 44) u164 164),Z2762,Z4007⟩,⟨(R u1 Z823 1),Z2064,Z2895,Z4139⟩,⟨(R u71 Z1167 71),Z2343,(R u96 Z3305 96),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u96 (R u92 Z1639 92) 96),(R (R Z2616 u59 59) u179 179),Z3898⟩,⟨Z652,(R u101 Z1891 101),Z2788,Z4059⟩,⟨(R u84 Z944 84),(R (R Z2164 u110 110) u122 122),(R u121 Z2943 121),Z4158⟩,⟨(R u84 Z1215 84),Z2404,Z3352,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1468 u25 25) u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u1 Z402 1),(R (R Z1737 u2 2) u33 33),Z2674,(R Z3949 u76 76)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z2811,Z4107⟩,⟨(R Z1073 u69 69),Z2220,(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z1073 u69 69)⟩⟩,⟨⟨Z284,(R u96 Z1530 96),(R u57 Z2497 57),Z3651⟩,⟨(R u27 Z499 27),(R (R Z1788 u3 3) u33 33),(R u37 Z2716 37),Z3971⟩,⟨(R u96 Z787 96),Z2031,Z2855,Z4124⟩,⟨(R Z1128 u82 82),(R Z2299 u173 173),(R Z3258 u125 125),(R Z1128 u82 82)⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1572 27),(R Z2588 u122 122),Z3756⟩,⟨Z626,Z1858,Z2767,Z4011⟩,⟨(R u65 Z854 65),(R u57 Z2080 57),Z2908,Z4143⟩,⟨(R u71 Z1174 71),Z2348,Z3317,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u96 Z1648 96),Z2642,Z3916⟩,⟨(R (R Z700 u74 74) u110 110),(R u101 Z1898 101),Z2793,Z4064⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R (R Z2169 u74 74) u110 110) u122 122),(R u121 Z3037 121),Z4164⟩,⟨(R u84 Z1221 84),Z2411,Z3384,(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u84 Z1226 84) 96),Z2421,Z3412⟩,⟨(R u71 Z364 71),(R u101 (R u65 Z1698 65) 101),Z2647,Z3926⟩,⟨Z705,(R u37 Z1907 37),Z2798,Z4088⟩,⟨(R Z1046 u5 5),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1475,Z2468,Z3547⟩,⟨(R u26 (R u10 Z443 10) 26),Z1753,(R u84 Z2683 84),(R Z3954 u76 76)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z2830,Z4113⟩,⟨(R u18 Z1089 18),Z2254,(R (R (R Z3207 u110 110) u122 122) u125 125),(R u18 Z1089 18)⟩⟩,⟨⟨Z290,(R u96 Z1541 96),(R u121 Z2519 121),Z3668⟩,⟨(R (R Z540 u76 76) u91 91),Z1817,(R u101 Z2742 101),Z3976⟩,⟨(R u96 Z800 96),Z2054,(R (R Z2880 u64 64) u184 184),Z4131⟩,⟨(R u7 Z1141 7),Z2332,Z3292,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1588 96),Z2594,Z3821⟩,⟨Z635,(R u37 Z1873 37),Z2773,Z4052⟩,⟨(R u26 (R u18 Z882 18) 26),(R u121 Z2102 121),(R u57 Z2924 57),Z4149⟩,⟨Z1198,Z2383,Z3322,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),Z2432,Z3445⟩,⟨(R u71 Z370 71),Z1723,(R u60 Z2652 60),Z3936⟩,⟨(R u7 Z716 7),(R u37 Z1914 37),Z2802,Z4096⟩,⟨Z1054,Z2201,(R u57 Z3118 57),Z1054⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R Z1495 u125 125),(R Z2484 u110 110),Z3613⟩,⟨(R u26 (R u10 Z452 10) 26),Z1758,(R u84 Z2692 84),(R Z3959 u76 76)⟩,⟨Z758,Z2022,Z2836,Z4117⟩,⟨Z1112,(R (R Z2274 u76 76) u124 124),Z3226,Z1112⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R u121 Z2532 121),Z3703⟩,⟨Z551,(R (R Z1840 u44 44) u164 164),Z2755,Z4004⟩,⟨(R u18 (R u1 Z814 1) 18),Z2058,(R (R Z2885 u64 64) u184 184),Z4135⟩,⟨(R u7 Z1148 7),Z2340,(R u96 Z3299 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1605 u91 91),Z2606,Z3866⟩,⟨(R Z646 u69 69),(R u37 Z1885 37),Z2783,Z4056⟩,⟨(R u27 Z932 27),(R u10 Z2126 10),(R u121 Z2937 121),Z4154⟩,⟨(R u96 Z1210 96),Z2392,Z3327,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2439,Z3491⟩,⟨(R u10 (R u1 Z392 1) 10),(R (R Z1734 u2 2) u33 33),Z2659,(R Z3944 u76 76)⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),Z2806,Z4104⟩,⟨Z1067,Z2217,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1067⟩⟩,⟨⟨(R Z189 u76 76),(R Z1499 u125 125),Z2488,Z3641⟩,⟨Z493,Z1765,(R u37 Z2710 37),Z3968⟩,⟨Z773,Z2028,Z2843,Z4121⟩,⟨(R Z1125 u82 82),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1125 u82 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1568,(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z602,Z1845,Z2764,Z4008⟩,⟨(R u1 Z827 1),(R u57 Z2067 57),Z2904,Z4140⟩,⟨(R u71 Z1169 71),Z2344,(R u96 Z3306 96),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1642 96),(R (R Z2618 u59 59) u179 179),Z3902⟩,⟨(R u10 Z659 10),(R u101 Z1892 101),Z2790,Z4060⟩,⟨(R u84 Z947 84),(R (R (R Z2166 u74 74) u110 110) u122 122),(R u121 Z2944 121),Z4160⟩,⟨(R u96 Z1217 96),Z2406,Z3372,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R (R Z1469 u25 25) u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u65 Z424 65),Z1749,Z2676,(R Z3950 u76 76)⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z2813,Z4108⟩,⟨(R Z1075 u69 69),Z2221,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z1075 u69 69)⟩⟩,⟨⟨Z285,Z1534,(R u57 Z2499 57),Z3661⟩,⟨(R u27 Z503 27),(R (R Z1791 u3 3) u33 33),(R u37 Z2719 37),Z3972⟩,⟨Z788,Z2034,Z2856,Z4125⟩,⟨Z1129,(R u101 Z2317 101),(R Z3259 u125 125),Z1129⟩⟩,⟨⟨(R u71 Z320 71),(R Z1577 u32 32),(R (R Z2589 u82 82) u122 122),Z3757⟩,⟨Z628,Z1865,Z2768,Z4012⟩,⟨(R u65 Z856 65),(R Z2086 u33 33),Z2909,Z4145⟩,⟨(R u71 Z1175 71),Z2349,Z3318,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z360 u136 136),(R u96 (R u92 Z1651 92) 96),Z2643,Z3919⟩,⟨(R (R Z701 u74 74) u110 110),(R u101 Z1899 101),Z2794,Z4080⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2170,(R u121 Z3039 121),Z4167⟩,⟨(R u96 Z1222 96),Z2414,Z3385,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1227 84),Z2424,Z3415⟩,⟨(R u71 Z367 71),(R u101 (R u65 Z1703 65) 101),Z2648,Z3928⟩,⟨(R u7 Z710 7),(R u37 Z1908 37),Z2799,Z4090⟩,⟨Z1050,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57),Z1050⟩⟩,⟨⟨Z141,Z1479,Z2470,Z3551⟩,⟨(R u10 Z444 10),Z1754,Z2685,(R Z3955 u76 76)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z2832,Z4114⟩,⟨(R (R Z1100 u30 30) u150 150),Z2260,(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨Z291,(R u96 Z1542 96),(R u121 Z2523 121),Z3670⟩,⟨(R (R Z544 u76 76) u91 91),Z1818,(R Z2748 u125 125),Z3978⟩,⟨(R u96 Z804 96),Z2055,(R (R Z2881 u64 64) u184 184),Z4132⟩,⟨(R u7 Z1143 7),Z2333,Z3293,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1589 96),Z2600,Z3823⟩,⟨Z637,(R u37 Z1875 37),Z2776,Z4053⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u121 Z2106 121),(R u57 Z2926 57),Z4151⟩,⟨(R (R Z1203 u20 20) u32 32),Z2385,Z3323,(R (R Z1203 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1282 u90 90) u91 91),Z2434,Z3449⟩,⟨Z386,Z1724,Z2653,Z3938⟩,⟨(R u7 Z719 7),(R u101 Z1932 101),Z2803,Z4100⟩,⟨Z1058,Z2202,(R u57 Z3123 57),Z1058⟩⟩,⟨⟨(R u84 Z179 84),(R Z1496 u125 125),(R Z2485 u110 110),Z3632⟩,⟨(R u26 (R u10 Z456 10) 26),Z1760,Z2700,Z3961⟩,⟨Z762,Z2023,Z2837,Z4118⟩,⟨Z1122,(R (R Z2275 u76 76) u124 124),Z3231,Z1122⟩⟩,⟨⟨(R u7 Z304 7),(R u27 Z1564 27),Z2541,Z3745⟩,⟨(R u10 Z557 10),(R (R Z1842 u44 44) u164 164),Z2757,Z4005⟩,⟨(R u18 (R u1 Z817 1) 18),Z2059,Z2888,Z4136⟩,⟨(R u7 Z1149 7),Z2341,(R u96 Z3300 96),(R u7 Z1149 7)⟩⟩,⟨⟨Z334,(R u96 (R u92 Z1633 92) 96),Z2613,Z3868⟩,⟨(R Z647 u69 69),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2784,Z4057⟩,⟨(R u27 Z935 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121),Z4156⟩,⟨Z1212,Z2394,Z3328,Z1212⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2444,Z3500⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R Z1735 u2 2) u33 33),(R u60 Z2661 60),(R Z3947 u76 76)⟩,⟨(R u7 Z725 7),(R u101 Z1941 101),Z2807,Z4105⟩,⟨(R Z1070 u69 69),Z2218,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1070 u69 69)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u96 Z1528 96),(R u57 Z2490 57),Z3644⟩,⟨(R u27 Z496 27),Z1773,(R u37 Z2712 37),Z3969⟩,⟨Z776,Z2029,Z2847,Z4122⟩,⟨Z1126,(R u37 Z2285 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1126⟩⟩,⟨⟨(R u7 Z316 7),Z1569,Z2573,Z3753⟩,⟨Z618,Z1846,Z2765,Z4009⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z2906,Z4141⟩,⟨(R u71 Z1171 71),Z2345,(R u96 Z3310 96),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u96 (R u92 Z1643 92) 96),(R (R Z2619 u59 59) u179 179),Z3908⟩,⟨(R u10 Z665 10),(R u101 Z1895 101),Z2791,Z4061⟩,⟨(R u84 Z950 84),(R (R Z2167 u74 74) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4161⟩,⟨(R u96 (R u84 Z1219 84) 96),Z2408,Z3375,(R u96 (R u84 Z1219 84) 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1470 u25 25) u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u65 Z427 65),Z1750,(R u84 Z2677 84),(R Z3951 u76 76)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z2815,Z4109⟩,⟨Z1076,Z2222,Z3199,Z1076⟩⟩,⟨⟨Z287,Z1535,(R u57 Z2503 57),Z3663⟩,⟨(R u27 Z509 27),Z1799,(R Z2722 u181 181),Z3973⟩,⟨(R u96 Z794 96),Z2049,Z2858,Z4128⟩,⟨(R u7 Z1135 7),(R u101 Z2320 101),(R Z3260 u125 125),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1581 96),(R (R Z2591 u82 82) u122 122),Z3773⟩,⟨Z629,Z1867,Z2769,Z4013⟩,⟨(R Z859 u82 82),(R u121 Z2093 121),Z2910,Z4146⟩,⟨Z1177,Z2351,Z3319,Z1177⟩⟩,⟨⟨(R u71 Z361 71),(R u96 Z1652 96),Z2644,Z3920⟩,⟨(R Z702 u110 110),(R u101 Z1901 101),Z2795,Z4083⟩,⟨Z1023,Z2181,(R (R Z3050 u91 91) u124 124),Z1023⟩,⟨(R u96 Z1223 96),Z2415,Z3386,(R u96 Z1223 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2424421 ok2424421)
