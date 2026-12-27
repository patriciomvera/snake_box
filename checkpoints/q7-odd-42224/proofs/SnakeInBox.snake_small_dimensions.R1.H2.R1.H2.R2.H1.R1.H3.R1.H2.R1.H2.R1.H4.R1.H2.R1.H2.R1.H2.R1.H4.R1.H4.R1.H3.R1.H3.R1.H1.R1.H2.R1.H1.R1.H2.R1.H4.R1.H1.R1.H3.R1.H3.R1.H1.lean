import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2288038 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047142526) (lf 155653) (lf 155653)) (lf 3557105701) (lf 8560262138234951729288) (lf 508967238280806448)) (node (lf 95118293049477) (lf 130303739125925) (lf 12470404365078758055954) (lf 141304291786944)) (node (lf 86321931657363) (lf 33538661834789) (lf 123710025195735) (lf 3162439)) (node (lf 120407060603027) (lf 17114325151) (lf 7584161865) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1925339) (lf 974931)) (node (lf 1695889) (lf 4228243495) (lf 122060287959190) (lf 3178765)) (node (lf 6641530511650192507012) (lf 104465954168998) (lf 53332622835744) (lf 3342675)) (node (lf 86321998758028) (lf 140750441922744) (lf 1925227) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 15033172047) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 663631) (lf 7986798679)) (node (lf 9731940489) (lf 35737416572945) (lf 778331) (lf 3244315)) (node (lf 118209782145171) (lf 833265998702641304) (lf 6644342821) (lf 10470088732)) (node (lf 35736342749213) (lf 117111478853765) (lf 132507057873069) (lf 1597612))) (node (node (node (lf 110512261111941) (lf 139652339056726) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 123709085556937) (lf 572024230804963390)) (node (lf 1220629) (lf 106114751766673) (lf 696397) (lf 3277107)) (node (lf 119307280507017) (lf 69823350956063) (lf 130857454854310) (lf 85772107743256)) (node (lf 87046200935750735069642768) (lf 40136939708425) (lf 140203907735787) (lf 116560312827956)))) (node (node (node (node (lf 1335429) (lf 13893107776) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 745551) (lf 141303419363537)) (node (lf 918820095555379332) (lf 130303739076749) (lf 14564368533) (lf 3187075)) (node (lf 117108525670547) (lf 32988906012692) (lf 123710025162911) (lf 3342663)) (node (lf 14698143899) (lf 1581121) (lf 7047028777) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 13422420040) (lf 11074084997) (lf 11074084997)) (lf 100616656707747) (lf 663629) (lf 1007667)) (node (lf 1695903) (lf 12819243183) (lf 119311441764553) (lf 3260687)) (node (lf 1237015) (lf 104465886920854) (lf 1153045214564909264) (lf 3211615)) (node (lf 4228128799) (lf 1614019) (lf 16040960235) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 16107044943) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 1712335) (lf 8523833451)) (node (lf 936845489248239752) (lf 11215908654132681310224) (lf 6510305365) (lf 3178789)) (node (lf 7896026205551422750854) (lf 12752076954) (lf 59380608024612) (lf 1491079)) (node (lf 53330676293663) (lf 954873085387358340) (lf 1957999) (lf 14228488276))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 123709085556881) (lf 141304358756543)) (node (lf 46731190509587) (lf 132504104607913) (lf 12839366270349736509468) (lf 3326269)) (node (lf 119309428007049) (lf 12953575599) (lf 130857387475110) (lf 12215058456)) (node (lf 2885984291) (lf 360328107062231048) (lf 140203773485287) (lf 131953475846196)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1695949) (lf 9445818464107210014928)) (node (lf 647185) (lf 1062946280693907596) (lf 531476438915366934) (lf 3260675)) (node (lf 117108525703317) (lf 12416622757) (lf 8265145767599913156766) (lf 3260747)) (node (lf 2214830101) (lf 35738221944865) (lf 7047028777) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 893005) (lf 549504032302579762)) (node (lf 3288473613) (lf 12819226791) (lf 119311441666201) (lf 3195157)) (node (lf 1252017190694215698) (lf 106115288719529) (lf 140752589619408) (lf 3244399)) (node (lf 6375858207) (lf 5704851525) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 9740061028098951421956) (lf 117661971955796) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277372936) (lf 1712209) (lf 892989)) (node (lf 5570207763) (lf 106114751783085) (lf 6107602973) (lf 3309863)) (node (lf 18143619751945) (lf 1392794) (lf 1892455) (lf 1105999)) (node (lf 35736342732817) (lf 1468220762757857351) (lf 62129856897071) (lf 16107536496))) (node (node (lf 7379454317793297612932) (lf 11745452195) (lf 132505178546321) (lf 140754602934462)) (node (lf 29138736029701) (lf 8855301943827497320616) (lf 53332690034719) (lf 3277119)) (node (lf 7969822186296669536392) (lf 106115691372703) (lf 7047274569) (lf 10201194520)) (node (lf 11476967587) (lf 128107668906183) (lf 9372026984762365821102) (lf 13423263816)))) (node (node (node (node (lf 1089541) (lf 1597519) (lf 1089541) (lf 1089541)) (lf 810740302977712260) (lf 1794255) (lf 9445818464106941382832)) (node (lf 1216014783430770704) (lf 3288719399) (lf 122610110881943) (lf 3350935)) (node (lf 99516339626117) (lf 105015777091751) (lf 6510338129) (lf 3211601)) (node (lf 86322065875085) (lf 35738154827808) (lf 132506789159081) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 14227767375) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 13758931085) (lf 974951)) (node (lf 3288604689) (lf 1450033) (lf 123709622395033) (lf 3211543)) (node (lf 118207768879251) (lf 106115288703129) (lf 7181492323) (lf 3252619)) (node (lf 12819095703) (lf 5704818693) (lf 925805) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 62128917192721) (lf 69827243532351)) (node (lf 10134659219) (lf 132504104607919) (lf 6510256157) (lf 3211569)) (node (lf 17593863929864) (lf 4094074909) (lf 4353927054535982366758) (lf 15033491552)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 13087703092))) (node (node (lf 95117487743109) (lf 97318390292645) (lf 5839167571) (lf 141304358904001)) (node (lf 46732801187861) (lf 3557187619) (lf 69825364451415) (lf 3178821)) (node (lf 1270064574955216914) (lf 12819292335) (lf 62129454243881) (lf 123155503644696)) (node (lf 29139809902627) (lf 128107668906121) (lf 62129856946257) (lf 14362787926))))) (node (node (node (node (node (lf 141839281831940) (lf 13087801408) (lf 141839281831940) (lf 141839281831940)) (lf 2751766533) (lf 8560262142083443769480) (lf 508967238012370992)) (node (lf 112710479093893) (lf 130303739125901) (lf 1744981) (lf 141304291655872)) (node (lf 99516071190675) (lf 29140480991253) (lf 140202833862875) (lf 3211591)) (node (lf 14698127515) (lf 140200551833775) (lf 7584161833) (lf 11544002588))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 1324083581899038754) (lf 1053962173398220994) (lf 974899)) (node (lf 1302663) (lf 7449468967) (lf 118761685827734) (lf 3162383)) (node (lf 7822122132367603810436) (lf 104465954168982) (lf 123710025179345) (lf 3244381)) (node (lf 10537304204) (lf 140750441922736) (lf 7449976939) (lf 12215189544))) (node (node (node (lf 1122313) (lf 15034081376) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 647239) (lf 1040507)) (node (lf 11879456905) (lf 62126769446953) (lf 745555) (lf 3178785)) (node (lf 118209782210711) (lf 864792845495894168) (lf 7315726373) (lf 11275395112)) (node (lf 53328528793629) (lf 117111747289221) (lf 132507057627309) (lf 13423181896))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 132505178579145) (lf 572024230268092478)) (node (lf 29138736029715) (lf 132504104607917) (lf 5704884253) (lf 3178813)) (node (lf 101715094446217) (lf 1432179870104141854) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 87046201075363972919820304) (lf 57729796874309) (lf 140203907735783) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 876623) (lf 141303419363505)) (node (lf 918828891648401540) (lf 792728653582860428) (lf 118761551593620) (lf 3195139)) (node (lf 117110136283283) (lf 29140413874196) (lf 140202833862815) (lf 3162443)) (node (lf 14698111123) (lf 35738356260913) (lf 7584161865) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 13893173320) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 7315529805) (lf 811091)) (node (lf 1695919) (lf 11745452199) (lf 119311441764505) (lf 3293455)) (node (lf 17044108140563) (lf 106115288719541) (lf 123709958062288) (lf 3318163)) (node (lf 6375612447) (lf 1630403) (lf 15906726059) (lf 11274936360))) (node (node (node (lf 40133852274697) (lf 16107823216) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128457) (lf 1695943) (lf 8523833435)) (node (lf 1204243) (lf 11216124826914795094032) (lf 794715) (lf 3227941)) (node (lf 1253401) (lf 1556650) (lf 57181181870116) (lf 12886007872)) (node (lf 18143888220177) (lf 954875284410613892) (lf 69826572574827) (lf 14362706006))) (node (node (node (lf 6198790635083801870468) (lf 139653412798566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745468587) (lf 132505178579089) (lf 140203773386943)) (node (lf 46732801122323) (lf 132503030800529) (lf 1826911) (lf 3162431)) (node (lf 828746454143238280) (lf 12953575583) (lf 1908841) (lf 105563317338136)) (node (lf 2886000675) (lf 468414498119122952) (lf 140203773452463) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 1679555) (lf 9445818464107210014896)) (node (lf 385055) (lf 1062944631225090188) (lf 531472590289027094) (lf 3285391)) (node (lf 99516071190661) (lf 12416622741) (lf 9371954918371161129118) (lf 3293515)) (node (lf 4093911069) (lf 35738289143856) (lf 132506789404873) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 100617059360931) (lf 14027432133) (lf 1745077)) (node (lf 2214731785) (lf 16040452263) (lf 123709622493385) (lf 3227925)) (node (lf 1252047977422446610) (lf 106115288719513) (lf 843875) (lf 3285391)) (node (lf 10671579287) (lf 46734143692805) (lf 7584194667) (lf 123156577386536))) (node (node (node (lf 9740205143287027277828) (lf 123159530176596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468400752277356552) (lf 62128917192781) (lf 8188166204)) (node (lf 3422740499) (lf 132503030849709) (lf 745501) (lf 3326247)) (node (lf 17593863946260) (lf 35738221977629) (lf 4353927054535982596166) (lf 1695879)) (node (lf 53328528777233) (lf 1468229558850879559) (lf 69826572574767) (lf 17047060606))) (node (node (lf 1155085) (lf 15772016811) (lf 132506252353681) (lf 1153061708313116862)) (node (lf 46730922074117) (lf 8855234388183685070992) (lf 69825498701911) (lf 3309887)) (node (lf 972878684850667656) (lf 140200686117047) (lf 7047274537) (lf 13892780056)) (node (lf 11476983971) (lf 128107132035269) (lf 9372026984762097385646) (lf 1491023)))) (node (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 810742502000967812) (lf 1925327) (lf 9445818463007429755056)) (node (lf 1187975) (lf 4228259887) (lf 122609976533143) (lf 3178761)) (node (lf 117108525670533) (lf 105015777091735) (lf 6510338081) (lf 3260753)) (node (lf 86321998758028) (lf 141300197744817) (lf 131957033582792) (lf 131951865233436))) (node (node (node (lf 1122439) (lf 14228774996) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 15906480269) (lf 974935)) (node (lf 5436088337) (lf 35737416622121) (lf 1008925627905638600) (lf 3227927)) (node (lf 100615985504407) (lf 101716973658265) (lf 6913024035) (lf 3187075)) (node (lf 14966579351) (lf 11953868503918762827780) (lf 7584194637) (lf 12081004596))) (node (node (node (lf 110510650499205) (lf 123159664394326) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 101553310987325458780586000) (lf 69826438225983)) (node (lf 10403094675) (lf 106114751766697) (lf 794701) (lf 3244337)) (node (lf 84122774184073) (lf 1423172670715232284) (lf 4353927053985891008550) (lf 15436144742)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 110621361578709332567638062) (lf 109963242962996))) (node (node (lf 95118293082253) (lf 97318390292621) (lf 5704933395) (lf 141304358772929)) (node (lf 46732801122309) (lf 3557187603) (lf 69825364418591) (lf 3195205)) (node (lf 87421711769747) (lf 12819292319) (lf 7047274569) (lf 126454038577176)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 62129856946225) (lf 15033876576))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 3557072901) (lf 8560262142083443753096) (lf 508966138500743216)) (node (lf 112711552835717) (lf 97318390243469) (lf 5704818709) (lf 141303352131776)) (node (lf 117108257235091) (lf 33538661720085) (lf 123710025195679) (lf 3227975)) (node (lf 10671579283) (lf 140200551833759) (lf 860233) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (lf 1324114368627269666) (lf 1679437) (lf 1007715)) (node (lf 1433735) (lf 7449600047) (lf 122060220711062) (lf 3211535)) (node (lf 7822230218758660702340) (lf 101167352037526) (lf 141302345490649) (lf 3277149)) (node (lf 1302559) (lf 1153027620231119024) (lf 7449960547) (lf 105564391079976))) (node (node (node (lf 22541666164741) (lf 15435874383) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 778319) (lf 1007723)) (node (lf 14026940553) (lf 62125695639569) (lf 14967070875) (lf 3244321)) (node (lf 6715326495144419672198) (lf 864792845361676440) (lf 7315431461) (lf 1409159)) (node (lf 35736342749209) (lf 954875284611965122) (lf 131957302051020) (lf 1409103))) (node (node (node (lf 110511187435657) (lf 131956428636256) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 114912724066449) (lf 572022031244836926)) (node (lf 46730922074131) (lf 132503030833297) (lf 696349) (lf 3244349)) (node (lf 119307280490633) (lf 1432213954964602910) (lf 127558852591782) (lf 11543969816)) (node (lf 1335331) (lf 44535120437257) (lf 132507192058031) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 876635) (lf 141303419347177)) (node (lf 253969) (lf 1062946280693907620) (lf 1761367) (lf 3227907)) (node (lf 86321931657349) (lf 32988905898004) (lf 140202699612375) (lf 3195211)) (node (lf 981871590655615122) (lf 35738356260897) (lf 7584161833) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 116561655005256) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 630853) (lf 811059)) (node (lf 927837191354318982) (lf 12819226795) (lf 123709622509769) (lf 3326223)) (node (lf 47830433718291) (lf 101717107974313) (lf 140752589668568) (lf 3342687)) (node (lf 4228112407) (lf 1613893) (lf 16040943787) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 17046683727) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372964) (lf 1827023) (lf 1007725)) (node (lf 1543675923) (lf 11216124835161333678096) (lf 6510305309) (lf 3211559)) (node (lf 18143619768341) (lf 1556634) (lf 59380205125668) (lf 1597575)) (node (lf 35736342732825) (lf 1630279) (lf 62129856929839) (lf 15033794656))) (node (node (node (lf 7379382255801213173892) (lf 139654083887216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234467) (lf 132506252353737) (lf 140754603065566)) (node (lf 15944596496389) (lf 132504104607889) (lf 53332690034775) (lf 3211583)) (node (lf 972861642219094152) (lf 17114341567) (lf 7584161895) (lf 13087473688)) (node (lf 3615787041520735256611) (lf 468418346611163144) (lf 9372026984762366017742) (lf 12886392896)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (lf 99517413499013) (lf 1794253) (lf 8892402629997261095088)) (node (lf 647199) (lf 1062946280693858444) (lf 531476438915268630) (lf 3293443)) (node (lf 117108257235077) (lf 12148056213) (lf 9371950412022486253726) (lf 3342667)) (node (lf 4093878293) (lf 35738289143840) (lf 132506789404841) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 15906513101) (lf 1736884)) (node (lf 3288473609) (lf 16040583343) (lf 123709622493337) (lf 3277077)) (node (lf 87421443301523) (lf 101717107875993) (lf 876643) (lf 3309935)) (node (lf 12819095707) (lf 4899512325) (lf 7584194667) (lf 126455112319016))) (node (node (node (lf 9740205152083120300036) (lf 126458065109076) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 128104447402149) (lf 62128917192777) (lf 2089087)) (node (lf 5570224147) (lf 106114751783081) (lf 6510256205) (lf 3260715)) (node (lf 13745371906056) (lf 4362575925) (lf 4353927054535982596134) (lf 14228185172)) (node (lf 53330676293661) (lf 1468229559387799623) (lf 69826438324327) (lf 12215287860))) (node (node (lf 1207006483456303108) (lf 15771984035) (lf 8855446076609906966728) (lf 140203706269886)) (node (lf 46732801155093) (lf 8855301943827497287824) (lf 53332690001951) (lf 3326271)) (node (lf 972878684850651272) (lf 140200686117039) (lf 7584161895) (lf 116558433779736)) (node (lf 93469629776035) (lf 128107668906181) (lf 9372022478413690945710) (lf 1695926)))) (node (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1794243) (lf 1007735)) (node (lf 1302673) (lf 7449485359) (lf 122060287959238) (lf 3227913)) (node (lf 117110136348821) (lf 105015642742935) (lf 53332689952801) (lf 3227987)) (node (lf 10537353364) (lf 106115624272048) (lf 128108541313192) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 14362001487) (lf 1237127) (lf 1237127)) (lf 8486322024707362447494) (lf 1062963875027648652) (lf 8523800679)) (node (lf 5436219409) (lf 62125695688745) (lf 977398781112287384) (lf 3277079)) (node (lf 118208171548823) (lf 106115288604825) (lf 7315726435) (lf 3219847)) (node (lf 14966841503) (lf 117111747322053) (lf 7584194637) (lf 1491116))) (node (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 572024230805094494)) (node (lf 10403111059) (lf 97318390276241) (lf 6510190621) (lf 3260721)) (node (lf 101715094462613) (lf 1564735) (lf 131407277777095) (lf 16107233392)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 110621361574202983892762670) (lf 12080242740))) (node (node (lf 112710479126669) (lf 130304007577771) (lf 6107619411) (lf 141303419248833)) (node (lf 83418980732527781374738436) (lf 1378130076700524562) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 10671595675) (lf 17114325175) (lf 7047274537) (lf 131951596797976)) (node (lf 3557072931) (lf 7969930299079227113608) (lf 508967238281003088) (lf 15436529766))))) (node (node (node (node (node (lf 1204357) (lf 12885549120) (lf 1204357) (lf 1204357)) (lf 10773132748219717271556) (lf 647245) (lf 141303419363561)) (node (lf 112711552966797) (lf 130304007577765) (lf 46734747664404) (lf 3162371)) (node (lf 99516339626131) (lf 32988906012708) (lf 140202833862871) (lf 3293511)) (node (lf 120407194820755) (lf 9371810785588483047582) (lf 860201) (lf 12215091228))) (node (node (node (lf 10000343173) (lf 17047249022) (lf 10000343173) (lf 10000343173)) (lf 96218610196643) (lf 5436448837) (lf 1007699)) (node (lf 1433759) (lf 11879702695) (lf 123709622509781) (lf 3244303)) (node (lf 7822230220957683957892) (lf 855785096552431766) (lf 141302345490641) (lf 3342685)) (node (lf 2214846487) (lf 140750441873584) (lf 4501501009324950700074) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 15436734566) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663433) (lf 909391) (lf 1007707)) (node (lf 14027202705) (lf 62126769446929) (lf 14899962010) (lf 3277089)) (node (lf 7895918115861830975622) (lf 12819194011) (lf 59380608024644) (lf 12080701492)) (node (lf 53328528793625) (lf 918844288368394372) (lf 130307833036972) (lf 1695916))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 163830319898658) (lf 132506252353741) (lf 141304358887647)) (node (lf 29139004465171) (lf 106114751733905) (lf 630813) (lf 3277117)) (node (lf 119309428007061) (lf 12953575607) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 2617548835) (lf 468418346611163204) (lf 140203907735727) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 1486246157188972620) (lf 141303419314353)) (node (lf 385041) (lf 8707655931444491223180) (lf 531476438915366982) (lf 3252619)) (node (lf 99516339658901) (lf 101716973625493) (lf 140202699579551) (lf 3244363)) (node (lf 1286173) (lf 35738356162593) (lf 62129453998121) (lf 10469629980))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 7315497029) (lf 679987)) (node (lf 1187857) (lf 16040452267) (lf 123709622509721) (lf 3178773)) (node (lf 47830836387863) (lf 101717107974297) (lf 140752589668560) (lf 3211631)) (node (lf 6375596055) (lf 5167980613) (lf 130857723322538) (lf 116559507521576))) (node (node (node (lf 40134926082057) (lf 17047347326) (lf 40134926082057) (lf 40134926082057)) (lf 468396903785332744) (lf 1958095) (lf 1007677)) (node (lf 3422724115) (lf 97318524526761) (lf 745557) (lf 3227943)) (node (lf 18143619768329) (lf 12752076954) (lf 59380607778852) (lf 13422878792)) (node (lf 53328528777241) (lf 56630687899719) (lf 69826572574823) (lf 15436447846))) (node (node (lf 7379454313395251101828) (lf 15772000427) (lf 123709085524113) (lf 140754603065534)) (node (lf 29139004497941) (lf 7084346957107568115856) (lf 69825498701915) (lf 3244351)) (node (lf 972878684850667668) (lf 106115691372719) (lf 860263) (lf 109961363914776)) (node (lf 11208532131) (lf 468418346611146760) (lf 8855513644349823500462) (lf 1597622)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 774711505958748292) (lf 1925325) (lf 9445818464107209818288)) (node (lf 647215) (lf 1433647) (lf 122610110881991) (lf 3326211)) (node (lf 117110136316053) (lf 101167217803412) (lf 1843297) (lf 3178833)) (node (lf 2213753419977885646860) (lf 35738289045536) (lf 128108608430249) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 15906480325) (lf 1040503)) (node (lf 5435957257) (lf 8781505959783715651750) (lf 119311307448473) (lf 3326229)) (node (lf 100615582834835) (lf 106115288703145) (lf 811043) (lf 3342703)) (node (lf 14966579355) (lf 5704884293) (lf 893035) (lf 131952670539816))) (node (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (lf 101716168335497) (lf 53331750363153) (lf 69827243663455)) (node (lf 3025491222364862709779) (lf 132503030849705) (lf 794709) (lf 3178801)) (node (lf 17593863946248) (lf 4362575901) (lf 4353900032388126785574) (lf 14362402902)) (node (lf 35736342700049) (lf 127008023060679) (lf 69826438291503) (lf 105565196386356))) (node (node (lf 86321394720901) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 141304358904033)) (node (lf 29139004465157) (lf 8855301943827363070096) (lf 69825498701855) (lf 3350935)) (node (lf 1269787) (lf 140200686117023) (lf 62129454243913) (lf 117657945423896)) (node (lf 1351717) (lf 128107668971721) (lf 1974385) (lf 14228570196)))) (node (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 1925315) (lf 974947)) (node (lf 1433745) (lf 4228243499) (lf 999917878962077846) (lf 3326217)) (node (lf 117110136283269) (lf 855785096552431766) (lf 6510223393) (lf 3277139)) (node (lf 10537353356) (lf 1153027620231119024) (lf 131957033337000) (lf 11544100904))) (node (node (node (lf 1368199) (lf 14362992726) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 1695823) (lf 8523800663)) (node (lf 2951695242168969035784) (lf 62126769446959) (lf 1794139) (lf 3326231)) (node (lf 118209782161559) (lf 864792845495992488) (lf 7315677221) (lf 10201653272)) (node (lf 999903581552459926) (lf 112713432342661) (lf 893005) (lf 12886310976))) (node (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 101553901350691461298487312) (lf 572024230805094462)) (node (lf 84672462880915) (lf 132503030833321) (lf 794653) (lf 3309873)) (node (lf 119307280507029) (lf 69823350956079) (lf 130857454854342) (lf 17046757502)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 132507192090855) (lf 13893009460))) (node (node (lf 112711552868493) (lf 95119232770189) (lf 5839151123) (lf 141304291786976)) (node (lf 83418980840616371454885892) (lf 1482805) (lf 105785658228184424664121374) (lf 3342661)) (node (lf 10537361555) (lf 17114325167) (lf 925801) (lf 139648178307096)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 508967238281003056) (lf 16107618416))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c622785f08be7113c2f94515889a1452288c44d0a210f761d583dc87b30eac1ec45f5889e17d21edc3ab07b501c601d807093730abc4dc4919889a2462518c44d089228c2520c5cf147f14cc2aa4a3d8cf6141c296499187ae2642354c6a90131249600189250d7128ee17d82f903fe1a3251cc65f0bfe0af432e85ff03620b1449cc93906c528de2e282948d171a2c0014a3589d626b2519c05904b128c62958842945f0ec41f54a2d8b9e197a515c5c90aa928a62758674944f0ec41f34a258762153a511c58d0a9128863168548943f05041914a1d8a9218b41854a1b8a0e11b4256852894330b740564a17886a032250ac17f06990b4e17282d30159284e135834a942309b41a5489780ca225a507c4eb0cc11c3620785d90e1a1cf43974a0d897211b429546dd8dba1ccc3634a0b89d61272504c1430645281e01e803f065128161b3839c893f04fc24f4a0392da05d2500c0ad13ff00f401f831e93fb01a40ba49fb8bc219ba4fcc2010ec527de07a8308913322644f049f586da0d2a4f9c4fb09f222a244cc36d113127c633c85e30c251b0e361809893df02640ef86c38d461cec361493992720262354c7330d5127b62d8829493d709ac1a749e98c6e200244cc89905b1279e31d87f8912f11c444b49e580f6066a4f1c5c30c2d0f2e1d483ca93c30db41d149df8b26178c30c49dd8402249a4edc3d709392766137834a93af080418549d58372037a4e9c13f0941238e19183210276238a4e8c13702d5273e1ae89cd8b92197a4b0c63712c1272e0948490864f04a4193436f86e20dbc0564567807e01042b3489b913616442bd87b49137226c3d448bf85ce22fa4e4c383070a02b24e3c13f02e5271603180c89387113c2248618938311e424949bf88aa18124dec623061126ee27584a0937316b413b49b7841209b414549b584da07d24d9c17f033908be11785e50ac126c6175806704c126be23e84ed091d26b63218660935701ec0d149a99222068a343c73b0d0e000a4d3c3bb0dfb1ce437e49a589ae203a4d1c12909251a7639c869c9343178c2af499f866e0c5a4cec35510291c5638a840e933718cc42c499986aa0c1a4cbc45707d926560fb825893270ec4243499180d210024c7c5390a7622024c6c3d70abd262e10e832492eb0ec44ba498989d612924c3c229114d0d260be8348930b0f3c2ab487985c20b4405642c9859221e404c46a58d4a02624c1c3cf130314cc2a9497f81c20c224bec0990e2e1cec351497b84620c824bcc14106491c3e387840e92ef07341ca49758a66151a4b9c13f094525c61d885810a9d25be10e824c92db010c129496b8a9618ac2434969876222e24b3c13f064525961ae832092c7013c0ac49618c7221aa4afc13f12bb0cd4191495b810e068a4acc0f5090d255e07a830a92ab0d7415c839c8e4b08a419047118e4a1a4e20786930e21254e2998951843a155a4a7c087052925360278154929718942a44949827e0c924a3c63f128b190c47949438a9225063128652927f03d4186493d86ce0d3249dc09906ca24e635487330de124de2dc86528d5f000c07e86870e761aba49ac50109390b5e16b80ac80bf017c1e084009267178c498c2310ac10b6617682d901591c2e23880ac8d131a24385840e925f0bfc496c4830c6924ae09f88d69253173c2798662924f14cc2a449258e7a1a2a491c3dd0b2e0f62490c34d098a19d248fc6430ca5247612281e70445246e2d185a50a8d24660db84c50a25245e23c8490922b0fac05b83e68ccb0c2431784868cc7199430e86629227188c3148660922301ec485490f85b623e2486c5d50cb9242e47e80ad121305f4483c37b069923f613588fc920b173c2fe490382fe037a480c26d069123fe386840e91fb0de41a5487d86fe21f247dc5070ce123e6104825891ef09b41a848f586f60c8a464c4b7119123161b488c491e713cc33048f1859e02b2477c37d064523b61bf834a91d708b41bc831e88c3118429848e986ea0ddc05648e784c207bc13148e586ce0c8a471c22d01592386136828c91bf0d741a648dd841e0b7c13148db870a0c8a46cc23104bd232625c84b11191235e1eb84a29193232442948d584520c92469c22904b123461b9866e919f14cc2b7854a919b005c465c3a907561002464c8b910b5231e145828d08760222462c36b0159230e114831e918311242258402917f0b54056421b84c609840f7821a917b0db41a648bb8806100421983ca917311e424348b787ae159245ac8b505b60b7c40948b58f7e0ba43e848b3896e04140b848b18a0a131a40ec81d002d22be2368402915b1d5441d80ac90eb205c3a788748dab1ccc36a48ab836e0632454c099081e1a9439e870c914f0c8419281b9028d229616188a38b9e17fa450c1cd0731227e1188564913b06d4263489b8afa20ca44cc17d06991ab6384869981321a64356489780f6032244ac13501bd224e0f9823e91230b8c1d1488f875a121a446c201060d222e0ac8043019122260ed8394910f11cc297488580f60a52441c0070022085a347c00301321a2c39e86a48d1b000c347868c9103000c207868d0e721c3a43fc47305d6186243ec381015921ee04c82cb10f31a8c39d86d690ef0d1c14848758416084c00b48738b2a08c4130441f883e005a438c57f0ade21a2437c57f0ffd) (ReplayFast.packedGroup 6 0x1c32599c5350a8d2cc631585568b9b0af42e64b2f820e046437b4b2d87ce20a2595c70f0a6e1a32133c535154e172c15e82670b4d2ca659388a9038a0d841ca4b2785760d7c1c94b258e1e1c1445484fb07a12c8e04081a29643164c58fc2350ac12c7615288a892d70ee4101896a8dbf1a9404c868b0dbe0b3457d4b1b8266055a58cc2c1162f075c1cc47118e2213a258ac797020e04643aa4b13809e0fb2588c2c501761812587c71708b52c3622084470bf92b8e29b8ae296171f144544b0981c2223a583c37311f52c161ae839486e30cac1d3837107411b5e36b82cc9607075c34a4b01953e055a57fc0450406094a57ec08100712bee12981e704a12be6112825095ef021c21e45cd8b9a17fa54fca9f04a12aee5558abb0b761c0257ac0e50256054a4bec97d08b51fbe41d87ee839701240e5815895e7212c00a800b0026005a578c63b122d2bbe236852e95db04a41914aeb83b60e62574c2c30f7d2b9e1008a1c95cb224c3874ae383f61522570c1c715bf06b40a94add85f20bec0ff868d15352b5e0248ad694ff181453f84590d492b6e08381190e7d2b66027824e95af075c0ac4ad583b62b3a569c04502b12b4615e82a1054a09342a285fe959f11042228520959b10b42434acb80461a2c3664ac986ba28b227ec72909f92b1e16081d7072d2b160e281af02a52b0e2798132958324940994abf835206ac33041e38d86078a55ec447088a197253fc6050bfe114c53f4abb9556153c1db8700956b1eb455a4ab9842a0c5a55bc5bb0e1d2ad6005801500261c821b8c37105b12ace1ae839c9563087451f4aaf8b9e18f432e4aad88a21482555c5b30a6a1522554c6030a3a198a553c5cb0b6617fa552c4ad09392a8e053809d05e92a8602181588fdf002c3f74a9f843a2a76094832894d720245354a638016298a547ca8f09452a6e1af83610d292a6629985730a9129b63ef8a6c952f04a40aa4a958b5217ba549c1db039a1e5a548c7f5002a002c009874e951f050c289849c951b0ac411d4a8b91e61fe2544c3ad0a952a1e07580fb11012a161d8854a950717242ff4a8188a214ba53fc5cb0e0123ce31f88f2945b18f45164a7d8d2a29ee38283d294f314cc2ab4a778b120ec44b54a7589de13dc4544a73809207640ac4a71809e163c1294a6f808a093a533c00b14cd29b600a801300161cf2535c0150026002c3a24a698232068a533c013002a1c7a532c2c3072d298e00a80130e651fbe00a87ee94c302741794a5f8bd2157a52ec5870f65296e03d828a94b321043474a5788e619dc2984a55857e16d4454472d935a0e541c981ab098213f405c86990e59294e2f485ae94a314c4334852a94030b741678a00949f09b4104822903e929360828137026a05ac47580630159292e1b38333073a21e409d832294930b6c19e839c948f0b8c33e83a2928b2764009492381b60d3247fc06508e20322471c283050200e244cc1831279224e17c82fb0d19209e31b8961046a1caa412c17d06f60d3a411c37d0695208602c80c8903f062445842d185a20b841a4481d8b721eda09ac135030a037a1a4c8c5069202b240dc65309a6139c322870e903305d40b584ab0291205e10087809007062c20e47ef80261d023e0c35d06da251442747a784d609b438d80ac8f171a342df870e84330a4414585c1002a002c10c476d901209bc005880904da09bc00987448ebb19e444c40178eba005a3aac7590f811cfe39f876c8e9f1d243d347458e961e2a39ec7470e791d063aa881c8e771d5c39d47398eb61ce2399c7410e651cae3af872a8e431d0c390471f8e8a1c7a38ec74f0e391f66225892288471d4c21146f78ea21bda1d5c04107551d3601f889287bb112c1ee43d988960f621edc44b07b51c6e3a9871a87ab110c1ea43d388860f4a1e8c44307a1108e3a68422802b0054211400b8016108a009c0130845005e41280168f83208400b476d8eda005a3d3c7ef002d1e2e40180168e7b1f6400b473b903e005a39cc823002d1cce3c580168e57209c00b47218f4e005a38fc7c1002d1c7640b80168e37206c00b46f79032005a20ec41d002d0eae1d580168827104c00b43a98752005a34bc6f70d2d1bd637b86f48dd31bdc37446d38dee1b4a35fc6f70d7d1ade37b86b68d3f1bdc34f440f8e56103a04cc72b0131000e39580028e0f1cac38346918e661a42389c7330e35120639c84808d9f1ce436746cb8e721b2a35dc7390d751ace39c86b28e0b1ce438247018e7a23fa345c73d0d151bee39e86fa8d631cf435846a38e761a8a375c73b0dd51b8639d870089031c7424046ab8e421202353c71f0901103e389840e85fb1b8417e40998d560262351c6a301311a56353809880071a5400146918d22000a34bc6970005232e19a88e28e1b111c38648bb919622ea4d8c5991361017e25b805e948b15bc49349238756248a2edc4470bb51176220845c8bb3111c2ec45dd888e177227ec44509f913fe22284fe88b7110422d445f8882117a117c595045d290e1be867480df00ec037406b807601aa036c03b00d911de224847688eb112423a4147807a051a0a4c03d0291051601e814491270aac449423d807e08f211dc03f047517be22785ee847300fc11c423f807e08fa289c44d0a250f161d483c4878f0ea41e343c987520f222f6c44f0bd9)) (q (ReplayFast.packedGroup 6 0x132c4544bbd86aa0c341838bbd18e932ce0ff81f90d191b0e36181e0996308244da4caf83060682656c26f0b82177c2d74cab8306131a654c57f0c05329e031816a994b01245e64ca38096265a526c00d1499261e007898685ef112c227856285e30bc404f82f694732af451c4ba5858e2e92592c44516492b462c18ad098e318fc6384ba1888e2e82276c44509d927ce22289f2994318fc32e4a4d866a293253ac44514e92de63208b7896bf11145af4c538662314a5b7c33116dd27762bc89dc930f00444c34c9f909222a261cc4b11255260e2b6898297d3170c5f44a3385ba28ca4bac57112e9230661c88c0904f209c4f44bed8b262fb259cc11d16712b6e0878ada94cf1f1c5334135820a04d23ecc0410fb10f7602083dc87b701041ed4c9d83460674040817f0e553246427800b1921326e25c8b5c993307cc11d4a858a6615c45424c9781c205c264ac26f06a1324e1da82050a953246427801500261caa647c8c50695323600f80fc991714cc2b88548991301e401b82810879321e24d849907f915de2bb83cf16f32de42494c8586ce0c82519c21114652e462d88b90990708c445bc597116d2d7e27984ef16bd320608d81090e792dbe1d08b6f06dd229e63088a687b301041ec4c7f845a0de41904a798ae229e2305c2310ac6182c12d4c7d8282129263dc4570a4131e60bf81a098ef15c44c2c533130931d660d8bc498e70ebc1da888098e313cc4798627091d31be19281b9064131b60de84a498d71d9c634c3550ed5319e48c84a498cb190c32e4c6386fa19ba5bdc1f716f5318601e803f0649317e11683830641317616e80590422098a62dc0d906452cc6598849298b311c41ff4c5785ba221262ac231064930c606e8c3098a70d9c1918321045a0e7417380ad036624f22adc5cf0b7215b42ff41eb8a6618f432188a90d2a16dc2ea85a70d9e156c0f5822298a318f41af85d70cbd313e3218a2c989b082c109872a989716e448f4c4986ba19821e5c43707952e1e2798c490b9e08745c34c498b9e18fc61d4c4786ce0e7a622c5e70cdd310e2dc8c3e988313dc3304c3f8a6615b42a44a418c7a290261ec44f089a19b261dc5330ada155261cc4110892112c61383fa986f01a41314c3580ce098a619c1db12c530c60d9814687e315841f88568985f044425b848a808f03c40238158985b140c3384c2b846a0c92614c16f004e05ca613c02b0795030e12d80c304bd28661548a1894c71e445314c2586aa308e161839298430f3c31f84f30aa6189432e4c1f855a0ac40fa4145802600541d5873b0a0e129424e84af0289307610082fb01c60c2a60dc6450b6e194a60cc4870c56151a353c70f0d4e19243184c1783e60962595c5351655305609b88b2982704fc25584a298230d64186830701ce03dc31482f90d1a194c26984e71769303e3148652981b1a1c37c83ba9817080418648d9866a2362604c335027605ca603c33502e93016367869498070ec43324c01853a0a642aa4bff84620cd41904bfd8c5a22325f9c1fd040a224c5f94bfb81ce0c225fcc30717ef18b42a54bf583fa1a325f9c30901ce1a2a5f8c20105952fbe07c896897db177c4c64beb8bbe15825f4c2df129d2f9e313849097cb12a424e470b93be2f743854be3816a02dc3024be186e60e825e1cbc30ca52f7e28386770cd92f762f1866d037a19ba5edc0b70166148246dc13b11b52f661e7848e97af0b7c3094bd583ce0c1a5e9c70f03ce1a325e8c1fd060d295616385bd14a92f3e1e78494979b07640ab4bcb8b6e07ec4404bc98b7217fa5e3c0e501e61a2a5e2c6530862132c38741bb858207741cc414983760522276c4f509da22a25e1c6250a8d2f06077830c977f0c341838bbd81e2224a5ddc6a50d2a1a2c44980e306112ee6510830693bb16e44ee4bb78b7218125dac5b70e1d2ece1288b1907320e4c15081c512752ec6100854e975f08041264bad83ee2eae070830c97530d7c5d3c36111512e8e2da8ba2974b0afc52a88a9174719143294ba18ba6172c4544b9f861a28ec1844b9d88aa15dc4824b9b843a15625ccc0cd02612e5e35d8130972b15b431e85cf130129062b68a40930718fc2e78982972700843574b91875a151a5c7c23506512e3622a852097170d4c1ca4b89879e15625c3c32106ba198a5bec64916f92e1623c848e956f16cc55b4b83876a224a5c0c0d302612dfe2e78a2d0cc6192453a4b7d8c9622a25bdc2b904b12de6315855296ef192c32e4a9984022a62543c4c909aa2a1a5bac3cf0aa52dce22a858f0c052dc60ed839696df0b9c1d34987865a261a5b6c1c907292dae070817496d31c0c1e8446388c610f25b1c2ab16c52d9e011895896cb08141854b6383e609da16bc2eb05ad2d8610e896496bf0f44382870e8d5b15542a982210d5a0f425aec46d080903b602280ed02b12d6e197832496b311f423f88808d1f04bc096868e93c70b9423589e296af141c24e4b558c7e13cc32e4b5385c60e9a5a8c78702321d3a46bc14111ad2d3e16188a0969b14bc1fb852c968b022c5a24b4b86ba19ca5a4c84111512d1e41883d710b52d1608381a296870f5c4d04b4185c2221259fc47b090d2ca658c8b28967b0d0c18b48e987420e9c17088e89677137c3c94b1180922c440ac4b398232041c3a04b3785460a741264b35853a) (ReplayFast.packedGroup 6 0x348e497880a9a37347467dc9f50f45333615c83928a3b147450849f584da08d40fa820d050e18d20aec235171e0574190421984320d9c508421984da33d400782871a3a0b44145820d04321ebc49787a0843308641368cf5001e0a1c168828b041a07dc14885b113ea0e240c78ccd0fba1f843f58583123e133c270835b0dce2aac3494219801e2bd413682d11a3a33d4145820d04321ffa673c00f050e0024008826d19ea0b44145820d034604945258ce699d7161c3d74ce78fee135c671c92f0fc92ebe50c8c24972b18fc3f14a5384da33d4148800f15ea00545088a5319d5252e2c185b91295282e5ca8aaf079a282a554caa9072d2c3e10e81f4924b24945cc4a1986ba2842453c689161d0a1e57a826d19ea286468e8d1b0c660a1c10c8a11175e07d40fb82910b62161c1ae8551114e1fa44b686430c6e26b432f8b3719e22ec42608535085a1c324b6c86d10461ffa453c00f15ea09b467a8a191a3a346c3198287043228445d781f503ee0a442d88587031e229c28e87eb13ea21f43eb82c30c0a11444b680c88a3b0d7432a863719c61a043eb82c3072e18144d684510a3a13ac29787e499c718dc32187dd06ba0e2448f835b135a197c37384c10b9633942168692914f09b467a8a191a3a346c1438a11175e07d40fb858706ba1544241818f114e190c31b89ad157a197c2e985cb09820a442d88cf1176218b4216830b0e021c3c38880210e061bf44a38a7507760f544cb48a79432347467a8d1b04da28441ae88a719c6208c61287ec99c7309440a48a793ea0d9c400428784da28645d781f51422347467a8d1b0c66003c57a82b905a20a1c15488f7036a02b416980c70b0e229c0d14a8f99f21fa2453c1b503ea07dc00880e10222229c5298015087a0eb41de8ce719c5229e1a280e1070e1a0445384890a622a3c1eb8cfb143a0c342dc835510252ebe50c8d1d19ea346c319826d043a07bc11a828b05721f542c38bae9a430c3468fc3550fd933d667a8a109a3b08ac6584d1b801e09b431987a11a3618cc3d08af504da0a2c10c81f70f6e15fc678862d061603840d14d1b85720b443d28355069634661ae83929433286450848f1801e26dc16e88f099e30a4414585b103ee152250cccf519e22bd4136863314320a4414582190b6207dc68983671a1b1ff462187fe94332864007826d19ea18cc15482d111ee06d467980ad018e1a143408a510912068a678ccf5001e26dc16e82a919e223da50cccf5001e23dc0da8d0d143226da686c63319ea33cc007826d1a1a07dc14582b905a234541ae8d170f4233e43d24d1786ba08043f38c4f0fd60df43ea4d158f6e08043f44d0d8c6633d447b8cf3036a003c136835d1a1a16c414882b905a216e43f48cf91025343668988791a19344e1ae8d1106fa1ff461f87fe9a23341c687cd0f148a21a2687cd090fce30944084d09989e3422686c367118a0e9c1a081111355342e1aa891e9a13205461287ea9a0f1edc62187b49a0b20444ee87d69a071edc3dc8c4f0f6934063f482c30f4133fe67c87d499e709b41a58351036a33d40078af505a633cc10c4cfd8f660b0c4324cfb8ece1fa43ed8a710f4133de67b839699f30d541c94cf783b60e4c1aa876699eb09b40078af5010e01ec00a88c510fa0d440da890b070e307c15a82890b5d33ce136800f0412296c1a88c1f19e306d405642198522170c10c4a8b95161fea675c2a919d533be67785730b0621a2677c7b70ada1ed2676c26d001e307c1458ceb85a20e1a673cce70f521edc2c08ce499cf339c674c5830b1220d2673cce50fd20d541864ce58b72153a671c8130ed6201453887a499c318743294997809a265a647c35307320e54186830705822a6c588c0f711252bd60c188f692d702d40ac48e981e625aa437c6e706b5035e09680d685ab16340278a71049e30fc2a78ae3057a0ed4142c68b0d9a08920c0c1810c661fda0c0c8770ffe063c43785b911d20a1440081810f4613842678af5062e03840838b5118320ec43f882d50ffa25562e78a2d12aa17fa16ac22b0b2e07d412d856105aa16b42f84af58fe607dc10582130a922aac2a7874f0a6e1c541dc80cb0d2d0a1626b82850ff523a626b87fb0c862004142c7490fea19ec47487bc8303063c3a487f5030207dc18b87bd020e2d4413682d114b6323a0c0c8770ffe21bc57a831703461ef4142807b03020e7257ac8010c8627a42dc818f07121fcc070810f020e2d443b481e509c2133c4b58aab16221c5451c869717422afc57a4a478866122a480c619086a184a43bc7bd05c621dc523839d0ff624043ea8633199f135c3fb490185fe24bc3fb8ce1010e02044808ccf033924060408109033224043a74ce18346044408d8109068226dc3a748778f7a0b8c3a487f5118a01ec0cf88770306170c2e08a9083031d243fa81a3033a0c5c0438081036a09fc1068289015a1d3c15a81810b5e2a42667c183199e2a4266fc35d1359337613a835099b7161466cc3b11831335e040829499ab1984152865c99a718cc3ea4cd181321cd2667ca15069609d43a74ccd925e1fda665c26b051533260c1834c998f16ac1a54cc580ee068a661c0cd02ad330608189b2997f055c0ac80cd026532f635486bd026532ee1aa8bbe997320e41008bbd04020d5465bc629060d32d660d891f0b7e))) (q (q (ReplayFast.packedGroup 6 0x1eb442587c700d6303c3ef860d05be083c20c80a901420a2c12b88c7000e06341a84257841e16c422584490c66020441d83cb06a205fc0cc871b062e08ac12b884707fe25d44154c3f83320d42607c84b0f8e1eb416f85b1169a213c48f835510121fd41988a04969b113422788f096930d744a34a8f86ba19d24e1c655070d23c652187f48503165417b406b8f8e23c442585b10832106c208826d04fa0a0c5a689c300d619e433e884f1086135c41d86330fbe247c1ac8b4880d709f42998283050209b42a885b1087e2024035848312de15bc31987df1286151c3298c1b040a10b4323870f0dfa2a641dd87ad087e113422789430a8e247c3298c1b03fa0eb442786290c8e290c1848c730e9a0384071825b04ba122c0b4877280d716c4035883b101214cc2d8844b089215bc4ba854710560eb41ff80690ee62a3c3ef8355181e27da547c83b0832106c2088a8f0ae71394531406b8f5a15cc41d88090a66112c20c80a1083611242268411089e2a644ba85470fbe20ac1d688c107fe01ac18b81690686290c427891f06ae068c531406b82ca009c0354b4d909609f447885b10c1a1fd4551c44d089e290c4278aa31012311c19583310fbe2a643d64aa39546190c2a8844d0b3a294c5a688429547166441589751432247a478c41b0822212c42385c7050609f43fa8baf0c1a2a8c47888089547113c2268a43109e16c448f828304da106420d841115452ebe227844b0abd2d265318af5833e068c0bf811b0e352a8e1aa83570fbe298c547c19f034605fc08c871a94a7135c3298a19907625be1aa896d8c661f7a4a5cc3d109d23c620c841b0892113420883a30a5e0d1c421819f104b137c53145f398de31fc05645ed88aa17f228fc00f015a0aa60be819c847b058c4fa800f04da33d4154823d06960e0415b87ff04da058c68e821913ea0d2c3d1835d1a521fb228ec5870f6d08f60b189f50432347467a826d047a17dc28e820d05162a8c676451d8bee058c68d8d1d0a3a1e8211ec1631a3627d4007826d19ea0aa411e87e9124e0ada11ec20d0a3d058e007826d19ea0aa411e8825056e28640b145158f721ed445187b68693215c26b8864856f0b4c2e1829082c733d4136823d104a23c441182a9082e0a1c0078af50bda058c15b820d052616c421a86810692215c434886d0c7a135c28a886486930d2442c89610a2a345a1a4c643145a21544b084d70a2a218a15bc2b71a0e34442d8829105720d244088815189e204a1a4cb49151d0ade0fb8d15051617cc689896e82c70d9c0b1423d8552003c1368cf5047a0b44148828b0b8607dc686416384da33d400782d1051608340f782a9052210d4143800900220e7415b83490192068c0b18124847b33d411e88f1124f05f40cf423d942233d413682a9047a252c15c835d0f4a249c2e18293041a33e43d0494b84da26dc14885c3124f34943db45f385a6340a11ec23d0be6284211ec23d055209b467a82910516170c0fb820d1026252c3f445f3847a0aa41368cf50be6147e28f82928be70ae41ae820d19fe1fb228fc5c30ffd08f6120826d19ea147c106828b03ea0a9c11e451f9a0a2ebc3ea42a9801e2bd41368cf5002a28441a8835d02fa147c14982910b5e083416882d30552249c4b685f310461ffc6828c250fa925b628f826d06a205f44fa8a52924f09b4007835102fa33d428f829105a60a4c10688f114221edc6928d1b0f41147e67a826d001e0d440be88f10a3e249c4b687a505a208641458d2b0f6925b667a826d001e25b4106828b05a209b44b6820d03ea33d414582b90a3e249c3f68823046a20542ad881092db33d4136800f0a3e25b44b7c1f705160b4410087d692db249c28f896d0fae346c682496d924e16c4508821906ce30fc3fe49278a3e003c57a80150b8216c467a826d06a205f4478881305a208641458cef10d207dc493451f95ea00542e085b119ea09b41a8817d11e228441c4851f0f6e33ec2c3896d041a0a2c0fa82b912dd25b6136835d0fd225b468d86551a1d33ee57a8a1104da33d40fb828b002a0d440be88f10712170469380c70a3e0a1c42b835d19f6208c43686810c8618dc26b8865141e14ba67dcaf5002a17043ff851f95ea00542e08cf504da0d440be88f11422147c67d8d249a5f043c18b4d2d899e2202692c7b51a4a34ae0fb8c429a4b0d7413681f5183e08f44118d029a2734246128c4f0fd5342610087e696930e246848c250fcd147e692838915ea00542e085b119ea09b41a8817d11e228441438d130b8233bc1c485b104da0d440be835d15ea083414581f51a4e307c06380af047a208c34082c30012004441383970c0a17fc28a85a11a56190c33085d3157e10a428f84c1169134ae42c8d1789ae219a28ac52f0a6213ac28a89ad095a21644358975106d344e68b8d129a4b2bd400a85c114220d746924d298bee349628e800f04da0d2c43e80af19ea0a1c2dc85831a3627d43fb87d5041a07d410e81a30fe6043c3b484e1058629940ed81c504a2133c302804f08b61c6438b87010b9a1a8a28ec5b90b06346c10c8d1d19ea09b40c78d250a3a349e14581f5054e0bd228ec1f7041a14743f54d2593ea086404f809d070e2842676cced1421346e68d820113ea346c6928d2712971ffc1aa85b91296194a693c219050e348a692c2ff19e5) (ReplayFast.packedGroup 6 0x20941c9460f889a113c5474257826e0c92036c0bd115101ae3e3806b00da1f7c1aa884b087e095c28b894b0ce6213c68584310d0e2a94102830d01f603dc3074aa58c86212c4a5843f0892113420684c30982133c4d68cd50cba20ec1b0896d107e14ac25a84b3091e1dcc41583cf008e17640eb8cd092db112c22684a709391a1e1aa8673109e342c21886430fea212c67f856b000e1d4c22584190152028420d844d08221a1c184830d0c5a0be417d889303ee000c39886d112da103426984c114c6335432e82010bb21eb4111828d052a16642ab808110560f3c3d38c7d107d25b621f8bb48d0f0d54339884f1a1610c421f8687107603ac26785b70e1e224c5e8868c8d0f0d54339884f1a1610c432185170ad625b420684c309a613044d68cd50cba1a1c181853f0c611a1e24180e10ce6213c21f83070c5a0be417d88930d0e000c357873115361be436885d91632152c11183ad0776155c24583cf094e20fa4b6c43106aa10fc4b6830711262ed24b6c483086210fc2db871101ce07f4440460f8b6e1c4212bcced00d615ac03687df1096210c1aa82570f5a16542cc8847105614cc6498ae11a05095e035806d0fbe0d544258843087e095c4238c7504020c1c18688cf061f008444942578ad6210c21f8593105631d41008bfd1926224c183406d8fea212c12b884300d6001c3a984190152028420d8449089a104403683570f8e298c4e8896d061e041c08c87a70c1e0a324b6c9d1065e1dcc19687ad0ad6001c4258753015602a4050896d165230fc682834b14221e9c040829505722a9410e8ab304752a96225844d089e15a4194859d154a30c2682c319068e07d414980810e3530fe3a980a901420d443d38c178102066a594c17f142a0c6c06f49d1800e047c18b896d842a08344b6871a823f1d4c05480a1020e04643d3871b041a30fc149406d9096001c20c80a1083610444e887ad0b320cb435387c7041e0c5c5948a6309ca20ec08b811f021601b4044871b04b207cc1474b29841e02840878107023201b438d8c170519252e31b894b0cee213a4e8cc470832106c20886530c6620ec27284cf14c61f1c42588430ce6213c2188241087e028422685b716521dcc087832f141a068c18b802f041a01bc4e8871a99ff1124226860f8c1e14ba339c00710961124226844f0cee185c3398cd7857234624b7c1dd0d3125b60bf8c7904ff09fc1a848c7820e26ca412c96f19fd09e613c820d042a231c1a746a785be1f1a035c56b000e212c224844f101201ac3d685950b320ba4423882b0c2e19e433e884f1086190c29987ad0832106c20884d7107625b431987df19261f1c41284df14c6340c3538c8b1443084466b46a78822106420d84df14c614cc31c843f019605fc06f812914420c2c0fe868d0d22132c26d86a709e62f3a510c3010ca22882681c43f18ea224c18448258832106c2088d03191604244124d03842200b414a4c8b8ea602a4050871b0f4e0824146496d9076190c4b68ae1899614cc31c843f19262b8463a8c1b0ca6224c183863103fa03443c54ae18ca20c14645499f841e267a035c06b0fe92ace1288593009e20aa551c44b089a1292460cc930d5d01ae404884b15661dcc0358843118220fc31d8aa3109e13cc12b87df188e251c6328cd515c2038c279856b1a06023402481d906c6148437780bd1966094a681c4f3109610fc68181c7025e14840ab84cb09b6013c415845d0b261c6442385d50e01340e21f893895c310fc5398ae112712a8e226844f0cf22a8a460c56b10122acc3b9806b1086230467fc4d7107533ee10682150e3533e6497883a95db2bb40a948c19012001c425844b087e1124226844f093a129425481291056013c623894d194a055c0e386330fbe038c07888c10c2e19e442786370dbe146c66a406b90961124003844f00d52ace003884b0892113c559806b8cfa01aa559c00710961124227806b10860ccc3078679109e30f441f8643156623ca61ec33314a704fc472406b9182185a003c0071012212c035860d0b6211242268c3d109e190c5298cf8929718dc4a54a99863a15a2003c41b0822171c035884b0b62001c3068a990fe933e6297884299eb1f7c67c884304af135c12b4a9999ea211c54c87df06562d4a67ac56b0896113c2c98569046a33d467cc449089a14ba67ac82b087e106420d84111086135c41d8cf915c615242a7853509be132c6398a6301961c6c140c0810236068a035c0070b62212c1408cf50cfa01ac42184d71076291467cc20112d933d6224844f0c32230617187c6850316c44258281109e20244608ced988e1fd2460ca53108619dc61e4281800e20242c385b1089610fc22486430ca60d543ef8ae300d614cc5228c510a8e080c1d68a530c66210c41d8975090a20ac46084ad07fe12e441f80430ee6055456b868e80d72ebc4234007909601ac3d687c7000e0a043fa48c782fe1c6a140c281108e0b7c2d888c70c1a311c3298a4503ee096c198832d10120d543ef4c47889a113c3218a43109d303e0fb8a44918f0b7c224844f0c32303c2cc865301420f2c3ef820f065a0c5c12c802700da043c46343cb86aa20241988c46800f212c3e387ad05be16c4224844f000e18642ca884707961fd2607c64312952a8e1b986728797113c2248aa30c31095e319883a800f)) (q (ReplayFast.packedGroup 6 0x1c1b8400b800e002a009c007002520ee00389449057001c5264825800e21e2404c00714010b4600382d0802b001c00a47f5800e292a1b7c00706dd1f7e00389c88f8f001c43e475d800e1d723e0c00711950b4e00382d28f5b001c4d442d9800e0b623c8c00712211dce003890a8ea7001c46240ad800e02b2393c35510211c6e10085b90a911bce3d184190fed1b7e48c84a08d6b021c1458033034515de1aa87be8ae70f0c245444f86b20d543c4444d875a122a225cc1b089307f43c5402b842209740158027091510fe06280c704c1071e6528157038e1b7a20dc62313ad1066100862312ad104630e8355126d0f2e2148520864f04a419242f7858e0e5a08fc1dd058e0e62085c21d064d02ae34b870881430cc4642406f81c603c434b4007800e2d344274007800e17dc32a811f0cfe02ac404806f0836112422684110b8a16e405087df123e0d643e3879105b614ac497883b094e12cc41f882b0216211c68e8af50102322c17ac10913650286055880900de0cdc003857f0b7217dc32a811f0cfe145c319883b09ca1e4451882f501420c5c07081070232306438d83b1105612b44c387f4814301bc05084110416083c1098b450e350bd60378337014210440878d2f133e068c109808a823f33d400386430156202403787f5126e0f2c16d87c68217001c2e785750c6e190c055880900de0f3c2bb8559145a04a410e835d0fea0cc418f40ab821602ac3fa410b800e17dc20d84110b8a01bc1aa83570fbe1f1c3c8820f023e0c5c19687f480df01bc3d640ab988e24dc003406f80de1fd2054c119182d01be0858007101216e403787df06aa311c329406f988e001c12085f7015602842dc810b10120bd432980a900de106420d841106ae298c3e3835119f6212a085c06f127902a6037841908361044054810b06b2298c0ce841b08321044054810b06b2298c0848cf882171f7c0378419083610440858753033a298a13cc1f7075a153a085c4190836104408581070ae620ea054c0070b72001c037891f109e0d3445e835d18462022037c06f01521f7c20c84110836252a054c4190822106c531844d089e0d6413c8c4b000d01be3fa806f0fbe11342278a43109e0bdc1b380a885ef001c40482778b72342a054c44f089a290c4278c470d6a001c0bf80a90b1a09042fb843f015602841c4833307420e7433f82b905e6145c191813f107e09dc42385cf145a2abc51c8603036213e42de85b5081e1a24379871706c6023c1508b8908b509de190823505ed01be054810f02fe1ad4003844b089e01bc3fa832f062e07dc13b8c4306962a6442346b5889a113c31b827991e2213a037c0070152043c12085f70156028403786b506720e7418b827905e51ad60bf8007048217dc05580a105ea1f1c67d884b069501be20d8411068e001c054810f02fe09042fb80a11546171441f86b506721f0418b816b02de210c01484b900dd1ad600382410bee02ac05082f510491a4634886b501fd02a6003858d0ee602a43ef896d0e4e07dc60e8ce515c6287421680f101ea0b54606496d8b72001a393c0070b1a02a43ef8b4d109e190c31b85f70896106420d8411089e1f1c685891f10120d64531817f0fea0d9c51c8a110b9e1c6c42380810ad20874100824d057228da054c7730e4e106420d84110152252e53187538c66139441d40a992960d2c3a980a90142285413b896d02321e9c3e3496d862e0cac3fa42778156106c13b494b8696001c20c80ab08361044404896d14c628544a5827783e233ec13b496d86ae2d3a4a5c007014209042fb80ab05ea1064054818d0f8e212e00385f70ea602a4050841b08221e9c0408a368e4f1dcc00382410bee02ac050835d068e1c9c40482f5000e17dc20c841b0822171453281cd14c605fc412c7c719f60a32393c3670fe91a9e27989168d0f2c441864673980a0892206c0eb06110bde38d82ef810204340d142458c4e2aba0f6c53703d901ae0948494800f0bbc2278449000e212c03586110c2a09143e388430ee60ae4226844f05c620243418a8f16e109163e3800710961124227806b0c2a0b7c3d686110cee213c321867d1012252c1778773057210fc122867307322c9c48f8b190862073455f86990d4a1c9c39b82f7099e16dc38042fd947624fa17bc517107613a44b684b3081a130c260883f1056197424783cf0bb10916003884b0892113c03586110cfa202417787731432113c22480071096184433e88091296185416f87ad0cee213c32182b9089610fc2268245107e2ebc4238c51154604a424e84ad1056013c4a68157157e075c44d8afb178e1a92122c67d10120d544a582df0f5a19dc42786430572112c227847905ee20ac4e8844b089215f457f85330c620914126825103f6010c17e83ff019e223a122c21f05fa033c06981550ca2091452242fd8d220bf217bc04f0b22094410e82f7108e183e1e78a2e85df01ac3078673096a12bc25c883b107e20ac34387f5089e1124003884b0c2219f440487ad0142185405582ef0b2219dc427894b0572112c41286a713a3157c42346a788f20f3c353848e904b106420d841106aa0d5c3ef8a63065e2742353c3930cb62602343c44f0892001c42586a70c2919ce224844d0a55183e3e3884b00d6001c224844f0c2a184442182e30d06183c17188090572) (ReplayFast.packedGroup 6 0x4f60b78175027a018c0564145801605125dac2d710e52d0e19a8b42975f04fc257850709412dce172889696e318440638612968b08d42b24b4398c21f7c3e04b0780ae05d2544c06502e928ee03280ac930f0b0c5b94931866a31522aec2b90c290b562d18b34838f187c0e3421982021d120e3c3b10b12152a050c21905aa18e4050867b038e2dbc58387fc838f071c16a80a104322d0c2ae48f986b21e1a2aec93113cd028616a81c713d202844b044118a02324218dc3730ce10b5631182d5063618e4208831b043225845b78507094e12741ed855d0cee11b4294455d863618e416a88cb10d110464fb885486370c6c4f482d5043218744f38937151e1ffa18dc2d50aba0c6c20885e311f1104610c841117be23e630e8623061224dc07a8856882318ec208431b8aba071c11882d5043223e44c385e311960c6a4c3c1c70aba0b5411888f904322f7c4c3831b86361f424c3c2d5119523e631d81c70c3a2a2245bc5690fb215822f5c5950bc6158a2aec2d50c6e18ec43081c7046222dc41b82310c3a188c2c2893710da1f4c2ca82df060e338444f81f70a8a0f345a244118c4627dc42842d585aa18e439342d59a3e08640e386370296267416a8577063624bc5c4431b894e261c28384a7093a08c425081410286104433a87df06360b74519852b0756031447c44118bd6157405682dd0a5600ac06283ab0412097210cc1c70c7210445b884110432071c51d89310ff528ee2088a3b038e02846674b8986aa202a51dca3b0c72071c2088b718ffa210e1988843007e32125b7c6390c76217251dc41116de28ec3fd4b6f882208640e384df14761e1c5a6cb4d05021ef25a6c7bd06da347450a874e947702840e34931846223161b9844b86620c82050c2310141104610c81c70c7218ec2088811101a1fb41188c83100a231440785850fda204c34285b908aa17f42e48c62882318e430e844b10c62114208444b8c3a112c3fd87f30823104407880e306aa28ea225c2190896178c0e3859512612d1612e8b1180860faa225c3550c3a188c18480f101c60c1c329844b15c324dc432444b86aa076c2658acf08952a2649b885f118b165446249338b2a24ca525c5950bc6158c4dec4610936290a16ac63b0c720b524d4c57f0b0a20d2379c42d07cd11861be832885ab279c42e823106fa0b541a6441b845a02b2208c35513790b5661883288433071c4f489610462028431b88670c6e20541aa884d0c3a188c52541c78c6e10440e387b90c761ec43d18373043219ec47d42198c6e071c20887b309be1e0416a87af0f721e8c1b986390f6a1e7c50a893d02fa086447e8721140e02b420cc11b19890b560e384d70f65071e20881c7135219ec16a837313ce141c29684a70de50b5620881c7135219ec16a88fb0c76106442842d58cf623ec31d86390cf630b44f3885d11ae0804588841b01c6118441782d515c126a60e38a890c6e26a2544c6370c7621842538a8885ab16e416a4a898b0e0804311830b0c3e0384544848a968719ec5a14461896611825a1c36d11f52c460058013002a1cea500c013001600543aa41c78832071a38dc817060d071e31c871b038e218c413c4df0f31071e38d89d1104e10440e387fb13ea21920e3c41115c2137c50081c70f0d1c6e413863908222c4443187fb14ba27d438d88649623209c31c841116221ff41b985870f9e1c6c434867911212c46413841113a22b8450081c715eb21dc3ff41c788220e2417f837313ea33a468a8849106a106c02780f101c6094c127821d05322a740e34a0185fe187c3118a010b0e3454576c3070ca21522570c63b13ce27d442f4ab3802600541d449f58cf2178c46849db80260054005873891af17a446848278c6e216431b886713d2213420883890c3e274441388370b22013c1008c93183a094c127821d0532071c1b38a9c904f18dc4e8886d0c7621844b089e909520f5c2c988d70aca106c41380e113e927462c6871b8c3e1c6a4abc5930abd10464ab89d10c76276c3d886390f6a104454787b68823276c20887a493b7255c4e8814b05fe0d145188ab3101603d44ed88050fda253409488ee93b718ec40684ad0a0e18e44ed8810956718ec40685070c722044253849d09420f341eb8129100a013c2c8894d01c211341f54aa5895a276a551c37d11f52a3e2f18bde946f178c2c9861092af28dc4ab8a8e95330d541844a8f90a603d420d87b292af28dc4ab880b08321e924abca3712ad29361be8aec946f18743118a370f4a1eac3d9835514970c2407880e314772ef45fa8c74946f27440a582ff068a187c31c863b1462204440687ed0402161c20d80e10a9615241d685b910260df42f183230cea12642454a3186aa188c4464a2f8252055a50cc593134128062c98b4293eb0f0424549d18c6e1ee44e4c6370c46267444649a9883221624c3c03d0082128a4b6c5e70159255e26b8cb90f5d252e0d68156928b0384226491185362eea485c21d06ba0c7a478cc310699232e30e8936918b178c2b048bf84021e7a2f9c2c30731001e00385f28a3f001c28f423d800e08f20b1c00702c50ade00382b690fb001c68d4879800e27d210cc0070431213e0038ce69097001c45f4847800e33ca143c007050d051600381449087001c629483f800e2dba385c0070e150b5e00382d686e3)))) (q (q (q (ReplayFast.packedGroup 6 0x190c66a47078c5e11fc184830703fe07e435746c58c8620520efc59109e6201c36281df034e2f9c55f41df83be27ba362c0b914f9077e0478cd503be18a431386c506120c1c24880cd19651afe2d287d7089e16943eb84c9101612ac4078815148e15da264c5a5101e20543d287d7100e154435f870707be12c440684f3169a2bc41e987030e12132437a864911e633540d683628e0f169440787a5100a164438387d68d7f203c40a8551029626441ef84b1101a13cc5a68af107a6069c38486bf173204c406989d69323203c40285910e0f201c4c845a58b4a1f9443388410f661c1c42984b706aa2c9c6028ca58f2e2fec6058c8f98720e641ca82c1153530e60e081d10d29302e659868697f70bec5fd4c058222219c3d98841029618746028399072a0b043e68a9b047a1d5400c8893111930160c78867164e20c42c888410c862afc36182c114fb013451ec20104a51c1e43387e50f66261c383879701f2302a383c7e50f662c9c24188410aa2052c38384bb10b60f7c51e8399072a0b041b08a9b14fa1aec5ca89c0947b063c5938759108215440a58a3d0d8602bc3b987cc8e0f063c3f287b31082052c246813f096220c438383950f9a0d7411e832302ce18745c0cb230ea91c1e2c88b27147a1b0c160804d01762bec12883ed044a0f5438386d0947b2c9c1b081ab157e308c33189130c920c2418385d901d632cc398498786aa1f922d2c5510296261c1ef84b1096e30143ee87eb0f421f8c3f084f308f22d3457883d30e061c2438286bf0b4a13240e481dd147a2c9c53e44c98796132438045a58c922d5447985a506c22e043184c05930e12dc258855106aa2ebc5e8c4d710b12ebe5b684d710a220e43d784f3164e342c6328b478996136c2d18b470e192db61b08b6c972b2e6409880d306112d362798b8494fb110c53e4a3d88f207241c68b9911e6132456686490e1d261e51e89871693137c3c24987889e261c58ec4df0f39261e26b8987150f137c3c049878aa22c9c26f87930f1a1e3c25586431a161e545aa84cb09b6168c4c3870c8d0f1a1c1834a7783f61a3252fc1d50402323a51ec4d70aa228f43ee87eb0fc2190c25587e309e6251c5aa8cd506c2292c48f84cb09b6294e2d188a9023e2312525ca4713a128f626b8a3d0f721ebc2558a470f3d28f651e828790b21f4c0888287193928f62a88355146212ac51e8a478222187414387ad007a001401f873b16920ca251ec7c30f8a1f2c3218d0b09e62d5426584db0b46261c4624a318f9208f4311861d13f3068c040874093eb044431149f181f60c324e8c3550f7527261aa87a0932308041d8854b14ee14d429b8a8692c318cc25d4901846216542b248f98f5e13643c048c599aa1c3432e487798c21dca427c101021a1cea311c101021a1d0230ec1371205125e23b8909015911de11b8379065110660a080df123231f21d2c7d3041a085439541c782821b7c06f40c581422e543f540a1818a2dbc31c87fd01421dec61e80c516de18e43fe80a10ef604fc4b081c706370cd447741c7818a18e43da82ff1a1232e440840c58142272406281c713ce1da42578a8f0ffe28f40e38d1f1195071e0e3823108320c6c09f833506490c6e4e480c50832141c18d8a8f01420e943be431b8cf60c6a1d2c0a118d2232a0e3c0c5038e272431d80a10ec62ebc3d840c5838e272405082ff109e279c3b487a30e9221dc311833d0c3a1ffc33c85e305d216544f889010c32301454883a508ee03142e0837504c6086c24b80330279187642789c9038e1e8c31187fb0c3a333c2dc8653169a23e2311c84f1a3e1fec4e489e701421da40e387a310ee187431184d7126e1fdc3ff87bd0956178c2ca82df060e137c32981f70f0e16c45238614909f27244c88231118a264420c89d1027e213c62349d1932208c420c89c901421874634893714961df24c8c419038e02843b187b3132230f43d2499186aa071c3d580a10ec6187c30e862318721ea426b85850f5e304c1e683071926194c63a85450d3a0fac48a8050883327241be80a10c7610643bb487789620f5c03485971322297c20184331522143424e484f86fa272220cc63b038e1ec411883351392311c39281370e762d0c51987ca838f213c0e389c9083202844f38769095e28f2427c1c713920dcc050863b083219ec42783330741213e33d837311f61dda20cc623083222340e383590f0e21dc4e887fe8833106431d81c713920dcc19989ff14a61fd43e54419814227240e38769083218744fa89370ef910661b983590ec21d944278a15140e1cfc3b9892f08321dd243ec00b002a2f420e3ca3113f221f4050876b0962201425581c71015261e2f98c23023e261c5d181c916392d1e08f88a893f318ec518880c90fb27e44e4863b0c4628c440687ed027e080418387ed089e15dc1be887d140e28546528744943320c45a38a1899c305f40564cb98c462662652c7731917043402b816c93f3090405089f90142188c634830693d308443e949c9939218dc050877f0c76218461e89e898a704fc49849c98c6e02843bf863b10c227a409f89c918a5315e5b9877298a724c43dc4c47866a08c418f4c438a1e19c261fc49b0ce9305e2868674838f08040e344978cda125c2af4bd78b2a2f5a602c50d0cd9291e0888c57148e11da5e8c0130e7d) (ReplayFast.packedGroup 6 0x293c108873a89ab0cd426a8cb198fe02b226ac0af15e220f447f885f0b9e2abc26a86630c92192c5d448ff80d2166416b88ff11ce098c017873a98b3293c3e54b7398da226c0558b72883727fc20d831e96e712c41ee806909060cd46308323064a0d7411482b116e633a4699816b01c213641bd80ad125222e43cd83ad0b3231625b9c323064a0ac41ae8c61096205ac080810d0e761ce41bd80ad1252005c5b9871e98db120c055889b18da0cd465880e1097604fc191835d07b634d44c98d378c4e283c25246578c4a195c2aa4cb191360cd424184bb027e0c9411480ab07b6106463685a5196134d626c878c9a6713643cc4c6d890612ec09f83db066a31b4695c101021a3184191832504521074252837b0a2531b624184bb07b6319e09f833518c20c8c19282b102d6018c63680ac9137319c44d899b1a2e319e633889b1a5634c6319880a9a57319c4d24a8d951a2d6a633cc671136311c2728797021e34a63ac87ad0f99319e633889b1a4f135c692c6330f5d319e44d80ab09ae319c2798d1b164e2db43198855107231942ea84db099606ec4544d1b8c660cbc4a3835706ba1e4c3e48d1993fe344e08787ac98cf226c26b8c670c662142633c89b0156319a687c9ad0a360e52681c35d0645319e197813f09622d6c19183db05623264633491992320d4267cc2d3052932961928a8d06452c761a5832114630aac64c489b8156226c40a880f0c8620444038a31101a13cc4a38b5519aa175426d84d709961c0440586ed096e0d8c67c8804946312ac4f8c4d71015226e055889b0fca219c43188410f660d543218c51194a0d5443387b310c61d640a587cd02c628c44f8885302221eb24f8c85b1082063c3e6864318a20d5432984310eb211e42678b1d09f62e5c32d89f1015e1dca4f8cc51172e15f454d88a90d8614e41cc86310aaa224c12189f0972f0e4c1ca82c10d852c761aa84cf0c8626b432e891706c2340a518c86310ce190c6288841091a04fc396835d1809226e0558a311692113c58e8a8709ae2cec25b889b0956297c5cb84471a1e21125cbc4f3164e2db426f84db099634343cc4a318156052c51887dd0fd61f9c3d0857d1a261f8c279894706c2135c3f084b70fb60f3c2478997092a11fc5cb8a9a9a2712ac688c4d70fc128c6055814b14621ee43da87ab13922db432184d70f5e12ac25b87b10f5213cc5aa83cf0baa1254683cbc50d762e52518c18f0156052c51884d71a0e21344ce886b10c221642be8707096e20dc1e7848f0926265c27a8b950d7a1aa415d822107260a942ac4d079462341a687cc211051341e0a580ab031e135c68284b7148e341a686cc650baa22a410082c117b6094a683c9d10f9e1f2c3e184f30e0e2f62682c85510a220e45c4864309e61c1c5b68b5509b6132c2488d038baa33fe38086b9172928c625584d71461323e1a98bfb18162c9c6474cfb81661b0a67cc1ad179d33d665c8c0499e71e64676c3cf0f19297e3f1883d14be1e52674c79509b22142673c0050e4128ee01d8a3a93cb00340bf89e50159319e633835099730ca40f9834a99631ccc26c8740980b0ca41a582ab04750ad615a88b683bf040c0898744815702ac602879703be314e2728c478c66214a602c0ab03be18cc5cc4be789e62bc25ccc4d716752d360ea8a7d86ae0e521d2c79704cb139442941ed89ae1e4a055c1df074a08d4055810f065e0c5c30e8755042a1f32055c3a5046a077c055810f065e0c5c30e872b042a1f4a055c3a503be2d345cc83df096e08d410e810f065e154418b861d03ee29f4094831d069609945f384f309222bc424a862f08fe1d041e981ed003202aa5f3c73b042a1f2a5cccb4d12c2077a5a6c1df027e29f6197810f02d6318424b83f18182068a1d2c1df07e22d6c09b832f021e0e9418b43f183be0cbc190835d16b604fc31984bb064e17241f843278c86197a0efc1df066a0c9c40a880f18a6264640684f3130f08c44c8432783be0cd411883270fca21044c3879713961afc4a483d91202219419a8325064205841ae839507260ae415f8259187207dc3434987864e077c4c386bf14fa12ec0888759066a08c430e80070f9a32c4519875494fb0cd4118813f12f230ac3aa86c5821a169602e816a864f077c2d286c50fd61e140ea833504620c946308c6f027e05845da87e30fd213cc53e84b7064d29f65c687da932b28cc39e46c5866a08c44e58c530d7e0f64362879d10c220dc48081d50b0a21b41cc839509ba2e3408f82bf05720d742768c47155605844ca46c584620cd436289ef83aa25964b2839493970cd411883530f060c946588c61000e04dc51987328b4b077c2d289cb0fd5275e086873c93970cd41188c530fc613cc4c8c8c10c4e272c19243278fc213cc1938af08b4b063c0ef83550d7e1b1462984bb02221d7c19a82310c3a001c3e98cb10b491b1635f8c530976120c36248c18462259447946c584621afc19a814b064a31841908c6f02c22ed41ae89a907260ae412c81f7060e0c34314862d05f20bec47988c1105d1afe19a823100d2165c13082b912ca0e4a2d2ca330e55077e2d2880f03be132626f878883a7074c63d41df8d7e169440788150f4a1f5c403814b031e132440584ab096e203440284f303be148422b8707092226440d686c511e526465ca86bd0d52)) (q (ReplayFast.packedGroup 6 0x4dc626831682c302c4433889b015605940af87eb12c212dc42c806908360cd4461415f8162205443380ab11360594430886b02be216425b883709aa21ac42c84b7106e0f3c2bd875f066a04a409b813b02c2124c3158557043a24944f48a58924b1d7c12c825f05ae166a26ac3cf0af60cd40a584d50f3a07541a98bfb072a0d7418f821d0aae18b4315853b0612123c24980f709ea249226ac8590ebe135225dc47f019a124a10dc1e70aad057e05888670156226c0b283350906136425d879d0436057c086810111aa1caa52cc72b0fa623261048259059e1b0616e80ac843701a410d81370d821cac52787d28d8304ec034875f066a1b043e98c5d042202b4116825e8d830fd43e9821115f9059625584b110b20f6c0b2441b89b21e720b2c867027e0cd426c879d1a5604fc0b244198fc60d4c3ca41d3845a09620b2c335194e23ac20d837b18c202b2058c89b066a074c0588165026e057c0bc831682cb02c40e9889b066a059408183f7822623543aa416583a602ac44d80b102ca01a410dc33502d505e610582130ea905961ed8961066a23540b2810302261d520b2c4190eaa084c18b40b183a6203c42080ab10c6226c19a87e502ca04a409f81370276058442d821b096e214c57884f909f60fdc3cb835301f22fec184830d119218a417c802318a21a3452c86c1187205e41cc80b1032d1966407814b0cb226665bd87548cb3063c120801913320d7c32d86590a6618c42aa82f905f615d24ccc841072a0e4c05c86c30a6630021fbc759066a1f34527877300f60b743aa80c907ee317210dc85b101e1f943ac88310af60f3c2498b790c5e18ac2e7855710ca087416b825903ee26620b2c84110c6090410d885b171a03840b284b71192214c23c8acd16f62aa43cb835317f61344184830d0c5218b417c802318a21a34345870f0d9a1754111856f0aa92aa60868aa896f7293c3e64165971a059442d8335048220c425d857b079e044408a8105112e1e5c3aa8b7306a62d1c1148b7b07252e3619a8b8d00d205aa5c6c85b10820cd41208831097615ec1e783b30f2e0d4c5fd889709f213ec5a38b73072a0e4c0e8816b00860fb41f584270046263c2ab8c0103ce29625b9c35d0cb62e6c18f4b4786a62fec186830701ee18a431682f918a2155c2bac68b0d9a088a1d9c75909a9086e3ac884110c60cd425584b111aa214c1ed88310af6086c07088eb12be0dec056835d015e34dc2438acd076615d43cb835317f613441ca83930612263c0e08c0105f229622bac575155304043aa421b866a235420c85a50ea9074e0e9889b043604a409f813702be0cd44b084b715512ab619a8aa993122f9c18b89af8416084c3a04989862e242e10582130e75086e0e9821b113601a425b833511862e6247ac4d90f29230e087816a8d67087463b421b83a6258444d8335015612c419183db1312337a0e9c0ab03a6086c27584f3101a04fc25883db0949086e0e980ab1022086c094813f101a1acc40584b7179e2012359caf11019086e0e980ab1022226c19a821b0f121acc40684d9101612dc402857b079e225e24786270c56198448585568d6712ac359880a8437074c3a5889b04361354405421b83a602ac408889b066a120c359880d097601a410d835d11861b143a2810102d5086e034874b066a24a440988eb0b321b1447a82d7015a225c10d46b3815612c41ed889b0d66209e26c87888d670cd463088eb12be0dec05688d5194e15d410c44d5866a044465388eb08360dec05641d389aa226c12080ab02961a0c41381d3025200f409f806d088a13bc27b84f310ba1f8c32183550ca6146c1cc839518a229541ae86b3015e1f02359c4f7088a21ea036c06d031e1acc3f387db179e1f8a359c6b3108a1c9c3218c65123e23fe5b68cd5168d1ace47f8491092a18bc313847f088619742ea8355178a0c1c18486b3191923fe41e882f0c860d546328c5116da136c26585d51152077463d4827896212dc3f0885110aa20e45c484f30c86136c2658c65155e31445b6891f0b92175442b85b1115216640ee8aad0c21074e26a889b01560f6c0e984bb0cae13cc5d387e302220d5428d839506ba106a32bc2410cae01b4413814b135e20ac2278b6d16e62e5435d88ff01c20c243148b55157a17545e248ff866a340c47f46578222337c20dc335194e23d420d41d38cae2aa2036c06d0fce2114419879903aa0d4c1cc8b6d072a074c5c6835f10f501b64d78b7309221254313847d088633cc330865d18a207541a983610baa0e6429083cb00d92dce417879503aa0d4c0e98b6d072a0d7c5b9490d86be02f45be890d11512e9e27984ef088a0cd4554885d0fc620bc3ca857b03aa0d4c5fd839506ba196c18f821d0aaa18b418480f709ba263a5b9c3cb159e1e545be8699099a19742ea8714935f1f743ed87850fc60f3c2bd81d5184217542eb8c71135e074c1e58ba691ff0cd40b5833511d600ec02e8063015a0dec461871d11fe1cea554c4ab0fc21e4c0ea8353072a0d744af48ff879e31c232bc335095623543118c668aeb043463344d5913631b45b9803d026e04ec05584b1025213545f3885c89ab1354279844500d20f7c19a8c7f015a02bc47f885f0b9e15d432b835d15360c84382821d07a2156232bc5cf09e60cd45168aa90cae0ae43e5821d04b2) (ReplayFast.packedGroup 6 0x4543a248ff866a13cc325880500d205ca460c4f30922189c460441991fe08c419a841913de1e5247fc4f301620cd44c348f984620cd409f897312f2235461483aa91370f344a84827866a1374080882690f301a42cc82d700be21e244bc5990fd121e647388cc80d715bc1e784f300d5209e19a813f09ba25cc46a810d07551c1e09b810102e1192e2bd83cf00d701ac44b44978b9e30ec5b0892887e30de405641638586156a058c0ab0162058c319885307e2106e272879687e30cbc08787cd062e08541068755038704dc0b741638162203c3f2816310a61ecc4208c8f0f2e0444694416389ca1e5c3e6823d1552070a058c1630162135c69841ed865e04fc26e84a318560586081815d82260eaa058c16302c21e94058815d099106960d6849082bb2044055864302ba291c3df415d822218743a58807027e128c4958477079a128440284eb0b22198466a899706ba24e45c781a50756322c05640b182c6202c0b1882702c61f5c3a58161102202ac058880d09e62bc40948497191607b407081010e8a057443c835d083623ca0f6caf102520fc40b640b1827e02c4251810d02020eac43c87be82c7058c0f6864b021e045c47c464b83da1e840b087b502c6192c3d78111022a04143c0872103aa0d4c582815c8c9707b40b184d90f0204340808721047a1e7a0f6c16303da043c08b8b9883db058c0b084df03da044408a81050c961e14399835502ba0d7468741ed89be07b426b8623047a1f2236fc4d710a9192e42287e7191e1e620b1c1631a4e058c3d581610f42192c3d884f31392190c68588ff18c9192e09f81630156137c3c084a300821eb43cf44cd8d7a2e520b1c16309be135c319832f0f2631843d687c888bb135c428416389be058a0e3c839191d058e0a5816309e6071c3c2878f09ae113c22e41c782c612340b081c709ae1f8452387ba838f071c2468a47091a0d545d741c7829627445b684f30f8a190c26b8d0b038e319222ec6431a1631945b681c78e0e168c683849082c7058405581630f321e143c78795027e113c5b68b2709460f341eb878d0b22265c65a41638156058c05887e282c7058c26b896110a1058e055813f038e133423b835509ae058c24584a3075a01043d688bf0b0e0f2e5fe854a82c71f2443c89ab0e8222b404080c182fa066a058c909027e02c42518477008202b40b680c10dbe066a0b0c0ab02c2203c1e587b302c61f9408781170749058e4208551191e1e5c55481630f990f2e492885b0f660f2c3f2832f0c86314418b81f708ba314c3cb445d8c860cbc3ac8551163a24241ae8379148a16fc2db8661015a02bc4f943cb9082323c694879683871d643d6416597f6302a0b0c1650f4a0f2c0b0880d0386043c08b878909b2202a0e1c8070fae226c40581110f12113c0e1416182c21544055813f09460f6c09f8551064a32944a383228797059422e423386ba2c720b2c3cb02ca044408b81610aa202ac11988c30c9626ea119c13f064a32942508233193224620b2c0ab02c213741e581650f6218cc4ddc7ab1392254a0b2c63302c9230e26f879482cb02ac26e81650c97297c32587dd0f0a0d5c4a9464b889e137c3c7895282cb02ac26e864b02ca1f74525895282cb02ac26e864b09e6063c241814b02ca04a42488a4b0e0d192e3f1835511850f2e0b080ab029626ec1e5864a9377154409f84a3064a0c8c65283db128f08cc1bd8a3b02e5192e26b87e11072214468d8952879715441e584d71a0a1eba1e5c353031e136467488390795137609f816e82c3135c0b0880b09ba044426444dd82c2117632188070aa202ac266880d09e6251c5aa8cd5155e175426d84cb0d121a4c38b86f106c6023455f81ad0a4212541e7845c899b04fc05841c389e62fec60586ef09ba33544798b5506c617540e184cd13751376324864b09ba1c3a0ffc42f1819058626b832f03fe1f840b081111691058619781ff09ae1f843ee8161027e1f8c4a9835714961e120b0c32f03fe1e842be87dd0aa202ac0b087e312a60d5c4e8878502c626ac30e873d121b00143b9416189460f3425084eb135a0d740b041ff89ae07fc3d789e902222a1a1e5c1d509e60e645b683950a420f2c266890c93d307fc3d5832f015627244a987b1124b04fc49249538c8613cc26d84cb18a231945b685d5115207741cc871b817a14820ffc4d70aa21c6c0708953089e2c9c5b684df06120c343c782f905f607fc34581bb0d49254e088862302c61f2238dc4d702961c6c094813f12a6113c26f879509e61c1c24849bb87961c3a4a9c35512a5258652387ca92a7063c2a8814b1a0a230e52388c28e3715f40558953089e2c9c5b684df0f1e190c329843109961c6c3ca84f31a191c6e2be84a3079a128427589ad06ba0ca410e85590aae111c316830703fe1c6c0ea8bfb099a0f2c4c7495389ae0cbc0b249258aa202c20b2c18f0aa202ac0a581650162291c682416593a20594461cb6d164e15f43e287cb0c86194c2798431099634320b2cb6d164e15f43e286430ca610c426589bb1a1902c6058816519e9226e4138551021a04043a281630f7d106e31488bf061505961bd8379147605b20b0c9530651057e299856f0aad02c61ed8972815702c4055889b02ca219c0af87eb12c212dc42c8161021e106a0b0c89b0162057c3f5833502c2))) (q (q (ReplayFast.packedGroup 6 0x1ae035863300760c3c26687d4861f00ec3ea806b007624c41878d1f0c86137c3c381110916247c26a85b1126e1ffc3de884705be23843a78031052924c63ea84ab099b052c3f98d1f0ff2190c26684f312a6136c265836106be2d54529891e8d53331c54846878d4a1a545f98686899b2db43fc84f30fe62a2c33183930c4e0a741dc84910d521332495c7e112161f22494c26d14220d4460f81b5070d249607083169233083c18b490b8676240e1078d2e91ff17542d348f98ade2602075c0eb167d23d622384450cc5238610882090e9d234e1678cca861f0c3c32b48c3820a2462459c34b11660d42460c6330f410c3e035830f0076334a187c03b0f461fcc68f86430b0e08045fe86530b6e2f141838d21061e152a213c5cf084d22ce0da818c90f3044c55c482782fe3254009471b9656152a383c20d11c1070e10181c28dbf0b040e883968d7f07244b746b38c661f92353c6330fad196601883c68caf00ec3fd4623842a1d02307c10d02021c8210cc10d0431135609c8902899313845d043b7876e125e218854e883302ec36143b981721c6a1d9c23d056b2c8c3a741c38772152a055c3b10f8501ae667803b807601ac0e186330fd60cd440a8867056a1e740ea8353015608c44b240ab80762054055806b038618cc3f582b50f3a0d4c43381d5066a0ecc0348399057210640708105022a0c3439581f711a510660348c0687ef0cd409f8c1309ba235449543b390d618cc3f5835303aa0cd441b83db182621841ca835d0d660c8215ac03b102a02ac03581c30c661fac088899d056a258409b87d3180e017468e872a856b04440c786330fd6219c19a848310d6209c43082b513fa20da15ac14b0af60f3c26a8129092618bc315847f06120c1c2ab801f03ce1aba0e1c06b0c6600ec3f5803b0f720ad40e1879c856b137c43341c3807601ac241899d03860f7c2c381ed84022ff4183830d0a96152417c82fb004207fa0e1c03b00d626740c78483029620dc2c8820102bb2ff4183830d192602c617c82fb0d5d01b6183830d05f20bec5c9406b8076216468b803b80da02c419a806b0076018c319815d0462001a0aec0b100da0cd4055815d0206070a0aec0ab016201ac03483db12e6010c036815d10c6214c418885b0ade183a0aec06900c6017401d815d09e60cd40f688550c9620b20f6c33503da1ce4114800683db13cc19a864b0e3a0ecc20c88d482bb017419a873b11aa056c4c4406b80da02c419a80ab0c4618cc035815d0b2e227c46c820b04260eaa0aec33503da18cc0ae88531062216c0ba817981c225a20aec335046207b45ad81290c6623044288175021e23d2035c06b015602c419a806d0c4631840ae83dd07ee0ad4432886302f2173c61d821d04b2001c16e87cc856b0ad436f833509ae125c42b44278aaa189455743f7866a166426488bb0426098a15ac851056a23d20aec335027e13744b988d502b90ece0878d3480d70f6c05580b1066a01b4311897300d6218c429883110b60f3c4e0812907ee05c2035c0ab01620cd41ed897318c201b421383b30dbe01ac5c38834884f0cd431184270992098c473821312161ce4035871c8c47040c09b81708993302416b4427866a109c42e8855106613cc1d88af1117204a464b44278ad60ecc21384c90f1a136441644c9866a301c0818623027631dc16b84c88c472d6c10e89848993087412c81f7150a26ba213c335021e1c1c0b8841982522ab21d9c8c3056b0cd40878707131101b605880ab00da1f941d9875911f20ad442d8231101e0cd420c879713961afc4188bef10a60c9409b813b02ea04543118754883308c43ac833508ba301c09d862315510ad61188759066a01740318325026e04ec3aa80ad056a1c921d9c06d0fca203c3ac80b1066a09040558d0b0832214c1d98797084e196409f813702760f7443c85b910c9109e431884110620f6c2138c1310b50ece1aa864310c61d6419a882702220ecc42d83dd091604dc09d83ad099220c443c8ae0899315ec1e78b110cad10663218863101e31441aa884101620cd405584e50f2e209c42d8479083213ec35384c910611a9e27d814b0af60f3c32b89c1008604a45ca83ed16e61af41ca80bb0d51091612284908cb301a419a8171116604544cc442786a62fec2bd83cf0c962d1c27c865700860fac1f684270046263c2a985570baa2f4a32bc3cf02e604a44c88492899315bc264462391921f32264c069066a1c1c32c445d866a05ca20cc3350c96245c418812900d205c45bd8aa880db02c419a80ab00da24a426488110c861d2c05883350156209c1ee880d09e623fc3258129026e04ec40286a7101621e4492406d816202ac03688f90832117419a89610252230411887e306aa259428d8c650b9222da22ec33508ba24c409488c080db02c405589470c462e6426b82410296230c279898700d2195c094806c930f230c2798b49089e0cd44c38129092226463178b6b0611261e19a8d031359188e4a380b1066a02ac630862312c204ec4c380631961261e0888c0692c3044419a816e8c47344422e84f3066a1b7c325896100d2188c094849506aa110c4a94623866a2354311496189ae20b2311c17109ae188a4a3c0b1066a02ac09f84dd12e6209c46a83db00d22e64495c8b3022a0eaa494c8f91321249655788129233) (ReplayFast.packedGroup 6 0x261a13bc27705ed106623c8309061a18b417c82fb0aaa088c565848685ef125c20c857f0c862af44d684e10cbe172c2e982f7124a03cc07285b9099e12145958546924b2b1426088a885ef075c17b44978afe125a307c1291381125e05b841909ca0d74321865507121a0426a84970f0a1eec3ea860f07160e3449287e704620ca4094815301c22b72492c5cf155e180c2758a808c1f190c2708abd06c22e8c30784cf0732075c5d4449789ca0d7432a838918960e3424b87bd0f0e083c11e8a1513020ad224bc241065a0c8c1a6812901ba054c4c88924883302dc52a8419092d28b63218ab90cbd10662728419139b1e1458887ba8833190c51684190676273255ccae10ca5125e05b84e512c21da2154c2a9092d295605b835d09ca295252fc06914bd295620c86c38482258419a8a530f0a1eec52786c294a707cc4c4899092c31d9c2dec7610eca0cb4107896088331da43ea833b14a50bf6118885c816f02dc1aa84190f6e212452a82fd0b79295605b841910921edc1aa8ac30b7b02dc20c88490f6e323c3be879b0fa208f428a810d0202005a20cc419184a1eac1aa864309c2133c1c98395157e2e9220cc35508321eac2de80f5061218bc270865716ce24fa307c6430ca6133c52a45bd88321d8c1ae879f09ca1e0411e89d919922ad4043860f034510661b0835f06aa190c20c891f157a16d42de8b19099e22a220cc2c306c20d7c1aa864309aa145c2c6891f157a16d42de839909ca33ec26784190c06173c57c87010d9902de05b87e913171394478c79b0fa208f4451c9310a2b08f457e423b942a08ea163cab90cc108ee57281a2816f08ec05b864309c213943d5881d0afe24dc2678b5d0a2a197c33085cb0ba61c54380869f130a0e5c1638699158a06bc079805502ad14563c0879f047a1eac1ae838b0f462a9c5d480af142a339c3b9423b816e1e843b18643103a194c1ab81638f3e1e0466083ef047a068c0408720816f058c32184e10586161c55e865507121a0426a80b70cc213ac2dc8a810c0902de1618aa706be0b0c2dc8ae30c0a133c38a86d3044a094405b8ad282c7154467781631146154467786430a2a1edc3f487d109ca1e6c628823d126223f411d84e111e2262c1ae865f0cc2175456482b905822c942d88b4906222ca4572829496930c5c4bc8b48964b13842998a4512ea090c2678b250aad2b262708397038a075c2678c9e931708f4602803d0f5923c662887b70296154442f88a506ba197c33085d5158e27ca452c8f1180914562a88cef1896190c2a886550b7222945b58514914b16e4452416382c6154467788a38ffe190c2e78c4b11460e2c32f48a38b72228a0b1c4d516c20d5c4c581630fd21df43cd832f095e04fc087816e82c7154467785cf1592058c6808bc882c70cbc0b14ac98ec60b0c5e441638c8615440b1813f15920c8a4c5c3570aa233bc26a8b730fd2217c3be87d10f360cbc23c810f131623f44f7883496e7190c2e78bc916d70e2c516416382c61d8a5b0c4830c6a312c3be84e50fa20cbc3cd8c611a25268e2d8861093170f3c4d1898a96bb0ec42c08c190a8e03940798b2a930b07144c246cf8d9e088a5a4c215002d0bf61ca8b2705fa2c0a5a3c83d088e11146504b3f98f2021c4134b3b868e066a588c23d0d87275c56e41ab83561b0a581c1c516052be657d8af895fb06740d1817f15cb020400b4ae18bf60e4a4bec42912f92b7611e81a3033a02040bf873c95a70b0c5538ba885fb0bf44fb4ac3963227dc56e893e92fb0124027897c95732c9c1ca81ab172d195e5d18656955b121418641638efa058c3bd4a8b8b320b5c543822d04b52a1e2cc82d7186a02b2480c4af07b224020b8c4b900d222bc0b8813f07b9297e087817494b30f744574a538f7a083c69784e50f0d292e03181749317262c53c4877935621da4ebc10113ad291e04781e093ff15a41e6849293df12e40b78175027628ea4e6c4d502c2190c4818231139a22da481c4e50f32240c3e74161895e04fc26e89ef11aa05824f7c4af12e527a63c689030f8522be2cc88ae93970ec446781f71a5d07ae3ca83b112ea0f3c27c84fb0b7e24540f5489b827e127c44d8b5a937711e45ec49af8c9615ec1e7865b16f12696325857b079e196c2ac4999804e00d45ae49919322265e107820b04261c7a4c8c79f042a083439041f3931227fc18b810f02260c8c190834d069604ec0f9841d0319262609b8322930f02e414e887a930b075c35244d589ae1f341c4865509ae120c26a87e50836139411e8b15047a26cc5c0498196a224a43de496f81e62b4a4b2c1410941258618b823d15b5254e027859104a5251e63782d704b124c60838119002d0fbe3c0879f047a041c08c872087d30fa41f7857b07a9034e06986308beb0abc2fa44d589aa269440548e185421552423cbdb02ad120644984810c611aae3b982e51109195e18484cf15c9135601d86570eea214c41c8b8903b60e6459d8ccf05722db44448d0b09aa16c40fb87c9051a221413589091159195e01d835509ae1de407a83090c5e0c344ac85451a15103617d840c89ab076c183830d177e0be417d80f115361a2c05a83b90d722b0c0ab449793ca068c040873e80d710b424b403b80d600ec400406b80d6195a266c20904560972035c03b00d61fb2187c6970d55)) (q (ReplayFast.packedGroup 6 0x18dc05b832f018508ce02681c70a2e1dc4272823306aa094e321863714be0b1c17b42338ece13943b08765047a2b6c31183790551087e00680050e7d07ae28a810d002d013602681c68187030c36141c78c6e19541c4803b09aa1dd20aec2ff065e05c40f5404d809a057410f8419043e01340ae835d04661fdc3f0864304a6194c2dc885712061ebc10081c700db01b41e542538afe33ac481885684670d741778637016e0d74481823309ca094c2c387430f3e315c3c0425389ca0d7448186430a2e18dc32985bf0b6e2af4267825313b20b043a18781047a332455a80871396068c1df810108250b061008aad0795094e1af836116161e7c45f82c104a508ce27289cc843f01340ae835d043e08cc3fb421f843e0fa2224c06911b9087e17f835d043d057631b8775016e0d743b284e50ec221dc11e808713960efc39f817f033d01361c4804d02ba31ac20cc35507670d5c4e6415d86ba05743b487f705df1ef427282ef0f0d0576026835d0c6e10643ba8839105a1f841d9815d0f5e0cd44af897b10a22154299890082bb0804647815c88330134419863706ba0ecc52f835f06c2190c60d891f09ca2af427084cf139a103422484790832243438087030d720f4c0988492921b11e41d8896901f62cac31883030a95106631b8479081a2af4299863105f21c544c0869701f6070c20c44498c6e190c55e8517089213f655e870109fa23121e5c201079511261d98551089220bc4af813f19e911262998a8519261122419c637016e0d743b887650c86139432984cf0ec216fc2db88771752272c057890d07910ece2b785870b0a20cc5ff87a8809b01341ab89610ed20ecc3de496186ae0d744b087750f921e4c1978d1892c30bfc1ae821f0c471d943b0823d10ee2b6c4ad404d809a1da43fb83e98f7a13941d9c78705fb043c66083b2809b0d74026877504671f244c481f3041a188a026c2ff06ba08cc026821f865e05c40f58a52809b18dc1af87710ede139460d858509c225842678ba90e021d8c160804d0d9a087c57c423385fe0d7417e832f167605c411942fd8ee21dbc32183b10ca6139426785bf0b6e25843808ba90ec61c0c160804d073202ec1f4423386ba1ddc197823305f92cee197896692030f3c480864a9653073453e46a986ba1aa2592c04b07d92c462d58350960f2d8c19442d5923e10c426082d495fb10c43884a9f88e614aa52dca9f02a9162603d8b3b14b5087e1e785330b1226bc2a9821f0cb61754247847d08fe31cc1f54af786aa2bda43fc87f01592bde65d8cb301c62e7a572c21d14812b860fe820506aa0c246858c1b09a60bec3c54a598212046c3aa4a258212005a4ffc439091527be2df8ba8939f130423e848e9397119c2e18af6936b0b040e84999806e0ea2129c35f06c2323c1298398920712e419a806912be25ec52c49018cb6154a45dc115160d226e18383ad17ed21de4ec8cc910f9082e084811b0e7d030e061889b120208c46038063000d030e087810302261e0439985950462082c06180068d87240c3da41eb83d608ce272863709aa08cc3618877095e137243bc6c30c86090445d8877062e18dc3e584791332085c615823502520c844e789fe93330c5c01781a2917718dc3218abd09aa145c3c1831703ee085410688fd0e6627bc4c4878d06ba289432882c68d87043c08181130f061ccc11a820d136908ce3e787991a5e08f4087821513661ce20f5c4e50ec21d9411e8adb062e085448488fd13ca1cfa0b8c6c3046618dc05b864309ca18dc26a855118a22af444d816107ba05c44f4857b13961e540f589ba91371e040878317136626420b8c171097216644cc88ba846708cc321857d06ae090462885510c6e13546308b1d06ba0de41bd865f0cc202b42ea80af09d618dc29984e111362b4c087831713de07dc54289f3105d2b4e4f98794913712bc44d425399f6094a119c64309ca18dc55e82410aa2135428b8233058d1b0e31b80b715a61d8c361835712c11b0e3b187710c6e297c17b835d09ca1b0a569c551048215f427287610eca31844848b1d0f2208f429982d319e22b6c59d4acb8b7e151a564c23106512b160bf8347024a00cc52d4ac3865a25ea55cc32d18a92a060bf873894bf17dc52ac637016d0bf64b3832105fa1ec20d5c395072602e40d542a9847a0aa245dc069117528962c28a2493ff18ec4ff48bb8c6622ea4a3cc61128d18863108d3694a70cbc5294901897224020b0c32f02c1109e31e8426800f318400349d7847a3272305c5950c1507ce19781f29193003c4644989865e26224ddc64113751876084861c935f190463b4659821e275a21cc4390cb12696031825885df285450882ef0e9d262e4ec8a62930f0bec184442b8bfe180c215845a92b300f40a180ac83a307441cc472d839a2e2a24bc991062d09de25c8a5e821708c445b40b784ee125c3f483551a1602dc07a83090c5e0c342a28958816f09dc24b87e906aa212405b824105ee09dc32184d50efa125c3f48355099e13846858849016e19541c4868106ba0d8439687ff10be0cd44bd886913021974275852d097220d44d7810b1349260632d85a319fe245a396c35d12be1ffa24bc2771315121e2708547099e12143808ac509f90bde321865f09aa145c17b8393053a1cb217bc643135a197c1c9839509f6) (q (ReplayFast.packedGroup 6 0xeb41d8803900b61e32149c39701ca3062144c5870b620e2c1c68ba916022ccc02183ad11c5048e399812304da0834508831712520c640fa41998b82170c17b4089815218dc05b892d0caa0e240448781041e0b7c14a828d04d609bc0cc81bf05fa00340c2818b015a01fc53141bf800a01e404280ad0367062453141998f020b7c496820f051a09bc13582950c6e190c26a81b303320034177846700fe02b40df80e1069a0d7432f85c903d618543c6856b076506fe4ea834c83671e0416f820f051a09bc1358295000a01e404282890159022631b80a909c21e3c05b892d09aa19541c4858711d206fc0d982fd001a032c0c2818b04fe0b4c1d683b10f1a11b4044829104de10f45314089801a022403f80ad04d60d2c1bc8786811311b432186370112298c41d80af0b4232b41ae8799135a31442758ad3095a14aa0d9c1bf0b0e090431b892d09aa0e240a58005042a0fe4149829504de0d1c15c82d303660624531846708320854120814b062e0d0c194821d04a2010c0278039077e1e321fcc215000a00b403c8085062e0d0c47e80ad036a06244c542fd8e66003c106870705a624a40d981b5197106fe31b858711d213843c784d505fa119c20f8199019606fc13f83ad087909fe2678b2b0a962f2c2a341bf829624b43c782fd083e0664065800d0c6e1354233858711d2090432184e100fe09fc07080d9079226b432f823309d617241cb879907621e342c9861505a606fc1bd878687932b5c2c388e906c20d7c1c68153079232f213fc00d07120d3413f831707f20fc41a1441f8c6e13542338241125a0e240a58005042a021414a82d307f2106601a843c87f30c5c483834285fb325417bc63705df298c1a6835d135a13ac26342899162298a0ccc8f70e6502a631b80b7125a135411e80a90b6217042e1819905fa060c0be817f0016108c55a82d313220a2414582ef0f4e038423980c900ce336c38e42898306108c17b41998482170c2e085b1047a24b431b83890296190c26784e105fa060c0bf800b08460eac2c388e907f2197c2e48199034603841198cd90e72255c38e4199851206643c88b3c87f305f42e085c30306108c169817f001605dc2d8863709aa145c52f8361071a1aa43c880d719e2151c3d3848508e6222a06bcabd0c5a18ac29a8533165613f407280d685fb067c1418350815308f431b80b7125a0bf4054818302fa05fc15489910e422fa416f828d110a09bc21187a68153190c11e863709aa02a446f865f0b92231c1fc80e103390fe639082df03d61c741f4c5850767194466c42fd847a24b417e835d06c20d7c1c683b301c206740be817f05521d3c503819d02fe05f4177834a876718dc4b78643157a090411e892d09aa2b5c0a9815912c604a40218a15076605f415483ab0e3a11b41e4873b197a12b423d888f07f90f262c3868f0ca22b8a1d9ca15047a02a41a783ab0e9e1c74194846d007e28c41d4859307fd0bf6321892d0c6e13540a589ad0cbe13ac2e483b304660bf465583c9020e2cfa1e4c0a9047a120c39c8cad079202a4120819f06a201ec11e83ab04d61dcc11c856885fb18dc321865f0b9208f426a8483030605f40bf82a90e7232b417e83c98846159c4e5859307910bf60be82a902fe060c31b86430cbe17244d684eb04820b4c17e819905221e9c23980c90c2a14ac1fc8070876718dc32184e10b0e03cc072865f157a12141cbc4cf12362cac3878a770a950bf611e817f02fa0aa41698413083e0bbc14882f780f61dcc54842ef93561e9a154c0050102085467c427786ba3322119c6370c86197c4d68c510baa18dc3218abd15ae138449241e194620d2a0b8c23d0f79058611e8738809b030c0f087af02c21e4c3ba8389009a2e24495404d8c8607840b0804d038e145c119817084a7150c48f41718c6e05c20f0c0c30c6e071c3ba81610f2620e402685170712190c16387c917121f840878163847a26cc4fc416181861dd402681c702c620e40b087e106ae0e54608819115c105861ab87c90466215c3d7833b04a61fdc0b081e084a70cec2cc844883c321441ab823310ae190c41c86370ca616c42df85b709a61c544d684fb03c108ce31b8a2c83d711b42cc861483c318dc32f85c910a21ebc10787f7107220b41ec81e110aa31444d78699043a02bc00341e18c162f5a0b1c0c31072013436f864306ae194c60d8395164e134c2df81c11151057611e81ea81870134061815d0ed2071c27281e10c6e02dc1aa82330b0a094c13b81630f4109de1aa8276846707841aa8637016e145c4d684eb055208cc12982ef04ef0ecc0348599067609dc46e8782855318dc1aa853305520bbc17b84b90b3201a44578c9b079a0eb42ab88cf043a07dc12f825d06760b7c3dd42f78fb60cec4f442ef941a1ea2154c65112e9078628b86430c6e23d44d6865f03c20e4a0aec15d0ed1094e3c687db0f86043c11e89b316461c72119c6370c86197c27089ad0762246c26786370cbe297c11988f514be13e427d8693166a1c343638a47072d0576272878702ba1ef417e87d4846713f4049870c83c30a740d540c389ca01340e385170186057431b8a5f0c860d540b8c65f07260e5414e80b9157e0b2c36e81e082bb161c1aa82c081871394119804d038e145c06187dd0766094a061c4e50466071c197817102ba) (ReplayFast.packedGroup 6 0x6b41e787db049622843c2807d00b60d14477424b815e0a6c125428993b217ba13ac27506aa01dc3ea427f8b7215fc2ff427584fe09d2141c4d70fc909fe03b835d0faa1fcc07a830905f20bec26784e109ca1e1c49f866500460eb432b88810ffe1ef42d08677139630b4548427589ae1fea139c83d1151092e3ee80d284930cb4392820f162a0c5a119c443170a20f2113c6770ce219bc285896c83d713842678ba3174a2c5c454405b85ae016a03bc07706ba07ac56a884083d700944268443088a06fc41e840b0812101c04b80950122141c33a8b0b03d613943c741eb8ea20d341a5817d055e02b4508807b165e068a0dfc63b1709051626288aa80ef135c03b40f381c22d441898a4c81cb170c154407780ee0d5c1ae8025069603cc1ae807706960d341ab838d071600940a580e50f061e1c3cb826f04d6281c0a28795186223bc230832d14621e044b781bf148619bc49081f109d606dc33b8a6301962bc4056879b084a06b4057858d12762b4413f41bf8b9208ca0a2c50711f6290c33b85c90bde1e6c56182270f0103961a5834d06ae332450a817d01ca1f343ac87fb142209bc13580ad162a1d54500807b042a0c5c19687b314ba2c04021804f00720efc41840e5942a0d2c1a68357004a0e240a58071142209ac0cc8a070ee601ec054848d186206fc47740a981ca02a428380d78b92290a038c34b069a1ef4038848d18621184155814480e31ef4664834b069a0e243e580710a0e0abc521407786ba009403b81cd069603cc1ae802500ee07341a5834d071e075c0e2814b12760a5c15280d7091a30c40f58a930f0e23bc230832d14621e041198a430cde13ac33b8af10f3605340a7858d14b508ce2f1879b044f16345e441f19486248445541eb942a05145088199140e1dcc477807b037f0c4c0d1419996a20ad20a2c34d02fa28543de8a07197202b40cc871e81af07340ed80250696075c1c4814b01522a4c3c187870f2a09bc28388fb148619dc3cd85ef099e2e8c2708ac30e021e0438c858d1766013c21540a986960d346648a1502fa01c4508826f0152281c3b9807b01ae2c540d140d7999228541a6817d14220d2c13780a9140e1dcc03d80e511f6035c33b8bc911450396534873a81af141c47d8a430cee17bc561851d0b1a0fbc06b40a98ff605145a8895a80e305f43e680a90f961ef42fb8507140e19d405680e50b5a26e41908a6700120cb4234807d05e214ac06484ad00e1066608c8cc481e71f4c3ce8a1104de332450a8c910e56021c53440e58b5a2d8a047c08f054a18042ff83e308b5020e27f872909c21c0203bc4e500ee0a6c1cc407780ee2b7c03b802501062b5c49d408380ee020a05bc96b0731020e1cc8159099e02d4041407786ba01dc04681ad01e603941cc815709c2066426780e1090a02dc06b419989c2133c0cc8485165616e42bf85468333090416586d918361c02054c7d30f9a1f443e5867711f5020e43d84e1174901de01284cf1836138438086ed06c90096012863700ee0e540e283930172022c321891f0cbe133c270829d0b4622a203bc4e50106075c1b0835f004a13842678637011601da041c6370152022c04180e101ea048e3c28add0f7502a631b808b06be0d8401280a903ae034e26784e100ed02a627286370116034c120835f06c20d740128a5f073202a415c887b01c202bc48f85b102461e0c3de8a15065a125a091c20f062e0a34196834d04d61e1c3a48ce081a718dc3218abd01a5035e3c0879f199227640d180871569034e272802509c2133c069835f06c201da069c0af16321d0c3c087a30ee61e7a05bc24904961c6a054c6370106022e3218abc81070094270839902b202d41af8361099e01de60d88a8804b0d5c012405b80ce0322017c22703e900960128783004a18dc05b802f02fe05f40bb892d00ee038408c805b0e3e003c041879f13221ef4044c32d1515020e31b805b0c86020c32f82330b921f3c59087bc810718dc3218abd071a0f240a9847b099e034a03bc1a302fe05f40c1807700fa020c38f851f04e2022a03bca670112001403b80ad04e6022e1a583790f7902262d086370c86138455e84d50a2e19541c4871f011609d4057809f06960e1c1ae89ad0cbe13ac2e488870b5e18342d88b1f0f9e14cc2b78c5113e6121a017c025005e2c442e3843b033d00be496802f02320672017c0250c6e02dc017879f0c8624b426a819d01c2041c38f800f069a0d7432f85c900b607ac04482d680b70fa43e1402f925a0e240a5824100b604640cd8119000a00bc03b831706860d3448483f080b724b40ce81070e3e016c0cf819d125a041c38f8cdd001e18dc1a6835d135a13ac60f80a900fa131c53340a9815a02261bd87bc80b707c41a840258c6e02dc054808900b61e042e085c314c606640c4814b0712120c32a892d0316048c00282d3042a18dc26a8025051609ac0568473104100962e085c314c6062400282d30b620a0c01281bf06960ac4117825d0f3216644ba878c80b717042e18a63033206240a5838909061954496818b0246001416982150c6e135412083f9051609ac1a380ad08e6016c01380c881a718dc2c388e90c86138426a851714be0d841e480d701a5016e05786370b0e23a4120892d042a16c4267864309c21e3c1c4814b062e0d0c144865f0526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8842ac4347858a09421a1c5e318c50c660258bcc83d71f1c0f58671036e0d32189c34b04ea19ba105c20b047a1d9216ac6430c6e26b432f8393123e17ec16a42fd89e612520d4c1a919f50bde1b48a1285af332441d42bf89b61c3a15ac4d307260e540e08ba4855f1d4c663429184de0b4414842ab8afe3392154c32113621f7a13fc5b9049332dc32941f18cba198c14d8b7c83df046c084874483af08a446441c58c860d5c4da84d313de194a0dcc5650ad2178c2cf419983de0c820a8c63b079e15ec2ab414f86560c820a6c1a91295051e216854681e7111c66885da80ef084403b4083846217aa038c70f0c8e2f1202dc4a716ad0096012805b010601c43f583891339034e1028bf480e3016c041802500e20d5c3ce40a9865a246203ec119020e1caa038c02500b61f4c11e88c70e5604644eb405b81060e24038844f01060d5c3c2807d0152016c04183570f060df41a680d30f022b1c3c7814b0a2e03cc3cd8a650b1a0b0c0e2814702a2094457d8bc70b721a9415185fe828f020c1ab837d01a61e0402d879b14ca1634161814f158e1e3c52d894d028e16e42e6860509c2133c4534147838a0b0c4be8bb681e70df4508867711f619bc2f188a481a70df41968ac311de0c843cc80dd043a18e42b78533145607c2054c4d70f2d01f604183570f0d01c6241863500e202a41be8a0719920534069877313b2242426b838914ba280403e868519fa219433785b91505034e1be818f0492076c1be8a15031e0cb44cb872501e60c5a054c0710152034c0cc837f070208f40c783890296051c59e821509ae08f44f28754833308f40c783890296285426b8b150eaa085459e40d3815201c4069820f047a063c0a384d707020dfc3ac81b8828f135c58a40d389ae0d2c137826b069a05f46648a15047a063c3ac8b150eaa2804056808100b210dc06940a9829a01c6038823d118e066447e837d140e1e440d1808312120df428b818f004a0e240a5831301e623bc1c88147091a02a20ccc8c7047a063c0cc40718a2e00940a580710f7906e605682dd0b11053626b87cc80e30df4038410b85ae0b7c0068005001e1c7a069c23d142a0d2c1a6841304d605f43608a2080b30164108803881070094041884d01a60aa443640d3890618d4041802501a61ee408587d301c2083c18b832d1001042e012808301a61ee4426831910d617dc17b879d0556219c15787d3038a083c5f484cf1836042c4308347106e2a945f6841081a70094041884d00b60bf2041c1b90686034c31d82ab004a0d2415781c504fe133c60d810b029a020c578410b88f22b344b4870f0e021c1439483d309fe06fa069c2ab057e06e402d82b510820abc18c81c503ae218c06985e307260aec08587b2856b0d0c0dc86770c7611e40a582af04fe133c60d82b515e206fc0a68acd12d20c6453d870e844f295c11342b5890613ac15a4343837220f41a182a910bd0d0e0dc883d06322174155885b0eae0afc2fb8677044e0d1c5ee809f105e1c2c16987ca857f0d0c15f436585320e4a1a1c1b913ce016c15781c503ae09fc1c9874901a60aa418c829705761ffc3fe87a30cee178c5ee859510fd07ae05687c7188906e649681b903d60aac1a141eb83721234283834906ca2a944d48387126e16e43128547076207aa1c3c849068e20d21b2c869108a0aa21a4c05b0ade0abc0e28393099e0d242dc84e1161a2e921a4c849063106e624685f703720aac420831910c628641a3c2ab00b60ec42c284cf09c20e5460d81d70e1e1a24382871707aa117c1f3431980b618e4299856f055e07140eb83931802034a0dcc1b90cee2a8a0dcc2ab03720c641a1c8410552219218cc50703720d0c55289a906320bdc4784343837221c43ff83198b722c3415442fd855e07140eb80d305760e4a0dcc2bf151e06e215fc2ab0ff506e633b8bdf11f60afc2f385070cee0f6c252803d0372221c05642278fbe089a17bc1cd055d0bc603383fe8553016c15442bf8cee286a0f5c05b072a07141c98829106a0afc0f542ef8d2a2bdc43d40d781ae155215bc37d06410ad657784bd0a590aa61ca8393038a0aa2157c05b07290aae02d8888855313842678ba4852713141a64283868a0c8a0a7c14f029a296a13ac5ad055e17ba03bc079051d016e012805b06ba01dc3f5802509ae219c07a8389133a21344fb84cf09c2139417c82fb0f3a24fc3328023075a195c440886d0fa616844e58cc91921016e02d827505260a0a03ec07d08d61d6411e82e5056e170c50a894f19121d52149c4d70eb221041aa80f509060c2431484e109ca1e5c49f86650ca607dc01185b10cae1f343558348850701dc141805b80b60d5407a83090c5224fc33285450ca509fe2228232849706c40d2408f83522b7a02dc27500ee0d7402d874706ae274441187850ee6276411e807b142a3324536873d08d22b7401a8027087a09f4064405b80ee1f7428b802500b61fa412584cf1746138438087190e5209fc0f58ba509fe0e64578814d1172023c326893684ff06b40d88af0849701dc02d87e904ea0d743f185070cea172413f80770e8e0d7415c8d010f7613943c2877313b208f46648a1500f629b439e84691041016e03b874704ea0d741c4814b0cee089c61688fb0ce219bc04e84730fc613ac2f185e1037e2bc43f38a6d0252) (ReplayFast.packedGroup 6 0x1fb402dcaf50f0d006e0128741003618cc39e401b800a0d5405080250e820ea41d582270e56006c245871f0242191c2658653126e1d542d8801700b612cc33b873b0e3a273c1e7821f0abe19b416985230c2d04861aa83e90832306c37b82bf000a0d540128741044e006c60d83a909161cac37b83ab0eaa016c259873b0e3a092c2c28711075e16fc5e1401b82961bdc070801b02421d52113c005004a1d0437b86430c661cf46858355126e15642d880170e3e1ccc3a786ab175a1eb2090c73f004a1d0439582270c660482113c73f004a1d04002811d0e7a0d540708a990c521d3c2448227126e005a178c59908e20bc223dc42b08f50d0e2a885f484eb154413a4135868604d2189c551062506e60dc81348bdf24cc09a45eb8aa22a52041c083026917a656481348bcb2ae409a45e3958604d22efc97b0269133626681348b9b154458e447788ee04d22e3cc2b026916be2a88b6e8b5b2f5c09a459d976a04d22cdc8d70269165e51b81348b2b2a3c09a4593968a04d22c4c8b70269160664181348ae732b409a45699a3a04d22b3c98d026915965f681348ac72fac09a456191b204d22afcbdd0269152e58f8134845f08bc09a44ff93be04d223dc89f026911a64d08134846f08dc09a422b845604d211ac23502690f5e1eb813488bf179409a44498bd204d221dc5df026908c611881348857165409a44238b2e04d220fc5510b390fe62c9813487bb15443a643db8aa217ba11fc551047d0e462b48134870f158c09a436b8ac204d2163c56502690ad62af813485131544438421f8bc604d20f0c55107b905b62a8859a82c315441ed40a590e604d2051c0250906013204dc24d016a093a020c6710c1219d201fc1d9108d00f652280230a8d003e0788b64801b03840b640058e92010401f803d08c21d7c194835d0c6e108c01e803f08c21d7c007800d000a0ca41b387450c6e0d7419287510c86026c0a5803b16b60cd428b8747070e1d0c64782c6813700f401f84610ebe003c006800506520d9c3a286430eae18dc1ae8041043e197c2e480a30e66026c2b4875a81470d5c0b0409b807a00fc230875f06520d74321800f001a00141b387450c6e197c2ea866109f223cc0128751031e026c57e891e8137026c05280a3001e0034002803d007e0ca41b38745004a22b4319838682c3003c4bb821e826b1ff409a881108761d6c3fa87ce826b1f3c21d813502c208f44d9836a826b1f3c3cc81e10fce0e24393843b0892218c3ad8289026a0d7421584b507f21f1c2348a50826b10ac21d844910c607843ad84b514220ad439c8105026a0d2c1a6826b01ba107c056816d00c61ed215ac1150ae50a263cc838908761124431875b056a0e4422f842b096a0a2434087fd11fa27641a689db03122a7c05642898892218c22f86770ffa23f41448a4288bf0d7422f837d0ff9117e0f087e707121c9c1fc4391856a07843f383890e4e0e441ae866907f10e461498390856b1e6421d844910c610ac25a853108f61e64215843b0892218c25a82b510d207843f383890e4e1d6c239845f0892218c3ad8391103e13144f580ac8723276c41d826f072111ee3cc842b0876112443184b50a59117e1ae87c707f30b5443542b583c21f9c3cc83890e4e10ec2248863108a1ff45d184e709a61c3c15a816506ba1ed41a6882b028a14b2125c0ef01422284184872d053618bc12583f8887707843f384ff08be1dec21d862906120384077847b0f3110ee0f087e709fe117c3bd88450a961f3c21d87990ab303bc2db85bf07d20c2418682f9040a134c440454b83c21f9c27f845f0ca5151628b8684895312a4250451f80c62d0a23dc47b0f9d084e2658ba3123e084a286c0fb0cca008c18644ff90aa078449787e689fb034c38741f1974207c42ff44978962271a240c3a707420b843a94161820204340b0447b847a06741408a80841b0e8410683a68893135c42a87cf09be11220d6c0a10901006e18482f9061a076c0a98159072a0e640d680b5003624421b5cb230e71084e2ee872f09b61c020f0c1e10ff908361b582d883c308341b3847b065624f40f0849704520c8c6188137042607ca24bc20d0656321223dc49703c3083423d81e1029d125e106832b08f61d6c504884b073911ee1b3820c884728d4252420d902218cc42a80250ef60834272847b0f310836408863310aa00943bd832f0f6a125c2118799021e083226ac6330099030e01280c2841b083418b44bd82060c5a24bc32f002204dc54683228427084c39c420d841a1f3a243c335045226945a1447b92161f3a106c215041a1ce222fc3590f9e11263cc843b847a0a0417a87388847108c215c4e510a9108e319841f871221143ad87e71a121c9c3fe87cf18220c343cc80e10f5910660698cba8823190c63a80d317790fe607781cd016e1a1a1fbc5b90b02151a0f7c9f103de1a9a1f4c0e3130d0f8e2068d2c843308642bb41ef8402161c3df823d07d21dac1f8880b03de0f8a1f8c0f507df24fc3288a1c87d31efc10cc23d04320f8e11e81a3033a02040bf874487a7130c31843c980d212ac1fb43bf8142127449a850d007504e609c84a2876711fc23e8b5918e62b2a0e8cba309a6139c4548ba503a10e5e1e083bd15650e460a2834e870f1d2c1aa874686d3028431d87e2848b18fc12243498ba2)) (q (ReplayFast.packedGroup 6 0x111422186848eab11b430d474b8a0e09ca393c807004a1dc238dc6370cb910ce20184010866002a38bc4b90a6107c658681f08c9716e43a5463d8c7a192a37bc443197918fe3208bd8869315e41a442fd8c7e0bf2341c33d149519fe258871a8a2f145c33f452b8a2e1a0a23ac51708e9144e28b85128a23145c288403b8a5600ea297c52f007514b6296803a8a5314a401d45318a6200ea280c5010075129e253803a895f12bc01d44ad895a00ea25cc4b90075148e291803a88e711cc01d446f88de00ea236c46d00751426284803a8a4f149c01d450b8a1600ea282c5050075140e281803a8a0f141c01d446788ce00ea33bc67700751496292803a8cfb19f401d44b5896a00ea33dc67b007512ce259803a8b2b0054009800b0ded11a62bf85fc837f0f5c1634191837e20f2006c00d0b1616e4586400d832200ec00687ab07be159c424842b0e2e21342ca846883230284045858503220eb4221844107cd064622384410b0a064442485b90bf90646426800d0f5606442b3821f088a110c050862f091e1fcc41e8231137a020a0c8cacf0ace00343d5842b109a1ca441c83df03221e3c2fa880715aa1dc4393846987b211a2394c44308821bb62c28a26801b110c22085910d521dc41f683e7008600341d88838801b02841d6844508861c5c4268729007612d4376848f092a18bc0948201001a0c2a394c443088a0284393883d091e18ac317820115d91c9e25584df091604443c747178142022a376c83d0a0e128409f87f28d5316445894685891e18ac17a41918326064418445678a6602842b782f4889b0b7c3e242f58886111c2a9405580aa05320e3c99d033503960478c40807700ec3d980e50c661f940e387cd108209f43cb828105e90ce62fd8674838f00ec07087b3038e0ce2166c0b90db62c0c166409382ae2b04049808d029a0e54166441b8982197219cc7e504020c3407287cd06b21bb216bc36707450b46100844d119d09f61008c10838f18cc072419b8b72080412440e590a6066c40780250ef2039443387cd09ca1aa43cb419b90a6106c07288670f9a0db45088a150eaa02040e3826504d6066c5a080ad02fa22f20cdc7cd01ca219c1b68a11142a1d5404081c704ca09ac137827d03350996168828a838f039443387cd06da284450a87550f9a00cc591419b8f9a02040d1819f004e05f40c180ad142e2802072c85319c6066c072886510a6297c407832b0ff5066e42980e510ca195433f87cd14be001440740e5833609943cb885305ae203c0a581c710ce0ce43f2810f0f9a08f4072838106fe27945c0433980761ecc1aa82c10076297216bc19b04ca1ca43e682e306721c9c1ce40e58f9a08f450a834d199227643aa817d01ca28020cdc8530ef200943e68265101e0b8c3cb8853047a24bc3f28b150336068c3e6823d010201ec3aa848905ad066e3e6823d0b86021c4a7819b042a05fc3aa43a5843e159a189c2dd059e02b201dc03b101e1f3416d8313073a0cc43fd43138076203c1b387fa85eb1f3411e89b30ea901de1be831280770e943f280a107120bd43bc803b0e2e1f3434287fb066a0df44778a4f056e31fc359823102762d0c6318755101201da1d2c2f50ef20e943e6471785ea1de43e687170fca0e96319890b07491d4e19a86b28e2f0bd43bc8717066a1fea38bc0a107120bd43bc803b0f9a0b7c38b85ab10621fec1be82b712ce1aac10e89af10b51c5e050838905ea1de401d87cd041208443aa87fb0d6704dc47745ab8b3230da17ac7cd004a214c38b85ab04220bd22d5c02510a61c5c3e686b310ca0b7c5f485ab05eb1f3411e82f50ea916ae3e680810236288414585ab195e2802359c02510a61d4c1ef86b30eaf15fc2dc802506aa09fc329820503fa18942a383e9085a30323a9c02510a6210441886330fca0d5413f83e9174624dc0fe86250c8e31cc1fb47178f2e1c5c3f288410ea303bc1ab83090c521564329474d998a02b23a5c57f0ca618942a3854909ce206c01184e5134d1d2619a80830b3a01a41ec474784620cc44d8836f0bbd1d0e15285da8e730874163472d843e19ba394c7e5125e214a393c797091201ec11e81a3033e2c545548a59158909ee168862304f6249a38dc3d702711c6610f866c8e2f0094623470b80c605ca1e4c3c902c2304a376c797047a296236fc37d12bd1b7610f842b0cde2dc42fd46d9846202941928043152d1b1e244834c8d870ccc1d083a705da0dba360c13b063d1aae19a85de8d5308f455489ab033a17ec0be834b04d602b234ac6c50bd704ec05640eb81d603ec595407784ea17ac03b427186ce0e82017c271005d1a3e17389c480230044136823d11650afe1ac82bf0f3512066188b06855f33141574005800a1202106c00504190a46002829083d700140f542af800a0aba1cbc005072d0aa600282a88d0f00144cc4089800a0222334c005150d04f6002813c8b3b00142ce4665800a212a32bc005107d0dc600283708c6b00144014623800a20921d4c00507511076002841c8c17001446642d1800a0b42209c0050825182600287f486df00141b74601800a1f7a2fdc0050f8d17d6002875c8abf00143e042d3800a0b4a16cc00505b115460028772891300143a940ad800a02b2238c017057f08f43e8424b89be1e6a113c5b910ad05c60b887868243) (ReplayFast.packedGroup 6 0x99611e86b5082e1084413872b04de0204132829100660aba35ac27b13ae1ad46488183033e01ec36346b5847a021c0cf817f02fa1cac01986b5004e0a541358435019202b21a3c20314dd012602483468d2f11b438b45598d2e156440a46978f5a1a5c10081fd040a1ee43d985850afe15bc41b886d0e8e20023d9c3590ca618a431286450c8e0c242a384e501ce10b430f8c0c8ab315643d6c6110f5716fc2db835909a62fec27e455986b21a5c0fe87ab106e192c2ac886c8f570d642c286530c52189432286470612151c073861e8ab308043dc83530f561dfc07783090c52156432947ab8fa60b7c2cc806910020cd413181f70c211a5e1ac824880fb266c3e987ab0efe009440a84e50f3a267c11e807c8bf315fc2dc8c1889c719f45a940f3879e14cc1d889bb138226bc2a98975122a0f9c0d782a3123617e407944d18b3211b420240e98b0a0ec42a38cd90a9e2ccc29b801f01d21a5c26884e308151eae3e9863310b2242c272879c8f4f0a8c079479980460084186479793ae1f4a3b8c10d02021caa335cb89033515ee2bd8b748ccf13ac2288528898b11cc30c44158a061c6215ac4f30c7901ce03987c8832f0f6415a4177841e0cb4118842b05be096a04bc41508421712039c07310161fdc195800480e7025c42c8073044e247c1ab831080e7025c42c804d00e61ebc18881638ee22ca2039c20f05be058c3c98357039a1314594829506ba01cc1a687f702ee02a40708196898b16c41ab891e842b11cc2974097812e19c40dbc37d0fed025e04b84eb036e237c42c81f38c6e26b20dbc09709d621640db86430c6e31220dbc1b7098a07cc27582151016216433380a90fed199e31b87af135a1dc4188c1630f25085631183a283e7036c0f940978f2e19ac1a68a110cce025c10a874101ba0c4204bc34d098a06dc04b81f382c6063204bc34d098a06dc1a5826f0fde09ac056807f012e215c3cc880b01b605fc3c983570fee02a40f987af169e1dd204bc77b012d0c463fb831106451e6631189e08f2f318c3fb479182c61f223c7c7c902c61f823c5c46d08051dee2e185c10fdd1d562cc87548ef3141c338477380ce0972068c0a101a614fc17d863101a20c220b1c23d1672058a3b8c357183607123afc13f066605cc032836f12cd1d76262851287f30f5c5f283f90ef51d6e1dd87518dfa0e9237dc67705720b4c1c9850b169502ce37d83ba80e302cc0f1400d801a01c227ec00d09f909f6006827c859b0034166474b801a1d42325c00d0c9503ae00680ea8ab300342ac42ef801a0bba109c00d042510460068410876700341d94673801a19ca1f1c00d07c51ca60068ab6835300340d441d1801a07420e2c00d03891c9e00688808e2b00345d44711801a2612387c00d160506ae00681aa8e03003443d46ed801a32f235fc00d16f91ab60068c8e8d4b003459546a3801a1afa34cc00d12711a4e0068c38859300341644689801a32d2342c00d18e9187e0068c728c23003460845a9801a2dfa2cbc00d178916560068bba8acf003435644ad801a29fa0f1c00d03c511a60068a9a889b00344544447801a1c42222c00d1575103e006840e888700343444441801a1a4a21bc00d0e01102e00687148813003434c4407801a1a9204cc00d01310f1600686a2874b003438742f5801a1e2a16cc00d103509ce006898e8467119c29840a7814e29820c8c46f07f9025e1698294812b0244087808b020e046411e87448123043c04580250232041c11e873e81171d9401287be801b0bd43b9800d1072110c220808b0dda20a2045c08b001a025441c408b8116024422382331051024604b82d9001a20e430f863701222134414821f0b0a0ec44d18546812f003441c8443088215ac1fc8a271051022e2218441075a022c04b856b07f22cb204bc2d9001a20e404b83c5184e0e941398619032212e43b88025100e0b8c3e24191801a20e4222844308060f5c0c84273843e16a413943a585b218442cb843b04e721342ca8643168e14041eb84ad0939025e16c800d107210dc308821f109a190c5a38729105212b4298409589ae11b2048c3f9081610242038097012a024431b863b109a0e941394233811611b41fc800d1072111411983d7095a0fea16cc44d01160b643b9444d888e20a4006883909ae18e42058091012e025420384090c7609cc1eb87f30c6e21340068839095a1d2c33d849f0e4d111e006872910710b6633b875c8117003426b8838801b0034050875e801b1dcc00683ad0c661f7404587ab0b0e2ec432883ca8117159c222844718ca21342f787f2801b1de400682d90ee100362348849011621340068ad5100e137c2fa878e85b3003426f8c2f0f1d0036006875b109a19dc3b9400d8d0a1d2c31987dd001a159c2348829109211b416c87ab089a13fc3ae42d9801a20a423685670e960804045884d0a1613fc2cb82d905a616c42bb82488ef711b4259850107ae15941cb83fa8e97102c2048407012e025404886370c761d2c42642f58ade14cc31c82f48d0b1dcc342877908da14a23bcc829001a1d7a342c7730886110425384b5096620f43b8882907b218ec2c2868501160fb4426804f0fe6020c3d546858b0a1a123b9c84908d3111c22085b908d11d7e31987dc8ebb022c426475b888a111c321871a8eb30f5c5f246858c82))) (q (q (ReplayFast.packedGroup 6 0xcd426e84af027e037c63e81b511de1d7203ec07d027e057419a895f11de31fc192837b06ba205411880ad0792018c405849702d6058440280e10c42264a03ec13f066a052c0608633009a23bc03e40c1866a04fc46a814b12be23bc63f832506f602b411883c901f20d5406040f986a601343f540c18f0a1964653403198b200c201ac473019100c607c83350d661f2c06080f9066a147c34383a90062096451983130c021b02018c7cb01f2147c01880c1006a0cd40e98231028a1e5423e817518ba0fd40b641458f9603e428f80310462063c052c37d06960d340a282748063030401883ad066a0b7c052856f0a6627b42a340c181f20cd4154828910be10ac2cc87cb05d6030412a821104ae1cea060c0f905d60cd406087e316860e6c359873a8737044c1ff40c181f219540ae880d066a0b3c060851f0e761e540e9884f0102016423e42eb84120baa144c7cb051208c407c833504ae147c5a18c6f1466075c39d42898bee0aa40b6806901f20cd41cd8b43013a075c14487530e760ffe03c805885130a244278ce8873717dc154816d00d21f6407c84b907fa11bc5a142a981f219540ae880d066a0aa45a1809d00c60e6c3e581d705ba3174131873b041e14921cdc0f91686018c19a839a855303e45a182a910be01a40ae880d066a0ffc1cdc231073609821ffc0af00d20f7c0f085330ada10041ff85af096e12e422880c7087e2144131821d03ee15542ab85d107a21c0c384844508121a8c2788520855303e419a8b4305520bc4293c1e10461149616787e288fb0cd434a439b85ba1f2a07cc0f90f2a057440688610296013430e87cb047a0a0439d40f982ba203443080f90736137c25a439b82ba203443080f91056218407c833518b21cec144805d02e903e6061885081830cd41cd8655059e059c2b7833501f2149406088ee81f30d4c18480e101f2214426f847c8a4b147c31c83350c5a224c5a1837d056e1c9410e873b0aaa0df419a85c90cea318c29281d50d2619dc2e8800c8a4b0d4c1cc82b909be14942938175005a208223ec51f096a301a060c24106a604a423e80c1066a006439d8229056d11f631c83cf092618bc23f830901ee1992060c639048203041a9847d10c20f3c5fd871d0e561d2c09484930cca18bc07b83088e970cd446a471d86a62fec1e78639066a090400c805d0cca04a40b580e1061218b417c831a8ccb18e45988b7909260a8c2ba862f17a911f619a83c9027e216446a84d90e5612bc61440c1866a1e740608861027e2354362872a863715ec0a882e7854615d2060c3cf0f3a0cd43e98a4f0e561dc402e8211010200e40e980c1075a02b418983e708a22082167c167066a04dc18d8b43059e0b9c06f431b82ce018c09b83350ea605ac167c0e1020a040442c879d06a6300a0b3c16710560b3a173c18511d602b2167c15d100a052c3a9804d106d074e16781d284eb09d4521416782ce20dc1738335063608a438e8b4302da31743e1431b82ce20dc19a82b682cf057440282e7106a0cd452f882d079220bc18d871d00ba04540b581750252059c25a42e785ce0c6c38e42eb890e0bac5a1431b949e1f0a173c2e702ba201433287db0ade0c6c41b87c305be342c2b085b114421e3218dc15d100a0d5419a805d0f860b7c12c822d0c7215bc36f882f043a14cc2aa85c9063620b44778115105e17243e180190a6604a409d80ad00f200e41d68bf90a8e246c0fe8a4309d6124423f847d05e90c6e18d8129063a28a448b439b827e23ba173c39b05cd199643a8665066a1d2c089871d0452251a3a5c335062d19960ae88050296018c5a184d5106d0b9e173871c8caf11cc0b6451d96621e9c5bc4515896a05d21cdc2090f850b9e10887c28513041408a873a849701a425c817282bb057432b42458cca0e7211dc5eb02dd059e279824482bb0574173839b0abd057619a8a04801b0d54144800d0c52190c3e8830910da1ffc070837d0476092a006c355051210bc41a800d0f6e057442b86850ca61f4437e84db0ffe145428e854302ce32ec3be451d81a22fe228ac799077510be2c284db0ca616dc35880d10b2d0036120828906aa0bfc68a851d049210bc2db83070f32224c00644718fa208f43a5428985121e6c23885150fa111c6144879b02ba215c08d810908e11d2e28a811b14490a26144874b0ef90a26144815d10ae26a43e885610f36044428a428982ba215c1aa8289022230bc1d6851d0f8e0cd43ff451d8f6e14741e542898ffe1e6c0ae88570fa20a240b385618c2208140fe87aa85131e6c13e87b682cf15ac1448069066a158460a82110412005a0aeca5510da1ffc3e880250efa057447787e502ce1454272879a82bb1ffc3e880250efa04dc272815d0f351f963ff87d114aa21b4012877d09ca1e6c3ef823d0aa2322c00b47ab8f561eca11dc23d04751f7e0808a1506fe0e044f241bf845606fa3eec47309111f3e25987cd88da14c23e3c4b913f91f160a584d484f71e6c13d87d08417082c3b041ef83de1e223e0c6330ee91ed631987928e8f168c2ec46d7878a1b5a38bc069096e05d22f6c5c90bd91b1e27983b8873f19f41cf46b58cfa195a038c15300e205520c0c7d503021e1a358c2490b6e0c1c5fc8b8300190abe198823119090a461ac81338fa609943ce40ff819a04cc35c86b101fd) (ReplayFast.packedGroup 6 0x222416a846d0fa604ee33b84fe81371b6c00387650f7e1c3c1cc839505960d7405a809a81af02841aa83e908321cc460d83df0eae15bc29980df040a07f434586cd01ae15542e481130e1e176c1cc891f08220ae42d8846d0c29044e152829d0725035e11182a106c903062a985570546088a02fc3e90aea0be45ea40078f3e0cd43df80070f8601a4051805f0462108c3558cd704c1017e051879f000e1f0c0348031091a0cd40a587bf005215bc0f080c10fa6013424184b700be035c2cc87d11482173c06f81f703fa096415c8399072632a405d835f0d9e11a206fc30717f22ee417c82fb0f3207fa06bc25f080207dc44d405f80d20cd460a8031091a078410e822914821c7c3e8859900bd03063cf80310a6615bc00387c3066a00a405086b306fa0adc5a188ef0e4a0874094871f02761f2457884eb01ad028e2bb8028800f00a42bb802901421e7c0188585066a0304316862f05f20bec649868d063608c40518325000e31bc15b81f70252018c2ce87d3177212443e884f90e51030601480a10f3e00c41848307003e07dc0fe80a30a6626bc1e7857b09760b9a051c79f066a1efc11886ab000e0d740318ccd04b1026e54e8156812b18cc3dd405389f2111a014c7bb005218cc3e44041884606fa014c7bb01820f7c045832f0f7e0094241809503ee028c1208883009a161c3e980df16760c840cc83230f96087410b8687025218ec23c83b701360934127802915e2124c15d8ae909d6014c1e687d1008212e41fe40df8f7e120c012804d01bd028e3df808b012a2644051898901bf0df43e9409581160cbc18b809509ca1e0a060c7bb01161efc0da84d70f860cbc06f87cb07b2044c0fb87c30f3e1644197802509aa0c543e980ab150a339406081b90fa20c7409cc6770e59044e0bc831681bf0cbc06f8949095e044c081871f027208d20dac7c30f7e028c045832f0fa600c431d81b50b0a03ca0dac37d0bbd06463dd892f0f9105ce60e858302e6288c2a78ae3181a18b400741738b72163c60e8ae317622aac265861e809301240f1415f848617fa0adc7bb13a2066a09fc3330ec901f62cc807c827712dc45d410b85be16aa06fc32f095e1372062c0ad147606440b983cd0c1d014e27a84ed078a14d434d81c300a50306192821d049e010c0b54037866a00dc06f87bb018a030438540c581be1eec01b8063018a00c43f08479066a12e43ed80c102d603844c940c180c60cd404e81d7062604dc060873d0462317403c815f0191037e0a580c5009a042a062c33501be0454082873d018a056c09d813e82bf11bc32b415b818a00dc25a845c818b037c08a81050e7a0794018848d066a0904021806900c6056c3ed8b430b8e03143f585330ae20f3c31e84f914f2154c1f585d70baa0ebc11181458da6102a06fc037096a0cd40a280630476051402e8335045a1eec06f822d041209a40fa4145866a00dc28a410b96861faa03ec06909721e2a01bc03100fa04ec094810b0fd60514056815f006e08c416383cd05f9057e018810b0fd613cc31d807d02520cd4248862716aa19841ae815e828b00c408587eb09e618ec03e813b026e04a419a81450922189c5aa837902bf1aac15a85cf112e1f6a0a2c031091a0cd40a2806900ba0f643ed873d056a164a0a2c22d066a098418987ba82172d0c085807d006e08c40af4037806200dc03e8137091a07840a287db135e08740afc0c10f7505160318335096e017c201873d045210fa085c03700fa04ec09b8335021601a425b8b43117604fc39e410b806218ec2b5865500fa04ec094848d066a1f6c0a287e90e92042c4d783cf043a2de424a84f5168602bc031851d04b2168c607414580fa17dc0b687bb04622d0c060c13b026e0cd40318a3303ae1cf201bc07d026e0cd40608037063a1eec0a28994806f03040a5807d0fc200c402687eb0c7604a409b83350e4a1cf401b87e9122e13ac33a85c90f7628cc10e8c3b046100de060809f029601f43f08031009a1fac31d813b091a0cd43a481e10ade03cc3ed82f1006e19a20a2c0c100c601f409d8335027f075c3dd40c180fa04ec05683350296013462f87ea80fb257419a88ef037a20ac0608229066a1cf402e807c8183030419a874b01bf095c39e40c1866a030419a805d037a01f608a816a80630cd40188145096201f40b08231129103063008a330f7501f601881450956057c07c833512f2030408180e1046204fc25284eb09620d7406f807d036a06f41678913061106f63f080c30fd506d636f803082bf03e4018813f094a06f40af833511aa06d420e88ef0a2506d6018813f028a12ac0af80df066a1b140da81d50f26030c477879c836b037c01880f900fa2c120a2c0f9006204fc19a817300d2018c4a4822d04620514056415f81f200c409f8335095e252411682310e1602b41258145837a058424f40f992be00c206fc15d006203e419a813f11aa037c3a2810d0f120454405814502ba00c419a813f11aa037c6148744827305844b940df8062057406f87d701420cd44bc821d046206d42588139079a057a0dac15d006203e4082880b02021e2419a8979046205844b9814589b212ba07cc335027e23540ae80f90e8a25e450f84dd046212c40b080c081f304fc19a85a481bf0cd409f88d502ba17940ef83c909ba202c26b84ae8183)) (q (ReplayFast.packedGroup 6 0x24bc238885680f701ec00342db85b6204a171c77d05b7009442b800d0c661fa2169c7e9001a204a0aec00d02b90b3e167815d902605743ff42cf801a1fa4485800684d709ac00340fd8d6e03f2145c28b000d0846108800685971fb401887a485230a444ce42c98622001a163c2bf002d0b06448800685530b4c00342a789c6001a152c0730fc1063631a818c854321f4137c26f000d01462fe86030e521c1434e83d507ce0fb41da80b500a10a760ee876a85132bc40bc8a9c84eb0f3c12142698b86001a12fc9e3000d0776026838903ba31a412ac6330ecd07763218255009a137c265891f0ec2001c0ee825f04ea0e5212fc637071e146c33041dd89b618dc1c9839903ba146c38a85a318c9095612f838918d2095212fc0070c860134130825f0ec209a413ac35d0416256c43b42698c6e06ac33042618c8631441af82d484bf247c3d6825589aa1d9a0c4c189005e02b2125c5b90afe1154106829d0bf9090e31c88f8806f00dc3ea423b843e13142fd42378af2173c22a845908a606e411b84270cc6197411086250c4e192435f8553086e06945b442378af2173c22a845908a613cc27b85670a7229d45af8348846b005400580130755088e3bb802510a1085e11b80ac841b162c4df41a589ea06920ffc46d0cee14a20fac40b0dea0d8a0f8c4a7141507a64ec800683cb0b8c00341e38c8617f4333865c83bf07a410341d599021e120e4c4230ee5070e16d8006837f04a401f41bd82121caa05dc04b07da02ec0ab41b989de2dda0d7c1c903ba101a0ccc639079e154c15180c10aea1b4423f8099092606bc5ec4191854a23820b2c2a10445038e18280e30a92136c352415b974207c428c85fc829f19e41b6872c827f07f4323861e826f18ac1d941258c86247c2db85bf060e034429f83d30749045e2dc857f178503660e0844c803b0eec010801d02b1035e08b833b0e2d031e0ca819302a5029e17680c8813f07f4393409b8c8a191c1d24095841a135c33e40658bfe056c2fe4033874600a61ae89ad09d61f7429740078f7a00a4019800706561eec199876501ea0cc43cf82010b0e0fba019c00706ce026c01480330f86001c05387d300ca0254062839d0fa20c5404f85b901d1029e032800706e6031a049c59115b100ce019806589ae00a2019c065012a024c01983150f7500ce04a80330052120c00382ff024a036447240938126001c06287d101ae029c3e940d7800e031e33d83a0818b19f41d040a78052001c272839d0136027e15c87830bee0254003855b0332053c2f18217054e029c3a64065812a07dc014800702ba12e43af879f0f9618ec063867d0cf61f443e9858d01ae0e7415c80a700ca0bcc153831f026e280c04a803303321c7a032c4790972027c03280c5161205d206bc64306ba0dbc330865f015e13e427d84c8818f12e41d083a706de031c2984095800e0d9c04a809b18b60c5a04ac095013700a42418190812b0c5c19080950f06046438f87250b9a08d204ac4e500531f2404a802901270d9c0034029812600a2041c67d0ea900a604180290fa6026c3e8879f0b0e22fc06b8643027e1944217413f800e19f41d186c30572254c3b240d78ca2037a051c67d0f9d020e05180070b0e15bc04140a38136028c0038a45108622fa051c0290fa6190c00380a1123e0d64157879f117e035c571806b0a921974316853509820c2c223840b16aa01bc05187ca81af1e7c3e88007117e2b8c0358549166e18b429a85d90e1a0c2c39b84cb00de19f43618764813700a43e9800701421f241c485f70afe16e40b282af0f3e22fc5118bb101ae01ac31683ad0b920c2c070848b032e145c04d813f04e1065e25984a702e7167c0cb41658c86001c1c48c4f0b9e2abc0d88a390bfe17f414d815b817a0b2206bc643014228e2055c231089500a601480939086001a014c09300521f44003879f0156299c44c87830117139c04540ab8052001c21087d10f3e16341b989dd0b7209f45d8859b08921e0c216867b0cea242404d8511014730f43b24093800e210c00380290fa2024c212841706e6208c5b18321027e026e3cf88bf0b7205ca049c417000e19ec1b98779127a2f8441183330901022e1ac84d302ca2e8c1d24083855e1e7a014c7c9000e19e41b980a10e5a23442e485330bea1e0c26f86790e5a1de43e787cb0af61f0a003c029000e161c1008083011615dc06f408b8052001c2c380a30581020e0418029000e161c10083df011602ac2bb8bf88117161c100857707960c1c186879905f20bec13e86ae810700a400387bf0b0e080401280830aee0f2c58c80df060e1e64027895305f2224c15d82cd0b2a252c1ca40838f7e001c01482ff02b5001e01480070eca035c3e185850aee306c1f48083126e09fc2dc86250c8e07f430f854681071efc01480070eca022c06b87c30aee024c3e9837d01420fa420c8731183616143cf87d1022605e4230809b036a020c10f8c3f07b106d6299855518020a841c94179843a28fc11841138226176a049c0a107d2106439887230db6306c2c285610c86312c48f84110b7e13a426084c30cba33544d685d90e1e11a4299863f0732011c05a863105f2024a06bc3df000e022c3b2879f0f7e00a41aa87570fa216641f4841901ae08c404d817907262bac1ae835f02721f4a0bcc2b90536) (ReplayFast.packedGroup 6 0xaec177405180a21e240628785040215fc227811f0f0d01463c480c50f0a04e422781fd040a1e1c028811f8f0208c40fb879b0856062412d83350ec20fa40698731040a07f460d83c9026a028432182611a16176420d82f480a3028404a85b9126e306c08b86270c8e10b43938447086e1d6c1f4824b023e06bc1098455034a014209cc0c50f0a090440b40998c8618dc13083610e2a026426087350bb21972062c7b5012b24bc04a85f7018a295409c84e10b72312c26b835b099e1b9c38984411666172c55383b10bfa02f422d40c58f3a24bc0628789004a1d840c68786818b135c1b6867b0ce203144f041398afe0252020c42300d2010433f860a818b142c1724095812a120c3cd81eb0f0210ac06287890186135c3ce8677031208ec09c40c5812a1e6c062814f0f39031626b81eb0f02031419b892f0f0903163cd81eb0f020ba404a842b018a18dc32185c90cbe0d741cf40c58cfa18642398489018907ae0f581ff0f0a1e6c26b867d06e21e1a123c1e50cfa0e8a0f5c79b0f12025424180c30f3a135c1a4821f0cee1c640f5850304be298a0ffc58703fe1e6a09ac79d0cee04d20ffc241102e03d43b081f9061a12145fc41f98502113a07ac0f5127e194457341cf83121d520d2c399072a0a6c0d28406835307e417c8306812b073c04a878906aa06a43298629060e103404dc4e101a6026a0e7c7870f0a02543c480250ec21f140c6879c8353194404a87890906030c3ce80250ec21e1c0c680950f12120c061879d06fa193426784e109ae00943b0850d081a09cc0ff83350f0206a43cd867713f619c40e78246835315f42678639081a1384286827309ae009461185b50be60b0c0c883e303522bea0ffc0950f1218e4286848301861e741be80250ec20adc477896702521e5457889c108f233b42758631097219d417c81ff05660f8c2d083da831b0df43c2832f069a262418a838f11b6063204ac92f0f0a0fd404a82c50c8615bc26b82a712aa1e6a04ac0950b721e6a162c79d09ae24bc3c282c507eb0cac3c342c58cf60012123c50314c508de2b786390b9e290411b81b9044232a448282c5048e16cc2dd85a9029a11321f7c30b128a2ec2191c33106450fb614c86d687d70cc41ce43cb8b0e038c573428186b20e242fb81030241093617b80ac839f119c119852f097212bc25a84eb0f1a1e543c980c3137604d43ce413387721b5a037c24d00de076c40a81cf0265093603783cb0f720a0440a824d0fd60a44100830d01de04ca1e5c06f07962054140c1cd0f3a009442c81bd8f2e08f414081bc87971ad4400427785d20cc436c426582662052037c06f0fd60936319824c80df0a4403784df0f3a09dc132881484ef0f24037c06f049b2164012881503db1394099406f80de205433e813301de0f2a037c06f106e0e641ca85f70106038407780cf8f2e1e72041c29b12c60564047804b0e0101be24180a107be020c037848d07f215bc29983e901be08040fe82050d161c0c36683d10181020e1ef856b0b3207b43dc406f80de12cc236808301de1e74051881504ee0e52041c801061a05640fb820100861ee40c484030a4e0972037c4b308da01bc0418397080a0fac550408388da10ec2b1821d100208c43dc858704022ee412685b10ab901be259846d014217dc0f0856f0a66100c1fd8043075a0e5c46785a1040207f410283e902b21ee4037868d0d160abc0c487370db61b3404180cf017220521f5c0e109150f2e18688010402001419887b887930fa420c83b58d0a136c04d43938ede009441641b5801a1eda05cc0a10ade14cc05c4113840207f410285330ade028417d88930d161b6c39886cd019e02e61c98395180202e45f840cf8e8605942aa405f814215bc1aa8c1b0a662914467830d060e16fc3cc82f9019e224c1f185610d161cc435780df022615ec0da82430aaa1c441f0805f072a055c0a68b190ded005600a83b4878b0d542f0839b055e185c23985fb0cdd0ede2b7857f02ee01da1dac0130016074e00d873e800f074c003410b8216001a132c265000d0ece3bd8006875f1f7c003417782ee001a1cdc6fb000d0e3e43c80068023004400343138626001a1b2c4cd000d0d4e2b48006869315cc00343258b5a001a140c281000d0016002800685ef0bdc00341d783ae001a054c0a9000d016602c8006863f234c003431d9442001a11ec23d000d00ae0158006862b284400343119466001a17ecc5d000d0bce3b6800685e320ec00342ed9492001a172c623000d0b8e527800685c326dc00342df91fa001a16ec551000d01e603c8006859f0b9400340818102001a136c26d000d0a3e1478006810f021c0034085810a001a03fc07f000d0a361468006852b0a5400342af8b82001a104c209000d083e16e800683130b7c003415d85c2001a081c609000d01de17688f0801b003403b8813055e1ffa03bc2e302ba01dc3f4409785ea1eca03bc33b000e083c43c8077062e025c0818011002d01de19d820f10f20c5c081801704da0044383835105ba0622006c639059e1e6c17887e906b20034092891f0c220bec2df85b709a613f2006c2f10fd2003440982cf0f36137c436867b00ee1ffa178c2cf0f3618cc176c4e510ad0bae383800685cf243c00342db841e001a167c2cf0efa0b6c00382e70fd2267c11e893085cf)))) (q (q (q (ReplayFast.packedGroup 6 0x44c3a0805d04220964085821d02a220b2052c0830eea02dc05d804d00de17dc3fb811301de17dc02680a500dd044e19a82090452121c637831281df0cd43a089f500ba08440408007007211f410782fd10420fcc0b640bb8ade03bc3f0833b017503be026806f075e03062b08050816f020c3ba804d00de02dc3fb40bb85b612f205bc33504622d0c12b809d00c60c440eb87408107020c02f87e1016e1e441c4819100be1f84026806f00a20d5c3fb80bb169e1eba05dc34d0152178c06d80a4816f01340db806e8107017c15287e1009a01bc33b84df05910136026805f0712195415286810bee14ac0414095809e258c0ab80cd0dd9020e1c48191054a19dc03786430fc2020c2d8865306ae0b22041c7e107120644152867700de13541c481910fc21e4402881cd06ae0a9433b806f16520e643fb8095105a020c07080a902c61eba04ac38903220a9433b806f0c861f84236804d0f2201441ab865300de19443c88051039a058c59483990f5e0d7415c859905b605dc0f4861506860a32042c67700dd017e02f83550791017e02f8a99010a030202fc35518360bfc012814b071218a431682f9126e194c16985b10b7e025418680ef088e12fc26080b700de017c33b821f0736185c2338349002902de0508355061a03c4329893704c207cc32e8361016e2c642ca40b781420d54130830d01e20fa401284190b2a1cc43878747073215bc05a80df02ae02ec560409586aa18a432982f918360fa4102830308320bd425f84c1012a01bc13081f3016e11a204ac3550c52194c10085b107120bfc49b82d31836195433b8113043e1b741e2839b0c2e119c55a408586aa028460d83e9031e0bfc0128389060e003c10081b10c4a190c323806f0366111c2168547022e16142b7809505a60e6c33b8135010a0b743f841b383fa0bd20d8cc1b0ca616fc29f83d3088d06be283806e834b332402841a3834601420cec19d00a106663778362810f021c028419180ee0b4a0c6c64316a9049605081248307060c028418b8a76086a096c505113902ee1e789af0b0a0c6c0cc812d017505d62f48282827b12bc09e416b89120b020a4c17502d612640a441859a461f5a0b7c1ef0f49053e108831e827f06d449b83591181047608e805082771e940128d24827323bc037413588da04ea098c41500dd010625880690b3215941eb8041077e10ca097c53308f501960c881b100c9044624580cf8222014205cc1d917c60562048c23d00a101be0378bd100de06f426f805080df02e404887eb0522033c3bf806f036a04bc41b83e9174609fc08b813f126d04be05c80cf0efe01bc0da83df01221fac3ab855904c9033e04887eb01721ee44008335019e12e4034855900a21f1c60481d70ee1033e067883701221fac148855918060a1c02840cf81221fac0708559019d03e60ba816f00c617aa060c0ef00a102e606080b90efe01bc097886c8173030405c80f8825f02443f58389038d03e60a580910fd60e244ce80dd84022ff42c38bf918360c3418385490f320be417d85bf07c61aba060c265017302442ac87ea8123024440a81ed13350246319885901720e2404887968173139402840958ade15fc10f81b4810b15ac2b7857f0b0e06d4239821f0c31014604a879301821e1c05c88170f0202143cd857f00a202544ee85b905562b8c511842d0c5a0c2c01080dd02061d8206ecc1d0d163034366809312a6031615e82248173014407c80510f0e0cc40e1839c810b01440f2812f010a1e041f58786810b014404a87930c661e140978247010a07e43b080b90f3a190c31b85f70712161c06280f1068e2bfc53980e507d9031604a87930c661e1404281f90ec2014409782470ca2132c1e5408580a202543c986330f0a04bc12380b90f3a190c042842f0f02205c2c380de810b02e43ce86430ca616c4097834b04de0c541a6805105ee079406e8295018a1ccc03c8085036602b206ec12f062a0d342fb805104221ccc02d80dd064504be02880f986ce1e1a060c6330f0902e602881e500a219e44f04051812a1e4c3198785018203e43c4835507921d8426d84cb076a01442b7809501721934217811f81a2037a05cc78906aa306c05c80510a6615bc04a87930a9200f42a3865301a60eb43ad8627019a122c1ef84ab023e1e5207cc7890f0a0d5460d80c100a214cc2b7809501f204bc2a3842d088d04be3c280c101f21e241aa8c1b012a16fc22340f981721e241aa80510a6615bc31c80950f26191c26084c30c620c0c46780df075a18fc24584a70f29030607080b98f120144299856f0c720d54184830d18361e1c314862f05f20bec40b8201040a24dc069868b0f36044c36d85970d721b3405c80c106ba0d841e6812f0ec204c407c807d023d04be028878906aa0c341848c1b0c5224dc08982fb01a61b6c05c846904c202de38780b6823f18e46768492818b0d2c1a6826b0316061405682f1062601fc14a4053939e111c21486f280a31e24062878501420254028844f18360c1c13f86290f0e1e6c3298431023e15ac2c385850f021e342f782310b021e741b587950b9219745aa8052823f0c1c13f879b061a03843c382fb05f218bc31686291836028404a879301be2fe41ef842f1926187c1d686af0982122c253879507b2123c248847b07c204bc3c08a3d1632) (ReplayFast.packedGroup 6 0x3760d784a70a59009e00580270c66036e00580c989ca0292013c7d704020d6406e802717821daa013c7d706b208045d584e5014a12d416887d68017009c3d2800b0ec601be02f813b0f41009e005806f004e0294319802700da1d9c05281230212046c048801a80db161c1aa820100be01b203cc1a302360a92013c02500f21df4048818f05220aa403d8473045203240d180db004e074a03cc02500f21d9c148807b012208a40d180db0232074a037c10101d6002c3b5858705fe08041f880a50322201409885b112a60ae40428135094e067c131852f08a21aa41e7806e826b0214298852d08e606cc09a80ac832302143e74131810a2914089810f836e1fb2075c00b0ed6204c07581018fae0244112829081d716e42c38201148a307407a82ab15c6152403580a50c5a03cc00784a7096630341ec859f0e72024a005c00b01d6029425a81110c660eb408682d3022e04044e4410d810a087a080c0eb014a18cc06782ac81d7002c241810101d612e40878191103a0432087c0850f9904360cd89c90f4209fc0fe82050ca6138432283e281d704043d484e1099e03ac119801f8762161466d854f003e151a075c3b1099e16142418191103a25c41fb85f9003f2ccc00f853701d6110c3648206820304040428697125a043c09881f7062e0cbc11987f112ea0432098c131046716c4042810d0522107c23982cf0c3504c6522810d822602140178091036e0d2414882390262097c11e41018906002c0c882330972040408785b90586161c0d1860500f6114401d81b3051d04060058483032201e4156810d0202024439e42ad801601e409142a5812205fc39e4233833608ca148c02f0503063c056423380f21f6c1d885f901c2049a005c00b0fae066e087812783460306017818f0501002e3d2819b1026021434b87a50336204c042892f014a033c25a80c1091614b411980dd078e06cc04e800b083e0aa409382af0c25066e10080c104fd04d60cd8134851f00bc056416d874205b4172421b896a033c10d4287810e068a038c071157e054a041c083011105460a88320831f063c141428586f603e41bc80ad001201ec06781a2850705f41a6428180f602b213dc6370051051e4f985bf028d09e633e852884eb06cc0de4273821e0c5a037c11300dd09961e8824284c7203402f87e284b7020408681a284b305fc1a64257894e092e4ff81a2805b017c1aa820117fa1ab40168c9301bd086e10d8110848f0e241ae81750fa908fe0bf819c81bb03743d2423d846a0e420b1c16d02c602b20c3c01514d5004e0098187112908ee17188c281d30ec42dc85850bf213842678b330a8e03a420580eb0dd20d6c08b422980f60142112c0d1035301ec0d140dd81ba1dac2c382010352089449f80a4844b120c06f41a98402161c06e876b060e013c0d4862d05f628f40498c9305320a1206ec14b04fa037210fc4b5019e04443e7821b8872068a10cc0f903d1084e084811b0e8906de07c81b684131d6c2a341ff82fe1d120a7c17f082504b60c1819c81f70c3418380fb05f21c9a033c0f90b990186033846f00f60322008c011069a0d44156806105e6021c0284061898e04b44e1809c802305f40bf8183062600443a280610102053c056846f0191034608c81070e89025e31987d70b0a134c068862519260d6460d861117f607f404b40d18c661f5c1ac8c1b09a6194c27383a506b2034430841f98d4e029209ac135036d067e25985230c2e067c30d41ed8b9209d4089419f883e044a028c19f00a106860d0805080f701ec028408181020142086c10d00a1046e08d805082330464028410182020142084c10900a1041e0838050821f043c028417d82fa01420bdc17b00a105fe0bf805083d7195428b41d78caa14aa0e8c6550d01071e32a85f080df19b403741bd8ce201ba0dbc66f00dd06ce285806e836319ec037419b86fe01ba0c7c38100dd05b61bb806e82c70dd40374151870601ba0a4c38500dd050e1b6806e827b0dcc03741358bce01ba093c5e100dd044e10f806e81f30df403740f78cf201ba079c20107dd03be1ab81d081cf1904079403d8a6600f2061c6410af5030610c844e81770cd407c40b783ca09ea03cc3550335016603c80588163003468a400981860022052c00910150276281806e8107050c28484a080ff03dc073872680bb01fc21e82790529013604e831300f2084414a402f805e01ba01cc4d7001100be13588ec80130e24017819100121ebc0418775009a01bc33587e10fee0cbc1be86b3062a0e3c3a0402f80121ebc026806f005e014413e82a509be19da017c0090f5e020c3ba804d00de0e240c783af047a1e3c3a0820100322e24016c30d01620c1a004c0830eea0e2405b856f0a6602ec05281910312002419d87e1018208f43a089f500ba0844040831d172200e2004c389032215bc026806f017603bc2998639005a0824085882d047a09b40898851005e0022089cb0f135d0026026806f0412062400485c90aaa087412c825b00c6181c05685fb18850026026806f0012018c089400983120824131800900a204d409380730c1a0baa09ac04d00de04f40a4867506ba2d32089c0ad0a1e0ce2016c19103121d0402e821104b2042c10e83dd047e20b415982b1135e214460b83b3051e00b40a4867481df062429983350062)) (q (ReplayFast.packedGroup 6 0x1ec14a828b04de171421a80511042053a03cc5b9099615fc50e805981e2028200bc14b00b20904100858706820fc404d813d074603dc42b8091127a015c10c817f15e6019c00b405980b206d2033c11b050d0086006800b0042137c031c09b01890086010876700fe0a4403d892f0eea082c0d140218016137c010405b820a045439e40218016008426b805b0fc2020406782a50339016e26b81a3019e1f82010c0630b0e002c100805b09ae16e415589dd1556152426584db0c5a10dc1d2830b0e5e1bf401083bb041a115415e85dd0bf9016e006833300b5018e00584df001a002c031806700f203dc0568763038603160a1839c815b06d42dc81b501ce03140a180ad073a1ea415c820c81cf1ebc0a182ec818b0bb4067803902c60a1c23a807b0d1d019e006806300ce1dd4105814301530a1c1a6834b03060a82033c00d067a019c3d7409b82ba0a4203cc16d074d01660f2805880bb24f40be824480b303dc0a183a28073033c38b4025818a1da200ac04b0899003602e800d004a0294005805f002a137c31987d500be024414880f900ae027c10c834d14da0a941e18058801b017400a800b013600e40548079001a15bc089856b0ed20306118836a815300e400681890152039c03c80c100fe0952060c48304aa16c41aa80c101bd03be319803681cf120c073807904a9039e1aa82490ca6081426d84cb0c4a191410440a9801a0624054807904aa16fc26f85b106aa1ac4060c1f7018102a6241807901521f043b340a989be024410584cb06aa09240fe8c1b09b625040fb82050e4e151c06583ad01521cfa04dc05d0016026c2fb85450072120c12a857f0b720d5412481170ca60814323864509b61da43ad85ed036d026e01c807989be019a02ec015001601e404d8633001a137c02e858501cd017626f88b5001a0174073c8050fda086402b829114d60e5c03d826908c501763eb84df01ba1fb410c8057052229ac134846b00b90376328864d085d02865dc80e31439026e03c8633001617dc2a2857f002a1f5c05084df013620143f680f9043206dc16f81350b920a441ed8179041e072204dc00b0b7215fc22a85fd0b92043a037c8e70d0d019e067812680af03e40d2401580ae005403787a4802b0054021c4df0015005602b809b004a0294005863303b60094052814b068a031402f814b0522019c09c80f9043204a41a68157030630c4021804f002a1f6c23283bd190e1d62062c05f0fa9027e084811b00350186265854f0a92136c29a87510039015e03086330136015c3b180610f4203643d180f9034a027a056c0cf096e2a24148409f819e03e40f482871569015e030863301360184241800b00ae027c04e8766813f002c241809d09be033c07c8219069a0a1c0c18a6c813b161c1aa8201049216dc2df888d061a2fe426582fb0042102c26f80fc80af120c19f84df00ae01b43b3405789be033c048818f052201ec0d0817f1032015c3a7409b80c2002c042816e811301fc3eb408580fe1a9a03cc0a500c7135c0054061814a002c01c84d902dd00be0e183a2801700bc0054035809e29c4062824e805f06c40a183a304ea0b92005c09d006a00bc00580610c66017c12087d500f2003404280dd0f9e1f8c00680630fb501e61ab81cd00be0e64594829b09a6306c2dc857f09ce045c46580ef05b2250c20780230c960534365873507ca0f8410385fd03161772030c09d006a017c017863300c1018e0f681b680c31f5407c8291069a01ec03c4035805e00d412a807f0416049a01ac09d001600d401b809d06aa00bc25a800b00c2003406c810c80c3045c49b83ad0c5225fc24540358c6600be04e80a5001600bc0d78035033601840068085013e0cb409d8151042a02b2030c035013a0294012800b0336018427285bc80c3009404d8766806b002c01a809c805f02941208089010a003401785b9003e0e4c03180f909ca0a0c148831300c100be2728149005d022605280350446066c31d819f001a062404f82db065a0edc0bb80e7072602242cc846d18de18642e48178813f00943b38355099e1384206850d1836027c07d419f8c7615fc07c81b7037a1724275828883370294031c0250ed100d605284e5029200bc0068291031201ec031803482930b6c19d8272805f16e4120809b003e1f6c0c7802f062602b403d846f1389026e2dc857f06aa10345dc809b126d04ee0a48a08813b04ec319809c82771f5c09d807f86b201fa0c8c3590b7215fc13f81fd040a1eca0a8c22d02a104ee09d809c830b0044402413b8fda024416f80f9031e0d34056817f00f61d1408d81a2826b024410880e984b21d12054c08100b20c7c140409d814a1394052800b013a0214054800c813b002c0748813116a061409a880508da02740e74135814a090416d801f0b6203060608294803f133c270801e826324bc3eb409d855e09a4535809d0a5d03a6052800b015303a44028185020202a400841018122034206dc0a10602193c318402780be2302005c0270f4a002c27280a5118203661ab807f89ce18440fe820509a6306c393807f130d009e01380db0202002c3198587068a0364169808501ba0da407580f9036e0c842e48ab10225040606d8633004e036c00580d905a612d409a40eb84fa1f5206cc3571836134c4da8117184617cc2738ad101b1) (ReplayFast.packedGroup 6 0xde027863702aa258c09481a707120d9c51c83290ba60874024402f8022334a013c011000a009c2dc800b123e064c0ca825502a6258c09487db00570cac47240278b72002c002891f0326065412a89630fe10046002858709060804013827d0022028c1ef84b301be0afc015811b02120b1a008c00504fa009c05b802f00221df433e82d6802302dc002836703d20e8c33e883500220384143819d03062bca017c027071200ba013c0050b0e002c32182010c6e090424185f70b72022c4ee8aab00d6288c223862d098203cc32e85c9032d0046100830b0b0e080431689530126258c649829911260b32003c1710e9d00160058005000e00443d285b9123e18cc4e44011800e230400884b5000a0644012c0cf003702440154011800e230400884b3000e00140c8801b012224f4015817f02361c8200dc0070f45004600380050bee002c3218389027e009400884a70f460d9c02881e9038e05ca008c24b023604240488720800f001400d80270072001c3198036800f002c01c85b91a1601a42598011066a08ec1718c1501761d141088006802300e400585b91a1606440084039867a1f1c03480d70072002c0c8805b00862b941734027804e006c002803b001617dc0e885b90afe18dc25981e30b92173c211863301821f5201dc0050b72002c013801b09660bfc685807f004a00ec0084027804e210c6694027908600142dc800b0712006c259891f06b200941a980270057068c245819d010205fc1d4401b800a006c0338633005600de01b87d6805716e400582ff1a1600aa033c0050036086c25a86330b72002c48f835905da004c244835300b61a0a00dc0050016006c0ee85b900be247c1ab8633002601961a9809f005306740d1817f0102074a00dc633000a002c321893700360d64014802500c70d4c02bc21300a7068c0ce808103fd0146135847706f230c41a7403b8462002c2fb81d10afe18dc2dc81e30b9216241c8852d093613ac66f81748053002c3218005126e0d64421802506a600a4018c1a3033a01ec0be824c8053002c321893706b2009e084811b0e9d009600586370afe16e432185330b9e313c0328aae80371f5c42187d480271f6c0058643130607c43f140058c6606d400d802500261e84013856f0692272400284b30052033c088812d072d00a6031800a804f009400989c90f42001400d84b307be002c241807f123e049406f81110b6e16fc17d87a309fa0ef414284bf03d22ad2012c0130f4a06d4051801b80262304012800580261d8c00280270f49001600981b50cfa006c31983410009006e0da80158cfa079416b4013836a002c0c480290c6e005425a801b006211b42cc806900fa13441e683ad077a0f040288365075204141a48235045e004c4e1829300750146299856f119e07dc4a8825c806300540188633004a00da018c015005218cc015c7d7004b01fc10d401b802a12d40da8189066a006c2cc80690216305403784d080370054018848d0c6600a40da83d9025e006c01b847b06aa0cd4018814b0016059c31e80d9135e030c151865b0355006e018848d07b204bc19a84b5100a08ec05d8297045a006c215845f070d006e0058585096a18dc1e7863d0aa617540a38915075a025c08840158052005400d802b0c660092015c6a700fe004200dc1b5002a1664259846d001600a414e818900a2019c02f86330fc6015c11883530056006c038805302fe237a038c05f00160d5c0e68b291142098412383610e0204a405a815680cf06d4014801500a21664259846d0312203402b817704621f5c1a9807f00a600ac1ae80e880c7094c3084057801618dc32185330ade07841fd83ad119e151c2d885b70b7e18542e483270aaa19740f384f9028a0592028c4b300a20b6c041405187f215bc299848d0b3212cc23683df001618dc0c4805700a2002c1ab891f09a6306c27385b1074a185438285c904c9015e1fc856f0a661664259846d001618dc0c487d700fe0146029835d03d201441e68557043a0ca4015814101220eaa029c00b0c6e190c33084eb007501462598be507f614041cb40158052005431980250fd9005601481b50312005402b823102ee10ac005829d0312129c028805f00fe0d4c0158745021208fa028c4a70462002c31b86430fae0d4c01580530e790056005829d0c6e120c299856f00a2002c31b829d02c2190c25384a3093a04a427585010e3626b466a85d506ba18cc00a805f00fe01c40f480e1050e061a00ac35d00160a743eb87db06c200540f48187010e0a1c170809e802b0734273815709a6005202bc3d908f5014e0a08965048e283a028c63304c6014402f880500fe0f3c06185d500a501462b7800b0c6e14cc13187d70fb60f3c06185d500a60734005856f06ae29f427384d307321c5405e8b248097175409b4029805206d2017c07f024100a600586370cfa00a4017404384560b9a01cc33d0071008606a8152801b07640258457017d002e00584df00160034093811d020e046426b80910e81003600584df0019005e226840701662cca006c00b001a005c048814309ae1f84091892302361cf200bc043001a018c0058021001a005c028820100f10146005800d09ae014419887af012224f402b821902fe2ad4033872080a3002c010800d002e01e40fb85f702960d040e180910522))) (q (q (ReplayFast.packedGroup 6 0x242b7801b00160004006801105390056000800503f1004e000800519a60292004c003000200240f78005014a004c04e8cd280270004004800303de0014052805f19a50026004800b0002003414e80110fda342c005400d80020014052800d19a50026000800b0006075c2dc81b500120a74008801b0b7206d42d885850f46002c00181d7064a17240c687f100821fe2008c00f02921f52007c0050002230405240098b62001400080a50b6e16fc00680091182161400580030c6e0c942e48327031a06e41d2870507aa328c38a87ec801b017c3f64009800216c400280a51182001e0058637000a00040528003064a17240c68c6509d618cc00c4001800e001400080090f5e0034000800e801300440044001800e004c000800d8b0e000c10084cb0036016457340018c66001c001800b0c6e0e2401382370fd2079432180050996136c00a84430d4200044d68cd5005201d4015875b009e053422683b9001900ae00184db099614cc2c388cf03ee07ec3938547019616c414a828d010209b439e40298006161c0228aff029a04ca000c0030a36000200ac00309b6132c299800b0c6e190c2db8c1b0baa23fc193829f00290006005800309ee13cc00284410886103c35e86f90da20004014804f12c603fc0ab40298016000c27987e309d614cc31b8587000a2d7c3ed83bb0aae12a44678221123a28ba013c00b0c6e000c2c386430996136c01385b70a6a306c57185490406008c4d68cd5002b161c1ad86e3002a1bac027814d06c5008e005800309d613cc28d802300321c0c027896319861a2a013c00309b6132c00586370c8611041d286e70e0a008c462835b126d008e005800309d613cc28c83d50d5200663f187590fb5000600080451635004e003838900260064010c00b000614cc31b856f0c86132c26d801b0ca6291401e80e303fa036c07280210e3626b466a85d503e9006e00184db0996002c32180050b6e0374328811f074900660058003000e004c321863700120e24265801b0032007c48f80230a6a15240fe8205060a036c0728021135a335434c81d917b60562010c00300160014279851b00420c3a011c00b0006007c48f84db0996190c31b8441074a1bc401189ad19aa23141b18079060a023a011c7050016000c00f891f099613cc28c851b00460f543d483e7008e038c05081530a82036c06a80d2803f000c26d84cb0016190c31b85b90b6e037446280230f5100660058003000e0d9c26d84cb0c8618dc1c480050ad615fc2c287a9003e247c0118c65135a335446285c90a6a152c00c80270776153418280db01ca066434c80d301aa00fa013c6ff0dfa1a7c0cc808d00a9006600c82590e41008e001800b09d613cc3ac87b0803f15fc00184db0996002c3218637000a16dc32885430a7a23141d2830d07d213cc07881ac8037002c001833104e207ac055827706de03840d44013801218cc3d0801186620d9c02e40098012004400981810f460cdc3ea4015800a1b9437386fd088214d4599854900460eea009c00b0c86001c0018637071204842bf85b9126e132c26d8079060a039405c815a80230044018811d006d004600380030712080403c8120801f001400d4009800a1fda003c0070012040c105836701510026003800502061dd2003c0050fee1da4067819d04b605fc003400589ae000e0028009014a00a400a85870022001400480a50eea004c42b822700722b8c00d8201183a2ec4511806b0c5a003c0018c0d0da200d200dc2c90fc1005600480050f5e00540524009925e006c005800500121f5c00880910075006e002801f003600ac49780268057002c00886370cfa0a9c160816b06ba11cc03d80a7135a05a427582788037007c00d8587000a004c03b80b10efa03d4013c0770fd1007e00586430036161c2708011000a00242dc893715c6133c013801f10dd009e2c38bb1090a2b9a00fc00b0daa099c220401b803e002c00280090262002c31b802b0b7215fc00584e1099e190c49b8011000a0024497801a803f002c0028009005e00443d28033065a00bc0028011001600243d28027116a010c2d8801f0309010e175803b81a2014a019c2db02020c5a017c00b0c6e009c015c1b503ca19f401940278016001400482ff0c8624dc008857f0b72133c270801b86b6002c37286e70d96110429a8aab1666172c2d3802303bd004600284e50036004413e87e0802313940028011004e00a608187f6804f1394002801100e619f442b800b0c8624dc3ba80c7025200ac3fb401b89ca001400887af002b210c3fb40118192001600a801b002a0014008848300da18cc048802680230054008809100ad00560028011001600543198089123e139c2db8b27136a134c005844d038a070453e402783aa00a200ac3570109004600a8011003712d40124015802a040c0084015800a18cc07540138cfa002c13d82c08023004c008802f0c6600543f440138022001400984b3004e18cc00d40398b0e002c2e78a4502be290200dc01b006f02440ea402787120f7c2dc800b0c86120c48f84e709a618cc3b3858715c606540c9800b0c6e28e406380ed0396174c2e587270256005a009c5b90bee002c3218011000a161c120859f004e18cc3b387db002600bc01b80e104ae06740d183d91862020403d85930e7a0dbc194817b042d) (ReplayFast.packedGroup 4 0x2b8c321891f0c66132c26d802706c20d7c1c6838b095a009425b84ab0fb61f8c27988c50a422ccc22b83e50ce60942008c015000e000400280a5002618cc00581dd0006076c3218011009e055c094824711e633dc56381f3057613dc04a401180160774001858715c6076c26d84cb000a0184008820306c20d7c1238023037e005a009c001001600540ee8005014a019400740118016190c00188f303e613ac00c40078002002400280a50016001c008805f053a006c2b78003000a017c04e83550b7e16dc2dc800b05aa0d7404c80af0abe007a008c0090b62001c00085b905fe0b4c008856f00350046000800302de002c0eb83250b92117c000800302de002c31b818d101a0d4c193835d0bd225640a0804d0e89001e00a8013002a000400280a50022001c00a800b0c86077462880030016076c2df85b7099619441d28aeb16da1a2435d80b50d8e32fa003c0150026001a013c00b0c86000c47981f30fc613ac25589d2802719440058003164e06ec5b68688800f00540008005014a001c008c0ef001d001e0008005014a18cc00180150016077431b80010b7206d42df85b70b62075c3d08325000e172419381b90e2a091c006c1290631002600480010016004c68587ec801300242b780010006002c00280a5001a07bc0168cd2801b)) (q (ReplayFast.packedGroup 3 0x29400a80110ade0034077800f148a080c0fd8633004a12dc25587db0fc613cc0c6804b0c7d0036008856f0a6600540038003001600140ee81db148a132c26d803d0a8e004c006804f186607ec0ab80cd0d2100360088001001600540ee800303b6001c26584db0ade00f4299854700260f7c0b08b9d0c86314400280a50c66003400b871b0a42175422b8714802f0f7c0b0800b000613ac279865b04c6090c25283e1145d003600581dd0c86000c4798cf703e6098c27584f7094a003438040138016000c002875b003a175437c8243031a1b841e840118006002c0008011000a0294004801501de003c00385870c6e) (q (ReplayFast.packedGroup 1 0xc0f7816f000a29140fb800f05960cd427982b5155e20140858812801f002c010829c800b0004001816f000a018c052400d800e0004001800b000a) (ReplayFast.packedGroup 0 0x109be000a000c00b000e0034685800d000e002c00086430012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  intro h3 h22 h27 h28 h33 h44 h46 h50 h58 h60 h62 h64 h80 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4049 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 Z879 50),Z1868,(R (R Z2883 u64 64) u184 184)⟩,⟨Z290,Z1109,(R Z2086 u33 33),(R (R Z3312 u124 124) u126 126)⟩,⟨Z467,Z1293,Z2409,Z3642⟩,⟨Z632,(R u93 Z1595 93),(R u50 Z2659 50),Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 Z1901 101),(R u57 Z2921 57)⟩,⟨(R u71 Z322 71),(R u7 Z1146 7),(R (R Z2219 u105 105) u123 123),Z3372⟩,⟨Z487,(R (R Z1389 u89 89) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3706⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z1655 u80 80) u94 94),Z2700,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57)⟩,⟨(R u71 Z361 71),Z1199,(R u46 (R u37 Z2278 37) 46),Z3445⟩,⟨Z535,(R Z1444 u124 124),(R u50 Z2551 50),Z3898⟩,⟨Z761,Z1753,Z2783,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z183,Z4146,Z183,Z183⟩,Z1021,Z2048,(R (R Z3234 u64 64) u191 191)⟩,⟨Z440,Z1222,(R u62 (R u46 Z2346 46) 62),Z3559⟩,⟨Z581,Z1563,(R (R Z2642 u113 113) u123 123),Z3939⟩,⟨Z780,Z1822,Z2834,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R u37 Z1879 37),Z2893⟩,⟨(R Z295 u69 69),Z1121,(R u122 Z2159 122),Z3318⟩,⟨Z473,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2415,Z3651⟩,⟨(R u93 Z641 93),Z1606,(R u50 Z2663 50),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R u46 (R u37 Z1907 37) 46),(R u57 Z2925 57)⟩,⟨(R u71 Z331 71),(R u71 Z1163 71),Z2251,Z3386⟩,⟨Z493,(R (R Z1393 u89 89) u123 123),(R Z2482 u110 110),Z3752⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),Z3987⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,Z982,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨(R Z386 u80 80),(R Z1203 u22 22),(R u46 Z2330 46),Z3488⟩,⟨Z545,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z3906 u27 27)⟩,⟨Z768,(R Z1762 u114 114),Z2806,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z187,Z4158,Z187,Z187⟩,Z1050,Z2052,Z3247⟩,⟨Z447,Z1226,(R u46 Z2351 46),Z3604⟩,⟨Z592,(R u93 Z1581 93),(R (R Z2646 u113 113) u123 123),(R Z3943 u27 27)⟩,⟨(R u1 Z817 1),(R (R Z1840 u44 44) u164 164),Z2843,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u101 Z1889 101),Z2906⟩,⟨(R u7 Z306 7),(R Z1126 u94 94),(R (R Z2193 u44 44) u171 171),Z3323⟩,⟨Z479,(R u122 Z1329 122),Z2430,Z3666⟩,⟨(R u46 Z665 46),Z1620,(R u60 Z2667 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,Z952,(R u46 (R u37 Z1913 37) 46),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z337 7),(R u71 Z1172 71),Z2258,Z3413⟩,⟨(R (R Z514 u3 3) u27 27),Z1425,(R (R Z2487 u80 80) u110 110),Z3821⟩,⟨(R u7 Z725 7),(R u50 Z1726 50),Z2753,Z3991⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4132,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z995 u28 28) u148 148),Z2011,(R u62 (R u46 Z3178 46) 62)⟩,⟨(R u1 Z396 1),Z1210,(R u46 Z2336 46),Z3505⟩,⟨Z557,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2594,Z3919⟩,⟨Z772,(R (R Z1787 u3 3) u33 33),Z2813,(R Z4013 u22 22)⟩⟩,⟨⟨Z191,(R u93 Z1060 93),Z2056,(R (R Z3260 u123 123) u125 125)⟩,⟨Z454,Z1230,Z2386,Z3610⟩,⟨Z596,Z1585,(R u50 Z2650 50),Z3949⟩,⟨(R u65 Z843 65),Z1852,Z2856,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,(R Z914 u114 114),(R u101 Z1895 101),Z2910⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1135 7),Z2203,Z3328⟩,⟨Z483,Z1372,(R u46 Z2437 46),Z3690⟩,⟨Z683,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2692,Z3975⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,Z964,(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z342 7),Z1182,Z2267,Z3424⟩,⟨Z523,Z1432,(R u57 Z2499 57),Z3854⟩,⟨(R u71 Z748 71),(R u50 Z1732 50),(R u62 (R u50 Z2764 50) 62),Z3998⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1017,Z2031,Z3227⟩,⟨(R u65 Z415 65),Z1217,(R u46 Z2342 46),Z3546⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u62 Z1519 62),(R Z2619 u179 179),Z3926⟩,⟨Z776,Z1813,Z2829,Z4021⟩⟩,⟨⟨Z285,Z1103,(R u57 Z2067 57),Z3299⟩,⟨Z459,(R u57 Z1244 57),Z2394,Z3632⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1590 93),Z2654,Z3953⟩,⟨Z866,Z1864,Z2862,(R Z4042 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4066,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u50 Z880 50),Z1869,(R (R Z2884 u64 64) u184 184)⟩,⟨Z291,Z1112,Z2117,(R (R Z3313 u124 124) u126 126)⟩,⟨Z469,Z1296,Z2411,Z3644⟩,⟨(R u93 Z635 93),Z1597,(R u50 Z2660 50),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z938 u3 3) u27 27),(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨Z488,(R (R Z1390 u89 89) u123 123),Z2466,Z3745⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z1656 u80 80) u94 94),(R u37 Z2703 37),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,Z971,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z366 71),Z1200,(R u46 (R u37 Z2281 37) 46),Z3469⟩,⟨Z538,(R Z1445 u124 124),(R u50 Z2554 50),Z3900⟩,⟨Z762,Z1756,Z2795,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1022,Z2049,(R (R Z3235 u64 64) u191 191)⟩,⟨Z443,Z1223,(R u46 Z2347 46),Z3598⟩,⟨Z586,(R (R Z1574 u27 27) u29 29),(R Z2643 u113 113),Z3940⟩,⟨Z782,Z1830,Z2837,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,(R u37 Z1880 37),Z2894⟩,⟨(R Z296 u69 69),(R Z1123 u94 94),(R (R Z2165 u105 105) u110 110),Z3319⟩,⟨Z476,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2418,Z3661⟩,⟨(R u93 Z644 93),Z1608,(R u60 Z2664 60),Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),Z2253,Z3388⟩,⟨Z494,Z1421,(R (R Z2483 u80 80) u110 110),Z3756⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3988⟩⟩,⟨⟨⟨Z159,Z4125,Z159,Z159⟩,Z989,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨Z387,(R Z1205 u22 22),(R u62 (R u46 Z2332 46) 62),Z3491⟩,⟨Z546,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3910⟩,⟨Z769,(R Z1763 u114 114),Z2808,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,(R u93 Z1051 93),Z2053,Z3257⟩,⟨Z450,Z1227,Z2382,Z3606⟩,⟨(R Z593 u80 80),(R u93 Z1582 93),Z2647,Z3945⟩,⟨(R u1 Z823 1),(R (R Z1842 u44 44) u164 164),Z2850,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,(R u101 Z1890 101),Z2907⟩,⟨(R u7 Z314 7),(R Z1127 u94 94),(R (R Z2194 u44 44) u171 171),Z3324⟩,⟨Z480,(R u122 Z1330 122),Z2432,Z3668⟩,⟨(R u46 Z668 46),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2679,Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R u101 Z1932 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u7 Z339 7),(R u71 Z1174 71),Z2260,Z3415⟩,⟨(R (R Z519 u3 3) u27 27),Z1426,(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R u71 Z742 71),Z1727,(R u50 Z2754 50),Z3992⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4133,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z996 u28 28) u148 148),Z2025,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z401 1),Z1212,(R u62 (R u46 Z2339 46) 62),Z3506⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1512,(R Z2615 u179 179),Z3920⟩,⟨Z773,(R (R Z1788 u3 3) u33 33),Z2815,(R Z4016 u22 22)⟩⟩,⟨⟨Z247,(R u93 Z1064 93),Z2057,(R Z3262 u123 123)⟩,⟨Z455,Z1231,Z2388,Z3611⟩,⟨(R Z597 u80 80),Z1586,(R u50 Z2651 50),Z3950⟩,⟨(R u65 Z849 65),Z1856,Z2857,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u114 114),(R u101 Z1896 101),Z2911⟩,⟨(R u71 Z319 71),(R u7 Z1137 7),Z2214,Z3351⟩,⟨Z484,Z1373,(R u46 Z2439 46),Z3692⟩,⟨(R (R Z699 u80 80) u94 94),Z1641,(R (R Z2694 u114 114) u124 124),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z343 7),Z1187,(R Z2270 u124 124),Z3425⟩,⟨Z525,Z1434,(R u57 Z2503 57),Z3866⟩,⟨(R u71 Z749 71),(R Z1734 u33 33),(R u50 Z2765 50),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z180,Z4140,Z180,Z180⟩,Z1018,Z2033,Z3231⟩,⟨(R u65 Z418 65),Z1219,(R u62 (R u46 Z2343 46) 62),Z3547⟩,⟨Z574,(R (R Z1521 u22 22) u29 29),(R Z2620 u179 179),Z3930⟩,⟨Z777,Z1814,Z2830,Z4022⟩⟩,⟨⟨Z287,Z1105,(R u57 Z2074 57),Z3300⟩,⟨Z460,(R u57 Z1245 57),Z2401,Z3633⟩,⟨Z626,(R u93 Z1591 93),(R u60 Z2655 60),Z3955⟩,⟨(R u50 Z868 50),Z1865,Z2863,(R Z4043 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z884 50),Z1870,(R (R Z2885 u64 64) u184 184)⟩,⟨Z292,Z1114,(R u46 Z2135 46),(R (R Z3316 u124 124) u126 126)⟩,⟨Z470,Z1305,Z2412,Z3645⟩,⟨(R u93 Z637 93),Z1598,(R u60 (R u50 Z2661 50) 60),Z3962⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z943 u3 3) u27 27),Z1905,(R u57 Z2923 57)⟩,⟨(R u71 Z328 71),(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨Z490,(R (R Z1391 u89 89) u123 123),Z2467,Z3746⟩,⟨Z705,(R Z1657 u80 80),(R u37 Z2712 37),Z3984⟩⟩,⟨⟨⟨Z155,Z4122,Z155,Z155⟩,Z973,(R u37 (R u7 Z1973 7) 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z367 71),Z1201,(R u101 Z2317 101),Z3471⟩,⟨Z540,(R Z1446 u124 124),(R u50 Z2560 50),(R Z3902 u22 22)⟩,⟨Z764,(R Z1759 u114 114),(R (R Z2800 u114 114) u126 126),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1023,Z2050,(R (R Z3236 u64 64) u191 191)⟩,⟨Z444,Z1224,(R u62 (R u46 Z2348 46) 62),Z3601⟩,⟨Z587,(R (R Z1579 u27 27) u29 29),(R (R Z2644 u113 113) u123 123),(R Z3941 u22 22)⟩,⟨Z811,Z1831,Z2839,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,(R u37 Z1885 37),Z2896⟩,⟨(R u7 Z304 7),(R Z1124 u94 94),Z2170,Z3321⟩,⟨Z477,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z3663⟩,⟨(R Z647 u69 69),Z1609,(R u60 Z2665 60),Z3968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4105,(R u65 Z66 65),(R u65 Z66 65)⟩,Z948,(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1169 71),Z2254,Z3390⟩,⟨Z497,Z1422,(R (R Z2484 u80 80) u110 110),Z3757⟩,⟨(R u7 Z722 7),Z1712,(R u101 Z2742 101),Z3989⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u62 (R u46 Z3166 46) 62)⟩,⟨(R u1 Z389 1),(R Z1206 u22 22),(R u46 Z2333 46),Z3500⟩,⟨Z547,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3914⟩,⟨Z770,Z1765,Z2810,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z189,Z4164,Z189,Z189⟩,(R u93 Z1054 93),Z2054,(R (R Z3258 u123 123) u125 125)⟩,⟨Z451,Z1228,Z2383,Z3608⟩,⟨(R Z594 u80 80),(R u93 Z1583 93),(R u50 Z2648 50),Z3947⟩,⟨(R Z833 u145 145),(R (R Z1843 u44 44) u164 164),Z2853,(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4078,(R u65 Z33 65),(R u65 Z33 65)⟩,Z907,(R u101 Z1891 101),Z2908⟩,⟨(R u7 Z315 7),(R Z1128 u94 94),(R (R Z2195 u44 44) u171 171),Z3325⟩,⟨Z481,(R u122 Z1334 122),Z2434,Z3670⟩,⟨(R u46 Z671 46),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2680,Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,(R u101 Z1934 101),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨(R u7 Z340 7),(R u71 Z1175 71),Z2262,Z3417⟩,⟨Z520,Z1428,(R u57 (R u50 Z2493 50) 57),Z3824⟩,⟨(R u71 Z745 71),(R u50 Z1728 50),(R u62 Z2755 62),Z3994⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4135,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1000,Z2028,Z3211⟩,⟨(R u1 Z402 1),Z1213,(R u46 Z2340 46),Z3522⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u62 Z1513 62),(R Z2616 u179 179),Z3922⟩,⟨Z774,(R (R Z1791 u3 3) u33 33),Z2817,(R Z4017 u27 27)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u93 Z1067 93),Z2058,(R (R Z3263 u123 123) u125 125)⟩,⟨Z456,Z1233,Z2389,Z3612⟩,⟨(R Z598 u80 80),Z1588,(R u60 Z2652 60),Z3951⟩,⟨(R (R Z859 u89 89) u113 113),Z1858,Z2858,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨(R u71 Z320 71),(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨Z485,Z1384,Z2444,Z3701⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z1653 u80 80) u94 94),(R (R Z2697 u114 114) u124 124),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z968,(R Z1957 u110 110),(R u57 Z3010 57)⟩,⟨(R u7 Z344 7),Z1189,(R Z2273 u124 124),Z3427⟩,⟨Z526,Z1437,(R u50 Z2542 50),Z3868⟩,⟨(R u71 Z751 71),Z1749,(R u62 Z2767 62),(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,Z1019,Z2034,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1220,(R u46 Z2344 46),Z3548⟩,⟨Z575,Z1553,Z2626,Z3932⟩,⟨Z778,Z1817,Z2832,Z4023⟩⟩,⟨⟨Z288,Z1106,(R u57 Z2076 57),Z3310⟩,⟨Z462,(R (R Z1256 u27 27) u29 29),Z2404,Z3635⟩,⟨(R u93 Z628 93),(R u93 Z1592 93),(R u60 Z2656 60),Z3956⟩,⟨(R u50 Z873 50),Z1866,(R (R Z2880 u64 64) u184 184),(R Z4045 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z885 u22 22),(R u37 Z1873 37),Z2890⟩,⟨Z293,Z1115,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317⟩,⟨Z472,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3649⟩,⟨Z638,Z1604,(R u60 (R u50 Z2662 50) 60),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨(R u71 Z330 71),(R u71 Z1161 71),Z2250,Z3385⟩,⟨Z491,(R Z1392 u123 123),Z2469,Z3749⟩,⟨(R u7 Z710 7),(R (R Z1658 u80 80) u94 94),(R Z2722 u181 181),Z3986⟩⟩,⟨⟨⟨Z156,Z4123,Z156,Z156⟩,Z976,(R u37 (R u7 Z1974 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z370 71),Z1202,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3472⟩,⟨Z541,(R u93 Z1487 93),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3904⟩,⟨Z765,(R Z1761 u114 114),(R (R Z2804 u114 114) u126 126),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2051,Z3245⟩,⟨Z446,Z1225,(R u62 (R u46 Z2349 46) 62),Z3602⟩,⟨Z588,(R u93 Z1580 93),(R Z2645 u123 123),Z3942⟩,⟨(R u1 Z814 1),(R (R Z1839 u44 44) u164 164),Z2841,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2903⟩,⟨(R u7 Z305 7),Z1125,(R (R Z2191 u44 44) u171 171),Z3322⟩,⟨Z478,Z1328,Z2427,Z3665⟩,⟨Z652,Z1614,Z2666,Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨Z334,(R u71 Z1171 71),Z2256,Z3412⟩,⟨Z500,Z1423,(R (R Z2485 u80 80) u110 110),Z3820⟩,⟨(R u7 Z723 7),(R u50 Z1724 50),(R (R Z2748 u113 113) u125 125),Z3990⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u62 (R u46 Z3168 46) 62)⟩,⟨(R u1 Z395 1),Z1209,(R u62 (R u46 Z2335 46) 62),Z3501⟩,⟨Z551,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3916⟩,⟨Z771,Z1773,Z2811,(R Z4012 u22 22)⟩⟩,⟨⟨Z190,(R u93 Z1058 93),Z2055,(R (R Z3259 u123 123) u125 125)⟩,⟨Z452,Z1229,Z2385,Z3609⟩,⟨(R Z595 u80 80),Z1584,(R u60 (R u50 Z2649 50) 60),Z3948⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u164 164),Z2855,(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z913 u114 114),(R u101 Z1892 101),Z2909⟩,⟨(R u7 Z316 7),Z1129,Z2201,Z3327⟩,⟨Z482,(R (R Z1335 u89 89) u94 94),Z2435,Z3689⟩,⟨(R Z673 u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2683,Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z341 7),Z1177,Z2264,Z3420⟩,⟨Z522,Z1431,(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R u62 (R u50 Z2758 50) 62),Z3995⟩⟩,⟨⟨⟨Z178,Z4136,Z178,Z178⟩,Z1004,Z2029,Z3225⟩,⟨(R Z410 u137 137),Z1215,(R u62 (R u46 Z2341 46) 62),Z3545⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u62 Z1516 62),(R Z2618 u179 179),Z3924⟩,⟨Z775,Z1799,Z2824,Z4019⟩⟩,⟨⟨Z284,(R Z1072 u69 69),Z2059,Z3298⟩,⟨Z457,Z1234,Z2392,Z3613⟩,⟨Z599,Z1589,Z2653,Z3952⟩,⟨Z864,Z1861,Z2859,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R u101 Z1899 101),(R u57 Z2920 57)⟩,⟨(R u71 Z321 71),(R u7 Z1143 7),(R Z2218 u105 105),Z3359⟩,⟨Z486,(R Z1388 u89 89),(R u46 Z2450 46),Z3703⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z1654 u94 94),(R (R Z2699 u114 114) u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4117,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,Z1958,(R u57 Z3011 57)⟩,⟨(R Z360 u136 136),Z1191,Z2276,Z3430⟩,⟨Z529,(R Z1442 u124 124),(R u50 Z2548 50),Z3896⟩,⟨(R Z754 u80 80),Z1751,(R u62 (R u50 Z2770 50) 62),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z182,Z4143,Z182,Z182⟩,Z1020,Z2035,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z436 u89 89) u105 105),Z1221,(R u62 (R u46 Z2345 46) 62),Z3550⟩,⟨Z576,Z1562,(R (R Z2641 u113 113) u123 123),Z3938⟩,⟨Z779,Z1818,Z2833,Z4024⟩⟩,⟨⟨Z289,Z1108,(R u57 Z2080 57),(R (R Z3311 u124 124) u126 126)⟩,⟨Z465,Z1288,Z2406,Z3641⟩,⟨(R u93 Z631 93),(R u93 Z1594 93),(R u60 (R u50 Z2658 50) 60),Z3959⟩,⟨Z878,Z1867,(R (R Z2881 u64 64) u184 184),(R Z4046 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
