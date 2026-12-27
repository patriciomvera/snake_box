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
private def s2288038 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650057355316) (lf 286725) (lf 286725)) (lf 3557105701) (lf 8560262142083443769480) (lf 62129856929895)) (node (lf 95118293082253) (lf 1053937981860438178) (lf 6107619411) (lf 69827176546398)) (node (lf 46732801122309) (lf 132504104607889) (lf 1826911) (lf 3326251)) (node (lf 14698111123) (lf 17114325151) (lf 468430992672604198) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 1053962173398220994) (lf 132507192058031)) (node (lf 1187975) (lf 3288719399) (lf 52232641372183) (lf 141303419248833)) (node (lf 117108525670533) (lf 32988906012692) (lf 123710025162911) (lf 3260741)) (node (lf 6375612447) (lf 140750441922744) (lf 7047274537) (lf 11544002588))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 647239) (lf 132507057856721)) (node (lf 5436219409) (lf 12819226791) (lf 123709622509769) (lf 3211529)) (node (lf 87421443301523) (lf 101716973658265) (lf 141302345490641) (lf 3277139)) (node (lf 35736342749209) (lf 117111747289221) (lf 132506789404873) (lf 13087604776))) (node (node (node (lf 9740205152083120300036) (lf 139652339056726) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6789194545579406164104) (lf 101553310987325458780586000) (lf 67076786634802)) (node (lf 10403094675) (lf 11216124835161333628944) (lf 14899962010) (lf 3277079)) (node (lf 119309428007063) (lf 1423172670715232284) (lf 7315726373) (lf 10201653272)) (node (lf 2617548835) (lf 44535120453641) (lf 130857723322538) (lf 14228488276)))) (node (node (node (node (lf 1204357) (lf 13893107776) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 876623) (lf 62129856897071)) (node (lf 112710479093893) (lf 95119232770189) (lf 1744981) (lf 141304358887647)) (node (lf 99516071190675) (lf 8855301943827497287824) (lf 53332690001951) (lf 3326257)) (node (lf 2214830101) (lf 35738356260897) (lf 128108608413863) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 13422420040) (lf 4630814725) (lf 4630814725)) (lf 3154436131) (lf 630853) (lf 8855513644349823500462)) (node (lf 1302663) (lf 4228243499) (lf 51682885550102) (lf 141303352131776)) (node (lf 7822230220957683957892) (lf 12148056213) (lf 140202699579551) (lf 3342663)) (node (lf 6375596055) (lf 1614019) (lf 7047274537) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 16107044943) (lf 1122313) (lf 1122313)) (lf 57727649128457) (lf 1695943) (lf 9445818464107210014928)) (node (lf 11879456905) (lf 1450033) (lf 123709622493337) (lf 3211535)) (node (lf 963853893275631750) (lf 101716906541208) (lf 140752589668568) (lf 3211615)) (node (lf 35736342732825) (lf 954875284410613892) (lf 131957033582792) (lf 116559507521576))) (node (node (node (lf 110511187370117) (lf 131956831289446) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 132506252353741) (lf 1007723)) (node (lf 29138736029715) (lf 106114751783081) (lf 6107602973) (lf 3178789)) (node (lf 828746454143238280) (lf 8523358271) (lf 57181181870116) (lf 12080701492)) (node (lf 2886000675) (lf 360328107062231048) (lf 893035) (lf 16107536496)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 1679555) (lf 69826438291503)) (node (lf 918828891648401540) (lf 130303739076749) (lf 46734747664404) (lf 140754603065566)) (node (lf 117110136283283) (lf 3557187603) (lf 69825364418591) (lf 3277117)) (node (lf 86321998758028) (lf 35738289143840) (lf 1071984270166769830) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 15906513101) (lf 62129722499121)) (node (lf 1695919) (lf 7449600047) (lf 999917878962077846) (lf 3227907)) (node (lf 47830433718291) (lf 3422871575) (lf 1843297) (lf 3260747)) (node (lf 12819095707) (lf 5704851525) (lf 7584161833) (lf 117658213859356))) (node (node (node (lf 40133852209157) (lf 117661971955796) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277372936) (lf 53331750395977) (lf 9445818464106941382832)) (node (lf 1204243) (lf 35737416572945) (lf 1008925627905638552) (lf 3326223)) (node (lf 13745439023113) (lf 1556650) (lf 876643) (lf 3342687)) (node (lf 35736342700049) (lf 1468229558850879559) (lf 1925227) (lf 131952670539816))) (node (node (lf 110512261177481) (lf 163830319898658) (lf 123709085524113) (lf 1007725)) (node (lf 46732801122323) (lf 97318390276241) (lf 6510256157) (lf 3326245)) (node (lf 972878684850651272) (lf 8523341855) (lf 61029942616135) (lf 1105999)) (node (lf 11476967587) (lf 119310502125765) (lf 893005) (lf 109963242962996)))) (node (node (node (node (lf 873787397950718084) (lf 1597519) (lf 873787397950718084) (lf 873787397950718084)) (lf 810740302977712260) (lf 1925327) (lf 132507192090855)) (node (lf 385055) (lf 1062946280693907596) (lf 1761367) (lf 140203706269886)) (node (lf 99516071190661) (lf 33538661834789) (lf 123710025195735) (lf 3277119)) (node (lf 10537304204) (lf 141300197744817) (lf 1908841) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 14227767375) (lf 11074183301) (lf 11074183301)) (lf 783718705347707014) (lf 15906480269) (lf 508966138500743216)) (node (lf 3288473609) (lf 12819243183) (lf 122060220711062) (lf 3293443)) (node (lf 2080563219) (lf 3355754518) (lf 6510223393) (lf 3211601)) (node (lf 14966841503) (lf 11953868503918762827780) (lf 7584161865) (lf 139648446742556))) (node (node (node (lf 40134926016521) (lf 139652204838996) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160359) (lf 62128917192777) (lf 1007667)) (node (lf 3422740499) (lf 11215908654132681310224) (lf 1794139) (lf 3277077)) (node (lf 13745371906056) (lf 35738221977629) (lf 7181459491) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 7449960491) (lf 1597612))) (node (node (lf 7379454313395251101828) (lf 15772000427) (lf 8265082710607389065360) (lf 2089087)) (node (lf 46730922074117) (lf 132503030833297) (lf 5704884253) (lf 3326247)) (node (lf 14698127515) (lf 17114341567) (lf 56631493189671) (lf 15033491552)) (node (lf 29139809902627) (lf 128107668906121) (lf 131957302050988) (lf 117659824472116))))) (node (node (node (node (node (lf 286739) (lf 13087801408) (lf 286739) (lf 286739)) (lf 2751766533) (lf 8560262142083443753096) (lf 69826572574827)) (node (lf 112710479126669) (lf 97318390292645) (lf 5839151123) (lf 69827176546366)) (node (lf 83418980732527781374738436) (lf 7084346957107568115856) (lf 53332690034775) (lf 3178801)) (node (lf 981871590655615122) (lf 1144019871287591070) (lf 495453140528185382) (lf 92369177608216))) (node (node (node (lf 1409392645) (lf 15436636262) (lf 1409392645) (lf 1409392645)) (lf 3154452519) (lf 1679437) (lf 140203907735727)) (node (lf 1302673) (lf 4228259887) (lf 51682885648454) (lf 141304291786976)) (node (lf 117110136348821) (lf 29140413874196) (lf 140202833862815) (lf 3211591)) (node (lf 2080595991) (lf 140750441922736) (lf 7584161895) (lf 98966515908636))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 778319) (lf 132507057856689)) (node (lf 2951695242168969035784) (lf 16040452263) (lf 123709622509721) (lf 3227913)) (node (lf 118207768879251) (lf 106115288604825) (lf 141302345441489) (lf 3342675)) (node (lf 53328528793625) (lf 954875284611965122) (lf 132506789404841) (lf 109962437656616))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 101553901283135817486237712) (lf 1745077)) (node (lf 10403111059) (lf 97318524526761) (lf 6510305365) (lf 3178785)) (node (lf 119307280490633) (lf 1564735) (lf 7315431461) (lf 10470088732)) (node (lf 2885984291) (lf 57729259986953) (lf 1941613) (lf 14362706006)))) (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 876635) (lf 69826572574767)) (node (lf 112711552835717) (lf 130303739125925) (lf 5704933445) (lf 141304358887615)) (node (lf 117108257235091) (lf 8855301943827363070096) (lf 69825498701855) (lf 3178813)) (node (lf 4093911069) (lf 35738356162593) (lf 131407143297191) (lf 13087473688))) (node (node (node (lf 9463472261) (lf 13893173320) (lf 9463472261) (lf 9463472261)) (lf 6912532515) (lf 7315497029) (lf 9372026984762365821102)) (node (lf 1433735) (lf 7449468971) (lf 122610110881991) (lf 3162371)) (node (lf 1237015) (lf 101167217803412) (lf 8265145767599913156766) (lf 3162443)) (node (lf 6375858207) (lf 1630403) (lf 57731273269289) (lf 10469629980))) (node (node (node (lf 13745036271621) (lf 16107823216) (lf 13745036271621) (lf 13745036271621)) (lf 216195324652584968) (lf 1827023) (lf 9445818464107210014896)) (node (lf 14026940553) (lf 35737416622121) (lf 119311307448473) (lf 3244303)) (node (lf 963857191810515078) (lf 105565532782744) (lf 140752589668560) (lf 3244383)) (node (lf 53328528777241) (lf 1630279) (lf 131957033582760) (lf 117659019165736))) (node (node (node (lf 110512261111941) (lf 139653412798566) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1007707)) (node (lf 46730922074131) (lf 132503030849705) (lf 745501) (lf 3227941)) (node (lf 972861642219094152) (lf 69823350956079) (lf 59380205125668) (lf 12886007872)) (node (lf 6644097059) (lf 468414498119122952) (lf 925805) (lf 17047060606)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 1794253) (lf 110620845065368920025317422)) (node (lf 253969) (lf 792728653582860428) (lf 14564368581) (lf 140754603065534)) (node (lf 86321931657349) (lf 417827) (lf 105784551419033653416149022) (lf 3309885)) (node (lf 10537353364) (lf 35738289045536) (lf 127558852591782) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 14027432077) (lf 508967238281003088)) (node (lf 927837191354318982) (lf 4058562945784431853606) (lf 122060287959190) (lf 3252619)) (node (lf 2080579607) (lf 4228177943) (lf 6510338129) (lf 3293515)) (node (lf 14966579355) (lf 4899512325) (lf 860233) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 123159530176596) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277356552) (lf 62127843418185) (lf 9445818463007429755056)) (node (lf 1543675923) (lf 62126769446953) (lf 977398781112287384) (lf 3178773)) (node (lf 18143619768329) (lf 1556634) (lf 811043) (lf 3211631)) (node (lf 53328528744465) (lf 1468229559387799623) (lf 7449976939) (lf 139649252048936))) (node (node (lf 110512261243017) (lf 163834346455083) (lf 132505178546321) (lf 1007677)) (node (lf 15944596496389) (lf 132503030833321) (lf 794701) (lf 3211559)) (node (lf 1269787) (lf 11732696719620923834398) (lf 57731273252903) (lf 1695879)) (node (lf 11476983971) (lf 128107668906183) (lf 132507057873069) (lf 12080242740)))) (node (node (node (node (lf 1089541) (lf 1695939) (lf 1089541) (lf 1089541)) (lf 810742502000967812) (lf 1794243) (lf 140203907735787)) (node (lf 647199) (lf 1062944631225090188) (lf 52232641470535) (lf 141304358904033)) (node (lf 117108257235077) (lf 29140480991253) (lf 140202833862875) (lf 3350935)) (node (lf 1302559) (lf 141300197695665) (lf 7584161895) (lf 131951596797976))) (node (node (node (lf 13221666949) (lf 14228774996) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 1062963875027648652) (lf 141303419363561)) (node (lf 5435957257) (lf 11745452199) (lf 123709622509781) (lf 3326211)) (node (lf 5838659603) (lf 4161060886) (lf 53332622835744) (lf 3244369)) (node (lf 999903581552459926) (lf 117111747322053) (lf 7584161833) (lf 11544100904))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 53331750363153) (lf 811091)) (node (lf 5570224147) (lf 11216124835161333678120) (lf 778331) (lf 3326229)) (node (lf 17593863946248) (lf 4362575925) (lf 7047241765) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 4501501009324950700074) (lf 13423181896))) (node (node (lf 7379454317793297612932) (lf 11745452195) (lf 8855378520966094717072) (lf 69827243663455)) (node (lf 46732801155093) (lf 106114751733905) (lf 696349) (lf 3195179)) (node (lf 10671579283) (lf 140200686117039) (lf 61029808136231) (lf 15436144742)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 130307833036972) (lf 123157382692916))))) (node (node (node (node (node (lf 141839281831940) (lf 109964048269376) (lf 141839281831940) (lf 141839281831940)) (lf 3557072901) (lf 647245) (lf 62129856929839)) (node (lf 112711552868493) (lf 97318390292621) (lf 6107586579) (lf 69827176415294)) (node (lf 83418980840616371454885892) (lf 8855301943827497320616) (lf 69825498701915) (lf 3211569)) (node (lf 1286173) (lf 1581121) (lf 495452590436827174) (lf 11543969816))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 5436448837) (lf 140203773485287)) (node (lf 1433745) (lf 7449485359) (lf 51682885648406) (lf 141304291786944)) (node (lf 6641530511650192507012) (lf 32988905898004) (lf 140202699612375) (lf 3227975)) (node (lf 6375596059) (lf 1153027620231119024) (lf 62129454243881) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 15435874383) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 909391) (lf 141303419314353)) (node (lf 9731940489) (lf 16040583343) (lf 119311441666201) (lf 3326217)) (node (lf 118208171548823) (lf 105565532881064) (lf 1153045214564909264) (lf 3277149)) (node (lf 53330676293663) (lf 918844288368394372) (lf 128108608430249) (lf 11274936360))) (node (node (node (lf 92918464454789) (lf 131956428636256) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 1736884)) (node (lf 84672462880915) (lf 106114751783085) (lf 794715) (lf 3211553)) (node (lf 119309428007061) (lf 4362592303) (lf 59380608024644) (lf 11275395112)) (node (lf 3422855203) (lf 44535120437257) (lf 7584194667) (lf 15033794656)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 1486246157188972620) (lf 69826438324327)) (node (lf 112711552966797) (lf 130303739125901) (lf 5704933397) (lf 141304358756543)) (node (lf 99516339626131) (lf 434227) (lf 69825364451415) (lf 3195197)) (node (lf 4093878293) (lf 35738221944865) (lf 130857454854342) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (lf 6912598055) (lf 893005) (lf 1974385)) (node (lf 1433759) (lf 4228243495) (lf 122610110881943) (lf 3187075)) (node (lf 17044108140563) (lf 4228276263) (lf 9371954918371161129118) (lf 3195211)) (node (lf 3468267126628559306774) (lf 1613893) (lf 925801) (lf 13892812828))) (node (node (node (lf 22541129293829) (lf 17046683727) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277372964) (lf 1958095) (lf 8892402629997261095088)) (node (lf 14027202705) (lf 62125695688745) (lf 123709622395033) (lf 3260687)) (node (lf 1253401) (lf 12819194011) (lf 140752589619408) (lf 3277151)) (node (lf 35736342732817) (lf 56630687899719) (lf 128108541313192) (lf 123156577386536))) (node (node (node (lf 92919001391241) (lf 139654083887216) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 132505178579089) (lf 8523833451)) (node (lf 29139004465171) (lf 132504104607919) (lf 6510256205) (lf 3260709)) (node (lf 972878684850667668) (lf 69823350956063) (lf 59380607778852) (lf 1597575)) (node (lf 3615787041520735256611) (lf 468418346611163144) (lf 7584194637) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1925325) (lf 110621361578709332567638062)) (node (lf 385041) (lf 1062946280693907620) (lf 14564368533) (lf 140754602934462)) (node (lf 99516339658901) (lf 417811) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 10537353356) (lf 35738154827808) (lf 1071984270166769830) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 131954818023496) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 15906480325) (lf 508967238281003056)) (node (lf 1187857) (lf 11879702699) (lf 118761685827734) (lf 3260675)) (node (lf 47830836387863) (lf 4161159206) (lf 6510338081) (lf 3342667)) (node (lf 12819095703) (lf 5704884293) (lf 860201) (lf 126454307012636))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 62128917192781) (lf 1007715)) (node (lf 3422724115) (lf 62125695639569) (lf 1008925627905540248) (lf 3195157)) (node (lf 18143619751945) (lf 12752076954) (lf 7181492323) (lf 3285391)) (node (lf 53330676293657) (lf 127008023060679) (lf 7449960547) (lf 12081004596))) (node (node (lf 6198790635083801870468) (lf 11745468587) (lf 132506252353681) (lf 892989)) (node (lf 29139004497941) (lf 106114751766673) (lf 794653) (lf 3227943)) (node (lf 10671595675) (lf 12953575599) (lf 61029808365639) (lf 14228185172)) (node (lf 93469629776035) (lf 119310502109321) (lf 132507057627309) (lf 13893009460)))) (node (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1925315) (lf 132507192090799)) (node (lf 647215) (lf 1062946280693858444) (lf 52232641470487) (lf 141304358904001)) (node (lf 117110136316053) (lf 33538661720085) (lf 123710025195679) (lf 3178821)) (node (lf 2214846487) (lf 106115624272048) (lf 860263) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 14362001487) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 1695823) (lf 141303419363537)) (node (lf 3288604689) (lf 12819226795) (lf 119311441764553) (lf 3350935)) (node (lf 5838725143) (lf 106115288703145) (lf 123710025179345) (lf 3260753)) (node (lf 18144022470681) (lf 112713432342661) (lf 62129453998121) (lf 98967321215016))) (node (node (node (lf 9740061028098951421956) (lf 126458199326806) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 128105521225897) (lf 62127843385361) (lf 811059)) (node (lf 3025491222364862709779) (lf 11216124826914795094032) (lf 745555) (lf 3211543)) (node (lf 17593863929864) (lf 4362575901) (lf 7315677221) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 1646665) (lf 15906726059) (lf 1409103))) (node (node (lf 86321394720901) (lf 15772016811) (lf 5839167571) (lf 69827243663423)) (node (lf 29139004465157) (lf 132504104607913) (lf 630813) (lf 3260715)) (node (lf 120407194820755) (lf 140200686117023) (lf 495453140528414790) (lf 16107233392)) (node (lf 3557072931) (lf 8560226109437932765320) (lf 131957301805228) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 12885549120) (lf 1106053) (lf 1106053)) (lf 10773132748219717271556) (lf 745551) (lf 69826572574823)) (node (lf 95118293049477) (lf 130304007577771) (lf 12470404365078758055954) (lf 69826371108926)) (node (lf 86321931657363) (lf 8855234388183685070992) (lf 69825498701911) (lf 3260721)) (node (lf 4093878299) (lf 35738356260913) (lf 131407277777095) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 6912548903) (lf 663629) (lf 140203773452463)) (node (lf 1695889) (lf 3154468903) (lf 47834259308566) (lf 141304291655872)) (node (lf 7822230218758660702340) (lf 12416622741) (lf 140202699612319) (lf 3293511)) (node (lf 4228112407) (lf 140750441873584) (lf 7047274569) (lf 13087506460))) (node (node (node (lf 1630343) (lf 15436734566) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 1712335) (lf 132506789224625)) (node (lf 14026940557) (lf 8781505959783715651750) (lf 123709622493385) (lf 3162383)) (node (lf 711652314142883974) (lf 105565532881048) (lf 123709958062288) (lf 3342685)) (node (lf 18143888220177) (lf 954873085387358340) (lf 132506789159081) (lf 13892911144))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 123709085556937) (lf 1040507)) (node (lf 1220629) (lf 132503030849709) (lf 745557) (lf 3277089)) (node (lf 119309428007049) (lf 4362592287) (lf 59380608024612) (lf 1409159)) (node (lf 6644080675) (lf 468418346611163204) (lf 7584194667) (lf 15436447846)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 1695949) (lf 69826438324271)) (node (lf 918820095555379332) (lf 130304007577765) (lf 5704818709) (lf 140203773386943)) (node (lf 117108525670547) (lf 3557187619) (lf 69825364451359) (lf 3244349)) (node (lf 86322065875085) (lf 35738289143856) (lf 130857454854310) (lf 10201194520))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253730) (lf 14027432133) (lf 62129856946225)) (node (lf 1695903) (lf 7449468967) (lf 122060287959238) (lf 3195139)) (node (lf 1677910035) (lf 4228276247) (lf 9371950412022486253726) (lf 3244363)) (node (lf 10671579287) (lf 5167980613) (lf 7584161865) (lf 116558702215196))) (node (node (node (lf 22541666164741) (lf 17047347326) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 1712209) (lf 9445818464107209818288)) (node (lf 936845489248239752) (lf 62126769446959) (lf 1008925627905638600) (lf 3293455)) (node (lf 18143619768341) (lf 12752076954) (lf 843875) (lf 3318163)) (node (lf 53330676293661) (lf 1468220762757857351) (lf 131957033337000) (lf 126455112319016))) (node (node (lf 110511187435657) (lf 58827026554915) (lf 132506252353737) (lf 8523833435)) (node (lf 46731190509587) (lf 106114751766697) (lf 794709) (lf 3309861)) (node (lf 972878684850667656) (lf 8523341871) (lf 1892455) (lf 13422878792)) (node (lf 11208532131) (lf 468418346611146760) (lf 7584194637) (lf 13087703092)))) (node (node (node (node (lf 1597603) (lf 13423370312) (lf 1597603) (lf 1597603)) (lf 774711505958748292) (lf 1794255) (lf 110621361574202983892762670)) (node (lf 647185) (lf 8707655931444491223180) (lf 118761551593620) (lf 1153061708313116862)) (node (lf 117108525703317) (lf 1482805) (lf 105785658223678075989245982) (lf 3244351)) (node (lf 86321998758028) (lf 141300197744825) (lf 130857387475110) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 127005338427555) (lf 13758931085) (lf 508967238012370992)) (node (lf 2214731785) (lf 11879702695) (lf 999917878962077846) (lf 3285391)) (node (lf 5838675991) (lf 4161159190) (lf 53332689952801) (lf 3178833)) (node (lf 14966579351) (lf 5704818693) (lf 7047028777) (lf 131951865233436))) (node (node (node (lf 40133852274697) (lf 131955623329876) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 53331750395921) (lf 1007699)) (node (lf 5570207763) (lf 62126769446929) (lf 1008925627771322520) (lf 3227925)) (node (lf 17593863946260) (lf 1392794) (lf 6913024035) (lf 3309935)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 8255299691) (lf 12886310976))) (node (node (lf 7379382255801213173892) (lf 11611234467) (lf 8855446076609906966728) (lf 8188166204)) (node (lf 29138736029701) (lf 132504104607917) (lf 696397) (lf 3309863)) (node (lf 10537361555) (lf 12953575583) (lf 61029808365607) (lf 14362402902)) (node (lf 1351717) (lf 128107668971721) (lf 131957302051020) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 2751782947) (lf 1925339) (lf 140203907735783)) (node (lf 1216014783430770704) (lf 1433647) (lf 47834326425623) (lf 141304358772929)) (node (lf 99516339626117) (lf 32988906012708) (lf 140202833862871) (lf 3227973)) (node (lf 4228128799) (lf 1153027620231119024) (lf 7047274569) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 14362992726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 663631) (lf 141303419347177)) (node (lf 5436088337) (lf 16040452267) (lf 119311441764505) (lf 3178761)) (node (lf 10256777031044749778962) (lf 106115288703129) (lf 141302345490649) (lf 3227987)) (node (lf 35736342749213) (lf 117111478853765) (lf 7047028777) (lf 105564391079976))) (node (node (node (lf 9740205143287027277828) (lf 131955757547606) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 128105521160329) (lf 62128917192721) (lf 679987)) (node (lf 10134659219) (lf 11216124835161333678096) (lf 14967070875) (lf 3227927)) (node (lf 119307280507017) (lf 4094074909) (lf 6644342821) (lf 3219847)) (node (lf 1335331) (lf 40136939708425) (lf 16040943787) (lf 1695916))) (node (node (lf 95117487743109) (lf 15771984035) (lf 5704933395) (lf 69826438225983)) (node (lf 46732801187861) (lf 132503030800529) (lf 12839366270349736509468) (lf 3309867)) (node (lf 14698143899) (lf 17114325167) (lf 495453140528414758) (lf 17046757502)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 1957999) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec42b64a1f8b76159a50ec65d0acd286e2b3865d0645286628f846f0982151250bc2f10165285621880ce942705dc1a94a11850a0d42173c2f905ce02ca507c12b043a0ce2506c27506a1282e13b83508e5b1034309872d0ebe1d4a504c4cd08de151a4f2c0e713c91c1e38387550dcd281e28084ae940b01cc0b8461b8c361a4a501c0fb0641278e4f189d0940303ec44749ff86f21a5a4fec37906a127ee288850d118127e610e822713ef165c42349f58bfe1a624f1c37913c527ce34e861f0c951b8e371809e93e3087c0f649ef8d0617fc2cb41d9813e0764371c6c70eba1b8a4f6c6250d2527ae1b1833693d30a742ee8292896f0f5425b471986e61c6404f46cd8eaa1b32250c4a10b01279e13a835493cb07dc44449e3915a24924f0c30d1145277e186833493bb02040c849db85ee276635083a693af17d432749d586c61cbc3bf88d887930ea41e449d386c60e8a4e8c3790745273e0218041120e1d824e6c5c10c3e19424e5c201123d2726186889e938f012420049c587aa12ba4e1c363138309e41a849bf836a03924dec36306a126ee0a184b2916f17fc45b49b98892264a4dbc045008e1652458c8b10b7e169c3e748b191621f0a4dac7650b7e1dba46ac2fb11a926ce03680ce936311342238650935f0de41d249ad88fa129a4d5c4590c71189e11a86270b1d26a609589a78a0212ca140c5df0501269610482770525268e13b81f4934305dc0c94621846a18842c748bf8902140c251472f8cce1a1238fc08103311ac64078807102617ac45f845908aa16b44cd880b0cc61fb44d0867709ca14cc358875b0e5e10342a885670aca07f410283190772198438e84830d571d7435580048d631c94358871f134607f410280050772120c2b284a30a9e0f424d1c91f0ace0f4432d84a29343195433586690ace159420682050e5e267e1dc899d8eb61c7a4cdc4ef101d26661b18334932b0a8431a48bf902617ac40784990d5216b431986390bfe0a944ca853b09de13d427984e5017a202c3d286630fda22fc32a86571332159c2b284a5004e07f4069814f0da522fe2ff876b1012201c3eb899b102a180c342840d033e22fa4cdc6910d2606e41bf80b30a56020426f8194933319643398320932f04dc0ac49958a02141c34888148d871d6c36149938c3e163245fc8bf013d264619e832a931f0d6c40a47358e6a10324c6c66310b1262e07a832093130c3419c4987826e056a4c2c45b07d9260e3318800930318fc351497f81f605724bec3b1092125ee2aa8557110d25e61ea858c92ef04cc097889092eb0804444495d876225724b9c501097125c609b833692df0ddc1a7c175069d25b61e6858092d70bd417280b290ff0b6443f809e8d931b2404f4969879a259e2a7857c92cb027c39b875d0d8d258e0e7839492c308741e5859292bf1cbc206495d8a9e15924adc53502ad25661d885af0ad9255e10e824c92ab012412949538ad2196c2484951876223424a7c05b02b925360468198929703ec248494981f60c8a4a3c3630e8b0b241ce47318e8a1ade20686b70e61251610e85809287023414e4941844e160249fc05b02b124f632a8566927711641f649398cce23da49bc567126b195433b4933844e16ac127493181f60c9238cc6cd0eaa1c62497c5eb0ced1b4e00281030d561d74369492d8a3212ba495c6a10a9924a61b4838e85d70bac059492780d20efc1ff492586020bb4059472b88e602ca356c6ad0e561032491c31712431224332491f8a9e159a48ec3db0b8a0f5a48dc35309be1a6248cc6670ced245e05c80b7072524562e985d50ac9244e0d984df0a59244623e84a4921f0fac05d83e6921b03ec485c3210cbe1242484c6590d0923ee17788fa920f13340b548e1867a2382482c3d50971240e0bb80e492031cb420641bb82ea06ea441c37f110523fe28f869491fb023414948fb8412098247cc27706ad23661ba88d891ef141c34248f585c602ca479c37f06a123c623784cd0a9923be1bd837d016523b613b829491d70d8c1a948e986d21a0a473c20f05e609aa472c0b90729238e1ea84b491c30bbc107826a91bf153c2ce856891bb00641d483ab07fd236e14982950872023a46cc3770165235e22384490801235617480b291a70de41a948d188fa1242467c2ef041e0cf413048cd919a0bbc1798812919b1f5c17e87e88df71d7c37d48cb8a3a138240ec81d003123262378400918f1dd441d80b28dfb1d5437e48c5867e0d043df48c38366060a304c6090c02230604f840d117f1b243af872c917b089c2d4824c917706bc0718146917307241ca48b78a021a0245ac1b109c122ce0fb826a916316a441948af813e0184363875d0d7d22b60ba8352915715fc32e83388da31ca435ec09f0d7a1b42454c14101c9229e0f9823c914b0bdc1d148a3844e0cd2450c1f7063d227e100831e913b11f4330489b83aa0e4244cc4750a95225e040829c912b073c1c84893867a0e7a448c005013e1abc3af86c88d67001435986b0911f0c34190488d8972222e095833691130c341914887800a1034358875b0e5d22161a183a691070e040594881813e0b7443fc6c70eba1c0a43ec1f10502107620e801890f7089c2bf88798cba0cd243bc137094d21d611686090afd21ce09e850906ce21c6252865f066d21be2d6859d10d1) (q (ReplayFast.packedGroup 6 0x2ca62a88aa90c060b34593c2710bb52c96165836b071d2c8e043819892a70edc1018952947728ec3db4b2185be094258fc2d1163b07441ca4b1b859218d258cc1c30266056a58bc2cd0446094258ac6030d051cc639884fe96271ecc086811f0f812c4602d83ec961f02fc31c4b0d887e11143194ae58aa62b92585c7dd11812c2638182de960f0cd45348336960b074435c4b03809e2c06101825295ff07041c84afd8396055a57dc08d087518163028634825b03ac096815695f31d4c30b4af78c6a18e4157896592ca118240ec83b1039071e02a81c702b92bd64258017001a005400c4af388de152a578c2c907452bbe0ea839495db0b4c3eb4aeb86e20dbc3644ae98402286a573c9e312bd2b960fd856695c7069c0ab4ae1861e0c440ff86b315492b5602a8ad4952f18e454b845f0d912b7e126801f04a12b76086811f0f152b6e35786b30d9218144af4ad980b6093a56bc5570b012b560e8815c95a710fc222863695a307545654acf809e0572566c2cd055a0ac412685630c692b2e21f84430a752b262148490958f1d242894ac585a207441c94ac3838206a40ab4ac1833e06843424abf8dc6077255ec44508861a0254bc6390c6a115454b4abb8c161a0a55cc491076e1aba559c7c715652ade10a832a956b17b44af4ab3801a005c00a874e95630d8c1ce4aaf8c0e1a02556c0e1024d2aae2f285510acd2aa630185e50c692a9e05680a306112076006881c94ff202453f4a6f801a29ba54eca9d0d252a961b5836d0d712a8e2a785a10acd2a8623186ad0e6d2a063fa8a80953f138c2768734953b17fc31a4a9b889e152a54cc45b08a22a3254bc6030e652a5635c8a938e4a0f42548c2270b42153c2c04a8f8762254a546c5050a162302545c05503a60572544c05b0b7a094a543c15d02ae01544bb4a85809e093a541c47f025e0372539c00d14e52a0600b8015001a1dd253fc017002a00343d34a7d813e1d5c3094a7b823e066253cc8bb096529de22a88c094eb0f2c2584a73802a005c3a14a7185a60e4a537c017002a1d6a40ec017103929a61118a6894db1d342894a6b8a021a52534c21f12ed1b4622086d107a5299e2da87cc94cb06bc071814a94c702041494a619082224252fc2cf0bce230252ec21d067204ac0b5825702d9296e3978391071e068426d8513017a1d4635e875094b318942f04a578e36224252ac54d0d1a151a529c2ef06860e72528c03d1465293e17b86a1074529364e08014949703841a94399869a0e6414c49e3861e0c44359491d80ca033a1a7c17f11950b9617282f5069d240628285070e6a1adc36586bb0aa61982453c5eb0fa105060a0817b01c90d3e46c834f0165209e33b84eb09fa19a44af482582e205a425f814a904708043cf4821861a0cda40fc83b04ee09e4006881d802a1d8a40dc36306f224e4427481984ea09dc39f80b2902f1acc2f8895e84330a6414985f3002e003410c4803901209e4006880904ee09e400a87a68fb31a744f140198efa00623e0c7790fb11e2e3b0878a8f4f1dac3e047758ed21e9a3b1c77510391d7e3bb875e8ebb1dec3ae475b8ec61d6a3aac77f0ea91d3e3b2874e8e871d9c3a147418ede1d023f7c449123910863b984208e371dc438d43ab808e0eaa3b6c045114d0f6e22483da87af11241eb43d988920f6239fc7730e7d0f4e22083d287a311041e843cf88820f3a210c76d0841005e00b8420801b00342104015802a108200cc82500311f6641080188f171e2c00c47c1900600623d3c7ef00311d7e40f80188ebb208c00c475b8f4e00623aac82700311d3e3e080188e871f6400c4741902e006239fc81b00311c6e40c80188837106c00c43ab87560062208c41100310ea61d480188d771c6c35d47158e361c52384c71b0e111c0638d87008df31c6c37c46f18e361bc236dc71b0db51b1638d86c4881b1d3c206409f8e9e027a002c74f00091c9e3a787268d6b1d5435a473d8eaa1cf2390c7550e411bb63aa86ec890f1d6c24346f58eb61bd2375c75b0dd51b7e3ad86de8daf1d6c36b47258eb61c92399c75f12011abe3af86ae8e1b1d7c38646d58ebe1b52363c75d0d8d121e39f84868d9f1d0c24346cb8e82121a206c7330819027e367809e8d8f1b1c04f46b98d96027a002c6b900091ad635a80048d771aec002472d888a1cb2493c4cb124d29262ce891e923b0eac48e4615888a1852231c43f08c5184e22286128c2f111430b45178886145a289c4430a251456221851488c310fc2304465887e1192310c5c30c4101e6020807880eb010403a4077808201da23dc44708f511e6223847888ef111c23b414b8086052a0a3c043028d229e15d88a68477011411d4629889a18a211cc045047108f6022823c8a5b112c29643c387520f0a1e2c3a907890f1e1d483c68c571134315452f889614ba295c44b0a550f6e1d583da87af0eac1eb43d987560f620a4c043029101ee020807a85030afc14049138896244a45dc0431175291e3038a458a9e15fa521c69f0749290634f8a3f8a3e152251ec47d026e129251dc6a10f651b36366809e94730c4418781ff0d6528de23f8660946b04dc19c4a338bee0a72357c6af000928c6280872e945f030443f4a2d80ca0982515c21d13ed28a63038682944f089c1274a258c6618e430182d51181288e1d883e69443) (ReplayFast.packedGroup 6 0x16de2db87c30fa216bc64c45b7993616c42db8834993732643ff835b064932662f5856c992f204c3c4880515121efa64ac4450d92027c357875715be0b4c30a498580b22612649c0fd13c532460bc88f8991f02e40ae4c8d81f2254a645c71106c1251e3038a29128e18d2174c2330b8a07d4131858f05d2177c3154c8981ce321e0fb832a8c971944218864a990b09fc1ab4c838b6632061d88c0498ff021c14e4c7d8d0a0ac43404c7b8e2a0d8263bc37518ed31e61d383a1060223ba63bc27d06a131d613a829298e705e41a94c718bba0d42637c07d033131b608489a098d70d6c5d44c698cb20c7a633cc07123217c427288c098cb07fc0fc86b28dc71b8c0ed4c639212228a4d1c209134531860bc81968c3309e42f986190bc1317e0bc84e098bb16b431b4c5b86863076036816897af01545e64a5187822942516c057130917f60758a2c8bf311242268590861717e420a85fc860b0c14052830a9203110c4804b858a0e2e125cbc2d7172d2aee55e8aba944b2c345124b93870e2f5a57bcad315ed1156569845495b7111456d496386b2258a566c5b11599294601b8a509533110c54c4b63888a2e4a53bc43f14ed140e221850293f7110c4fd4a8d88862a324e5c44316c516962d289ca97db1eac46049698b3625a2541c5f517d928b618a8a8292bb0bc4516459f8b3e257246bcc1d11ad2fc62e08bf09673048c59c4add822a2b72539c7df14e5050608581408b1301142c447ef808e1fba1edc04707b50f6602383d898b306640c9808702ee1d52627c84f001a313a62bc4cd16c12f1602a804f1789315615e838298a709e41ab4c51876608142b44c4f909e005c00a8754989b153c2cf856696f32de42534a2d842228b2625c5e317192d8e283850516c53126090810f0ee90f5e02383d6988f08cc2c74c4582ee065a4b6c59f0a9e25b2621cc07176931061d783b3110d30fe28388f70cae128a61ec35b0f1130ee3338680806300c41304c3985e2019461bc21104d530d61b586110d0530ce3338a28986317ac48c4c2f85021a62616c3630d090f2621a83c89857188c3494c298bd6308a613caeb0d92309628586849847153c2cd8566984311342258690983f153c2cd857e983b103c223844918260fea60dc07304d53066038826a87e7163c1f98596982f045c2658496982b03dc028815c8b1316241ec4c1380620f22358c6b11019032613180c904cd285e15c8a1694df1eb45374c1186b6303e169838e8b2b17141ea8594981b0af416081f49817005400b83ab0ebe147c25c84af0986051a5e4cbc906713026100831101d20c8a603c6690bd219da602c4910cb61592601c95f0d9619b43304c01843a0982595c55116552e861af8325063e03b407e8659061e1acc33b84eb09fa2e825ffc6590ced1c76355871d07712ff610e826497f70a94150857e913f197444f4bf383fa08144f18bf297f303b41904bf7863e19742b44bf583fa1aca5f9c32101da1aba5f8c61912f12fbe17e833d04c52fb6179894291d3199c4744beb897a12ba395c9cd17c61caa5f4c0b9017618e25f3cbab0ced2f9628f869b0d212f8e30f869103721a4a5f0c0bb016e14ea5efcb310945262e186898a97bb0f34251490d876224325edc30d063d2f66179864a97af0d941b386c70e0613942798b9705b92f56186897097a707f418f4a5f85ae17bc52f4bd1879a12a25e7c7490a292f360e9815a9797088c10f88909793090c0ac4bc7836e051a5e2cb5b0d912f0e32f84a6978317a40fd8886977f04dc1e689ac977b17ac31a4bbb81d603e43574bb996b60ce25dbc36913bd2ec61868bb1071d2ed633b842d176713944af4bb1866a090418f4baf871e0e545b4836503ae23025d6c1b70295140e284850311812eae32a856497530c9418f80f713c52e9e36486b90d5e278c0748320974b287418f49cb8bd6272a5d1c5eb0c712e862f4895e973f08042b64b9d8b622e6e100824c97330dac1b688c0972b179c5ca4b97859e297c4608b958cd219da5c9c60b0c0623025c8c59b0c0e259a523c59b148d25a63038968971f009c3694b8d875a15925c5c4590a752e2625a84af036e037c0a34b8786b20e425c2c3930d0e23dc0e281d70c16180c33788c1085a2a5a5bfc66d16fd2e0e23e84a28bcb179455a4b818766278a5bfc66f11812df609584b096f70124164826096f3196c2be4b778cde1a0253bc45f14ed2dd609b89710cbe1292551c20115452dce1e584a896e3197c5834b6f879a15f25b6c1d507252dae1b48a2892830f344a04b6986ce2d9e0e2839085ff081419142eb85fe0baa5b2c30d06d20cda5b1c3cf0e4a257a5b0c46f08052d7e02780f302b92d7632c8682826b12042418886826304d4098889096b70c4c18a86ae96b304dc19d49418b56250432e88a293af0be423689d696af147c2574b55844e09425a9c66716a30da43424b4f8a0e1a02304c2f7074d17562ea866088ab18e431a845f08aa18225a6c54b07ee15225a5c4e70e692d260488198968702445a14b4786c61a5a5a2c83107aa216a5a1c10d03312d0617a8896967f11fc2484b3d86960caa59dc4f50f5d2ce608f810d0ec52cde15782a504992cd6152872c966715442b24b318cb61602302c2cd0c092cbe086811f0e352cb61f388289657257c2a986b295771ccc5758abb1181))) (q (q (ReplayFast.packedGroup 6 0x247c45e8810923f08fc65545b780220b2414780cd03de002c13b8ca3002616dc14d81f7041a049c648819102ea0b9a2dbc2c906c608fc2fa8c9f102621a43cd822712a90a3e11f827719460a3c106829303ea0adc11d428f802209dc651828f12ae325410085b710020da461945b7802209dc651828f12ae08fc31682d3193e077c1a88883016a3302147ccad05a616dc65440cd802209dc6518a0b06ae0d8c0ba80cd05360a640fb820d05920b94173828f123e324452c8cac992322f44344a59982232a248fc0cd04ee0d5c0ba8a58851f09dc008835702ea328c066829905ce0a6c10688f514161f4466488a10f790336651827700220d5c0ba88f5019a0a3c48f87bf05ca08641498cd50f9d247e65182770022247c106829305ca09dc6488017123e08340fa821d1416328c14982c906ae05d447a85f3019a0a3c2d8817306c617440f781df1016335c05a824d04062a3c64bc34b173704540cc4a8f900e0cac07381150f1217f45b886bb15922d2a48fcca304ee0044066891f12af07dc14982e504021fb248fc28f019a247c3f688a11959247e14785e3194608646118b9b0ff90a3e06680111922005c2f985e3194609dc1ab817511ea204c17282190526327c43481f7123d033664880170be6328c13b835702ea23d406687d1051e16d4547820d052607d41648956951f328c64b428f84ee328c648801706ae05d447a85f303ee07d410e8a0b05260b240668cbf0fa20d8c0cc81150f3616d44aa40cd870a324400b85f30bc6328c13b835702ea23d450583630ba207bc1478cc911421ef4106829319ae327416480cd016a2a3c0cc8cdd8f9205cc0ef80e7022a1e0c2d68393038217f460284f709ce18d40148ada99b704541954a8f8f920d8c66d84ef03321f34073811514aa1e0c54789710f952a3e26087c30b5e2a3a66dc7c90f8a077c32e83150ad613dc1db8cd989ce221a664c7cf199233560fb8c28999309dc6644c9584021ff2147c28f05a60e1464880170be6178c651827706ae05d447a8a0b192a09dc1068cc983ea303411d4cb790b213bc4334c95993e09dc0ef8cb703ee335c05a8c94851f004464880170be6282c1b18277194632e41478882996b18b410c89a304ee328c106829b051e335a4aac393084b0cec0a9825087cb16c410183b719310a3e05a85eb05a616c40ef839312aa18e431a828f03ea32d410e8203066a21e419d8251062a15940ce842507ca332438e4cb98bd616c445082191346328c13b818519aa32e466bc29303ea0adc1844cb983ee083465c880099ab086405280a319a70e0c5054cd1993a282a664c4e715b522864508201196208640f78cc79246202a450c2191346328c3df830d06b609dc1a8836311420a4c164838e99733324505421984ee328c00881ef13460b94149820d04321f2449187bc843308646638277194600440f782e5052608340fb82990bc627f41c2818511121fcc3fb88010b62246427384f706c21c4455586b68433331c0088c9104ee0b944d18ca30526083410c81f71971331e6518cc6999f16d43e44c9b92461fea2dbc5b71821296613b8ca30532004464880171416296464d4ccd97222abc1e58a06999726a43424cbd8d561afa65ac24d142f08740fa495585320a4c2f181f712a916de1b18a0a83df324413b8ca3142e268c33185b7043207bc0fa81f7196a325e64b87fe996b004464882771946285c4d18cbd0cc616dc10c8a0b03de07d40fb82990bc616d40c28cb5199220044fe88830fda0b4c4aac639089e25540674cc986c619e466486a50fda0b4c1c986390e5e113c29b85010a961fea664c6670fe60d8c1c2891906c21cbc341871109b6180c64c84290d6d32d6651827703de07d40fb8c97998e22225cdccc712e916de13b8a1703de07d450589a31946198c0088c9105920b9414782b911f206c405982e7019a06640d881f503ee039c08b838314b2005c21d83ad077616dc64b41ef94160d8c50b89a3194632f4331801104ee08740f7823705260b2417288f9036202cc5cd8cb4998b0d6c5d84b9b8b6a2e6a65ac7ed0b6a0e4c19d825102a632d43c34ca39946282a4d1c233134532f600882770cc61ef466286630f7a324413b8293043207dc3e885ad197a19741918cc781ce0662662c2c905ca1efc1ad835119870d8c1c74a17942e282a47ac011134a0bc447a4cbd85320a4c2f181f70acd328624a8198942f328c00888f90362328450b89a49943198c65188f9194206c4008827703be327c65e81f705260b2415c82e5016602d465f8cc186c632543de8ca70f7d32561b182010fda1ff4619854f0726228c43d8875044e0c54300833b033a325265fc7d104021ffa65ec66319463284008827706c632dc2f1829905920b942f587ff194e204a65dc7d118461f3a65bc19901ce32dc6118cb991121ffa65bc8890ff932d608b871e99671efc658c35b17b532be1ad8918995b20442d287ec9957329c3de8ca9917a1ff2650c27706a20d5c0d88ca3002232441738ca1043132966528392994f0d6c1c74ca583aa0e3c1ad8786994709dc0088c91011a020400b88d911060d5c0d88383181a0b1414885e0994309dc008820914c60d5c60681b10165086614c85f50431326e15c8c9a993f327c2d085b110d1327e3e8859b0f9d327613b8011181a0a4c64dc2e50705) (ReplayFast.packedGroup 6 0x13bc553c54b10852a8e4238aa3137b1fd446b884304af13bc12b48d7888e112c2a545f9810e04840cc41318012178c425813111ae1a842fc884309de20ec52489998402308a46bc447089a19440b1c2f70fbd04c600481630bc6212c2248131109e235c4c9884691af202446b865906a2089c4cc48d7993a210c34d8c208263002440485b50bc6112421e84470cce19dc1ad87f515ca17e42a78a49186a159410183ad193a198c421883b0b3e123c41588d709820ff4266883f00921e440ac8ad5026117e65538846873f080412740099096058c004839f0f8e17e4423859d0a9e178c21e8a490cee196433586690aca00a421486ad12be1ba44de8207045626641a849bd805207f444786b301a626f441048f58d3a27fa1cfc84b02c61f1c3ef8417001217e442382f30bc610642078a4903ee0a4c5ff8c97101223d43fa835f14de021c1cf4ca382ee1cfa64bc84b05e611342238cad0ca12ffe0b187c710961f7c17981f705260024053863f04ca00ac46d839f86ae05dc12cc1f50e7d002642587df0f8e178c0048bff0fea0bcc22684470ca2170c4238259043a112c4ef83630d2e213c64b839f10112ffe179844d088e19442e3882b0b86211c2cf82578cc620ea004c7c710961f7c0b18bff0fea18fc179820f082e02bc053829304ae236c004818306ad095e10785e30892111c331808710760f241ab8177031e1cfc195823304ae211c1fe859f1055327e0c7835697ff08742f1884b082e1f7c5ff884f0cce24641ad88090d42210c27784e5081e10641af8a6f0c7e1f1c0b1830d13be0ce41b1836f06aa05dc65485510cc2036c65a8ca30d9e04dc64f4cb58892111c52485670ad6211c2d983ad134620ac1fe806b0e7d32a6207841708321f7c2f1891906be29bc0b1835502ee0c3433384f309de13941ad88090f8e10f439a8ca314920c8c423872d01a6268c340873f00362402651c1fd040a1aec0978c9f94a61e425ffc43d0d3a1a6c404884306b619dc60386590cd613cc18f83210e6a07f410286bb1363034c19c425984b209544d849b986c61a624aac679070517e62e185f882c71f7c4dc884b0bc6105c20c840f04ee0a1c14689551362058c34e86a1109e210c277883b0cc61fd448c835f1951058e143854f051a0a2c13b856f0bc610f44048163091232442ce86630fea24dc2b28677180e0814214866b12be267455183b90f8e10f449b85650cee301c0fe83ad0cb219ac1908c410eda039c074826304ca125c0b3879082c7178c0b1883b1012153c2f18449088e16742cf856510560eb41fe80730f22327c3fa835b17fe280a64fc83b082e10642078ca3173713ec53741638f8e168441d854f0892029c2238aa30b3e15943fa882b075a235c1fe81630656059c1a5416382c600b403a4955909626e42f1863f12aa20246568c9f173532b62cc854f109610f4225844d047e171c415859f0aca20ec1d78c910cee246460386590cd6213c39a86970e120d8c19a8391071e0a8405e82dc92ab0a1c31f828d12a927fe225844d13fd32ae18a812f0671327e333856f0896173464e8b4d1085325e2e3882b0b3e325c48c4aa7889a11242c649b9908e212c2f18419081e17ec13b8287051a2a9c3e385c3089a111c32889b9109e17e410e84170832103c64f836910121a8442184ef09ea20ec654ca6f194f06540cc817702421cfa64fc919082e10642078c9f10861a84404835b06ba1fd45378ca3832a06640bb811f0e7d327e277883b13be308a64ec4ef0cee325e41d8c9186b6308e33187f4954f106420785fb051a0a1c4258277108e178c058823f047217e431f8aa7173730844274aa7908e212c2fc85c1105616d4333867712aa20241b4835b0d061cbc3fa84db0cc620ec1d884f7166615943968a8f855e21e24aac4170832111c225840f0746152c1a68843032a247e27a8a6e91eb2fbc19e863f0c110ade2cf87da851f0044059821982ea064a066c28f114208644d1801104ee328c0f780cd056e0d441ab836311060e0447a8955154e2a3c40987ff041a0a4c0fa82c9043a247a547c1ef0cca17ac0088277194607bc066828f1346086445082b706a20d5c441838112aa2a9c05a817306c6077c1068cb5052607d44058807059208740cc8c97049a04541018789151e18144bb833a954f004447a80b506c61efc3e887bd114e083414981f5059208740cc887919ba159a4aac01104ee328c0668351070223d414789a30b5a296215bc28f114208644d180cd04ee328c4aa8957041a0a4c14d81f50bea0adc5538cd294b316d43e849578b6a1ef24aac28f0432268c651827712aa18b44ab820d05262a9c66849578c5a0a3c45089a319721ef24aac28f114208644d1801104ee328c06689550ffe16dc47a4955841a0a4c14d81f5059217d410e87d110da204c1b4891f92aa2e6c3cd48f585ce17d414c428f819a004413b8ca3051e0b944d282990526178c2fa81f7041a06640738cbb12ea1ffc61187fc851f328c14788f50b6f05d40ca428f9416328c13b80cd051e247c16483630f7e16dc2fa829b041a329c3de491f84ee269414c85f50b6f33243e8428f851e16dc505428f851e033413b8ca305320a4c2fa81f7041a204c65887fe8b6f0a3c11f80cd04ee328c16485b7123e0a6c2fa819910d2045465f88bc923f0b241b181f7041a)) (q (ReplayFast.packedGroup 6 0x5dc505884a860f17ac657407980f2206c427812b026208fc421836306d20c1c40448438cce0024224844d067628a4515481b801204c4316844b089a2994610869906c60de44fc86a8860f0454004862d0162029c1834079801204c408a823f0c5a02c4053807910360c1e19f839d0656247c183481b82ee002411f862d0162029c18487df13fe1dcc1a840798832103c1a68009026204540bb823f0c5a029c65485f7107e284419f881b065605a40b68843005e133403c4a11801208fc31680b1014e0c2451c47458d6a1b640824131826217ac0044131881e105c20c8a110fea00242dd87911466213c48c835f14de05dc65788090fbe08fc21e88bb06920c34098836314161cfc00d8ca9107e04dc19c821f0e8a18d431c86030cfe109c09a84a49467112c226830d137204c2508ca1114652d665378aa38cc613ec41d4a3386a208fc00484490162112c226840b0d32165c42788f5108d1dce004862d0ee602bc0538419081e20640438a3294231e44004823f0c5a02c40538363069a28444048309001218b420b8419081e17dc53881c914de05dc51cc7df13fe0a52508c3630f220024224844d06f222ec42786671452211c6548597107e08745ac48f5844e291a46bcc9306492236078832090971cfc043811303311d1e2a981ec881707cc11c4131911a25c441f400991ae11342238009109604c4324864d08161f7c42187910592112c22682f710121a9c4dc8b6c88171f7c004884b088e1134098864d05e61f1c324869b109e199c350880911ae1e44164843d11ea2a8c1ca8b2512322c7c21681c915821af436487470eb2102c27385e90e6513fe51c8930881714c441d84ff17a6131c20584dd09b620fc415868109460f3430948f58012212c223844d0262193417986490d42202446b84170832103c1ad835d0fea29bc1a58cba91af11342238009109604c4324864d0592105c05880af014e106420788d70d421a6c404884f11ea0c0c1c1892919aa0d6c53787f5022a28440cc48f5889a111c004884b11ea1932551c4470896151a46bc7df109604c40048447089a1934324884305ee1a9c44a82f710120b24551838e912b112c22689b88c8b0d6444a425780be1b0c35c41318fbe04c412b87f511ae19125e9c449089612ec25748d786b6330a36bc9e317a61aca322c13104ae1fd41ad80090ee610f420b80af014e1064207884309ca13cc27a84ef14de191432c8669063e0c844af81f7004a1b5c5d782c9052a0a74043881901a2284c081836311351916098859904ae1fd4425884306b619143e385c30b8e211c415854f18a2235c62646458262095c3fa835b1096210c21e8645108e310c100831f064a237c01389e28c8b1664421843d0b8220ac6218201113e31444f1831e84af1f7c20c8417081e04c412b884319aa29bc004884b088e112c3228cb493f31124225844d098612c409589f90675330e21e8cc3109e199c1b489290d0a1a0c48c83910ba60a9421684db19a5335621e835d09d6330c427866706d224a434189190722174c152842d19a72b0405e88c099a31dcc05780a706ae2064664c087032132ee0048c9f065608541068cbb0e7d327e3b980af014e043408f88190e7e083464f829a8c8b19142a54cc38012212c223844b089a1a6c32786970592330a660c1d70d7932d665a820d042a1cfc0868cbb82ee311465cc28906ad32d63b980af014e0a7414a8087103232b608689a0954732445514ca3844e0cea48fc283041a0854651835491eb0bcc3ef41318b3200244258447089a202409887c70b86171c17e88471056193c34e86a1109e210c333854f0f8e105c20c840f09de20ec47a86630fea31443ef891f09ea29bc6268cad154e31fe1088c7e995b103c20b841909ea29bc2a7843d01a205dc072812b195a0c8c0fe86b30d6a13942798c030a0e2f42656c319193b19d450e4c4d887a310c4f18320923f105c20c840f189a2a9c087891e989b0844019829c954f1dcc05780a70e7e2064104829491eb20ec3338c2311af13942a7843d18a2235c6218c070cee278c18f866103fa035c40b48d78cea0c746264163841e2642098c8090012212c223844d02c604c442141639012166442588f5109e199c55381630f22235c09b85991012212c47a884f0cce058c3c888d7025632a441f48d7887a0ce419d8bd706de0dc46138bc516b6093c012815882c7212c404816311ae20fc64e87f5067e32a40958ab1067532a6224844b09713276224844b061a0ce409584b1097e266246bc80902c623d442786670b3223dc1b788d70fea0c3419c8c9d108e153c330849f893e160264ec14d0b32170441589231939235e19f88d6993b199c21e830d12ea0e7c1008ba10672014c02c80d3184e1b540814aa7843a089c553884697ff12fc2574aa7889211342cb488d8892112c4464aa389de20ea4ffc20d042a1cfa4ccc923107504c6350813091af199c55888f68263058c32740098012202442581310c7e178c223844b1842213c3338c9d154d190e28388f7094a128c19983df049d002642585e3001204c431f8aa30c8627fc42746438262212c2f1863f12322ffc41d88d7108613d427281311096170441585e30012166457286430c7e0e1421e89990ace15b42a883b3075e221c39a871506c222240698c9793a620825ffc4470896) (ReplayFast.packedGroup 6 0x2444197854f0cfb198433e857e9a8734f46a083691a7d350628387c906d22d4432c8335199215ec3434d3f8a0e318a69ecd291a7a34fc40284c5101934fe0a68d3f098a1f2c69dc5a906d234ea69fc7c306d222c469d4d3d9a0e053467383691a79244e48983529a7b16ac69dc2271146328c43d831512121114308850b027e1b743708b5b1a731b341688ade9a6f00940f086d29a6b0c3c18886d2971f0c7c192830f06222e3a699c57f0caa2aba698c10b02361f023f7c5ff0fdd34be27d87b29a5b069c2524d2b97c20942694c4ef10a9349e2778850913f227c2b44d2582ea064266acbf919a9348e3d284f1101510ae215871c9a43030429d4d1f877e00fa68ec2d10729346e48981929a331d4c30a4d178906034c2534d1585e202ca689c54f17f534460898d1094c307845304d11820e1f02687c4bf0ff119ee32a867b0afd343633187c89a1714d41c84d0985ce0a72683c4ef101534161c7839105a21b8a681cbe104a5340628484a8954b0d645fc8cd5164a2a9267fc0b70dc533f61e687a899f711041c9840f15420b2c1e6872c95430e4c207853b05a22a825cdc04117352e1616985bb170933e6007817713ba02ca67bc083002d33d627d8cf38cc6214a674c35d19d133c60e78cef86ba0e42676c7b319d713ec4294ce98722073c6724ce789de1f22672c4ef0f5d338e333868299c3044c033816899bf044c3ba4cdd81a61b4a66bc4f50f492a9666b839507220b445524cd7837e073435c4cd598ca235a5fcc31117f1334e100825299a32c8c3e047278e4e1bda5b3c5d30acd0db61b68b669993141c5c14a9588822a5246bc8d7063d330e0fd86b2997706640438762992f045c64b4cb5875612e2654c35b0fa9329e1ad87bc993f31f43968680992f041c089876299270fac487805c9847003400b8c22992314a434a4c798a4a1a62626c691095616325ecc5c317b1308e00a878a984305b40b8814500da02ca605c365059e0e3a404c00d10110016002875697a70d8c2ff85010d2d2f1e0378170973701bc0594b6d8ba62cd25acc1070f4d2d0e28c8c4e948312ec52047ef8b2e1fbc2c74ab583fa1aea553c35b10152a8e45680b2949b170c4254a398b5a16cc41a4a338b8a164a517c42907cd28ae34f88fe93ff1a7c4ff4a11810606624ffc37911fd27e60068015002e1d7a4fbc015001a005c3e049d5863e19d42b349c58c4a165a4dec4470019266600a8017075125ae45287e69253005400b800d0eb9249607a87a0923f17042c648f589822712477c61f17c9236630f85c10c9123561ad832091430efc24b48958086011c25a4883834e056a427c0e70831212e30f858e908f08043dd483f978e12ba147c2d307290026004828e819b0024066483b80122282415c00911a9206e0048c7883df00240f748098012302a395c0090e550bae00482ea801b00240064015801200523fac00914991f7e004896a85cb002417240178012005a3ecc00911051f1e00488ee8f5b00243ec479180122752173c00905cd1dce00489248e7f002446c40b3801202ca377c35b102111362f58566889702341498039033111261ad87d6888f04841e0c3c1092d10f61af835b0f4910661d68496848b09140ad440f884e14ea184c2d71639096616b839284ab075c057c2d70729029e45d835280f31aec39440098012213c057881b10110026004862d0cf2096435180af101201e420c84470896103c2fb85eb014e1fd448c835f0fbe1eb41778547124620ec25d84c7107e20ac12a88471346329c0438aa705d3043c4d040a7815e202403c833d001216b42f5862d0cf2199c331883b09f61eb4053832b01ce043408f8c050e7e0ec4245882b05d2211c303854f1452307c1968660814f01e4053840f0416083c1098b430e7d09664de89231076308c12c883f015e202403c87df05de2214184441786e228ba184c449089612e409588bb10950966057880900f2198c3fa87df05de22143c88137192d09564b48008826300143778206815f02bc00485eb087a16b433b86590caa19a43358565026210a41b28367172e23045878394815f00242f5862d0832103c2fb8079089202bc226835b06ba1fd43ef87ad041e32442d6883b193e0cac1a0879104aa26840a3877319520b2412e883f0b1a211c004844b089a33441a686990c6a28f4427867b16d5095603c820f193e0cac1ab8295053605dc12a808704b101e603c87c6826300242f5843d0b5a0cdc1c7839117ce067416b82cf0852230203bc07704c1044605b83ee816307844484079801223d440482d300f21fd41ad8c111252225442740798fbe029c11f80090c5a02c447a83091012044403c84170832103c4ff813106ba29bc3b9835691eb02c411f891f081601e4469884f0012112422688f513ed247e03c83569087047c664411180f2105c20c840f026204441af8a6f1086064a425c8eb1041210e20c8417081e04c4088835f14de043c4cc41118fea01e420b8419081e0444551819314dd044620b8419081e04440868b9b107504c600485eb001201e448c884f06a6234c1b18c0f101101e603c81310fea105c207841916b1206e225844d06f21a62098c0af082e060c068840f083229bc004843d06be2e54275830d063e319455a882680f3112422680790fea04c41b189e11456277a098c7df0262)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a53bc64310191ac625f84cb101a20141eb8507127230ec44885ff10221ac42e1858c8223201c1d685b314ee115c46081110a7529de2d989149123169c1e684a909460ccc59846458d761b3a1b6cd3d0cc634f43228d3d1122017c1b68ce506d213d43d181170cce1fcc6548aa1019a1dd400d80670422021c01f83ad077e1fc42d98b510a0a255c341865d06260c5448a88170ac90db61ad836c912312fc322ca77091205341ad864486db0c341b48321176e2d9463a836d07220e3c5ed80d303ae0a840f08025112119161b4830d06422edc5b2864517b6034c69b48d78d921ae45f988d69a7b017c277880b09ea1ebc672835b1a771fdc68587e09a6709dc5058357181a06c41c14d23841e0caa685c34119d3083c66d4ce78c1a176a4b3c59d12cd335e0f0822e9997040417f4b3f81e22cfa63ac44508861a1a62ac21104c903961718c7480bf039402f86df00be203c5d887cc81cb017c429880f0f9a2ec43fd84fb0f6604543f280cd19961f040bb8a1301ca0d5c0da8c5499970454591413f86d216a4250813e97bf039c08b843d111d138e2d583cd17bd0586665882080bf138c66b84e30f7e017c0b08117092e29f41d68c3f8b6a08044e489bd8cea15b20f7c35106a607bc13c81791379190e186895683df190c0f787a6984f0d4461f835689c7017c67384e30cc629de61387f888af29dc309872d0eb2115c35e44e399ce017c27189a98cc61ef2271c05f19ce05842714957866e26a439744e389ea198c0a68ce906d21e8c3f987fd12ae3394654872f0c8607bc280850b0eea138c25784b300361fc41e5812b130a0cec19b8315179533a61b484a11a75339e18b8bb1194e339633383691a162d4266ec6071a6533265b18b7f0d0530fe0d88182956f046455b4bb186d233125c2c21f19b92df60bb8c5300292a7e11385a90b0622ac1e58b7c80bf017c68349ef844e29124a0cb2b0ad123b615082a510772d7419a46e1841a23b202fc05f06d20614674405f99ca017c1b484ef12722142276c2031a85017e02f811509de1f8432180cd1975138e1ea84b70256250202fc3691076017c3e287c90f961ef42838d4119922d44336866f13be1a1c15784ed153e1cb45d88b8a80bf20ec02f8369107221443fb850710e630fc47b8d3f170a277c343866d0cde1b8202fc3691076053427185b500be34f43fc87f30a0e23dc69f8d448a6f0abc19a44e386d205341ee84e30a6e34ec42e483b99ce13bc41d494186760cdc10e865913dd20ee1b4814d093234ec3fb885516ca277c3218975043e1f8406986d31076006c3b1405f86d220a402f87f08c87041c550416182c2190c4a087cd0f66203c4208aa50dbd25060b0894119ad33ee113896c9283058432184bf099613d43cf87ab0f621ea41b4850712822e144398c3f11ee2424343866d0cde1b8419a46438c8605846764cc185a207341c9464382c2190c6914bb1838a3302321c16119ca0da4674416182c2190c3e6880f06d2331436fc6630ff5190e0b084cb097e1b7c3df880d0c8629f633187ec8c8720142df86671392080433a856d0ace196c32146df82c212fc36f8c270f951b7e3318c270dbd1b861118a7d03ae33ea36fc369097e33143fc44cf806e0f120b0c6df101e1f341b4885302c2199c34185ff198a1fec08a832b03ee133c53384c510b612843708863043a0fca267c8530cce1a0c42084cf106212642df8a21166e19d452d46df8dbe339a5acc11316b11b7e683836902c219945d884c50dbe2144613c50716a51b7e5d884c507ba04540a685370dbe0caa5d8c115099e13bc3f0832b042a08343b18aa18286240a03cc07907a1138e1ee856f029a33243fc883d00bf2ec44ef8223043e08044ba805f01e2040416882d3071a1abc5e584e3184e142c3368aa09a7b08041d889750ad203c408084ed09c6195455e8b2a9a7313dc5b145379a7e33220b0c53702c205943f28b23019a240c3e04d27885a15b2370c369066a24241b4833510f2093432c8a1d0ad20b4416586830ba60ed44fd46dd817e1b8a250c2270b52318c6518879094104fe1b482271146318c651887b06260c540d48611027e1b743708d390d5d14de29b8d269a4302f46904d2782c205944818d270f4e03343eb4d2796461f5a54cca9907cd14de67383690a6e12642678d271a7935262ff821d0b21349e2b783dd199220e42838b510cb2195c5c2833509461a1c42b821d079617fc2e085909993332447b844107a219b4337872309da1cca29bc3690a6e34f253ecb510d0e19b42228a7c8a6f14dc69346df8b6a20f40fb805f05a20b2c3f1872f042a0834285875f0d721b2406886df027e0cdc32e8b5b1a870edc2b4405f8b6a0e4c1268253038a075c11186b90d86017c00e89528a6f05840b284c50a6e1cbc3f08501120603345918cb48a6f16d429b8b231a86140425c83cb1a92240c06687409a930ec429983e69a87242434383350bfe08742cb8903019a0eaa29bc72f0a0212e41e585b50fb6351c6a183e707d614dc12383929a8716d43ee87db1a8e350c2b4865516a1351e1d887da9a87142c28283b10ad219542a884ed0a6a1a0c3998393166e0b443644d3d9a7a141c6a188450f9e204442a836916a235165c286590cda19bc2768687066a088c3964d439a7a141c6a187bf1016089c2d4847d18c6) (ReplayFast.packedGroup 6 0xe1402f894b0f252e3e5c7889e9a7f080469f889e9b2f01cc4734ae186ba2b82563cabd0e662b1c64f489f8402227a6cac335066e08b41158976966f15ec19d45638ac62cda6c9c1c919dd2dd62838b749b23015c1f64d8f8bba0d5a6c6c8bb09c12db648c842d09b62db26aac0811aaa298a6c5c21d067536262aa857c978704dc5e14a47843a291a6c3c10f02421f026c2c10f0031360e205849697872f0c4b84d818be22e626bfc4db0902128a57dc4690bea2bea6bec3b307d5352609b8b5d1a920cea6bdc0cd1671228608d88a09af30b4469e4d77807a0ea21b6c05306d935d64e08c73184535ce08781210f1535c618585e09adf0cac01a81989adb27ec3d84d6b8be21592093c177069a049c01c8a629ad3130425b4d6782ee1d725aecb5d12e1359626083d89ac726b40ad805b00aa2a526b0c62d0431357e2f584f71abd337e0ce8ac10cb20cda41dc0ff06b2223a0d2c60b044620ea0d1c1a50346242419b4cc992221f8a371c391071e02f437140b1863a02c2530c35914c1259621f8964944316cc5104c5998ea332222bc44508ad1b7621f86dc93df033462c45a18b4227ba40dc69d1035336e08a8cde899f0cfc66d440b886e133a15dc2bb081518c62a983b10aca18c41f74d5386220c826a5c5bb04a1350616b8d3d839a0e525c3c1c9170d32de5ad83368d8b2d941c8888f1a822f6a27fc4cd0d89086610c8cb70ffe0d6c42484ff047e0da452d4cb78432358252dc6670d06252c2988cb7071e0a9452d4cb78cce1cbc341838f0722144465b430785c602ca10cc30704313046189897684330da410c85ad0cce2af439784f70d06180c3058259154a03e407585eb09ce123c5958564954b2b0c26d88c084b3074412c421989fe19e41c286a506d22a9410c45778cce15dc3414aa58b5a13ec5528ae18f46354c3ea4aa58cce252c27d86830c161cbc28084f714522af411f83410bd6139c6ae83b119d213342a445779a9619da10cc4ff06d216b427d87810f0e1e3c333823f14521a0c27b87990bfe182c3c280cd15ba17ac2738d5d07621e342e2858f046a08642bb46c580e634f227fc6c506b630443e8884915c213fc5524ae18d8a304442487d106b62b84552c6c5182221243e88aa50f361edc3f480cd1a9a044c083801898230da460887c506b6199c27b84e7071e0e445608b968d8b1b143ff8d6189f6353e3db87e9019a2dec6a6c0cd1a9d2a6e5098a9a9a0b34143424a9b9a9a0662362cd611536199c27b87c5114e139c6af83690d061a14301860b0e6a1ccc3628bf307260b5c35e8ac3035203e4030815a9ac32a6c3de87830cce229c33b835d18db1eec3cf8c6d166203340cc80870e9d2a6e33382d30b6a19e41c286a512960da434285010bd62a6c31c4d5f876216bc602856501d603e4595496188fa04dc19d8961094d35762b28b330aa621e439986f3045d35663798d59066d2fce0e08bf294c30e3c1c882d7059e298227fc391164a13fc5824d5b80c6033a6acc33b062608ba6abc2030d653116622808d16f935561a681909aa7033466f8d448dc706843714b0583822c126a8c19d0dc5353e0c9819902ee353604380189a9718bc1c74d45819a06640c9808702ee1dd26a1c05b04a113fe27f8a0295c32c7c5018ae11261259602a805b12c935060ce80b09a0b2c941c881a11a0929de5ca8a769a7f123c1924c198b8e0bac60c80b29a7b04540b84d3780da05c266fc10719bd349e04a81da99d31ea467487da9193171c4644d2388fa2f72672cce50427083c10582130e8533963dd8215041a1d3a65bc0bd054a22025f9c1d10d91252e27787e5070a19e4277848912961fec69784fb019a2c4c06689a119a10916122833a959f03e45674bdf80b616fc1294bb784462f125bdc10d023e0062598c79f0f760334086811f0e9d266e5ad8b0687d30fa41f785a707a5252e4a5899b10152b9e156857e95432f840ad49e393c6121c3304a778642139c57349838aa2176a4a5c94b10a62a9c672494b80be0d6c277879701f60c8432f83251296158c65749578d5e1b04030488d862222323f7c15d16f60e4a2bbccf90332021c3c545178cde1414342449d8852349a02fc05f093a260c24e805f102a263c2448867139213d427984e50f721f4c186884d029a0c845b48bdb180e07dc10281fd01621fac5d787330da60d941648b93172e1bcc3a480d101ae034c690886d0672033428b821d045e1d542538067079a09942e388368163009441080d30161127602f8cb686db01645e5411180e60ef401f40b1871e0e444ef80bd054202c202fc11114ee1b7c53b8111101e017c1ad836d093a218c186866706d2255c3f7449d90820d6c33383690aee20843978c35093a296a53bc111101e29dc02f47ef86d22edc341821d0fdd15de18683690cc22edc2bb868294ef214c420814d09f61ecc0f787fb0682045469187e483df0da4186835b104207bc5db4a61837e235a448c20904660992358c1f717b50db61868369097e216c4108bb7027604f4190838f07222f6c01282a1017a29820f7c38f07220c8415080bd033a03fc37141119a7a198c1b68d3d00be1fb43b58bdf0d6207bc27a87a512720d8c27984e5092e04441df87d71416284c1d4411192720dc4333850718fa2d3c4028891022107be358880d14ee0d8c27a87a503de)) (q (ReplayFast.packedGroup 6 0x1d46c785fb0872065203ac92100ea047c0c9428d88de171c1488b6080eb065401d821900ea1eec490894b0326039c0868743190a0d4c1b1872f0a020a3423484370a8e0c0c2e3884389821f8c1488049132d0c0e55287da852313041fe8ae10fc50a36270801680eb24841c2814d047e01d408f8191023e00d459e40759242064c086874300ea06540c98921021a1d0c64280e715aa16d46468667157a252c1c2835306c61cbc34185770a0217fc3f38c0d051a020c2708a72851b0d8c11f8091060611a432685c116e2351c248407583e20d5a01dc219052200ec421879f0be617d4537807502fe0e1433c8921030223e400382e7042a252c146829304ea02cc23a891c851b17cc2fa8a6f02fe001c17385e3051a00ac20e83510582188413287b50b8e232e2cf87a8908717cc2fa8a6f00ea05fc0a683850cf224840c088f9000e0b9c10a894b047e24141498275016611d4421802d019d210e11f8921042a0e1448f40758be617d4465403b852208644908679070a00ec3cf820f05e60a7414a827504f201d420e88f9001e05ec0c080b3010a29ba20ec00700fe022c05983f982fe29ba03ac79f05e62484107829504f209d414e8667129601d41fc800f119611a404280b31086039c1a983630d0617fc0f7864d0f52166420e4843937e0d4a03ac79f05e6083c14a827904ea0a74003807f0116210c059403b852213dc3d582191242252c33c83850b6a323403a803b11f2003c068817b0302037c17383ad07621ea42378a09053209e421d8a6e941311bc00782e714120214059827506a20d8c162872f0c9a14042e085470f6a130425087b0941311bc333808f14de1fd405a85d10c320d8c3da872f186a14046b684c10a8d00ee03a823f1242252c1c2814d000e0854482829b053a09e4173817f14de11a401d8215047e247e0a68b3c920b08540198b3c91f31d6c1068d3280eb16d464684f70f56252c47c8469123e0fe4068807501be0eb421d40df89ce2cac2b48bc10ac901d60a689210f5623e448f83f901a2252c23485b5191a08fc33384f7086e021403a8a0901ce037c1b4872f0d0615dc2808a5b0f6a0ec43d485c1120a0ff43d88ae187962f0a504c38519722cf248fc94b08d208fc4908385029a08540458b3d007700ec21d48f998a6232e537835306c61cbc28084e09087232c53743f991f21d6a148c2191242252c06683f90bc617cc2fa86670522210c0bc817502ee00342108ab305ce339448f8293141220640738475019e01c46418740923f05dc0668179001a05d4146808106d22d4434183510a0210842ff8363075605340598147058212e42cb89f90eba2f0c09b8b36852308fc2fa85f30bc603344908385029a199c421817902ee00341d585b506d21a0c2ff82910332039c2bb8c810eba247c3a042918522063c59e4843832a0a341ab43f9819a086449083f9108605e40ba8177119233943a78a8305e60a5444b827908422062421c667019a252c42188eb0d0617fc6568ae101ce064a570c74f05e607bc3a08aa58b66107633a8c8087f30da43338921029a1cbc34185010bfe2a942bb83f918be10740868c44883b210c066875d108608fc1ab80cd075609d411c859687f3199c34185ff019a252c244817902ea05dc464875d0c320fe421089b715f617041e343f982ea23240bb81790cce1a0c2ff872f0a0208fc173841d031e0a6440c8475019e19342a383f900f52a9633384f70b6a03e40758683157a123c52dc4e7122a2cac4af8cc30ad11076066817702ea23241d586670d0617fc397850105ce104420e8a0906a20a6404080b30582051c2cb84b90eba12844fc4a098e3e2062464c007010e085468445778cce1a0c3978c350c1a199c55e8ad509ee2a920edc0cd0eb904fe04c88c90f9204fc3d78793070a076c5538d3a83b7199c464813f06d23664298857703b5232604c8d990f2604fc3d7883906d214c41c286671a0a1f8455387f7022a073606689a1197504fe1b4813f06ba15dc0e644ff8682171c6cb41ef88de171c326413f813220e41b48cc10cce0d7433b8c0707222c9427585f1037e230204cc369027e07bc6cc84fb176208641ad80990b66296c27f8c6d0f7913fe1ad84fe81332ec41ad82190a621cbc28088c90132296c50484ff95c201cc2e3834109fe239c3d048c986b6153c63a8a09198a13342e380731192315c1e583ad0b02237c10e81f704ce09941a082f30fa933163f8834119d1282650487c298eb19d42cf4bb18a62199c383cc750e5e1a0c383838e839b31d41c78391039a06fc4768880827f07bc09f8d98951f2d6c330413f843213ec29885b518ea04fc662809914b61cbc2808a0894b71ea43f887db022a03344d08b230e810266333868309ee1cbc1d8891509ce1a0c6b0809918ea358428685110d6e2cd439686e71a4e0e4a0f7cd9917621e3c29881ef0f1e13ec3c086670f0635843cd85310f0e296c6ce872f0d061e1428085ff05e62a3c3c6846f0b8e19342f98c5f18452a3e33384f70d061cbc3c785b30762245454786750b3e139c04ccac701321cb2547c3b10b66143433a859f0aca2a3c6ae4d9d8f0a083c5414bb1870a08fc1a58bb109f61e1c3c28781019a2b74195821513421e2a383c2a50dc5076e341838f07220a9405e8ac105ba1c1c0ed4d9b801e001c3c54d998cf2) (ReplayFast.packedGroup 6 0x2cc3ec8c2a836b06d449044658812025c1d885b309ce13dc1c88c0703a2257c35687250e6e0f4c23283e68bc3025c2a7859d0ab207040e8838f17f601d20dac409036a1784420840710c9178628f81b50bc223d451c86ff0e8e353a2f0c1b5012e21bc2f08c0f109221a443d88a319460e3c58f8c8d054a30422f0c86f0bc21bfe2f58b0d080d178604b838f109221a468985e0836b102404b86ff036a1f3442087518ab207040e8807505960e3a37fc62d0812126411f81b50dfe170c30f89930b1e0f2c5a2821d0ea106d647781b48ea3025c2d983b10ab20cec0a983ea8dff10243a880971082153c2ce838f17f617820dac69b17ca23fc37f86230a3e1a6c1ec84b9008606d444c80b28ea3102443147018e0212e23a3c1c90ab11c066b284b2880f025c20346ff8d362862314c313110d178604b8391071e07040e888808bbf2eec55c458595e6134c2a44577826e2f0c51e833b088214541508750880f0e441c781c1080d156604b83908813025c44d440789ee139c5cb409b89be0d4a04bc02b01360d8c04b8801005613bc43380fb070a263c4268a0309ce13dc27d830f06221ee4498890b00520eb453b888710da1fac2e88afb18e6313a202c61f0d310fa622180a487c706ac6964387833e2b8a148c1a70356244204dc09701360d6c202809b012e0d8c1b3836507120e1c339835b06ba1e8c65480cd14261dd41f187ff0a62006c3f9802b080e1fe423e8137122226b40ab815b0a0203ac148869907d21c8c2ff80bb00ae18dc2d183d0880f0d6c1f187ff0a3e1a642ff85eb0b5a18d204dc09701362804202c4ef0ff5026e04b836306ca0d9c50087f301361ffc1f1c69b11fe1fe409b8a6b12210bae2c2857f07c60f3a148cbbb16b60a4433040a5888202765c1883c813713dc2738b95172e2c74460403b85d600ea04bc0a506c6025c5688840812f00ac426844108862e0c41e8409080e101404e809b012e147c34c8b0b0ab213ec3d545598ee20d4c1a88175057e02cc5058081165e066220ec4df11850e0e13d827f002e284405940a589de029215cc5f511910296052835d06c600ac1a882b906c602941a8835306ba0e1c015814d06ca0d9c45d83830f421ecc13c82750ab21ec409b841d001e05ec05980b50d9a1d3448884e70a291076052835d07060d8c1c3814d06a622ec3d087b306a209e413a85590f6204dc23e8a0b06ce0d940b9838900561d6c003801b042a107448885fd07d2055c0ad80b501ce012402b80b3007e1ea40bf83bd14dd156628f88ff0d321a6c2ff86290f6e35a43d485b9177912862d68ba28793004413d80b287070d8c052835107120d941b38383079209d413c813708fa0d4c0ba8c7302e600ac48885fd02ae039c07c83e9016a02cc21cc94d08410fa636686b90d921d343598b5b0a2a0a443358660879304dc1a9817306a2244428085fd02ae039c07c8c2f03be09ec00486b3016a1ae21c1c35302ea284c639814d117605cc1a8835d0bfa0e0c5058279058a2c4c66842c59012023416281990a3e047c65a43838fca1f8c28f8699057e177c1408a730022077c05980b508d61ae436485470d662eec260815d00a21f6a162ca7b0ebd0296052836503a2070403a42b98fd61ee4505827918e6284c6278755011a29ea148c1eb0671029627d80a505460e520f7c501147902960528ae303de02941ca82d102ae0574567809f06660cbc12389770dfe301c139c2730e8d07be05281ee851b323c1ca41ef872a057427380b9052102961b1828d0126069c07c80eb072a056c27b82b909ce039c24780a503dd0ae627b84e70572123c59585eb0b5a159215cc23f05ba1c146038732851b0a340738363070a05341ca84e7057208fc1a5832b06a209b40fb84f70d9203e407588c117762d6c5e5855903d90ae62738291910213dc5cb428d81ce0d8c1c2814d051a34743cf8a1319ca2cf2146c02b072a0b2416b80b90182056c2738c0709ee03e407583630e661cd43a987010d7618541398333026e0c4c27787350d76077c3998723016a123c24683e9079e0a3433b865506a60d440f6858503ee15942cc829104ea0adc0ba80b30082011413242b78f721ecc3db87b511de1ec2148c7eb0fca1fa43f1828117c90a363388b2b0cc100ae0158369072207041c780bd00fa199c48c868309ce13dc15285d3118109263d182319a8a1f5203ac4e709ee01d20f7c79f0f7631cc4e08199011a2aca052c2470492250203ec667157901d660388c080570d74015403b80e2033a01bc23103e900ae01d87a10076086403a817702ea24844a584890cce00ac073811f06061d0c2378011006e1eec17585c706d22d4434185010bfe151c0f783c9108500de4a5830308de0f7433384f70a62358456a83690e5e15dc2808ac309b6151c26087e305222a545e14035950e123c06f402b833205dc0ba817902e624844a5802b08d210e404180890e86002413d835106c60ae416082c50e5e193428085990bfa151c01a820b03e900d633384f7157a252c3dd8c8d01be351c1f984c10fce12843f1402b8cce13dc490894b1ac20e140a68a730ba20294003803500fa00dc015832b01660a7c30e827d0bc20d442f183630d060d2c273828d056e1cb2052c679070a1d0c048827f014a0e0c1a842918d061844157860f067604dc56340758076))) (q (q (ReplayFast.packedGroup 6 0x9b465487dd0faa1f8c1868137064203dc5ea833917b60d941b381e1174e0744153c30904b909b633181f284bb056c1ca839101720d941b38880848b120426d84a4842f195c3358515094907ce00487e082a3021c0a841c1810e00fc4f48a50831f12ec51f415180d6347a064c0c9060e098a0a3c973171501ee4af866b176901d65778255172500ae25d8b56801300ac004807500f620041c2898e812f08145fa407b801201d4015807b06ba1ee203dc02b00121fac0668cad0eaa047c4f7400980ea0e14004843d00ea0d7403d814709de1eca03dc7ab00ea025c3cf8ac50b6a323403d8315062605440e0838d179610920a8cac507260b2c4bb8244828f14c403a835d0f56025c015823f02a2063c07580f9029e32dc19d833717e608b40f985eb0b5a051a0f9c7b50f6e0adc2e18960831f01d41ae815103a207043d58097031e07cc19d833702b2196432e865f062a0c4c27b849109ce19d40108887196e2b6c5f982a70bb507ce03a838d03a207041ae8531012e04ac09b87b10a3e0974162418f8f461e84107823f0f6e0bcc0c7833b066e056410e865f062a012424882650cea00842cc8146831f07cc3db415180ea0d7411f87ab012e0e4c0c780eb01f209b416b82cf0bd616b40a38971066e36543d8812b02a225dc3da851f0c62085a136c3930f6e07cc19d815b196e0a8448b870505b907ce09581370f6223bc20d418f80ea0d7404b8393047e14c43d5802b02ba055c48b812b026604dc3d8851f03e60b3c2738a5f04da01440c787a884db1eac11f8c83115d09762d185b90f6a085e6b487a883e71eac15b8881054a0a8443c833505d6197c391849100422d6a0c7c4c10965051e1898131143901ee04b8ac5160d00262448665001201ec0a381f306fe0e040668185070a05340c78b3d042a13bc0668cf90f8107ce0668185070a053450984ef16261f0410a8b3c828f01ec0048147041e03340c2818f09de07ca109c04709721dda0f9c38106fe1de4193418f89de2c4a0a3c4ef06a209e413a835302ea31cc50980cd030a1de458987c113ee02cc04381b5086a101a03dc4650013002403d8075195a033404b8385029a063c1c0814703e62cf40fb821519ca1c6c2da8c8d158a327458341f38a62061404b802b01ce047c5988b2f075616d46468ac513361d2427381f3147a1d7c28f84b883e72b0c28a418f995a033404b8385029a0d4c1a881730576063c59e81f7042a339438d85b50bfa32345628b070626287427b86bb0bd22d2a0c7c07506a209b40c2809701ce047c5988b2f075616d42fe8c8d158a2dc458384911592196432e831309ce19d41d683b1110e1d042ed85ff0d261a642cb869b0a8214fc2e583fa80f710240048385029a0d2c23381f30fb201ec195818f042e07c41ab81790332020c06380170a961a6c3458d70831f05341c2834b1add01ee204814d070a07cc3ec8381057e025c194811f021a1d0c0a3821303ea0d5c10e823b031e0cec09b87e3097212cc6b488ef0b12162c03d8305189a150c0674213869a09fc0ca8c5f19ed07ce15f835118e60d4c2ac869504fe05d4005869b002e02cc182830b010611ac2a380cf08760fd403d40098012083c65680cd047e05340f9832b04260dfc1c08147064e001c3b88045008e0e0c1ab817302f217f421c89c50b26108412e88fc8873025c3ae841b0ebe11f409b8971177e0cec189822d0bbe1b045f9815702b603e448b80608837147c380438384f20d340cb808d0842146c62f432781660bc46aa4213801207cc1a9835118e605d413a827908721c7c05941f3841e32b40668531012e039c193811f04260dfc1c081f30082011413087ef04ce0b2417981c103a216645bd82c58bd63204602863909ee2bdc1db8461066a2d6c39c41f3819a106c05981f305e2298a109ccad019a047c073820f0a62025c0a6835306a231cc0ba88bb04f207cc0208045084209843f7826708462a0c16481c103a216645bd82c50bd604dc4a88af7067507ce13c8275019a104440c880905e2254444b8741183217da004ccad0812119c15f8097029a084c0f985770012028c0a385e107061f8c09b833b043a07d41a681928707317c3808383046607d22f0c35118e60e0a2bbc4090e86156463787d88ab330bc1a844678a02147c181ca3d0fc507ce1098327023e1d0c0738075081214c404b830307ba07cc1bf83810fb2306405a84710fd217ac2d684f714aa13043f18137147a055c19d8ac3071a2bda0f9c0e706a231cc1a981f304fe09ec00b8175031e119c0598c1901920c2c3f48599087617ac1d68c0488cb13bc3f242bf86fe0d4415f86988813003c00380110e85101e0668a1306a20d4c208827502ea345463f41b580ca084401f4075805606d44268075080e21b203ac4890cca06d4015884d012e156420481c103a2053c03a4409805606d43a887d3109a1784435862d0e8e1ee420488670ab21fac0e0820f1506139c603857710c2119441b88f517e22d0a3a8c02b036a213404b87508aef11f4564895112be1ccc392874907a214545c143e99526257a0dac1b507d2102404b885b108204dc2ac81c103a201d603a833b05420e3a1f4c1b50812025c0158559038207441f4838f09ce15dc04b838f059206d43bb84070bc201d442f885d08ca0a7c34d872b105d210e1e889ac8dff) (ReplayFast.packedGroup 6 0xbe46ad448d806a204442281dd0f6a23f43f380cd195a090e591875c83bb0d7437f41a5806a247c408412d8c2e1d4c279873281e70dbc0d24035806a25cc4314035806a20cc3da4035891a0cfc3cc812d10ba0cf401a886901e61a843bd83a3115a1dca079c5310f9e0d8c09b8385108a1dec5e18971067621c418a822306f21cfc43580b50a222a543668bcb178a24fc373815b01e60772096c03510d21a843bd89ff10d6090c3978501025a226439f424386c604b601a88690d4225aa01ac833091a0cf43e785bb0a620cfc3cc8845025a143c097813710ba198c42a84f704862b3c2f38363145621ac1b785eb15ca00d22f3c50f091a0cfc3cc813710ba04ac4ff886b14621c02121c48d067e1e6419e87cf0b760e14422815304862c5c55f4243891a0cf43e785bb0485143e0968833091a0cf43e785bb0a620e1442286290dca179c19d82230a1d1b96246833d0f9e0cfc3cc815702b6016c02a801d112e26b448245e78c5204b4419848d067a1f3c2dd8531067e1e641c28845120a025651e86f306720c4c2f38095059a077456f8b5b0dc91bce156821f0bcd18a60968833091a0cf43e785bb0a620cfc3cc8385108a217433188550c521bcc19c82ad0a1e055c0ad8acf00aa03ac5e545e7957e0b5402a80bf02b218e431b8bbb0bce19fc57c46f38a620e14422832d13fe21ac1b78bc504a2056c05e8abe8c5314c41c28845066e0cec1118bc502b6143e55f824385aa02fc5d1412d891a0cf43e7833f0f322114099824310ba198c37989ff10aa13dc435837115821cbc3418337025a2b3c28786030c510a460998157070e06844384243891a0cfc3cc8133067a1f3c2dd866310aa17ac51e8291034225c419d815b0486287244bc3d1152a1c8c1118bb8906713ec48241bd826606f40ab46f38cce2614515886a8bbf0a84368448d920a12342da886f0f9e0bf44ec899a891b20cc44b84ef10c6177c246848b180a17ac3f389db10d1177e27384f7130a0d8c42285df0cc20cdc2a98551025e221c1db80f90921177e27784e7125a13dc4c28363108a1dec18983150662177c37983790e7e21ac05a868312120abc11786c9191a037c0d0848f02ad24b61b1833b066a04cc09781370626177c3a483790a2624244354833912e20cc496499b89de218a496c3a7125a1dec39f49858cce26124ccc3770ee520ce33188550f32225c3bd897310c61a8443485eb0e7e220c3da8115099e07dc5108833099a2f1a4c2c37910d525ce3318d28912f198c42a84fb07420e7442a84ef10c61a8434f886b10d221bc42a82c9070a211444b84f709ce2aa42068713062e0d824b0c3b70d65252e3ef87e6925b0bd43f349218cc604fa04cc0090131247e3cc80091209245e084832a920b198c42a48ff992a1f3a47ec123022a2154004879891f30d7c3f388f58f6a232606685f905d21d72461c1a9066d226e1af888e912f30c4434488389f6215243dc3850ffa32543778bda90c3025c635428d81ea072414688d68b07025c5d445578bd616bc2b244ab8b4e0f342554105820a341a271c4f70762037a082c10514f911462df8227079a138c0f988bf0b06142432e85570aaa21e419c82b10276114242dc0e91aa520664468cd89013123433047ef90121122082c2010b6a1f5c06688190f1220bc40581050fdd20be07d89310cea286a40cc7d7101303345ac87ef819a06640c9808702ee1e9a133c0730b8a099a3bcc4dd0cc11d46257892d0a4a017a3a3c2cd05aa1b320a1c143096911464c288c10d921144357805307d91ce63308c51026b120c2408135188235aa011c02301a61aca37fcc0b09fa1b141b3834a8d8b2e5427584fd11822e5c69e46c1877e0eec4cc468b883a0d52332c76b0c630d6c3b4462f843a277a2fec24319ad17be16a82508bc314045e845cb80ae2f322c5c1f7119a09aa2c4c1370b6a08044ba80e901ee0ce410f82270d5e1c8c1e884a70cb6159c21585688aef16ac6a145598fb21bfc34a81b306a5150e1138ca30b420ce41588bc4895704dc5e18b7917a612a2233c2d5059a2302232cb390f5d10e62398650884b35cc06687848837199c3978683071e24643178b6c8813141c254440786d21b12202c19f19fd0dd61ba8a0c87eb31cc3fa438989e6257a1c1c6011b110d2e275838f072206fc5cb43298e7e31c2193c27905ca0a62185c5ad193109fe13f8350861317ac17543078c5e22f2175cc690ced0b7623e80790a1a257c443872502760f44253407988fa2444251813b00f10416090810f0f4d03560ab815b003a041406b80d50cc10b3e333835d1af213ac6c08676857f170c4c942b78b26165c30f85ce84bb16743ae42458712076210bc1a9104107ce1e685a70b01063e0cf888280eb063c0f9825d04da1f8c09b87dd0cf201d40e885310d361fa41848c0b172a1b343a682170cee17bc1228b0a84bb07cc13681f3031e0e143ee82bf0d521f9431681d5072a226c12e8363172604ac6908501096612e425e82b6857f1a6c28f84bb0fd212cc09582be858b10a42b242bf8fba0c240e88c0b0d92198c3ea830d06422f6c19c80f701d2078435742b7895610141ec426d8cc632a203ac26d0fba1f9403a889a84db1f743f187e5026e075412e41d186ce2bfa0c7c18f04da32a43f287dd11362bbc1b18b9314d634820c7c1f3031e)) (q (ReplayFast.packedGroup 6 0x10840468ca084bb0d8c19d891282ab001c00780110f82366c0ea81c303a601843bb86e50152011c3b88043066e0ce4156809f0dee097426b86630ed20dcc0aa88890bfa0cec3bf84b90a0214b426c8c3b0c1a13cc460433b8ee20cea1b9c011000e003c3e08d9b066e0ce403082ad0eee072c3ad81d50386074c02387710086056407384b91a360cee33c871884bb0044003800f0f8201843bb86e501ab12f43fe40618022001c00787c11b361b9424c84d510ba134409b8061094a03540ad81d30a1204dc19d825d0e2e0ce212ec30d04b90cee5ea825d8cc61da206ac011000e003c3e08d9b026e1b9424c84d509a20184252850910ee12241ee837312e22f5419d86590cba0c4c18a83fd0eca0fcc249825d1106295c35a81d30db213d406a449387a21c9c11743f3845a0fcc3bd43fd8ee22eda1b9c011000e003c3e08d9b026e1b9424c84d500c21294284887707ba0dcc3bd83f30eca2f5c027889687e7011c0228a3286e70044003800f0f82366c09b86e5093213542688061094a1424280887710ba1d54244877104ba150c2a7888307e60ce44558659061a0c4c18a8b5b0562295c35a837317e602e436c839502ae063406a43f38eca0d8c1ee8771055a15ec45780b9017618dc3be85c70926011c02083fd0d2a18f434c425d8ade0044003800f04b901860088007001e1f0442e875507ba04dc32f848312e20ce41b185730a02142424d806103a6056c05c80bb07e600d412e89f516f10fce37283f30bfe187c62e877c80c30ab43b886c70d7e1c5c0ab815b003a2f2c03047178ee20ab438b45738cbe25c409b8339055a1204241865b0022001c00787c110ba1d541ee84a910c615cc113822b10d621ec52b888302b2009401385689107007c010856890f70e1c0c7801d12ad21ae0e98aa090d32924014856490c70ab41ee86e50022001c00787c10ee21dec1e887290e4a1be41f9861f0efa218c11781e10b5a17942b348638e4a1ca4156877117ae087c35c86bb009e063a1f9c04507e521761ee81370a0e2dd420484a506de0dc432f865706722d3c2bd85ff0ef62a544db8bd70b8a1d9238bc1d50e310dce3b8871906e6074c38b815702b60074359485581ee0bfa422c663118d20ce1e680348dcb00443728d9b000e003c3e088950eee20cc0738137015602a405087710022001c00784ef118e198c24b8769075a0c345ea80f501ee03a427984e516560ce41b1875b0e8631cc1a8827908420eec3b785b3128215940f085e9102d20ce05580a901421dc409b8291106605640ab88c7016e14d425288710cbe120c19c82ad0d72198c3b48097111120ce51e813712b5204609981c302ad1b960088007001e1f0437287fd89de1d8a372c011000e003c3e08041008613d4372875a8fcf0d7c3ad47cf8082010c37247b581ce05aa3aec34313921d92377c0d309491b9608b816a8d1716b43be448d919e1d9a20bc011000e003c04c876287c71a84579434f8ee2199c3038a290c66105c31a4243808e010c4b88777097629042588a310efd076e1af89c880cb019462a4035806a1ff41a781db01ce223a0edc0350ffa1a2c3e783e310d21b94246886303b6204435088f11162090c4198855069e125c1d6889e8d170f8c43486e5091a218c0ed88110d42090c49584750ef60d0c17e873f07490f8e377868b006a1ff41a7830d063e0f8c47f46ff956220821f1c6e503b620441a185eb07c51bbe0ed88110c5a0ddc3f3834f0dca076c4088a5311f91a2e0ed88110ef6252a1f1c34f091a218c0ed88110cee24644c28a4310d50d3e01a87fd11f22172121c0350ffa1b94246886309921bfa0edc7e70dca0d3c0ed80cd1342090a1e0cc0709d6223c5ed80fd01da07f427e8886869f0d3c3f342818d261a541e0828106a10f06009841d06a50d3e3da80350ffa0e1437786e5091a218c3bd834f07820d8c44184c911721f642358a548783220c372848d10c600d43bd84c914160f043ae810b02820d441a9827501c621ec059816b00da1f3a1e0c11b07810d3e3da834f0d1621ac1b483e28d17123443188450d36077443443e3806a1ff41c286ef11710d3e3da86e5091a218c44184c90a9a24b4246886307c621a401a87fd070a1bbc3bd8475121a1234431877b0d160d3c26f89e701651a2e49487f504f21a2a496c7b511061b94246886309921522486c3630fb222e620d886a87c71ed442281dc851b03d445c8321170e0a8c32f83e30519232617e83a28f3303ec552890c8dcb00d43fe885d11f21e6446486590642039c07a86e50f69232601a87fd10ba23e43cc8845125a1f9c46487b5127f03d42f485f110b60c84192830f040a13ac443492d806a1ff442e88f90ced157e2af891f89161982485c0b707d91aa629886a8920b117c16a863891fb21a42f580350ffa1f3c64a82ea8dcb1b943f347018d721c04460412d89ca2e5448c812c91eb0404485802906492266039834304d5217642a8833806a248c3fe4701812e2aaa37fc92310a91bce04b895e8dcf0e9c1d082f50e7d076e083811303b51b9606681930bf2359a314c1790325179e39f83751545160e25f84b28a1f0e844cc83a6891b13bc42a87e709ea23d20d2c85b0b06310a01ac03510221dec4b98863091a21a441987b5034a05343f380cd195a198c09f875d10d6021c34d855908ea) (ReplayFast.packedGroup 6 0x352003c041070a02543b48771000e1dfc3328406800f010404a876900c2011c00880070086003c31880450eee00ac28f8763096228042618760808b011c02289c5006a01040088007001e02a43b180a107220d8c4e08766815302543b4830d06420c7c0128091008201843b88011000e003c07f8d9b17aa04dc42d81d1139207f404b836514ae2c1415340a1812a1da4186832101ce0c7c04881850082018429887711402273c3b78d23079a169c0d080b106ca101436e83ec81230044003800f0eb60254020876906b21dc41e04041812a1da40088007001e01043f3876b012a1da41868061015602a40508047008a0044003800f0122231c3a180ff1b36090c1b18153149e1a7c3be877f06de0d4413c85eb0b5a069431580e70b2e25d41a7803482a70e8c1d082ef069103fe26487ce81230254491876880831dac04a8769061a010400880070086003c19080e701221d8c50087610eba05a2048c767012a1da40088061061a0c840738007001e03fc3ad81531b36024425d877717aa0d8c4e081a4812300440738007001e03fc3ad81531b36064c0bc81990142125c44a84370eee108404889c317a9054e264815281ff039c05580a90142010402180ff01ea231c3b084c902d5084e0ce839082a70104021816a812b028405580a9108a01840238043091202543bb815300121d8426184b10a3e105c3bf4153812a1ddc03080a10ee20044021876b02a6366c12880eb01f20cb433c8213112a1404260853f0f221dbc1d085b3067a138c3b2432d8eee0044003800f13fe1d52128c76b000e003c0088061012a1ddc050804304262254280853f0a3e13043b78c830f2217ac1d1877d05ee1d0a0a9c0410086130c19f816e812b00440078007012a1e9c0a98009091204fa0a9c011000e003c3aa80950f4e00243b084fb0eb62b74020804300c205a41a0876502a61dbc023804519f60adc3bd4155886611ea0a9c0090022001c007815309f61d6a0a9c761008200440218add120d025623e849909120c5c0308011000e003c27d875b02a6366c09b8a3d094e14040aa80950eaa1a7c2a4854b09a60fdc1ee832c812b0184003800f002213ec3ad831702a6366c0aa8a3d0ee2143419d86a10efa357c0308007001e004427d875b062e054c6cd813702aa0cec35084f7147a143423e84a7012a094219dc0111b3628f4286850108fa04dc2538499091201842a485850a96134c1fb83dd09ee0942196ca3d09b614043b783e30efa04dc23e8011000e003c27b82510eaa1a7c2a5844f0bd618cc2ff89b70d2e00d41b18b3684a31df409b80ab008e01143b886790cce09445ae832d0ef60f442c887230c5617443994095947a136c280876f07c61df423e8137094e0e142988771169a1a7c3bf84f70cce14441288b5d06de0cb43bd85c50eca02546b1432d91560cb42bc866084a31dc4301860707d105560088317000e003c27d875b02a6366c51e850100c205542cc804500820cf413482fd0d1505563b289b50b760f8c3be40618022001c00787c100c21ff20a9c0410022010c3b48cdb067e05a20a3c24d0172093a030c1470cc61da43728061097e1ddc265876f0022001c00787c101520284023804500821dc40a9835f0eb61d0c08b882506861d94228877b02aa06944e282790f220d420d2c199032602340bc842082ab011c0228011000e003c28085070eaa27140cc8c5f011a10820a9c1470cc61da41868061001e02a4020832101ce1d7441241478cc61da40a387650cca27220a3c011000e003c3e086630ed21b9403084bf0eee1e9c439830d09961dbc244814d0ee208fc3328321063e02c40fb802506ca051c1ca896303ae1b2435c86d50dea040c00180d31a2e0ce41e6822e828f08fc02280410ee20b245c9826505ae116c05c85990efa0fb42e1883281ab06640c98179084202343b340618022001c00780610eee1b943e080d5028e0c343b481550dc9051e0088007001e1f043fe825102a600446cd86630ed2001c00787c1028e0c7c19d87710ce2069219dc85b0ee2139433b866909e61bca0a3c007001e00443e084f50eb601843bb86e5097a1dbc332874306760fcc0a3877d0bea0dcc2104147808e010c0a343f38ede0044003800f0f82010c2f9877d17161404109433b8022001c00787c100c21ddc37284bd0cea0dcc19d876f05920bbc17b89b513561df21b9c0a118be1404292879118e50cee4a1829504f21082128c1530022366c03087770dca12f43b786630ed23054003800f0f8207dc444831f01d21dc402182130a02103c2d984e50cea094217fc05b144d097602d8bdf1266177c12742519656159a0a9c6e504ba1da40a981558cc6135a0a9c25d0ed200446cd815502a604bc003800f0f8207543b581c303a601843bb86e50ee212f43b182ff0eca16d419d8c8d03f62f2c58389770546094219dc771049e323453442ff80820114246425d8022001c007825d0ec60044003800f09de1f0212ec0610eee011c02184b900c21ddc37284bd0ede00446cd8155029e22240fb8153025e001c00787c103961d6c0ea876b0386074c022804104ba277c19d876505fe0994177876685ff277c0f087710b320bfc6ca86bb0ef61ca42e183d312761df219dc77103fe29a212ec6e500c21ddc008876b000e003c12e836f0eaa14943a189fd04f2))))) (q (q (q (ReplayFast.packedGroup 6 0x214c0e08d2e84e30cfc55b41c1824e219c3f283791416284c3e0808704e20ae413a81c1168202cc0ba88d283831f94093886706f2282c50987c1010e09c415c827504f20a1c0e042b985ca0a4a138c12710ce1f941bc8a0b14261f043f28039164507063f2808703320654016817502f202cc50a89f6824f214c64d8ceb0cce049c4328853000a1f3427b85bb1ac2210418b80f30bd624bc572836109ce1c4437e86b704e2180c4c14127838233ac3d98853024e203c0a68d9910ce0fd43fd81150fca033415c838106fe33e466843f5800a1f341ad8d3f000a299a093c1c119d61b743f282f7067e049c1ce42e9871e0e441658d5085731f940668a1306a631cc4e087c102ea0ae44fb41c190a61e5c00487e519d6203c17b87b310a6033449187fb162607040cc87e5019a021c04087c10ae60fd20e0c7e5019a17d40468943032208540bb87c0818b0bc417180b281630bbc449400581621ecc3f28005101e0bbc0e0800b0bbe082413b89fd052a236c43380c505d20d7c3fd833d11c226041d342e98bc624620e0c0b10f66070467a87fa838302c43d9835f000a203c3f2892310a6070452982e8838302c43d98005101e0d8c2b986411a620702320c35f05d3262c3cb41c1861a0014407888b18b502c63f28005101e061406681c101621fea0e0c7e51626058a058c7e5019a248c4298d87134217e43e040058fca0ba43cb80050162190408b86c10422019c04381c11a4a039417880b28d831f9406689a10f8119060028865108207743d940b190a602c43fd835b000a2194420888d172a139c27b895f078317ac04b82ea81630ba43cb80b10fc9001617487970fca00143fd80b18cc6342c676400586b61ac41ad8841000a0d8c02fc30d17b60c840588336800b0ba43cb830d06b61f941798841000a0c8407383c10f66033450987c100ce021c63f82651a4a0394320891d016500161748797070a017c33c862d043a001439f86c08dbf0d6c5ed81fd004a301c1e086d309ee2062360c30d06b61f94420832101ce0f043d98a1319a10016186835b0b3a153c5ed8321004a07f44ef83390afe301c1b280d3000a18522eec5c718350ba63f2800910a61b042ee821105d1177600488530d821f9436f886505e62a0c2ee82e98fca033417487c08bbb1f94043812118fe0a4c2ee8c6113ed1b7e00488530eba0f7436f85ad0bd600241ad83090cee08140fe86550aca216c214871c8ebb002442988411062198c3fd835b0612216c5ca892f03fa19543358c410aad1b063d986c10ff621043a0c0f506ba0c8432c893f0ced0a0634e85850501082e105823304762fba39fc23309a11cae2578697001e010a393c5ad0cee19542b2856709fa209c01484fb133d1c5e15886148dcf087403046e580861a4a36ec7fb1246214a093c7b30ae602040668199032a2c4c6888d87024d16de1728591050a16da0a1c25102851b6602186908d830024679468b84760252332c4bd054d00c62e080308c7b01b40b7463186de182c4ca89de8c57019405946278f6603346c346258ae60d4a310c12b1041187e1ce835302ea165230cc3630c5d17f60668d110e3e064c2c6817504270d4413a80b28163084c0584101967e04045954257844e0c3419c89e1034e22f41cf82a30172095a01bc27b006d179e17d89b28bbf0bbc4d2439b87360e5c1a880cf079117360098277019a309a29fc35f0a7e1eda008c26304c201c4008432998de0ca22e4c5730739001e00386e68b8b001c2f3450f800e143a193c007064d156600385588653001c19445c3800e1b022e0c0071aed032600380c88077001c01d4597800e30822cac0071055164e003881a87d3001c1f44591800e1f7a1d4c0070751163e00388dc85cb001c1724411800e10422c6c0070fb1161e00387c68b0b001c3d642e7800e0b9a2bcc0070ee515ce003873e8167001c059456f800e21f229fc0cd0fd114464918856880f0f3c56b43d98bd6215a146c0f515f900ae00487630056198c3ba4125826e1d7a015c00706b600243b183a90756101c3aa8125092e1d0c146866b09ca19dc49787c10bc6006401584c70d361d7c3a08d7f079a010c1ec869105ce14f4327428d86b6216c4308c070e360e24003835b00121d8c2038125180e0ea424b87550e360eac3e0802b098e1d7c3a0828d0b661cc41d785f117cd04960a68124880f00243b1871b0cc61dd41ad8406824b1e2c00487630a22198c09245118f1600243b181230eea039c271c30d11a90afe41f84b4806b0afc01a42b7856e00d2133c267006913465268034896f212c01a44b19a9200d2249cc4700691236448803488f72f6401a443793da00d2210c8d90069105e4778034880b12dc01a43fd8c3200d21fbc9a300690fce2ca803487d31cac01a43e392f200d21edcbf100690f665f1803487ab27cc01a43738c4200d21a7c62700690cee4e68034865b264c01a42a791c600d211bc237006908d611a8034846708cc01a425187aa00d2121c625006908f62c380348477170c01a41a58b8a00d20d0c56f0b9903fe2e0803481ab15bc3b640ab8ade08ea054c56f047902862cb8034812b164401a40918b1e00d2030c5930069011e2c68034808b15bc43740438c3e00d2020c56f07b500462b785c8801f15bc1ec4007812a1da418680410122001c318832101ce) (q (ReplayFast.packedGroup 6 0x17fc0fb820f0f92333c49b83d90b421b92413c59113a1201e34984df06c60de440582410f5e1f3e1ae81dd10ae33c43e787fd100d206e12087e090330d6c40bc7e104821fda200c46f0801203e23a8544900f11d432747fd8bea17cc40e47618b8e1d823fdc51f0d291fce04b855d0622198406b83208fcf325c0e64241819a2ce40e640938cce1a0c301872f01e616ec31683d9125e136c12087e5012602d416a87350ae61b241ae880a848310a4213849d0aca18e412088788fcb2b94366857d03520cdc32e83151aae159a3efc4df0a591dbe1288beb01fe1dba3eec3b90fb326742be47cf8d360b24173838f0a462d1a172c0b70e6501f603e82e480f701f403d46f380fa1bca143c07d050d0ba603e82e880bf01f402f46df80fa1b7a3a0c07d0e81091603e8244820301f4080425780fa095a0eec07d03b904b603e812c8e0301f4380445180fa114209ac07d02690b7603e82dc8f9b01f440c474780fa1d1a2f2c07d0bc9119e03e84668e7301f439c419f80fa067a362c07d0d890d2e03e834a859f01f416740df80fa037a3e3c07d110d1f1603e89408f8301f46ca47b580fa29823d9c07d17311eb603e8d5c86db01f41b647ab80fa2c12371c07d0dc51e5e03e88d68f2301f4440478f80fa2dfa3bfc07d1655076603e81d88efb01f443f477b80fa319a3bbc07d18851dce03e8c028ee301f4620476d80fa2e823b5c07d172d1da603e8bb48ecf01f45e5475f80fa2e9a3aec07d175d1c6603e87188e6b01f454b473380fa2afa398c07d160d1c6e03e8aea8d9b01f446046c980fa1cc2206c07d08191ab603e86ac8d6f01f435b46c780fa1cca35ec07d0e691ae603e86bc8c9301f436645df80fa1b2204fc07d013d160603e86c68afb01f44af454380fa1ae2234c07d150d111603e8816888701f44bd444180fa25da21fc07d115d10b6234854c866319741988580882f01f42da8491180a11fc21680de87f701f409b82910a8605621f8c2e7053906260528115013a043408f80cd0f4d029608a809d0012047c08680cd0f1502763c280090fad01f62be876b00fa20e4220843f013a1d74414409d813a01f41fd8838813b02741f880a510510276220843f075a062404e859901fe2cb204ec41700fa20e42ef83c318261114328809d099a1e3c004880705ee1f7204ec07d1072110c220840104a202722efc417086a1924222c0430ecd1086260854c87f713bc23740a5831211bc07f807d1072110c052825109820fea20bc1890bbd0fc603e875f1071062603e84ef107101f63b5807d075a198c3f98189187e1f120c4c57d031220a407f83bf0842110c2228c3b109a13d4021832d096e1cfc18687ab07c60fc410e871b067220f4087813714ba1e3a03ec76900fa1db43c7407d882e212403e884d08422b4440384f50b0a1eaa3b6c42109ea305c3d544218842177e03e884d0d361daa210c76d0cc61fcc0c4857d082e20a4424846f08421f142ef833b0ecd10860c4882908de15f4100807d109a148c19d84210af20b9c2f1844905d51dbe23784c70a3209441ed85c307f51db63b5876d0ed211bc2a24769905206243b4476d8886110425d84c9107a1e3c09b84a88ed7212420bc445087e17ac20b47698cc61fca3b3c07d10991d961288bea8ec311bc3294727857602521ffc40107fe10bc00646dd899a15321a5c35d069509162f58726833f067c1224075847e01d2360c19f19bd16ae2c3879085ff16ac17f428186f20a0201dc0a300751a9e1a18d36828713140a146a389962282298c5310d45151e29886a689af14c426b44d58a62135223cc53108f111de29884768a5b14c4296452b8a6214aa002c5470009152e2a580048a93152400245458a8a00122a6c54d0009146628c8004897712ec00244c389860012260c4c10009133626680048a7b14f4002446b88d6001223ac475000911c6238800488df11bc00245218a4200122a0c5410009148e29180048a3b1474002451b8a36001228fc51f000911a623480048d371a6c00246a18d420012264c4c900091a7e34f8004898f131c00244178b5a18ca030c25100c106260c485b90bd62c320c4c189000a1b043e283dd0afa212411d807d109a105c3b0418980fa16cc0c483ad088210fc1f34189888a10fc2d98189109217ac3194189861a2b2c2be86c10f8a08ec426875f10720f740c487ab0b0a201c568878f0dba1d861eb832c8ebf110421f875d8b66288a360c3dd088210fc2df86410f1e0fb41f380490d820ec441c46c1875a110c220807d109a1d7400284c90d82128c254865f025608043da83228ebb110422186dd107a128c32d865f04022752395c675063d1b7625f84f5092e045c3d546c1907a147c259812b10420d8c360884915a60b2416988070d3e0e8a360c51f0d361caa320c5bf162106260c58189064115f62a7859d0af9177e17987dc8afb1104222857c87132b2c2798bb285cb301c1c44127870e3092002c0050f9a049c33187fb05ca1f9442085df0f6617e436046278d061a041b789fa8bfb163434c42e5800a039c3e682e50bf90f7e46f893307be2a422fec7fb04020c9409387e506be189a2efc20117410fd62ff85a085cb198c0934287861a08046048a890d5e0b545758b06838317ac10082ea824f214c0e0880f00121e5c09388670fca13ec2fe87b28383) (ReplayFast.packedGroup 6 0xda428383e103b222fc20784088b8708c42838c3b0bfe24e409b8457131212a41e6821d079602822b8c23109ea141c61d893901ce222421281370ae207844c44425884a1e022b8c507094a120c435845702b21c6c02886ae8a7305d42bc4105820a1e9222dc6630f2508c622d823088af141c09b886b09520f86283832f06de0dc454a83e10ae215ec22b445b89ea116c27784638cc61eba22dc66309de206a029c0530f3d0fbe2838939065e0dc43e487930b7e016c09b815902b621ac25283390a72120c1f780270ecd08c623187f10cce2d3c49c837106de13d427984e506d2141c118853b08b6170a118c667169e24e427a84ef0fee13cc27287a30cde074c3c38117046119be333836f06e20da42e1c71b0d9a1c342e983610ced118e1ee84ef0fee199c49c836f06e20da42838b4f09ea139427987a3081220f42e184630bd616b439a446386de1ffc231872c8b87141c49c832f07c2167422b83330af612a2231c5ff065e174430680ff0c3e0ce409b8787182e045c31485c28813141c2c086b916c61b3439b87290c1a118c1e8853b081204dc0ec449f9272141c24f461f843a0ccc5b980948c27141c41e8d028bb3160458444a38b322d9c309449f844e16a41f08457065f197c19784a488af115c19c43e18a0e196c1f084a288af127c33e44518686187a1f0c6550aea2d3a1b6c073099605c2029c5070b7e114402988f710e21a1c484866f0cda04f409d8335055e087c1b6845707de10a43c787c70e5a00a402640538b7e141c1b4837106de014c252865f0cae120c2408339169e087c1b683e108b620f41f78253085200a43e386b30ba61c3c33b820106c10f861b685810ece1c0c1f0845916c610a41f743e185be2c02029c3690f4a0dbc1b884510b7e141c09b813b065e0ccc3c0884503b219242c0809f0a862e2c20787110e061d5c3c78b4f07c2184c32d85d30bb219dc59080530d6607b4632836087c323dc1b883630a0e31f40a683850946129419988410f3e16fc42281d90b0214ec38183e116412116283883d1a5521063db883f86860bf41ce483d8a0e348241cc36900bd20de1688b5485cb055c1728158852304dc148815702b202dc3998b6306de1a0a419c6670e5e1a0c19b860303521adc536482785d617a418f8bf7170201ea3aac0b70e31112e1af80398fd600e43dc41ff83fe03dc4444407826e04cc2a184410e4a101a20fcb5b196e0cd4097821f0d5d1056312817b01650ca6359877f03f60c4c4f84327868601b441089df0256087462d89e504c10ae617a807f053900e6066844b082a107c5be875504f2021c15c832700720ca2225c5b713de112c6278179032a0204312444b819a02340ca817702ea1d5401c844b005a0a7413a8431019e02ca3e9c203150917be02a85ee8f3b11bc36e46df8f3a1b7c40a479d86be1fac415882703ee08040fe82050fa60bbc41885990b6620dc44c879c90630d7c33b86590caa19a433583210aca13ec07684290ee21c72415c76d105317c42f4835f09d62fe437946df86b21b7c3cec98b0f391b7e0a68359111e03b436f482786be0baa40ec3cd1a2e1b4a40cc77f0ac90bee2ca82fb02ea189227cc5ad0bd63012274c6a10c11100e2e3846f080503be2d983b10aca32042b68b330aa6009407786bb09d213e435e48078d8e34623f2c029004e0c923e7c9ef0fd50fd61bc83f50d251f0655381c0809b0b540268252815f025c3d580af0a8517ee2d38b6e89831404227854487ab15cc1a843c78a361b62145c377074509061ea80430c9619442fd84750b0e10da10ac0b50f81024e04987e0841b0de419e83a0839f0f5c02340b18826107c2fb4093841a073c10a880b01621e4c04982410f5e0a2c1e387c9067a001a1e3c859123213d40c5818d129e055c416813708de21442608544851709043d782151016024c17b81cf10b2178c1d1866709ea071e1b183770ae61a0c23a85ff1039024e1448857042a202c058879307b2024a058c33f000d024e2d681cf10b20854405891909fa13d4275818b031a024c1b180b10f920dc40798a2512ca0572049c1cf10b216b448c818d09d613f4333821510161cbc341860b0c06024c05887c9038e1f92049c2151016073c42c800701260cf43e44215839e216409f82410f5e084e1b48d92839f083434a8213041a0d8c2c68379101609043d78cef039e11d42a54213841a215c34a836307020dfc2c683791016084c3d780cd010220646bd838f05920b4c4038cf9069a3394149421390ae083434a837903ba202a106c20d04260f1c28d85cd06a6163440387af042a0a2c47587cf1015084e280820d11d6084a40ec2e70c9d201e59c89dc87e320643d743c784822cea145c20d06a6083446983630a02084e3978858841b084c10a820d100e16341f842138a02216410986671859084e0d985010426202c5a98858851309043d742138b220e8a106c1b3041a0854403858d04250856347881c841b083410a876302ee1ebc144880b09ea1a7a144c1b30d1a0d4413a80b305160a2410682150ec6137c3fa81770f5e0d7427a869b08d6215c21d83c707ba091240ec35303661a24413880b07e209043d7835d10510fc61a984df03660fc4120818287e30d4c26f81b306a209e440e8275016602141f88857104e202c0bb81dd0f5d0fc63fe83f09053))) (q (q (ReplayFast.packedGroup 6 0x1002197c5ff01210c9e2ce8a4485bf11d406742dd899205b215ac067186d05be03984cd02dd0a460368c0082cb16cc27986770bd2209c3f9876882a31fa40668d4d024236120a0c76d040a07f40a0414b88e202ca032c51f0a9101863f4830d00c20d6c447831f00be039c0fe820506c601943db8141905220c2032c0cd15350186032806110be28e452c80450b321fa418683f702ca1e6c039814b0f6e0d6441d888f063e215c07681f7012e1a8c00c8141018a099410e8235016602d44c489df027a0d942a1414b8f3601cc0a8813f10da0a342c78113010e34940a5816a851b041c509837f070233e20b2c7e90012215c3a087b702a30d6c186888f063e039c0fb815113420062032c06110be28e452c80450b321fa403284cb098e1e6c09b8bd506c6262414683f7043a0ad43db40659472296402285990fd2215c004883b0f3604fc3db886d07ee01cc032836318e6284c4e0829115e9019641089df0256087403982b50b1a0bc403282690032059448142b586a6284c1a88175003209d4062862a852300641de808b0422044c01f40619472018426284bd0f36002442b40618b32011451c82a702560184145c21d13110a0e119806084630184202821d02562622034c11b00d205aa0f5c54b0a9211bc26940a38176014c35080a308de152c28081eb012611f43338b8307961a14340832f0bfe19842ba80ff008d07ae02986a1014611bc2a585010dba199c2878349185a054a051c0bb00a61a84051882d03d606c449187f083d720b424c84d304621e32051c0bb03d6028a0d8c33f022a0e841d38193036215e2118ca3d0a0215220f5c0530d42024c24c850f067e134c2a4854d0a0211d451e85ab114a1e12051c49907ae02ec02986a10a1e028c350834909a6054c2a681c788ea15ca051c6a10a1e199c24c86790686028c2a4854d0a0211d434085ab0bfe22941d187e10af2191c691872712dd028e350850f02ca071c0c980a308ea05e4297854a838f1a84287857302ca0e8c29c81928233131c078c46f0a9902ee33c849900a61a8405d82fd02a60a2c2b984750a96153429784950c5102ee350850f017615e40ba81930246045c1a440bb8d42143c14583a30ae611d42a5854d0a5e13240bc83490246064a02ac053005e1e0409b80f10f462d9441087a506c60dc41b782e501d203dc08c80550f3e054c0178781026e071c0ad805301e21e8c5b287a510420dc41b782e501d203dc08c80550f3e26243db85ad03d602e405d80570c6e1ea42ff867f0c0e069430f41eb8a861acc0f5844c838f014c0178781026e03c43d18b650f4a20841b8836f05ca03a407b811900aa1e7c1b18733017a02fc0a984a10f6d054e35088c880ab1e8c3c0882106c6262411f8767069201540ad80bd0742094c35085bb0f6d0466029802f0f0204dc07887a310420dc41b78b6505ca0c741b187a50f42054c3508c310f6d03c60178781026e014c18b86670cc61ebc00481c70f3e16d464687a101e219dc57283610e1e1c443598119062a03ac5e441c7805e1e0433187af147a1434004866709ee014c3d087a5067a058c0738007052228ea08cc567093a196c2a886b70207143425240f18f4a199c2f185eb020501be2668a04805f03c43d1802f0f4a0534490402f80a603c43d181c7067e08c43db84990cc61ebc27b82b506c60e74164802f0cea16b455486350c0e0462017c33f073a198c3d7832b03ee0d4c1a88a65050616b464c83b102d200bc03787a8856b014c07887a3038e0cfc11887b70cce198c3d784f7070a1cbc341850d0c0631ec35e411981e21e8c0738119021223443ad81df12a20edc16e402f867e0cac312835114ca0ad40b48415005e15ba118c6a10c121e820e3c66701e21e8c0a68053038e1e9419f892f0f6e1a8428787a4838f199c1b4870681e303c43cf81c70f4a10f441c41c78f420bbc5298363064e15ca078c30d00a625d40e387af199603c4118424b8cda1752118c5b509ee123c06f41c7939225d4073843d0b6a08fc41184c90f4210643338b9f1932178c081c7b70d42071c452409586d2106a029c50704620c3404a814d07de122461d84f512720da427984e50812014c3f787a480a7141c49c837106de08c41868095029a13d41f78489187613cc27284090cea0d8c33c840f094618b426a888901ce014c08187bb019a17e44d0874e820708c4444850708ae02540a683ef091230ec27a893906d20dc41b7824b0e3616041f086d50e0616fc08182df003a094a125c49f0a0e30ec2ff893917c220f4309824b0b32187a029c507187617fc27a8095029a24e4029879f07c21ea424f8be1107a03fc30f824a89ab24e41b1823109ea025433c840f104619e449c8363012a103c1f78095022e135438f85c489ab211c11844a38cf214c41d182c909021cd42dd879f0b6e1eea240c7b70b6e1fa222bc48302761292204c409063d103e1a1883f0a620e82204c321123200942e986bd0db6040c06b86ee87df13d404a84ef0f5e1f8406687e6812b08c449c836f06e2141c61d85ff081213bc3c9813710d6115c4c484a50952027c1f7821d0cb612041e5857b0dee1d5c11f84f3012a08bc5b181e10945102627a84990ae2170c3c0840907ba135424b840b0331102627a85c30f0224e41b487890a0e30ec1f080b50b8a1e121f0c36f06e2) (ReplayFast.packedGroup 6 0xc3418f807b02d6087407c89de82d71344423407b8fb60c3418f816b004a039c0c2809d0fc2169c0f387e303fa01ec11381f90f0a1b4c25f80d7092e0eb42a782378cc219c42b241f98f7601d42c287d680f7169c186831f004a06c435984f3014601ec33b85550ba615fa0f3c02509560f3468b86d303c225b20b5c025030a02743f0869b03f2079c3ed800f02d60d8c4ef882103c204ac06984050da612ac3f141e78482211a0b5c025046e07840f387fb02d5090634d85070f3a1f5c03a8784846f1fec3f184ab1039083625d84c90fc612ac3c241f98d3603e434d802503ee18b418b89df104208740f080d30da6211c0a68075119a08ec1318241068d05ae0f987e281f30d8c37240eb846e1f5204ec495009f013c247809c814719a4335857c813b013c051802503ee02743dd85b502d613dc27d80df0f4203ac2678784814702743dd85b502d6013c0fc84e7061613dc27784fb0fd21e84051878501f203ac3e241f9891e013a0ddc01d004a093a0d8c3151361062627b818882d702743dd804f09121f5c004848f09ee04fc2da816b0313153c2b284ed0ce20fec06f416b8b6a139c27784f7009e123c0c486750ada2ccc5728025081a1b1c35e87c70eae1d240b541898fd616d427d8009009e301c20686c70d7a1d5c3a4816b01be0f94276801d04061fa432e865504a61a6c2c982d10a2a0d8c174416b8fd616d4027831501a60cdc28a836506ce1a6c35c86170fd20b445de409d809e05ac27d809d068208fc07387a10656339407389a082d7013c073833d02d6123c643830a82d70cf43f481498a1e13bc350404f89de13ec027816b031205240dd87eb0cce0c5c1c281b10fd20d8427b84e70e1e1c4435b855109f215ec48f41bb8d3e08320a4c18902d6013c3ea835f0f4207e413387eb0d3e0de41d18a130ff616540a485230375099e0fc8785064e06c43f487d509ee139c0b58385009e08fc133838706de16b413d8d3917d205cc4bf427b8c6a13543194267861a2f5441941f98faa06c43f4888903ee0624193867302d60c34027834303f2157c60241f98b72168c3ed8267141e05ba0c4c189111e1f520c4c4fb064e013c0d887e9031205ac19e831709ce08fc3d0832b021a047c3a181df180e13dc33b85ad09f215f449e83b70dd6081a0c4c1f70b5a24f4497416b83621fa402783270fae02740ee87a102d6223c33b87d50cae06241a0849100de351a0b5c09d0f421f5c6548189068201bc0b541b1891206c43f581f901321f5a0fcc1b10fd6013c0f7c6a105fa07ae1d181c786c61cbc28081c70a9506c60d887e30d3612240fc878503de07aa0fcc04f03f20bf434d888483f306c43f1869b013a23443ce8d4683631a6c28f8281013a130c2a440898af2274a027c04f0fd20c9c277808903f21fac34d81b0846f161422441f989de13ec3d08089029a013c3f481f90faa028c49087d683f325d43dd41b18f3a05ae64187da81471a840d840898f7613ec3d084ef009e1fa43c2809d0b0a1fac0518416809f1eec19385bb09f602243c2809d001205ac5ca860503f20d84388870b046e04cc1c38159066e013c18983150d5508de3a386490c722fa405f815c83f316ec18681ff129207e45e48469088205ce05e8b0e82d70c9c27d84ef09ee139c206871312ea00241b089190fd60de434f86950ff614041814089864e1eec27d87a109de13dc27385bb19060f9427c8ae915ca1f6c24587d5099a02242be87c70af610343ab857d0e4a1e843ea81150fb616ec316819302e605d406e812b027204ec0b6816b08ce0f3c19f8b9b0c6a2a443eb829f0432185a044c1150f7616ec31685d1155607dc0cc8193099e05dc0ba81790fae0c145768a73043218d404480830fd617fc30087430166163411b827b058d0c9e2f585e9064d0fee18a8a36864f1fa41fd878509120c9c27b813f0fae10843dd85b512a613bc350879d0fb6351c4be847f01bd1086193848907f604fc3eb8785068623343f484ef0d420e9a193c4ef0ce21fac27384f70afa15ec35b874d081a1d5c35e87e90d360fec3c284210faa14bc3eb84fb0f4214540958327066a164c2c680b50b621eec2da89530446087c3e381390d7116c608a83411839164e34d87fb0dca1f8c2a7889c864f0d8c1b283330dca185419345158fd60cdc1b183670ff61454664457b8cbe0c4c18a8961092114be19f859288431fa434d830d12ea23543dd87d7119a0d0c4d743fb8bd2139c0a6809d0012178c1fd87bb0bd61fa446684ef0d4214bc3ed87990faa0cf41d343fb8bd613dc2be87250fd213bc20b8951026e0fec42144178fc616d44a9814d013a1a8420b8d4708de10822b8c6810d060dc4289456f83321e8229cc5bf15b1125624484948a5f1a843b045078d4204620e7c4c70976173c0e744d581821df2215c4fd085511ce2f5847288570d7c2758cd5172a15f219dc49f0fd50c4634d833a861f0c7c5fb8ba5061e0c443f2842a89a71f84251c6630fa9128633187e0844b1844112836b186a19ec3434283834a0a0a24fc69b0dc912563ea848792461f82239cc090b62105450f856d15ca1c7432e8854882b17ac2de8c0915ca2e7c55584e50ee1103e06d8137090d1026690877c807711cc01d4405897612d21dec5c70779100617985dc87df325c3d743e18d8e2f3a1dec073099a)) (q (ReplayFast.packedGroup 6 0xe2c1648c07006a1f6c2e38327099601cc1c484a3111e2f6c04b801317fa06c219dcc07066a0d941b3833b125e17ac2d686550cd615942148b0a86770cd41b28367013a1f843c889c909450cd604e87e10cc61f54654805e865b06fc366430386060ba2193c69b02310c161b1836906750c0e3d083050fb607743f484f5064e0d8c1b487eb0d361b942ce8302864f07743f484f508de131c08c80050d36140439787ea860b16cc181c14109450c062d1845485ff175c2ea427386ca14da0d6c367066d069e186898913be069c2ef85430df61abc04b8272834704cc0d1850b035900861dc80270042057210dc4c909761e145ea87e283e30d643da8d4118160d9c3cb403d823a0d041b64013862e004c0fb803d0f0a09f42248bda807b125c1d681f7029a00f415f88df04a100f63f184970b8207c41a8836317a9004e24b803d0026086a176c09d09410b1e14082c70f0a09f4174c09d0fc10b1e3ed823f108e2224073830d029a25243f085890fc612f424b83ad11be064c45d82a6850308fc423830d062e02743f0827d0f0a0d240ff8bdf05920e741b18573016a1cc213ec489022e09f41408343067e1eec3ea8035092e0eb410085b5137a0c3a14fc17518ee02ca140c11704fa00d424b87db077e0eec5e38b4884fb132c01a87da84cf18840b4404f809e1f8212fc26104b701b42b9424799ba140454f41cb83661f7a0cfc1d50fae072c3d081c303a616cc04e87e10482027c0cf87eb047e16143f485eb08b226ac31982a50ef9090604e84d283f316cc0298a8d06de1414341857d055e18443928cab066a0f4c18986b30ee201441f5409f813a1f840cf823f013e0c3442a85b300a6199c0b284e50cea07e204fc30d000603a4655812f102223540ab88210b960ab404f87190dee199c117854f0cc2121427985350d9a183461d41f98cce13cc3bf86610ace2ad436741d98efe1dca0cfc30d10aa16cc3dd88471392016c1cf8c0905fe105458c821f0d5e1d9c3f48723145a02ec1e940838cc6020a0a2c6f50a85020e01a87850b661f540a287e90bd6020c603892f174a216c32a866b03fa04ee3b88556810700d43c287d5028a1fa42f585b30912112465480830fc604dc5ea898906c60ab408187eb0d3e0e8c1648a9c820704dc1af85eb06e20b9418e8aab0ace1274364865b0205020e3ea835f0f42112401a8785028a1fa42f5830d10aa16cc24484bb027629cc2118447033e1a7c3f5866703b2001428085210e5e2abc34083630bfe180c36484dd0cc2154c14387bb0b2a0e740fc8193032a0d54087808307921d0a0fcc1770e86124c12d825f006e02cc041839a83b310cc2a08a790329067e2a4854d0a02113c23586390b562bc20a2c7d5061a00d43c285b3028a067c3f184bb03f21124350813b03b107e62f885e910aa216c18f86d70aba1bcc0518778833f17c42f4830d10aa16cc05d885b063e1b5c0fe855d01461ce20a2c785028a07e43f180bb033e19dc2148baa83f304ec25d81d9885a29ca0cfc4890176301c33b898b0cd61b220b5c18d0316055a0a2c69b0d421fac3eb826d123104ee25d85191b1a12ca07cc13717a100d601a87e90b7207e41ee814507ae1f8c2f5813b01f2132424b83ad0aae2ccc32e865502d617fc319844f08a6117431387eb000a1a242a6416b8992011c0508a5d0b9d03e60a287e3006a1fa42dc81f9027617ac0a6805308b226ac2728633054a05ac2f585b901f22ccc279819e82d717ac2dc84590c6626ac152812d09ca014c1d7816b0aa2185c0cfc40d0ead05ae1d783b30bd616e422c863313560a942b381f702d609045c58d21033e0e340c5813d03b1090624d824105ae0b543eb87bb132219cc3ea830d0cc1090628485030bbe19a4547419f97161294690818b0cbe067c19b416b88b218cc15283ed17d2091c02e86bf0b0204f4680413b8a9e25b41e6855704560e0c1d683b3092e04d426484a7117e04ec3b840f98aca2ccc2a78616806b05143f1814d0912128c18680bb111e0c7c01281fd04821fac0b5821d006a13d43d086d301a603e201ac1450fc6128c18685b301760c7c12087eb03fa223c01280e713921eec1ee83d7029a132424b83ad0d3601ec01a87a1079a03b465e8c92848307f42d986671232301c2ae873881770d7c07584490f4202ec3f54145897e0f742d982670cc61f540a287e90bd607e424b83ad08160f14185801b03fa20c42b74145897e0f740fc8497081609040a242378602033a0a2c3dd097e16cc13381f9092e102c1d686630faa08dc227847507ce0f2c25a84af025605142a0851913122084059825314e608741b182ed0c3a09f41634267897e099c0fc849684cf0f7425f840b085e07e433187d5048208da129c30d0fae11240a088d510721e8403d87ea848307e427a856e846f153400285010a3e1fac3338b510fae1a843f4892f06be15ba0fcc0e7023a045c3ea889b0f41079e1af84a281f3211c26881fd040203ac0f387e3079a129c24180f883cf153c0fe82010b6603ac186888f01f2039c0fc80d70f0a12fc20c823681d70c5c075416b862e05ac075c35f01d61e820b5c8470fc205ac1ee89df13120d8c09581e7001e25b420287e283cf1a6c021823b0d2e0cb428f83d682d70c3419081b102ca025c335807c81f30c341908025013a06140fc86d280f7) (ReplayFast.packedGroup 6 0x215a040c0810025097e409800910ae018433187fe82bf057c1a0834304b71ffc030881282bf057c08a87ff00c2204c18680e7064607dc12d836313be087412f80611199096e0af81150ffe0184228881282db0d8c12d826682bf0cd4409816d05621ffc00988cd14a622141b182671246057c03688570b0e14c416e433380c21ffa0b6c16d02560ccc0308813119a1bfa19ac06106671ffc158cd0b002509d613a8012855f0abc15889de842f06ac10b41bb844e06ec4ba42938526004a193c14304a201cc0d28283124e163a108c21100250c163368b148607112c4c742898512004a044c6a10a0214840448684803314fc00c430189ca13cc5f642fb914a004a173c2e700250bde274801284af024c3fb41bb840206ec12b42ef837606c43694279984602e613c801280f7246c03d869880bb18cc31b85e50e4a1b0c1e983e707da0ecc05c805c85db075c3c442e9879a259a163c5f500250aee4eb8012855b1a6c28f86d883af04fc1c281d7187a0a7e331878683af199c14f813f09ea139448c87810026075c15682e907210ab61c585350d09075e279838f072a075c29a87b30ba630ea14fc2ad070a30f414f42ad8026199c09f82bb055a1e0416382e986c610944a68d74858f1b8c34242bb8cce30d41b5841a855b2464415829f92421e1a140c5eb0b5a116413e82a50c6509fe00b800d002a0eaa13ec5b9135509b634f83a4848f142469640bf817e242a106c4cd098e0832121c5b30fe1090622c86c70d9a1c8c1e983ed0172086a118c4bb1999029e0538664843717ac4d5420d8fee00243c341fb85ee004a0f3c3330bde1f4c22041c58cce18cc26086808387078c10341b398921e8a0cfc163002503ae177801281b3015c1f680bf02b502ee25d84ae815b14145bb409f89b614ea04ec1c503ae177a041c0d9094d01961588ae6809f14042a54031801600c201ac45d0c71004e041824100ca004c3eb804f0fb602743f0827d0f0a00d4056809f0fd203ac3f540ad809e1f6c04184590b7202743f0803504820c3403280130fae09f43c2828110aa17ac0cf89ab09ca18cc08182a51022057402b877c8107019402787db013a1f8400987d7010602b40d9836306f202ec3f541b380ca284c13f87428177199c120830d00ca004c3eb809d0fc209f43c2821b12e205843f140ad8242064c637829e80cb06cc174404f85da019402787e300a602743f0803500261f5c3ea830d06be02ec3d087e904fa1e145ea813713120ab405688550bd61394081881102ae1d540ac4103863a03a42b384f30efd02b602787e3006a1f5404e87e1017616b43f44065813a1f84136809d0fc2128c03287eb013a1f8402787e3006a004c3eb835f01761e843f4827d0f0a2f541b7810280cb02743f084c7006a004c3eb869f06f2019405682ed0faa0d7c3d0827d07460e842ca8348809f013c25e82e8809f0ba40d980130fae09f42518317009e070c1d0834905f60e8a0e1c0130fae0d8c1bc87eb0cce058425141b383f61e82027c035013a1f8402781e70f41013e02780130fae06cc3f5809d0fc21a743f4803504fa1e14251837914260d4c15f88bb0796094425985a30a9e2a4461485eb0a0221d418e84e51022102418041b3809e004c3eb8679013a1f8410687a104fa06cc1cb8353039629e20d9c0130fae06cc04e87e10386128c466866715620582106c09d0fc207ee0f3803483871eec17687d500261f5c01a835f058e1e820d9c679009e18b429841a7973a06c40dd82d5034d013e24c80130fae1a7c35087eb0fd2199c0278599036609440d287bb0bd6070c2ff81fb0e5e0d8c05082bb06a107ee1288a0683871a0434186350356136c3a3874d0ae106ce2cc86070366089c12341b38c0e166400985eb18660dc41b7827a809f013c00987d70d421fa434f87eb03660f2c5c841b3809e12bc00987d70d421fa434f87eb0cce1404557404f8482004c3eb869f0fd6199c1f188b7046100d602787d5006a121a027c035009d068e0e183710345051e2da82270b422a4465583cf0e46107c3578b5b056207ec19c8147080d052e5af8468806b00d4251407b836614aa032c5490a9a148c0a5403580ca1fa45ca830d06420c7c012803507ba004c3eb892f048a094c0fe866b0f4210a43e3827d01d21e12032c62d061a0c7c0fb8321006a0c0c3f580130fae211c46685c711321e1407a85850f4100d618187eb00ca00d43f480130fae1a741bc86e4806b0c0c3f580650fb6004c3eb80350f0a01ec34f8083086e090c1b1869117aa147c3f1407b8fb6223c01a878501d22e54186820d063d01963ed83030fd60c3400987d7063e223c03d8b9500ca1a7c01a878501d20832032c7db00f62e54447830d063e0c0c3f580350f0a03a4032820d84a605940fe866b0ee1019601a878509561f8c106806480f71f6c44783030fd6004c3eb87e90d3a00d403d89250f0904d632d813486070c3416bc667123217a42f8831f0fe615743bc857c84db004c3eb85ad0b661fa428387da84a717ac2d68be680eb15343468004802702743f0826d180e004c03a84f309ca1d7203ac013180e0274181818500ea1fa449785eb0b5a19ac31c84270d9101d619a83690fd602743f083850d360c1408c859d04a6128a009c09d0fc20c0c19a83690fd60cec16887bb00ea1e1408b82d70fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd404b822f0361017601785eb125e301c12986570cd610a43e386c90d8e1f7442d828104aa027409684590146017203ac04f0f4608fc411404f88c600be491804f0c5a00bc10c81a709ee17ac61884ef06c2139c388873d0d6e2ccc3018aa9076218cc0608460805f13bc3dc81df0f4a013c004878112461e8c03a83410f3e0b4c2dd802f0bd618d42ff8079062a11fc13982ff0c2e1d6406f850105c2115c3d840df8bfa0acc05a8393066e067435c4079809e0b4c2dd85eb0c6a17fc31c83e515ca1acc27b873b01be118403c80b50bf901d649181df0f4a00243c087a3005e0ff403a879f02be0fac09e407580121e0402789230f4617ac0c487a9099a16b41698ae507ca18d431c85ff089e01e403a869880f300bc28082e100f21ec20efc4ef02df0de434f869502de27420d3c5ad009d06262d68959191232020a1c1a500e60a0c0a1858e82df148c1c5413d922e1d6a027c13d0f6e13bc0a486a103f60d8c4e885730f7211d4027872e829307ec35083a2827b1edc3d2802f091202643dc84ef07ce010c34d86d90ab2146c15d8a6e81c7038c21e40fb81f624c433a8ae8816f08041868553043e277c0f682a9034d02ae179876081470e541c882a3048e177a017c02f02921e941ad81890cee196418f888d008b13dc04b80a2805f13bc3d1818902921e940048781008a1ec401780ab03be19dc27384f70cb219a409e86c707c2244409580b70f3e0d040b740b78ea6168411388a304e61c5c2ef82d3051e02dc6a540ab82921e940048781008a1ec401787b90f4602ac1a0879f0b4216a40c4854f0b3e15944348ae50f520ed433981490f4a00243c084cd07f6139c3e386010f6e1a6c07840ab82921e940048781008a1ec401787b903121e8c23e83fd0b3a153c524886903ee19cc195866107f60424189875b026209dc1d7823f03ea0dfc05541df82921e94244809903121ea467e8d23135a19dc27381a909ee19a41f040458312232c0a487a500121e0426187a3031209b417082b90f3e0d041db89bb008a0ff42a78a4910d21d6c1fd81df02610b86280851f16a61ee215cc5a10bfe16a419a82b386c60da434c87b884db130c32c86670f72147c4dd826d0f3e2a7c45185ff137109b61a083fd02de1d6c09589eb075d062633a867109ce13dc2f181490f4a00243c081890f3e09b43d1815f06820cac2f583fd02121edc3ad82f304bd09b647a830d111a223c22188088313122404c85a90b4213dc27385d30d8e1d4c2f581890ac618520a4c9230f460acc0a4833d067e1e7c3c085a900aa09b40a3414982920acc333859d09de0bdc4a387b6829305242f587b685671ee427789230f461a7c159833d07ea1e7a159c69f000d02f605e863884df0dc413d41e18b420c1c52441d98646213c5cf40db847e0e1406d8661025e1dfa06dc0db0d9e1b2c38486bb0d721adc170826f03c20dbc30782b2835f0c741af87b701c61e040ae801f09de055c18c81fd09ca13cc02a812f012e1ad40ec4183854217620bfc5b502062ba2071c1af06a60d7c0fd80e302fe06040d783a3075e060c34e875b12460c0c3d7805502361ec425f8375092e02cc2e082b8835f0d7c1b183790606199c02a89230f621ebc25f816083070d7c2f181fb107e0e8c3cf869d0b6a25d44918303173e039c3d78055075a1ec425f849681c70d7c0c180e306760b1c537418386be07ec20e818306ee06bc1d1869d12460c0c3d780550b061ec2071c35f03f6038c0bd8433053202e413a834d14de02cc1d1839d08da1a8434e823703960c0c0b3805509661ec2219c0e301c20d7c21983630ae6316c042879f14de27841f3443382f60e3c042842f86ea02ca210c20108e5107e328864b016a11e20a3c5b5028e089c3e9403989f600e220dc7cf0f71106642d8861035b1ddc27980a2827b04f40d6441785ce0cec05c8296882b186c3498695001a188c29380b2881b1e34004882c881307dc14e40d781ae1b2a203c0610fa1003600b800c81bf16d41d880de801b005400682b580561e2a009c2b5002510062008012880b1ff4009428d851a004a0e6c1cd00250ae615c801287fb2adc009427184e2004a1fbc5cd00250316062801287db123400943eb87ee004a1f3c3fd00250f2623d8012800f001c009437586ea004a0dac1b50025039607280128193032400943c598fe004a1dbc4ff002503360668012875f282c00943a592ba004a1cfcc3900250e6e54180128733207c00943979006004a1c7c7f500250e3652980128717164400943898732004a1c1c9a500250dae473801280ff01fc0094285850a004a17cc2f900250b8e1718012810f021c009427784ee004a14dc29b00250a5e14b801285330a64009408d811a004a045c08b002502160428012852b0a54009429d853a004a19dc5f300250826104801285e30bc400942f385e6004a17ac2f500250cd64518ca3025629d419842dd80c22962136c3b10311099e16e8d4e82a32f0c1e584b080c3099c3cd83350ffe0184409834302a21edc19d886d06f213d4466826c86770c340a887b706be0b5a133c3350ffe05443db835f04cd0cd60a887b70cc60b7627d885684cf05444c587b684bf1b84009421586c608542b9420f91f6004a0b1c97110bd057e107801282a3057c3cd825f002605443ff8163019a2dea0a8c92302a2) (ReplayFast.packedGroup 6 0x6bc09f803903e200bc1f58c97051a1d8c04382111a4a04440a4819102f20e6208bc3dd027e00e41c282f3076e045c3fb830d01c62a9c428832109ca2f6c60381ad09e608140fe87c70e4a0f4468b42138426013c3fb881b070a06bc10cc1dd005d084e02782570fee04fc01c869b09ea0a2209fc13f009e0e1433c82570d4a18b42a387f7070a06bc12b869b007224841c281af0fee206c01782570d36084c01c414f8d3600e2057c4bd01fe1d9412882a70a0204ac29d815b089e271a027c04f06b61062027c30d11aa013c1ad8c0710b6061418b8009070a0c7c42a814f0caa199c335803904321b24214856504a6167412d82ad015d08660fe8444829f301c33b85f10aba1de436440af861a05341ad83851392235407481d1063e07dc10c8137029e1f2c1ca839110c20a8c1b18543015e02d412d839b0d36105210cc82106ca0c341ad831f03fa074446a80e901ee21843af87ab11ca056a10bc51f0071085606283c483eb132c19341ed85fa1a8444240898cce1a8423a80890a9505ee2c680b302f60d4a0f0c3f701d602c412f41318b5e04c42b68aab0ee1077e146802e8333066401741cb8eba0b2c3664193832600ba046c08d005d06be133825a8357199c5a741a782f200ba0cec3ad04a5062628e88b48307132421641818986165a0b7c26702dd05fe2b982fa82e303cc39a416f8a221ffa0b4c17102d212b45d6416d998e1fb20a4c0c504220a4a0a1c1050f7d04f610880e4825b101c497835f1351048e091802e824f1efc0048d0c822f11bc18840f5878e00e2071c4c500e6171c1ed825102861d441ff40df842e1b045c5406580ca06ac13d40db89ea02de24b80a5822e00ba045cc0b09fa1b141b3834a80f710fc0ac405583a62fa40ae4039807220041818055111d01e6066802e80eb05b41ce405581ce1b7c20d404f81ea00ba01cc04f102a00e44c6404f8cc621640278385014a1f3a027c4fb005f00bc3d7812d00ea1edc2d6807910462aac3cf804f005e25d402a8781181207fc18580b70852108438e816f050e1ee202ac0750f6e01e43cf8823061a16b401787af00f61ee402a87b1097e17ac0ec407b80f21e7c4ba80750f6e16b4017814d10462aac05b82ef043a013c1bc816f00f60c2c272802708521f74578821a80f701e43cf897501ce01d43db882303c200bc3d7830b075a125c26484bf099614c41eb82b680f301d4027802f0f5e01e43c08343000e0e341b183790ae62084298812b01bd01e603a87b70b5a01e442a82050cba113203cc04f005e1ebc03d836306f201e43dc80550f6212ec321407b80f60d4a03cc0750f6e013c11f85ad070a00bc3d7836306f215cc3dc80b500aa068c1828517061a08544ef88210f6204ac09786650f52116403c85ed0d9a08a43e3407d8c06090203dc14d117601ec03a87b7009e00bc3d780eb00fa1ee402a87b1097612cc25a84df083a0f2c1c780e117220a9c24b83ad081610d4204830a80fb05bc027407b80ea1edc2d6808b0f7217ac27280a300f620440748103078201f203dc0750f6e013c4fe80b904ea17ac272823f0b5a0e1413d85ff00f61a6448d8529083a29bc05980d1084602d438040a3855e18d415082a313bd022e0a688bb00ea1edc027823f0b5a0e1401787af0cf201540d181cb0f6212e425983cb097a1ea422c8a2d0bd601e6318877d0c7101d6027802f0f5e18b405187b90cce198c3d1807906a605240e5807501c61e04045879f024e19d427284f3061a22ec02a81a30f6212cc25c84bd0796003c3d4823b0b66040c5168889035e036c29a8989187608741974127805e1ebc33187a300ea038c3c0830d10a9022e027802f0f5e198c3d18079029201d4071878101461ee4333862d070a16d404580f70fa62c0c54581270305022e01787af0cc61e8c03a80e30f02013c03c81490cea13940bf4075809e00bc3d786630f4601e40a480a30f72199c03a81650f3e208c2da830e80eb028c3dc86670cee178c01787af0cc61e8c03c835101720ebc1a9804f06ea07ec09e829d00ea1d6c03f808b07f202ca09ec02f0f5e198c35887a280f3028c3dc804f005e1ebc2b980790a0201543d8813d0d4212ec407413d809e15cc05a80a30f7201e410b866706c61a0c157854310420c3401785170ef6038c3c08301081e092a096c6630f45037e26483430c79028e02781fb009e1a744e84079809e0d8c1bc872f0f71013e01787af0cc61e8c05180df0f4a0d6c20c878109e613940d6804f0b3a00bc03c867102ca02163f9830e80f31e941ad8c07010a013c2a7859d005e1ebc2b388690aca19dc04b83ad0fba195c069849707ba12fc03c87b081bf1e943d1835b180e028c027854f0b3a00bc06f812d0aca10a4364412d8f46028c06f87a506b6301c01785f10d91037e04287a506b6013c2a7859d005e1ebc33584db09ba198418d88df061e0eb45ee849709761ec2051c0e7010b138c3d2407999fa129a03ac35106a609d40c0817b01660e3c0628085053901766bf86c9084e28ba027c04f0f46017421e8bda80bb01d43dc805d0ac2166402787a30b5a16cc41187b70f520bcc21e86770cb20c841a784b707d2087434d81b1012e06b203ac05d0ac21e940278caf0f45017602787a3087a013c3d187a5111e009403a809500be1ee41b1836503fa01743db849f035a)) (q (ReplayFast.packedGroup 6 0x11d417c86528143010c0a7801b00f20f9c17e823901ea0aec050410789120b040d782e9099a041c08a85eb05a616d40cc86390102113c00281f1054d041e1608489035e034c1818113020e01e43ba43038582034c124430180f20bfe0bb877485d30b9417442fd80360bbe05f80b285d3034c3f883b109f2039c16242c185821fb4172c115058b0664041c01b017e020a160c111056105ee0ec817a81ff05a407f82c0854f006c0594285873a0e2c0ba8355050a00ba0e5c3a103960e2a143c4c9014a0a1a03ac343032605d42ca8074844303ac4424089811215ca106c5ff054d07b60ba81370326039c09a41718c6a17fc2728213034605c20e6c08d033104d61728ac102ad02fe0e6817506a5020e04080b28083020c3de8a2900c201043f885a7079a24e467186850c1a18442a782c5121e02fc1d683b10fee132405b8cef03da1fb2041c54f11ee16a451487ff19c61a1430686110a021434162820d0fe20f344b6890f04420ecc3b8813501061982106c46f041a1fb4350854a841b083400242c593f617c416242e38d421512020c49900821ef447b83bd14520182170c1f104290b060e082c0849f0454195413f80b604bc0998137049e04fc6be876685b3010c10c42c3901a013c3fc42c1808605a410942bf82ee0d4a15ec199073a02042b942b989760ade6c18198850f0a1c05b42b3922a1ae435e8a990da215d46b542b193921efa157c21704310ab619e82f68177085c05d40a184fe0282154c4bb057d0a9e2d080428383072c0e080b282fb003453f4015802a05f4454421b8cca086c3b240ff81fe10e2077c3b10bd616cc27c84f709ce2ccc2b280ef0d7a040438a836104a50a8e25d8217096505060e680b302820a86040802e852f0954146c08103310a2e26480a5016e0464143c40b03310a0e08781210f4d0a063ee8564845717ac27984e50b3618cc22f859b0c6a153c0518c1f05b208ac38286fb164e1b1a13ac5ff0a02086210dc1b7043509b60bb87a684bb05dc2084189888220841c382e4827b01c42388081019d01ae035835306ae0af409e8397011a00ba09ec4e10312255401b406b82ea05dc0d380c507ee1e9c0358087027a02cc23880ce829703cc0a54255823e04343d3424b94fa0332123c5490432131c25d85ff00862014174880c82f705ec1094185898e14f432781850ca506562ff82e9008506160d08042811f0614047402f832a00ba0cbc197005d0206040802e810f021c0174113822600ba090c121005d047e08f802e820f041c017410f821e00ba086c10d005d045608a802e82eb05d4017417782ee00ba120c6790a6108a633c8546843f19e4352421b8cf214b201cc699007108663488038842b1a5401c42138d2600e2104c697007107c6291803883bf1a7c01c41d986fe00e20e6c3810071072e1be803883830dec01c41b58a4a00e20c8c529007106061bc803882f7188c01c4043808600e20bcc68f007105a634e803882ab08040ec413f8b7e0972094c54f10d1045e1b788ec82231fbc21e40fd83f61202034c4cb00d1034e1ad81c080ff01fc0da40c780c232fa04cc0c702a9002e04c800a819b002c405406780b220da01fc76b0eb900ce6038b69006500de28d8038806713cc27281ca806303f407687c6803700c401c401389de002e1c282130f26002c3e48013035e006c01787c10fee04540e6403184ea23ca00dc385002607740d7401380161f2409f8039002600bc0ed825709ea1a6a009c00b0f92084c3c9813f00720e140c2828d019a205c3b1820100362a9c1928d35063d002e1098793070a004c2ce854f022200c40d782f300160d043fb80d3019a1d8c64b80670422021c1e28c4b007d002e1c281af0b3a04fc01c81110a9e00cc1048401105a033413b811710a200dc0054117942e25b2005c13f00720824179800b0bfe15fc10e826104c601b431d80b30b1a3242005c13f0072002c036811680170bcc104826b001600bc0b48129012618fc12f4169827e00e40c081690d320d8c6784117816614a42fe4033835e0bcc3b1806704220984200821d01aa02a441682c3058225b44288c79080a0a5c01981690d3100c61098793002604442a7859d00620d043fb81f1005e03343b18c9700ce08440438d25007e312c10a4031822205e43fb81f1005e03343b18c9700ce0844043813d1a4a00fc05480c5006104462ce81110fee0d040c84111827e00e414680d3828200ba009c2130f260e1400983410fee034c06881df022e06ba069c2130f26004c1a087f7027e00e41c28111035e0bcc11d873f022e1d8c55380670422223c13280d305150446109879300260d043fb811103e20fac0178763192e021c03382111a4a00fc10a84350785004e009806704320e14068817b035e045c3fb819182be245a08bc13f00720e14553805f17b60d8c04b81ad093d004e1c281170466004c3b1817b035e0bcc11d826b06d607dc3fb8aa717b505ee0ef81908027045c10e838507fa1fdc00981af03e22624017812b19c1004e179823b0025045e08b817b04330fac3b1417b827e00e41c2821104c20bcc06281af07fa1fdc0f8802f070222b208bc13f0072086408b82e302f5077e09f803903e2077a10cc2f1022f09840fb815f0fee2f6c1ac83f082230e1408b81af022206463fb817985620862088c385022e) (ReplayFast.packedGroup 6 0xc3442a83dd09ea032c0fb803900ee0b1c19d817d034e138428081b501f2203201cc3e70071032e5d28103143500e6021823b061a09ac131821d046a277c51a8cab06c620343bf80390aca06440da83ad016629fc04080cb030901de14e82950102021c06a8076819302ec331802d0c5a1aa400680e3017603b411f84890fda13cc40285eb09ca13d40a685ad068e0c3405188550192153c2b287dd0cd2180411540c9829a0694064880d0eca09440538179008d032611f8971146a0d8c10e80e5042603242ff819b04f503b601687ed09ea01e42f585ad001a116431985ff042608640dc81d9028202cc0bb834d010205243d340e3847e1e2427780cd01c6057c462811d0655038e3f680310f1213bc02280cc81c3038c4064045814a0b12006c045001a03843df400d801a00ce27a802c801b01140778009019a00b43318009019a01e405f82fd016a0204019802b0cea16d40ea8009029a2b9407680630666022c17381f7053a105c163800d034e065a015c10f024200aa076c1d50c5a0b4c53886a906c605c2045c4e50ada159c27985510fb20082031c1d50b6a0024027805b129e056c097813f04061d12022c08b0cc603bc01680630f06022c65387bd01da1ef41a2806d0f860594338804480db02942658bc705f90116022867706ca0d9c27984e50cd201b4366403f925e0114335866909e60d9c01f40638116198c077808b005a12241a284f500c6034c3c3406389ea029403c80bf05fa02d4040819702ee2094031877506b600ca077c08b005a02f40a140cf80621fb205ec03114f902ee06680ab89de00b2045c0cd005a004c278814280bf0a845568198807716b416e403797aa095a016c02d03be06041d182e1071500b601b805f007600b405583dd01160d7412281af00c102ae045835d0392364c0e8839506ca198c04581c9009e08fc3f881dd00c21e440a7812700ae261c3fc408b809e198c067405f8076017c14f8031084a0b1202fc05f0cc600ea02fc037005a02ac1ae805f029e022c030405f806e02ac1ae803b005a017c0ee806102321fc407a84fd0a9e003c05d87f903e6301c27585fb045a201a055c03b005a02f4143405f806e0d6c076803b099200b408380aa807700dc01d802c808b0d6c02f403b808a033427d800909ee04443c3815f047e03bc03082f305fa020401d829d081a178c080411186b632c44468c0709ce1bca077c23f0bd6040420682fd05e204f2022c045019901b605a82fc808b13ec06c804500c20bf4179808100da0b7a06cc15f0682093a022c5eb047e011408087f1017b02fc00d80c50166020423889b2808b17ac2d6835b111a2e94022892e809308740d840378092198c01b40498fda0124018c35f006102de1af85eb0b5a0c240fe82051061012601b87ed005a02dc3c480491026053c0d78805017a20341eb8195061a25c451a813706c6087410485e10d1502f60a78217048d01263c487ed0bd616b41a3811301460c3406c880d12e228d409b8363043a039405e804900ae098438c819b018902f60ad818f0e32117405e40d987ba085c05d82a30796003c09580d9104226241b18719043a039401c819b047a0322072c07904220afc3d3407f810e01fc07282ee816f00dc01684c9020e0444055c0b7033a018201bc0cd09f603340168037029e03bc0304037805a05ec40988cd02da0684402846f006e02aa0d0c0cd047e057c08085e30107020c14e410189ce13dc080418392461fb201bc33b058e29fc01b854a82f7033401680ef81de044e03588048143013c4d4402d81421efc01684fb019a03b44d4403189fa1db40fe820509d6301c3e380311aa503b61ae888f09fa32c4076809709d6301c2be40a18142044c0bd802d0cc60d740c184fd1af227242758c070f0e1b341b28d9282f7044c33180a1022600b40d0825b099205ea0c1c1bf06ce33ba07ac0f507ce060c54041a186ba301c2758d7904a6303c14784fd159a0cb20c2c2c70875049e10b84bb0a91028601680a10cc6044e01680f189f60332050c7ed06be0ac2016c02d0f7e02843c180e1809e049c3de402d814203c401680cd0cc600b40698787019a0924087812100f200aa069c5b506b608040278b8e819f006c05f80b301020a840cc8121060100b600480d30f3601e405f82fd05ce020423a82a1019e0664070802d0569034e00480d30f0e0bf4040807905420664070811f056903c608980f101421e242da8317040220bc06681af100a06842f18bdf0592053c0bd84bb030a0b0c2a5844f0c820f3416c417b829e15342a4847503e205ec05941af829e04620d0c317029e1e24524804304260abc1b18bd5058503c60508789102603c4089c7ed00f20a5c17e40f18bd616d41008a49181203ec1858ae50ace1274066865d02aa215425d84c70e3a0f5c2e786e70a71028616080a1019a132405b8663075a041c12d825301e2329a083c14f051503c605080cd0cc6029418140a1858212240508107099a03c40d788a7022503c60a780f082270b9465387bd061207f4102867709ee19a43e6410781421f0c27b84e7020e044c080c3b10b66320c2b681010ac9041e1d884e70b6612240d788a712b2155c27c8101966600942a981010d5a1ba410340a1820e053c3ce820d029e028417e81a108ea0be432841138bc6053c05082fd0342))) (q (q (ReplayFast.packedGroup 6 0x198c00a83eb005601960c9819902ee021c15a40578cc6001c0048667125e015c1af806500ba0fac04dc283012306640c9808704d901960048667000e24bc1af805d07d6019403fc199032602040ba842e80cb0024333892f06be16b42f580e7084a043c09083ab01460aa4092813480bb00242d685eb0cce153c3038c3300ca2aba02bc0070f0e1fc400a83eb00ae06cc0cc8193010e0bfa02bc5eb0b5a0024333892f0316063427e84eb02ae05740de812f00ae0144098804916c62aec3bf81e30bb500563f880090cce25a411887f8800f198c0038015194e1ef441c8008800f00543df84070a0e00544d48091002a1e0c00380a10f7d001e00a84070d42198c1a48006802b101c00482f300fe017426480a908de171c03983bd08060f2c1d683bb077e02cc1f683a902160f9c13f8373002a255404d80048167153c2ce88df03ee251413240a980ba02a433180bb016602fc0048667012201063fc8369008102ce05d80b3017f025400440bb86ba0a1a059c009001e2ffc2808b528153017403f8663013f1fb4048c031050d0176004807f080e0bcc02e83dd08de171c0548091013e198c055c2ed05860da40a8409f8912027a054c5c708de0f7417984890ede024404fc0090b3a153c3338b5106d2338c2ff860d0c9a178c2b2812909b610a43ee409194fa022e018806a80bb01fc203809100ba198c04f405d80120bb4244854f0116013c331805c8123198c055823b0976002433380a916a20da42808ce3096617fc0958d8b012102a617980ab00120fac25d86670fda00c40b080a906c60d4c1b9817702ea02cc1d5847501022472055c6630012003c25d86670152281c5a840a98976002433387ed096a058445d88ea813f08ec1eb800905da0b0c04f83690961027e00482ed04761fb418686e71469022e402880d079a17ec09b808a80bb1674004854f05861fb43f883cd0bf6183402e81c9001216741ae8cef09fa13ac1ca87b301823642045c4a90cfe2f0a03fc07f080d020e146857280ff07bc004407b80120c3442a854f0b3a0b5c27284f30cea2924081856503fa1f7438e860d025e256c61d4071880e13bc3e480cd068607ec27a82850ae60204146838307dd01b6119820e80d30c5409d40138686004a02cc5df0a861abc37a822f1955015638d872e808b199c34185ff07c500fe2ff867f0c5e0fca019c11502461e4a017ccab025e08bc2e58144803b086c00e8764805b0dbc21f4009805a13d40168009058a048c086811f09de01e43b1401d89be064a00dc01b0f061e4c091819e803703646864009805a13d40168009003601e40c084ef0fee092452581210ee9006e0198009007e00b400e80090036010c0fb862d029a0d24075807905fa020414e8293017217dc218802f123a0972021c5eb09ca16b450d80f70195006e0a6801b047e0d2200dc01b080d00fe03d8082803b00743c3803105fa02044918793084a066200ec02d09ea0072013c10b02361dd200ec02d003a13bc01387f7010e02941808192804f13bc0cc80a50fed007602a85b5005a080400e84ef0bd60c2c2d28aab0ace1394279865d0d8e15f41918753133a009c1dc827d08b20b3430b8632803b002400e81691246011442b401d80aa00240308201061a0c7c0218055040216d41918009070a00fc1d182c9071607ec1268cd3033620d44918223003a016438c80708087010c0c0821507460afc1c58019036e01a40b74061840216d40304055805a13d4004802d015601fc02a816900da1e0c075808383020e72036c4070bd6101c0458083030201b41ce87c3059209f2045c7c903020e32041c38d014a004c0e081cd08ee02042f3407f801202ac03f8793084a06040e6835306a2069c13c407f80120d0c02287c880f70bd417e405583960e9a008c05503a61104008405582ae04bc22086b300aa117c04f85e480e3277c5c2882080c30f7c0dd4043808607ec07f40498efe159a01fc1810011006e0fd801a807304ac09b86650ff1006e0b481810745004e052836c8023204403d400d81c22012004c039002600b4006801109ea013c00480cd029a198c030834700f20bf4015801b0102012405483a5007d0126040823b073e00fe1808196802300e40168013001203340ea804f001a18b427a86a90cc601e405f82fd00360314316814d001a00b41a3803f185202a40fb8010807f16b42f5803f0fe2022c0d28071116500fe22c8b8b04ea18ca009c039001a00b401f801300fe02ec33187870176166418b806105e60d1c1ad81ad06b6223c65881f7012e0124131407f80260184179807f019202ec0418031053d020e244829f0bc60d6c041830e8193122406480bb053d03261ad82eb0cee081427984e50caa19a4140407f80c20bcc03f80bb053e17c427a85e306b6209c041c1f7010501fe24480bb00fe116c3c3407f89ea01e421284e506b60bac0fe8c0709e624d40fb82050f8e159406883ad00fe1e2a01fc039005a0324009829f06b600fa064c013017713d40224039801a00b405d80c90cc62334071814d09ea00e42cc85b3100a03543f6834704d609a430c80e480731fb427a814d119a018401c88050b8e0354272834701da0c342c5872a81db05343f68347061a162c42a80ca81ab01c417e40398fda053403b84e509e60d1c01c40778cea19c40b24039829a) (ReplayFast.packedGroup 6 0x12fc0d3885f07ce27e200cc201003100ae0028009000e009c3fb82570066005c12040278b6a001c100888901ce005c00c8856802f001c1f381990326017c04681a7002d006600480050bd603cc55584f309ca24145468056801700140298008800f13bc002c00b0b6a001c002802b019a006402d8857002608044448aab093a039c364805f09b20fda00cc00b0b6a001c002802b019a00243c9802710ae0f645728013040230245cf8aab143e1274364865d09b6215439786af0e3a006438d401385121fda005c00500561f2400380cd001603643fb807513ca004a005c00500561f240668007006e002c027803a801700ac00287c90f2600dc3fb80cd006a0024003800b009e215c02e83eb00be039c026405f8332064c04381770ec501361868855111207f4026404f81d61a840bf84750102247402f404d814606245f4817302b900de002802b019a001c156819f021a047c0f08762806b00240158005019a0f64350815306c600dc04488508057248c0158009000a002c3f6800700f20132015c005006a00ac02d8923009d016e00480070d420bdc17d817f06c611d404082370e5e059c28082e2805700d401585b5000a009c13380c70f3603ec027c2670ffd00d60048667005616d427b8007000a002c2f5892f15ca139c01a80318062322a01ac5b5173e123c574403180121bf459486b6805700ac00480050016060c00480310bd616b400484f709ce199c4978007000a002c4918014805700d400280070012002c3df802b119a013c2f181010225013e12f804d84aa024201ac009005600c620381fb0d4207aa015c009000a002c18b8667125e001c2d685eb09ce13dc00ac36100121c3c38886eb0d6e15445558b330c06176c01481c2800f001427d8031000e076c3fb4007801213ec002800701261a841ec8857006216d427e84eb15ca00ac138833f01e600d402681f70656042400a8762806b002400c803506c60dc41ce8b63163500d6004872f060a31640d483370cba01a2015c4fb000a001c04986a110ae0024333892f07b200c42da8ae500561e4a018c4fb000a00d401887f6806b002427d8005000e1f24075800b01260cf4350885700ba13f427585c9073a02d41b18ce30e5e0c143058b630d8e06a46ac4013868603ac1c683630ae60a444ef400781e2001600980350026001c002848901a6198c03c804e800b004c00280790135004e00380050012004c33180cf123213f42f48b251af213ac00486cd059e06fc677404f83660192022c0ab0fd9004e1ae80bc800b0014009803589920112002c005000e198c0ed87ff004f1a8400481c705f5001600280130992001c21585eb07ba18b42da84890d46198c27e84eb009a07dc1018015004e1dd424b80d1075a206200ac035002901362da800901e617ac1858aab0ace1b1c3ee865d009a177c38d88c300a900d620983f6802b09dc00a829b006a0a52002c013009e17ac00480070b6a132433187f11232061c27e84eb031a03cc572801900b6001424b83ad0616155c59982030cba196c36687c702720372002c0130992198c316802704ee0fdc1d783570162137c1c480990009016e2a481c50a02180c02bc6c700a9013e2158006806b0bd4047401581620fda009c663000e0054009823f0ffe0d2417b40158026001c00a84c7006a198c01e804780f206ca01ac29f0bd616d40048ae5123200ae0c6818b0295006616a8034802b001c00480130032198c3c3823f002a18b42e78385069200ac07382b903260f5c3fc84b106c60e740ba838a8057002400385b501e617ac57287f100b6199c09a89970256079c3fc872f0976269a00cc0130bd6002400385b51232062c0c68ae502960a7a009c0070b6a1224100801303b600ac28383dd098e0c3c29f80570242043c00c402b800e08fc0ed801301fa0c5c1a4830d074e0e744ba86a106c6039c3cd82b902c5004e00385b50012199c100823f091218b42f5842b0b4a2aac24e8a1f0d92197426d81550d0217fc0e740078012001c009802b0f7e17ac48c8663194d00ae00989a90056132400380b7008b029401ec07900ad00ae00989a900261e0c0038009016e0e1402e83170b5a00ac2f5866709120d2402780a306c6029c1ce87cb03da0e2a015c013000e18b43c180090cce0e1424485cf025a198c3de802b09761f2c02e8009061a02545ea8a350bfe19fc30f402b856e048408780790e9d004e003802b098e0114009803d0012199c33187ed03ba2dac05283eb00ad00f600980090bd632bc05b806a80270d0c0378073007a004c00480b7004e01b4523820e808b011c015800701160024316821f0bd616b426381c50c0e069433187ed01560da4022408b800e17ac0048047005632bc0454047808e001c2f58009070a00ac26389190cc61e1c02e803907d605ac0d98056808f001c2f58009070a00ac263848912320d7c02e81a507d6015c21280470bfe025600485eb0b5a028c137804e80af066424b8193010e05dc1d44047821e04841d58046809f0c342f585ad001224641af83370e5e0c145ea812f0266136c28986c90e96025c24e402b800e00ac027866300ae00243f680150176025202bc5eb00120c5c657809e809f001c01582870992198c2f5800912320d7c1c680150ae60fac01386a68057001c004805703ae17ac027891906ba)) (q (ReplayFast.packedGroup 6 0x4c65782ed00a60054406400d8016000c2ce854f001200043338005000e0334006801105da005c06c8041002b12fc5c680da8023000c006800906d200543068ce2801f0024112800506d22a446318a8d00ce272a005c0030b3a002c00485f10bd2000c3338005001a0da428b8c350d8e027433a8390801b0004003824a800700240008667000a001c06680030b6a04140068ae5195e139400882ed0cc60da40298ce30e5e1fe4280850b0a6a12fc007839301b60b2c16883ad056500460008009000a001c066866306d2014c5a88ac50a02018c007400d800a000400181050be217a42f58009000a16d41b48ce30a2e2cd4396857d04e6088c155831515be0ca2001c00d0012000400182ed0022001c06680a5000a0064029880d097e00f200cccaf0011004600480010cce001400380cd002e03643f6836900a61fe425f81f50486139427980db16a20eb429a8ce30f5a0a941c94003801a000400480050452001c066814d00261394279800303aa198c4d483690346329467181170bfe004412c8c588023053400380cd000a002420382f304760114057841f0f21000e0098002801b000400480050452178c2f5840700220bb400c800b0bd6101c2f185b30ac232cc004800504520f242ff81ab1962003200cc001001200141148017079203642ff88e90fd9005e003800113520332008c5e3000e000406685e90be2004c00889a90b6600243338005079217fc0d58681015a15f439283d30035004600085e3000e03344d48009000e00040668005079217fc0d58c3b0a02198c007c7f90eca1fc2005c00509e613940048667000e17a403b8675010a15f2000c00f0016004400b8385000200542ce854f0012199c2f48c070c1a339c52481290afe07a410383610dda1c4200ac00509e613942a7800900a6199c00386b70afa1b1c4ce87250032008c3308313062a1acc00a83b300a2007446f40158b3a00240028053000e0f3c010833111be007c0ad4001870a002c0088017002a0024002866709ca13cc00085b3000617a464f853500fe039c091815700721fc2011c40f01ae055a001c0010b66001427284f30012014c333800712320d8438787110e1a1c544ce86eb0d6e154400180190042008c2b54019800a00240e9853500a9000e00383b90ad6081c00181e50d9e1982000c015000a1394279800900a6199c00380190bd219d464f857d0a6614d44ce872507a60004010801b945a07e2000c6bd0e121be4378857d0012199c64f801b000219742b48023803e0076012815c80030024000836f0a6e338a000c001001200140d1877b045e0b6c02583390186008c0ae401b8012001433380070036081c00181e51201006e00485690f8a19742a9812f195608bc1b783368033002400281a300a624641b0870f0e221c3400c87250d6e0f4c51686490e36183c6714019800e1c3c388899d0d6e1544599856700520ee200ac009000a199c2d685eb125e13942798014802f002c009c009000a199c003805303460c3442a80130a9e167403d866105ae139427980771492040c0fe8645025e32ac0ab85cb045a14d4366860d0d01004e18680050026139427980170ac21caa00bc5b30012001418688550346014c33380071232005c0fe831d0ab619840138644802f0024002830d10aa014c003888901d21dfc4f1856b0ee61c841dc40138012001418688550346014c00382d70026005c27284f30cea032c3bf81fd012e00c200bc0050012000c097802f06de2082009c30d00120b5c00288550346139427986750206032c0fe801c8023004403f8123008d004600580050b6a080460489c903fe139427986750091003e0098007001600440a680050012014c428807b07ba003c26b8b890035004600380190f92002c0088857002e1fdc0cf820b08c9005e003800b0032004442b8017000e1f240028009061a21540d1805310a2199c0738321064607f427284f30cea00ac2d9855b105a1984016836f00b2074c0ab812f081e00c635a8772805b0024671803f0e5d00ae0738007001200140298851029a00741ee84d7171205841e5836f145a016200ec00500120074013c12f02ae20840ac81d300590076003877f0e3a1592008c007000a002433380530c5a16b42f5892f09ca090412b830d006e028c42a8043020607f40084019800e002c0a680050012068c0298851070a16d400c801d044e051c2d0857707ba18442ec8d2109ae140433f8334803b009c009c007002500662da80190061006e003807900bd002e005838500360074019878300ba1e6c212802b01d60cec05c829901020f52019c01d0016006c030829e803b002c00d80a500fd006e0038793007601843fb8033067e020c142400b800e002c00d80350f261e1c2128009000a014c3ca80070f2600743c685b3006e1e6c1f3802b839a00ac0c94037801200142f5845909ca028c27980df00fa18ca00ec005003a002201ac00b00120014029803b006e1f2c11082410c5a00d201bc0a5000a00dc004403b800e001400487c900e2088431682408017001c0058793053e001c3c985b5047e0c5c00c842506921e6c0fd82bc8057069c611400b801600aa01bc4bf003a0ada015c02b006e029401e86631a1d00c600280090cce16d42f5892f09e62b942728030806f16d40158019006b02940e6803d0326) (ReplayFast.packedGroup 1 0x109ea0012000c00500120004001859d000e041427985a10c1a003a003c00b000616742a78001000a002400380cd001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4033,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z879 50),Z1869,Z2807⟩,⟨Z287,(R Z1072 u69 69),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z460,Z1228,Z2382,Z3525⟩,⟨(R u93 Z644 93),(R u93 Z1595 93),(R (R Z2618 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u101 (R Z1904 u69 69) 101),Z2839⟩,⟨(R u71 Z319 71),(R u7 Z1135 7),Z2188,Z3310⟩,⟨Z484,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2415,Z3637⟩,⟨(R u7 Z714 7),(R (R Z1655 u80 80) u94 94),(R u50 Z2651 50),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u37 (R u7 Z1971 7) 37),Z2897⟩,⟨(R u7 Z344 7),(R u71 Z1172 71),Z2254,Z3352⟩,⟨Z520,Z1434,Z2469,Z3703⟩,⟨Z764,Z1756,Z2679,Z3986⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4146,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1017,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z418 65),(R Z1208 u22 22),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3427⟩,⟨Z582,(R (R Z1521 u22 22) u29 29),(R u50 Z2554 50),Z3896⟩,⟨(R u1 Z814 1),Z1825,(R (R Z2748 u113 113) u125 125),(R Z4008 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u37 Z1880 37),Z2813⟩,⟨Z291,Z1108,Z2117,Z3245⟩,⟨Z469,Z1233,Z2389,Z3551⟩,⟨(R u46 Z665 46),Z1609,Z2630,Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z928 27),(R u46 (R u37 Z1910 37) 46),Z2855⟩,⟨(R u71 Z327 71),(R u7 Z1143 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3316 u124 124) u126 126)⟩,⟨Z491,(R u122 Z1334 122),Z2427,Z3651⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3968⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,Z989,(R u101 (R u71 Z1997 71) 101),Z2906⟩,⟨(R u71 Z366 71),Z1182,Z2262,Z3384⟩,⟨(R Z543 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z2484 u80 80) u110 110),Z3752⟩,⟨Z770,(R Z1763 u114 114),(R (R Z2694 u114 114) u124 124),Z3990⟩⟩,⟨⟨⟨Z182,Z4158,Z182,Z182⟩,Z1021,Z2051,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z443,Z1213,(R u46 Z2336 46),Z3488⟩,⟨(R Z593 u80 80),(R u27 Z1560 27),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3904⟩,⟨(R u1 Z823 1),(R (R Z1840 u44 44) u164 164),(R u62 (R u50 Z2758 50) 62),(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u101 Z1890 101),Z2824⟩,⟨(R Z296 u69 69),Z1121,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z476,(R u57 Z1245 57),Z2401,Z3602⟩,⟨(R (R Z699 u80 80) u94 94),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2643 u113 113),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R u101 Z1934 101),Z2875⟩,⟨(R u71 Z332 71),(R u7 Z1149 7),(R Z2218 u105 105),Z3321⟩,⟨Z497,(R u27 Z1355 27),Z2435,Z3666⟩,⟨(R u71 Z745 71),(R u50 Z1726 50),(R u50 Z2660 50),Z3972⟩⟩,⟨⟨⟨Z156,Z4132,Z156,Z156⟩,(R (R Z995 u28 28) u148 148),Z2022,Z2910⟩,⟨Z387,Z1199,(R Z2272 u124 124),Z3390⟩,⟨Z548,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u57 (R u50 Z2493 50) 57),Z3757⟩,⟨Z775,(R (R Z1788 u3 3) u33 33),Z2700,Z3995⟩⟩,⟨⟨Z186,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2055,(R u62 (R u46 Z3166 46) 62)⟩,⟨Z450,Z1220,(R u46 Z2342 46),Z3496⟩,⟨(R Z598 u80 80),(R u27 Z1572 27),Z2600,Z3919⟩,⟨(R u65 Z843 65),Z1846,(R u62 (R u50 Z2770 50) 62),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z914 u114 114),(R u101 Z1896 101),Z2833⟩,⟨(R u7 Z314 7),(R Z1126 u94 94),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨Z480,Z1293,Z2409,Z3610⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z1641,Z2647,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z964 u91 91),(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨(R u27 Z505 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u46 Z2450 46),Z3690⟩,⟨(R u71 Z751 71),(R Z1734 u33 33),(R u60 Z2664 60),Z3979⟩⟩,⟨⟨⟨Z160,Z4139,Z160,Z160⟩,Z1005,Z2028,(R u57 Z2925 57)⟩,⟨(R u1 Z401 1),(R Z1203 u22 22),Z2276,Z3417⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1512,(R u57 Z2506 57),Z3825⟩,⟨Z779,Z1814,(R u37 Z2716 37),(R Z4004 u22 22)⟩⟩,⟨⟨Z190,(R u93 Z1058 93),Z2059,Z3211⟩,⟨Z455,Z1224,(R u46 Z2347 46),Z3506⟩,⟨(R u93 Z635 93),(R u93 Z1583 93),Z2610,Z3926⟩,⟨Z866,Z1864,(R (R Z2801 u114 114) u126 126),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4066,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z880 50),Z1870,Z2808⟩,⟨Z288,Z1103,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z462,Z1229,Z2383,Z3545⟩,⟨(R Z647 u69 69),(R Z1604 u91 91),(R (R Z2619 u59 59) u179 179),Z3940⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u27 Z922 27),Z1905,Z2841⟩,⟨(R u71 Z320 71),(R u7 Z1137 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨Z485,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2418,Z3644⟩,⟨(R u7 Z716 7),(R (R Z1656 u80 80) u94 94),(R u60 Z2652 60),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u37 (R u7 Z1973 7) 37),Z2898⟩,⟨(R Z360 u136 136),(R u71 Z1174 71),Z2256,Z3353⟩,⟨Z523,Z1437,Z2478,Z3706⟩,⟨Z765,(R Z1759 u114 114),Z2680,Z3987⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,Z1018,Z2034,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u65 Z424 65),Z1209,(R u46 Z2330 46),Z3469⟩,⟨Z587,Z1553,(R u50 Z2560 50),Z3898⟩,⟨(R u1 Z817 1),Z1828,Z2753,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R u37 Z1885 37),Z2815⟩,⟨Z292,Z1109,(R u46 Z2122 46),Z3246⟩,⟨Z470,Z1234,Z2392,Z3598⟩,⟨(R u46 Z668 46),Z1614,Z2639,Z3947⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z932 27),(R u37 Z1911 37),Z2856⟩,⟨(R u71 Z328 71),(R u7 Z1145 7),Z2201,Z3317⟩,⟨Z493,(R (R Z1335 u89 89) u94 94),Z2430,Z3661⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2657,Z3969⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z2907⟩,⟨(R u71 Z367 71),Z1187,Z2264,Z3385⟩,⟨(R Z545 u91 91),(R (R Z1445 u91 91) u124 124),(R (R Z2485 u80 80) u110 110),Z3753⟩,⟨Z771,Z1765,(R (R Z2695 u114 114) u124 124),Z3991⟩⟩,⟨⟨⟨Z183,Z4161,Z183,Z183⟩,Z1022,Z2052,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z444,Z1215,(R u62 (R u46 Z2339 46) 62),Z3491⟩,⟨(R Z594 u80 80),Z1562,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3910⟩,⟨(R u1 Z827 1),(R (R Z1842 u44 44) u164 164),(R u62 (R u50 Z2764 50) 62),(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,(R u101 Z1891 101),Z2829⟩,⟨(R u7 Z304 7),(R Z1123 u94 94),(R u122 Z2157 122),(R (R Z3259 u123 123) u125 125)⟩,⟨Z477,(R u57 (R u27 Z1250 27) 57),Z2404,Z3603⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4109,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R u101 Z1935 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1151 u151 151),(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨(R u27 Z499 27),(R u27 Z1358 27),(R u46 Z2437 46),Z3668⟩,⟨(R u71 Z746 71),(R u50 Z1728 50),(R u60 (R u50 Z2661 50) 60),Z3973⟩⟩,⟨⟨⟨Z157,Z4133,Z157,Z157⟩,(R (R Z996 u28 28) u148 148),Z2023,Z2911⟩,⟨(R u1 Z389 1),Z1200,(R Z2273 u124 124),Z3412⟩,⟨Z551,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u57 (R u50 Z2497 50) 57),Z3820⟩,⟨Z776,(R (R Z1791 u3 3) u33 33),(R u37 Z2703 37),Z3998⟩⟩,⟨⟨Z187,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2056,(R u62 (R u46 Z3168 46) 62)⟩,⟨Z451,Z1221,(R u62 (R u46 Z2343 46) 62),Z3500⟩,⟨Z599,(R Z1577 u29 29),Z2604,Z3920⟩,⟨(R u65 Z849 65),Z1852,Z2783,Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R Z915 u114 114),(R u101 Z1898 101),Z2834⟩,⟨(R u7 Z315 7),(R Z1127 u94 94),Z2181,Z3298⟩,⟨Z481,Z1296,Z2411,Z3613⟩,⟨Z705,Z1650,(R u50 Z2648 50),Z3956⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z968 u91 91),(R Z1957 u110 110),Z2890⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),Z2250,Z3327⟩,⟨(R u27 Z509 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩,⟨(R Z754 u80 80),Z1749,(R u60 Z2665 60),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,Z1011,Z2029,(R u57 Z2926 57)⟩,⟨(R u1 Z402 1),(R Z1204 u22 22),(R u46 (R u37 Z2278 37) 46),Z3420⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u62 Z1513 62),(R u50 Z2545 50),Z3854⟩,⟨Z780,Z1817,(R Z2722 u181 181),(R Z4005 u22 22)⟩⟩,⟨⟨Z191,(R u93 Z1060 93),Z2060,Z3225⟩,⟨Z456,Z1225,(R u62 (R u46 Z2348 46) 62),Z3519⟩,⟨(R u93 Z637 93),Z1588,Z2613,Z3930⟩,⟨(R u50 Z868 50),Z1865,(R (R Z2804 u114 114) u126 126),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4067,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u50 Z884 50),(R u37 Z1873 37),Z2810⟩,⟨Z289,Z1105,(R u57 Z2083 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z465,Z1230,Z2385,Z3546⟩,⟨Z652,Z1606,(R (R Z2620 u59 59) u179 179),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u37 Z1906 37),Z2843⟩,⟨(R u71 Z321 71),(R u7 Z1139 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3312 u124 124) u126 126)⟩,⟨Z487,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z3645⟩,⟨(R u7 Z720 7),(R Z1657 u80 80),Z2654,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4122,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R u37 (R u7 Z1974 7) 37),Z2903⟩,⟨(R u71 Z361 71),(R u71 Z1175 71),Z2258,Z3359⟩,⟨Z526,(R (R Z1442 u91 91) u124 124),(R Z2482 u110 110),Z3746⟩,⟨Z768,(R Z1761 u114 114),Z2683,Z3988⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,Z1019,Z2035,(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨(R (R Z436 u89 89) u105 105),Z1210,(R u62 (R u46 Z2332 46) 62),Z3470⟩,⟨Z588,(R u27 Z1558 27),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3900⟩,⟨(R u1 Z819 1),Z1831,(R u50 Z2754 50),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2817⟩,⟨Z293,Z1112,(R u46 Z2124 46),Z3247⟩,⟨Z472,(R u57 (R u27 Z1239 27) 57),Z2394,Z3599⟩,⟨(R u46 Z671 46),Z1620,(R (R Z2641 u113 113) u123 123),Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z935 27),(R u46 (R u37 Z1913 37) 46),Z2859⟩,⟨(R u71 Z330 71),(R u7 Z1146 7),Z2203,Z3318⟩,⟨Z494,(R u27 Z1352 27),Z2432,Z3663⟩,⟨(R Z728 u143 143),Z1712,(R u60 (R u50 Z2658 50) 60),Z3970⟩⟩,⟨⟨⟨Z153,Z4130,Z153,Z153⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2908⟩,⟨(R u71 Z370 71),Z1189,Z2267,Z3386⟩,⟨Z546,(R u93 Z1487 93),(R (R Z2487 u80 80) u110 110),Z3754⟩,⟨Z772,Z1773,(R (R Z2697 u114 114) u124 124),Z3992⟩⟩,⟨⟨⟨Z184,Z4164,Z184,Z184⟩,Z1023,Z2053,(R u57 Z3116 57)⟩,⟨Z446,Z1217,(R u46 Z2340 46),Z3493⟩,⟨(R Z595 u80 80),Z1563,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3914⟩,⟨(R Z833 u145 145),(R (R Z1843 u44 44) u164 164),(R u50 Z2765 50),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u101 Z1892 101),Z2830⟩,⟨(R u7 Z305 7),(R Z1124 u94 94),(R u122 Z2159 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z478,(R u57 (R u27 Z1251 27) 57),Z2406,Z3604⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z334,(R u71 Z1158 71),(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨Z500,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u46 Z2439 46),Z3670⟩,⟨(R u71 Z748 71),(R u50 Z1729 50),(R u60 (R u50 Z2662 50) 60),Z3975⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,Z1001,Z2025,(R u57 Z2923 57)⟩,⟨(R u1 Z395 1),Z1201,(R Z2274 u124 124),Z3413⟩,⟨Z557,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z2499 57),Z3823⟩,⟨Z777,Z1799,(R u37 Z2712 37),(R Z3999 u22 22)⟩⟩,⟨⟨Z188,(R u93 Z1051 93),Z2057,(R u62 (R u46 Z3178 46) 62)⟩,⟨Z452,Z1222,(R u62 (R u46 Z2345 46) 62),Z3501⟩,⟨(R u93 Z628 93),(R u93 Z1581 93),Z2606,Z3922⟩,⟨(R (R Z859 u89 89) u113 113),Z1859,Z2795,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,(R u101 Z1899 101),Z2836⟩,⟨(R u7 Z316 7),(R Z1128 u94 94),Z2183,Z3299⟩,⟨Z482,Z1305,Z2412,Z3632⟩,⟨(R u7 Z710 7),(R (R Z1653 u80 80) u94 94),(R u60 (R u50 Z2649 50) 60),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z969 u91 91),Z1958,Z2893⟩,⟨(R u7 Z342 7),(R u71 Z1169 71),Z2251,Z3328⟩,⟨(R u27 Z512 27),Z1431,Z2466,Z3692⟩,⟨Z759,Z1751,Z2666,Z3981⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4142,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1014,Z2030,(R u57 Z2927 57)⟩,⟨(R Z410 u137 137),(R Z1205 u22 22),(R u46 (R u37 Z2281 37) 46),Z3424⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u62 Z1516 62),(R u50 Z2548 50),Z3866⟩,⟨Z782,Z1818,(R u101 Z2736 101),(R Z4006 u22 22)⟩⟩,⟨⟨Z284,(R u93 Z1064 93),(R u57 Z2067 57),Z3226⟩,⟨Z457,Z1226,(R u62 (R u46 Z2349 46) 62),Z3522⟩,⟨Z638,Z1589,(R (R Z2615 u59 59) u179 179),Z3932⟩,⟨(R u50 Z873 50),Z1867,(R (R Z2805 u114 114) u126 126),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z885 u22 22),(R u37 Z1879 37),Z2811⟩,⟨Z290,Z1106,(R Z2086 u33 33),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z467,Z1231,Z2388,Z3548⟩,⟨(R u46 Z662 46),Z1608,Z2626,Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z926 27),(R u46 (R u37 Z1907 37) 46),Z2850⟩,⟨(R u71 Z322 71),(R u7 Z1141 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z490,(R u122 Z1330 122),Z2424,Z3649⟩,⟨(R u7 Z722 7),(R (R Z1658 u80 80) u94 94),(R u60 Z2655 60),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R u101 (R u71 Z1988 71) 101),Z2904⟩,⟨(R u71 Z364 71),Z1177,Z2260,Z3382⟩,⟨(R Z540 u91 91),(R (R Z1443 u91 91) u124 124),(R (R Z2483 u80 80) u110 110),Z3749⟩,⟨Z769,(R Z1762 u114 114),Z2692,Z3989⟩⟩,⟨⟨⟨Z181,Z4152,Z181,Z181⟩,Z1020,Z2048,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z440,Z1212,(R u62 (R u46 Z2335 46) 62),Z3472⟩,⟨Z592,(R u27 Z1559 27),(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z3902 u22 22)⟩,⟨(R u1 Z821 1),(R (R Z1839 u44 44) u164 164),(R u62 Z2755 62),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u101 Z1889 101),Z2821⟩,⟨(R Z295 u69 69),Z1115,(R u46 Z2135 46),Z3257⟩,⟨Z473,(R u57 Z1244 57),Z2398,Z3601⟩,⟨Z683,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u3 3),(R u101 Z1932 101),Z2863⟩,⟨(R u71 Z331 71),(R u7 Z1148 7),(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨(R u27 Z496 27),(R u27 Z1353 27),Z2434,Z3665⟩,⟨(R u71 Z742 71),(R u50 Z1724 50),(R u50 Z2659 50),Z3971⟩⟩,⟨⟨⟨Z155,Z4131,Z155,Z155⟩,(R (R Z994 u28 28) u148 148),Z2011,Z2909⟩,⟨(R Z386 u80 80),Z1191,(R Z2270 u124 124),Z3388⟩,⟨Z547,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u57 (R u50 Z2490 50) 57),Z3756⟩,⟨Z774,(R (R Z1787 u3 3) u33 33),(R (R Z2699 u114 114) u124 124),Z3994⟩⟩,⟨⟨Z185,Z1036,Z2054,(R u57 Z3117 57)⟩,⟨Z447,Z1219,(R u62 (R u46 Z2341 46) 62),Z3495⟩,⟨(R Z597 u80 80),(R u27 Z1571 27),Z2594,Z3916⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u164 164),(R u62 Z2767 62),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z913 u114 114),(R u101 Z1895 101),Z2832⟩,⟨(R u7 Z306 7),Z1125,(R (R Z2165 u105 105) u110 110),(R Z3262 u123 123)⟩,⟨Z479,Z1288,Z2408,Z3609⟩,⟨(R (R Z703 u94 94) u110 110),Z1639,(R (R Z2646 u113 113) u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,(R u101 Z1938 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u71 Z1161 71),(R Z2221 u123 123),Z3324⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2444,Z3689⟩,⟨(R u71 Z749 71),(R u50 Z1732 50),(R u50 Z2663 50),Z3976⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1004,Z2026,(R u57 Z2924 57)⟩,⟨(R u1 Z396 1),Z1202,(R Z2275 u124 124),Z3415⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u57 Z2503 57),Z3824⟩,⟨Z778,Z1813,(R u37 Z2714 37),(R Z4002 u22 22)⟩⟩,⟨⟨Z189,(R u93 Z1054 93),Z2058,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z454,Z1223,(R u62 (R u46 Z2346 46) 62),Z3505⟩,⟨(R u93 Z631 93),(R u93 Z1582 93),Z2607,Z3924⟩,⟨Z864,Z1861,(R (R Z2800 u114 114) u126 126),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z919 27),(R u101 Z1901 101),Z2837⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1129,Z2185,Z3300⟩,⟨Z483,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3635⟩,⟨(R u7 Z713 7),(R Z1654 u94 94),(R u50 Z2650 50),Z3960⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,Z970,(R u37 (R u7 Z1962 7) 37),Z2896⟩,⟨(R u7 Z343 7),(R u71 Z1171 71),Z2253,Z3351⟩,⟨(R Z515 u3 3),Z1432,Z2467,Z3701⟩,⟨Z761,Z1753,(R u60 Z2667 60),Z3984⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4143,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1016,Z2031,(R u57 Z2928 57)⟩,⟨(R u65 Z415 65),(R Z1206 u22 22),(R u101 Z2317 101),Z3425⟩,⟨Z581,(R u62 Z1519 62),(R u50 Z2551 50),Z3868⟩,⟨Z811,Z1822,(R u101 Z2742 101),(R Z4007 u22 22)⟩⟩,⟨⟨Z285,(R u93 Z1067 93),(R u57 Z2074 57),Z3231⟩,⟨Z459,Z1227,(R u46 Z2351 46),Z3524⟩,⟨(R u93 Z641 93),(R u93 Z1594 93),(R (R Z2616 u59 59) u179 179),Z3938⟩,⟨Z878,Z1868,Z2806,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
