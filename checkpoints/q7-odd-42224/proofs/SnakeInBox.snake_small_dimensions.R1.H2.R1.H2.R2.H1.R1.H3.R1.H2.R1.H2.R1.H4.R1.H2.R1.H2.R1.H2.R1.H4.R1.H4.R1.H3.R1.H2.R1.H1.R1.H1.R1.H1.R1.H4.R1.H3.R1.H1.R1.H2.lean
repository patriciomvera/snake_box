import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2391772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (lf 8265006124671624773776) (lf 35738356244535) (lf 9003074083391570215076)) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (lf 10920940888539839889416) (lf 680003) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 102265050841116) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 1958095) (lf 966760)) (node (node (lf 85837127663781805736280084) (lf 13893107776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651925158) (lf 12839366271999406604316) (lf 3187075))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (lf 3020202019) (lf 106115691405495) (lf 7047274597)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 15369543813) (lf 140753327751344)) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (lf 11879702701) (lf 12470404365078690807826) (lf 17114816731)) (node (node (lf 2214846487) (lf 16912449603) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665754) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 7084410014100092207262) (lf 68726792429613)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 97318390292621) (lf 745549) (lf 2023651)) (node (node (lf 101715631349911) (lf 117659287601196) (lf 101715631349911) (lf 101715631349911)) (lf 450611) (lf 52232775720983) (lf 1139548161054703804)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 123710025113761) (lf 3490073))) (node (node (node (lf 84122371432581) (lf 3375461) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 141300197744825) (lf 139104127590605)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 6241755205) (lf 974935)) (node (node (lf 87421711769747) (lf 138550679928886) (lf 87421711769747) (lf 87421711769747)) (lf 169328146415636) (lf 1549291054346977304) (lf 9445881521099733975230)) (node (lf 123705863954589) (lf 8389107741) (lf 8634112179769926238370) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (lf 2885984291) (lf 35738356211759) (lf 108203214782563847118798886)) (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (lf 97318121824393) (lf 1728707) (lf 17248936173)) (node (node (lf 84022336846697872777953286) (lf 13892812828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 15101206733) (lf 2056315)) (node (node (lf 88521223397517) (lf 126456722931776) (lf 88521223397517) (lf 88521223397517)) (lf 9076653868811560468630) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 106115691372719) (lf 1925227)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 15503909063) (lf 1007715)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 14698602707) (lf 2072701)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 138001528610971) (lf 9371954918371161129118) (lf 3244303))) (node (node (node (lf 73735) (lf 3211609) (lf 73735) (lf 73735)) (lf 1368103) (lf 1581121) (lf 15906726117)) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915728511141) (lf 876635) (lf 2056403)) (node (node (lf 6789122479188201341064) (lf 138550008840236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 103367511432038939215052822) (lf 14093884496544902529086)) (node (node (lf 35736342749209) (lf 139652339056726) (lf 35736342749209) (lf 35736342749209)) (lf 8389107771) (lf 1153045214564843680) (lf 3277083))) (node (node (node (lf 11342520453) (lf 3539301) (lf 11342520453) (lf 11342520453)) (lf 127005875298467) (lf 141300197728441) (lf 9298226494919463764140)) (node (node (lf 1677893637) (lf 13087473688) (lf 1677893637) (lf 1677893637)) (lf 7449485359) (lf 14027432077) (lf 8523800631)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 6241869851) (lf 17249067261)) (node (lf 88521223381137) (lf 103916399599773) (lf 59930430971973) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (lf 12013838499) (lf 69823350956063) (lf 135805726941383)) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (lf 828759099802173604) (lf 1679557) (lf 17248919761)) (node (node (lf 100615582834835) (lf 126454307012636) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 123709085556881) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 14362001475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288604825) (lf 105785658223678075989245982) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (lf 6778298373) (lf 140200686117023) (lf 16040960235)) (node (node (lf 5436088337) (lf 12214255623) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 14027382921) (lf 679987)) (node (node (lf 48930482233365) (lf 139649252048936) (lf 48930482233365) (lf 48930482233365)) (lf 12953460909) (lf 16376283332) (lf 14020088513050138345532)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029098) (lf 53332690051161) (lf 3490065))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 1441187619047702576) (lf 130307900350637)) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (lf 130304812884133) (lf 1794253) (lf 1728691)) (node (node (lf 828750302635278472) (lf 12214362166) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282388627) (lf 999917328870719638) (lf 115457101795695841518534718)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 4362575917) (lf 6913040483) (lf 3473693))) (node (node (node (lf 11342651529) (lf 3244399) (lf 11342651529) (lf 11342651529)) (lf 8486322024707295297670) (lf 7121298999747529801888) (lf 13503516619794991923246)) (node (node (lf 10268876947) (lf 123155503644696) (lf 10268876947) (lf 10268876947)) (lf 7449468967) (lf 1062963875027648652) (lf 17114783959)) (node (node (lf 120409073868947) (lf 123157785346106) (lf 120409073868947) (lf 120409073868947)) (lf 11437512784544503578662) (lf 16846151899) (lf 17249067201)) (node (lf 123705863938193) (lf 139101174472877) (lf 13134550210374361710628) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 69823216705583) (lf 1071983720075411622)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 828759099802157192) (lf 1613957) (lf 140753462198448)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 11215841098488869093392) (lf 1712273) (lf 16980599019)) (node (node (lf 846763051944411276) (lf 15301640259) (lf 846763051944411276) (lf 846763051944411276)) (lf 105565532782744) (lf 140202833862871) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 140200551866543) (lf 1941613)) (node (node (lf 10805715085) (lf 12885426183) (lf 10805715085) (lf 10805715085)) (lf 59926672416805) (lf 13289160840) (lf 2007267)) (node (node (lf 10330573015638421438472) (lf 11543273516) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11879653521) (lf 134154513055892) (lf 1153060609606975724)) (node (node (lf 12819095707) (lf 16912449615) (lf 12819095707) (lf 12819095707)) (lf 9224227823600260169882) (lf 12986944728738600517664) (lf 3277079))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 106115691421857) (lf 15906676909)) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (lf 8707655931444491223180) (lf 1794243) (lf 2007269)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 3422855189) (lf 9076798001593970114710) (lf 140204578693311)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311917) (lf 15369789603) (lf 3178789))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 9445602264933327044768) (lf 16040943791)) (node (node (lf 10268876933) (lf 139648178307096) (lf 10268876933) (lf 10268876933)) (lf 12819243183) (lf 909391) (lf 16577650871)) (node (node (lf 51129505521691) (lf 139650460008506) (lf 51129505521691) (lf 51129505521691)) (lf 101717107957927) (lf 68725718605853) (lf 141304224555201)) (node (lf 123708011454617) (lf 1135012671898730652) (lf 1099008066820260036) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (lf 8265006124671624741008) (lf 35738356244527) (lf 1099008066820014244)) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331913224) (lf 811075) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 105563585773596) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 1712209) (lf 966744)) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9076653869361651925142) (lf 1826911) (lf 3195139))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (lf 6778298403) (lf 106115691405487) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 1630279) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 11274936360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783081) (lf 1761491) (lf 17114816699)) (node (node (lf 2080595991) (lf 16913031292) (lf 2080595991) (lf 2080595991)) (lf 94905178115550791936065562) (lf 140202699612319) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (lf 774711505958748292) (lf 9371810785588751483038) (lf 68726792233005)) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (lf 103915460059301) (lf 876621) (lf 2023635)) (node (node (lf 88520954912905) (lf 123156845821996) (lf 88520954912905) (lf 88520954912905)) (lf 483379) (lf 47834326425623) (lf 1153060609204256956)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 140752589668560) (lf 3522841))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (lf 127005875314855) (lf 141300197744801) (lf 139104127590573)) (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 7315628109) (lf 974903)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 1387141673934684180) (lf 1794139) (lf 9445881521099197104318)) (node (lf 106113677910169) (lf 106115557187757) (lf 1876069) (lf 3408169)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 35738356211743) (lf 108203214755541699262988326)) (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (lf 101716168335497) (lf 1859779) (lf 16040960209)) (node (node (lf 84023517438318590189256710) (lf 117658213859356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941189365801) (lf 1712333) (lf 8523849851)) (node (node (lf 86322065875085) (lf 138551351017536) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719529) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (lf 6778331173) (lf 106115691372703) (lf 7449976939)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 8486466157489704943750) (lf 1007699)) (node (node (lf 48929945346069) (lf 125355600674856) (lf 48929945346069) (lf 48929945346069)) (lf 97318390276241) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 9371954918370892693662) (lf 3260687))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 35738356260913) (lf 16980484331)) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (lf 103915728511117) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 720660063086346376) (lf 139649520484396) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 103367511432038389123694614) (lf 14093884496544902398014)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 33539064438813) (lf 1153045214564843680) (lf 3326235))) (node (node (node (lf 92919001391241) (lf 3359079) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 106115557105825) (lf 1957999)) (node (node (lf 1946329093) (lf 10201194520) (lf 1946329093) (lf 1946329093)) (lf 3154468903) (lf 15906480325) (lf 7986798647)) (node (node (lf 102815008776339) (lf 12482895930) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 6376087635) (lf 141304359002337)) (node (lf 106113677893785) (lf 139100906021037) (lf 59930430971941) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (lf 15235063971) (lf 34638576148527) (lf 131407143297191)) (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 15369609413) (lf 17248919729)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 14027432081) (lf 8523833451)) (node (node (lf 720662262378037388) (lf 14362894422) (lf 720662262378037388) (lf 720662262378037388)) (lf 105565532897448) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3195211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88255274378863047984037892) (lf 105015911309487) (lf 15906726059)) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (lf 1053944578930204834) (lf 14027366537) (lf 13651140118577370775602)) (node (node (lf 10330320810210796666888) (lf 100067101294636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879686289) (lf 14094467220) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029082) (lf 53332690018337) (lf 3178773))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 1441187619047702560) (lf 139104127639725)) (node (node (lf 10134659219) (lf 16912449543) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 1925325) (lf 9224480056518695862450)) (node (node (lf 828750302635262088) (lf 13087719478) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824099) (lf 1108007568553951382) (lf 141304358887647)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 4362575901) (lf 7181475939) (lf 3490077))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 9445602264933595545776) (lf 13503584176538449985582)) (node (node (lf 10537312403) (lf 125354526933016) (lf 10537312403) (lf 10537312403)) (lf 7449600047) (lf 663631) (lf 17114783927)) (node (node (lf 981871590655615122) (lf 125356808634426) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503578646) (lf 14967070875) (lf 141304358772929)) (node (lf 123708011454621) (lf 139101174472861) (lf 13134568224772871192612) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (lf 8338730055520019054755) (lf 69823216705567) (lf 1108012517094375590)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 15369543813) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 102265856147496) (lf 100615985488019) (lf 100615985488019)) (lf 11215908654132681342992) (lf 15101206673) (lf 16980599003)) (node (node (lf 846764701413179532) (lf 15302418532) (lf 846764701413179532) (lf 846764701413179532)) (lf 1531963) (lf 123710025162911) (lf 3490053))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 140200551866527) (lf 68726792478821)) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (lf 90671650296583557193433100) (lf 13960265864) (lf 2007251)) (node (node (lf 88520954929301) (lf 13087637548) (lf 88520954929301) (lf 88520954929301)) (lf 12953460881) (lf 16376168596) (lf 9445872513900345131196)) (node (node (lf 14966579355) (lf 16913129596) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 12986944728738600452128) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707747) (lf 141300197744829) (lf 16980484301)) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486540) (lf 1925315) (lf 2023543)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141673934684180) (lf 6510288983) (lf 140203773386943)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 15772475619) (lf 3211559))) (node (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (lf 57727649128485) (lf 9445602263833815416992) (lf 17114718439)) (node (node (lf 10537312389) (lf 92369446043676) (lf 10537312389) (lf 10537312389)) (lf 11745452199) (lf 1712335) (lf 1144050110474928310)) (node (node (lf 51129237069837) (lf 12885450816) (lf 51129237069837) (lf 51129237069837)) (lf 101717107859607) (lf 68725987057741) (lf 17248821441)) (node (lf 123708011454609) (lf 1135011022429847708) (lf 1099008066820260004) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (lf 1335331) (lf 35738356244511) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335525) (lf 1614019) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 13087506460) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 1513262256791076940) (lf 7919698008)) (node (node (lf 85837127663781805736230924) (lf 123158187999296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076626847213796245654) (lf 69825498701915) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 3020234789) (lf 106115691405471) (lf 7047274537)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 12027664488512300269574) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 13892911144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702697) (lf 1794259) (lf 16846250171)) (node (node (lf 4228112411) (lf 17046683715) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 140202699579551) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (lf 1026913085091496068) (lf 9371810785588483047582) (lf 13429788191944845590604)) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 745551) (lf 2023603)) (node (node (lf 101715631349909) (lf 125355869110316) (lf 101715631349909) (lf 101715631349909)) (lf 417827) (lf 103367511432038939215151174) (lf 2089087)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 123709957996704) (lf 3195163))) (node (node (node (lf 92919001325701) (lf 3424613) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 106115557171377) (lf 130307497500845)) (node (node (lf 1946329107) (lf 105563317338136) (lf 1946329107) (lf 1946329107)) (lf 3288719399) (lf 14027432133) (lf 8523800679)) (node (node (lf 120407194837147) (lf 105565599039546) (lf 120407194837147) (lf 120407194837147)) (lf 169328817504276) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 123705863954585) (lf 106115557187741) (lf 59930430972003) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 69823350956087) (lf 108203214782563297027211302)) (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (lf 101716168319113) (lf 1613893) (lf 16040960177)) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622125) (lf 14027432081) (lf 8389615723)) (node (node (lf 88521223348365) (lf 139650862661696) (lf 88521223348365) (lf 88521223348365)) (lf 106115288719513) (lf 69825364418591) (lf 3285391))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 3020201989) (lf 140200686117047) (lf 7315742763)) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 14027382981) (lf 1007667)) (node (node (lf 48930482233367) (lf 126455112319016) (lf 48930482233367) (lf 48930482233367)) (lf 11879686313) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 138001260044443) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 35738356162593) (lf 15906726061)) (node (node (lf 1543675923) (lf 15301927012) (lf 1543675923) (lf 1543675923)) (lf 130304812916909) (lf 1695949) (lf 1859795)) (node (node (lf 828750302635278484) (lf 102266795671606) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550856883) (lf 122609976533143) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860077) (lf 140752589553824) (lf 3391773))) (node (node (node (lf 10268844169) (lf 3178861) (lf 10268844169) (lf 10268844169)) (lf 6715398561535624495238) (lf 106115288670369) (lf 69826438324327)) (node (node (lf 10182728842672787832836) (lf 13892780056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468971) (lf 13758931085) (lf 7986667575)) (node (node (lf 120407194820755) (lf 13893058618) (lf 120407194820755) (lf 120407194820755)) (lf 65424633159703) (lf 6376087579) (lf 141304359002305)) (node (lf 123705863938201) (lf 139100906021021) (lf 13134568226422340206660) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 34638576148511) (lf 1108016365720846534)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 828755251310133384) (lf 13758931077) (lf 15906513073)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605713) (lf 1843409) (lf 8523833403)) (node (node (lf 846764701413228692) (lf 15033172035) (lf 846764701413228692) (lf 846764701413228692)) (lf 105565532897432) (lf 140202833862875) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 105015911309471) (lf 16040943787)) (node (node (lf 82209907429036952849055752) (lf 12482723847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053944579064422562) (lf 13960265924) (lf 2023669)) (node (node (lf 10330573015638421454868) (lf 102266124582956) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751733905) (lf 16376283284) (lf 139105067180221)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 9224227824150619963546) (lf 53332555800609) (lf 3211543))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 1441187619047604256) (lf 16980484325)) (node (node (lf 10403094675) (lf 16912539772) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 1794255) (lf 16980549861)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 1108003719927611542) (lf 141304358756543)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 8389140541) (lf 15504023779) (lf 3522845))) (node (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 9445602264933595545760) (lf 16040943847)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 11879702699) (lf 647239) (lf 16577781975)) (node (node (lf 981886983952621714) (lf 126456320278586) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512780695877238806) (lf 1126021967331868826) (lf 17249050849)) (node (lf 106113677861009) (lf 139100905906333) (lf 13134568226422339960868) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 69823216672815) (lf 1108016365720617126)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 15369609413) (lf 1153052362329948336)) (node (node (lf 118208171532435) (lf 105564391079976) (lf 118208171532435) (lf 118208171532435)) (lf 97318524526761) (lf 1728595) (lf 16980598971)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 140202833862815) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 140200551833775) (lf 68726792478765)) (node (node (lf 10805715081) (lf 1597575) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307651620) (lf 13960249480) (lf 2007219)) (node (node (lf 84122774184073) (lf 11543371820) (lf 84122774184073) (lf 84122774184073)) (lf 7084346957107568115856) (lf 1761367) (lf 1153060609606975676)) (node (node (lf 12819095703) (lf 17046683727) (lf 12819095703) (lf 12819095703)) (lf 4362575931) (lf 12986944728738332016672) (lf 3408153))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 22541129293829) (lf 22541129293829)) (lf 127004935774371) (lf 106115691389105) (lf 16980484269)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (lf 8707709974640019669132) (lf 1925339) (lf 1040503)) (node (node (lf 10404368998033204142098) (lf 125356540198966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328817618980) (lf 5973401625) (lf 9445881521099734106334)) (node (node (lf 88521357631641) (lf 139654889193596) (lf 88521357631641) (lf 88521357631641)) (lf 4094009373) (lf 15504007331) (lf 3227943))) (node (node (node (lf 95118293049477) (lf 3424627) (lf 95118293049477) (lf 95118293049477)) (lf 10920688686960707141640) (lf 565315) (lf 16040911023)) (node (node (lf 702645114753925252) (lf 94568469331996) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226795) (lf 1695943) (lf 7986815065)) (node (node (lf 51129505521685) (lf 13087801408) (lf 51129505521685) (lf 51129505521685)) (lf 105015642742935) (lf 68725987057693) (lf 1157564759124213952)) (node (lf 7084274890716363292816) (lf 1135012671898615964) (lf 1062975421309026468) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (lf 2617548835) (lf 69823350956091) (lf 61029942616103)) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716705222823) (lf 1630403) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 10469629980) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 1513254010252525584) (lf 852056)) (node (node (lf 88521223397525) (lf 125357211287616) (lf 88521223397525) (lf 88521223397525)) (lf 9076653869361651826838) (lf 69825498701911) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 140200686117051) (lf 7047258153)) (node (node (lf 3288473613) (lf 10470088732) (lf 3288473613) (lf 3288473613)) (lf 102815948431523) (lf 12027736546106338197510) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460911) (lf 1728659) (lf 16846119099)) (node (node (lf 6375596059) (lf 17047249022) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 8265145767599913156766) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284114751620) (lf 9371806279240076607646) (lf 13429720636300764741676)) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (lf 103915460059277) (lf 876623) (lf 2056419)) (node (node (lf 101715094446217) (lf 126455380754476) (lf 101715094446217) (lf 101715094446217)) (lf 417811) (lf 103367511432038939215151126) (lf 14093884496544902529118)) (node (node (lf 35736342749213) (lf 138552827412566) (lf 35736342749213) (lf 35736342749213)) (lf 4094124061) (lf 140752589668512) (lf 3244315))) (node (node (node (lf 10268778629) (lf 3457381) (lf 10268778629) (lf 10268778629)) (lf 127005338427555) (lf 106115557171361) (lf 139104127393965)) (node (node (lf 1946361877) (lf 10201096216) (lf 1946361877) (lf 1946361877)) (lf 4228259887) (lf 15906513101) (lf 8523800663)) (node (node (lf 102814874558611) (lf 12482797626) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 123708011454623) (lf 139101174472891) (lf 57731139264549) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 69823350956079) (lf 131407143526599)) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 6789194545579406164104) (lf 1459208065340948484) (lf 17248936113)) (node (node (lf 87421443301523) (lf 125354795368476) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 15101206733) (lf 8389615707)) (node (node (lf 103914654638229) (lf 1597519) (lf 103914654638229) (lf 103914654638229)) (lf 101717107875993) (lf 105784551419033653416149022) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 6778363941) (lf 140200686117039) (lf 7449960491)) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 13356277897) (lf 811059)) (node (node (lf 48929945346057) (lf 138549740404776) (lf 48929945346057) (lf 48929945346057)) (lf 106114751766673) (lf 16443285653) (lf 1711436586065559612)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 1843297) (lf 3326223))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 11806208975238779502624) (lf 139104127639781)) (node (node (lf 1812111379) (lf 15435874311) (lf 1812111379) (lf 1812111379)) (lf 103915460010125) (lf 1679555) (lf 1859763)) (node (node (lf 828746454143238280) (lf 105565330604086) (lf 828746454143238280) (lf 828746454143238280)) (lf 12282388643) (lf 1108007568553951430) (lf 14093884494345342271550)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 1859683) (lf 3440925))) (node (node (node (lf 11342585993) (lf 3211631) (lf 11342585993) (lf 11342585993)) (lf 8486285992611741450374) (lf 141300197630113) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 15906480269) (lf 17114783975)) (node (node (lf 120409073901723) (lf 117660227125306) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 14967070931) (lf 17249067233)) (node (lf 106113677893777) (lf 106115557073053) (lf 13134568226422340206628) (lf 3440941)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (lf 12013854883) (lf 69823216705591) (lf 1108016365720846502)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 828759099802173576) (lf 1876165) (lf 140753462198480)) (node (node (lf 118208171548823) (lf 94569274638376) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 15101206673) (lf 17114833147)) (node (node (lf 846764701413228684) (lf 15033983072) (lf 846764701413228684) (lf 846764701413228684)) (lf 101717040758936) (lf 123710025195679) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 125905424130211) (lf 140200551866551) (lf 9224444023324234498218)) (node (node (lf 9731940489) (lf 12483354682) (lf 9731940489) (lf 9731940489)) (lf 1417261) (lf 114362498449544) (lf 2056437)) (node (node (lf 10330573015638421454856) (lf 105564659515436) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953460905) (lf 134154513055892) (lf 139104664527037)) (node (node (lf 10671579287) (lf 15436734566) (lf 10671579287) (lf 10671579287)) (lf 9224218816401005428890) (lf 12986944728738600517712) (lf 3227927))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 1441187618913386528) (lf 15906676941)) (node (node (lf 12013707411) (lf 17046683655) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 1925327) (lf 2072821)) (node (node (lf 32437539397651) (lf 13893025846) (lf 32437539397651) (lf 32437539397651)) (lf 837769598262853778) (lf 1108007568553853078) (lf 140204578824415)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 35738221912093) (lf 15772459235) (lf 3178785))) (node (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 9445602264933595480224) (lf 17114718443)) (node (node (lf 10537345173) (lf 138548666662936) (lf 10537345173) (lf 10537345173)) (lf 11879702695) (lf 778319) (lf 16577781943)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (lf 11437512784544503480342) (lf 68725987057755) (lf 17249050817)) (node (lf 123705863905425) (lf 864795044787617948) (lf 130307497435301) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 96114251522628260181950494) (lf 9076870067985174806694)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 13758931077) (lf 140753461969072)) (node (node (lf 118209782145171) (lf 11274838056) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783085) (lf 5839151123) (lf 17114816747)) (node (node (lf 2214846491) (lf 15436636262) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665770) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3227987) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 140200551833759) (lf 68726792429645)) (node (node (lf 11879456905) (lf 1105999) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 647245) (lf 2056439)) (node (node (lf 101715094462613) (lf 13892943916) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 52232775721043) (lf 1153060609606910140)) (node (node (lf 14966579351) (lf 17047347326) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100617059377319) (lf 106115691389089) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 974951)) (node (node (lf 10404369013426501148690) (lf 126456051843126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328817618964) (lf 6510288921) (lf 9445881521099734106302)) (node (lf 106113677910173) (lf 8389107757) (lf 15772442787) (lf 3260711))) (node (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929636) (lf 581699) (lf 17114718383)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1827023) (lf 7919698008)) (node (node (lf 85835946946058649289785356) (lf 12885549120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7010591510958326464662) (lf 68725718491165) (lf 3162371)) (node (lf 8264866511433774596240) (lf 1564735) (lf 1099004218327990436) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2391772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1bf4ab785f22ad60d980a2956710a41bf4ab18646097c14b4aa78f322002543c4fb09fa12ea3eac79f0fa9218e43c87f08f930984051444f81fe01640108007115e24ec22785e3150e191636c8497153a17fa227c93707222a441b6439d8646028a1b4c33706d905664468862800f095405580a900b602340448027004a008c003800300020f741b287fb0ffe1e843cb88070f9e1fbc0c282bf057615a4271862d0996056441b87850f1a1ed43e481090216057c376836886db0a6414b820d048d0da61a4839d06e1095605580a900ba016c0458089004e009412a836b06d219141b6844f154d2abe32e873a955b149429a4aa780ba016c46e8089011609541b480ab0152009c01280230fd2245c1b087ff0f2e1f3c5534aab8dae1cf2553c91d154e299a554c77b0b992a9e550892f154b0fc436b8777154719743a14aa187c215f40c24a9f8cb217e254ec6d90d9a176453c8536950b14543bd86a086db0224045805b00ba09541b4836b015602a40138025089e0db2540c4a909751f7e378855286db01640118025004e016c02e80ab04920224045825506d219143f48a8511be23941948a8111e60d843fd88010f421e6444b886700b623b447480890116017412a836d06d6009c01480590fbe23c428a877b0d3e12f4350866b092218e431884df0be61aa42e185830b2a1d4447c47df8112022c02d805d04aa0db4002800300021c0431082570fbe1e343dc810b1537156c3814a8580b2008c0128027014a016c02e80ff02aa0924044808b04aa008405583690c8a1fa45428391126e22ec4be8a8f003e08d454cca9105252a5e254861a950b0a5414b8a9712fa22ec5428936952f0ca419188af127e2a5605181e302a12a4e0af8a8d8f6a221c3e247e987ba0d6c15d87ff11061fba322c08b00ba19143f4808900b609541b48a8c951f149c07880df0d7a14d2546c08b00ba2a34013802500520014000836110021e644338a8e95230cb419b8936951f17c42f9862d05421f9c3c287db0c42095a546c005000217442e982570542298c3ed47e98c8a0a6c02e824900421fa449088ab122e24ac36c84970a621b343688527003e08e410d4a8b847217fa3f4c025004e02a405580890116016c02e825506d60da42278645049201643f488df11e623941948a81847a0a4a3f4c025004e02a405580890116016c02e825506d60da42278645049203fc02c80211501113e1e987e9089d2a264f7882095032a04543ca87047a08dc49b893b115e007c1c88a82950f261c4a288cd13360e44542c235003e2a0e078814e95030a4c14a8391065a24da227c3d3089d29ae3da8a63910e1f9a530c5970ae919161ee864482b3022c00287e702b2298a322c0890116016c02e825506d60da405580a9004e0094322844f0fd320843ca87fd06b51e0628a84ba8c8b0224045805b00ba09541b48001000629ac08587e9015602a40468027004a00a401180590042001c002835b14c21ffc400883110661e5c3cc87810f0a1f3c3f7886710da1f6c0c282bf04ae18b43228a7f8ba218842f846458c0a14f412480ff0c8a23cc47488a511da125c25584b88c8b18143224a6f8d9a14c2322c6450afa29bc48e8a679252299c53ec77b14f714542e64a6f94de0e444c2897d130222ec28a84ab097529be5378297052a08dc0a7833712fa22ec53cc0f1003d29de29380de94eb220c4324a7392d222dc00f4a7194ce0542537c151130e07e44e547e9815602a40458089004e00940118005000613042618a6f0796057c15187c910e61fa2537c35b0ffe1e5c3e787ef030a138c15f4a6d83f20542535c0890116016c02e825506d202ac054808d004e009401180070f6a1e144198a6094d315043a54a67923a07e44944a65866e1a7a0acc4c902b20a8a531c8330f8a023404480070006057c14f84ca94c30f741ad87ff0f2e1f3c3f78185057e138c2b4862d0995095600280030002042412a87b910e61f7a52fc1bb02e5297620b874a8f7704d440388990f75296e04984cb0f4e221c4194a59940e0dca52bc5f70a6d295638b873a94a7284c22b4a51904a216e42e885a949f16e4445c88b111a2162526c5230aa928fe51f8896901f1e7c4074a4b9132225a524c1b701b6048a523c5830e8d08461088a4586a2007a521c5230aa5290644e880b9106202a51fc899103d20163cf8804947b148c2a74a3b8ffa22343de4a398c721cb251bc899111128d607885270a6928ce0fb80a290f721ec3594a31866e078c23c47af82c60eca3c9c0930f261eba517c22506b928b603c80c894570f7c514c22f06b9289e0b5801e944b08541384a2383ce07ec0514a21866e0e441484a1f8cb217ea50ec33900d60a5a50dc22b06b928664fb888e942f0d0c1af4a1588a6284e4108a11911a222a507c6df0e01283628d85c894171b7c4f84a098a5a1b4a435c89910d5281e40f8a059132201a501c00b01261e0c44387a69403002c3c3c7890f0d27fe40089fd90f2219a4fdc34106bd209e3cf882693f3002c2658787110220d24fbc7970ffd27d6388872c93e7146c19c869e8f23002c3c9879093e3188438049ef911a1ff24f6c09306321e9444287f293d70fa41d382da93d31c7c39084de93cf07c40f080a293cb098c14b44db89b6007a4f1c55b0abe23ba4f0c4970a61277e4ac855b12b5) (ReplayFast.packedGroup 6 0x53c5848b4f15be1c744c581e301460a9421183ae8fcf25b44b28935152a2b9c5684785804201640118025004e029405480ab01fe001c5a8805b011602240028003000205fc3e787d10f2e1e643ff87f115b60d8c084833f06861ed43c287e716aa0a8c0a88a87159a2d1435f8ad515c52d5e2c3874a95c724cc597893695ab2b545714b4596ae2d6c49981af16892d6e5508b5d15ea028c0f1843516b624da5aec94f126611645adc2bb05360ee25abcb4f07c62b8a5aac96d129a259455e8a9496a32d441c78b4b120a229c48488ff15b61ff43ca8821160e0eec1ea83bd07a2244c48088fd0e3a2c245ab80a316aa0ec41d982a7144d2d660d78aa096af0a941d88b5587fe11525a9cb0901aa007c11a82a707622b040dc8b4c94f30edc1538a7896a32d2c48488a7120a2c1c1dd83d5077a0f44489890111fa1c745a7cb0902a2053c5508adf835e0354051801f063a08d456f4aa187660edc0d98aa0969b0c740514b4b87a602b60bf80ad06c92d261f6873c968f10dc1c14b4581462bd612f843306fd0d6e0bf835b015b27dc3e7400780ba016c05688dd000e23ec57a891d03d603fc02c8b4181ee052a57ac0ad00ba016c57a88dc85470aec15f862d05452cf63668534960314242e648598e321c6c26f47c58dae056e1f9873c815b2cf402d815b0ffa1e5442c8007015a02a404487c5160223c23e2c00300022d040ae87c50f0a1ed4084810b16871b8c54d4b418ada15a42dd4b01967a016c58088e5000e236c59fc1f314f92c0602d8155015602a4013802500422c043fe879510422c7645288e9160e11541dd83d5077a0ffc47b88e30e3a2c7259ecaf5000e03fc052802700520164010815b0f1320043cc88670f120e3c1c8897d1176240c4a786e301ee1c0c0a58aef03da261c4c28a7f0ab626244c18b3b8a462bf23c4cb29120a229c48489031506054400f81e301460c8c598415b800e016c0448027004a000c0008adb06c204241a187b702b61e243e34b3983da29ea58fc6e30e052bd658087fd0f2a2084003815501fe02ac054805b014a0224013802500b2000c0008b0708aa0eec1e883d5077a0ffc0ad87c50f0a1ed4084810b0dc61034381855b150e2bd407b814b03ba07b44e788c913a2250c4b880a30e2e0a941da4af5921a244c48a876b15e9095654388a71226243428a81e51622095458f80a2966f0f441de8934966b292c4444b33885e10c40514b31852e083414c4b2f88420e0a596c25b07092cae12f80a2965303dc0a74b01800e016c0448027004a000c000836506c20ef41a08b0102b52c9e1ea8b06964b0c9414b4b2387a20f544a44b21865a08f414c4b1f864a0db258ec3b316130d541a9801e95430bf40514a67846e0a520e1c5990aad001e0118025004e017405481c300b62374584891d000e245c552892f07c20d943ff87970f9e2a845334b1b8baa17e258cc6630bf52c5e36f86e1125a12a449347cd911a1f3258ac6390d352c4e32a85fa96230cb432e86a0961f170c2e681b503f92c3627587389617098c14a41c383862c261e980ab0152009c0128b0786ca2bee57d87fc960b1c5c39c4b038cf61d7a580ca8d0211095628a84bb09fa028c192825495ff1c8c1dc4afd89521bd42aa4afb8f2a208422b4af98e162bde320872c95df125c36c8645046e007c576c0f10a4e14da56cc3250145113e37189f084ab0a5c14c83030a2a1a6c2fb84bc84231c4439741c380b6113c4728ad90652008c0148025004e029405480ff02aa095447688a504220e2c47086e306822b6c3fd87ff10021e843cb8799100e1f3c433837107fe2bb411e828511e629fc47a8aef03852bd638b8aaa95df2bbc33e8699058a0c1a576c05b089e2394108838b11c21b8c12a8059004600a40128027014a02a407f815506822b6c3fd87a1100e0dc41ff88010f32219c3ff87970f9e2b6419488ed114a0a4c57688f314fe23d413081c381462bd41ff83f107c6119c47b88e303862a8420b88f10b3a23e257acaef08ee079c4788aa111ee2a8e36b8aa295db2b64432c6d9092e1964301421180b6113c4728ad90652008402c80230052009401380a5015203fc0aa825511da229447482970532083411e88f31596028c57688e104c610ac43283bb078e238c1088af387062bc635f83b295db1b8c1a08adb0ff61ffc3d08797100e1f3c1b883ff15de11cc23c83f103ce2bb2577c77b0eee2bb64788aa111ed219602d88a50152022401380250052008c001800111ea09c453f836710ca219c08487970f321ed43e788010f0a06141b187c50ad20d0c0af4acb956209844708acb11e92b6602d844f000e237a43cc87911212a663bc847a951f262453f8986889f008402c8029004a009c07f8155089e2b64571838f129e2b6c400879910ce22ec4be82b7151e007c11a8a99043209744c48a7f130e2bae36c8ae9892e17fa573c235063a09641494ae584b60d3c1c24ae391760adc568823515c32a4414c4adf84b20a3a56ec6e30e012b6e1a0836095b3113c07f805900422b5256bc42d0de61d7a56ac39106520a6414b823500aa2b42569c6210dfd2b465418acf803e2b36242848709712b2e1a085d10c422b261b08ac793fe17c2562c6e315870d041b84ac185aa0b5c2778082957f10940514abd84be2ace559842915771b141c34ab984b6)) (q (ReplayFast.packedGroup 6 0x24944908b4b0fce247448d838d16122afc38e83e712320ec41d9834105361fa45138916800b001447d80ad01bb2d0448e40ad915624944908b07077a246c5848acc81170a943fe4005915624944908b4b0fce247448d871d07ce2a52000c0ad0776009c02d80ab01ba008402c8023004a02943ca8a5511ee239447688a511d2001c00088db07de0f9446f88e306861c441b187fb0ffe1e843cb88110fde0e8415f8639066e00141c5846911c21a8434c86e3082e145428588f911e227a433f86770e06028c26f89e30a4a05942cf8574800b0cdc45288e906d22cc400f86d9092e2d92000c0ad0776016c06e8023004a009c05480ab0f2a2394003808b01120014001800102fe1f9c3e787d111c61e5c3cc83e30ffe1fc446f8adb054629ac08440ad8052009c02d80ab01ba008401180250f2a295447b88e5114a23a400380ad067e1af43678b09148a238c47083c915b61fec3ff88010f421e5c3cc88110fde223c4338a3911be0afc31c864111e60aee24b85f8815b016c06e802100b2008c0148025004e029405480ab01fe001c3ca88e514aa23dc05688db11da229447482bb071623841a08adb0ff61ffc40087a10f2e1e6440887ef111e219c53c83df0792237c4718abf15ce0ecc1d787250e4e0a9426f80a300fe077c0cb4a7980b603740108059004600a40128027014a02a405580ff0f2a001c4728a5511ee02b446d88a511d229e446f82bf0c72190447986d9092e17e436685d916c6007a53cc8ed114a23a451c88e3157e2b9c1d983af0d920a9c00f80f301bd28e6194871107420ffc20b88f914f223cc36c8497047a28e43014a7991da23a453f88f50cf61bbc3b8869f0ebe1a6427389e8857702b446d82bb07be2b2c46f42bb815a236c47688a51596237c1b486d9092e2d4c4718abf05761fbc3cb87ff15b6238455e8a7901450aee15f82bb0c720a6c2fc86c707612d4e47688a511d22d4c0ef80a306462cc400f8b658a4e2d8e079853896a70d0c38883630ff61e8440883a107fe2d4a056c3e10159295602d80dd0046009401380a90f2a23940038a5507ce0fcc47187e711b5295602d80dd004202943ca88e514aa23a445288ed16ca236c5b188e3078a2d9e55288de96c72c245b14b6591da229447483c707ba238c46f8b09157e1c741d883b3144f0a941538a2694ab037402d8023004a009c3ca88e50156295419f86bd0d960d8c3ff87970fde2a943a088df0c720afa52ac0dd00b600840118025004e029405480070f2a239405580ad11b623b445288e916c6238c1a183630ff61ffc3d0879710221fbc5b2838b11c21b5c55288df057e18e452a874111f21c2420b83a096cb016c06e8027004a008402c80230052029405480ab01fe1e5447488a511da239400380ad11b62d8c471834306c61ffc3cb87ef0dae2b2c46f8369057e125c31c85f90d8e1d02565c8ed114a23a4194829916620a5c11e801f11e6149c0798acb01be05840514b63957e1c741d883b302ce058c00f82ab014529563b68a5496c312a42ac4a27944e028a3cac05b01ba001c05580a9014a009c012802300b200843ca4b5f82ce29da5aec5d90bf52d6e41984ca963b12a437a861a8f2b23b445288e91696236c58383bb07aa0ef41e888f711c6237c38e8ae70f291ff621983b08f2b23a44528b0911da0edc1d98b1d054a20840518795086a1ff456d88e095cf058c0b38ae701451e263ce87d288ab1bcc1c140dd81ba11543c44b4183d62d025acc94d078a24ca5aac4390876028a5a9c33708e11e260bb80ff014a009c012802900b20084594838f07221e244a74b4f8caa261a5a2c5150b892b462cc86f10ec129161a78a4488ab03740108059004a009c05280a9015603fc22a4acd87da1c740a8814f030e2a8222acb29071e2c1c1dd83d5077a2b3445b88d511661c7456d87fd0f2a208422a840d11b21da45554acd87a20f541dd8b29071e2b445438b4f01462b345a28b0912c224cc38e82a5076e059c573cae7003d2d3e0b181dd029603bc5a7896112a624cc38e8b09003e2d4615383b6969f2b6c3fe8795159a2084584845507fe103456083b2968b2b6c3fe8795159a2084584845507fe103456083b107660aac0b3801e95a30ef41ea8b29071e25dc4a686e315a225c4381855b12de2b8e07b8adf8dae2b56291853495a307b45a04ac18e3a1c8c4ee4a79869a058c21a8af28f0b1a9c38140dd800e03fc05580a9014a009c012802300b200845a880dd0f091e263c48ada8f0b03fc0528027004a00a402c802112060e4448488a702a21e240f18adb01462af447f40dd804201640118025004e029405480ab01fe001c5a88785071e0e444a783410fce0d6c4b283bb07c20f744c5871d14f203740a54a79926e25f445d8b0913022d4c53c40dd8e3a0e4449b897d11762c244c0814516b22a84051831d054a2b0411a801f01ba1b5c29a4a95961205440a781e31542028c06a8423003e0aac1d84785804201640118025004e029405480ab01fe001c5a8878500aa22ec54a83dd115e0ca414b4a958fce22dc02a817f0f9e1e5c3ff8adb06c622cc19f842106fd1f9e1a183c706b51e1601080590046009401380a5015202ac07f800716a21e141dd83c707c20f743f38a87152a054255fc423157d2a5654a89371292078c051842306461ddc2394a95959a) (ReplayFast.packedGroup 6 0xe2c55e4bd98682039c5e54bd78aaa155c29485a897ab0ca42394bd38e222f462be872e979f0f544c64bcd81ce04e241cc83909952f2e1af8a3b02652f265038452978f18c434f4b778c721cca0acc5d10c462ddc0ac85ee827304e451d835e978b0d0c1de835e97870d041ba4bc18d8614c25dfc3c706bd2ad61c2838306022ad25b4c72516d108461e48210977b0f0c4fa4bbb8d9a187a5dcc3ff071114ee36885368a6714cc35d853a976f1f0c2f74bb580e212e25d9c34116a52ec608181011405285e1e48a16954f03fc2c185588fcb2a9c3f24879820a1bb41b94867865e0c7c05147c390f2219a3dfc8830f7d1e7e3cf87c2975f208422947a78f4e024a5d6ca3b02712eae2af870697530ffc23c4175837605d23ccc7990fc92e9e08980de974b098c1c04ba38dc21c125d0c4ed0c012e7e3718962906b20d426547e3839a114a0acc1590fc52e7608c85549713036c5c44b9b82320e0a5ccc6df13b52e5e08c838f07052e5656387ce97271dd44e848598e2e269c4df8b8d10b1213e12d8380906f127430043bf877e11423c6c84f09961e3441b4b9180fe0b7a5c7c24d08260dc25c6c6c90d6e28e25c5c2fb042a0ad25c4c1b702e91f0642e87c0970f1b543638738970b0f145c242dd87d60aa416e4b85868628ba519c1e514652e0e08c83849703175458e46eb8dd6093c1b84b7f8dc61bfa5bec04b009a0dd25bdc5ef16f31aa43964b778c46093c13f4b6b83ae294c39648439132210a5b4c34d08420eca5a9c3df06b92ba60fa8335072211e240cc093083e1eac439881895b706d43d9c0c3014503b600580ed0efe22143d94a798a4a14e2534c5d515d1295636c823f094217fa3e9c67b0dde1a7c51384310b3a1d92322c64b0cea1a5a12ac7d30c8a095453c8702948b192c34b4a378dba1c0a12ac90d121224145a98255121612a437a8515096a1e8424884df112f19d42ed86148f43164c3cac5290a9d09562ae88db16a61bf44868909120a229c28a8b69121e189c47d8071097a124424c8b6b04aa1ae42ee801f01e214d212ac8a7120a242448685150aba236c03884bd092212645b584bb16d21e8426f8a370f2a245412a88ff0dee0e3c5228617052e0e1433e8339100f045405147958dde19ec52a876f0b2a1d7212ac90d0aba236c28a8909120a2da403884bb097a1264453849116d61e544818a37121e095420688971132201a3cac77b03f2173212ac90d0a2a01c425e84990f2a1c2c2e6891303ee1b5c29a814504a9225e3fd881f112e14d436b891314d20f542e681c508a5225e0708adb043a08bc149832d11f9201e40388970e9615045b7c34106e529a6534853501c20d041ea835e94d31ad430b868f06820f54149821d06b928de4848905114e0924131825d04c2184c47f801f01e214d45bc86d70d3e1a6c489876f0ef61e5431c8915120610341ea8a69146e1d3a3d0c90f1212229c33a8b6f01e22ddc30b824904c6098447f8b790d3e1dbc3bd8795122a240c2068a690d361dd43d086390c9a244c44488fd07b21cb2534c807112e29a41bb4b7986720a1c05181e502a52dde07886b50a692dd6206845096e7091c1494b6f8cea2414453801f04ba185c35f86ef0dee245447f8b6f0d2e1a6c31b87750ef60cb414d82ad1226240c47e89010c820f64206834906d21d3c5b8ca3710212dbe31c864b0c9a244c47e834107be28ac5b6ca190e9d2dae36186cd0a4e149400f84df04ba19d430b4b698baa1b6424b85f90cae192426f8b658a4a14c25a9c90d1212241445389110c42243c28a8b5309562d8e24b84b496a71884581890e969708dc2fd4b4186be2ca644b88990ff52c9e50288889613181c3a44b038a46278636c89e095df1924573c5d70bf12b36131861a8c8b1f4c48288a714f21c0c2af855b11b6242c29186451222189431088fb121e2bbc565c6d9092e2a6607c85368c8b148c48288a709521bd457e8113152a007c2ee861b04ba083447d86450c4e243a54ac067093212e253cc6db0dba1b7c37086e3122a244448588ff0cf612a430a861d0baa098c487862711f529c633d82630c2d1fc6363875e8fa71fc43e9890c94d71c5c58147f18fe21c0252ac6b70d9227a451cc4910a61289e19d832701451ff628c80a28fe31f9c48a86db0dbe1b84488890b0fd316643f447ef8952155a3f4c4a914791f9e36e87008fa71f4c383855f11b51f4e38086db0dbe1b843718911121623fc29187d1823212a42aa47cf86860ef41ae479d8ba217ba3cbc8870f051e563ba876f12261c2c48a474f8e161cb23a6ca190e591d0e441888e8e7f12a457e86cd0c3517c60dd85730b5111a63a786a30e990da638a839e857f1a9c356874a81bb1af435b8079054502b62f8805d93fe0d7202dc67f064a1a7a012c1eb03da2612011c6e9082e0dca003c1f91531001639f86b70e85000602e805b0002237400380ff015602a4013802500460164002892f015a0afc47d8b2701b90d6e396863905b50afe5a583e1123a0d6c1c68341123102b60568b2911f502b65a583e114e205fc2be87cf0fa61e5c3ce87ff11260d8c010c6ad0e5d0016000805d00b6237400380ff015602a40528027004a008c02c8021000a02b447d8b4111562494490891d0726291458383bd07a2246c48b871d07760a8e04580a302c610d41d940ad9156))) (q (q (ReplayFast.packedGroup 6 0x27224d3c55b1355268e1a6843715fd267e1aa835309b1266e03685190191265e0788ba69327124428484f0931f0d141a38a0092fb1c9c45583b292a70d3421b893b8e460ec2490c5250e4e05bc530432f87c60c7c19788c0920b1b1457848e98db21802466c35514ed043e1aa8527021e05ac06f48c1957e028c0b183ae917f1ccc39685790afe1c3441a48bd86a60eda457c6b70d9214da29dc6bd0a75186630c86c10c3922ae0b884d8914f1af43688353090a14e23ecc03f010508ce5f28a010fb220d431f8232848b0b6c16a864d0cb200740098244911b006c43f43278ee20c9a151c3e90545007e464801e910b23544424883914a220a440c8b3110121fe45d887e90fb231443e487391a221ca42ec8a710b9215e466885690972364425484591562112420c8af1081221e38d8c7a89bf230426f481d917e2072243c057090d12ae02a8a24894f13f4255447f89ea11fa252c4f5094911fe23f84a6894b11fc25244df917a137a00ec01d09bd004e00984de8037006c26f401f932e007a442c9a3003d220e474801e9103254c00f487f92fa007a43ec993003d21ce4cf801e90bb241400f48579336007a425c9a7003d2116490801e908324ec00f481d931e007a26cc4d9003d121e243801e8913122400f44cf899e007a242c485003d122e245801e9037207440d47f9903a1fe23f6c81d0fd91f8640e87e08f9720743e5409390ae024a005c85700151e2e439878a8a432204290483f9102212a3eec8810fb91ede44087b6905b22044164813910e2d6a3c1c8870f051e6e442879a8f53220c3d447b1911a204a05ac85d016900ce42e80328f5b217442246b390fe1aca3d4c87d0d65148641f85208f4b210429040b58f6202d2049c7ad01251e6e3d280928f1f1ea404940338f3600ca005c78f00151e2e3c5800a864f31b41934b2b871e2caa5d8c04b17611f4e3b987d285470d34151483389f220ca06ec3e901b92a762458a9c9747156c5d1473f8dea1cfa579c34d15e528c61c88a3098db0cc46364c7d83f229f263dc5250ae90b7632982dc8f3b18843ce408b869a022a57ac34d15e9008e1a4802295630e2c55841098096042212bc04d04ad148624085208ce713e4339450789e6141a338c4f90ce1164627b85908b1f13dc2c7448f88fa123a02fc04900bd129e02784a6894b013c252450589e61412086c04b0219042e025810a98d710dc6354a698db229a256dc4ff15b529e636b8a7880e70144039412580a60492093c053024d048e0298122944b0bec512426f80aa09ba136c05504d909c602a82708b5313fc2d445e1891617822d6c4ff0b59169e27f85a68b5713fc2d544ab890e12aa343c5010d0d18d617f86348be313fc2f84a4980a6292263cc517014531de216877308f131d63b98c738b32171a638c6f5095218525dac4a917691eae3d5809298df042c3cbc00b0f2e1ed2636c771185131ae37987230ecd31a6254896e98cf09841834c65895e186a3c1c7830015318e3bd847698c30a6c62fc63905ad20a63138adc902f20a440b4ab78c4e1c0244cc3a110db1fec408c899102120c60618ab68eff047c1c14647801608cc3bf88850fb1132e2658831110a21b43234c5d8a2a170a43dc89910f5316e19983210145316615383b098af1c941d84c55821e14b406f4a2d80da28b23e3c15d0f0f002c3c387c698a7145c2e24833899619c4419888710dd31462a986cd0c2d313e2c1854e989b1be409083829897014c02a88d90de60e22624c6cb0705311e08c855093d325b44f44c4580e2054a621c34d18830fa43ff4c3f869a1ffe39282a907611d0e3a187fe987b18844c34c278cb217f2193c3e5064e309a61dc2170da52e261f083c9120116365c4814a8b171d1c2c6858b14b50c9e391842707ca0c9c3b88a2702c60ebc1d986c506a618d43af4c3984920a5a61bc7710cf61a623ebc0930f4a22143eb4447812e0254223455789fe13ec2e545518aa21b0c2ab4c358e161cba3f7c6f50fdd1eae43987aa8fe31c0c36d86dd0dc61b7c618896312be1dc4254867b0fe22f7a1dac2a5075f0ed436583ae973f1b745cf4c33845625123a1c743042130c637086e312b128b628c8a2c985f29045f44c2d80f20642604c70b06823022615c65f0d3930a61f18c27884e11da612c67b0d3d308e1c8847a8fcb12a42a7427f8fca09fa610c1130aa52cae1c18381022a2caa60fc1190299307612f838097fb1c2c5fe4c1b87fe19ac3a44b998dba2e62523c66b148d306621584290145305e1178225125530561a08a2e98271b243ae41c38de2070a1cec3350739304621e843f01452a0658f89568ecb01c454047638eca1afc3b14c0f8a2a1a5a606c88f16ed180e28084fb0d3d17f630186b90bf91e161ef8785145e1ffc441888f0e061a8c3974c0b8baa1852604cbfd06bd301e07f8552980b17545ef4c03866e11e24f4c8b7014525a6391896913d130063c2835e97ff1e14381835f0d462ff63ff87430e5d2fee07f8bf98b06154a31ac63505612fde11a82a705a92fd6153821a97e71ad435c82610cfa185a5f8c33917df01bc14b4acd8d6a1ae45664bed8d6a1ae45f5c67b0c2d2fa6385874a97cf01e40f4819a97cb22143bf800a97c701c414b4be18dc22a6a3d1c8810f452f7e377867b0c292f7637785dd0da52f6e32d8738957b) (ReplayFast.packedGroup 6 0x2a9c2344da38cea176c30b4da1865a2e426cfc1df014525a6377877112d22ccc3af4d9d8ef6145434f4d9b8baa2e0468c8c708ffb30946c887fc9b3307ac6114c9f8dae327a6cbcd8f0fcb1f944ba41c3895204640e147e58e021b744bc86e3129a1b844b787070db6148c6cb89710b321f926cbc55f11c636562548d2c9b2716643b7875c85771b6415d4d918cf61bbc3ae81c10ebd363e36f8d8d8c4a1c026c5c34106b9361e19686988fe7102420587930f361fcc6c385770af620e418c8d898e1a18f43964d878f361fcc39787330e1a1c3c52d8643063130e661c83749b0b075c22b4a038aca1602125c24d0496280a6c1c1bf024535c66b8835e9b0312342984d7f892232723a9c4a90ea519b6127840d0dd21c2c1a083d5158609d44048895114227bc396872f0e922fa450d8a2f09c619b42b284ca84eb0d044138805101e09d42284cb38dd2186c30a82490cd632cc5614d7d81ee14ca6bdc5771af31c3c3974d778e5e1cb42718577106909d61b8827506b935d622884571a8610240ec8a5a9ae70c5c0ec8456975b039c0e68bad06c935c607085349adf0d941ae80e9131d35b63d3878f0f06263c071835e9ad718ec41a46098cd618226b4c0e106c9359e207841114b5293e527872e8a3f00d40208294856b08ec03e82df05aa18cc15a41098a3e1edc0844d658aa60e1418081c10885358e36686c1173935861ec84509abf0d3c37b826907111eee3dd8b6e9abb15542a781bf01a6048a6adc4af029535665448b7494a329442de4bd78aa215545eb86d103823132093c15301a6049a6abc5230a61355607c85370072053a54cc499153132fe1158cbe9aa7074c2dd4a1b8682286a6a8c1ef066a11ea6a7c1b50b59353625080410bf9352e2ea861a9a931b4429a4d4790b233c26a2c94d0e2225823d4c7a9111d350e20581cb08a51ee61ba83710f1606a43dc810a9a83142c2784d3f84620d8269ecd3b110a31661a98c589a770d540b383b295b30ce456c4d39868210341b94b2f869a2cba69bc583038a171a69ac515097934ce07b8534842f085c1364c798b8e17342ce8c78977f039c5df4d318dc610341b98d2f8d5a1d22403c38d18320e041c1826b100d34b637c8119149934ae1a78351090934a62ae870498570ccc2898c2a9a4f1b6424b85ff1a4b1ae4691c6cd0a6d294e52987329a430fbc23d46838d061d7a68fc33107de11da448ccbd0c8227f4448872c9a3b1cb468dca1906b932f63208cbc9a330c0c1364d178742034468ac39f074218b4689c15d0f9620e220ac11f0a562bf2209c41508261e3a688c6bb0bf133d667a89889a1f19ac3a34d0d89522702685c4a917bd298e2c18be8833f10140cf845290df298c4378670833f067c1d04d0985d220ca67ac5151849174e2e985ec971f0d245c741038692040c67a4d07861e103c2284d058dee177413486169a07105c3a4431b8fee0c6a680c8d7134a296a3c6c9cb0ede275a2c0c78d0b011156216845499ff068c1d04cfd96fa22c267dc5d50bf52d8637a8b6099f307543c746018bb2180267bc1c908a533d620a837299e726ec00e801300362212650c71b0e3223b40098ca099e31b5432a873899df189c3834cb58caa32d2676c65b194d32d64d9865b003a004c65a460984921822675c655128922364468936994323b438c871b19410f061e08ce983a6114a1dfc407077d339e669834912a104de0258049026d2e4e3b48b9299cb16442de4ce38912122c36944f389e613dc2de4ce1839210142294cdf8eea26b266ec30f0806114266dc7770ed22632331c6630daa1d0266cc8510b1d335e3cb810c99ab13e427b874699a71204241887a88371c542c4841a999f24946674cc5877a3312668c4070e95333e009801d0036211251fca3f08a5106e20d874a999b124c2fc4ccb82aa160c2ba4cc995120d72653c981194d33165e284071989331e544845090bb004c42e4c33844a30ca57dcbc5077a2bea662ca8908a5330e1128b069983103c208878e997f174431185ee997b089c2f74cbb83ae07344864b5792ae0074009801b110109be180826e905b1b9c5ab447f8f1e20b423f4c9d8026327265cc1b9038215d25ddcbbb0ab132de49f865b194b004c6524cb58036215a653c01d0036004c43f488d8e7a1c6c00286670ca62604653801d111932ce5208748993f25b464f4cad904227bc51747538aa215543a98cac996321d43384caf8b06171a64fcca7193d32b63668614995718bc654c00b0fd60a82653c73d000a1c6438d86670025329600d801d1081328e366854e877f0c441df4ca1803a006c4414c9f8e7a001438c871b0cce327600e801b14e5217600e801b10b9326e374837099331bbc3408614992f272c3138928992b06dc06d812699271b6c5218c3099230fa403c82d4991f1adc3648534991b272c1118995135a231c5014c8b8a361dbc2e64c8984920dd407f8c8782960a2c0a64b3d8d722cf2641c5cd0eaa171218fc42107c60e346428471063e219c08a8c82990b0ca41c8847099070d341bf83830d7e1bdc1d882a704dd315e1538c570039318e1988c628fff0d543ff801a990326bc2af88ec934f269c4d74c7f9106157443e4c6d92b6157c4704ba791f2157c4e84b5b93c627042ae88f095ff0d045b7835f15e327bc4044a618e4e15d2512c9d10ab6)) (q (ReplayFast.packedGroup 6 0x19bc3a44def80d208fc14c4ded89d61a826f5c3d915f137a61f28d9f08e1379e25484b89bcb0bf41584de380a2015414b4de1885e377e33f875e9bbb18e43504ddb8a0213fc3ae4dd981462ccc23c81b50ec1375e31886869bab01c414c4dd380de0a626e8c1b70249373e2ca87210ec137161a78269070936760a6803502a1365e1a78486949f15f45274d6b87c20f4c4c54abb8e162f42484c5d5047e08dc243861a90bb242442e437f95760dfa44cc3430e2222645a947b3835e1eca30ec6f50952187264fc71d0e4e33ca609c2fd0602086a600c4fd09fe14043788c130ab10f2e1e583a08ecb00743b24a6b8a5a03542ba48b58036004c07e47e59266089448c47658036004c26f835719c51c36386863b0e590a1e3b287e512ee0a1c4b2877711691d963f28977050e25943b286db0dbe1b8c36e8975129a25e43b6842d14d51d963b28700870f0e4419a83231832028c08a8386916f044454147658fca25dc60089710eca0a1c4b2817712da22dc31089750eee0cdc4b4894d1af2238c1c880711ad60a5c3fd824904c2281456183ff15d228c40514969866e0e2c13186f713ca2fc40388c1908f20e1c0d881fe8f0f1e1c0af47e592d21f925ffc57d07c2039c2af8bfe92d330044b8857d07c21d94143896512da22dc3108975066e327c44a880512d225e436e8d6b11c635e62af87029ad70cdc1c880710532279410e8d8b129925a63b88c37184a19ec273851912d1327e399872f0c721c2c61b897899272edc57c458b8dde162a600c765050e25944b688b70fca18844ba85150ef60cdc6ce867d144617325f2c5791af12eb61f0836506ba039407586ad068a0084500872d0af215fc6b5400787220fc419480068ecb1d9448d4b0b8dc21c02403c6f7100d29ce33b8ad693d31c5c6c886ef14d6289c21787fc916b0eec1ee882b993e24d23e4c55b12dd123e5f2882b091d1d963138d968b171a14217875e850f25b445b8287043a08ac117891b126a282c4ba858b11c601c464988b512e21c0c54d876512de146425486f5065a28f45268293037e1f2245ac287044608c445a896707a60874115891b141625d42c588e300e220644a68341045e24d44f4835f01ca28040708c930e0201c410e896d116e259c4b585eb065a14541498db304c225dc51988bf164e373a4f4c07110322534649896d116e1fec502832d052609241308ac3081a25e433d8a7313d2028c4b8876f13e529ce6498dd11ba520661c78b0a8b170a1c115891b141625d410e83d301ce07342c589710abe191422b83090e061a9c3718139129a016413182928c8b20844f78c008b17282c5398974850f1f946e289f71046200c3e0864507a605dc45a896b0c4225d4143858b11c6073453989710abe114c22b8a370e0604d45d682e70dc606a4055881894e729cc4b78d7f8dc22a9e2ae870294e714544b684a91a621bd425a87a11afd162e31089750c4e246c4fb8823100227f43fd8a4b12da22dc45a896712d601c45398c931ba62b644f489710a2a34d425d848d095217cc4b786390d421a6c3ba876f0cd619f44bb897901461c2c31f863b0e92103c052858a93d3324c3fd8a4b140a2a6c381896f0eca12a428c8d2d13d225341308aa69ba7324c03887fb1496281445b8dcb129a0d046e780f101f22b3c12e8dd312e22a6c4b781170e7d374e28a8b450b9a160c2ce877512f225dc2068be89b970e3c08a815099271b84371896f1b2a2532539c627123601c4310897514e6372c0d881b51ba20c246498c69871e2792539c627123601c43108975089225b445b8ad91baa08046e985190dc231a425d42878c4225d4313891b1b8a20044fe87fb140a19141e9817712da22dc07080e711c601c45398dc7129a1b8c1438dcf1ba2374c6eac5151a6a28cc246867d162a17ca6e9c44912e2080428c87650e0537460f281b512e21c0c2ad896f09521bd451e4dcf916e25b40388dc7129a1b8c0a58c8901fe0dcc20689790cf61bbc6e6cb3d0c2d0a1e45b896d1b8e253437189f710461fec502830915b237246e5814b01fe06fc0de8373081a25e433d86ef0ece1b1c14386169b97071422b4dc982a606c40a74dc7871e098c14b8153029e06c456c4a7392da22dc1a08a73129a0e3c13182971062054a6e2c3d312da22dc1ae8365067e0d04073894d11c637143138621123625d41c7826300e21bdc1c28297022a2b626e2c6a70e011f9638086df0fc92b1e29a853101c2123456383649b870b9c2df85b9016606b43c74dc18fba1e3a6dfc6d70e7129ce19f8341129a098c37b838f070119162e889750d4a173c32289711b6a246c381855b0abe25bc47186f50952186c5268a9504ba044c5394dbb8ed21bbc5354db58d4a2ada322c5151b6a25dc2e8897512da1dd46dd8dbf0c8a32726dfcdb512ee1dd4352844902ee196c0028dbf07ed36ee6da89770d4a11240bb8dbb1b7f36cc6decab7123536ee38d877507ee2aaa3b2c55b0abe25bc3b288e29b7301c425d4db58d520f4c6dc872d0bca36d26dcc6a50d5e22544028db786ba179c3804db58ba21f926d9c775162136c61118231131e1e0c6d7c0e506bd36ae1158daa9b5b088c5004dab845e0c626d4c65d07ed369e2ea86d50bf1369611585f49b3f07bc6cf4d318cea176c6384aa78dea186430d866b0cf61b344bc840d1a62) (q (ReplayFast.packedGroup 6 0x25842748b5709de25741e6822f113113a610d89630ee200ec03a819b017606542b985c912ae22cc193894d00f6111c4b0833b08ee0ffc0aa8933079a1dc444c87e51b3231b461287030dbe257a223c94d12c61dc449980051cc221646a3863916ae1cf44ae85730d6a08bc5ac83430eba0d7433d880112be0e964fe879c843700ec03a819b01762aa44ad80750076066c05b821b06c31d145cf895b0e060d8429189de86c31d145cf87011ca223841c8853512321b64313895c851705a45ab87251cb9086e0a98e5a80eb00ec19d88b312ae01d46fb8e6a80eb13a44b180750ef6256c07b8e5a80eb0d844b084e912c61c2c49983df01c200ec19d89551162254423b83ff088e01d40cb80d502d20e9c1d483a50436144c28d8b5712b618a41458b6d112a20141b287e51b32396a5b6c70b105a256457c872d12ba18e42eb86370cd61b6429187490db61b4a145c3df1142226c4028a1106ca0d7c6bb822d131d086e070833b01922db40a3803512ba22041cb85d9046e0a2c10d407589d200ec19d8477088e258c1b0896112660f7c07088b300f601d40c580b701762db44ae86a10c7219243a78b57112a3794393899f100a220470d83b706ca085414987e497430d943d7c9f7111e2be2274c36112c224cc1ef80e100760cec45989570ee20c9c23b894d1a8a0ffc1a18a170ff627dc408888f074205540cb807b01761ebc274895c8f5f13bc5ab87210e5a18e434e875b18f513be32486770d3913a62f186a1178e19a21b0c7771cc2001432d8b57007f1c6c555403b926622cc4ab803f01c21ebc4a6897d17420ffc59989630e2a13a44b080050caa196c4ae8b59068608bc1b087fb10220e840aa819700760212274c7af129a24cc1e6895711662e8459989630e2a39a422e83ff007e25f40708343142e1fec40883a102aa065c01d808509de13a43504d4d973e1c025d0c03f1cd225f423b833701ee0e5a4bec7711ccd1ebe01f89331166255c55f87af12c239b44ae8ba112fa03cc6a6888092fb22cc324865716ae03ec4be4ba180222e843248657010a2d5c0b48196974317641a988b312ae2e840b1816901460aac1d886b70e4a38c45ab4ba18bb20d4c0088197075e0ecc042820f0d6e2e823d7c8b312ae1ddc002871d08ee386451383530f5d39b64ab88b3064e258c0708b6d8c820f7c1178b6d06c939a64ab88b31bee00fc7348e6b9cce11ea6fac3431be939a64ab88b31bee00fc5138e6708ea06e40e081970076021427485c909d9399e3bd84ed973e03dc6368702807f066c01f84ed0a6500fe0cd8085007e14ca730c64b000937de3b88df71cc2077c5134e6580fa0b7a731c74b05e61d1a43ac09310e9398623d847506762cca72fcc6d146d397669d83b1055a220272dce5111c122f639288bc9cb319242fd4e57854a0b5272ac72702d20eca70cc71d0eee196c3258b5702d21cf435e8e190765394e3258b56984314ac6104e518abe28da727c9d7081a25726b7c3d51add39362bd87329c9708a410f8a009c931bbc30c86150d8e177456b858b04d91f5e1c6838283b71f5c0ed4bf586a6177411a8bf49a731ba469c4e478cfe1a62722c65f0c9a33ca721c16903313906154864d0cea18da71fc16914c134463668d109c7b0aec24b8d249c7721646df4e39845e252a71bc39100d60522706c6b91c191f4637c87d09bcb00546f2496d8e461c7c390896c9bb3015402b86188fe713f428086188897112c3f94a478dea291a6e1cddb1bb113ce2798dc2849701341254c798aae31e25b4c38b16d138363668e0c91830e2c4604d5187163542247c47d091d1d4e3778752856b004415a49e98ed227a269ec3e91a7934064de8d0098af0d4c62b4ab59be62ad2691c6d91a452f4e1e78bd29b43197c6d04bbf86862efa4bec99f12f9229e1aa88a69bcb1c9c6f24ae78db22b9a6f0c7711bc1364e3788d92973b1be45ce4e358daa2c4a719c5d5199938c632b8ccc932f14ac4cb4cb78cba32da675c6551b4d329632e8cea9933176c64c4c9d927e32924b6c96d1939043e078810e993f1c9464f47d989da1f62253c057094d38be1f4819b032a01f40b3884a9c4326fc0098e209c5b0a941d84e2b85520eda714c0c100e5389e24b85369c4b031425d4bc98ca61cea3e1cbc915851cc63e187309c4728643994e21937e007400d884a9c3f1b0c35a8d329c3b01dc02282c509e1386e21183b7041e0ac26f2c17106aa006400784dd12fa37941db4e19876e108c1584e178d821ad42fd4e1588420d341c04e138df237425b4c6f704c612a45b4861b066a0c8c7094b6984c62a5c36786c104c62da2573c49715cd35467048d511831384e3678c4d983231340514e11869a097c21983809c1f17742454e0d8a6214d402180d30915382e1f9800497ab0fc45ea4e0988e611d41918d9e9c0f177412e86169c0b28443994e0387d238060b381989bff1c346bb41bd870a06f41c04dfd91ee0f544724dfb8e161d1a6fcc723086e1d7a6fbc47b08e610bc6cf4df587be08bc1b14d238942348a6f9c05300aa0e126f8c291006e0a5a427c34f109d348e52a80fb1a4537a61e483c51291378e1108a009ba3036c6e84b699bc60e0414b806f183123061a6842107ca0e0c1c0825f04b637a41948335014623040db8b690561291e2548c71148e153a337c6e5081e) (ReplayFast.packedGroup 6 0xdfa193c32706c90a262938488842b085413640a1839e2f3204cc44f0a0213ec144869b099a320426a809913020cdc05044d599020cb4050ccaf124902660508099089233a419e44cd889e23b465189bb0a0213ec14486970d360c243bd85590ede26044df84cd127e1c0c27e84fb0fe6255c60584b518be125c4d944cd889e0a2427d85010d3613f404c832d150e12d401c8072889f113c2668e5d1249133627d855909fa12d424b8ab71365113e65189bb0a0213ec144869b09fa13fc4d785ef12da283c4c08337124a26dc36086b50d8613344d38a8718e2154409e8e3d089e26ca266c93f09aa135c26687850afa14d407b885c936f2a0427e84ff136d283e05080990892397419e496d851213ec280869b0d2e328c2f7895713760c24198832d13021df44b68924936f28f44d3496d941e25b437789b71923189456e4a0f87aa0d043718451103e28143818a0f134d25b627f84cd0a0225b24d5c111070917be4d585ef0e0526ae27e84ff0a021b6c36f86e1136e26ac30a8119192133a638186df1bb6347a657c7030e0e399c31389b299470a2427d85010d2e1da43ba89af137e32bc14484fb0a021a5c3b48775137e28dc27e84ff134e2a1c2a8813d15bd2e6e37c8b9a878310041e04c4787a633a2605c4ff0a020ffc20689bf0ede1d8a30fcca30c3d156636e85590ede26fa600c1d90f252eee11d8e64961708945d9436186920d82507c4fd09fe1404375837106e626dc12480ff17751fce27e84ff0aba396a2f7c4fd09fe311a2acc4fd09fe140436d86dd0dbe1b8c37089bf136e255c4d587630bde3004363837d0c3d155e36e89f0889f113c4ab42898512155c4d9862704e613f405084ff0a02302c4df8a0f136e2f7c3f986ef0d8e1b342ee876704da0df42ac8b0b1355302e144855716b226ca2abc2890c7213f428086590caa24fc4dd855713020c441ec8d45137e346c6c78957136e1bdc6054d4589fa30146bb45579cce155c3bd8d7709fa14042ea86150dea269c38145579cce13f42808d8d136e175430a86f513561c0c2ae89a70aae23b2623cc47134d155e0fc8556964f0c441ec8d1a8c070f543a7444f889e26da144c2890c0619646a289b28c070a24492832d164e180a72dc9ab0df228f2593c9251bb60a2432c89b309aa19747228639164e255c1318e5a964f376c12487031cbe1dec3b78981137e0f5464d8b270e9d376e36f86e31bb5386606683748513249426b84cd05123862733c4fd0dba1b7c4df8c05136d0a2614487690eea26fc4d78e511cba23b272fcc811cbb01c45434e5b93e226da70dc31514b5376e4db826312ad0a266ed860305122a1a64dc341081a326a6edcddb1c3525b61ff840112da1d9a70dc4d7099a386633484fd09f62d8a6edc7f3136e135426b8a0b196917be3798dda80bb01742f743a5874a20026fbc745088935de6c789b69a8b282c68fc7f3136d346e5ba8a130e9d283e3118a0e997f0d2c0808374995f39444764bbb8dea2eea648c6cd0ab131ee115805d197d318e0de8e110145317e1ec8d6114262be245eca8913f5177e62d865f05b50a2e1f4801700220a2c15385df003a22f40b18c5f18b60b6a62fc01700220a2c326801c86ef08ac4e9436f86ee1a9c1b74b7b900227dc4fe888f16f5315e37b82690032357c1c081410249304e37b82691abe04fc1c04bfb8dd21c0251dca3b026902fe05f807297eb2fec3a54b6d95ba25725acc6270fcd2d361ea894e8bbf005c008828b07d201fc2ef8c5692fb09745fa4899854e005c1f48899075e058c62d83e9002e0044145889918ae01fc15383af02c6091400b8bf706562d32453cab713a522662ef889907d2005c008828b054e091400b85df106225f41d488a68fe31b5c3f848998bbe0fa400b8bf7065620c417c889912f92d4638e8aaa914f0d4c15383e907620edc0dc85df002e00441458c5b114e091241bc2390cca20da554c70b105925f61f481968fcb19443f2493b868221e22efc2a7002e004414583e906a601fc03c801d157e2d542ef88bd0e4a06e4151844518260c141698636914f0a9c00b801105160fa41a9823517ee324403f801d0bbe22f460988998372028a3f8c01700220a2c1f4871d0e82199c329801c848b0b6c32f82448fcb199400e44ef93fe0d92276c49901f614da274c0e7039a2c1a223c6a30e590d8620b8c9a86b727bc508802106bd0c9e075898e85170fa40b48727133e2d4210dc427127501ee21183ae8077255c01d81ef1166086c599807a843700ec0f981eb18da1fc203dc1f300f5062e34f84e70d3101ee4b181eb1cbd01d668d874e807700ec198807500f611c4459821b00fe01f40c58195114e0a2a0c5c07d01e6062c44082a7075d086e0cd80f701f603cc1cb8bf7110101ee03a803b066222cc4ab8abf00f2065c4f581690cbe19345ab407580ea065401d819b00f2253455289611a8a0cc4459895700f6318c68f84710ee20d844b1407b82aa0f241a183ff03720e84051881510220bf44fb888906ba1cb410e8c5e80eb253401d8aa512c20f241a18d45066222cc4ab80e1142e1fec525807500f225f423b83ff1666258c5cf84ed195e1d2a03ac9f7111e1fec4088331032e05541d1829b06b500ee4598957126600ec19d80750336065403d80bb02aa086c4b18771064e11dc4a683ff088e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c05080591bcd2e9e36f8e7f174e39b44e64ba79cfe2c5c37080bf174e3a064ab89c09cff2c5c10b87210e3e1b2435b86c715d60aec32b865909da00741214e698026090a704c9cd17fe244210bcb170dc61b7c05f8217139a371c4ad4217842e1b7c2af8e09162e02fc4a98957017d254e6e38c30842f085c58b86df017e254c73489cd121a0f847204e698dc61b7c5ff89111b8e23fa4a9c217162e1b8436f89531cb91276250849d1c53137c6c9c01b003a12124a9c1290baa1b847148e4114d230c41dd83c907be0aec4b789531281085e58b82171b26392673489ce9b8f1dc433d8ad69b271b8c36f80bf1b2627344ad842d1b75364e2af86df174e38226c1c01b003a004c4394ba7817e255c2af86e11b8d085e58b86e10dbe02fc36d86d9174e27644e38523042d2e9e5d380be9aef1a0456b4ba78eda33c20adc76d02b52c5e36e812913a22e9c58b88591aee1b744ee8bff122a1b844e48b99025238a258bc6dd13a22c5c4ee8bff122a1b844e48129174e2e647148d76962f1b7437089c917322e7c36d86d70a461fcc3698415069e26dc42542179bc21dc42ea867b0da6185c56b821692af1dc4254867b1c91254e16289528fbf19ec6c940bf817e255c6c186e1124e166436d8b17147902fe37086df12ae360c36d80bf13121fa44c140bf9b06255c3ef8129017e39f62cc876f18b902fe1ea80be968f0d345a34e7b8a12170a73cc9c50a2a39ba73bc76f0dc21b7c36d89c71862271438b867b0a2a3414522875d1cde165432d801b002621f205fc6df0dc214543b786a7138a02fc73789c30c7208ac3138e7596f60d723efc1290ede1b8436f86db0fbe27643f489c68fbf39d436b87de9ceb1b8436f8c31138a36ec28a867b14f610f461285c31bb22b6a3efc7170b32148c56f87df136e1cf42e380d3031e03f205fc4970a2a12f425a80bf1ce72c0c2534e7181a603f205fca69184a00dc05f4e6f8cf61a5a674c4a918092eae1ff8dba92af360c5d58957125e24a436f86e10dc62ffc4968927123223ec33d85231a0a105463888450d7213b24abc95719d2261c4c28e6b8abe33ba674c9570dc61b8436f8bab1b061b6c67489cd12b62704291867b1a1a34145268d511c1a31c2674c6df1cda157c6c18e6b19d139b62af8e0899d31b8467486b91a1639b2674c1d70abe1b84736852315fa33a429a4e6d8abe371a734c55f1cd139ae1ea8e6999de2752733c4990a65255e36f8bab12ae273c4c289cd1ccb0f5472049578dc21b7c0948957131626244c18bff1c52240a72fc7231cbd38a629186d9092e12a425c84b509da38a24abc1d712ad2b061ea83bd169a25dc5608e5f869a1b4a4abc6e10dbe255c72ecb031389255e2f185d514d20aec10e8e5d1c82255c188896c9cbb0f5458189c69cb7126407d85329c831a8c35385d514d2347615d821d0c723472676c64b19d9384e3b48cf09757360c36d8bab0dbe1b8458b892d124e148c2a7859f1932333c3b4867b1bb7196c28586969757376c36f8bab139a157c5818e0999de274a5d5c6e31b06376c29186d709522bf45818e091756272c11589a69c13189c4ae8dbb0cf60df430c4ddb82521b7c3708b5b138a367c6e3ccef1385367e24b8cea9b071b744988d8313031b6c36e86e113922e6425487a1095234c44c084911c41360e36e86e1139204a45d3852313c235de67789d69aa3014c02b85549a8b30443b0875f0b4a347e33f80a298f3279c63c4d1b80a6346a050c6a70141346e02a837e99d333a407f87bd01c204d2528c69f0a062942674c6a713de35c2528c1d714a2114a619cc171866245a627c4a9189d33266c1854e98c71b3431c85fa943f08f42ea8a1e97a31a8c5e840998132318a2efc0990bbd0a2e04c828a96d302645b4439d81320e723f8c0990fe11f9604c87e4848b02641224899813222623d9c0990f650e1e04c8386995f026470448b5813222d23b2c0990ec9230604c88c0989b02646264ca3813235424b4c09912d11ff604c87fc97af02645eb4c818132371a62dc0991b3d27a604c89e8900f02644034ad981322b62009c0990025006e04c801a8fff02643ff48678132219a197c099065d007604c801c863f026418f4c1981323062418c0991061304604c8c1096ab02645aa4b3381322cca595c0991655302e04c8c5a956b026455a4a278132289a06ec09901b928ce04c8a329447026451147d381321f4a550c09915410a8e04c82a2957f026455f40a38132028a4f3c09913cd2ff62ea865905752f764ec83d51311125603484951bcd2d365a68960979f1c8c1a98bdc979b252c1ef89dc972f01fc16a804103351436591898b07be24da031c063092a143425e4b5181f62b2624f8532951b35ac48983d512052a1e5e789dc950317cc2468532941f08ec1498039006a14ca4dfc4a9159926ee1f68b50936f14c402185348ae315c436949a78d4a1a9c29889a70a6926ce5fe835c935f176c3928e40934f03842468ac886f71fcc2548a4d06f6186a0aec0d102ba2a3408649818a2a12d24b6cca50cb225224abc6a7127f332422b4925892e14ca2acc4070ab123b607f885d869a0e123f9c5dd0d9a2bf42f7c0531c1915661de84528a030fac3a044ff8802114227ec6f9069a2e5a27dc3dd13f5135e0f58c8489ab0a841d144cd8afe1cca227c3811c26) (ReplayFast.packedGroup 6 0x198e6f38b9f0dc61b8436d866313061d644a746638cc633a45cf47598a462b2c36c85d5023234b42a980bf0da61d646e18d5f1a11198e5cf86e30dc21b7436d86631b3e39044e34663877613541ea83d1138e198c4a04de780121b8c4708dd98dc223bc5cf86db0a46376433d85231aa212a46828e0d17bd376600486e115fa23ba559c38d19ca09ac5594dd18a3e37625cfc6dd0dc2272400488f91b2a2e7a6a5c38f04c6147c6e88d4a9bb32f5c6e8c0bf0709373e1c7826306fd373628c8c249b871b6429a4dab8b4a028a1c3c263070e0a5a5dbcbb70e59365e390859f0ecd35de3918d3a91d3128412088e89a1303c42434ce583ea078c0514c6d82322cba635c1170145310e390859f0eb92c6636a823d16312f5600d8882977305340a9811700d6028a5d3c1e901452dae009801b003a215a588c3eb0e752b0656c89e494cf098c1c788c101461b3c528c6850c2d28b608c85990aa61b246a2851503ee172a199c33303d228b2063c697018e1a624c0cc050caa33ac2568e6e81431c8c1f480a0922709a430d48c19be6304459547f784b6299a352c097040102b635286a701591fce03081528fe301b43f447ed80da028a3f4c1e902a5147e032838f04c60dfc1c2841f0a3e20c40a447c18cd6184c5dc84688f1718ac684475781de21fa050cbe7054500260508009173239f4223474d8e2e1dac3ae40a181422e7c00486db0fd230c2050c74d0142098c3ab80088edb19ec30c47578cf61b6c6ec86170d8e1dbc28a8d9113e6016c051474d8dba1b844e480a104c61b6c46c84a90e7e186c2ee8e0c839f073c1e483d512c9073e0e7898a82c30584279c3d3077a240201dc03b11fd135636386b70d921c5c3918ac113160f244b241cf877a25da0b0c965078e240a09ac3f3194500263f980a10d461a9c36d800902c21b7c371895f139a10b41c584d513a604d44ec8913092a25d41e48771066e11cc1f7894702b728ac09cc6410e9904d605086e30dbe257c1c586db085a213c2af84470d4e1db438b86d702b62f543b08911128e169407381cf07ba0d7c09c88030f8204d407f8abd06fe0e0c02a8351073a370c4398479018a016424c84bc89ab05845818446892b0e2c46080551c29111e36f86e1138905860b087f302521b6c3ab867b0fe1107e36782630c3637c405f416180121fcc05086db1862098c216838b00170e04365895280131fcc05086db0dbe1b8437180091312260c24a894e8013107c39486df09aa2734489855f03ae1b8436f89c50a4626d44ce88cf0dc6257c1ea80a10dba1a8c35386db160635444e9800901c203a4071816113ee0d7438382230bd6002c3c58a01088e2dac3fb8855112a224c413885b08a60b9c2798dab0aee02240598ce489ab1fcc09486db09aa19ec3f687f18a4612a46388d5d16791fb626a87f30eaf028436d849584c6148c4df8415095218746a8854f0c3632642cf87570d9e177467184950025135620f83d50dc61b843f980a10db630c44d489911382098c72089c3001219ec0708dcc883f1b8c37086df0fe6028436d841f1312260c4a7898b0a46098c38b86d709aa19ec6d18dd91a0a1fc226ac5d514aa1354369441f8dc61b8436f87f3014204a420f87ed13b2257c4e285230ed21c5c05086a50d4e1b6c5818d5113a6351419c806f0a322c4425e86a1128e123431c822f06ba27fc2f947ed825202843f9841f0dc61b6c33d8dd90fda31b44ad89610e2e1da46dd875d1b220ffc2c18ad914a11fb605087f30fda22d633d82630c391fc63b48d450eba0ce42cf869f0d32062c060865d00262dca3f6c67b1bb21b8461889c70e2e1da46dd8d91087a2b643fe441f8dc61b7c36d83bb07a60f441de841f0a461fe43f882630cf6185c30c86b90d8e206c4bb87ed0a9a31aa40dc7690e79107e37086df0db630c44e289c704c6107a3f8c9d91222251c4ba87170dae1fc421b8e5f0cc6310c2f047f98a4625844a688ff12661c5c36b87410cce194c5d38b568fdb10dc1a6838889ab098c05f8d4a883f1c5c1e983bd121625bc21b834d116a26020b0c52303ae09cc35186db1046223c6c284530e5a1cbc6ff870d07fe0b9c27186410aee280441c85350a6608143fc86bd0932121418c811f01be02941c4816102bb097c051400987aa075c05082730dba1a8c353835f0ff6200c4fb88110f82208c4478d8508a61cb43978bd11bfe1c3417384e30c8215dc3db88390fda1fe440d8319011202ac20f8133021a057400484d498eb12742ff4ba78b3e38fa54bc195033206c405c820293030fb41d948b59ba20e223f9c6dd0dc227240508b99173e098c36d87d38fe62a5a287c523147102fe1a88d9681431b740508931017e1b8449386df12ae24b2050c0bf014226043b9850f085a10bc3718c31116616645118a0d1665143e05f80a113021dcc36d8dcf0252143c568871f18ea323c0f98d771169143e36e86e10ee61b6c6e786df138a30c45d38b1712a61b2c2878c4b0fa535de2cc87731cf52e9e38f8d76930326040504b89893a14c258bc0130036007443e42178036004c00e801e81432c5c10b87170dc21b7c05f8ba71226028412a8bff1d01028636f8b17042e1c5c5d3891301423922489ce0913b1028658b82170e3e1c8424e8ba70e461c5c050872317123902050c6e1139e271c4bb89130abe)) (q (ReplayFast.packedGroup 6 0x2a7c544ca89068e36ba54fcd07153e114c596845684df09bc725466f8ab61bfa137c26f0cde39dc07080f701f2359412a81d31c1a39e6662896e9acb1be408c85231bb235941c14e778cde39dc297cad50d7a3992137ce790cde181473b834d0df20464291885d1be60e0c13785530432099421a85a901461fb439381510da6031429784bc997b17443118cbc9cff2254413882c9cf7271c55d890a9cf319bc1a68e651cef363c736cbe1124d399637c8119029e053405e8ab48cdf19bc725cd8f123939265468aba9bff1b5c1fa8c8f0e8119be3378dff01c2363c48d8cc501ee074c47d4e41924e38362ad8a368cdf0d346c78923123e22a46ff80e1027e03dc07c80f111f6211400b8be1124e1be42918e0d1c7e24bc2be866f0712282c1068aeb125538fe38e86d70da538362ec8e09941624aa6ffcd8f17c237fc49345bd816616f26ffc5231416370c4954de78932011a337c3d303a60ffc21a843308a6028c40f8821014a292c3e689ef030a0d7c1b2802b0d5a0afc4c7866f0b121e3a2d9c5b308a5376636880bf1739371664f8aa09b570f4441647df8fbe1562352c1b30d4a110a6bbc3d31215357e2298451015e0c340ed4d1781ea345a69ec4351571345e077801e9a13019407a8cff029207740514cff80d607a40a44ba783ba2e9a0aecd1b02ba0dfa661c71519a1312e44488951022209c625426f869a2174137838296231c745884c7383ba0642054c0a903b5312e38a8343077a156466e819f03b6101c05784508fdb01443f64c2d802a059c61680a297ab074c0b0845297570f441888450973f0c1430b4b7b87b62f946c4882d1072071c527c1d10f2523b60e983db149d20b618884568a8f260c2c382630dee210c525882d0d561c542a388ed12c92d7e1438972905b161c13186f7105a1d1c1ff866b07021b3c30b4b2d862e330254fc1c703a21e3a544ce4b064d299e32c89ca88ff13d423f4327864e0d72516c65d0e81269e37b8dc493030f5449749138e3a1cea3fcce6310661d1a3efca890f9d1e5607780f511091a9e2928e3e8cc70d340888b5e8aa30c4466143bf844a1f3c54483be89ab1bdc13584330711018667f8d1680171774489400980161b7c03089cd17321b6c00488f5088e1b8c4af81190b32154402b876f1459018600584470dbe1b8c4af800911ea04645cc86db00c210b41c687d70d7a1b441a8834f0fdd018636f800b0db6111c00488f50dc6257c03080ad871e046469680711506053c07c80bf165a21ca030c00b0dbe24b403089d30c4e0ddc4c486e3001223d45cc84470dba1a9c36d84d513b2198c1ae80ad13ee12344478bd11afa244226ac00b088e148c31387f880c31b7c005898900161b7c496800911ea111c36d852300c22b2c36c8d510622125c4a38a9d153d018636f86e30016257c00488f51732111c36d852315961b646a884970a6e2a7407080f71cbe24444ba81d315f5002e0308b9f0dc6002436d800b18621e5447041c382ce037a005c7df04c6002c36d84d502320e3c0e147df801601840048d9511b9002e0308b9f0dc2002436d88ef124e0e3c13187df085a002a3efc6e100c2249c00488ef173e260c3ef80090dc223bc0308927071e2e7c36d8dcf1a360454533895780d62b023cac7951231254e6d587608f2b12a40388bb5193212ec2728b570b3e1e52457c11902a1070e0e183848fdf04646968d55090d1f7e1ff843712de0ef4131838f00e2206414b821d0612331c3e744d580123762030c06104e62e7c26a8957186113563ef8061173e1b6c21684d5173e018421687df071a346c37086db0fde1b2c38f87210fae0e0458b811104d2133c24f80f9115d1fbe0308953173d1f7e0308273173e1b84004895711dd135608c87d703871b443e840a1802600745ea4061973e1b8c3708de700c202844c181c3129d02860308de7173e1b8c36d80a109aa16643f7867b0ede1f7c621871f1cf62d5a3f7cb9f03861352331cb4d02321fba26ac6e1138e0f545cf86e10dbe1a9c73289c30c4e08ac1ae8b7b0ede18e473c40a180c2379c5cf86db0e2e1dac05085990eba1a14331805309a9198e2cc876b0aa2015c26aca3318e5028603087291cee2e7a030cde7173e1b8c37086dd0d461a9c36d86630142260c4a78985130e0464313822b1302262c030835d015a27dc246888f0e5e15f46be890280c3253c1dd84d5151a073c2868437069a22646258d7700c221fa4c0c6630142261c11586270dc2260c29187f98dae269a3f7c4d507aa2602050c7ef0cc6379c5cf86e30d4e1fe40508bab12ba256c4b0862704560d7405689f7091a223c5e88ce99afa09525d5cb9f0952358c5ef40a187aa2d3454681cf0a1a235407b80a08ff31fbc3318de7173e1b8c35387f91b2a25744ad822b15c60d7412a89f703a6208c5d547f98e521fbc5cf86e307760f4c1e883bd0ff236546f347ef8cc6379c37089c30456189c37089c10d4e1fbc4e383d506ba02b44fb848d111e2f446be890a8fdf08ac3138c31173e1b8436e86a70fde0d7405689f7091a208c6be890b03a62eae5d584528fdf0f4c1e883bd121625044b780f7086e0d3462580a080c7046425487d1082a2e043f78c990a52015413582690b4a12240518063002526060e78a8d0a1a235421b8d3d00c30a8c07a806103d2052a3acc7691301) (q (ReplayFast.packedGroup 6 0x1b24292852709120ec45a882a9002505ce1d88173076d38fe2ee8e0f86a638fa589c1d307b6114a50ac5870ab616e247dc1d30afa285230fcafd0952187a3e0c0550f822c4c72088fb1d0635ae5f089c696271f0473687c11b1e39ea47dcbe112b11f0602a852316261f0448c8981125e103438588fb1b8624ac505892d0dea35442548afd152a32cc0898e0e91f7038407b89fb11f627dc4478aba8f83148c3e08d6b1d023a0e20683d51cfe09d444a8c350b621c0a740cab713a935ae2068e811b86074c6b580e11ba13a066e18e0981ee09523e0c8b112a225544b087c111fe03dc6e18ab712b92c4e291805515c62c4c48c88fb081a0d040e983d308a6207c4108a0513de34e46c5835f01fe08740708afd1a4e38244964b1380aa1b5c589840d1d02074c1e987c308a620844f78d8b04ee1c02740cae304a92c4e6c7870112be189c589895c98a3202444d8b6f15861d2407f82490cd63142551c3f5154505ce0dc817294831c541b08a410e9528261aa8a089cff103413a88a117d132de3258cb69cf30d540b38e2b0035392617282e91a5f34bc1b84dd1917a114a30fc0ff0c3d36be17883709a331b54589461f8dea0dbc1b982490d5a0afc3a485830cd6187a589c4a90dea175442e8b1281df03bc0e14cad86220f5c2284a1587b62852600c1cb1801285650a8c349757012c026836e973f1c74516427587aa09d23abc0f50ead070e1aa8113038523261e88cad1755217630d86150b7b083468c437b815e16f2137c40d080e25320e1c52b0385015602a826f13a20dec3f4cbe113911a96310870684df09bc02a8d95144a1c0a137c0551262363c4ed409b845e0d9202ac26f071e0154464809b0dee098c3f4885d1ba21a9242ec8c901ee3202352c6a502a11fa613186f711920e3c032806b0fd2044408a801f01462e7c42747e98dee269c1c28351003d026e02a826f139a026c1c786f9023214bc572854781e203e400f409b894e01c468d89f113950156137838f0fd2015445d898b013636bc4c1855b0a8e2224038885d1c92240a04dc98b04de262404d8903151a2aec2be889310b639e425389830b0e156c5d185b70c42140c5b189869cf31be408c8e78813709bc04d89579536260a04dc6f901350156137838f1cfe1bdc02a8daf12ae1bdc1c780f71d02045451b855b00e21fc440c8153014608740e28e110fbe25ba73fce7f094e09bc51b855b138a01c468d89f113853a0607b838f029e053467f8065156a1af43688d2b0a6d39fe137837b871e1be408c852f06f62b9403887ef950603e424347e984de0e3c3f488bb0fde1bdc0388dd11cf1217637b88bb071e21746e8c11515811fbe13789890fde129c4c1855b00e2346c6e84e7980e20e3c572814f1506392e07c887e9ba32b4c4c34d778dae34ca42ec38f1c962b940a780f510fd1fbe36b838f0df21fba3f4c7e91aee2172484c2630dee242440c4d7784de0e3c37b80551b5e255e7068956973f17745cf495784c61bdc1c78d771216074c0388819052e087418487df160e25bc070834d0132030c0a947e984de21741c786f700aa1fa41c786f700aa098c35c86bd0c2e06f41c0830512ae028a3f4c2630dee0e3c07b8d33167a1b4430b81bd07020c14051806b0fd136be13186f7071e04646e8485d8dae217204dc38f0a5e03bc04d485d97c236bc42e86f913e2271273bc0711a3536be42e86f9094e09bc038809d1a37125c25c485d9cee21745058dae90bb346c13747ef823201c43f746a590ba1a941bf4e7784de0e3c02a8d1b094e0274732c071071e1fdc25d84b909362b3c695811102a2031455a4d1b80e20e3c08c87ef95ca04642918a830fdd02765f089c281370e3c08c852f06f62b9407a848680ab014c02a809b013a346c42e84429c970444077814e80bb1ab4354805c9ad302dc0424bd788a6207c4108a4b13de0afc1ae4a9f8a3212ea1bdc11917ad09be1bd898504de273454f89cf07aa1c0464b85d50db229a424b82bb1c62087431c86490c06085c44a8525100a304e6b48536953f0dec13788a7939a1c046cf8c9686f70dec13789890e06156c6ca89828f830f4c55d88950c8b209c4028a9e86f709bc3e0892d06f60384322892f130203dc07c80f111f621140e9857d069e304c1ad83ff175d19163e0826f125a1bdc1bd80e101ee03e407888fb108a074c1e9834f1826177466283ff1236114c71f86450a46156c49347c186f6038413788a71c962f84380862701ee03e412a81d31cf237643e04e4b869a2f84380862701ee09543e0c1d301ee2a3472587c11cee2ff44e147c181e203e437c8119149a148c24385530b06341460987c107fe28fa725c9d91c963992453c26f114e39ee6d78be10e02189c6cf89c29b5f2f844e24bd58cd611a2453c37b01c209bc37c811901ee03e40788a4d0a46376424385530b06229c6d7825502c22f5440f8821149627bc15f835e9b5f0ffc2038c1312e9229e71f85dd0bb2229a1bdc37b1cda0dec1378d9512590dee1bd826f1cf62f84380896f1b5e189c1df89c317fa250273dc26f0a7a36546d74e779cf639fc4a04e65912a2aea725c805104e233c4ce89b5153d0dee5f0826f1b5e1c04313837b124a270a1bdc34d1cca1bdc1bd4daf938a1c0431389d31acb1b6456a4c7382c631ca137c26f165b363c4944a9f87a6) (ReplayFast.packedGroup 6 0x52c07f811316de212c404828b142208444bc48a79456190471147e985ba24c43c387028f9b350c6c48e1b1ae91e1e46c8a250a462b2c24b8a9d0a6e17fc078823710950b7616e882913ad0fae2be891501ee1c0c56a8a2485bb274416e894b11b21c0c51285231596125c54e853701e22a2c42542dd86823a1456e89f70c4e1894411888f13ae276c6d58703092e2c6c2da8b7685730aec71e819d81f22a7209fc0550056258c4c689d105ba0ae41f589150f0e1fa42008979122a074c36b88d90a4601c454c819d13ee208c22b83090f9a03c45678b31027e2bf44ed8a0b13ae08dc71a47cd8a461b5c2c285370922125c71089d7141634c44ed419d8dae362c4fd821d01c2161429b8491092e38844eb819d1c711e1e4e88c470e06207c4108a25140a27bc2918b6f1b1627ec07f821d01c22bf469389db0cdb282c4eb43eb8056274457187e885bb00ac4e880550fd224c44b18d8f15ba276c3138d1913ad0ae64c683d112961b5c4c683bb077a2e7c4bc402b80560b744e7898500aa256c33683d507d627343c387fb103e22246c58b7515ba180c2f582b91396250c36c8a1e8f0f10345028a4b16de2fa407f8b3b1382150438143eb87aa0fac3fd888913f62b7430180e10c4218e471e89ca87d71c2c56e840d140a292c5848c9a85bb0154015895b130a1b5c206866d00e20b744b88715077a2b743c389cb0c4227341f5890d0f5e1f341968589146a007a2c4c23504ba0a4a1f5c6d701ee34cc6be85850d9a1b0c36485270922126465987651b46097424342dd8cda01c401589850dae01544ad871d0b120b744868add0f0e272c31087af0f9a0fac51647cd9396103446389ad04e6250c1178d8b0ff627dc502882319361144229824906120b9418a81c705261e3c12387dd040a095a3d7c0f91ccd1e1e03884971a3616cc67589cc8b67181473945898e3a1b5c07b83ed0b0a1d0432d87c085bb1b5c4c283bb07a228b44a1402b80aa00ac4a7866d05ba2a6c604898b0e160d044c185230b12105c4b28ad50d721b644c387870b66240c5468abb1112292c38086211d191e1e4c589370a1a187e3d78a2a8b6701c43c38e408b13260c4c5870b0b121ae435a86d9130e1c043108989095232ca2c4c9830a46302429a42dd80560b744ab45858dae2ab216ecae30a460154015894f0cda0b7456f80e101e203e443f8d9b13f61fec5028a4b00e21c042c2841712ca162414a825d043226245758c3c8b13148c11b8213130e383c3108e808b0b2b0c30f824913120a543108237130d0b7601585230dae19b456f80f101f204fc43f8afd0e0226243108987169e070e2ec8b4a833b194c1f582a905ba0b5c1958082805700ac02a819d038610342c487030ab6271c47d85b30b0a09543a789c301ee18e471e458987aa1c0c2ad89c68387277c51b419d80aa00ac33685890386103429e80710f9a23ec4d088d303391f3620687030f9a1c2c51f47cd80e2148c46a87cd0db2275450589d909522bf45f98a9f18d51f3612a80f715a9070e1ea8a8d0a1a073c07b8899038622140328787847601f46f345898a4622cc4b08b4d0e06162447f857d03a62aec47d8895112610442078827100a216c22b878712ba1b646e18497159603c454e88a70bfd1e1e0e9895512a222c415f8a0b0166257c2dd86f5189d1626385852301ee370c4ae8b3d1afa1264248858504de070c440828b126637ac44489f11496291c4af45858b661c043a78c350bd616d42d88bd680571614381802b0dae19b42ad88c3132201c40ce82551a6635f436185250a4e125c24c849110fa270c58b8add0c42271412e8da28b0b2b8c29185850056103412a81d3188e1f0c40f8821009a281452589ef1b1627ec10e80e10b12187c693899d141626622c4c53d0cda01c40ce458587a60f441de858915c61c0c2ad85848b130eec36b88fd173e05822c2c3bb0dae25045cf896e80571b5c33680551d1e161436b852315c623fc3818071153200ac137870115be03c4440858912ba188473d895e8b13229c2ec8aea8b0b277c38142bf8f4e1e3c6d883268057311c40f8821149627bc56f80e106be00ac2d882be8057311c41089ef06be0d1c1a281d3198a0d94412885b0f9a207c525895111623a442c28589030a060401587869d232f5c15f85bb043a0d7c28180e10976349c254895d1416257a747c3bd1d1e1c744a64e8f87760f445168932947f16cc39785b10b6a28fc5f445b39112225452588270b662fa2746ca4713113a2e52389829d1301940a7419d881a04a40bb81d307a6311c3e1881f1042092450289ef1a72362c4fd80ff019a0874016820701c2052c3c182930f6a030c085819d040138d62ec8e349d0f08746c54e7f89f213dc23448a7847e229a72bc31d1cad341e0e983d708a5229e11b88808f83192c10b466d8f822614494805512b610344638995135a229c4e7870b0cda0f5473f8275112a22843018c350e9218ac2718565106a160454489f71046341c41948a78f8224a46c788a69d0b0f445174e83992e1c02604c98b01ee30242be89029813038407b8a8d1811392e0788e4a97eb28145258bf516dd3a0637a89889cf71bd471f4d9b8dae240c1dd83dd02c22e7c49b47c180aa1f044ab891d1b1e1c044c48627130e366c534820d17013906077889910fd2d4644c83e90da2)))) (q (q (ReplayFast.packedGroup 6 0x377a747c5190d41347e3798c111a3d01563788055160a3a3c3258765169e14a42cf85750cfe1d840b284409d2f0d041a1894c996b192c65a44b780de12da2d1c5a30ec13a5610e8225184e251a151c97511a20a8c4a34e1d886e0e025c8c3b302c60ec415280a31caa2d3460585131c3a2e42749c9710802256a748c40112c13a3e32d8b0498d7137c00d8c6a9d1b06ec2b985a69d0339540094e7b935239ea51dc1051475347e3b787610ebe167468f4a5f8ae6297a73dc9911186296a73cc6350ebd39ce32187328a0f1644260850699ab335438589b885e30bc43a44e2b8e4a38aa6e2c199032a01fc03c8dc49ccf380c03f8a3e9ae3160c3fc49a1913221ca24dc38f093601c43c08d710fee015c56c8acf052e04444d042dd8e162254450874f05ba1d2203bc0770e8d397e500898f04422d4a72cc5eb0e9d394e28a869a9c8b27ec3fd89f7140a292c4118e7f17561b74228845303a2071c72489ec9c831dd459c4cd9956e24ba5d8ccd5102633643fc425386e20dcc1298251176106060aa81809c371abc2f943479c360d1a714c9b70a6212447144e39928e226451f88729c6f125c25c84b5018201cc01b80351a4d38d628a8bd7161d38be208840f13d92e2636487190e362e223c5c74f186a138c2b2878a9c4715dc62f4cf78e9e30d46c484e30b01317e321863d107102de05b8192868f0f546f5822f18be22541868347104e33da649c22f1925386e207841107aa37ac1178895068e209c40284571ade2c226f9c6570bf1069e2b6834300121c2c40f8cd3034d379e39386d290ef226c5f4456d839a039c66241a78686101c1ea80090e16207c4108811149627bc50883a117d2285c3018211034e15b407188769ba7039c57f4dd1839a039c1e98dd09b6303ec0cd43479bd60c5444a878f100a35ba119c223046208bc1ea89ef14220d7c301870d17ca0d1c1194d9b81e603ec00f4c4f8a6a14c44db80f3090923ee20688fa94c71c2c00487fb13de292c5318c4e9927190464945d78bae39620cec49715d6067469345018e3a14026cbcad9166135c60f28dca9a9709941bf4d458eea33c218bc4a11a8902a618b80a89a8b03e42994cad8e160f540048645112a2284301872f17ca1d24271862b106a2a244fb8823195a132a699c0450909346e1c7807109fa1e1c50f449b80ce126c69a4d1981c21612684c65b1ca51fce07c87f298c70d041ea87fb1112362c6b88603043a318a67cc0f301f6220a675c73d000a1b246508ac389d614c243bc4e31a291f861a48a051022292c1b083690e920bc43178ac30ce21f8443b4ce780e21e02671c6f704c60e2264dc9670e2a339a636c16710e531ae009801d19c52b0e1a4871515860d8262bc1550305313e3748c4e808f0c3402343878dee0e1a311c6df0c4529063748a408a3f1bdc28f4c518dee352a04cc34d01311b1637986c497a311245e84b9f8df22e7a41bc6d9106d313e37a8c50808f0f6402347cd87b21f325fac00917e90a3e6f9828e84eb002413a438787160e1a3e1c0090f85188e31186fe9483105c52048a787be229a2a8c3d10aa130b61f48c2c98871bcc6a2451f801a147a04ccdf3013113a61e984e8987b226471747bb80121eea57fc00915fd3086004870298130fa454548c1801a3422362c38f1181107e362841e815b1be4056447f869e315a027c04f08fd198e079866297af01bc54f4bd182ee058251fc3e9147d206e38b881a974b0f6c5e84b9f871a31b25c3c6f31cbd2e0e0fa8e36906f176441b4b6f80122dba26ac34d09a92dde3788d96969f1bc46214b478de62d1a005c6f7001525b62f1896c969b1974722421585f608525a5c34706bd2d260298121014502a60e88456809301240544b3b8df22e0a588c65d16212c6e3308c9c962b07c45504b09839233e2561c39f152f082c12b4a8b82ce065251fce790e4a006a516cad9144a097c1484a2595b2374c0514a1f894e1e024efc3f70e7926860a8825f1465255e36a87750caa2e1c2fc48ff8c721e72459c3fd07611fa606a83b88f0f1bdc5d245f1806a010c69a452d82ce2a5c70180df00fe1b242968e7888fb083400f43eb8cb21a8216ec66b16290a3e0de8ad9051d0a2e241847d0be6266209fc72702d2267c1d940778cd61a6a02ac71d1691011e6c48e1a805700ac4c6805512c6274409f89dd137a269446b8a870682011c03b857d0af615dc48a8703144a16d4145852313ae17c4204840112f20fa44a58a2b13ee208c44787cc80ef0d043818a250a460a2c4eb8829114e0fac498894b00ee10044bc8a0b13b625f45da8afd0226126442540778a4601da145c6d90f0e0b74498404793a20a2c35e86b70d761b644eb80470afa245438180f7144a16d42998491093217c41ff840112f20ecc1d880ef02d2212c1568e208be3114c40f8a0500ed011e14586d913ae20a449886bb0d6e1ad435e83410e06229c512894b07d6011c03bcb6f01fe2bf450589da808f01c446c83ff080225e41d983b118b217c41528c210aa6212c08b80f9047612640518077008d0fae47f8808851727441f587e913ae0b74498834113a21c0c5128071114e252c459828b104223fe4f78a111b161ccc46ac5eb0e0122ce1a088a71296148c54c8931080225e450589db12fa2bf4089884a8517148c54c8c4708a624540e280f70a1e) (ReplayFast.packedGroup 6 0x30c05e89f30c262dca0d9c22f0a66161424682c311ed020628a817704e6112445284910a6634d407085f101fa01bc06b852701a62c3c29886b90d6a2fcc30b80a30d12264c04082b70fd2238467181b3038217123f4c3d3081a39123a6cda30cea1ad436186f70c3214d44db8531072a03f42578019052a0a5c19682468d47237431388f30baa0aec324865713c2149405044ef8de6387213fc2250682093c13f8b5288330f9c48943f9868608bc1e2835c87af0aa419782da80f70fa462d82a500f50b260e983d708ad0b162ca874c8587190457c8895111e201453a8e1b06b9084e1c788f1071e282c5f088f5116a23ba0b0c6f307022fc460840d981b2084c11a81610012010416182c501ee35e447242c58b5e006400480fd07fa0fdc01587030ab6260c29186f11c1d0b0e06c8237042608d410682c302c20eec070821d09de261416280f707fa1dd445d807114f607940a28d96858b002447287030aba260c6ab848d163a2a3a06cc04110fe03c447282c501b2091c24b89570caa26147288cdb1c7503660708161077608741b2880113fa03c447280d901a60b0c004823d0a6212345478afd154e260a162c16101e603c447280d901a600241fe823d130e1c04381862110a90b0e0b083bb00120104070821d0d6e1b6436b89871316106443f824701e203cc16482c305a2239448183f917fe1fa41b2898507fe1fec52582c5131a1c2c3a4866b1ca5106635186d9130e1b5c35c80e1043a08d420c8ba113191a8e0048aae82c300240b086a3155f1b644c38ab712391a8e0b086d713161b644c386bb0d72002402080e1043a1a8c4728aaf131a1c2c5d0823510fe03cc54683650ff6292c38087030c4215747458988955f1a8c47281610dae262c36c89870d72002402080e1083221fc12380f3056e240c5ff898515220b1220cc98b043a083411a89370a1a19041b2841910011a8e0b086d713161b644c386b90082038410e80f101ee21fc546820d046a0d9449b8ba1100219044c6841993fa1e745d242ed88320e7c176874882c323b40b0891d130e17a60048ab682c323b44c38009008205844c685e9048e08341098bce8bd305844c68beb11ca23b44c3800900820cb411a887f01e6240c162898517fe262c42c8aae858b1dbc73e89830aba1c143108cf482c32fac47288ed130e002402080e1043a342c0b0823506ca21fc40089f701a603644fe888f1ca22614351898b0e9e1c0438185e90aba0b145474d0b97d62394476898701c208745d086a31ca226125d0c937131614345d04beb91da261c004804101c2087407880f710fe240c1068235042624dc1ee836513ee223c5e7898d00561a8c57c898a979f27c45d2c98914e31bbc5f54a518c720aea476c9e1092e1b342928d111c62192465348758a4a2782431c6650ca2006a42ac55d13120b1657e898282c3010411a887f01aa035c0798a8d02c21c741db82c50e8120ee00487008f571c7439e46a38eea001439e871b19d914b6079852c8b7f0ee416383b28a0f1bcc538413787b6157c4178d8505ce15f451b81d70e062f843518ba511da225444984f7035a1e7c42d81370b7e02cc3d5879b10aa20ec283482f904228445d287028ea7146c2e6467384c22942306c70d1b1225122e7c8730c42215a289c55f11e904960d88124894b06ac5b7436b83ee3394015428384560a0a15ec513057a39e43b7895a857b0af4289876f1aa10af659186e30a260af43b78d7912850af637185130e8a1124094876f072a2c7c2af89ad118e0d0445e84091d2612943fd8801140a218c38085cf06d604b42268b0906ea1f7458189cb0c8208bc31082bc86d71b8c3a284a50e0227dc4118457062a0daa2e7c6b90db2272c3108d0b1d49129674f8d8b13f63aac3c6436b8de2148c39188750b9e102c20488c7135a265429e87451ada1e4c3fd89f7105e21ac411888f094a115c6c483090ce60dac7528bcf0bde1d4a1b5c3410dc61884306878d04920dac24b82970a6e01640708bca90eb1b4c1aa8353136e007a339c4f910ea19ca755c21d1217038469345139216144c73c895a8a27242c2898d518dc604a45ad87028a27242c5918b1f0abe144c45ec8bd025a04c457f48bd940e114c09588bc8a27148c3788d5107fe3a4c391875f0ec219dc33f859f0b4a028c10b806f0a26124425e4ea59d462732485c90b12c239f47524ea99d3a2a82752c9c70aba2c7a485ce7d1646242c6eecd7f1281242e618890b154e25624c7c98f045a35ba485cc311bba073455388c518f2242a6eecc31154e231428a8c791216039c6e889fb0812102c4fb8823111e115c6c48309062a37747524ea788120c346b04ea598621cb4399870f0e0609542ae857f1cf539e62af8c2093471bcc3918e7913453a8e2af8b1e8a5b0fa41aa852c8fd30d543f4477f86a21dfa15ac5910b75080e101809706560ad263cc51518f1219611e88649be7129c71a4a1388022f4c5098b12893b12746f9476d84c61db2750c2111432285a72fc2370521263e4c78e5e941b1d6c5064e9f845e362a709c7171c25397e1af80e31cbd35b65d982211ad90af654b82bc9adb2ecc1168d6c947728ec4fd4c7980b631e2503c453140e2dba6d6c2311b593a760cc80b903291eee08287ba955f1da45574e9b8a52167c2a94e998ade16b26efc0a316aa)) (q (ReplayFast.packedGroup 6 0x251c12b88a10f1620144e9870d0a091e2e36c8317146a21cc11c8b5c8a0b0f6c4da899d119e0bae4ab84ca84af1c2c5f4878b0e9105ee4da899d119e02d638883c308020d2437187010e0633d444a872f0e5a138c0008809140a1ec440f83a1073e114c2b4862d0b6a05e42c040018e220f0c371870119ea2254396872f09c61c0c200834906e60dc4681881f104a20441d0839f034603442b482eb041618b468a89f91026296c509817902f61f6c41e800104ae09e428280b49a0710041a486e306e20dcc38883c30e5a1cbc27184ff08a60b9413c80af025a06842da89ed03b62f940234cf588020d243718827101e205c27f845306e20e7c0cf82e5015e09e46e08a9696e30e845b8872c90df21bc1504b3f967e2762675c07d1b61338e2d789d313b214f473e89db174a2cfe1f08bdd167e24425d2c70b06821b8c4da899d13f617943fd89f7140a292c447870d0e9e2f9431f87f9176206b40d583728bcb1c2c1a086e313f61fec4fb888f0e1a1cb461a87010c7e17945d2858099b71dd462e859314f61c64659c64b1b7d2e662ae89c48a272e644e6802b0a2532a636486b7195214c2655c3e900f6065a1d6cc65125a1ca446883bb07be0f841e48bdd128e24444ba88990fca01fc1d6823b10e603cc70043ad80fe0ca472b82d518b60eb40cb4ca989a613444688a7a98d71b244f04c658e121adc3638c091c621f944ba83430792347457547e58e4e1c946c146018fca1802631c92d11a22f8438089c50c4e148c4e986591596125c54e82ba985f1cbc711872c981317a44e94beb80121c0c2ae8e5c97af36b46b74bcf892235f25e0c35502ce3aa25dbc5231c4d23b62f489870db223b25a5c0e316951d5e0e7850d11321d5c1f488990336065403e816710fd2ea60388294974b159c43d4b158e662b9600488d48fdf01c41c786f9023234b457287ef029d1e861aa8527189e30241f481670d6e2c52294c0090a52153c3d0859f005505d62b98174974300241a1871510f52dce20f8786963b14ac08985548e631cc465e4b0d88f611cc0fa8abe8e6319043984ae186ea0dc40d4810a8103020447a420985da00b41b483a10e9218bc10480cf19512abe176802d082e008c1b083690e9203341038caa8b97172c2c1859b0e960e745d44a8f8d6a2f02540ce9706b929ee24c84911b251a0e38f868294c3297c1d74a55833a39dc52a8237090d23660828dd2916b092456245f18dae2c3458085090a62355c45a44df8aba1c1a0d9c8590dae1dd46df8bdb0c960d8c0d9858486c7137c00e80130036121424485308367038442c86d70eea1cf428a85cd17b636fc3258a610776197431c85c3036a351429285950a6223644eb894b091a06cc4b1822f06820d8c40089fd0be617d42e889db0c4e24c456c869f0cfa288c51985f083671b5c2928531091a21643ba8dbf0cba14542e18595129635144eb88d9136e164c070873d0b9a2f6c3258a61077618e411781b31262189c1b289ff1b4906ce3ba85150b9a170c0da81b307160e3c2f88df283672b641b68a2d00e206cc1234a618dae063c29a85850da227ce3618c6a80bb39d402e86af176d279e38a8d0292071c4443d48bb8cf637e2452c3df0c3d215610e822f15c11f4e20b8afe8e9b142c25e40d581aa0eca351ca1914551a3e28c869e81031b74040870089ab226446f41b3803203f2040c12303661b5c3e986a304c6020426a8d0510a9135645287750cfa279c53d408191b6048c3518449117602043a68515014236cc2f88584836711246fe87d30dee048c45287e70d46098c26a88db12062cf4299861b0c2e0a244f98491095a23cc33a867d0142279c0d985c514f6237c2b9868f032a064c16782929207048c3f386a30fa61bdc26a88db19f2381c33580e1089223dc6fe870b0dba229414488f30cfa14544f385c50b061d1c450889b100a284472c836489ab1f4c09187e70d46098c22488f71bfa1bdc45288eb11ce228c0bb88bb11e602043a680a11206158c44a888f100a29d44ab8993043a08bc46f832d141e0a4c03789f301c203f450b80d311c6135449080a293e72cf4632853293270d941ae80e10d5e2a024abc5eb0c7618fc19388349207048c47b87e70d461f4c13188bb11e6020422481770e9a028429285151bfa1c2c36e88a511d6239c451874f0c7237ac2f588df175a0cb43fd88050d36283c52582dd0cd61d1c203858311c629844be88aa91772294144485599f214d429985230a4e126463f47d38dba1c04470812308921d143e988ef12061b5c42a86a317ae14543ba88bb161e33ac53d818f0a690a262ea8a6913c2295411b828892070d0422488f71bfa255c48189130db223ca4abc40d0dba281452583730a822fa2489c7fb111239641ae4903889237f447b83410ff62224631835d0e9e17ac47948558d46215445dc5150eea29ec45ac5c3036a3a6242ac6d70892278429a8531095a1dd46d98ceb14f6063c2f847d38dea12a429188e1081a1b745268d5d147a03fc56f85831a7230bc47b41238e8a22d43e988e1081a28dc5ad86f50a4629346ae8a3d037e16a40918585003217bc47b870b19651f4e47888bb04c61f4c42a48bb8dba237451b8b5b16062adc47945498b0e152245ac8f1095221523e9c6f70fa521565f088ee8be314542f8877501fa29ec5878e350032) (q (ReplayFast.packedGroup 6 0x234437c8a5712ea20941ce85cb144610a412f877f109e37c4439482591ea15744e286f9007a2734090859b1049172e01e89cd0012234423c8c771832276c28b87150b95295e47a855d138a1be44cb803d139a23442108e111446300a4d0c99706820d0c4af89750842300c1a189750682257c47a803d139a00244688a231c221be44ab4997807a1dec4e6495797321c0a4a9c071023222bc55e8ce484131c5410448558c9e2b9a3f0c3f117911f661fa80ac8f1308ec72b42cf87d20b3a3a6c07107220a62344c18700f5199e1dd873d0f56001452d89750cce0f144a345138dae1402255c0fb01e62682167c899032a33ac636413f86860f241ae40ef8cb6296a02ac22b07be1904313805c807b00f449685e9027d00f6468805513120b3c01e83bb066e12ac4ba841901dd12ae167803d078e0f241e2891113b22a8c4a3441987222c321bec6f11666254a01ec37d13b200f44af82cf00aa262419b813f0bc6002473c88f5072210641f88a9b138a1b5c291807115320db220cc391068209cc00488d1161a11cc23d897503ea3394599830113b61c541d687fb06ba0874148437d81de1064488803d12be0b3c1a0805513120cdc09f839103d636641be847907de255c57b8946883300f44af82cf068201544c48337027e23445ff857d11ea229c1c8894706fa2f4c4ba83e316190df644a880506ba08746ea42cf807a257c1a08273027e01544c480090eee1dc44ec89db0e160b3c30f894707460eb44ba841907c60df44884419859e00f44af805513121dc44ed877713b20d0409f8bff0afa23d44d98071072221521d6c4170fc10e8e00489130e010df64c4833711a20df41d1807b0cbe19340b48d8286fb2264675887302ce03cc0ca42cf80aa26243bb89d911a20eec1e483e107be25d4488894711320b3c439823b00fa395c62d8cea859f0f7c4a383e112220f244ba83ad0776262446881671a7601ec211842501e630b201ec03d01dd064628c80970d3e375c747403d80aa26241c5800911a200f42168c1908520dac0358bf106fa054201ec8d100aa26241c58337027e178c038829916622ac46728471007a266c6e580a2807b0b3c01e8246827f274c0c8813e8573096c72f419180aa26240c889d90caa1ddc36a82b9083224441e3897483230eec02a898911a20f841ef83c91222251c4ba8899032201e403e807f157e21cc3f28d3a832323444c4865906620e8c44c82df048221cc0b380f303210e8e62d807b054a062416d42b98caa1ddc705413f827e24444e980ef01ee1b640048a9b176e27120c0c343074504fe4e980ef11a2125c09f8655057104fe09f892d092e3a5446889d90afa14cc36c80e101f20d9454e89f7181a17e209fc0551312234409f87770ee227644ed870b0afa2ffc610872f11ea156c44a819d138a201436c84970a460874609413f80aa262419b88d1027e39e447a807103020d041a1895f12ea2ac42108ce508f1060602a8989066e04fc73c88f500e20a5c1248def166221cc14c821d00120d743fd8a050302257c1bbc37501fe2a0a0c0c071116d04fe02a8989072203be73c88f480ab015422483bb17ba0ef41e88975128e1c7432e80ad8dae1d0202ac0ef00aa257c004870317c21c042af89c511ea148c056892d18c6189c4a389d306221b6424b82c90a6e03dc48840ef80aa257c004882113de1c0c5f087010abe271447a8523015a24b46318627128e274c11286d9092e304a02ac009133a233c1a080ef00aa207c4108a0513de27ec6c5870317c20384016821d0abe349c47a89d306ee3a7c111892d128e0cb4038829304920dc41ba840b019a31ba077c4490b5e00243a285130e0501561b384490012276c07786d70e2e1da409f891100aa2a6c4e2413f81de1da438b86d70012074c62383ff080225d458889471b5624b438188d10abe156c47a89c50de220f403887610cee167c6c18a7b0e9903be6a18341136a267446888cf13b203bc48887db026e15f40e98c4711ea04fc6d58315114e112c4e98895033a2014743413f919e26d44ec817b1222074c610855b138a10241ff813711ea15f44ba872306820d9c4a38689030238f409f8c09043a24b44f6835d047608d4053880310e61e241aa8c57132d060607080f901e20d7c439880306a60a9c3c48181077104fe4a389d9122204dc47a8309136a233c71e8c09125a27b403880a5052612ac16c87d90a6503be00480ef1af223d2077c17b12ea26d44ce88cf01ee03bc52b8d2713a63a7c50c813e94af0d044da899d119e08741ae89f7111e2f844e28523027e274c36c8a571c7904fe75383410c82229c5c6857b0f9903be0048947027e31cc6318be1047603bc4e2413f928e0fa4468807d00f201fc71c8b55027d31ce1f480f711a2390c6398c0b05be197c3268d82960b1da45824ce78c4e339c4964b8d8e1e15dc3954a5d8e2a29725aec51516c52d165c687e494b71c6c38c8d8292af1c443858975084e276a41ec6f10ebd20be23d847508560e72412c55d0aa6271209bc55f026e20bc58947db83a60f4c22b40ef81de2682344c6f10c9a197c6c1859f16ee1a243b0478b8cb21e2a37ec34d1812141668d892c84af1d1437e8449005616bc22681c5139a1bf412b888914962fa42c18b4484af071c1ed870b136a26744678be50e5e1cb42718639008e) (ReplayFast.packedGroup 6 0xd3428280ef089205bc1fe80890f1630220d3c7230ebe1d840d3863507620ebc1aa8a5e834f00641a98a5f076505be488816f128e070c22480ef17ba2764044803d139a08cc4af8341034e274c30f8add13b6339c391876f15a2129a0d3c91102de251c0e18089007a27344688c6b0db2069c51a83530bb20ec412b83b2846724440b789470386022401e89cd11a20d341198c6b0db2069c1d883b3146a176412bc20f0556297c51985c70b8a1a442fd4233811200f437e89cc838723441ff81c313b62d5401e89cd011207dc28b8c82838703bc4ec844917ba26d44ce88cf04ae20845088deb0e9e274c65686390db2069c0e1892c82df2444044803d139a23440b784d304660b14151845f0cbe303a151cb5503ee14446414233811200f44e688d1195231640d3823310e603c4087835507620ecc15280db181228cc051814b00d624b2119c0f91591069e04486d9062e28d4439416f856e2444044803d139a23443f281a704660b1417589db054610344af834d011630fc1d98a331b0605bc62980a285d700f43b789cc858b0ffc15b803d139a1dbc151c0ef13b211245ee8009136a267446789db0e161c0412b881f1042292c4f78a110e922f9461a874f0c5615fc175425781de27642248bdd146e00243808257011108ce0d380ef13b224442248bdd011200242c1823307fe1d544ed8be90e0228dc450882704af114c12b845084671f9446882330ae615bc1d986bd136e267a0d3c089007a27340d382c5060a0c641514305811200f44e688d10382302c182831983ee1732182c8d101460c1434f42c5807a14544e642a3807a27344688233124215cc1da80a28467360c3ff82a914c1069e01e8c5d139903be01e89cd0eea069c4ed80ef007a273438e8dbf0dae02244688bdb1a8a192c4e98d8316b21494496853100e2336c50f41a7807a27343a281b281df1124044897501de0adc11981a70d7e1ad470f89de846700f43ba89cc834f25d407782b70892022401e89cd034e39041fb8004834f25d40778089007a273400488d10c96195432d8d8313a60fe411787fb1496069c4ed8715080e1f7c69b874a834f1654162867f0d1628cc2e440ef81de276c4a3803d139a1dac38b865d1b7d056e1908e4681df251c01e89cd0dae1dd432e873914b6323c58080e1038a3312044c0890cce2762044c08901de0e641398395131223d401e89cd001226d44ce88d1119e0f540ad891101ce07344cb89d31afe271429181a70ede276c6628a37068e25d4412894715b214545a282a3014a08cc4fb880510460b7471784568467073407383d516960d946d6823319822eba151c34d0df207f4051825f08660a941c483b9023e297c2e241a791ea03bc0ad8d7f138a148c01e89cd01120e541cc88d11cfa276c51b882515b214540c88b0e82b7056c4cb89d282b70c644a381a712ea12ac0ad41a7863203bc4c483d501120e64139803d139a23440d382a2863303bc4c48089073223d401e89cd136a267446888cf068e0a8e4ed876f18f1056e1cd803d139a0224077839507320adc19682cf0f4207c432f87e5054503be044803d139a1dec22e89db0632119c0f9891102b6257c23689d90dae0014077873c88db23d4073803d07c230842ae89c5174a148c4f089d282b700f44e6831903e62444044846d11a2288c233845d13b60e2c496815b13b22cfc3858c650a3627dc447872d0c722a1228dc8f501ce2efc1b28975044a022c4a3445f860a1a1a22ec03d139a1dec04488d10b96117422f8b330a36283434f45cb807a27343bd808911a20c64511846d0cfe1d8c2e0869e863300f453e89cc8113022436c8089007a27345ae84971aae129a044c08905333024496415b925a23d401e89cd0012234436b815b13a6189c382855d138a336c6ab415b807a273436b8b891a89022647a808917d6274a044c66713b200f44e688f500120224385877e8113056c4ba85cb1312199c4ec803d139a2cfc13988f5001226d44ce82990c7218fc320863b128e0cb43d08911039a255c3fd89f71496208c447845308ae2f9438182e7102615743fa89c5063239f40448bb113b5255e073800911aa0d923d0c8d1095622641f482cf177621cc7018bc100fe1f9214cc15b12ea172c4c4866713b200f44e68b3f11ea00244ce88d1119e1cb444a888f104e20143cf8a7516961c0c2ae8993043a08c4111822f0f06251c3da832d053201640348957122212ac44c87a110e5255e5a580e7039a27ec2298133035204320adc66713b200f44e68b3f06861c444ab899702b6274a4cbcbeb11e91dfe3bf89da92af09cc2e589890cce276401e89cd167e069c4ed88f500121dfe73e8956834f1c441a188f5001226d44678beb034e101c38089d319c21564228891303aa27b44088a4b05d9199e004877f0e05172e01e89cd132e172c59f86d70ccd172e4cb803d139a23444d083290b9625d41f1847b08e607ec55f45cb91ea00f44e6899713420ca452b891101ce172c5df4a5783e634824d0c8f5007a273400489a101c2039c48881f30e06265c47a803d139a23442ae85330b9a171c4e28497093212cc2cd839d06d9268647a803d139a26841af85cb98421fec2ae8a4b138a172c4af877f1606338a3bfc8f50aba2714291803d139a234436b8cdb0a61172e47a855d138a148c4cb803d139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c117865b0f82149436b860512e21f3c3fd8a4b14b61124004825d093624b44e8802b0e2a28dc3c08b5a8c0b196c3e0852513760fb40b48de50d4e1da430288f508be24140e085aa8c0b18146cd849914f12b6e3488685138a2b664ed887295a30c5c06344418c4211b4063c75f0eba1a6406381c1138a0be44e68440959f265c1d9461b8c42186a566cac908e610a4513409b87ba026a564c38d08ea11ec19d89d2958302940514abf871e1e1a559c38f04c62ea2551c11501452a86134861918360e0254ec26101452a161f08aba82e70064153889902e520be37483df0e9e222444a8a05100a2dbc4fd812b0e050036006882e826b003409a416f801a05ba4a9c00d12a51a2600686888833003420c437d801a0df253ec00d19550dae006836a87af00341eb403d801a00f203dc00d00f529ee0068a7a94e300345d34161801a0582534c00d1a6529560068a5494c700345c84a61801a377a52fc00d1b89296e0068c4e833b00340ce4a57801a365a512c00d144928b60068a2c948f00345a84a33801a3992513c00d19c9288e0068bb8909b0034426483f801a20fa50fc00d18850e1e0068386900f003440345df801a177a3efc00d0fbd0e76006839c8f6700343d94a0d801a32ba4fcc00d189927a60068ca28ea700343a9473f801a1cfa37bc00d0ded27960068c5a8d03003434049df801a34aa33dc00d0cf5276e0068ad891570034455499f801a267a433c00d10cd121600684848917003424544d9801a13624ecc00d159d136e00684da89130034244432f801a0cba18fc00d063d274e0068c189063003441849cd801a30424e2c00d16a926fe0068b32936b003459549af801a302a4d3c00d144d037600680dc9343003456d499d801a2a824cbc00d157d264e0068a9c8147003405149758096335a01dc03b129d211636b8362899f0024094899310ae1c0426786271089133e00680090252133c26c84db0e061c0463f862106c61fd44ba44b78a3212da4c9c00d09121b6429a8c4f01f92626073897d87c227ea4bac00d090a122424389690d6a313c07e853692d333242aa4605801a121424486d70a610a2633f842f0ec506463028190807b0a2401e48bb917600f2339c6730079257e67d803c8247048c01e494796e600f2283c507007924b6538803c8edb1db401e492198d200f244bc89700792446531803c9213381c01e47878f0e00f22c4c589007923d671f803c91a3242401e485d90ba00f2467cd95007923164d3803c80c7018c01e44478c0a111a45fcd9f0079107e20f803c90e7373401e484d958200f2424cdcf007920fe559803c907b39bc01e47598eb200f2412cdc70079002e005803c90332ed401e451f8a3e00f21c3c3870079201e628803c8ffb2f7c01e47f5937e00f223fc47f00791f965fe803c8fbf2da401e47d1935e00f23d0cb6100791e2e4be803c8f03291c01e477f8fa200f230ec61d0079162e2c5803c8ea725a401e473f8ffa00f237ecc7100791bee6d3803c8def320401e46f59a6200f2377cda300791a466dd803c8d0f206401e46859b2200f2340c9e9007919f6602803c8cf7201c01e4415882a00f233acd0d0079199e719803c8c3730dc01e46199a0a00f230bcc99007918565f9803c8c27319c01e4611984a00f2307cacd007917865f6803c8bbb29a401e45db8e7e00f22eacb810079173e57e803c84cf099c01e426b84d600f2130c2610079172e309803c84bb097401e426984d200f2254c4a90079146e33e803c8a231a1401e45058d0200f2255c6750079129e307803c8937177401e426384c600f2236c6ef0079117e37a803c88bb1bdc01e42718c0a09c21dac61900790e9630b803c8733186c01e43198c2a00f218bc67b00790c16308803c85d718142f042cf8bb600f2162c5d500790b0e30284a685471814343429993ca00f212bc6050df5070e21387231079015e1ff847280a70d04514822f074901463128b7e802f11dc23a8329072d00560748d3e801b308400b800d00a60054028801f0ab623142918afd1606173c41d405180ae01443c040ef8aba28da044c64b0e7100f601e89cd011203bc63e898882f708743a6416f87220f9c5868475066a2afa09cc0e1124903be07789d30272251c3c5808881df022401e89cd01de27640b78975038601c40bd895f0fde287a0e1c5e3053104e607789d902de25d4388844917ba070c4e9813907f1070e0e189db01de27640b78975011200f44e688d102f6257c63582a31a3d070e0b78975068603bc4ec844917ba022401e89cd077e187c0bd892d13a6126c4af416f81de27642248bdd011200f44e6816f03da070c4ed80f70a660b3c246894704ae274c155c22f0585095e0b7808901ee24920e1c03d139a1dbc0448b3902df03bc2248089007a2734468891102de0ff40e1825712be10cc21a8a3301460b143a9425782de112407783fd04ae2442151c1f71915070e22480ef02de0ff448881c312be095e04482570f16274a12bc0ef08922f740448129007a2734004899d119e095c44a880513f6362c380870301d603941118ce70f22129c426853d0ac1095e07789d908922f740448129007a273400489b5133a2f9438687010e06339c253853d0ac2212441f88130c7e22fa119c70d17ca27ec6c580eb01ca2c54111857f13f1070e044803d139a) (ReplayFast.packedGroup 6 0x1244e88009005604e440382430bb904e60568111022a04e420289cb05730e34596839d057237bc00f440587be18842e88c92827302b438581390702100e4e580ad07be24a464b830b9b6a224209cc0ad0e160f7c185872d112a20141c08929044a04e41b2438180e20e1a185c2c514a10126129805f12b60c2c0248111062e18641c04379871e0cf6038884c80930c2c02f895b0de6094c024824d071e098c1c286cf0a0d012618582530252017c4ad8943015a26b44ca88c7100e24a44e78249092a261402489710e4610dc18580ad1286017c4ad8253100e24a44e78493062e19f42aa8379118e26544d68129049212544c28729009225c413586190de61d9c74683b307720ff41588a711a2e19240a5806d09620cf434d4049862208941ef8343170a232440089f7080610143cc8823111e09f441685a30092190c5bd45558de60e0c35e86d1153202fa24ac6f3071a10b46248824892712a46b187fc8617094c40d883b0c4a09fc49442f187be1904117862100b9094e02f895b128630845ad8253160602b4494822507be272c64b864100b9094e5ad8253100227f44788ae7015a26b44ca88c70c8208bc3ce8101095226143b6834713a1094e37c88f1015a0f7c4d68995118e2c0c4e5822f07f20d944b880e7121a12544c2834714162744254876c8203098c1c5833717e2274c4a3405f98420404129805f12522c0413fc4970db201c40ce8e77046e08fc16189d90a4603c429b425380be24a401e8101928604044e580ad07be0ffc320822f068228ac54b89f7111e208c40089fd135a26544638d890e5a187c45387090d521c3c4e885f30f8213843b888390b0226142058409008e293c22b405f84e6017c126cc971075017e4a181010db2017c16282bb1c62192443a821680bf02b41ef8c1510021e643fd8a05044a0d0400489ad118e1894127805104fe0a041ba8313061601640d4812f0f36211c126400380be000c570424d892e158425c853d058504b60738a3a82030d041b380ad12860f7c00487dd06e62b14124824d05e22a5c4e5812d043a08b4080898504a611441848291052601c41ca4253815a0f7c41089ef12160d7a080c0ad00120d041b98ac505e22a5c4e58251049203fc4d68995118e0cdc1488293072223c449d810104a627043c880a50b4a2744417863918be385c2fe8563092612bc10b85550d76175a2d2c7710de226fc56686f106fa028c36485a50aa504b6056894300120d043ee8373158a09341788a97139609244d68995118e2ecc4fb8823111e04b44c28a210e052b3633f8b4f0d071a0c33f818b042d2a5e1ef864100a5288619b8b010e7f0e445f142f184920d0405683df0012265439f89d105e227dc5a9835f0e06087409588f1144200aa178c70b0012223c44e82f110651cfe1a080ad135a2654463846d139e24b44e586c7145627dc411888f025a261419b87711bc21cfa126c7dd158a09241a080ad12860f7c004899512523054375824d0ff627dc525888f1066274474189cf858a24b2419c3df00121c2c5f487491b1230d43a7856509c620ca3eec80913de02b44a183df068228a44e5813906bd1f0623683170ebd04b61ef800908a2114c75387031b1202bc0d0812d0f26357c5f2883918be13323a9c90d132e01e444c81ef07ca366c0cd432f865e219c160816314f9168e1e489f48a032b340f189a6879712a458e429d862e1d72056c9cf015a14043e08943130a2b4414e429f937e168c051429d92521c6c36b80090eee1cf439c8cf10f8a0eec1f38639139624344b8822f06860fe43fd8801140a204452589fd0f3a1a043a989d112b61c5420b836107960da40aa829d053e2a5c44387dd0b0621c433887508beb36042fa4ad18a4a1c6c4a189850dae09cc3bb873d0e7233c41f386391396325c4b88b850a62200424689fd1b492b1e33086668d831b5c71443818f5e007a10cc6c104320e023e0c9cf015a1f024ffc719059e12ac31b47c193fe29ec38c84d3130a1b5c3e049ff930a27fc36b8ac70f831ddc3e08738958f26144ff86d70eee2f6a4ffc6d7106f1b242984501939e02b42804605893611741a786d28a032a944c244e986860f1c1ae40ad939e140449486d7015a18e432e86550cb61f044a189cb192e30cc29283d10a622b1c24686af1b4a27fc74240ad92521b5c2748943015a2c144e844e99252363c224851312e213a44e88b9315a113a63a28af7121a1f6438d8719042e37fc6cd883b106e325a056c22506221124004874500560efc478897109d21c7448683ed015914062248009139e1814280894307a22bf40158a0b13963084580cb0316b52bf636b874515fa272c2e8822f0c422c1432d87c10a4a2b1a57ece1313a12b9e58189ca8a031b5c32e850115ce243432e86d712e22c1457bc44900122744015856d11e12b9e32e87d90d8e2c6440dca0b139518164e784490c0a197457389d1146e0024573802b10362bda573c76915a31c5c5684605889218145738af718412b462368ad095ef1b5c0048b0500562d6c6ab86f514f52b9e22486d700122c140158c211037149436b8b5b136e16142e7845f0952034c6ae800b003d181622486d70012196c3e085250c0a206c4e8802b146e2d6c4db85851ce2173a40dc71b08921da434886851036276c1fb86a790e62712302c9430caa)) (q (ReplayFast.packedGroup 6 0x19344e0859f042d094e056811f130a063402483ef025627a44ad832908ee279413981b904a6272a0dcc23d0cb20b5c17f869882570124095823b046a007c01288f1023e26141f7818d13d2256c1a483ff015a06e410e813f0ff6281443c89c10a5600241b980ff100227f4525823d13960ca413982d305b618e432f864d0f3a094c10b87a10b3e2742169c04900f20b4c4df869913a219ac4f3412b815a06e400483ff023e261402483ef031a27a44ad8349004a23c419482d70c72168c4448895140a201438183730256285a129c3c900120d24119c7110e020e8c31083ac83730ffc08f898500920fbc0c689e912b60d24056871106520a6c17e89e507920e7c40a89f7142e03840dc418d8092047c4c28329015a063440a881113ee222450b85a301c20ddc119418d8092047c4c28329031a094c1bbc4630371094e1a180ad07920024388802511e2012408f898507de265446382330b46222444a88051696285c09f80e9043a124c4e582230f221c0438186210bce2d6c2ae86f510f6368410b85630f4908ce1198493139508ce1a180ad079200240bb8049023e261419482b7135a2654463863f0c761dc44e883a3149608cc4ad838b13e2251a119c0090352280c52e41a58ee227420c6c343015a0f243888049023e26141f78177065226b44ca80e1142e3a844fb888f0b4618e42718bbb0466094c0c682df05b608d411e829b003e272c1cf8181019618ec0d285691a25094e07080ad00120094024811f130a0fbc0bb8329135a2654238838b12b630843808b5b1606366c4e585e50c42094c4e8423389c60d0c05683c90e2205dc4d6899507fe0e7c1d0862d0ad21602012c049023e26141f78177065202b401284d707fe1d4c4b8871107920d0c0dc80e11a2e285c11a87fb13ee2044447839f18c2168a0dcc343015a0f2438883ff00920fbc0cd8079032a05540dc8b710742028c31c881505fa27dc16b821d027d06a61a183c90e2200241088ea113662224502881114962aba0cece9d133a065208fc11f11e206a4024823d033906a60048449023e23c4015804913960ddc1c7895b035208d411d828515ba007c31085e1146906a608f88f113960ddc1c7895b015a0024224802b07aa012419684b1135a265446381a907fe27142b0824906662b14486880913de284411941a9823e23c4024832d0352158603882928353047c47889cb06ee0e3c4ad8341015a12c4004844900561c8c1ea8a0b08da094c18b82610ece06a41af87fb140a151c2b041a99396231c4ca80ad023e23c41bb838f12b6282c13083d5009226b407081a9101227bc5088233121a29c41998c87037e028a0d4c0e1015a002408f88f113960924505826106820f5456283750352102406685611b1600b464680a5014606d4644456184922b14204800906820dd40d480ad07aa047c478844904e6012415b89ad118e27dc4118c89038a29c40da8457040202944f6437780920cb42b080ad0012112408f88f100560f542588049043a08d411d801f0c1e256c1a08d8b0ff62814038829704920dda307c111168d12c608f88f1001202b42588971009226b44ca88c70ac21c041c7895b016a1696310847c8ac3047c47880490aab0cb46ea452d860609c2258c0ad12e2047c4788449009226b44ca88c7043a08d411d823d003e272c004802b027e1fec4fb8a051046223c38081650c42256c2368263042612561a889aa82cb1c0c6818700823f11240248129023e12544e58165046a08ec00f852d001212c4381870116b6188420a4165823e04a42248049065a15541f4852d1b4205922aac5550252002424a89cb09621c0c3808b5b0c421fd22aac129023e01240048495139615841f485548ac31124094811f00920cb40048495139636840b2852d0aab12c4381870116b6188429184a90016296a296c049113214b400f44b192b602b41ea80091d26080e45e870282cb012403e80fb17760b54319821719d6066472181650405125608f84938db2012411e84970bfe1b342ec8d9b0a71047e024811f141611f643289ca823f243407380ad07b632ec094827300920adc4d688c7023e256c6108dd113f62d6c205840913ee148c41185cf08ae03fc4f680ab17b1047e0248263092625c43c58495096211f411d801f023e35fc4e044b18c1e35fc33a4495825230842ed8b5a88fb098c0048129009203fc23e805905260cac18e870316922d6a23ec90d01ce02b41ed8cbb179604cc35687bd13de2844396863912ae11f2249c263121a039c65d812900922bdc57d8c2106122d6c507841504a6007a23ec95f1395100e16282ba8573117470a42538936097449641e38692240a09cc62100e21dc419b829710e609844df8a310145017e0fa867a8093250c056800907be017c4ad825300922744015870b071a04e40f189cb08062be4202889508ba21244028b2f13a625c45c180e11be9078e4a1805f12b6094c02489d1001200ac09c838d057210ac1bf81e31252098c4a982c31ced078e129805f12b60024024802b071a250c4e88139057210ac1bf81e3092611f219fc33f0cf511f60ce8d9d08f90ae64a1805f04a601244ad89d1001200ac09c838d092a0ae441f88c51b3a007a24ac94300be094c024895b13a200240158139071a124c49480711505124e6c7805f12b60064007894304a6) (ReplayFast.packedGroup 6 0x12721e2c38d0a010eb63738548870f10dc4d1437d8dd2279a1bbc6e914b900361c5800c86d70f4474f432b812e0daa015c77700550c762d7877c840316bc10042db8b5e16a216bc5af0b4d0b4e2d785aa803f171400f42cd8b92007a14fc5c7003d0a6e2e1801e8513173400f41f783ee007a0fdc1fb003d07860f0801e83cb079400f41e783ce007a142c593003d07e60fc801e84a7170400f424d8a2e007a119c515003d086e2cd801e842f167400f42138b2e007a0ffc595003d07ce2cc801e83e3142400f41ed8ede007a0dcc1ed003d06ce0f8801e834b1dec00f418d8eea007a0c0c76b003d05be3b9801e82b707cc00f412d8ef2007a08ec4ab148900ae3b487750055001e00389230012047455b89b0823b040c45f403d8daa2b1a003c103007a001a005c01d0036004c40e4007800e007c004811d12aa04b44bf815b12d6100400583c1120e35e44758be115c626a2005c103103e28145628b6f17c20924005415b800e04b401581030d22056c34887690d4d056e21d89da825b04b44b5815b11d6001c00f81030d0239444de415b87ce1ddc19b8418825b04744aa8007003e040c27b8681066e26f45208e5104921cfc475411d820604040818263000e007c4d8800900561c5c3818a9b0abe26a43b48a1f04262fc2003c0071841002e07f85db1351001e0d98103001601c408e83870ef20e440fc800712aa29b40a9816f127a03fc070896b078a1f4a005c8eb0aba26a436b845f0952148c56f8a4d136e0414069800b103904764bf81b302061b5c09686c308ba387c29a8955120e03841a0811d07a62d02096c5af02721ebc36b8a35103a1d140818cdf025904e636487190e361b02096c9090dae01c42f88dbf0e7a18c4422852511ea35dc1fb82cd0b11048e22f84a90731040e004810313e226c2081cd8f0206248a08fc3370e7d040e081827f11d504762068e7e820700240818d79003d040e2d98b5c81c722645238a5a811703ec3648c9f093e14e2015c0090056022c07188f9024630845808a0b11e5038e73c801e81170024015801f11ca39444c6404997fe2aec47c401f803e093404587e5009102ee24b8992815b006400880fc8117007c59640598c4a2fea012c32b063a028a00fc08b023e261408189cb0012007c1c881390e01007e056805912e202ec10e8049027e20044fe8009046a08ec00f81031396022c08f89850ee200944868329025a038c30d815b0d321a8438280a30cee142c5ad811d042e1bc474d412d9d1e23fc43940bb8206272c045811f130a1dc402c8971004a24340248329017604b41c888f100122efc3fd886b00de1464439869f052618842e88608825b02ec04a8097144902ee04580490176040c4e5811f130a01644b88025121a0ca43a680e38092193432f82170e421dc44df87c10ba2188436f863911e22efc40089fd0bda1c142468b5b151e37841be40bb8206272c045811f130a0124194861b01761b6c37880e307222d6c38240e38092047c4c2808b0ee2038c4df80bb0de22704379895b015a0094486805912e20f3c1948479038a37544788b5b0259038e045811f130a012419487711d1d02ee045811f130a1dc402c80490652056c34c86a10cee02ec071850b042d040e045811f130a1dc402c8049065208f432c8c2707d6056c34c8e1709ca19dc10b80e3017702ec06082d917160a4a071c721053d022e024847d13a2009448680ad00b225c4139808b12b61ba41a483cf0465022e4e8811f130a1f9c310810080b3012408f898506520f8c02c878b046a0a9c1a9821b05ae274437280490e0218845334059823e261402483e3004a038c02c8421069a0e2c081818103fe028c4da86bf011506060d881af15e5040e08f898500920f8c1c58329084211cc1a68787017a06940248b210aae272a02cc0e3023e261402483e30652016420c8a2708c60a94081812b8a36184a081c11f130a0e4400480490e0218844e5807116410166071895b015a009448683e111e2039c1a081c5184220ec5ad85230256173c25480ff03622f2c0ff80591c49038e08f898500920f8c012890d0652038c20c8c2908ee27441ff84210206265a071c0ad004a24341f08009023e261402483e30652038c642847111e20e2c073895b13f630841a087fb16b620ec50285230256117c2e784a901fe29244b4837506aa09241d986c7073104ae2d28048820b117c2548d5c81c700944868049023e261419483ff08c2109c210899713a2256c081854701c5040e4ad80ad07c2002447880e713f6201428c82dc81c70d040568025121a0f84004811f130a01240358b83164203fc4e58373140a0e8a012c11f130a00944b880e3009222641f789e500f6059c0c48789003d038e0248899130a0fbc6cd8a8b19d6007a012c25313a2047c4c2804907de063409580ad065211dc4f2867f004a222434c86390b4500960c6825313a2047c4c2804907de0ca4095847713ca0a2405683c913d2256c37181df038a0d24388802511e205dc4ca88c7140a204408181b90536060414289c116b6169c0828a3b0ac61c841ba80e901c6162c12887c6850b1bc42cf8682837321ac5028049023e261419483ef031a04ac23b89e50372272c12989d10cfe0a244f4895b141a1b8c05683490e22184c18386210ba20924142887b0c160dd46d082d70a86))) (q (q (ReplayFast.packedGroup 6 0x1aa2087c0710d0e0cb43e8878b1baa0a4c13085c50cbe388408784990ea6206454d89c8821f1c9c425899f115603c40878a77014611140a085bf1335171603885c5063a08cc25d85cb0d35171613080710d323a3c2e580a309722a540878484867b21944eb8621067a2774015865d1c750cf600481370a922a9c4e4412b865a04aa034c00900d212643a984b9153612a44e4412b84ba162424d8071024623e42ae89c880931aa4320894b0c7e18ec31c83e100120cf43fd89f7140a208c44787010e06188409588f900920bbe2ae85c482570f845f2832d134a235c038892112c604ac4bc8bd3000e14540d2898c82570cb44908963068203c40048527021e1b7c1c8898d0256052c07f837516de0bbc2058d01014a14d430a80a282570cb40e2832b08a6028c1ff82a502551b7e37386e8867b0f84004813f06ba0d944bc834101ce258c47c8701071e043c310833c8d530f8402e8a0b0c4e24c4354835d06ca0d0407080e712c623e403886f68d530f8402e86271262282c004880113ee27f4447872d0e661c0c354857d0a9217cc11989c9091a1b7c25e476b8df2274c60e89f8866b0e7419a8163159d1d4e11984bc8e5722bc08c832b15691ba60a9832b01451b9e1308b248dcb063439c403184c61bba017c031005e0d9236fc0710aba23e236dcd431ae613d4187840908a1080e1de800904051b56403811111a11afe0d980a28d6316f472646a783fe0a720c8c339032118b61e689f4801b274c0fd800c8b6b10fc10b8760879f10041a48711103e20844088a11073e0f3c3978add0c5a138c31084ca879f0f3c5f241798dc60d2438883c308021c0400087030b82202450288950f62207c397839f0742114c27185690c5a16d40bc85808d0707cc2a7468187b61f8a33ec6dd17d119d64d7869c8cc3079c0fd80a28cb30a1414d44c5898a33c232ac40d117919261178bb28c8b08cc25d461f849a0b3230dc3e502b611da30bc9db0d3d184e6c5880113ee27f44478b790be5183e1f0857d1365182e4188e2d0f65175e271862b0995067639381690339131e3a285c6841f0b1425585d715de192439286370fa2131c1078a688c13146c34d45fb84e617842f489d68be3053408a85ac8bdb08cc24945c78b8e3082249c1a503f6079c24945c78b8e179613985e19b1e17222e6c6d90bae31d22e4c2c50db2125c2ee87e51c622bbc43a84b48b8f363c2ae855f0b8a1f9c3138549138517164e485498a46117c25485490a9d0a76236829c8a57117c291852a816b280427a4007800e02d20b2c00702c9170e0038c2e8b83001c67a4001800e00021a3c007068d16f60038c5e8b67001c67b45af800e359a2d5c00716110afe00382be808f001c02345a9800e27b22d3c0070f9916960038d5e8b3b001c322459b800e30022ccc0071895076e00381da8b2f001c5d6424b800e092a2cac0071ae9112e003844a80c3001c0304593800e3452209c0070825162e0038cc08997001c2654581800e16022b8c0071025158600388388a13001c3c944f9800e1e9a049c007012513de003883489eb001c3c744c58caa1b1c36a8ccd0989131e00780190485131632a84c50e361c6436386d50036007453485f8898b1c6c38c86c70daa131400d801d002612142ff44c58d8e1b5433085fa897f05dc07e44b5803a39a21e2c3c515911066109801e820711d423d842b10cd02462b78570811f079c051408d849a07ec1664063895212d2005c2330969001e004800713522a6c0054007800e1b34081849b0bde173a003c0630016131c26284bf0122023c0468c210ab6157c73d88eb0932001c491810308be048c1e5825d1039001e263808d0122023c25f84c5001630842ad8e7b000e26c431381030dfa1f9c18b89bc82e3126436185270a4a122453d84ab1211018e0b888eb0016131c26284bf0122023c04687030ab639ec291810300c505c66bc800a80c7048c37e84a90b9e0c0c25c81170fd9001e00389b9001613dc27c86d902060b1424b85f90c72018c4de870b1bf6226c508872b1ca215f44758d7d120d018e24b81030bba0b1400584c7098a12fc048808f011a1c0c2ad855f1cf623ac09186fd1032018c2de400b80160694005817103da26f20b8c97f0fce001c36e8cd5113e1eb444d8a111142201452589b909ee13d408183d50c0618e420189b11bd6189c48985eb127a248c358834106860d94196895512d60384131878b0fa214cc59e8a0f103a29ec09181711352233407f854a8017001c4dc800b1362145c2848103046615244d4858b1246158430886a1137a18e43858cd5113628442d1872d0c061c0c4b583bb12fe157420c88ea8ac3001c19b832d0a1a158449e458b8466040c00389b90c4e08ac3f389bd042e184441e89a7135e18e4286805c8ac3142400389b913b6085c4de8af9166a33522a4c233050a12a437a8a7b0969151e0fc814c8017145c36c849715de151c0058a6f1c61151e2b785308a13131c26284bf0122023c04686dd0dc214244de454383e20a6a295c4a90a9d031614f80c50535022636081390111145e119829a8a2b08cc350450983e639ea280c4bb0972139400944d78952148c30b8a7b0a6d12c609c873c893b0a6c14481b503f6124e05189a708fb146c34f446183f20a22155c3df05550bb638a82ec857b09cc15e43eb89a2) (ReplayFast.packedGroup 6 0xd2c70c4135900a27ea092cde9126902662c1801e811f034c420407b88e611d417a89e4801b0de403d84a11296026404781910019023e131832a80f70de44a58099089201ec4a4802b0dae12840a48a91071604d446f8479024a394404781b1157901ee1bc894b00f6128404c84491522052446f86391ca2141e0d2851489430024250444f8a46113a250c9170e02141c30f407b86f2252c250807b126a168c44a8805027e08742f085071865178604c844902922a441c588df0522394412f824680f7252c04c844900f6251451b850702922a441c588df1ca2157412389410df23842283c5e1122d003604c8149001a394446f407b8132189c310807a89430de43f3894a87ef04b4555407b80f6245a1bcc3f70132178c64e84a10ee210b400484490a0e25142f287c115ae363c381891702922a441c58b0313c60de22f2c6c707d5141e04c8a0b104a1b1c28385e9122d178e3b8871f14e5128604c8771085a002435b86d90f8227c44a243fd8cc20f5a1fbc0990ee21bcc21680090e421d840ff859f070f2a6c4a0437f80561312179c6d9092e27843d78aef132614941f58c9c81530d0c44488951022209c402819f19ba02a454484f481330bcc4a285e501310bce2f4809885d300ac4dd40998132308211fc72309dd08de0f6861083ef08cc34d40b785e60ba422840998132237c05b89450aba25042af81a79416152205bc09911be1a8451b894b0db202dc48b81a70bb208dc5c385250b99069e0d3802b1a8d069e04c88df122e02dc4a586f3086e069c2678723069a07dc0f68df9070e18d40b388b283ef026422d41a78bc608fc69184a111fa17f4652896d07fa2ffc0f681a6813302644a285df122d026648b838f016e282c22e8263143a026205bc9170ce6237c05b894903ee177c4a241f7926a1c4449b80df0a7a0e3c1a18b37001201c40fb88b71296101c1d18a4b15521d240b587530cd60b0c24c8619108107de00480710e0218840fb8339124102de48b867311be037c5f0813911be037c29e838f016e00ac55583f701ee0dfc0dc85850be102de36b8a35071e060455583f701ee35dc1bf81b90da205d40a980b70d891a862ae8b03128119ce73c8673128a1a1e5818ddc8ce7002438087030c4215742a489408c9f09a424d81228c8b063428b461f8c4e2512277c1ed0f81116e73c88de889f12a42e78a3d037e0b6a215c24f021d0e0e3278b1a8703046469686f90a4635542a980bf17362cec395830103821fb21bfc1b9053d0de60d2867f0cc2091c4df875b0c3d091e0d2866108f106464e9845b0321049636886c30a4e148c0928382811f04b4123808f08f1091e0fd812d08f106c64db8e710a6900662278904801f0e2c1bf8479024a06c40078019048e28b2195c38b0856274c1ce8bee85a30cb40d2800d05a21a82147c625125907de131845d071e1b144e686cf06fe19cc551416b80e219120b0c06b03ee054206fc7ef01be1bcc0a48983071e0cac4e18161091a0e0400c834f04b605ac277896f06f21744310828f043a2e521bcc381069e096c06f838f0de606f41bc438182c2037c379838f070212540b58a69052912e60788a76896f0adc123438184c60cac50589c282c3037c1c783810d8a058425b82c304c50e0603880df0d9e141c16184b88657037c379813d80e21b541618a3281bf037c2ef89c281bf05244c189c9071e04f403880e101be25bc662883b038a18846e5884c827b01c450586f681bf037c08a838f0dd204f4426838f14161fdc4e140df871e2d1c57a89c90dba037c3748ab9086a028c035832b02a1037e1c78af501be053c0a6806b0d0d037e3b78149071e053c0a6806b01be080469e83808edf0e3c57a866301ee33fc46080a31a7a21f21c0c87d0dd23a220b5c06500d60e0443e40df86a22bd40b580a301be10d4361838282d705ac57a80a287030d3c362414980e20e043f782c302922ac4513838f152a372c4ec839d16611db60fc815282930444078838f157a289c0a446e981e203e443e46df80e20542354c2871201018e26881f109220a2414d80631a9d1a260fb868783ca028a2efc0710fde39dc16186d48913149c24445c5856e0fda2dcc315061a13d22dbc2e50b51097624d825d024514b607f810e89cf27dc41187fb140a2dbc562810708a2114c17284d5815e16a2222cb43034a056c1ebc23305110cf61198696865f238c46d84d519f1035606b80d4816302c42dc42ef8d3201c4598852c85bf1ddc26240b1816216da15cc1a503f211e2095c02b162100361c58337001a0694239400d834a003202ec64100b901ee1c58263057100d639483c907c22f344bc891507c6226401a84d309ba28fc425807d0c9a0f5a01ac3e3065e01ec34480351c421c9c0b48a7d00f201f44cf8ace806b226403f819702ce058c4258041172e00d416f82a509ce0324051407b87c630f403d81af13ca06240b482a50bbe388202ec22f00b9043e0048bc280d308cc0dc828880931ca4024806913190126222894b00921aa410e822b12620ca441d86210e9a23e45ff82ef1841012600488d5088a252c004804880d300244ee84451296043c57280498bf61c0438189310c420124034812b1095043e4ee86a9045624c410e844913ba00244d288d710760cf431088f900e21a1c4b18007021e25e2222c22f0c82)) (q (ReplayFast.packedGroup 6 0x14264e485d513ad09f61ec8d8904f9122e24d848a84fb170c38786b10b29000e001827c847b08f400644cd9ac20c541ec8d890b4a14245f285bd099a1582023c3d908a6115c20580468bc708cc0f6829a8bc31a2416645d99d4e164e2d3857b1ce515a608c86b50d7a0e343eb84550e5601b44e9408984661964044450f8dae355c37881f3030228f4256829a86630cc400643e387c60032276c57d1aa511d64d78244864715f40e98a5285f70e4423a8a27085e0c8c23942af8c6a0abc17d83a487e30fc4006447588ea11ec218839c89cf2efc5af409b81ce026a22dcdbf0e321c6c42243838c8218b21bcc0df1a5a249a0e5c1cb03b213e2063c68508da0c5c34c89a7018d0cd60f086be810b021401581391b7e0fcc19a858519d90cd619a818f07ad0cd61f986d7066a2b545f08982866b03dc16bce7911c9021636b808500562aac38c82ad8e360d8a0e1ca9b138504964f18702811f39444794085810a1b5c2878983179e35fc4724085810a2f3c36b850f00f7278c610405b8c7217d2006c00d00f625041bc808e801b01ec4a0808f0776016c49b800d12662d0c042c6d705ad01ee1c1808f077601ec55586d70e321c6c042407b811e37a449a807b0d6e1c9c39280858a1e327203dc08f0776116c006805b126e02146f489350706148c09284e71caa0ab41d883b30d6a01ec0b18a49072e154c19a84770c36279416d82ff0385139e047845b00b624dc04288df1bd224d41c18427132e252c0f78e51079f09341444125811e016c49b86cb079e1f14092445b91fa023c22d83c71269116e47e845b011e1b5c1f0894888b723f41c1808f07760f843d58948855b148c1e7808f07763954276850f193a1c9469d83b1055a21021e7c6bd06a60d54276884087070e0c02d89370eee25241e788fd010a116a1e7c3e1011d0e6e10a83b08707016c0d2893686ef098439f430f8692105c38a83a119960dda179c523020a161422042d7825a12c2106c57303760b5a047c08f1296003449986e3184208344a2870105e6156c2af8941061e237a106cc21011e252c1c189251606278402089410d9a149c420855b041a0f3c496438393c21b34575408f8736252441d86d70e8a016c49b800d1266139c1c189450c4e245c2a78b431282148c220825d0b0a26dc04785ce8a9f1ddc0be4383892e1bec43a838289cf016c49b862105be2512220c45f089d0e6e3f3839b128a0034499834100b624dc03a8625122e09fc54888df088239e428344418736251424b86d915de195c43a8c9c80eb0b142ee82bb043a18e403a43cf8586125c005439b8e16003449983410dc60e8c525839b1282148c3f386210c4e245c2e7825d0bde1e021cdc00d12662d0c3f382f380b624dc3108203834a05f6119849c80b7003449986e304062524179894518420e6c02d894b081a1c2c1a0883b074618845028a4b02fa2dbc5f48541128105f6291845f17e9016e0be8c2100b603444a0855d11be07b403443c185121d5400f417d98420bcc4a2800d12661b8c6bc855b11be2504187883a81a308cc068405b80b6003449982f3128a080c4a488fd0dc605f409b88df11f6252c380830f8de2188431384a907960c5c48b8a95121221020bec05b001a24cc17989450dc604d64f8854881a307b40f9829a80b7034449a805b0d6e1b2439287271c51016e4a0800d12660bcc4a288fd0dc604d440f882714961c0c3808a9b0aba188431388df122e05f400689330406252411983db0dc6016c4a58be905ba160c1928689003d016e11981ed00b61a241eb417d801a24cc1ff840d09de252a09ac8fd001a24cc179894504062524371830f0afa04d41ff840d129607b44f887c0826b00344998203129215f411983db0dc6114c0e2817d07ae007c0f6858312962fa409a88a0861f2504101894907b622b4006893305e625143718b430782114422980af038e0f3c172830f09ce2b146c5880915ca38121e7cab70b510f06006893305e6251410189490dc60ffc206894b156e07b448b87c1057a0b0c0b588de85e70bcc34388de8737080c5914387881236ba1bec40b06e5080e01580d1126a26ec47e800d1266080c4a5837d194a32dc2f48d190fd10df606889350e3a36fa101c7451c76034449a871d194a17a448b8a0b15b503461cd8b3701a222b449c800d12660f04000894908020d24371881f140a0dc41248a4b102211241be894b0e2e1da418b829d040632dc0ff8b4f070d0df61a4837d05da0da4317820b10dd080e00689330e2e1da44e78317128a110456e40d1801a24cc200820280031b8c2008349103e28141b988211422204438883c300020e84396872f034603441e7856909c6164a1e0c00d126610041e08949127222b400382039076080c3108d8f11be251413f89168783003449984010a9e0f0447e83bd08a6075c46f8ae30bb1153e09c818d001a24cc2008aab07760d2e22981c507ad05d60c087171b7d02160428391122e03dc00689330dc614cc24b8ab7128902162f1852303d603dc0a6811302a614cc2f08ad50932124425786b50fe2153c042834b02e9178e0f580f7029a054c0068c950bc303dc2998193093212446b445d9928200345a18932894317641a986d2888b0b142ff43e58d7a35221bcc949001a24cc1f0850d088a23f21a5c3e503350cae28d83068323) (q (ReplayFast.packedGroup 6 0x97622f825c8eb31dec3ac406b80d6054a042c3dd010a09523bdc13d06ce00246a68a9b0c4211544e447598012275c381855b139209fc22a413d8eb223e473c813c8eb304f42fd893112c61b9e00485df9536037a09ec66d12c617ec49880df0a7a177c09e82c302d504f622e813c8bbf275c33685df0bf624c44b18009071e1c043108b9300e208cc49083d705361b9c4d045df8bbe19b633688f88bbf27742fd893112c60e3c2ef89d7009209540dc80f71889177e2fd89310bbe258a09ec0df0a7a04f213ec7591d4e0c4413e415b82b609523bcc621062d13a6143822b09d104b60968dbe8eeb1d3c38587490cfa15942eb41db83b6166c27a4181830236fa279ca8d025613ca3b9c5230b9d0976038825d079627623b7c48b063116d637985b4863f0694108405f863e0d3402f4601847218020d5c1ab0b211d661ec882c8cdb19b4610466784661b6424b8b6310ea2c0c5778e210586195c333466d8aba2724581855f0aba272433685488d47102c20483410b521a8c225459b87b2263a1bec10706f909f62cd827c8ea3147466742d98cb215a415482d88e5707fc66744cf914622c445c814911510bf600e801b0026133c44142f985fa0be416a44758e321caa15bc19d0ea1003623a800c855f0adc15742d185a200322aac5550019003e15b800e8c17182c00646758cea00323abc8e900191d46733800c825704ac006417382e600323a1c7d900190096012800c8207040c00644b5856e12d239fcc41001916262c4800c8e571f8400646fb8fa2003237bcd870019005e00b800c8dd333ac00645138a260032306c2b70c1916fe2df800c8dcb218c00642bd856e0af236aca6300191b2e72b800c8d8b297c00646c19c56003235fca3f0019143615b850c86670ccc00646b191320032350ca0f00191a1e5a6800c848b09140064685987a003233ccc59001919ce701800c8cd31ffc006466590ce003232fcaa500190c7e18f800c8cbb2fdc0064635856e18d232cc9af0019194e5f3800c81bb0374006436d856e0db203cc07900190b1e163800c85970b2c00642c185820032190c3210019021e15b808685530aa400646518ca60032326c651001918be15b866880fb01f400642a7854e00321fac3f500190ca6194800c84870adc12142b1856e0ac216cc2d9001901fe03f800c8c5b199400642b3856e0aca30fc9eb00190fee15b83fa8ad31934006451d8cbe003228cc65d001908ee11d800c846b08d4006424184820032196c32d00190fbe1f7800c87d30fa400642a5854a0032252c5231aae28d44db8484835b06b425243998732157c47080090a32246413f89f112b914666c783998ab62564291855f11c212a422f85cf0796045c54a888109160e643f6826702450e662af88e10ab6256422f83cb0916157c470855b12b2148c2e7811708be12a425d831907320c0c28c80a285ab0b54006445588be0f2c254807104ba2a544ec438181be249c29181190ad235541c08dd908a908a64a780df123900d63948035150d038e071800c843f0d04114821f06b908a61a0835d13f608a428e40bb8db21b3454c80ba8c031804006461b93862754571890e8637024c18d45a3872e11e2287c9d5138602260c686d70a460222140c50f138504be09782808a3b06443dc44ff8952117c1cc86fd049219ac697446b88d6239427f82df11e513fe27f85e911b913fe23588e5000a0dfc479800915361c0447784738c421f7a235c00908d61c0400588f90e2e1da423988f30c421a443428ad9139911ce0058e1311f111ae00588f911ba1c0431386250eb223ca1e1c9d308e5059600588e4800b06340b288f90016239400283e711c62a9400684c511e608bc1e188dd170a1fec40089fd04660a24330846b0bda174453f879d1742123431c851d0d3a19e436084938dae2d921e1c18d02ca23e400588e5154a003426288f3045e00141f388e300120fe43fd8801149627f400588e5066e1c5411985070d3e18e4335879d0926040416685a311c100160c680050cb6328455541658e2e063465985e303fe028432d83c080030d2420083c30e22000422984ff015e05941cf819f0c230b8c2d441658dc62054408880b111205922fecc2b001917d60f681f305391796325865b1089020619c824d0d35002e51b85e511e6020424b800b0db2355a2f2c5570101002e16189e30015178628c806d0979175611985e087831b5c582427781f603cc42b4075849e189c03a85d5168608cc13b898709262d0c13cc1a507ad09de31385d50782275c13c82770bfa17d409c85e48bfb1b5c2f2c5e513a917d603a86270baa0f044eb8b4306ce393c13c8277068223242f2800d13aa197437245e586820f546ac835c87830924127892d0d8e01d458f855b046607b430887c110620f022eac24f0b4b09cc2e44075849e09242f2850900ea175445f89c68a13189c47989c30b86117c09183b5163a176c24d851b10ae045c0338a9f014501d612782490c4e169428480750be31f94006407586820f7c03a45e58492093c31385a50b8d170e31384a91385168e2c184170ea111860dc8756804715dc011421184661182030c3410c1d008e4fb888f0ff6204450283410e16105c1e482110b46008c2bd8060847308e400645bd803a004c00d8486827f1d0c09f45a5939e270c25483170769) (ReplayFast.packedGroup 6 0x275454d8048810b001c70683d5000e2664465853d0dba08cc0c68973010a037412a81b9003e160c13a85c711e509d612a8e5b0e16198c6be85370c3219ac255874714f6226c2b18a110b6506e60dc8a370aba23ca06ec273182e0f5438586dd0b3a2254450860d0e5a30d45f284e309ee1fe4193858313ee007c41181c51b550216119800707aa1c2c4cc88cb0dba021412a859d112a22842e3872d186a2f9400587750bae0ffc3a38583003e1a241358321054a0caa042c0850d62396c06e82770ce6215a0c6c233000e266446583bf0b8e002c05482550b320ccc0dc80f7179e2ef400f8639167a323c0c684190cb21824051418d96d612ac2d681bb0c6e0654163819281530efc20383d50e161b742ce80a90319095e03f8d4084230d346f3418f831e06ce31285a4831f010c003862712ba393c5a1804913aa266436e844906960d0413a88c9112a063645087751869010e00386270c4a010c0c78075081a06cc22f818d0a46173c295854901fe160c1b78a41101625cc44e867d13aa1b5c17988f5094906360038625058a010c0c781b308be09cc254818c8367189c31289c3058a22fc15d85f1138e18e459340438c4e189402189c3058a125c15d86d915de195c43a8b16808718940d9845d0dae148c024864f089e105429a8b65008613620d9c6250c4e06cc4ea85230efe193c2a488f3082a04dc42b8e5b04a906ce31282730a4612a43bf8e36831f189c312827312b2257422f84a9058a063642e8aea81f30104121403981f20e343f981530cf600e429d417587aa19520aec38b0ed5051638586dd19a20d0c52583a282870a6c0f88362820f1b644f08b03020e1b34293875710f904ee2ae8973160625ba07ec217087e1d8a06cc24d03660a22056c47f0a3609ac044c2b3060d012605e818d042202240c68605098a1c6c05e8175000e1b7400283f707ce1f1412a85250dae197c26e8aad136e06c411983d7015a03f414d81e703f6119c22c85ed01ae0bac048825702ba153c2738c17100227f438280490aba270a05ec0d90c0a0634268845b0a32149436b84c5017a001451a8aad136e13641eb80e1028a050c0e281e50aa2295c4958063107502f60ba800701b218140c680bd098a04ec4ae8a0b0a9228dc2ae895882771c6c55583bb0caa28da06cc6050e36063455583bb09a2116c28c85250dae02f426282f5130e253c117834106ba20044fe80490c4e247411983d708fa0a6c5568689042603641ca8a24817b02240c68605098a05d400382f50dba1c6c26e84d1027604a436b852508b62aac5b28aad136e14641dd823307ae277c14d81c5031e160c10985730b8a02b40fe84b7012e02f415883b907fe1224229881f14962f5434f4489930e260c2ae8ad30cce098c149447d8c4211f209dc605000a19142b78d770c0a19142b78005031a1c6c11982890d121b5c51a8489155a26dc219813b028a352c26c457584661a7a14bc23302d601c434f85cb052d0bd617a818d07ad0bd60c686050e362aac41885750d1206e419082f50b8a0634302871b0cda0ee42b985168cdb1af436889b7133d15d60c686050e3619b40d781b5053615d434a86bb0e7119b606181fd031e1612333c98719de2472302c18d0bca04e46df46018d12288a2a7c18d098a153c2fdc6210c4a24aa2fbc1f9184505d638b81750301176e00e801300360bf4667848702d505d632d8175031a145c0ff884482eb192c0ba4537890a35f2280c35506a60a7424286d10d7a03dc29b44cd873228da1c1c00d004b009411d82d486ff0fa4152800c8697261c1ea89d4868f08ec365429d8d7a1b4454c411d8246249a083c49710ea1802034c9a70571018e310806908ba018c4978107000e07b445d891b0706225440283f8820f018c49783d91bd6031e44a8805045e0aac1b2848d01c214ca031c069046618840c6811d018e1d1436b81390a92018c14d8927108a15bc5b28605136e28dc242855d146a2372034c6211232041c034818d07a20dac4fb88230695031e0c6800710b2031c1bf829c820f0ffc2068401000e08fc48d4069925e246431088a9123e041c6b08069061208dc1a38006820f0f6432086e3103e20845028a110e5a1c0438186ad06e20dcc124810680d324bc1ec86e308a635840e2830900d2222452587010c4208cc11b8007013219f211bc233046d01a61ec84531d4e2374454891f15f2133400381c703da01a412a410781fe1884454891f0bb6249c2a081070aba140441089ef0c9114061198ea71ac213341848889149619f411b800689630f6c4048a051422207c75384530d02071c2664489831a1b5c2588da91b7d0fbe353800686ff196c395425d80e21bd422f84a904ba14a428042f98372095209ec6b906310196032848681c715f467440858d620fa40718a5b091203ec03e86e90a660cd402282f880b70fbc12a4007800e19b2024c6d700b61ce201ac3d10109001e00385fb1261001e3ac80070cce275a003c759027a0dfc4ee85f7009209540dc80350012269446b8071034a1d4c4c6848d0e021884003897901ee1a1411786410c251dee36c849715da29522fbc37f13ba1d643bd81b903ca1a2412a89db0092275c03882330ea6145434f85f706060a4a3bdc75907ad0dfe3ac8b9306fe275c09e83671a9a1884119829b051206d434489db08f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2f941a285d70c8e1d1c0138583180e04ca055c007039a022c208800d098e15b438581770252002422482e70b52029405380ab01862254450874f17ca30d431c84e30bae132c34d87470c520a8c2c1809f03fa007a061c0e7100a1e7c3ea8b4b026606140bf810d0af22a4a045c00d0012114c41382dc806b157401a81070aba030c04540358aba00d4061c015138e148c5058206806b00d4061862d0c9a0bf2061c55d011703444e1403583fe178a012c0350a321d0c2898024806b146400583c1000d009612a8e790302001c2b686a9027628da006c00d07a600d412a400d87a609541ea83d1077611240e786b1001a1e54280808b01861b14358816702c62214051807d054a0092061c6b10f2a194a045c08b001a11240e783d304aa0f541e883bb0a021ac43ca819d0ca61b14679816300fe0dfc051408b8892073c1e98255001a14041ea83d10d620eec26984dd05521b0435f8163110a01f41c1400d87a20f4c12a8449039e1ac41ea83bb03ae087c442807d0332003435881d7043e221404583ab074e0682006c3d304aa0f4422481cf0d620f541dd81d7043e2214374800d018601f411282d4801b1ac40eb821f110a01f40cc86e9035e390c05182a5068e0032045c6b7011508961ea83d304aa0f4422481cf0d62075c1dd821f110a08ec1208225058e37f2112c3bb07a6095422481cf07aa0f4435881d7043e221403e8e430a461ba40cc81af044a14e4022849f05b2004a112c6b103ae0eec10f888500fa06643748e430d7a1adc30586870c3e068210fc355056d075e07d80f31109068636a873f1d01000e15884490006075c0d083d509e600d441489d483432b74001846d044a08ac4658999062e0d9c139844907260d0403a827b1d4623cc0d0835f01c2087c502881f08a22f841ff89c316ee135a10fc34106ce09cc224839303421b8c5a1821e83431b8c3fd89f7140a208c1ba845701fe0682112c3410dc60d7456e87fb0c4e01d4502837517c203fc4e185c31499075e414823e80070d043718367139e09242f88311044a3a141e8893f0ff620044fb81d703b228143cc882319fa1b6c5f087a30f6e000a087c1f11bd9013636c8e308097012c026810f1161042e5a1810b1a710bae200837085cb1b7466141cb96fa0dc417281ca85d320245028a11103e35ec2ec42379bc616e210ac3e904a9081e23684a90d0507b607f80e115fd06860e281d31c12053209ac23305b9033631e86430e16207c4108a4b13de284433e859b0e5e159427b40b58e161b742068703005a225445086030e5e1d2433e84e30eea18ac2b280b50b6212c42c040b58e161b74206874906822b141c38607106500b62068827100a203c5ba845313f6362c5b78ac5015e033401681a105ca081c05a40fd83da001a05bc6d910ea125c1198b6315de16f41f586cd13c100be00487110686334a00ac0091af20054610855d026900561ea80091cf230842ae80150c72190431f863b04661c043138621005e225445080b701fa0cb4003870b05ba30d401984110aca2ec205bc549124d00ce11982370d36343c003402f80121c043108e791842157400a802f15ca08cc31d863f0c8218e41ea8129104e20145a58bd706ca255c27b813104aa158c22b83090d3612ac10a82fc805f27c417540159cf2282c1ea8c210aba0054384870b0e22001c2fa84ef12de0ffc21b88bd12b100565058c210aba0bac1ea80090e5a1c0444a8627104e20141748b4b17ae00bc07e8871000e00cc05b867109920052019c3d50e5a2254402802f16962f5c4478a750f3e209c4448a4b1126282c00487490e8e103c00a856b006603a207ec7290ef207b411b832d13b603f415e42eb8a92230a017c0090d5e36da00ac3d5104e16ac22983ff100a2d2c5058009005e0d7400a82230f221e94074800705d61c24381855f09dd0bae3d4872c81d30024385887b074500be1ea88270b56115c1848453100a2d2c3cf887110a6282c00486ad0e5a22244478893149629d4381855f046e001c208858b0b1e02ac05387470ce2130c017403390e22d2c00484c109920bac3a4840f0822162c2d584570156029c017c2f3046203a4017803285e70d041a2848f12ea17cc1ac813285d702dc33842e9984215740d38926826b002409a8990858f275449789c70c4e137a0f9c1f3000d0aee19b82ba81ef03dc12a814912ba0acc1a08391066e375410e860f057706942fb40f780e207ac1c880f702a50ace003877105f5053e038814912ba0e4419b811f1baa092410e836d176601043fd814f140a14b213eccb50e7508fe1b388cb13320d0474288c915ba27dc1ff84011c9e1894411888f12e61a4411f827d13a90ac60428adc806b0eec01a802b05d20ef4415419b8336095212bc51b06020ed210ac49104ad070e50d8af106c106e610a8636831b394447b408584e618942e486270c4a02144c3818d040506ce35c86b709fe048c1ff839a831b001c31386dd0386001c313818d13aa1c2c36e86250a7a117c25485c711e614240d988cf04922934450895d01fe203c5e141b3800e148c2e78781031f126c2f7418d8c4e06344ae8b430c4a189c4e1845f0b86001c72888f30a12148c36b844107962a5438d848b1876215a0c6c0070c4e1b743128a9b1ca2270c467846a810b001c31286270dba010c0c781b3010a) (ReplayFast.packedGroup 6 0x32e404a811d01a601ec3bb8a27092612bc256815108ca1a7a08ec77714620b4a069c71b1972025404f8011076a092416f835907ce0eec06b845d06321b3c3eb80d281af0124610855b0732270c4b781c3124d034e00883b50e361b5c1368048812b16843d04073895a124a008c77700221a2c28584ab00e5021e00d816d18a901ce36b82ad0e7100463bb804906b20bac255835b0cb61cd439b868d0022021c1b185850926149424c84bf14d6034c06b8773058e025465c81b500e611e425d8397060a172c1c4408780220d6c34683590e6e1cd432d851b09560bac1f880490eee1ebc513808706c6161451a899b0a4a122c0518cb908f2051c25d85cb023900461ac835b0e6e1cd432d82eb07ce00446dc82d382020124169807b0091004608084ab0b7a0c142e584a70a4a047c29a86d301ae12fc008835686b712ac3bb86d70e721b2438d8e2884db09b424d8c3a823b00243808be1023909b61368e5108d50d663bb835886571dcc195852a86b300fc36b8e610e7a29ec41b434b87160cdc4a3411d817a04721a2c04913150ce60eb83b4866b06840f98a42832f01e40cb4333839e0aa2153c215054e03340b483b685a7148c3b9852b020a06fc2c282d2865706fc169432782d20652033c06701ea054a11dc235047621fa062c29f018a078405143238466028c4ed806f021e12f218ec5690ce90c5e0fb82a8862307dc051430d84660f5c14d81b5004a276c5e38a7a85f703f40eb869682ef05dc2e2420182ee08020fec17703f909560bb83fa810f05dc043408382ee020a0cbc19704a9064e0c98254832b065412a42f587ea09520f0c1e104a907760ee825483bf077c12a407980f2095203ec07d04a903d607a825481f703ec12a4187830e09520f7c1ef04a907a60f4825483d707ac12a42f387da0952175c3f304a903ce079825480ff01fc12a416982d209520b1c16304a906260c4825482cf059c12a42db8e8a0c7216cc74508850b4e3a282da858f1d1416942a38e8a0a8a15ec7450b59001e3b38006856f1d7400342b18ec2001a154c75f000d0a3e3b18006842f085c003416f82de001a140c505000d09de21c8006846f10ec003422d8862001a115c42f000d089621e8006843f167c003421b8a22001a10cc427000d081e216800683ff1d5400341f78cfe001a0edc677000d075e18b800683ab1d6c00341cf886e001a0e6c771000d07263b48006836311b400341af8e42001a0d3c71f000d06863788006833b1bcc00341998e46001a0c0c34f154105fe2308a8c82eb0e341c04173883a392209dc3db064504e60068612826b0d2417541338dda0df2031c62700c504c6385874880bb0f7c02e40858ffa0212090c00d140d043600687c2820f1c9c50440d986721a3a068c6250b8503361a9817281870cdc28340bd851e021205dc3391d1d02ae0068d8a80631174018408b869e086203bc45f0795010e32589fe806b02ec3bd4027866a095200ac015184100960ff8006802b00542af80b6802b112401280151cf202f4610855d020d00960048d79004e09540458973004a112405e89d500860c444958035000e1e3439180c3057900d601a802500860c541848449017a27544cc88cb004e0034004858b0e16166c3fd89f71496223c2d9874f186a159431c87470cd607da01ac02500860c3418a8309089202f44ea89991196009c006800900ee114c0e481db100a00d203bc0430612112405e89d5001a002441380358e0600d409a80068087112405e89d51332232c012800d0012010c6b0882114221c0c01a8007019a1d3a021c449017a275404589731332232c012802704aa0034004807701a2166c3fd89f71496223c0214077889202f44ea8999004a009c0068009103e20845258a1100871c0c380855d006a010c4e180071c9e24ac11985230b661d3c61a870b0156159431c89db00ed034622480bd13aa232c22b81d50b56162c75380070f1a257439180c38b6a03643798a6081170094610855f0aba270c291800d006a001c32a895d01560efc49589db0116143a055c6f90242086c2a940358aba270c2af80d0804b00246bc8129004a05d401a8c20804b04a400380ab1cf2009400a8009146e1c042ae8621026502ae0038e51000e009c12a80c313aa131c495832d0156022e003800d00123084203823305ba022c40281311789030e094802582720092055c97307d21ac413b821f10ae01f437483470669009e006810d027605fc0038a370caa157c2ae80271196266400680070ada25cc06189d5098e24ac38589c30a46257437c81cd01ce05dc09480090466152419680ab08ae207c4108a4b14220d6c3a78be50bae06c45fc874682ff043409d8129001205d44ea8bff006a1c0a0bac1290e2e009209dc10d027605d40038c210abe1574140417582761ca40868a371cf21574287413b821a266446581cd01ce00344ea8bff184215744e180d1000e04ec44a874f1b122f9461a84e309ee166c4fb882308a6115c18a85ae82770034413880508a6115c1b28b4b082208b411b41338a92271a086cc210aba157c00a8449017a041e0d389c6818704a438e8024804f270c36b89d517fe266446581cd01ce1aec35a800d001208cc2a480d1000e1c2c51b84c702ea24ac19680ab160e115c40f88211046292c4f78a1106b61efc5a5835f0e9e)) (q (ReplayFast.packedGroup 6 0x5dc1a681cf01ae0ac40eb8d8f12560e3c27e884f041a18d41dc409d8e52047c4c3800b10b200fc177809d02ee048201fc6d7007e09f2090c11f130e012400a88f30e520aca04ec2ef023e261c11f892b00921ca40058859013a074c610855b1386068429182ad07fe08dc13b8121014603fc06c81d50aa50ab6394811f130e002c0d086d710b20ac410f82ac85e7156c06f42ef8056047c4c386d70e52002c42c8ca50e710bae0128b6a85672f8430d411f8eee047a096c353054d047e0968049056639444798149072225745a189c30dae148c08f833705bd047e1598049025a3944479814912ba047c36b8b431386148c56183f10ca200fc5b542b3856623cc73c8048856704b408f839105660fc439b8337196a149416f42d383e6270a096c12d1075047e004811f0e0204b62fd8012823f0b4c38c812d023e0b9673c88f2823f1b5c169871908ea04b41c88013066e047c5d189c30a460b7e54c807106d9047e2fd833702920e44177811e85a71b5c1698b6b0e721b2451c42d38e3636fa163cc9103ad0afe393872516d501fe03f819a80fb01f442b424d83ae1a7c0c5824d00350af6312817c82a3189414e81d702a10abe06880848207040c0ef81ef0cca0f0a156c859196a072439c40438f1a0ac42a18042855725744cc88cb0e222db464885c102f222545de411b81fa06640eb81b10df60fbc1548b6b046e046a14ec0fd04e617ec148c23304df075c34f4163833208dc0b1410d833209dc0864163842a058c1d941d9816607640cc858306f613b42dd855b042a038c4e18679092201c43d7821f0cd22762136c0790145046e2fe80a2815302a44c3800909561c04313891d0dea00c44c1894f168601244c58a370aba09b40b240a98012002c00a87010e0605940548ab704de00540b2872909561bd44618927023600c416d8399068222942b486f684df00240548ab700161c042558be104da22a408dc4ab0466046c136891f1232018c00086fb123509b611980710ea612341558569065a1a6a08dc00908ba00c4377806304d61bec344826d1b7a228404c82e4815300240058701001a12ac4658999016a257422e80310c32225c377892b04d6034437a8be10d1208cc08d80dd01521bec4b9411b89ba382467487af003e12bc26d82bd0236052a136c00d0256259c48d802d00622532133c28f042e269c2ba4261840e0674154401b8362075c04a801b0265097e00a88f684a33a444bb420983ae0aa20d6c1490bd224ba0b9c67b069e0d4414e88848267075c0e682a8821b0a941d8408186ee289a00cc34d04be0064708400b8dba002c4ea8701035a25dc00a88f7001a234c22486270c4224bc038825d138e043404088a1104e2014407845308a20c24057892112c20d040998ac506d616da086c3ff081a25841a68abe8103189c49786210892005447b825d138e01c40d68977001a234c36e870317c208cc0b584a30102114c22881c5061202bc490896102e61d243a5866b021a1a6a0b9c341001a1b74355871302e6202440689ef0f5a27ec070814b003e03fc2c1854a82e71b74099837302e615040498cb108d1020600a88f7001a207c4108a0513de02043568a2906ba0cb410e8921052622d44b04081802a23dc36e87490e9619ac2a0810d0d3634e404089db12c210d41a6845d136906b600a88f7001a234c36e8449080e1c541a18a370e022adc310892f00e209744e3855b046604ac45082e50e9214fc086866b0d661a6c2f38309198e0d72095c3430e2a101c0068827100a205c2ac8451033e28a41b480af0c21043600a88f70b06150414d801f0d260714490812112c1027636b82f30e79002e024809d1ca2002a04ec209021a0272048c52315320cac295807708be267c2458090821b1b74095810d0a4627c43bf410d821a074c09584cd081a20ec090862101fe1dca095c10d17c21b5c0d68959081a311c41089ef06d604aa0d6cbe10dba042e06f822a813b042c04e410d8e3a1b5c7048aad05e617943a0410b8412112429e861b04c2074c4cc88cb02521b5c6c7892b01be2574206883b021a311c3038251103e20840958a05149627bc27d846901ca03ac0d687970215082636b820912e628dc2ad861b1386074c66280e115a9082636e84490412282c55b8be1124e098619584a908be14a2115ca0b156e2f84467892684131b9c26686d70412382429a8533141605c2104cb4304de1b745e881d308a61c0440f88210c4228144088a4b193627bc22a8bab12de1f3c5e2834307f208220e1cd07009106fe0b681bf0bb624ac0318568837f189c46589990b3906de454891f057e24aa0b6c8ed123905461478217134d051e4ae823f130d04760ce82250551035e0ce833281a724bc6488960812b08b411580a2811308cc0d28a6480f7098c1484043835e069c5b5401d833a081c158401b83621b1c0d781a70b7a0c62009c01103621ddc42c81d7055208b44d3822b0d1e028a008c77706b20f9c1f880111bb601ec00e845d0c32010c00985bd00361dba021c2cf055e010a00ec45b00921cd432587371a121d94009801b003a2d0c22f887c80f7004416f835907e20f9c1dd877709ba01ec4d3868f0d3e028c0448073076a0924130826701ae1dcc2f786fc811309ac30c8429011101ee03d81bf036e221a03dc525013e1c6c00883590092) (q (ReplayFast.packedGroup 6 0x257403f892b034a0482021c043007e019c4c3816f00ea030c04482330c6207dc31786610646085c166407580ce01d44c340678f1a0054479804300e205ac119875300ce0b0c0f9829a80cf08cc18682fa80a30c343a94043808a00fc004892b00ce05bc028819d040e054403e806911e61c142ae82d3008501a61c683c500d2095408a8b2e80fb019c03ac16f046601d40fb83fc80a3019c0b7892b007e27544ae82c7046601d460b8b0b0ff620045028799063e23cc0be80510c4a093c097842a80eb05bc198869d0ad21474175829a80cf24ac4c3801511e6019c3c6883b0bf60a7411981d705121a2417b811d0d8e02f2036c2170ba901ae08c833480cf261c495814700fa25cc41d85fb053a0c8408d404580d601d4022806700da261c0a4808e80db019c022807500d6005451b82f311e5019e07f804500d6261c00a88f305f20e3c066404580ea0114047892b008a030403581eb071a3824033814d02a6045408c811100da1fb44e1885713a6156c132808b017a1c1a060c045125601d40358987002a28dc479855b138602666c788ce808b24ac03a80b5125601d4035803f13aa01141ef80091332261c00a83bf11e625cc17c883b0bf608cc04c827480eb01ac03a80c101ae052417240d7818201d40358987002a1b9c47940c180ea002407d80c1130e073403582071c1207ac1c68479134e04540a640c1925601d4035801511e6363c5f088cf138501d603a816f01ad01d64c3801500ea23ca035c0c112ba01ac75188f280d701144ae806b0182047c03f812d83d6035208fc0591255030606088f3002a261c07fc15b04f1030617c806b12ba0114060807f01ab0e44066ce09188901fe01f89d51332232c03f8986818324ac0a380b58fce069415e406b92ba01ac4798ea311e600544c3815b02de002414f81f3154e270a057c16f049901ae4ae8341007e275402283df001226644658e0900d6261c03a814705d22f8449589c300e202740ee89db015e03fc0a08c38815f01140358987133200fc4ea88cb17c2270c7048071013a07740f480a303ee276c0e2852303420f7c1748553149a160c10f80af03fe3824004853307ca1ebc2568a7b0d3618cc183824904b204d442b897302ce12e2057c9db0d32185c31c8503095a038c399888b0b7502761ef82e906820024644814b01fe045c5b789db08120a4c10e8bb313ee208c4478d7b0b2501d617c878d07ad01ae704804503d60c7c0e6805912560e4419b847900d6025202cc03f13aa002458587fb140a1c045f08d8f00ea270c2968772808b011400a88f3015e00fc4ea80091332232c02c807f12ba2f844e180df0a462e7449580d10e0101fe00680b510750166022801511e6382402c897300fa01fc04e80c080ff011400a88f300fe07a40ee80a300b225cc03e8225033a38240a0838f07ca24ac1c48d8f04d5030629789c2813b2f84057407f80b225cc022801511e602bc704807d17c2270c2918119173a356c299407d801a00fc4ea89991196073c4ae4059808a0054479821500b207a40ee80a304ee0c840664059833204b40604045808a261c057809d015e016470482e480b300fc4ea80af130e011402c897300fa0cc402d819b032a01e40aa807f12ba274c238838d011d01fe1e483430e16002420b8a37074216c43d8887680fb00fc4ea8999119606a451b895d0abe156c47989c3071a035202cc059130e016c03e846308de07bc0ef80a3054a0ebc0b48167031201fc122409d83d6023a03fc3470cba215a02cc045015e023c022898700b602bc704803f13aa03dc4958009078a25745a180590e022cf4157407d808a02bc047898700b6382403f809d057e01f204ec09d130d03ee6bc88f2819b066433c82a5021a0ebc1aa8189030e14ec53482d4808b261c0e68987008a07ac4798e79015d0116022898700b605dc4c380cd12e501164c3805b0332086433c80c103de077c33280a3054a04341d783550312061c42b853b008a0b5203ec07d130d035601f89d51332232c75081a901c2307c4ae407d80b619e40f580d500f903d61168664815f00fc4ea80091332232c07a8015001a23cc17c8e0919d22cf40578701016a257407d892b0bf602f404287af04d212bc2438111029503ee1c78c44815f1e3405740f5815e06944c340f386520e2c23840c180fa03cc07d8856813b016c4cb809d0752065a057c03f13aa0024465811f002a003447982f91c1233a414f828907ca323c2c184e501ea25cc1a18711018207544ae8193080e330c38088a1104e201440b845308a20d740cf839f015e0b8c13d85a8832700945b5819d03b60aa2060c03f13aa047c00a88f305f238241f28c8f01ea25cc3888343053e160c59e8289001a112400488cb07fe07040ea895d0182330c16c870111420b841808827102e02f42298451033e1352060c1c105f2009411280a300f203042c6819283ab00fc4ea811f002a23cc17c8e0907ca323c07a8973001a26644658367039f0aac00040f5854e01f206ac0d501ea215a03ec215032a066c0b3807c82ef0cc423b4121857a20ea08fc98701af056c1eb40cd87fe00fc4ea83c90e220d0c02d809500f2065c0cd815501c20e84436835e813b01e40cb819b02d2059c07d80cd10ad00fe015811f130e012417787290016216400a88f3007e02744ae819d0242) (ReplayFast.packedGroup 6 0x157431181b1026500960cc800f0006011c0b782c705522a5c0d8401d802e04a4007816f004e0cc4012803f051e07dc0ed86610b4600740d78ccf03e20b3201fc00f005f05bc0468094804b003c0178025042e05bc330825303ee19d418e8750806300740d381af0d6e05bc0a14027801e005c01380290cc207dc0b7820704cd009e0018129001e05bc0288027051e07dc33083310b45009e094816f042e009433285a30cc2094c41481f70cea0c7428e8b56802f003c0018017004e00140d68960804f00fc00b800f0006009c47088dd040e0674320816f07be0f5c0f38661134e07dc021811d051e238c0d381f3068631ec0564027807e005c007816f00aa2464018802680ab00fc02a8002807f005c007816f007e2384103802f03ce19840fb8261051e1adc36481af034e094c29880a109d619d200bc00f002e0c7c0024017802e003c001816f152e05f201fc03f001d0146007804782de02540fd83d6802f003c00b800503f200a200bc00f002e237401fc1f9005f003c014c16f07ad005e0018017001e00a40b782c704cd00a631386e308920ffc10c8095014a0f841a084e9050e1fec4008711005e2814408879913fa0e841cf8bab158a2dbc5c781570346082c049824b06361fac14182a1005201fa00bc367002d00c60b78207033a01a2013c15b1c120e34674828909661db200bc00f02b6016c0b78027072e005c07a847a804f003c0ad816f1c1233a41448195096600fa007c04900a20054001806300da23dc02388e1001e067417881d704c600c407e83a5067a1ae43668ac30c5d003e00780fd0109003e0078233065a03f401381f70d3d011e03688f700a201d41ec804680eb014403688f71146239c03182730006000407e88e310761884047404786ce000c1b587fb140a012c4fb888f104620044fe822f0c823a9c38687330e5a0a2c09c870f09c21604023857103a201d2047c199046606c40eb826f00860adc4d083d680db000c03180fd141601b2045c071024e1b7a03ac1c709f101be10a8163021a028a028c0fd00a203f4037808b03e601d4062408b8006023c472806313061574352809680df03f40458051811e018c11983d70536085c0fe806f00a202ea045c0fd0092253c04580630006262c54b809783ae0f5c11981e10c2d01b611981d700da185a047c0fd068a018c045872900e208cc03687530c2e276c08781db0c5e1452045c00300c62a4441d80fd0c420a4203fc63b0ba501ae37086e30451019e0eb86f680c701f4033800300d601f448e806300b901ae03e891d00fe01f4033800300fa247407e808b123201ac49386e10e0218840eb823300da196434f408b9152247c000891b15ba066431081b107de1bec0218a7b00da1fb43a940858466021414d407583ee01d2042c3d7046606d40fe8025017202140ed82fd14f614742784085863a17f417e406d813e01b203fc01511b901f62f48002800b001447b4075844a0a3a033c049125d01664148002808b058c086826d033500fe14f814b03e63252007c0fd07ad000e022803f13aa003c0018bff11e5000e02c803f13aa000c0a7806680b3003c02c8003130e01fc00a8be112ba037c479405980b2000c007803f13aa01145ff88f3072203dc0338255066e073410c8ae91462028c02186b50d860b7a033c03f13aa0114001800f17fe23cc07b857d06520f8c4b9817b027d0166001800f0012261c00a88f30bbe261c00a88f3001e232c4cc803f13aa0114001807104e60f844ae805917c20ba44e181a10a4601d44fb897d0156038407280eb00ce027203ac823111e0b2458983150895019e1a08009043a08843c187b515c2092414a829302820c944d0855280b325744c38045007e2754033897d00b202aa033c00f007e261c4ea8be1138606840228a1312e606644658999002a23cc0018273100627dc42d8823111e2c4c3ed844b07fe02940ec8a43000e045c1884059808a03ac07280e1130e0054479800f0006232c4cc803f13aa25745f089c308aa06841968a1312e606640388273043a191c02c8293040a025c04f827703ee08040038c870a9a044c54a885680b309cc10e8647052608141384043833209dc18b4003801e24ac00187e717c2363c06889c30ee6063c0424003800624ac01f89d5008a003c2be8bff11e60734021895d078a01643c282550ab62e7c4e14059800600fc4ea800f008a2ffc479804312ba0e3410381cd00120cc423c8a270e0207dc2fd80188087000c495800f058e01641988d8f00330734347818b0035000e495800f008a00fc4ea89991196261c0018a850b3a2252001c009001e24ac4c38a9b138600544798099001e261c495895d10760b1c2fd8be10362000c068813c801f019c03e808b02920e2c021834d0842006419b81a50112091c181809702ba003a021c06700fa022c0a488f3007e2754021804507c201d427340198716052421083e301e60064330408b80fa019c4c3801511e60e3c03887ef02d61d4c161849908ba098c42680bf022a0e1203ec043125602d401f89d500861c2c02283e1001226644658987002a363c2ce88f3112a22843018c3517ca08cc31c80dd0bae1d1c2c1801f03ca1a2432c860880cf010c01f89d5008a0f844ae807f00ce01f4021895d063e01fa03ec8f3131201d64fb888f0e9e18e406140678086)))) (q (q (ReplayFast.packedGroup 6 0x200bcd71003d00461b386bd03650016029801d002e014c008800100160d14002800300021b7404d880113fa08bc0248cd90006030c31c879d0405005e0298017003b000400183dd00cd005e008800100160d1402980170006012402e892e802f0f740a482bb066e0e44024896104aa0ae41ff8425132e108c00e80168023014c0088003045e00045428895100a2ecc36e870b00c62ffc2028a370732008402a810111b9008654d810a8023000400186dd002201540c689f10025004602180010dba1c0400080030c42189c008892f00e20cdc1c8802106da01046ea404380021b7438080030c42189c02140699ca20002029c05300060f7c0008067818e2be2031c3df0c4e0c2a029c07d00a501765ac800080330cac00c852a80a7019402980490002002c101898a80a70194029800100ae00440c6405780020156728816480a70004005806500a601244c5892f034a0cdc1c8829680a70194000804303d6004406a892e80870004005891d0086253c1c7845d156601c403184b7109a045428f404396860112018c621005f1f9c00040198ae60652000c0011075003e0708a17065d000600780010006188400c402983620b3c14083a4804f28ec3dd83bb00ad00660eb833100310086038802102a5003e0018065001e009c017862700ba075c383855f0ab623dc01489c6805f0004032800f005e1b1c0eb80190dfa0cdc736402f800201940eb81b1026608b44d38018804f01940098000804337241ce808080030154000802f001e000c01080530061008600180210002010c00a802708d6019a021c02f001e000c0108043000101965058002808701dc013c22f039221640558add13ee1884411804307fe070a010c00f00420194013802f000623942af885903921b5c39c8ced0d4a14940eb804301b232e430b80a300e6095a032c00f0042000c01386d710b2072439c865b0c960bf400a8a0b0362075c5f082b7043e23ba031c25b069e06f452b4021804e1b5c704885903921ce432d864b004238245568a7a804f0004017800f0006009c031803184be01940338a0b0061019e00a88e08063075c13180090061019600a86490682239c45189f7114e208c447857b0aee3a9c2d34063801e009c01780010006014e0298a0b04ba35aa029c0770c8208bc1a08075114d009e00782d7005e09cc035800f1316000c000850d1c12009c4a78229033a0e3c2ad86ff0c42075c1318619092a2ea41d28a691a49009e320805317c20112000c02f0006000428c81c91416019a010c6d714f214ec4f98538800f0e3c131849504762aca000c055002a00bc00780030002282c47b84551ad5000602a802f001e000c41d862103ae0cb4139802711ce228c004800100c618840eb80070c7218ec31f85eb0d3602ac28189f7111e0082000c0270c42075c004800100c7238413180318c3a0492000c8a311ce09cc000832f17c223bc59e8030804f0cb40318026804315f437187030ab60f6c6bd80210ac215c43e5885100ca217c27685910356350c2058a5880cb0f6c6bd8a1303a615f441387d51626350c22b844b014e06140c180cf02bd001e1ed813b00da225444988270faa216c5898d4307fe0b9c2d483db03a615f40d880b3014e13b40c2858301c2323c003406380ee00241ed857d0c42075c1b3834100c618e431d863f0bd61a6c05585030ff6200c4fb8703140a216c411888f0ab6012c6a18d7b00de01a2031ca13050e06641b3800903ae06c4139813b00da2a6c4448895112601bc502882710b6012c58983ff0d46001c0598062804f188403285eb00ee01941b380ab0ff628140258be100de05e401340698ae21654428806905690196032807780122f8438180df073101961968065177a009e7048be1004e2cf4018896e80eb04e424680e280cb0d9c0068009111222545028805009627ec0558be1043a08c4111806501da01be22a899080cb06c40eb890901960644124833900ca0a4a036c57d07b61cca034c44d0395018e2c184ec804f085470483e5004d01560078003005e015473c800e80ab011c4724051966229a2023c27300d61c045f08621008b09744c1404383620822018c1d70df9009e0138044805f00bc018803f802a2472018c02f001e39ac001402f801e01f400188dd00121c0431081d71cda00a625486fd00ee2a54245402783d201ba012c0a30fda0322007c049001d007630081ed02c1005e0fd8961138e23640458004801f003c00b80290cc207dc0444017801e05bc0138031003a002400b892f0006189c0124027802e007449780030c4e003c0b78027005e0a3c069821b07f9009e4b086e3004b07cc69489c6803b005c007816f00060074012803f1232081c1198027051e07dc33082cc804f085c0f989a7124e009c26f403f8006003c0b78043007e0a3c54b81d680871b8c10b81f3124e15744d38705004f18840574025801e05bc02380270006189c3838017003a000c007802503e6010c2ae896f00a232f44348805170901460b7817c80870674007816f00860ff2012c00f008e05bc0128027851e07dc330829e804b000c007862703e630c401280271a522562013c62702de1c1411386410aba25bc461817d06920f3438885d1197a093c0ac873110c20c4c50281e30dd632fc2b3852108250096001800f03e6011c0cc802512b2) (ReplayFast.packedGroup 6 0x10c3814017808200f401f81b10046004c42e8487003a005c53d81a7050206e4014404393c6148c0828042808b01144b080071686000c4e34045808a1334003404580160f7c010821d176627dc447874f0c7200ca01bc727006d000602680008087359400040418482000201fc23d000100f611c80008077370c00040378942000201ac445000100ce201800080631734000402f841e0002016c855000100ae13f8000804f2bbc0004025807a0002011c2c5000100862ee8000803b1b94000401b9596000200cc5ff0001005e2fc8000802b125c00040138db20002008c9250001003e00086d90a4a0842006c0350001002e2f88000800f02dc000400580020b1402681d7039a006c19d868e80072c0c000c003000e00144bd80010046239c0a485e9123d0006003800500021b7400189511052247c4f88007004e0012003c01700021b74001800d0892002c09b83db03a615f40b28abb1126216c015810b000e00042668016800f0004005800d11f6005a002c0031416004c00780110006001422e85e9000e2472009c011001e004c00a82c30006188400b80010dba19bc000800316b20de200ac0010dba000c29e85e902e9004e007801102920d9c09480030bd2133c00a8013125d0056001800d000a017c1438343078e000400b85e902920d9c09486dd0afa2a1444488931022210c525885b004a0bb420d81750ab602c400080170b0e013c27a83ad02121512008c0170022253c5a18983001e000c2f4883b123a188412e4011800617a400086dd000627c40078013002e000426680010dba000c4f883410002005c5a1800d000a000c00883bb07c60a1c38a8417002a148c22f845517ea0e8c4974015801a005c0028001138e230c2be81a880230d040008017168600340028003002a24bc45489270afa0f840d483a3123628145258010802b000400b8b43001a001422a89c700c208740104011802e000436e80110121003e00b8001001e015400b8001000600742af89e316b220ec23988dc801f005c0008055000a003c0118b66801f005c00086dd001a000c01188e111ee2d0c1a0870b07c220ec47783a30c42148c5258105167a1e02006c0170002000c00780150902120c4bd800b003200342f480e9123e0d0403b4019801e015c00b4015801e0064000802d002a05941b3801700021b740018077045500b600c800f002e23b41b380011c1a08a402a402b802e28540004019801e001400080190e520bd436b800b0056223200cc0031416000436e8003156e003c00c8001005e00c448e891911520034301802d112900c60178001001e008c0b28019002e000c0238017000200343018889112a2814025802d00ed00be00780010dba008c0b287010032000c31c8017000217ac017891d123210340558b431222249a017c0190002005c16d80050dee19ac7068045005e09744ac402f8dba10340558b2902610066000800b1315003e007802f002e000400c8e5111cd00be001800f000200bc48f8557004d00be02c8950804f254400080171686394403788e6804b005c00085830b0e14ac493402380d2005a007c001001e394400b400f80ca003c22e800500b6006403e88dd06520e2c1318103053201ec1a58037046a107c4e9846311060e1406d81968033001402d81eb071a3824198847113a601e40cd400f8026005c000800500fa009447b88e111ba0064070832f001e008c7504019802e2d0c477800500b6005c000801903be07bc59e8a9d02450096002807d00b6112401d8017168600940968926804b00140f5805b1c12005c00c800080430ca43a6401780fa005a00fc0f10222151a00bc025004e112401882330042012400280010006260401786210152005c32c81e508320f5c00f8a7b0bb61a4c2c181c1037635040a282cb05820ebc48d4017804e00042248025000600bc31080a90092260401882330dba00844548005007e246c00b8e0919d20be410a832714f5005e45480010dba08cc01f891b0006188448f8005002e222444a8a4b006600b40208918806720140018621089208cc00086dd0e160014344801f0b061d2c7318033082214740df81b708322b02020c51b04d6010200bc0030c42000436e870b186a1d3c3868be50afe18e42f5869b0b2e146c3fd86891496005a01fc003000204ac20382dc804f0094013891c8063009446e803f004f069411980031076188424e4025804200140008003065a009c0188043046601c40b58753092212640288a0b0b121214078800d015216f455683e5191e185404386891bee028c00f802500f2160c2b981450b7e0a1a028c0710ea612642488233000a000419680490006253c1a0817f00ca0e8c2c48171015220445258e4b090a329c55683e5191e1854043830f0d1237dc0128965115616fa021c031000a0cb41c780710aaa22dc0288752806300040138165002a009c000803102ca03bc4c14031800600c42a4404188660a941834027834a0004010870b0dba03fc06180890a2e18e433585830e8e226c50883e10e9d0086024800100160d14497831f009223dc024802112c200140d28331000208cc07f80c30112039c343851d0ad2080c144829b054607140fd828506060bfc4e382c30d42157401384bb0106119c14682d4804300140d2838b0466030c1688687145a084c14d401d946e)) (q (ReplayFast.packedGroup 3 0x104292848701e200ea007c023008a117400c800b003a05b400f892f077e25dc00780018026008c000802e803f001c0118001003a11740048013002a233c01080e3004e00c410e813f146e003c3e440198012011400c817303ea007c0d283ce803f00244678d6a8033011400583df0e161b74004838d0292117400980230052007c0fc8039006618e43a78889149606041218485003100a61ef8009119e05240198639146e1d3c2ad8895124e201400a8a2f0bc20cfa00ec00d001300a400e845d0046075c18c800700121c0c25489e2806312d401a40298052001a017c02f096a00c2014ca370006278a00ec0070012) (q (ReplayFast.packedGroup 2 0x740eb8619004203e40084001800e005c0078009000a00644b0898b0682000412888c9001a24ba00cc50d003600060d880090046007400c8000800b003c002401b80120054019802101c618e410e873314322a0200bc00f003a005a00cc0130a4a041c01b801b09b1005e0d880090046008400b885d007a) (ReplayFast.packedGroup 1 0x1c00180050002111c6c6400580060014000802b1cd9001600a80131842355c4f14001803a002c00080150042009401684930969000600780010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2391772 : (runProg 6 (evenMask 217) (s2391772,get4 s2391772 0) p2391772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h90 h100 h106 h108 h110 h116 h120 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2391772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1554,Z2592⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z994 u28 28),(R u37 (R u1 Z1677 1) 37),Z2843⟩,⟨⟨Z496,Z3964,Z496,Z496⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z675,Z4069,Z675,Z675⟩,Z1389,(R Z2351 u42 42),Z3318⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,(R u26 Z869 26),Z1580,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u106 Z1758 106),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z538,Z3986,Z538,Z538⟩,(R u120 Z1212 120),(R Z2086 u42 42),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z710 7),Z4099,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1470,Z2421,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1600,Z2771⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1105,(R u37 Z1875 37),(R u121 Z2936 121)⟩,⟨⟨Z578,Z4009,Z578,Z578⟩,(R u57 (R u26 Z1239 26) 57),Z2177,(R Z3209 u110 110)⟩,⟨⟨(R u71 Z751 71),Z4140,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1503,Z2470,Z3437⟩⟩,⟨⟨⟨Z178,Z3775,Z178,Z178⟩,Z950,Z1639,Z2796⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,Z1129,(R u37 Z1910 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z626,Z4048,Z626,Z626⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z2245 u36 36) u42 42),Z3260⟩,⟨Z788,(R u26 Z1519 26),Z2537,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z817 1),Z1558,Z2616⟩,⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1002,(R u101 (R u65 Z1703 65) 101),(R u120 Z2887 120)⟩,⟨⟨Z514,Z3970,Z514,Z514⟩,Z1182,(R u100 Z2048 100),Z3105⟩,⟨⟨Z680,Z4074,Z680,Z680⟩,Z1393,Z2392,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z878 26),Z1584,Z2700⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u100 Z1799 100),(R u57 Z2923 57)⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,Z1219,(R u121 Z2102 121),Z3158⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1489,Z2432,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3726,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1606,(R u120 Z2780 120)⟩,⟨⟨Z386,Z3926,Z386,Z386⟩,Z1113,(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨⟨Z593,Z4015,Z593,Z593⟩,(R u57 Z1248 57),Z2195,(R Z3233 u64 64)⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,(R u26 Z1507 26),(R Z2485 u110 110),Z3446⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3783,(R u100 Z183 100),(R u100 Z183 100)⟩,Z958,Z1645,Z2804⟩,⟨⟨(R u26 Z454 26),Z3947,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1139 7),(R u101 Z1935 101),(R u57 Z3012 57)⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1355,(R u37 Z2285 37),(R u120 Z3292 120)⟩,⟨Z795,Z1534,Z2553,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z845 65),Z1563,Z2637⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1018 u116 116),(R u106 (R u100 Z1749 100) 106),(R u120 Z2899 120)⟩,⟨⟨Z522,Z3975,Z522,Z522⟩,Z1193,Z2052,(R u57 Z3112 57)⟩,⟨⟨Z699,Z4087,Z699,Z699⟩,Z1437,Z2408,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z884 26),Z1589,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z3905,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u100 Z1851 100),(R u57 Z2928 57)⟩,⟨⟨Z559,Z3998,Z559,Z559⟩,(R u120 Z1223 120),(R (R (R u106 Z2164 106) u108 108) u110 110),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1495,Z2436,Z3397⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R (R Z1628 u28 28) u64 64),Z2786⟩,⟨⟨(R u1 Z398 1),Z3930,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1120,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨(R Z597 u108 108),Z4036,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u121 Z1277 121),(R Z2218 u108 108),Z3237⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,(R u26 Z1511 26),(R u57 Z2490 57),Z3455⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3821,(R u100 Z187 100),(R u100 Z187 100)⟩,Z969,Z1653,(R Z2829 u56 56)⟩,⟨⟨(R u106 Z470 106),Z3953,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u7 Z1148 7),(R Z1957 u110 110),(R u121 Z3037 121)⟩,⟨⟨Z644,Z4058,Z644,Z644⟩,(R Z1363 u28 28),(R u101 Z2316 101),(R u120 Z3299 120)⟩,⟨Z799,Z1541,(R Z2565 u58 58),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),Z1568,(R Z2643 u116 116)⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u116 116),(R u106 (R u100 Z1753 100) 106),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z529,Z3982,Z529,Z529⟩,(R Z1205 u56 56),(R u120 (R u100 Z2056 100) 120),(R u121 Z3136 121)⟩,⟨⟨(R Z703 u110 110),Z4091,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R Z1446 u90 90) u124 124),Z2414,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1594,Z2753⟩,⟨⟨(R u71 Z362 71),Z3909,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1089,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2932 121)⟩,⟨⟨(R Z572 u28 28),Z4003,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u120 Z1227 120),(R (R u106 Z2168 106) u110 110),(R Z3205 u110 110)⟩,⟨⟨(R u71 Z745 71),Z4128,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1499,(R Z2458 u64 64),Z3427⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,Z944,Z1635,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z422 65),Z3938,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1125,(R u101 Z1898 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,(R u26 Z1296 26),Z2222,Z3253⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1515,(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,Z977,Z1657,(R u120 Z2836 120)⟩,⟨⟨(R u106 Z481 106),Z3959,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1163 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121)⟩,⟨⟨Z656,Z4064,Z656,Z656⟩,Z1369,Z2339,Z3306⟩,⟨Z803,(R Z1549 u90 90),(R Z2588 u116 116),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,Z1555,(R Z2593 u116 116)⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z996 u28 28),(R u37 (R u1 Z1678 1) 37),Z2847⟩,⟨⟨Z499,Z3965,Z499,Z499⟩,(R u71 Z1174 71),Z2011,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z676,Z4071,Z676,Z676⟩,Z1390,Z2382,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z873 26),Z1581,Z2651⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3895,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),Z1765,(R u57 Z2919 57)⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,Z1213,(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z716 7),Z4100,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1472,Z2424,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z911 u90 90),Z1603,Z2773⟩,⟨⟨(R u71 Z368 71),Z3923,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1107,(R u37 Z1876 37),(R u121 Z2937 121)⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,(R u57 (R u26 Z1242 26) 57),Z2185,(R Z3210 u110 110)⟩,⟨⟨Z754,Z4141,Z754,Z754⟩,Z1504,(R (R Z2482 u108 108) u110 110),Z3439⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3776,(R u100 Z180 100),(R u100 Z180 100)⟩,Z952,Z1642,Z2797⟩,⟨⟨(R u26 Z443 26),Z3944,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1132 7),(R u37 Z1913 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z628,Z4049,Z628,Z628⟩,(R (R u26 Z1313 26) u58 58),Z2276,Z3261⟩,⟨Z790,Z1528,Z2541,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1559,Z2618⟩,⟨⟨(R u7 Z305 7),Z3874,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1004,(R u101 (R u65 Z1704 65) 101),(R u120 Z2888 120)⟩,⟨⟨Z515,Z3972,Z515,Z515⟩,Z1183,(R u120 (R u100 Z2049 100) 120),(R u57 Z3106 57)⟩,⟨⟨Z683,Z4077,Z683,Z683⟩,Z1425,Z2394,Z3323⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z879 26),Z1585,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,Z1817,(R u57 Z2924 57)⟩,⟨⟨Z550,Z3993,Z550,Z550⟩,Z1220,(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1490,Z2433,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1608,(R u120 Z2781 120)⟩,⟨⟨Z387,Z3927,Z387,Z387⟩,Z1116,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨(R Z594 u108 108),Z4016,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1251 57),Z2196,(R Z3234 u64 64)⟩,⟨⟨Z768,Z4147,Z768,Z768⟩,Z1508,(R Z2486 u108 108),Z3449⟩⟩,⟨⟨⟨Z184,Z3784,Z184,Z184⟩,Z961,Z1646,Z2806⟩,⟨⟨(R u26 Z457 26),Z3949,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1141 7),(R u101 Z1937 101),(R u57 Z3014 57)⟩,⟨⟨Z637,Z4054,Z637,Z637⟩,Z1358,(R u37 Z2287 37),Z3293⟩,⟨Z796,Z1535,Z2554,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z847 65),Z1564,Z2639⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3878,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1019 u116 116),(R u100 Z1750 100),(R u120 Z2900 120)⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,Z1194,(R u120 Z2053 120),(R u57 Z3116 57)⟩,⟨⟨(R Z700 u110 110),Z4088,(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1442 u90 90) u124 124),Z2409,Z3328⟩⟩,⟨⟨⟨Z61,Z3663,Z61,Z61⟩,Z887,Z1590,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z344 7),Z3906,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1074 u69 69),(R u100 Z1857 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z567 u28 28),Z4000,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u120 Z1224 120),(R (R (R u106 Z2165 106) u108 108) u110 110),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1496,Z2442,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R (R Z1629 u28 28) u64 64),Z2788⟩,⟨⟨(R u65 Z415 65),Z3935,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R u101 Z1892 101),(R u121 Z2945 121)⟩,⟨⟨(R Z598 u108 108),Z4037,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u121 Z1279 121),(R Z2219 u108 108),Z3245⟩,⟨⟨Z774,Z4153,Z774,Z774⟩,(R u26 Z1512 26),(R u57 Z2493 57),Z3456⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,Z970,Z1654,(R Z2830 u56 56)⟩,⟨⟨(R u106 Z473 106),Z3954,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121)⟩,⟨⟨(R Z647 u69 69),Z4059,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1364 u28 28),(R u101 Z2317 101),Z3300⟩,⟨Z800,Z1542,(R Z2566 u58 58),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,Z859,Z1569,(R Z2644 u116 116)⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u100 Z1754 100),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z531,Z3983,Z531,Z531⟩,(R Z1206 u56 56),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨(R Z704 u110 110),Z4092,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1447,Z2415,Z3336⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1595,Z2758⟩,⟨⟨(R u71 Z364 71),Z3910,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1097,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2933 121)⟩,⟨⟨Z573,Z4004,Z573,Z573⟩,(R u120 Z1228 120),(R (R (R u106 Z2169 106) u108 108) u110 110),Z3206⟩,⟨⟨(R u71 Z746 71),Z4129,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1500,(R Z2459 u64 64),Z3432⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,Z945,Z1636,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z424 65),Z3939,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1126,(R u101 Z1899 101),Z2999⟩,⟨⟨(R Z620 u5 5),Z4043,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R u26 Z1309 26) u28 28),(R u60 Z2229 60),Z3257⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1516,(R u121 Z2525 121),Z3500⟩⟩,⟨⟨⟨Z288,Z3833,Z288,Z288⟩,Z983,Z1658,(R u120 Z2837 120)⟩,⟨⟨(R u106 Z484 106),Z3960,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),(R Z3050 u124 124)⟩,⟨⟨Z661,Z4065,Z661,Z661⟩,Z1375,Z2343,(R u120 Z3310 120)⟩,⟨Z804,(R Z1551 u90 90),(R Z2589 u116 116),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1556,Z2594⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,Z998,(R u101 (R u65 Z1692 65) 101),Z2850⟩,⟨⟨Z503,Z3967,Z503,Z503⟩,(R u71 Z1175 71),(R (R Z2032 u36 36) u56 56),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z678,Z4072,Z678,Z678⟩,Z1391,Z2385,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z875 26),Z1582,(R u60 Z2656 60)⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,Z1051,(R Z1787 u36 36),(R u57 Z2920 57)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,(R u120 Z1215 120),(R u121 (R u106 Z2096 106) 121),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z719 7),Z4101,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1485,Z2427,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u90 90),Z1604,(R Z2774 u56 56)⟩,⟨⟨(R u71 Z369 71),Z3924,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u37 Z1879 37),(R u121 Z2938 121)⟩,⟨⟨Z584,Z4011,Z584,Z584⟩,(R u57 (R u26 Z1244 26) 57),Z2191,Z3211⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,(R u26 Z1505 26),(R (R Z2483 u108 108) u110 110),Z3443⟩⟩,⟨⟨⟨Z181,Z3778,Z181,Z181⟩,Z954,Z1643,Z2798⟩,⟨⟨(R u26 Z446 26),Z3945,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1135 7),(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨⟨Z629,Z4050,Z629,Z629⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u37 Z2278 37),Z3262⟩,⟨Z791,Z1529,Z2542,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1560,Z2620⟩,⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1010,Z1712,(R u120 Z2889 120)⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,Z1184,(R u100 Z2050 100),(R u57 Z3110 57)⟩,⟨⟨Z689,Z4078,Z689,Z689⟩,Z1426,Z2401,Z3324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z881 26),Z1586,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),Z3901,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u100 Z1845 100),(R u57 Z2925 57)⟩,⟨⟨Z553,Z3994,Z553,Z553⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1493,Z2434,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3732,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1614,(R u120 Z2783 120)⟩,⟨⟨(R u1 Z389 1),Z3928,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1117,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨(R Z595 u108 108),Z4034,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u121 Z1274 121),Z2214,(R Z3235 u64 64)⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,Z1509,(R (R Z2487 u108 108) u110 110),Z3452⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3810,(R u100 Z185 100),(R u100 Z185 100)⟩,Z964,Z1649,Z2817⟩,⟨⟨(R Z462 u42 42),Z3950,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1145 7),(R u101 Z1938 101),(R u57 Z3015 57)⟩,⟨⟨Z638,Z4055,Z638,Z638⟩,Z1361,(R u37 Z2291 37),Z3294⟩,⟨Z797,Z1536,(R Z2562 u58 58),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1565,(R Z2641 u116 116)⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u116 116),(R u100 Z1751 100),(R u120 Z2901 120)⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,Z1196,(R u120 (R u100 Z2054 100) 120),(R u57 Z3118 57)⟩,⟨⟨(R Z701 u110 110),Z4089,(R Z701 u110 110),(R Z701 u110 110)⟩,(R (R Z1443 u90 90) u124 124),Z2411,Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,Z1591,(R u101 Z2742 101)⟩,⟨⟨Z360,Z3907,Z360,Z360⟩,(R Z1075 u69 69),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2930 121)⟩,⟨⟨(R Z569 u28 28),Z4001,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1225,(R (R (R u106 Z2166 106) u108 108) u110 110),Z3193⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1497,Z2448,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R (R Z1631 u28 28) u64 64),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z418 65),Z3936,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,(R u101 Z1895 101),(R u121 Z2977 121)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R u121 Z1280 121),(R Z2220 u108 108),Z3247⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,(R u26 Z1513 26),(R u121 Z2516 121),Z3458⟩⟩,⟨⟨⟨Z284,Z3824,Z284,Z284⟩,Z971,Z1655,(R u120 Z2833 120)⟩,⟨⟨Z477,Z3955,Z477,Z477⟩,(R u71 Z1158 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121)⟩,⟨⟨(R Z651 u69 69),Z4060,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1365 u28 28),(R Z2325 u110 110),(R u120 Z3304 120)⟩,⟨Z801,Z1546,(R Z2567 u58 58),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,Z1571,(R Z2645 u116 116)⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u106 Z1755 106),(R u120 Z2909 120)⟩,⟨⟨Z532,Z3984,Z532,Z532⟩,Z1209,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,Z1461,Z2418,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1597,Z2762⟩,⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1098,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2934 121)⟩,⟨⟨Z574,Z4006,Z574,Z574⟩,Z1229,Z2170,(R Z3207 u110 110)⟩,⟨⟨(R u71 Z748 71),Z4130,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u26 Z1501 26),(R Z2460 u64 64),Z3433⟩⟩,⟨⟨⟨Z153,Z3763,Z153,Z153⟩,Z947,Z1637,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z431 65),Z3940,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1127,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4044,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u60 Z2233 60),Z3258⟩,⟨⟨Z785,Z4167,Z785,Z785⟩,(R u26 Z1517 26),(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨Z290,Z3837,Z290,Z290⟩,(R Z991 u28 28),(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120)⟩,⟨⟨(R Z487 u90 90),Z3961,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),(R u60 Z3060 60)⟩,⟨⟨Z665,Z4066,Z665,Z665⟩,Z1384,Z2345,(R Z3313 u124 124)⟩,⟨Z805,(R Z1552 u90 90),(R Z2590 u116 116),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z814 1),Z1557,Z2601⟩,⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1001,(R u101 (R u65 Z1698 65) 101),Z2858⟩,⟨⟨Z512,Z3969,Z512,Z512⟩,Z1177,(R (R Z2034 u36 36) u56 56),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z679,Z4073,Z679,Z679⟩,Z1392,Z2388,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,Z1583,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z337 7),Z3898,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1054,(R Z1788 u36 36),(R u57 Z2922 57)⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,(R u120 Z1217 120),(R u121 (R u106 Z2100 106) 121),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z720 7),Z4102,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,Z2430,Z3384⟩⟩,⟨⟨⟨Z87,Z3725,Z87,Z87⟩,(R Z915 u90 90),Z1605,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z370 71),Z3925,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1110,(R u37 Z1880 37),(R u121 Z2939 121)⟩,⟨⟨Z586,Z4012,Z586,Z586⟩,(R u57 (R u26 Z1245 26) 57),Z2193,(R Z3232 u64 64)⟩,⟨⟨Z761,Z4145,Z761,Z761⟩,(R u26 Z1506 26),(R (R Z2484 u108 108) u110 110),Z3445⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3780,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,Z1644,Z2799⟩,⟨⟨(R u26 Z452 26),Z3946,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1137 7),(R u101 Z1934 101),(R u57 Z3011 57)⟩,⟨⟨Z631,Z4051,Z631,Z631⟩,Z1341,(R u37 Z2281 37),Z3263⟩,⟨Z794,Z1530,Z2545,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1562,Z2632⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1017,(R (R Z1734 u36 36) u42 42),(R u120 Z2894 120)⟩,⟨⟨Z520,Z3974,Z520,Z520⟩,Z1187,(R u120 Z2051 120),(R u57 Z3111 57)⟩,⟨⟨Z690,Z4083,Z690,Z690⟩,Z1428,Z2404,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z882 26),Z1588,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u100 Z1848 100),(R u57 Z2927 57)⟩,⟨⟨Z555,Z3997,Z555,Z555⟩,Z1222,(R u106 Z2163 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1494,Z2435,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R Z1627 u28 28),Z2784⟩,⟨⟨(R u1 Z392 1),Z3929,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1119,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨(R Z596 u108 108),Z4035,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u121 Z1276 121),(R Z2217 u108 108),(R Z3236 u64 64)⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1510,Z2488,Z3454⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3820,(R u100 Z186 100),(R u100 Z186 100)⟩,Z966,Z1652,Z2824⟩,⟨⟨Z467,Z3952,Z467,Z467⟩,(R u7 Z1146 7),(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨⟨Z641,Z4057,Z641,Z641⟩,(R Z1362 u28 28),(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨Z798,Z1540,(R Z2563 u58 58),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z851 65),Z1566,(R Z2642 u116 116)⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u116 116),(R u106 (R u100 Z1752 100) 106),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,Z1199,(R u100 Z2055 100),(R u121 Z3132 121)⟩,⟨⟨(R Z702 u110 110),Z4090,(R Z702 u110 110),(R Z702 u110 110)⟩,(R (R Z1444 u90 90) u124 124),Z2412,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1592,Z2748⟩,⟨⟨(R u71 Z361 71),Z3908,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1076,(R (R u100 Z1867 100) u116 116),(R u121 Z2931 121)⟩,⟨⟨(R Z571 u28 28),Z4002,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u120 Z1226 120),(R (R u106 Z2167 106) u108 108),Z3202⟩,⟨⟨(R u71 Z742 71),Z4123,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1498,(R Z2456 u64 64),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R (R Z1632 u28 28) u64 64),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z421 65),Z3937,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1124,(R u101 Z1896 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z605,Z4040,Z605,Z605⟩,(R Z1282 u90 90),(R Z2221 u108 108),Z3251⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1514,(R u121 Z2519 121),Z3469⟩⟩,⟨⟨⟨Z285,Z3825,Z285,Z285⟩,Z974,Z1656,(R u120 Z2834 120)⟩,⟨⟨(R u106 Z479 106),Z3958,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121)⟩,⟨⟨Z652,Z4063,Z652,Z652⟩,(R Z1366 u28 28),Z2332,(R u120 Z3305 120)⟩,⟨Z802,(R Z1547 u90 90),Z2586,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z866 26),Z1579,Z2646⟩,⟨⟨(R u71 Z330 71),Z3885,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u106 Z1756 106),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z535,Z3985,Z535,Z535⟩,Z1210,(R u57 Z2080 57),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z707 7),Z4094,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1469,Z2420,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1598,Z2770⟩,⟨⟨(R u71 Z366 71),Z3919,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,(R u37 Z1873 37),(R u121 Z2935 121)⟩,⟨⟨Z575,Z4007,Z575,Z575⟩,Z1235,Z2171,(R Z3208 u110 110)⟩,⟨⟨(R u71 Z749 71),Z4131,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1502,(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3764,(R Z163 u36 36),(R Z163 u36 36)⟩,Z948,Z1638,(R u120 Z2795 120)⟩,⟨⟨Z436,Z3941,Z436,Z436⟩,Z1128,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z625 u5 5),Z4045,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u60 Z2242 60),Z3259⟩,⟨Z787,(R u26 Z1518 26),(R u121 Z2532 121),Z3503⟩⟩,⟨⟨⟨Z293,Z3841,Z293,Z293⟩,(R Z992 u28 28),(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120)⟩,⟨⟨Z493,Z3963,Z493,Z493⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z673,Z4068,Z673,Z673⟩,Z1388,Z2349,Z3317⟩,⟨Z806,Z1553,(R Z2591 u116 116),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2391772 ok2391772)
