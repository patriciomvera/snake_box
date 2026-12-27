import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (lf 1026915284114751620) (lf 778319) (lf 69827243663455)) (node (node (lf 1302673) (lf 1695939) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 123709622509721) (lf 3309861)) (node (node (lf 84023517546408279781031942) (lf 139653278580836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341787) (lf 15772475619) (lf 3359063)) (node (lf 14966595743) (lf 565315) (lf 69826572574767) (lf 11543830572))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (lf 15637717129) (lf 123709085524113) (lf 140203706269886)) (node (node (lf 5436219409) (lf 17047249022) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497320592) (lf 1794139) (lf 3506485)) (node (lf 10330428900450345598996) (lf 1423172670513840156) (lf 1044961022799544484) (lf 3490145)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 62129856716849) (lf 14228185172))) (node (node (node (lf 1105927) (lf 139650191573046) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 8043744303020015894674) (lf 3178761)) (node (node (lf 10403111059) (lf 15034081376) (lf 10403111059) (lf 10403111059)) (lf 3825623077) (lf 123159933780124) (lf 3473729)) (node (lf 1269787) (lf 106115691405487) (lf 136905372803303) (lf 3342703)) (node (lf 106113677893777) (lf 1646665) (lf 1007699) (lf 94568200896536))) (node (node (node (lf 110511187370117) (lf 13087801408) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 122610110881991) (lf 3326231)) (node (node (lf 5704425477) (lf 136353669906516) (lf 5704425477) (lf 5704425477)) (lf 93696104730988573316399126) (lf 8265145767599913156766) (lf 3162443)) (node (lf 10805813403) (lf 9371810785588483047582) (lf 13355992209000575549482) (lf 3187075)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 2039929) (lf 139648178307096)))) (node (node (node (node (lf 548899) (lf 105564659515436) (lf 548899) (lf 548899)) (lf 12282290339) (lf 1827023) (lf 69826438225983)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 123709622493385) (lf 3326247)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 104466155454634) (lf 1876069) (lf 3539287)) (node (lf 12819095703) (lf 1614019) (lf 140203907735787) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 12214362166) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 1080987069898670224) (lf 3227907)) (node (node (lf 11879456905) (lf 117661166649416) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 1827035) (lf 3424567)) (node (lf 88520954929301) (lf 35738356211743) (lf 1044962122311188646) (lf 3391845)) (node (lf 53330676293657) (lf 125908377182341) (lf 1657386792661942320) (lf 15033491552))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 1417261) (lf 186922681647124) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1884367) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 466965) (lf 69825498701911) (lf 3178821)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 16712016103) (lf 3457393)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 679987) (lf 10201096216))) (node (node (node (lf 13490069641) (lf 116561118134336) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 122609976533143) (lf 3473689)) (node (node (lf 117108525703317) (lf 15436791894) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 193520556818512) (lf 3293515)) (node (lf 720662262378037388) (lf 4362592305) (lf 16040943787) (lf 3359103)) (node (lf 1351717) (lf 12175328519692063703106) (lf 1693419988264484920) (lf 105563585773596)))) (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 62128917192781) (lf 14093884496544365527102)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 136903762026649) (lf 3522861)) (node (lf 118209782145171) (lf 532539) (lf 57731139018789) (lf 3244383)) (node (lf 18144022470681) (lf 1613893) (lf 140203773485287) (lf 1105987))) (node (node (node (lf 10000343173) (lf 13893025846) (lf 10000343173) (lf 10000343173)) (lf 58826892337187) (lf 5704933395) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 131954818023496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 14967070875) (lf 3178813)) (node (lf 119307280507017) (lf 34638576148511) (lf 66528037642341) (lf 3211625)) (node (lf 88521357631641) (lf 1026937276495052932) (lf 16175194289) (lf 1884295))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 792728653582860428) (lf 14564368595) (lf 3244303)) (node (node (lf 46731190509587) (lf 16644694136) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 120409073885339) (lf 105015911309487) (lf 16712081641) (lf 3252619)) (node (lf 1335331) (lf 114912455614601) (lf 1728691) (lf 13892780056))) (node (node (node (lf 9887797112474236461060) (lf 15436611648) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 999917878962077846) (lf 3195163)) (node (node (lf 17044108140563) (lf 125359358771296) (lf 17044108140563) (lf 17044108140563)) (lf 3825655833) (lf 123710025179297) (lf 3342673)) (node (lf 2080595991) (lf 11806208975238511067168) (lf 1925293) (lf 3473791)) (node (lf 6778363941) (lf 1925315) (lf 2040024) (lf 10469629980)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 11208532105) (lf 62128917192721) (lf 17114710238)) (node (node (lf 3288473609) (lf 16107724912) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 9150593986187843240136) (lf 3375413)) (node (lf 7896026205551422750854) (lf 532525) (lf 1603336999258325028) (lf 3375457)) (node (lf 53330676293663) (lf 55530236715013) (lf 9372026984762365821102) (lf 1695751))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609451) (lf 14295916691) (lf 3449251)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 1794205) (lf 3350935)) (node (lf 972865490711134356) (lf 69823216672815) (lf 1621357445551784008) (lf 3457387)) (node (lf 123708011454623) (lf 127008023060679) (lf 974947) (lf 16644104312))) (node (node (node (lf 9740205138888510980100) (lf 131953878499386) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154468903) (lf 12618104422856248672326) (lf 3358995)) (node (node (lf 1677893637) (lf 123159530176596) (lf 1677893637) (lf 1677893637)) (lf 93696104730989123407855654) (lf 140202833862871) (lf 3408201)) (node (lf 1286173) (lf 140200551866527) (lf 1925227) (lf 3449251)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 8121147447) (lf 125354526933016))) (node (node (node (lf 94567664820356) (lf 13422362691) (lf 94567664820356) (lf 94567664820356)) (lf 62125695688749) (lf 136903762043093) (lf 3522847)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 4362543129) (lf 7181475939) (lf 3424597)) (node (lf 6375858207) (lf 106115624206496) (lf 131957100675244) (lf 10201653272)) (node (lf 15369281699) (lf 5167947789) (lf 8523833435) (lf 123155772080156))))) (node (node (node (node (node (lf 548869) (lf 139648446742556) (lf 548869) (lf 548869)) (lf 1368103) (lf 909391) (lf 69827243663423)) (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 136903762043081) (lf 3211559)) (node (node (lf 100615582834835) (lf 16108011632) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124557991190806554) (lf 15504007331) (lf 3408215)) (node (lf 10671579287) (lf 581699) (lf 69826438324271) (lf 12214255623))) (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (lf 96768164659336) (lf 132505178546321) (lf 3162371)) (node (node (lf 9731940489) (lf 13422420040) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 8255168603) (lf 3522869)) (node (lf 10330428896601853558792) (lf 1564735) (lf 131407143297191) (lf 3514795)) (node (lf 53330676293661) (lf 125908377215173) (lf 62129454063665) (lf 14362001415))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 1744981) (lf 3211529)) (node (node (lf 12013723795) (lf 15301640271) (lf 12013723795) (lf 12013723795)) (lf 3825623061) (lf 1826911) (lf 3506497)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 132506789404873) (lf 3375473)) (node (lf 123708011454621) (lf 44535120453701) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 13490004101) (lf 109964048269376) (lf 13490004101) (lf 13490004101)) (lf 91277957943850287122169894) (lf 122610110881943) (lf 3375385)) (node (node (lf 86321931657363) (lf 139652204838996) (lf 86321931657363) (lf 86321931657363)) (lf 855784546461073558) (lf 9371954918371161129118) (lf 3195211)) (node (lf 10537361549) (lf 9371806279240076607646) (lf 1958123) (lf 3219847)) (node (lf 12013854883) (lf 745549) (lf 206716307161192) (lf 94568469331996)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 1958095) (lf 14093884496544902529118)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 136904298930389) (lf 3195179)) (node (node (lf 118209782161559) (lf 139654083887216) (lf 118209782161559) (lf 118209782161559)) (lf 104466155454618) (lf 57731139264581) (lf 3359067)) (node (lf 14966579351) (lf 1630403) (lf 140203907735783) (lf 12885426183))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 1728595) (lf 3252619)) (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (lf 417811) (lf 1794259) (lf 3506487)) (node (lf 84122774184073) (lf 69823350956087) (lf 1071984270166769830) (lf 3424613)) (node (lf 53330676293649) (lf 1026937276696404162) (lf 13577312605488242360368) (lf 15301640199))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 1531270608053633044) (lf 3244301)) (node (node (lf 1220629) (lf 16107044943) (lf 1220629) (lf 1220629)) (lf 3825508373) (lf 53332690001951) (lf 3195205)) (node (lf 87421711769747) (lf 140200686117047) (lf 15638257865) (lf 3482023)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 13651140118577370775602) (lf 13087473688))) (node (node (node (lf 13490135177) (lf 117660629778496) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 999917878962176198) (lf 3490073)) (node (node (lf 117108257235077) (lf 131955757547606) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 193520556818464) (lf 3342667)) (node (lf 2214846487) (lf 4362592289) (lf 15772442795) (lf 3383707)) (node (lf 3020202019) (lf 1794255) (lf 206716307046456) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 53331750395921) (lf 14093884494345342271550)) (node (node (lf 1140957193) (lf 1884227) (lf 1140957193) (lf 1140957193)) (lf 11879686289) (lf 123709622395033) (lf 3457327)) (node (lf 118209782210711) (lf 4362559517) (lf 1603338648727339076) (lf 3277151)) (node (lf 53328528793629) (lf 46734412161093) (lf 140203773485231) (lf 1597575))) (node (node (node (lf 11074084997) (lf 116560447045686) (lf 11074084997) (lf 11074084997)) (lf 58827831894059) (lf 6107619411) (lf 3326211)) (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 14698569883) (lf 3244349)) (node (lf 119307280490633) (lf 69823216705591) (lf 62129454227529) (lf 3359083)) (node (lf 106113677910173) (lf 1630279) (lf 16174948529) (lf 16107044871))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14564368533) (lf 3260687)) (node (node (lf 5704425491) (lf 17046683727) (lf 5704425491) (lf 5704425491)) (lf 34638307680279) (lf 105785658223678075989245982) (lf 3260743)) (node (lf 120409073868947) (lf 105015911309471) (lf 16175145161) (lf 3375481)) (node (lf 2617548835) (lf 128107668906181) (lf 15168323762) (lf 116558433779736))) (node (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 999917328870719638) (lf 3244315)) (node (node (lf 30238247673875) (lf 15436873824) (lf 30238247673875) (lf 30238247673875)) (lf 8120639543) (lf 15101272225) (lf 3277139)) (node (lf 6375596059) (lf 106115624206496) (lf 1974501) (lf 3506559)) (node (lf 6778298373) (lf 1925339) (lf 16712007896) (lf 13892812828)))) (node (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (lf 15637733541) (lf 101553310987325458780586000) (lf 17114710206)) (node (node (lf 5435957257) (lf 16643981379) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 9150593986187843240088) (lf 3391797)) (node (lf 1253401) (lf 532509) (lf 1603338648727093284) (lf 3408225)) (node (lf 18143888220177) (lf 55531042086981) (lf 1974385) (lf 1105999))) (node (node (node (lf 13221666949) (lf 15436529718) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 14698602707) (lf 3514795)) (node (node (lf 82814444134824463330082835) (lf 14362001487) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824099) (lf 1843413) (lf 3375425)) (node (lf 972861642219094152) (lf 69823216672799) (lf 136904835916005) (lf 3211631)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 974931) (lf 17046683655))) (node (node (node (lf 84122371432581) (lf 136351925076026) (lf 84122371432581) (lf 84122371432581)) (lf 4228243499) (lf 12618104422856248672278) (lf 3211543)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407855638) (lf 140202833862815) (lf 3424585)) (node (lf 18143888236565) (lf 140200551833775) (lf 7449960547) (lf 3473785)) (node (lf 87650737709102135901454371) (lf 8560226109437932765320) (lf 8523800663) (lf 15436283928))) (node (node (node (lf 253959) (lf 13423370312) (lf 253959) (lf 253959)) (lf 62126769446959) (lf 119311441764505) (lf 3178785)) (node (node (lf 47832447049751) (lf 15436906596) (lf 47832447049751) (lf 47832447049751)) (lf 8120705081) (lf 6778806307) (lf 3473749)) (node (lf 86441664369572614550798358) (lf 106115624206496) (lf 1957999) (lf 10469212167)) (node (lf 11611185285) (lf 1695823) (lf 8523833403) (lf 125354795368476))))) (node (node (node (node (node (lf 286727) (lf 100067101294636) (lf 286727) (lf 286727)) (lf 30239724199971) (lf 1712335) (lf 69827243532351)) (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 11216124826914795126800) (lf 119311441666201) (lf 3227943)) (node (node (lf 118207768879251) (lf 16644882552) (lf 118207768879251) (lf 118207768879251)) (lf 105015911276699) (lf 15772442787) (lf 3424599)) (node (lf 12819095707) (lf 680003) (lf 13503521126143666798638) (lf 12214919222))) (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 127555161342116) (lf 1080987069898670280) (lf 3187075)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 450611) (lf 6376087579) (lf 3359031)) (node (lf 10330428900450345598984) (lf 69823350956091) (lf 1071984270166999238) (lf 3539297)) (node (lf 35736342700049) (lf 117111478853765) (lf 1657386792662138960) (lf 14362402902))) (node (node (node (lf 188423) (lf 12482797626) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 46734814781461) (lf 3227913)) (node (node (lf 14161207443) (lf 15302516836) (lf 14161207443) (lf 14161207443)) (lf 417829) (lf 53332690034775) (lf 3522881)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 16175145191) (lf 3408241)) (node (lf 106113677861009) (lf 40136939708425) (lf 811091) (lf 102264782405656))) (node (node (node (lf 10268844169) (lf 12885549120) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 119311441649815) (lf 3408153)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 104465887019174) (lf 1843297) (lf 3244363)) (node (lf 10805813397) (lf 1581121) (lf 1925347) (lf 3277179)) (node (lf 15235113123) (lf 876621) (lf 1693419988264484920) (lf 100066027552796)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 1712209) (lf 14093884496544902529086)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 16174686383) (lf 123709622493337) (lf 3244331)) (node (node (lf 100615985488019) (lf 139654620758136) (lf 100615985488019) (lf 100615985488019)) (lf 104466155389082) (lf 57731139264549) (lf 3162463)) (node (lf 14966841503) (lf 1728707) (lf 132507192058031) (lf 12886007872))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 5839167571) (lf 3260675)) (node (node (lf 11879587985) (lf 125357748158536) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 1794203) (lf 3522871)) (node (lf 119307280507029) (lf 69823350956079) (lf 1071983720075411622) (lf 3457381)) (node (lf 87045020344130017658339344) (lf 954873085387358340) (lf 1657386792259289136) (lf 15301927012))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 11068262641749675245580) (lf 1531270608053633044) (lf 3162383)) (node (node (lf 1677893651) (lf 16107823216) (lf 1677893651) (lf 1677893651)) (lf 303125) (lf 69825498701855) (lf 3227973)) (node (lf 102815008792731) (lf 140200686117039) (lf 16712016101) (lf 3359091)) (node (lf 8264866511433774596240) (lf 12101532530700077023240) (lf 1859795) (lf 109961363914776))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 999917878962176150) (lf 3522841)) (node (node (lf 954848892909928580) (lf 136353804124246) (lf 954848892909928580) (lf 954848892909928580)) (lf 855784546461073558) (lf 1585320401457250336) (lf 3178833)) (node (lf 4228128799) (lf 4362477601) (lf 1974507) (lf 3408255)) (node (lf 6778298403) (lf 1925327) (lf 16712007896) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 62128917192777) (lf 115457101795695841518534718)) (node (node (lf 5435957261) (lf 1884355) (lf 5435957261) (lf 5435957261)) (lf 16174686381) (lf 136904298930329) (lf 3178801)) (node (lf 6715326495144419672198) (lf 483373) (lf 1603338648727339044) (lf 3318163)) (node (lf 35736342749209) (lf 55530505183301) (lf 140203773452463) (lf 13422362631))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (lf 10994520702001000833058) (lf 102157552558725185994768402) (lf 3350935)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 1843419) (lf 3326269)) (node (lf 720660063086346376) (lf 69823216705583) (lf 66527500738633) (lf 3391851)) (node (lf 106113677910169) (lf 12027628456416746422278) (lf 1085498367650955440) (lf 16107233392))) (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 972894631594852500) (lf 3293455)) (node (node (lf 1946361877) (lf 17047347326) (lf 1946361877) (lf 1946361877)) (lf 34638307581975) (lf 123710025195735) (lf 3342663)) (node (lf 981871590655615122) (lf 140200551866551) (lf 16712016073) (lf 3408249)) (node (lf 2885984291) (lf 128107668971721) (lf 8523817079) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 123709622509781) (lf 3277083)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 1013431976446263456) (lf 3375445)) (node (lf 4228112407) (lf 12953567408) (lf 1974445) (lf 3539327)) (node (lf 10773348923200854310916) (lf 128657491869890) (lf 16712007896) (lf 116558702215196)))) (node (node (node (node (lf 1597603) (lf 15436447788) (lf 1597603) (lf 1597603)) (lf 15637815463) (lf 101553901283135817486237712) (lf 17114579134)) (node (node (lf 3288604689) (lf 16644595832) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 9150593986187843141784) (lf 3424565)) (node (lf 18143619768341) (lf 4362444829) (lf 15369789637) (lf 3440993)) (node (lf 35736342732825) (lf 55531042021381) (lf 62129856913489) (lf 1695879))) (node (node (node (lf 13221798021) (lf 131953610063926) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 14430134419) (lf 3547567)) (node (node (lf 10134659219) (lf 14362992726) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 1843357) (lf 3408193)) (node (lf 972865490711134344) (lf 96111964126363120197550110) (lf 128108608659657) (lf 3285391)) (node (lf 106113677893785) (lf 8486430125394151096454) (lf 974899) (lf 17046757502))) (node (node (node (lf 9731907717) (lf 139650460008506) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 12618104419007622332438) (lf 3227927)) (node (node (lf 5704458261) (lf 15436775508) (lf 5704458261) (lf 5704458261)) (lf 93696104703966975552176150) (lf 140202699612375) (lf 3457353)) (node (lf 2214830101) (lf 140200551833759) (lf 8255299691) (lf 3506553)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 8523800631) (lf 131951596797976))) (node (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 123709622509769) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 131956697071716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639513) (lf 15504023779) (lf 3490133)) (node (lf 10805829783) (lf 12953452704) (lf 69826572574827) (lf 10470088732)) (node (lf 15369347237) (lf 663631) (lf 13946306040904549089338) (lf 15436316700))))) (node (node (node (node (node (lf 548883) (lf 102266124582956) (lf 548883) (lf 548883)) (lf 1324083581831888902) (lf 1695943) (lf 69826975096895)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 136903762043033) (lf 3309863)) (node (node (lf 100615985504407) (lf 17047535742) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 8634112179769926238370) (lf 3490135)) (node (lf 14966579355) (lf 811075) (lf 132507192090855) (lf 12482723847))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 1044931881714614408) (lf 1080978823360086160) (lf 3195139)) (node (node (lf 10805715081) (lf 116561655005256) (lf 10805715081) (lf 10805715081)) (lf 483379) (lf 12765696389844703002650) (lf 3408183)) (node (lf 10330428900450345582600) (lf 35738356211759) (lf 1071984270166999206) (lf 3375461)) (node (lf 53328528744465) (lf 125907571875973) (lf 1657386792662138928) (lf 15033171975))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 186922681647172) (lf 3326217)) (node (node (lf 14161240211) (lf 1884239) (lf 14161240211) (lf 14161240211)) (lf 417813) (lf 69825498701915) (lf 3547567)) (node (lf 10404369013426501156891) (lf 106115691372719) (lf 136904835915977) (lf 3441009)) (node (lf 123705863905425) (lf 44535120437257) (lf 811059) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 13893107776) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 118211661586583) (lf 3424537)) (node (node (lf 86321931657349) (lf 125358687682646) (lf 86321931657349) (lf 86321931657349)) (lf 104465887019158) (lf 53332689952801) (lf 3260747)) (node (lf 10537312397) (lf 4362592313) (lf 1925291) (lf 3416479)) (node (lf 8338730055520019054755) (lf 876635) (lf 206716307161144) (lf 102265050841116)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 53331750395977) (lf 14093884496544902398014)) (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607919) (lf 119311307448473) (lf 3309867)) (node (lf 118208171532435) (lf 102816283967642) (lf 55531981545509) (lf 3211615)) (node (lf 1318945) (lf 1859779) (lf 140203907735727) (lf 1597447))) (node (node (node (lf 9463472261) (lf 12214460470) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 6107603027) (lf 3285391)) (node (node (lf 14027202705) (lf 15436677192) (lf 14027202705) (lf 14027202705)) (lf 3691405347) (lf 14967070931) (lf 3359035)) (node (lf 119307817394327) (lf 69823350956063) (lf 1908841) (lf 3539301)) (node (lf 87046201075363972919820304) (lf 1026930679425286276) (lf 16175194321) (lf 1884167))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 11611185293) (lf 186922681532436) (lf 3211535)) (node (node (lf 46730922074131) (lf 16643981391) (lf 46730922074131) (lf 46730922074131)) (lf 1387139474911428628) (lf 69825364451415) (lf 3211591)) (node (lf 102814874558611) (lf 140200686117023) (lf 15638241481) (lf 3391859)) (node (lf 8265006124671624773776) (lf 12101532530700077006856) (lf 1859763) (lf 10201194520))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 972895731106496662) (lf 3162395)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 4362543159) (lf 193520556703776) (lf 3211601)) (node (lf 6375612447) (lf 35737953509409) (lf 1925349) (lf 3441023)) (node (lf 3020201989) (lf 1794243) (lf 2040040) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 53331750363153) (lf 140203773386943)) (node (node (lf 2214731785) (lf 16107044931) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 136903761928345) (lf 3309873)) (node (lf 7895918115861830975622) (lf 483357) (lf 13134550210374361710628) (lf 3342687)) (node (lf 53328528793625) (lf 55531042054213) (lf 8855513644349823500462) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 14430150867) (lf 3416479)) (node (node (lf 1812111379) (lf 14227767375) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 1794261) (lf 3277119)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 66528037642313) (lf 3441003)) (node (lf 123705863954585) (lf 12027664488512300269574) (lf 1007735) (lf 16643981319))) (node (node (node (lf 9739988966106397196292) (lf 15436562490) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 1761367) (lf 3326223)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 93694038668630720082395158) (lf 140202833862875) (lf 3375433)) (node (lf 981886983952621714) (lf 140200551866543) (lf 9150666052579048063176) (lf 3424633)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 8121147479) (lf 123155503644696))) (node (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 119311441764553) (lf 3522845)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 1859683) (lf 3391829)) (node (lf 6375596055) (lf 12953567392) (lf 1876141) (lf 10200743943)) (node (lf 11611185315) (lf 5436448837) (lf 8523833451) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 131952938975276) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637733513) (lf 132506252353737) (lf 140203706269886)) (node (node (lf 5436088337) (lf 17046683715) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 9150593986187708924056) (lf 3473717)) (node (lf 31338296188937) (lf 368669) (lf 15638241477) (lf 3473761)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 62129856913457) (lf 14227767303))) (node (node (node (lf 7231862348606289805445) (lf 136351656640566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 14698569875) (lf 3383707)) (node (node (lf 12013707411) (lf 15033172047) (lf 12013707411) (lf 12013707411)) (lf 837769598262853778) (lf 1745053) (lf 3440961)) (node (lf 972865490711117960) (lf 106115691405495) (lf 15638257893) (lf 3309935)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 1007715) (lf 85772107743256))) (node (node (node (lf 10268778629) (lf 12885450816) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 12618104422856248573974) (lf 3277079)) (node (node (lf 5704491029) (lf 131955623329876) (lf 5704491029) (lf 5704491029)) (lf 93696104730989123407757334) (lf 140202699579551) (lf 3490121)) (node (lf 10477894764999764770828) (lf 9371810785588751483038) (lf 7449960491) (lf 3539321)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 7986667575) (lf 136349643374616))) (node (node (node (lf 1187975) (lf 1597519) (lf 1187975) (lf 1187975)) (lf 62125695672337) (lf 136904298930391) (lf 3359011)) (node (node (lf 84023517438318590189256710) (lf 136354743648356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 15369789603) (lf 3539285)) (node (lf 12819112095) (lf 1597507) (lf 62129856929839) (lf 11543085063)) (node (lf 15369281669) (lf 647239) (lf 2089087) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a864a384488beb15442fa46eb8dd60fa254fc2a505b919ae33587230eba179a54ec4170799268617482e704e2268254dc5cd0a5925e620a85eb12f21d5a54cc2fd01ba049a54bc42d072e112c396c72d0a252a5603583dc952717042244a9181ea03cc4974a8f854a0b3a37bc415079d1a6e34d86f7151b0b3c2e48448951711fc2f849cf8906273a544c0f70bbe0b6a4b1c20912c51a5614b8289011d0a0e141869500f92a1e0cf84ee94bf1c7439446678eb2199a336c53114be0b3a31ec63d0cd9193e327807c8d4b01f437687610c9918fe352863f150b1d4c2f34a8384220b92540c5d7085a17a453fc97d08911ca620a84ee8c6f1ca431b87550bd216e42dd85170e5a112a53ec11105d129ee2ec88408dcb1b941f447298dee1ca44c44987930e29ba4a4c9490ded29e6216844694ef0e5c299851a94eb06a40904a5981822962539c0df14dd26264c4851694e30e5c4c94a6f872e113a536c4870be129ae1c8844e94d303bc1734a67892a17c2532c1e9059d298e188885c94c303742254a5f8d3618dc3aa85ea94bb0c5c42e4a5b82160b9a373c20905c918be1f4862f0dcd29660c1815694af17ac52ac1210eba294e391866a94a30e9c2904a4f946e07fc1148521006a0eb24a2c1b71289293608582e88a7b13f41dc853d0a51292e297851b03e2152440e4a498a7e0892523c045008e0b72380c76b0e01291615a833f0615290e2b383f4948312b40aa4a3f838a0a641bd46b78ca61cf435b4a3d83fe08a251dc181015a023a51cc4fd074614f42904a3783fe0ea42904a358baa179a519c5870a02149226ac4d5146310ec2354a2b820e023a146c28d011d289e5158a270ffd28ae2f5852f0a6214dc3fd87fd0fde13f42f385d70bb21fdc3f283b9042214a2513c5eb144e1fbc51585e6945f03ac22a4a2d80c20e941ee4a2b8a5e17542eb85d910061ff43fb87e50b1628a61dc82110a55289e2f5852f0a6a1fec3fe85e709fa17542ec88030fca162c512c2110a4d0a7e14f828f011d288e211808e944317542f246e1815a09a404746258c4a1b841f44a1f821626f250ec7630c4d286e1408a19883216b250bc3bf0a960eea50ac5630b3209d4137830894270ee44de85cd0a51284604c809706e1283e2ad8512830f061c25884e28c2710b422d46118c2616dc3084a0d8b7a170c3074a0b8bd6179c29a85d512012826139826904551be63ac86f8940f0a444f54a058bba0ccc16d4a0383920df2500c9f913ca023a4fcc23b13f127fe145837304e208aa4fec3b908e527ee37183e893f30d4418449f78a9621c24fac825062a20124f9c35706b2023a4f8c86f0ae621ca4f7c4d90c3927b6437853110e527ae0fb822293d308f418749e7856a27960a68353061526b61a089ac93c7132430749e1850e023a4efc35505cd0b8e106835105c526762aa899c93bb0c7c410492b92561f8a4edc5d70bcd27662ec85e693af0c64188880693ab0ddc4e9c34d069e023a4e8c33f05cd273e2aa85f2939b083404749cb928e112a4e4c28d0455271e18c8820938b13f429049c38b5618e63a386390eae178a4e0c211045126fe2c5861a8da71cf436949bd877211ba4ddc37d02fe0dd24dcc3a30a4126de10482b705d126d62ec82a505e624f649e82ce93670a9417982ce93630d2c30d49af803e1bf61c4838b07b918ee37e85e30c761d724d6c343011d1cb6396874b0df526ae10689a9868e0baa4d3c209056e0b8a4d2c7290c6e1d542f149a384ce26860bf808e933f0a2c106822a933b125c2fa46778c7a19da3a2c6f70ece1d12491c9230e51266e145808e93331d144cbc7670e5126164c2844e83bb08b411581dd040126561d883dc92f313bc31c871c89ff173427f897908a9264e216844a932318e43ab85e6931f14c42f2498d877214a24c5c65b0ce31d8c33849898b8a112a4c3c4ef12bf257c37b498592fa17a24c1c98305220a54439498390120a6c40f4981891e039409d468b8ec61a2a4bfc291044525f64948754910b221400f497b8f4222e4047497981ca007a395c7590e55211e4238789003d25de24b848511d925d62a685f492e715342f749718c1625be3b4871892db061c0aa496b88f217c24b4c3330c1d259e09086a50ed6198a4b2c07d07d2193c3b186e292c70b941748189022d24ae2b8892a8e431c8c3904961892217ca4afc7670e35257621b846e8d5b18f4356495b834613aa3b4c76b0ed125663ac875692af13f429f852692ab060c060811492a7132427549518ede1aa63ac86a8929f116c4a6c76f0e0b1d6438246a38c7a1a8a4a5c43708d525263b38664928f24dc3504945838e023a3a6c74d0b95250e03e80590c9a1d8432046578daa18d603e86350cad25060f08216927f06e40e5808e927b1a8c2f4863d0ebd24ee1c8844a9273121c45449378c761bf249ac4910be124ce3b586a4926315442f7492f801601f431387630c9d18ae00586298c5618a2496c74b0e591b1631e86c4925712dc1fa49298ece1bda493c39b124b002c1f486290ea21b9234ec6390d3918ce00586350c65248e3b3875492431d9c34d46958c9a1d8434a491f8a8a0844115491d872e111a1f8c3f1003d246e2ef80f708b9246607d84cb0652245e22d85c905b5245620884ee922723ec2988902922320e4298883c921f1e143c682f50f71) (q (ReplayFast.packedGroup 6 0x227600e801b00261cda44cc9510c19151e2a384830bd91cfe03e873f0b09225620889649123002c34782368a8315042f741458036007438540b9817205144c580fe911b007400d88469113007400d87228ecb00743b24885898613aa252c4a50c51220600e801b0e79195e1ff8657076d21fe2ee82d890f7164429248618306030408c482b8c6a1c5a406c2b503ee082417482e5020e0d4404780650526088a3f6c29106e51f2e15e8b1f00351e8615e82bb07dd0aae15482ab0c551e763b5830a8c5f0ad41aa8308886b131c26486eb0c5e10d4319879389f61cea3c8c9ad011e0534186478f85760c3a3bec2a505b51de615282d88ed7054c1f74767917208f411f80130ecb006c3ac47638fe624aa3b0c5df1669007e3da801e8e971ea43a547498ef21d2239ec7b90e791ce63c287388e6f1e3439b47598f42221239ac7a50e691cce3d887328e471df439147158f5a1c52386c7bd0e191c2e3c0870a8e0f1e5c3834751880e285a1fac79d07e91ba63cd86e88d73010435c438b80a20e2a1bfc79106fd1d3e0278940877f101c1df43bb880e0eea1dec40707791bce3ce86f2876f0ffc1db43b587fe0ed21dbc383076d0ed61c183b487eb1e4c1fa401d803a0fd2009c01307e9006e00d83f4803f226400f474b911a007a3a4c7cb003d1cf644e801e8e7320ac00f473790c2007a39ac889003d1cce44a801e8e471fb400f47159122007a386c8a1003d1c2e406801e8e0f21ec00f46f39102007a374c87f003d1ae63c7801e87df0fbc00f438b8716007a1bfc37f003d0e361c6801e87130e2400f438f871e007a35ac6b90d691a2635c86888cc31ae433046478d72191a1f4c71507d101f638a807c80171c54005462d8e7a18b2342c7510d0919763a8865c8da31d4436846df8ec627ea313c7630c4d1b2e3b186ca8c9b1d84326466f8ec219ba363c7610e1905ee363817a8d231b1c34846db8eb21b6a2e5c7670b9519463b386508dbb1c8c38346938e461b7a32ac74b0ca9098e3a582628cff1d2c3a446798e961b7232cc76b0cb1129e3b584a683b71dac0ed40bb8ed602ea2fec7650bf9172e3a785ca8ac31cdc2b046598e66158232ac7390ac1194639a8560894f1c2c25344358de610d21f4c6e907d1098e349826283b719fc0ed417b8cf205ea05dc659017501f632a807c8c9b193403e46318ca201f2005c631001518b6316800a952301345724a4f808a2a4250ac013149d280615a8a0092571fb449549198bbe2462371c4030dc525e629b8978932b102c50a44ff871e13fa37ec6fd1329250e0218942957f154c55f4a2d891e28b250bc38b142d27e615a89f885c70ad41714a05855a281207ec04501f9081e0238206886b0e1421a441d87fa10721d0c38107411616201858489a7100426944d1880213421cfc381073d0166021805880af010c02b43b780920eda1dac0490769106e1fe841a8203011408040ff808a03fa370c40b0dc128ee2048a3a875b0e241d6406d809601b2213c405084d10a62028428884b10142124117809a045a08cc04d023104560268114928309ac4a045978816165a10bc04f042d138e20484e288830e3422043ab87120eaa1d7c389075d166620585988a0f0e3c28344e1881213821dfc38b077d0eee1c583ba877b0e2c1de4ac584de2b120c3c409030d2556026895496730d2c1bd4b378772149259ac42d01ee116a54ac3b91529287632f86538ca601f235bc00b143a196a19ec6b70679271629f89c48c4f189c0054b33848e0942598c05d04452cbe2618620965b1d6c496851a8d5f1dac35749a3815a268a4f0c29313c11d3603588628e771dac3a64673847a0c22314c145001618a433946e387d2161437187630e752cae3b487529653017c09e4b2782260b9a592c4a90c392c8e026804f05d92b264268ac896430ad458fc23f06112c761a582ea8d37037434d87670eaa179c2de85bb15420b3a58dc0e700be04d258cc5630c352c5e29a85e8962b019409a4b138a6e178a588c445088d19ee33d807c961f13a41e18458835b01f40d6867b8c9a1d8433d4b0d810602041b14b0b8812101427a4b09877211c235bc6b700f9194e39e865294f7175453d4b07895a0c2a582c5d70bb220d2581c85310ba13244284b0180ea05a257fc2f305fa1f0a57ec1fb04590ec61c483b095c32b841d883e095f7150c2c585b495f3063c1bc4af7877211aa555c42d1556179a222c5c5088a145a57ac10b08d92bce2168448939b0b9c172810713992bc6077813495df0c8c2bd860c95db06240474aeb895612a42354ae98baa241a573c10b090a01ac09e4ae586ee0df40c4899a95c70d241a3808e95c30e241c583d695bf0a644cd4add86b60d740474adb884213d256cc10b02792b5e380875295ab01940584ad381be2a02568c21d06e52b3e14c808e959b10b422e4acb882a16b251ec06314792b263c4808e958f03bc261846c85871724161844a958b15a41214ac383ee08f41284ac1847a079a55fc29d157b01a41154abb8866131422c46238ec2188c00546cd8ea21b3255cc2530b4d2ade1798826956b175c559c5310bc52ac606e80df03592abe035822a8eaf16ac3ab87590e8d2ab607981228c8b1d443224aab92fa111a554c58b0a49290e1c684ab14852a9e23784710876138a552c8ef0bbe2102551c29106e9) (ReplayFast.packedGroup 6 0x274c30d407980f205a233acbfb0bce216a2bfcbfb10b614d429b8bef10a9057e57d8c7b1445024e5fd885b17f2213c3c388451096024c0a4c57510b1024e06b85d905ee179c3af86a3136607b41528be90eb619fc3aa8997125219dc31e85311882320c311862d0c821bb433a8449089e10bc1cd8093033e066c0c8841b0afe1692049c1270242016407a80930292057a643c059190b026404d85ac9907176417b85e70eaa24a406b892a990306f41be4c5993620d2c1bb837518b21b822cbc4a9164a165c30c4c7f97f617ac42d4c7d89b2186263dc58b0c32063430d4c798136025c2764c7780d20f6a63ac415128531ce23c85f294770a6414589d306ee28ec30e4c7183160452637c1e90a4131b626c846b08e210f408a81890c3925be307896f09d52d365a6851298d7048c06780db0c4d22662ee85290a4a080c2bd88990ef131a63808acc98cf144c632cb4d0791318e05a862698c324a42234c5f8316046262ec053031e04d262dc4cb098a259262cc1810c39315e2c0857d12c931562ac892498a700c401c82288acf07ec03b824784a2159c1234c518a9214aa5e3cbc7079d313e34983ce989b302438d4c4b87260f22624c495186503f605a80fc988f03bc0c7813c988b2f5c4a6845e98870bd42f24c418a6e0e5c5308c3f8b8a144a61ec39710a9259e4b3877c9877139c2d54c398b4222542fb860c8d531aac35486dd0ede304a553c47108de2a9c2e8818d164d30de59e895f92be13aa4a7c2e505d20c8c077894f0c2130d60f88a768c9319343248070986715242f94c31882a13b2617c1a9082a0a0458fc371163e1b0a616c393170230ae4af8446983f17dc60f4c298b021842613c42d08b1309650682d8984708ac108885698430cb413d8370983f17e44b24c1d872a0f2260dc96f09d9306602982770445305e28085d2982b03ac22a8035027528be2fc860a874b0e94517489588322252609c45b0b82278a608c3b308bd303e2aa85ee981b15242f74c0b898618625fec84d17f93026494844897f72fec2f74bf78ada2fda2cbc34d0b2d301e2e08bd6978b10544c3c0d7033e261a4cdcc05178a2b8c0d9899b06e930160e08c0385320df2600c4b917e52ffe216844908b224a43814bfd897222325fdc54910ad122e24585f097f315c45fbc84d096e22325fac19f02412fce426856f11192fc627e852897df15cc42c4bed92662dbc52382dd05b218b40ba865f01fd2f9e23c894a84e709c4139861a84d709ac5f34beb81b2272c0938665124224a4167802d14c12fa60f982ce9397009401389ca8ce70aec3394bcf857a053c185476195122f3c3b04be783c2090a146c29d05192f96152832b05b5274615a89d09397272c1674be38da21b925f0ca530e42048456384ea97bf030c08c4a2b95c60b94173821514552f7615b82b907112f6e15782b10c4d2f661d185210b9a11525ebc5db0992182a5a8c5db0e021da422c8b510c152f562278b630726259223fc47f0bd92f4e225894902452f4628985c5088d2f3e36e86aa92e325c42744bcd81ba11225e5c8f3151623a25e4c111087a26f25e3c6790df52f165718376978710c42254bc190aa14f44244bbf86ee0df414b89d2977b2cac3074bbb82d605dc27542b3856613ec2e54331855a03d419845898b1218625dcc6e509f618aa5dbc5030426149a5dac3330c19160e2c1860c976709dc2d34bb18afa18325d7c3fd080213a25d6c3850702111a5d5ca470f052ea61fe84030b492e9e5a98b7b12c924ee065893a94ab29542f34ba580ee00fa198c33105b503c606780f114ad1a962d385ad04be1a9420d4ba38986183a3b2c8b90ec92e865ce8940973f15d45cd4b9d8ae62e6e466801d0026006c00f4941918a00740098940971315d45c44b998bae184a5cbc81f0ae6206a5cac33b0672193a5c9c1a109dd2b962d68ae50832193a2bfc6270c56193c2bf86e497232dbc1568828971f01140218124971b0ff420185aa97170fdc2274b898aee23f25c3c38d071e174a5c2c6eb0c4a18cc36482b30f260e825c1c3fd080213b25c0c41109d12dfe5b186530e262bcc2684b7d8c4e1a0a5bdc3850702112a387c6270e1e13425bcc19502ee0482253c42f098e129a5bbc42d08622dd635b810096bf17ec0bb8b5e96e7193c49586268cf705b40b7860e835f19ec0d74b71880610043054b6f870a0e1c39d4b6d8bf613345af4ae58b5a169c2088ae496d717ec19a85810c192da65b2851b07361b7a5b3c4ed0b4218425b2c4f90a292d8e217844896c315f42d34b5f866e183a5aec5db11d92d6e02981268ecb004c3b24b5986fa0ddc1a4869496ab2d544744b5781de0bb244ec86711392d562168b3c9113004c4444b53808a010c0914b41968211ba5a8c3b30af614925a7c32d065e18c25a6c9970db12d2e37d892d0a2d2d262fd832513c52d1e2b18596817b0b941748189017a045a5a2c1a9033a1fe25a1c831003a004c00d8738933314544cc85a69683044c59fc4e308d52cf606b8448967717ec4f14b358a4a14a41398598881f105c20789fa963f1c842774ae58afa1b7a550c3b30791278e2ed89e2953718c436883b4942f10b4550488d80262232440c013110127ee26384cd12c9262e54d8472817710c407980ba828b204c00981449283006c38a492b88621122450c48310c5))) (q (q (ReplayFast.packedGroup 6 0x23b460d8ae300d20a641154c1b8bb60bac17280ef0b9e0ad4294852710b60ecc2bd85fb188926362a582111319267e45988d10f7213244768bf1120a152c4c6c3b9131a14a414c828b133d2fc6108890497cf333411281f70e792636108854b17ce263251ec54f14792f9e2e782110a9632f2593c53f17e1267e2e78b268067267c106828b19ce00cc1124987981a306c63983c1178e13942ff87b1198e2f9c46e898712e623ea4c3c8c90f6210544c3899b0ff9306e6068c73178e331c3d888c9183620744cd831f0ff9306e20a88e9099223243d8811b133633743fe8aa317f6067c19185fb1835337619f8cdc966b13f42928563166933a602883ba99cf020c036899e964f2b8c593808e99cb3274036822899c70ad4106835105c93386281838e99bf13246184cdd856a291465482e699b717442354c73981e17bc2a488ae97cf31cc21b84790a920ef45f384a916812f1e5e38cd985e20bf441f4bc7978e17ba66bc1a718ad2f1e2a48bc699ab0dd41bb828b0dd90996008803118a600ec116852104ca13f410b46558caa1dc260dcc1b13c5258e00c8962999f10f40888472993332642f94417882e06ac2774cb38992278c2e0845899630ba40c482e498d306342394c0181de31a25e3c2f1107513ce1be8375069a1bb210ec21d09e52ce61cb8415178e29ba279ca3b181a331a10eca3b043a32cc27982f10f0908761a5821d09e3013402782ea843b0d2c2f88b390c3a10242f784f118021bb410e837a96730d2c04489ab199e0ae430e8463022d13c62f88a8b09e202244d58ccf159f0ae408b44f18696187420484f109b62b3c59c4c01869632c430e8409180132c60418089051632c2600c34b0bde1874600821d85320874047818b05d50b2e29983970df21cac1658788981701cc0b442cb859629da51dcc0d0fb50dbe2d685a506de15ec6058c3089e730342f8893114760df41ba84f302fe0d144e9834b180a33542cb82be99ab0fcc2b184c10c3225ac2704cd38c3618640c684e0875f0ebc22a4cd1809a013c17442a1844a32741504ccf841a0d6c1724ccd844a00cc1154963856e258a665c29300ba2bf2373c2b70dcd33261c8840d00a60f6a654c0c1195132f665e82e5045601a45714cc785f221c2626c1a31899331604d8942998715ec2954cc190d609f440b4cbf84da090a65ec04b009e08aa65dc33f06e932e62ee8b950c9e13343074c4d989a13aa65bc18f09d532d617c8872995f0ae45718caf011d32ce20584090c3132c60e6837a995f04341734cad80d608b2655c0690459168644a85a10cb132a60c1811684671b941198630994f135c30e4ca5856e328e10982e8994300d41d84c9f856e0e2a64ec225015208a264dc0df01aa1f4a53ec2b914f93266108854918a2149c23285cf05d1325e27e81ff03f20e2c2944c95920222d453988e291131fcc4444c2b985613a2649c5d505ea28d41958bbc992323442b78880991f23442b6888098ab152c1dc852a987f09b413881e6857f007400d801307ea0afc5c34c0186960dd23c4cc3f08951e1e2de85c7180217a2049c31f100e1e243e2878701262092611c4c709d51e1e5fd885b0f121f1417e878710a6067c06a81490bd61d7c31e812700a61a8c52b80ef0636210c18f88070522215c108822305d207a415182ce8f130c6c421831f100e0a4462a878900d6308c2a5885699070ae408182e88f130c6c4218c550f122fec42d88490a6a178c3aa8929190629cc4274c55904a3154641884e98ab0a945fd885b05e6176418d884302360c7c403829101be05242f38985150226d43a98755072e0e740f481ed12522124224806b0b8210c4111820317d92ee620a84e889f313e45dc4bf985320a2c571808f020e0baa58ec10b08f625723c4cbfb10b6175c2ea885710a22174108810b16391e1e18d884317f6216c3c382fd0f8a07241798825109a1e245ac8bf88f0f1e1c18d884317f6216c63f85350a62212442b8859083e0a6c57d8a3510b91e1e5fd885b0f0e14c442c857517f11e1e62a87870f89315618d884314062fe618f880694070a4450147878eaa24a406a8c8f03e207b40f9880717f2213c4268787108a212c25a8449089e2234218842f07363152647c755132e1d7c35182cf0b8e1452646c15d09dd322e26384e88c6f0e5c31b4c8998f626fc14f834d02bd320e18f8bf9100d3006491851497df16541a6861a9783041c09e4b03827e05f409d4aa984aa13bc27580a102f218c2514c397089511b617485d108d928962a28aa8944707b431546ed83821bb22c3c5870a022cda33ac5870a02149a0a4cbfb10b614bc0a485d70bb2175442b8851104a217433a88590b16288c27e88550a6a28a44244a238a5e289233ac211144505265fd885b029219d442a853110b215d44eb421984320f6a33ac1490aee275a0a4c8570cea1d4c499814904060844412877906462c0c42a8577100e0c7c60087e69607210c5fd885b0a6219de42c857f85360dd20a4c8430cea1d4c3808149100e0c7c3f3852f17f6216c2bf8c0110922154298885905362f0433b85b50b1a2afc5644677909a1e2420f8423011e1634295867717ee0ecc1dc884f10a22c0c6134bc183660df20a4cbfb10b62f040fe88550a6205225e0c843052214bc1124a2397f6216c29b853117811bb60d9808e8cef) (ReplayFast.packedGroup 6 0xfac046808b08160c3418485cf05760af410b81550a4a06f456843fb917a102c2048d1911aa20c419c833b119a0d943ad867f0eba1c8443e879907f60fb43a7826b1a6a09243f68a03118a063c46085310992308c2768419112a0a0c5b041e3840620c42f087d105ee34f442681e3117a03dc54f41e3880e102420581e31a76255469784730a96173459b4d3d855a079416c4d3b880e022c204830b0ba20af408a84729a5f101c1f5808b081225542388473087a10dc0aa84bd093d078e1018831011a102420582170e9e078c31083091a5e235269cc4bd062e1fca69bc8c9080e102c10882e50b9e14b269ac407081613f429f8524843314fc5ea8407080a0e8c10c8a38988714c46214d33842215245ea488d87da0fac4468409081634624c5c0f90c4d187e20384090816262a0f2c40908160c8c199861f11a905760ae84ea83c3101c20581e503c214b2698c409081618820edc4fb03b534be4268d0b855a342a696c407081211ec4a54d2b8baa345a596c397165a17a2585c1c9161523361f58b9f119934a605a82dc9a370bf451a48cd919a10142058d1b10ce0a6c2da8545119121fe17782a5065621fa4d2c9a50a29349e15880f305b9349617988309a4708445ea4d218aee231268cc3450c3d08f615d859b181a346469083ed10ce25cc2bc823d05220c3c0b0837c9a43005c66a88709a3f15bc68ec4b91139346660688c91a31346e18c88129a33004468a4d178816102430c88d49a2b0c6440e4d138632201266acc05135a3352688ccb119c6023a395ca770a661cac3a38c3f882a169216fc17502410b5e16f85bd05ad0d861cb882c802308f400882bb06c205341874ac38b8e16e416c426984d216624f4cbad01a6189a4f0c6230c811e3e06e87de8d6f038406986b701f9004600886728a0b082c5604361802e2784561424f854a2a22008c23d002e00444f482bb00ea00744d689f30a0a1e3c0c28a0106c2093c61f4d0f8ae20072686c487092e33a2685c33310fd342625b8b4293d305443d089e89a0f1e1c1674d05819e24aa681c7470b4d3406215844899ff0e5c3c44cfd85360de267dc60f04c2182a67cc929151933de14d837c99eb08ec1284cf382a20c2a576c4b90ada2d0a054c04b06fa0ddc13380a915d933c6329865f020109b665882e503ce09b41af4cef8c8e1b52560c2bb0a0607dc5604be58bba2f925b7c5750a2a07c4411443596de10d261cc3fd18711a9602386a4947b0e1451e480d802e2032555c5d7155532662a48c988177033c05d4153802a054a659c04f00a214aa5eac407081614aa21ac40108692e161c08b8496e72dec5b945a187fa16825c6cb7b17a91a965c686a496ff10045bf494f8bb6253a554cb8315512ce62998b38881f10042074caf8bb632ca2cbc3f30b2d315e2018c56912b0ff444a496785e2259a62dc40118b5245e2ef8916939703844e549fb880227ea5bbc015195d159e0088566947b01145bb49a199a2268250aca3d1429287e2428a1e992f14fc64b4963802e258a621c5d9188502ee15880ba997b0a4c65e44a78bf2129a32bc0490cad339e5cf81448b0f150c2c34b9f8ae22e7a5cec56f17392e5e5c48b9690f7140443d488d909a2232440c8d111011d460288750877f01441df43bd80a20ef242dcbfb10b52cc646a80131661335e4a48b3c997f08fc1874c1b81ee2fd25f8c41507912f1e0408065023204f2598c8d5003a006c3864987885a2f323cec8e1086e23b23b0c18d095e138a1ddc4c90ec1054e0a982bd0032003c1f9879d197e0c3a017c59b0bfe046c5e3898705f20bf443a802f11fe0eec019890487772f1c4c382fd05f221d401788ff11da0eec2648c1a933f0ae439e43bb8f720eec482855784222c9a232c299195509be18a8820823f15dc410403585322cc2019c8d10f72084427e898d0a7e00cc29380318ac61662017c2fd05f221d44cf811f120a0844675885b062a208414884c911da24141088a7d11a21ee4017873d0dce281c57180a706f900be1088ce7022614cc46887b903f632f41118ae3011e014c01a8031005e0b942e785d104de14b4232845511c2037459c411f933e155c17e85330ee61a4c20a87211862047c1e7839711c2067c36dc4bf1001155e5f8899f0a6610541e0850905fa23443dc82f910ea166c67788210522155c42d89050422335c1918ae30c222cec2bd88ed14fa32f439e8503140e14b402983b3079a1b6c38e84e899af166c28483c10aae216c4828211052214cc20a88d10f720b9437385cf0ba20ae439e81fb0446014c02e8035006200bc66b85bb0bb623b4089808f19e214b4137c26f04a133c61d98465079a115436c88e1125228a606e8a2899af17ec482841507821ee446787b71136182c5b6857b0a5a0ecc1dd8465079a115436c86db11c224a438e80dd17022d8c66b8c308aaf0a4446887b9067e0ad41b9817d148a0c244fc80c1047a023c39e8ccb05ca08442ab4cef85fa0be4676c875120a084418a885b19d70cfc6224bf185fa0be443a811b17e220844e8831510b52fc667588ed17e2339e14888d10f7229f417582e915c60adc6734ceb852223443dc8457120a0844175896305d22b8c15c8ce78e7a32f60fd8b30933f0bf417c88751166267c60dcc1b120932de65b8372988b0ad41724c1b91a21ee4108854b131a)) (q (ReplayFast.packedGroup 6 0x22c5df49ad811628aa146c08b0519268e0458b588027022c009401b8116006a3e5c08b0f951a560458694901b022c406479181161e4200ec08b003926860458ae292d7022c4d1494581162b7249fc08b13e5235604589d291a3022c54848cd81162732464c08b134123160458a42853f022c14f48bd811625123f9c08b127d1d1604589d48bdb022c5004547811626b2047c08b011d11fe04585770aea15c423f84b9118a0afa23fc8bd08fe1ff418d887088ff16ec2dc85490a8e11fc2f684790982137430c857b0e8a0c6c437887310c61fcc43447458ff61ffc3f787f90fea14cc20a8a290e8a169245ec8bd0636209c2ef886a918b022c2b885770b76004425e84bf09721d94009801b173e2d0c1fa838b071e1c543a585df0e661cd45e685490a8e149437d87070af619fc2998c3e918312e42b88b3082af05a42568156917b1f942ef87f69173022c583801b00260fd45c348a5897a12d4446c8890ae21f8a43ec31510b5219e18b885a8ce71784188885b056a2c8c33985e106320c4442d8309160e2134562861b104521360458b210f96004c5c34813992e29221f5c0dd05f229d2019c5dd0baa0fac41f8905042200cc409887519d61bce42d83150de62082409c3eb0baa1b6c019479d8a7e204a36dc31b097a2002303c2110a9611f41dc84d50a52140444040338bba17541f5883f120a08442ed88ed14fa00cc48485450c0e216c188887505362f9c13746078baa0fac4828033121215142ee883f0422176c47682b5109a0ba42e684670a5100ce04585db0baa0fac47685dd107e24141088a7d0db623dc2ff811b0b7616e42cd802f0c0e21d401988ff0f3a0adc39e800d131a1fcc459479d811603742ee85d507d620fc48282110bb623b42dd85bd19a20ba4658898d01de2b7c459839714522f4c37f80530d462994111460787d6175447b86db119e181a36dc5d507d6176c3ce884d10b6238418b86da909b022c2ed85d507d623b42ee883f120a084453e82b519d6334468885d310ea140c39e8cbd138d1e6625b888087d730342f885db11d2120c457847911ba17542dd85b90bde14bc2a683eb0f3223ea418c31110b5204e27e8c97142a33923f9c5330fa328a43ccc3970e59181e2dd8bcd0df21c7437f863d0d8a00bc06e85bd0352308453a860717d6049c2778bbb050231d23a7c31b0fc902fe05f82bb0e711bce25a857111011ad618d87f68d530c6c3fe4607835216ec5e686ff0df21b1438e84eb0c0e0dc2319c6db11c1187e25f84b71111102e0778409856a0ba2203c75512521d7c35185bb0b7a037453082cf072231ba202c31b0db50fae48288e912e615544b588fb115e28a446e41e5920a1544481408b811607944688d170bba2324699883083cb34ac045c8cd0116079446885e70bc614dc46488a507d6349210cc4c90d51022e04588d103cb3034464408b8116219c0f284bf04310fae2a58d2283cb22e4045886705f61d7c31e81e5109a0fac45e8405064634c446a832b10620ad420387d101ba0dac5348120880f0ad452d44058116219c18c88131a420fac45c8755132e24a44668531080a1e2445c83eb117a022c43382fb0ea624cc1cb88a51192102c62a820304221de44184405917a101c20280dd01c2034c16682c70fa210241c88397114a121403583d888132334298808b10ce0bec3aa89970ea6101c2058517119213dc2df84fb0a5a080c1088bed10610fae45c8755125210b42238363072203743e8808b10ce101c2028319102615dc4628397114a01ac1ed854b11910d8e2168a7e84330c6c3f941e581160c44433408b8116345a061c4191725023617b8a888117030c3aa899712522334046808b0bfe079445e8219109a0d8c4648d351a46084430f88c50a96042c45287d1062e31043f984bf1171086606181e5117a0c8c3a98933067e20c4179877d0ef203bc101874e83cb030c0f2821910620cfc69c884c8433079425e87f30eaa24a446683eb0a6214dc46488c5114a086445c83ed885a037c22443eb81860794191875312660fac3e880f705ee1df21f5c4bd0fe62c2c24682f30c65079646680c306461d7439087530ed21c0443e879911822cec4f184c9109a17042fb85f90c220cfc22d8581106203ec0f1c89509d1078635a83208187101c2058d3703c60794426888d11aa030c20481e115a20c2a0f0c3eb0116078418482bb057a055437981bd16350786466875d0e4202341f6874f117a23245ea854b03c2229412187ed1406063c66f88c088130fac046808b07da10240608155037a1fb46978309048607844644d2f880e102c568c5cf0a5a2322204c407011a022c1f6840906160c342e882bb17be11ac121812f0fd9030e0f2884d1a6e022c5688955022a030c1854ad19a6e20c43e882f703ca223446a81e31192187c5ea854b117a14bc69784bd15a21fca697c8a5117a1d7439088cd118234b620a84c909d12b4625d863395a622e21fdc6330da907960f18d3710621d4c49982ad03ca0fec3e882f715120b6c45e80ef0e9f187c46443fb862e0c543f98813042f06f43f641e39a6e20c43a989330406078c42682f31a79078e69b883105e61d4c4998d3703c60fb410b826b0fda06f43f9874f1a6a231441882a504061d54494840708121de416e80ef07f634b423888b9090a29cc4524217880e) (ReplayFast.packedGroup 6 0xad45908bcf06161ccc039c151002500ee4ee85d908fe18dc08d85bb102600ec03988270f0a20cc18d831906221f9440288250a0a24fc30b882d0cda14bc29f85eb12fa20e2336cccb0e720af40a7830f047e02ba30bc54b077221ec0574073807618dc1aa8073002a003400b873701570c44423407388fe18dc01d83550ece084408d89dd1026185c03985450b1615cc33a80aa8c2f18dc4a2821113ba152c1dc853d18aa01a443d85290b16185c2e685cf0a0611cc2bc82930cd91d9e4348311109d00ee4ee85d90076119e413831b0632101e3f2880502af15c4057c4b9168500ee31b89bf02362774409847f04221d9c039854b077214a42e78b230422152c1dc85290b9e0bb408981110a0618dc62a859510f614f44ee803b071e023c02e866d0526090c31789d7015b210c18b87e880e7046c31b89dd102616ec039887310c614dc2f58755125228a4437853f09fa101a039c0dd0422277431b85bb03520c440398c710bd6295c3aa80ef125231cc5308c3d109101ce10889dd0c6e14fc27e8b27080e17ac0a48c7308ce2c1a01dc21113ba18dc2a5853d0772315443d85290b2a173c28182ed0222044c1c7808f00ba01cc3368293015a02bc12183db0c5e00ec0ab466d81ba16f41138a6503d221cc336886e9027175c409886a8ecf21a418d831906221fd440a884f056a18bc18581510ecd277623c89dd1209333666a887493bb11e431b847f11c203746668cd5107e177c47689dd11fe16ec2dc85bd19be22cc51483970dfe1bec351892d059e07c441085750a2614cc4844cdf8a960ee443d8cdf0c3a0d1442d831719cb32244004cdf89ba220266ac7b918b1333623c8875193f0c644108c91863620042b88c89897222025b7c31b06320c44400882110b60d545acc2b516420c2c0a8888093bb11e45ac447f93ba2dbc23f85d9107618dc1a584bf15461ff418f881c98fb24142eb88e896df27742ec8b6f097e1f9418f8b93900a15c46844b6f8c6e11fc5b7821106960bac026811314560dd2100c21106960bac026811314561b9c25f8aa3172618741bd81cd09ba029c1118013040131ee2e782110a5233345fc4b6f88fe18dc08d8c7b16de2c1263dc479023623b42ef883f16df08441a582e505d60ae408b818b0c3911fe5b785d90bae18dc63a887110d6209c21b821118f611fc43985450b1619d465980ab976e02aa23fcc7516de18dc43688710bae21ac23f8863097e25e40cf87e898f714fc27e8a3718de174a23fc43708ee0ee42a5846b10f6137444e40ab88fe186414e84dd0b6a02ac2ba80130402089a0afc5450b1632cc5828211137e14ac63d835b19d20a340af48138bae204a638cc7111fa14d44584c7586360c643b14c7386aa0ad41764c718a6e14c44564c6f84222fe45934813960a23a4108831110262142636c20d011d2dbe23c8a0b880a21d2409c355056a0c2c65482ec8c6f11e4019890d0f7a29ec57485d7042223bc505898d14fa22d45b788e301ba18dc636890a8c6f151414d8225102607a448085350c6d31b60198b6f11c611e44868a7b14162ba42eb88ef0f7a263445a85bb0a6e30fe2f5875512522f325b7c03308f224345748a7b14160844675885d062e2d0625f8802941700cc23c890d0b7630fc4808b4111c62dbc45a8a0b12fb25f45144b6f806611e44868ae910ee23e40d48c3f12022d044718b6f1216151406e85d711de29ec10887bd0b760ee429485cd0b9e140c63689fd05da130c0c68c4d09c612e44014c6d82260a34532c0dd0b7a03bc08883eb170e1994031892114ca089a5b7c0dd006611e44868ae914f608443de85bb0b7a0c6429888230bd61d7c3aa831b06221a8c31e8929100621741678a99145217b40f48053116a0a4c2a58226968300cc47c8479121a30fc48088770352175c4778ae914f616e45a088b5141614d43aa875d132e1c845b787291215310625b8b30987f00cc23c890d0bae23bc5748a7b042214fc27e853d116a30fc47184070bd614dc2b9890a987f00cc23c890d15d213f453d82110a7e2c9c2eb88ef086e28dc2e98bf98572327a5f6c3b918d92fae009801b003a1cd25eac01b002600743a543a987520fd400d801d07112f4e2c589b0977f006c00e80130e652e4e2c889b096ef1c842744b41886e11dc1dc84b716812d662bb8c91104212e418f880093bb11e425f8799100215c44ee4b1b8b1631f24efc2b513bd047e18c811e961700743834b07856a174a4cfc2b7133d1f46439856d1139163e18d863288ff251430e861b09be163c0474479981a11e42f7852f0b7616e4639897311ba1f4447d447988fe17c42f0811b08f212fc43887fd062e216c66e8a6888ff11fc60688f3097a1aa2571c8d915bf12f43fa4add91f212f44014763897e1d8a548c57109721d9223fc47f0bc22b4460681a90bde16ec46e8bcd0df21c7439481e488ff1784188885b06ca2a4418c85ef0aaa00cc407847f0ce70d543394ad1981a2a9e18d84bf0ff92a466068033120d2a262c5852694ff006c1fa8013170d29a641d85df11d1296e638846a8117022c66a4a4381163442054c08b01512636045898c9457022c56f4a018116343a279c08b09e50046045801093e7022c5fc42bf81160afa4eac08b16ed266e045899a82bf022c0af49d381162a9a376c08b0dd927360458c88938f)))) (q (q (ReplayFast.packedGroup 6 0x8040af834b17de13c42dd837a82bf080448e803b0bae00cc2dc815f02161b6c1ae821114fa0ba42e785d1056e287c4cc89b115122854434886d0e6e218c437800d0042017c1cb8945198602444398415169a2ca250ac211123a0d6c1aa835d14292a262978a8918e1285618c8311100e2b2465e88469363042c23d8b1d182a0e2a4ccc5cf0422285463746db84021b6c0af472b81be31320afc201123a00ec2eb886b02be23ac395835512fb0c44428472b8076175c108891d0b7218dc27882e50dce040c08385cf0e6a30fc3a88a15197a15ec4738cc1102e14c40f889988403247401d85d700661f543eb80730f8e0d2c5e989b10fba15ec2788aa312fa26343e087d904021f340f8872b0fa501ce019891d00e60d5418887c480e700cc0394c8f8f9a0e5c37b4b2987920f3c1db8cef00ad01ce18d831906221efc3e087c5056a14145908bcf061601cc3a44afb821611ec58e8b2917f12b3e057831f0fc929ee1a584f118b127ce009801d1a1d26a601d831b0bae12f43fb405b81ce016c0dd8136909b0fd4426491d8076175c2ea803314f61f843de88ef021624744d488770422102453149a98b7608544d4491d8076175401987e10bae23bc53d810b0f7a2474108811f0c6e29f417489a1056e019458a8acf0e19247601d85d50bae23bc01987e114f62474485810b0f7a08442a28b4113e510161088b410809247601d85d510ee0bec2eb88ef00661f8457d847b090a238c45a85370bd61d544948319191e24744804c8f807617542bb882295f700ec2ea80330fc2175c4778a7b0216084459489f394fa0ba415b870c880b2c9c5fc82e88077101401d890484e70bac30e827309be28fc04749cb88462bea1bdc37b023f08444f9403b8076101401987df023e1ee45f785bb1396319e1a78a2b06f9272e20289cb107e177c476803b0f7200cc3ef811f17de16f62dd85bc9397101401d87b918b2047a2dec37b0c3a137c515426f89be023a08fc033080a1f7c3dc803b121a17742ed883f11da042c08f885b0b7a268c13745bd8f7207144d089cb0b7929a610889f30455299602f806b075d272e0e281b5025e023c10a82ea8e5b032c09a46db821618de10882ea8b7b1ee417382eb133e085459485bb838a06d404744058be23034532893511ba17bc2978497115e16e44b988fb072e1cb448e411f8216274201dca690c6e20fc2ef88ed120a00ec08f89090b161014647411f94d200cc3ef8637107e177c476811f090223dc24288b308f6238443a82ef082a344447f8533072e16ec494891c823f29a408f86db11ed101626e8618823f29a431b883f0bbe23b4482887500760c64202882111c2047c47f857518ce24222ddc0330b7616f436c871b07920f3c1db89cb0daa191c20b80569a2f0e5c6154ba580be039c5d24c678b7215c444084dd087611ac1d983b9116614cc20a839718cd3446534811f10e929a631b8033181a29a453687da9a1f006c3a44ceb827204fc0848065011d337e0dd808e99ab16ec2dc8929132e112c16685168ce720642b88bd48c6f00ec3398636999b06ec09a80e701c61cf254bc0cb152d330e146891e98e71ee417482eb160e267a61fc211119a023c2e78c3d8b2a1d424f5ccbd052627ac39e4c37917a2b6a5f6c0e7170d084e10985288ce719cc01d4b6f8ae2280400d80130e9119ce60688710bfe0c64188881d0ce62fea466ccd1128a2332597c57b165d20c60338830954b019c0474831837604fa01dc03b106224342ee883e90632dbc55280331062121c619491d8b7624725b7c9070bba20ea552caa50bba176c41a48318fc217743e1403b806600ec48687df10ea176c48288ed0422042c20488309683017c10882eb05d231ec6298b2392d604d250ac53f14292c1e02f8b29027625ac567c039044500ee01d8a6714c900ee01d8a65090e042c4e985f314ff15242aa83bc94cb00cc51d4a2986222fea01dcc0d0075230610183b319851bce18d83191006185e460882289b70c6c18c83110f7e1f043e28011056a12e42b88a7e88f321dc18d8b408077241c2ed88e8806711e401d82fd19b200cc48682f9199900ee23c803b0c2e1bcc2ec8a2909b631f441d84d91221136e30b803b14521bcc2ec811b09b6136448889ef068a209425e83170fc9136e26d8b0494531bcc30b803314f62ba41088ceb10ba1ef418b899b100525f61088a7d131a1e72379c479120a185c01d803308f2243408d897d121a27bc1a286f293bb11f45f6497d91da177c41f84db84220d2c48882eb05ca136c5674911869618723a8c52d0ea2149a409c5910a0214b230bc6170076204c2ec8827063612f43f2481388f21b6e36d88748c2f00ec23c80330236185c31b881313de0d5425e80ad815a19b618d83110fcd18de5b788748c2f139443b847f86362b7201dc63713ba176401d847f10760d2c3738c59002a0034399447f807627742ec863708fe185c41b447f88fe27742ec86370076185c41985bb0cda0d1441289f5062e15dc3f28aed122230fa336cbef0bb21e1458285bb0c3a130c26f8a2b011e0de40e0818f186e1f9230bc21106960bac0268c58807727742ec8637007623cc41b886d06360c6418887f91032214c1aa82b5179e14141858b2100e61d2a01dc9dd0bb218dc01d887110760c6c18c83110ffa207442b801106aa) (q (ReplayFast.packedGroup 6 0x4440858103025e04c44f38c6910da2c8c43687a90632206440685ed00ea0a4c3a580b107aa332a4f3c86d09320c6c25f87f8822304444f3831110a631bc6348c6d81ce31b2637c80d154f0c6440c49e78f52279c03581350622214c1718c69189a2a9a4f3c49918d21ea44f38b238622214a088c485136e0ef4088831110a60ad46348b2318db038c3a541118622214c15a811118d30c6c3fc4c678e421d72100c0fd040221c261fc05f01ce30fa553c1b1011d279e0748c4d05c626c41a9808e936331344f389b08403080407e8aa711b9319618d87f4989b01940dd8134987f04d461bc1b119bd2c8e0738110840303f44828b23040203f424280ef11d20bec2648c1597322b5e56b85e684e70c6440b4201964603f413982b501fa08024d8c4f118da0baa139c06b05d208243548cd104e626c409a4ba3885617045d18472964703f435484430932042c1de8b2301c6039c60a82b7056a02aa60accd105ce0ba4104838d07de02ac239835309c52c8e2218499077a2c8a5dec90510ae0bec2fd8325177a179a088c10b19a20b9c174827302220824138813500be01941c68c69011d2c8e0858c150ba20ae415b82b508e602ac02f813503622c8a60ac10b19a20b9c174827302220824138813500be019405589e7011d2fb60658d0108e52f8e25c8bd497a715d43ff4b5d813e06b25a6c36b09d52d061c18385110e132422c4b35836205a2591c4b909c52c0625c801295d30114024845e954b0c6c18c87e28dbb012c552463b802a053c580808e8b970c6c391446d84ea1d42228c4c9173103f6236821101fa21dc43684510fd2172c435840b0dea1d4c2f18ac1091e0fb4434440b90d6132410887010ed209a42e085fb08b6102c42145cb8422042c23d848505d221a4431899901be21bc53785350c75114623680fd10da21dc1088ae910d6114442182a70bf609a43b687730ede1b744ac85e30a5e2b042478869085a2a6c2e583b309ee14a2228c0fd10da21dc2368ae910d6132410882b5081233446588a4301de040c0988cc310e61144247854b10d232745cc8c970e0221bc3a98ab495d30844085847b090a29f431b82e9194a21a4431873713320034073805f168221bc09a852f0a8a25ac2f1887304461d540f4899714ed2b064318ce90a6a2c9c43744518bc212fc24c40fd8ece11b407e85e10f520844188831908a2214c57488190932102456085ed0a96040c665874a81fb03f43b34b11812621523b3c21106360c6405687e3056a10245608cd11486040c65e872284d3132410889e30c160c8c2bd82e50b9e1d4207ec21106220c6407e87bd10ba208c2048ac10bda040c65e870c81fb0c44574846d0bc203f418c831115d212fc108876709322054560840900d6152c08189c103f61d6207ec2fb0bce1d74390875512521d4c10885e105a2046c2218499078201ac2a580fd138208ac0fd8295050e0a4c134805117f232c40474ae98422042c53e8637081232944eb884703f60034073805f1646088a228c31110a60ad42284a9b8992309a544c3ff1535297e3b48701070632bc44347a3808a012456687a28cc31d7439087530ed21c0426489e3195e2aac27485f70bf20ed41fb8be281fb0c643808817099210b45cc8459076a1b5433084eb085a066407e844888a312dc2288c170ba60fd4009801d00360e3a51fc397132e24a45888a6e94170664275494d89922cec4a6861288db303443a8a0b08d91b6e10885450a52173c1748cb10262330a236cc0d121a23dc2368801147e25dc26486da947f303447b88e103461ee410888b30932042c174899f13322d0447f854514e62424518c6f914bd11b660688e111ee1ee41088a310216121431b82e908da22cc2e7899f056e26645a0805f199a23fc2978545026a0e5c48481b112d61054047822304ea07a429683b318ca29da518cc0d11c223dc3dc8211093201ac2a5822b1462330c08381b108da04d2518cc0d11da10b448684c9042209a41d984590e0a1dbc5a4885b056a253c2bd87510a023222134c5290a5614041344a1f91ce1fec2f5c4c90bd514ee29d8b34942b33442f64273825e09ca4d4c2b5002217b44d489b181c62fb24d4c075037600440b484b9029e11045c38c170025247607180e70e691d3e07180e70eb11b6e47085eb885a1caa236c0e301ce267c651873c86f70eac01f427383762322088c43d022203240c38cce8427140c109407396ba243201dc4d90216120423880510c3227bc13a8c37128900ce01d85e100e631f42ec883b00661f6c0858ae906f60d2c278827286f700ec2f0807318fa176441d80330fb6042c574887113be0806188885682bf07b4313407380761764019891d02be01cc58287c309b212041008b1b06f6072427a8c03084d0dee01d85d900e60dec413407382be247410885eb09b201cc085848108d901ce48e815f0bd61364488803300e61f1a2f5c91d0076175c01987d50bd60d2c31b8a3f09e2041c61f45eb82be00ec2eb89a910d516f60a780c882bf00ec2ec815f123a2c1401987c30f0a17ac4138bef0b76319c2de426f84de18722f5c15f007617641bdc91d160a00cc3e18201105a0dec36d883886f700ec29a82fb0bd61d542ec837a8db715dc689437b86f620cc1cb8cd486f712fc3a74201890a0ee42a5887b16861374518415f923a) (ReplayFast.packedGroup 6 0x46c20b831910ca1e2c43a82f30bce1d4c3aa875d0e0224a43908b3513ef126443584c907da184c07d8bbd13ee2d725dec33908d92d7626487bd10e12cd643a82f3090a2cd44314b2d8a6a2cb25a4c87505e62cd62f387550cea21bc0f88a1e8ceb0c7c68f87e8882f119c08d880906560bbc33a8485101e202419582ef104228d43a9893310fe19d418d87e30eaa2ca440d8269143e07cc25c841696532024583c31b0fc62b1e25c8ac18ade051233ac8210932205c1e0835e882f208429a845704061d7439086931012207433a881f082a105c59446758a8a19d40a24a1f8a6a28fa418c1bb1062038c5e349d383fe274a1d5c43d020a17cc53f846e823315dc02f80e700ee2c0c09d803f0232273c1d549ed83f607dc39c4467814a119a4edc319104d274e0fc87388e832b1c30741558612055418746e38576174a2c2c4c905ea0cac4ed8c930ea61d742e185f70bf224cc38087690e420b6448c861109da097c209c8950b0a1b8c3a084130c6926a625c831f0fd1269e10c877c8f7b24cc38087690f79260662b8c1f0c1925d6101887e92c3184430785810b8230b460f492b885a10c407f418581a624aa0aac18502a925462fd8d0b12a2183a4a6c4b90ada1d92464c73f003d230640e80110e7e1cca3dec77915362304308478d903e12e42b68ce68ecf12e43b0c2bd029e32fc00d473f89721a5e2b88012850b028403e8c390d2e0a12330c6fd007a0f722f5c25f05b116f658489bd030f061c2e88760843f038c10f4551896e2f5216bc045008e0b5a29dc5410a7511b62758b5d09d1087e15e8105043d0fee1fd83b4881715d440c43af87362aaa1bdc5710036004c383435f88ae28d43a9870114be2a6c1ff866086a301dc1bd43259926283430885f71756100c39f426990360e5c407421f887a16f2074c3af007a1152052c0e908f203a405288e3043e30cc483421f81d2243443b87bd014a0bec134821113a623bc10f806b116a33a4593890104db0e5c555421f81d202943de826913a623bc43b88f9121a0bec10f426981d2241a10fc42d0bce1d74390875512521d4c3808aab0892032c1c8813b027e03bc0c7845d09de0ecc1e1840d07b222d2074c0a504d230cc43880a504d230cc47980e90d51079618d87fe81d309a4052835100be01940f2806b00ca017c278897512c203a420583af043e088408185cd0ba20e34521826c83cb02942f5826909e207940778107064a023a0f2c9b703ca04e446482b90e650d4625f80a504d213c42f58351020e03bc59a8325011e06ec09f80e70e660824373846d06be08f4481432599c62fec19288e9129a2372236c55118f90d4659a813b136e039c3994269814a09a43c687a913a611b4436876704221ea41a88981020e31b40888aa688db08443d4805f00ca269c08181070e96023c23686e6934f329417482b90e9526063d48b03027e06ec188808f19c6214a3c6c26911e50d463d4813b027a31b40dd81b10622269c047835110a5102e074813b0272313402f88c90ba22f7422a4269814a09a443a878d10e208444e9886b0992102c3a985e3158201ac4d487e9143e21a44c0810313d926a63c689a9166a27b60838633198627b250fc3ed0dea1be4380871d1732311c275498180d626dc09d898101d61cda4d4cb35136e04ec0738736929f319c2f1426984d21d9c50f4633842214fc64b89c088db140c2364269814a287c27889d3042205641348c7311da03bc081863309920844216845b0e0a1dbc5a4885b056a290c4a78065037615ec09f875101ce3382134c4bf04220bec51a87530e021da44d484c904d22d242e0845b01de18dc4db82e908122c1c15c8846935325f44d4827293a7084408589d314fa18dc4db8b07071517ae2f580e31779322603583a30a9e0f7263ec28d045531be37a84469827012c09d4a1f8d52287c03584f1014a2cd45de84bf120a01ac59a82fb146a1d4c380876911d213245a48c13109e2e6407789b70276039c4234c1380d60ad467189e5011e06ec09e80ef1732237250fc6a9014a0ef44e984f1120a0bec51a87530e021da450f82b519c62794047806503762cd409f813d01ce03bc5c386e7064623a42648c1298d30c6c3fd4bbd821617ac4e989b701ce0e2a278c04d009e021404384f108120d7a59ac10301c604ea50fc97d09922ef24f3c577097215bc18c814493a7042c4e944b3896e2272220c4b308811d863b0830a8e57053459a45eb8216274c2f5813b077a01845fc45eb821604ec09c80a711910d4e30f87f481fb0c4442a40a581fa0294483412d8636200a088c1f704460a1c149808e814b029407e88f2814b044407e80a5025a26dc4388491090e2374474842d09921cac3fe80e703cb038c39940a5814a03bc0888491092e121c07e88dd115e23a421684c908b61c0438c85ef0bc22ee40f2421b8742111a052c0fd014a21c2100c0df17fd029608880fd014a1aa415c82e705d2083400a8c4d011e0d4c51440a5822226dc24884870402086c02f80a484371cd43ac85eb0e4502960888a29026a080408889b7056a102466882e7119225ac052821a9363287c46d421b8b96124424b821b007e08b42a683aa8437086c2f74201936e080405589d7101b003402f8c3f050e07ec1eac20d0445080662682b505c626c41a98cd1011d0446100886d01fa))) (q (q (ReplayFast.packedGroup 6 0x1fe440c88530ece004439f874a814b14d45074021814a008408cc4bf096e22743f4831f01fb15c440440b385f620fa052cc75004100fe2b8861e804300fc01080a518662372052c86918ca343443488dd0a762d7451480a5092e08f43b380fd0eb102964a688de80b721ac4e78862807f016c01f8021186621c202dc03f0042121c24b8d0d10d6218c264842d00b621cc43884150a76345c437405b8a8221c201fc31b08ce008401f8021186604dc3fe8a29004217d461983bf08ce029402d806b0aaa0f7c418842880b70c640598ce905de17d419581870d4e1aac4948721023213244d3805b01de00443b381b103e904662fa88eb102e08f43b381190e69061e0598ce905de0cac5f2887f01de080c0c3805b00221d9c0d181f582321c1a0d1c4c90bea068c37a8719036306c406580e714e21c520d8c13b0272017c0c78c31003d068e26487690c2215ec62881190e65061e2fa88eb102e08f43b3891d0e6a017c09d40b399d215dc18c80b2826f008451480210be6152405287fd0be6152468a85f314fe04dc084804d0756004408c838d07de2cfa08cc1fb023104de237818708e100fe51482ef1a1a125c243832b007e13244d380ef0632016c09b85750fde1ffc3fe84150a9214ec3de89b10dae1bd438c83970a6629c427683cf0196317209bcd0d092e016c00887670aea04dc38c857701fa1c1c696801e826f0cac2648d0d12661da443f8611040615ec62888c080b70cac21680b304d231bc499897500b502ce29d881c80b713243b486110af6314440e403f890e1fdc13980110ece1cfc39a402188ce00fc010886911c202cc17a832b116e220c3cf8a35134e16143af831101de068c362884f0fea0c6440a876700b502ce46b82f50656179c3a9875f062224cc362884f17ca0c6c07787f5043e2cd402dc0110eb21d3c006805f03f601dc02d8137031e06c41b8808f04ee33d2010c02110ea119c17985e70eba1c843aa89290f16219401f811b01660cec19c81f509920fb423641f58042119c01f80b3067221d417985e70eba1c843aa89290ebe1a8c3a98933054a1e2c42f811b0c0a202433a80df030a26cc227802d0aee21bc0f681f50c4e297c16e46758fd215c468e4605863e02cc43a811b0cea21bc0f8886b06720cec17985e70eba1c843af86a30ea624cc3aa82a50f16219423684c30c0a284450f82dd10c603bc3694a119252061443582f3054a1e2c42f89f703e2287c4318a110c4e297e341820694230764438873b077210ac23546d3961221c2059c87505e6179c3ae87210eaa24a43a9876912661e2c432811b0ef21df405984c907da03ec308825f08d916f60e98206816721d417985e70ea624cc3be80ef0ef21d5408d886b0b7a2024059880910ea0bcc2f3875d0e421d54494875f0d460a943c5885f0aee284443740b38406074c05988710da6218a2dec86b10ea0bcc2f3875312661df40778b4910c60c5442185bd10e124661b8891909dd0c9651a87530ed224cc19584c9064a3092010c021193d28762668a0a92c30dc427782570509251e070839d13ee251c227491984a60a12369c54b14250d7e0fa80ff040a2872010c46705de0cac052811b146a1d4c499887f0da6297c18c83250042205a192c32b146a1d4c3b48bc712660b5c38084c90b0a0d7c48c86110356097c4b083248da7115c23382ef02361b4c010c57700420cac51a87530ed22f1c499887f17ca0b5c3ae87210eaa24a43af86c5175a06145dd80ff03ea197c1028653165306ac1b880a109dd008651a875f0d46038401089b28da7115c23382ef146a1d4c4998be501de00fc08d86d306320c4440385bd103928464fb818503e927de0708be88da70cac1778a350ea61da45e3893310fe2f943aa892913ee0c6440d82691016203c29a8351143e07cc36949f786322ca220bc5350bc50d7e195835e807f105c01f886912fb0c6c1e9ca910fe900fe20b8467023600fc432878b10ea0bcc2f387530eaa1d7438089290e4227dc43a82f30bce1d74390875512521d4c499878b10be0a9408d8457090a218c059857710de0e5c0f681f306a2002c0fa86870efa0b7419c820686a3034c5e141f58c5a197c5dd80fe816721d42bb8a1f10dd00fe20b8c91016612641e0846706560bbc20b8a350ea624cc43f820306be1ad44be803f0022247201fc06b0d6a25f400887670e6a07ec03b803f07a608a2059c4850166105c2bb831b0622200442d80110ece1cf407ec05f03f6039c1a840b3890a115c2338417063615dc508802101661fbc1888849177a00443b380e70e0d02ce0f482ef146a1d4c499887f17ca1d54494824902361a040fa80b301a610c42258391072e31a407e8011174a1c52340c2cd16f5008601081f318d203f400887670e2907d60e9832b146a1d4c3b48bc712660b5c369800b0a6a1a040fa4a1186560bbc51a87530ed22f1c499887f17ca1d7c351831b090a115c1528311059e032c07080d314222ef25e3c403080218425dec7ef109200443b3870700be07ec1a84a118406046c508852f0a6a31c40a48c69052a00443b3871500be2a760fd8226942328d43aa89970da60e041c38517111d1b4e1958a350ea624cc16b875d0e421a4c3af86c5177603fc32d865f0cba189c3698205076e18c45088a9c882f105c5aec869166b0c6440a441788ce) (ReplayFast.packedGroup 6 0xe5c16c886f0406255a003c00310da21a401087c708ce0a1443a85e701ba1d544948b630eba1c843af863d0ea61da43c5885f10ca1124579842b0b8221ac307860d098613342c0857d10e2104c27781a7171a001c431812301de27f2233c7c705fa00bc65a893110e90d7e4398575101226a43e84285800600843e38869050a0d7c498887286bf00843e3886d050a03741af86990d421da449b872107d72d8c3c5885f10ca11242e0860f0c1a13342c0857d05ce225443184ef034e2e321afc0210f8e21b414280dd059e2a3c2e18827065a17d43b6432f873a0aaa196c9e30c1a21ac2bd8c9910e10c9630686750c1d0b9e2248af308561704435860f0906130c57b8870850b1a6c43a426398f204920eac4310e75045e518844e8007000c632811700062a4208bc0031669040637f86a3151d030628885a6800f009406e8449089e1704217860d0b02315c1c98942800704dc001832b064604041888bfb06360c6400380c117a61f8a060c0c115da20f2060c2b5022e0c2c40f81510ada0512003c00306320c6c1958323020216141888bfb01ba0be4003866514ea03bc06083250fc903061918bcf065607540604157883213ba060c3251009001e001831906360cac1918101000e1f941888bfb056a0c2c173818301822902003c00306560c8c080831117f6001c3c181170efd001e080858506222fec001832300420cac003841904c6045c0ab42639252037417c8805056a0c240d4844909de10ac39285d30c7a15ac53a826b16ad001e1888bfb06462f3c196832f0656001c0eac011022e1cfc39c411780220ad4590830b02a22132003c31117f62f3c49480dd1022201415a830913ca08f467182e70486045c2ac89cf171a203a001c1010636000c60687fc800704042c28003000e0a12021c39b089d001e25c8b9e800716140d480dd05f2008400187750eda1dcc3b886c50c7a1ab4494872118420dc453a812708e22e0c04c86a9058a0094003835f05b1001e0d482f901ba0752001c5850352001c17c80030502106458f4003978e03740d482630006010a131c04512ce1e0a001c1a901ba0be41c18003070220a45bd82a512ce03d437a86ff0df624cc36286a30c7a19e416c8c2106e22a3c0938203128609dc0f48053044e105429783c880872f1c0d482f908da0c640d480dd05f224844948a8d058a098c4b380f300861aec35f86c31266199c39082d9024e074c01286270c861ca402c426381ba06a417c80430d7e1b0436186670e42075653a8127004a0374353850703aa074c13d858104c5010e0d482f918422f1c06e83eb0892113c39285c1005a18f4306860f024e15f42668b8d1285001e080858503520c445fd828501ba0be4010804308ce001c3ba876d0ee61b1431e89290e42308409386a90a0f06a45c18a1d0be5119e15a80911429001e5e382d10352037417c84670706001c5bd86f50dfe1be438086c50c7a1c7454d8c2106e229d45b384cd19e1119e5e381a905f2119c236c6bd0e36308c48a86aa88cf2484494846680870124021846d0cc619a438086790f46273c3ca8577082a0f2c1cb87aa88cf03741888bfb056a0a1400882f9151a07a427885ed052615c42bb82a10a0e174c1ddc42b17990a862a4821104490a1618c878d0632204440581a901ba0be41508805054a259c142892107760b3c3ba86c50c7a1ab46108371024e0b6404c8466850b06a414243bb81ba06a44b380ef05f20a941dd881701ea24a4408877f089217045d1860d103a16042be83b9101e30bc5c642a18b3606a41888bfb05f2338c14286a903d220742a4821105411aae6108371130213345b3428590221dfc40586bd0e361db4610837118462d9c266828509dd1aa606e82f90be91a9e50e8a3d089119d62668c568c2f2d8c4924605897227ca2c2c0210b0917d64908cf88b0b0c6c3df83190b0a1f022f9c02501ba113c27783c719890fae06e8b6303520be45e68a1d0b820faa2a0c6270c860162080c101193d0fae4b0860c820304041f588d889a3049c60c837087d700843eb82fb0bce1d7c18888530eaa24a431e87530ed224cc06e87a71116341434d8bcd15e6113c2e0842f005a0fac41b887f17ca03d464981d30e1d0fae18c881906361fe43d487a7111622fc01087d70bda02442bb88f103da18ac3888b4f0c1e2de4268410180420c6c08087bf05f6179c3af863d0fea0fac07780dd03522a643ae87210eaa24a45e684ef09d62bcc227842b078e130c35a87ef13fa1aa2233c02506bf074c5274325856a0b9a080c31900420bec2f38755125211c43af863d08da1d7439086c50ea61da44998a1d08ce0404168832b10fe2f94594854103521f4c0c2832513ce0d7a2a0ca1d175e24621afc2a5175e1f644a3835e82030c640808a911029040617d85e70eba1c8450e83190eaa24a43af863d004206144f385410be606a454c83eb01ba1a6c5e684ef004a2bcc2278a3d171604041e381ed0cb61b2c1d045f38042161625c8b6e8a830bec3e0881b03522a641f5869b179a14ee01281ed147913fe2fc84c70c1d11c61c28381110629843e4446d808a1e7c1f5877688cf17e42638b4d0c1d0eae07584fe80430084139c8770636200c10fc8770632185a0fac4b9166106c60fb820b044d068e553857117c50086010818790da04de18d83190622)) (q (ReplayFast.packedGroup 6 0x30607e83230c3a130c30d857b01ba0be41b4836b06320c4419a86db17f62c9415e82bb1632339c5ea8145002613ac2bb87150e361c7c49485f50cfe030422740fd81ba0be407e803306460c6c18c8311026e0d8c2f341379002208442d8bcf00221cfc39e40fd86d603f418c86b5102e15c425c8bea81fb0be40198323026e0c6c18c831101fa1a5c2f3875d0e421bc2389c2610b4d1bc6442861c8d2f0c8c41f880110422d6442d40fd826e0be401980fd0646181c4f780dd064e0ca436086970bce1d7c3aa875d0d4618f4494872113662a645b18025050a1bc40ab89428d2f0c6c40084b906322084188885b063620041918bcf00221a5c39e4137864627bc09b46f198620154378471181ae2a02387c5ab165e13b2378c82b09a51b6e30d8b250ac61b4e1fa801b0c8d168603e868f0ca61c4c3188645024e2d8c2d084d3046a30c400080588b43194c3898b63024e2dec26984ed1862250c013844b0b8217142d046c1919e22fc2ec81a90d822e0a16fc16d05bd1b0e1ff8c2711751b064c8871c8d7f175c56b8c26896312c44b646bd9952277a2b4c56904d508e62eb8c1483b708e40ed46bb90061fe43ff87fd16361fda356c5d515262dfc30742e785ce181c18d8ade8d570e5c29a86a9965a0b343c446a7802a00343a442e78b1e17542ff836500420b9c3e94675900a00443b087388b1f19d4303858e8d3715bc30f467595a219ae2ff803306ca0cd4001431386262002334c0330005199e3b489330bf61d0450243ab93720eac5ec4651807a0e2228bc05703da27821b3c03306ce1f4c18d84bf0f7d11061c08387111e14c428b40c7818e1102323c013003a2e1a303c03306cd05ae0b5867b0b860b6a0b9c31310b505c63b4893302e605c450682da8c030e6c3c445f381c227a22aac5dd0aa9080601982008aa30ad42a845ed85fa1a6a241c54b090515ae5e389808827100c209431d8aee0c722aac33312a113e61c384f8880b14fc202455199a2290a132c1ff04c9143601989668a0f003461f44f18bb62a6a088c0170221120e2428a94821b0ae4086433d838e0cf2236c04915110e9624783a485df0bbc5f24467838a2c52226c0330ef91076019877887d712ec2a840bf856a02fa1eec0650445044e0268113011d0f2e0d2828106e10dee0778acc86cf0cd417340db872e14cc3c48513019e036c27c431d897a0c721afc01b00262c2a19bc80f14020dea19ac31b06322292192c571096a222218ec56f096a222418e81448603143c22642cb83ae081a0a5c381070e144a086c10d02960322109c553051a32ac04740b385f2084c1af82ef01650b0e084813c84270bec10942c18c6e25ac09e426780ca04fa109c33506ce0b9c2ff844306ca0f2c10884f11892084c45984930a9601ac3038c731382040c0838c9704ce282419b808f18a61084570426780d608442a5822b0ea22edc2e7838f05ca314c133833684270d942ff82e7189213c410883c1059631cc0858103020e0c04674842d0aae23fc1cb8213121214cc16182c10b7e17ec42d82b519c6290c45e8065152e04fa109c5451986084c02f832485970f041b285ff05ce3124278821109020c04674842d0aae1b6c47f8909072e14cc1618701058217ec42d82b50812290c07781030262184c4f58601104209f41658d0285870f04674855711fe0e5c2168c6e85831da4306857b0ea213dc39d82c116960b0a1e5c90506bf0cd453382e6867b124c56d4337892622f409c813f020e1b7219aca3b05f61f7a192c2fb0e790c0617d88ec85cf17fc1b284430005096e016844e847b20f457687e482030edc1e540fd8f6e19ac5c7405b98ae1692003c965067a04045b1400380060d7c11e80070042000c436832501fa02b442187c710d2347c43781f103e607b419b8335054e17ec06e878b10be219417386f50df624a433f805b034e193c141862708621cec2868301094e2b9207ec86d0f8e21a43c5885f10ca0bfc07e87e9033e0f7443781ed03e607c412d805b8e36016a12dc0dd12522d8c224844f1a0a17042e2839b0c561a34372857d0ca2096c11a43dd863e15dc4044325800608f443480210f8e21b406e8467064a1d544948b630eba1c843af863d10ea11242278d0515e610ac43583eb1a3a1fa40cf812112f213ac0778863098627f4438423d800608f41af43258bce21d211ec003000e0084436846710d21f1c34d887501ba17d438d823d0fd2067c02dc4ef09d61054264805a847b119c3e3869b10ea0c8c06e8d1f10de08f442182a7059e1a8449b82e795e629bc02d423d88ce1f1c34d88751a3e21bc06e8bcf047a1cdc17386ff0d460b3c54782a3104e0b94108887085cf113c5798a6f072221ac431855500c6120c1ee83b910e1001e001800706bd0b162ba8808850b113c277812701362e2c1e3841d00b2191c3784007800e000c436802108ce0a1443480210f8e21b423380dd0f16217c43282c50dea1bfc37c87690c7a1c7407e87e9033e308c09384ef122a009420c8415064a01642fb86250c8103f668e856f10de07c407e42c580421f1c4368467058a03745b18449089e3414579842b10d60b9c3b9872107d634743f4819f09de2f8420a88a087d700b43c5885f10ca15642b7886f065b07b449342e788921704227860d065a0fac17388710af6209c38c88631266) (ReplayFast.packedGroup 6 0x207418a891c929312e42b88bbe925f15c436942ab837a01ac242813e800700cc2f1875512522d8c22184e50bfe000c4cb87530e02231c449898916d20e5c1cd86cf076a0aac27888e88c2f18c44a4896482bf037c01986c91206178c3aa8929089210ac227839d14e622bc57988e9132e18045b18a93030a1d6c33f87530ed2231c44987af0c2e1f6c242815f032606844978c5709ce16920afc0330d92240c2f1875d0e421d4c3b488c711261ebc27784eb0832130c2668c570c1a057c57a883a8c2f037c01985e30eaa24a454981850eb619fc3ae87210ea61da40cf85ed0c2e06545b0857d15521832097c5bb025e26aa399c48f1911119e3d8810b08ce26dc4d585bb13aa04d402f8732855700cc2f18755132e24a43af86a3118e224c3d789b516ca262441d86e5072e0e7445782ab059e0bf43ed81bd15cd25260ca8b6482bf26d40af8b94925f315c549860a924f081c20e492198ae0f2c2d34919862a215a450c48515b10a5e1be8377052e151a10ec7db0d92240c017821d120d1b2645087fd063e1b22450c7b1114221c448c891d8116215a48cc3150d9109be46a826e918332ec42b48bd8ffa229618b885687570e8c24783aa91430c64364c57510391b1e2fd89688c4b020c04481cc8b0712d42b78bbe832303d40c881208a9b153447d43c794da23a21d0c1c306f9009e17b85d901ae179c3a9875f0eaa1d743b4863d12521c840938121089e2d8c54984eb150e0f1c04d80f5004e0fdc1d086c90d8e193431284d30672160a43fc9cf178a22ba268c8e916aa2524268484d85ee179a418c3470fe520ae1be8377069228aa147c37506ee0a3c3f947cb8196119a3dec19d10e10f7615b820907ba23323d4c10305723134466478d85ea2762123c695011e01d4123477d8ade1de625c8bbe8eeb01ac2a582288c2f14c406e85ed099e07cc0f687550e4a24a41cd81850c2d1dc6019843b08d6135426e8020806f00dc1d845bd81ee037415280330dea1bfc49986a30c7a093c16e82cf0246048416f825d012e01f434385bc8ecf00cc15385fb0e751d862a28c7b15051d3e21e810508dd1d061be8375038a151a394c4bf0ffe12dc379c31f022d1bbe16e82d902ea03fa360c203083919ce33988088d7b0ccc33346bb8bf62ed2352c0d5183519ce2b8889c8c9707a40f88983045919262168cd709a1159e18a88428a7719a443b450d884616d21fcc3db081a270a04ac4b713e501c63af86a3136600ac152831f0ea624cc019807104fe09e404a8207083a0b746318b94812b1a0c343862700fa02d419d844c80e31d6c33f875f0d221d4c499824d0b4e16b41fc8581012a01c4324864b06761a141038ac289a3035c60d44cf806614c417e85e487e70fcc2bc445d885a0fec26786e5124a1b4407c83b508b90fee2168b9908b203e41fd441b88b6116407d846c8797182c3088255183d04461048110866f00cc5964335947e1d52192c04d18250c761078c3c84fb0dac0d6417782ee11320cec19d04fa0be62b8831b0c3d0bb625b8b9e84fb02bc4be41e581060a4c2b341a58ae21e620cec19d1549068e2b68798833b02bc18c84bf102906560f98a22815f02bc06dc6070de502be17c80db0cda036c0ca80ae818308341ad82ec815f0c4406d84bd13ae030416880af0292214c06e8c7f14ae1d7c3aa875d0aee18f4494872110aa17b45e68bbb0a762a62060c0db018206560d484bd1645030606d80af083612f418880c10d2e1d7c362837104f60f2c3aa89290c7a1a8c3a9893309a2209206dc0db056a0d54185819d032a2d140d18aa4832b06740d480db056a0d5408d8cf3032a27bc18c881916422f520d1cca70c3a1f2c258419d81b602bc4ef80ef0066037452a4195856a0d5435e830a81b7181c05780c101b6068c0ce8195034a06a41b68b450fd61dec51387e5063a1d4c3fd893301ba093c13e86ba8347036c05781a303ca0c6c06086970ebe1b141b8827b07961d54494863d0d461d4c49984d10fc9079606d8aa50aea07920d1c0db154a0c6c19240db81b606a425e81a284fb14c419a40db815e030430386970ea61d7c3aa875d12661b14351863d1252265c390837108360f2c13e827b066e143406e80db15311686012805881b7048417f84bd106e2eec5b18915105e20a45c7864d0b4219044c98577004e20e406d80588a1b02bc25e84d1971e1784060844302361b0406e850d15321074547847101ea03cc0e98025125d0cde0608d1301ba0cda20dc4b90632045a159c2b307410cd64ec875b0cfe16b43aa899712521d4c49985d9026e1e245c58334866f1074547820303d2134219ac6a5073a106c16c8bdb0ddd045e5cf8ce70ada207a057c0c10886327c06e831b06320c4419a885b015e1f8c3fc8b45098215d42bb8b250ffe1fec1aa87e50e821ad44e787290fdd02be19a831901ba030425c80fd0ce606a408b89cf066e15c4057874117d50cde4028741102d045e0d484b90632037419b81170aee15c45cf89410e531ca41cb85330e4a1c6a08bc337028a15b42b7881f04d2045a3a0c0f70a191c9606e8929132e1e2236dc5350bd21d5449489970db51c7e1c8852f07b503f61aa80fc8de32e745d0856d11f91b6e29a8cfe8d2f00cc2f34369812201621b1c35505c904de29a85e9124633fa060c60701821bca07ec2b50db5))))) (q (q (q (ReplayFast.packedGroup 6 0x1d74390800d002a1d2c04687b50ada12dc1fa408d80a2013461884c308e5010600b86a7008204741de85d905ee179c3af86a3010e1784027804b136607a4046849f045203b62a58002811b005c353800d002a121c3a54041801a005400b874b0d4e067c39183bd0bb20bdc2f387531266021c2f082db05ba010425f849e8083005c00680150e961a9c0d3819704ba06a401187a5077a176417b85e70ebe18f43518087078211dc3ac879b0082193432086530cfa0ef417b8ab1024616844d94023802e003400a83bd0bb21d2c35382f70bce1d7c31e85e1010e115c24d80f70046122c0924023802e0ef42ec86a705ee179c3a98933049e005c00680150e960ef42ec86a705ee179c3a9870101ee17840438457093a126c011845b0986246c3b480ed0e1a110c1e083230f620ed436786210d9615ec2c587b507820ef42ec82f70bce1d6c33f8755132e0144027854b164e14a43d684f70a62119c28985a507ee0e7a011c3bd0bb2005c00680150e960bdc2f3875312661d7c31e83c101ee1d7439085c9011a0b7419284cb0046069c092809b09dd124629885aa804709741de85d905ee179c3af863d0f360104326864109160484092802300b1122e00b800d002a121e0cf8452864b0ef42ec82f70bce1d4c49985c9011a03dc16e85c5002e003400a874b0e021da4076870d08ae0c9422f4467877a008c01289b484c7069c131432584ba0c8c1e083bd0bb20bdc2f38755132e014402787b1076a1b5434483250b161ed41038b2703a61eb42988514864b021431084a909c103b61de80f70992116c2e08bd70af61ec42a58cb2810f0ef42ec801701da1a9c17b85e70eaa24a404387a500a2005c006804d002a257423783bb0eb1021e03f8087010a0c944bd801701da1a9c1de85d905ee179c3af863d001a00543a586a508a712fc39143c781b22fa2192c01701da1a9c1de85d905ee179c3aa8929130d059617b80f5032e295a076c04b009a04f41928015001a0f1c0b280ec88670ef42ec82f30bce1d7c351804f0096005c006801513660c7c0f4897f0e150f1e00b800d002a12fc391831f0e1612dc2b883f4877b0ef400b800d002a0c5418b870b0e460efe2b884b907e90ef63c28087010a01fc027804d08122b221d0c75906df02bc173432d86321e0202ec05d153901c601985e2800701c43128871000623cc0e487b106fa0ddc51582910686246440e428f8e820ddc14c854684e3186c30e8271158a0c2418682bd096109c600c82bb09620c2a10ec60d04aa1aec32c868d0469057e49485f5089e2d8c0c281f3065901c60388003097623ca038c8dd043a23ec3ed80af10e2057c48280dd00e200cc14789130bd21d7c351863d04e20a4443f881c84e31f6c057887101ba057c4828071000623cc3d8836f06fa0dd4167818f0fe607a454c827100a6088a147c00311e61ec414d828f06fa0e843f987fd068222921b7c2a5054e230441d415f8fb61ef400188f302be12ec46e421d8006160c479415f8fb603740018071118e1ebc5e5815f1076059e2de8af282bf000c4798a8b0f62266c66e88bc80e31f6c00188f30f620bf466382f1120a20ec607848b12e622bc46e88fb01ba0e5c2f78bcb14e21bec4968a4b134620c45514003800601c43ed821d05fa2412038c00300e220ec17983c7120901c60018071120a0bec438815f14f6241a0afc071120a1ec400182fb10e2057c457816711d20efc36489030066224c3d784c906de03bc1de88dd097e12dc39987fd177e23ec2ac8ab50ea61d7438087690e42116c27484eb0b8210cc0c98cfb11290ef6364803317321c0c38089290ea60fb42f187fd0efa244a1b7c7b1000601c448282fb10e2059c47484c900d61b24481803313a226ac42b85bb0bf604d409e80cb08a6237457986f50df224a43b4871d0eaa182c274859d0bc5059e035810b1142058e4d585ba82bf000c038890505f621c4364890300660f0420a8537077a178c3aa875d12521c8427484c31222241c26488e9163a042c2338bed11b901c600186c912061ec42f88491092e121c46e88af11d210542f7852f00e21bec37c867f0e3a34b44838c5906de21c2038c42d088e0e5c2a640038b2e057c3ed87b100060c7c18b881d10ae0a443a040038ffa12e45df800310ae0c5426840038d92240c0af87db078e241401987fd0bce1d544cb87531266165c46388930f5e15c440e800302c6059c522883b0282241c3bc830d045e15bc47d891303e2146c28a84fb00e11de6522883b037a1ec41918547089a028c57840038b2e1ff42b8881d097e23740af87db078e241401985e70eaa24a40c289970ea606f42b78003120e05061a28b1880071b2446387af11f6244c0f885150006146c06580e1073605a427c8141094d189618c831b103a25243fe43c7878e165e3128871177e0c6c25c87fc878f0f1c22b8597120e0f1c26486c9120624d42f888dd092e10b44578415177230ac38d8397125223ec1f6856f0ef21ff22cbc6c909ca165c6698563177d21fe0f88d068c4b21c418c84d18ae220720afc7bd0236139401987b1123a1ff418f8317033e207442b82970c4a134448285e70eba1c8427584c30d9215dc48988fb0ae22d1c5df8d19096e241c0af88dc89a315dc47d86c9120615c45df84ad096e291446e883b10fe134248ec7b11292) (q (ReplayFast.packedGroup 6 0x23d433d883702be059c1a78747069a0d14429872d05fa03740198315062e1f6c40c87f911e214c42f4875f0eaa1a8c39289b3072e07a4455824701da01a40d8415f906e23dc17e88f90d2e1d4c3af87550eb61a8c33f87a7111622fc0af87b911e1057e4948bcd0b8a0374549818513661da417e80330a6207c40f6815f032a15f410e8b6082cf0bf406e87a7117e09bc0b388e484df186c30e84df09ba1cb4137859317a909be15282fd01ba00cc3d3888b06f2063c37687f9063e20642bb88f10a6217a43af87550d4618f44948997136627dc54c81210d5607b407b80f311ca189c137864306d119ee47a86ad11b2046c1b2867b06961f5c1ba467b8cf623e23ebc7910ff20a4440e46ad8fae1ab414888190e5a06d4147831510a520ae2cb80650ec11ab664087f9062e1d0442944a5854e038406f80d311221294181467b90da127c47b87d705fa00cc2f3875512521d7c31e87530ed20374356812102462a4c04b867b1056214c418c33f056a1642415c0330f4e22fc18b8b6b035d1ab624f88f705fa00cc2f3875512521d4c3b480dd0f4e03bc4d5882b10a60c5c5b5831516be1fe440c86ed05220dcc191876101221ab2415c0ef13a1207618f8818902708442d047fd8a0e1fce083808e8f7315dc2b7881917aa12e43dc47db862a15dc40c47bd903212fc3dcc31f0ff109c61a2827087d715c41f547b595de0b92279c365130613ca3d8c315103d1ebe14b8741036a1a523d6c72d06e51e9621b85d28f430aec15e801e8f3b16ec56a85470fd90036006882a851f0034147412f801a04ba14bc00d052d09be006826e875700341d54247801a091a3cdc00d186d194600686508e8300343a04647801a191a160c00d0581084e0068212823f003408f45bb801a16ea3cbc00d19d5150e006854282c700340b1452d801a14b2202c00d0809022e006808a8a4b003429244f3801a13ca3c8c00d13351bb600686ec892f003424b4785801a271a243c00d090d0a36006828c8f0300344d1476b801a1daa3bec00d0f411a560068694871300341c4438f801a0e3a1f7c00d07dd1de600689ae87e300341f8438d801a0e323bac00d0f211d8600689a08ea300344a2474b801a24fa3a3c00d11a91b8600686e0853f003414f4745801a1fca399c00d0e89151e0068546811f0034047472d801a28aa364c8730d921ffc1a28b190dab12e45cd46c990e60d1418f8aa3103d1a9e00684d913de0cf446a46898416023233ec04516e91936266867b09d518de23b846a874303545fa4021801a18cc3a4836507e217fc2f780210c6e0e82319c3650c6518de27283ea8c671cdc18d800d0e6e02bc3ac83f10c3d18962a9842318ed17c60e7821100fd005e52d846e801b003400a8016801b00343dc45ef8baa163a001ca2500050c7618e80028b431dd400145978ec2000a2caca3300050b0616080028b232a0c00145578aae000a150c2a1000516364e28002836306c4001458b8c66000a2c3cc170005047e08f80028b07255c001454d9332000a2a5c9dd0005152663d80028a8b272c00145439986000a29fc637000514f640980028907120c001452d94d2000a202c405000514ae3a880028a532c2400145278f3a000a292c98d0005141628280028a4731540014513964e000a281cc97000514065f7800289fb226400144e1966e000a268c587000512c64df8002893f30340014497939a000a245cb510005121e4d6800288cf2f24001443390f6000a1fbca3900050fd65248002877f284c00143bd8a7a000a1dcc9bd0005085610a8002841f083c001439f8a46000a105c20b00050cb61dc8002864b1634001425d8b2a000a127c591000508a628180028423084400141cf8a8a000a0d4c53f000505862a18002820314b4001408d8a56000a042c527000501fe294800280a31494001404f8b16000a026c5010005012e27e80028047247c0014017801a17bc3dc40158a92000a006c023002e003400a804b0e460c7c3858571096a0fd2025c4bd004501061c9810080470ef41798023002e005400680410eb2013c1de85d90bce1d7c35180df13660c7c0464023802e005400680410eb21d2c027815900460ef42ec85e105a2021403f804b009a1cdc48781cf0bce1d543ae89290e42256c26180510e5a1122028c051009a10ac21684730f4902360f481a90e15013e0278017001a005439b8723077e0cb2043c1610619013e0068015002e1c8c04687a50046021c2428797077a176417985e70ebe1a8c4ac8747037a005c00680150e96013c025804d026a032c4d981e9044608a413b829b0a5e2b2c3da408d8046003400a80170e4606f41de85d90096013417985e70ebe1a8c04681e90e5a26ca046c08d0353013c025897e811b0ef42ec82f30bce1d7c3518041010e178422b8499009e012c3c0808d019626cc0f481f10452153c3d6408d801a005400b8723004606f4025804d0269010602083bd0bb20bcc2f3875d0e42021c011848f0f2e005c00680150e9612fc391831f0e1610cc646841505d9010600b8015001a1cdc00b800d002a12fc2e54023877a0a9401187a5077a176400b86a705ee179c3ae87210eaa24a4043800d002a1d2c2f08041011a1d6424f84eb098601345e6842b023b27f4001408d80461e9404384770f2e10dc02083bd0bb2005c35382f70bce) (ReplayFast.packedGroup 6 0x31ac260470d8ada07d2375c0dd13651ba635281b88dcb0ffc59846df8e5a0a640a6821c8d8f083c4e446c39252265c5e8410d8206038c626810d011d1aee07380e30e19162e20281030b151aae1ff87648d4f1d841ba46a58ec2072c00641b986ea0ddc0dc872c859708dc346868505950a263c285bb069a0a241ba466785ee28d2329c1b90396023a327cb2b0c15191e18a884e8c7301a4113463790d218d618c831b07a70f4c40a4297852e0dd40e58546853f072c0dc829e89cb065c2724493886e124a318c5711685185e2bd80508bdf34743f44187812e06ba01bc037030d009e01b80268bbf00dc30b445d806e117213ec03704f905b601b816c879700dc1e545db806e2492003c037000d16f601b8c1e89f300dc27c41ad806e06b2141c037050508ce01b82328b0700dc65c41af806e06ba2aac03716e5152e01b8b948a8b00dc4b2453b806e2e1227ac03716d1139601b8ba687d300dc1f444e3806e1b7a26cc0370dd5135e01b863489ab00dc32944c1806e193a03ec03700f912f601b86e4897700dc31844b5806e293a258c037128512be06e893c893b1e3c470449b8aae084453e8ce887b308442c14021913a006c00e8013004107e60fc83d8893312bc2e944958f8202bc4044493865a18da248c22904160cf214fc08f053e0c942da448d97522482013c19f004d0fee2ef83fa89131774333441b8bbe106a13ec2f10b7905b60b6827c82d705b40b541718bba05c210cc5db0431120617886a485f3154c17c440b890a102a23ec5dd0d7511d62ee86c688cf20ac57140b38bde02ca219c4e5093110a6272849a839b13940e6442589ca1302210c4e50939107e272842888071394212440189ca138a0afc4f502bd071e0e3815e8397072c0af41b7836e057a0dcc1b902bd0ffe25a815e839307240af43fd88ea057a1f0c48102bd0a3623e815e8477124c0af41f98842057a0e1c41f02bd06fe26b815e825b06fc0af4119897a057a07ec48d02bd02c624a815e80e312240af403b811202043ba4037806e01c42b7803a80e301c44518037023222dc058849f119e10041ff8033096a12e40af87f101fa080417988bb0a4a20ba08cc04b01da0fdc51b84b703f215bc00d86e881fb20642f340b190ca00dc2bb853a8077007400d80130dd100de0588865107600dc24f88cf0162046401d882f05e6230c03888a3006604b44c788cb096203f40e1412d80e2228c24f88cf006e02c408c88c308060ff43ad867f025a070c46585310b49070e25885450e9504b620183fd04ee124446584b101fb0d6414640b1893e233c01d882f05e6230c20183fd006603f4425812d0f9e02c413b829b119614c43ab84ce816300dc0af849f119e01c445180b11196125c46988371a3502c601b815f093e233c461840107fa02c2096c40307fa1c944658531131e1d6c33f85a481fb127c467803b105e0bcc4618071114603b4200803301fa263c46584970536234c2aa8d1b04062abc3e740fd806e20640af403b806e057c4618071114603b424f88cf08020ff401d86970d56232c3e780b1899e2ddc3ae403b90ca20ec01b80fd023100de03888a301da127c467840107fe00cc01d803710ca0bec51a87530e021da40968b71105e17042fd821108b2212c45d82b5065a11f419e846709aa0134323403780e2228c24f88cf08020ffc21987cf05fa00dc23e848911761afc45b403780e2228c0e184bd0fe203b418f83171022212c14887ed0a8e01a421080b107c212ec01b41c38372072c3a281c30fe20c7c18b8811109608ec2a38309061a0af452044338392280c1478811062a212a19ec32d00fd00ee25d88b71186127c467840107fe152c43282fb00761afc45d403b80e2228c25d88b710ca02bc3e7849311a603b419684d913de00ec3b88433067a1d2c15f454b80e2228c25d88b711a6127c46784010066125c28088cb0a6218e43e782fd0bd21d4c38086c30a4a152a31cc745097622dc469840107fe124c03586a7027e22ec0658bfe80e3127c46780710a6e00cc31c483b8622212a038c8cb0066127c467807102be20ec2f3875d0d260ffc1fe8573118614d41e48397097622da41dc49f119e0bf417982fb0f9e20bc432811f0fad20de3a9875d0ed21c845e38b8306462be2038c49f119e00cc03888c3106e14dc31cc639175101c624f88cf0a6a206424f8071119d20de2b988ca905712ec0af48198eba1c845d746698b0a0d3c1bb45858e5a0df229dc31910210be614d8aae825b0cac5e34119825a046429d412d8b0a04b42c2866905f22a922c2c585015e206440ec4bf11c5206625f86688b0b00cc2c247f985fa0bec3e347db85260a1c04747d79056008a3dec10313bd1ee603288cc8f4f176442645b78b6e16fc4d2474f8af604022a7c54f14a1099e0e282668e4b0a6c3a046ad81da1aae035852c8d2f084414d8abf0ec2165a33dc04b0ba5164e2e7810088170cb43a743eb809e18621b4c27b064e0dc2137c1cf0119091e23b83b882bf091c3de815e848f0fac0af419b8672160455c841c830f049c091819b149d059e6858a05040e03cc5be415f830e127c47b86ad11b2057c14d8167106e1e443fc8cbb062e214a0b3c2fd01ba00cc0b385e6822b04540c4817d06f108762a3830a82cf1d7c35189b30ae623c40f8840a82bf127c47b86ad11b2))) (q (q (ReplayFast.packedGroup 6 0x211a150c10b04c7084420441af807221ac18c81af007221ac1888851056a0d5440b8b210d6a33cc5f541af835e1fdc477803910d6046c0efc4bf05cd06be01c831b10d5043615c8a4d087a08340864187850e0f520b1c05f15f904c642c83170ffd04be4bb8939116504ae07280eb0e6904a6035823b027904962f18b2b1675047e40383170fc500e63568211023e00e4150822307ea017c03284870ec2174415c82b7133e14fc38a83f10e0e0fbc085812b026200cc5f58a65082e1d643aa8397085a318201cc11f007201941108549090d044e2f1892314ed00e601c81c5001903661f8838f0b3214aa01cc11f0422121c3b085cf0ba20ae415b853f0ca2041c085808f0a560c742bd8373021603bc29680150a5e162c08f87d710621ab40e481bd025204bc22a80d90072242206cc03301b2178c3a987550eba1c0449487210226325440141138226229c69688d6822711443fb88a914e6239a06cc90d1166216c47685fb099210544b840399162036401985e30eaa24a43a98769042220c408f8859022623ac0928591090e0ba4191834b00ca040c48582230bf62cec306857b054e14ac27b81df0e760e3c216803911be03f413341259062216408f821105720adc00f805f044607ec3d84113842229340858a7d02260adc2a689ab11be007c47e850714e61ffa089ca4d0216058c57d40d998e2027e2ab858b07b210142a6859119d2019413a8112813b071c0db808e81370d54622409986320c4442c881f06361ffc00884bf11be02bc3ee82e712162324038c0e3179e1d2c1ab8359037618ea016c2c50f7e0bdc07b8a270ea624cc177844d0fd20c8c2bf82c50f7e03dc17b8a270ebe18f404e812500fa1d4c49982ef089a0cec3bd8339030e033406c82d70d46032c3808755125200b43fa875704061d6c33f89970fd6115c2ec87ff00e20264258809f07821fec67485128133026404d80550b561fbc2bd860901da098a04fc4bb0c56076428a409d80fa0b143df80f705ee289c3a9893305de1fa4226833b0ef61d7c31e8339030e1a8c06587010eaa24a401687f50eae080c191875b0cfe063c0d7809d013e33f43ff80710b5907860f084d880e314c429b87fb0fde0e8c03883f708aa10e428142d7858a1efc07b82f7144e1d4c499877b089a0cec3af833900fa18f417782cd030d00b607b82f70bb210b453080dd159a26cc0918121005a0f1404b84b0858b046c03e82c50ffe0b5c16ec1c919ed0b5e3f482e706320bb43f142c580fa119c1798a270eaa24a43a9876912661dec3f5807d0bb210b430387e903920a3c3f38a051a161d9c5b580f903b2112410380e116f909963b48265076a2f5c36785f709c50996301873b0ab60ed40f1c6d1097905762f386bf15561d741e18b7682a70a2c2dd407d89920b5c195815303c60ce403e85d90bc61d4c380875d0e421d54494875f0d460bcc4f8826502ba1fa425f82d310d1099643981f1058901f626482d706460cac199807d0bb2054c2f1875d0e421d4c38081e304ca1d54494833905ba1324392881105a70b542168447161e106a132c7c7105e1f720f1c5d902a6178c3ae872105ae0ce419d84c905aa078a0a9c2d706660bcc0a482d700fa0cac16985d909920bcc2f387530e022ba422b8b410eba1c84297832308be054c22d89f10a6a1d34325415389920b5c19582d305e617642f387530e02115c5a0832300fa1d7439081e908be2ba4499852f05a21784392815307520f04638804b0a421ca446f8433075a08e402f826501de04ea1d4c1e90a5e22c403585a1195a192c10189830a721d5c0f781eb13161cc20a9c4c905ae0cac16982f30bb2179c3a9870108ae2d04191807d0eba1c8422f8ae9126614bc29b853102a607a4456806b0b4232b4101820f05221d5c2dd881b01de04f40f781eb091e0fec46d41538a6e0b5c191832b05a6176417985e700fa07a426487530e021d7439084571682117c39285ff0a5e012c2bb8521072215bc555854f075628dc1d48ce902a61df41f789950d11153e02588a70eca16840ff815304160fba22dc1e90a5e14dc298886310de15dc1d5880908b621a222fc5d915d207a43e3882f0fba14dc29887cd0fb215dc1fb87c10fa6116e0f781eb07f50b4e17982d285bb19dc42141ff83fe153a16ac7cf09d50b4e16b85d90992179c3a9870115d21d74390875f0d4601f419c833b065613ac274809f035a05760ae8a8e84c7080c16a8c110119078e26487530e022ba422b8b410eba1c843b4826308da106c55d8c070afa078a131c75d0e4234b203ec4c901ee176433387530e02117c1d9893305ee0b5c16982dd04061da422d85c117ae15ec046833906762ba43ae87210ebe18f4131807d0d0e11b42e28755132e081c0e9878f0a5e14540d481cf11f90b4e2e482d308b51b7e3d086de905f0a6c65b48198fba15b404a48118e52237a16bc2f305ad1fc6035848f027d104e29b894f1a590b5e2ec8a850992115c2ec89330e021da416b8b41122e278c3088a0d01f617e42fb82d90bce097c3ae8721082613a23e7c09f09d11e3e3908bb88ad717ec2ea85e30ea61da44f187f70c1e131c306857b16da1d74349877b0fd608445b5857d0ad6195c2098523183a1fba3c2c72d06e91a9614d86a506e9061e090818702451dd62b88c408eaf00cc54f4745896a) (ReplayFast.packedGroup 6 0xa440485d910161dfc2f484af0ea61d540f981ed12661abc4948b631a0a2a4c0ca86b306420cc4314813d0176208a09ec333027902ee152861d06461d1c20e82db0606024412c84b481631184563881b017a2014152803105ee1764405877f097205142ac80b10a5e14c42ca881e8163251c06e85e9095e1d540f6892916c6341402185da802f115c140881501761f8c05887c1028e14240148809017a0cb40768317100e05541dc801712aa003c15e821d00d21bf20aac5d1087610f44628154828f02f4402803110161dfc40d8027014502c605d87e3028e02c20a9c04d0af1051e014880902531d040a9828e817702f4402803105e60a94563881b0bb204a43e080bb052a03bc16d89330ea617a40ce8a35104502ee0188281102a037405e880505e60a940148ac710360564405877f0542208c199833b146a0c843a9875f0eaa1acc35886a3125219bc1678b63028e02ec0ca42a1864600a4404861d09be1cb41bc85010dd90a5609487c1017a20140188029158e206c140881505e60a940ac85d910161dfc09e8823033a17a43a9893305b2080c07683be827b037417982a50bb228d43a9875f0eaa24cc3b486a312520b6c1e382cf00862d8c07981ed032a176c35985f70642059c3064129805220240de8295027a04a214ac109005220240de8584850312fc21b8031017a20142ec87e30502173c1798317100e20ac37182bd096e2b0408b870b10360e944c787c10eba03540cf8be0850312dc0a285650f4909ae1078aae833b00a4404819d006103d60cb833b01e9098e2848031017a20142ec880f04d214d44c2425b853e0df2110c2f70427067c4bc40c5896e03120cec531092e207a014cb07005105c6101826b083a0c8c186410d864e17aa014c03102e2206c2cd83f3021a088405e88050622084c3af875b0cfe1d74349875512521b143a987011266181c411880b0efe05142ac85630aca098c40b825b040600a440780ed09c100a62988a1b12660bd42ec8b2d026e2b2c014819d04f605d2131c2f504da0bd4555842d0a62286c17a85d907360e741318369064e09ec2d385ad04be139c16c82af07f5098e62d841a84b700c440d85310a7a0ecc196880f04d22fc2110c31b02321f8a109c031017a1e3440241f98af62eca0d5c091050206ac20c874b0e1d077e0c286270be6096c4d941db977605ee19482da82eb24cc1528757083a05d426084bb0d16189c0ca81da82af06ac0ab417186361f8c25c811681eb03d40b884cd02f502d649584e705a6112405a80fe83ab093c31041b7836e11320e3c2f30bb204d4077863f089904f60de80bd100a00c4035813d090a205c03e8823180a1cca0dbc3230f59029612f8535014a103c1e783c900aa195a0b3c2f71a16097c15683c71366074c0b341af8a3e147430b85a4833b0ac469441738a6a0cd42f1410b8b4e05cc2d240fd85620752041c0bd100a0bcc0184067885a08ec041806701fa24ec09f4073842203b403940bd817a042a062c43708ee03120b9c0a10505047e108854d05c9043608688148217042c24a88151012043625f8aa48217042c15a810d0c5e0d541b185690c3504364048aa50236077c411410b93ae2022083c0ed0921036626385f9184633ec16a864d0359031619683b91296062c20040bd8f2220c408f40b1862e201a054c81b01470ffc560409b885a13242454031893e208200cc0190fbe00c40ce887480e70d243b0872d157900c600c80b10062026c410403180621d845514031842232f44cf82e9006229f44f580a7015100c64188211197a267c172834b05d2020c2cd80bd035214bc14888ed12c6036403980c50062088c2e9885b054e24342fd84f7009a07a447f85150e4e1cec216879911c100c604182910442028c018852b009a2cca05ec29104222f9c2a4822b14fa0b943b0834b068e01a4674807f011a01342cc40b1842200643ef8909039e02c414a8033033a21d4418869717ce1524112859710b622cc53e849b05d20c8c1a588ed017a33a447f80c5121a02342fd857b0d4a1324210861501d21db4470849d125229c2058c82100321f7c0ce8cec813720c443e40198032208401c831910e9006600c809b01621cf2060c21106c502c601c88750b1e243406082930161030602f81fb0422088a04dc03910ea163c48687bd0572026c08180c10f3605cc400409b803200e443a858f121a026c15c81030f7a233442d8065199a0c4a00cc03910ea163c48682b70f72006204dc73d02161cf402f803910ea026c10889ea8137017c0fd8187015a115c04781071782026c09a80eb0865042e0fd88128033006415b820913d6233207ec08f0dba071c0fc813d07660dea055c0650161026e04d812d038e06dc0478111030e07ec05581030b9502ae04782e30cd9026e04d80fd027a2f04081808f0222061c0fd89f9015503f604d811b01fa08442a882e714c602c610880ad08ae23343a885cf05d60c743f9409b813603f411d80b105f6020408880ad0422162c6418cbd0e2a1c1c1368758816302c41088c8313d5026e08581030102044404180ad08ae08442a18cbd01b20c4404d8846807b189401e8212821701940e3813c815b06bc150810b007202b41318842815b0a8408589b700720bfc18a80ad10120434406873685430c4408589b70542275c336810d101a)) (q (ReplayFast.packedGroup 6 0x56e205832d00d603b40838a2d0ef1050e0568826816f10bc26385f907c6175414a85e30b021d4c3aa875d0ed2129c49487210c9a07245b1844717720b5427584bb0d9619c4015815b016e18ac1598142844b17dc5d8417392661da4685860d04061d3a04ac5710129029e1b387c680d30034011c49f0fbd003615687770f9200cc26d87c700d21f4c00687dd10621f1401180a70bc61d4c3aa8769132e0abc3f085fb16d62db413287d902e60c8c3b084ff012213d426041738066178c3a9876904ca1f6416281730f99008e26d87c7001a1f7403487d310621f14156802314f61f82011c0a70bf6008a053c5370a621f3403987d8804708440f480330bc61d4c3ae87690d2609943ec81f1002e0a44112822301da014c647400d89b61f1c14d800d06ea1d84053802280d301a42b7809480d3136c3e388310f8a0ab43ec82af0fc217ec15887cd00d21d84162c03304221a5c29285910fba1f542e78531099214ac2bd829480d30ac43e684db0f8e0a640348211057303b411542b1903200cc15787e1055a136c3e388310f8a1f6429a85e30ea61da45b6875b0cfe1d7439086930eee2dac1588415021616b4108857b050602446428761079a16441d9859285630ab420a87770f9216942d6857d04fe34b4645865709ae307426c42af89b629ec3e341138a62044a08fc2a50a6228843af86a313ee1d544cb87530e0200cc5b283af0a2a13ec22e407380e6047a156c119055a1efc2b8829f863e005a0e1c1c302c20a7a156c3ff13e50a860b084e0827b15dc18c801681ef09242218365027a2c1405e831f144e1f943fb87bf0ea60a9403e80f712660b6c40183231632187a12bc5ad04ae169214ac64f0bc5032621f80cb01910a3600e801300360e2a144c0af0fb10a164778901077a22d2114c229071d0a064af83ec84fb0374216827d089107f60fe801684d30464444426587b208442a687b4832713243b4870117ae064c30885c30b82099422c41cd8e9618820e4ccfb05aa13020bec781002d05b624d82110a4d057e33485010b7500d601a849f100100fe00b803f0fe9029617e82f30f7e00e43f240358ff600d43f282f3144e1d4c3b480a51006057c3df8933055a17642988315002e0a4401f87f5095e07a40b6805b031e1fbc1bc83230e8e0b6410180ed0c7105b629882f30bb212bc0f680dd144e1d7c351877b0fd60f1c3ad867f0c7a05b454c812101e6189c3218c8682db016c3fa89791055057e18a8289002d029605280350fca00b43fb83330bfe0ab42ec859b05fe11d423e84c30af6057c3df82f7144e1d4c49982d90406148c3f7816d00b61fd20b6c43702d9057e0e483e106ee057c586842711a214a2052c0350fca0ccc01685fb055a176405282f3144e1d4c49986af0ed2281420e847516da2dac23e8315098e15f405c830303ae0b2a052c02d0fee0ccc2fd82ad0bb21fac3bd82f70cce1d4c3af87550eba24cc3b480f5132e1a4c50282d908ea11f407982030af615f429187ef014a0e5c1cc8395086900d618a8017052229ec374880304d20dcc01c82110b220bac37382b902fa1c8c0e681fb006909a629883230ec202442b542638aee005a12dcb6b0215096618b8b10806315dc018419d94f606743c88802833b29ec4188a5c8327131c517416d87fa1af202bcc8500ad055601c882c828f09fc50c41458a62020a09ec017022f12fc08b40a9815216b209bc53714421d6c33f875d0e421d544cb875f0d461d4c3b48933082a00cc0f88d0716ca020c28a85b7033616b41ca839909f609fc2c189fb0c4e183c61880cd02d9045e434808b0c8d02f666c8aff0fbd02c610782228153092c4da40a3803220fa041c1f10a3500c618a801680532d8c2ed4017802e020c01484bf102a00c440780bd100a1764563881b04d214d42f48755132e24a4354405b962e1d5449480dd026d00a600b880f015220543f180df062e201c05187c10052098c40d8031017a20142ec880b0efe04f45608b971046128429b841512f228844c2819303421d6c1c9867f00b500a6014880903920a3a051c017101e037c05e88050062028c1318221172d028e00b880f006202f440285d901461b6c40d40a98fc6005c4078029101200c418b8807105602a405887c112f2063c14740b18062005c40780bd100a20ac11080a9896e045a00bc017102e02f4402803105e602c440a80a900fa051c0188017102e02f440280a900fa028c40d8029101214bc298881f03860a6c12d40a9904605140aa819d015105560a28031002e205c0588815017a2014179814782322b4c3f14145904602c440a8031002e205c05e880505e60a941e0880b0efe04f456384b91036045c4a3819d156a2a043a9875515560b340698701132e0e6c28a84f909f6050626283fa827b00a440487e3084a0c5c2548807068a1872058c017102e00a440480bd100a00c4415807d104612fc3f184b7062e05140a08806802f005c23b8815090a1f0414684570052202405e88050062202c3bf80b10fc60c5c40380bb04e2208a05dc19f01ba0a9417b8d1b0ea61d7c3aa875d0eb6009c2f6893301ea1a8c31e89290e4219fc1e381ed089e341414284ef0c56144420c819b097502c60ac801708ee205424287c100622b1c40d80b1017614c440f84d10972051205dc0dd017a2014152803105ee) (ReplayFast.packedGroup 6 0x294179803302da01044c78755125214c428480df15a6261464a809711dd060e094885d062a04e46408317005905b6386802d063621dc0948a5c8283110c07bc47906ca0abc064c31f022e00b2062c4bf0059029605280c50fc221dc057847911c50316420803904e502960ce88408123155c6748457015a05b2033c82b11c500fe11d806b1782019a01ac0df16c500c608c802d807e00b43df81410ffe032401a81290fcd00b601887f5012200b44154091823603140d78182805b127c40081410ffe046c062803f019200d43f387fb0a620294513875b0cfe1d4c499875f06ca00c43fa877b06460d1419f854710061f94048802d01ea11343fb80ef086e091c3f7841502f503160a087ff007e032401a87e70ff6127c40080a500621fd43f5877b10621f94124882b100603dc09b80c50fdd060e0a087ff007e032401a87e7061a060c0188352835f05043ff803f019200d43f38831023600c43fa882b0fca05043ff803f019200d43f387fb093e200405280310fea1fac3bd81af01ee09240628803026e1fba0d7c4ad1119066e0bc85a704a6095420e417b83360a0c2d6414180621fd42b6861e827b154c28640f987221d6c33f875d0d262a840d740c980621a6c3fa40a5814a00fa060c4d70e2d00fe3f48319006200fa059c437048d0176076806b020e102c3bc4031806201743f280b3006201743f282b50c0e030440140b390621fa2032c1410bb50176032805d027a1fea02ec0650632033c02e4099926610743ab832701f2177c1f2817480bb019405787bf093e20042ec80b3144e1d7c351803106320a944fb826d0fde01ac076844306de200c0b387ff02f61fdc2988755132e1d4c499888900ba2c94191874b083a0264101822700fe07a427b851480bb00c4148849f100202cc513875f0d461d4c38083b30d7e2b3426180ef0c3218741cf874b0132089c02e81e90e461df43b580c9059d0b5e13d8c3b06d109b60b387ff02f61fdc24f8801016609b20bdc44306de200c05780310f7e0d9424f88010166289c3ad867f0eba1c84349875512521fac3bd82d70fde0e5c1a8817b072e14c405781ab082a0cdc28b83ce85af121419687711111019601887e90252019204bc3910905019601882a5093e20040598a270ebe1a8c3df80dd059e176431e82ff0fd61dec16b87fb03e227dc02d83210d6619140ca80f300ca048404b805885af07a424f88010166289c3aa892914d61632059c49f100202cc17987e4816700c415a883101821fa4059880280630b5c3f3866d0fd200c401a40678eaa24a43a9870100ce023a052c49f014a200216cc1f1019d0b5e3ff87e7062a033a14bc139052d0b4e3be830a84d31c34401831f019d05ee1ff8268810303ec0bd403d8102189401e83b085971ddc3c180390f1509c600e827081a310c40688448858b04e41be42b3880211ca04ac09511b50a260b384b284e3006c00986330e910256144886e802f025400b4249849209c20b1c163002d054e124815282e309240b84187830e005a158c631002d01c60388016852f0a5c00b42af8eea005a14fc7af002d0a563ed801685271e7400b405d80ba005a0d8c1b1002d0a4628280168223044400b4217842e005a0d2c1a5002d07960f28016850f32fc00b4267849215a212fc9ed002d091639f80168023004400b42439546005a11fc7ed002d08de34a801684472c8400b41fb93f2005a0fbca07002d077612489f483af09240ee407580ea005a0dbc287002d060e11f801682cf15c400b407780ee005a09cc291002d04ce12482428263092412240cf8aea005a05dc1fb002d02e60fb801681330a4c00b4065819e2ab2020c09900821f74032812910e5010639488df00ca02644398831107a01043ff849f1212225c3d986c91216022c1ff86f2811701f405d40658262010614a80410fba127c48482fd00ca242c51a875f0d46022c42c8831107a0a9439488df01ba0b3c05c801703e223f425c856f173502e62b886d4811701043ee849f12120bf4032890b146a1d7c35187530ed224cc44b87b30f2220f423e808b062a0b3400b81671711022e17e8a350ebe1a8c54780dd097e237a032c0410fba12fc46f80af10e6022c09c84f28083127c4848041013221cc01c883d05e60a9408c80330196057c485807d0bce23ac3a9875f12661a8c16781e901720c8c20e82030306088c03281330a8e216418a8489002e174421d892e83070264439872d13060d0c09c40b98082026443981bd01ce085c1b98017062a1b7c42c407981de04240db404182320264439815f1216127c4848039107a06f403e88eb0082092405c83730e5a0a6414581090a0e01e40a68139862a216205cc49f121200e441e8323038e0c54032854710b1010624f8909013221cc01c883d0bb204e4179815f0bce1d7434987530ed21abc499890b00fa23ac15588b108f6237c15281bd0236056444b87b3002e085c19181c7089a107427f805300ca151c42c85fb08fa2db423a825f01720c0c0eb855f081e08dc346868f0da201041f44139813221cc0de8267027204fc02f849f121202644398039107a0bcc07781bd0066179c3a98933089a0c8c10b837300f2060c3964295813221ca140c577053d099604481b50f2d0986264828084a30c5c049417984be098420e417782f205da0e4c251002d)))) (q (q (ReplayFast.packedGroup 6 0x2bc0008069099602b2002c0330bbe0f9c00240098a620bec01985e70eba1c843ad867f09de0db42d6400589821514313842f09461e4a000c63501b60bec01985e70eaa24a43a989330636000400280410632101c1528bab175a18d418d802d001212e40b382631281002601985e70ea624cc0bb875b0cfe1d74390875512521d7c35186c50a6200240ab81df098100260bc82d6800b0c640674001855200140e88635062200cc2f3875b0cfe1d743908755132e24a43af86a30ea624cc18d802d06ca17fc18c80cf008204cc0e981d9059e04640bb820501821cec09b855907ca157413180010a62052404a807116021c52000c001000a002450d85a509761054366821a818310bc21684d302ae030209bc005094617f40ab84d480130aa40048005006605045b284450736055c39d84a30a8904ce18d802d06320c4408c86350622130c01985e70ea60c6c01680af1266107419181d5097218145fe80150da5046641284b9048a19d202fc1ed0f52098c38a805f03ca0462096cacd015904660c387fc822f02e415b820907ba32c414a410d891e056a084c2b5067e22e2080c4b9005902662e685fb02e5021e17981548103085404240798666122201dc079023617541b788630ff2016a001c3ff0006009401d856d004101e6437836f11b501b61cb839b073a14ea01dc56d0075018641586aa8077004c16e81cf05360df40e18653039601b4363401f8f0e12bc06440038ada0fac0df801d0026006c1c7838b0005005608c82bd0576005400f849f0e79007e15e82bb002a056400f84530eb1007e15e82bb002a0ad439c82f300660fc41f7803b003e009403e85e70e6a1d4c4998021057a0aec00a838b07de0ad439c85d1037a085c03c83430565007e01d82bd0576005415a87390546173c179803307120e2c17f80cf04c6057c00f87150e6e310c29881410ea61d543ae875b072e0e7449487210cfe1c1c0d5806b010e01840698b6318861d544cb8753126614c417980330d720dfc1c4838b090603b439a807f0102080c04c406186fe1ae40a083970e0e310c3ad867f0eba1c843aa89970ea624cc1ce853105e60e2c0308b6502ea080c076807e810f24cc086827b01da0fe2030c19b02d900ee15d8015057a0ad439c82f30066179c3a98933007600940af83190e6d00ee15e82bb002a0ad439c82f307e20e2c1f785d10bfe008403e81bd0e6a01e42398401011200ea00ac015051e046403080870392005425c80e7002606bc15a8159104e217c3c582f30ade04b43e8886f004a04dc03e886310d612140e640618232039c00a84b90026072424f8875027600940198101010e045c15a85cf021201840ff82ab06e604d447f805910c223b413b80ef03e208bc0b484c900de184c12686910e11042624f801501ce072443a8101010e045c221805f06e604d409f872d021210ca096c12d0c3900ee099803a839b0cb466d41c98632021a0ddc3830d7e221a0d7c01501ce0af415a81ae820304042a341af80be04fc09a846318bd04ee58c812d8e9604061828c0a810f01dc073801502d20c1c39582950176072200acb010f36173c043856d02ce15bc0dd812d037a039c15a81590236017c020820f0a56040404284bf0a46005409d802505ce07ac0d7885f0f1621bc43182f3026d04ee0e6846108d204ea043c79b048209d404341eb904e181c41941af8b1e21d20c8c3d719420f7a0c4c6f912b2111c38f85e282e31714285844a82d7120c41a40f78c4a023a054c3ff0ce5029608c81ae810700cc0bb816b1861019e094887c80b32184187830d03122f7a012c025093e243201bc191033600dc64284b0804b019c05282f3054a020c3f08269121614c40198059095e07c401281670dc9019e480802504c60c7c56e405980ce0096134890b004a14c429b8901116a016447183f7019207f202cc0830fc209a448580250a6e14c4480804b0a5e02943d3875512521d7c351875312660bcc15280dd059e07a4290826307220c5418f89930ade21740168285166205440b8402581061f8405282690f4e1d6c33f875512521d7c35187531266242c17982a50f7603dc1678165004a07ac06480a903de10640cd8554804b029404187e104d2242c07b87a70ebe18f444f87bb03ea00b42408167004a009c62088e2804b0bcc3d3875f0d460a94167863d033e049c01283a101e61d7439081ed0c4e088432184ef083201620fac0a501061f84134890b01ee227c40e81f502ca0bcc3d3875f0d460a94167875b0cfe18f43a98933024700cc1e3805b03da066c10f84b50962048a10fc1a7190a2a620e3c1a7190a049a07bc0830fc2037407b88e281930c640644183874e120a041c08308fe060c43b405d890a01720d7c31f0059020e0418901035e071c01641f59202071e2b781f4835f020c1408900810706bc0168083043d05b61528033032a076c25d414185e600cc4c78755132e24a42988bd0810706bc0168033014a0bcc0b68041131e1d743498755132e1d4c49985310282238c04188b5072e30d437b8053038d020e0d7802d0282238c05282f3054a00cc0b68041131e1d7c35189f70eaa265c3a98701126614c444f87bb078201ac0e381f101060b3c5b2851507220e6c06984fb0906019447741c7837a02941798217064610740e3820303ee1aea0d7c14111c6) (q (ReplayFast.packedGroup 6 0x18f44948721024605841f683a1089e17b4682816597760e740f6867c82c3217c0458123104e0374267875512520bf402d886302c22bcc43541618422148c0a485ee8247133c3ad867f0ebe18f435187531266037417e8531054a26d40b28122812f027404580270a621f1c0a985e30eaa24a404b88270173050c0b088630422320c05c881282c30e5c53c40978f16217c04585310f8e054c2f1875512521d74349875b0cfe0bcc3af86a3054a27dc02b886302ea0fb406f844f012e21aa09bc39b0d85015e2988397066e0d4405a81ed0c46190402b412f90f20434443407780ee1cf200dc12f003502a60b08026813b02740dc809d026e00f204ec011015100fe04e803f015905de3fc811c82d307c437541618a620102054c0a50151054e04585d70bb2050a09dc211033104b6099808e823b1e1c257408b893e21d203fc197099a25ba013c027002221ba013c027107220c442a8259062a04ea013c11d02ee1f64013816902fa223c3d5808b00fd047646d80c9096e058203fc02702fa05a403e88e702ee1f6468d875f05fa1d6c33f86a301ba2a3c08e824b0306166c0bf815300a30cb4076807f00a2083c2b1815a804f05dc3ec816902fa223c3d5812d063e0c5c0b38855128220c425b8839004e236a096c191025a20e4418813b062a21520c8c8db01921d8a096c12d0239060e08086f0825b0c5442a811f02ee1f643d5827d11ce0564096878482ff23f44568c71159505a6052816882fb127c47f4157823e055a0bbc12910aa0c540948855062e04720b4c3ff02c3059c4a0414d82be04d4016810114b104f610e814d011d04ee0be817302da08dc35341378396300a08ec1670202250208acc71008223fc29988b2821f013c0ab405d83060172013c2f70c92009a084c26b0b7503de21b83a502ee124c205877d0452126204ac4b70043059c010408d826e055a038c88105e62d0a01ec13d0276023a00ec2fb156d006e138889c8027000c02780250952000c027856d00260a3400d822902d1003e5ad83da8007000c0d1829b06fa0dd40bf8161003a16d41e88095001d0076192839f157e023a007c4230b6626ec0474003800601c40d18573041e003c01e808e801f0a6c2bf817f06f9000e00e84a9095601c40d1857302c2000c498808d064a16c42d781910d2e0be4214811d022a003c08783b101ed007600e81090ada006a00ec56d00390426084856d002504260d18931071a0fc4114838b07121cf408482a1064a17c4312829b00ba023c08a8473031a06041bc4109836a000a038c1a3000601c425b80c50ada00740bb8beb00fa342408481b282ef02cc0bb8492836b2fac03e85f11685068e0d180ce83670c5c5fb41a3834606be22180c88347068c06781ab863e04020d1c56d06be1d942cd86f1006624c42cd828d1102006c0098229082e1d544948a730be208f417982d9066d0666027826e8317130c077811c82bb02cc249818b096e05720bcc46f02ef062c0ae414f829e0a1a063c5d3018e0c2a05cc0b901761cda0bac1010ce505a60e78050806f035401b402d82d200b20b9c1b3005901d603a802c80ef01dc01640e781ce00b20b6c1c10059057e0de802c81c7038c016415182a200b20a6c14d0059053e0a7802c82bb17fc200415b8bfe1662012c6190049056630e802482af186c0124149849e00920a0c357004904f61a7802482770d34012413786b60092099c35d004904be26e8024825b137c012412584ba009208fc3450049013e027802482330d54012411785e6047a07fc1390525036e2eb812480b700cc02d40c18bae104a05ac5370ded02be2ea8ab280bf0bec02f40ab853a04f204ac1cf0d8d01c649881a280bf0bcc0a1404980060102008c011063600b418c8167097209c200ac635015e0ab400087de80230c640b3831b005a12e41b2804906320c4418d802d00be01c400a801116020e3c1c685d280bf059c5fe404980420092023c457078201ac0978cad0e5a06d4161400186320002002c045008e1d5c3c140018092001431a800105f60c6c02f84070066179c3ae872109d606643aa89290ebe1a8c3a98933054a2eac05782cd06d6112420e844d1256074c0ef865a80bf18d401985e70eaa24a43404049800a18d400082fb0066179c3aa89290ebe1a8c3a9893306360c6420382a5151e2eac5d6863501a6038415280330bce1d74390875512521d7c35187530e0224cc05784eb05aa13a40ed836b083a113402481df0cb603fc0ae83fa8093081425d865d0169001631a80db00020bec01985e70eba1c843aa80af00d2001427585f5031e032c056823901de02ac09a400996c60b3c4c4832f0979001617d800103d2001418c8635015e036c03482d10066179c3aa89290ea61c0418d802d015a045c22b8ae9047206ec07789df15e6032c02f86b6800b00cc2f3875d0e42282a000c311098618d418d802d01b6000400280410b1218741aa8bfc800b18d4057800100d20bec01985e70ea61c0400483190009002602280490259001631a831b005a036c0008311000a002400882b506aa088c45c400989722fcc42a400585f618d401985e70eaa24a400285c9058e1122002c63505f6002420884e70a6200cc2f38755125206143ae872102ae2eb43ad867f132e1d7c35186c50ea627dc04a800504f61c4c1b840958c6a) (ReplayFast.packedGroup 6 0xf3c36b86d90d5e1da4494899716da11d427f822516d600ac0f6851a80570d4400d85fb0006009c2528043131207cc2ed400b82be002c0bf8135029a041403b402382be04fc0bf800b841607da004c009093e22ca004c0030016006c335808b02720024019811b00d603b44ce8163155e011c0d881090146080c476873d054a13241b98323004603bc07d813501c609841f6820103421bd423687691851008e10c82e0801723844ce88a68013004c0204007898212ec3138685040e349a001c009004e000c00d80070baa07c408980c880130324004800b004e07c400d80110006166c00380a90baa00b4156802302aa218a011c0270006001c00d85d50b3602a40f8802d055a00440118039005500b617e811c8057009c0f880030b36001c054801b0baa00ac0bb80a6805703b410884430006006c003859b015217540a18813047601ac330822b0bc60ecc1608c010ea5008e01381f10006006c003859b015217544ed8023055a2bfc08e402382520772005c0c9004e000c2cd8007015207c400d85d505e617943aa89970a2a13ec4da814500561d4c499875b0cfe066c0a582a5148e03740698117001618b4343865f040e1bba004c0230006006c003859b01521754013802d001220b40f888310072032442487cd054e00ba004c02d00120322012c83302ba20d2004c027000e000c00d81f10022166c05485d50bc61d7c3aa86a31252265c0a5851516ca171c012800900d200be17e84ae80131e0c57f80090f85009601380030b36001c05481f1003617542f18755132e05141c8814b0ea61c0408d82cb016e13d436783b509e20092016c0c9004e000c003859b0152006c2ea85e30eaa265c0a581370ebe1a8c3a9893305a207c417982a5136600144fb80d3016e0232011c01110c6009c0f8801101da008c41382110192000c00d80070b3602a42ea80270bc616dc3a98755132e145427b809b067a21aa011c027000e000c00d80110b3602a42ea82f300fa023c2f2886b09061d541c889970289001e24f81af0036163c045801911c2001c4598003004e07c461a872f0d46019c027401f865a177404c800f833e035c33186f50e32049c2278cc9150d001e18f8031035e008c003849f11c2046c24e87b71136000c00d802f004e07c40518019009e1a64350869f12661da45298937125a19fc5b18515038e066c27a85bf0b05001e011849f004e000c297801b005e046c0f880330782163c44d87b711c212740518019009e09f434c86a10d3e1a7447689330ed2294c49b8721125a19fc196804302e2026428c8391073a001c00f80590b521034273800e800f00cc016806f0b3a106430586110bee0ce419d800680df2d8c2d484ed0b0215f40d384e480b315ec30486c10a45007e266827904fe167c4fd801f0b7a08c42b0402d84fe168c2cf84ed032e0f2a011c0230036163c045802d01da011c019899d02be01ac3db88e111da10b4264806f00b221f2037c01b0992009c0f880330196034c070813501de184c38187010e0a265c09b87190ede0364074402d8a5e011c0118027000614bc019801b0782163c0458039133a057c03588e1014623b415284c9085a043c016887d0592016602c813501de184c604870280b3006c2c7808b02be27fc073817f03ae0aec14c813c805b07c401982cf10fa032c09a80ef10c20164309802d045e1c24380806f0d221c6427485a30499043e264889b0b1e022c0af86990d421c0439084f10c262e041d980ef032604d42bd868902fd011e196802308ae006c2c7808b12ee011c0358660813b0cb404cc76912660ccc23a8a050132062a001c31f0005002606e80430011000e020801b000600442b685ee811f006c01380a71a361d7c35181690191002606e8008811b1e1c28a85b9175613e2042c0ed1959013609081c7096900f602681490109006e046803d021e006c0ce809d0bc2023c00d8027006602f400980a90bd21d74390812d023e0942099c42b031504b611f8159031e2212087c08f00360234121811f10cd00f6047801b058a090c0e2803c81d313e428a40b188f603a45328265027e1cb405885ba812f01ac0768097027d02b607687f10b760a2c08440ab807220ca04bcb030e5a0422047c31f011b006c04682990e5a00f40b98376811b0df41ba816d007900a606b80d10051019608f815702b20ddc1ba81810dc1013e05180bd093a2a3a00dc01b063e025a012c0ad02d5007e25887448037066403281910f8e025c013803303e20bf400d80a9003d006e0b087c705fa07c419b88630036209c027810f01560234096401b8f8e0bf40f8833710c603740b48a17009e21ac01284d10035019604b81af004e025c0c881f102a6217c3c58199013a18dc04788730152044c2f188630ea61d543ad806b0e02265c33f814516ca1454076839107360e7427b84fb090621ac0328827042208ac0fc808480cb26d40698064811f18dc01380970322066404788270286115c0998ce9027504ce035810f0266150a047c1f105e60cdc431804f021e02ac012818d011e05042b341998116064618c809683070e5c36140978022025a0bfc0e701c61cf204bc097019e010204bc097051218da0b0c0c50c6d025e013809d02c2025a0bec531072e105405a83c900aa05d612b865682c3022c42f82fd099e03743af87550eba))) (q (q (ReplayFast.packedGroup 6 0x166c10f802d007600840f681f30052210a00ec00f001a006c01885d5004e00bc29885e30eb619fc3ae86930ea61c0400e804500f61e8c228852502fa1e52010c01b00621754013802f0a62178c3a9876916da2dac05b875b0cfe110c335800305062d842a2401d805e00c40138531003602dc007800d0baa178c3ad867f0eaa24a43af863d0ea61da4221866b00060bf406e8043043e00b40f681f31062008462b825b00390086013801b0062175401785310bc61d544948043016e00343af863d0ea61da40cb8022803b009c01780310036175429885e30eaa060c42480b7001e1d6c33f87530ed21234264852510a1003e007800d0236006c01885d5004e14c42f187551252110c238400f801a006c01885d5004e00bc29885e30eba1c843aa89290ebe18f417e80dd0246003c06883a10e22113c0b285ec801f000c013800d005e00c40918406801b006c01885d5004e00bc29885e30eba1c8400680c30eaa24a45d680d1132e1d4c3b484430cd600d406f83ed00862a4c326800f05a20b2c2ef8b6b012620c40a180a6801f00c40138531001a00bc00d85d50bc61d4c3b4875d0e421d5449480df15261934227839100860fb4539803501862eb406889971266110c335804918ae177c30683390f8605ac416400d801e0b4400d80310baa009c29885e30eaa24a4221866b0006003405c80a6801b003c018800d0072003e00d80310baa009c01785310bc61d6c33f875d0d261d54494875f0d461d4c49984430cd6000c024800f10be029c0f5801d00fa0a944fb886b00ae218c242832d0ee20082007c01b088619ac01885d5004e00bc29885e30ea624cc02480030eaa265c49487690d5e011c2fd8b6b16da2e4405b804f00a607a40f6800f0f86057c11f8323044a183c01983610055014e00d84430cd600c42ea8027005e14c42f187531266012402385fb1722013c15380030eaa265c494875f0d4626cc4c482cf0f860e441cb815f047e021c19180db02d5013e0178031004e14c400d80b70bf617542f18755132e1d4c06982cd16ca1114036851a808f006c221866b0062175401385310bc61d4c49980490006011c0278407001f009c0f980310036175429885e30eaa24a45b1804316f61d6c33f87530ed2110c3358037001e0d4428780fc809f009c018801b0baa14c42f1875512522d8c0218b7b132e110c335800316ca0782023c01b088619ac01885d5004e14c42f1875312660124166804680930b2c1798004808f00bc018801b0baa009c29885e30eaa265c22080b716ca110c33580030a360e6c0f0403f82020afa018c02f08860022017c031007e006c415866b005e022c0018296807f219c017c031000600bc0b38060805f0124017803f0dd2000c1ff82b0807f009c01f82ad01ae006c05787551252113c1ce8531132e18045b18b7b008e1d7c31e8b53004e006c0578755125234143ad867f0ea61da429885d5006e17b2023c2fd055900fe0178003004e0c5c14f8092806704e4042402f8092006c019802f105618dc2ea80270cd6000c00e805f01be2ad43aa892914e2218c035803f0112061c08880bb062e1cdc421810305c500ce017801b105619ac3c5885f0c6e175401380df009214c451087530ebe1d543ad87690d4624a44cb867f00660a944d98be90c02011c0c28036808f006c2ea80270bf210bc180873a806f009c0f6801b0c4e176c2be822516c21694050854a8067006c013853114421d54494882b0cd618dc2ea8003104e050c538886300d600fc0db820d057100be00d882b0cd6217c31b80270006029c06b87f90092166c29880af062e1d4c3af87550eb6210c49986a30c7a24a44cb867f00b600ec683878903e607b41cd8037104e00a60fd82110f16217c0c28af316c6176c435855902b6148a011c2df01e208942ed401f95d605e4235400f8006006c2fb85fb03c1002e00580408013127c00d866b011600243db88e1014600643ef80130082003c05e801b004e037420a8533000629bc59c86f50dfe1bec02a893301ea19fc0bd400f916603b400d866b0116004c02088e100121f7c05187b71136009c17880dd054a09f4476832d0046007c0078947005e07b40238043006615f40144047833e0bc437f86f90c7a1c741d08127018603cc2a04033803617743b4802703da0bc4152894701ba000c59e804301a22a4c2e28029032a183432c868d067208d2017c19f01ba0bc454785f50d42199438d8937074213ac0998b3c8047028c00487df11c2006c335808b002601043db827d11da041c07680030046216c01780bb0e7a0af40a78ce4805f04e4116846502ce2204031854702a20b4a011c0a300121f7c47087b70036226c13e88ed065a0a9406e82f10bba00642fd8333013213f433186990dea1d0c27b804f16c6009c0f680dd0086006c2fd894700fe061422781950a22176c0e3857d044a08cc32a400b8006033a004c009093e2382004c49f004e00241cb83c1003619ac04580a30026010408a8415001629cc37d86f90cf219fc38e83c9018634b427784e902de05d2005c41500360f04335808b002604540018027072e04e40af8373064600bc42d800b0bf623b421989e300461dcc0298c4e805f151c1a08075080603fa005c0030272057c1b98323082a006c1e08013022a1edc44d8027072e00cc42d800b00a6) (ReplayFast.packedGroup 5 0x51c2d286571896315a017c10106bd00b600d8050803f03240074009803e006c0044029835e003a004c0290011000e02e80028057027c001402981f2000a013c0910005009633d80028047162c001402183fe000a00fc1a9000500762ab80028037012c0014017877a000a008c9d30005003e1318002801b140c001400b8ade000a004c5210005001e00180730121000e003802f0012127c00380030349001e008800710be002c00680390f910036008800710be002c1c383850036346c3a9876710622112005c011000e20a400787c910be0034441801b005e01f444382f30046002c3a9400f8022001c00d802f105201f4443800d11060e041c1800f00060bdc333875f0eba18f434983a101de033c44b80a901662fc443c4007801a001c00b8637015600bc00680170c6e001c00988df003601f446b801f114e105417985d5004e263c3ae87210ea61da449980a90f3e007200fc00d0c6e000c242806b00660cb40768660802f007c00b8039000d005e00b801f8006025400d4017802e0bcc0018b92802f001c0018017019e0104013802f003617542f3875d0e42000c0078021105a34b441a801f04a100862478033012e039412f401f886e04340588d0901d602fc2c3401780361754013800f002602a42f287531266001400f80170125007e18b800e802f001c00d85d5005e004c05485e50ea6002c3ae87210ed224cc020807d00060a4409580ad004222a2005c02f0036003c0018027086e11ec00580790162024c07580e505220e2c00f400b805e006c2ea800f004e03dc04e8092800f003c00680070c6e1f4c64d8317109e002c4188832801700bc007819f0036346c3ae872118460bf43af863d07421d6c33f86a30ea61da4006879f0baa009c15289b301e62fa4012800a800f000c00d8007012a003c4188258800f001c00180168043105400ec083191600bc20a801b0baa009c4c7875b0cfe1d743498753126601f400185a5003a05ea003caff0006033c0208007005e084c0074007805e003c0cf801b1a361d7439080030ebe1a8c0678041015203543a98933000a009c6838007004100962988915006d00762be801c8047006c017807d0baa009c00688830cce105c09787c8803b321400e4021805e006c006882d12a60092003c02703e607b417e801b0baa00bc29885e30eb619fc3ae87210ebe18f43a98933000603d40cd804d000e042c06684190c4e13b43418609124d00760178415004e0f3405a83b7072a078a007c0c5001a000c1e9400d8016009c00d80310baa00bc29885e30eaa24a400680030886046c0078471003a19ac06e80430f161d6c33f875f0c7a)) (q (ReplayFast.packedGroup 4 0x6400080090052000c00a800100d2009c000801b01da003c00580050022084400e8021007a001c1468131004a10fc1c6800d03cd0046076802900360ad408c80c7061213841338016801700a431b80011a361d5418a892910860ad41dd8024801300ac0358022800f00845fc4005803604940404003800e000600080a5001d0006000800f063e002c67240018006000418f800e800300a400080048007000c007831f0016019401f40038052000c000800f063e001600585ee8007001400980bd00820bcc0018835001203040434009800a02f41798003106a00240058070801320a401488330026128400486f507da0402004c06b0782132421680410baa1c042788451076600b40778b810e361c74494818915e61f2c20f40038026010400785d50006021c29b8b13082a0024008843d004a0af40ee40058016003c00f8005159d00b60c983b50afa078a002c07d001e002c2ea85e70ea624cc002831f005a04045f5402d863e004c020811b0baa179c3ad867f0eba1c843a9876912660d940168537082a020c0a3819b035a13ba016c003005d007e007800b159e003c005807d003e06ac5f5401f802600b403e800f00161754014801f0bce1d6c33f875d0e421a4c3aa89290ea61da44998041000a11c418f802f0a6e105404180b70336) (ReplayFast.packedGroup 0 0x49f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h51 h58 h64 h84 h92 h122 h123 h125 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3977,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z915 u90 90),(R u37 (R u7 Z1973 7) 37),Z3225⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,Z2256,Z3495⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R u30 Z1450 30),(R u121 Z2525 121),Z3716⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2815,Z3902⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u84 Z1012 84),Z2055,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4102,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1232,Z2276,Z3569⟩,⟨(R Z569 u44 44),(R (R u30 Z1524 30) u62 62),(R Z2591 u122 122),Z3762⟩,⟨Z773,Z1735,Z2869,Z3922⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,Z1064,Z2112,Z3351⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u26 Z1290 26),(R u110 (R Z2377 u102 102) 110),Z3617⟩,⟨Z599,Z1581,Z2678,Z3825⟩,⟨Z798,Z1818,(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨Z182,Z4066,Z182,Z182⟩,(R u7 Z1149 7),Z2201,Z3430⟩,⟨⟨(R u26 Z460 26),Z4137,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1367,Z2430,Z3661⟩,⟨(R u110 Z682 110),Z1604,(R Z2722 u54 54),Z3866⟩,⟨(R u65 Z849 65),Z1870,Z3052,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z945 84),(R u101 (R u71 Z1999 71) 101),Z3231⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2260,Z3506⟩,⟨⟨Z526,Z4162,Z526,Z526⟩,(R (R Z1495 u94 94) u125 125),Z2541,Z3724⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2834,Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1020 84) u92 92),(R Z2061 u102 102),Z3321⟩,⟨⟨(R u71 Z366 71),Z4106,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u110 (R u101 Z2304 101) 110),Z3575⟩,⟨Z573,Z1559,(R Z2644 u123 123),Z3776⟩,⟨Z777,Z1758,(R (R Z2883 u54 54) u64 64),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4053,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3372⟩,⟨⟨Z436,(R Z4123 u51 51),Z436,Z436⟩,(R u30 (R u26 Z1300 26) 30),Z2388,Z3632⟩,⟨(R Z625 u5 5),Z1585,(R u84 Z2682 84),Z3829⟩,⟨Z803,(R Z1839 u44 44),(R u57 Z2928 57),Z3946⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4070,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),Z2214,Z3436⟩,⟨⟨Z479,(R Z4142 u51 51),Z479,Z479⟩,(R (R Z1391 u92 92) u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3668⟩,⟨(R Z699 u94 94),(R u30 Z1608 30),(R u101 Z2742 101),Z3880⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R (R Z3076 u44 44) u58 58),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),Z2025,(R Z3235 u64 64)⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,(R u84 Z1219 84),Z2265,Z3534⟩,⟨Z535,(R u30 (R u26 Z1501 26) 30),Z2557,Z3753⟩,⟨Z759,Z1712,Z2843,Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,(R u57 Z2074 57),Z3325⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3598⟩,⟨Z581,Z1565,Z2658,Z3794⟩,⟨Z785,(R Z1763 u102 102),(R u118 Z2889 118),(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1123 u94 94),(R u110 Z2144 110),Z3385⟩,⟨⟨Z447,Z4127,Z447,Z447⟩,Z1341,Z2404,Z3645⟩,⟨Z635,Z1590,(R u84 Z2691 84),Z3854⟩,⟨Z811,Z1851,(R u121 Z2944 121),Z3950⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4074 u51 51),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1172 71),(R Z2221 u123 123),Z3443⟩,⟨⟨Z494,Z4147,Z494,Z494⟩,(R u26 Z1397 26),Z2468,Z3696⟩,⟨(R u7 Z716 7),(R Z1631 u64 64),(R u126 (R u118 Z2788 118) 126),Z3884⟩,⟨(R u26 Z882 26),(R u101 Z1899 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z999 84),Z2031,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4096,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),Z2270,Z3563⟩,⟨Z545,(R u30 (R u26 Z1511 26) 30),(R (R Z2566 u54 54) u58 58),Z3758⟩,⟨Z768,Z1728,Z2856,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1047 u5 5),(R u121 Z2100 121),Z3333⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),(R u126 (R u110 Z2365 110) 126),Z3613⟩,⟨(R Z595 u92 92),Z1571,(R (R Z2670 u20 20) u51 51),Z3806⟩,⟨Z794,Z1799,(R u57 Z2920 57),Z3934⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4061,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1141 7),(R Z2191 u44 44),Z3401⟩,⟨⟨(R u26 Z454 26),Z4133,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1363,Z2414,Z3653⟩,⟨Z652,Z1595,Z2700,Z3861⟩,⟨(R u1 Z827 1),Z1866,(R u57 Z3003 57),Z3954⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4079,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1186,Z2252,Z3467⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,(R u26 Z1406 26),(R u57 Z2493 57),Z3710⟩,⟨(R u7 Z725 7),(R (R Z1656 u94 94) u128 128),(R u118 (R Z2802 u102 102) 118),Z3896⟩,⟨(R u84 Z894 84),(R u37 Z1912 37),(R u57 Z3117 57),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3979,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,(R u37 (R u7 Z1974 7) 37),Z3226⟩,⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1203 u20 20),Z2257,Z3500⟩,⟨⟨Z522,(R Z4158 u51 51),Z522,Z522⟩,Z1473,(R u121 Z2529 121),Z3718⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2821,Z3905⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1017 84) u92 92),Z2056,Z3317⟩,⟨⟨(R u71 Z361 71),Z4103,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1235,(R u37 Z2290 37),Z3570⟩,⟨(R Z570 u44 44),Z1553,Z2639,Z3763⟩,⟨Z774,Z1752,Z2878,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4050,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2117,Z3352⟩,⟨⟨(R u65 Z427 65),Z4120,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u26 Z1291 26),Z2382,Z3618⟩,⟨(R Z620 u5 5),Z1582,Z2679,Z3826⟩,⟨Z800,Z1819,(R u57 Z2925 57),Z3943⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4067,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1151,Z2203,Z3432⟩,⟨⟨Z467,Z4139,Z467,Z467⟩,(R Z1388 u92 92),Z2432,Z3663⟩,⟨(R u110 Z687 110),Z1605,(R u118 (R u101 Z2729 101) 118),Z3868⟩,⟨(R u65 Z851 65),(R u37 Z1875 37),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),(R u101 (R u71 Z2000 71) 101),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1213 84),Z2261,Z3519⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,(R (R Z1496 u94 94) u125 125),Z2544,Z3733⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2837,Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),Z2064,Z3322⟩,⟨⟨(R u71 Z367 71),Z4107,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1245 26) 57),(R u110 (R u101 Z2307 101) 110),Z3578⟩,⟨Z574,Z1560,(R Z2645 u123 123),Z3778⟩,⟨Z778,(R Z1759 u102 102),(R Z2884 u64 64),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1087 30),(R (R Z2141 u44 44) u58 58),Z3375⟩,⟨⟨Z440,Z4124,Z440,Z440⟩,(R u26 Z1302 26),Z2389,Z3633⟩,⟨Z626,Z1586,(R u84 Z2683 84),Z3830⟩,⟨Z804,(R Z1840 u44 44),(R (R u57 Z2929 57) u58 58),Z3947⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4071,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),(R Z2217 u123 123),Z3437⟩,⟨⟨Z481,Z4143,Z481,Z481⟩,(R (R Z1392 u92 92) u123 123),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3670⟩,⟨(R u7 Z710 7),(R u30 Z1609 30),(R u101 Z2745 101),Z3881⟩,⟨(R u26 Z869 26),(R u101 Z1895 101),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,Z2026,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4093 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1220 84),Z2267,Z3540⟩,⟨Z538,(R u30 Z1503 30),(R (R Z2562 u54 54) u58 58),Z3754⟩,⟨Z762,Z1723,Z2847,Z3914⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u57 Z2076 57),Z3327⟩,⟨⟨Z387,Z4111,Z387,Z387⟩,(R u57 Z1253 57),(R u101 Z2320 101),Z3601⟩,⟨Z587,Z1566,Z2659,Z3801⟩,⟨Z787,Z1765,(R u118 Z2901 118),Z3931⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u7 Z1135 7),(R u110 Z2156 110),Z3386⟩,⟨⟨(R u26 Z450 26),Z4130,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1353,Z2408,Z3647⟩,⟨Z644,Z1591,(R u84 Z2692 84),Z3858⟩,⟨(R u1 Z814 1),Z1858,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z284,Z4075,Z284,Z284⟩,(R u71 Z1174 71),(R Z2222 u123 123),Z3445⟩,⟨⟨Z496,(R Z4148 u51 51),Z496,Z496⟩,(R u26 Z1398 26),(R u110 Z2474 110),Z3703⟩,⟨(R u7 Z720 7),(R (R Z1653 u92 92) u94 94),(R u126 (R u118 Z2790 118) 126),Z3885⟩,⟨(R u26 Z884 26),(R u101 Z1901 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1000 84),Z2033,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4097,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),Z2272,Z3564⟩,⟨Z546,(R u30 (R u26 Z1512 26) 30),(R (R Z2567 u54 54) u58 58),Z3759⟩,⟨Z769,Z1729,Z2859,Z3919⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4045 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R u121 Z2102 121),Z3337⟩,⟨⟨Z410,Z4116,Z410,Z410⟩,(R u121 Z1279 121),(R u126 (R u110 Z2367 110) 126),Z3614⟩,⟨(R Z596 u92 92),Z1572,Z2675,Z3820⟩,⟨Z795,Z1813,(R u57 Z2921 57),Z3937⟩⟩,⟨⟨⟨Z178,Z4062,Z178,Z178⟩,(R u7 Z1143 7),(R Z2193 u44 44),Z3424⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1364,Z2418,Z3654⟩,⟨Z653,Z1597,(R u37 Z2712 37),Z3862⟩,⟨Z833,Z1867,(R u57 Z3011 57),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4080,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1191,Z2253,Z3469⟩,⟨⟨Z512,(R Z4153 u51 51),Z512,Z512⟩,(R u26 Z1407 26),(R u57 Z2497 57),Z3712⟩,⟨Z728,(R (R Z1657 u92 92) u128 128),Z2806,Z3897⟩,⟨(R u84 Z902 84),Z1958,(R u57 Z3118 57),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4000,(R u1 Z10 1),(R u1 Z10 1)⟩,Z928,(R u101 (R u71 Z1988 71) 101),Z3227⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1205 u20 20),Z2258,Z3501⟩,⟨⟨Z523,(R Z4159 u51 51),Z523,Z523⟩,Z1485,(R u121 Z2532 121),Z3719⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),(R Z2829 u51 51),Z3906⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1018 84) u92 92),(R Z2058 u102 102),Z3318⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2291 37),Z3572⟩,⟨(R Z571 u44 44),Z1557,(R Z2641 u123 123),Z3764⟩,⟨Z775,Z1753,(R (R Z2880 u54 54) u64 64),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),Z2126,Z3353⟩,⟨⟨(R u65 Z428 65),Z4121,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u30 (R u26 Z1293 26) 30),Z2383,Z3619⟩,⟨(R Z621 u5 5),Z1583,(R u84 Z2680 84),Z3827⟩,⟨Z801,Z1822,(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4068,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1161 71),Z2205,Z3433⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,(R (R Z1389 u92 92) u123 123),Z2435,Z3665⟩,⟨(R u110 Z691 110),Z1606,(R u118 (R u101 Z2732 101) 118),Z3870⟩,⟨(R u65 Z856 65),(R u37 Z1876 37),(R (R Z3074 u58 58) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),Z2011,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1215 84),Z2262,Z3521⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,(R (R Z1497 u94 94) u125 125),Z2545,Z3750⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1703 65) 101),Z2839,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2067 57),Z3323⟩,⟨⟨(R u71 Z368 71),Z4108,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),(R u110 (R u101 Z2311 101) 110),Z3579⟩,⟨Z576,Z1562,(R Z2646 u123 123),Z3780⟩,⟨Z779,(R Z1760 u102 102),(R (R Z2885 u54 54) u64 64),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1099 u54 54),(R (R Z2142 u46 46) u58 58),Z3382⟩,⟨⟨(R u26 Z443 26),Z4125,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2392,Z3635⟩,⟨Z628,Z1588,(R u84 Z2688 84),Z3833⟩,⟨Z806,(R Z1843 u44 44),(R u121 Z2942 121),Z3948⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,(R u71 Z1169 71),(R Z2219 u123 123),Z3439⟩,⟨⟨(R Z491 u90 90),Z4144,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1393 u123 123),(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨(R u7 Z713 7),(R u30 Z1620 30),(R u126 (R u118 Z2781 118) 126),Z3882⟩,⟨(R u26 Z873 26),(R u101 Z1896 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z2028,Z3237⟩,⟨⟨(R u7 Z338 7),(R Z4094 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1221 84),Z2268,Z3545⟩,⟨Z540,(R u30 (R u26 Z1505 26) 30),(R (R Z2563 u54 54) u58 58),Z3756⟩,⟨Z764,Z1724,Z2850,Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1044 u5 5),Z2086,Z3328⟩,⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1274 121),(R u126 (R u110 Z2358 110) 126),Z3604⟩,⟨(R Z593 u92 92),Z1568,Z2661,Z3803⟩,⟨Z790,(R Z1788 u51 51),(R Z2910 u128 128),Z3932⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,(R u7 Z1137 7),(R Z2167 u122 122),Z3388⟩,⟨⟨(R u26 Z452 26),Z4131,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1358,Z2409,Z3651⟩,⟨(R Z647 u69 69),Z1592,(R u84 Z2693 84),Z3859⟩,⟨(R u1 Z817 1),Z1861,(R u57 Z3000 57),Z3952⟩⟩,⟨⟨⟨Z287,Z4076,Z287,Z287⟩,(R u71 Z1175 71),Z2250,Z3446⟩,⟨⟨Z499,Z4149,Z499,Z499⟩,Z1401,(R Z2486 u128 128),Z3707⟩,⟨(R u7 Z722 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u126 (R u118 Z2794 118) 126),Z3886⟩,⟨(R Z887 u20 20),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4012 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1003 84),Z2034,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4098,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1227 84),Z2274,Z3566⟩,⟨Z547,(R u30 Z1514 30),(R u118 Z2573 118),Z3760⟩,⟨Z770,Z1732,Z2865,Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,(R u121 Z2106 121),Z3339⟩,⟨⟨(R u65 Z415 65),Z4117,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1280 121),(R u126 (R u110 Z2371 110) 126),Z3615⟩,⟨(R Z597 u92 92),Z1574,Z2676,Z3823⟩,⟨Z796,Z1814,(R u57 Z2922 57),Z3938⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4064,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1146 7),(R Z2194 u44 44),Z3425⟩,⟨⟨(R u26 Z456 26),(R Z4135 u51 51),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1365,Z2420,Z3656⟩,⟨(R u30 Z664 30),Z1598,(R u37 Z2714 37),Z3863⟩,⟨(R u65 Z840 65),Z1868,(R u57 Z3012 57),Z3956⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1197,Z2254,Z3472⟩,⟨⟨Z514,Z4154,Z514,Z514⟩,(R u26 Z1410 26),(R u121 Z2516 121),Z3713⟩,⟨(R u71 Z736 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2808,Z3898⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1962 7) 37),(R Z3129 u62 62),(R Z3975 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z940 u20 20) u51 51),(R u101 (R u71 Z1997 71) 101),Z3230⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1209 84),Z2259,Z3505⟩,⟨⟨Z525,(R Z4161 u51 51),Z525,Z525⟩,Z1490,Z2537,Z3722⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2833,Z3907⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1019 84),(R Z2060 u102 102),Z3319⟩,⟨⟨(R u71 Z365 71),Z4105,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2299 u46 46),Z3574⟩,⟨(R Z572 u44 44),Z1558,(R Z2642 u123 123),Z3775⟩,⟨Z776,Z1754,(R (R Z2881 u54 54) u64 64),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3359⟩,⟨⟨(R u65 Z431 65),(R Z4122 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u30 (R u26 Z1294 26) 30),Z2385,Z3620⟩,⟨(R Z623 u5 5),Z1584,Z2681,Z3828⟩,⟨Z802,Z1831,(R u57 Z2927 57),Z3945⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,(R u71 Z1163 71),Z2211,Z3434⟩,⟨⟨Z477,Z4141,Z477,Z477⟩,(R (R Z1390 u92 92) u123 123),Z2444,Z3666⟩,⟨(R u110 Z696 110),(R u30 Z1607 30),(R u118 (R u101 Z2736 101) 118),Z3875⟩,⟨Z859,(R u37 Z1885 37),(R (R (R Z3075 u44 44) u58 58) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),Z2022,(R Z3234 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1217,Z2264,Z3524⟩,⟨Z532,(R (R Z1498 u94 94) u125 125),Z2551,Z3752⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2841,Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R u57 Z2070 57),Z3324⟩,⟨⟨(R u71 Z370 71),(R Z4109 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1250 57),(R u101 Z2313 101),Z3589⟩,⟨Z579,Z1563,Z2647,Z3783⟩,⟨Z782,(R Z1761 u102 102),(R u118 Z2888 118),(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u118 Z1121 118),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3384⟩,⟨⟨Z444,Z4126,Z444,Z444⟩,(R (R u26 Z1312 26) u58 58),Z2394,Z3644⟩,⟨Z631,Z1589,(R u84 Z2689 84),Z3835⟩,⟨Z808,(R Z1844 u44 44),(R u121 Z2943 121),Z3949⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,(R u71 Z1171 71),(R Z2220 u123 123),Z3441⟩,⟨⟨Z493,Z4146,Z493,Z493⟩,(R u26 Z1395 26),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3690⟩,⟨(R u7 Z714 7),Z1623,(R u126 (R u118 Z2784 118) 126),Z3883⟩,⟨(R u26 Z881 26),(R u101 Z1898 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z2029,Z3257⟩,⟨⟨(R u7 Z339 7),Z4095,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2269,Z3550⟩,⟨Z541,(R u30 (R u26 Z1506 26) 30),(R Z2565 u58 58),Z3757⟩,⟨Z765,Z1726,Z2855,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R u121 Z2093 121),Z3331⟩,⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1276 121),(R u126 (R u110 Z2361 110) 126),Z3610⟩,⟨Z594,Z1569,Z2664,Z3805⟩,⟨Z791,(R Z1791 u51 51),(R u57 Z2919 57),Z3933⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4060 u51 51),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1139 7),Z2170,Z3390⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,Z1362,Z2411,Z3652⟩,⟨(R Z651 u69 69),Z1594,Z2694,Z3860⟩,⟨(R u1 Z823 1),Z1865,(R u57 Z3002 57),Z3953⟩⟩,⟨⟨⟨Z290,Z4078,Z290,Z290⟩,Z1182,Z2251,Z3458⟩,⟨⟨Z503,Z4150,Z503,Z503⟩,Z1404,Z2488,Z3708⟩,⟨(R u7 Z723 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u126 (R u118 Z2797 118) 126),Z3895⟩,⟨(R u84 Z891 84),(R u37 Z1906 37),(R u57 Z3116 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1006 84),Z2054,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4101,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2275,Z3568⟩,⟨Z563,(R u30 (R u26 Z1517 26) 30),(R u118 Z2579 118),Z3761⟩,⟨Z771,Z1734,Z2866,Z3921⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,Z1058,(R u121 Z2109 121),Z3341⟩,⟨⟨(R u65 Z421 65),Z4118,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1282 u90 90),(R u126 (R u110 Z2374 110) 126),Z3616⟩,⟨(R Z598 u92 92),Z1580,(R u84 Z2677 84),Z3824⟩,⟨Z797,Z1817,(R u57 Z2923 57),Z3939⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4065,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1148 7),(R Z2195 u44 44),Z3427⟩,⟨⟨(R u26 Z459 26),Z4136,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1366,Z2427,Z3658⟩,⟨(R Z674 u46 46),Z1603,(R u37 Z2716 37),Z3864⟩,⟨(R u65 Z847 65),Z1869,(R u57 Z3015 57),Z3957⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4083,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1198,Z2255,Z3477⟩,⟨⟨Z515,Z4155,Z515,Z515⟩,Z1447,(R u121 Z2523 121),Z3715⟩,⟨(R u71 Z739 71),Z1659,Z2810,Z3901⟩,⟨(R u84 Z906 84),(R u37 (R u7 Z1971 7) 37),Z3211,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
