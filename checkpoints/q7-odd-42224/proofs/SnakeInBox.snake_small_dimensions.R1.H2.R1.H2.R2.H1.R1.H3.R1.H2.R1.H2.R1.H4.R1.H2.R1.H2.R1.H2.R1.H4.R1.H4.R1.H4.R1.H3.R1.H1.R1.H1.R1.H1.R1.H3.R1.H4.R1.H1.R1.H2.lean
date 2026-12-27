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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 3020201989) (lf 128107668906183) (lf 974935)) (node (node (lf 1187975) (lf 1597519) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 14295802005) (lf 3490073)) (node (lf 47832447049751) (lf 93696104730989123407855638) (lf 140202833862875) (lf 3391829)) (node (lf 6375612447) (lf 140200686117039) (lf 15638241481) (lf 3441023))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 1925315) (lf 8523833403)) (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 136903762043093) (lf 3309867)) (node (lf 1253401) (lf 66524816023607) (lf 123710025179297) (lf 3318163)) (node (lf 1318945) (lf 11806208975238511067168) (lf 1925293) (lf 1597447))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (lf 127555161325704) (lf 62128917192781) (lf 140203706269886)) (node (node (lf 10134659219) (lf 15302516836) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 136903761928345) (lf 3522871)) (node (lf 119307280507017) (lf 102816283967642) (lf 55531981545509) (lf 3424615)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 140203773485231) (lf 16107044871))) (node (node (node (lf 13490004101) (lf 139650460008506) (lf 13490004101) (lf 13490004101)) (lf 3288703013) (lf 5839151123) (lf 3211529)) (node (node (lf 46730922074117) (lf 136353804124246) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 1794261) (lf 3211591)) (node (lf 120409073885339) (lf 69823350956079) (lf 13208400238713250562086) (lf 3424627)) (node (lf 8265006124671624773776) (lf 1026937276495052932) (lf 1007667) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 15369281699) (lf 128107668971721) (lf 206716307161192)) (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 12618104422856248672278) (lf 3244315)) (node (lf 87421443301523) (lf 105015642841239) (lf 140202699612319) (lf 3539285)) (node (lf 6375596055) (lf 140200551866551) (lf 1117024664621449416) (lf 10200743943))) (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (lf 15637733541) (lf 1695823) (lf 69827243663455)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 123709622509721) (lf 3211569)) (node (lf 31337759285257) (lf 8120639513) (lf 1859683) (lf 3440993)) (node (lf 53328528793625) (lf 106115624206496) (lf 131957100675244) (lf 13422878792))) (node (node (node (lf 1237127) (lf 105565599039546) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 62128917192721) (lf 3227907)) (node (node (lf 10403111059) (lf 16644694136) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 9150593986187843141784) (lf 3326269)) (node (lf 972865490711134356) (lf 483373) (lf 13134550210374361710628) (lf 3359083)) (node (lf 123705863954585) (lf 46734143692805) (lf 62129856716849) (lf 17046683655))) (node (node (node (lf 13490135177) (lf 12885549120) (lf 13490135177) (lf 13490135177)) (lf 11879686285) (lf 14430134419) (lf 3211535)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 3422855189) (lf 1745053) (lf 3408201)) (node (lf 981871590655615122) (lf 69823216705583) (lf 8121032805) (lf 3408249)) (node (lf 2886000675) (lf 927851487757353094) (lf 13651140118577370775602) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 1026915284114751620) (lf 8560262138234951729288) (lf 206716307046456)) (node (node (lf 1695919) (lf 15301640259) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 122610110881943) (lf 3522847)) (node (lf 118208171548823) (lf 104465887019174) (lf 9371950412022486253726) (lf 3473751)) (node (lf 12819112095) (lf 140200551833759) (lf 1958123) (lf 11543085063))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 11879620745) (lf 909391) (lf 14093884496544902529086)) (node (node (lf 14027071633) (lf 139651399532616) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 136904298930389) (lf 3473717)) (node (lf 10330428896601853558792) (lf 8254873627) (lf 876643) (lf 3539297)) (node (lf 53328528777241) (lf 565315) (lf 62129856929839) (lf 14227767303))) (node (node (node (lf 40133852209157) (lf 12482895930) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 132505178546321) (lf 3326211)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 6376087579) (lf 3408193)) (node (lf 32437673631771) (lf 4362444829) (lf 15638241445) (lf 3375473)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 1657386792259289136) (lf 100065759117336))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 186922681647172) (lf 3326223)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 303125) (lf 69825498701915) (lf 3162443)) (node (lf 10477894764999764770828) (lf 96111964126363120197550110) (lf 8121032777) (lf 3506553)) (node (lf 12013838499) (lf 40136939708425) (lf 15168323762) (lf 100066027552796)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 3691372583) (lf 12175328519692063703106) (lf 16712007896)) (node (node (lf 2214731785) (lf 16643981379) (lf 2214731785) (lf 2214731785)) (lf 62125695688749) (lf 972895731106496662) (lf 3391779)) (node (lf 118209782210711) (lf 855784546461073558) (lf 193520556818464) (lf 3162463)) (node (lf 14966579355) (lf 1581121) (lf 15772442795) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 127555161342116) (lf 1958095) (lf 17114710238)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 136903762026649) (lf 3408183)) (node (lf 84122774184073) (lf 102816351084699) (lf 1053967672365564066) (lf 3457381)) (node (lf 53328528744465) (lf 1614019) (lf 8523735147) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 123157785346106) (lf 84122371432581) (lf 84122371432581)) (lf 1053937981860438178) (lf 5839167571) (lf 3514795)) (node (node (lf 5704425491) (lf 139652204838996) (lf 5704425491) (lf 5704425491)) (lf 12550856883) (lf 1794203) (lf 3522881)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 7449894983) (lf 3482023)) (node (lf 123705863905425) (lf 125908377182341) (lf 974931) (lf 13087473688))) (node (node (node (lf 94568470151309) (lf 139650862661696) (lf 94568470151309) (lf 94568470151309)) (lf 4228243495) (lf 186922681532436) (lf 3375385)) (node (lf 30238247673875) (lf 34638307680279) (lf 69825364451415) (lf 3342667)) (node (lf 10805813389) (lf 140200686117051) (lf 66528037642313) (lf 3416479)) (node (lf 8338730055520019054755) (lf 12101424440460528091144) (lf 8121147447) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 117658213859356) (lf 548869) (lf 548869)) (lf 6778363941) (lf 128107132035269) (lf 974903)) (node (node (lf 1302673) (lf 1695939) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 972894631594852500) (lf 3522841)) (node (lf 84022336846697872777953286) (lf 93696104703966975552176150) (lf 140202833862871) (lf 3424597)) (node (lf 2080595991) (lf 140200686117023) (lf 16712081641) (lf 3473791))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 819750800901554310) (lf 1925339) (lf 8255266875)) (node (node (lf 9731940489) (lf 13893173320) (lf 9731940489) (lf 9731940489)) (lf 11215908654132681342992) (lf 119311441764505) (lf 3522861)) (node (lf 18143619768341) (lf 66524279136281) (lf 15101272225) (lf 3342687)) (node (lf 18144022470681) (lf 106115624206496) (lf 1974501) (lf 1105987))) (node (node (node (lf 319495) (lf 131953610063926) (lf 319495) (lf 319495)) (lf 1400875) (lf 62128917192777) (lf 3162371)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 9150593986187843240136) (lf 3359035)) (node (lf 119307280490633) (lf 855786745484361882) (lf 57731139018789) (lf 3457383)) (node (lf 88521357631641) (lf 46734412161093) (lf 1080995317913600174) (lf 16107233392))) (node (node (node (lf 10268844169) (lf 12885450816) (lf 10268844169) (lf 10268844169)) (lf 11068262641749675245580) (lf 14430150867) (lf 3227913)) (node (node (lf 5704458261) (lf 139652339056726) (lf 5704458261) (lf 5704458261)) (lf 837769598262853778) (lf 1794205) (lf 3227975)) (node (lf 102815008776339) (lf 69823350956063) (lf 13208400242012188098598) (lf 3473779)) (node (lf 1335331) (lf 1630279) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (lf 11611185285) (lf 128107668906121) (lf 1693419988264484920)) (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 12618104419007622332438) (lf 3277083)) (node (lf 100615582834835) (lf 100617327796375) (lf 140202699579551) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 140200551866543) (lf 1925227) (lf 10201653272))) (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (lf 11879637129) (lf 663631) (lf 69827243663423)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 136903762043081) (lf 3309873)) (node (lf 31338296188937) (lf 1531963) (lf 827491) (lf 3473761)) (node (lf 53330676293663) (lf 106115624206496) (lf 1957999) (lf 1695751))) (node (node (node (lf 1368199) (lf 12482797626) (lf 1368199) (lf 1368199)) (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 3252619)) (node (node (lf 12013723795) (lf 17046683727) (lf 12013723795) (lf 12013723795)) (lf 417827) (lf 9150593986187708924056) (lf 3326271)) (node (lf 972861642219094152) (lf 483357) (lf 1603336999258325028) (lf 3391851)) (node (lf 123708011454623) (lf 55531042086981) (lf 1657386792662138960) (lf 17046757502))) (node (node (node (lf 7379382255801213173892) (lf 13893107776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 8043744303020015894674) (lf 3244303)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (lf 466981) (lf 123159933780124) (lf 3424585)) (node (lf 1286173) (lf 69823216705567) (lf 7047258185) (lf 3424633)) (node (lf 87650737709102135901454371) (lf 963883583311200390) (lf 1859795) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 105564659515436) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 8560262142083443769480) (lf 16712007896)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 122609976533143) (lf 3178785)) (node (lf 118209782161559) (lf 104465887019158) (lf 1843297) (lf 3490135)) (node (lf 14966595743) (lf 9371810785588751483038) (lf 1925347) (lf 11543830572))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 15637815461) (lf 1712335) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 14227767375) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 123709622493337) (lf 3506485)) (node (lf 10330428900450345598984) (lf 94905178124557991190806554) (lf 811043) (lf 3375461)) (node (lf 53328528777233) (lf 581699) (lf 8523751535) (lf 14228185172))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649251) (lf 132506252353681) (lf 3350935)) (node (node (lf 15944596496403) (lf 125358553464916) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 12765696389844703002650) (lf 3440961)) (node (lf 10404224882845128286226) (lf 368669) (lf 1044961022799544484) (lf 3408241)) (node (lf 106113677893777) (lf 125908377215173) (lf 1085498367650955440) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 186922681647124) (lf 3358995)) (node (node (lf 954848892909928580) (lf 136355548954736) (lf 954848892909928580) (lf 954848892909928580)) (lf 1387139474911428628) (lf 69825498701911) (lf 3195211)) (node (lf 88521223397517) (lf 106115691405495) (lf 66528037642341) (lf 3539321)) (node (lf 11476983971) (lf 44535120453641) (lf 8523817079) (lf 102265050841116)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 10846928735012479320070) (lf 1794255) (lf 16712007896)) (node (node (lf 3288473609) (lf 16644595832) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 999917878962077846) (lf 3211559)) (node (lf 6715326495144419672198) (lf 4362543159) (lf 1585320401457250336) (lf 3211615)) (node (lf 12819095703) (lf 4362592305) (lf 1974507) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881714614408) (lf 1712209) (lf 17114710206)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 12953460881) (lf 136904298930377) (lf 3424567)) (node (lf 119307280507029) (lf 104466155454634) (lf 1876069) (lf 3506533)) (node (lf 53330676293657) (lf 1630403) (lf 69826438324271) (lf 15033491552))) (node (node (node (lf 9731907717) (lf 125356808634426) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430763) (lf 6107603027) (lf 3547567)) (node (node (lf 1946361877) (lf 123159664394326) (lf 1946361877) (lf 1946361877)) (lf 12282388643) (lf 14967070931) (lf 3547567)) (node (lf 87421711769747) (lf 35738356211759) (lf 7449665575) (lf 3506545)) (node (lf 123708011454617) (lf 1026937276696404162) (lf 974899) (lf 109961363914776))) (node (node (node (lf 94568470126724) (lf 13422362691) (lf 94568470126724) (lf 94568470126724)) (lf 7449468967) (lf 14564368595) (lf 3408153)) (node (lf 30238650343447) (lf 34638307581975) (lf 69825364418591) (lf 3178833)) (node (lf 720662262378037388) (lf 106115691372719) (lf 16175145189) (lf 3359103)) (node (lf 1351717) (lf 12101532526851584983048) (lf 1040503) (lf 109961632350236))))) (node (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (lf 6778298373) (lf 128107668906181) (lf 7986667575)) (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1761367) (lf 3162395)) (node (lf 84023517438318590189256710) (lf 93696104730989123407757334) (lf 140202833862815) (lf 3473749)) (node (lf 6375596059) (lf 105015911309487) (lf 16175145161) (lf 3506559))) (node (node (node (lf 4630683653) (lf 125355869110316) (lf 4630683653) (lf 4630683653)) (lf 11879637157) (lf 128657491869890) (lf 8255135803)) (node (node (lf 10805715085) (lf 116561655005256) (lf 10805715085) (lf 10805715085)) (lf 11216124826914795126800) (lf 123709622509769) (lf 3457327)) (node (lf 31338296188951) (lf 4362543129) (lf 123709622460577) (lf 3375457)) (node (lf 53328528793629) (lf 12953567408) (lf 1974445) (lf 1597575))) (node (node (node (lf 581639) (lf 136351656640566) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 53331750363153) (lf 3187075)) (node (node (lf 12013707411) (lf 16107823216) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 8265118743802991411352) (lf 3178813)) (node (lf 720660063086346376) (lf 532539) (lf 1603338648727339076) (lf 3506535)) (node (lf 106113677910173) (lf 55530505183301) (lf 1144045712696787118) (lf 16643981319))) (node (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 14295916691) (lf 3326217)) (node (node (lf 5704491029) (lf 125359358771296) (lf 5704491029) (lf 5704491029)) (lf 417829) (lf 1843413) (lf 3342663)) (node (lf 120409073901723) (lf 34638576148511) (lf 1908841) (lf 3252619)) (node (lf 2617548835) (lf 5839069255) (lf 811059) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (lf 15369347237) (lf 7969930299079227113608) (lf 206716307161144)) (node (node (lf 1433759) (lf 15033172035) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 12618104422856248573974) (lf 3522845)) (node (lf 118207768879251) (lf 105015642742935) (lf 8265145767599913156766) (lf 3408215)) (node (lf 10805829787) (lf 140200551866527) (lf 7449960491) (lf 10469212167))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 15637815463) (lf 647239) (lf 69826438225983)) (node (node (lf 14026940553) (lf 131954818023496) (lf 14026940553) (lf 14026940553)) (lf 16174686383) (lf 119311441666201) (lf 3375413)) (node (lf 10330320810210796666888) (lf 4228341787) (lf 7181475939) (lf 3490145)) (node (lf 18143888220177) (lf 12953452704) (lf 7584211051) (lf 1105999))) (node (node (node (lf 1630343) (lf 13087752250) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 14161240211) (lf 17047347326) (lf 14161240211) (lf 14161240211)) (lf 417811) (lf 1794139) (lf 3350935)) (node (lf 972865490711134344) (lf 532525) (lf 1603338648727093284) (lf 3441003)) (node (lf 88521223381137) (lf 55531042021381) (lf 1657386792662138928) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (lf 792728653582860428) (lf 1744981) (lf 3260687)) (node (node (lf 86321931657349) (lf 131956697071716) (lf 86321931657349) (lf 86321931657349)) (lf 466965) (lf 1826911) (lf 3457353)) (node (lf 18143888236565) (lf 69823216672815) (lf 8121098345) (lf 3449251)) (node (lf 11208532131) (lf 1646665) (lf 1859763) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 30239724199971) (lf 8560262142083443753096) (lf 2040040)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 999917878962176198) (lf 3277089)) (node (lf 100615985488019) (lf 100617260679318) (lf 53332689952801) (lf 3539287)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 1925291) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 15637717129) (lf 1695943) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686381) (lf 136903762026697) (lf 3522869)) (node (lf 10330428900450345582600) (lf 105015911276715) (lf 15369789603) (lf 3391845)) (node (lf 53330676293661) (lf 680003) (lf 7584210991) (lf 14362001415))) (node (node (node (lf 9739988966106397196292) (lf 116560715481146) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167055019) (lf 1080987069898670224) (lf 3416479)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 1827035) (lf 3473729)) (node (lf 10404368998033204142098) (lf 1423172670513840156) (lf 7449944135) (lf 3441009)) (node (lf 123708011454621) (lf 117111478853765) (lf 1007735) (lf 105563317338136))) (node (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 1531270608053633044) (lf 3211543)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 53332690001951) (lf 3244363)) (node (lf 10805813403) (lf 106115691405487) (lf 62129454227529) (lf 3187075)) (node (lf 15235080355) (lf 44535120437257) (lf 991351) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 11745419427) (lf 1925327) (lf 8523833451)) (node (node (lf 5435957257) (lf 17046683715) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 999917328870719638) (lf 3195179)) (node (lf 7895918115861830975622) (lf 3825655833) (lf 193520556703776) (lf 3244383)) (node (lf 14966579351) (lf 4362592289) (lf 16175161517) (lf 12885426183))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 127554490237064) (lf 53331750395977) (lf 17114579134)) (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 16174817457) (lf 123709622395033) (lf 3473719)) (node (lf 88520954929289) (lf 104466155454618) (lf 57731139264581) (lf 3359079)) (node (lf 53330676293649) (lf 1728707) (lf 8523735087) (lf 15301640199))) (node (node (node (lf 10268778629) (lf 131953878499386) (lf 10268778629) (lf 10268778629)) (lf 1053944579064422562) (lf 5704933395) (lf 3383707)) (node (node (lf 46731190542357) (lf 125358687682646) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 14967070875) (lf 3178821)) (node (lf 102815008792731) (lf 35738356211743) (lf 13208400242012188328006) (lf 3359091)) (node (lf 123708011454609) (lf 954873085387358340) (lf 1007715) (lf 10201194520))) (node (node (node (lf 385031) (lf 13423370312) (lf 385031) (lf 385031)) (lf 7449600047) (lf 14564368581) (lf 3424537)) (node (lf 47832447000599) (lf 93694038668630720082395158) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 2214846487) (lf 106115691372703) (lf 136904835899593) (lf 3383707)) (node (lf 3020202019) (lf 12101532530700077023240) (lf 8523800663) (lf 10469629980))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185315) (lf 119310502109321) (lf 2039929)) (node (node (lf 1695889) (lf 14228676692) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 12618104422856248672326) (lf 3195163)) (node (lf 84023517546408279781031942) (lf 105015642841255) (lf 140202699612375) (lf 3490133)) (node (lf 4228112407) (lf 105015911309471) (lf 16712016073) (lf 3539327))) (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (lf 11208532105) (lf 5436448837) (lf 2089087)) (node (node (lf 11879456909) (lf 117661166649416) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 136904298930391) (lf 3178801)) (node (lf 31337759301641) (lf 8120705081) (lf 1013431976446263456) (lf 3408225)) (node (lf 35736342749209) (lf 12953567392) (lf 1876141) (lf 13422362631))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 62127843385361) (lf 3195139)) (node (node (lf 14161191059) (lf 16643981391) (lf 14161191059) (lf 14161191059)) (lf 450611) (lf 9150593986187843240088) (lf 3244349)) (node (lf 7969714099905612644488) (lf 4362559517) (lf 1603338648727339044) (lf 3539303)) (node (lf 106113677910169) (lf 55531042054213) (lf 1974385) (lf 16644104312))) (node (node (node (lf 13490069641) (lf 109964048269376) (lf 13490069641) (lf 13490069641)) (lf 11611234469) (lf 14698602707) (lf 3162383)) (node (node (lf 5704425477) (lf 131956428636256) (lf 5704425477) (lf 5704425477)) (lf 417813) (lf 1843357) (lf 3375433)) (node (lf 120409073868947) (lf 69823216705591) (lf 7584161893) (lf 3375481)) (node (lf 2885984291) (lf 98530627489893313900199942) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 100067101294636) (lf 1597573) (lf 1597573)) (lf 15369281669) (lf 8560226109437932765320) (lf 1693419988264484920)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 122610110882003) (lf 3440927)) (node (lf 100615985504407) (lf 855784546461073558) (lf 9371954918371161129118) (lf 3424599)) (node (lf 10805829783) (lf 140200551833775) (lf 13355992209000575549482) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 15637733513) (lf 778319) (lf 14093884496544902529118)) (node (node (lf 11879587985) (lf 136352864600136) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 136903762043033) (lf 3391797)) (node (lf 10330428900450345598996) (lf 8254873643) (lf 6778806307) (lf 3514795)) (node (lf 35736342732825) (lf 1597507) (lf 69826572574827) (lf 1695879))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 123709085524113) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 8255168603) (lf 3375425)) (node (lf 972865490711117960) (lf 532509) (lf 125909316706469) (lf 3285391)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 13577312605488242360368) (lf 94568200896536))) (node (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 46734814781461) (lf 3293455)) (node (node (lf 117108525703317) (lf 136354743648356) (lf 117108525703317) (lf 117108525703317)) (lf 3825508373) (lf 53332690034775) (lf 3490121)) (node (lf 2214830101) (lf 69823216672799) (lf 7584161865) (lf 3473785)) (node (lf 11476967587) (lf 44535120453701) (lf 1728691) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 3691307043) (lf 745549) (lf 2040024)) (node (node (lf 1140957193) (lf 16107724912) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 999917878962176150) (lf 3359011)) (node (lf 118209782145171) (lf 104465886920854) (lf 193520556818512) (lf 3359067)) (node (lf 12819095707) (lf 9371806279240076607646) (lf 16040943787) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 12214460470) (lf 11074183301) (lf 11074183301)) (lf 96768164659336) (lf 1827023) (lf 14093884494345342271550)) (node (node (lf 1204243) (lf 14362001487) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 119311307448473) (lf 3359031)) (node (lf 88520954929301) (lf 105015911276699) (lf 15772442787) (lf 3424613)) (node (lf 35736342700049) (lf 811075) (lf 69826572574767) (lf 14362402902))) (node (node (node (lf 9740205138888510980100) (lf 117660227125306) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129205167022243) (lf 1728595) (lf 3449251)) (node (node (lf 46731190509587) (lf 136353669906516) (lf 46731190509587) (lf 46731190509587)) (lf 3959840787) (lf 1794259) (lf 3506497)) (node (lf 10404369013426501156891) (lf 1564735) (lf 7047012391) (lf 3457393)) (node (lf 106113677861009) (lf 125907571875973) (lf 974947) (lf 10201096216))) (node (node (node (lf 94567664820356) (lf 136352327729216) (lf 94567664820356) (lf 94567664820356)) (lf 4228243499) (lf 1531270608053633044) (lf 3277079)) (node (node (lf 17044108140563) (lf 139654620758136) (lf 17044108140563) (lf 17044108140563)) (lf 34638441930775) (lf 69825498701855) (lf 3293515)) (node (lf 10805813397) (lf 106115691405471) (lf 66527500738633) (lf 3219847)) (node (lf 15235113123) (lf 12101532530700077023300) (lf 8121147479) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (lf 12282290339) (lf 1794243) (lf 8523833435)) (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 119311441764553) (lf 3244331)) (node (lf 7896026205551422750854) (lf 8120639543) (lf 15101321433) (lf 3277151)) (node (lf 14966841503) (lf 35737953509409) (lf 1925349) (lf 12886007872))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 127555161342088) (lf 62127843418185) (lf 140203706269886)) (node (node (lf 82814444134824463330082835) (lf 15301640271) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16174686353) (lf 136904298930329) (lf 3506487)) (node (lf 119307817394327) (lf 104466155389082) (lf 57731139264549) (lf 3408231)) (node (lf 87045020344130017658339344) (lf 1859779) (lf 140203907735727) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 136351925076026) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 6107619411) (lf 3178761)) (node (node (lf 1677893637) (lf 131955757547606) (lf 1677893637) (lf 1677893637)) (lf 12550824099) (lf 1843419) (lf 3195205)) (node (lf 102814874558611) (lf 69823350956087) (lf 13208400242012188327974) (lf 3391859)) (node (lf 8264866511433774596240) (lf 1026930679425286276) (lf 1007699) (lf 13892780056))) (node (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 14564368533) (lf 3473689)) (node (lf 47832446984211) (lf 93696104730989123407855654) (lf 105785658223678075989245982) (lf 3375445)) (node (lf 4228128799) (lf 140200686117047) (lf 16712016101) (lf 3408255)) (node (lf 6778298403) (lf 12101532530700077006856) (lf 8523800631) (lf 13892812828))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1732559c31f105d2ac62fb8aaf8ae61822556c0e301ca06fa555c069047d1dae2e7876b0eda1d52331c7650cc52aa62b783e5154f0fdc243870b0dcd2a9624c849b08ce143a551c603108d2a8615883a4953f24d42394a9d8b06186a37cc6f908312a6e1638302953312d44e94a97869a20aa340c6810e5e1dc4306499f862a0c4c147899e931b110c308898d0ed52a5619480e302692a4e02781fb046d2a4622c83c708ea2a3e39c8544951b13042c38069082114ce298853312112a2e2ef8472951303ec07c864a950f0b1c1794a69878e29a2380c44307fd1abe3578701150b0bcc2f384729507129c30b4a818956274a53fc0fd0c0a0c0253ec3e50ac1253e10f894e94f70adc15480928d4f0a8c353807e94f306c428e46838e521cd233ec76d0cf9196e32d86828cd319a403f4a7787ca29d6295855c8d6f01fc37d87750ccd197635b865d05031d9c306425b8502096a539c5f708b2183c538c97508e51cd6221851c8cab1cd432a87690c1e175c2ec85490e7211d2537c11706291bd637a84188e6b1c0439a898294db260452d4937926e1c02535c45908e129a6295854494cf044c24c4a65878e15d42a64a63837604ba530c0e514b5297e2c388b09307260c2a44a5d878e262a52dc3c708f129661ab831094af12bc30b4a5581ea0c4a529c4bf0c2d29461a28860949f038c23a4a4d86962182525c1130625292609e8236948f087c1884a458c22290e097877114831cbc3404a3f87ae154a51ec113062928ee020804306051c2e3be870a94730b641b9833c946f13640b44a3583ae0aec1d54a338afe28c6107823c945f064c516c0af012528ae2f9860c855b0ab40494a298ada1842513c5f50c19289607884828927017c1ea8410858315c43084035806200d40a3849308190abe16082af0125288e2f9860a8de302bc14380928c8b19143788418944316cc2798634943f14ac2a34a1d86020bfc07f8219042e192a50dc7770c8d286615084490ba1285e0cc84dd0a1d285622c84888c6f084c29585fb0abd18d631b85d50c69284e2ed85e10c652846308860d0aee17cc47847038eda1c0a507c2b113ed28362ff83670601282e0ed83ac93e712f44f94a09940227bc0494a01849a2802503c2ab07462816147823e940716cc2e546f38de61062500c385067527fe32a870108e927f61c5838d012527ee43985a310e927e6281863c93ef081c11b49f5849e0d024f9c1d1028d27c616c89ef82ba0e1c19e49ed863e18324d5c375135527ae279863293d30a9c04949e787120c4a187c221070a0c3a4f2c5871331278e1038353105127861a98812921f243c3f749df8bee18324eec5f90c19276e1a68345102127661d389d787020e0c0494959847e07b4120473d92b21cf24eac3730625274e2c3861893a3088404949cf869a20624e6c2ad047d272e15a820d04812726104823c938f0ad412046578cae1dac30449c5897e186a4e1c76f123226da4c4c989136d27064db8872937f0f4c2a949bd843e0b6c18a49bb8bf20b1c18f892992520bca4dcc2c7063e0bca4dbc52b0ad215224dac1db097e05324d9c37f0c7526c61be83a2935f006c4d6c3b9077610424d5c37701251ce639c87590e0926a6110837b062d269e10f82db061d269629585f50a92268e39a86550ed218224d0c285133f0644049499d8556088411f499b886610d420949998982186a346c65b0d19241e4838734932f0aac04949958ea6264e3bc873492ff25fc23c4991848208fc0f68210931f0f84208498d8a3a195c394496d8bd614d44b684829317116423a49898e6a19543b48972924f195c3b5860c8db315cc1d089270db1261e2b9860a930b19d4343c7770d0d260e2f18474930314744a5c94b0e0125fe4ba860e92fb25f415882b510e925f640982bd104d24be497873492f712dc4bcc0eb02951a763bb869c92ef0ac411b4975921a1da24b9c5690c15221e443801a92e315b4305496f8f6622d4049496d81d6006a4b5c465019d1cde3b68736909b21343cd801a92d3130425688e092cf0af42e949658afe186a4b1c57f0c292586317895f8ef61c924aec19902d1256e250861692b31df43a8495786ce18ca4aac12f0d6e1df433c49538b6a16b44a8c07f083219a43bb86f2929f0c4418a819b0239243e2d0890e8e5b1cbc396494d897218624a5c7790e4d25262318498928f1dec3a847418eda1d02360c65b0d8125160da85188ef71df43bd49438eda1daa4a0c91f0ecd24fe27985188d771db435d493d891224ee3c0870f8eda1c3a35ac65b0d6924e62318494926f1de433d49358cb21aca499c1fb04811d763ae85e8926301fc02b86670eea197a338c6e50ca701fc3298670925f19543b4860a925b01cc05a492b83e6088a494c6b5124f183c32d8772924b0f0423a4707895e229a32cc6590e0d248e25c861692431ccc48fc77d0e7924763be86b69237160c30a464b800e01fc32387770cd11926003864b0c9124663ac8738922f0d144274915869a219a489c4670939244632d86d8921f1384212490d8ef21c02485c3cb1213001c20c86490eca1bd2328c0070ca61942483c7790ed124163bc86ae8d4f199c3ba86a692070f1c23844218842006a480c60501fa122a47fc2190b6a157a47ec10109ea0d7424485e7060123ee220851c91f31e5c3cf83210f8d) (q (ReplayFast.packedGroup 6 0x3d418c4b2790d62c9a495c00f12552d5e020803f0261046608c849896ab1b8c41983e705e6157435286b096a70d841b1864e96a3264c3744b4f8c420d644f54b4d8b22170a5a5c1bb035e20125a4c8390032003c00b874e968f26542e6411982322d162878494968703742394b418c4227aa59fc621166924ee317893b090d0a1e14385c2967b0f1c2a44b3b888a10f4598475b8eb62ce6396851c966f16bc37949eb8bfa27aa59ac5fb0b6618c254fc459153d2cce29585608dd71bac3c04aa9801e2aa244dc00f11352cc627884f712a12cbe22e80f9017d261640e800f13092cb600b8742965711742394b298956219a593c019002e003c3a64b2580661d5a591c6990cfd2bd62208950800f001c3508248930b005c00c8720817b02f40aa898502092aa600c8017109924ae00c80170e911db600c876c921f13b428c489f89da18f244dc019002e1d5a1e4c3c908f1225e14e85d091270f742a9488f8bfe0bfa445c1950192047a391c6530e451c4e1d787130c95221e16c8207043e0c54188810f070a024c03182b3046d0426075810b0212051418780630125220e15883a291030b8457a801690fb0b8416f841e90cb019422880b490670b2c16686488eeb1dd419e481785b20e2419d47f980b602d23ecc52d0eb91e96297875c82130b84232810902c6033a3d0c9ab0126057419f477789b21ddc3c7c2df06811df616383008ef30b1c17f4777883e1dd417083408eeb059c20f476d802e1d8a01ac4ad00691d963ff890e80371f0c00d475f8f761d7a3acc78b0eb11d5e3e387568e9f1e5c3a7474d8f3e1d323b1c7b3110d1d2e3db874a8e931e3c3a447438f7e1d0a397c7cb0e5d1c863c987208e331ea438c44258f5e1092389c7ad0e251b3601e86cc877701341dd43af8f460eba3b0c04b12550fae21a83ea87d310d41f447178f5e1c5a1f3c42d07660f9a212c7a50849006600c8424801f003c2124017802e109200dc89700351d7e447801a8eb31f6400d47579136006a3a7c83300351d36432801a8e97222c00d47498ff2006a3a1c89300351cbe44f801a8e43205c00d471990fa006a38bc88300351c4e440801a8d9b1e8400d441f883e006a1ddc3bb00350ebe1d7801a877b0ef400d43b98772006a1dfc3bf00351b2e36686ca8d931b3436446658d9a199220cc721083101fe390807e800f1c84003464d8e9e1932371c7650dc51bce3bb86f28c8f1ddc32346df8eee1b7a333c7750ccd1a163ba86848db71dd438c418b8db6062a351c6db0d451a5e3b686968dd71db437546918ef21a42339c7790ce519be3bc866e8def1cbc38946ef8e5e1bba13fc75904fd1bb63ac87568d4b1d643a146998eb21bb2347c77d0d1d134e3be84d283d71df40f540bf8efa02fa2f4c7630bd11a5e3b085e88d231d7c2f4458f8e9a163a347c7490b1d19ce3a5858e89a71c5c26944198dee106213fc6a504fd07ae34b81ea8cdf1a640f5418b8d22062a335c68f031502fe33980be80ff19bc03f46678cce01fa327c66b00fd001e32780068c9b19340034a1d8c022872544c601155128260208a88806b00a401a49ad85b22822487c7f9121d23f630288fc8a670edc299498d8af226324b6c3bf12d9263e4d6898e926300fc49849738bea25ca47fc60311fd2ade2c28ab6892712dc2494a1f8ad2287a500c2d914010c3e16c830e941b0b3c50649cb8af6272a10dc0430435040e0208102889b10ac22643d187620f4227fc42f09fd13f621784fc879f0ec41e74057807e015a02ac03f00a90f9e02283e6889710ac22541078082041a082c04102092c861c486408de310e43784a2f886e28ba1eec3b907b901ae023806a88ab10cc22a411d8092047208fc049023d046e024811a92570a2449545c38872170a111c04b0445143e21b850e88d70ef423543db87720f6a1efc3b907bd14e61df85388a2310dc288450d886e14321f5c3bb07d5171621c85c487d30eec1f44abb851a2aea50bc437142d2c7e2d98b1d8a56157a58dc571109d2c661bf83aa962f19dc336c66d00fd286e0038a1b0ce9191e3238006962b016c11b4b1389da1902588c76f12321532361c77d0d85268605789a093d30acc4f44b0f8a6a07e2586c11706252c2e2b886088ebb1df43ae4b09849e0cea496c06512592c1e1e08470960b1dec3b34b0380ba0532018c063159a053c018807a960313b424a4aff82320c4a57ec4d50c792bee024804b06312be610582369583214c5604af785b22bd6128833a8d5f038c35787790ed218342ed85d9153e0bca56ec5f515b92bce2c8863a95e315dc30744f989f613e44a84aef88de11c2349c69300fd06fe03f81bf0d27199c3ba869295db10dc21985268cdb1d3c3364aeb89b20cf2574c85910c213cc42b492d88a224b2573c07302f52b9618f83290fa12b8e105824087c30ee41f0446f8bc611bc2a44ae188b211ca4e8c3130622043c4e84adf806e03ca56ec56d0c112b6e034814e95b30df41bd809295af0aec4cb4ad5861a08da569c38f0722024a568c11302992b3e3858766959b018c05a4acb81ca29ca564c4390866174a563c2bb01252b1622c848a9587110c2e84a3180c228c2560c79b01252afe07a84ed092d2af622c8a4e9577165c12c4ab9840e093c1364ab7857e019c11f445f88be13bc24346438eea190c0034ab584e2) (ReplayFast.packedGroup 6 0x1dbc376876913262434346865b0ae6310463f86430c9a197c37d868b08e611e422d83cb012e06c40d681a3089616c42e54097826a04bc02b80fb012e05640b84c8380ae320604d809d0ba131fe2fc83230c1a1da448680dd165531f60e783ac98f71e6c63cc9b30de30dfc1d383a518aa1bc2607c4d515fa303c31c4c77932e184442f4c75813a026428d4c739776121a638c92f143d31be1f28c6298db0aec15589d7074e28bc31e4c6b833a046a35ec60301fa0f94635848b0bce178c18186bd0ac131ae30187150e221b0435283030bca1582634c5e70915257e319895f0a31319e2508c6597d225240ce84d50a1d2d465a8854498c715145a883f698c316cc42e4c5f8e7e3176486847098b713d4277895098b31a943824c57923e2f4e2768bd298ab064c31e4c53859a191a628c36106c62542627c5b70b5e2542626c58b121100ae01580370479312e221856f14053126105807504da165412e4bc997920ffa544ca890e4d040e05c8102988f15bc1f283fc988b159c2fd85b314e92c7e2b38b1e94ef17f42d98a7698870c843054bf397e61232620c579078e293c61fc5e30a8925564aa877c987b126424a819d0182046a61dc34d102130e659a85dd0ab930de2e48af50c3a18c261ac6bf0d761bdc3c08c169867126c24c8aa50bde067c57f494b9296146249ec311062a0d5c07a893d0c6930c61018a64985f110c28d4b3987422ce436b4c238c3a308a616c459090d30ae1fb855d1853247c3734c2786c20a6c1d04c258b662cd431a861d1661308e30f895098431dfc3c2878313261bbc376854907fe173c0fd8c1f809e0a5c11b4c1d8bc61572017c0f1090600bc0a54c1b8c3e18ba60cc7410f0218ba512c3d514492bd62248af4926724cc2a44c178912177c4f54c158b0e18524cbc99710920d3c4ed87f30b422fc2609c73d0b9d2ffe276863897ef0d3c3f94bf190a62ffa544c90d08e5265e4cb88570c022a2448d885d0c2a15945f888590afe161c42d884f0a56110c1f28c1310c213845fb85910c7218ec1c1850c982716cc501873d8e7a1572544c99717e22a24608c6150b0e131430b4c0f8702170a544c99710ae185c25c885508b2130442786150aca2fc442c857f0b06216c42e852b078e110c30083e507ee2a2437384ed15d2247c5e94c0d8aba1d143a086f70f02121c605c5df17a1265e4cb8a570fa5265e30a856517e22164429879b0afe160c2c3885b10ba213c4ad84430a5621541e38c0b0fe630242a287370eaa280c43089d913ae265a605c44314db03740d88a6c978b30245e28ad9132f07144cb83a49813074c603c2bb0759301622c8473090e300e486870c97ff138c5544bf18c2a1594541885709ca21545f8885b17fe14ac22c83c71803151439cc73908e12ffe2c3884e97fb12c430b4bfb8b422fda5fcc8ff14112fde42984e115512fd60d8812e97e71bdc3a24bf189be2fc25e9cbd30c712fc6429859f15512fbe2d1885c96eb12dc2414a3b923a2dd451d830305fe19340c3867702092fb637686d497d7247417f4be9894224e2148c28f052218ea144c5d908b211742b086470dc20f9a0f9c28903e52f9e10282f296130b7c5844be585c2057c19e41f383e60962156c2bf05592f8e163835f06012a462958a9093ab0b644ea4a59842629625f0c3e70dc61bd2520ca410e5a04bc55f85188ce319c41f34bdf8abe178c5a146bd8d4a1af2065c0cb023d2f7612b81f897b70b6c16e83b885a30b44169864697b30f3c36f866097af0f4c2a985eb09052f562e0863a97a716ac2ae4bd18bfa13cc3174bcf88f22d841e18950979b15142f1847092c3258428b4bcb81c611ca5e4c6990e09254e2e885cd089211044a94bc786fe0e9a5e2cad9074d2f0e22e847497830e9c1d682b713ad2efe5828632977b05f40c4851885ab0b54297869085af0b5c22e869086cb0b3c07d83649777178c2b04bb98dea14bc32444fb8dea1b8c4a884fb07cd2ede1b38630976b0d9c19945bb8b7618c25d9c2970b992ec62d78630975f0dfc1894bad885610bc28b4bab876a0ec42384ba981a224925d3c8bf11221ef44a84ba588ce17c25d1c5ad0ab9290e521860c855f0eb415783a6974301d401d436586ca0c0207bc0d501ee291235bc5cd0ba209ec35b844a973f13b4319476d916a1db25cecb9916592e6e2d28b969733168c5cbc8c50032003c00b801a965b230400c800f16592e162d28b84972b17dc50a4b93904e168c4124b9186de0db43344b8f8366147259bc5d1166e112433445b18c8e192433485b10de92e365ba82cf10612e2e020803f02652e2621584310b9d2e1e2138478970b169c4764b83877a0efc2f847a58df2191432886dd05aa1e941e84b81885610bc28d4b7f8882145a5becb610cda1c7c57084fc96f70ed41d884748e37191c38d84fc834f069c0c4812e89a7116c27884d296f3116422e8b779436041a5aec62103122d72349c6691656191a0c0c17f030218ca0e0c69303812dd61da83b70eb92dce31084f716b92cde2e885cd08822cda5b8c62106d216dc3184b6f96c615341e586f296db1a5c3c04b6b86b218ca5b4c359167d0abe1be82ae96cf16cc2fd862e96cb146c2e4863496c714b42a34b6188b611ca28ac5cf0a2a18d25afc5af0b992d761b586328edb003c3b64b5b875a0e9c1be8a7a96b3))) (q (q (ReplayFast.packedGroup 6 0x326e27989eb0bbe121a64cc31503360c42649cc990f152d460cf849c8f33326c3ef439f992632a2093c127073e1e6448d8ca28b1f0c7441a42458b5a09142c74523875a0e941c08170824f258c09387bf1182148c4b1812719920e7a093c39f0f32049c6494129878e110c5e48a5a824f0e7c60a81270c2e18542b28cd9194214ac25384a119a632c422183c716a20ffc0948a690e76196452d4b51878e2d4228fc9930a89049e09385c70c7a18e41c78b4c824f30541cf848519b20f94300852b0c2e18542b284ed0a3e334c2218cdd042615843a286ef0dee311c093848c99bb337426284e10a1933761c88cdc992f1bdc39d4799873e1e6464b8523063a1e5a5ffc5ab17fd338e15583a499c3180c1f280fd17e615723ccc37f0f32337e0248ac780960c5a3ccc37f0c2e338431e84370c2a2b1c3cc817119be0eaa670c37f011a26a466d82dd0c7a124408e4ac78c2e2a0c563808d1352336c648c2dd02392b1e1bf863d086e14842828ac716311e661bf8c910c7a10dc3cc4c91810a02341558c908f330dfc30a863d0f32337e15d822d012633760ce831685df15d41e387030e6e0bbc37d473d80de05ea177c2ef14c90e7e60a87db12c61f9c48d87e905da1cf43f286150aca1f7c3c58523073e1f5239ec6150aca185c2588a830fc22a443f1439f8a56144c221839f14d21f844ad84e10fc618041f2873d0b56337239ec73d0b950e7e221873b0e6e1cb43aa85d10b960e7c2d58bff185d148e30b891b18da0eb41d2852303220de44eb837f1812337c60782e299bf108c2c884eb0c72256c2864cdd8c7618e40cf850c995332a43e843df87be120a64cc0110012004c64c42c38092012c18a40ab847202ac1614cdb84420e3c1884cd9864a219a66bc239005a08fa4a7c2db129d3356159805b15c5291e16d8a4697772eec2454cd3864a21c2668c451081d333e03083d7081d30fe0648c3e999b019c56c4cb985b20dcc1898311044232e415d8093032a28e2665c213191933261928872998f17ec1b085bd0c6133160308cc3841e0902544c1b5151133062c384bb0c3532fe04e8930996f21bc14e8820927b116430084f3196e16cc109893c997b21b414e881e997721cc14e8824997305c41d14cb78b6617f46468c0b0e8203d43c0831306ae288265ac28b04b132ce18e883a99630c944364caf86e60e92656c3810b7e18ea655c52b0ace151a654c31b0fa92a265448518994f25641114ca58342146258fc5fb163d328e192887499430c944374c8785ba321a64fc31d1079327618e8838990f2b646434c9b864a21aa649c32519253266192874c990f321c0494c97887210dc31c4c95863a210a2e2c5910b89324e644882e9923077c1d54c8f923e3232605c4f30b6632343a287410dee1e046058488991b14ac2b3855e99130c743ea4c87822a0c4a63dc0690481310603382408b932bd42e4868e987f065408e45018a0218f2606c2db077502ae11c80ab04792fbe07280db0fc129be16e8a6e92571ffc495493b87ca17f42798c0d0bba178c49d4bbf8be60c84515835f177d28b6464859f113506360c68a2c941723242cd889a92270a2c14781f88f37107c3a583bb0092244a171c019002e003c21282e317051e661bf83a48df730fc23a43cf8bb6179437d860e812f0d4c4088a0b0fa60f3c04b882c87e713c428c43cf932e217c50587d306521e6c42c81b101b6056430887730cb604d402787710e5a1d9c48f834f10920d4c40882b118f621842f983cf109e14ac3cc81fb046e084c2b083f30a391e664cb885f14161f4c1948159188218421e7c99710be0d3c4248353102231ec43085f314161f4c194879b10b206c406d81590c221dcc32d8135009e1dc439687691326243435a8767123e0ac43cc884b07da169442e88fb0a560f3c2d981fb0abe28ee1098236879f036c19489b705e6008c2f382cb059a2d0c1e74a0b869e21241a98811132e217c51d8a0b17de01a464386090ece247c64485a510ba14ac50582b10b66157c1098237141e082c4268c8b85ba042c18a4c8998f62182643c9970ad2217a5f7ca0b132e217c42785770c121da44868bef14c2215251dc82d14762fbc42a4a3b858e265c42f831f0bf20d3c424812106a6204415880e502b218344bf8a7313761d9c3b483c7079a07ec0ff890d109e11cc03485df08ba08dc1098a3a9773110c28b452d8a5a2ee2642c2bb05562b640498c7f821e0c5a626c10b12f52fee08984a31291282e4cb85f510bd1e6e1a78849132e217c50583290fa6076c18f882d10a61e6c5ad8c4c9417282c4cb885f0ad231da505c99710be282c2b9885d0b4a3132505ca0b17f61f4a505c34f1092282c626c3531021282e1588a0a97f71da448680db18fe080c0ff820510222fec42a88530f32212c42884df08e611e4554845d08b60f2c6264c7f8ed2264c3b986b505e617942a34c4181b61dcc3b486b5121a0bcc5f785e7168621520b7c16f0a392fbe1a98bfb10210f3e32186dd079d1bee48385468d1b043c0a6468b829e063c0a545b184ea09c42af459d878e11d2225c1ff0c910976136859d04b905c60e9817082b3265c42f856d0ad205620b8c1c5012501de03b817a82b32fbc42d4097932e217c5fd88550f32212c42880970b4a217204bc0dd0bf20c8c30687730d6a26e40ff82c717ce) (ReplayFast.packedGroup 6 0x1c4a598c42f166104ae300812a990f00446434c49801a3122548c56f15212de60208b78933f0b0c4cf4a778ace29da621c5f9188531561c88c54965f0b4c5974637856618da534c56b14d132262c08cce98bb16046624bdd85be2f72269c61f09a531665cd898498430c6c6444b9b8b422e6a5ccc59f17312e4e5c28b929553214c554489b9192226a58dcb1b10bd0fae02683ea87d301341f4485f932e217a26dc8cd001e136a5d1c45b08ba194437286f907ce2e8a49bc937168530761e3873914d13066295845907ca0f1c2b08bdf98b211d2591c3e508b214ac2b583c70a921ccc39d870b0dde196424583fb08ea03d402780d102952c5662e86e8957b11140dc83fd164604ca4a7c25106811ebe07e8bf48eeb110c2b783f68b1f020c031811f0299136e4668019002e1cba1cfc8ab127623720cfc4591795063e0cf84db0a1d059e0b382e1002a002c2118775196a0d02096c56f07ca04ae385891f183a122a092c39f025a0c9419488770f8e232409588ef031e217c1b982d9024a2bfc523831319722dbc049811710161d5c0d8820f0b1e28c42b288af08861d6c5014125873e04b4194818f10be0c9443b812b11de1f1c28985c711c22c542fe84f307d61ebc38687270efe2d9c2ef812509111ebe2c088e106e624344a78abd17be083c10487ae97bf0aec033840f01620e8a55ec3c107a62af446b494f8b021f1c09087b31792253c3d7c7570f8e232456c87af0442321a5e4c58108aa333a3d7c7af06222e9616e8756962b238449d88ae946323243e385810f66321c5e487570bda28fa3d9c2bb18810b5e10683491051063e096839f065204ac47783490b4e20a2095c329064a21dc09082d707da110c2ba812b09da13cc470853b11921f1c2e383e90b1232cc6548c2110520ac43d9821f19ca339c3ab412b85ae063c19485750f0a1bbc221872d185e04ac1ff83c711ae06c4338c4e91015063e33882d707da14ec194832510ee171c5188829031e217c3108b668b3b038c2ce418f856223243e3837305b20e8c0c78a3906762804064824f01261d5c2c48cd494630b5c492c575088632ca175c37305d519c616b8329064a21dc338882913aa0d2442f4671927623844ea885f0c4219c410985fb0b6630646464671856223243e38a6f062e0c5456c82db0eae18de1058b1485af0ca41928877115e0b5c2fd85b30ace19c4399887b105218dc470892514612a961a5880a946317ec2d985670ce21c94399887b10520ac45188a93994a0e8a518c5b30ace17ec338873310f620a415888c90f8e2b64033823703f632aa492c5fb0b66159c33887250426302c092c1250a3118de2fd853b11921f1c492821f0c6e1d043c0862f0c6a18841ab885f05b228e44ea8af719722bfc0648539174a05a2338c91f0ef618dc31786350c420d5c42f82eb85b20c4216bc8af118e1f1427984f711c20bac49288290b66159c43d8cb30e661cdc224891f0eaa311416b867085d7084c2fd85b3191a1cfc4c982eb1955100624e8401092d249615888c90f8e29bc492875712c3018457c4925948e333450747b399ae08e410387568f5f160451843f1862e0bbe11283a285af0a642e6412d97be0b5c1f6839f0a26189c4b182ef19b204b4250811900921ebc0268089154904b62b78443025a1ecc4698ce9196606c440f873515421c941ab83730ef63372096c0e3124a296c071856f19b216cc2fd844307da1efc4608ceb07d2115c2ef85e3178a201c0d8851d08f22584392873109da247c32d849d0aba03d41f8812c924b15bc2d984430e0a1c0c34c89190dda1ca42e7829715261efc460851d03622492549c52b078e2a4a177c96305ae24ec2b7832508860fb41cf85130c4e04846498cc910de046443682ef14052a4e1ff8a930a910bbe177875499d723045a18925978a201a294c5290bc624942a94bdf92c60b5c49d856f0b6617ec0258213064a110c1f6839f0a26189c67588dd118221cc5e28119100e234c0d8851d0e4a1c9c48f890d17bd33ae16b82130aea110c2fd85b3191a247c3a88a0299d322d45e2880099cf33545e44ce58bde0c2c24e4c21933a08841558c21005a08e266cc121127622e43db8bc5100613141a58996996721ec64fc995140513161b984c4993b159430a4c21810a01ac4ce4bc995b22bfc0494b6f85b208841c2831092432f2423844c585b228e461f831285af0e7c2898627182a228c3d48cd9178a1fec0d882d7114a046445384f3098a1c9428c487b840632aa262c6150b6617ec2bf88ab123e1dec6468a2104260d5c5b742d78c2a15fc455852b0b6617ec30b856510f61e9c4508513024211b407184c5090a0b5c5508b6f1032084c1018c8d1242151a5b7c31105b2265c550834910310b5e29585fb06ae0dcc4cb8621167e1dfc3c1890d13260b5c352847916c231141e683e70dc2191c0ff8b6e8b1f0aec02d82408233118c25083e917d2135408c439f94da30541cf858e94db0c741948844873f18542218c9d02420e7c2b2857f0bf616cc49d8c9f063a1e5c420895b19660f1c5368c210fe2302466983571356337659f899699972cfc610c52b0f0630843528cca99a70e941d382ab02e124ee2b785b3127532c606e8a5a966715ac599494f802a253a654c469022e127259ec56b0a562cf2650c4450a3529f62b5852b14f9)) (q (ReplayFast.packedGroup 6 0x123c2b988b9125e214c1ca886b064e1d9c48f887f085210dc21c83c707960f3445186d905ca15040ff87ab0eba1ffc41c8b21119a187430f8be118891ffe3b786ed0ece247c48e848f10fe10d42148437060203d424d84ad094a1f7c45e8a1917f11eae48f848f10fe1eac2148ba28db322d41e683cb091e15cc1ca886b064e1da44c9890d0ee61ad443f87ab08520bcc5b1883316c21bd2219c8b9086a10cc07182f10fbe270c1e083c7114612b4034840c85cf22d43b4890d08b22c1c2388a71078203943ff80e30fbe039c068892f10a60e5443583270ece1dec2478435086610dc21c834d05ce207436c8839164223342d388c1078e228c034840d097a288445e46d9872a21ac3b3891d08d60c0408080f5091e21fc3d58429078e228c03489f3117a28740de82a10db129c622c8a70960f22d422c8769121a2c1c2394b8f869e1ffa583c35708b224bc429839510d61da448680d101c603943ef87ff17ca0d3440e8b090e2e017403a820b160e00ea497c395068a21aa1cac39519f1133e2248b8e88170c8c53f439599d60d5c3b3877b091e0e5459f8852872b33ac49788b9091e0d5c3b786ed0ed224343b986b50ece1dec48e837310720c7c3be8779042615b42d98b350432085c31a85dd0bbe133c30e818919fe102c0fd8a871a161f7c06d83950ffd342e05c88b9086e10d407a849b10fe1eac09084a3020a22d433a80e70c8d102e24780f50b6610dc21a849b0ede1bb443f87ab046e08e42058d0b095222f457a8a029a17228c3b786ed0ece247c247887f0852021c3ef806b003a2fe422385ca99ff2ecc247492f99d6342c497883906e633fc429492f891e15b44974d0d88b234160728472925f33ac68583570ece247449787df01fa0c8c3be492f89ce1ffc49784b3063e3412685c48f19d60d5c3b8872d0ece1dec385887f0f5622f45a089eb09e6214c2ef861d0c3e18d41b984890b6e20e40808af50a2d1b2636483549a1303d418b4d07888613cc28b4d05959622d2681c1cf110533fe273834b0ffd33ae2478b11119a16cc2b6848f0ede1bb45d983a4988715cc62146578cae1e02672c3e5090d2fb60e783a2962310dc21c86408a5f177c5b3411b823612520f5c52f03d5046e21a808f086e046a585cbed0b9d046e24d846902352bb607a848c95930b3c675499b878e2c44307492f83b62bb2247c41b1736123a462c069133514de1948a2a891f20744628cff10d614dc24788c0922715a4638488f86360b1c1af888e8f1f268c2a3448f8f1e16142c188c90bea080c50f89930ed2123a3c7c4330872259c1a6886a8a6f15ec15e8ac8891f2c2c451446b8b4e23021cac4e9179622d212bc56d0bea0c7c497887a82eb0b7c2e3846b04ae107443589630b52093c158834102ea0eb212bc01319e6095c247887884af004c679886310d21e740cb881309ce21c416f85c70b66095c10f8b6f14ca291c055809506ae21cc2b3887b168e32cc399829919c9095e0098cf309ce21c40cb881319ee16cc313886310d21e7416f853704ae1e3c19d815d06ae0e5413789130b3e07ec4398cab0ace2d1c3998cb3053e33963bd8ce49a03167c26bc4e3164d11ae26b84e708d622f427488b512c6185446085650b0e228c64fca690886327a67fc34d103932f610482070b5111ae67b859f05be14dc2f88423032e005465e8a99150211aa65eccff08c632f41a68824997b0e642b385b31a020a7465e881914d21cdc3aa88230886280a680c5670b9a1d4c4c98b47103e29a440c4cff873e33ee2d98cfb104633f614e8b4699f716cc67e8b4719f6208267ec399053a32dc67dc93b10310e7e1cf88e499ef138c00c44d785be33e40cb8cf7091e23c429a85f10b3e135c00c448f99f20b7c00a84e909c6123c00c4cf9887210dc31c88cc99ef14ec16f85c7002a2a5c27485a909c6123e29b85910be218e4235848f0c2d33d61a6880e968f21ec2b38b46815708242bf80aa99e730244d58cd299cb11046124a6599322dbc04949e994ca15d439b87550886172a2edc187025d0c166728caa85fb0c142ed82fc832f093c0cb82df13d205741a045e58bca175c17f4b01923e1dec6228b6707c62c0255cc0e30fd5145636987550a2a0e8250dca1b0205065e0cb8b0893d3004c4f48ab899e309b40fd854690fb241c50f426b858e29fa0cbc24f0026003443e82df00e600644d589fd0a6e1e3c0cb89ad072a09ac4894cef90e221d4433893b10f133b62d0801899d70d9c44749f589c22d2243ec16110fa27d2674c3cf05e5339e06a8b2a86eb0dd419f4ce58b662d1a66ec3c70df5336615e83a8999f18cc13e862e999b24345424cc9857a0eb2662c24d04d932e60b0833c996b138c64dc59b169130f63368677020d30de64c831103f20a2c1c9493988c624e461e819d07be002c08d4be38bfe2f8a5eec42b186d1ade02186b685130ed414444fb876613ea55ec05315790426008810896f30ed45bc48878026221a597c0d5165d059e0088166979f14dc5ee47a587621e92349cb7b0d25172621585c897132dec5e746b797121ada5bec42f16f9254e5c489528513178c14444fb885e13ea605c60118152c8e3008b22825315d40944b3b885e2cea649c5fd1935303e2118c0e989f10c46274af588562bd24aac31d12a9316e2178c5a89f310bc27c47138d9a) (ReplayFast.packedGroup 6 0x2c2e2fa860111c127d640785a113e92b1e56388ed0aee22b2569c34f069a1d92563c5790ae622aa53dc2210125295605785fb0bea23da4fec4e91019279e27084da93b30b746064799801e005c00c874a8de3005c00780190ebd14861a9880a898b0b644f3447b80321c621cac2db1749099643a859b164d04661a78264815f17ec30b8119015e0e5423d8a8310e2180c20d883e88f7185c2fd80af072a276408c8a65138a0dfc5e385210c79106e1bf89b30c7a1bc42488ac6815f17ec08c847b098a144c30a85650bb2175c057896312361e6460784eb13fa2b4c20d8a7a93fb26cc464859108491e6658588f088f711ec3cc44c58232185c3038121094213a45328a550696217c26289c4815f17ec28981190c2a02bc48d858710ce22c4607860309d620d43d488c8815f185c25a85fb116204644338617024212844fe837f178e0e9462a80af09d2077a1cac8eb094e2b6208cc119069a0d3c3b286170bb22d6c5e08bcb0e0a24645e28be10c020e525f0ca6911c92f162d389d11506208a5e0c8d1171f139c4004b5b869e046430a85871152139c3fd4b1191d6139c406476589d21d9238bc5a109c61db208cc71702322c444b1891b037617ec2ec8b5b17961c1438189190e521cd453488ec96b7181c1a2885f069a2b4c21c881e8e2f181c1a2885f073204641a686150b0e17ec40c871708730e2421c4b118c2e12841a784e914a9046630a858712c6144c2fd85d911e222c4301884702322c2e58388d89613061c09941198f962a6408c8ad8960f1674382891914d12bee1098aeb86ae0c5a56cc60111c52b5e30088ce95a7180c41d4a7b8c062102532c60110dd29563008802943b180445349fd906a181445349f3802e10940078b8293b3180446d49d78c0223724e2c603138927463008820938b180441e493988c624e424c449598d61252014c02919ed26b60148cf2935700a453249a180522b5a4cfc02919d9148e0148522832f00a40cb418d80520632497c029190924860148cd285c700a417148cd8052321a464c029178923160148c6c918300a46194171805205c245ec02917810ab601482ac855f00a415748b980522d6a007c029001d005e0148016910300a444041098052042245ac02914f5221e01488868f4300a43d0401980520062451c02915b121fe01489a090d700a45694853805227f241cc02913ad207601489d08fff00a44cf47df805227623d5c02913591d6e01489aa812700a404947178e2e1d6c1a787998c0620ba3adc6030fe11c5e2d084e30c062d2236cc4e30b42136a338c4e709be154e49585a10fdd11ee303887908f62c9c2d085951026205c247c34910bd11ee57e84e307121fd4235c34b10bd10e6303834510be0b6457d8b090c0e0d341a2885f06762bac21b8abb0c7620aa21bc02915ee22040078b82886b038c1928a628853138444d43dd868a0f7220ec0ad016608fa20dc59d078e2a3a203c3d707710f7616c885e872b129c2738335869e200a173c04d135d099633888d6849f13a4270892a819b0b6418a408f869e19c2014c0290bf633e2014c48f05ce00a456e88c88053033445e802909ca22d2014c029019a22f430a808f0fbe123c2bf85871182228c0fbc0e31521023e67c848f011e2714451857f09ca0f9446088b5188a0f1c22c8c5e82d313cc61a411b8e5a1462066c48f19f200a449d8c151145023e2c384c1118900a645c8a570051021e53489950b9500a621a843711722fa445a802919f2023c54088a3010e2a0c45e4087891e15bc2d987df10d6110c2e58753132629a446087990b4e021a047c7df117233e4247802910d6023c25588a3094e22f40dd8091888616cc2b7875b0b95023e21a84370235021e24784430376024420e881d053a021c1ab8359148e214c12c82d90675021e58583a080d7264c43d40298052214c0358aa106922072035ccf9091e0d5c30a89630aca161c46088a300d622e449d8a77117a1cfc5fe8993072901ae0148853091e33e42d98435086e2fa454188b5117a0f1c2218cca805300a40358733005207dc20e89630c2e185446085390b0e17c4451847b072900a62148439091e171c20e82df05c2258c38b85a905622a841058237066a00a4136406b923e10a421c848f0b8e10740fb806b0e2e023c27384e9117a22d44b18615118216a42b28587010e0ac410588a308ae08dc22183c7009e2482035c1f7123e002c0358341019a1854043c41d0afe14e42f8406b885210e467c848f0122021c20e825904ce09942d38239046e23042c388a300d629dc52b88b8811f07dc214843919f2123c20d8091011e021c20e871702d20d0412c826704ca169c11c83ad046e23042c3805d1146077c53b8a83117107de2148439091e171c20d808f083a00540068175197a05a41a0824f03ee16a42bf85530c3608f423e840707b910e6247841b0122023c1118761002a05d416f8169068110a617583730c2a08b41d242e785ce232467c876913261d9c48f848f086a10dc4b186151182161c62288a307ca22e45f4839594d222d2173c39510d60b9c2748b8e85cf22d41ca886b064e1dcc32d892f10a60b9c45c842906ae2c44466835f10720b6421987df01c60e7452a812e88670b645254429872a21ac1a6881d08d60b9c45a876913262434247857308661bec45a82e70866)))) (q (q (ReplayFast.packedGroup 6 0xd661ab83590866217a44dc1450c53070c5d243ef81da2d42147c2dd1909095623683ef051e03d4024810b021e04fc314896909e6349450a880b0e161c3c3928781169e217c16c8a7b01260e1419d8255113529ee27987c51132231c04a888911e628845b38b7f14f522260348585055a21944ac8b25048118a61f7828f0092042c08784ad01ea04fc21e456383f608f228acb95159e183221ecae90ece250c385891f0ef634e444484f3064e2874279842f00d20fb416c8b6f0126025421e88df0b6615b428a835716a60c44371821307ce158a28ac5b309e62cd428a8629052e32dc1098237110e082c3a548898ece1dec385888901262e545b78b6b10ad2ba6193860c911302543b387710e161dec39688891a722e5445b843d11be16cc5b38b7f0c6a29ee30e861f18a110f60348585055a21944ac824100661d2a08dc11b06690f761a68820851f0fbc034846d051e25a42798d2510160f7418a8d2b043e345a147c4ad051e0b6421e834f064e34da21ec2d905b60b74034843d028a03b461a443d85b201a425681cd038629942aa83570aca18243b3877b0b0a10f42798ae916d2237a532ccdf14f60c5a2aac2d9060e0e4c142823e887b15942c286090ece1dec31986350c423182147c4ad07d601a41618313062a0d5c10f828f087a0cd427984590aaa05140688a89064e183469b87670ed20e1c3bd890d012628844c5880907821614668455586260d5c2798459194a1c94394870b0ef6250c24386350aaa182208dc4f3064e183408d8770887b0b0c6958a6502890fbe23684c302260fa46a583ef01a2357c2f782d9093a13b421e880b10be0d645d3443d887a0d645fb4d5f88da352c1f780d10986044c18983571aaa10f61f4843d0ae2357630487670ed21dec4868473173f115c2ef8b9f09390fbe6a583ef05b231aa1f7cd4b07de3552314c5dd0c52157a5d3c1b512be177c54743ef88da130c0898315043e084c1f48c851a96350c02e814503421ffc04a80a507de10f61a787fa87df15c430487670ed21dc448f890d0e5a146428e84ed09e213dc21e849d08ae11c41e083ef078e00ec2b08563041e14c42de8ba69a9711b4261811307d2352c6adc0e901da356c16d82d91869356e1618313062a087c1de841f186a12741c3850e9a9711b426183e91a952dae3108b6a96a3044c1618313062a34ac642821f051e051402e8063077a2d440494d4b8226356c2f782dd05b60b6424e8c3500ba05140e18d4a9ab7044c1618313062a34ac642821f051e051402e8063186a27c404947398a560f1c39c85489a6f289c5828d369ab3138c3784d57901612e44004d55869e0d3440587ef095e13044018d311276354e2d288089aa3238425c88ce837f027c0df4d4f873a1462444c3b3076a222427984869a9b070c0bd4d4b89c6143a6a4c4e3001d351e1f287fa9a8b0d3c1a687ee99ef011c67b4ae78022057c57380929a870d3c3a44d4189e62e5269fc4e9098534f63b386089a77025c42d4ca183663282616c4f3185934e60208045158a1ed269bc803169e1fca69ac77b169d34ce0778d2695df0f1c4c9890d15de296a0d5c1ab0a311a0e38186829a63229c68e87fa9a5f23744038d1d89e63472696c2c30f5534ae09f8cfe94cb03a45324d2981d203b43a54d2781d203b43b14d2591ae347622c8a8e9a370f6c01d4cff839a1ffa642c469022e033c50b8ca898f300b401c840e815f17d40574ad782be033a4ebc9d70c7900be08984a317f600bc1dd4a8f81ca2a2250ec34510ad10e61bf8cdf18f110de00780191a3501660768059039a051a20dc425086d0a4621d83f6815f02bc21c841b0f8e1fac58585fb0c0623dc422837f02260c5c31e82910a1628d404949d78a16024a481c0d10289175e0eb81c70125106e21c8617083612bc4918ad70c2a15942608a1d0bae258c4eb83c7151e240a20dc0af19fe3474642841b0c2d32166428a5715b1271608989d48873271421c86031089348e02e80ed1741348622183c718c5347e10782090ead271621c80af138a295c68ec6030fa1346e00b8758974b07340494aa3904616843784439954610e45d24d19839a345e0a28d1581da03a43ab49f78c6e0acc4fb8756925b07344964a6581da2e0a21ccaa30872295c05789f30fa927462d0899f002e003c3ac443994ca189c1a6834513a210e44cb4d13858621ac40e49c9843e2722688c20f00de00ea687c08503c1342e1ab8b138b562c4a67fc6010fc533e602c814e99a701946694cf780ca024a669c1cd029d2a8e6698aa2920717644814aa38bf62a8a669ccd30bf623da669ccf714a6334a67bcad919a612bc679c113118233b630c8ceb8b0e0fa2669c0af1909332e1a28996997b03a43a64c87869e0d3440686d98db220aa4f9c34f069a0d143e687cf0fa6065c16c84e30b4227ca4fec879069e27f256cc5fb15b132162fd87ec98db0dfc31e4a5594aa31ae1a783450fe52e965d2887698bf0d3c58840af8bea02ba61ac345109930ce436834510a93036417834f069a2ff63f8880f17f316845e3c4e316912956424834b0fe902be52a80af0c0621145fc8bc710ed2fe60578603108a2e9452a4be99136202a5e3c7c718f12f161a6882917830d3c40585a11137138c44d4ba5869e0d341a2880b1052217c1c48b5b85b22bdc19e81611135) (q (ReplayFast.packedGroup 6 0xf1c4ff443f895e236c26088a907ca12e446887bb0f72223407a810b021e050456287110e1e1a94376878107de17a414b82ad11ce15bc2d9855d0b9e17742988447087e331c27c8b668bd3256411f82410ebe084c1078a7d11c90fbe2bf858311ca29dc473400b84aa12e414288d1095e236c22c84c111521eec59283ef00160b746958315062605141098221045e089c049838702b621640678621059217ac44988e50a5617a453e43ef84aa26f425c828511a212bc46d8459098222a43af83ef00ba21642aa8621059215fc2c188e511ce14ac53b85e98d4a17a2142c255097213042578285027626f4599886f10ce21b42798ca507ca30143fa4b33897213043038b331a1e329607680e90e3224ec48d801a966712e425786071a52343a142c255097213042578ca501ea0124085810f02820a14437886719de21b427983e50b060ab450a8959047e0904388874d0426083c3528b3310e532f62c18d2f151f13cc22c8d31151e24ec4044285994a0504087810b009203d412a84b909820a142798cbd114a24ec1f288d5091a160c156871112b208fc12086a50ec6084c1078a7d11a532f627980f5098212bc3038a150e221c3c3528781169e217c16c8cbd0622084c30a85650afe160c1cf852b127a15841f288ac997b043c024860701ea13cc50a870f0f022d3c42f8b6f01261c344c98141098212bc1ab830d144232f411f82ad05660d344134cbd93d617742b2857f0b060e7c45683c70a890a1626084af0c0e354465e861481570124186823f050a0ab404982b3179202ac519874a997b229c2b2857f0b06237464f88de994b095425c84c1095e26f4652886f10ce33bc43684f307ca160c61687110d4a30143fa855500ba1d3416e831504262ccc4b18872980b03946024555828a2c9467f81c30aaa2992652c255194a32f425c86071a1d34be4528d1d9276235268bc68314c1343e1a78d55100132f616e8313062a08840088b2501260e1c6654ca584aa26f425c84af194a343c02e8cbc9a1f1d2c3b18d1d0e9132f612a8cbd199534160c88d0f072532f60a28ca504aa26f416c80cd05860c4c3ff887f014a32f2668cd2f11a532f66a184b9098232f401d82410afe0f6a65ec2290c2932964de8afb87de2bea650cb4f07ca32163c286f7185931ce49d801a873f0e7c4764bc991ba33ec46f4afb986a276c432c00900ba2fdc153820b0d37088411b43ef964a0b641878865070e0b0c049425584aa21c41f78113021604fc0a0869b113621c44968afb10e12e7e1eb8d1117920ab462e4afb8f760d3441188870f5601cc159875f016a102466a469b90e2130c1a784e910090fbe1f7869b068a216457d8b51913627c607689f095f7221c574c34d10451a6e3dd869b00d205141a28859061e226c567cb25173d1a6e2618acf1135086e323869b043527363bd89cc959f1eec630892d868a21621f7c4ad137a0fa4496834510b20b6444d83ef13e303a43af492d868a216416c8b5111370d3c402447f8e5a1dc212ac25510ee1e7c23f84ed09e621bc08984a3095a26f443683e910ce127465485710bde115c1de860907de1da43fa890d1a0911fe12a887708fe03d4089810b021e0504437889b10da12dc5678866913721bc3cf887708da2e54261870b0ece182456e85650ad221d443982ad139231743a6447f84aa21dc44d87f508fe21bc496886d096e219c2b883e515d218243b389cd8e16247c24385df0bc618cc57d8560925b21bc43b846d01ca1164261847300d224343b4860915ba15a443a88731396278223fc4a308fe21b244dc2550f3e21dc44d886d094612dc630886f10ce21242b883e515d22d0430483570ece0c5c385891f042631ca44dc25510ee11b423f886f098601a44e687670ef624b41ab89a7062e088444d49cd8c122b742b2856910ea21cc4e4889b0442273244dc79f17ee1d34074889a925b01a43cf8b411442212443a830f0b0a2fdc4f882ad012624b42d1899088ff1e7443484ad137a219c2b886090ece1da43b8877b121a1cb423f83570866337c18b83131092088416e862116e60da43a6862f0b722fdc3fa80e519422e225fbc05d01da226a5cfc1c3012511fe25683e90c662e7c310884908fe34143fa447f85b20b0c1878433070e024c4de8b2507de32f212ac25508fe2fda630c0ef164a0c3c432838701252fde46b84e9069e355a567c57107ca1824567848c95d315c432b4865964a27c4532447f84aa11fc07a80490226042c087813f02822fdc25b88cf09e62ba43b3870b0ef612245a785df10aa18cc5b382d906ae23542c282ad048225643b1881d006621925fbc4c309d22dac279833496d70c9c30687670e160cd42468a7b869e351a23fc25508fe12b425b88cf064e18343b3877b169e21545d2830f13e225bc5928d27043e269c55b83571442235223fc25508fe29ec2798bf7066929ee23f84ed07d2095469f84a3093a26f42f78d2716a111fe12a8a7b17ee130c6358c5108fe2daa628c1090237068408d4b6b864e18343b387710e5a2dac1ab89a718c201746284c61928a1d225b5cb6b18a332940a24b6b8ef61c2c187804700ba018c0498387134e1c645b5874a97ef128c5d2c34f100129ee1f4825514f634fa5b5c3e519252c9603181cd028929ee25189bd1a4e0c9c5a8860d05b21d9c42a877b16d5) (ReplayFast.packedGroup 6 0x1a44de814b12f603c43a6447f89e6153c43380690f3e2e7c23f887301ea15a430487670e162e54274886c8a9f15c41f2856288ff1dac4de814b01da1d32063c00b0c22230443f80c707d10d6623f8608818f044c0058069029a153c10988c107c6031c1ac887290ff18440748a10892f01a424b46558b6633f224bc585055a124c24b443d80d20f4c2c08410880f0ab411f430b8dfe11c2173c047029507d63e388ef0b0210444e48406823712341f288a48053002c01482e700d210f40fa830b0726046c53d443f81e21d5a08dc3eb064e25cc3b38069066a0d3c63582d914b2046c6288809021e1614156843f092f25644d7430b866a13cc18584f3064e277c3b3870b069e20045ca80f50237046c0a643598a5615a42b089410c1107d621e811300160b9c034814d0a9e084c01489bd03ea23041f18611072619541ac88d7101614ac43f8d05062617bc24b84ed174d21fe0348113137a07d446b8359029a10cc43f80d1174e13b424b845708d20ef423980370dfe090448f85650ac11956193852b0ad2182c4a085608a9f03346828316887b0b9c03480290726002c3b58a1109d201a43b5843d11c2235c29584590a9e217c31082c916da2d3a2a7c2d916de24f44f788f301260734444443d87d601a43b5832714561d9c3b4870b0ef6264c21e84f3169e153c42a8b9501ea26f40a580ed1099153e034876b0a760b645b789ef0126334c0e680ed029a263c4ff80f50b0a2e5446a887b103d10f6034876b119e287416c8b6f13de024c0e6843d02990b9e00583e911820b9c014800b07d223041c984e90a9d158e2b186088a9f153c45788e111ae24ec59188f304061694414454f864e28ac3b3870b0ef6153c50e84f3169e213c58d83e51399153e16c8b6f13de024c03181cd0ed6053c0a680d101da03d44ff8b83148e0d5c2a784f3182d153e45388cf104215c41e382030ca900a61c9800b00522dac2a783eb082a2e7e03485811392104c20883d7135e2f6c085814d01621ffa2a7c00b0c22031c20ac34f100d07d6089846312f600ba063c069022605341c984151a0a21fc0638c5d12f607d220ac0690226053418983170bde0a141108497145e3172063c58100d2044c0a682d908661ffc43f80b118ba090420a80f30a9e031c2f84b6b80160fa446082e7866a31ac16c82e714f70d3c40542e789e60c9c5b589df01ea1d9c189870b0ef60d5c53d8c9280530e4c005802900d21dac17388ef14220d1442d82d916de27bc0498cd3039a03bc0a688d3087b03d421e4a118226184446089bd01da0eea173c0690ed616044e489af05ce03b41f5868b173d0e4e024804b0112022c66f80cd07251dae08580e902950b9e30888c101da03a4173402980160fa4460802911ba23bc45584f3064e15c450883e50ac727343b340298b4e002c1f488c10ac600a42718a2d0ada2e622b1c3e911822e842748a1d0ed60c9c4ef85630ece34d458d476b915e235c650885e8ac728743b588af0ac6213a3b5ca1d07ca30ec2b18b4f190a235a014c76b09c6167c5cc8029001e005c5efc93b0e311dae46f88e1114e32dc2d98443064e1dac1604ba18af60b645b782c313de024c1568063039a2564120814d041e042c5c14b518b4e2bb6271859f069a26124e6c70b15da2732599c3e919de23044374a7d94fa0f945f94a598b66247c3bd8c8d14b22882533c80912761fea519c93b119d230608988c093ff0b640cb82c31705276641088191276209a449c4e1164d1dd60c38488831f063c19e471182ba3532308c113118218440a5871107d107d616c811308c603341618b8303ea17c2388c05f13b11846089814b029202a43ff4563969e2c143084555849e2002185cd2510150a162f789d914cd09561a2885a8017002c475887904aa238c1428879069e2034185813b01da03a44de872e8617130445883e5097223642aa80f502822b14386871113261a643528893061623c4295856b078e29f42a482130ac50c2e087810b0f962724397820f14660904186830b055a207447a8d1107821dd2449c57f0b0623c447a83c70ee915564de84c111620f9425c88d90f962c942aa804f00ba1cbc16e831504260884113822f0126056c06785eb112623c42b583c714fa30a41fd45558972236426088b10aaa15942bf858311e223d42958d2088bf110c6314285801621e4475825511c60a144ff88f7064e18343b3870b11b212dc45883e508be15c43b786ed123e1f2c07a810b021e0504246848b09ea178c2b0821316a22ccc397834d0bd220aa5a8c8b111ee15c43e5889d0f9208dc14b82ad12a623d2599c20b152d27fe4ff8afb869e20324ffc8d90f9631845284285801621e447b83270c1a1da44c9890d04aa238c1f5846d08b20d3c261880d050a0344239489b91ea21ec47845e9840e08dc15382b301250a3e47a887b10550a1643c8069050a043c085828f0e5e291c54b821f040e221c11b82a707250a3e08780690f962e7c478828f087e23d443d882b19aa082c0498221047910fe0878069055a08fc120830d061631e4228881c851f161420288f510f620ac1058ba0850b1f2c0a28acf061e294212ac4ad07d2044c1a7880d1ab6044c4de828f15f5002e12a828510e210fc4de8b5104aa0a14438843f0016226a27cc459078e2f7c53b444788b215fc1f788e50e7e))) (q (q (ReplayFast.packedGroup 6 0x243409089c712f602dc06c845d08ea0f041e3841504aa065c6918742938f0bc45bd49c3803a081420a8255032e057c3a1498f863628ac3b3891d111e2f8c3b986b5069e12b424282c7068a0bcc06880e701b2263c4cd49a7886210bc31a499b8ff6213c0cb815f0e32017410582c0931f084c090898f0aca15dc5638159082a0ad40cb815f0e860174105823a931f28ac3b4899312f60ec41db8549112125ee1af8a2b0ece247417e87710e5a25e65de81050cea085c323476b8ed621b44a7c34d103d1dae31581210ed60d34434879d10ee0c7c30687670ed21dc4385890d0e5a253c05cc86f09e634346168a15020202e41b681be817313cc3bd891d01721de24a7c877063e12b44a7886692e715dc4cd494f8c1a1da4444887304061bda444c3531a021fd23b5c62b102620a41af831b14561d9c48e888f111212b440c8813063620a4515894f0ed620924a7c813129b0d3c3f7894189c623062cf8984911320a451587670ef61c2c41084f310ff02e4616476b8ed2264c53446f78aee2bba374c5b3168d163e0e68cd301d2163a1edc469021a18646758498823f169c02e80ed00ea1a2c0a5803b023e2a041ed46ab8416081c3a7462b80163032308cabf0c6517ae16f85f08ac713cc190835f13be2efc3b385e10bbe2474385877b05fe02e4243452f89c60d4c3fa402f8b6600ba0b4c1690ef9147e2ba83c7162a0fda23fcc4f184618c222fc0d91655111e271859b0ed911161fd801a87fb209c271859b18b1057e27182e102be253c00b43fb89c60fbe2d0800e854b028403f8bdd0d560a921efc98f007210421cfc62110bd063e50b85ef031d00a607480288727138437842fd8082010c17e41bf8a3206fc28b402985c2043401443858b4a208a18ac5a1002e003c38c42c180ea346a117c825078e2062081c6910c56157a05cc55b0c6902ae16083c7138500a62348ad6801700a44fe802900162364081896511e222743e482f50156013c03488b107d202e446088e28157002c01488d9020602ac52f8618815700a446c800b020633cc47188eb12ca23c4295856b07ca2c8c1e381fb040620ac055845f11e9062659188f0820700a443c88eb11ee0c9c30687710dde1da448687670e160d3c40687cb11961f2400582f5024221fc47184590312013c03488b10ae20f942438ac507fa13d407a844508e6034408181490cee2b3c137866c831300a40058879069e20343b5818901da0d143978861110e2a5a0c4c14f039a2a5c3e587ab14a100be48f877b0abe17745b3402980160bd40148965005e218c3ce8873045e21b40c4804f00d20fa443388c1017221ba117c94d1532160c599418993a633cc437886d12ca21cc5998867164607ec10180ab102500be00580290726259417a802f111a1ee44728cf311b60c54027806300d222a405c88d1129a160c11783ef11ce1d043c08b6910b20b644d540b987ca15ac0908459078e2c8c1fd81ff040a1b9c374870b121a2b142438475031202e450d4315801600a40178cf311b625944728315129a2a642b285831152239c1f78cfb0e821e045b48859110e13a41c2875f021625e21c2c0f10d16147a18ac8d1062a274c454431599e6236c30c844701a20e1407288048157160c4e3402f80520e4c0058965005e0174031806907d2230423f894d0b0608bc11a80ab0216043c09c809307be2dbc2f585ef186e0ef2055c9bd062a0b74297402f815600a41c9800b12ca11fc4a68a99005e15942c1839f0ac603d4085810f0c221bdc375893b181633ec38c82130bd11bde4b28a99129a15942c1839f0ac6042c087861101ea03c40a781e10dd6302c67d82130c6d1bae1a788088c230e7c5e488df0a3e1d2c10f85e88a3f16cc29580f10416053c0f080a50c6e00ec10983c1191a147c39f4563829626f407580f10a5f1d2c639871888ff00a44f28029001625940558cf319a22a7430c8cbd1006233c45388df036a345a08dcc8f0dfd02ae014800b0156013c02e806300d2046c034806300ba0e4c4b2894d01de11fc1ef822f046a042c2f585ef077a26ac61b411b801621fc014839312ca14bc07a810f01262dbc4cb8a9d0c320e7c2b2811b119e229c46f83c708862da437583fe8a5f26f429781490ffe0b7430c874b0e32160c639452f994a34a2055c4e9001600a44e9800b00520e4c43f852f021e03d43b589650ac6024c0e6814f0156329410f85e9080e0d344ec456384422dbc4cb84070ac6046e2798b4f0f0a1bdc08d4563979217a41538af90e95101e2c184068237285408d40ab821e34a410f8a470bd202ac2c18bc88a5f1dac1f5814b137a03b469483b9151a32921c2c7bb0d16053c0e6834501262dbc42c402980520e14402834f10e1122e2978488805f044c3088463137a03ac017438589d2002c43f802911b621c41c287bb068a0d3442c8823032e1eac4f88cd2870b002c014887111d2234422c832714561dc437787670e1622a42b883e5091603d41c2804f07f60f1c4728b5110e10e163dd814b029a27c40e681c3068a269c049838510b1125e3048b0516cd11fe077814b02922c9402e87ff0bde2f6c24140c792f603c41dd4029805221dc00580c707d621bc23f87f509e6153c433879f173e21cc2b486090ece1da4385877b121a3434436856301ea042c0878489092e177c5b388748ac7) (ReplayFast.packedGroup 6 0x2c1a781050f9a0c9c30687730cb6200407181bb152a1ff43b8872d0ed224343b3877b03561abc5e5851d08f200842ef809d07ea331c498421583ca2822083c2d9062504161a6800b064e18343b4890d0c561dcc32d858f0ee21cb448887670ef624740d58447020e0d7c4478be3138608540dd87e108be158c5a88104842b06ac5d68214820b0b1c5d687e705820412083c34d020e1c5c40f4107864e18343b8872d03560d343b4890d0ee6196c005845f16a21ae435f81bb152a10d407186af179614740108ae108f22de45c3810707ea07fc33a86df07a11afe00586bb89c6274235cc3270f9e20940dd8a95086a1abc5e58677804207fc5bc46518c3e13c4319462b876a0ec44428a4f0fad163e02087b1086a1e22223c61f09e2353c319441d81e225b2005c00b082721e41a7880d07bb21e41a686d887b7138c26d431b8b66247c3bd8c3886172ba417ec5a11ab1002e005815f90e202de1a7834d068a2014411885902be065c1fd875e801702dc00584e909c22c9c3fa835304ab168440941bf94ce200a0c7c843107a24ec41a411f99da319205bcad3001501662d0824e801702dc436834f016e0164315818f153a2354436831b06be200400588cf07d605a449d80f5114a01a42c3811f0825002e05b880100b22a7446a800b150218644b288a50aca234c2218cb3103e0bf4619418f90da2e9426088a5095e233c49d844711a9051e4378a8110cd02de0a380b700b2002c54e818f10de0fac67780690b0e104c22a80850166329c20e418f816e016454e88750b662a0430c896510ce15944398443010d051e05b8059095e1304437886708b233bc2d188730ad6307208fc455039a0532080c5750886225a05bc34f0c56016405b8059153a18ac0c7811f0202332a08fc3eb06360d7c4018169151e03d40348587029a104c05884548203016454e83eb0c56002c08080690b0e104c2c7845482030d340a3831b153a0d7c08086b90d7e2434396811f09e605a40df80f5032e057c18583da823f2a7446f882102ea057c08f874a8203051c18d8be301ea09540df819702be04041edc11f0e3104062798a9d02021bfc392830b861603440768a5d0e850c2e0a5814900ba0684617801a84ab2a7446f882102ea057c694874b00ba052a0a3c5a7069a051a0c7c0591996016430c856512ca2a043158a9d0016063c3fd8809193e201a0c7c61919d62594540831b153a0d7c0c780f50efa0bf41a6825485fb1864675818f022201241ed8197023e0ef420f8b44823f082c08f42558d761e0448e822f104e2cd42ef830a831f12640c7849a816f332c26084af016e0d340df82550b4a2a3a12ac4af098206fc0cb815f0b4a0bf439285a704aa1c64683801a85fb0d7c279891d0e161dec43f888e837f116440c8147045e040418541478b462762080c70b0ed502de257880307ba065c0af83fb0e95016631580b7020221b446b8563119e0c841af860d0ece1dcc1a2891d122221545f1834f01ea2004014894f032e1d8c693800900ba082c03a8059028e06840e183a101260a5c662410185fa21dc315831f0c1a1dc43968769121a1e74434812102020dbc1b6865109e634340df465185fa18ac05b810106ce0db443b831f0c1a1da448687730d6a1d9c3ce886310d219dc40986f701ca117c4dc847916c211cc01385df0bc6169c43981ff0796194432486f90d3e091c2dc868e8def1fd42d084d68cef0d4c080887702422224439886f06da0dbc18f860d0ee21cb43b986b50ece247c48e8769058e1e7443481bf09da18b433b830301ea24d233bc90d08be247c18f82c70f3a218c4bd82030dee085c32886e507ce19da49ac49b07c619de2b48a74820321dc18f860d0ee21cb43b4890d0ece1dec48e879d10d204843bc877d0cee13cc68681010c6a09ec0df467790ee0c7c3068767123a1df43bc81210cee085c4098877063e18343b8872d0ed224343b986b5058e1e7443185a7131e21ca33bc877063e18343b3891d0efa1de43b8872d0ee61ad4163879d10c604844448873040625ec4dc80d912f108561d082150a390bf617e8bc4835713dc0d542758742147413a82a48583039c1e6897b126a11e210ac271054904161608105042a2c5a17ec62b0636048433b834d0ac60bf4410476b87ca30b233bc4850c560c6c090876b05fb169c4cd835f14561d9c3bd89a7123a223c5f182fd0ee21cb43b4890d0ee624445d5845f177a04141608677042a19b44e1c1bd0742028428e499b94561dcc35a80e7138626e23b5c4850c560c6c5158767123a2f8c1af888f05fa1dc43968769121a1dcc35a834f058e04843b5834d104a205410b898f92f6117c160497b81ce2f9a3b5c34d15da1fba05bc76b016e21b4326c34f01731c5c40040b78ed618ac09080b710d21e7443b831f0c1a1d9c3b487710e16243439680b910ee0c7c3068769132612b443385a714d221ca20ac0d917850b063268677177a041205bc76b178202dc261862b06361dac5158767123a223c1098563066a287416081971a510b060348335143a065c0af874b041601d401d8405047902de25680b70ed6169c1a783451016217c0cb815f0eae095602e820b01da0b0205bc4ad090a18ac3b5834f0b4e263c4e180b70ff60d14427899b032e057c0768718816f07ec18d8a2b0ece24744478be30ed2)) (q (ReplayFast.packedGroup 6 0x24343768147037219a4353864708ba1d7429f832d09a62cda12ac8710faa21b43ce886310d20cac12a87f5036209fc43981ff040a080c13b81478e4e051a13bc0e3121a2d84239847919ce177c2f183cb0c921a7c37a85af0ce609dc123427f86a6169c4094265800600740b4886d00161f5443880e304ca09fc3b4890d16c21dc439687730cb61d9c48f887710d211e4673802705ca135c3fa81b106a604bc09a851d131a14644098187089218b42d3893110e609e4646401d800600740f3427f8c1a21da00ec00302d2002c438826510da1f54357887701c6158c393801d0fea06c40a3c51d0a32110c2798146803b09943ea86af10ee0d5c0718d0110e6007442482c905e61acc32c817595c2296c0a3401d84ca1f5435788771a0221cc0b580e30ac61cfc3ce886306562f940ba874d003a09fc38487050d6a246417988330d8e21ec1aa427f88f22b8452d83c110de219c2c38061095610441f18c4482d3000c0b481e6835711e428e8135013a2e1c1fa844d00ae199437e416984fe000c438800b04ca05a4436800b0faa21c413280e30f3a218c43483610dfe1c24381877b0cb61ca412a87f503620fcc09a851d11f6008422484430356015c30e86450cbd095626b859f10e6080c12a436180161f54438826501c62d84239847919ce2b8422b886f0d7e1e1439682e509ae1fd40d8851d1482110c59442e5804e1e7443188690b16167c43982a583fe242a13fc00310e221b400587d504ca21dc30680e30ed224343b3877b0d7d09963ea8329024a328c48d887683cf21d42d288130a5e09920b4c00300161f54436816903ce246c43a41e780161f5407181e70d5a1acc3bd86590d7d079e00587d501c60bcc2f08b350ac61dfa0d5c6310cea18ca0b4c6af10ed047663a8132820f013c11d410588ba1d7204dc68308f1000e001809b1749032607e81688137026c00187168137000c4a740058a861732001c0b700060d7c1ab8105068a265c1a7834d000a026c6a987ee8137026c65a884281370b6404d833d104e05842cd8984800b000c1a6834f06be0d5c08284fd068a265c0718325000a19ec53180f50192041c3f840c986ae2f941af811d0191069e224851c8193041c407400580060d341a7835f06ae041400287f1068a265c16c833d062606540648a36800b000c1af8357020a0d144cb80050f2a026c3c84005820a13f41a2899700060d5c005835f000a11240d3809b17f1069e48680e3064a203c16c833b037611cc28e84570e6217c432d859914c607cc5ac4005868a265c1ab8be506c20d8c1af8005023b065c04d83fb0e9d026e0cb82d915ee0cf40b0841a800b0d144cb8be5121a038c40d880f05b20cec4f7817516de0c4c12c811d0b162a045c488188007041427e81bb01c60c941a7834d00061fbc2d28809000a1e1c3bf87831222196c35286bb03f60e8409a804f052e10d412082130afe16cc6468806800b06ec3f785a510121fdc3fe878d064a0014368872707420fcc150847e800b1fbc2d280e3121a1afc4044003820a13f40018005054900fe1e58478800b138c5cd400389fa06ec07183250016000c3c3877f0f0a1e0c488865b0d8224343968c270742298c09a862b1702026c35d82e50042001410a82fe800b06ec19280e3034d000e27e81bb000a0c9400182a108922ce2001c9a701c606ec0d58003007d06ae02089550f29000e0dd80e3064a0ecc00183b110622dec163895501f61bfc3848705123a244435a865b0d320bfc61383a1150e04d41098931052e07ec027823b088615941fb403f934e06ec1928539069a06ec0718325120a243454282e50356255407c803f0d9e1b4c36b891d0cfa1cb417f813503ca008432386610e6a015a0d5c0e303760c9401f86d30daa1b5c33e872d034f298c09a802101c61ae40d581e703ca0a6c2db827e807f06ec1928c27134e038c0d3847308f21cc42ef80270cb618c431981350b5e13dc5c48930800b041427e81bb068a265c15280e3064a002c01f83f9000a1e1c3bf87851222196c486872d184e04d435d81ab83762e040d5844687f30b6404a8d2c800b269c17a81bb01c60c941fc83b3000a2dec37f87090e061c2c488865b0e5230b461383a114c62d9427b8c3c87f3269c0dd832507f214e6368872707e611fe47d847e87f3243429c403f808a00fc2c786790cfe1c2c34c8d3915021e9c2d3844307f20f1c3de4539868a265c16c82a5032e16842d385390be20ff622b8bca854b0d341fe834d0376038c19282a5121a1aec0fd85b30d7e1e1c3c189110cb61a941d08135086a0a5c0278213048232342bf8cba88ff309c1d0847f09ee2d9235fc4730bbe2cd2152c81b0f22205436887270efe309c1d083f316ca13dc152851c8d77038c19285628d7306ac5bc84728ceb13dc62744fd801613f22b1c905199913f61a787cd069a1aec3e744478042038c23c851d07ea32fa0d3c0e316c206ec1928bcb0356177c0d342758c8e198402b4105820a2f120d3c2750c61041608281a711a110d609a8c1f0741069e00587e5064e18343b9834510b21da4486865b0ece1dec48e80e30f72223467386af17962b8423c85df08b6009c0d3883f111e2f8c07d8bbf03ca1c6a0d3c34d10460d3c40287bb0f72223445d800b0fca1eac04a85a711ca07fc324871d16a618cc0d384fc820b) (ReplayFast.packedGroup 6 0x2ef433b8a94800b000400281af8376139c49640058002014c21a84e7068a0014513877312220e8414d847b0ed2243432d86b50ece24742e4882c8003000416c8389067a06dc0d78b4b042a35120d7c1b70376000416c8389024232e40d789f9069a208c57b86f0842b140431e888109b906de0008053098a03d405780e3148506be16c83890e3a0cf2000c053000a000414e81af036e2d2c51387f106a21d9c3b9891d0d6a085410c84aa853b0004029829d06160d3c0028a270ee624441d0829b08f61da4486865b0d6a1d9c48e85c90fe10c2e0008d450b4a1baa14ec001053908563fb87fd0fe2201c27e82c701c612ac543897b04290a766a2834f0821000600081bb09ce0c2a000c053000a19fc51387670ee61da43b8891d12221ad432d890d13261cb41d0843508f60a7414d841b0c0a038c0008a9481ab008402b4001825e0cac273883f177a2d8447d883710622e2c33380010cbe262c2d380231082035402b460580a6139c2e4cb8b0c0e001423681210e62038c2e98a9509562a1c31580fb01f20794010864a8837001467a80e3083510d6271834d01350b5616a83d0883712ac543821303f610d204dcb9b18b2166c4134053800a11b45e280e3069e0d341a2841b10be014c3f78805169613ac2d285a715fa202440383890fe2173c19a8a810b921fea029c41b069a038c00284e300a62a8c0dd809b150218142d08bc70b9e1e62302c80f0b9e208204dc1bb09c60d3407183150136169c2d08b9b165a172639a83c70aea1724393409b862a26142cd859f104e08bc04d45cf81fa174a2e4c0e3121a264c37d405b80b6082c01d439d8aee183c3b4890d13260e72029c38900a50fee5cc8b9d0b3623b21f7c6050da90e762bb8cdc834f025402b416987120c4205bc5770c1e241c66e40058cfe0014643405385b21722002c05306ae18f4276863b0b56038c192839b073a0d341a2841b0b92265c57e82e105be2bcc62c86f1130a003c28c85a70e861c9c395890d0ac61bb4002847880a7038c1928053015e0d5c1a7834d068a02dc538860c816f202c414885f17ca065c1fd875680a70e74029834d066a20842d084e30f31014e19280af06ae02dc1a7834d068a014c0b4860d0ee21cb4487863c82d30d5c422880b10522d6c42f4053816e0c94057816906ae19fc4fc80e306b60d7439883ef0c1a1dcc3b487710d6a196c486872d13722a545b080210356014c0d3893087df0d3c40584e3069a20a41a2885f069e202c1ab8be5032e0fbc3ab40b786ae27e405b42fd85fa208a029cc2f00a6198a28dc5cf1626146a331c72309fd172631d8afd0b2f164403f428d8b2e0a342e1407f884a005c340400180fe1a84336871f0c9e198c09a8b610b9213fc1238c2f0002015a2e4c66d0e3e2d8409a8b7b09fe146c6178931004611d42ef85e30b911cc646388bb0bf206ec3988b808ed7021466d8c9114c9176e0bf85da8e732974601827e8e63249c39444dd89ba257238ecc3f09891c6e2d58b208a2b165c0f9424b8bee14520f5c24b03d508762f98a8b16fa18ca0fcc21d03f1046608c867f069e2e3a37ec3c70aee1b664b982f10df51afe2d2881884cb004400487588233000c2f986270732002c13287e08007000c08c408f85fe0c0410c82171411000e0018a991982189c1cc86d88007000c04780030d7d046633f8118823f167c12740038c4e1bf400184e5023d000e3138399015e2a0c00147179236235237ec6f7069a0d3c20d84e90fde16944018a6710091bde31380af0732106c0014347868e202a36ac0fd123a1c2c36a46d9815e000a064c0af01911b5e1098b1e8c231dec48e86210c22283236acc6914fd1b4e2508938887f03ac21f441d87a616044df841d17ad1b462c282ad12b11b3e01c83b88d7f19fc46b46bb81e233e235cc4bf015e002a357c0af089a1f841a784e90f991ab602280430ac11a0e425862117190ec61d883b7112215cc2a44681801e00645c1467f815e11320bec17d030217841804185868e217a0c1c77b123a06140c18a13060119ee1e586fa8bb311642ec46758ad61ce2161c2d9058519ce19486ae8a5b0e6429645d98bb22e8a338c0af16a90c162b38304810f15bc04344fb808a13ea1a8c5a706a100be2fd802e863717ec18d411f8942047a332c60114f90b0e16189aa825b180409642458c4609122f4c5671965174e05789548b8b00245fb45998bfa30b22c7c0130bd114fe02d8d108a7317d448942778c0209da067c2dd019d09fe300827e8a5f12dc512452d82d6295227ec0af0ef912ae0578778872713941c9447f80c608da23dc1b705420e8223bc0f51589113620d826481ab0f1c2ba86fb0a8a0354070852c86a3139c1a84447802e003c23d43159032267c18a441b869e0d3433844118b42137c49543518b3e137c495835113090ffe2a0847687f30ec41db854482b717142e940cf822a056c067436b8b0a0ab4620809286d304440a643638c420cb21b0c063029d0cb659a8b0515b90b961d983b70ab909fe22c8ce484ef15ac60c42658c4e0e64236800284ab210c65a87f082eb15c41ff41698f8a1a045c5401d989e172a001c003003a079a0a3c2790abd007600e81690016000c438826504aa295442487d510da34044398203040a07fc1b5836905921884071879d10c621a40ba86ff0e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x27606685f9063e18343b986b5007a05dc30384850986012c0238793013a03444dc81fb040608f42c087be813b002400880130e92007c0e780470092051201ec03d019a17e418f860d0ee21cb40bb801f096e1ea4009800900221d7c274874906a61c843c2816f08860a7201ec013002200243a68013001200442748d42803f0334163801f019a17e40098265064618343b8872d0ed224343b9865b0d6a1d9c48f891d02ee0024008875f0c0e00f406a87630996038c54a812f1372008406f851901c6033402680470f461eb428e8bcb08f210ec04e85e30782103c2b2808f0c5a0bec2af40df819a17e4191860d0ee21cb448787b7009a004c004804900221cbc3cd849d0c7217bc2cb40d5803e1edc0bb849f0f52118c01e80cd0bf2004c13283230c1a1dc4396800900221d7c06a87c30b36138421240d5809a012461784ed093900f6009826501aa048c00480110ebe06ec3cf81a90372068406685f9064618343b986b50ece24740bb86070096011c4dc81fb01be1d8c265803d047a03343d187ad0b021efc08ec97b011d00f6066801304ca03e41ab82fb007a15b466c87c2807b0d5c06685f900260994191860d0ee61ad44dc801f0ede1bb43b4890d0ece247c01e83a90c760a5c15e85ab0b9a1f0a01ec3ed03f603343d187ad007a1f2c1b686530c9e1b9400283e70f7e15842c0852881bf004c1328009002204743af40d580120044009875f04ca06c43a480cd0bf20c8c3068767123a05dc30383010606035427484ca81ab004c00480110ebe09940dc81a904f206ec00f87b7019a17e4191860d0ee6196c35a817707da127c3b187ad007a199c32f866d0d2a03341918aad026203544dc401f8026002400880cd0bf21d7c13283230c1a1dcc32d860702ee121426380fd003e09d4099401f802603342fc8265064618343b3891d04d6004c13280cd0bf20c8c3068767123a03f43038177090a1324263800900221d7c385801f1202037c24484f507da1dc439687ad081609e414d893103720ff2205c0cd064617e454d40df819a0c8c2fc85571535007e06685f900260024008875f064618343b3891d0ee6196c1f680fd0ee21cb42f3840b0606037c27a801f037204cc1fec09d0a39007e13c80cd0bf20c8c30687730cb61eb401e86670cbe09d40978133003e015a13ac0130012004408ec1b10f0d037e06685f9064618343b3891d0bce102c07e830304f21184009800900221d7c38587730cb60fb43b8872d091a155c10b811d04ea1c4c14d80df02610a6e066801f004226ea13ac7a3007a176c14d801f04e904760dc811c804f14e40138544833f177c181855b17a105de06685f9002605dc13283230c1a1da4486819f0f6e01340098009009200444a4849907fa1d8a0cfc081011602240cf896f002605dc13280cd0bf20c8c30687730cb60024008875f0a021e1e27487488efb037c5f3419f802605dc13280cd0bf20c8c3068769121a067a173c32301f606a45224177808e01240a682e7002200243be817701e51e1606685f9063e18343b986b50096011c0098009002226e41a981fb12ee1c823bec01300120044274874906a61c8427085a1084903360668013001200441a4834b0e421d243bcc5a109c610923b5caa717fe30aa066c79701160224040804b0092033456047358ec6000408c4731869a1e4a34fc605074e0aec3ad468f8c7618f43478abb09bb0cec19f82e109b91a3e00a82df09ba0cf2123c63104e615f4347869f048d0a96486856308f22d8422f820505491cae3358ae0890301a408986dd1352175a23ec47d0902053a393c37915e51c8e046876a80ff168403f471f839e01a4256814e8e3b193c38e8950827f175c09f89a8887b12dc21e471d800a2d8a36ec4ad15a10ade1d683a7056e1d6a36dc83913ad191622880850b0a056a2ddc2bd163232b42eb44ff86e62fb2213c05d19850fd63108956834703ec0d1812e87a30c8c2fc80dd0c1a1d9c3b987690ee21dec32d890d0e5a04d4097847916c22a2c28c8a7907ea027407d8023084e0f4436e86db0cce191427f836d0b751c3e191860c8dd70eb41d3837d134111fe16d821f08fe344a36ac10b05ba2c9468946818642277233bc57503cd031e03484a302262fec4de80c7029519ae07e80e3058e02bc37f8709123a1c2c35a865b04d60c0c56282f3026204bc2ed8279004202641f289308cc702bc16486210eb91936234810d0931192e1bf810b062518161d683a503ae1d6a2e4c4e9101213842c7c3530135106e20d8812891717f4385877b091515f63108bb68a03036c3d7415189ea0544246870f0cd5106e2d08b26879303841e443ef88b224dc20d412b81fa1c2c1f7812b1a16123223dc9e510cd112e279848c886b138421b44298afa266220dc0dd0f5d104605785730652182a1d0c4230b510d46317863504e6308a192c21f0b1d0c66577876885cf0124173430b83b2175c005429b82fe2c220d7c1af053616841a7824e853b13845cd429b8002193210ac2dd161906de2d08428835f06bc6a241598c76056431e41af80020d34274881e82b313b42d58ce0800b08142254001800219fc6434001864a00046358001035e0012029c221071e0c62002c3450002139c4ed800505ea014c0ac885901c631dc52287730ed21dc42d3865b121a1cb442d86731796) (q (ReplayFast.packedGroup 6 0xca44758a270ece1dcc3b4876f0d6a1bb43dc888d1176091c33388e4848f24345e585e301c62a2c22f89b90ef60ca40578573040607fc15280050b5e091c5af41a78652038c45d81a70e56236a0d3c63b0c7a142c2838089034e170437841a7858e0ca407180af0f7222341d481a102e220141a988230b4e23942b9860f0ee61da435a865b121a264c4dc897b152a04bc37e81ff01fa03e446d8647092a19840d3409991ce06044688121073202641bf826b0749026604c88ea84d70abc40282b10d3d06063f281810562208c04481c7098e0d2442c421d857a09ac1d2837b077d070609583aa830331f4402834b083a216204cc87105fa23a43f28329015e18343b4890d0ee6196c3b3877b123e038c10e812f0262068454580990302070442c837305b20e8c1888225045a084c2b68528838302bc3dc88bb06962dc40e0421d85fa23a419480af0c1a1da448687670ef6038c3dc80f513521b4442c834b16e20d245ae8805104605c415883a306ae04ac04a821c8da303d44ea45298b662c7c2af852911c91af613085cc8d3f0d4c41146758b6602bc18f857d160a25c2226c5c50727043c04542fd872623440578675089a000447587e50d3e0bf440280e513ca258c30a8a57115223942b288db0a560f9452e873918ae1bfa34fc34d0ceb0e4c46888710d3e23ac35e86d10cea258c47246758cea208a368c5a50b42303c37846bd872623443f286d1150222a44b186bc8da30e4c60846cf8cc61ccc43d469f91a2199c438869f0fca1af460a88a88d7b038c47283c708f21c1448c8be08d3f1a7c4f288a88d3f239433a882304a6265c52b88db08b20f1c23886ff0a56198a33aca5711b6116410189e50cea22a2333c5a70b3e208c37884e30ccd1a561a485a710450e4e1c985a10cdb208c274866786a62012316c06b0e7d18a61bc868e8c0b16841c943b9873225f41dc45d78e16247c5dd4253856e10740e381e083f30b7c12981f88b770aec566459781120e8a2abc4630be1148e16f82e10035132626c8b968013002437544c780121a7a240c009090104fe004813e856f002415b449580121b6a212c0090b750c2e004830a88430024314441f80121b3a20ec0090c09102e004841c880f0024368436b80120daa1fec009080d0efe00485d6877b00244d643b98012148a0c6c00903190c6e004892e8607002449042af80122322156c009118905c60048170853700245ed4285801222f213ac009055909ae00482ae84cb002445c41e1801222d20ddc009077105de00483be82eb002420f416f801226ba0acc0090841054600483bc826700243bb412d80121e82095c0091145049e004886a8247002442940df801220e206ac0091039034e0048a2e819b00243ef409380121d6a045c0090125022600489a080a321d4028880906f22bcc040c4e3172d014643a837906a62a84413404d850a044c581404b80822dda024c4f703021462023c0db17e9002e004801f0eb20e6421086270246002c023873480231284008401f8732007a023c5130725007e3a6834f00121d3400087630842093a009c3e50ae216cc09680f515d60c6a008c49509310026099801300220024023875f009603542c38719088615fc3a1808b01120204026801f0c4e16cc49d874b18ce021c4b7401f81aa04cc00980110012037c3ac81af0e9a011c3af85870e32012c221857f0e8614ac2b280cd0c06007c397812702de01243a580fd0d7a0f940ac8abd0432085c095835706f219e437384e910be311c3a4805103621ebc0a880d30e2505be009800900221cbc0b7813301aa161c0238081011602244b7875f0e32012c221857f010e1d0a0b7c0130012004409980d50b0e1c642bf87430102022c044896f078e011c06f81270eb206bc3a6875f0096110c2958565019a180c00f85ab013a217c167863b06ae29a463187330ab62faa06fc01300120044023875f009604cc06a85870e32110c2bf87430a56159406686030116022404080df095e12e43a5896f12760f941e384590ed61cba06fc61702650126099804d009212844a440478266004c0088009008e12fc3ac808101160224258896f09761c64253874b08b203343d6831d0cd616744b18742808f012c00980090022037c3a584e5008d04ce00f87c6824717cc00140df803e2a0c3e3404b80961f0a06ac01f0c2a1f1a023c013002200243b1801f0f8e011c02480d50f3e26d4660861b04ca1ea42bf81f70f7d0356009801100121d8c00f87c70002294c3c5409d86f218ea025c01f12361f1a00fc01f00260024008804b0e920d4c39085a109be1092025c4e7003d00f61e18174803f033418f801f00260044004803d0ec6012c06685f90c1a1dcc35a80e513720d4c04e401f80260044004803d0ec61d7c025816b003e03342fc860705ea0224040804700921d3447c81e10c1a1da43b8890d0e5a251427680d5120611ca06ac04d0092115c22c849d0f6d02760fd80d50e41012e0258013001200443a687490ef21cc2025c0090022004c3a4809d0f6e007c0bb84ad0f5203342fc831f0c1a1dcc35a89430eaa073c009800900221d7c02580470092051406889b903f608dc11e8297057a159456187c2813b007c004801100261d240e780cd0bf2011c024831f0c1a1dcc35a809d03f6240c4dc409d813a0356025804712ed) (ReplayFast.packedGroup 6 0x179e3a587190a9e1cba2ccc4d50a05156621f88d68a2f0d244be448d90220d2c3f742fd8c121d9c3bd82fd0c610136034804d148e0fac301812a88c30764222c1c901150e36232815087170d341a2885d104e0d3c404819709d2235400087e9023223d4222835f81d22f94091838b071a073457342f98d9219b217bc4bd15b50a960ed8cc882cb059419f429d88c203fc244428185560efa0cfc20f0549027e04f851882070a0427985f902060c8c07e860d0ece2474385877b053a12240cf848c853b179c17c8488820717e4081876713d9040e14e851708b20a041b3835f06ae13cc2fc870b123e1dec5ca859904fe03d417b82f905f618343b4890d0ab2040c2b48d0d0c6a27ec3d687e9115a202403481cf028a0e8c07685238a461a223d6c2470b461f9a2acc5dd0ab22f4231ac7d3109221743f982bd18f9145e14084f315ba15b43b3851709150a76140836706be0d5c27985f9063e18343b387710e5a0a74245856d0a2f0bec017429d89e60a74424885d057a2a4a14ec29d0a2e1f842adc7e90b3610d214ec86d09d20a744f087f48a2f091c2e488d485030c7c140448780d212dc0a742818bf20a0427985f9123a1c2c3bd89eb0c6a284c2ef82ff0ab6121a04fc09f0a2d16f60ed83aa878b16ac04a878d0fee002405889670b0a14ac2de85b90ff615141e28b308f5702241d245a9857a16a41d247a988b20f9428f42b787961bf2052c2b7056206045508093014a02a41368761046d1e961f686dc8f4716844f347a1815e2a6a3cfc59b07b51e6e2d481ca89b7137c26d46dd94be1852141c28304451a2604482bb02ba069a268c6dd02260c2c3ff40cf821603a459280cf0115055607680e90e5d001e31082cf000e19245da868909a20d2c0aa4797821e051208ac37d022a0c5a322c4df0ed90afe15f86448f2704ac1d2478f812a023a2a7c4f30a9d1e2e5018947167d1e162c3842d0c351de61c180df011207741d645a98256077400441cb874a0e9c0e58088855316a421184ea851706441454285850a0efc1c082a907491dde1918a2a8ed72c14317475f88a60262273c45309ce07023adc34910a90a2e145808a897712ec31e473580ce08ea398c86d069a0d3c05cc0b9103d1cae15b83a503ba024a026c11303b6053402680650256292a392c42f0c2d1c8e5ec80568e3b16845a444d789ae1fd2215c4a70c2d0476215811c87a310ac1e8470f88561c72293c42b0a4d0d4621583508dfb10ac484408f8856023a37cc42b1845176621585d88d4f10ac35346f588563092349c42b0d251bce2158b908de310ac4a846d188561e9220cc42b08311a7e21586f28cdb10ac37c46538856194a334c42b0cd119ae21586f48c9f10ac3274533885614ca333c42b141118fe21589308c27038c49446119572235a302cb27002e0064007800a8c07113c20645fd8f9e000440945bb874a0e9c15e82ab01a62d3431f457d8862185a1e8c1b107a1023e301808e8abb17fc308454f8bf6153a293c31d0cd505f60bf817c8437010c10d41838bfe060a280c31d0a01112e2fe844a8a4b0e3c39145138b0a199a287c1d70b7514362ff857c87eb17fc1fa430b810a0c2a261c5130985132e28984ca83bf144c0ef44eb8a2613aa22ac51308a91416289850e8a07144c28640998a4e02620ecc1d9013107760ee80988393072404c41cb8396026226fc4df0131076e0ed8098895312a404c44a5894a026225ec4bd0131139e292809888a7114c04c444f889e026225fc505013112ee281809883a3074404c44b389ce0262258c4b30131129e25f80988863129c04c442f896202620eac1d5013104b60468083025910b625d8098885718144638c15085e22cc30288c7015e22842158963117d10ae218842d085614ac2b583c7185510be21784e589ca0262217cbad0e4a247c3858605118e10bc21680af0c26128445b84870bc618542b2855c8c27184c2b2855d0a5615fc45f46058c0a1b4446146058c0a026434f8a290ee21cb45d6418d896e0632302c66d0a561bc440d83530c091bc62d388be8dd71b6c1c183a68db702241d646d18cda14ac2d188be8d3f0c9c434831f106e0abc0c087fd06962142336c42f086202bc36888bf0ad2157448f87410ece1e0434f88c30c160ca418f83270fba20dc43482bd084a232c317841d0cd91b462d188c30d3f02bc2b6855d123e1a563b38adc8cdb18844284667857a2aaa302c4e70ff9157621684310ab9175627488d88b830ca419387d48a530acc153808a887b0efc1108a491351102e08584c487a7018c68943858b0a31ea1b0c5f513450cf62fc870e85fb17542ee878e854b160451f426b83ae0d82123c2bd083906361e98069081610f4104820f07d605bc23180eb09050606657837314720e9c155818c813306043368098815b17bc1df81d706f60352051c21f148e0c6c1bd812b12b20efc05180ad159906b61df814c8303181404c415f86da16dc55a84aa823b04d409881ad1411031e06383e917f502660af82fd11d206044688099057a047441f82af100a32bc1a58858823b0ca407180af023a18320d3c093067904763b986b51372168c47282030709026617e88e9030223444738099107e091c0d3835701be0de442c8095058e0ca4057888d11761a5447285730c1e1d9c3b9891d0d6a0472123c83f11d2))) (q (q (ReplayFast.packedGroup 6 0xe606a899d077e10f401c803707fa043c04487b7047d035621e81ed0636256203dc37d18fd00e603d84b10072050406381590e96035415e8287003626cc3df40d5807201ec258899d077e08fc10989b10282031c3a5817502b21c6401685030f7203d41fe8635084a0dfc2e1864080f700e40a080c7133a0efc01681ad0d1a03d40448959047e1c643a582130f7100e606383eb028226741df84b709261a340b7808912b1004e016843d0aca08cc1148013090216142c083eb0072035425b8c4d00f6103421d81ef01de1154016843d03f607c41ab837306c20a52175c85d0696202216bc5f50b660bf214dc8f111da0d8c42d4295943e23c4476878b10b507c60eb83a283df12041f584b7081a076c227812b0f7503be1bf8317148e043c0ba803080f731342c0843d045208cc2b283c1083e0a6c20181ef040e07c403d837f148d01ee01684810bea10f40fd807b03ae0efc09582950b560cec4d288f111ba216c310865717a101ee24380ef00f6143c0e0423585ae20820f8c1db08f9035600984810b0a160446788d511a600b421e81fb10fa2ac201cc3eb007200dc10580d5119e2354469881f10f6264c3b48ab081ab12dc11a826b014711542064013887a08a4119802d0c0e035400980a303e2083c01b80330b120ff4212811311b2233c2a781db0b7a053c09584e7159907c621e802d045208cc303876303e2081c1048a3d0b12233c21288d90a9e16f409582af08a601ec28740a3805a0b740858a6f062e2ebc467835706e6236442a854f0c4216a419688d480270fa421e822904662fec0a080a3002608740ba872f06fe0c5c087803186fe18f41d5850303b5004e051814107d22fec06a802d0c0e10f4009874b040e082441082eb0b11004e313814107d22fec21e8229046600b418481db096208d434680ef006205d428883df0036004c34a43df83b616f43af812a8063076c21e8233005a181c10382090b1216f4095845300610c262a7802c814700b4303843d041e028a175c24705af0d2442b423583b612c40a740d5887a22940a0821d0e32083c06a421d887a082406a4141821603ac1fe40d5805a181c051c21d0b1100b601680d505ae050405189231149050621e8235044e050430c40a381aa028c08984af035b26a40d640a381aa0b5c01680a312c622aa051c0d505ae00b44538459087a14ac18483df0e3207b41038a4701460bac40c891b06fe297c42786cf11590f7e295845901aa0b5c01682dd0216192c4ea83fd1162213c07486630ff60e4e37f8d0c8613035416b802d114e10f41058819123622b443d873b055e196468687fa85af10f403484810b0e2a6421484c107d60f7a06ac02d115e0b5c0e780d501de121a06ac2d7087a035468f88ef0a5600b4457848111c2235c22c83091a2a07b41038513105223cc43d873307260dfc1b988f70cc6217a1c9c2d711ae0c245238d1486130b5c0e7843d01aa347c477802d115e1204470806907fa0bdc087808917da04ac1bf8309061a2adc47b893d11e50b5e405846b01aa00b4457843d05ae1d5c1f88037096e2dbc1c943f1887a035416b8757041620a41b9880b1a3e23bc01688af0902238403488d715be0ff41f88d0d11ee1c14212891910f623ca1fec9a9077e05121f8c02d115e120447088d708b22c2c07a83f109e63434601848887e3076c3d642d785b20dcc21e81ef0675035601688af00d2042c4d483bf028a03a4061880b069628e442f402d805a044c4e289a9044e26f442f83bf029a05142578d15154900b621e81fb05ae03d4085810f011200b409f80d511c22c2c1f28d1f11de14ac2b583fd11ae12c458c88f708961c344c9854681ab0b5c0168141027e043c044810b07da10f42538b1907e20354107820900361efc3a540d585ae043c016813f02820fc40448b1915b2129c25c80f5087a07ec06a80ad0fbe0ff61f28ac5192e2cf21f8c0890f6e0ff206ac02d087a07ec6a888dd078e14ac2b585490e76196453082af100500b630b802c815b23c449d88ec805b00b41f881d702560b5c09b80ad021610f40fd88e101aa291c1ca841f041e120c29088ee805b10f40168063046a04ac30c839501a9148659188d687e310f40a7803705ae043c044810b07da1f2c29087dd0eae0fc44ac47dd829e0abc21e803705ae042c49180f28a43053c16b810f01122c6454e843d006e034416b810b11c21d5c47b8207041213cc41488ef0e72235c07785208f97053c16b810f01121eb4186823f0b5210f401b82d702160fb430b83f18eae08242c442d793520efc113814d087a26a41df83f10f9623843ee84b111ae10f44d483bf044e051401b8395175e23dc068837310be16a447984f905ae23ba3eec7cb087a26a41df8227028a0fb4261846d087e03bc4f18d568f97089c3e584a6844f10f4113806302560c5a3e5c9a9077e051410e843d13520efc3ee87ca8fbf347446c47dd963208cc30a47cb93aa217c4de83ed087a00dc3e5834b0f8d1f2e0aa8d2901d231ca3e3c1bf10191c1e4b48707115d1f0e03484bd029910f621e80088f7f2f7c397402f89e600ba21ec28108791eee1d5868d01111ee61f285710bea175c69e47b7861a0e8a1c9c3bf04d60e4c0a447af80c607023d6c10f0b2d1b2646f88e3167e215a31ac3e917f618d2344c8d902aa3434406463581d6) (ReplayFast.packedGroup 6 0x217a05ac2b3041a08dc10989cb11e615bc00583e50bae1b9c37f8073028a0344570407381060c94159810b02761d5c038805b016a0f04148404d81060c9415980af001601340a780f501a201cc10682370482084c2b285810afe033c21f88d7115e0f942eb86ff15c1033e00587b9005d01ce026810b029e020c1928617018e1d0c3ab80731a66350a039c14f01a2013408582b3001611b40798073019e02d4227802e818f0acc06340cf964609dc0fd8a3a818f335403880b5089e03ba03dc1270c81013603181d90299002e03d800b0226004c057804d10920b6421984c516de0e1c1ab88790116031c031830b10da13440a2814d07d2034435c887700663572026c00b022626f4009832b06922954409804d10ca1d32005c345022626f400589db18d60134432884c80170d3c08980c708660e1c5b7808b00c61314057830b028a002c400867f1019002e08989bd009a03b4005815480f7004c437834d00f6004c437834510ae0b641c4882115ee0cd465c8798816704044ca887a814f31740598c8880f701ec40188e3002621bc09080a389d2046203dc013069e21ba01cc34f101a00e44718113137a1cbc2e28b6f14a100e61a683e5101a0c9c2fa860b0ee21bbc415834510c2221c397815500ba082c03a803b00f21c441e08421011614a41fb843b0ff100c616e810b0062344c01c8a50809b0b7451e84690442033a01cc2dd061e022c1c38312806317d4031810b00620c2c0a280e915f500c6205804d01d231aa017c5f5005e004c433803101d600e4458804d88161b54635403985ba03ac085896b0026219c3138345109e04241858163061e022a018c01310ce04840188119116100c600988670816245a017c01310ce181c018802f1162028c01c804d0e320b6c10f847f1a2608f40b482b30b122c3c2cf825a809b004c43389cf0026219c01c802f1162028c0268079854e1a6a026c03100f222940098867064e00e401788b1009a01ec07a810f114e092c045852909da18dc038830d04da0a343204079805e22c4051801310ce00e403c40a380ba018c38c82db1a2500e60fd80390e32082445583270a7101e601788b10026219c0188079043e1c640518d1305b2245a051c0f10c0e028c1ec803b0a7e01c46a240a38b1233544e74079805e22c40188607046e08f42c480790e320b6c5878d1302d20acc2ca825a80f300c4303823d0b1208dc07883d90076029c13484e900f100be0098867006222b401985f50c4e16cc33f88a5018e229c051871900ba03c41938a230ece1dbc37680d5061600bc09b820f041622ac32a8818826f2ecc11b402f84260884017844481ab05140a780f5096213cc24540a38026219c019832714461d9c3bd8b69109e221c4e7403180621afa026c013009a219a03dc01310ce044c026c4c5122d00e610589ce806f017457140338ae215b445685690b4622aa018c915002710f40098231044e04f43d74013887a00e403d80130902044c51e8a6f07d20ff40d68317137a17bc24e803709520dfc0ba8504802700e403d8089047e159401680130bea10f401981ad01ea042c0268137014600dc0ba874b0c121d9c3858d4100621cba051c137005a004c01981ad021600e403d8089047e15942fa843d029e073c051820f0e961d2430489751a19028e019814f039e04dc0168013009a06b408580f5007210f40fd80a30a2610942f3820b01aa200c1a98820814700cc135843d035a042c09b841f005a01341f5803900f6022411f86070146162209bc04d00660fac01c807b011208fc009846d087a0034104813f0b0a04dc13583e1014504de01c807b011208fc09f8585087a0824103802d0026013401981ad021603d42b2846d0bea07ec09b8adf074613fc1ab837f06c20a6c147860905ae1d9c46f870b1a8104fe01c807b0112087411f40d581aa153c0c440d591621fec6a08c031a190136019803900f6022411f802d0c0e10f406a8209009a162421283df09aa1442026c03900f6022421e803303b6053c0d6810b002611b406a8adf09fe081c11a802d002600e403d8089047e076c0a780d10aca17d43048769121a262c1e0804c81ab10f401981db029e00dc0d6810b07d600e403d8089002607ec20f874b01aa1d0c5918719081a113c0e040d5802610f401b810b007201ec044846d041a2b7c39084ff06922132019c03900f6022411f802d0c0e10f409f8033097a15442c44033827e00e406a803302160c5c1b9835707fa03a403d82dd175e022411f8565005a004c23685f50c120bac3b387690ef624343648a210d1104fe01c801308da00b4303813e81ab00e4009846d005a181c06a813f8a26130c2d440d5887a0824103813f007201ec044823f0aca00b42fa86070b1212f41d1835706fe0dcc14d83610c121d9c3bd86c9051e2d04510885c806704fc01c807b011208fc016801308da181c21e80d50382083c0198409098603be229858881ab1d2c09f803900f6022411f8565005a004c2fa843d0c121d9c385877b01aa03d456283e50e321604132821081ab1d2c18b835706fe0dcc397884d16822cfc2d4801a806700cc3fc403984420efc0044013802626741df80d5007203bc3b1810b07fa03a4400816f02820c5a0b7c373069621520a0c2ef087903be009899d087a00dc1fe810f0112022c11f830d1469)) (q (ReplayFast.packedGroup 6 0x203c2fc8819045e15dc4bf404d864600d60d8898c805315b44a94027929a034c41285c7074226142c58109020a1dbc37680d3005e15cc50c804d0ed2264c3b3870b123a00e440783210bf220543c88a6901e214e429581fb004e15141e083cb0052208447e8c5b0c9e0a740024029903200e4407802f0642034c082876701e204243b786ed1432247c48e85f9102a1e4424280290ac20f9c37086e505a2194c1ae82fe80530134069867f105616442ca8109068a20442e383990bfa084c5e78069069e1fbc014872101da00ec037812308aa0cfc3208173006904261a784b30fdd041601780390d02203a080c095054206f422481230a3503c648f891d11fe08641ad85e481df2ef41ae830081ab247416387a10956061c334864f0d3a191c00281ea81a70d3c3f784e30135033e07d818309ee062a063c0c709f9033618f85f9028a03d432e84fc8193073c01c880f005e01a40a684ad1042040c4158c090199031e1ab8596800f0c8c564827b141a03e4167877d0bf20d944dc81e50b72001a05ac57706321822041c5cd0106172a032c2d30209016e01c880f063e00ba018c459097a021403280311752053a01cc05b0071028e2e685cb04e6020e05086a680f71b5c188404d809a207a01cc0390bfa207c409804d89d2351201cc03905b2013440b838902d2145431d404d9026351409080a3105500e64ed8812805f00e4026802f101e016e1578181091900be414805b00720c7403d87ef077a0c0c604881106ae037c415808310422a0448d86151032209c2b2802e81070c0c60480df10560d5c02d80c9007101ee0b5807b1052016c041882112b6246c15440a786962042041c03901b6016c0d885010b9e19f41ab8729074a0ab449f882a80b720a402d8431104210bc40f8459085a206401c807b160e209203dc963105101ce412807189be230202dc6171051014e293859c809b06bc40940398f9e20a44b1882513ca2064491881f1236295c30b88271042129c019c3e508b2110c28f402f88861e2a00ac015009a0e941b9885f055e2a9200ac0150fd600e401788af052e0af415882ab057623cc41480330426087c1158225045a016c4778053119a1d5a02dc0af0dd221ec47b8733123e26cc2d58c8c80a728c41eb83eb081e28b422a84de806700bc457808906fa0ac441482bd11e60aec14b8115062e06740ca8c6d11ee1ba447785810066347c11e80610b3e1d5c58781a704b500be02682bd056220a4044802f11e60df457f88e100a623dc49d879a80a72ebc0ce8c6c809b00543f58039835e21da01bc6b30d62196448c86fa805b161413a836b011600b44c840338bda067c1ca402d88a231e200ac015105200b41a68876805f0b642474015802a00cc026875700ba082c03c802f08c200e44798037096e10fc1ea868b007601c40454039856a0e1201bc8d7006e002c24280150eae082c585803300ba01e4210880b034200b443b800311ee014c04a89f70426159c22c852b090a2c2c00188f70f8a226468680e500721bfc544885f123e13b438d8c8c80a7002c093808b021e064c18b807b1a1a084c2d5811a806f002c24280150eae00bc1f5805d11de07d40538c891396115425e402f805e169c477402f915e00b443b800311ee002c01782d9098a05a41c480f50426227c332402f8a7622bc02e820b00f200cc00a802d10ee000c47b800b005e02bc01b8297056a034c15988f300f6159c22185ab07ca14ac609403780ba082c03c80370b12014c62a808a80a701c412e404d805a21dc00188f708160b74019810b00a610840c2880a807311641648d0d01ca1bfc3818a89123e1d7439484f509de157c31188fb0b6a1bc2019c015005a21dc00188f700660b74085840b1a26217c0318d19068d00560168877000623dc16d83d3002900ce3ab805d041601e401c80331016345403a844d029e016c2028cd480731d5c02e802d10ee00e44fb8213115e002c1f28485161600b443b803919aa159402e802f009a235c261814d029e03d468a85d70726202a026c00b07ca12145858cd50aca017435d843f028a03d403985d70dcd00e602e820b00f2002c242808b021e1a34017814501e2130a019c02d10ee000c47b80331a260b642964033801612141f5805d005a21dc159807119aa029c56680c70876100c0da805b0ab226046864015802a0b6c10f89f71a2500c60458cf703b2180c0a683e308ed00be01781d103b20724045832500f2082c018810b1a8500c6045830f18d500be026802f000600c40a684a711ee049c53284bf0c7900c6085810f01160c9403c820b08561d5a017c04d005e0534346810b01160c9403c820b140230d2017c4bd09620c9c02680af001600cc017860f07ca1d9c3858083016a00c40678039158a049c68440cf80260b0c61940b582420462041c0af064e12f4019860f0ed224343b3891f001600bc1f284b10426087c06a404d815e002c0418325009a12c425e80b5064e00cc017860f07ca1d9c3b4891f121a033c10980d58ac2175c2f180f5028a03441a784731a662002067c02f064e020c19282b3024218dc11b81fb041a0464018876301561d0a05ac4a7097a22bc25888d701060c9400580b5018e23bc3ab810b1916051410980d104ed02d625e84a7115e000c47b84b111ae020c19280af016a03d42628d19154a) (ReplayFast.packedGroup 6 0x1164293847282df083400e416995ea172a0b1c5310489057e27a877482af13cc3bd891f0b6614ac510848b16ce034c05b81870c4219b43658370828f333c04f86688283099400e413f8c020f94385891f17a609fa09dc2b90039049e371864e822f191c379411386f22a8434740598dd60efc1c08ce2805f00bc40588070b8e045c093880d0c2e04ec02c895b05521684607892a80b3201c40586170276110c2e388030f52200402c83a10aaa1644089413b8e4a129c21888010f9a07dc4014127822e0b243108127027604f62be8802827714ac0578a770e7e264c348887b08b204de00e80591001049e2d9862707da171c3e3844312b6046e0438800822f30543fd40df8a560f1c1e585d880cf0ca418f87cd00261fc2017c807005e1fc418f8a270ee61ad43b3877b00ce203408b87cd123a0b3c3fb83490efa007415880591002046c0d083a906ae1e3c06f411b8ae60c7c2fc861303fe038c51387730d6a1e343fb877d0ede1bb432d811b152a04bc07c86470cc2320a08dc02710022634272411786920a1400e4067805e1fc41b38b3e805f004c3e68329144e1d9c48f877b0692007415884390f362034310802f163e16cc6228b6704262f441f184ed0472335c4018ca9040e1d22017c02f00cd02c62d3801c80cf15943cd8329020e28ac3b3877b0bf62dcc3b786ed0162019c47687bd0b662dc41a481158732020a033c607016216242b2879b0652041c51587670bf618843b786ed0ee21cb43bd891f03020e6429583490cc6007422b82b1022a202403388df09e627ac1ab8a9280cf0ac408d835706f60df409586331892019c27683250802045c00d411b85620e8c523821502e2006c1108960822b17ec29586ad16e616cc5b880828163041c2fd81810f3610e415e8009055e0e941ab837b025602c40ad85650b0615ec00a86090ece1da43bd899302121fcc40386210c660f143184109869634ea017c5a7005d041e21c8107055e2032083c43903022932069c4f1183502de13e814680ab320402a40a7802620d2047c5b307ce1b9450185cd01421104329836f0de901ce274807280b7016c2e8407390da0ef43ad407194ae28ca037ca6d15ca1faa02dc261137500e600a8844805f0d2400ec07300b60074274881f005e206401c880f0bf22504412822f0aee183c3b48993121a1b62013caf10ed2243407180b6803b01cc40c808f103e1fbc072834b102201c43e7802700de20940178039101e17e440a8791020e23045c9882b099a15e4221898d144625fc0d281b30ede0f0c376801c804f009c40981db098d01c6039881901ca00e4407802f00e201bc0268b9280e301cc40c802f0072203c2fc8071073a2092047c7ef00e620640138813005e0d2c40884e5011e029c3e7898d0342131a053c02f00e6206401c880f09ca0134047c4e1013501ce04788210072203c017831f014e207c0398103022a00bc04788210072203c039810300e215a441240738212046c069807282370424017808f1042029c40f8039101e0c7c08ac4b315961fba089c6390c760e0c28141099056029c40f802f011e208401c880f063e041c4a0882501a629cc1788538820f009c40987ef09d60d2c26a881106f218f2053c08f1042009c4098039101e00bc2728103105613a43f784e1069626143938810811f023c24f881f095a1f3c2528485004e204c01c880f005e20543c880a70fde0d2c40880c90c5220aa064c1b101c60b1c19185370ece1dcc3b487710ede0f44339891d019e1ad432d890d0e5a1bb43be81ff08f2339c0d5851d0c92150c224815f0c9d029e047849f103e12b43e78941104a00e440782c7005e0c8c2fc88150f22138c4c2858b0ad20b04071860f0c261da40ff890d16c2339c01f86fc811f00bc084881f090a023c3f780a70f9e032429585690072203c2fc83230c1e1da44c9854703f615141e683cb121a03740ff8473005e00e440785f90646183c3b9865b0ece247c06e83ed004e20543c882890bb2084c10c882712fa04742c28106819300e4407802f102a1e4441283d100e1029e04787ef014e009c4098095883a0a04263408f81921f3c047802f0212207c0718039101e0c7c1638027128220940b588150f220254415836706de28ac1aa87670ee61da436386c50d6a243434282f316c2055c5978004812b0d5c01c880f005e009c4098941104a042440f80e3063e17e4069863d0c76183c28585ab0ece1dcc044891f0cb60ea40d0812f05f62c72047c02f0212207c06487cf01c600e4407831f058e009c4098941104a05ac2fc88150f22023c0d081d502e2174c089826f1056034c1c0860f0c2618f43b98771040a07fc276865b0e5a199c63a8a94811f03243e78039101e00bc013881312822094084881f063e0b1c0b585f9102a1e44089882b01a6183c3098767040a2474047809501be125415583a88227038c18f82c70bf228ac3b387730ed22474361877b0d6a2434180877d05e600fc5b080f903fe001437e86c70c3a0d5431980070c6103260138813039e044c06487c2822704440138813039e1b6a084c4e908c600bc01c880f0bf21fbc08485ed063e0d2c40884e50bd60b8427088c101361c84412852f130e1f3c3b880db03622902084c4e1130a164c2ab410581122aaa069c569005d033e0d4836f019d01be29d802f0072)))) (q (q (ReplayFast.packedGroup 6 0x29a4399891f14ee04f209fc09b03d5046e4b188071236202408987850ff615d401787f3101a0de425d8725100604fc400411392c6246c404802f0fe6305404a81810236044c406411b87d2246c40487fb0886201c0df85b30da6046a10cc79f101a0d4c0404215858e0952108cca7047d014e22c8052841b1e243ca80130f39082e194891b0029007e00c801e840f137c59340d788ba035c23941f781360eb20fac505093907ce1e680de81c30f340708982822b031c449401f802e003c00f8758803b045400e4183830600720f8c25f074100b612f802c80f301e400e41ef8e3a00720f6c35f003907ae395801c83d31e8c00e40a5814a00720f2c25300390786294801c83b30c9400e41d59a0600720dbc1b700390746355801c832f065c00e41c999e200720e0c6370039059e12f8166837b2a8400e41b584be07ca0cac883003906260f0801c8293221c00e414395ee0072068ca0f00390326128801c818f168400e40bd84ce007203ac0750039026e158801c8133097c12c40818b4a007201ec20b0039001e1c580070fd200f404a887480a30d5c3c78092800f172446a803d071621d40c08843000e202404c88f3112a1f0402888f500fe137c2c7407f82060322031c2930b8500f61758007813600f43f4809911e60ca403188f514561dcc35a800710ba060442182c70b92235407182f300fe007410188ed09c6167c5cb407f8b420202003c03d0fd20264479832900c623d451587730d6a1d9c3bd86c3123a22543e082af108614341fa807f06920bc400e8007170901fe1948a2b0ee61ad454380e309d22352031c03d0fd213a446a800110ea0ef40a483b8807b0264479803d071621d40098843063e0b1c25980af01a2016447a81030c1a237c3b38773123a1ad417981fb017a0d5c2558213018e08dc0318143012621741a4855d003a17bc233807e818f0e2c43a808912fa0ddc0a440bd807a0e2c43a81cf01da340c1d1801d0692148c42e407781ea0444063403d89660e2c43a805911ea026447980131086073c08188df007a097c05e83a301120aec15581110b8a01dc0ae81498692217205ec09911e6004c4218357019a0d24031809310b900f604c88f3071621d400988430bf2052418f80590c1a1dc437787670ef61b0c48e88f50206237c38f88ad0946235416381cf024205ac44a87c1003a340c1ab80cd09fa12ac328804f00c6024c42e86210a1a2dcc1fa827b017a0ccc0f4858d16760924350803d083105261c58875039e09ac0a4814f00ba0264479838b10ea004c421831f01ea073c057860d0ece247427e83571a060e8c03b81950111026e1c588748133026443a8607031206bc3f486151246279452b89630aca235445688df027e23b204cc6070732072404d87e903820264404409b8392181c04d81d111da06f40da41d1833a026e4048607077a217c2718349013507262e4871683831fa41cc8607077a31f428b885e813321d404c88f3038207440ce8d0d11da237c53084af0391074637f870b14ae237c2798a5711be279413f88ac8393274c45641c180b223d204cc8f3094e02644b288ec8133129c30d856503b603944f288ad078e295c46f8a5d0e720f9438284ed0d320a4404c41bd8e121ad4000887501b60d4c1a5801d10be16842648a391086325454381fb014906762d3819c836b32c468688ad1502237a0d6c31f0a7106363168b1e8317238c001809510dd05ce126801c82db13cc0b94169846e08e4034858882a709ec13e84aa828f16040c640bb84da007204fc00b105d009622d84f10c3e105c2f9818b0c1216dc3b387690ee21dec269890d0e5a01240a38b6108e22ee404f85190c9e1b7c343802502da02ec32482d502a5058e35e8082829b18745d840c1829a03040a7408f8a561d9c3b7891f0ef61bb462288ff011d04562d08434816b1abc3ea40b380121fac48d80b50fda04541c780b3169a18e2059c0b50fda04541c8819300121fac48d87e912c61f9c2cc87ed08721f5430a85870fb6141c0c980b313a2007208ac0090fd6246c05a87ed0c2e18ec31e8b4d010a0234292849114c902d600487eb12361fa40c986170c2a258c2c387e70b661f6c221893b0fc6128404387e0801327cc3ea81810fa6064c00487e9015e1e243eb856d15ba1d9c3b789430ef61bb40838b7116e616cc06981150ada058c0b4407b88be1bf2004c5a30fce27cc3ea807b0fc2064c057860703020af43e9800908720e940d087ed06ae04ac31082bf0152257c3ed84cb09da13cc05a83e90fc607ec56a849a80f701ec2cf843482b715b42798621092d01ee4f987d503021f4c05781930fce06b43f68621036a1f6c0de812b0ad20704110807b0fd20af42c283ab02b6068421d83590a390706310812b148e0c4416e8759038201ec3f441c1857a161466b41bd93e61f540d681b50fb60afc3f481810fa61fb431081930fce01ee2d98573015e1824196818b0ece0d5c279891f00f61f8c2f7849f160106d62ad80af035a1fb40c987e70aee18243b786ed189506b64f984390fa906ae3bc81ca832712cc0c987cd0b4206761a9801c827f14ac534813f0e65064e26f843683171dac30441838b02083463d416586ee05920bec77b123a13dc1b78bbd030605f40c5418991ea000c0f341858032003c00b83ba82e7252c686417181c6) (q (ReplayFast.packedGroup 6 0x1462066c5b30ace17ec101887b031a2d1c2f489e90e66010c14c829f08821c2c48f877b188a0b9427d869f15ea1bd43708187142a0f9a051c52b0bf6028c3bf8781121a264c06684590d2e32ac1748472819b295c4f28a69114d028e2d98bd10146295c3da40a38c0e000c2d985fb0c5e13dc3188bd10146159c29585fb0e661cdc48f8755188a02dc6258a0307ce112409340a38b66159c2958a6910f632ac1fc8545040a07fc0668751014503362b3852b0bf6247c62280df07ce1d7462986e08197076c0fb40ad8c2e12bc25384c11236258c45580ad11b9032627985b31a1a05b40d986ff0e0606943bd872917a228845bf836d0df102764458341067e066c065404d8002181c001891b000e248c4368a5713ca233c452893b094e076c4b288d314ee1cfc4c9804d03ed016e48d8006809b246c46a896510f6234a000c0c900020c743f6804d00b62362026c0c900020c743f6804d11ee246c47a861508561b744b18a570aca110c47888e30a560f1c6374001809a23dc64e8001026d016e026892311ed000602688f700021fb421580010fda013447b805b0d72013430b88f680b7013447b891b11ea279452b88b111c6110c02d8199005d016e02688f7123623d41ed859f0f5223c2000c04d11ee032416380e3000200bc3d288b107b6031c2cf88f1078e080c01b82f280030004478804d12c623da000c00110f2038c02d86b11232013447b8a690db9016e0648353150e0d2c0fd80a510c1015e0d18153023a320431f404d80b6032418f82c7019a1fb410c88f50ae602bc02b86130406013406384da80b723c402680b106a62c4202bc09d009b086447a856d019a1fb40648219067a1dbc3768769121a1dcc35a8767123a23d418f82c70f92060c17982e7009a07f408f805b040211240a98692809b032406687ed043223d40c1833d0ee6196c44e87c9033a00bc28080c700420f444f388d880430c7c19e87730d6a0b1c179865b036204d4010804701f21dc439681ff0c8e0134330851d0892015a0cec0c9019a1fb410c88f5030622742ea819d05ce0c7c19e87730d6a0b1c179876f0dda196c3b3891d026302bc3be802703fe054c0dc86670c7e04c20dcc1b919022a520d7c1b9190204d20c1c0cd0fda038c09bc13711b1047e1a6811e819b033462f81bf10f105561a9802e819b03344788155030600ba0cec8f10307167c1ed4155819a067447840cd83d200bc06683dc800b0b1c057800501de193a068c31f015e261c3b48993121a15cc5e640cd83d200bc05780c9063e06bc00389870ee21bbc3b489930ece24742b9818311b2034445883c718621c0402780cc81a307a401780c9063e02bc0d78007130e1da44c98767123a14ec034889b019b073c064831f03aa0d5c25580cd042603440aa41e983062364064831f058e02bc0d78007130e1dcc35a897b0ed224343b3891f0ae622743e480e512fe26ec23981ff01bd06fe04a88610692026c63e834b005d06be3cf802f069e21e40ccc0951499060e236813793fa0e640f4811f86a601cc017411389d200ba064c0c902261fb443c800113fa2362089c8470026104a064c107108d027627288d8806312f4034868d0061019e0728b6080a312cc017c13700a21f340c18809023e00bc04a87f280a3060c4048137023e00bc3f981131016201c0338a270ee61ad4028877d058e06043f8405180a203240cc809c80a3044c4058183101204dc08f802f0fe6019c5138767123a1fdc1b987f1058e0142064c1831012047c40381131016019c513806b80d61da204ec183101204dc08f802f0fe60cfc064809d0aa906660c18809026e047c01787f303021fc40c18809023e201c089880b04ae13642a9415382a6173413882730955060e04e88010b36093a08fc09d023e2002033c067026f1fd41a6809d026d05ce04d818282c7188c3ec40fb8bba189415b8548813b027452a809d0fea044c405834d064e289c3b489930102202433f880d02c60e243f880b101f6201a0b1c163010a02743fa834d010219fc4068b4d0c75058e0b1809d0fea19fc40681230c7903ee07d8a1e82c702743fa834d0cfe20340918163011605cc26e4163813a1fd41a6867f101a14240cc833f019224aa07dc113101615a404e87f5064e289c3b3891f0ee61ad4163897b0ed2264c48687f70f1a0bc40ff80fb01be11ca09ec39b06ba00a435b411b91fe157c25585ad06ba1bc207dc5690df500c63b4890d0ece1c2c018808a813b02743f98349016203ea033c11300ce202a04ec1810fe20b1c089880b01f6168c404856d063e289c3b786ed0bea02c404a87cd013a1af430940fb8226202c2fa88070ad203ec404811b012a060403387cd042a184c1018080823703ec40487f30692020207dc8070226202c01787f3012a06043e687f10646289c3b489930236080c07d411b8226287c40540fb8fe606043f88113101602543e68323144e1d9c48f809d0ad214ac47f876f0dda24741cc878d0236203407d84fd06de058a07dc11310160c8c513876f0dda0e643c680fb0105046e3f983790b7502762d585b3013a2032089c1130fea046c0d789230f99046e4b1880702261fd408d81af0f9a200409e89e50ff504f648d88090886295c3d488028237044c3fa81af08561f32089c963100e044c08d87850ff6246c40487251002) (ReplayFast.packedGroup 6 0x246c05e81f1012a1f9c02d88910f7a123c1a9811f030201444208b2d063a162c2c8817111ba2a0445581330b66312c07180af0ea21d4c3bd890d0ac6034c22f8479079207f400241338236053a05ec0c7165a00ac0be80a5814a02f401e8132812b025442d8349012a216c1a5802a82fb0d2c42d417b89be05e60638b2c82ab069c0aa808a828305040b6815d03121e4a0b2c15d011504f60ee8c0682730aec087402b818e01f4596400d801a00ac1418426826f0c8c1f783d0824713840638604821f04f409b808a81330c9c559406d8ad20d8450f40638846023404c816480a711b408f401f857a246c46b83c701020d4c00f804d0c21007e040820300da2a1c1a4801e809b05641d6401f8b8e217c123804d003d00de087813903b10006000811f0836000427087308067122c33c40018066295c000896310e630544338677078e1f5461080e300a6080c01b8a8680a73054433896310e6079c02980331236021c20d80c70246018a043c4430b66021a029c57d006721bc60a88670002258c43980530faa00cc0f34001982a219c4b1887303ce20bc00087d5013e00ce019842a8003258c4398c1510ce079c0718001152221ba000cc1510ce258c43981e70002185c2d9843102ef110c04340019236185c000849102ee0c5c0a78221169905de30b8001092226f408e8111025a2124045817706920c1c16e81c10e99000648d8151000204b45a641779236185c1a48177025a05e4091841a82f32d340004177862612440a840638002018c0a840ed80fa106a074c0ed01d21d3202bc0db00ad05ae0b581de81e705ac079402f838600ba0b6c1c5005d05860bc802e80eb01d401740ed81da00ba0aec1d3005d056e0e6802e82b3073c01740e981d200ba0abc161005d05560ae802e82a7189c1cb40018c7200020a8c63d0001053e31d8000827b0e0c000413787020002096c38f0001049e1c880008247141c000411d8a16000208dc379000104662df800082230e2400041018bc6176207fc5ff02f903c62fd815a804f02bc01340ef8af21c02011c0230e45037e2fa898881ab17cc55740bb864e02ea068c4a30c99032e48d8a0a81770c7c04f401b8036001a053c8af123622b200fc7eb12361fa2001c003069e00bc1a680c709c6007a001c34d018e0d3c01784e30732029c1a68345069e00bc05d81ed0006065c6a4817702a217c205dc0c717e1029e3028000808712141f680690e0e31ec04481c706d1010602080430f421e5201dc03d0075016602c8000813b0d0c42f407d89c600ba03bc31f014d01b601b86b30d62196448c807d0a95013648d806c8037137c02680010036166c302401b9236282c00d85c70ad20fea039c3c707960f34368401b8b36246c00d8a0a80db082c536405f89ca191200dc2a50326006c19185a91935006e2e38b9d0102080c00d404d8356166c02f804d040d017e48d84df14150136193804d0102080c29c804d8b46166c26f8b2c803717d4638400587861bf2001c4b305c20b7c00181bb077617bc00287571236006c0268a8d0e32110c4b18a570e861ea43a5404d83761d8c69984b90905001617082df000605ac00287870ec5001617082df00060b643a7831f015e05640ba804d000a0004081860d0e961d9c48e860505c20b7c00183bb02ea0b643a785ef039e075403b837703e9001602682e105be000c16c874f0bde0b1418f80af0d9a0ebc1dd832b010202c402c801b0e861d34621857301a21d9c3b987690ee21dbc1e583c7123a247c35a890d0e5a1bb438c810101e2001406c82f316c2150408d813d060203d407f874b095a1262002c3af0d9a0344621876f0dda1dc4396876913261d9c48e83cd0ae60c7c057800516c603bc389821701a900160a98004809b0b7c00182e105b21d3c18f80af0c1a1d9c48e804d000201641a6874c809b0b8416f800305b21d3c18f8159077605d42f786270c0a040c0e7874b00ee1274282808d0239000e00184c7009a02ec08c84e3001e0b64417859f10e6017610181ac809b12cc076800309c6003c08c804d10ee037c00080af019602ec03982d90bda017402f819f0e3e0e8c0a288ef013a222c470829701ea080c121817b09e601b450a82630d461c5202ec04d000603b408c8877019602ec039846d00ba0e8c0a2814f01120444261411d813204b208cc34d0175032e0658092809b013400180ed09c6003c06fcaf30246032e19b873c817701d4076800302f60ce438881e1007a02ea001cd4908420734001800102462f52001c1cf05b20484313804d000613a42cf80c70b36046443980ad04ae21d2056c82f0cfe20ea001c00310ed01f62f1853d08e9013648d804d000d01ee26f841a809b181c03e885f00f602b40268001069212cc01780e50196181c0018a5710de13e423d407d80f60004303800300fa0336259815480fb137c0f2841a80f700042d980ad0ace14ac02686070006028c30e861f019a037c10281ff023a1cfc48f890d13261d441fc8545140617341e584490d3e1aa4151807d00f5047605680010c0e000c02680a30c42217c30e861f0bbe295c0c585fb0ace16cc172852b0d5a037c0ff820509e630041e586fd08be1bfc385829d02ad037e2d985670a5617ec65583050e661cec39b891f0ef61cb43aa86ad05ca16c45018af50892110427b86f502fe))) (q (q (ReplayFast.packedGroup 6 0x132027c0210be6001430f845b07fe1d72026c00503fe008432386fd0b5e05345af85cb01421bca01cc021000a15cc5118769121a1dcc35a87670ef6247c27286f710c61cc42f98029105e027c52e898b10ce0f34034800b00f207ec1798039163d012e00284e50e62008437b88630f3a02d42e0801b01aa1da43b986b50ae61d9c48680dd19d207fc4c986fb123e07cc5e540398bc20b2c1668b3504f2086a01bc5db01ee053437e40318052008430e862105f1009e01b8006803f009c02d801f00421bdc000802903ee06840188091182a2292018c0210dee000401481bd03ee06442d98005006205ac02581770071012e0c0846a807300a40fb80a9010a06f40c8809b004208440a98587014a0c52018c02903ee06f41ab80050ace14ac010809b0062057442f828b167e1dfc4c981610391009e46b8021000a00dc00385b302ee008401b80070b6600a437b8001003e1fac01c88d70f8a226404d8005009603740d88567063a0b1c05582c103fe009a025c0210b661fac00a80390f8a2264002806f01c60b1c05581ff009600c442f4027804e2d0c23c81f30e8e247c32d86c10ea2015a013c5670a561bfc3848705123e196c37688ff004d012e01085b3000a159c29585ff0c4214343bf8783121a1a4435280bc806f00a4040401f806e008400f88d700e2016a00fc037000a008400f808700b5007e0028037078e15ac29580210dee0004014809b07da00e400f80070b1201340728a6102521c1402789191265007e01086f70002007c0024037806e235c4f288a4806f00a401086f7000200dc002804b115e028c0f2839e8097279401086f70002014c01480e5013600dc2e3800511321f1401c80c9009607ec10281ff02d2084c58f873f0e8a1d04486872d0f022a2c06b84cf022e2cd2025c0210dee00040148037009602bc002852b004216cc65583050e661cdc48f877b0eaa311417286ad0b62034c50183e7088211240354053800200a4026404b8052014c01bc05b000e029c00a813b0b0a01a4025402b865200aa014c0cd00520084002892500ba001410180af004200a42f485b30a5632ac374844908821ccc14c870b123e1dec62286ad05ca034c37a806b07ce13cc5e8803706a101ae37086e50d3e194c30e84f716cd017601480538ace0012018c3ad074a0574049402980520014101806c80530d4c0298006804f04bc0d7866680430084035802709c2041c0de811b0129008602e80cb019e00c40358027000a03843f088850f62041c41d802100510386013810700d60014057860700de15a43078769121a2eac2958767123e1ab45f7856312fe11cc0ff81f30051033e035802700ba06f408d846a819701ac01381f7037a075c087404d8136013205fc07d0ed902ae2b3852b150e1acc3588a9f0cb2246401f8b6116c60384338866a811705b40b2407f802620ea03ac607065202cc037406b86a60176013805d05760224087816d074d01761d683a502ba043a029c07d019500b61a9802c809700ec1d2402d82b20e9c09c804c804f00b41a9802680772814108402d809600b401d8027000a1f5410183290a7100b60138053000a009c01d807f009600b443a807b00d61822016c731000a009c01d82030096181c018805d105e027c242802d10ce130c591402d8076009c034807501d20fac045814f023200bc3cb802c8117009c093812d005901d610f82db1932101a025c00100770d3401340378bbe057a011c0230a89009e001802700530204003402181b60082013c027022a1cc2013c005006200dc00088630652104407187730ed21dc432d890d0e5a00ec0138d0d008e11e43398ce7177a0f340ff804a804f1e744318001007620bc07184110ed2243401f89930ece247c19480af0ae601d401488490592184c01381ff02022f2a01dc4110ede1bb43b9865b0d6a1d9c48e80e3065215cc16389bb05ce04c201bc001000a15cc3ea807f0c121da448680cf105e027c22c8d0d01da219c0348029109200ec01b4075879a08144db403b85da2b8201bc037000a000403f85730c121da43b387730d6a00ea01bc0e9006e26f201dc2c9000a25ec000807f0a561a440b18993121a218c3ce832f0662022c05581e303fe19bc4e082130782322c3a680750075022e06c80bf05e603d40fd814500f200be0ad802f011502ae31280aa81db0f1c53540cf800215cc3ea807f0c121da44868767123e218c3ce80ed01ca11cc23c80cf137502ae37e80fb05e200fa02ac573078e02ac20a80ef03fe190c32f8054805300a426b40cf83fe07ca05ec1f308f1025606382e280f7025400240318062072c018813d021d00c6001807a80171184018800a812b15cc003407b819a01ea03fc0010bee17e404f402b879e184a000c00110ed00a60888142800b00140018872800b0014420818110b604241a48140800b00ac04a87e7023a02f400288910f7a01fc014402b91a6047c27081788053047400280bd012a1f9c29b87730ece0ca4067876f0dda1da448686b501c62d84543802b04c2054444887bd0051047604a87e7017a001444887bd023a0d4c1a580c710b62cb40c084e1108204dc469411d82e20474420818102820d2442d417191a6047c3b2411d823a00aa0a8c07d07f504761a4885b023602543f3817111ba054408e87aa817b03340bd400591de) (ReplayFast.packedGroup 6 0xa5c56e876f0dda173200bc023001f00d40078015803e0d4c00f81130062005c03a807d017e006421b8a29069200dc55485ab0265003e00e8015003a02cc003802f0b6615b40928a23001e047c01bc76f0dda15b401b401d80de001c01e802f003e002e00e800b091d00f6017801f007a1f4433a87d30016005c21b403d803e15b4511876f0dda16cc08f80378d7a19ca004c56d0d7a26ea003c009000d0006002806905ee000401b403986a6009a014c069000a23844b480c1004a010a008c0050209003e002809b005208e43d982210256022c0ca400b82ce002c008800f02e9002e0ab816708460014005806302ea0224030823b044606d41ba400b82ae108c002800b03f20b7c0aa82bb0e6a06d41a04037818203ca01ac0cd003d00ce00f83530063005c5f4402f86a6007a015c01709ad003608f801e80030034000402982de0002013c1730001009668f80008047051c000402192c6000200fc0b100010076516800080332e6400040178b3e0002008c2090001003e1078000801714d400040098b460002002c58100030014000801f0012001400a805b00420004014861709c2031c4ad8019001e005c25a8bdf0f3100260028001003e009400489230052016c27080c7003210dc0078185002e002c1c680110e95002e0108001001613cc28080fd006500260028029036d0016001800910c6001400e80130fad0076001800910c600141db83b5004214dc3b386630302212a002c0030012218c1d980210be60014418801d0fae0c7c2b4860b0ece247c3418c45048e225200ec009004220c41d9800500521ddc3b3891f0102311444a400980120074011873100fe002401187b1000200842f9800502060c7c2b4860b0ede1bb40158026804700bc01180130039008e011802f8052048c010402380460c7c012c02913e9008e00e8001004217cc00286070052008c306809b01021d9c003891f163e311410983e302d207ec0e880df01d611941e08b7501a2063a011c001004217cc0028029020615a430587670ede24743768041010200ac003401d8016002400e87310fc22fbc1a588550046060441d40238002002c0d880210a6e1dc439683f306521dcc32d80470ede1bb435a87670ef600243d885f3000a0b1c4dc80f917ce0094013401d8052008400e812300160604084401d804600a400e402b9896023a011cae50052002c01080010a6e1dcc040807b0362036c32d81350ede1bb43b8872d0ed2264c0028009000e23ec01581af0a56008a015c001006a002a012c57311f6013200dc181109d002e0898009005202e2004c027000a008400585f30ae618243b4890d001211b4090862b0042002c2f980050ae618243b3891f00360114622401b8002002c0028573004200242f986090ede1bb43b48993121a1dcc32d832901c600fc0dc802b0df607fc102854100360014010800b0be600042b986090ed2243401f802500121dcc32d87670ef606a401b401b800a0004014800b004217cc2b98609004a1dbc3768767123e11b437b8c4f010616c42e640098042002c2f98005000215cc30487710e5a00242678769121a2eac06b89930ece1dec48f846d0dee019c072803f08e62a2c2f18049005e0bd4106801a805f002c00285730012000401085f30c121d9c3bd87710e5a1da448680e51516012423985e3007e019c2678bab01ae264c48f891d08da1bdc01c801b989e1c3c05b86308013006c17a8021001617cc00280010ae618243b4890d0ece1c2c23686f70052002405a809f01da350443380f500d200bc0788848805f052418780e9005e0512004c01b00160024009801b8042002c2f98005000215cc304876f0dda1dc43778769121a1dcc35a8767123a11b437b80390036218c056809902060b1c4bd8055011d006e010846d0dee002c2f980050ae618243b3891d007200a43bd801b0c422e3401e804f0062012a027c02108da1bdc00585f3000a15cc3048767123a00e400d8621171a00f401487730d6a1dec4dc804b8fa205640ca8357167d00f6000800b000a15cc01080250c4217cc304876913261d9c06c82f116c611bc039854c8037008423686f7001617cc00285730c121d9c48e80390052006c01e8bfd00630014102800b004217cc2b986090ed224345b0803f16f61dbc37687670ef611b437b804d006210542a08064807b001400580210be615cc3048769121a2d8401f8b7b132611b437b802916c60be200dc02108da1bdc00585f3000a15cc3048767123a00e4178801a8073083418f80408037000400580210be600142b986090ed2264c1d8802516c611b437b80290a9a0f2c17c400b800211b400f400180a2006c01084e50dee002c0008029027d006e235800b80a200a400580c700bd002e00d800b00721e6c01484df03dd00e600280390326037401080d50ed2243423c83cd0ae6264c33d8b6116f600f43b9865b16ae001401080d50ed22434673876f0dda1d9c3bd85730be60134339403d8652064a01cc00b005200141a581e5012d002e00d80210072012c27287310be6001437b8029013202ec0728ab10ed2243452e886700d2002c046807903b200f41a5874d1092042c18740398096008427286f70f3a218c39885f3000a039400d857314461d9c3b987690ede1dec35a890d13261bb401c82c713722f9c33d804f08be)) (q (ReplayFast.packedGroup 3 0x1dc43b7872d0dda001400f8c4b002617ec2d9877b01a615b448f82e500021e9c03b883506a6002406c80e700fa03fc223858b0016110457a853311fd002e2b68a02800b00340038add0ede1bb4000801f000a312c0008349003500162d98add0ede1bb462587db106a038c0044001982a003c009800f000a076c25e84e500020142002c00f0026001400f802d001d001600e8019000e211400b88d711321f1400288e10192002a002c00f00d2001424284ad008600a40128159077e071c08682ab0022052c1a5803b0ec2030c062809c803b009c0074019801e004c00780590072056400385b30ada00140348a070422) (ReplayFast.packedGroup 1 0x6007c1a9802b004200d4000801f005a0054000c033001a001c56e87670ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h51 h58 h64 h84 h92 h122 h123 h125 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have u115 := (R u51 Z2594 51)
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
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z881 26),Z1852,(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨(R u71 Z319 71),Z4083,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),(R u110 Z2161 110),Z3437⟩,⟨Z512,Z1364,Z2411,Z3708⟩,⟨(R u7 Z714 7),Z1588,(R u84 Z2689 84),Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z948 84),(R u101 Z1899 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1202,Z2252,Z3524⟩,⟨Z546,Z1401,Z2468,Z3756⟩,⟨Z758,(R Z1631 u64 64),(R u126 (R u118 Z2788 118) 126),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1022 84) u92 92),Z2025,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4121,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1228,Z2269,Z3579⟩,⟨Z581,(R (R Z1498 u94 94) u125 125),Z2551,Z3787⟩,⟨Z782,Z1712,Z2847,Z3931⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4064,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u30 Z1087 30),(R u57 Z2080 57),Z3352⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,(R u121 Z1280 121),(R u126 (R u110 Z2361 110) 126),Z3644⟩,⟨Z635,Z1562,(R u51 Z2618 51),Z3837⟩,⟨Z808,(R Z1763 u102 102),(R u57 Z2925 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z894 84),Z1861,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R Z2193 u44 44),Z3445⟩,⟨Z520,Z1379,Z2424,Z3715⟩,⟨(R u7 Z723 7),Z1592,(R Z2694 u115 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1000 84),Z1958,Z3225⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2256,Z3546⟩,⟨Z560,(R u26 Z1410 26),Z2488,Z3760⟩,⟨Z765,(R (R Z1656 u94 94) u128 128),(R u118 (R Z2802 u102 102) 118),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4050,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),Z2031,Z3321⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2274,Z3604⟩,⟨(R Z595 u92 92),(R u30 (R u26 Z1505 26) 30),(R Z2565 u58 58),Z3801⟩,⟨Z791,Z1727,Z2869,Z3937⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4068,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u118 Z1118 118),(R u121 Z2106 121),Z3384⟩,⟨⟨Z467,Z4150,Z467,Z467⟩,(R u26 Z1296 26),(R u126 (R u110 Z2374 110) 126),Z3653⟩,⟨(R Z647 u69 69),Z1568,(R u51 Z2649 51),Z3859⟩,⟨(R u1 Z823 1),(R Z1814 u115 115),(R (R u57 Z2929 57) u58 58),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z915 u90 90),Z1868,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2203,Z3467⟩,⟨Z526,(R (R Z1389 u92 92) u123 123),Z2434,Z3721⟩,⟨(R u71 Z739 71),Z1598,(R u118 (R u101 Z2729 101) 118),Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1008 84),(R u37 (R u7 Z1974 7) 37),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4113,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1219 84),Z2261,Z3568⟩,⟨(R Z570 u44 44),(R u30 Z1457 30),(R u57 (R u51 Z2499 51) 57),Z3764⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2810,Z3921⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,Z1058,Z2056,Z3327⟩,⟨⟨Z440,Z4133,Z440,Z440⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3615⟩,⟨Z602,(R u30 Z1514 30),(R u118 Z2580 118),Z3826⟩,⟨Z797,Z1735,(R (R Z2885 u54 54) u64 64),Z3943⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,(R u7 Z1135 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3390⟩,⟨⟨Z481,Z4157,Z481,Z481⟩,(R u30 (R u26 Z1305 26) 30),Z2385,Z3661⟩,⟨(R Z674 u46 46),Z1574,(R u51 Z2655 51),Z3863⟩,⟨(R u65 Z845 65),Z1822,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u51 Z935 51),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z339 7),Z4097,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1186,(R Z2220 u123 123),Z3479⟩,⟨Z538,(R Z1393 u123 123),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3750⟩,⟨(R u71 Z746 71),Z1606,(R u101 Z2745 101),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1223,Z2265,Z3574⟩,⟨Z574,Z1490,(R Z2537 u115 115),Z3780⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u51 Z2817 51),Z3925⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z3337⟩,⟨⟨(R u26 Z450 26),Z4139,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u121 Z1274 121),(R u110 (R u101 Z2311 101) 110),Z3619⟩,⟨(R Z625 u5 5),Z1557,(R u51 Z2606 51),Z3830⟩,⟨Z802,Z1758,(R u57 Z2921 57),Z3947⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4078,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u7 Z1146 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3432⟩,⟨Z496,Z1353,Z2394,Z3670⟩,⟨(R u110 Z693 110),Z1583,Z2664,Z3875⟩,⟨Z859,(R Z1840 u44 44),(R u57 Z3003 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3972,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z882 26),Z1856,(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),(R Z2167 u122 122),Z3439⟩,⟨Z514,Z1365,Z2414,Z3710⟩,⟨(R u7 Z716 7),Z1589,(R u84 Z2691 84),Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z969 u115 115),(R u101 Z1901 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1203 u20 20),Z2253,Z3534⟩,⟨Z547,Z1404,(R u110 Z2474 110),Z3757⟩,⟨Z759,(R (R Z1653 u92 92) u94 94),(R u126 (R u118 Z2790 118) 126),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,Z2028,Z3317⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1232,Z2270,Z3589⟩,⟨Z587,(R Z1499 u125 125),Z2557,Z3789⟩,⟨Z785,Z1723,(R Z2855 u115 115),Z3932⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4065,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1099 u54 54),(R u121 Z2093 121),Z3353⟩,⟨⟨(R u26 Z456 26),Z4146,(R u26 Z456 26),(R u26 Z456 26)⟩,(R Z1282 u90 90),(R u126 (R u110 Z2365 110) 126),Z3645⟩,⟨Z637,Z1563,(R u51 Z2619 51),Z3839⟩,⟨Z811,Z1765,(R u57 Z2926 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z902 84),Z1864,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R Z2194 u44 44),Z3446⟩,⟨Z522,Z1381,Z2427,Z3716⟩,⟨Z728,Z1594,Z2700,Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1962 7) 37),Z3226⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),Z2257,Z3550⟩,⟨Z563,Z1447,(R u57 (R u51 Z2490 51) 57),Z3761⟩,⟨Z768,(R (R Z1657 u92 92) u128 128),Z2806,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4051,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1047 u5 5),Z2033,Z3322⟩,⟨⟨(R u65 Z427 65),Z4130,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2275,Z3612⟩,⟨(R Z596 u92 92),(R u30 (R u26 Z1506 26) 30),(R (R Z2566 u54 54) u58 58),Z3803⟩,⟨Z794,Z1729,(R (R Z2880 u54 54) u64 64),Z3938⟩⟩,⟨⟨⟨Z189,Z4069,Z189,Z189⟩,(R u118 Z1121 118),Z2112,Z3385⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,(R u30 (R u26 Z1299 26) 30),(R u110 (R Z2377 u102 102) 110),Z3654⟩,⟨Z652,Z1569,(R u51 Z2650 51),Z3860⟩,⟨Z833,(R Z1817 u115 115),(R u121 Z2942 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1869,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),Z2214,Z3469⟩,⟨Z529,(R (R Z1390 u92 92) u123 123),Z2435,Z3722⟩,⟨(R u71 Z740 71),Z1603,(R u118 (R u101 Z2732 101) 118),Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1009 84),(R u101 (R u71 Z1988 71) 101),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1220 84),Z2262,Z3569⟩,⟨(R Z571 u44 44),Z1473,(R u57 (R u51 Z2503 51) 57),Z3775⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R u51 Z2811 51),Z3922⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z1060,Z2057,Z3328⟩,⟨⟨Z441,Z4134,Z441,Z441⟩,(R u57 Z1251 57),(R Z2299 u46 46),Z3616⟩,⟨(R Z620 u5 5),(R u30 (R u26 Z1517 26) 30),(R Z2591 u122 122),Z3827⟩,⟨Z798,Z1752,(R Z2910 u128 128),Z3944⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,(R u7 Z1137 7),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3401⟩,⟨⟨(R Z491 u90 90),Z4162,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R u26 Z1312 26) u58 58),Z2388,Z3663⟩,⟨Z680,Z1580,Z2658,Z3864⟩,⟨(R u65 Z849 65),Z1825,(R u57 Z3000 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z938 u20 20),(R u101 Z1895 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4098,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R Z2221 u123 123),Z3500⟩,⟨Z540,(R u26 Z1395 26),(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨(R u71 Z748 71),(R u30 Z1608 30),(R u126 (R u118 Z2781 118) 126),Z3908⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u84 Z1019 84),Z2011,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1225 84),Z2266,Z3575⟩,⟨Z576,(R (R Z1495 u94 94) u125 125),Z2541,Z3782⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z2821,Z3926⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4059,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1073 u69 69),(R u57 Z2070 57),Z3339⟩,⟨⟨(R u26 Z452 26),Z4140,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u121 Z1276 121),(R u101 Z2313 101),Z3620⟩,⟨Z626,Z1558,(R u51 Z2613 51),Z3831⟩,⟨Z803,(R Z1759 u102 102),(R u57 Z2922 57),Z3948⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4079,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u7 Z1148 7),(R u110 Z2144 110),Z3433⟩,⟨Z499,Z1358,Z2401,Z3689⟩,⟨(R Z699 u94 94),Z1584,(R u84 Z2686 84),Z3880⟩,⟨Z864,(R Z1842 u44 44),(R u57 (R u51 Z3010 51) 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3973,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u26 Z884 26),Z1858,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2170,Z3441⟩,⟨Z515,Z1366,Z2418,Z3712⟩,⟨(R u7 Z720 7),Z1590,(R u84 Z2692 84),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z997 84),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z362 71),Z4105,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1205 u20 20),Z2254,Z3540⟩,⟨Z552,(R u26 Z1406 26),Z2479,Z3758⟩,⟨Z762,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u126 (R u118 Z2794 118) 126),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4047,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z2029,Z3318⟩,⟨⟨(R u65 Z421 65),Z4125,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1235,Z2271,Z3598⟩,⟨(R Z593 u92 92),(R u30 (R u26 Z1501 26) 30),(R (R Z2562 u54 54) u58 58),Z3791⟩,⟨Z787,Z1724,(R Z2858 u115 115),Z3933⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,(R u118 Z1106 118),(R u121 Z2100 121),Z3359⟩,⟨⟨(R u26 Z459 26),Z4147,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u30 (R u26 Z1293 26) 30),(R u126 (R u110 Z2367 110) 126),Z3651⟩,⟨Z641,Z1565,Z2647,Z3854⟩,⟨(R u1 Z814 1),(R u51 Z1773 51),(R u57 Z2927 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z903 84),Z1866,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4089,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),(R Z2195 u44 44),Z3458⟩,⟨Z523,Z1384,Z2430,Z3718⟩,⟨(R u71 Z733 71),Z1595,(R u37 Z2716 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1971 7) 37),Z3231⟩,⟨⟨(R u71 Z367 71),Z4110,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1215 84),Z2258,Z3563⟩,⟨(R Z568 u44 44),(R u30 Z1450 30),(R u57 Z2493 57),Z3762⟩,⟨Z769,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u51 Z2807 51),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2034,Z3323⟩,⟨⟨(R u65 Z431 65),Z4131,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 (R u26 Z1245 26) 57),Z2276,Z3613⟩,⟨(R Z597 u92 92),(R u30 (R u26 Z1511 26) 30),(R (R Z2567 u54 54) u58 58),Z3805⟩,⟨Z795,Z1732,(R (R Z2881 u54 54) u64 64),Z3939⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,(R Z1123 u94 94),Z2117,Z3386⟩,⟨⟨Z477,Z4154,Z477,Z477⟩,(R u30 (R u26 Z1300 26) 30),Z2382,Z3656⟩,⟨Z653,Z1571,(R u51 Z2652 51),Z3861⟩,⟨(R u65 Z840 65),Z1818,(R u121 Z2943 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,Z1870,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1177,(R Z2217 u123 123),Z3472⟩,⟨Z531,(R (R Z1391 u92 92) u123 123),Z2444,Z3724⟩,⟨(R u71 Z742 71),Z1604,(R u118 (R u101 Z2736 101) 118),Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1012 84),(R u101 (R u71 Z1997 71) 101),(R Z3235 u64 64)⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,(R u84 Z1221 84),Z2263,Z3570⟩,⟨(R Z572 u44 44),Z1484,(R u121 Z2523 121),Z3776⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R u51 Z2813 51),Z3923⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4056,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1064,(R Z2061 u102 102),Z3331⟩,⟨⟨Z444,Z4136,Z444,Z444⟩,(R u57 Z1253 57),(R u110 (R u101 Z2304 101) 110),Z3617⟩,⟨(R Z621 u5 5),(R (R u30 Z1524 30) u62 62),(R u51 Z2600 51),Z3828⟩,⟨Z800,Z1753,(R u57 Z2919 57),Z3945⟩⟩,⟨⟨⟨Z290,Z4075,Z290,Z290⟩,(R u7 Z1139 7),(R (R Z2141 u44 44) u58 58),Z3424⟩,⟨⟨Z493,Z4164,Z493,Z493⟩,Z1341,Z2389,Z3665⟩,⟨(R u110 Z682 110),Z1581,Z2659,Z3866⟩,⟨(R u65 Z853 65),Z1831,(R u57 (R u51 Z3001 51) 57),Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u84 Z944 84),(R u101 Z1896 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z341 7),Z4101,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R Z2222 u123 123),Z3519⟩,⟨Z541,(R u26 Z1397 26),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3753⟩,⟨(R u71 Z749 71),(R u30 Z1609 30),(R u118 Z2783 118),Z3909⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R (R u84 Z1020 84) u92 92),Z2022,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1226 84),Z2267,Z3577⟩,⟨Z577,(R (R Z1496 u94 94) u125 125),Z2544,Z3784⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),(R u51 Z2824 51),Z3927⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4061,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z3341⟩,⟨⟨Z453,Z4141,Z453,Z453⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3632⟩,⟨Z628,Z1559,(R u51 Z2615 51),Z3833⟩,⟨Z804,(R Z1760 u102 102),(R u57 Z2923 57),Z3949⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4080,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1149 7),(R u110 Z2154 110),Z3434⟩,⟨Z503,Z1362,Z2404,Z3696⟩,⟨(R u7 Z710 7),Z1585,Z2687,Z3881⟩,⟨(R u26 Z869 26),(R Z1843 u44 44),(R u57 Z3011 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z891 84),Z1859,Z3052⟩,⟨⟨(R u71 Z322 71),Z4086,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R Z2191 u44 44),Z3443⟩,⟨Z519,Z1378,Z2420,Z3713⟩,⟨(R u7 Z722 7),Z1591,(R u84 Z2693 84),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z999 84),(R u37 Z1906 37),Z3211⟩,⟨⟨(R u71 Z363 71),Z4106,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1209 84),Z2255,Z3545⟩,⟨Z554,(R u26 Z1407 26),(R Z2486 u128 128),Z3759⟩,⟨Z764,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u126 (R u118 Z2797 118) 126),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1044 u5 5),Z2030,Z3319⟩,⟨⟨(R u65 Z422 65),Z4126,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2272,Z3601⟩,⟨Z594,(R u30 Z1503 30),(R (R Z2563 u54 54) u58 58),Z3792⟩,⟨Z790,Z1726,Z2859,Z3934⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4067,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u118 Z1109 118),(R u121 Z2102 121),Z3382⟩,⟨⟨(R u26 Z460 26),Z4149,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u30 (R u26 Z1294 26) 30),(R u126 (R u110 Z2371 110) 126),Z3652⟩,⟨Z644,Z1566,(R u51 Z2648 51),Z3858⟩,⟨(R u1 Z817 1),Z1787,(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z906 84),Z1867,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),Z2197,Z3463⟩,⟨Z525,(R Z1388 u92 92),Z2432,Z3719⟩,⟨(R u71 Z736 71),Z1597,(R Z2722 u54 54),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1973 7) 37),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4111,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2259,Z3564⟩,⟨(R Z569 u44 44),(R u30 Z1456 30),(R u57 Z2497 57),Z3763⟩,⟨Z770,Z1659,Z2808,Z3920⟩⟩,⟨⟨⟨Z141,Z4053,Z141,Z141⟩,Z1054,Z2055,Z3325⟩,⟨⟨Z436,Z4132,Z436,Z436⟩,(R u57 Z1248 57),(R u37 Z2290 37),Z3614⟩,⟨(R Z598 u92 92),(R u30 (R u26 Z1512 26) 30),Z2577,Z3823⟩,⟨Z796,Z1734,(R Z2884 u64 64),Z3941⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,Z1129,Z2126,Z3388⟩,⟨⟨Z479,Z4155,Z479,Z479⟩,(R u26 Z1302 26),Z2383,Z3658⟩,⟨(R u30 Z664 30),Z1572,(R u51 Z2653 51),Z3862⟩,⟨(R u65 Z843 65),Z1819,(R u121 Z2944 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u51 Z932 51),(R u37 Z1875 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4096,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R Z2219 u123 123),Z3477⟩,⟨Z535,(R (R Z1392 u92 92) u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3733⟩,⟨(R u71 Z745 71),Z1605,(R u101 Z2742 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R Z3236 u64 64)⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,Z1222,Z2264,Z3572⟩,⟨Z573,Z1485,(R u121 Z2532 121),Z3778⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2815,Z3924⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4057,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1067,Z2064,Z3333⟩,⟨⟨Z447,Z4137,Z447,Z447⟩,(R u57 Z1254 57),(R u110 (R u101 Z2307 101) 110),Z3618⟩,⟨(R Z623 u5 5),Z1553,(R u51 Z2604 51),Z3829⟩,⟨Z801,Z1754,(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4076,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u7 Z1143 7),(R (R Z2142 u46 46) u58 58),Z3427⟩,⟨⟨Z494,Z4166,Z494,Z494⟩,Z1347,Z2392,Z3668⟩,⟨(R u110 Z691 110),Z1582,Z2661,Z3868⟩,⟨(R u65 Z856 65),(R Z1839 u44 44),(R u57 Z3002 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z945 84),(R u101 Z1898 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2251,Z3521⟩,⟨Z545,(R u26 Z1398 26),(R u110 Z2462 110),Z3754⟩,⟨(R u71 Z751 71),Z1623,(R u126 (R u118 Z2784 118) 126),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1021 84) u92 92),Z2023,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z410,Z4120,Z410,Z410⟩,(R u84 Z1227 84),Z2268,Z3578⟩,⟨Z579,(R (R Z1497 u94 94) u125 125),Z2545,Z3786⟩,⟨Z779,(R u101 (R u65 Z1704 65) 101),Z2841,Z3928⟩⟩,⟨⟨⟨Z182,Z4062,Z182,Z182⟩,Z1076,(R u57 Z2076 57),Z3351⟩,⟨⟨(R u26 Z454 26),Z4143,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u121 Z1279 121),(R u126 (R u110 Z2358 110) 126),Z3633⟩,⟨Z631,Z1560,(R u51 Z2616 51),Z3835⟩,⟨Z806,(R Z1761 u102 102),(R u57 Z2924 57),Z3950⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1151,(R u110 Z2156 110),Z3436⟩,⟨Z509,Z1363,Z2408,Z3707⟩,⟨(R u7 Z713 7),Z1586,(R u84 Z2688 84),Z3882⟩,⟨(R u26 Z873 26),(R Z1844 u44 44),(R u57 Z3012 57),Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
