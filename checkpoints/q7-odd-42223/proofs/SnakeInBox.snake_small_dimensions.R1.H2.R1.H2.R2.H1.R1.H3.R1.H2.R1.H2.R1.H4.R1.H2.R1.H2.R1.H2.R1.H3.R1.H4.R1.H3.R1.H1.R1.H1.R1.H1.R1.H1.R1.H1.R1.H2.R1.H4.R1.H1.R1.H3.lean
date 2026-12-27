import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479771 : Store4 := (node (node (node (node (node (lf 1204357) (lf 35738289045536) (lf 3277083) (lf 1204357)) (node (lf 118208171548823) (lf 770135) (lf 125357748158536) (lf 118208171548823)) (node (lf 11476983971) (lf 1062977070778040484) (lf 11476983971) (lf 11476983971)) (node (lf 35737416605713) (lf 2023651) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13490004101) (lf 127008023060679) (lf 3219847) (lf 13490004101)) (node (lf 1286173) (lf 123709622493337) (lf 1286173) (lf 1286173)) (node (lf 15369281669) (lf 15638257893) (lf 15369281669) (lf 15369281669)) (node (lf 12550840499) (lf 8523833403) (lf 12550840499) (lf 12550840499))) (node (node (lf 5435957257) (lf 1925339) (lf 139649520484396) (lf 5435957257)) (node (lf 14966595743) (lf 140202833862875) (lf 14966595743) (lf 14966595743)) (node (lf 102815948431523) (lf 15906726117) (lf 102815948431523) (lf 102815948431523)) (node (lf 1482905) (lf 140754468946156) (lf 1482905) (lf 1482905))) (node (node (lf 117108257235091) (lf 14430150867) (lf 138550948364346) (lf 117108257235091)) (node (lf 53330676293649) (lf 1153045214564843680) (lf 53330676293649) (lf 53330676293649)) (node (lf 1062944631225090188) (lf 201219084509230) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 69823350956091) (lf 17249067261) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 10000343173) (lf 12953575601) (lf 3178801) (lf 10000343173)) (node (lf 17593863946260) (lf 9076798002144061571270) (lf 139652204838996) (lf 17593863946260)) (node (lf 55528894341157) (lf 1892455) (lf 55528894341157) (lf 55528894341157)) (node (lf 1450159) (lf 2056403) (lf 1450159) (lf 1450159))) (node (node (lf 95117487743109) (lf 1646665) (lf 109961363914776) (lf 95117487743109)) (node (lf 86321998758028) (lf 14967070875) (lf 86321998758028) (lf 86321998758028)) (node (lf 1368103) (lf 1908967) (lf 1368103) (lf 1368103)) (node (lf 12550824083) (lf 16980598971) (lf 12550824083) (lf 12550824083))) (node (node (lf 14026940553) (lf 13758931085) (lf 109963242962996) (lf 14026940553)) (node (lf 14966579351) (lf 140202699612375) (lf 14966579351) (lf 14966579351)) (node (lf 129204361715875) (lf 130307900350637) (lf 129204361715875) (lf 129204361715875)) (node (lf 549473243359494170) (lf 17181941996) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 117108525703317) (lf 14430134419) (lf 116561118134336) (lf 117108525703317)) (node (lf 123705863954585) (lf 15772459235) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228259887) (lf 16040911023) (lf 4228259887) (lf 4228259887)) (node (lf 4228341791) (lf 17249050849) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 13221798021) (lf 125907840344261) (lf 3277151) (lf 13221798021)) (node (lf 14563877001) (lf 9076798002144061472918) (lf 138553766936676) (lf 14563877001)) (node (lf 99517413499043) (lf 9076870068535266394278) (lf 99517413499043) (lf 99517413499043)) (node (lf 11879686289) (lf 1728691) (lf 11879686289) (lf 11879686289))) (node (node (lf 112711552966797) (lf 119311039013063) (lf 98966515908636) (lf 112711552966797)) (node (lf 4228128799) (lf 68725987057693) (lf 4228128799) (lf 4228128799)) (node (lf 126455515504802) (lf 1908937) (lf 126455515504802) (lf 126455515504802)) (node (lf 3557179412) (lf 16846250171) (lf 3557179412) (lf 3557179412))) (node (node (lf 10134659219) (lf 14027432137) (lf 139650057355316) (lf 10134659219)) (node (lf 35736342749209) (lf 53332555735073) (lf 35736342749209) (lf 35736342749209)) (node (lf 1417261) (lf 16980484301) (lf 1417261) (lf 1417261)) (node (lf 855786745484361882) (lf 69827176415294) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 117110136348821) (lf 696340) (lf 1638472) (lf 117110136348821)) (node (lf 106113677893777) (lf 15772442787) (lf 106113677893777) (lf 106113677893777)) (node (lf 11745452199) (lf 1153052362330144944) (lf 11745452199) (lf 11745452199)) (node (lf 140200686117051) (lf 3227913) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 145137145610249) (lf 125908377247941) (lf 3309935) (lf 145137145610249)) (node (lf 102814874558611) (lf 123709622509769) (lf 102814874558611) (lf 102814874558611)) (node (lf 11611185285) (lf 7047274597) (lf 11611185285) (lf 11611185285)) (node (lf 1466419) (lf 16577781975) (lf 1466419) (lf 1466419))) (node (node (lf 1433745) (lf 8560262142083443769480) (lf 102266124582956) (lf 1433745)) (node (lf 6375858207) (lf 69825498701911) (lf 6375858207) (lf 6375858207)) (node (lf 1044931881714614408) (lf 15772442795) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4161159206) (lf 8389607532) (lf 4161159206) (lf 4161159206))) (node (node (lf 29139004497941) (lf 123709085524113) (lf 116560715481146) (lf 29139004497941)) (node (lf 35736342732817) (lf 123710025113761) (lf 35736342732817) (lf 35736342732817)) (node (lf 130303739076749) (lf 139104127590573) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126002723126591642) (lf 9445881521099733975230) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 2080579607) (lf 118761551708308) (lf 1867876) (lf 2080579607)) (node (lf 123708011454617) (lf 59380608049188) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040583343) (lf 1153051262549885104) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866527) (lf 3244303) (lf 140200551866527) (lf 140200551866527))))) (node (node (node (node (lf 1335429) (lf 4362584112) (lf 3178785) (lf 1335429)) (node (lf 86871620378770) (lf 6308945942) (lf 138551887888456) (lf 86871620378770)) (node (lf 12013854883) (lf 1044961022799544484) (lf 12013854883) (lf 12013854883)) (node (lf 1369121227842879504) (lf 2023635) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 13490069641) (lf 14362935495) (lf 98966247473176) (lf 13490069641)) (node (lf 414348759850500116) (lf 119311307448473) (lf 414348759850500116) (lf 414348759850500116)) (node (lf 99517413499013) (lf 128108608659657) (lf 99517413499013) (lf 99517413499013)) (node (lf 12148170915) (lf 17114833147) (lf 12148170915) (lf 12148170915))) (node (node (lf 3288604689) (lf 15705260236) (lf 102266661453876) (lf 3288604689)) (node (lf 10671579287) (lf 140202833862871) (lf 10671579287) (lf 10671579287)) (node (lf 129204227498147) (lf 16980484331) (lf 129204227498147) (lf 129204227498147)) (node (lf 1581209) (lf 140754468946156) (lf 1581209) (lf 1581209))) (node (node (lf 99516339626131) (lf 14698586323) (lf 139650460008506) (lf 99516339626131)) (node (lf 87046200935750735069642768) (lf 9445746397715736690848) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1062946280693858444) (lf 16040943847) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362592303) (lf 17249067233) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 13221601413) (lf 12953575585) (lf 3260721) (lf 13221601413)) (node (lf 17593863946248) (lf 8191327264458147414166) (lf 138552827412566) (lf 17593863946248)) (node (lf 11611185315) (lf 7382827111) (lf 11611185315) (lf 11611185315)) (node (lf 11879686289) (lf 2056371) (lf 11879686289) (lf 11879686289))) (node (node (lf 95118293082253) (lf 6979977289) (lf 116558433779736) (lf 95118293082253)) (node (lf 87971467526284) (lf 1126021967331868826) (lf 87971467526284) (lf 87971467526284)) (node (lf 11745419427) (lf 15638241481) (lf 11745419427) (lf 11745419427)) (node (lf 837768498751226002) (lf 17114816747) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 11879587985) (lf 1062963875027648652) (lf 116560312827956) (lf 11879587985)) (node (lf 14966841503) (lf 1008928926708973726) (lf 14966841503) (lf 14966841503)) (node (lf 129205167022243) (lf 16980484325) (lf 129205167022243) (lf 129205167022243)) (node (lf 549471593488007194) (lf 2089087) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 117108257235077) (lf 1744981) (lf 117660629778496) (lf 117108257235077)) (node (lf 123708011454623) (lf 15369789603) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449485359) (lf 17114718383) (lf 7449485359) (lf 7449485359)) (node (lf 8523341883) (lf 17249050817) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 7231862348606289805445) (lf 125908377215173) (lf 3318163) (lf 7231862348606289805445)) (node (lf 1269787) (lf 123709622509781) (lf 139653278580836) (lf 1269787)) (node (lf 125905692565667) (lf 8781695141208057757862) (lf 125905692565667) (lf 125905692565667)) (node (lf 1581233) (lf 1126035161941164210) (lf 1581233) (lf 1581233))) (node (node (lf 918828892453707908) (lf 8560262142083443769540) (lf 1277980) (lf 918828892453707908)) (node (lf 6375612447) (lf 68725718556701) (lf 6375612447) (lf 6375612447)) (node (lf 1450151) (lf 16040960235) (lf 1450151) (lf 1450151)) (node (lf 29140413874196) (lf 16846119099) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 10403094675) (lf 15101206733) (lf 105565599039546) (lf 10403094675)) (node (lf 53330676293663) (lf 53332622934048) (lf 53330676293663) (lf 53330676293663)) (node (lf 59926672416811) (lf 16980484269) (lf 59926672416811) (lf 59926672416811)) (node (lf 1126004372998078634) (lf 140203773386943) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 117110136283269) (lf 6174711828) (lf 1736788) (lf 117110136283269)) (node (lf 123705863938193) (lf 1876069) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819226795) (lf 1071986469257216176) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117039) (lf 3326217) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 145140366835721) (lf 125908377182341) (lf 3342703) (lf 145140366835721)) (node (lf 120409073885339) (lf 123709622509721) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369347237) (lf 57731273498697) (lf 15369347237) (lf 15369347237)) (node (lf 434227) (lf 2056315) (lf 434227) (lf 434227))) (node (node (lf 1433759) (lf 8560262142083443753096) (lf 105564659515436) (lf 1433759)) (node (lf 10805829787) (lf 1576329145255452702) (lf 10805829787) (lf 10805829787)) (node (lf 1400875) (lf 9224444023324234498218) (lf 1400875) (lf 1400875)) (node (lf 4161159190) (lf 8389607516) (lf 4161159190) (lf 4161159190))) (node (node (lf 46731190542357) (lf 14027399313) (lf 117660227125306) (lf 46731190542357)) (node (lf 53330676293661) (lf 1153045214564909264) (lf 53330676293661) (lf 53330676293661)) (node (lf 792728653582860428) (lf 130307497500845) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1564735) (lf 9445881521099197104318) (lf 1564735) (lf 1564735))) (node (node (lf 5838675991) (lf 972894631594852500) (lf 1884262) (lf 5838675991)) (node (lf 123708011454609) (lf 6980149284) (lf 123708011454609) (lf 123708011454609)) (node (lf 8781505959783715651750) (lf 1007667) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 864796144299262110) (lf 3260687) (lf 864796144299262110) (lf 864796144299262110))))) (node (node (node (node (lf 1335443) (lf 4362584096) (lf 3277089) (lf 1335443)) (node (lf 117658348617879) (lf 712726) (lf 139651399532616) (lf 117658348617879)) (node (lf 8338730055520019054755) (lf 1062975421309026468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11879702701) (lf 2023603) (lf 11879702701) (lf 11879702701))) (node (node (lf 13490135177) (lf 15436677319) (lf 102264782405656) (lf 13490135177)) (node (lf 87971467575444) (lf 123709622395033) (lf 87971467575444) (lf 87971467575444)) (node (lf 125906229502117) (lf 15638257893) (lf 125906229502117) (lf 125906229502117)) (node (lf 12148170899) (lf 16980599019) (lf 12148170899) (lf 12148170899))) (node (node (lf 5436219409) (lf 14027432133) (lf 105565196386356) (lf 5436219409)) (node (lf 12819095707) (lf 123710025162911) (lf 12819095707) (lf 12819095707)) (node (lf 129205167038635) (lf 15906726061) (lf 129205167038635) (lf 129205167038635)) (node (lf 12886376600) (lf 17181942010) (lf 12886376600) (lf 12886376600))) (node (node (lf 117108525670547) (lf 14295916691) (lf 1572928) (lf 117108525670547)) (node (lf 106113677910173) (lf 1153045214162190496) (lf 106113677910173) (lf 106113677910173)) (node (lf 3288719403) (lf 17114718443) (lf 3288719403) (lf 3288719403)) (node (lf 4362592287) (lf 17249067201) (lf 4362592287) (lf 4362592287)))) (node (node (node (lf 11074183301) (lf 1153027620231053472) (lf 3350935) (lf 11074183301)) (node (lf 17593863929864) (lf 9076798002144061571222) (lf 138553498501216) (lf 17593863929864)) (node (lf 12148056227) (lf 6980165670) (lf 12148056227) (lf 12148056227)) (node (lf 1450157) (lf 1859795) (lf 1450157) (lf 1450157))) (node (node (lf 112710479126669) (lf 6979919880) (lf 138548666662936) (lf 112710479126669)) (node (lf 2214846491) (lf 68725987057749) (lf 2214846491) (lf 2214846491)) (node (lf 15503515811) (lf 1908965) (lf 15503515811) (lf 15503515811)) (node (lf 1482805) (lf 17114816731) (lf 1482805) (lf 1482805))) (node (node (lf 14027071633) (lf 1712209) (lf 117659824472116) (lf 14027071633)) (node (lf 1318945) (lf 1843297) (lf 1318945) (lf 1318945)) (node (lf 837765199746654370) (lf 15906676941) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 105015911211163) (lf 69827176546398) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 99516339626117) (lf 753749) (lf 138551351017536) (lf 99516339626117)) (node (lf 88521223381137) (lf 15772475619) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449468967) (lf 1144045712696983726) (lf 7449468967) (lf 7449468967)) (node (lf 106115691405487) (lf 17248821441) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 1122313) (lf 117111478853765) (lf 3342687) (lf 1122313)) (node (lf 155033153011739) (lf 119311441764553) (lf 139653412798566) (lf 155033153011739)) (node (lf 125906229436579) (lf 9076870068535266164902) (lf 125906229436579) (lf 125906229436579)) (node (lf 1450129) (lf 17114783975) (lf 1450129) (lf 1450129))) (node (node (lf 148437157003280) (lf 8560226109437932765320) (lf 138548935098396) (lf 148437157003280)) (node (lf 4228112407) (lf 1567320846489067548) (lf 4228112407) (lf 4228112407)) (node (lf 1450149) (lf 15906726059) (lf 1450149) (lf 1450149)) (node (lf 99517749035156) (lf 2072701) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 10403111059) (lf 14027432081) (lf 1523770) (lf 10403111059)) (node (lf 35736342732825) (lf 53332622835744) (lf 35736342732825) (lf 35736342732825)) (node (lf 59926672416805) (lf 15906480301) (lf 59926672416805) (lf 59926672416805)) (node (lf 1126004372998078618) (lf 9445881521099734106334) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 7822230218758660702340) (lf 119311307530437) (lf 1753174) (lf 7822230218758660702340)) (node (lf 123708011454621) (lf 59930430971941) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040452267) (lf 1153052362329948336) (lf 16040452267) (lf 16040452267)) (node (lf 140200686117023) (lf 3162383) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 9731907717) (lf 954875284611965060) (lf 3252619) (lf 9731907717)) (node (lf 981871590655615122) (lf 119311441666201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12148056197) (lf 7047274569) (lf 12148056197) (lf 12148056197)) (node (lf 3959857203) (lf 8523849851) (lf 3959857203) (lf 3959857203))) (node (node (lf 11678236816) (lf 1794253) (lf 1409068) (lf 11678236816)) (node (lf 10805829783) (lf 1576329145188270110) (lf 10805829783) (lf 10805829783)) (node (lf 163830319906859) (lf 1941613) (lf 163830319906859) (lf 163830319906859)) (node (lf 4161060886) (lf 8389492828) (lf 4161060886) (lf 4161060886))) (node (node (lf 46732801155093) (lf 15101206673) (lf 123157785346106) (lf 46732801155093)) (node (lf 35736342700049) (lf 1013431976446263456) (lf 35736342700049) (lf 35736342700049)) (node (lf 1062946280693907620) (lf 139104127393965) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362592315) (lf 9445881518900173848766) (lf 4362592315) (lf 4362592315))) (node (node (lf 5838725143) (lf 117112082825364) (lf 2064508) (lf 5838725143)) (node (lf 7084274890716363292816) (lf 130307497435301) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1450033) (lf 999474) (lf 1450033) (lf 1450033)) (node (lf 1144019871287591070) (lf 3293455) (lf 1144019871287591070) (lf 1144019871287591070))))) (node (node (node (node (lf 10872832132) (lf 4362469408) (lf 3260715) (lf 10872832132)) (node (lf 1253401) (lf 6308945942) (lf 138552693194836) (lf 1253401)) (node (lf 1351717) (lf 1062977070777794724) (lf 1351717) (lf 1351717)) (node (lf 12953460911) (lf 2056419) (lf 12953460911) (lf 12953460911))) (node (node (lf 900803498022609028) (lf 15436792007) (lf 1245208) (lf 900803498022609028)) (node (lf 87971467575436) (lf 977398781112287384) (lf 87971467575436) (lf 87971467575436)) (node (lf 125906229436549) (lf 15638257865) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550824099) (lf 16980599003) (lf 12550824099) (lf 12550824099))) (node (node (lf 10805715085) (lf 15906513101) (lf 1474612) (lf 10805715085)) (node (lf 14966579355) (lf 140202833862815) (lf 14966579355) (lf 14966579355)) (node (lf 102816082649251) (lf 139104127639781) (lf 102816082649251) (lf 102816082649251)) (node (lf 549473243359494186) (lf 16980590828) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 117110136283283) (lf 14698602707) (lf 109964048269376) (lf 117110136283283)) (node (lf 123705863954589) (lf 15504023779) (lf 123705863954589) (lf 123705863954589)) (node (lf 3288719399) (lf 17114718439) (lf 3288719399) (lf 3288719399)) (node (lf 8523358271) (lf 141304358772929) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 13221666949) (lf 117111747322053) (lf 3195229) (lf 13221666949)) (node (lf 88520954929301) (lf 9076770979996205891734) (lf 139653010145376) (lf 88520954929301)) (node (lf 15369281699) (lf 9076870068535266394310) (lf 15369281699) (lf 15369281699)) (node (lf 12953460909) (lf 1859763) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293049477) (lf 114912455614661) (lf 139648178307096) (lf 95118293049477)) (node (lf 2214846487) (lf 53332555767837) (lf 2214846487) (lf 2214846487)) (node (lf 15503581351) (lf 15638241481) (lf 15503581351) (lf 15503581351)) (node (lf 3557179428) (lf 17114816699) (lf 3557179428) (lf 3557179428))) (node (node (lf 7674638256168252833928) (lf 53331750363153) (lf 138550545711156) (lf 7674638256168252833928)) (node (lf 35736342749213) (lf 53332690051105) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053937981860438178) (lf 15906676909) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 102816351084699) (lf 69827176546366) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 117108525670533) (lf 6174711828) (lf 139650862661696) (lf 117108525670533)) (node (lf 123705863938201) (lf 15504007331) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819243183) (lf 1153052362330144976) (lf 12819243183) (lf 12819243183)) (node (lf 106115691405471) (lf 3350935) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 40133852274697) (lf 125907571875973) (lf 3285391) (lf 40133852274697)) (node (lf 102815008792731) (lf 119311441764505) (lf 139654889193596) (lf 102815008792731)) (node (lf 12148121765) (lf 1908841) (lf 12148121765) (lf 12148121765)) (node (lf 12953460881) (lf 17114783959) (lf 12953460881) (lf 12953460881))) (node (node (lf 1302673) (lf 8560262138234951729288) (lf 139648446742556) (lf 1302673)) (node (lf 6375596055) (lf 1826911) (lf 6375596055) (lf 6375596055)) (node (lf 1908901) (lf 16040943787) (lf 1908901) (lf 1908901)) (node (lf 4228177943) (lf 68727732019293) (lf 4228177943) (lf 4228177943))) (node (node (lf 1220629) (lf 15101206729) (lf 109963645616186) (lf 1220629)) (node (lf 53328528777241) (lf 53332488618016) (lf 53328528777241) (lf 53328528777241)) (node (lf 130303739125901) (lf 139104127590605) (lf 130303739125901) (lf 130303739125901)) (node (lf 1126004372998013082) (lf 9445881521099734106302) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 1237015) (lf 118761551708356) (lf 1835104) (lf 1237015)) (node (lf 123705863905425) (lf 7248609381) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819226791) (lf 1153052362061512880) (lf 12819226791) (lf 12819226791)) (node (lf 140200551866543) (lf 3211535) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 10268778629) (lf 1026932878649892996) (lf 3187075) (lf 10268778629)) (node (lf 981886983952621714) (lf 123709622493385) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369412773) (lf 7047258185) (lf 15369412773) (lf 15369412773)) (node (lf 483379) (lf 8389615675) (lf 483379) (lf 483379))) (node (node (lf 3288473609) (lf 1925325) (lf 125355869110316) (lf 3288473609)) (node (lf 12819112095) (lf 123710025195735) (lf 12819112095) (lf 12819112095)) (node (lf 102816082665643) (lf 68726792429613) (lf 102816082665643) (lf 102816082665643)) (node (lf 1581237) (lf 141304224768237) (lf 1581237) (lf 1581237))) (node (node (lf 46732801187861) (lf 1008921229187940496) (lf 125356808634426) (lf 46732801187861)) (node (lf 53330676293657) (lf 1153045214564909216) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707655931444491223180) (lf 1957999) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 35738356244511) (lf 9408965512754617893054) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 118207768879251) (lf 118761551593620) (lf 2080894) (lf 118207768879251)) (node (lf 8265006124671624741008) (lf 1062977070778040516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35737416622125) (lf 2056439) (lf 35737416622125) (lf 35737416622125)) (node (lf 1581121) (lf 3326223) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def p2479771 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1224cc21304ed 0x39c01e449b80f6 0x107c204449d81e6 0x102601a818307ea) (w 0xee224fc18d06e1 0x12409c44a1873e 0x128e19e83b88093 0xe601b803903f5)) (q (w 0x6ca0fdc34b0781 0x66c0d841b38336 0x129e0be8138894b 0x812254c19d035d) (w 0x37c10244ab81b6 0x12be0ce81b0895b 0x71c1dc81530405 0x12ce0c7820c8963))) (q (q (w 0x6ba080c1010261 0xac416944b58212 0x12061968480896f 0xfbe01a83ef07fd) (w 0xa2200ac0150115 0x98414643ff84c2 0xf3615b83cc8973 0x49e08a8127000d)) (q (w 0x20a25dc0d5040d 0xc0202ac0c300aa 0x9d418144bd865a 0x64c1bb4275871a) (w 0x100420b8406897f 0x101e03080068803 0x1112260c31905f5 0x9ca261c1c10386)))) (q (q (q (w 0x64c21d4273855e 0x101c13d443b831a 0x9e2203c38d05d6 0xd4c1e144c584c6) (w 0x61e0c3803c8787 0x2fe0b780bf0079 0x6e20f7c1ef0079 0x4ac09c44c78336)) (q (w 0x132e10983028993 0xeea266c37f03a9 0xcfc1dc44cf873e 0xcf41e044d1873a) (w 0x13561a5830089a7 0x1a26bc1110369 0x57226cc1a9034e 0xa9417244db8282))) (q (q (w 0xe9c12144dd84ae 0xf2270c3a509bf 0x7b40f74185830a 0xea41d7849683db) (w 0x138e130827883df 0x7bc0ea44e580d2 0x7620f7c1db03ce 0x25c01e44e78282)) (q (w 0xb0c1cb83d889d3 0x7dc0fc803c89d7 0x13be08f81b489db 0x13a2278c2eb0601) (w 0xdec1dd44e9827e 0x13d60f581ba89e7 0x10611680410455 0xd0e1a1835109bd))))) (q (q (q (q (w 0xee226fc3c9078a 0x65c0c344f7873a 0xd0417482fe830f 0x6260c4803c832f) (w 0xa2227cc26304ed 0xc3a27dc2bf04ce 0xc0a27ec36305da 0x58a27fc1210436)) (q (w 0xfa424745018062 0x14160c983788a07 0x124a283c0cd040d 0x6bc0838109097a) (w 0x72a25ec441070e 0x2a40b080930276 0x17c257413b8062 0x10dc1d483a308c6))) (q (q (w 0x124a0b0c3a308a2 0x138419e835705ee 0xfac26f41cb8746 0x142e02e82708a13) (w 0xc02286c0570155 0x4242498325864a 0x15c1a1813b0882 0xe1c25481b1020e)) (q (w 0x118c0ce84e10736 0x58422883a90746 0x4ec25e43438746 0x12a40d8810700ae) (w 0xd0c24a831d0396 0x674270839b090a 0x58422883a908c6 0xcbc180413b8746)))) (q (q (q (w 0x41c1c381090926 0x2ac0be85068397 0x72c220803102c6 0x12a40d8810700ae) (w 0xe8c231819d09c2 0xe8c0b084510752 0x4ee27083510276 0xe8c09d850908dd)) (q (w 0x58606f80888277 0x12b20e5c0d50409 0x6fc09d434383ba 0x12161f483c88883) (w 0x123a249c1dd0409 0x70421784850686 0x118c27083510276 0xe8c220846f0752))) (q (q (w 0xd0e06d82068277 0x6c204fc0c7013d 0xfdc01a442f80ae 0x49e033812687ef) (w 0x49c228819d085d 0xe1c10c830504fa 0x13841d484630712 0xefc1d1813b0912)) (q (w 0x1ec0dd412789be 0x10be0cd81ae877f 0x9e2220c2ad04dd 0x6c2237c261052a) (w 0xe0c13b448580b2 0x123e0d081b48913 0xeea199c33306ed 0x12f61cf84958562)))))) (q (q (q (q (q (w 0xf02283c05f04dd 0x10741f843c186a2 0x10760b381b887e3 0x292287c39d07a1) (w 0x6cc00380570132 0x296083810b0232 0x56a0d9c1410209 0x53a288c10b0282)) (q (w 0xadc1464513866e 0x13cc0d8451580ee 0xeee1ce83ba89e7 0xc0228bc32b05fd) (w 0xcb428cc34105d2 0xf741bf83da8a37 0xf361af83cc87b7 0xa321eec35f06ed))) (q (q (w 0xec4121407f80fe 0x147e02f84a48a3b 0x832011c023009d 0xd541ba452183b6) (w 0x75c1c581d08a47 0x6de0db828483a3 0xa420ebc41707f5 0xc1a145c28b0706)) (q (w 0x100a148c34f0236 0xe0e01a83f5083e 0xc1a081c1030725 0xd1412143f5869e) (w 0x102c20b840487f7 0x29c0e6815a8807 0x10161ce837c839b 0xe74205c19b06f9)))) (q (q (q (w 0x62e0c5803c882f 0x74a20fc2ad099d 0x13a40ad45258762 0x26c28e44e9814e) (w 0x55c26c81d103a6 0x5040e94157805e 0x149e156826c8a3b 0x7520c2c1910309)) (q (w 0x90c26c80990766 0x5040a2802f000e 0x5160ae850102c6 0x90c0048247009d) (w 0x26c04c833500ea 0x13a405580a702b6 0x13e01881568013 0x1d20abc2b30a0d))) (q (q (w 0x2ac053800d0132 0x2203ac02b039a 0x2fa004c145009e 0x70c232404b8096) (w 0x2fe0a1815c809f 0x2203ac07503d9 0x1d413581ad014a 0x11da004c26b035a)) (q (w 0x17422040a5883e 0x24052842508ba 0x832004c04f08ca 0x9ac0d6807507da) (w 0x26004804f08ca 0x1154257805d084d 0x29603d845a80eb 0x1d2097c12f02f5))))) (q (q (q (q (w 0xd2004c009009e 0x55c219404f83ae 0x50e03d828280eb 0x5161cc8221061d) (w 0x144a004c00900e9 0x5c4080407582ea 0x55e0cf84f48203 0xbe20bdc1a309ad)) (q (w 0xfe401a41cd8632 0xd61fe803483af 0xd217cc421081d 0x10341f940358826) (w 0xc4c1c0831487e7 0xc560cd81ba8627 0x7621fcc39104f9 0xe1426643fd834e))) (q (q (w 0xa341cc8224881b 0xecc155440f8516 0x50429282428827 0x1086015815a883f) (w 0x50c0ed82b707b1 0xe9c1ae8242895f 0x13361e283c9074a 0x25604a84010279)) (q (w 0x90a09ec05d0361 0xd1c12141b186a2 0xc8c17f434786ae 0x84428b43238422) (w 0x10060f083d086af 0xf4226bc35f0621 0xf1a058c0b10166 0xf8428144e986b2)))) (q (q (q (w 0x14060cf837c89eb 0x222281c16b079d 0x37c10340b5816a 0x145e12982e08a27) (w 0x8120f4c1e90375 0xbac182452981a2 0x14b60c780088a57 0x1e60cf807903d1)) (q (w 0x77c10280ad0391 0x77e15983ba815b 0x9ea0f4c1e707a1 0x84c18182b3871a) (w 0x64412a85228a5f 0x52e0a581048323 0xf3a12ac24d06e5 0x3c10f452386f6))) (q (q (w 0x2f4041453184f2 0x6260ca81888a67 0x14d60d4809903a9 0x81228ec1a70a39) (w 0x1352069c1e501a6 0xe4413c44d5865a 0x1dc15b840e8a6f 0x14ee13082768a73)) (q (w 0xa2406480510105 0xe1c1804083851e 0x35c25b428f878e 0xb9c17581308a7b) (w 0x14fe03d808a8263 0xdda052c0a50115 0xf8c1ea45418662 0x46c18045438586))))))) (q (q (q (q (q (q (w 0x5122a2c2e7069e 0xf12176c36305da 0x15261d1854787c2 0x141a2a5c0590949) (w 0xdec1dc4507855e 0x1536084833f035e 0x13ce158805909e5 0x41225ac19b0969)) (q (w 0x7520b9c17302ee 0xe7424a454f8342 0x5be0b7818a8aa3 0x17e02f80590855) (w 0x62e13c8067000d 0x1a2a7c3a90a9d 0x8d208ec10d023a 0xb5a010c021042e))) (q (q (w 0xa0210bc0d70562 0xc6c18642b98572 0x93c07082d68aa7 0xbbc096831081c3) (w 0x3c0288006849f 0x1a2aac27704f2 0xc022abc06f00ca 0xc6c17d43818702)) (q (w 0x2fe08980be85f7 0xbb22acc3eb0999 0xd341ab42ed864e 0xc8e173832286af) (w 0xc920a5c1a70295 0xe5c2a1432585ce 0x8619780208a87 0x2fa18dc31b05ed)))) (q (q (q (w 0x67424240bf8692 0x107e0d3841e890b 0x15522a2c3210a89 0xab41dd4555871a) (w 0xeac1d682428ab7 0x52e178814a8abb 0x104a2afc2b305fd 0xd541fd44138136)) (q (w 0x135e09484d687f7 0x20e130808304f1 0x69c177810b0365 0xe0e1c180e28367) (w 0x15861a683410485 0x149203fc26900fd 0x26c0ea4269866a 0xec41fe43358766))) (q (q (w 0xd601a841887fb 0xdc220cc1930419 0xfe2292c377048e 0x4ec1e245638436) (w 0xecc26c84e68acb 0x7ac0dc44e78136 0x15a61ad82428acf 0xff40b980c50079)) (q (w 0x1084018824305e2 0x139c0d3810b0a22 0xcea085c1410006 0x7f40b9817902b2) (w 0xbc41fe83b1018a 0xac12181ed09da 0xc27381a70062 0x66c1df41598282))))) (q (q (q (q (w 0x7f61a4856882e7 0x42a1fec3a90789 0x5bc288404b8096 0x56402580a7018a) (w 0x25c0c285108097 0x12c20f81d10062 0xe0a0800309ce 0xf42025c12d0365)) (q (w 0x67c2b3410b8a2a 0x66c0f381b882b3 0x6ce0ee820282df 0x123a0e8c33d09ed) (w 0x47c26a441f822e 0x139e13280068843 0x9fa276c3a9078d 0x99c20945118426))) (q (q (w 0x145614a84988827 0x3e13b800f04f1 0xaf213bc2610a29 0xf840fd42bd8936) (w 0x145610a827e83f7 0xd6e10c835b060d 0xaaa10cc2190485 0x864181456784ce)) (q (w 0x127e194849e8607 0xc1229ac3af0a69 0x10400c43498692 0x8b61f88019845a) (w 0x15a60338073000d 0x11d22b5c353078d 0x3640eb456d8572 0xdfc2b5456f819e)))) (q (q (q (w 0x15ce1a583c68ae3 0x1002167c2cf0409 0x5fc1c144018742 0x15d610282030086) (w 0x15de109832b0465 0x15e61af81290625 0x136a2bdc00b043d 0x148c0dc41118222)) (q (w 0xa2a26dc16702d6 0x31404e428b8102 0xeec16781e8813b 0x762167c39d03ce) (w 0x11f204ec1d3013a 0x14e41e84405880a 0x42e08583148a73 0x129a18ac0570949))) (q (q (w 0x41c0b782030252 0x24419681e7085e 0x10bc08484788123 0x10f4232809102df) (w 0xa3e196828e8123 0x8aa1acc3590236 0x9b418f820505a2 0xd6423881e708f2)) (q (w 0x11942b6829d0122 0xe9c1a3409188e6 0x704223428f851e 0xdf2048c09105a3) (w 0xd1e0cd85730736 0xd1e1a3816f0879 0x42a1acc04505ad 0x15c42b583890736)))))) (q (q (q (q (q (w 0x15b40f38091068e 0xc2a048c1c1088e 0x244232410b8632 0xd1e2ad847c8123) (w 0xd1a253c1e70409 0xb3c24343478122 0x246048834708d2 0xb3e04882970ad9)) (q (w 0x13940f384ab0865 0x24616780910ada 0x138a167c5310a75 0x2442324347852e) (w 0x109a048c47f08ee 0x12b2234c4730a16 0xd7c1b944e383ce 0x138c048842689cb))) (q (q (w 0x140e281840889c7 0x129a271c4e308ed 0x1b4003453181aa 0x14ee1a7837880db) (w 0x138e1e581ff09c5 0x10d22b5c00b0439 0x454278406d80da 0x56426b83ce89e3)) (q (w 0x37606e83f682b3 0x1b21fbc3e909bd 0xe0a031c43500c6 0x48c247406d8166) (w 0x37606880dc8167 0x22606a805b0111 0x133226bc2490af5 0xfa41fe457187d2)))) (q (q (q (w 0x80c021806c87fb 0xdec0dd406d840a 0xefa057c0af0162 0xfc400d45238a46) (w 0xfc61d085008037 0x44003450188aa 0x1ae03585148023 0x1ec29185790379)) (q (w 0x62e007818a8a2b 0x148e1d0853902ad 0xbfa1d9c3b30431 0x4a40de4539869a) (w 0x6a60d480068253 0x62a0dec19f077d 0x38a1c6c38d05de 0x1b2071c1830806))) (q (q (w 0x55417d406d82d6 0x8b42b741838636 0x11f217dc31f02fe 0x136c204431b83be) (w 0x80c10280d9019e 0xf3c0368202819f 0x38a036c39d0a1e 0x10c1e780b102d6)) (q (w 0x1b6166806c8163 0x79c271831b08fa 0x38e17d820481b3 0xbee10280cd09b9) (w 0x1122071c0e30405 0xbea18dc1c10a3e 0x138c071831b07d2 0x33c06c81e7084e))))) (q (q (q (q (w 0x2bc2ba40cf83ce 0x138c16680e3840a 0xe0a17dc0cf03ce 0x2c4057837b083a) (w 0xbec10182050086 0x33c0f384e3059a 0xff41f8845e815f 0x2bc27181df0922)) (q (w 0x1334071843e8163 0x2c4036849107d2 0x79c27182cd015e 0xfdc271406d88e6) (w 0x9242b540af81b2 0xfe01f84088163 0x6d2067c10d0369 0xff427140d9822e))) (q (q (w 0x10e41d0850281c7 0xad4136410d8ae2 0x5fc1da80dd05f2 0x10c06882cd021a) (w 0x79c10184e3040a 0x11e206ec0e30a62 0x68420484d109de 0xf3c0b5827100ae)) (q (w 0x3441018043073a 0x37423e81e7040a 0x9c402e844681a3 0x34628080d100bb) (w 0x15c06ec41f0879 0x4361f184ea81c7 0x38c103803f0119 0x81a01fc0e3016a)))) (q (q (q (w 0xfe01f808d82d2 0x50c1d7810d08e9 0xab423b82bb08fe 0x6041f7841501a2) (w 0xfc0ed81e504da 0x143201fc08d040e 0x90c01e8271005a 0xb0c1ef8175066e)) (q (w 0x7540e98097072e 0x10cc23f8475066a 0x6840ed80d108ee 0xfc06f80d5019a) (w 0xebc23f402d8936 0xb6068802d007f 0x1152011c1890045 0x1272016c1dd005a))) (q (q (w 0x94c1ed82e106d6 0xb402e408d856e 0x176068847e805b 0x2d61d183af08c1) (w 0x90a071c5490915 0xf5c16483650782 0x6d2086c3e107b2 0x92629a816b823a)) (q (w 0x76c2a381a1086a 0x434227426d805a 0x9c402b805b04da 0xb40718397016a) (w 0x151c23040e383b6 0x38e01680b501c6 0x38a051c2af0145 0x2d425740e383ba)))))))) (q (q (q (q (q (q (q (w 0xa0a086c02d03ba 0x18c0a58243011a 0x74c080811d036a 0x76c0508535066a) (w 0x11840d080b500f6 0xb4086839503ba 0x18c044843480c7 0x18e016807b07c6)) (q (w 0x58421a80570491 0x1ec0ed848d0112 0xb40ee84610342 0x38c016844f00c6) (w 0xf84068856480c7 0x18e28580630113 0x125a046c50b08a1 0x18c068802d0aca))) (q (q (w 0x7742768462816b 0x18c068802d092e 0xcd413481b081c7 0x76c0ee84630342) (w 0xb424b80e3086e 0x13d2071c06301a2 0x118c2a780930146 0xb424b81db03ba)) (q (w 0x16c06a806301a2 0x34404680b501c6 0x145c121402d80c6 0xb0c20983d506ca) (w 0xb410280cd072e 0x81406f847708ea 0x12b2031c433005a 0xf8c23b808d805a)))) (q (q (q (w 0x159c121406380c6 0xb0c1ea83650a2e 0xe401e4093872e 0x24c2758179018a) (w 0x81406683e30a86 0x7fc22d808d08ba 0x145a031c063005a 0xb0c10280cd07c6)) (q (w 0x1574256845b08ba 0x18e0168063075e 0xee40b381530129 0x6e40e481c70406) (w 0x67c1cf802d00f2 0x18e24d847d00c6 0x1e61a6832b06dd 0x113a016c02d0409))) (q (q (w 0x224031408d8a16 0x18c06a802c80c7 0x464009402d80ba 0xf841e14013803a) (w 0x1761d181fa803b 0x11ca031c2190a71 0xd341bc4089805a 0x25624d84748127)) (q (w 0x28e0f1817f0405 0xe7c0cf81dd0961 0x7fc04381c4816b 0x3460f28528818b) (w 0xc3201ac03506c1 0x54c20440e3863a 0x71c056820302ca 0x10b2056c39f0772))))) (q (q (q (q (w 0x104415e410d8382 0xb5c05c8045009e 0xeec28981690a7a 0x14ea022c0df0562) (w 0x19c247404f865a 0x45417584d482a7 0x58612d8376822b 0xa1a0b2c3b10765)) (q (w 0xe7c1be41b1856e 0x71e0f585228373 0x14ca0e4c20f0485 0x27a028c08f00a2) (w 0xb24048408f8552 0x27e133828909f6 0x12aa0fdc1fd0a55 0xcfc17b4045808a))) (q (q (w 0x83e15683bc83fb 0xf22124c3f30835 0x23a133c34b07d6 0xb4057405380a6) (w 0x4941748348815f 0x9a61a0836e824b 0x892136c32108f5 0xc241b642258612)) (q (w 0x89e184822684e3 0x11ea141c2e708f5 0xc3c23d428786ce 0xabe188847a855b) (w 0x40215ac31308f5 0xc9c23d41018612 0xaf6194847a8577 0x11ea173c39908f5)))) (q (q (q (w 0xbbc23d42e9872a 0xbe61b1847a85df 0x11ea17dc36908f5 0x4b423d42218442) (w 0x4be097847a825b 0x11ea184c32308f5 0xbb423d430d864a 0x5160a2847a85db)) (q (w 0x11ea187c54508f5 0x127c23d404b8096 0x93e127847a8623 0x11ea189c51508f5) (w 0xe3423d431b89fa 0x5660ac847a8643 0xef2144c2950511 0xb9c1c943238562))) (q (q (w 0xc04e432584c2 0x55a001c0050282 0x7b40ea409d80f6 0xc9e15e82b482af) (w 0x9f2194c28707a9 0x9d6109852f04ea 0x9d20dcc19f0371 0xcac26542758656)) (q (w 0x47c0e8830c866b 0x1ce03980b2866f 0x119425681e708fd 0x246048842708ee) (w 0x242059c1eb02b1 0x11da048c3e107d2 0x3d423b4159853e 0xa7e1f3847681eb)))))) (q (q (q (q (q (w 0x11da1a4c3e908ed 0xfb423b42a18542 0x3ce079847686c7 0x11da077c0ef08ed) (w 0x94c23b436787c6 0xb0e161847684a7 0x11da160c2c108ed 0xb1423b42c7858e)) (q (w 0x95e12b8476858b 0x11da12cc25908ed 0x97423b42d985b2 0xa96152847684bb) (w 0x11da14cc29908ed 0xa4c23b429b8536 0x3e607c84768527 0x11da15fc2bf08ed))) (q (q (w 0x3a423b40eb81d6 0x39e073847681d3 0x11da07dc0fb08ed 0xb9423b40f781ee) (w 0xb6e16d847685cb 0x11da16fc2df08ed 0xb7423b42e185c2 0xb8e171847685bb)) (q (w 0x97a165c2cd0595 0xb3407f425f859a 0x2461f5809081ff 0xa42035c2a300d5) (w 0x94403c4291865a 0x8e01b802280f3 0x14b201bc23d00c5 0x3e4172406383fe)))) (q (q (q (w 0xbec1bb40f9854a 0x30407d803d030e 0x90a128c2db05ca 0x8de11c8237048a) (w 0xb6a166c25706f1 0xb6a026c2df009a 0x984167436984a6 0xdb612b82da859f)) (q (w 0x8ca1c1c11f0a31 0xafc11082ed0392 0xc82119c25702b2 0x3ec17142bf852a) (w 0xb4213425984b2 0xe3627083c68643 0xe1c196834b05fd 0xd2e1d283a70432))) (q (q (w 0x11621cac0910791 0xd2c1d484a9015e 0xe66093828f020e 0xe6408f80af0895) (w 0x49e093828f0696 0x41c08f84a90889 0x49c1d48453051e 0xba4194412784ce)) (q (w 0x9a617c826884cf 0x88414482bb0465 0x1262119c26105ce 0x1464181428984c6) (w 0xb3619882cc851f 0x6cc10280430159 0xb8a021c19f03ba 0x95c11c40ad84ba))))) (q (q (q (q (w 0xbe619883708367 0x3ae07580fb0079 0x99a0c2c18506e9 0x9141b742678582) (w 0x3cc01e424585fe 0xca618e830a8607 0xd2e19882570475 0x10405b816d0069)) (q (w 0xa0414285530616 0x5b62b481b4816f 0x62c13e8159043d 0x16000800500ce) (w 0x137a033c2fb025d 0x94c10e412f8122 0x87e1b184188317 0xb920f5c1eb077d))) (q (q (w 0x7b2140c15904ae 0x59c204428584ba 0x6040bf81d682cf 0x4ec093806c86df) (w 0xf209dc02d04d6 0x6ca074c0f701d2 0xf120d9c025054a 0x95c16e43998692)) (q (w 0x6ce19881b285bb 0x8a061c0c30555 0xa54113402384b6 0xbac19a423b8476) (w 0x98c01b82428557 0x12640358197080e 0x1ae19582130546 0xdda175c3630599)))) (q (q (q (w 0x61c2904335857a 0x1b6016806c830f 0xa220ddc1e50375 0xa4c13c428982b2) (w 0x10ec17c43a584c2 0xaa406382ca85f3 0xaa61c583c4818f 0xaaa059c3a10165)) (q (w 0x95c0c542ab821e 0x39e07383028317 0xffa0e3c293038d 0x121422a43038526) (w 0x71e13081c68743 0x1d40a68171055d 0x5c62ab8430829b 0x10f20c7c18f0879))) (q (q (w 0x3a417143a787ea 0x38e0db80e281d3 0x10f208dc11b0879 0x95c07c41138226) (w 0x3a612b80e881f3 0x10f20dbc34f0879 0x49421e42e389d2 0xd441a483c8824b)) (q (w 0x5121a4c39909c2 0x64421e41458576 0x9161a682448323 0x10f200ec01d0879) (w 0x61c1e841fb83f6 0x61e1b182b7058a 0x10f20adc15b0879 0x524082413f827e))))))) (q (q (q (q (q (q (w 0x10f2082c2f10256 0x44421e406380c6 0x45e08b843c8223 0x10f2095c18d0879) (w 0x46421e41238246 0x5261a9843c8233 0x10f20c6c3550879 0x58c21e42bb868a)) (q (w 0x5760ae843c82c7 0x10f2162c35d0879 0x57c21e40318062 0x53e0a8814e82bf) (w 0x10f20a0c1410879 0x544019402f805e 0xa6014843c8067 0x10f2015c02b0879))) (q (q (w 0x54403a417b82f6 0x26004843c80eb 0x10f2178c5590879 0x147421e43458966) (w 0x2fe05f843c869f 0x10f21a8c3fb0879 0xd6c21e430f861e 0xa46148843c86a7)) (q (w 0x10f2009c0130879 0x13c21e40d981b2 0xc46188843c809f 0x10f2025c04b0879) (w 0x1cc21e40038006 0x6160c2843c80e7 0x139a0a6c1510299 0x48e0bd81b50246)))) (q (q (q (w 0x121a0a8c25b07b9 0x6ea0bdc42d005a 0x34203407d80fa 0x6dc1d382ff0abe) (w 0x89c1a68308801b 0xa2413b81970486 0x95c19582130aee 0xa4c167419782b2)) (q (w 0x24e12980928377 0x3e2089c11303f5 0x4ac16640f986c6 0x96e129818483f7) (w 0xb3e06e804b0ad1 0x58217fc1070981 0x3ac1a241618662 0x1182195c3630613))) (q (q (w 0x6f6216848b037a 0x132207ac0f50865 0x49c171410f821e 0x1a6034843285c7) (w 0x8da077c0ef0865 0xbb41738221013e 0x27e14e80250662 0x44a110c26708fd)) (q (w 0x10ca089c2130512 0x12d4223407180e2 0x1441d28084846f 0x1642254051817a) (w 0x4fc184405980b6 0x2f611d8234810b 0x7b41048151079d 0x5dc15a415183b6))))) (q (q (q (q (w 0x2ac219417785f6 0x98c15082788157 0x9e429b81228413 0x3ec0c382e08247) (w 0x61e1ce836304ba 0xdf211ac2c308fd 0x7120cec39f033a 0x21c0ff823b835a)) (q (w 0x99e1b3847e84c7 0x79c0e084ad084d 0x10ac279844a853b 0xb0e080815e856b) (w 0x11ca176c3e108fd 0x4ec00e42fb8a4e 0x4ee057847e803b 0x111a17dc2fb08f9))) (q (q (w 0x7409d4309885e 0x11e200ec47305f6 0xc2400e810900ba 0x11cc22382fb0276) (w 0xde11f8036803b 0x11fa02ec1db02e5 0x39c219413b8582 0x5ce1a4846c81cf)) (q (w 0x11ca057c0af08e5 0xa4009406d80da 0xa6095804e8027 0x9a2027c32d0705) (w 0x64c175426984da 0xe0d380028583 0xf3a0b0c19502c1 0x9940024195873a)))) (q (q (q (w 0x3a615280e8800b 0x12e2175c3a308fd 0xe5c23f4295852a 0xd6e1d5847e86ab) (w 0x11fa1aec3ad08fd 0xf9423f42e985d2 0xe0e1e9847e86cf 0x11fa143c28708fd)) (q (w 0xdac23f436586ca 0x7c60f8847e86d7 0x11fa164c2c908fd 0x7d423f41f383e6) (w 0x7e60fc847e83eb 0x11fa0fbc1f708fd 0xb1c23f429f853e 0xe5e1ed847e858f))) (q (q (w 0x11fa1ccc3d708fd 0xf5423f43a387b2 0xeae1ef847e8753 0x10ca138c3cb04e1) (w 0x25c21940998132 0x26e04d8432812f 0x10ca018c0310865 0x3b4219406580ca)) (q (w 0x3c6078843281db 0x10ca037c06f0865 0xac219402f805e 0x39607284328057) (w 0x10ca079c0f30865 0x29c21940a98152 0xce0508032814f 0x722050c0a101f9)))))) (q (q (q (q (q (w 0x30409d81890666 0x95c140833105b6 0xd7c085828681fb 0xeb61b583988667) (w 0x15020c2c2bb0309 0x3cc17041898312 0xec6163803c875f 0x762018c03102c5)) (q (w 0xe0a080030136 0x29a04dc069068d 0xa5420743478056 0x9841498355046a) (w 0xc9e1438326852b 0x14121d9c49b08d5 0xbbc08143bb857a 0x30e06480c28207))) (q (q (w 0x326117823109f1 0x8be1ae835b0485 0x90a118c0710369 0x99c177c22f0442) (w 0x95c1b184be8783 0x7cc01e43c38662 0xd5418141f383ea 0xd541d443c5846a)) (q (w 0x22421343c7846a 0x43606a810c8113 0x4740de812d0295 0x9940e48215000e) (w 0x1314237827904fe 0x1c421680df02b2 0x79c102810d0382 0xe44132816a825b)))) (q (q (q (w 0xbfc0da414b80e2 0xb720b5c0710342 0x12b415b80cd02b2 0x11840f08401040a) (w 0x704096842d02d6 0x4b408684a6825b 0x2aa086c49100da 0x1c40a5827d09ae)) (q (w 0x814066842d01aa 0x79c0e0806d021a 0x4b61a78568821b 0x33a091c0710245) (w 0xa741a440cf8346 0x4b406e414b821a 0x5ae2558348825b 0x11f20f0c33d05ed))) (q (q (w 0x4fc0e9429d825e 0xa1c1b38398827f 0xab41e3822285bb 0x11840ee846c85ff) (w 0x98c22641bd837a 0xa1c1cc434f88d6 0x56c0e780a88793 0xbc03781190256)) (q (w 0x46618f82f6805f 0x115c22f815b867e 0xa4c24540b5816a 0x77410283bf01be) (w 0x158c0cc80b508c2 0xfe410a8391001e 0x1c01684730ad2 0x3140d081a3034a))))) (q (q (q (q (w 0x128c0b140b58552 0x158c10a84d70256 0x15a41fc8011000e 0x6940d1802d08e6) (w 0x73e1cf80c5016a 0xe7e06680d50155 0x4409581e102c5 0x85422b831f09ae)) (q (w 0x15a42b1845f07f2 0x11cc0d181a5000e 0x4606281a1005a 0xe8a05ac0b5039e) (w 0x23c05d80ff0072 0x122c05580a90526 0x4340ee83bf0396 0x66415480b508c2))) (q (q (w 0x3c0d0838b070a 0xfe410a84d70722 0x21c0d280070ac6 0x7fc01684730ad2) (w 0x42007c0c50346 0x85422b831f03fa 0x15a42b1845f07f2 0x68c0d280070342)) (q (w 0x460168473018a 0x440a582ed08c1 0x69400385630342 0x68c01684730ad2) (w 0x124a007c00f018a 0x85400784d7073e 0x1c2b4856307f2 0xb423981a3034a)))) (q (q (q (w 0x774230400f818a 0xe611a83a28023 0xa2a047c03f0259 0xb72054c29b058e) (w 0x2d617481f3045e 0x2ee14984890605 0xa8422683bf0845 0xb84172819f046a)) (q (w 0x7cc0f8825d0886 0x50c21140c583b6 0x436015803c81ff 0x4b626381670405) (w 0x137a0a1c09703a9 0x7dc09f414b85da 0x7e40a1413f807e 0x79c0474143807e))) (q (q (w 0x3c401e416783b6 0x149412e80b4833f 0xf205ac28706ee 0x31a04bc157012e) (w 0xfc1cb839906aa 0x83416c8374818f 0x68e0f883a282af 0xa018c2c50061)) (q (w 0x1bc0034003834e 0xa7c05a406580ca 0x3d40f8821e816b 0x64c15e80b4834b) (w 0x3a616380e8816b 0x7ec01280fd0695 0xfc0fb83ac81fb 0x73e1338280834f))))))))) (q (q (q (q (q (q (q (q (w 0x50c09f810d0155 0xc04c8006821b 0xfc00141f9807e 0x2ac03781f88007) (w 0xf401580f3068e 0x1be221813f0286 0x3a2079c3490859 0x644121403b8076)) (q (w 0xd941e340e9830a 0x13405041f986b6 0x90c1ae80c305be 0x984149836903f2) (w 0x92a026c235052a 0xd9412181c9031a 0x28409d804701d2 0x11e14082570182))) (q (q (w 0xb6a050c03f0021 0x96a061c3510276 0xa341a882430102 0xd541e3838906ba) (w 0x2060fc829b046a 0x56426281c904fd 0x95c02382da81d3 0xa1c188404782b2)) (q (w 0x76c0d883968393 0x66c1df807b0363 0xa1c01d818883ff 0xe941d9403b84ae) (w 0x11d405b84708407 0xbdc19e81fb0392 0x50c09f803c816f 0xaec0c682ee827f)))) (q (q (q (w 0x2de05b83190392 0xa9412b80c30599 0x99c05b40c38256 0x2b607b80ac816f) (w 0xa1c01e82250151 0x30c04080ad06d6 0x2dc133829b046a 0x206232808908f2)) (q (w 0xea054c2870669 0x70411b403b84ce 0x2240408479015b 0x1c406c408188ca) (w 0xc6c2928242816f 0x8841748287057a 0x38c020812c8187 0x66c18c807d08e2))) (q (q (w 0x91c11780c280fb 0x11d403e81c90152 0x3f203ec12b0446 0x89417740a98542) (w 0x8d41e281f906d2 0xa8423c80a900fa 0x99c22384650102 0x109c0e08479046e)) (q (w 0x2a6021842480fb 0x1ba06cc07104f1 0x3c13180b70086 0x5c29f844c80df) (w 0x11242048267009a 0x1bc06a8263010e 0x13400b80a481ef 0x59c22b840904ce))))) (q (q (q (q (w 0x81c0f181dd01ee 0x1bc06a81cb01a2 0x99c0234017810e 0x5e043801700de) (w 0xc6419381330185 0xee41cd826703fa 0x1c41d2833f0446 0x98c23c8017088e)) (q (w 0x73a023c08108ca 0x854003810501ce 0x36413f8265023a 0x1c4023815901d2) (w 0x11941318447001e 0xca406140478102 0xee401a839b08e2 0x5f40bf818101a2))) (q (q (w 0x99c06a8223040e 0x62416382da80df 0x29612b8267050e 0x294068c31905ed) (w 0x99c026806f02b2 0x20400b833f008e 0x119403e808708f2 0x11e24d848a802f)) (q (w 0x113c05b8267009a 0x366043800f04c6 0x202073c1670021 0x119403e801701b2) (w 0x4dc292800481b3 0xccc0da811d026a 0x98c227807104ce 0x20403e800f002e)))) (q (q (q (w 0x30a002c47908ca 0x30e133817d0306 0xfc06181b10401 0x120c1118333037a) (w 0x122c03d8267010e 0x89c00a82388187 0x5641988257014a 0x134245807b0186)) (q (w 0x36400280d504ce 0x21c23c8081002e 0x161a4846500fa 0x90a00bc03f0345) (w 0x6440c282e10276 0x8340fa81f304ba 0x83203ec18f053e 0xdac1e1408181ea))) (q (q (w 0x108c25a807c814b 0x6fc1c181f301f6 0x14c055407d8386 0xa9a029c02b068e) (w 0xf0c25a82e5018a 0x7c414f805304ba 0x8d41c181f301f6 0x11e400281c3037e)) (q (w 0xa9c2a580c480a7 0x14c12e83c305ca 0xa7c0df81c300fa 0xe0c0f980fb08f2) (w 0xb82029c005046a 0x7cc14f80fb04ba 0x1132029c053000a 0x42415b823501fe)))))) (q (q (q (q (q (w 0xdac1cb833f039a 0x1414f834480fb 0x55c09d83508157 0x2ac075836b072e) (w 0x2ae0028193053e 0x2ac10f807d01d5 0x14c14f81bf0386 0x14e23c8005016a)) (q (w 0xefc2458235075d 0x70c216829f04ba 0x14c0df844f0336 0xe8400281f303b6) (w 0x10b40df844f03e2 0x1f602980050386 0x2060c9829f0101 0x20201cc3550071))) (q (q (w 0x113c216807d0a96 0x14c00281bf0386 0x3b409f40058692 0xba41e44053821a) (w 0x4fc10a801280fb 0xa8c13c839109ce 0x1362001c00300d2 0x11aa009c053005e)) (q (w 0xcf412a402f813e 0x83c239408185ae 0x1a40098442813f 0x78c11681d68027) (w 0x2ae07080d3025a 0x102a009c0430025 0x4c05580b5876e 0x2e420440ab85ee)))) (q (q (q (w 0x12ac25b80e102d2 0x2e615880db0686 0x109c05c81c10155 0x11c400184548157) (w 0x4c05a84cf0007 0x102205ac2f70382 0x12ac0b480d306b2 0x2e615880db040e)) (q (w 0xbec21380ab016a 0xe25080028157 0xc7c00182f5085d 0xc8a001c1c10026) (w 0xac4143812b0102 0xc6418b800301b6 0x2a2009c23b0007 0x4c2114081859e))) (q (q (w 0x2ac18c80030102 0x1194002847905f6 0x2dc0e2400388fa 0xb4239800f010e) (w 0x11940018005008a 0x37c07382048027 0x11cc0098263089e 0x142328003005a)) (q (w 0xce40a740038296 0xe4c0ea81d903ee 0x119a009c03f0132 0xcfc04f402d805e) (w 0xba4009402f88da 0x41c08e81cd04ca 0x114c0d080cf036a 0xbc038833f0942))))) (q (q (q (q (w 0x11e4236854d088a 0xa009c003000a 0x512017c479015a 0x2542134081857e) (w 0x1c40ad847108de 0x25619f820f08e6 0x8da04fc31903f9 0x26408e4095812a)) (q (w 0x81400881b503de 0x113c03880df001e 0x254216817b04c6 0x1423c8013005e) (w 0x11e2008c14b0006 0xb2a009c003046e 0x2040c481770192 0xea40b080cb007a))) (q (q (w 0xcc4174828700fa 0x34204ac2ed05d6 0x11cc04a809989a6 0xbac17681c10642) (w 0x27e04f847c812b 0x76c15b80a10755 0xba406d84ab05a6 0x6c04540a18646)) (q (w 0x12ac0f2807b06de 0x10b424584bb0302 0xa1c04080a10562 0x36c1908473013e) (w 0xcfc23e401b8452 0x254017801b0103 0x11e400980110006 0xcfc1914013800a)))) (q (q (q (w 0x1f40ed816a8037 0x26417682eb0022 0x1f623c82eb05da 0x22e24180450851) (w 0x1f404580810231 0x440018479005e 0x11b2009c013000a 0x44001814b0036)) (q (w 0xe009800508f2 0x3040cf40118386 0x7c40d3820d0746 0x1d2009c367007e) (w 0x74c0638097028e 0x8341c2840d01e2 0xd9c0f8803f0026 0x6fc001402f8326))) (q (q (w 0x1f6284800280eb 0xc01784a10885 0x1f42278479067e 0x113a040c00502de) (w 0x1423c807d0036 0x6e03a808102de 0x4fa03ec07d08f9 0x4c1a2838501e2)) (q (w 0x109a009c1f106ce 0x7c422a40118022 0x2060c78367041a 0x90c16481ff08b5) (w 0x61410583970026 0x63c1b38375031a 0x3c4072803d06d6 0xe5c15b82d5049a))))))) (q (q (q (q (q (q (w 0x3c4105803d06d6 0x67404080cd01ca 0x4400d800306ce 0x12001c00500fa) (w 0x1f4001801109e6 0xe8a001c075088e 0x161aa835d0592 0xa7419f84f70005)) (q (w 0x152c216401188f2 0x6e284842c8027 0x11aa01ec05b04e5 0x9c202dc09d038e) (w 0xd7c085407582ea 0x119c0a4809105f2 0xc036801108da 0xb203ec1c308f2))) (q (q (w 0xae4036807d0386 0x4bc236402d8006 0x1f409e801a80fb 0x66c001806d005a) (w 0xb61ca846c8037 0x46423c40818386 0x44178842c8117 0xcf401680810a16)) (q (w 0xc036801b0116 0xf4018838c8037 0x11142138149022e 0xb6008843b08da) (w 0x113a018c01105e1 0x130c0168031037e 0x11cc001806d0036 0x6c2ad80028037)))) (q (q (q (w 0xb619e81108037 0x942018c34908f9 0xa4c0dd836304a6 0x66c202403d857a) (w 0x22e00183490103 0x76c195808500cd 0x88c04e83130886 0xc15e803d089a)) (q (w 0xf61b180110256 0x20c1c2837f03a5 0x110c0c381ed010a 0xd8c0088293038e) (w 0x126c22640678006 0x6fc01e822500ce 0xc404581bf0846 0xf0c1e6836c807b))) (q (q (w 0xc41ce803d02b2 0xf60e183630006 0x8ec22180430889 0x14c402d845280cf) (w 0x15402880a680b7 0x72c05d840f09ae 0x11940f481e7056e 0x8941308293073a)) (q (w 0xaba028c003084e 0xd7c03b85550252 0x79c15b8195081e 0x19c025846503d2) (w 0x9841498003073a 0x4402882e7057a 0x48c167805a80ab 0x44149805100aa))))) (q (q (q (q (w 0x1a028c003084e 0x1cc0a984f7005a 0x111c08b80b700b6 0x441d98263001e) (w 0x4ac0288003084e 0xb601e80310022 0x6541af81e106e5 0xc23c831903ce)) (q (w 0x156298812280a3 0x4ac119805108c9 0x14619882570022 0x154213849b069d) (w 0xb40ac805108ca 0xc01e8011084e 0x105c223402d8062 0xc40e08003007b))) (q (q (w 0x77c239402d805a 0x1b40b98003005a 0x70c028c02d0006 0x16e1a4844e80ab) (w 0x154033c50b01e5 0x77c001405580b6 0x14602881bf00aa 0x14402ac02d08e5)) (q (w 0xb4036846480a3 0x19a039c003037e 0x16e039805b0386 0x440398063088d) (w 0x16e02d805101ea 0xc016806d02e6 0x2407781c480c7 0x111402880110876)))) (q (q (q (w 0x1cc016806d00b6 0x2602a800300c6 0x5c200dc26b0036 0xb622380dd00e2) (w 0xdf4280819b0096 0xc00d84730022 0x66c0a0802c8097 0x1304083837d02ba)) (q (w 0x63c23c801b08e6 0xcf4280804b0022 0xc6417b8003073a 0xc1ce84790096) (w 0x12e0ce8454805b 0x44178802d08f9 0x3c05b8446805b 0x11cc008842704c6))) (q (q (w 0x70401684650036 0x46001829d007a 0xc00885510539 0x2617980038012) (w 0xa008c2770005 0xcdc001401b861e 0xdc18d83c0805b 0xc174828304da)) (q (w 0x1461978002807b 0xa02ac2130005 0x47c001405b8422 0x19e196800280c7) (w 0xa036c1b70005 0xc040014073860e 0x20e10d800280ef 0xa042c2fd0005)))))) (q (q (q (q (q (w 0x484001408b869a 0x2561a080028123 0xa004c0090901 0xc14001409789fe) (w 0x2761d380028133 0xa04fc3570005 0x8400140a18842 0x29e1c080028043)) (q (w 0xa054c0bf0005 0x86400140ab8ac2 0x2d62788002815b 0xa05bc2910005) (w 0xa4001407980f2 0x2ee0b280028053 0xa05fc30d0005 0x45400140c18506))) (q (q (w 0x31613a80028187 0xa027c04f0005 0xa3c00140c784d2 0x32e14480028193) (w 0xa066c2450005 0xaac00140cf824e 0x366171800281a3 0xa06dc1250005)) (q (w 0xd4c00140dd8a22 0x38608d800281bf 0xa072c10f0005 0x24c00140e78226) (w 0x3600680028127 0xa035c06b0005 0x65c00140e98a36 0xde01b800281db)))) (q (q (q (w 0x262001c1310005 0x2660568243031a 0x2fe27b833d017d 0xf41e081f90445) (w 0x3b4060803704ce 0x1c413e403d857a 0xe4c22380bb0aa2 0x30420281990336)) (q (w 0xb9c0dc8455076a 0x2ee24d847504c2 0x3c23281f105b9 0x98405d803f0726) (w 0x126c22a847505ce 0x2ee21380c10372 0x2fc08380630611 0x119201ec0bb007a))) (q (q (w 0x11d4192800f0a12 0x11f406780c10572 0x11f41a48427007a 0xf423e814b007a) (w 0x2060408446807b 0xf205dc03d0382 0x6a419240bf85a2 0x1ac04b824f0446)) (q (w 0xaf406082ad007a 0xfe01f82e9050e 0x32412180850675 0x18403f827b0592) (w 0xc94081814d0356 0x8bc111829704c2 0xaf401b82ad055e 0xba401e80c1050e))))) (q (q (q (q (w 0x2fc0d6803f00d6 0x4bc00d80bb007a 0x27405881628037 0xf600d82fa806f) (w 0xf201fc0af08d9 0x30405040618a12 0x16e02d807280d7 0x6c03fc01d08c9)) (q (w 0xf601e806b00c2 0xb02030c1d10581 0xd8c0a8406b807a 0xaf4227839d043e) (w 0x3ca042c03d01ea 0xa6427b848b00ba 0x87c1b1825704a2 0x2140e1833d057a))) (q (q (w 0x17601e80f500d6 0x122c07981eb08c1 0xcf4128829909ee 0xaf41b182570582) (w 0x70c02e84470336 0x2bc232405d807a 0x17600d805d00d7 0x111c042c01b08d1)) (q (w 0xee01e805d0076 0xd8c10f82850775 0x11f407a84f7067a 0xb9c226405d807a) (w 0x108c221849b0166 0x17415e80850182 0x17600d806b0386 0x304143826705fd)))) (q (q (q (w 0x334117406b85d2 0x1ac060828704ce 0xaf401d805d00d7 0x1b41bc403b807a) (w 0x1761b18257031e 0x111c01d851f08e5 0x1b401b403b8036 0x1e406383c0806f)) (q (w 0xaf4133806b04ae 0xb401d406b850e 0x6c0df803e805b 0xf4035803b005a) (w 0x121a00dc03d0692 0xee283802d856a 0x31413e809109cd 0x34403280d100aa))) (q (q (w 0x1440c6805a807b 0xf4239403f81c2 0x16e1c3809e807b 0xf4293808d0859) (w 0x1a406e403d837e 0x70c01e40658546 0x176028805c807b 0x4ec1388179043d)) (q (w 0xf0c055809505c2 0x6c12b83630582 0x111a01ec03d01ea 0x6fc01e80110076) (w 0xf4009844e8023 0x1ec00a80bc8077 0x13cc10b844d049a 0x5600d805501ae)))))))) (q (q (q (q (q (w 0xef4083833d00e5 0x54211819b035e 0xf400880550562 0x164137401180a2) (w 0x17c22040158562 0x4401680150846 0x70c0df803b007a 0x154028800c8023)) (q (w 0x44030400d8546 0xd6c02d8242802b 0x9640f980050072 0x4414f8299046a) (w 0xb8401183b0800b 0x84075808b0066 0xa7c01e80a50582 0x89c008825700ba))) (q (q (w 0x1600a801b000a 0xea008c01101f1 0x142400881bf000a 0x4040138138800b) (w 0x58c041815d0056 0x1403680b701c2 0xda008c01b0326 0x140c780e100ce)) (q (w 0x862848080802b 0x52011c26b0029 0x122008c0670022 0x1dc12f836b0006) (w 0x38401480df06e2 0xd9c0c7806d00ce 0x140108011005a 0x110c15b80168007)))) (q (q (q (w 0x108c1b384bd0a7a 0x8c0014011889e 0x11f4017804a8007 0xe22380030042) (w 0x11341bd80e3077d 0x108c0088355092a 0x6c002844f0892 0x4c2798426800b)) (q (w 0x70c0108003000a 0x69402540038a12 0x142a58426800b 0xe0018021088e) (w 0x70c001850908f9 0x160e28003837e 0x6d2008c00308c9 0x3c038801380c6))) (q (q (w 0x109c0028011008a 0x5e001807d002b 0x18c23e80c302d9 0x109c00a8017001e) (w 0x15a41014015800a 0xc27b833d016a 0x11b4002842700ce 0x5e00180150692)) (q (w 0x3c0f381cb0461 0x5c0028063084e 0x5c0448464802f 0xacc04c40178006) (w 0x56407380db0ad2 0x8608b80550196 0x4400780130009 0x1152007c00500e2))))) (q (q (q (q (w 0x72c0ed808f0086 0x440078017000a 0x8941e280468027 0x540108013002e) (w 0x4e00d800501b2 0xe8c053833d00dd 0x24c11782430276 0x140318067009e)) (q (w 0x72c0ed820702fa 0x3b400b8267009a 0x3c00880d50026 0xc2002c003002a) (w 0x2242138005002a 0x3e04380058022 0x142a8809b0ad9 0xe3c02984568027))) (q (q (w 0x2407080770086 0x26002806d001a 0x8ac12684e50651 0xc7403680670256) (w 0x4400980090036 0xd2004c0110172 0x34c051830b0082 0x62006c01b063a)) (q (w 0x34238400f801e 0x24009800500ca 0x554191400d8022 0x12541a1837b035e) (w 0x44004800d088e 0x15c25284468013 0x70400240098012 0x4bc23e8009001b)))) (q (q (q (w 0x32405682b28013 0x2410482a101d2 0xc22004c067000a 0x111c18a8009020e) (w 0xc03f8009801a 0x2c16181388007 0x1400d80e1003e 0x9c401280e48017)) (q (w 0x1411e8241043a 0x1d2009c0090036 0x2c410e815f047e 0x90a00ac0090036) (w 0x4c00a803f0152 0x62c014837304ce 0x2dc001800b000e 0x1b403380e10256))) (q (q (w 0x8d411340038012 0x95c15281b305b6 0x16002801b04ce 0x28c007824906c1) (w 0x2bc238831d0616 0x2bc00280090036 0x4400e80058012 0x2ba001c0090006)) (q (w 0x62c01440078012 0x1c1338009016e 0x4400e80030002 0x4400e80050012) (w 0xd0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2479771 : (runProg 5 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h92 h94 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1627 u28 28) u30 30) u160 160),Z3446,(R u65 Z21 65)⟩,⟨Z526,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4108,Z526⟩,⟨(R u65 Z849 65),(R Z2589 u122 122),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1196,(R u121 Z2936 121),Z1196,Z1196⟩⟩,⟨⟨(R u84 Z183 84),Z1799,Z3868,(R u84 Z183 84)⟩,⟨Z652,Z2262,Z652,Z652⟩,⟨(R u84 Z906 84),(R u120 Z2674 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z1268 121),(R u57 Z3118 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1901 101),Z4016,(R u7 Z341 7)⟩,⟨(R u71 Z740 71),Z2411,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1054,(R u120 Z2780 120),Z1054,Z1054⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z3205 u110 110) u122 122),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩⟩,⟨⟨Z470,(R u121 Z2093 121),Z4063,Z470⟩,⟨Z778,(R Z2485 u110 110),Z778,Z778⟩,⟨(R Z1127 u94 94),(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1557,(R u120 Z3292 120),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1637 92),Z3545,(R u65 Z63 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2217,Z4139,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z882,Z2594,Z882,Z882⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u121 Z2940 121),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z285,Z1818,Z3948,Z285⟩,⟨(R (R Z703 u94 94) u110 110),(R u101 Z2317 101),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z917,(R u120 (R u84 Z2680 84) 120),Z917,Z917⟩,⟨(R u121 Z1280 121),(R u121 Z3138 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1938 101),Z4022,(R u71 Z367 71)⟩,⟨(R u71 Z749 71),Z2420,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1062,Z2786,Z1062,Z1062⟩,⟨(R (R Z1470 u30 30) u157 157),(R (R (R Z3210 u94 94) u110 110) u122 122),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z479,(R u121 Z2106 121),Z4070,Z479⟩,⟨Z791,(R u121 Z2519 121),Z791,Z791⟩,⟨(R u7 Z1137 7),(R u120 Z2839 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u27 Z1565 27),(R u120 Z3304 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1750,Z3754,(R u65 Z71 65)⟩,⟨(R u92 Z592 92),Z2221,Z4156,(R u92 Z592 92)⟩,⟨Z895,Z2642,Z895,Z895⟩,⟨(R u120 Z1224 120),(R u121 Z2944 121),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z293,Z1849,Z3962,Z293⟩,⟨(R u7 Z713 7),Z2345,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z969 u67 67) u91 91),(R u120 (R u84 Z2692 84) 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z3149 121),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z415 65),(R u120 Z2049 120),Z4033,(R u65 Z415 65)⟩,⟨Z764,Z2450,Z764,Z764⟩,⟨Z1076,(R u120 Z2793 120),Z1076,Z1076⟩,⟨(R Z1494 u94 94),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1494 u94 94),(R Z1494 u94 94)⟩⟩,⟨⟨Z485,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u33 Z4079 33),Z485⟩,⟨Z798,(R u121 Z2532 121),Z798,Z798⟩,⟨(R u71 Z1167 71),(R u120 Z2907 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1583,Z3353,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1755,Z3824,(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨Z631,Z2254,Z631,Z631⟩,⟨(R u84 Z902 84),(R u60 Z2649 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1235,(R u121 Z3039 121),Z1235,Z1235⟩⟩,⟨⟨(R u71 Z321 71),Z1869,Z4001,(R u71 Z321 71)⟩,⟨(R u7 Z725 7),Z2388,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1019 84),(R u101 Z2745 101),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z452,Z2055,Z4056,Z452⟩,⟨Z772,Z2470,Z772,Z772⟩,⟨Z1121,Z2797,Z1121,Z1121⟩,⟨(R Z1498 u94 94),Z3260,(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨(R u27 Z499 27),(R (R Z2166 u110 110) u122 122),(R u33 Z4091 33),(R u27 Z499 27)⟩,⟨Z803,(R (R (R Z2563 u49 49) u58 58) u178 178),Z803,Z803⟩,⟨(R u71 Z1175 71),(R u120 Z2911 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1595,Z3385,Z1595,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3469,(R u65 Z22 65)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4112,(R (R Z540 u67 67) u91 91)⟩,⟨(R u65 Z851 65),(R Z2591 u122 122),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2937 121),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3942,(R u84 Z186 84)⟩,⟨(R (R Z675 u30 30) u142 142),Z2264,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,⟨Z907,Z2676,Z907,Z907⟩,⟨(R u121 Z1270 121),(R u121 Z3132 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4018,(R u7 Z342 7)⟩,⟨(R u71 Z742 71),Z2414,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1056,(R u120 Z2781 120),Z1056,Z1056⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z3206 u94 94) u122 122),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩⟩,⟨⟨Z472,(R u121 Z2096 121),Z4064,Z472⟩,⟨Z780,Z2486,Z780,Z780⟩,⟨(R Z1128 u94 94),(R u120 Z2833 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u27 Z1558 27),(R u120 Z3298 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1638 92),Z3548,(R u65 Z68 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2218,Z4145,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z891 84),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u84 Z1220 84),(R u121 Z2941 121),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨Z287,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3951,Z287⟩,⟨(R (R Z704 u94 94) u110 110),(R Z2325 u110 110),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z944 84),(R u120 Z2685 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1282 u91 91),(R u121 Z3142 121),(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1957 u110 110),Z4025,(R u71 Z368 71)⟩,⟨(R u71 Z751 71),(R Z2430 u103 103),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1067,(R u120 Z2790 120),Z1067,Z1067⟩,⟨(R (R Z1472 u30 30) u157 157),Z3211,(R (R Z1472 u30 30) u157 157),(R (R Z1472 u30 30) u157 157)⟩⟩,⟨⟨Z481,Z2117,Z4071,Z481⟩,⟨Z794,(R u121 Z2523 121),Z794,Z794⟩,⟨(R u7 Z1139 7),(R u120 Z2841 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u27 Z1566 27),(R u120 Z3305 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨Z87,Z1752,Z3756,Z87⟩,⟨Z599,Z2250,Z4157,Z599⟩,⟨Z897,Z2643,Z897,Z897⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R u121 Z2945 121) u122 122),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1865,(R u33 Z3966 33),(R Z298 u69 69)⟩,⟨(R u7 Z714 7),Z2348,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 Z2729 101),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z3150 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z418 65),(R u120 Z2051 120),Z4050,(R u65 Z418 65)⟩,⟨Z768,(R (R (R Z2458 u44 44) u64 64) u176 176),Z768,Z768⟩,⟨Z1080,(R u120 Z2794 120),Z1080,Z1080⟩,⟨(R Z1495 u94 94),Z3257,(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨Z486,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),(R u33 Z4085 33),Z486⟩,⟨Z799,Z2541,Z799,Z799⟩,⟨(R u71 Z1169 71),(R u120 Z2908 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1588,Z3359,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z1758,Z3825,(R (R (R Z164 u2 2) u3 3) u20 20)⟩,⟨Z635,Z2256,Z635,Z635⟩,⟨(R u84 Z903 84),Z2650,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3105,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1870,Z4002,(R u71 Z330 71)⟩,⟨(R u71 Z733 71),(R (R Z2406 u39 39) u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1023,Z2748,Z1023,Z1023⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z453,(R u120 Z2056 120),Z4057,Z453⟩,⟨Z774,(R Z2482 u110 110),Z774,Z774⟩,⟨(R Z1123 u94 94),Z2798,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1553,Z3261,Z1553,Z1553⟩⟩,⟨⟨(R u27 Z503 27),(R Z2167 u122 122),(R u33 Z4093 33),(R u27 Z503 27)⟩,⟨Z804,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z804,Z804⟩,⟨Z1177,(R u57 Z2925 57),Z1177,Z1177⟩,⟨(R Z1600 u91 91),Z3386,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3472,(R u65 Z31 65)⟩,⟨(R (R Z544 u67 67) u91 91),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z4113,(R (R Z544 u67 67) u91 91)⟩,⟨Z859,(R Z2592 u122 122),Z859,Z859⟩,⟨(R u84 Z1209 84),(R u121 Z2938 121),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3944,(R u84 Z187 84)⟩,⟨(R (R Z701 u94 94) u110 110),Z2267,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z908,(R u84 Z2677 84),Z908,Z908⟩,⟨(R u121 Z1271 121),(R u121 Z3136 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1932 101),Z4019,(R u7 Z344 7)⟩,⟨(R u71 Z745 71),Z2415,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1058,(R u120 Z2783 120),Z1058,Z1058⟩,⟨(R (R u92 (R Z1443 u91 91) 92) u124 124),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R u92 (R Z1443 u91 91) 92) u124 124),(R (R u92 (R Z1443 u91 91) 92) u124 124)⟩⟩,⟨⟨Z473,(R u121 Z2100 121),(R u33 Z4065 33),Z473⟩,⟨Z787,(R Z2487 u110 110),Z787,Z787⟩,⟨(R u7 Z1132 7),(R u120 Z2834 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u27 Z1559 27),(R u120 Z3299 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1656 u94 94),Z3613,(R u65 Z69 65)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2219,Z4151,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z892 84),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u121 Z2942 121),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨Z288,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3958,Z288⟩,⟨(R u7 Z707 7),Z2341,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z947 84),(R u120 (R u84 Z2686 84) 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1288,(R u121 Z3143 121),Z1288,Z1288⟩⟩,⟨⟨(R u71 Z369 71),Z2011,Z4026,(R u71 Z369 71)⟩,⟨Z758,Z2435,Z758,Z758⟩,⟨(R Z1070 u69 69),(R u120 Z2791 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1487,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1487,Z1487⟩⟩,⟨⟨Z483,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4077,Z483⟩,⟨Z795,(R u121 Z2525 121),Z795,Z795⟩,⟨(R u7 Z1148 7),(R Z2858 u103 103),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1581,(R u120 Z3310 120),Z1581,Z1581⟩⟩⟩,⟨⟨⟨Z141,Z1753,Z3757,Z141⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z2251,Z4161,(R (R (R Z621 u5 5) u9 9) u45 45)⟩,⟨Z899,Z2645,Z899,Z899⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u121 Z3036 121),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1867,Z3978,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z722 7),(R (R Z2353 u38 38) u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u101 Z2736 101),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1339 u94 94) u122 122),Z3158,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R u120 Z2053 120),(R u33 Z4051 33),(R u65 Z424 65)⟩,⟨Z770,(R (R (R Z2460 u44 44) u64 64) u176 176),Z770,Z770⟩,⟨Z1089,(R u120 Z2795 120),Z1089,Z1089⟩,⟨(R Z1496 u94 94),Z3258,(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨Z490,Z2145,(R u33 Z4087 33),Z490⟩,⟨Z800,Z2554,Z800,Z800⟩,⟨(R u71 Z1171 71),(R u120 Z2909 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1589,Z3382,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z1760 u97 97),Z3854,(R u84 Z179 84)⟩,⟨(R Z647 u69 69),Z2258,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z904 84),(R u60 Z2655 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z1242 57),(R u57 Z3106 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1891 101),(R u33 Z4003 33),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z736 71),(R (R Z2408 u39 39) u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),Z2753,(R (R (R Z1046 u5 5) u17 17) u53 53),(R (R (R Z1046 u5 5) u17 17) u53 53)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z456,(R u120 Z2057 120),Z4058,Z456⟩,⟨Z775,(R Z2483 u110 110),Z775,Z775⟩,⟨(R Z1124 u94 94),Z2799,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u27 Z1554 27),Z3262,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z2168 u110 110) u122 122),(R u33 Z4099 33),(R u27 Z512 27)⟩,⟨Z805,Z2586,Z805,Z805⟩,⟨Z1182,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z1182,Z1182⟩,⟨(R Z1604 u91 91),Z3388,(R Z1604 u91 91),(R Z1604 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3522,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z546,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),Z4138,Z546⟩,⟨Z864,(R Z2593 u122 122),Z864,Z864⟩,⟨(R u84 Z1213 84),(R u121 Z2939 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u33 Z3946 33),(R Z189 u67 67)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2273 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z910,(R u120 Z2679 120),Z910,Z910⟩,⟨(R u121 Z1279 121),(R u121 Z3137 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1934 101),(R u33 Z4020 33),(R u71 Z362 71)⟩,⟨(R u71 Z746 71),Z2418,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1060,Z2784,Z1060,Z1060⟩,⟨(R (R Z1469 u30 30) u157 157),(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z476,(R u121 Z2102 121),Z4067,Z476⟩,⟨Z788,(R u121 Z2516 121),Z788,Z788⟩,⟨(R u7 Z1135 7),(R u120 Z2837 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u27 Z1560 27),Z3300,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1749,Z3743,(R u65 Z70 65)⟩,⟨Z573,Z2220,Z4152,Z573⟩,⟨(R u84 Z894 84),Z2641,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 Z1223 120),(R u121 Z2943 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z290,Z1845,Z3959,Z290⟩,⟨(R u7 Z710 7),Z2342,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z950 84),(R u84 Z2689 84),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z3144 121),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z386,Z2029,Z4032,Z386⟩,⟨Z761,Z2439,Z761,Z761⟩,⟨(R Z1072 u69 69),(R u120 Z2792 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1490,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1490,Z1490⟩⟩,⟨⟨Z484,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4078,Z484⟩,⟨Z797,(R u121 Z2529 121),Z797,Z797⟩,⟨(R u71 Z1163 71),(R u120 Z2906 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1582,Z3328,Z1582,Z1582⟩⟩⟩,⟨⟨⟨Z159,Z1754,Z3823,Z159⟩,⟨Z628,Z2253,Z4167,Z628⟩,⟨(R u84 Z901 84),Z2647,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u120 Z1228 120),(R u121 Z3037 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1868,Z3979,(R u71 Z320 71)⟩,⟨(R u7 Z723 7),Z2382,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u101 Z2742 101),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u27 Z1358 27),Z3166,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨Z440,(R u120 Z2054 120),Z4053,Z440⟩,⟨Z771,(R (R (R Z2461 u44 44) u64 64) u176 176),Z771,Z771⟩,⟨Z1112,Z2796,Z1112,Z1112⟩,⟨(R Z1497 u94 94),Z3259,(R Z1497 u94 94),(R Z1497 u94 94)⟩⟩,⟨⟨Z493,(R (R Z2164 u110 110) u122 122),(R u33 Z4089 33),Z493⟩,⟨Z802,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z802,Z802⟩,⟨(R u71 Z1172 71),(R u120 Z2910 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1594,Z3384,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z1761 u97 97),Z3866,(R u84 Z181 84)⟩,⟨(R Z651 u69 69),Z2260,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z905 84),(R u60 Z2661 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z3112 57),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1892 101),Z4011,(R u7 Z340 7)⟩,⟨(R u71 Z739 71),Z2409,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1051,Z2771,Z1051,Z1051⟩,⟨(R u92 (R u84 Z1431 84) 92),Z3186,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩⟩,⟨⟨Z459,(R Z2059 u103 103),Z4059,Z459⟩,⟨Z777,(R Z2484 u110 110),Z777,Z777⟩,⟨Z1125,Z2806,Z1125,Z1125⟩,⟨Z1556,Z3263,Z1556,Z1556⟩⟩,⟨⟨Z523,(R (R Z2169 u110 110) u122 122),(R u33 Z4101 33),Z523⟩,⟨Z809,(R Z2588 u122 122),Z809,Z809⟩,⟨Z1184,(R u121 Z2935 121),Z1184,Z1184⟩,⟨Z1606,Z3390,Z1606,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479771 ok2479771)
