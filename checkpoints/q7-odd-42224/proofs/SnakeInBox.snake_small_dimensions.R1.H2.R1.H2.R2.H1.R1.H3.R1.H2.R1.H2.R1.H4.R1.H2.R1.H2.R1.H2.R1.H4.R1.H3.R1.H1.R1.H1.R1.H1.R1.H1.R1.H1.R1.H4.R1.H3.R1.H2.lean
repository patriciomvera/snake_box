import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2469455 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 12214460470) (lf 141841429446662) (lf 141841429446662)) (lf 16040452267) (lf 1761367) (lf 2056315)) (node (node (lf 14026940553) (lf 131955757547606) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651925158) (lf 8265145767599913156766) (lf 1157564759124213952)) (node (lf 14966841503) (lf 105015911309471) (lf 827433) (lf 3408193)) (node (lf 3288670247) (lf 876635) (lf 1974385) (lf 3506559))) (node (node (node (lf 882795696314450053) (lf 125356808634426) (lf 882795696314450053) (lf 882795696314450053)) (lf 91882494582086001678942224) (lf 6510288983) (lf 17114816699)) (node (node (lf 14429708439) (lf 139654083887216) (lf 14429708439) (lf 14429708439)) (lf 105016045559979) (lf 123709890896033) (lf 3227913)) (node (lf 1335331) (lf 141300197744825) (lf 68726792478765) (lf 3359063)) (node (lf 10994736874783114616866) (lf 7315496973) (lf 1153054011731607728) (lf 1695879))) (node (node (node (lf 11342585993) (lf 1597519) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 68725987057755) (lf 9445872513900345131196)) (node (lf 102815008776339) (lf 138551351550138) (lf 15504007331) (lf 3178789)) (node (lf 3020234789) (lf 811075) (lf 132507057823917) (lf 3424613)) (node (lf 11068262641749675245580) (lf 1827023) (lf 2056439) (lf 100066832859176))) (node (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 53332690034775) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 69823216705583) (lf 61029808136231) (lf 3473717)) (node (lf 56628540137507) (lf 1630279) (lf 69826572574823) (lf 3424633)) (node (lf 3288719403) (lf 132506252353681) (lf 974951) (lf 105564659515436)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 103367511432038939215151174) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653868811560468630) (lf 53332690051161) (lf 3195139)) (node (lf 4362346513) (lf 140200551833775) (lf 7315742763) (lf 3178821)) (node (lf 101716705222823) (lf 1925325) (lf 7584194609) (lf 11543085063))) (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 6241869851) (lf 1711436586065690716)) (node (lf 7896026205551422750854) (lf 102816351084699) (lf 9445746397716005126304) (lf 3244303)) (node (lf 2886000675) (lf 106115288670369) (lf 68726792429645) (lf 3342681)) (node (lf 129204227498147) (lf 15906513101) (lf 974899) (lf 15033491552))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 8855301943827497287824) (lf 6510321741) (lf 9445872510601273245884)) (node (lf 102265185853586) (lf 35738356244535) (lf 7315693667) (lf 3326247)) (node (lf 95119098552483) (lf 1859779) (lf 139104127590605) (lf 3309933)) (node (lf 97318390292621) (lf 53331750395921) (lf 2056419) (lf 13087604776))) (node (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 34638307680279) (lf 69825498701855) (lf 141304359002353)) (node (lf 4228112407) (lf 96111964126363120197550110) (lf 135805189808295) (lf 3408183)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 3154468903) (lf 1794259) (lf 8523800663) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 103367511432038389123694614) (lf 8255266875)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 12986944728738600452128) (lf 3293443)) (node (lf 12953329823) (lf 9371810785588483047582) (lf 16846266603) (lf 3342663)) (node (lf 792726454291169416) (lf 1925339) (lf 132507192107185) (lf 12482723847))) (node (node (node (lf 1368199) (lf 13893107776) (lf 1368199) (lf 1368199)) (lf 97318390276241) (lf 14832853203) (lf 208915598770268)) (node (lf 12349341846) (lf 9224227824150619963546) (lf 6913040483) (lf 3211543)) (node (lf 11476983971) (lf 9445602264933595545776) (lf 132507057873125) (lf 3318163)) (node (lf 129205167022243) (lf 15906611405) (lf 811059) (lf 15436144742))) (node (node (node (lf 95117487743109) (lf 15436636262) (lf 95117487743109) (lf 95117487743109)) (lf 417827) (lf 139103322218715) (lf 14093884496544902398014)) (node (lf 221197) (lf 35738356211759) (lf 1099008066820260036) (lf 3244331)) (node (lf 125905692598437) (lf 15369609413) (lf 9298240007368016167116) (lf 3309935)) (node (lf 103915728511117) (lf 16174948557) (lf 1859763) (lf 123156577386536))) (node (node (node (lf 2214731785) (lf 16107823216) (lf 2214731785) (lf 2214731785)) (lf 11437512784544503578646) (lf 140202833862875) (lf 141304358904001)) (node (lf 10805829783) (lf 106115691405471) (lf 1108012517094375590) (lf 3359035)) (node (lf 127005875298467) (lf 114362498449544) (lf 132507192058031) (lf 3416479)) (node (lf 7449468967) (lf 14698569875) (lf 17114783975) (lf 126455380754476)))) (node (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 1108007568553951382) (lf 16980599003)) (node (node (lf 10671546515) (lf 131956831289446) (lf 10671546515) (lf 10671546515)) (lf 11585104751532957909034) (lf 141302345490653) (lf 3449251)) (node (lf 15100813457) (lf 175926223028272) (lf 9224444023324234498218) (lf 3293515)) (node (lf 1400875) (lf 7315529805) (lf 1153054011731837136) (lf 548871))) (node (node (node (lf 9731907717) (lf 126456722931776) (lf 9731907717) (lf 9731907717)) (lf 132503030833297) (lf 16846151899) (lf 139104664527037)) (node (lf 1269787) (lf 139101174472891) (lf 15504023779) (lf 3244315)) (node (lf 1351717) (lf 9445602263833815416992) (lf 130307900350637) (lf 3440993)) (node (lf 1417261) (lf 778319) (lf 2056437) (lf 16912539772))) (node (node (node (lf 647199) (lf 16913031292) (lf 647199) (lf 647199)) (lf 12550856883) (lf 139103322218701) (lf 141304358756543)) (node (lf 1279072873855795212) (lf 69823350956063) (lf 9003074083391570215076) (lf 3326257)) (node (lf 1026915284114751620) (lf 15369543813) (lf 9298226494919463764140) (lf 3539315)) (node (lf 8707709976289488486564) (lf 132505178579089) (lf 2072821) (lf 138549740404776))) (node (node (node (lf 5436219409) (lf 17047347326) (lf 5436219409) (lf 5436219409)) (lf 135802505339063) (lf 140202833862815) (lf 141304224555201)) (node (lf 12819095707) (lf 140200686117047) (lf 843877) (lf 3244351)) (node (lf 8486322024707295297670) (lf 647245) (lf 140203773452463) (lf 3359103)) (node (lf 12819243183) (lf 16376365266) (lf 16577781943) (lf 102266795671606))))) (node (node (node (node (node (lf 1106053) (lf 13893025846) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 52232775721043) (lf 8523849851)) (node (node (lf 11879587985) (lf 138552827412566) (lf 11879587985) (lf 11879587985)) (lf 9076653869361651925142) (lf 9371954918371161129118) (lf 1157564758318907584)) (node (lf 1318945) (lf 140200551866551) (lf 925737) (lf 3440961)) (node (lf 3288670245) (lf 12175328519692063703106) (lf 7584211053) (lf 3539327))) (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 97318524526761) (lf 189122443157590) (lf 16846250171)) (node (node (lf 14429905047) (lf 139654889193596) (lf 14429905047) (lf 14429905047)) (lf 103916399648923) (lf 1153045214564942032) (lf 3178765)) (node (lf 2617548835) (lf 141300197744801) (lf 68727060930661) (lf 3490135)) (node (lf 102816082665643) (lf 100344827939109294114897932) (lf 1153054011597390000) (lf 14362001415))) (node (node (node (lf 1187977) (lf 14362001475) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 6510321755) (lf 9445872513900345000124)) (node (lf 120407194820755) (lf 138551150198956) (lf 15772442787) (lf 3211559)) (node (lf 6778331173) (lf 1614019) (lf 139104396091597) (lf 3457381)) (node (lf 11068532859376786292772) (lf 1958095) (lf 2023651) (lf 102265856147496))) (node (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 837769598262853778) (lf 69825498701915) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 69823216705567) (lf 108203214782563297027211302) (lf 3506485)) (node (lf 88859811084653856798556166) (lf 12027664488512300269574) (lf 69826572574767) (lf 3449251)) (node (lf 3288719399) (lf 8855446076609906966672) (lf 974935) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 103367511432038939215151126) (lf 8523833451)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 106115288719529) (lf 53332690018385) (lf 3219847)) (node (lf 6509830161) (lf 140200551833759) (lf 7449960491) (lf 3227973)) (node (lf 101716168335497) (lf 1794255) (lf 62129722499121) (lf 11543830572))) (node (node (node (lf 581639) (lf 12885450816) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 6376087579) (lf 208915598884972)) (node (lf 12416458903) (lf 7010609527555859234970) (lf 1153045214564843680) (lf 3260687)) (node (lf 11208532131) (lf 141300197695649) (lf 68726792429613) (lf 3359067)) (node (lf 129205167038635) (lf 14832738501) (lf 1007715) (lf 15301640199))) (node (node (node (lf 3020038157) (lf 15301640259) (lf 3020038157) (lf 3020038157)) (lf 1466419) (lf 8389402717) (lf 2089087)) (node (lf 119857371898002) (lf 35738356244527) (lf 6778806309) (lf 3457321)) (node (lf 125905424130211) (lf 1613893) (lf 139104127590573) (lf 3211631)) (node (lf 130304007577771) (lf 62128917192721) (lf 2056403) (lf 11274936360))) (node (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 105784551419033653416149022) (lf 141304359002337)) (node (lf 6375596055) (lf 96114251522628260181950494) (lf 1108016365720846534) (lf 3424567)) (node (lf 127005338443943) (lf 14027382981) (lf 132507192090855) (lf 3219847)) (node (lf 4228243499) (lf 1728659) (lf 8523800631) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (lf 35737416605737) (lf 122609976533143) (lf 8255135803)) (node (node (lf 47832447049751) (lf 131956697071716) (lf 47832447049751) (lf 47832447049751)) (lf 105565532897448) (lf 12986944728738332016672) (lf 3326211)) (node (lf 15100813471) (lf 9371806279240076607646) (lf 15906726059) (lf 3162443)) (node (lf 828755251310133384) (lf 1053962173398220994) (lf 141303419363537) (lf 12483354682))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 132503030833321) (lf 16846135515) (lf 139105067180253)) (node (lf 12349259912) (lf 9224218816401005428890) (lf 7181475939) (lf 3227927)) (node (lf 12013854883) (lf 9445602264933595545760) (lf 139104396091627) (lf 3342687)) (node (lf 837765199746654370) (lf 8707854109071898083468) (lf 679987) (lf 16107044871))) (node (node (node (lf 112159850864772) (lf 16107044931) (lf 112159850864772) (lf 112159850864772)) (lf 3959873587) (lf 16980353243) (lf 14093884496544365527102)) (node (lf 761883) (lf 35738356211743) (lf 1099008066820260004) (lf 3309867)) (node (lf 125905424130181) (lf 13758931077) (lf 9298240007368016167084) (lf 3342703)) (node (lf 130304812916909) (lf 14027432081) (lf 1728691) (lf 125355600674856))) (node (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 11437512780695877238806) (lf 123710025195679) (lf 141304358772929)) (node (lf 12819112095) (lf 140200686117051) (lf 1108016365720617126) (lf 3391803)) (node (lf 127005875364007) (lf 13289160840) (lf 140203907735727) (lf 3441021)) (node (lf 7449600047) (lf 14832787653) (lf 17114783959) (lf 131952938975276)))) (node (node (node (node (lf 11074117765) (lf 13893058618) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 1108003719927611542) (lf 16980598971)) (node (node (lf 12282159251) (lf 138553901154406) (lf 12282159251) (lf 12282159251)) (lf 11585104751532957909018) (lf 123710025212065) (lf 3482023)) (node (lf 15101075617) (lf 175926223028256) (lf 1941613) (lf 3342667)) (node (lf 32438747504683) (lf 5436448781) (lf 1153054011731837104) (lf 1105987))) (node (node (node (lf 11342520453) (lf 131954281152576) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 14967070875) (lf 139104664395965)) (node (lf 3959676955) (lf 139100906021037) (lf 15772459235) (lf 3277083)) (node (lf 2751766563) (lf 565315) (lf 139104127639725) (lf 3490145)) (node (lf 59926403964965) (lf 909391) (lf 2007267) (lf 17046683655))) (node (node (node (lf 647215) (lf 17046683715) (lf 647215) (lf 647215)) (lf 12282388643) (lf 16980353229) (lf 140203773386943)) (node (lf 1302559) (lf 34638576148527) (lf 1099008066820014244) (lf 3375413)) (node (lf 1368103) (lf 15369609413) (lf 9298240007367613317292) (lf 3252619)) (node (lf 8707655931444491223180) (lf 16175079633) (lf 2007269) (lf 139649252048936))) (node (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 101717107859607) (lf 140202699612375) (lf 141303419248833)) (node (lf 14966579355) (lf 140200686117039) (lf 925799) (lf 3277119)) (node (lf 1384489) (lf 876621) (lf 8855513644349823500462) (lf 3383707)) (node (lf 16040468655) (lf 16376283332) (lf 16577650871) (lf 105565330604086))))) (node (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 52232775720983) (lf 8389615723)) (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 9076626847213796245654) (lf 9371950412022486253726) (lf 3162371)) (node (lf 4362346527) (lf 140200551866543) (lf 1925227) (lf 3522881)) (node (lf 10920688686960707141640) (lf 1679555) (lf 62129856946225) (lf 11274616839))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (lf 106114751783085) (lf 1794139) (lf 16846119099)) (node (lf 118209782145171) (lf 103916399583387) (lf 1013431976714698912) (lf 3162383)) (node (lf 2885984291) (lf 106115557171361) (lf 68727060930637) (lf 3211609)) (node (lf 129204361732267) (lf 14027432133) (lf 1007735) (lf 14362402902))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 8855234388183685070992) (lf 8389369947) (lf 9445872513899808129212)) (node (lf 120409073901723) (lf 138551351550124) (lf 8634112179769926238370) (lf 3227943)) (node (lf 6778363941) (lf 1630403) (lf 139104396091565) (lf 3359079)) (node (lf 11068532859376786243596) (lf 1712209) (lf 2023635) (lf 105564391079976))) (node (node (node (lf 1302663) (lf 15034081376) (lf 1302663) (lf 1302663)) (lf 20669939748) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 4228112411) (lf 69823216672815) (lf 127008828350631) (lf 3522869)) (node (lf 100616656707747) (lf 12027736546106338197510) (lf 69826438324327) (lf 3506553)) (node (lf 4228259887) (lf 1728595) (lf 974903) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 103367511405016791359471638) (lf 8523833435)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 12953526455) (lf 12986944728738600517712) (lf 3227907)) (node (lf 6510092321) (lf 7084410014100092207262) (lf 109412288176133265261609002) (lf 3211591)) (node (lf 6789194545579406164104) (lf 1794243) (lf 141303419363565) (lf 12214255623))) (node (node (node (lf 1122439) (lf 13087801408) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 208915598884956)) (node (lf 101165808402568) (lf 9224227824150620029098) (lf 1153045214430625952) (lf 3293455)) (node (lf 11476967587) (lf 141300197630113) (lf 68726792233005) (lf 3211615)) (node (lf 102816082649251) (lf 15906480325) (lf 1007699) (lf 15301927012))) (node (node (node (lf 5167751181) (lf 15302418532) (lf 5167751181) (lf 5167751181)) (lf 450611) (lf 8389369933) (lf 14093884496544902529118)) (node (lf 270363) (lf 35738356244511) (lf 7315693605) (lf 3522857)) (node (lf 125905692565667) (lf 178125984538690) (lf 130307497500845) (lf 3244399)) (node (lf 103915460059301) (lf 12396716465226540220432) (lf 2056371) (lf 13892911144))) (node (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 11437260579116744491030) (lf 105785658223678075989245982) (lf 141304359002305)) (node (lf 6375858207) (lf 106115691405495) (lf 1108016365720846502) (lf 3506487)) (node (lf 127005875314855) (lf 13356277897) (lf 140203907735787) (lf 3375485)) (node (lf 7449468971) (lf 14698602707) (lf 7986798647) (lf 123156845821996)))) (node (node (node (node (lf 873787397950718084) (lf 12482797626) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 1108007568553951430) (lf 17114833147)) (node (node (lf 1252030385236402182) (lf 138553766936676) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 1531963) (lf 12986944727638820388896) (lf 3350935)) (node (lf 123708011454623) (lf 1581121) (lf 16040943787) (lf 3195211)) (node (lf 828759099802173576) (lf 1679437) (lf 141303419347153) (lf 12885426183))) (node (node (node (lf 145136608681990) (lf 123158187999296) (lf 145136608681990) (lf 145136608681990)) (lf 106114751766673) (lf 14832853147) (lf 139105067180221)) (node (lf 101165808402568) (lf 9224227823600260169882) (lf 6778806307) (lf 3277079)) (node (lf 15235113123) (lf 9445602264933595480224) (lf 132507057873069) (lf 3375457)) (node (lf 1053937981860438178) (lf 663631) (lf 13651140118577370775602) (lf 16107233392))) (node (node (node (lf 112161729937549) (lf 16107724912) (lf 112161729937549) (lf 112161729937549)) (lf 3691405347) (lf 15101305037) (lf 14093884494345342271550)) (node (lf 270349) (lf 69823350956087) (lf 1062975421309026468) (lf 3522861)) (node (lf 125905692565637) (lf 1876165) (lf 8855504637150434525356) (lf 3482023)) (node (lf 103915460010125) (lf 132506252353741) (lf 9224480056518695862450) (lf 126455112319016))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 11437512784544503480342) (lf 140202833862871) (lf 141304224686305)) (node (lf 14966595743) (lf 106115691372719) (lf 9076870067985174806694) (lf 3440955)) (node (lf 6715398561535624495238) (lf 13960265864) (lf 140203773485287) (lf 3506557)) (node (lf 11879702699) (lf 134155184259268) (lf 17114783927) (lf 138550008840236)))) (node (node (node (node (lf 13221601413) (lf 117660227125306) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 1108007568553853078) (lf 17114816747)) (node (node (lf 14429642899) (lf 139653412798566) (lf 14429642899) (lf 14429642899)) (lf 11585104751532957843482) (lf 141302345490593) (lf 3514795)) (node (lf 123708011454609) (lf 175926222913568) (lf 68727060930667) (lf 3539277)) (node (lf 32438613270563) (lf 6241755205) (lf 1085498367919390896) (lf 1597575))) (node (node (node (lf 1122437) (lf 138551351017536) (lf 1122437) (lf 1122437)) (lf 132504104607913) (lf 9224371956933029675162) (lf 139104127525053)) (node (lf 6107389979) (lf 139101174472877) (lf 15369789603) (lf 3490077)) (node (lf 3020202019) (lf 581699) (lf 139104396091621) (lf 3514795)) (node (lf 26941055082509) (lf 1712335) (lf 2007251) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 17047249022) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 1135030266232520908) (lf 9445881521099734106334)) (node (lf 2214846491) (lf 34638576148511) (lf 1892455) (lf 3391797)) (node (lf 30239724216359) (lf 13758931077) (lf 1957999) (lf 3375481)) (node (lf 8707709976289488437388) (lf 15101206673) (lf 2023543) (lf 100067101294636))) (node (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 140202699612319) (lf 1157564759124345056)) (node (lf 12819095703) (lf 140200686117023) (lf 843817) (lf 3350935)) (node (lf 26940786663461) (lf 745551) (lf 9372026984762365821102) (lf 3408255)) (node (lf 11745452199) (lf 134155184259268) (lf 974937) (lf 12214362166))))) (node (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 52232641470487) (lf 8389615707)) (node (node (lf 14027202705) (lf 125359358771296) (lf 14027202705) (lf 14027202705)) (lf 9076653869361651826838) (lf 1843297) (lf 3187075)) (node (lf 53330676293663) (lf 140200551866527) (lf 7449976939) (lf 3547567)) (node (lf 101716168335525) (lf 1794253) (lf 62129856716849) (lf 11275395112))) (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 132503030849709) (lf 6376104027) (lf 2072701)) (node (lf 118209782210711) (lf 138001394393259) (lf 1153045214564941984) (lf 3211535)) (node (lf 6644080675) (lf 141300197728441) (lf 68727060930605) (lf 3227993)) (node (lf 102815948431523) (lf 14832771277) (lf 974947) (lf 15033171975))) (node (node (node (lf 1384585) (lf 15033172035) (lf 1384585) (lf 1384585)) (lf 8855301943827497320592) (lf 68725987057741) (lf 9335178535360133824700)) (node (lf 120409073868947) (lf 1564735) (lf 1876069) (lf 3309863)) (node (lf 10773348923201055662114) (lf 1728707) (lf 132507057627309) (lf 3359083)) (node (lf 103915728511147) (lf 62128917192781) (lf 2023603) (lf 11274838056))) (node (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 53332690001951) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 69823216672799) (lf 131407143297191) (lf 3359031)) (node (lf 127004935774371) (lf 15503909063) (lf 69826438291503) (lf 3539321)) (node (lf 7449485359) (lf 1761491) (lf 8523800679) (lf 11543371820)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 103367511432038939215052822) (lf 8523833403)) (node (node (lf 945853788618670227) (lf 139653010145376) (lf 945853788618670227) (lf 945853788618670227)) (lf 12416639145) (lf 12986944728738600517664) (lf 3252619)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 16040960235) (lf 3227975)) (node (lf 828759099802173604) (lf 1925315) (lf 132507192107217) (lf 12214919222))) (node (node (node (lf 1237127) (lf 12885549120) (lf 1237127) (lf 1237127)) (lf 106114751766697) (lf 14967087323) (lf 1711436586065690716)) (node (lf 10738647176) (lf 9224227824150620029082) (lf 1859683) (lf 3326223)) (node (lf 12013838499) (lf 7121298999747529801888) (lf 110016382146554406048989228) (lf 3293535)) (node (lf 129205167055019) (lf 13758931085) (lf 1007667) (lf 15435874311))) (node (node (node (lf 1207006484530069517) (lf 15435874371) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 483379) (lf 15101305051) (lf 14093884496544902529086)) (node (lf 6241394715) (lf 69823350956091) (lf 13134568224772871192612) (lf 3195179)) (node (lf 95119098552453) (lf 1679557) (lf 139104127393965) (lf 3285391)) (node (lf 103915460059277) (lf 15101206733) (lf 1859795) (lf 117659019165736))) (node (node (node (lf 3288473613) (lf 16107044943) (lf 3288473613) (lf 3288473613)) (lf 11437512784544503578662) (lf 123710025195735) (lf 141304358904033)) (node (lf 10805829787) (lf 106115691405487) (lf 1071983720075411622) (lf 3522871)) (node (lf 127005338427555) (lf 13960265924) (lf 140203907735783) (lf 3391869)) (node (lf 4228243495) (lf 14430134419) (lf 7986667575) (lf 125355869110316)))) (node (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 999917328870719638) (lf 16980599019)) (node (node (lf 1252047977422446598) (lf 139653278580836) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 11584834533905444192282) (lf 123710025212113) (lf 3416479)) (node (lf 12953329809) (lf 35738356162593) (lf 15772442795) (lf 3244363)) (node (lf 828759099802157192) (lf 6241787981) (lf 141303419347121) (lf 12886007872))) (node (node (node (lf 9731907717) (lf 125357211287616) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 14967070931) (lf 141304224653533)) (node (lf 12349341832) (lf 106115557187757) (lf 106993846205060452603936802) (lf 3326231)) (node (lf 8338730055520019054755) (lf 9445602264933327044768) (lf 139104127639781) (lf 3408225)) (node (lf 1053944579064422562) (lf 647239) (lf 2023669) (lf 16912449543))) (node (node (node (lf 647185) (lf 16912449603) (lf 647185) (lf 647185)) (lf 3959840803) (lf 16980386013) (lf 115457101795695841518534718)) (node (lf 761889) (lf 69823350956079) (lf 1099004218327990436) (lf 3178801)) (node (lf 774711505958748292) (lf 1613957) (lf 9298240007368015970476) (lf 3359091)) (node (lf 6936768500368374268044) (lf 123709085556881) (lf 16980549861) (lf 131952670539816))) (node (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 101717107957927) (lf 123710025162911) (lf 141304224686273)) (node (lf 10671579287) (lf 106115691372703) (lf 7584145509) (lf 3522875)) (node (lf 8486285992611741450374) (lf 13960249480) (lf 131407411994799) (lf 3539325)) (node (lf 11879702695) (lf 14765670596) (lf 16577781975) (lf 139649520484396)))) (node (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 12282224791) (lf 138554572243056) (lf 12282224791) (lf 12282224791)) (lf 11585104749883086422042) (lf 141302345474257) (lf 3547567)) (node (lf 1008911880453079184) (lf 106115691421857) (lf 68726792478821) (lf 3178833)) (node (lf 58827831877675) (lf 7315628109) (lf 9445818464107209818288) (lf 1105999))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 132503030800529) (lf 1810525) (lf 9445872513900345131228)) (node (lf 1270064576834289691) (lf 105565801365676) (lf 15772475619) (lf 3522845)) (node (lf 6778298403) (lf 680003) (lf 132507057823949) (lf 3342691)) (node (lf 59926672416805) (lf 1695943) (lf 2007219) (lf 94569274638376))) (node (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 12550824099) (lf 1826911) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 69823216705591) (lf 7449927719) (lf 3424565)) (node (lf 56628540153895) (lf 15369543813) (lf 69826572574827) (lf 3408249)) (node (lf 1433647) (lf 16174948497) (lf 1040503) (lf 102266124582956))) (node (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 7010591510958326464662) (lf 140202699579551) (lf 1157564759124345024)) (node (lf 14966579351) (lf 105015911309487) (lf 925797) (lf 3375425)) (node (lf 2751782949) (lf 876623) (lf 9372022478413690945710) (lf 3441023)) (node (lf 12819226795) (lf 16376365252) (lf 25233899608) (lf 13087719478))))))
set_option maxRecDepth 524288 in
private def p2469455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24422f841894cf14540da4a65834e04da531c5b70b7605ac2b884ec84fb09f40ca4a618b6e16ec52fc56f09d9297630186508e130d343848a5b8ed21a14000470b8eb61c2a52cc44b0919295e0b68a55808e0652350c75b0d41294e023837694a317c42b784ea949f17c426085d4949b150c31f495f8516257a525c41b083a0fb42414a498c12291e225862c8e371c6c1c14a4587ce0fea521c8df0635290628785a0947f09341394a3d913a175c29e84b9137d28ee1f383f892b3114c21e4761850a0a0c10189588d33174c1fd43ff8d321d821fbc3f70b7a0ffa51cc139031928de0238372846b08d4112806a946b148c31546a78d4e0172365c7030dd617b234dc69b0d9528ce04e808e946305b41404a2f814a0a12516c5e510211c5e38b83829457028c20d4a2981460a0a513c5e111392896051828f0505268611e85a291b3185442e88791342185c2e585b911b1288e0b2828094430d6c26c41b783fa04c40db4a1f849e23e250ec4b913d523fe08988fe9437028c142493f897217dc49f45ed8bda057c1374a1991ca0c6250bc027005209ca50ac651133218b2509c5ab0c55284646f8318933f267c32083ab1341283e462826493db114c4f647218ef61c82506c25905da0aba505c43501951bee08b823b05220cda175c05d05d61aac3a786fa9413054c0c94a0781ea020c0354a0586b60fd24b3c4b912cd280e2ed815306be135a500c5df0bfd27fe299856b0b3127f6299859893f715ac25f84ea93f311bc4fbc3ed082927d604f806a93e7040c18d49f185aa0c624f7c8e913a527b61f483f493d7052c26949e98dce1db24f3c22b00d5279626f864e93c714c44f0c4bb09a1277e01e835706e527762b7816d09d9236646c89dc92ef18544bb49dd869e0fd24edc241045a01aa4ecc3df00d51c4e1f084aa8d0f1a1c389838293af028c1b3841a8d131dac34449d5855e10ec33349d38c0618aa4e8c8e90c55273e3b18772939b143c2be820704020ab24cfc6450c8614cc2a1899e93970d9c4b885cf09e1195607d843b0905194e32a85a50ca527263078298938f16a42d78650938b15cc11585a08c9317ac16f82708c8b19142dc86489387159432649c18b5e18b235ec1a30d7926fe1aa84d0923319b448c49bd897a134a4ddc71507051af617f82ac8d3b1a7435e49b98bea0a0a4dbc5e50d1f1a3c2ff49b5860a0c1c03549b3906e14f441d49b188ea17cc33049af906e13fc41d49ad8c36188445142f185de0bc24d5c4650ca126a61818282934f05a417f827e934b173c1fc49a3879e12b24d0c617133f18641c9499d884217fa4cdc3db09592666489876c932f0bec17e806a932b0654095819693270bb4141499182d201aa4c7c22b032926361198151032d262e0a58192931324e418e4987897213424c2c54b09a5260e28d859c930314f4269497f846615142d1497d875a0eac31f497b82da064a4bcc6150c7d25d644f88a10c2a152c4ba49778ade197a4bac5d70c7d25ce31082b4839b0ad40e682ae92e30d9c2fb841a8d1f1a3c18e496f8c0614ac315496d8c1218b24b5c5c1055d25a62ed896786aa135a4b2c16504b60a124b1c2f90bea197a4b0c01506860d141b942f185e201aa4afc16912af255c17a895d8b8e0a1a4adc1f912b303cc035495785ea09fa4aac22902d2065235fc3bd077e0dd234fc69f0d7d254e0b5806a92a308a4035494f832e06540958158929b0fa41fc4699892a1a6439c494b823602ba4a4c5db128f173c1fd494587b619ec2d1494386ce0dd24a0c5f3083124fe1b384f0927b24f41178233107524f63f0823d0fe524ee2eb854b0c8124e646187008d9f1dac367493788e610f249ac3db06e924ce2e783f492630fac04747418ec61d02497c8170f260052496c8370236221a495c11b016924a611e859a924f08f42d049258c9a248e4898734924303ec065491f85be194248ec05d07061a9c3b5871492370e4422e49198c2a190248bc45707f11dbe472831c8e771cf439d47378ede1dc439b490787ce106a3bcc9070ef124561af83fc8ddf1a7c377404980920772489c77b0ef124463b18760921f12e4276490d88be1932485c3e7083124263bf86eb8ec61baa483c77b0dfd1b9634f86e4920b0f9c20a490387d60fe2480c139032d23fe08c806a8eaf1d5c2da46af847a044419b469580ba1a5435748fd8896123a47dc13904c923e60a0826491ef051413248f5826205e2479c115023a01aa478c23d0522063a477c23f00820652476c24d04dd23ae0a1826491d3233c3b948e78636239638088e38ee21dba067c0cf063523861f885d48e8b1dec3a248df8dfe1b9e3bd86e68eab0c6c347c7610ec61c0a346c0010d1e1a323a1c7550e852376127826491b7093413247058d3e1c1246cc45308b60e4a46bc10d0635235622b863e91a70a4408b804101591a5e3b786970ebe17fa468c24d04ca233e34c86de919b0e0c38d88cb80021a5434948c98c1218aa463c76f0ee21d7a462c75f11871dc436e48c180ba088435287690dad22fe02e86a70d171a2c3448000917b187430f8392917705b40ca48b9825a06d41c7c38f002922de20585b304e122d61e38449092922ce2218461091d22c61aa83f4915f20142108806915b22a444888ab89f6224a454c4ff09f22262453c80909fe2032452c2190631) (q (ReplayFast.packedGroup 6 0x2c1e25c84d2960b26ac402457d89d613c4102857c96030d9c25c893f09d608142be81750a1e04ac26947798c1e0b3c18c877916012c0e25c8984935717a44d54b018bce158432747078d221c1c1b24ae980122ba257fc2bd0a8a191210ac2150096071257ec7e90fe6150c577c00915dd2bee008872a95f3004c00880090e792bde484864e95eb1c0446188f895e71d4423643c7878e2472578c417083200cc1f683ef00260d1a369c50b0003000436981a095df0044009871c95db173c20a4aeb84260c62574c013002224ba573c19b117d0916030824495cb17ac1374ae38be215d42754ae1910e14043e84adf81ee022c0544add8bba242c5484adb8b72172c1fc4ad9910e04fc42388630f4e22fa56bc3e10cde12b256ac2110a3a2472569c15b04e602440c5c0af031602c24d2c5bb13492b4625686590949296e1f4847114b5255604d80c1015a2554020806a94ef0bb415b828d158e0cbc1128235013e29da563c22f05220cba554c35f003e15440ee4a7784b209fc14185c10bf20ab40d3817690cb0984554801090c321844324a5b8c4a10f24eac88f08422212430c42110c126ee2ed84bb0ba925ce12c830312e525ae130825f0719256602183df011122c62ed88b0926f0d3c1e78455076523d6128868c90bb0ec41d683fc90b318943bd82ae90ab096418188518c420ab2426c3e90c4a031422789369093171c4b548458bb61362420c2611261030613083eb01320304047482d8c6218ac222844d0c0a1c5a3cec4350c4a1e743ffc25f05651f962dc85cb07f51f262df85d307f91e8612682708f3b18941c6877b04c20aca277c4ef0b8613ca3bdc0c707191dc61a183fc8d830074029414794b61a3436087170a52051a00ac7b500291d6e3d4875a8eb31ee43ac47478f1e1d1a39ec7970e791cc63d287308e5f1ec4397472b8f5a1caa393c7bd0e4d1c8e3c387228e3b1e2c38e476b8c3225621c9c7a107251bf63cf86fc868b00cc1a24769806223d21b4c3bf06d10d961db836486c70edc1b14365867a0d921b1c33d06c50e4e3ce83928027004c1c9400980120e4a008c0110725005642a80148eb7212400a475990b200523a3c7ff00291cf641680148e63211400a472f90a20052395c84d00291c9e42e80148e471f2400a471d8fca005237ec84100290e361c68014868b0d1400a4347868e00521c2c38500290d0e1a1801486930d2400a46d98dfa1b62364c6fd0d911ade37e86b687071cc41c1405d8e620172000c73100011c66398872e8e1f1d6c39346c58eb61b12359c75b0d651c1e3ad870e8de71dac4dd46a58ed21a92366c7070d991b5638386d48d5b1dc437946a98e7a1c8a286c77b0a1910b63bd842c8b6b1d642da450d8e8e1432216c72b08590e8e38e83a287071c641c1405d8d5a0172352c6a500b91a46354805c80031a440004991851e264226dc4db14ed1c561dd8714933f0d0c4cf49cd878627324e5c62513a9269e2fb89ca8d5f0a44357495987d2256235ec2590d79255612c89a68c93094c32445698516255204ac0270129058e0148162879b0ed41e6446d877615a2235c3b908d90d361dc846a806b0cec1a64025804a00d21b2c02b06c90d8e0158362812f009c04b49178bb2245a503c303158d259e2ed896687830f0450343e38bb227b21dec3bd07c502a601780a891eb07f447a4177806205da2bdc3c30af505d6018817482f300c40bc44838782120a2bec3c30af913161a484c4890b0f042424481878212021b4c34506d115fe1e1857e94cf0804533465587821952567c2f90ce20cda566c5f706ce13aa565c367146d1aae355805c9593025c344c0010d121ac2563c5f50c42199a562c16b04112b0e2808ac18a06224a37bc7070ded1bc63bd86f092b7020c4ad47578c06177c34b86288d0b00040a386850ed21b0239fc77b0ead1a4e11c822700d512de00084b70d261bf439f4abf834e0ab255ec62305590fc604c83f1011d1c561c185690e2a1dac3a54abb87b6129255cc9130eb92ade02080b6956b117c20a4ab38bf6029c1414ab18b9a0a0a557c02f005a02b245ec81b11792ab602380b695570964554c62303560ab2553c56d0cbd2a9617c828695470e9c1d8859e89ab150426a4a9f8c46143c2898a9f0cbd2a8609985d4953f171c1564a9d8ce215bc2cd4a9b8aba166a54cc5750cbd10761e083bd0955105e20b85c508392a5e301862c8e9f17dc1b3841c8d571d3c35542b183460aae15885cd055528b62ef8a2c952b050c3f74a93886610d41574a918bc617944024a878a8e167a53bca77150d2a3e2b785a0951b15b429a859e95170a4419c4a89813a10624c8c2830502027c4c849cf8c06273a543c5a10b460ec42878392950b0b1c2ae864e886310c42178414944f177c5134a83808e02d2540c3ab074e0dba486c55d121929fe17b82f500d529f60a281410fa529ee2cc84970cc529e612688f894ef0d0c1a2836e92a308ec4a84a7586120c2c0354943814602d2332c0471285198e33285c10cc5136e1e183bd0b41135626d85bb09a929ae295852711251d8e0b586df8af213b236eca6b11f21b7436f87710ec61d7c3b985ff0b4a18b2539c4b909d5282601f8a0894e3180c2ef8a6f8d2e18b2536c4b914a122f63c9806a902f188440b88bc939f1b7c4e7862c94d716a434b89c094d3) (ReplayFast.packedGroup 6 0x25ea5ffc047051e028c0594bf7851e2e2604f80b48993178c2f2881d17c61fe2258c28f1175062627f882509f2208c28087c317ee230c3af86e10e861b6c37384b110361e4c02384c917f21fe42f2818917fa2ffc60083db171223fc1a585711306133a600c315103e047c1ef86650bfd2ffe08980f5103e17fc210881d06ce17dc4824bfd8f26206c0238bf90ff217940578ad3012209c416382d5105215bc2f884ed09e62fa42e489a506ce199c5ef842f01fe12020c4c79310362fe43fc85e5119e1c0c36d86e70416279c5fd8bfd015e024407f80fd04e20b54414856f0be2199c2e4818909d92ff6081831c97f702dc07880b297f30a3c0b68195016e02cc07889e68993206c3c9824d09921fe4147816d032a256c05b4bf790361e4c132824b049a1fe428084f909fe1f0c4118825051e05b402385f9050a065404f89e6926f079424a848f00f203b434848d58d8a1a422d3c5d911a91326125824d0ff205b42fc828f050112c626488270962208c2d385b1095e13fc4128937103e043428087c317ee1d9c2ff8421103a17dc1b384f1120e277c0b3809d125d2fde38286e506360c7413282c7041604e40238197051e1fe416a882913ff19a42f88976926f13fc41283db0992209c2588823103619d45fb893713fe2ba249bc4c9104e19d418a854308b2168c32282bf03a224da5fbc4c9104e19d418a861908a22fdc2a285d90c7d2fde22886190cea0afc2ec86428ccb1084332881c899316ac5fb84c90c552fde2d887770dca132c132497f8cea25fa5fac13f0d152fc60a18bf097e704fc3464bf1828a08825f7c4b917db175c2684beb8ad612fc5664be98ad612fc2764be78cf60f6c2d04be5897224fc5b78acc93b32a3c03989d897c70d9c5434be188ea19bc32e49bf8bb626fa039c56f0be21974080865e80e301cc038849297bf206c22a844f15d12f761e285a097b708cc2cd4ad585a20b4c34a86a50dae2b542208447177e1c6c1108bd98c0a14843154ad58d4a1b5c31686310c0a181c56a891d0a5a088256ac52515a92f5e5e1862c97ab10bc26d49238ca2248c24746cb82be0b542f58603049a23b4365817d0dd21ddc3c188c30c5618b43278a5d11d623e41cf8565084e0e0a0bec24d0e0a1b94377817d06312bde2f584f109d6056c2ae8af711d92f4e09c818e97a3180c5234bcf8b8a0fea5e6c4411797181c3164b7f88821c5a0bec26f02fa099240bcb7f102d2f2618c831d17260b44087891c978f086c087831c978b17141fc446188ce118448e4bc3887e0fe25e0c51f0e2d2ef61aa83f68a3b14745de4bbf84222b5448e8bbd8c0a18aa2b1c5630abe247239bc6290e6e1232359c6b301292eee35586b501290bae232846705d52ee62e785c314552ede4e982d511cd2ace22f84929497105c20d8a4b0ba604045594bb38c162eca5dac3e707e92ece306891c97630fec00c80b2975f120c5d6c45307f12eae1ab83fa878f0f2c1e34a3786aa28da5d4c361081d2e9e0868490931304344c448eb849a23aa5d2c61908a6190a5d1c46509192e86103857a973f2b6c31f4b9d81ea1212365c21d05aa1b2c4f84b979036114c5cb4b9b829a05541c74b99897213c25cbc45b15d12e5606582b497270b4c5c8c10706350ece1e883b2971f07f45c74abf84be2afa5c7c1310369279e11f89e6971b093416a8270932709644c94b8b88be040c2534b8987b60dda5c3c5d3170b16fc1fc4b8388aa0f542564b81889e11c42534b7f8fca0eac56d4b7d8b5e193a4fac28d14fe0a04141817313e92a1e2fd80a3120d04de0d8813687b3096c12e834284ab0954345423984720f645434b7b8bb60d544a384d6954f188c33783030bea2a9a4a3c5bb128d2de63b7863096ef17a4232864c96eb148c0a18b738c5623a41324b7191d225b25b7c20502e92496492848c96db02941f7897085bb0b7416d869096d716f42684b698aba19323a5c0df01d6123a06ec2cd01ba0c6a367c6cf0e9611b206ec0dd05352d9e0f3871496cb220449f8898896b1c5c25a868c96c7083c16b831896c317e4260817109d91d2609d868a8a5f0b7c32743838a5e0e0c3a44b5f8f76216c48e4b5d9126221c337889696b7157c32749b985f226e25acc3b5077212325abca170f192d56433884b0f5624725a9c3ed0ba92d4625e84d8969f0b741384b4d90ea004c00480110eb12d2e10e83189693175c29e863e95f72d0c57d4b4795f2150c41d4b458a8a153c5a04b438a7a15245a0c87100260024008801495f7224c43485430026002457d4b2f8a8a2cba59fc7f30a7a1fba59ec2c70cbd2cee08584949673093c14d4b37859e2baa59acb1904a61ff2599cb31114219d44474b318cd619a44454b2f8a96224a596c34706921752595c3b50772124a594c6790cee222a580c5f716012c9e431867510dd2c9610782cb06312c8e33686771141038e07080e30ca12c861dd83b90c992c6619f83410e7d11a6307846916312c6e3e68b1a963f15742764b1d859e194258dc009002600443914b11857a2c422b0c5610bce193258cc2e30ca12c5e1a884d0962b02e422f843c962724e41324b1186720ccc17b823495f320c457c4b0f92720c6254ac1411529029e053841a961b0b5c16c86908d0f0f34343871e9617200c009800900221d1a053c0a709061052584c60f1355))) (q (ReplayFast.packedGroup 6 0x218608786949063238c5e8480384a631ca3f4c44b14e1107628d89d287871d7c1dfc8e3089618a21c5cc8707161404434438b990e146c43883bf07160f0c2a08b3f0fd221d420e88310426218443c8c8b09fa200c43685f914e521861df8860883b0efc20e887910c329b464c441d9926107433d8861193313f44364861877e0f0c25c84eb0bee218464bc69713a5107664983bf078613f443684b909d617dc4e98773122217fc430811b083932561098c8a99270efc2ef85e110f229b44364c91842e2472572c24d05aa2b92647c35506dd32363258310991727c447289d29913238c4e94c878f9a1afe02386be990b238c3154c838d5a1ba24f5c4bd13d530a66108c2900d5320656187d684eb050c448426d84ea16a41364a6994d21942532c16714c931fe1268a0e944305342a68a2098fb180c4d54c798a7231e263dc54f0a76004a63cc54d00252c16582880698ef093458989f098eb19041d8864298e70b7c572491b8712246a638c45308b62c2a428c2f310a131be2d083a90b351ffe0d887fe98db14cc32241f38ca207cc32647ff8c461ffa635c53109a52af62898abc98d314cc5854c6788ea2a261f78a8898cb225c16a880898c7111c318413b82761a32630c53f0a622d3262fc28d0505317623a84a694cb097c260814914c92e362f58b8c98b715cc2cd4b1f82b62c7a62cc5470a6a2d3262bc1ab0a6a31562b5851898a7188c28982b496d7173c5b54c518bb6251c2684c4f937e31361aa894698972364554c5d908a618fa4ebc35d15512556005895490b317ec4eb455b8016216209bc4c3026d154e2a983890ab52efe10f8bbe8a1b0ed428645e78bee179a49bcb2b126d2aa600e8aa885d70ee417545638776158a1e3c3b5078d11861dc8460916f17bc45b4955851e2552384c33b0e11254e334895296bf21dc5af40a78bf6029a3b0cb530ec131262f1899c90b3189442c4c2b8bb630aa601c671180530662fa8c1897c317cc5f04a2b8bf628aa09bc25f026d311e25c8b16988b14fc58b4a5b889e296a519c3ef14652bf65a18afc945f17ec5174b458a7a2fba5a1c53b16892cfe29b8b4295ff2cbc59f4aef8cee2bfa571c4bf15c51b063f48aee875f0ebc360436980660da2603c8790012301a621c1a3055931062178484987f040c0584c3d97f602a261dc08506e930e629d8640986f0b2418d43a1874203623a4c74904c9290e52188ec986b23a43184c33889e11540094c3186aa0fea603c87900260044393450d8b16143207bc2b501ee2e5242cc0c704c2003c002839110b2301c1594c2f8b8616dc2694c2d85da09641404c2b86aa2782614c25902d20bfc1404c2789820d22612c4c102ce13b2611c8e30c61308614280fd0501307e301864c983b1884181865e983710fc3184b53805e00c41424247831e2d4c1234c1982d20c241404c17831e005c0ca4c15829e065a511c25b1445304e1f583fc921b149c4e945e786ce2b3448684148acf179c16b85670c9d304601f8153032d303e5338666981b10fc3214c0b906608643f546d98db21c6a491c43f1245302634a851f0a521c6a603c1ff03693016176833098070bec2b9865e8b0f011c0cb450d878e161c2864c01821e0c5c14c812503c222fa4cfc5d70a7a267c32085c909b12f9e238861f0cc12f7e12d81710509285622f8a149797096c1a24b53831e01fc0c94a2f84ba28ba4aec4b902a6052c1a284f084ff257413f491787ce245a279c5f706ce13ca48cc54b12312a7630f85f316a5098e0098262928b1f740a087c084c70044004839304c62cb23c9c6050a3e18aa231c44308c6123a25ac5d907f112ce25984b4831327d40c488130f2617943fc828b15390a1e148823b045229fc035809f050d206e04d80b28f27251441389f50312204c40d879309f213fc41188250cee08f455287f90522011c5e581950db6056c0b586e711da0b1c37d86af00d52a9611e828b14ad2a762ee85e10bc6177c411881d105205b40518aa4828f04fc0a34945928a207c22589f50312204c27c84ff1046209411e8a9d0eee1b945e5c23d0522011c0cb88bb0272236c3fc4a9d8c6218b428d8603153a20a2574c09f016113262f884c8928b062440989f515d227d40c48813098e206c3c984f909fe208c41283db0cf608f44a28be7179615ac2b8855911e60ec42564bcb9026206c3c984f909fe208c41283db0cf625145f385350ae223cc5ef84ac888b11145e54bc184ca16bc12889c10d1a18ac222844d17812ff60a2852b04ca16bc3154ae990361e4c33c84f909fe208c41283db047a2f9c4a2856b0ae2150c57488f308a212b24fac5010f8525fe2fc89f492ef15b44b149538c2a01cc2f8897713b60bec4ec481788422072332c9c104c913262bc82fb0cbd062640d87930f2220540c481390286051409f87c30fbe13e44118047099225ec3fc824d0d1a25fc40f810d102e17fc4ce84ff0cca207441283df06ce17dc1198905120e064407f8952902f25ec3fc881b0f2220643ae87670dce1c145c9831b063a0b1c16a82d1041620a434881910be201b410f816b15a622f441280f50ade205c333497f831204fc3c888150272050c3e184f91046011c4bd87f9049a05143ef868d008e04e440d8793102a206427f84cd104a08cc1ed819112fe05ac41388ff105a27a45fe497b851e) (q (ReplayFast.packedGroup 6 0x1fe03f85e50266203c666854a82670d4451685dd05f204cc0518c5f0ba62162099ca7f00ff179423f807f0266152e2808808826728b40bd813280ff28b41a8866d0c2a13242ee82f901460a3465d8d2900fe02b223fca2d06a218542818ce687a7327448e4351945a17942f1847f06a220cc3fd847501460f9c4a0435188fe28b42f285a50b5217742a58a7f08ea0d441e9880f1012050c5ba8265101a233c2b7866f17c21dcc692861d0c5a2c2c21f83d509450f4e5168a7f08ea028c3a743518bca152c23f8a7f1816203c0bd85e506a2251425c85dd145a319c23a83e70bb62b746968cb701421d1c3808a2116d62f841e9880d058e2d2a5b5c61d0c3e004a1e9c3d30cce15d4064801317f210f21a8c5e5145a16942d485dd04ca233c3b9862b0a3611d41b389f9082a2b8c5b583511615302e516803914ff178c44185e3199a33aa2a5c47f145a17942ee86150cd6152c23a865d0aea15e453f802f014623fc62e845108b22c2a53fc4750cd6250420b83ed006623fc62e8459001229fa2a5c5e319d611fc51686150cd6169c2f184c719b6335c2a58537194a33bc4408c0b02822e040818ca688ff34e423f8a9d8a0220da23fc47f1a7217942d48a9d17c62024403880f0286343a54ec47f1a7228b42f285a9153a2024403814304ca341c467810d043a1c0c18d8cd510192db621f848e953b28b41b38bb919a511fe69c85e310fa050c2f1887b0b5211fc687888288ff050c51685e30b5209944678703021a341c18d821d058e27fc44041338bae12e41b38be5127e2b8c099812b153a2c1c2a480128073028c1b3885916da24fc3a78ae307da00c40b9817108fe0d1c0358039001134ee3348cd69a73346c69c4d2d8bb634b269cc5e30a06330c666888292af0a34694817312ad28b62ef85e3110a28b42ee8d391a761f6a69cc0a30f7a0a3c0b68d0d1a7134ee2ef8d3b1a7b140444b4b99851e05b46868b989a77177c2f18d1b110934e6517828504b61c9a5cccb9917960a1269bc28f02da09fa69ac3df151d0a1e0b682869533187454c407f866e198403f847f00d534ce0b68287032934c630f847b0ccd34be2ed8c309a5b0d7c1fd4d2b86be05544224d29822e04440354d278146264a692c61f08f619724c2c5d702a22612691c2d104220c62690c0090022004c3954d1f8576190245dc9e71175347604180b68dbf05b41478d1900d6174436f4d1b8bb63452043c599010e166a66bca6d0a7a2d141b58cd69a332d4c5278990931705944c54d1780c6047a68ac3e71861344e4dd8ce49a1f343c1324037806e02da600c10718013446021806a9a1f23a45234d0d80760a3c0b6827f050a305c4ad80ac9a1700ec0594b678a0e2d9a684c1031945341e0868ca69a0b1854335865c9a0715bc27749d18a562742680c5e10bc621fa60bc5d102da13c460b8bca99ff12e45018cf70ba933f6334864299f7116c6764cf9860609641444cf782da2f2c5cc4cf589720d544df83e30a6e15246774cf399ca135a678c453180d2f2e12e8bca99b7175c22c8cda99df002400880130e6133b6008800900261d6a675c50110f933a6004815699cf178c5488ce1110133961af835b0726338e008801306853386338856f12c5337e008801300121cba66ec5db08b6336e2a4897899870d5425c8b45137e220459f83e7198533661ab834297c315bc5f049a984b226a266bc56f0b31335616389fe99a729445614cd186ae0fda667c62104b21752666c5a50b5212e44b38ccb937e04e428d8b72968f20ec2998b46999319a45a44cc78a860f442cc4cc587d2330e22988b0998300bc019841a997f293c330865f08fe32f62b9806a997700bc018827e9973116c57c4cb78b4a238c5eb4a9594fa2a543df4cb58b9e0fcc26c4ab586ce2ad2654cb6b116131ee0a88ca8948f16945234c2987ce22c21c5c38b185125461c5895098f30e2c63d4c33871631e25fcc38b18650a1e1c58286933f0e2c4cf42638716098a4ecc38b13b1292e1c58a4a96230e2c5fc49538716254a4bfc38b12fd279e1c589e695e30e2c588400987160022008c38b002121961c5886492ab0e2c4aa4235871608d253fc38b15e1004e1c5801294ef0e2c53b4a75871629fa4adc38b12b5293e1c58a74936b0e2c4da49978716265a4c8c38b13211a4e1c586928ec30e2c3b049db8716276a47fc38b11fd23ce1c588f285e30e2c178406b871601aa32ac4b90a8226fa1e9c62104be293a1a9c655083100e601c835307a60dda1aec35d07ed32ce4ae818e9963053c0c8801907ed32be21c85d4939f273c1324cad897e188c62b40a7814e0d9c483827b09e132ae57f87f50a82227a654c541160d329e2d48b1396260c725bac5a50b522dd2652c87d0a961faa1cbc48f072e124a651c2cf06351afe12c8284814f173c1b38905014e10bc4d2438b8d7e0e2a650c2bb0c8d327e16483188093012406c4a258bf609645124c9d821e087c18e4b3b87962cea3e6c13911b50e2e1c587cc9937043418e48bf824622fa1c5c503071504ee09d8c9991ea0992292c525192711343184c878a4e18aa639c49301ae1232085c10b09252bb621f8a9694e70fac1a34a29826205d2434c7210122103a1c5cc8707161404627886890f3026c14248758bfe1d7c4718a4690e317ec514486d8592235a27acaed09e9) (ReplayFast.packedGroup 6 0x102c04886b48b5305b42fc828f014616a451789651a160d121ecc0471605029e1ec80a70bf62ebc210846518921d743b387650e42244c38286e50e760cf45fc84f910d604342498397128a1a3c18d807905ae335c58686a51766326436b8b770abe2fc2581c9e713be2c0a5d7c3d9014e17ec27c887e87b3029c2fd8369011e011c1ec8a4b86aa0dca4c5c02d0165029e047828f1316292c49c80a686e3011c14780b2814f0da4023828f09f21ebc427886b10fe029c1b68465084204340c487670eca0964382873b0636124c16383c514460a0c1b8809b19b12c0e4ca896094972884047498b811e0a3c49c8a2106d202141ecc89110ce1eac42584c310f90216023828f13160dd41b9835912c20f6404d80b5010a1d82510c28f199924e6017803100ca019c65d86bf061d1be61ef83748d6b02c4079c27f0d7e03ca2d4c0a3149502563e88ae10a060d545a2888a811f02543e8808f1112140c4458ae10972176c19fc355137e31142988ced07d20fea174c4531971025604a808f10721f142d482e9067e17fc3b386e51026287c3f0824f0bb2099409c8143160620da174c8390b520ba419f45a988422f8c41942e984b20a542fc8795105620bc13386b510660ba43f08a9d0576186c25c8c010b520fcc2b042e9884217fc3b2873b0ece1b943ae89130e42119409d88f914421be42d989c703e60ba43c8c0e908151ad62ec85f901460f9c687841906022eba1e9cbd119ce1dda053cc4910fd025605387850f8e1f2c04787910f9e1194624875d0ece1d7c489870511c602543ec860313a62a5c1e98c1e812b029c3c887cf18921d9439d87670e0a1d74390842108ca1e143e582670bb20434249848f128a0c6c18e8079087e0b5c35583f90d6a0f9404a4791814e023c5f187d486db1d9c3728938814f1e44053808f194a312440e836d0a02140c052887d110219543f54ca5811e10045f1836c8f231d9c3728705014e043446b831d128a2d8c167821b10321e4440a813b0d212f8610d810f0d1d24e649c88dc814f023c652825918920db4280850319ea029c66a887d11021ddc32a870517c1029e2fc80a699eb140467a85f904b2029e053807c994b04343ae87670eca1c8438286e50e763294683840108ca10845fc833d16562822683c7670dca1c14086831b058e341c687885f0f46210c5044d0f8bf209640518289120e0f9c27285609a0f1b9438287af109e21ac5044cf599ea21f21b6c87f0a0222442ed836c811f023c67bc4fd0fa133ae3b38ce78e0a1b94504c13b16c627dc18d8a090639335e1cb88b3123933362fd80a3149601f466680b299ab2f444414ca58ebe238c3b386e50e0a3292666c03d179501f62fd80a3016602c403e876097bb1194205408f811e13f43e24a21884211942d6860b0c1a2884205871708921d2a1b6c0a306d920c6418877c811f023c27e87cb0f8e1e143ec8cb70f9e028c1b685db161313e43e949c382862372047c08f1612028c27e89c29613023c27e85d906da270e3e7842116110db62fd890707ce10641fc83fb085e0db424180f5015d158630d85d90ba9023e27e87850f8e1f2c08684c30f9e17ec05183e7011e106434087d908be180c2258bd10eda1ddc3ba89130e0a1cec60f8561063a12442ae87d704162f72047c2590c36176404744c3821a11942108c490d1e1d743b3876512261c1439d89450636124c1cb88b31385023e2fd808f120e0f9c01983f9083217541fd834f06ae10bc1a484c3163532de301846508423124538875d0ece1d94223844112261c1439d8567183e25142b2891d021e0c74653c07909253296086831b063a086c5e8887310ae1edc09d8b0c993b040c0574c6784361a42515c5d3179628aa62ec13319450636118806a81e703cc68b830e82d305a40c643d3928a07cc1e949c385ae01e45d989c3123924e612782cf0c1e1d743b386f10e0a24e465147558eaa17fa04ac095081527ce4f980ac8ee30d1c3b84c178c1e2c72605c61b1a3d0cfe3f4883c867b0cf419f884308ca1022600c5d70c8e190c29e868297bf13f444e4b098f9e1f0c1678bdf16112fe6013802b081d2f864a087ea97bf2ae45004b75805a34425b5c20709d92cde2228bd915221c6c0828add82121a52548c213063929fe65180cd053528b6232816d0bf226ac32682c70aba0a042e884ec944317fc3b386e50eba1c842d785ad0e92102c35880949413086c58649f7820a042434843d38882111c28383d30e29251616c8b908e0f0edc38349418426326a36fc6df0c8524ee283891d193a0d4a49ccc0106311b7e32385450d0517762fc8bde8b532d14341893a8b4b186c320435383e61c54326413392722372052c14111ba24e459b408f84ba0fbc0528353011d01fe03f8d010bc217944058bff00fe17843ea813306a31404448413380fe346c680407f8bca04cc2ee8a2d152201fc2d287c082672f8c09942878ece1c1446b413380fe28b42f185dd0f9e0a3c0b6813305f232ec1408287182d04ce2f1807f0f9e28b44198133058e0c0c1a8881c8267178c03f87cf051e28b42ee81331a6e32ec440809f0dbe010445d45a586ce011c5658ae306ea0e94585847b13ed11fe0b68a0919ed0d460b6828f008e25ec0ca813904162c3c46e41338bc601fc3e7816d051e177469b8a2301361cc450484ff10f9)))) (q (q (ReplayFast.packedGroup 6 0x3be07781bd011e1fec41e84c30d4710843f444c3907a180c126883307ce130c16382df10261a8c2dd85db106e2f443b6891309f21b2a355c8f711d225ba351c3e70f2e0fec1fc8bab06aa0d3c21f88370d46117421a843312d628cc15a81a706851a8e41e87e1028a273a261c833107a180c26185bb0b6e176c41b84f910720d9c57b44c390660f9c1fd83f906aa0d3c41b883d106611745e8842f0eda1d3c5ef42878eba17fa0dec0ef037a20cc23285d9011e1fec3ca882b105e025421085ff0ece1d94372873b050e0b7c17382e51026130c1f283fb07f20d5421f8837091a123c03b84628987023c3fd824d084217fc3b386e50c36099402387650e761d7439085d90812102c1b08091149602bc41b8103028a123c3f08489887e0aec36f439b8bb20fa45d6428781de06f44198421011e1fec2ff875d12261c84373846511da26ac329815b0b5a1574204836109c213bc41c41bd81de0f9c2ec83fb07f2114c22d8af906aa20dc27c883909fe2fac41d40ef837a023c143839b05aa03bc21084f511050e6e457839a850f023c0de809509120b54200804709ea215c3db828689130f9c407844b021a2f4427a87770eea0b6416b87050dca1cec18e84891a5e2022244c10d10021ff43c6846309f201e440584910bee2ad21cdc78d0ffa200440788050c0629c42ff88b708ca32dc22384410eba1d9c3af82d905ae244c38288e316ee24ec4e941bd89120e6c0de809508421e8c42184c289130f9c0de82d5021a235c52186ff0e0200a437389131186236c09c86a309122dec42784f910951a8e20080950987011c143439b81de06f604788010ffa1e341cd8805115e22dc2328c4905b20b5c3ae87650e421cec08684c3037a1a3c1f285a90e0e10221cdc08f0735118e353869117ea32621cdc3e70bb20fec1fc835518e2229c4048beb09f2202a0dec10d0bb220043fe878d0bfe1d5434787670eca0db416c82d70dca1a7c39d84631786013e24a893700f2326435586a50d761a8c05f80d9073606f402748b78bfe1d9c38289450eca1cec3ae89130e42201423288010f1a2c1432983190b5a079c2d48bbb08151b2e2f38838850f0b5408688d714861bfc380815b0dce230c5c688db012204e409180af0d1606443588083012e036c08f40ef85aa0a1a04ac0ef106a1f44047880705aa1e9c4238863012a223430186cb161a05f43bb878313a62a5c3278507073e109c38b813b119e1c0c5a58b630e29025607787d109fa025444443d38dce244c53487a081df0f4c04780ef107a1fa42108b6f106503be1e98baf10661084232808f0f8a1fec3ca882b105e093414985ff0eba1d9c39086e5116e0b1c16f881313022df430d85d307ca0fa41f5840b01220abc06580ef0161260615d8a2c916f10842ff87650e761d7448987210dce11944d588b709fa23b432985ad0c161834049815d08122604085870697bf13e441c4baf87a61f141f38b7d8bb20fec1aa8a9c96df1f1427e88390a0220dc5f28967025624fa58cc8570c062c6207cc2ad01f20aca5b5c4c104be15824c0c3c708da1c543a983c90d29239e2328421091d13d6086844b11cd12264b8836709e90f4e1e9808f09121f043e782d508420a1a244c3d3011e2dac3c687fd100220146758c4887a7023c1f3898107a61f043ec82d50c0634bc3e984f90faa17dc660836712e2277c57b809d184d0f4e1f383d31a5e1224584c5011129122616a8b0d02fa1d9c3bb8a97091217fa1e9c78d0ffa20041e9880e93030f9c04789810f820b54086831b0dfe1c0437388c3171a236c048813912e22dec58487d49303023c2ec898116d70b540868a4306361c04461817f11b5260627e880b0a02260440440f981f2032a484c60f1006242432848e184c22382586c2d502fa1e0c52e4b0383c6079c580cb7d04dd1d3e48986e706ce1d3c27ac09109e92bd60f8826e89eb17dc136827102b616bc4e3864f08be157427a498186ce17dc25c8b01135a260251cc45319f52186083886091cf239c54b4a2f804e00a41364287850e17fa516c8f90fc1288657a8aea935b13c427585dd82562dba2d4c075194d0f6616a82cf0ff1023e04783d9051e20fc447810d0bba17e40b685a9110a2754624868f0ece082c38286e506360b1c69b8a230502026c393824b007628e413245dd87b228841b48047051e02dc5fd8c3b023d0f6604787db107e0f64447887710b61eec0868be313aa17fc347850317c21d9c3b2820f0426228438286e50e761fdc18d813b126e1a4421f844b059a228c41485d90a8a0aec4d6864687b3023c3ed808f17bd03ce10c868e814f024464e408f811e0a3c05387a907b217e40b685dd01e6026c04f86d7117626be445896589fe221a079c0f3016917760b685f90f520a3c01d80410bba026c04f875b00d6259451145dd8bf21774142825d0eb50f6605383d88d6b13e444343d991121ea4047828f14420da40238a4b110e0dc404d809f07b213dc44540a7811e0a3c05387970d6a011c1b8809b013e1b5c45d89ae8d6b023c41c8a2106d2011c52584f9106d029e35a80a68daf05b42fc895d12f51ad6047828f0bf224e42d486b50dad25962608b6a8d6b108435a46d782da17e4147810d008e25ec0ca813918ba207412c8d1d07151ad6232808f051e17e40b68a010eba1c844898a2d0b5a) (q (ReplayFast.packedGroup 6 0x152683c2d1041a0c62590c5f50c422c844b94cff88a62c6a5a1c2bb1816190c2298b4299fb05b436585d109e133ee22f85a888d711ac2484cf982a20d5426a4cf58592292447288d698cf33946334ceb8296063a66dc3b10aad33660a288da999318546644cd7887e30a246fc31b11be1e82607c5b70b7e303c1564cd5860a0ab4100866695fb2d0c57e85330fe5333e1f6847b0831333621b8484998323943184cbf87be168a65ec5f5149e281a3a7c5430e9d32e6126824f0ff132de676853311152cfe59f8afb0a66224a65ac47d0cc132ae1818280994f0f6c2514b6d8cd22c345b68660898b13142ea4ca58592203a2bdc515040215ea650c39300222cb264ec0fb08761202648c85f1921281e33786610cbe11e465e4921887624824e5c5f5140e272c4904c9190861e8c48e4b2194ce197a3ccc515171d1b6629686308443230411087990db1095e590860310e5067612b819d139107c60f8864e8567188c1594c8b88be0d4a244c6030eee1e0c4e984890c9d23d634688f5027a0992641c4cd13a530362ef864b062a01522d8c5b1099d2eb630d8c0d091d15962b28bac98f708643eb4b6d88be2db251ac603146904ce1678145026622922b0cb6b0ac10ace28982b298f3185c51c45618ac209841a24b6793a62a5c1cf842716cd31ae22085218a5a148438d4c6987c21292633c53f09a1318631285d498b318946724c578b52230227ac2d509e9315625d8c6a9877035c18d4c358c363282613c9e71329304e0898bf698030d7c1fb421b8436260213ec27d01692d2e301807f19ce1ddc3c189d30c5a1114327839f0a0e1c5c09d88cf0e062d2c575838297eb007c1a1470b851e011c51286cb0e152e6e5cd8af68b0727c437f89130c9e160c6454bf1922607ca5f2c54318d12f7e03f805497af14dc6154bbb98f2191a364c2530dce1bc448988031392193c0f8850b10f611b43648752975f011c49a4b35902a183c59a4b2d8012004c59640e381be038c2d7827090f7094c307887b1005036605c80d883b308340ec4b7d8bf22df2484c5eb12112dbe2ed8b6e96a717e45a94b998bf22e621c5c25907152c7e2fa8b1e960b17ec58249198bae2462027c1e5009d2eb65958cd687a701fc1e94b7d851634ca521c07f148505f603f817c92130b7c48444b3868212ca5b7c5f919fd2d8e2fa8cbe96a7000c686438b96a60e2a58fc28f1a311c1e22a89a283530aec0d4402b80561c1a586c61519f911fe2e3847e960b0a346934af78b7a32d255ac5f5199d246615e89188f4301fc3d048ed80fe23b251cc45714712a663358cda94d317cc6984a578be63492525c5f519f126a62fa89a8946317c454c4a2d898e32aa514c54518b1286e29e8c60943307f451449e5851e295c4564985897226124eac21f1303042418e40998eba1d9c37387050dca2e3418d809911b524ee2fc8280917f086450c890c916f17ec50d48af8a8a302a453c5490d8121ee14c87558252058a04cc0df01311d3e22c863e8e170da449a46df857e190a365c5f914611aee2a085a2891315744c14407933218a219dc3410676133c42541d997b232420dec14302820e0a01ac70b006906a629d81ab03b1023e2a7864680ab015441f808f1022223c0de88a308960934447848913aa0f9c20388970a02130c3ed87f703520b2441484f9113a29945658971013a0d5c3934147888a051a203c5db080d130e47b852b186912be5c98bd919222f22244c87710b61eec2ff875d0ece1d7c3b286e70e0a1b9434f88e30e762e4c46d896d0c5a181c04c82d1021a013c4db44079a2a27520dec08f00aa204441f888f10ee216c3dd85d9021a06a416982d1059220a430d8407110a275462481bd136d101e1f385d907360fec1a78355180e225c27f84f911422fac44e41bd8ece1d94372869f0e76236c45980ef009e12243fb41a9911e043446b87550dfe1c044ea86e711860f9c3d088db012204e44b88b7b113a13e444b40ef827a1a2c353810f042e26da04cc319063623b403a81e3117d025638286e5063a04ec633405581de01544468835011e201c04a8099111206a436d86ff0eda236c4f889d30b1213340df888b110e1fb42ed8c7a8353093430182d50dce244c3d08a5d012206f443d8407080a1cfc2ff84af0ebe06a447185b70b8a2f5a0dec3e712e1026604c876d13a613e428d8c4f110d0266301809883530b54373891315ca2c7c327409985aa1b9c48989e515c9015604780ef100e20d412685d905aa02540238055103e06f444384ff09f2222c44486bb098608cc2a281a50eb6240c51c8617013106960a48167032102663d484bf0ad614642ce8199035206941ef89c90eb601ac37880990dfe342405746bb849a176416a835717560fdc4a387e50b8a28e45f485330ad614640ad819915ca320c4e44055812a011c07788350bb2023c403861b037a221c27f84f91116222402a84c305761b7c2a28a39097e06ac62a44c3910e0b543d3886302f61fb40a288db0db6233c373870315ca0c6418d815b0416078c10b810503221a440ac86c50242058a02ac61b008e17643d4835717560fdc4a383770b8a116c51c8c5707be2fa402a816b004201ac0c38bfa837b011c2ec8355149606f44448967130e054c0a585370eb628e460941bd89ba13ec1b4888b07ce22c429e8c2b1471) (ReplayFast.packedGroup 6 0x17643348b4908721982212c27507a21d9c210887f009e202c5ff87d512821fc4435884f0f5e326c08688d7041e0b1c04a82cd104618842c68c4f06a10f4613a804f1016312443f8bff0faa354c4a087f084eb013c40587031222312443f83e717fe1f542808d2f1121013e03f884f0f5e09341e8804f0dfe1c0438186e71186244446d8c4902722dec448827519b204fc3ea87f10466011c0c8815b04de09cc1698ac887a30c54243864b144d013e027889c81b323144ce404f809e19a430a85d9172609342c0807f10d6213c3d7810d11ae0b1c16882c910462d0c3f88a910faa03642ff80ef141d03663d8842110fe17cc2c980470cc215b423d8cdf19c634c2027cb93049a21ac42787af1136326c225810d11ae013c548821709862b54448806f8eee2dec37287cc809f1ebc427886b1136356c086804f084221fc16882c70896208c310824d04ce16043f8858d084a313c1e8835102721f544608265029e052403786e30e5e1a7413080d914650f463f8820b0b02121c43587af189e0d443ea88c1008e01b40c8876903b60ebc1bb83f707a21172027c44b00fe17fc3b3875f0eca1b9434f88e30e7611140274bbf8ebe238c3b38705177d3026163827092f319a44bc4baf8a022ebc3ea491f8c1e247a5b3c53719bd2aee1ed8c8e8e670bcc310867313611c2e304860310460bcc44e45938be6197a212c6210be60b1c44c847b14d219842c98669113622641638a690ae610940dc85f310d6213c3d887af199e028c050880b00d62dd416982d100da0ddc1aa844b021a22441a888c118122de22c6c5f30a6a151c66f847b14d2163433045fd8a82357a1c0c25906a2079e38587d48213192c2fe831500aa121c18b81050212040c30188890bfa21ac3d887af11322d9c3b6891314ba193c22f81e70d2a1ccc3a9846d0a0a0e041a6840106d20f6c55d836f089e338a5b3c1050c0621ac42787af088a18b4315843f073e146c0ec87f116ce1e0c6af86e511221e4c6ae4d5f8bb63004481872f137b05344de4d5d90d6213c3d78c8399060e0a5b3c60314ba2d9c3274d5b90d6213c3d780cf8c120b2412988d50eee18b421486e90dce1ab437f80cf053510a630485e511aa1ddc315862d073e0b24129826f18b21bfc378829b053210a409485091199316616482530bca09bc13886090c5618b41cf8c9f0636078c2c4818100ea037c460844503b1235616482530bca1c1437786f7193e0c6c137829901ba078c03a818111aa1d52367c6cf0341289e51380548867172c2dc83fd07120e1c3d88ce286b70d6c4118d5918b2356a1adc43306b6356e2e585b90b920fd41d884d08867093c66587d50b7217243d8843309a2134c09c814b04ca2fd4467877312da10fc48144338b9616e42888cdf08660fe2665c6010b7217241a88503113231146ac8823049e332c4b44d598c4a188c66f4d578a6214fc0044bf18c062a5c5f8876c986730cc5a84d55913a015430184571135354e3ea8501112215046274c6b8c5a31ac3154d518b02140c3ea88ad1a9305445bd4b9b8bb60d541fd83f707d20fac6a485391735026616a8098918f231c31849f98ad6166a39fc0470325051e318852b0c5a18140a343ed80fe0fb420a89f908f6015220dc07f049e183c39f43ef87de027420d4d4f85f2026c62f4ae786720cc408b82f08177183c14d89c901762b9a418c83118f93536139826f01d2025a000c1ed1392193c285812500011b4e0f682df1006272432781230da52efe691852513020b4c15049818a3a1114292891d177e26026a5c44d119932e665c82649a93338c1fb87e507f611542e98ca099c70d5c1a78ce29a8724841554d3f96f628dc501814b06892ed646c8d431a7e2ed26a3c15b11d934fe22b89a50bb20fe42e283eb07ee0d541ab834f0ba634fc33585a70a1e351656188ad15c613b41a281670fa613fc6404bb588ae0fdc6a188a106aa2e8627f88969347115c2ec897d13460f3c1fa8bb51741350e22b88d90bb219d42d3874f0a6635061cd87718726004c00480110ee134fe2ec839b07f21714650452f8c1e14ba60ec56f183934e609c8145127a065a699c2af038e0ad2698c3d106ed349e47488f698b3188c62c4ccd8a4e18c2655c3df0b41320e266851f0a52326438b45858c06177c3ae87670ebe244c38288e314ba193c18c89d30b0a2d9a539c4b912ce22c4501814b14e5310e36d876d190609925d0c4a301ea3332503c465081d267e1a783f69277096449d42ef8bea32aa171c5b90b7e0bbc62140e785c60a6c07386508b4b16c45d08be685830ae42d242a78cee267a150c44506320c6c0828bbe83bb054411985410d7613542cd83e1185e0ebc0ed81dd0a2a080416082a70542281c2bf4d25849e23da682c2f1157916c62388d0485c314ac4b787770ee61b943a085b104c907b6170829903da193a52fc5f114bd347e2a68539002134761c383910aa9346630d86429a2f188c07c4d11870e0e442ac4d0f88161024049802a9a1b193432981e51765073e15a81cf055d27762fa89dc948f1c0438188e31222291c2ff4a158bbe0f8425684ab087e285261ecc3d0165262e017898a98f717c44d64c198cce127432f4acf842631ea262c79317b21fba21cc48108720e4426248f3847a2b3c08e88f3197a173460c40eb81d61e82684c1191a52))) (q (q (ReplayFast.packedGroup 6 0x2ebc310866f13620da20d6c2b10fe206641c0843300362224099889b0f620d6c2ed84991206097c25e82ad055e04b40d6892111fe129c0e184a48703226428188ad0faa12640a58b7a835f0ac43f881990866006c44483150266226c3d88259035e0d6c2ed8499055a0abc48184bd025a06b449088ff094e12940e1857b139619fa0e1c59509a506be00d8889070222b20ccc4330266226c00d88890f6210fc22a844f1ab2337c1e8880b04b20ab40cc81af0362145c47f857f1132149c10c8ccd0eee1b540e1884d82722dec456457f8266226c00d888910d6213c3d78aa7113a2a5c3bb8ce70faa25541c08a030e5d0f46099889b0036222422a844f19be10fc12684c31122176c2bf8899109a31541e8889c8aff04cc44d824d09862244435884f0f5e149c10c8ccd0afe2de43bb82d113ee1b9434e8c98909b19bc2b6853114f510ce00d88890f620b1c084889d060626d4405824d086610fc22a844f19be1c4e099889b0036222451084c30faa22442bf88990cde08fc2b685310b3515fe45288e5199910ce00d888902320f7456841098266226c435884f0f5e22fc084870111c625bc54b89d311222d2c21f851b0bb612644f587d48563006c44487b105620e2421984550e9e1c4c2bf8d511132151c5e94713936a04641eb8ad08867006c44487b108aa10cc55f849906ba1cbc0608261055a0abc0d1808b06a223fc03580af00821f5224cc5db1802240c39742b1837204cc18a801b11121ec46ac82b109321d3c389889d0cfe191416a880b04b21af455582af11fe337c062844f18d201aa389c01b0e2622223a7c2c70372006c44486450e2719bc36fcd5111311916099889b062a01fc435884f0f5e227433f86030b02042437f87011226230c471864f088a2a5c4e98507089a320a084c1331136213c2c2810914011266158813311360c5403f884f08be12641638659113a19fc2c28a5d0b0228043c1870502130c6c084831889330ac400d88890932356436f843b086e2e1415742b1803622246a888990c8a1c4c3a786df0562113c08c84ac8e9f006c44483150266226c03f87b1058e0404349874f023212b42278cdf151a22746aa8a148e9f1ec403582070b411c4e00d88891aa20f6c44c42b1803622243d886df109a10ec158806a8dbf337c43281ab1a85191600d88891aa222643d885b107b612ac25188ff0226113c0d1886514160aaa2d8c01b11121ec41ed8ca70956113c4ad84da8b4b04643894133803622240998675115a006c4448457177904ce099861b0b4a191444c84ff1122006c44485a70a6e115c4d185b08c8b04cc00d88890c36169c22b85d90e9e14cc66f83e90969169600d88890c962ed2099c315003622245b681b90b4a04cc2e085b708ae1b7a2d2c82316da006c444866b0cea227445680a5122e1f54254c369146d04ce5b681b9062a006c4448133057e115c3224133803622242548899026616944568a9916cd16961c885a48267208c5b6801b1112227409984571122152429b85b199be0fa445844a990462db400d888900fe1ec4299853d0a86337c44884511a4a051436d89130952227430782cf18ba2e2c32844a988a211c42d885730b1e23fc2544bd387b616625c4c22718b52db63f8801b1112176422b8ac9113219d42a28b9e959335443f840018de2244c372800111b915fe103857e884b1a74132401b803622642128a278a061f524a0c42117b9246e15e861b14ee1af469448a99a5229da43fc2650d93183c00044259152109444d86c908a6116c5eb8cde884b1094364801b0c4e121c48d8cdb0036226427f8c4f1121109643f801b11322dec21248a99122006c27f889890ff006c0a888a911211f36176825905591da615e8c388b1b01042c6825d163d1b2600d8bbd11591a7609c8b7a8b27087464d458d8bea0a3c3d8803b00821cbc5278a228873011c1488196884b13fc44842eb8bb230d200dc2eb003609f628087d4809f0a44573401b884a226c00d880b04fa013c41c823d05d6131c2c0807f052210e415c82bd10461fc469288c30ebe267443f85d907ce011c5d5894e88730a44126817b00fe1ec457383310672208c08b8d29132e080c44e860f03aa1b6c5e98264884b006c405827d049a013c41c823d05d61ec422584c305221fc42128a4910460adc57344258eee1b9413281390b0d09f600d880b009e20e4338889d0cee226c12682eb0b02112c4e78047052234e20eac2df0d91006e027883900361ec453a804100fe0be417a8d09051608f413e401b8f62013c41c828b047a0bac2638047032e26542b48d29065e006c4ac84248037075400d8158884b1ec46948b8900d50f960b28cea87a304e44e7429f849e0a7a175c89105d614f462742eb86aa176c2438c4f07f60fdc29f827587d21172027c315090e01fc027864b00a9013e44e8425009e202c2fa83d10eca1cec3af88e30ece09d418a858110d6213c3d78c9b021a235c16381e505d6208c52482cd113602542ec86150cd22db433082bf08be06e462b42eb84ea326c46b81e5058e0434212804f101617d41e887650e761d9c372875d0e42213c3d7862105d61f5409d8213126e1fc4225889b0bb20aec5b642eb8c42202c12c8295058e17d4243807f0f5e2c7c5ff828f00da018443f89a914460bac048848f11fa102c21f889b07ca) (ReplayFast.packedGroup 6 0x42452d8267062a262c149817b0c421d7c471839308aa0fdc1fc8ce50ba617143d682b51832051c53382bb0f71042652d862110920abc60c85d307f211541558515072502fe018826700ce0c5404a85e50bfe1d9c372898b052605ec3af88e30f361e7c01185d90bb61ee40a387ac80cf1e5c019802d005e252a032c00d0006002c49780310bca02542ff87670e0a00cc016800d000600bc00580af0206046c61b873c8093019400580cb14162532019c0330f4a0034001800b0eb600c42f280490f7a0154232806500be019c01885e5012a17fc3ae8913123e22f43b2873b005a00bc3f487b90bb20ae44c580af02060cac5d64049805a00bc0578103131600c42f280950bfe1d9439d875f11c61d9c34f86e5049a00cc3d2800d0006002c3ad806500be1e6c3cf802304ca04e408f88b305220c9419487870a0223e409d87ad0e3a1ae448c87b911fa2924225882d08ce02fc28d804880670194019802f021102560328033001a000c017800b012a1d6c21087a50213241c20b85b70be6120c2178a3a812b00cc016837306aa24d43d684ff0f6900c63c78067031a0a5404a85f500ca00c41878108832f0b3c307875d0ece1c14378824f14fd00c63c7802f006208ec13f82c7031a02542fa87bd0c1e17ec3d2827904f902563c7800d0006002c04a81dd031a183c04a81af0f1e0a34018802f04fe065c1918aae832f00bc018827f050a17342ec807f006600b454387a504f202b4163800d0006002c081811b063e1d6c3218465124502563c780950c9624e42ef8196812b262c0d78095176a1ea204ac78f012a0a3c3c34095801a000c005873d031a1e3c019879b0f3e008c54387a518921d9c3828b2511ae0434166809483bb1c9c17c828d197506be3dc81dd0f2e06bc3c78031005e08ec13f82c705f21ef43d2802d005e02b400680030016046c418875a84f300b4017842104f202d213ec07f005a00bc2ff875d122602b44d5827982361ea211dc28d0f1d07763c787b9031a0c543cd879f004607743de8939059e0a3c3c38501169507763c781dd0f0e0a3c4c541e7887e2ef20eec033006213f428187b11a061ed20d7c1dd0f1d06363c7806700ca017c45e818d035d07760198a86835f00bc0188a4b0f7a096414482ed0bbe1afc0cbc055051e1e1c019802d0a0624d43da418d8f1e063413c898a831b1e3c084ccbb0bf2006c14784fd0f0d006e00d8889021220e40c686790236176422b839b15b61c1c66f863f0a6614dc456418d831a226400d8889021220e408d867b1336042441c801b1112063444c867b1136046c21f844f035e1f54148823d032e0cdc058880b058e1c2c048862d13d21e820d7c01b1112042441c811b031a226433d8b83089e337c28088910a62313a0cbc1091072006c444811b0cf608f414883370f6223cc17b8bff14ea12142d2418d832e06342c081091072006c44485030faa22b41488439146e011c608814b06d224ac04e872e832f006c44481091072046c0cb81af1015065e0cb843f113609346a887f1199a130c3bb889103871b942124197832e2b220d7c28d15d1065e44d801b1112042441c811b032e22743018c870a061ddc3ea86e5052206bc574880a835f160442688da832f19cc23c84a6831b042441c87b112a2289a09fc0fd016104ce14882b915ce0ccc11d82f0821306bc44881090fe2063444c85410266226c09f8823003622243d8819712da1ddc37288dd027230bc5cd4197831a22640d7889102120ac43f8418d944e042409f88230266226c6ad880b031a16340cb889d059e19120c6c13f104604cc44d81af1122356c40581090fe2054400d88890f6206320cbc133035e224408487f1062a006c44487b11592077444c418d851e304c0c9819703ee06320d7c01b1112131c099889b027e208c13e80471ab6202c5ff8369126a22b2084c133113604fc4118609021222444e88d248213042444e8133113604fc411824f003622243d88d5b101617d41ad81af113219bc65e811915ae2e0c5c0843f19be15b459e8712835f04cc44d813f1046356c40585030faa2ffc2544109827e208c167810883330514170413f8266226c18a801b11121ec40cc82c5035e0b1c09f880b06060bfc180889d11fe01ac301874f142a1b7a09fc199035e0c5409982c50f621d3c6a88899027e16c41c08101113a26d400d888902321ec434983e10b4a2b5c546865b08e22a8c66f41af862a04cc0cc82c5035e070c40581331136006c444813f06a2332c1c0889d0cde26c41b48aba827f1f54099889b0036222409f889102a215041ad85db09aa17f457b8c2f09a6113c2e88d12827f006c444807f109e1ebc0f387770ee61b9448888db0bfe04fc5d788cb06d21ca4200842283cf04cc44d801b111201fc435884f0f5e11143c9814711861d7c2ff8baf06d2100421187250e1e1bcc294882c828f1e4c22288db028e04fc6a541c3835e006c444825903ce06bc18a813303320b1400d8889038619bc1c0889c838704cc44d8ccb06a206bc18a8199058a006c44487b10bb60e0444e85f503850e06099889b06a221ac42787af19ce1ddc54b82b1887e17f20e1c259197a2a9c5f38119170632820d7c89902660c540cc8d51058906b649082ae83330ac43f88199086604cc44d801b111206bc405824d070206b444886ab113a)) (q (ReplayFast.packedGroup 6 0xd84270806683af131c0248108836b0f9c08485d4811701bc159884f0a2614441c880f9001e022c46987d7158614e4062c15716f501be12f8261002900762e985bf1755001e003806f003902362ec888b1652115c68c406f86ae00141c88d17003f16fc34c401d800e20ec03785d910d6346400e832103960c8c01b401d8c360ab42e982ab10d617641fe885d06be007c00e8b410aaa031411a81d6800f0234289886b0c36001c0028889070e0eb42a781b500d207fc06582ee9113144c43585d916820fa41ab83fc90d7116c2298b4090cb177c64b435d922217fa177c7c9055d0236289806f80de2d042a883e91a5901be1d8835c801720ec412862105e601bc046866d05de002c15788598b7e174c099c25f04c22eac00a4003800604ca42ac0031235013e001804e90a3000c684479780061e5a427c0031a0921360018ce29093000c5fa483980062cb2418c003184d021600180849047000c69445f9800617e22f8c0030be1202e0018b628afb000c2be4579800615e23f8c00312a113b600184ec89cb000c2724433800610ca20bc003082d1f5600189e68f7b000c578477b80061dea3dcc00312d508d600182348687000c1a1434980060d221c6c00307191ed60018960871f000c1c7434780060d1a3cec0030f391ec60018a768f5f000c53a47ad8006256a399c003149d1a4e00189b48bcf000c4cb43c180062642193c0030d250bc600189da8553000c1e041cb80060bc2035c00300d504d600188b88017144c09a81cb000a002a0e5c003002a1dec0068010826b144c0d3812d026a155c2a983ad0bb6135a005c0071242144c17986210552176c60785510396275c00542a98552144c179832704030fa4100432790ba2d042a88a9312290bbe33682f30c4221442df85c70ba6097c130801505de199c2878d2d10ba1542177c85104c20bcc6a1408d90760bcc310808d10a20aac2e3826112421982152c85d1681023641d82f30c420234331866109ba05da046c83b05e6023454f843b040300345a0408d80060bcc3108849055e197c12f820114ce072c694833480df20ec41282b9113e0adc2a982f3054a203428d808d0e66222c225806f0c61023641d882505e6023415c889f00fe0adc310851b11020bbc151865f1116143c08d8cdb0aae0ea4256408d9076209417982b9113e17cc440851b00fe0a8c445811b05de17142e382b70aa62e044588cdb011a314a177c67305dd023641d88250572227c03f82b70aa60bcc310851b0a1e023433386630be619cc44082ef91160a8e4ce844b118d023641282a30c4203ec490808d01160bbc4dd883b0be6120408d80b085df20ec41282f3064e179c14884fd0fad0a9641d825905de1eb41c882a518a51eb615c82b70bea155c1c382a512e62e3c1468c2c854b17d412c8621054a1eb449080f70cc20c9c4d447ad8bea09646a742ef9076000c12c828d05de2af442a8b8f03fa22a23d4c0a3051a02c23d2c02d09ad1e7e2ec8647167e3314449438580060c541c2838d071e1e6e32585df00aa15ee2ec848714721dc226ec4dd0af5006e49d801a8f2f29cc00d478f93f2006a3c5cc1d00351e1e63d801a8ec71d8c00d474f93ba006a397ca5f00351ca667e801a8ac3158400d44b18962006a392c9fb00351c4e612801a8d971b2c00d470b930a006a0d2c1a500351c1e5b5801a8daf1b5c00d46df935a006a35fcbe3003500e601c801a8d7313746804655921e006a23fc47f00351916661801a8bfb34d400d45f99176006a2fbcd37003517c64ab801a8bcf28c400d45cd930e006a2d8cb6f0035169669d801a8b2b338400d458d9596006a2bfcb53003515f65be801a8af32e6400d457799a6006a2baccb3003515c632a801a8adf32b400d456b94ca006a28bc5e70035145642c801a89e713cc00d44f192ba006a264c4c9003513be552801a89db276400d44eb959a006a274c57d0035139e5f7801a89cb2c4400d44c197d6006a25fcbe9003512e64ff801a89532d1400d449992f6006a039c073003510ce4a9801a884b29b400d441792fe006a1e8cc4700350e4e583801a87132d8400d438195c6006a1b4ca6300350d9e562801a86b72a3c00d435194a2006a195ca6100350ca650e801a864b259c00d431f934e006a187c93f00350b864b8801a82df05bc00d417382e6006a0b5c16b00350ac6273801a82cf059c00d417182e2006a144c367003509f62b8801a84f315e400d423b8aea006a0eec56b003506be2bb801a831b130400d416d82da006a0bcc4e9003505de2f8801a821317dc00d40bf8bf2006a04cc4dd02ed025626e817880cf13bc00d406589da006a02fc4f10035014e275801a8093137445640338ade006a018c4e5003500be25f801a805b12e400d402389ba0da2006c3ad00170ec41fb400380ce0c5403280310bca02542ff87670e0a00cc016879b0f3e008c0068003005e002c04c87270c4202bc081831b058e02fc0248109031a014c60c85c70b8a0ad41fc81ab08ae0b12029c05f000606341c480530062019c005800d012a0934016802f0bca17fc3b386e5015e040c4db820b0f3e008c3cd80990e4e099409c85150a1e15b40ed87b501e61e2a0c6c03300ca00c404a80670006002c00685e50bfe1e7c011879b01321c9c3b386e5005a00bc057870502060c6c16380bf0092) (ReplayFast.packedGroup 6 0x2b8404d809f073a1f44281888b00660e243ad803d0ed60d640b9806b07be0dda1cec39d110e011c36b439d851e13fc4458285808e17e213bc37102ba201c2fa827715c20a3c0b682850ba21d3c4d7427786e2057440387ed0172218c42387a70af21f44281888b0aae20d4296881f0c420c0c1b880b90fda057440385790fa2140c445876b073a00cc212884f04ee1e9c42388630aae20d4313852d103e17d43338c9d058a0aba296c24f143e288446782cb0e061dcc464852d166d213e2fa82830b7e174c5d58bca8aaf17d414682f9156216521cec39d0072221a1cec28917720d44186437182ba201c1ce80a309fa0dc43e8439d89f2221c011815d100e17d40428cf6867f1d9c3af86e511c62ff20aec33f073a155c0ae47cd8dca236a2abc3290fa10e9e1d583a706ed0ca61aa85db146e2914011415d8aae0cfc3e8839d005a0574447803302ee1c4c2ed8a030eb60fac618415d867e1f441ce80b90c06057446787730c5618b428d843f0bb60e4c2e68329120621220aec33f0fa2155c0ae82d5106a08f446d8755827210e21cec7ed02ba155c44380b9058e14ac0a2824d11ee13e446787730e061b843a18863108e1e9c5ec862b0d56130c30085ab0c0e223c267874d073a19c438d883505a60b440ec8add06390cfe0bd8ae10aae176c27e802d067d155e4458965111613ec3f685030fa21e5c05c8527087e18c43bb86e503e3236c09c832482bb09343f6807f0eaa09c4476815d03e213e4443869d01721fb403f824d0eaa09c4476815d03e2056c43188470f4e236c46787030ee6155c41a84fb11161e7611e85ed852229520f8c0b903e2149c2f688db119e1dcc318843f0f3917b609c814516f6221a0f8c15b049a02e403f8847111617b444781f1119e099409c88f100a907c6301807f0ee61dfc0f887148bdb093405c8863108e1e9c0bb876b0e5e221c2e488f7119e1c0c3b98557106a08f43388c0309d905763aa88ed02b6093405c87ed108e1f4453c85ed0a06057436d88cf1116244c3b98715111e2b843b5c02d0e5d1c5603f860314ba193c5ec8a9713a6109c1cf87148eab1b9c37f87ed01721dac41a824d0dd2230c13288e3063206fc3aa86308ed709343f686e9118623e43e88265027223dc4438657111608f421c4755887e1fb412688f7177a221a3a6c1770066197a32bc4fb0649155e18c831b1a0e2f6403a80df0d2a111438d85211925144e289811105e1154614483ee89e700cc32e43ad806613ca05cc88d0aa2155c1d687ed106a1f3405c84ff198a221a0cdc5e7196a01aa05cc7d108a618642ec807f11162ca43218b490572221c40f824f1a4a1b6c37386f1122613e421984ef111e201c30782df10060a6c4e480b90336067c3aa876b0d8a117c3a6846d0cad1f362298619106a05ec281888b16522d24570479f8a6e17323c7c5d914720fe21d6c551111a0eb43c7888b0fa213f457084a986aa12a23c7c3ad0d31032e04d80ca8d6b185c01781dd0a311a6628187d0875b20d435a869919da33941d683a5110e13fc4458b2913411a6635a86990f1d15d605f816d0b620fac2ba478f906a1e3c44584ff06aa221a35ac83507ee28e43cf86998d6a13e434c479f94721e3c44584ff17ae221a35ac5370d691e3e33b823d0a661e3a05dc19d01751c2e33b8a4c8aaf15442ab888c8b4b063405f825b0ba9155e41a85570b4a1f4444584fb0e1625922abc2bd0bb219dc2a28aef18f219022a8c88d0aae1f442a885a58a06222a2a8c7d1181a15444474557911a16942ab831500fe015432586b5111e14f46648c2b1471155e44683150b4a1e7c2a28bdf0b022cc430a85568f3f1e7c18a85d900fe1f344bc80548f9b1e7c18a807f1472185c02a85811662155e0bb85568f3f160418a85d900fe14cc2a18cb71472015430c8581062a2cc425c8073161a1f5415f86cb8bfa1a4a2d2c88d0b4a26bc01686cb137d1e7627f8797110d1b2e18688870a6e28e43cb46999856221a0f5c2cd020a0c6a0e0c1eb0381169627d888a8ab712e403986930faa17f22abc03303f1154e27c817703f10c3627f888a83f3197c32e859b010e040434981f90e660c322a8c17b09fa1694570451386be0cc417a882289c30ae4027435f851a0ccc19c82410f5d0bbe04f827e856701b403542a5851e1b2a100c28f02da1cfa0d3c09f00d503c60b88389150a0a02045c18f02d601aa041c6e51a4900361768c05066607dc078808300d5001e005883b104a001c037808b011a00340d385b90bb6154c2a883870565069e41d8007001a022c100885d07f22d042ab81a70f39003644f808b00de228428d801507d6003415282ef1682189450682af101a0b1c4e9876d0dce1e84048884085df0fac42e400d8bb600342a842b3801e069c07c41d78372154a046c8251076002c003808b00de186c4e688a103ae0bbc2e785d9011a186c037835f002a0a9450682af101a0b1c1598a3311010a963bd82a486bf13e40c642ef91262cbc59f84bd0ab600520ebc00b1142209441d8007011621ac037861b139a1e7c2ec808d0c3601bc0eb888105de203417687cd051a21545c784f900350bbe2ef899d0ece1b9412682b3058e23dc037861b055e1fcc57e8abf0ef5075e1f381d70ba90ace2ef899d084211943ae86e70e42244c47689ab0ca6056c2d6840903ff))))) (q (q (q (ReplayFast.packedGroup 6 0x19ae08d84ac8caf0b7c43d41ed8bde343a073c60f03d9038e30780e681c3038407145fd870e319a289c28d0a2517a62f48a068bd70c0c590452f8bd614ba2fbc5eb123d17c6031885088c319dc2304487890e19f22f3c4870d01047e243811e88bb121c22e44ab890e1a0a1dec4870779120e24384828903121c240400189560002252c4a50001129e25380008947128c00044ad895a000208cc1190001047608e80008227044c0004115822a0002237c46f000111462288000889f113c000411b8236000224fc49f00011286250800087af0f5c00043e187c200021eec3dd00010f6e1ed80008937126c0004497892e000223bc4770001127624e800088f311e4000447388e60002238c471000111d623a800087ab0f54000445588aa000222cc45900010f3e1e780008b4f19bc000457d8cf6000222bc457000115ee33a80008aaf19ac00044f78ce60002277c679000113560ee89fc88c319a433a8bde84eb076c13a802f08c2135443344618a6e26fa13ac2750f961184274c50110cd135613a85010f9511860ed842506aa0f8c1d744258bae15241e8427584ea175c0ed802d084a0d5469f845b08a61e7c008442583b61e5c13a43af8026004400486fc864301fc2ff427584ea00041d78801084a20bc2308819059221b40ed86ff0e061b9c48888ed0f4231240ad832088c309d421281db17be219c26a8461097219a436544d589fe21bc25c83070fa9109643384251032013c230c4ff10dd013e15c8677047a013a212c3af1002219c0ed83b909fe21bc219823d10ee24240ad85ec875f076c1ac81db02da09d4000886700fe2f7c30a83af1032109427f899d10de217c334880b051e23ba212c1db0ece1b9446e813904010ebe13a8bdf03b60c0c191c25905490c86048831f10bd09d602382750522046c05b4275976a219c2ec8457178a121c186845719a2176448186fd0c96076c13a84ff164d0c362e586170f1d09d638984570bb2011c4d185a70c86143c2bd83e90e0e0afc0e9c1d3034908c6084828900bd076e0ed84f910cd076e27e83290f9507665958937088e2dfa0eac495091e01e423041b780a613a428785cc83370fa43b8418798ea190c29d8cf080f717fc53887670ebe1104223870511c625140ec4001800201ec57040c586d60fea03dc0c5030e01ec2b8888a830f000467b40e98b6e2f3a03dc0010d310156118822300d50006074800100aa20d403d8887052209d2040c4f90e9901ee0008055106a19c40ea80c5045e05442a084d50d762e242cd8c2f074a15b467680b900f602040ed81b7032102e630f819a8003075402a8835018a000405c888702a2150414883ae817300042c0888f0172075440f817b061a201c2f582530c12061c621430d8002015441a84f909dd000644780b903aa207c0628055106a08bc0dc88470f4e222c190877700021b9416f88dd100e04e45bd888709ee05b41864321817228d40628d49110d0006127807f0c121db4000877683ab075402a8835018a0adc11780b90c4e013c411832303460c841b3827904fa19f2190c055106a0a4406284fb09f2222c44380471319075602a8835018a0adc117804f00aa20d406282b7158e015441a80b90c4e0b1c19082f305da072c447867d100e093405c807f00aa20d4062804111a62634048888704e21b9c621418789f207520a3c24f0c1201fc4b689cf0eda1b9c37889130da5015602a80e99116031427f888702a2195a02ac0551a92031202ac07f062a015405c80c50466221c212828f100e03a409c8149029e061c46d875b09f2233c019872f0ee60cac0338903128e10fc1b589830c6103a64438425051e201c05c80c5046605ec43188470f4e03a4163830d02b6051c47640e9818a08cc074830d808e0642074c887061a01fc18a80550c4213e40bb80330cce221c3d3884701721604212828f100e05ec43180e9028f1ba4461814681d301fc443815b09f205ac12688ed04e603a4168855711b62b64036806b01ea2b4a2abc15b11da0b4403f824d04e603a418a817b018a06e443187a7119e1c0c569810301ea0c7408f806d1181051e4718146884b0314119858700fe0c5402a830d018a04e40a4814f0eb61094403824d11b61b6c3738047032a056c13980910165109604d89a8861b02e4212881f018a218c42387a7061a0a3c40380cf09f613e44458cf9110d0c360628557110e14b41864557818a195c445852d8466161a276c20501290ebe11985db131a315402084d5031e0ebc0db81da884b02e440f8315018a218c42387a7027205240a781510eb6221c03f805511ba1b6c46786e70e061dcc62c84f9100e05dc0b6828f07cb097443c439d805a26fa13bc0bf185909d627c84ff1116011c338823d032a17f40b585e70d5e01aa0aecc0300e60bc42764111822e105a062c07f02ba201c13b805504ea03144438ae109f217dc46987ae818b0574403807f04ee01541468275018a044405843718496105a062c15d04ee201c03f805504ea0a3406283710be202c2062c15d04ee201c03f805504ea0a3406287d1008e02ca062c00f000a05ec06242758136027c13a84f9110e0dc61468cf70fe20f94608875a84eb09d41ac8ae084eb02e4313802d06b21f44281888b0bb60d545de8c4504ea0fea1acc0470af909de0ae880706e209dc04d809f073a) (q (ReplayFast.packedGroup 6 0x32fc158806b06e6277c0608342850b08cc142403f80fe00fc1ab87a906e626741448884850b011c0d241ef848e14ac3fb85290a3e146c27f88a1050a1b6c46788c30dce1c0c3b9875f09f21114119885b0f76011c258881103de20a452480cf0cfa15f441f41ef846612c4408824d00fe0fac2b780c1099e0a4441f84f1015e024404e82730f4222140f782d318922d7c34a806d07f20da403544f18466040c2f8831b00d60b1c0d1827d06cd133e3c0878e850b13fc45088dd04ca20a41268811051e030427c8284848f13fc45084f90a021f6c1238265049a204402384e4848f14043ed84ff11421b8446787430ee618ac31885ab0896133c1ed834b14a5091605f816d0b6209142ba847f18420fac0fd87d500aa13c412341d58eca1cec3af88e30c5a18140ea46978d2e23223e5c43f11611f262288c068f530f6c1bb47a79286028c2f887608f1f02dc2f8806a8f0305ac4c7477d82da12fa3b8c5d908ae18fa36bcb93178e09d410782d1063115e62bc809b0dad1c662748c628d8f11c4279442b847a136a1a6c2530c1e195c14d86c708561c641a640bd817a12ca166c2cd1721142616482530c121bfc38086f111c60a64222862d09f614241cf84f9070510c60848289086104762ef8a5c822b045408e806a8eb706d45a4473987b60dd239bc3e100011cd63ea85a08e37236c37088cf0e861dcc50984ce8e2f112c4e74245817e0912283c39f0a0e0e0a383c45108b21e6a37ec3fd0ecd1bce01681dd18aa278c29886230a3215bc12b812d10911b4e13e859c8d2300b42ed83550d4a0c942b88c4513c604ba0cdc11b0f5104ae27e8503114204ac2808897005a0d542ed869113c631140cd88b0825701fc2ff8421110a13f40848551051214044ef88970e4e0c94095830e8d9710ec24146bb87b619ce2be811d022a19ca353c5db18aa33ca352c3e9089e22c234cc3551852278c34ac455089e301a237c3e702120a2423784148d2311544df844f0a62301a279c17709e51a0608483e70d011a1e0238a3b120630f2341c5e301b2237203dc68d04e900e601c807a819f00e406740bb807202ea33fc03918d5195601c88d48c6700e45df4429807210a22eec03918b1168e01c8d0c8a4300e4343451380722602150c039054113a601c8520896700e4466422180720882231c03908c503be01c80ee895f00e446041bd807206f2239c039095d10d601c8bb2880f00e450443fd8072339a1eac03909650efe01c886086db00e41b643bb807227da1dcc03917810ede01c8bc8876b00e456a42dd80720b721d7c03912390e0e01c838286ff00e4379437d80721c6a1bcc0390d290d7e01c86a680bb00e402e435d80721a92190c0390e2d09d601c869084c300e44164257800a003c0ab424582da19520edc069048906d630b861919ca172c2e485d717da18cc1fe412f802633a2063c51306bd016e23984a480b310dc657405785120dba01cc07f00b20d5c063805710be108401c85d10b76076c0c6802f0dfa213406383b9076e240c21f843516b224c4434873480b3251c01c40578072173c2dd83fb0072170c0ed802f0512095c4d24039825e031c1bf837d06f2016c02c8057036a1084648835700721f2c0ed8109046215440b386fc807300e42744257886221320dac0c704ea21cc1dc83b506421d9439d8a5882a70d5c2e283eb07d20d1c42681dd0e2504be063837f06fa0de402d805900ae04bc2108c9107ce076c0a9412f825e031c5ac835d0e71054e11884eb05120b84102837301422dd2097c0c704ea112c439403984ea21cc06383b90776176c0ed802d06aa134428d803910ee180c60f83bf0ef900e61aa81db064a00b4063837f06fa0de402d805900ae04bc2108c91046213ac2c680390bb904be13a8873018e112c097835503b6176c01684d10a3609d443980c707720edc1da8b590e6e1cd430085ad0e4206d412b412f86aa076c2ed802d09a2146c192827510e6031c1dc83b5025e054c37e826110321f24304843f0e6d054e1aa81db064a09d4439815302aa1f2c3f387c9087e1b7212bc40910bd031e1d780c70afa1a62063c3af018e21dc2d38698818f09d41d7864b0cfe09d42ef82570f021aa43be88e3122621cc1dc83b703b6274c54b851b087e0e74433896f0a02310c3f387cb0b6609341278233100220640b6856b0ade0fdc4d28cb10dfa213411880c710be21040488410875f09d443983af10ce0f5420381db0d0621bc1ed85010f961aec1ad85a310ee146c3018257190a1df235dc2330fce101c13a88730faa11e443b896f1332095a237c3db08de0a24260884d06dd19ee08d80b0875f1a641ea85db06aa278c33d83af08aa24cc622467b885e10dc1fa440786fe0df41bc805b00b2015c2ef85e30cf621da1eac1db04ea21cc34c83d507b6128c000843f089e0ebc26d84c103ba1eb442f85990cc6178c28d88770c06101c12b43d587aa1154251469990de1a0e13a887306fe0df41bc805b00b2015c0ed850309fe1f2c5aa8797005a0c944df8a03087e1154227813902a2052c1d787e70dfa144466683eb0b621ddc3e688008d030a2420a458f88ae128c2c784b50b8a197233ec3db0b4519ee23a8c90874b0dd41b983a500110e0614483e7070221341fd467988ae190a33ac4a3095a03d408e867380d60bc4337c27d0b41) (ReplayFast.packedGroup 6 0x74a010c5e50416015401080af012228443d040218206044c210868e800b01144408c810092224c03787f3049a214c3d982670ad6011c1328139099a2fcc42c8005002a0fac06080550322056c0b5806b00da008412388ed01260b4413a402190a61ba437388e30eba31241ee837502f200c42b08261113d00160028cd106ae0e9c01083770fca01441de844f09422d0405781ab15be02a407e82b483f7078c257404587ce0124640826905120424170841501fe07ec11884eb040a01ac022837306ae027400a41fb805e07ec4d24269831a059c118406f8fe601bc44083e71a5e0124640810905120b842a8804713be028400a805503490926048824683f710c41448a81168103262538113019101be461875f18921fcc1338269114209240e681d300de227a0e6c7d7190213f42ed86a506aa2dec016837309a205340aa81fa80df099c18a87f30802230c3af8c490bca09a445087b3119e1dcc38186db0dce214c2ee8825052607343108249049a05ec19a82eb058e01bc1ae8ad303210a4e1248adf015e04643498293066a0d72149c2930165092601e80470fae320427e85db0d4a0d546268b7b09a21e1c0a681fb9a3e0d120e6c8590c420c541058319063a0b1c0818d3315be02bc021804704921f5c64081f703f613f4626817700c901be0a7806f03990d7608c811300d6015413c81a306cd0cd6194804885d7233c38186db0dce1e84476809306320c6c0f18075095d074e02386271666176422b808b061a25d4321863f19a2005402481d284d3230c3af8c490db6244c37387f30bca0b545c68a01080a29742fb889f104a115c13482ea85cf0934173432f85aa0a9e12682a705cf3364132869d11250a9e1268a210fae1b6c46786e70e061e8418d80910206011c05742698bb207fe4a68afc831f0f840e5413387b612b2045c457120501de1ed8598800f10843f4824d0bca10842ff87670dca001c0ff82df05aa20f4413808b00ee0adc13287f5027223dc5bd88948117001c0ff82d5107a099c12685e5084217fc3ae86e716ae1d9439d87670dca2c6448982e505ce11940818823091e0e5c2498443078a099409c808b113e08b409984fd08721f62099c89f045a04e413e81330fb2050c0a08895145a1672099c22d052205ac0c7408b88ca0f2c099843516ed01de00381ff05aa20f412685e5084217fc3b386e5058e192c045826500ee16042438333052207b628187d880ef04e444f80770fb2050c0a08895145a02d62ed83928117001c0ff82d5107a0b1c27d84fd113e1f6403bc291047a0cba038c2291045013e15c8d1905822a4c59f400780e2001c0ff82df05aa0b1c03b8139009e1f0c409808b104a13fc5bd882081170a4433b823d0d5e1bec045404f83fe01c416a80770272179421084650bfe1d74390804f0ece1b9400382c70c960a9c1ae80b503da09a4171c0471a7102d6325846503fe0b5400380770bca10842ff875d0e421d9c372804f058e01c4153835d0dce04e4023873f02b605ac1238823012202d2153c1390f8a0a9c3eb84ff16f61f4a153c2b9027219dc1538a95046e0ac4171882306690d7609c829103da09a42ec84ec84d320dc4d983c683db04e427f8b7b106d042e2ba848e80ef07fc2f284210bfe11943ae8721009e283a038c00703fe0b941738465084217942ff875d0eca1c84489873b17f2140c038835d00ba07b438f87510b5a2ddc236837b079a31ca038c5e5084210042ff875d0e420cf43b2873b0ece1b34489800703fe0b5423284ab00e201dc5bb85ad0c1a182c205840904d60d940c2870d02160dfa03bc5e5084217fc3b2873b0eba1c843b386cd00ed042e1e48269091901de232842100e212ac2f281ff000e1574224818505aa042c03b848f04d310fc134444982b609ac5d4806684d304e40a085030a022bfc13483c7805a175c26942698a022b0c41b8aef0fdd042e2328421021504ce2af8563078e1124246400789fa001a027c5b304d2102a003c26703fe0b7c16a82c70842179412685ff0ece1d94372873b09f6119421080070f86204c4128291047a19dc19b81030312123c410843f0eb5001e30d80070f8a1f5c2ec82b90cee0b0468c8c750a6633fa003c5d90802008c2328421146e192c2c680070ba6013c099458d906e13b630d81ef168623dc3f040078c360a4415c804f055e001c56f8647087e30fc24742878b36011c4ca84ec83ff10842f2828708ca10842f286e70e42244c4d58653138e16b42ae826f0812056c0ff457580ee1232278c57d02360cda255c4650b510c463ae89130dce180c2ef82d515ca193c26f85848563118445742858afa24a213bc28b02da09da0c3c8d9030e1902123c07f147d07be23084aa807f189c01f81ef107d00fe18887f7007e091c09c81430fb608bc21c403f899a148c45083110fee216c3dd803e83df228c42d87bb06221fdc15885231142133401fc4cf02561f6c27c81ef007e0a1439344cf8ece1d7c37288e307710ac6451824709fe22840a187db02720c54451807f10b61eec27c80470932204406782b110510c460a2852b048d0ac60238499114608cc2b7856b0b0e06440b582b10a36151c603831106ae1ea42c682a311090c4631287270f721dec060893100d60c4405581cf12b10ac602384cf0bce0f6c1ba82b10b39133e0b580470b36))) (q (q (ReplayFast.packedGroup 6 0x1474190424584ee1efa05cc0b904890d96178859e848b074c1b286c1048a19c417c836d0fde0dd43a684fd00421efa1bac5c90bf90db60e984f90b2a17243a783678a021efa1b2c6710c3a25da122c1d30ce20be42dc85db06ca1d3205cc1d30ce217d417c861f0cc2300c23e80b905e232fc2fa81d305f219c430f866108e211ec3f5807f048a1fd44ce875f11c610ec1f4851b1a2223242ed87df156a12f42f5424583a619c417c864b0c2a12e44b1856d048a0d9627c87ee868f176457e86c108b618fa0e9c1d30fe60d1c3f785db06aa278c62783fb0a7e0fa4360435d8bb60d5445889e312920fa42fe86c086b3093c3b687770de21c1437280dd164a086c1ac41d38a06074a1acc13b04e90d1e28081d2857f1884177427f8b4e0d6a122c7f708c214f466e8c4b0d81074e15f87bf051e074c27c80bf02da0e2c47784ff0fe5074e3df81d30fea09143ef86090fc201f4200828f049e01fc023827f10361fdc1678c4309fe244c3f98c7d0c9e088c3d4855d00460d5c1c4871c85971334267427f808e13fc27c87f304fe08fc25841d38f7e074c15fc7bf048b06b43f741d38fc209143ef807d00fe26743b38705059a1f8c3c4836d0fee1b942ec804703a60afc2e9825b17561c7215fc28f0fc21f7c3f18789163e01b402080b702060c6c1658462848b115c56d828f057e11843f984fb09fe09143f742bf857e0142197c45f08ca115c2bd83db09450bde28087ee85df169c3a642e785120b8448280ff0905080e29b88a68177028c54385fb07ce2ec420c8bcb10e222dc3d3820302022dd2025c04b04a602ea14ec4f705390a9e2be829d822a0cda14bc02f0a310a4e27e872f158509fe0b680bf051e2c7c39985d104fe1d8c0d3411982322ada111c0470e7107fe14b85af053901f60ff828f00fa07fc051828f1a1628aa056c1ff0bf6028c1478223145602b43b08a82815b0104056422383fe028c1478d0a82b306e40ac41ff83fe06b443e41ff804220cc0ff84ff000907fe02381e789f213920e9c09b04ba0a3c2fa8283058e27ca0e6c60f059e2ce2056c119015905a61118168807700ec60a4021808e00820e0c485085e1ebc1f084ac81ab0bdc177402186b22ffc01180210ad2208c14789df17ee1ed43f889948153046c278857d0e6e1eba022c11b016d008604d828f12be208c0564017889618c200ac42f0901001600b889f008a17640458005101a115c668801504b602a2002c02105920a9c0024021800a005c44f8045104a186c010877116660cbc412880d04b202a600b889f008a115c5de8c810092011c14789e5054a1eb405b4021802e227c010806f87362cfa010c017113e00140dc804508ae131c27c8c810042203405f816d00de267c2aa406f805e143c0324057870e0f3c1a784ad0946015c5ce4021898e005c44f804508ae001430d832f11422ccc010400580de001440687f301aa3202037c7f3002e227c02284570bb206d451687711666022c60089bd0709011603787670e0a011400b889f16f602a464d87f3159e0cd409ac355098e17643cf85cd07c62bea037c045002e227c624888118522f5c4354045808a224c3b386e5026a33644068705193601bc10589e4826b1d9c3828017113e17643f98005101a235c1638135104a186c15d8aab10d607fc32341358ece1c144498c9b0416001440686e5138627943eb4017802e1d9c3af86e511c604d200bc1c1002e01166248045110104d60e08893026a1f5c5fe87f3000a035440641c1838209344068135035a1f5a0e0c69d002e0704132413582f6320400b81350383230c3af8c4902f3346c440413582f6320409a814106aa176c13285af02f21ddc27e862b0a3617320bcc17b00dd04d609a87f2806b0464089806a802f00d4406801702f207043eb8c810bb60d5427e85cd0a36079c31841c1851e06b44498a6b12de13e446488a102da2094181801a835b011c5ff8a37032b008c2bc4179806a20343f980d50fae320409ac4fd064a02a6697814d02aa03f200bc035101a02a43f980d50fae32040e684fd064a34bc00b814d01fb0fac1a340d5866a011c14784991036053c0a4801481531ddc36a870500de0cd4023828f02da15e424c819514d604e410581c501aa0c72037c6d50dca1c1442987b30fae2b3c5758a91028204ec06a81c1077500d600280350eee1b941734035800a01bc01a8475114225bc54b8cd7112500d603783150c4e00140dc82c510a61ecc054832f019e2284412817710b2188401a85db005a03f42ea830507d606b201ac24d10a600d2037c005062a189c0dc82c5049a214c3d9806f065e228405480cf02ee209442c862119aa03f401ac89314d6130c0a28261089a00d438d40fd8bb61a94192802d137e175428d83eb0c6203e421f8cd1026902a627c84fd0046224c51b87d680df0f9c03785f30212228427c8a970f96224a037c3e7062a189c0dc82c5120a2a2420c8289014213e444988b10d4a34b421f845514162d0400a896d0ffe209202ac1b9057d01462ec867880630f740354021912617641cd83f7134a0fe44be85c507d613e45a0823b06ae3512002c00500de236a002c69d009232040228005104a01bc46e813910a61ecc067889f059222043f9824d0bca011c010819102b609bc37486e70dd61ab43ae877f18921fcc42987b30d92) (ReplayFast.packedGroup 6 0xaf615e808086730ccc19c82fd0fe107e629588c8820f041c087835e80e701cc0bb80330b360bc40fc419d8c1e0a6c0ce80bc86cf1d243588d4c80e32ae45bb400380e2000a1a3ca19055907c60b585ec83ab094c16f860f05362c542fb41a1887603ec24040b986aa1732018c115094e12b423c8030810302e43fa808106aa0d1c1b384e6810302e43fa81f10fee02043f087ef09f213fc21987f2817307c43fb862706f602e43f784ff03421fcc21081d50fd502e605c87dd049a0d545bd813904ca233c3b98bbd087e18c428d8c5086f702e43ee824d0bca17fc3b3875f0dca238c1328139078e1fcc1bd86310a36148c3f785db06aa251c26c437b878e1fcc21f8bbd06f50f1e05c87dd049a17942ff87670dca099409c8b7b0b0202e43ee824d0bca17fc3b386e504ca04e404087e1152a24f421c42038c0e110453741f183e21fd432580810fc202e43ee834704061fbc27f87f30706001c3f5839187360b9a1c1c67708ae0d7635d8132840702e43ee835509ce080c3528453000e30a43f5434781021f8427d84f90fe61fbc33b83c685cf042417341f183e21fbc05c87dd049a0bbc27e83cc85df00b419289bf0272146c4f7826483e3180c313864b01721f7412685e51886244c0f887eb07ce13e40d082eb82120b9c21889a50a2d07c631380b90fba001c0d0c4c701021f8427f84f90a021fcc3df857d047a0f6c33e86731a2210ac0994129895a19642524081810202e43ee81f10fde06843fa84ff0fe604a427a87f703ab17cc27c85010512154401987bf13be1c4c38e4129810207c43f784ff0fe613e423740818fd604a43ef80b90fba02042dc85cb0c46188431287f70d82001c22a884d07e902063f580b90fba07c43f781a10fea13fc3f985e501021bfc38087030e0a244c4718911133a13e428083db0f7e011c3d481d505d610fc2278a970c6221343fb851b0ada169c2cc42eb81721f740f887ef03421fd427f87f307b6179417587f714ba122422f822b006a1292175c3db0b4e271401a813283ab02e43ee82c705aa0bbc3fb408181721f740f887ef03421fd427f87f303aa112c61d82c705aa1fdc2d3808083ab1fac0d087f50f1202e43ee81f10fde1f8c27f81d5068e0c6418d8075020a0d740f1820f05d623b446d86e9099a308a1aec501095d0d1e05c87dd03e21fbc27f87f3058e0b543fb85010b4e1efc3a68023044507562f2810d133a108415188d70d1e14a416881d483e30d541fb83550bb60d1c1de84550d8227841de834708aa1b0421f81a10fea02e43ee851b0a6218c43f987770dca13ec0f843478bb60d1c05c87dd03421fd42f285ff0ebe238c2ed83bd098e1f8c1aa835d087e0e443f989e30d820e5422288750c6218141c1439183421fd405c87dd0bca0e442ff435d83421fd405c87dd0bca17fc3f1878906ba18cc3f943bd87d234ba1c8c7e30f1218ca1c5c2d115e90e1e1698270834306841c384610fe50e1e1bd81a109f6140c01687bf137e18dc3cb4347884234543f541a183420dec09487df0c360d1c2ec863f08a6116c61586c0868f06841a3820306f50d1e0d08581070e0e4422983e9116215520d0c1a107362bf20d0c0b90fba06843fb82d50fe604a43ef85d90c361f8c3c487710c7e001c08688d708a609343f58a430e020d1c1de88c304ca048c34284f9098106863f981290fbe186c32581a118960d1c2b681290fbe186c18a83c70815068609487df0fe6186c57f85010f7e13e42ad412981721f741e482c904a6179437f86e704de244c3788409071610a43fb852f01ce27242af812903421b4436285030cad10a620480b90fba0f243818911071613fc3f7802d0f121f8c1e787f50bae0b2412985e50dfe1b9c137815b04e202440bb84350852019458b823b0d8110d60bb8203085302e43ee85e50bfe333c3f584210d490e2e20487890fc602e43ee83c9079e1fd416482530bca1bfc373826f02b61c0c48889130de20c543f984350fee1854334803309e610a457e847114ae0e2a21ac2530a5e039c4e4850b02521b3a214c6150cd21dac019840b8aa61fba204c0b90fba0b2412983c90dfe1b9c3c487e3079e1fd42f2826f122613ec27c84df0fe61fbc29787f70cd20f1a1e7c6ff0dce1c0447186090852142431543c981721f741e487f50fc61e2406784f909fa1fbc1e6c3290f7d0f2605c87dd10da115c1e487f30af602e43ee82c907970c6c081813287930f2410e87bf09fe13ec3cb87ee879302e464f87dc86db03ec36541b1897a097c2ea40f9836203e21b3c3e304050bde230875a851700cc333424584fa08220e9c45f094902e605c824503a60bb43ef82c706da1efc28187f700fe1fcc17b87670dca1d7448986f1049e01fc3f1878910fd09160e9802105161fcc12287f508c20f1c1b387ee878f17643ad835508b6114c4f186c0848b074c01083c704890b9e1f382e6878f1efc28d83bd8a0213f41ce87ee85ef1efc1de82f6848b02e414587f300fe09143ef88c90eee1dcc372891111ba0db41de8a94848b1fdc30187f303a601fc12287ef0c561dcc4888021077b1efc27e86910d7e0e2e4ce87ea848b074c28084f904890a2e0e9850309f613fc3df80bf02da1fbc145847f05010dee27f87ee86eb238c13bc52504ed02e605c87f306da140c3df436d8042074a13bc4450276)) (q (ReplayFast.packedGroup 6 0xa3415e843310460bd41128330824f049c1ea868482230cd412c8110837b18b44e086310c0a06f4132428b891a0a2a0eccbd911ea07621dfc3db0bb60d5464786a5077e278c60380230a7e0f421dfc5db0d310e1e16982d1049a12bc69383b48383024c1c3418584262a4468383bf030902a608d8ae905e213c40e080a889db11c458d44e98f1a1e54010878489cf000c3eb44c986ae115c1fa437b84a61d2c5a7414d8c2e1322040c14d01010cae1958080807700ec04041b983720dea270c1b91a3905a60b4808089a714b4040408f811e02020c3c18701010ac6158808083b706e40ed412f837204ba12bc1b904ad06960d2808089931da404044c58ade020225ec571010111f65ed808088b306e426241cf839e0202228cd1f010111265dd8080886b06e43cc41a983520202207ca2901010dce0dc8b8e846b08d404043358f620202193c1b914cd0b8e1938080858b1af404042c38372253a0e8c1d1010107260e48080838f071c0404227844e0202112c225010106ae0d58080857714ec040429d8372156214ac1b90aa908be117808082af06e40ab42438372090a0d9c1b9036508ce2a7808082ab06e4161414f8a6a02020a4c547010103e62a28080816b0aec040408d829e0202022c1490101003e0aa8080801708cc040400583720b12001c33501f2001441d82910006227c007862105e60114005833508420dca022c17709ee132414e400b81f20a540028003113e003c005883b00422034126807f066a17fc3b386e504ca04e405a800510760084406807f0bfe09343b386e5011a0992007c8a1000a20ec010880d049a003c4e987770dca0994022808d800a20ec14882e31125011619a82ee801f001441d8021101a093419a82ef000a20ec010880d049a0a4444984cd008e1c5c0224003800a20ec07c8021101a000c23e88810572186c14a808d0bb2003c32343df86aa2a5c4e9843f0a3632a207cc25f01f2097c1488335104a01fc207825f07ae2204003842111420f7c44f88d908fa2ab42648822881f097c206c29102362ab21efc60910e90dce1eb888084bf001441d40f980422032007c45308b6176430d82b906e6003c12f80f900250dce14883e707f6011c5d580b3013a0d0a0d1c1a30101000e00184e081d703b4075416f82de0f7c3e0832906e50f7e27e816e86e713e4404416f884220141f3828902120b842a880a113be1d1c204837316ea05bc1184373884220141eb87c105120dcc1aa854a87af04242a88289008e09a44ef87b4814701f43e783e7014610d45d880bb145626e21d6c7fb00fa1f121b3c60b16b50d6e1268366829b0cac2ed88451a56053407e83fa865714e42a68b40861f14f43b842db898e20f44d989be851730cc040426b8d6e353211cc2890212017c275815b0aba2c0211bc3d7095907fe12982c90c120f3c18d8c9f00ea07fc14c80dd03c3078425741ff8dea1bc4375876d0bb907a611c8080830314cc2a1879a807328040c0875f11c61d9c38286030bbe00e433f83bf063906063ae89130c06159c16b858482ff341c18d8105820a0df20afc23f07c216720aec197140104a62a0808081b30b6c37386f111da07a40ff404387be010c1bb404b87b61122018c15f02b600a40bf81810a020c3c20080311586212c06c8897000e0f6c09488370afa19cc0ae843f04d6225422a844f0002136c6908485046e12fc0ee810101f602042e385990a36314c025882084d7116426a84511a41057600381358afa12f2094c5010062036444b818102fe31da06cc031158614040af815b0e5e172409480d9106d04a60bb867102b903660188ac302b6057c39785cf0b9205dc25f832b061e036421083db0b4e2eac1ad874d09e610243d6812908e2115400840d982b6057c0188ac30066019c1b0872f0b9205dc18785e50bfe1d74373872101b2103c206845f0b66302414540d98ece09ac0be4031861e140c0bf815f02b604d41d685e5000a00c426988a0806320ec01689bf02ee019411d8279001600c4040854d1682237406c86a48063146c31381b919b6139427b803089cb108434b43ad861e05fc1d6817b02be1a421d6c5e518fe267209ac15f0a060eb409a889e88fb2c8c00384ee875b057c016815b0e5e0c3c0bd84a91146001c348430f8a06057c0ad83ef075a0c3c322888287df1404561887d09b20424118806707de0c7c0c6827d0e56028401e86f900d50eb60af850302b614041d684d308f91366280828910f9134e12682ee899f0f6c08d84bd17aa000225ec3db0cd51286301852b0c5d012e16f86310eda1ddc37886d500960712249c24d0e2d123e2938b72891b053404044879a5e2ef42e983eb07d20ec441c447f80260024008834488e72dc446e43ad88e621f41d68ac288fb2214187889688e71dac5b2418597b20612204c18d0691061633f86070e320eda012c025030905460a88080853b13dc14e84090cc1119e233879086fb0c6410b8bd906f211142748c9306f9112601a8000888f17942108c4904061d9c3af870511c6110e683844188e6111c36c4435814616dc2df828d18be26e43d380430f5d10ce3de8080836f00b40db4429846e0202205c45b0e150ade15b8080881311e43f843cd88962e9a1e4cc0b01010f1e225810d16f10ce6148833910460bec114833086f7299c0d981fd00c9) (ReplayFast.packedGroup 6 0x40c548420f91260f6c01f860310961eac2ef83fd0eee1e0c576862b152e11142138507058e193422f84a5006a05cc11381a3048907be01f884b0f56047605282cf0c06177c1fe8359023902e6281831504be02dc0bc81ef09fa176c01680bf01720c9429e8a1b02720fa4352868303f2209a0f7c03f09fa02dc281817b03dd07e612c8c6080e3180c2ef8071133907be18a825f0bb602e428d89d30ee62444624869082f302dc01f850309fa05e401681ef101a1e343fe81f90bb602e425e8c450a622c2c3528421007107e6281880d09fa12a440741ef807e02dc0bc80070a0613f418a825f02f61a420bcc0b7007e140c2808893101231940038093112a212c2ef824d02fa28843bb811d8f06109c54b40b7807e140c28084fd03de05e401882d503f202dc44983e705c21a04237809108be09b4375877f023a0e4444a40b7807e13f401681ef02f207e4084817b051202da0fcc5030a0213f443e802d110219144df84bd1106146c64a41ef8a06140427e81ef110221f401681f911060d544df84bd0a36084c2ed89e30a7e33bc1e386a483f313f428081ef10fa140c32241ef89fa1afa0bcc50109fa05ec402880902120a2401680b78dbe25a200fc50302f632044ce817880330a3401b80b7082e006400f40e385be192440180e301ce14bc2fb840509be0d320f5c6030bbe2c7412789131885077e2ed84551409060613e859a81270e6c04940e18bbe1a3a049c093007e03840c0857b061a1dc20e1c67d04561f5423b804a81c303842bd84570eb60e0c0cac4f909fa1f4a070c57b0b020e0c27c8b3f01c1041608d8a8a81c308f433e40938c2a024c21940c1802600240088b1b068a088a049c0c109f2150c29e80930c2a15ec69084710b1d03062a180930c2a15ec2798471002600240088349068a0d42049c6150a6610ca041c55d017e014a039c3550d4a0a2a02bc2f109e100f627f84f909ce024c05f80570fb200f401f85a70f161f0c0fc80830eed00f602b87d909f2024c05f84ff09ce0f6c4b787770dca0664692807306961f0c0ee84bf00860ddc1c48173007a0e3c060806a80e71e14355819904a20d2c38483f7072a113c58d4057812613fc27383db09f20c542bd84d500e6192c38385d9061a015c251879b086e27b42d284c901160d0a049c4ff09ce0f6c27c83150f820384049857b09aa3364467870300e61c1c1e540738af600fc46c8073032a13ca070c2c705aa0b2401f82bf0f85024e3ec87c101c214ac2f286ff0e021c0c37388e3122218ac2ff85af04de09c40ad809281c31f642f284c70f0a341c18d8319020601d41058219159e04143b686e7122613e41ed81ad007e180c327811d01c2157422f83790b3a12943a983b108da141414e41ad87b609fa082c31b1a0e1e143e381048127024427f84e709f21e143e3831f0f9e101404981ad037b1c044618cd8835b0f6c683831906fa082c3b68913023a09fc01f417f8dd21b9c47186ff02fd069e363803e832b150c2764187808e1304084828901620fb41d241638b76014a0a5c4ad18820002095c1df02c502b61dd831c81531c0c3b980859a46149428982d3054100fe01f87db1a7a00fc3ed8085114617641aa83e3015214dc2a48c06815313f405c4085807e1f6c042812b0ece1b9447588970bb60934132813914f202a40de88a0815300fc3ed812b0ebe216c3dd80ba807f00fc44b80a909f600b407240a9815205ec273803f077e225a01fc0ad007e228a072c5db06aa34fc1f583fa815b02a40728b3302f6139c056889709f2011c1ed87a909aa052c25184ad01ea00d43ea866e82970eac3e440e5974202b605685370a920e6c60340ad97ae175c05680a901163004393814b16a20e6c67240b1821209a2056c457015302a407287670dca1c1405688a30bb2021412688f7016220fc0f78187016a21b441440e580fe267427c83d7110902c605688a30bb20af40c384ff164502b601f80a9810a093403f8897015217fc0e1876681531084442832907ad021605487db102202b405487db1022008441f807d010a108403f85ff0ece1b94382828f10b61eec46b82c7016220a412c84f9054902c646b8c9b03ca011c0f58463155a2fec036811e810b02c407280a90fb62044042819509f62cca0cac81101521f6c07280b1036a021427d830f09cd021605f808481cb225c05880a90fb6204414784ff09f2139c599804708ae0f6c258813309461e0415440b1902202a43ed88a3007e02b60d68896810b02b42008047032a0212020c035016e02c402081a681af093c304848e8177230c1ba40a9902202a44518503114213f42808a3d112d02a642d87bb02561d9c3af86e511c609dc01f889700fe228406b883f051a0394225857d0bb602ec05440e581ae20fc095875f11c61d9c372866512da18b40a088290c020cd415b82c51045035e450812b0ebe238c3b386e50e0a00fc44b80e5041e0c7406b8665027205042ed81bd89fa0e4a072c12b0ece1c1410d88a10ebe238c42d87bb0dca04ec13084450d3e00fc44b83bb04ea0c6c07283a1037a112c1df43a1889a0e82285c5e30a561392284c4ef0ee1109e4e986030c9e047421385068867155c3b8439382520e4a1eac3e705c109a602382690aa21ed21e8c5df0c06157413e864f058e0a9a198c40900a50bd6005867c844b)))) (q (q (ReplayFast.packedGroup 6 0x19c229845b031a004c0ee824b026203a4032406788a6017c31d863d057a0ae433b884d07e6077412584d5016e03140d9813100cd08161b9832700c905d61ff85fe80bf024c33b85d904860ba422d805f0c8214cc07f8cef000e031c63840ff87aa03fc340405f8cee0ba422d8243012617242e0861708fe0044004801300be014c102838118e205d400383d70e610e0633b80c685d3090c2ec8c6d0c8621342e583f4848717645d241f59076024c41e41c7838e0e7454e41c78a06071c41e824300fe146c0fa82a31066140461488368487140c41d850103be20da0fac51b0a0620ec1d881f5089e2be42988a9c83eb140c0e3883d00fe0a8c22e84311065071e41d8461038e1d6c54e41c788a60ba45a3802f137e2a72043c0870b36071c0fa824286fb0bbc19c437985de0dd426e82ac86eb0afc177803e869b068401f40ff81fe0d321b6c045011a1cf21b5c31f06710d6e18f806a81eb0f6c09984a301ea084c3ea8a4110990d6610780330b310d4632585e68627192c189434d8c96120a1a4c64b090900fe333803e868f197401f43418cc200fa19cc65f007d0cd6331803e865b11e401f432b89ee00fa11dc23b007d0c16182803e860f0c1c01f42fd85fa00fa17dc2fb007d0c26184803e86170c2c01f432188f600fa13cc279007d0bce179803e85f30be401f431f8ae600fa187c56d007d00ce019803e8607196c01f42ef860600fa175c671007d0b9e334803e85cb19b401f417782ee00fa170c61f007d0b6e30e803e85a717cc01f42c58bea00fa15fc621007d0a862c0804881e3096c07841278682049a051c28d01450a5e2ed848685270b945814253868212da11cc253047107062f781c080830a3c020403d8a0200f2145c5e3128109fe21084aa84f702fc394400d8aee003213bc62511c106ae31181aa80e7176c039426f8bb2102a11fc23f195509b627e84d884d30a4c00640b9898e02e206ac28d01a9022e2ec808a84af02fc3be425182121542125c5330d69091e0018c8081cb3134072421388e200fa0c1c90d04321dba047c5d908b6023a0a1c557007d0096012800c828304ec36b4025804a05dc0a081430f56212c01980310306084c37386ff0eba0c6462482c710fa29a41c04213931217941ad8421021a26da0a0c24d0bca099436d88c30a0200c4373875f04e63124048887d09b2241a012c24d0bca099c3b5815b097a084c0a088f916261b6c37088cf021e1b9c34d870316ae1b5c3508024848b051446d88e9094100a62ed8c44804f009c01482470f19025e0038097171908e6164826e83c7177c60b4107942e09bc0f1810684631ba437388e30dfe2f3422140ef972603bc46d4229849a01fc37f86e715a508962c980bb0e0100ee005803a82ff13fc12f40df8c06177c16a807b0eee1e0c316842702fe180c2ef82d50c9e0934476838b09be1c5203dc2d50e0a1b9437789f10636236c3d088ed00ea037c0f1812300f5085616a86030bbe160a0d5c1ab052d083e2d3803e83bf176c352835507b6323c4f1847f0bfa173c0ef41ad87b606b42ce8b69007d07f623a803e83df29ac03f82a300920f5c43e4105847a04120dbc1b702d504162be8104836f011c010880905220c540db892d1046124c1148900836f0a44556416b807e0ce4338889305222ab419688230bda13ec0b540b3808e00844048291047a1e742c3815b0272236c36d80b30dce09220c2cb3f0c8105e656182670f56212c12688f91442233c16382c918ca13f43818773104212e415f81851129052e22982f681b7180c0a0848e8073286428c400d89fa1404281800d007200b44df83bd01732cfc50d889e807305ec01f803909fa140c00680b90bb600b42ef860301b60d5419289bf0d4a1a44195825707be0bbc3b6824b049a244c40680bf036e046c146801901e20d1206dc17b09fa003406d85db06aa278c0168c45097a0c941de812e81b713f4006803f005a26fc28d86030bbe0f0c00f40b98bb600b441d82db06aa31144f18af91a361a943518832816f08b40fe859d06d6019a006c5030a0213f401c8837001a00fc4498093112a180c1ed86bb0afa1eac2ef817b08de04cc000814b087e113c22a845f01b6136c69084290a0a07742cc8a9717e2146c3b6877712261b54326846d0ea60de453e821480e316ec2dc823904620b1c1a3400d807e1404006889500e21a8c43e4071807e140400688950c06177c27e840102120a241f780710d7e056c4838783101202443778a3e80e300fc1f382ea809f10c44d2400d8a0200fc0068809000e13f4280887d021213641f783e70bb20b9c2a889df0c321024550872a801b00fc28085df09fa00344ce86bf10f9003627e80bf0a0614044498039106e19dc01f87670dca01c443e84d9016e096417682b90c36013c50685bb0b7a0db4118841f04f6003205bc5030a02224c41b86771042287c11240718ece1b943ae89130a061404449867700e220843078a1f16ee10a407c8a9a80e3224c33b825905da17640274039807e13f428085030bbe02dc0bc80b911261eac4258039112a024c37e899c807300fc42587ab0bbe07bc2108071133a00e453882030ebe141c64441ef807e212c3d5889307b607bc410820f043705ec53e86030bbe0ff43bb878315da11643158a97088a0e7c19083531932117c46784a50e06) (q (ReplayFast.packedGroup 6 0x11c06e88270f6e177c2ff8c4907b6088c1b080e106360c64081820b00ea12c4407805d0c9e19442ae80970b390176126831504be177c2d6860b00ba1bb435480a7015e1294048845f082101762ef81c104e20a4c202805d15e6194a070c6ff0e021b9c46180e10b5e23dc132800b027212c40c88d47101d03862ef864f0ca2157420280970b3a2e340af87d5101e0c0412c80bf078103763db85df062a0b3c307824f02ba140427c84ff0fb2097c0238187110610841ed80b10f06078c3278403012e15742da859d0996082c58782648163093c30782cf0e0a1b9437b8ca30632037447b89c900ea078204bc00908be101425184a50b2e040c25888df101d012618a80970126097c058845719a2022c1c2809300920c3407084ff15861f4c0b382190bb20e6c1fc83f70b8a21343898137035e04e40208c77101103862ec80b507361122058c3150126097c070821908ae177c27f87ab1042022c66882cf02ba02943bc8385114a1f4c09086ff0162244c43e81e306ce100c129841a81c30c54049825f08ae177c07087ab10420b3c307815d049e022c66884fb0a060e143e98047008a069424c820b10120c6432a86ff0f061b9c37880e281c30c54049817e81a3065c0c4409781a2038404b405987ce2eac07f868104a204243dc840900b1038608680e107ce03ac0dd819f0f1a06720cfc3e7033d06ee3fe819f89f214520cec10d01c203ac2ef816f0bfe1d9c1fe87c109f20f5a075c2d511be13e404883d481c30c5407085d901d6201416a88d709fe1c0412f88c319b20ac2075c0e110861e8c03e82850dfa1f3a070c10d0bbe10042108465189203843ae87670eca1c8438286e50e760cf45fc894511ae09fc16b8462812f034404b887d000e03ac12c880881d731243b38705128a1d9439d875d1226001c40484650842212c3d585df021a0ff446b8c9b072e1f4c16382d704fe168c2b282a4812f0c5420082a7021a212c3d584fd0fa601f440482d51486235c26f81610dfe1b9c489865301d61a2404b40d18bb2177c10387ab109620840ae824f059e183c210887d021a235c1f38c5d0dfe1c14378891314760fec0e682990d92078c21f834b01a2067c0dd848b07460672103c315040e0a7427c850118921f3c153c0ff051204241f6429d840e065c4fa428589f2140462482458d7e1f3a103c20700fa1194624875d1226078c0c44207840e1fe40b7815c840f001c1ec85df021a0c6c37f870109f21b9c3788913166a230c1eb8a2f103a23741278d250d91072e46b83190126086427340b9886203fa053c45708aa113c5a681cb0fb213e40ee80b90016029a0e5c09303be2c2209fc11b0afa002411e802105220cdc4d083e1050a06340e58207027e0c4a0dec0090002167c21783490605031621782f1069203120c0c57d061e0cb41b240b98012024c22a844f169a077405c820f00ed02e60498455089e2d340ee8009017220f428082850fb102e601e809308aa113c5a681dd04ae203c16a80a7041606f418c40a78012166c24f859c801301340498009089e103c2c080b9112a060441e85010fb20ec45a684f9008e024c12b880f05aa336436d88cf0dce1c0c5c680a70635060602680930762113c5a6850f03021f642c080b91611046627881550232072a116c07b10110136004851b087e180c314876d12261d5c22783b103be013411684f9032a20dc2b381df0f56088c011840117fe108c404870f07762eda116c1df0a36180c314876d0dce1ddc116829d15f220dc0a78257048a1fea14ec17b03be1604060814f04ae011c3d4834b004e066442580df101108b60ef81c7822a071c06087d3007a053a0e3c5010f56212c1fe41c58f0a1f1c23187d2822b071c3e2404d83be0f6c004851b087e180c31487730e821ddc36a876d1226113c2ef83b1012616042be84db0856082c214822d032a29f414e8115038a273c19d85050002034402685b308be10b41a94009841e002418f82a7085e012a153c0090b220f6c10784da8013083c1d88009054e172c17082db0571002622782bd07b6083c00485a105d20904178818d065a0cd2174c14f0a220ba427e820f029e144428d843f012605dc19c82c70a02225441b8cc115d50ba610782e902621f4c17dc03d0f890ba601182230329004e4048179106d00461628309067100261d88013002200241a1847f07b60dba15ec3db076214c46ab847f002600441a1836e857311fc0fe82d308290a9e0fe82d3068d098e162837c837305dc19c41b389fa1f620c6c2fd05f601aa0c0c3db0afa249a098c177068e0ce424b81010e6903162be82f9066e0a9c24d831f066902de17082db1a41020e16282f90681014e0bb85c905c20b6c23f805280cf017c0bb867711b200cc19c82fd05e20bec655806a80bf19dc02f82b9057a019c05b8cc7018a020c05f83890262002423f8011066104c601781b90495020e04180930c6a14cc31c8be504c600240088013000e042439840e9934a13aa062c3e900ce12d2061c01101860fc205bc0b700be18e42a181dd00ce350205bc0670cee020e2ec8b9e80cf017c33b863d0952116c229808300ce13544d08d210a022c6a041c22d0301019e1e2809308a603fc22d805f087e0af415c80670366092c5cb8cef001211fc008860f0bbe0cbc00384210e8e1024041892480cf) (ReplayFast.packedGroup 6 0x90c0c2408f802a01bc41b81790fa6022c44980510c4e012442587ab021a023c10680b5084221f416983e7008e034c1638307060a237c0358091047e0c0c20c40d38c4e01bc41b804905a6022c44985d911b20ce41a0830f064234841d38160816b01fc2ff87670e0a1b94077408f80a201bc41b862700922364086801502f21f4c04588930bb201fc347842110fa0b4c1f3839b07f62cfc426830f0672166c18387d48117022c404806f106e014400a807f021a140c07987d3084201f2045c01500de20dc0bc87d300a201fc08680f305420f5c0744051802a01bc41b809311260144410824f0116202456184fb0fa60804147813904ca233c38188a5058e0a9413d845719a22f2a045c051104201bc41b80150126224c10c807f10961eac0bc8c9f05921f4c27d86ff0e02011c37388c304721e8446d8123012202bc34580350d8604aa028c62700de20dc02481430126236402887d301162024162825905de098c14783c1054a0d040a0806109ba084c04d8b94811701443e9806f106e005404988930c4e01240a188d909f6011c045877109c20a5442683a906ed022e0bb823b005e0ce403282c7060a229401a822880a3024c560401580de20dc03f884b0f560144086801508c2224c28187d30116208406c880900fa312421086830eba1d9c3b2868f0de21c1439d821f04220b3445988b50d0a049c1d781250c220a7c28680d302e9022e037883700a2005423088930a061f4c313804911b202d40458809058a01f412c82ef08020abc15281a106f1022e037883700a2189c02488d9016a023c00a84611126140c3e9810d09f60f5c43e8c4908421d9c4db86e50416236c1cd81390352348200ac06f106e1764313804911b2022c4498aff034e18fc22d8d21061e11f4313806f106e0124045889300a22bfc0d388d90bb218fc22d8d21061e1f4c0a68809058a0ce41a3830b002a065435f414d89fa0092045c08b104201bc41b8051021a189c02488d900fe212c3d585030fa6036440482c500fa312421086830eba1d9c3b2868f0e0a1cec10f821111ae0b3445988b50d0a0b1c09383af024a0d04308850d1565036628187d310da13ec38183d712220326624887c811701bc41b85d90c4e012406c40518c4e01bc41b804911b2050c22b808b00a21dc405a82bb046634841f48213019210f206cc8d9016a0f2463a81aa817b084c690406f80de0b9427780bd0fa60084404800710fa19dc0dd8892817b01bc33b8ac280df02f406c814d02d60084404800710fa06ec03741ab8576090c690416b81b202f40b5863d0c7200841488686829b103406c40bd817a03663e98ac3032a019a05ec5d9058220840d586170c7e10fc0a685090a0a02f444981af00cd03365d58047058502f60108809049e01fc42587ab037621f42108c490eba1d9c3b286e70de21b9439d837b11ba2cec09e868b0d1a0d7c16e80d9017a033445a41bb89f60f5a0d7c195047a008414882870f3906ae2ec81a71a42116c5cf41a78c322aa2041c2130105067e0de84ac833b13f4019417d8066168463783e102b9059e27e835c82c323644498b3f05ce18fa0a0c2c505de0a0a08ec4350501021630481ff079e021427d86550eed033e404884b0f5613f406740d1841e0afc0198177098a069c19c8d21060e0342087c20f02f606541ed80330b4103a6210887c80eb1eac3b387050b022e4c0748319063601d408e40e98f56212c1888581028207fc41082bf0ece1d9439d870500fe0b1c0be810f063a01e40748197033a00fc2ae87670dca236c3b2873b0ebe238c3ae87450dce01fc225862d092a1a142d5842102c2138c0b38362833b16dc2e282d310fa10845e18174832f01e422f83cc81d301e40198177007e117c2d48491084210fc074887c82831d9c37287ab10961c140a0417d8ece1c143af88e3076a326a08ec7670e0a1d74373817d11da07ec18c40d183d201aa01ec03d0ece047402480d10f56212c116884b0f561b943828257080e1f4a01ec03d023b20dc0ee85010f8a130412b88330ff6001c049819d107900f603f80490bfe047428081970c4e077426087a30f9e00f412b835102de0934355814f08f9065e08e850100920774624819d0f0a00f60ee858107b6065c0ce87c70f8200f40ff84c50f8506761ed80470f520d2c0cc814f001616720cbc0bf04ae12fc01e8173098a00d40cb89f50eee1e0c0f18aed03a5047602485810f56212c06f8809017e095c39287d304da31241ed821b023a131441040d18ebe238c4e9851b03ba25bc0d580d0832f160405888150f8601ec12b87f882ff046c2be800082cf1c34388825504d5057e2108ba282bb05dc019818d026f014c05340bd896602f4309829a801300240eb4103994a209a075c0330671038e12082eb066d038601087d9143e230c3af86bf01bb3124441401d882e096c12e801d0eb1029e01982eb0671025e28187d909fe039444a405d83e2208a024c049112a037441387b7062a140427c84ff0fb2097c02381871106025c02e87830e0a1b94377831b0632082c03a84b1101e09340e088ed19b207ea04bc2c705aa0c8c407405d8a021f6427c831509fe097c0c38883008e1edc2ef805d0eba1d9c37387050dca0c6c18c820b00ea12c4407824d03820a4c66c84ae80bb14043ec84f9062a13fc12f81871106))) (q (q (ReplayFast.packedGroup 6 0x18fc320845b16360c3c27c80870495020e0bb80ea80ef003400a87d900021e143e3807f09f20154019806f0f9e01d662482cb054501be14484eb04a2277c204406d80d62dd404440698a061f12031c27903710036006809300ab000427f8246804b13fc000400d801a009400084ff000613e40374051813e035404c825b18bd0096000804f001a000400a832b09f213fc01284e6809f14043ec404b82ee0b6c11d8338808b0f7433540098656046c14682f9066e0ccc162801102aa076c15f82591326002404180ca804b00cc03b400d804a000427f800309f2083c1ed8033001a1cd2020c5e30bca0eb2018c03308f900960008025002a0bea012c001002a009410784ff09cd009627f84e709f200cc1ed800d05c6168200ac5010001002616282bf00120bbc08e82b4801b01a40254009857e098a000c00d002a22540008009004a02cc0f7400d802a2254000800d17a21dcc4888009008a312403e8808801b00340048001002a225414881b7004a07bc0aa823d05d60bcc37d86af00d6006c2db85c50199009600a8895001200040db844b045e0adc410875508e50036004817b002a2254000844b00fe212c3d58837021a003403e82a3189210843ae87670ebe1d94523820314de05d434787210dca238c39d88d70b5a18141cc80790b1607640f284670441003641b80010f56212c00a88950012011c0bd8809001a224c0128447046221f416983e70082233c46d803100a9010638187731936235c10b83b48063093403f8139027a1a2c3588d4d02b6064c0c880ab04560aa420c4025901200c401288da8063000400a8837112a00344498075189221f41698cf510420afc3d5884b001205ec37188cf0e761c0c3b988d719360ed4163806d032e242c01f80a106b5009641b800100121eac4258015112a2024006889300ea312443e83d705a6002c67a8821057e011c0bd81390d0a00940c8812100c601a4182831f023e00fc0c58413013a277c395402582f604e434281910242025200dc2bf060a0daa006c0010012005444a884b0f5618cc0dd80c88013005444a80010fa600245e887731222312427e826d10fa03fc027800c801300243e98015112a0004225850311260bac00d8809018e009436e815508422c1443e40258012006c404828d05f21f4c281889305d610a419b8823063e0654009401b80121f4c281889300020674018842909fa004e1758cab18de0572004c7d30002005444a884b0f5620dc0048bd107fa1dda004c84b00fe005444a80010fa620dc3d58225002621f4004826d150d004e086844b054610845f0820314de05d430283990a41002600088370f56212c00a88950fa6089444988090026067403a8195189205dc012826d02c50006028800100420004028828f008e2ffc00482230f52008c1ab80bf02da17e45e58c20801301040288001106e0a3c0048015112a224c45588bf02da0b1c167801b10410106028804100031f4c281889307b602142be831500a20a34496819b026a000457480c4810b005444a80090c0601fc42587ab106e13f41fe85030eee1e0c56189d3152e2bb422283db0a36086c283864d08be1294089803505c61b4a028c08500122024022831500a10216042808b001102160048809008a10340048809008a1f4c28188930afa10a4267404d87b6113c26d4045802a225442587ab106e01ec06f82150eee16244e94009809a002403e828f008e100440d8045010a224c11187a900460d5c01983890e55021600a8895051e13ec0b682010272035c410805785de006a022c04d001201061478047103601140b48040808b0114046872a809b2024026883700120146148892d15590136126800902f6005444a807f10961eac0268b5d041e02a427d88cf0dd605dc46d8057010a20840238685057e048c13988ed01220b1c057849d006a09e401f404d802a2254004805100ae011c11183db0f520d3c05b808f004607f40e1804d0945023e1ed803306b204c407a4057802a2254126884b0f56224c53580a90376233c375887d11b6070409e868d0d1609843bb870513aa348c1af40518012005444a805105ea011c02680f50f51014600a8895049a00240bd807f10961eac44980a909f6233c375817711b6021441080470d0a0afc091827311da024416380af067209e401a4011851a031c02b8155013e264a004c0110fa6140c449819d07b60024028407787b601dc026867480130f6c00a813502fe113c004845503023482028c32b002a2254214859f009a053c0a480bd094500463e98015112a0144281889316ba065408783db006601dc02684ad006a07dc00885c904d1012e196804a80a320dc3e98015112a212c3d58809011e224c009805110420654087822701a1023e10e80a90176233c380813b1a4602b2045c809049a005444a87d314fa036c4498013139e15f421f816680df08f4195817c80ab08c4126807f15a602bc04880a10f421f5416881910272236c46787030ee62f34220403194f21b6c46186e70ebe312427e803110fa09241ea4051802a225442587ab1012033c0ff4015802a11840458892802b01bc41b8051002a189c02488d90116224c05a808f10120b1402a825905de098c1a0803309fa1f4c1478a251446068419382b4811f189c03788370092236404580b5002a023c02a40b58bb2) (ReplayFast.packedGroup 6 0x202dcbed00010166228800080ab34b4000405198520002027c9bf0001013642280008093135c000404789a20002020c4bb000100f60948000807714f400040358bae0002018c355000100ae2ed8000804f00042ed8355073a278c14b402595d208d2008c4bd0001003600085db07d207e2005c1df0001000e000802d005200cc175815d048232aa000c0010016000c415800d004214043e3400d8016000c00085010f8e13e4005800300621ff2005c00b001a0004024810d08962f443b9877512221cec01a802700220034024800b002b05bc3f44011801a012427a800a8007000427c8015002202fc001803b0229005603280110042099c000850109d2005402887d8802b000400181110312093c006800b0a02008413385df08962f443b687750de21c84489873b004a039c23480a30842042c006802b00150046005800d000200443fd8007106613e41eb811480230004280800109f20144005800d002205bc3f4880e8023000427c824d001a002c00380030002004415b81890c1e0b7c00a83e702120f5c1e98c430fb100560058003001a220c3d1844b028d0046126800d0016001c0018001002a1f643c287cf0896051c62187c30dce244c0084015801a002c003800307ae220c249813900290046005800d0bbe004402c40358016239c0064031801a002c0038088804b002c006845f08ca1a043e74015845e10e2005c0150015004e04d867a801700940058047062a139c1ed80410006003400084f9007a00c400982e30226016c09984a5109a03042cb845f020203ec1d981eb03a2072415587c28027139c023800d062a002c00084f9007a00c40208785001a177c27383db009a1f0c00084f90f8e000c009876d0eee244c01a807b009e1f0201ac6e5000213e418a83db001a177c3018003006a129422f865103e606b416c8149038e071402d82b2809f09f40b9804e8027000427c800d0bbe180c54b89d30f261114226851b099a16741dc827d0db600d44898012809b0004273800d01620b3c244404780161f14273857d000610a41ed800109f2013433a400b8082139c001800d0002002c206805507b6011c11187a9069e0d5c02e84f9034a0d0c01e847f089e25345c38adb06d2030c01a8c8d094a01b422f843b03d6073c0c4405d808e1ea41ab834f07b6000c006800b00021fec1268065188606940a9803d0de2244c1a18af9089e25345c38adb06d2030c0ea8035191a01b4409877b039d015600184e700160a3c02384d31036021c3d4404f85fe068c104404189ce024c006804903ea1f6409f81348007000427f80028027322c252401184ce16fc038400380020514009800d0006189c27c896f0a021db43bb84e712261b9446d80410afa00443e08105047a0a440aa83d109e2063c2d04041801a000427c803d0a0206641a583f70063115422780c08007004c006804903ea000c02a80010126013a001c003020a08f414880930231004e0188012805700ac13a86b30bd100c60008145001a2f443bb86e511b61dcc48885df0fd205bc29582a3004f01f4142401380aa009c006800109f2140402f80130fb1009e00680491076000427c8501001a01243e280270ff60a3c05f8201008e01040ac85f9013e15fa013c00d000e0212008c57d017e031c00882ed02a9004e1488030801b0034013800109f20154019842900250036000850100ba0194013800d000213fc273806f0b920afc033406f806605dc05382fd05e2004a033c033002613ac11e87cf0fb2142c3e1405d80ca009c028c06700a900fe240843506e900c60238aad17f61fc402e401b858a0bac01880c700360552018c28d05f20b1441180e300a201aa013c00109fe01dc0238003007e009c00680010062079c3fd406589f2000201fc02700ee003400084ff000600fc03b8003001a000401382e711b205ec032808b0ece1c140e582c709f2020a032c14505ce236446d88cf09f21c0c04182c7039501060b2825b184220c201fc145007e13e4020880f051e01f40b6868300ae209a020c03f09f23364461875f030e037201fc03f067e022a01fc24d0896130a018ccd909f2230c3af8c490109009e03b8001004e009400180f905ce13e4018402f82ee00bc11d806480770a3c0b683e506da0802013c04100ee0034000802709fe000c01f880f09f20a3c1628033071205b401d83e50eb100fe00184f9006605dc08688570f6e09341eb8883084231244db875d0ece1d9437387050dca1cec0e0886d11ae209c16382d1057e118c67d803e804f010403b800d00020094001800b0896009c04587670ebe1b94471801713821334132402780fe0434225800309f200cc133824d011a146c28f8529099a167446d83c50db61b8c46781750dce1cec38187730842009c5c98bcd011201ba046ccf503120afc133807f000600cc0bb817b078e005c151876d0eee1dd404486e70e0a1cec01388d7058e0e1c0cb803e80df0dfc1db872d00de11aa045c07f189217fc03e816e81130f5c421407581da0882037c317020d010603b800d000205ec020883d09fe000c415879509f200cc03780751065021e4ca8848810b061c4194077802a1f1403b88d9001a000404284ff09ce0b9c0a284f901060b1c46b87010e06230c48888db050a1f02042c015000201dc46c802509ce03e417381a70bb2)) (q (ReplayFast.packedGroup 5 0x5dc0168033000204da006c2f90d7e0a340bb802d04b2003415f80571326026c04f803f01ed000e001800b0022027404281150032097a008c00700060044005808500fa017428d81391972233c3b98c1b02360cac0458045094e172c0c6832d00c601aa008c0030022001c00a809d0026045412f801d0033140c3e387850f82017409c88d10151004e04e802d02ee004c15f802b0656046c179804b0682018c426832d007201ac22a82368007004400380030032203c41e824d003a040c510809d0fb1007600a80848033006400a825f0a4e02740348acf078d00560bb802d013a004c00e4003800e00540018084802b005400cc07d00ba112c28d81390c6223a465c4015800e0bcc04e82bf02ee00b403e805d0dbe0a24044808d0ba6011a008c0070021004e01583e904ee00a402a838c8023017400a83e90111001e0168007017e0044007809d022a00643ec80a5104e0034009801d805600b4000802e8033027408a80190016097c281890d030622fc3c287c70eee0b5c372805d027232641dd4019813a006412f8503014610841224019805a000404e80bf005600c435f807d00ba112c03280390a3604e42398757001a205a009c09704bd003e02e808f001e03f40444011800e1afc1468021017e006400e87d900c2045c008801f002600dc3ac825b02e20a04281889f0afa0f84120819e803f00843ec86bf11060a3405f8c4901c21d743b388270e421b944c98091051616cc47c4011800e008400c87d90022140c44f4019800e014430185df051a008405f802b005a007c009811b003201f428d89d30eda244c07881570686012200fc5df0d7e008403e851b10ca274c21087770ee61f3c37289110062007c47c804306e1014603e851b000e1afc008828d004200b4028801302360064018807300ee0204281872280a3177c0108bd10ee62444151801f0f9d011e15f823b069a314a01cc12f010500be037812f00e10056007808f012a05dc016802b0dbe0d1402c8047109a0b6c11d8039005d001e00a880f000e025c005889e800f001c44180b900a1021604b889e802b0054042880d0a0602743e040a38a4e219200ac085002a002a042c05d0272236c4678773083a01f2014c6250109000601480008143052c000409d81ca000204ccd1b000101ce0398000801f003c000409582a20002049cc4d000102060408000811f1234000408d852e0002045c8b1000102266978000810f0bdc000408583620002041c7a5000101f61ce800080f706d400040778d4a0002038c6a7000101be379800080db2f5c000406786520002032c9e30001017e2128000805b00b4000405d864a) (ReplayFast.packedGroup 4 0x109f6000c002800109fa000427d800304be001c01d80870142116c04e8b1b0082013a003c001000e019c3ec4007800213ec00084fd000e108404e80990f9d001e003800900fe17fc523887519361d9c3af85af0dca238c13281bf002d00260038001089604342f085ff148e080c43a88d70d1e05d43af87650c0a01e40f288e30e76005c47e839900e9001e001800100ce1f12002c00b04bd000e00080070062001403d80350cee00ec137805b034e000a003c4fb000e0002002c00109f60014000800b000f13f427340058002001403381b2800b00140008007004202643e78023006200240008093004213ec02784e7003600f2004c44b17a21dd439d836f078a057a003c0050002026435c80010062019c04987cf0f82312412682a30ece146c37288fb0099001627e80008007170c2e485d100823282000c09d001e0004018805d00be01b41f1812e8003001c0018009001e02740008177001a096417782bf005a01f402e8005055a2af40968204801b097c0f685030f86035c09c805c800305dc01680330002014c013400980060274003828d05f20034195811b066e00241468024801b001c00182f9002202140038003001e003417c801100fe1afc04e80130a06149c3e184e50f9d004e27388251102287c4628c488023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469455 : (runProg 6 (evenMask 217) (s2469455,get4 s2469455 0) p2469455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h58 h60 h64 h76 h100 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u106 (R u100 (R u76 Z2264 76) 100) 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469455 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4039,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u71 Z1171 71),Z2170,Z3105⟩,⟨⟨(R u71 Z367 71),Z4143,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1389,Z2430,(R Z3313 u124 124)⟩,⟨(R u71 Z751 71),Z1591,(R u60 (R u52 Z2662 52) 60),Z3615⟩,⟨(R u52 Z977 52),(R u37 Z1885 37),Z2859,Z3885⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4059,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1205,(R u60 Z2229 60),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z526 76),Z4164,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1475,Z2476,Z3353⟩,⟨Z811,Z1639,Z2762,Z3716⟩,⟨(R Z1046 u5 5),(R u37 Z1915 37),(R Z2910 u116 116),Z3920⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4083,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1228,Z2332,Z3206⟩,⟨Z637,(R (R Z1549 u78 78) u90 90),(R u121 Z2529 121),Z3488⟩,⟨(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),Z2792,Z3778⟩,⟨(R Z1097 u30 30),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z3982⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),Z2383,Z3260⟩,⟨(R u7 Z713 7),Z1568,Z2613,Z3568⟩,⟨Z932,Z1765,Z2811,Z3860⟩,⟨(R u7 Z1132 7),Z2057,(R u60 (R u57 Z3001 57) 60),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,Z2191,(R u57 Z3112 57)⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,Z1393,Z2436,Z3319⟩,⟨(R u14 Z772 14),Z1597,(R u37 Z2710 37),Z3632⟩,⟨Z1001,(R u101 Z1892 101),(R u52 Z2872 52),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z545,Z1490,Z2485,Z3385⟩,⟨(R u1 Z823 1),Z1649,Z2770,Z3732⟩,⟨Z1056,(R u101 Z1934 101),(R u57 Z2922 57),Z3926⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,Z1233,(R u14 Z2344 14),Z3210⟩,⟨(R (R Z646 u69 69) u78 78),Z1554,(R u52 Z2542 52),Z3506⟩,⟨Z891,(R u101 (R u65 Z1704 65) 101),Z2796,Z3816⟩,⟨Z1105,Z2026,(R u121 Z2939 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1353,Z2392,Z3292⟩,⟨(R u7 Z722 7),Z1574,Z2640,Z3574⟩,⟨Z948,Z1817,Z2829,Z3866⟩,⟨(R u7 Z1141 7),(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,Z2196,(R u57 Z3123 57)⟩,⟨⟨Z493,Z4153,Z493,Z493⟩,(R u76 Z1437 76),(R Z2459 u64 64),Z3325⟩,⟨(R u76 Z790 76),Z1604,(R u101 Z2734 101),Z3651⟩,⟨(R Z1019 u116 116),(R u101 Z1901 101),Z2889,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1220,(R u101 Z2307 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R (R u76 (R Z595 u74 74) 76) u108 108),Z1497,(R u57 Z2490 57),Z3424⟩,⟨(R u65 Z849 65),Z1654,Z2780,Z3756⟩,⟨Z1067,(R u101 Z1939 101),(R u57 Z2927 57),Z3930⟩⟩,⟨⟨⟨Z285,Z4094,Z285,Z285⟩,(R u57 (R u26 Z1244 26) 57),Z2358,(R Z3234 u64 64)⟩,⟨(R u14 (R u10 Z657 10) 14),Z1558,(R Z2588 u116 116),Z3521⟩,⟨Z903,(R u100 Z1750 100),Z2800,Z3824⟩,⟨Z1116,(R u100 Z2049 100),(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4125,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1364 u28 28),Z2411,Z3299⟩,⟨(R u71 Z736 71),Z1582,(R Z2644 u116 116),Z3589⟩,⟨Z958,(R (R u100 Z1866 100) u108 108),Z2839,Z3875⟩,⟨(R u7 Z1148 7),(R u121 Z2109 121),(R u121 Z3036 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R Z2219 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z520 76),Z4158,(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1469 u30 30),Z2464,Z3333⟩,⟨(R u76 Z802 76),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2748,Z3668⟩,⟨Z1023,(R u37 Z1908 37),(R Z2906 u116 116),Z3911⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4074,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1224,(R u101 Z2316 101),Z3202⟩,⟨Z599,Z1530,(R u121 Z2516 121),Z3445⟩,⟨Z864,Z1658,Z2786,Z3760⟩,⟨Z1076,(R u37 (R u7 Z1973 7) 37),(R u121 Z2931 121),Z3936⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4100,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1274 121),Z2369,Z3247⟩,⟨(R (R u14 Z676 14) u30 30),Z1563,Z2592,Z3551⟩,⟨(R Z915 u90 90),(R u100 Z1754 100),Z2804,Z3841⟩,⟨Z1124,Z2053,(R u121 (R u106 Z2978 106) 121),Z3997⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4131,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1374,Z2418,Z3306⟩,⟨(R u71 Z745 71),Z1586,(R u60 (R u52 Z2649 52) 60),Z3609⟩,⟨Z969,(R u37 Z1873 37),Z2850,Z3880⟩,⟨(R u71 Z1163 71),(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u121 Z3040 121),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),Z2171,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z368 71),Z4145,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1390,Z2432,(R Z3315 u124 124)⟩,⟨Z758,Z1592,(R u60 (R u52 Z2665 52) 60),Z3616⟩,⟨(R u52 Z983 52),(R u37 (R Z1888 u5 5) 37),(R u52 Z2860 52),Z3886⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1209,(R (R (R Z2245 u12 12) u36 36) u42 42),(R u121 Z3149 121)⟩,⟨⟨(R u76 Z529 76),Z4167,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1479,(R Z2482 u108 108),Z3372⟩,⟨(R u1 Z814 1),Z1642,Z2764,Z3722⟩,⟨Z1051,Z1931,(R Z2911 u116 116),Z3923⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4087,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1229,(R u14 Z2333 14),Z3207⟩,⟨Z638,(R (R Z1551 u78 78) u90 90),(R u121 Z2532 121),Z3500⟩,⟨(R u26 Z879 26),(R u101 (R u65 Z1692 65) 101),Z2793,Z3780⟩,⟨(R Z1098 u30 30),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1282 u90 90),Z2385,Z3261⟩,⟨(R u7 Z714 7),Z1569,Z2620,Z3569⟩,⟨Z940,(R Z1787 u36 36),Z2815,Z3861⟩,⟨(R u7 Z1135 7),Z2061,(R u60 (R u57 Z3002 57) 60),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2193,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z424 65),Z4149,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1425,Z2440,Z3320⟩,⟨(R u14 Z773 14),Z1598,(R u37 Z2716 37),Z3635⟩,⟨Z1004,(R u101 Z1895 101),Z2875,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,(R u37 Z2291 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u76 Z578 76),Z1494,(R Z2486 u108 108),Z3386⟩,⟨(R u65 Z840 65),Z1651,Z2771,Z3733⟩,⟨Z1058,(R u101 Z1936 101),(R u57 Z2923 57),Z3927⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4091,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1235,(R u14 Z2345 14),Z3211⟩,⟨(R (R Z647 u69 69) u78 78),Z1555,(R u52 Z2545 52),Z3512⟩,⟨Z894,Z1712,Z2797,Z3820⟩,⟨Z1106,Z2031,(R u121 Z2940 121),Z3988⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,Z2404,Z3293⟩,⟨(R u7 Z723 7),Z1579,(R Z2641 u116 116),Z3575⟩,⟨Z950,(R u100 Z1845 100),Z2833,Z3868⟩,⟨(R u7 Z1143 7),(R u121 (R u106 Z2100 106) 121),(R u57 Z3012 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4050,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2214,(R u57 Z3124 57)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R (R Z1442 u90 90) u124 124),(R Z2460 u64 64),Z3327⟩,⟨(R u76 Z791 76),Z1605,(R u101 Z2736 101),Z3661⟩,⟨(R Z1020 u116 116),(R u101 (R Z1904 u69 69) 101),Z2893,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1221,(R u101 Z2310 101),Z3192⟩,⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z1498,(R u57 Z2493 57),Z3425⟩,⟨(R u65 Z851 65),Z1655,Z2781,Z3757⟩,⟨(R Z1070 u69 69),Z1957,(R u57 Z2928 57),Z3931⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4095,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u57 Z1248 57),(R u106 Z2361 106),(R Z3235 u64 64)⟩,⟨(R u14 (R u10 Z659 10) 14),Z1559,(R Z2589 u116 116),Z3524⟩,⟨Z906,(R u100 Z1751 100),Z2801,Z3825⟩,⟨Z1117,(R u100 Z2050 100),(R u121 Z2944 121),Z3993⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1365 u28 28),Z2412,Z3300⟩,⟨(R u71 Z739 71),Z1583,(R Z2645 u116 116),Z3591⟩,⟨Z961,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2841,Z3876⟩,⟨(R u7 Z1149 7),(R u106 Z2148 106),(R u121 Z3037 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,(R Z2220 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z522 76),Z4160,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1470 u30 30),Z2465,Z3335⟩,⟨(R u76 Z803 76),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2753,Z3670⟩,⟨Z1025,(R u37 Z1909 37),(R Z2907 u116 116),Z3913⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4075,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,(R u101 Z2317 101),Z3203⟩,⟨(R u14 Z602 14),Z1535,(R u121 Z2519 121),Z3446⟩,⟨(R u26 Z866 26),(R u37 (R u1 Z1666 1) 37),Z2788,Z3762⟩,⟨Z1083,(R u37 (R u7 Z1974 7) 37),(R u121 Z2932 121),Z3937⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4101,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1276 121),(R u106 Z2372 106),Z3257⟩,⟨Z705,Z1564,(R Z2593 u116 116),Z3563⟩,⟨Z917,(R u106 Z1755 106),Z2805,Z3854⟩,⟨Z1125,(R u100 Z2054 100),(R u121 (R u106 Z2980 106) 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1375,Z2420,Z3310⟩,⟨(R u71 Z746 71),Z1588,(R u60 (R u52 Z2652 52) 60),Z3610⟩,⟨Z970,(R u37 Z1876 37),Z2855,Z3881⟩,⟨(R u71 Z1165 71),(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u121 Z3041 121),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),Z2177,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1391,Z2434,Z3317⟩,⟨(R u14 Z761 14),Z1594,Z2700,Z3619⟩,⟨(R Z991 u28 28),(R u101 Z1890 101),Z2863,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4061,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,Z2276,(R u121 Z3150 121)⟩,⟨Z535,Z1481,(R Z2483 u108 108),Z3382⟩,⟨(R u1 Z817 1),Z1644,Z2767,Z3726⟩,⟨Z1053,(R u101 Z1932 101),(R u57 Z2919 57),Z3924⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4088,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1231,(R u14 Z2339 14),Z3208⟩,⟨Z641,(R (R Z1552 u78 78) u90 90),Z2537,Z3501⟩,⟨(R u26 Z882 26),(R u101 (R u65 Z1698 65) 101),Z2794,Z3784⟩,⟨(R Z1102 u30 30),Z2011,(R u121 Z2937 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4119,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2388,Z3262⟩,⟨(R u7 Z719 7),Z1571,Z2636,Z3570⟩,⟨Z945,(R Z1788 u36 36),Z2817,Z3863⟩,⟨(R u7 Z1137 7),Z2064,(R u60 (R u57 Z3003 57) 60),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,Z2194,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z431 65),Z4151,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u76 Z1426 76),(R Z2456 u64 64),Z3321⟩,⟨(R u14 Z774 14),Z1600,Z2722,Z3644⟩,⟨Z1017,(R u101 Z1898 101),Z2887,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4066,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1217,Z2299,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u76 (R Z593 u74 74) 76),Z1495,(R Z2487 u108 108),Z3388⟩,⟨(R u65 Z843 65),Z1652,Z2773,Z3752⟩,⟨Z1060,(R u101 Z1937 101),(R u57 Z2924 57),Z3928⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4092,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u57 (R u26 Z1239 26) 57),(R u14 Z2349 14),(R Z3232 u64 64)⟩,⟨(R u14 (R u10 Z653 10) 14),Z1556,(R u52 Z2554 52),Z3515⟩,⟨Z897,(R (R (R Z1734 u2 2) u36 36) u42 42),Z2798,Z3821⟩,⟨Z1107,(R Z2034 u36 36),(R u121 Z2941 121),Z3989⟩⟩,⟨⟨⟨Z334,Z4123,Z334,Z334⟩,(R Z1362 u28 28),Z2408,Z3294⟩,⟨(R u7 Z725 7),Z1580,(R Z2642 u116 116),Z3578⟩,⟨Z952,(R u100 Z1848 100),Z2834,Z3873⟩,⟨(R u7 Z1145 7),(R u121 Z2102 121),(R u57 Z3014 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4156,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1447,(R Z2461 u64 64),Z3328⟩,⟨Z794,Z1606,(R u101 Z2742 101),Z3663⟩,⟨(R Z1021 u116 116),Z1905,Z2899,Z3909⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u12 12) u36 36),Z4072,(R (R (R Z163 u2 2) u12 12) u36 36),(R (R (R Z163 u2 2) u12 12) u36 36)⟩,Z1222,(R u101 Z2311 101),Z3193⟩,⟨(R (R u76 Z597 76) u108 108),Z1499,(R u57 Z2497 57),Z3427⟩,⟨(R u65 Z856 65),Z1656,Z2783,Z3758⟩,⟨(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58),Z3932⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4096,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1250 57),(R u106 Z2366 106),(R Z3236 u64 64)⟩,⟨(R u14 (R u10 Z663 10) 14),Z1560,(R Z2590 u116 116),Z3534⟩,⟨Z909,(R u106 (R u100 Z1752 100) 106),Z2802,Z3830⟩,⟨Z1119,Z2051,(R u121 Z2945 121),Z3994⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1366 u28 28),Z2414,Z3304⟩,⟨(R u71 Z740 71),Z1584,Z2646,Z3593⟩,⟨Z964,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2843,Z3878⟩,⟨(R u71 Z1158 71),(R (R u106 Z2164 106) u108 108),(R u121 Z3038 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,(R Z2221 u108 108),(R u121 Z3142 121)⟩,⟨⟨(R u76 Z523 76),Z4161,(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1471 u30 30),Z2471,Z3337⟩,⟨Z804,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2755,Z3679⟩,⟨Z1028,(R u37 Z1910 37),(R Z2908 u116 116),Z3914⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4077,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1226,Z2325,Z3204⟩,⟨(R u14 Z609 14),Z1541,(R u121 Z2523 121),Z3456⟩,⟨(R u26 Z869 26),(R u37 (R u1 Z1672 1) 37),Z2790,Z3763⟩,⟨Z1088,(R u101 (R u71 Z1988 71) 101),(R u121 Z2933 121),Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4102,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1277 121),(R Z2379 u78 78),Z3258⟩,⟨(R u7 Z707 7),Z1565,Z2594,Z3564⟩,⟨Z922,(R u106 Z1756 106),Z2806,Z3858⟩,⟨Z1128,(R u100 Z2055 100),Z2999,Z4000⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,Z2424,(R Z3311 u124 124)⟩,⟨(R u71 Z748 71),Z1589,(R u60 (R u52 Z2656 52) 60),Z3613⟩,⟨Z971,(R u37 Z1879 37),Z2856,Z3882⟩,⟨(R u71 Z1167 71),(R u106 (R Z2168 u74 74) 106),(R u60 (R u52 Z3060 52) 60),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),Z2183,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z370 71),Z4147,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1392,Z2435,Z3318⟩,⟨Z768,Z1595,(R u37 Z2703 37),Z3620⟩,⟨Z998,(R u101 Z1891 101),Z2869,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,(R u37 Z2278 37),Z3158⟩,⟨Z538,Z1482,(R Z2484 u108 108),Z3384⟩,⟨(R u1 Z821 1),Z1645,Z2768,Z3727⟩,⟨Z1054,(R u101 Z1933 101),(R u57 Z2920 57),Z3925⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4089,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1232,Z2343,Z3209⟩,⟨Z644,Z1553,Z2541,Z3505⟩,⟨(R Z887 u2 2),(R u101 (R u65 Z1703 65) 101),Z2795,Z3801⟩,⟨Z1104,Z2025,(R u121 Z2938 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1341,Z2389,Z3263⟩,⟨(R u7 Z720 7),Z1572,Z2639,Z3572⟩,⟨Z947,(R u100 Z1799 100),Z2824,Z3864⟩,⟨(R u7 Z1139 7),(R u121 (R u106 Z2093 106) 121),(R u57 Z3010 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,Z2195,(R u57 Z3118 57)⟩,⟨⟨(R Z436 u74 74),Z4152,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u76 Z1428 76),(R Z2458 u64 64),Z3322⟩,⟨Z778,Z1603,(R u101 Z2729 101),Z3645⟩,⟨(R Z1018 u116 116),(R u101 Z1899 101),Z2888,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1219,(R u101 Z2304 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z1496,Z2488,Z3390⟩,⟨(R u65 Z845 65),Z1653,Z2776,Z3755⟩,⟨Z1064,(R u101 Z1938 101),(R u57 Z2925 57),Z3929⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4093,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u57 (R u26 Z1242 26) 57),(R u106 Z2356 106),(R Z3233 u64 64)⟩,⟨(R u14 Z656 14),Z1557,(R Z2566 u58 58),Z3519⟩,⟨Z902,(R u106 (R u100 Z1749 100) 106),Z2799,Z3823⟩,⟨Z1110,(R u100 Z2048 100),(R u121 Z2942 121),Z3991⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4124,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1363 u28 28),Z2409,Z3298⟩,⟨(R u71 Z733 71),Z1581,(R Z2643 u116 116),Z3579⟩,⟨Z956,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2837,Z3874⟩,⟨(R u7 Z1146 7),(R u121 Z2106 121),(R u57 Z3015 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,(R Z2218 u108 108),(R u121 Z3136 121)⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4157,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,(R Z1468 u30 30),Z2463,Z3331⟩,⟨(R u76 Z801 76),Z1614,(R u101 Z2745 101),Z3665⟩,⟨(R Z1022 u116 116),(R u37 Z1907 37),Z2900,Z3910⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4073,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R u101 Z2313 101),Z3198⟩,⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z1528,Z2511,Z3430⟩,⟨Z859,Z1657,Z2784,Z3759⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),(R u121 Z2930 121),Z3935⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),(R u106 Z2367 106),Z3237⟩,⟨(R u14 (R u10 Z665 10) 14),Z1562,(R Z2591 u116 116),Z3545⟩,⟨(R Z911 u90 90),(R u106 (R u100 Z1753 100) 106),Z2803,Z3833⟩,⟨Z1123,Z2052,(R u121 Z2977 121),Z3995⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1369,Z2415,Z3305⟩,⟨(R u71 Z742 71),Z1585,(R u52 Z2648 52),Z3596⟩,⟨Z966,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2845,Z3879⟩,⟨(R u71 Z1161 71),(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u121 Z3039 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2222,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z525 76),Z4163,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1472 u30 30),Z2475,Z3339⟩,⟨(R Z808 u78 78),Z1635,Z2758,Z3689⟩,⟨Z1032,(R u37 Z1913 37),Z2909,Z3919⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1227,Z2329,Z3205⟩,⟨(R (R Z625 u5 5) u9 9),(R (R Z1547 u78 78) u90 90),(R u121 Z2525 121),Z3458⟩,⟨(R u26 Z873 26),(R u37 (R u1 Z1677 1) 37),Z2791,Z3774⟩,⟨Z1089,(R u101 (R u71 Z1997 71) 101),(R u121 Z2934 121),Z3980⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1279 121),Z2382,Z3259⟩,⟨(R u7 Z710 7),Z1566,(R u52 Z2601 52),Z3566⟩,⟨Z926,(R u106 Z1758 106),Z2808,Z3859⟩,⟨Z1129,(R u100 Z2056 100),(R u60 (R u57 Z3000 57) 60),Z4001⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1388,Z2427,(R Z3312 u124 124)⟩,⟨(R u71 Z749 71),Z1590,(R u60 (R u52 Z2658 52) 60),Z3614⟩,⟨(R u52 Z974 52),(R u37 Z1880 37),Z2858,Z3883⟩,⟨(R u71 Z1169 71),(R (R u106 (R Z2169 u74 74) 106) u108 108),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64),Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469455 ok2469455)
