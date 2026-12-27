import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2295253 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116561655005256) (lf 286725) (lf 286725)) (lf 7181017131) (lf 990910679573102740) (lf 3408169)) (node (lf 385041) (lf 3691405331) (lf 69825364451415) (lf 3539287)) (node (lf 118207768879251) (lf 1581121) (lf 7584194605) (lf 11543830572)) (node (lf 53328528744465) (lf 6241787981) (lf 1157561459784024256) (lf 13892911144))) (node (node (node (lf 1409392645) (lf 16107823216) (lf 1409392645) (lf 1409392645)) (lf 6936768500368374268044) (lf 136903762043093) (lf 3424567)) (node (lf 5436219409) (lf 1499305) (lf 123710025212113) (lf 3539297)) (node (lf 14563942553) (lf 1630403) (lf 69826438291503) (lf 15435874311)) (node (lf 2886000675) (lf 8707854109071898083468) (lf 3522821) (lf 123156845821996))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 136903761928345) (lf 3506497)) (node (lf 84672462880915) (lf 1414164371210584090) (lf 195720318058532) (lf 3260783)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 9445818464107209818288) (lf 10201194520)) (node (lf 11611185315) (lf 62128917192777) (lf 3457297) (lf 12214845494))) (node (node (lf 6198790635083801870468) (lf 35737416572945) (lf 51132995575837) (lf 3342667)) (node (lf 14295441557) (lf 1564735) (lf 136904835915977) (lf 3187075)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 17248788669) (lf 10469629980)) (node (lf 127005875364007) (lf 6107603027) (lf 3244315) (lf 14227767363)))) (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11678351531) (lf 1540282755446358038) (lf 3522857)) (node (lf 1433745) (lf 1548437) (lf 105785658223678075989245982) (lf 3211615)) (node (lf 6715326495144419672198) (lf 1441187619047702560) (lf 16175177933) (lf 12886007872)) (node (lf 88521223381137) (lf 7315497029) (lf 3227907) (lf 126455112319016))) (node (node (node (lf 78582687194285503361908741) (lf 1695870) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488437388) (lf 136903762043081) (lf 3359035)) (node (lf 10805715081) (lf 16711688375) (lf 9445746397716005126304) (lf 3457381)) (node (lf 1946378259) (lf 5704851525) (lf 131407076245678) (lf 2031623)) (node (lf 11208532131) (lf 778319) (lf 3227913) (lf 11543756844))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 9150593986187843141784) (lf 3227975)) (node (lf 46731190509587) (lf 4094009373) (lf 1612349146651181094) (lf 3375473)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 811059) (lf 123155503644696)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 3277077) (lf 12885549120))) (node (node (lf 42334217707533) (lf 91882494582086001678942224) (lf 123709890928797) (lf 3342673)) (node (lf 7822122132367603810436) (lf 69823350956087) (lf 136904835670185) (lf 3383707)) (node (lf 1318945) (lf 8560262142083443769480) (lf 210015244632126) (lf 123155772080156)) (node (lf 22542605918217) (lf 51132995624981) (lf 3391773) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 14228774996) (lf 1597573) (lf 1597573)) (lf 33538393350181) (lf 122060287959238) (lf 3326251)) (node (lf 1695919) (lf 30239992635415) (lf 53332690051153) (lf 3318163)) (node (lf 13745439023113) (lf 17248559281) (lf 131957301805228) (lf 1695751)) (node (lf 123708011454621) (lf 14832771277) (lf 3293443) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 3154468903) (lf 136904298930389) (lf 3195197)) (node (lf 14027071633) (lf 1384601) (lf 876643) (lf 3424615)) (node (lf 87421711769747) (lf 46734412128261) (lf 62129856716849) (lf 85772107743256)) (node (lf 1351717) (lf 1827023) (lf 3162383) (lf 109963377180726))) (node (node (node (lf 40133852209157) (lf 16107159664) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622121) (lf 12765570287955625000986) (lf 3424585)) (node (lf 46731190509573) (lf 1581245) (lf 130857454854342) (lf 3482023)) (node (lf 6375596059) (lf 1646665) (lf 17249018073) (lf 10201579544)) (node (lf 56628003282983) (lf 132505178579145) (lf 3326231) (lf 123158187999296))) (node (node (lf 9887797112474236461060) (lf 132503030833297) (lf 14832803997) (lf 3473749)) (node (lf 47830433718291) (lf 8523341879) (lf 7315742763) (lf 3506559)) (node (lf 53328528793625) (lf 876611) (lf 17249018097) (lf 10470015004)) (node (lf 1333091880732508196) (lf 1531274456545771540) (lf 3309861) (lf 16107044931)))) (node (node (node (node (lf 873787397950718084) (lf 15034081376) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307651620) (lf 999917878962077846) (lf 3178801)) (node (lf 5435957261) (lf 1396146124410372118) (lf 1585320401457348688) (lf 3440993)) (node (lf 1261025489527685128) (lf 581699) (lf 69826572574823) (lf 14362001415)) (node (lf 8265006124671490523280) (lf 13758931085) (lf 3424517) (lf 109962706092076))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (lf 11879702699) (lf 136903762026649) (lf 3375425)) (node (lf 82814444134824463330082835) (lf 1116998272919339160) (lf 195720318304324) (lf 3391851)) (node (lf 51129505521691) (lf 117111478853765) (lf 1657386792661942320) (lf 105563317338136)) (node (lf 3020234789) (lf 62127843418185) (lf 3293455) (lf 123157516910646))) (node (node (lf 40134926016521) (lf 26941055115281) (lf 51133398294557) (lf 3162443)) (node (lf 14295408787) (lf 12684992669) (lf 130857387475110) (lf 3424627)) (node (lf 10805829783) (lf 1477220814650114056) (lf 2105565) (lf 105563585773596)) (node (lf 88859811084653856798556166) (lf 8265082710607389065360) (lf 3473689) (lf 12885934144))) (node (node (lf 112711552966797) (lf 8855234388183685070992) (lf 69825498701915) (lf 3408215)) (node (lf 47832446984211) (lf 69823216672799) (lf 1941613) (lf 10469212167)) (node (lf 53328528777241) (lf 1679555) (lf 17248952513) (lf 11274838056)) (node (lf 15637815465) (lf 120960776315076) (lf 3260711) (lf 1032259))))) (node (node (node (node (node (lf 286739) (lf 117661166649416) (lf 286739) (lf 286739)) (lf 7181000739) (lf 1761367) (lf 3424553)) (node (lf 647185) (lf 417827) (lf 69825364451359) (lf 3359067)) (node (lf 100615985488019) (lf 35738356260897) (lf 62129722466349) (lf 12214255623)) (node (lf 53330676293657) (lf 7315529805) (lf 3162371) (lf 116559507521576))) (node (node (node (lf 4630618117) (lf 2031695) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486564) (lf 119311441764505) (lf 3473719)) (node (lf 82209907429036952849055752) (lf 1499289) (lf 9445746397716005191888) (lf 3375461)) (node (lf 14563877001) (lf 1613893) (lf 110620845065368920025317422) (lf 15436144742)) (node (lf 6644097059) (lf 1695823) (lf 3547567) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 9150593986187843240136) (lf 3522881)) (node (lf 1220629) (lf 1548349) (lf 1892455) (lf 3285391)) (node (lf 88521223348365) (lf 98530627489893313900199942) (lf 9445818464106941382832) (lf 13892780056)) (node (lf 11611218085) (lf 53331750363153) (lf 3490065) (lf 12885450816))) (node (node (lf 1155085) (lf 62126769446953) (lf 12839366271999406604316) (lf 3440973)) (node (lf 10537312389) (lf 4362592311) (lf 136905372803273) (lf 3219847)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 15906611389) (lf 13892812828)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 3277083) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 16644636744) (lf 1106053) (lf 1106053)) (lf 11678343330) (lf 1540278906820018198) (lf 3195179)) (node (lf 1695889) (lf 1351829) (lf 123160269275294) (lf 3244383)) (node (lf 7895918115861830975622) (lf 11806208975238779502624) (lf 16175177901) (lf 1597575)) (node (lf 106113677893785) (lf 5167947789) (lf 3252619) (lf 131952670539816))) (node (node (node (lf 9463472261) (lf 117661971955796) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 119311441666201) (lf 3391803)) (node (lf 11879456905) (lf 1581225) (lf 9445746397715736690848) (lf 3506533)) (node (lf 6107144219) (lf 46734143692805) (lf 1974385) (lf 2031751)) (node (lf 11476967587) (lf 909391) (lf 3326217) (lf 105565330604086))) (node (node (node (lf 13745036271621) (lf 16644882534) (lf 13745036271621) (lf 13745036271621)) (lf 1450033) (lf 9150593986187708924056) (lf 3342663)) (node (lf 15944596496389) (lf 35738221912093) (lf 1612345298024710182) (lf 3408241)) (node (lf 8117414157133615890572) (lf 7896134315035445444742) (lf 679987) (lf 126454038577176)) (node (lf 30239321546787) (lf 101553901283135817486237712) (lf 3211543) (lf 13893107776))) (node (node (lf 24740957888517) (lf 132503030849709) (lf 15101305037) (lf 3375445)) (node (lf 1237015) (lf 69823350956079) (lf 1117024664621220008) (lf 3408255)) (node (lf 18144022470681) (lf 8560262142083443753096) (lf 210015244501054) (lf 126454307012636)) (node (lf 26940786663433) (lf 46734814781461) (lf 3522845) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 14362001487) (lf 1335443) (lf 1335443)) (lf 59927477723173) (lf 999917878962077846) (lf 3391789)) (node (lf 927837191354318982) (lf 34638307581975) (lf 53332690051105) (lf 3342687)) (node (lf 18143619768329) (lf 17248559265) (lf 1957999) (lf 1695879)) (node (lf 7084274890716363292816) (lf 15906513101) (lf 3326211) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 16644735060) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 123709622493337) (lf 3244349)) (node (lf 1204243) (lf 2039977) (lf 811043) (lf 3457383)) (node (lf 10604470418) (lf 5704818693) (lf 62129722499121) (lf 92369177608216)) (node (lf 24741763391523) (lf 1958095) (lf 3211535) (lf 13893025846))) (node (node (node (lf 40134925950981) (lf 2031742) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688745) (lf 1810525) (lf 3457353)) (node (lf 10182728842672787832836) (lf 106115557073053) (lf 130857454854310) (lf 3539313)) (node (lf 6375596055) (lf 44535120453701) (lf 16712016089) (lf 92369446043676)) (node (lf 56628540153895) (lf 132506252353741) (lf 3375385) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 14832738461) (lf 3490133)) (node (lf 30238650343447) (lf 8523341871) (lf 7449960547) (lf 3539327)) (node (lf 53330676293663) (lf 876635) (lf 17249018081) (lf 94569274638376)) (node (lf 1333088032240467976) (lf 1531270608053633044) (lf 3162407) (lf 16107724912)))) (node (node (node (node (lf 1089541) (lf 15435874383) (lf 1089541) (lf 1089541)) (lf 90673421238057828838834188) (lf 122060220711062) (lf 3309873)) (node (lf 2214731785) (lf 1396149973036613654) (lf 1585320401457348640) (lf 3473761)) (node (lf 1261025489527668744) (lf 680003) (lf 69826572574767) (lf 14362402902)) (node (lf 1335331) (lf 15906611405) (lf 3449251) (lf 13892943916))) (node (node (node (lf 188423) (lf 131955757547606) (lf 188423) (lf 188423)) (lf 11879702695) (lf 136904298930377) (lf 3408193)) (node (lf 10134659219) (lf 1414164371881738282) (lf 195720318304292) (lf 3342701)) (node (lf 15944730714125) (lf 918844288368394372) (lf 1657386792527724592) (lf 10201096216)) (node (lf 2751766533) (lf 62128917192781) (lf 3326223) (lf 126456051843126))) (node (node (lf 40134926082057) (lf 62125695672361) (lf 53332555767885) (lf 3195211)) (node (lf 86321931657349) (lf 1548461) (lf 136905372803303) (lf 3539315)) (node (lf 12819112095) (lf 1477224663142154248) (lf 2105533) (lf 10469531676)) (node (lf 88859811120685952352403462) (lf 8855378520966094717072) (lf 3490073) (lf 13422362691))) (node (node (lf 918828891648401540) (lf 8855301943827497287824) (lf 69825498701911) (lf 3424599)) (node (lf 47832447049751) (lf 105565935550638) (lf 7584194667) (lf 10470088732)) (node (lf 35736342732817) (lf 13826097346) (lf 17248821441) (lf 13087604776)) (node (lf 1400875) (lf 120960776315028) (lf 3309863) (lf 1597566))))) (node (node (node (node (node (lf 548883) (lf 123158724870216) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 52232641372183) (lf 3457321)) (node (lf 9961593105864873607174) (lf 417811) (lf 69825364418591) (lf 3195229)) (node (lf 118209782145171) (lf 11806208975238779502624) (lf 7315497005) (lf 12214919222)) (node (lf 53330676293649) (lf 5436448781) (lf 3187075) (lf 117659019165736))) (node (node (node (lf 2483200005) (lf 2031823) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486540) (lf 123709622509769) (lf 3506487)) (node (lf 10805715085) (lf 2039991) (lf 8302034753247350751392) (lf 3391845)) (node (lf 1269787) (lf 46734412161093) (lf 132507192058031) (lf 16107044871)) (node (lf 6644129827) (lf 663631) (lf 3383707) (lf 131952938975276))) (node (node (node (lf 1368199) (lf 16644833376) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 8265118743802991411352) (lf 3547567)) (node (lf 15944596496403) (lf 4362575917) (lf 61029808136231) (lf 3309935)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 9445818463007429755056) (lf 116558433779736)) (node (lf 11611185285) (lf 62127843385361) (lf 3358995) (lf 13087801408))) (node (node (lf 24740152582149) (lf 62125695639569) (lf 123709890928845) (lf 3178833)) (node (lf 14295474325) (lf 8523358271) (lf 136905372803241) (lf 3416479)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 140753327849660) (lf 116558702215196)) (node (lf 1384489) (lf 1744981) (lf 3326235) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 13422805064) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 122610110881943) (lf 3244331)) (node (lf 1433759) (lf 12617810068) (lf 122609909481630) (lf 3277151)) (node (lf 1253401) (lf 1441187619047604256) (lf 132507057627309) (lf 13422362631)) (node (lf 123705863938201) (lf 100344827939109294114897932) (lf 3260675) (lf 16644374568))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 136903762043033) (lf 3440955)) (node (lf 14026940553) (lf 1581209) (lf 9445746396616225063072) (lf 3539301)) (node (lf 6107127827) (lf 4899512325) (lf 62129856946257) (lf 1032199)) (node (lf 11476983971) (lf 1712335) (lf 3178765) (lf 12214362166))) (node (node (node (lf 22541129293829) (lf 15436071014) (lf 22541129293829) (lf 22541129293829)) (lf 26941189365801) (lf 6376104027) (lf 3375433)) (node (lf 46731190542357) (lf 1423172670715166748) (lf 1612349146650951718) (lf 3441009)) (node (lf 2214846491) (lf 8486430125394151096454) (lf 203416228479026) (lf 131951596797976)) (node (lf 56627600613411) (lf 101553901350691461298487312) (lf 3227927) (lf 116561118134336))) (node (node (lf 42334217674757) (lf 132503030833321) (lf 15101304989) (lf 3391829)) (node (lf 17044108140563) (lf 4228309039) (lf 7449976939) (lf 3441023)) (node (lf 35736342749213) (lf 630851) (lf 1720444884026638398) (lf 131951865233436)) (node (lf 26940786647049) (lf 51132995510293) (lf 3522847) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 14362992726) (lf 1597587) (lf 1597587)) (lf 59926403915789) (lf 122060287959190) (lf 3522861)) (node (lf 1187857) (lf 1396149973036711974) (lf 53332689952801) (lf 3375457)) (node (lf 1261025489527685140) (lf 9445602264933595480224) (lf 69826572574827) (lf 14227767303)) (node (lf 8265006124671624773784) (lf 14832738501) (lf 3350935) (lf 11543273516))) (node (node (node (lf 13221666949) (lf 14228111444) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 136903762026697) (lf 3277117)) (node (lf 1812111379) (lf 2039961) (lf 7181459491) (lf 3506535)) (node (lf 1286173) (lf 117111747322053) (lf 1657386792662171728) (lf 94568200896536)) (node (lf 2751766563) (lf 1712209) (lf 3244303) (lf 116560447045686))) (node (node (lf 22541666230281) (lf 62126769446959) (lf 53332555817045) (lf 3490121)) (node (lf 86321931657363) (lf 12953559213) (lf 1071984270166769830) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 44535120437257) (lf 140754200363224) (lf 94568469331996)) (node (lf 56628540137507) (lf 132506252353737) (lf 3408153) (lf 131954281152576))) (node (node (lf 95118293049477) (lf 132504104607889) (lf 1008927826794610844) (lf 3539285)) (node (lf 47830836387863) (lf 8523341855) (lf 7449960491) (lf 10200743943)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 17249018049) (lf 100066832859176)) (node (lf 1333091880732508168) (lf 1531274456545656852) (lf 3211559) (lf 2031683)))) (node (node (node (node (lf 2483101701) (lf 15436734566) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307602444) (lf 123709622509781) (lf 3359031)) (node (lf 3288473609) (lf 104465886920854) (lf 1585320401457250336) (lf 3490145)) (node (lf 14563877013) (lf 811075) (lf 69826438324327) (lf 15033171975)) (node (lf 2617548835) (lf 14832738445) (lf 3482023) (lf 116559775957036))) (node (node (node (lf 319495) (lf 16644751446) (lf 319495) (lf 319495)) (lf 12819243183) (lf 123709622395033) (lf 3440961)) (node (lf 10403094675) (lf 1414164371881738266) (lf 195719646969892) (lf 3211631)) (node (lf 51129237020685) (lf 954875284410613892) (lf 9445818464107210014928) (lf 13087473688)) (node (lf 3020201989) (lf 53331750395921) (lf 3375377) (lf 131953610063926))) (node (node (lf 79791760533807327459983364) (lf 35737416605713) (lf 53332555767837) (lf 3244363)) (node (lf 10537345173) (lf 1548445) (lf 132506789404873) (lf 3252619)) (node (lf 14966595743) (lf 1477224663142137864) (lf 1941693) (lf 13087506460)) (node (lf 127004935774371) (lf 8855446076609906966672) (lf 3522841) (lf 13423370312))) (node (node (lf 139271) (lf 450611) (lf 53332690001951) (lf 3473751)) (node (lf 84023517438318590189256710) (lf 105565935550622) (lf 7315742765) (lf 11274616839)) (node (lf 53330676293661) (lf 1679437) (lf 141303956250849) (lf 109962437656616)) (node (lf 3154485291) (lf 118761551593620) (lf 3326247) (lf 13422420040))))) (node (node (node (node (node (lf 548899) (lf 126457259802696) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 1540282755446358086) (lf 3506473)) (node (lf 1302673) (lf 1548453) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 118209782210711) (lf 1441187619047702576) (lf 13429734148749316948012) (lf 12885426183)) (node (lf 123705863954589) (lf 6241755205) (lf 3195139) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 1032271) (lf 4630814725) (lf 4630814725)) (lf 8707709974640019669132) (lf 136904298930391) (lf 3522871)) (node (lf 11879456909) (lf 12953510041) (lf 9445746397716005191840) (lf 3424613)) (node (lf 2080612379) (lf 5167980613) (lf 131957436039342) (lf 16107233392)) (node (lf 87650737709102135901454371) (lf 647239) (lf 3178761) (lf 16644407340))) (node (node (node (lf 1630343) (lf 15033417824) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 9150593986187843240088) (lf 3211591)) (node (lf 46730922074131) (lf 4362575901) (lf 1612349146651181126) (lf 3342703)) (node (lf 8117414157133615939724) (lf 98531217821735768159698950) (lf 811091) (lf 117657945423896)) (node (lf 774711505958748292) (lf 62128917192721) (lf 3490067) (lf 109964048269376))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 15101305045) (lf 3211601)) (node (lf 14295408773) (lf 35738356211743) (lf 132506789159081) (lf 3359103)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 210015244632158) (lf 117658213859356)) (node (lf 26940786663461) (lf 51132995625029) (lf 3375389) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 14227767375) (lf 1335429) (lf 1335429)) (lf 59926403964965) (lf 122609976533143) (lf 3309867)) (node (lf 1695903) (lf 1499191) (lf 1843297) (lf 3293535)) (node (lf 18143619768341) (lf 1441187618913386528) (lf 15906480301) (lf 13422878792)) (node (lf 123705863938193) (lf 14027432133) (lf 3285391) (lf 11275321384))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 123709622493385) (lf 3522875)) (node (lf 11879587985) (lf 2040001) (lf 843875) (lf 3359079)) (node (lf 10404368998033204142098) (lf 5704884293) (lf 62129856946225) (lf 1106046)) (node (lf 93469629776035) (lf 1695943) (lf 3195149) (lf 13087719478))) (node (node (node (lf 22541666164741) (lf 16644964464) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622125) (lf 6376087579) (lf 3408201)) (node (lf 46730922074117) (lf 12953559197) (lf 131407143297191) (lf 3457393)) (node (lf 2080595991) (lf 8486466157489704943750) (lf 17249018089) (lf 16644243480)) (node (lf 30239724216359) (lf 123709085556937) (lf 3277079) (lf 117660629778496))) (node (node (lf 42334217805837) (lf 132504104607917) (lf 14832804045) (lf 3424597)) (node (lf 30238247673875) (lf 4228309023) (lf 7315742819) (lf 3473791)) (node (lf 35736342749209) (lf 876621) (lf 1720444884026638398) (lf 16644276252)) (node (lf 10920688686960707141640) (lf 1531274456545771588) (lf 3391779) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 90671650296583557193433100) (lf 118761685827734) (lf 3359023)) (node (lf 1140957193) (lf 1396149973036711958) (lf 53332555735073) (lf 3408225)) (node (lf 1261021641035644936) (lf 565315) (lf 62129856929839) (lf 14228185172)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 3416479) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122169894) (lf 119311307448473) (lf 3350935)) (node (lf 1812127763) (lf 16711688361) (lf 7315431461) (lf 3539303)) (node (lf 18143888236565) (lf 112713432342661) (lf 1657386792662171696) (lf 100065759117336)) (node (lf 24741763391493) (lf 53331750395977) (lf 3260687) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 35737416605737) (lf 53332555816989) (lf 3539273)) (node (lf 10537312403) (lf 12953559197) (lf 127558852591782) (lf 3391859)) (node (lf 10805829787) (lf 1477224663142154308) (lf 2105581) (lf 100066027552796)) (node (lf 56628540203047) (lf 132505178546321) (lf 3424537) (lf 16644571200))) (node (node (lf 112710479093893) (lf 7084346957107568115856) (lf 1826911) (lf 3359063)) (node (lf 47832447000599) (lf 69823216672815) (lf 13355938164705535475754) (lf 10201653272)) (node (lf 35736342732825) (lf 1695949) (lf 17248952545) (lf 105564391079976)) (node (lf 1333091880732491784) (lf 121510599237781) (lf 3227943) (lf 2031811)))) (node (node (node (node (lf 4630585349) (lf 16107044943) (lf 4630585349) (lf 4630585349)) (lf 97318390243469) (lf 119311441764553) (lf 3408183)) (node (lf 5435957257) (lf 1581239) (lf 1585320401323032608) (lf 3514795)) (node (lf 10805780617) (lf 1614019) (lf 69826438324271) (lf 15033491552)) (node (lf 2885984291) (lf 15906480269) (lf 3514795) (lf 117659287601196))) (node (node (node (lf 581639) (lf 14362329174) (lf 581639) (lf 581639)) (lf 16040468655) (lf 136904298930329) (lf 3473729)) (node (lf 10403111059) (lf 1414164371881672730) (lf 1603340847549022244) (lf 3244399)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 9445818464107210014896) (lf 109961363914776)) (node (lf 10773096719422698307588) (lf 62127843418129) (lf 3408145) (lf 16644489270))) (node (node (lf 79791760605864921497911300) (lf 62126769446957) (lf 53332555702301) (lf 3260747)) (node (lf 117108525703317) (lf 12684992669) (lf 132506789404841) (lf 3449251)) (node (lf 10671579287) (lf 128107668906183) (lf 1810621) (lf 109961632350236)) (node (lf 127005875298467) (lf 5839167571) (lf 3195163) (lf 1695811))) (node (node (lf 253969) (lf 3691405347) (lf 69825498701855) (lf 3490135)) (node (lf 84023517546408279781031942) (lf 105565935485086) (lf 7584194637) (lf 11275395112)) (node (lf 35736342700049) (lf 5436448837) (lf 141303956119745) (lf 11274936360)) (node (lf 3020251171) (lf 120960574849172) (lf 3375401) (lf 13893173320))))))
set_option maxRecDepth 524288 in
private def p2295253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f4463498b810a199437085b093131dc441f897f0fb2214c4c3c2a5056a1f043a8827d05c603dc45dc177019a22ea17fc2b310a508f611e82fe887b05a40bb843d0ea126160ff885c926f24fc49b4983811206aa4c0c393072215924bfc2af10a525f643681f692f71b7c3014979819a252a4bbc8ab093d259e13e82e303a624a446181f48cdb19b442983290ff620a41bd80c305661e3c15282b5055e1f043a887d905c6016c06689670ee20b9c16e8565051a15c42b981b110a2211c131818312eb07dc4b4c30d10db21b4301466d90a619b4498c2b30f1d19b6336885306521fec414837b03721ea428782a5056a0abc3e087510fb20b8c02d89310ae215cc42888471257098c1e0818306ba0c34354c86d0ca119b642983290cda165c30086a905a20b6c3ec82b30f520ad43c782570ea2248602d81f68d530ca433685970d96193c300885312d21fec414837b05661e3c4908555056a0abc35487510fb2016c495492190a625a419485750ae215cc3ec8851108e098c1e081f10a7224841ab84c5109925ce1e0849e92e3114c1fa496f858e25ba4b4c96910a5197632e837492df05dc184466d8cda1a9446849698a9e25a2454c45d1152253a4b6c18312d7098c02d81f70236181436885d892d30abc3ec83290ff620a41bd82a5056a0acc3e087510f1e0b8c02d8967126203343b882e705ba1592498c05b12560b0c16e82db0ee21ea40bb82571262046a495c8290ff624ac2b2884708a6060c4a7811b1107220c336496789f2142428788510f52097c4b2c1b903ee13044b1c8e50c01255625784b88d530ca427c85090982214435286a90b2e1674327867107e625541ef8847107e0f04216835d0ea20acc02d878e92b713844ad84ba92c30ca4260495f839207c24aec1830229057e05f815e92b712bc4264959895e140425d49578652234646884bc92ab10ec213880d107e254e19488d892a311744a7c32907e925360c18948929705e44a4c05b023510fe0b4817702fa1d44423843f0959251e16a85750ac92486414832906ae0cfc490427384e615124a2c477095110f621e88be9287143c2b2491b8ff620a448d837a927f1fec41482e7051203742b28751127e1f642ba8852928306dc0fb493f8ff620a417385650306211c2b988528cbf0b14183458f86ea163c32f493d8ff620a4173856506f6214c15282af0aa21f043ec827d05c624dc31c863d0b4a166c30e85d71252045449dc84d127303ac478493786120c34162824b0f5224d603c82289267073c176829482bf057c09945db8d3e176a498c305125f21b42eb42e184ae0c1c17082e3053a1f02496c3c106b524ae43085649253074c14a4927807600f414c492583a607c2491c1d303e510062338431080119de37486769243134426b82470a4d247e1748306923b1d8c3ae837a9237219419a83f8923312bc25d49178dc6161a0ccc267078e14ea0cac5650a120dea04ec195010e066204dc09d01360c3248ac1630915244e1ac809f06ad24464188577105919be36f866e921f0bc414b48d7809a012c46b88cd0e6524361a4841a91af012c15888d69217196c1ba48fd81ca23f2484c2f10fb1241e31c85a50c520af2482c5d106ea16562ca8660920711ec2b546e78b4a1b9c2b5490189c6155247fc2dd051922fe1e784ac8d5f22fc35748fd88e20fea47dc2db11f3070414645e98dca17a247bc2db11eb142c2b248f3894612b40ae819291e30d2420b487b90f61302477c4af097923b618f832106cd23ae35486d10ce1056e11e815b012523a62b987d08bd7168c2f548e78d96239637286a491c71304352859711c31b2c29d48df86d20d9c1c7833c91bb166c34c48db90ca159246cc3df07e5235e159874e91ab172c2efc6e30bbd234e372861291a3151c1f948a9893e22a4336487b90f61a92305c5cb0dc6182a3f1c7e30031233e220843710651a9e36f86a6919b0ad4158878c91971104215883c8bf31b0c2fc48c991420c1a463c2e310e9231644c8694918721c42ff48c184ae1e6245fc6e90d9122f6178856a91770a5c08a88b98c3a1ba42e948b7810a0dd42d986e30cb522d619183fc916711a41fd48b1872e1592457c431115b119c1fd48ab8c821a7634f869c91531b9434b48a78a6e159c452c8990d91228e1cd837a914315a4442c8850dcd1ac636f86b08c4f168c313489f82fa0c2244ec45d02fa126a44dc1250579226637486e6912f098c18648958d621b7c376489382be02fc084489188f6126a447c177061d223637686218dbe1882445c6ed11131b7c33d488783060c32442c6e90c71220e37285d48dab1b542a64881810a017c2d886e10b4d21fe072828c90fb192c2ddc0850b2a16ea339c1830611167e2cf8672835708a411281ab041521ee372863a90f31a8c43bc6e90d5d21d612b81d3060a0a54439c63910e31ba430e486f801a004c0e3486d8dbe18f2435c141027e01ac094812710d3002404285870dc616ca2c5c0090b13162c2c448678da21aa2321c5a30c852196237837a90c71b94336486188d60dea42fc0c30519217600483750b121b7432e46198c3a0a5a0c7c5b10dc218620c3c18f030e024a42dc1d3099221662a4829488fb03dc20542e788e60dea07dc0fb08fa0b9c42bc4090a960a5a22fc3bb08be127a42ac7a7109e0b14171825f060d) (ReplayFast.packedGroup 6 0x28a2dac5c3014516c62de80a2810b16e404245a18b6202122ccc5b5010900a62d080288b23166401440098b2200222c6c58d0011164e2c980088ff30b24435472d8e5a1fe22d1c03b0b450dd61d58374918f0b1446348df91da237a440c0391101148e21488f0891309f448741db807a076a0ecc03d03b10f2e1d283ca890f0eac29143dd875212221e6c3a9090d017e01c805e80bb00e402e4347807e0d1a1a2c03f06890d0e01f834287930e941e440ff874a0f3207ec03b01fd018601d80fc8083010403043db875a0f6a1ecc3ad07b1078e1d683dc8217010c085410980860422022c04503c5122e1d8848a86770c7c19d45278766149a246c3b109190d3e190834e86970c841a54529876614a21a6c321069924561d889149127010c449462f87620eb431749558a3224fe25784c8927b106c40a49178692134236ac3df01ee10222dbc5b701091af607e8009122e172a32dc125028d161e2c380088c5f129440c462981d6105a29ac5350a76145413288b68c23191431745898dd218a20adc0af02b509c637486d484d709c4135809285fb04bc00485890bc10bee17e808d05f50dd61ba85230cb61b8c35e4595840a0dd42ca8610927711dc2084003825e000c102493787360e74112439187220e6c2a04931915e0fba1a9c49906a6101a48dc51309b123761d883ad095521960e98519099910661a484188b6f1b0c2db47f98ff2219219ec31f0679236e1a48410915f151c1f584bc8203040420a48a387be0fc2432c8a30a89218628985688ff70e541c883608ff30c7c19083608e5b0ecc1d685428d4b0f7c205467b81d619b623b8414831301cc0c4814a8b531b742d4466181ee05e4204849b11ba19ea32cc8b90231187643b85fe8c330fec41a46138cc20dd2301c119125e0c3a2f9c4af124a258c25d45dd825a20d22ebc41f07f5171634c849e8b670b8c13e83050b4b21cc2c245a381e603bc434459d865225522cdc0eb0b2f11dc20d458581ee0a5a0c7c18f0109160e0bc849e887f030c096883501ca03843b8875110a6055c2ba87d9058e15cc4238179025a20d415282b30aa21f043c7891b05c62034184892f12950c5636f85d685ff168c2ee42e7851222ba0abc85302ae24c213cc5b30109055e42985850ea2055c41487fb025a20d4432837b04f21424287839710a21ea41fc83ff037210d4061880d12d60afe15787d884f3214c2c2875102ae04b441a87fb10520dec46d82c304f20cd4406805b05a20b6c3ec87a904ae06e40fb86030b3618f418282e3054a1f0213cc7fb105204b441a88db10ca0a241ff41958682059e25784c682af055c3c7812d106a1fec414837b02ce0e5c46d82d105ba0ac43ec877102ee1d420b3c1570f1e20a43fd812d106a21941ff823d0ea20394155877102ee1f620abc1e502d220a43fd812d106a21941bd81570ea2059c423823d072e236c13c877102fa065213cc7fb105204b441a837b10ca08f41cb82dd11b508f61fc811d07fd059e219816682af055c16e877102ee065616887d882cf12b41c783f882af20a43fd812d106a21941bd88db13020654287839707f20ffc0ab80e50ee1055e0b4882902ee05e43ec8847083a12a42468087011a059c13c8314825b1fec414837b06fa1cbc3fc872d104e25fc3ec82ff0f1e055c42982bf051a0a9415a80c30f821d44171843f0ee20b9c06b80e30032066c11e8565032a143c42887a904c60b140dc812d060d157e0b18132847b055c15f828d087e1dc44bf87d910a60a943e082e304fa0ad43a880c305fe1e3c336880d0aae24fc11e893d0c7220fc2d280f70c3110fe4bf87d910a60a943e082e304fa0ad43a882ff0f1e19b440682c7130e05dc41f8429061218e42d2861d052e24a449d443d8c7a188449442bf90a60bfc3c7897f0fb219b440687fb10520dec16182dd0ab6157c16d87710f520afc423817d054a261c3e0883f131a10a442682e189c2155215fc43d0876155415284e1131e1f02143c079044d08f60ab828d12fe1f643fd8829126e0dea0abc2ff0f1e25fc3ec87fb10520a1c17382dd02ae098c21f885082af0a2c14382dd0ff620a4173897f0fb20dec3978157058a1ea428781c1038a01e42b280190292052c098858510a615cc0cb8089015e06aa0abc97f0fb2055c11e8169061d08f60ab828b050e0b743fd882905ce0bfc3c7897f0fb20dec0a5814500f201dc0af87a905c206a40e3415792fe1f640ab82e30f820a9442941578c7a166c30181b105fe1e3c4af86390b4a18a4145828705ba1fec41482e712fe0dec2c187a90a1e01e40a4814b024a055c0af82bd057e09f40fd87c1044a08f414e4585856a214a2c1c63f0b3a1b3c31d85970d4a06c4336880d0b06214428084bb0a6e214c257851312b6134c4264583850e0b743fd882905ce10fe0ca857110a504b628086390c7618f42d285970b36171430986a50c06086410e84bb098207dc0f881fd0402025c01185470a9212bc03885ad0b0a160c2f986590012076c1ba80ef025a02e2143c28712fe1f643b882ff0f1e19b4406898910a610a421f8847056a1d4406682a50f8209f4171896f0c7218f42d2859b0c3a175c494893b12b918162ce8604887f25fc3ec82c705fe1e3c336880d0ff620a41bd857310c20f3c21f85650aaa0a9428784e10f821ea44c7c84d131b)) (q (ReplayFast.packedGroup 6 0x231e178827d10fa046c07585d310e224a429187d28b8b1f5412d85c48ffb155427084e30ffa096c28082af0b8b1f4c0b5c1b90be504e60b587d710161dbc06681390af615e442285c5109d04e6066880b00b6208c3fa815710fa03dc09c883c90fb045c45c848882730bc4066827d00b603ac20a84770ad61bcc37586270c220bfc43182950dc60af408d81cb027205d42d1832b07e905ae0b58875855e1d623f7c6250bde102a0b5c0cd0e7a05ac370c0f70dc2174c08b805b0fd51b8607b86e08e7b03342ba85730ae21f1c3e887d50b8b11740bc894b049b0f0418a85c482d703343f5805b0fde05e40b581750fe612b412681170ba61b86438873c849b0ed412686e105e204b2435c97b0d991ff615787d4849b016c2ff864d0fee0d6c1ae8319074e0cac2d181cf049a07d2370c03b00b609f406688710b121b8c49487e706b6195c30487f70dc201ac19581b700511b8615787c30f921b823f7c7eb00b6033408d85d510c61fbc4a887f28fef072c0d981f28fdf033402d811b0bb217042e9858910e212b41da835d06561cf42e0805b06b60e9c18c8605007603cc3f782ed052607d40f982590366168a3f7c27d0dc624a43f747f3855e1f423f7c5c106b61f9c12c80670b711fae15787c68fcf0e9c43e83468e171ba4389870b0f221efc3ba87370eae095c0bb830f0c821a7431e83150c76239406681150236016c3d887e70fc615cc3dc87c108ba22423f3c0eb0f6e1f8c2b987b908ba19b424d47e38aaa138427187bb0f7a06e44ac470b8e261c2a3eec25f0a751f16494855509c21e8a3cbc4770ad6214a39ec48902591c4e16382c50ea91c2e3cb87130eaa1dbc398875304ae09f417183070c7221c42c289290ece1dac38587708e271cf43b9877f0ef21ccc3c6827d05c625bc06681770c7218ec31e863f0b1217a443188e5062a171c08a811b0e261ebc00e801f11a11c4e12e8067013e050422e87870ae612b41ea87130f151cf639e87350e761bd43a0874f04ae09f417183070c7218fc32088710b1222642e3869d12521b8c3a587170e461d243a6845d02fa117c3a8849f09360aec23f84790ad20f1c27a88b68e7b03340bb873d04fa0b8c4b786390c7a21c418a8585125204543cf89390f451cf60bb80cd04ae0c3c31e8315022a03ac07b873d107a1b3c478884a8e7b0b8c36dc177019a095c187863d062a046c02a804f022a190434e863b10c618e42c4887104fa1b3c371873d01e603bc3e286db0ae61554270881b0fda168a3e2c0cd08ba127c1fa83a5062e168a3cbc7970eaa1cc43a9875f04ae0b14171805b060e18f44bd87048f2f0b1c3cb87730efe1de43be873304fa0b8c4b780cd02ee18e431e8589062a045408d805100ae1ebe37081ff05751b8613e86e10b451e5e3bd87270e9d1dee06681770ebb0b8c18486390c7a21c42c48315022a046c027805b00aa1f6c3fe87990dc609f42d1873d83960a52393c7350e7e095c13e82e3060e18e431f864110e2171c34e89290e961c5c3a4845d0e4605f424f83c10e991c8e2b8871f89b6155238bc573095a15541da84db0e9a1c4e280853a8dd31d143c188330f6a1d943ce86e90dfe1c3e164880f0fc20b8c4b7817704ae18e431e86410b66162418a897b10561b8c2148427100220b402d894b0232032c38786e50b451c3e03383c30b691c2e24480eb0a451c160dc81f68dd31e743b287830e8a1ba437fc2af0f991ba6164827d05c625bc0bb82570c7218f432088750b6621c42c4831512f620bc41586e30dd2200447880eb091220d2374c05b0dbe1b960e581b303dd1b7e40787e100b6046c08c86df0196168a371c27d0dc307f415d46df80ce16d41da83c5078620b448884ac8dbb1dfc3bc88688db71fa440b871d10d11b661cd839707fd1b5e25982708d87005436146d1802a1a42367c27d118d006639380188d831c7c36046b98dee1ae2359c72b0d651a7e382869e8d231c2434846c38e2e1f8a347c71b0d1d1a1639186848d071bec341467f8dfe19fa331c7010cc518de387863686f71c4c1bd4321808e0c821a7c3af069d0d2e1d7834a869b0ebc1a64347874e0d1a1a2c3a706890d0e1d38342868f0c641a3434586320d121a1c31906850dee385837a802f005c1bd401180220dea00ac01506f500663f980188d831fac00c46b98e7a0062359c7f700311a7e3d780188d231f1400c468f8fce0062342c7ef00311a0e3ae80188cff1dec00c46638f2e006231bc7dd00310c86190801886f30de400c431f863e00622c9c6370b2517f631b85fc8bcb18dc2f245d18c6e17422d5c6370b550216348808480131a4400446558d221a3a2c6c6c30b19194e36186c08bef1b742fb45cd8dba1732324c6dd0c911946371890a8b0f1b8c2c346458dc61a12318c6e30c6116be37185ae8b431b842d041558c8a0552014c6450051182632286088c2b191430a45bf8dbe16fa2c8c6df0b2118ae36f86508b7b1b942de44f78dca13da0d3c6e5034d185e372862a81731a7c05c45b58d3e16d22f7c69f0cfd17b634f86548b731b442dc45c78da21b3a2e1c6d10d651706368865288a31ba422842378dd208da2a6c6db0a9916fe36c854c8b7b1b5c2a644f78d7213da228c68308a10e36331838c846f185c11b41a78bde069a0aac5ed02a902e62e380b8814716fc05145b98b82) (q (ReplayFast.packedGroup 6 0x6bc0d8865f0df51c2e12b82c50dee0c1c092863b028e234c031821c8df71e643d0896d0f491bde12b82c5120e0c1a374c2e304fa1e7441686db84ae0b140c183070eba18e40618589113605121a7c2dd0aca055c2aa834f0db51b960d8885e869f138c2708511072e0e4c45f839f0296051c06b815f0266245420a8087069e01041b146db85d20a3c36d88710c4218e4376856b08ee129c37286e908f61e8432fc2570cbd1ba63cf883704ae221a372c565082a1044449834d028e1c8c1cf85108db709f417485851252122414a80eb03921b6c3cf834b1072095c16284d9060e144c45046db8aca105c20a834d0e4614441c9839f095a24540a34139851e1ba436d81390e161d0c1ee879a8db71c4c38086fb0dee0b8c37286db0ef519862ba87d90ffa117439e84290cc109360bc845d049a25e24c3c5650a1e23a2341c2f104fa2644244460b8602182c15c868305b615444cd4683930e1544341498985c609f40bb896f0c7218ec31e864110e2218c18a869d13251a0e4c482db0d052626171827d02ee25bc31c863b0c7a19044388863062a1a7416d80cd129215942878993002e005421d8636930f08343f0880f0eca09f417182db058e05dc4b786c30c7219042b9857110e2162444c869d105a20d4418845f05760a5415e8569046613d40e5812b0b29182e1808989057208344c3873104fa0b8c16d82c7133615cc2b887490ea21d34131891f0c7221c42c4889909120a5415e82bb0ad215ac0e781cb0252049c27a820508f6182c030499b8aca143c4ccc017002a1ae24c3c27d05c6266416d86830ae615c43b487710eda060c131830d0c7218f443888990c56161449484890ad61d9c3b580eb08ee148c20989870ebd1a0e2b2850f002e0054341499985c609f44b7863910e216144ca898c932f24e408a499582ee0b8c4b7863d062a09f431c88710c821a7431d88630ae6264e066811b022a013c02a899308ba127c1fa83a5062e26424c9c7e9102e26463f98294931f19ec24d498d85b615940ab850f0912005c00a80eb0d1e0c8420b49898e8a20cc3b2827d05c60b6c4b786390c7a21c444c862b0b0a24a4415882f0e4620c43618573105a20d4244856b01d611dc29184131002261e19f897f80b624b2361c5650a1e171600b86c282731ba409c85c50eea1d4c3c6879712bf0abc3bb47978e66033413e82e302ee25bc31c863b0c7a19044388863062a1a742c2811b0f0a10a4213877d0f0e117424f835507e9171609c86e90f2e1e9c39a87910b8a256e3aa80cd0e260b8c3bd896f087610a431e87a10f3e0c5407b895c8f2f04e437487970f7e1cdc3ab896b0fef0b24066825702ee0c3c31e8641062a1a7408d805b0f6210ec21487b90f6e11743fb849a8f2f04e437487970e621d3c3d788ed855e1ce23d7c2e30592095c18386410d3a1ebc21d84290e921d1c22e817d093611ec3a847af85c609f41648257060e18e443889290e96162437186410d3a226439f87af0e92109c1a58295039204b444c8813923615a23d7c2e305921cec22e817d093e126c1db83c10ea209f415d856908f208041ba47978dd21b940a687d70fea1ca4411876f04fa033416482d10f2e15ec429884505e211740bc89590236045402780550fe60a5430f86170f5d1fce0e788ec8f2f09f42b2815709f20bc447485090726213c12d81b90be61b844258797107a111c2c284a90c4a11dc2f786d48f2f0b2406688230e521fd42128349108a11740bc895902360454075890b08361a5423b849a8dc3202c225805b09521e5c0fb86090de505360a686e08cc31f3c1ef86608dc321d4370843b08521fcc409466188f619823f9c3df0fe6117433087f788f604b2370c0cd0dc2204c21387f3055e05e422e80cd0e0e1f0c3e487c700b6252c2e985d50bb216242f486050282019c3fb87f905db0bb43714813855e1f3a372c71304ae0f743fa88230ede0b8c0668177060e18e431e83150d17046c485811487bb095c38983dd087610a434587690ece060c2d9468b84ae03340bb830f0c7218f418a811b022a03dc3f2881305c6242a1eec2570e261dec37c87610eb61d7c13e82e300b60c1c31c863d0c8221c42c48899062a25ec34e85850dc61d9c213876903061d7408c80c7019e03cc2f386e501e6168c2c583c30d16127c24e845507b9179e13e82bb057a15ac0ff844f05f904e6374870b0bce256c4af81390f7e25ae15787aa91d3005c00a86b28ffb15d447447eb8ffa1faa4afc777055e1e324adc7a70b8b0abc3c941398b8a04e22f3c739055e1d3a2e2c14d05921dba0a6c2c910e904e609c85c50fae1fd439488230ede03340a6857b0af2214c422884f05e211740bc825b12b2045408d80eb01ee242c41e85e70bfe1a543648141093611dc20983491096074c28c81f1042a14da4acc27d0ba6175443885890bd20a5437181410396019c3fc414d84fa208c39487f502ae0bc44ac887d0912013c02a861f0c4a185c2ed82bd057604540a6812903fe07f4434495981d603dc41e841511e211dc42589118ad6223449445c58ffa15d42b985710f861f243ac87d50fb21f44066845d02f2231c48884e10a021712463c87d118e03dc3e7491185e20124487887112161222487c66b0d2a0fd424f8323076a0daa485c055009e09f44388589052a1b8c476c1cb0b45) (ReplayFast.packedGroup 6 0xc340c28173010a16dc2dd85990c1e173c32585dd07be03e423d858b080e0d141e0805306560d722eec0eb0e8e018429180b70e7e0b041e0820509e214ea1bcc7510ae61d242b5847708f610543a3419f8086266a09cc2df0272067c1a7c0750413038c0a5419f8aa215c42b982df041a0d3c171861f0c46189443886210c2e18142e085db0bde18e43768379033e211c1048850833f0b8c13e8135051e15a42b583ab08ee067c0c1847b08fe11e4186826104a2098c41d8725010a16dc30785e308360b0427a82050336006406b81450b4b224c20a441b825e02d40778114833f0eac171871d0fd2210c131851b0a321454186816f02fe02142db85bb0c1e1a34325819f079a184c1ef80f708160d1402d832507720d720cfc27d089e0b0410281cb033e07c21bcc82d041220c21a7c5dd05c609f449485850ae215cc2448295124e03ac07981c9039e0d3c1bc841b03060c34130826303d61f9c40f87f1107621243f98523019e202408d832b0bb217041ac441b84fa0b8c14a81cf091203cc0758927125216143f48817106e2104421852304c62014186805b02fe043c34185b70fce0cac34683590c9a193c44c88630ad60fd422683cc86f315c431c863d0c82226418a862b0d3a15a42b5851308ee0de40c18415107620e437d84d309c2200a1eec3bb116d0de62b98415106d0d3e4168831105620bc0c182630a460c3440086390c7a016c44c862b0ad624b423b833f082504e62b2815709f2143c285837900860d3c09c437985c609f41d883ad075e208425482631032060c186863910e212242c280eb12790d3e1718015002e0064131834f064209f4244858512520a54075868f0d0a0724213841b09b2122c046852682730b8c13e813907620ebc31788210822060c13188150b4a0c3209cc2e3002a005c00c826302720d3e31188710c42171c31c86ed0a760c342b583b5030611dc25486c0827309f42c2898c80f7002c147827d05c601ec39d86f50e861cc416d860b058e006c02185730ae21d243a8874d04c6247c31c88710b1222642448295057a15ac0a980b7039611ec35e407b801601ec2b8857305c609f4106828f0272182c00d834f132a1da43b8876d0306098c18686390c7a190443883150c561a742c2892909121bec3b3876b01d6148c3af434f85c609f438a87e1101e1d9441a82c712de18e44388589113212243418295057615a40778081039613d40d7c0090c1e081209cc811132a1d8a03dc00b051e01ec1d883ad10221d8c254898880f7182c16d80438aca143c008400b8086002c16e80e3029600c4146400b8e26010c00d827d05c6002c2b9857100f61cd439d86f50e821cc43a4874d0cbe05f431c86410dee21c42c4869d025204ac14a82bb08be072c100885c80f715cc03d875513121e7203dc34f00f61dc44ca883480f70b8c13e85710ae60de431c88711252161444c85890e260aec244892703fe03ac07780f30272265403d882b0a4620ba005c2e304fa1c4c021801b001606bc39a87450e621ebc32f87270c7221c449482e10e9506be171827d0e2606bc3aa879d02ee25bc4ad80cd0c721d7443887c4869f0f743878764835f055c171865f0c7222642c4887104fa1c4c15d8489124e15a40ff80ef01e60eac09c81af07ba1c3a0d7c2e304fa197c31c8871125218f44bd82570e26155403d84e10e0a1fb4485407b82ee0b8c32f86390b121c4c371863d062a19043bd807a82731d6c2f3407b84ae1d9436f8800808704e402183770116023c03d82dd0296051c06b8132808704d413e82e300861cd439d86f50cbe0b7431c8871113206bc2b9834e835f0b8c32f86391132162443882c504fa04d42b2815709f21bdc244870b016e053c0db85e68087010c16e82e304fa06bc2b9857106f218e431e863f0c8221c42c48899062a18ac34e85850e02194c2ef87990dd21e843d2871b83061bea380c835107e211c428842903061bec40645df85c60b14371827d1252161424489270ad215ac07780f30bbd06be171856502ae06bc43886210c721bb432f856b08ee198c284839309520de2331c015002e198a0d7c2e304fa16144948489124e0a5407780f30392073c0d7879d0f3e1e8c21387a103061c5c21483790e021e6238bc4db0a12135c00a801706411c0631c863d0c82226418a862b0d3a15a437d85130f4a136c26941af8cbe18e431f8589113215a42ef856a80871c5c0d78043008e1c0412b82c504fa0b8c183863910e2161420b871a8e2f04d439a8257058a09f417183070c7218fc43888990b8e24a43a58717069f1d243a884890ad61bdc0a9847b08f202dc09788d500c106be1a785730ae206ba37dc05b078225241ae83ed093d06be16e828f04fa0b8c1bc86390c7a18fc438858911320c542c28929035e194c41f8847109a060c1a489970186051444989150825194e171827d125216142448927052a15a42b580eb01de03cc0e785df0f3e148c3d145df875604d412b82c50dee0aec092844f0402051c09780630bc6177c32985b70d12121c02a817f0b720f1c1e641af85c60de431c887105ba1ba40d7812c8db713e429d43798cbe1e843d282098306225a0d7c2e304fa0b742448585052a03ac0e481af0f3e1b6c41b41af85ba105423b8915091615ac0a28147011a021c37980c301ae082403d864306f2)))) (q (q (ReplayFast.packedGroup 6 0x18ce22a845b0c2518c617283070c5f22142ef460b854a1cda2f3c3c3076e06da2efc5190ad117762cc86490689176631586cc8b4b074c25784ca859308bc2d140698c561bb2005c4e109a5000e005800300d20bc442940698fae0b244298069109e0b44249c8250aca0e36284833085af0b5447a406990661d3c16b87a704b601a4422882504fa0b442b28331072612a425681b908ee1b842b584250dda20f431085848663004447442d785aa01b6412833080d3208c39487f5071a01b43b782d700d213e42b2438d904a1e9c16a83318086261a188c5d90b8e14ea166c0850b6e183c2f18205025e0b02164c8330e9e1f5c2bd884510a615e442788230e521fd4168831100da1dbc2808068836f11e423f88b6822701540c0811a80db09f416480cd02f2117416689590d1501a612d827d069e208c39487f5022621c444c8489052a15ac2b480ef039611e428a80690186033c087811102961a0c2c98063078e184c2dc845b0d36127a034c48901de01a434181b700d901a612d805503020f1c08d85d90b7201a4032885c80db122407986830b76013c30983bb08b601b419885910719044e12d827d069e208c39487f50226030c06380cf0296051403181250b4a187c30b82c103fe08042c9858b092516962448683021e04441e385b08927188c31086ed0ad611e423f86130b320eec02a81810b71044e36485d304b609f41a788230fea044c0db81b30922060434186210dda15ac24a853a8227208c39487f502250c463eb88530af2213c2bd884510461ca43fa827d0f4e155c188876f049a202c24982cd88ba05e41a785d30cd61a54166845f0936127c31084790dda15a428a847f078e22da188c2d1104a0c4429a828b038a052c03c88e88a6b20941468935002e0caa249c8711132161449484890ad620f442580eb08ee2432248c11b022a01542d141138d921a8c33585ff04fa0d3c08984c10976188419785470dda0fc42b5845508fe124429a40038016000c4764259809e07ca033c25900ce087220dc81105aa010c361414d8f361e94284814c859b123c0bc8992829b0044331411389820c5c199868300aa09940fb407387c60fc2001c00305e20afa001c2af00061f6403987d10f9a0b3413e81130faa05342c289290f9e08cc3e9414d8f26187c31088e50dda15ac23b84a7029a10ec16e87c70aca13e40dc896082271e4c3e6825b022616143e78427095a129c28083b508ee14ec452856a82271e4c12d86230c42171c376856b08ee129c254814d076a0b7436d856480e71f6416687930f9a044c3e5827d00e61f5420d8929052a1f4c0e48723029a0b742b2850900221c5a20dc7930f961f3431286210bb61bb42b5847b083625e44a4875901860b740a58565073e0a3400b8011038d106e3e787eb08521f1a039c7c90f861c1c13e825b069e01ca089c7cb02f21d6416e856502ae044c3ea850906f3005c00a80110d210b3613e85750ffa15c43e687070f861f243c987d50fb2096c1a7811300e70b342c2892909120a543e787d301d603bc0e585230f8e016c1e0807306f218142e385b903ee085429d437987821a6c2ec86ef093e25242b4845508b6033c28a885c859b188c31286210b82176c34e86ed0df615ac2b487c708f6144c28c87cf0fa60d2427084d0822709f41a7825b0f921f0c3838171030216ec16685851252122434187cf0fce1f4c0758113036e148c3e3892d03ee182432b42cd84b61f243e186230c42171c376856b0ad211e424a85150c26140c29d4003859a000c2ba89088007083416d82cd0aea000c3e642cd85b60abc051c5650a1e1f2c02180170da1000e2ba87fd0ae21f0c3e487d90faa0b3400185dd04fa0d3c3e487c30e0e1d641bc8585125212243e787d301d6148c3e3805b078201cc132841b1292030c0a2814b024a018c15e86170145106e2e985d90b1216e415e80630cb501ce02d848901e61a0c3f380cf00e50de613e861f0c4a188424986170bb61bb42f182bd0ad60544227841a800709f41a787c90e0e05e40b881810b6e02142dd85e30c1e192c0018585125212243e783470fa603ac07781130a461f1c496864d0b12226415e856b089e04ba001c61f0c42185c37682bd057615ac2b4844f09ea000a166c27d0aea1f642b887d5069e1ff43e487c30e0e0de42d282cd0bbb1cf4066866108ba231c024804f00aa1a0c4388621121e1bb427085690a321f4a2d2c27d069e1f243e187070c6618d432484930b0a24a424482950f9e0d1c3e980eb01de072c2c58523009e033c3e38073823601cc49644938c4a188434e86ed0ad615a423f84790a2a16dc2c783c708b6127a1bcc17902e20604166863104f10d3e0e7851b052a22342b4400b80160a3c18082b88657038c06b86b28467109c39141e389c2067e21485548273016c495407b8ad20b0411984f5010a1b1424340738b821762005c00b00f60b7c09c8745069e0b7c3a1819f0aa215c43a682630ea215cc3a487410dea1cec17182df051e0cac30f88710c42218c31c86ed061a15a42b5818502e6146c28a847708f611e424985bb0c261d1c2d2854f06fa05140a380c300e60fd402081e306460c941b5873e865715c43a682630ea215cc3a487410dea1cec171827d041a24a424482950e9603ac0e781cb06f21bcc37886ef0c8618442f685ef0b8e) (ReplayFast.packedGroup 6 0x197a3cbc1b105190bce179827d0f591e3e22a849a8ebb00ec01c81188e7b0b44385c2dd0eb11bde1d283ab0a710e061c0837f07e91a6e16d82dd0ea91a1e309859305061b5a336c3a5075212721c3c3f1070e0fca2c7c58f0d0e118a2fcc92900f511461f0812b08b2131c22845af8ad6131c1e6455d86360c5c1f945358b0e1a241e644c787c211341f842e383020b8a252c3e108aa11e422842fd889e0bf2018c15300610bf605b82fc85eb0eac1d4856685e70c6c18e827085c7015413283c70b690a2e23f803083a30a0c0da84b3115e09c20b1c2f301d3146c2b4402b827e130419786508007000c3c1878d054a257c3c7877505c600ac13e873301d2058c3cb896f0c7221c444c84890b0a15ac075866d0f09058e3a982dd0aca01a4284850f0f161dcc162828681d3060c0bb87870ea60b742b2806913020e7c25684a9028e109c0b1848c80d31e040e8402b8e661de437e877f0aea15cc2b887770f0e1e3c3c5818305ea1d4c14382dd058a15442a7877300d2030c015406985ba1e040a588fb00f201d4074402b8efe1bf43bc873305ea1d4c171828b06be1e14075802b0efa0f041948417082a0cfc23b835700d215aa1bec51309a500ae0158547082e23c419f87890046146437785c3098d0d7e24488b912b900ae171827d00561e242578023041316fc376402b869200ac19183f30cd621c444c8295015b15a40e4891a80570d9c1b080ad008200ac10442f583060b8c13e82c7019a11744b786390c7619044388589113217a434e8295057615ac2b4814108be127c11a84f5013206da145c0f708f61a6a143c2e304fa0c2431c88710b122264244829505760af4011856b0ad203bc07982350342113c09781d90bf2178a111c3f307ea0f7c3c2842708ba1e1a0e8c011002e03a600a867e80470b942ef4003800603a401141c78a32159a0b0c49d0a6215b209fc4fb096212ea099c3e108aa0fc2076c51509f614da018c2f50ad5008e41288230e521d3c41987f50062008c427849305860b4416d82dd0fae1e9c3b7825702ee033418786390c7618f444c85e9062a25ec4a4880b02ae0cc417283d1037207c40fb81c900aa03b442581d1039a15ac3fc847708ba12a442240ed89ba1f8a011c031104a1d3c0ab833100460b0c16882db05ba15743eb87a70ede098c172896f0c7618fc46988e50b8e14040dc853b043a04cc26040238062055c3df856500da13e43d3813f0372096c39487f505ca0b143d7865f0c7618f446988e512f6087410c84c1097607c40ff81fd004615240ed870b0dee17d4076876e80631efc018813f853e1f5a05cc69d0c0d029e28c88a680631efc41288230e521d3c41987f5014e213c2bb884510a60b9405c87a704ae1cf431c863b0c7a190444c85e9062a25ec34e86db027e1dbc16e833106fa06e40188161109615a42b581f70a3a148402a81b682c3077c3f184dd03ee016c405403186560a340a58031038d04fe1628183019a11744bc895d022604fc0a0849f024e04a403783cb01fa174433440b983062094285833101721dbc16380cd08ba25bc31d86410bd2218c34e814107ea127c099c06306460ed41d040b985b6209419880790296051c145832b01ae057c099828702c206b414e40a78e9e1efc411872910661fd413180a70f4e0b1439e8501037218ec31e863f0c82234c472897b0b8e087410c84bb098207c429d8385013207fc0fe85490a8e12bc19981db0bea17ec2d78587010a01c406280b8814f098c295874f0602209441982db0a6a1dbc1638177019a0c3c31c863d11320c544bd8949101604b42ab858106620b941e7875d014e1f8c409835f094a11dc2b540a7839207840ef81f1041606c41118227014e09ea3f1c86109a51f160f881c909a514d6295830105b620942ab833100f2052c0a3828b01ae04cc29a87c1811a021c13d47af85ca1dee28c85df0ec7229429b475d8c62212a39ec65f05ca214a074c00301d21c9e15287b48b8b00442e2471b85ca25ba38bc631105d03b60948586817304a407680b886f31f2c1bc470f8f8e13843e947019042010c00a801700311bee01d8039022d1b8e28984d08dbf263c08a46c38c7222642b6460b9132177a074c00301d21b0c30546c5819a117437189788c171b7c30582a50d891ba635684bc8dc71754431894e8d8b1ef437182c305b60b743c8875704ae1b12371c5650dc3142434f46c381d2000c36186df854a25aa361c60b054a1b0a36dc2e512051b460dc84ba8d9b060c0bb87688d87098c36187b70d9a15940ab869f05ca143c4c087910cbe18e444c89030ad625143dc46c384c61b0c366c2c305b60b743c887570d8b1fdc0bb80cd061e18ec31e88e5062a1f8c4a487b08d87098c2b284f902ae0b9434f850f0f220b1432f81b90c6218ec3dd88e503c625843d8469f8f66005c00880150d3d198613181830cc20c32074c0030ae203a435ec2a50f791a6e1ef895d08121a3633b85d28d17218c1fa40e98aea000c07482a50f55198e47385368caf033422e83f081d3182c15286568027004c00780e88cc3190434e863d0c560c5438d465784c615cc3dc87c103060b9418686390c7a190444c83150c561a742ef86fb0f761ec432b865b92061eda32bc4e10ae20d24325c4d10c96135a329c1c909ad192e12385268c6b096c28083c111c5)) (q (ReplayFast.packedGroup 6 0x13e4048808b075a0ecc2a1824b04ee0aa43d98a210be6207250fca1f0f0128861d783b309a1287e1598824943b05dc2d9491988e6005a331c43b084e0d2a23ec6631231071e1ef847c82cf21dc44c8167038e0cfc49d45278cf615aa11fc23f0a4d286e3c382631085286628780168cb7196c3dc4a1785e20a5250ac0cf121101ce0638072893311e42b3852d0931198e28c86628c6b0ca431a4a078302015408c49f588e61a7a4d4c50b045124b62db85cf01f924064188a0712010ff6131805b061a0ff431e81d3039e072c18a862b0236046406789e901ee168c32383c5125926864bd89a892d3258c4b046b1895e074c26586b111731bb42b5455d823222e414d43fd92d207d2084c41113b605941fe800d02110df60e4837c8623015418844c78aba131a18dc31b1341242e18c890a8c6b06e431a4687862e1a1a188c3c70621131e1d484c69343151c4d0490b8752242a28bc3ab0a2d278e01c8a14865b0c5c19645e78752179a1eec3ab13c50e961d283dc933f00f44fa4995807626522c7c2d90b1d06de1d481b68dbb0794001450d8dfa1b72136c50d04d902a627180a8808f011c4cf47e7807e1f9a0a6c7e302991ae606e86b885af15e416b4331904a0cc21a6c0470699285602a804f0155284e2c28a118c4e153245ac0c3116926be07b89ae881f24bc08a434183a60d02206c63d06190d8e207840d06c5283e23d896a941b01e40d54a0b88e601a2504c8990ad1106e20d879c8697011c1a546af88e6159229fc0cd12a107760ee84d287b30f0c0c2849e865b0c9c196885c872714fc2a1839301620f6229bc6af0a6d0bae17585210ad1082636d827d0411281e2b88830940b15c442145758aea15c43ea4a038aea1f3206cc3fb07f2036418f480d9026203413c4a0184be1cd24ffc2d105ca1f5a19ec41d115900be017833c93fb0ca429c86cb10c6239446849fb8aa215924fcc41d08ce265a1c6c825071924d61f985470971115e22b84790935243e258890e84db09b449a49f788420fea188c18104ca0c4408c49f5839e072c43449f382ca04224f8c32307f11cb6075840b867e105a1a0c0f706821cb4205854b0a8e0a644cc84ca8e5b1a0433e86270b860a642a484ca8157264413c40a9887615f41ea836106d200bc02080a901561cb44c349ef8306240c08c82ff0de527b62b588c509351d8e3b1856893d71bac47284b8918707d4461829a93d3031c067858693cf031c08b45d98a7617641ae48b381ca22ca4f2c4351201278e28d8515116d2786184892f02310d4e34e835307dd059e28c8166832b14640ca49df81860fea4eec3c10939276e20b841102ca02ec08449d98ada22944e149d78a6215a24eac62111571bb448145ad91561272038c5a10b5a01c2203c3df080d274e174856a93a30bac12a830c87fb0ff41fd846f06750f761e383dc939f03dc2c2854b081127362a384be9397151429e823f0a512726271819e938f19cc4d68638848f221444341a989ae06a412349c591560c324e1c3c10a7127062808536937f10d417049bd878226ce29d89b30da5029e23d80a691530f040668179115126ee14c88b9022d26e61ef83f1080e218c33c49b7886215524dac6ad13671824490468d88121a3408a49b183a6146414c8999099126be0bc8114935b226448149ab925221cc18649a98c7a0c124d3c263124125f62108411082e0594245430f92fa0c3a4d2c5c70c7d268e210841093430f7c1f184cb0b0e191c1a143a187a20e82475c329129e23ac260496b8b0a25ac36a499f8afa155426d84e30699267634e86b49337014443446df8bb61a7436f49998b86188a4cbc3f907f600d419d446588ca0f4c25640cb809e032c08d493389fa24ca4cac0f501e221a24c9c1b904b614042f9499184fe0a042c3498f862a1a62123c4d709a2091c022498d884e15524c5c3f31106045a4c4c3290972151c1f749878afa0f5421d84ac92f30aec15e84f1025e1794309496d819a05dc4a4496b8bde1892082c10511e1257e16c80d70519256e1d283a70dee17641ad488f84c6223a4acc2f1128b09f4481888d0b09250613e82f1125224f644685de894b04ac252493389621b42496c34706b524ae14184b30b790a1614283e30b79249e11a822f03e1246e13e893285df09f407982ee921f1974259858a921b094417583069217197432488b7090a0d0a484c8e510c60ccc0dd88d0920f0bc42b448ed8a3e15a2474c17101e60462473c5150ad109c63b480d701c61b020d2c271034a0b02471c31b062e0fba3fec4b30ff91bee37d855d116d235612f8772918f0b742b2850900d106ce0d9858b009e25020d9c1b3039607c245fc2950fe60a5a457c17f0b31229e02781bb03ed06760fb819d03e9076e0ed81f485df0bbc14b402b827e00ac27f86509143031c42e44fb89fe13ec25b86130b260f8c06383f2913f262c1e4489b8a12171640885c48fef1d0c00887f6912f0de428487d482eb01540ba811a8fc7142c2878821002e00443f148618d3e143c3c8483f80aa07da051c0a30f25207e12d82630f25204e17c82f704f1203623f856a8ffb06d425d47f980aa05fc08d47f78e8626623f8c2c7113d163e0e08935002d131e26383f1070e163a3f5c1f1003a07d235cc0d701c61ae228bc5870b1609e428b865c8fc7005400c47af85ca) (q (ReplayFast.packedGroup 6 0x188c31088e50c0a170c37684c909960bac28e8797097612f40f8838904c2242a209c4af03a6100c4948543050203ac03084130b960cfc4c884cb10f217222c6c2a305d220cc16e87290fea100c06e810d0be6212c2c6880b0a4e24e4244458d85d2149c19482e90e521fd44e986f30dd61bc432180d30bda0aa4244872d0b1917ce17484af0dce1ac43518a290686191c2e48991122117260dd8a2e8a4f188445c441990e222642938488815b22644388349083203ac05644f18cf61222211c349127202b6056829a846f027c24f4077846e10e4422823708721f5c15182370872108c03b83e513461efc41e82e912a910de13189c513b908de15a8236885b21cc1544237846e2112215c26102f60c321a9c25705960c1a11bc077054608dc3d587cd0eb21f5c21684410f9e1f1c1788352846f01dc15182370eea1e0c3a982e908ba05f43c6842d08561e1211bc2b5046d05ce0b985f2846f01dc08e82e910661dbc22e817d046e20f4215c47b13d908de03b876f023a10ac405817d1066117439487f510460ba43f886390c76190443188e50d3a115c44e849f07b211fc1db80c91312166432e84ed09e209440e782368677202c419845d0372249a090c2e90fe1047615187be80ef047421b812105ba01da019c033067516361ac835703d6125c18640d38652218c493894f07de06d40dd83e30b1a1724069411d856a0474422437d85520df42b445dd8ca60aa22e7c87710e20ba40e989290dce150c42d827f0502054c29080610b96173c3f58586823b0ad408e4443880e2224455411d8fae1e34151811d05d21efa08ec11d0806110c51588cf05461efc39487f510460d442618135021a082613e83df08f61b6c10486f30dd61bc425888630bde101c1a286271196191c22d85dc91970f7c465833307dd232e14a8297039603e42c3858d0c8e17241a280d3137121b614a829701f2267a26ac5130392135208ec2e51456130c090811d0fea232c419880b05ba28d4519863584ae06e431a83070c7218ec44c88e5124e24cc22d845510d928d616e82c514671e9c41288809463014c0f58991052928be19984bc9457212c3eb8a2b0806110c15188cf0f7e0f7c2578208945b0b143d34a2b909628ac465880a945704743eb82a30f1a0b743df8a2985d225463cb88230fea1ca441987bf065212bc25e86a30d5a21c443b88990c1224a442d892304fe0a042b5852100a601644a848ef865223ba3f5c5b704c21faa21fc43f02ad289e3278358944b143c1bc4a238a2615b2204c47b08111e3e23c878e8b7f16fc3164a218262030250fc56905d614740db4a1982fa27b24f9c843143618c24f1c2df0ae2142c2b289c388e61b024d1c76f08721d924a8c58708fe09e2181c3030935177622a8650880f11ec20343a7874e1772064c45d10c6254449380c901a206d42c5423d8db61e7a03bc47101be052c03b823d07320cea03bc01108e601dc0a54927865223944318931129d24360b9849a86a7117423d8353120521b62b48375121a21b4493435387be1bac37888630bde0d4a4b1c2e512ab1fc444286da923311bc3fb427584ea151248ac5650a1e1fda06dc8250edd035606d80d50d6521a60ff886883bf077c26b48dd84c6270a440c14b00f20cc2414c2df0f5e1e9a412c4730661088616081fb0441208623786c0814b05140a48159014a065a347c011002a005c34746c1802a004400b86c086f70dec40ec015002e0c7a40cc0170c6d205628483d10a792046416846d0ec91ffe23783788b5b060c2d683088213042420b47df93e6104230cc551087f04b421f85590c31022e04589188f97022c50c458f8116163a008c08b0021005604580148087022c02140178116005a0adc08b02b509ae045826a8127022c04941878116061a3d9c91508291e6e1fc803507f51e062378330820f041c14e474388ce12ae25583f88e2301b4330c46b066117c64b184bc89570cd419843fd906611c43b743b3885210621d7c47108de2472045c08b10490eb6410830c81170acc04543a3803e220201bc03706750dde00e8880837f00242f881be8117022c3c04193877e14ea045c08b104902460e98954811f05a436e408b854a20a404887b30116250440e408b8116153c510408b855e1f2c15287b310520ba40488263011620641d7881508f60eca045c2af0f960a943d9882905d202441bb83ad123a1f7c38883a3011e022c15a8743032605dc46e843b08621ffc1fe8810875b0a941d68819075e205404882af0f96098c3d9882908f60ba41d9c3b30763221c31c88710cee273a1d7c091055e1f2c1d783b1134620443cd8429085a1ffc3a1866110520ba450f43ad875e0ec41d68815084e10421d6c2b50e860abc15288290f661f2c1d6843b0aa61ffc510834110390eb607b809105d2098c3ef83a3075a0ec425584a302d211a418688110c7218f44388677062a0a6c2c286d50232073c24289e2942f05a400149a584c618c2410c9a50a710246412809107670ad43a14091904a20842b88825012220841d683b30a7a139426d84e30f0220743ff8a17102a0d0450fc2a50f65285e41285530f370ebc1d884108be706142dd454383a60a6a154c27d142d02464128a1f09f220843f18091054a136c40e879b0552095c15787ca85531ecc0b5879a812315c43cd81b903ca) (ReplayFast.packedGroup 6 0x46c06780c7058a15a410e821709da2612104c1c304da0cc2029c1830e5219cc162842d08560794029416180b205240b086a10d2e190c4318673041228b20b0c42b00b2060c394814903ca04d43c7842d093e0edc3fa81610c7218ec31e858910c608243d382c500e60ca41f785210a9625e2104c1c310be253a0b0c183085619cc162815e829305243c6415f885a014a0a4c05903061ca40a486950d421a5c44c864310c62394186826102be202c0b0845b04490586405805903061ca40b0832f12620fd20b0c17313d9057e02c818302921a8434a889905fe057a0a4c0590e52052431c863d11320c544bd81610412116c1208261107d090640582258ad605ce23d883d0fea15a450f851302e5082602c81490c72226431e831502c21fd40c1878f0cda1ca4295842d093e089413082090399089602c81490c7a060c24f842d0c72226418a897b02c21fd43c7866d0e5214ac104883f039908261bf83830a4107361e586670cca194447685a082c3060c0afc52706a2016c225811901d615ac23b847b082a20f20a4c0590306149c186824b04ae058422987a70a16163c198832b00f205240d5822502be0ae41208243053905ce42584dd122d05860c1830d04c209443c7866d0e5214ac216849b093e16642d0827908f61924332816107960d0c1b6836f06fe0e0c0b980770ad214843764173895e130435186ab10ee167c26583f5039a27a20b0c1830e520c3413082510b32173423d805b02c21bcc17f86270236046406780c701fa1fd434141618fea0edc02d872904c2094423d8a1f0fce0ca44938a2682430c34133816080c3156436e40598a4e01643a6864f0ca61d24055873108ba0182055c2dd036d01862b882e50e921bd439d806105ba05cc04e87310dba18e4320817d12aa158c44c869d13da1d1c2b4849f1392144c1da873f0a7a0f641db84db143e1d2a030c57105ca1d241528737036e1cc4090874b0e46136c055819f00c21d1a055c74902fa1bd439d87410e7e111449389ed080618ec23f80aa824306dc39882a502421cda0dbc5710fee11cc0d4c5090ac905ce16182db060e095c39a40598a4e193c15987330a4e1d2432782e5035214ac37a873b0e82016406181730e7e0a9439b81010e961384221864a82e7098c22a845b07820ca44fe851b0a321454319865d02e6192421b847b036e0d1c10440598a4e1d2432782e50352117439882dd08aa116c22980590e7e0a3417282a50d4d016613181e50e921bd439d83c1000605a421b830d075a11fc31e83dd12f601640fb463582021d2a0d4c64f0a4e194c0d480c30c9e149c3a486f50e761b0c39f82a5018618d43a384290e6e04043a5844313b51b0e47584ff0d9518d61ef88ab0cde0fc20d4c64f0a4e1d2432986f50e7606a416182dd05b618d439887350c7218ec320817d094a140444c88d30d3a117c03385ca83530a34152873702021d2c0f286f50e761b0c27f81a90d97098c493863b0d2e1b2c3758185060e10b418183dd11b91b0e152873702021d2c13181e50d8606a60d4873e8d870f0449388e08d4f079439b81010e9606a627081a908870cfc1a484430e8d194e15987328c9f149c3a7463585860b6c50083068c5f24843e3461b87ea127c08d809f07020d541e5805f0b5716ac33445f3912e1abc1bc45cb8ad2172c2b545dd88b61772134c04f0235063e0c782688bbb0cbc1fa43bb88b60eec24f4161861a0cec23f81608b9711fc1ee45b190e2226414a85690a3a07622c6c4790ad50c0e23c83030ad5149e15a852710a515b631c88710bb9149e158802082bb057424545218d4e19bc4e683ee89df14041e087dc80a7014c2b4442d88fe2432029c30d093e08bc0294185830a0c34050849e88570eac1d4856c882705f4165830882030ba40804021856a008442243a5872e1442010c2b5004101de1d2848706ea1b1c1de85ba8043008403b80e10f020fea1e1c62f0fe10cee1ee85688413099c186863d0c56244a055c17d061a10ac128859904f21f9c055412185d2074c21687f0823b098c28c86c30619040628c85df127a225442d40fb8a4e0aa207cc0b7035d034e445856c80430ad401087d68193074c49f40ad83a60aa2010c0210f19014e050808513ae186c134402180420474419805300c311ec0304053804201dc08e810d107a20cc22e82e90e521fd409086390c761904029887110c61a743d3889d05b611dc23f8413109602b440589270dca253a055c0c90652187c3278a3106b1018622e82e91431014e320869d1066227423f847702fa117424f8457107a18ec31c82e90fea208c12b82cb00a6212c056833a80a718ec431863910e20ba449485430a960a0446483ef00c214741bf890480431dbc3c688330202047441e82e908f6163437986270de217bc42b80f901f61bbc2e186eb11ca182444c80dd0e521fd441182dd021a0a340d880ab04122394431832901a6255c25e84c108b6115427788590ca2184c48781cf04f205cc029802104c20f0c2d840ab85d212bc494885b0a4224942e48261015516361748902820304043c644c9830a097418641018546047441982dd01ba01dc086858d08ee132426181010b96236c40545cb8fea0ba414685cb0f4e0b1431a45cb91f6071435944c988fe11e423b88330e521fd4174884b03a612bc4a884130c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x60c133830d0c7218f444c8315120615a4011856b0a2a11dc046811b022a044c02b80eb05661df43c483b30f0902362c4845508b6117406780c707d20a9417986330cba162c2f28283025e069200cc52700b2014c00f845508b61174229809b000a029415981830a4e000c04e80d701c602fc31c863d11320c543ae8019015e065c04687c104ee15c447a40bf8a4e027407e8183061a092c152815f0072006437982ff0c4e046c0f582a8803302fc3f185650b1e15c400c40bf8ad2144c2b587950f4a08f450f85710f46272426d8392814b149c02c8053003e114c22e845b08aa026c0028007854a0acc0af80bf0005001600280070c7218ec31e889910c60c54215828b0ad2058c00dc5150df5001e0c1830d13a2092c13182a50566000c37e87750ea61dcc3bc877f028609f41af80f301de035c07185cb0b6e19fc37985e3038218440978220800b060c15282b3003618e431e858911320c54215828b0ad2058c3ae833b0a2a001400387ad04fa0b3200dc183061a274413186fd0eea1dcc3bc877f12b209f41af80f301de23ec2e5878501d622dc2db85990de6178c17f8611025e046c16082030b16006c028867f0efa030421487b28137149c02c8053003e115422d84530306030c15282b301360c3431c863d11320c543ae890300060bcc2e580a48137030c15982a507d2033c22a845b08ba114c29380030136057c05fc959014b0274146815d029a15942b885510f4a20ec20888fb038a105419080bf0149026e12a82630efe1bf43ba877904fa172c37986eb0c4e16f424482950346168a00fc18313da11e400f818f042e026c0b98184842f18f432083150d3a08dc08d418f830601ec03e80cd054a0acc07e805504c20c3431c863b0c7a1904321889910c6239418a897b0d3a046424f83bd02be238c04f40fd8ea61dcc3c585710a16282c2b2407b84ce0f1c4bb830c803f060c00f8039054a1c0a00fc183042e1c6c18689ed08f611fc23c83a9043601ec34a86a10d2e21c444c82ff10c615a408d811507ea08bc00f83170b3216a42e680fd00be063c341815f829a086202fc317003e098c1ee832500bd03f6147807301f901ee1598183093e086c10b830d13da11fc1d482a502be01ec3ba818f045e08b42b4888d055101ee0c182170e360c344f6847f08f20ea412885bb0b6e19a435d85e3029a086413e835f01de04bc112818313da01ec1b683710796141c4754225809e046c2e988710b1222642fc415f83060c344f683a904c61dd40af835f0de61bac07782ff10c6089408d801f07e9086e0c182170e360c344f6847f08f20ea406780c7054a0acc12186950d2e21c42c4889910c615a4117821b0b6e098c2f187750a1a04bc13e82a903420b02121c183093e0a9406380cf042e0c34125871b13da11fc1d48225029a0864121818f0ea61dcc034822b1419090e13e80c7019e060c4f6847f08f20ea412885b70bc604bc03d800706e2238c16686110ce901ee13e847f07521a0c30f86210c2e2394376807b143e0dfc1c184c0844b127c18689ed08fe11e41d4825504c60eec29885330b7614343bc815f0c2612d4375820309ed085e4f6847f075218e431d863d0c8221c444c8863062a1a743ae8065019a033c10b82b304370a94471814d04321a0c3a9878b00d215c435742198eae1ef44fa85710ac9085e4f684790776238c2e54173931e046a032c49f0f1e18e431d863d1132218c18a8064807300ec01c803d0ab905860c1814988fe27b204fc0c7019e10ac0f781cb0522162c32e84b10ad2153427683eb097d01963ae842b02360fd41c0831700c902660e781ef02220a6a04bc991117d014e172805280cb0d542e581cc80a7014c3b7845d00b20334411818300ca213c04b86f30dd61bc432182ff10c61a7418689d102360fd4216818512e6098c1d1409780ca213c029876f08ba016406687290fea060c04b863d0c820c5434e811b0f1e10b424f83bb0ad2027c1ee40978e361dba032c0530ede117402c80cd0e52208c0c1852b00ca1bcc37586f10c860bfc431869d061a046c1fa842d093e061400f838106aa0f2c30d866504a21682032c52b00a61dbc22e8059019a1ca43fa88230306025c31d863d0c82218c18a869d07ea046c3c7842d093e027c1c08064812f014c3b7871b00b101961aa81cc80a70164029858110461fd4394884f01021e9c12f8183061a18e431d863d0c82226446983150d3a1e3c1dd809708a6159427c85cb058a019204bc1830c821a741dd878f0c722264216849f078e0cea040c82500d9014e0a4805904121e9c02986f30c860582029c14900a608243d387f51046115422d805903061ca429581350a4e0264405856b120615a423f81730c7218ec31e858911a60c54120808104ba0b1403284ed0c6619741ba85d1095e0a144bc827d050603f42c580cf12b9019610e821900ca025c10081ff1142046a0b9c4c902e502663d3818306a2112c2b5890308ee20f420a80990c7a05861628672813303ac2298315022a030c05282a11125014e02c814900a60264379405380b205240b080530d4202663218673041228b2029c42b03061ca4295878f085a127c029863b0c7a234c43183150fea08243d38099077a0e141c18381019e031c1628569043a086c117886881331fd421581830e52073404f80a10132) (ReplayFast.packedGroup 6 0x9e165817b004d00e633084a2804f0974185401d88d61fda003c1b90a0211f2002c005108a001400382b30f0d001e0028845000a0c04293874905ca001c16d87a104ae0b0c16e87690d9a0c1431c863d10e20c544b68805054a1ee42448a1d0d9e03ac0b98836803305fc13c4007800a211400381b90031006e438889906f9006600381b1051a030c00287a106020f9415287b905ca149c3a481e504fa006c09a89e304e2210c50d81011082022c36e8169061a18e431e8871062a12242c2894901d6006441b401b84fa07941f287690d9a0614163896f143a26ac31c863d106e21044388315091225b407580198a462012002c2e5000a006401c801b0f2e001a00dc0050032023402980c30602001c17280050032009c0c187290fea208c3c6876f0656066c15087bf00be1e9c03286390c7a006c44c831508aa116c08a811b01de00742c3858b0bea19742b4851f04fa16c200dc183003501960c1867304220c3202fc08104121602029c09f0031009e00c800505ca009c01cc2db05ba1e9c029876e804f0c041f2800705ca001400c852703061ca40d8828d0186020c013845308aa116c36e809d028600e431c863d11320c544a487f50482172c4274039836219cc443824b0422098c3d389a9109d009e04181830e5206940a48065023619cc44385d30baa0c54131889910c61a64215830307ea127c18b83810652073200cc0050602193a002c2b30352009c00282dd013e1d4a002c00703620a3401382b30352027c3a982a50eea03043bf87790dfa060c17280070602149c1f280c301ae038c33f8019050e00e4162800480331d4c3c58571003100e60c1807b00ca27442d085a7061a27b423c80390d2a1a8434b889905fe218c2b4811b00be0fd201cc18300f601944e889730776048437982ff06ee046a013c1a90136001c0d8828d0352027c0c182a505660b9400383010a4e0f940618039004e114c22d86dd013a035c07180a50c7218f44388315055207a408d40a581060c04443865f04c602fa01cc0830e061eb40388263110e18e4032889908aa116c2e54027830600e40d2802702360c5c34585d4804f020c0c181a500ca046c44385d30baa21c444c8863014a009c1fa41a98566001c18085270e6606a416d81b90e6906a61808527054a1cdc159873305ca001c0d881a90e620a340db874d04c60f9435c81ab061a05a404586dc835709f41a781010e961d0439d86f50c7218f443888990c56122415486db051615a42b580eb039207a43a385130a2a11e429184d900ee1cfc19f835a83530c0429382a50e6e0acc39987410e761bd4172817d08ba09f416387f10c72190443885891132129434e891b12520aec145856909ea01dc24f407d918a2772002c45300fa115422d8004834b020c0f68065110d001e18083e5000d00ee01d892c81fb222c2b540c185de223414540a584c2094400f4059819e09a2003c059000e029407e82e5056603020d1c12b03b2063e1e686550bf503063c38177054a1ee406087a10596095c1828177019a18f418a863b10c618e444c88710e3a1fa440b87f90196057404b80f301ee1a242d740c18f0e03340bb813505b603040c2c24b143615c4285856508ea04be49b839d072209140d540c1861a18f418a8949100a057406080f7108628144e4883681fb029417282b3000e029402c8527025e0a9407e41738a46210207ec7b90f0e095c3b4817302d203f20b9c30d0c7a25ec0fb8055009e18e443887e9102e1a0a0b0c08b00050576207830c825f1e1c3b487a113c6210c15287b9143603040b4876901fb270c00140c18e3a1fa440b830d0c7218ec31e88711132239418a897b142a07c40fb813f039e072c02a849113d222fc06382790a9215ac2c58483097612f41c4865c814b001c4224099858a0c22003c059000e026404dc09b013f117406682e50306006c4b7409b85ba1be43ad87610d360b941618183061218e432088710b12226434e828b0ad21e3c152875704fa122415480ef05760af411a81a1040204bc2f085e30bca162c2db8633019e085a04cc00700b2023616e876f05b61e9c172805388ba03340c1808c8033022c0d48016800f014c02c800705ca060c00c80cd08ba0236209801b842e019200cc2a503060b1418486410d3a1e3c31e83150eba18e444c8569051610ac2c48871003601c413e848905520aec15e823504020064077812f0bc617942db821701060264319401983060b1418486390b12006c038827d0576080443882a90342226415e86410d3a1e3c31e83150eba0a2c21580cf018e04bc04685e10032162c04cc2b30ef101c63de86e10431006e0c182c50612190434e878f0c7a0c5431c88990ad20a2c215863b10c6058c1dd851500e2006c041828705661dd2038c183058a0c24320869d0776097c31e83150eba18ec4698639019e023403d849f00e214b410e40658c821a740c1814900c9007e2158097101900660c18257061a190434e878f0c7a25ec18a863b11ca18e444c86430072006402a8a0703de127c1ec80eb01ee074c1de809f0fca1f6c29187ec803305840c18039019e095c18686390c7618f4438889910c625ec215809904f2238c04b400785ca014c02c8527003e114c22e801900fa001c0618083056603f2041c1830226098403fc315081901f603f808300fa)) (q (ReplayFast.packedGroup 6 0xaa40e5863b0242208c3fa8729000a123c081805d040a1834484858a81d322640744151913205442b5417388b2118419d416f8f1a0ac43a7416b854600743a7400784b6001a03bc3ab00ed0536172884682430bdc1a740fb85e203ea08fc31d121d01962bb806481030b7c04040bf858e287201fc03f074d02962338820808f198c0234033873200ca04fc177019a0452043c17f04ce0c3203ac5df095e27aa034c14b00ea1aca028c1ab00450076159801c808714541ee865101e617d40db8296803305bc00c4029865225841ae84b9126a014425980c7037d0076034810d003a00142b9808701521df40528753013e0a9439187750f12010c16380290ee5010e16d8042805312bc13e80cd02ee0b94194802900be18ec30f830505de0aa4244825d049e0754077850c813f00740028087014a1d4c034810d01521df4213809f0f0902962b9846d118d027e1948177019a088c33a82ff022a03dc1528774810f00740028573010e0b0c16280430ee5021e002801d05ca1e2c034848f07ca0a943ba827d010e25bc31c88710b12226417782a90b0a0aec15e802302c615ac0d081a2810f04343a9828708da285a03dc5df112a0652034c01d056a1cca021c1cd00d100760028573003a10ec1708087021a02a4172807b05860b1c16281ed08da159427c814d04c61dec3d181cd00861f2c00a868480f70b94002857308760b841a8807b017e0b6c152809f0e4a21243de84af04fa074c494861f0c4623942de86050b8617241ef831b0b4a20ec0da87fd067e105c25e81f309f2104419180490aca12841b1409f85ca098c4d283070e421fb43dd86390c7a18fc13e88710b1225ec2e3834f05760af41548489114e03b40d080f880f7095c0028573091e027c42480a500f611b416e856509f205ac35e40a582ee1b3c35e409f8372095c17289a50a02197c04f87210ec618e431d863d0c7e146c2c4889911a623944bd85c70ad6087436881f70a760e142a480a502a20af2043c005003a10ec1f280870152011c08f4087800a021c00e40bf8f4a26943d14087887615cc15a855509c20a940ec405d8372095c17285010cbe18ec31e863f11a625ec2e38067043a07dc29d806b070a01742d583c880f71db44d2876a803b0074002857300f6021c17280bf0ae605cc090875f08da159428481d0824315cc0ed812103cf0a943d841db8f3207340e8c01500222062090c17704ae1b3c50e812082e70b7416d875f0f3205dc12b83050c7221c415287b104fa28744948121900608cc4034087810e001207fc2e50652016c002848f04ae06e438285ff0c02181c4bd886311ca17b431e895709820d7418281d113d214140bf866701fd021e2958573010e0b1c16282c303da11b40a68564810f021c13e82e500b614ac2b98329024207bc0ed846d02e5076e2b981db03ce1d520edc05b03b507be02d82dd0d36076e12b81db0e0a1dac2ff872310e2109c2c28766810f14ac0f78087054a01c2043c3290ae603344b680870baa142c43189710ac907be16e82db010e0a943ab4087865203344b685d510c6239446881b9054a1e4203dc0050ae601ec04380bf85860b1c162875f0f3211b40e680430aca1f2c00a8636810f2024131870d0fb60074002848f054a1ec4174891f0c7218f44388589113225ec453827d05de0aa4244856b0b0a0af40e580ef089e14d203dc01d000a01ec0028573010e0b0c05f82c7058a1db43d2846d039a1c0205fc2c306520ba4147805b021a00142b983e504c6256c16381ed08da000c2b2816909f20c3405f85d90c7206ec1e2887105e61a0a0f6c2c30e26079e48e81cd88d6250a043c32900b600142b9808702421db423682dd02e7159427c814d04ae2592090c2e902ee03344b685d30baa0c54438886311ca18f4154895703ce0c12045c96d125e1c6a043c32905d2016c131830712b618ec31e8a150c560d741ac831902e6048203dc573054a1ef403d82c3058e0b143ab879108da1594287869e80f7098c02d810d0ae60f94045875708da0b74001856502d21a7c187850f03721e4200ec2b5000a15cc0e680ab0e6207b439a82cb04ae0b9439f87410e760c0419482a50e6e06e40ed874b0e46136c33184270e8e09f42b6830502d205ec0b6801d09f2130435186ad10e21854436806b0439007600e87f709a20f4c292807b0a8a021c13b41ed85b6142c00e856483b712bc12b81b90be224920ecc74d0c6a1cda0e6c2a5056a00142b9874d0dea1cec3a0873f0e6e0b9408182c3058e0b14398873508da245208fc3d50876138c1b08369023e00bc3fd8986815310ec02380a8836f0a6c13f81d88357223424441a98c4e03ac2a141a582de22ba0c2c19d03b505ce13183070c7a18ac02d832906ba14b446441218c76239431c887106520f1425c8549117d040e13e8263060e18e431d863f10e2162444c88e50b8e03b4154891b09120aec15e85690ad6072c018844f016e040c27f85010b29040e4b0853b03760f141dc851681830aec0d081d8817f25a44d340a580aa016c44f409f85ea229437b409b85d218e431e887110ee1b9c4bd85430b4a10142e7408d82fe015c301408b92da24bc447402980d606f402880290dd1020e0818a2080bf0ca4257861700bd01ee24684a880cb1984249405f91ca0aec2ce820f0979014e0e281c10d65) (q (ReplayFast.packedGroup 6 0x20dc3b3813d093d04ee1318a1b1076258c3b6413781c21e7a098c78b10761ef43b6805b01ee05dc32c84888033035405882a50256016c00c8027026e05dc09841378ece1d5c1a0876a826315cc098830912de07b2098c467086218f418a89df023504ae3c287530eea1c6c07b8639025321c424440b1886222ca00cc2a500b6006441d87bd0eda03dc0bb82c713c1006602d857304c6256c05881770ece1be43ad81ed0eae03dc00c40b188ce10c42b9830d0c7218f444c83150ad6046c23b80c3094e128c200838f01620f6a06ac11101aa049600e882b105a25643934111803a2002081c57305b603d60e685c481c3095c4d0870481b3007441840d58ae6035400e87831056016c06c82dd08da226c2b240d98eca05dc16389e101ee1c9a06ac573091e043400e8783105620c413180d50eca204416e86dd0aca05a42e2830d0a1e01743ce40d584c602fc39340d1869a25f2060c0210ce60c2442281770ede107445940b782d205dc3b782d908d2039404b814a815706e4055409780660ffa046c05b062a18ac4a688b506b101fe03f81188033016c46181cf060e278404686390c7a0064438897b114e025a055c257061d026e3cd80d8811f098c4bf86a9110d021e3ab875f0ed2016c03340858fca1eb403387e8804f10c4013407588420422033c2e901ee27ba013c57d0e3d0086180802700ce20cc3a780e105620084456852680df12bc508892880d706e4280887b06a5019e15a8745056a01ac3a482a50e6e0ba415987330e821cec37a80670e9a01d4037872301361d2a03ac0ab0fe21cc2033c2b500ce01ac3a4807512320fea03ac2b5054a0acc399852b03b2098c39b82e90aa6108421a87470e7e0d2c23d86e313b1019e15a806b0e920acc39982a501ca0a2439880750e9a15c4042891900cd02161fb89fb0a121fda03ac17d0e6e0ba4131830d0c7221c444c806f05d2258c244856b0cf61d1a005c5130392002a037c639084226b43a3406b856a10c42b9846705ce019e2b287f7072e0fe202ec501037218ec31e863f11ca25ec2e384c103ee0d5429d40218866008201fc27d057607fc0fe86390c7a21c402e85f50bf6161c04280d100d606f419988d70b21009e00e874f0012213c00282e502d61efc03282db0f4e009c01488cc804f00740028009109e019413e82db0f4e0b743b782c310461fd4394848f007e014431c802706120c1c0b6824f0b76021434986c70bf6019c37986270c220172033c5690ad6121c1b984f509e60f3415d83df0b7d014613e88710b12226415482bb0ad208d427a805d090e17f4363403f84fa00243d786390c7621c42c488990bd2122415482ed05760af42b4856b02a6072c27a81290256121c1ba86bf0d8e1184037858b0b7603440bd8140805309f421e87ae8047053c05b803a801314ac047801d00ce1e343df802300521dbc00486f30c86215401f850f066100fe0e182dd051a0144195823f0b1d0026004808f003a019c3c687bf000a008c014876f05ba130c17481630ad2144c01f87a70e22155c028c1c305ba0a34195805103b900fe17488230e5214ac10682c510aa0a1c31c81a510e216242fb805c8053008c26180290806023c00e87bf000a123c174800900ce09f44b782c70c7221c42c4889905de0af40b1856b0256063c02e4023811e007401f87bf000a212c24782e90012208c3fa872904fa008c37986eb0c86189c431808709120bbc15481d503ae168c13c80cf0c8a12bc19985bd00ea0fd41f084ff08c501460fc858e807f023c00e884b0f7e0ba40048023110a25ba014c08f003a1efc174800900ce1fd4394852b107a03dc02884c304fa12244b5861f0c46189443886210902121443188e50b8217bc31c86ed0d4a021c42a8163041a0cec01f84ff077200a2028c08f003a1efc004883d01ee0144425408f854a019c034c2a10f19019e033800903ca0434180801d0571019e1728005054a0024131810d07ca1cac0338069011e1dbc16e846d0dba05a40c3830d03c218e431e8899062a25ec2b485130182202c4a486e5124103061a484d8811f0a94172806700d20014004896f011618e440588990692109449d856a80d3130c3fa872b0e520014247828f0012098c08683e5107a0f7c034876f08da1b740b48187061a08ac31c863b0c7a19dc44c831512f615ac2b484850a2a023c43187f50e52131c495811113d217d40c2408f8d4a046402d8055007d01a6004826302ee25bc16380cd02ba18e431d863d01ea22642f48863062a15ac2b48175090205cc1ee83f507160502033c2e5000a0a940048263021a0f9442580230c621bcc16386430ede0c34236808e801300740b78069060205ac17d800905ca0074002874f0e561dbc13e818d08da030431c88710b12226415485690392144c16e80dd0296051409282bd05820b140fd87a7031223ec033895f0262087c1248092818314ac42a882901ba2202034c16b003a1efa033c0d500d1017613e80c105510026004801d02dd0026163801d02d61efc13e88230fea1ca4172826302420c1c31c863b0c7e21c42c4889911a60aa424482bb057a15a40e58031016e13d4095805d01a204ec09b899f0b260024309860f077e08142dc850303d2019a02ec2e5058e098c1838639113215a400e816b0f7e09f42c482bb09ea0af44388489016e) (ReplayFast.packedGroup 6 0xa627184e113e62102012c2b3054a006401d82c300420b6c16e82e5004a0234339812b0f3e1edc31c80291072138400d4025804a1e1a01dc03b003215cc4df846708760b0c010810d05660a9405882db00460b9401f88490f161ef43b687a502ee1b3a01fc03f0f461e243b589f100d500fe4d288d50c6100ee00c843b05860084086802305b615cc00e879d05c220c412f871680470acc0544019803200ec028805705421efc0f28023108a202c41187290fea008402987a7038600fc43f876e807f09f41748183058e1c6c31c863d0c8221c42c488990c561a7424482a9057615ac2b4845701de068411884f5007e0cb42f381af0786117c021804b06b9014e00c803b00ae0a843df82e900f6079401188451016208c39487f500420b1406086390c7a18fc44c862b0b8e15ac2778479007d00ee02b83e50032202c010878d00b60144011884503060434180805d0f4e0b9401d876f07fa039404083ff051a155c01981b100a60ae40a589750106065c12589828077008400c807b0046014442281830f1a202c02d82e50806208c3fa82c70e36278431c863d10e2226418a897b1292032c06180c5051a06c40f98975045a0984341828b0075017616280aa80af006401180051065014600c82dd0ede0b6c3d389ff058600844058023108a060c41187290fea104c02b86390c7a18fc320878d0c56171c34e845709de0a843df803f913215a42b5887100a20aa424482eb098a14740ea80ef010d008e0108019004601944278009106601ec20e88b30ede119c1fc872b013627e4019839705ca25bc31c88990bbe212c01f87a70382089c11481ad047e134c0fc84ea807f006403d802300ca213c0048833083a22cc3b782e5004225bc31c880b04be017401f405780b60212011c01905ba1dbc16d87a713fe0b0c03d8021021a0c044b786391132008c233841d13f20fe41c78323072e015c427857708ca23cc25180af08ee288c2a0405780320b743b789ff004225bc31c82db0f4e01ec035803f8f1a0a8420c87be804700844b7863d062a18ec43186391132162400c817700f6100c40588230e521fd44198329019a022c04f811b07e6015c2a583e305760af402f8031007e07f4011408d85ca271a03dc07b003220f4046884508f6008415087bf011f0ba44ea80fd139d023603d80191016008441e88230e521fd4172808d08ce023c2bb806511ee0b0c16e87a70ede05dc15087bf04fa03dc2d98585049e097431086250c5a176c15d82bd023204540ff8127016a266a047c08d05ca01ec00c883d0042213c04782a10f7e09f42c288710c7225bc42a876f038621fa047c019107a01ec01082db05ba1e9c3b7825f017e0a843df408d85ca00644058021107a20cc004884f00ca0b743b780cd12a619d4321896e80f7008400c807b108a0434224808d07ca20f44b1876f07fa03941fd407b8032023440580210f1a119c172807b0aee0194161805b11ee0b743d3876f02ee038203dc2e500320234405878d0042016c1a5883d109e13ac131807b1096023c32f830d016e1e9a047c6390c7a22644bd856909aa07d2046c0190f1a202c39487f5004220cc0048005109e019416182db01fe1e9a043c5e7065a0d5a00cc2b3003100f6417883102021ed200cc03d00420b9400c8087021a00743c18421011a1c8c1a682a50211023621088fd0ea60b1c3be878703061e2c1e0896f0b5a18f432084770c561a742088973067e114c4f88356810f109c2b9809900fb00743c1403d80fa00f400c808708421c8c068408780fa00f417280210222016c2b8801d101e1f844168183010a1e7447b84530b8a11cc3b287f10c7218f43208871062a1a7406583d90d061c9a042c2c501c101f600c803d084e1c8c2b8802101320a9400e8103100220bc3da879d00b6095c4b3403d80420064172808700fa108447e803d100a1d7c3f88639054a10643d8403d884223f4366805b007a210c3b682c70fe2278431e80eb0816023201ec42111fa00f4047833f12f900f6131805b0d9a0c3431e897b03ea00f43f48769058e021415287b880fb01f406c805b0012098c38a87e1105a221c0c183c1027218fc4ba8437075a0c9c25b85c708fe11e40cc83dc810f00641728021084e15cc152808701330cf44fc846707f20a244584087803a15cc03e87b510621c543f0808505860b1407a879c810b09f4090826300b6247c31c863d0c7e0174438858912f6171c24482bb057a229c0ce80ed01f101f640080091011009641b87690f421ee412b80be80330b9401080d500321df4401807d10120094402895903cd00962b88467004a23dc460407d84c600944028071848e1b6a012c2a501621ec405f875e8033035400c80250ae201c43c28787030611ec36d89ed0de6114c32188f701321dca038c05b00fa15c4295813508e20b742b282a50a1201c436080670d1d01f602d86cd054a01f404382c712c6278407b87b880fb15c43b382c7026e23dc237868e804b006401287850f161e1c23d86db030601f2012c01901aa016c012813505ba0a9404281b1026225d40fb81830bfe20dc3dc887104fa1612098c25704c6286c0af89591075021607288fe80ff15441fd402580b61b3409d8975061a01fc31c863d0c82226418a897b0d3a10ac08d82a503ea009404281310cb61fcc07b83c50b6a)))) (q (q (ReplayFast.packedGroup 6 0xec3e3800b00d21f42005c2a505661ddc15a873900761f1c02d87ab00161f5402380570fa600fc0e983410aa61f3c02f81b1007201943ac827d019a18a44dd405f895e0ca42f8892280af1f5415282b50e7200ec3e384db131a1f3c02f80cd00cd00ee3ea87ab0aea138c0318429086a10ec3e787cd0fa200ec34082ff00ae019a034c2b50e7215d4034403b80761eaa032c2d9051900fe0318575054a1eac15a873900ca1f1c1a087cf084e1f4401f87cd00d31b14033c7590e7a17ca032c57509861f541bc889707a2272a031c5750aa9008e34c8890801715d43ea800b0f8e138c2aa800b0f8e10a43e784410e7215d415287ab086a1f3421d87d10186008c335867700771b5423d87d880470f7c32b88a308a61cf401d400b854a030c00587cf00be1f3402982b50e721eac2ba87d506821f4c38f83f7051200ea005c2b50e72008c3e883510aea1f54159877700ba1f34362870b0015017603a84210e3e0d32005c7d90aea1f54159877708060ad439c87ab00461f4400580c30d8a1d6406b869100ba253c229803a80bb066c194805b0f921f0c33586750ce2017444c82ff0b821f4c4a4811311d20d741ac84db092a0cfc3f384d105ee288a02ec1d3095e19ac33a867110ee0bfc30488670192044c08b81f50b920b22011c2b50faa011c01187cf084e0a944ed402380461f3406182a500bd008e15287d50862011c1a885750f5601d43e7805d09ca26da005c00b0fa2039c3e682a50faa0ad401187c7008e030c02f87cf084e276a02fc2b50e721eac19483df01ee262c02d805385661dda005c0c3056a039c07187390f9a1d6422e82a50f56014c00587ce80a70ad439c87d500a60acc3e386c50eed01763bb87390afa02a438f87c706821f4a02cc26504a622da02bc0cd135d014616d81c10f9608a2021c005003e20d201fc43908421ce41a087ce807b1f2c2b2403b912e159200cc25b003100e63c9802f83721dda014c159021500962cb89dc8013116c22a83ed0011002e00589ae804324a44cc85a4803f0014096401d89d2067a00cc1b903e1002e44188a28013047c25e4005800a0f9400180190602002c3b783fd001200743d380810b02155c198833500f20e8200ec00300161dbc0048845000a006401082c5011a20f420f88fc801700240018845000a006400587810955002e00280030032107c4b1883c8013000c0028019085e1d0a002c00310660024427800b000a00743b782dd00c9007600187bf004205dc0018009109e006400283d50aee0ba403282c305b61e9c13e801d00520e3401783050c7222642b785130a7a139c26e878d0d9e212a00ec425117603dc41e400b800620cc004884f004a000c41980050042006400188330012213c00e82e507aa04d40868301003e20f400586610aee12b44798089015e0e34294854080530f542bb8028805f092c12b854509ce1e32014c4770071007e0018009109e019416182db05ba1e9c3b78069004203340bb83df0006208c39487f504ae0c1431c863b0c7a218c495831507e60e1c228809f0ff2016407889950d0e047c0fe84fd0a3e13da00ec00310660024427801d0586007a00ec0031066002442782e5003a00963b782dd003f0194002401d800600640108177019a0c2431c863b0c7a0c5408d8115000a218c44c80cd10461ca43fa8425107a15a41ef88a311b203c41c3845906661a1c495851f132a0154034400b8692041426e81df06c20da43598337005d000e15980190086007421a800300a60a944be834900161e1c3ba87890f160ba447e83c30ea5002e0108043003a006421a800300a60a944be834900160cfc172801f04c6221c31c88711132182c2b584f10f75007e3de803b1091002e01e88428007006400e84350086000c01082a5007e009439182e500160144014801f107500a623d80f70051007e131801f08f60ec200fc263110e18fc2e3863d12f618e4074889910e2190438c87e504c6060c18088a7003e025402a82e3033202144ba806309f21e7c0d88227045208e413d405180421edc3de826300e1002e0108019003a10d41528043007e00941728723106e286c3dc800b061a23f4366400b81ee18e44388a0900160a6a01fc7870f0a1dd423d808e804b007400c803f0032007421a88fd00420a9402186cd00a20b9402b80251076212407b89d50a8500961318101110e206c41c87ed0e42009202bc7b70f7a1eec23d811c80a320dc38e87e9102e05344218a1b0f720094186403d908204043dc401d854a010c00c805100a610a4010807d003a00f441687b512020ba413188870c7221c444c842280a715c44e4405180420494021c019008610ec233804b8f360fe419a837a8087006421d857305c20074010810d015201f406c882f02021c9a01dc6b10b4a11dc35b81a9082900a64ea829b00ce07ac1d840258c7218f431f887111322824074897b0b8e161428a88a704fe15ac140858b090212142cc865d09fe064a001c019004a000c274855b033d000e00c8025085200ec161802105ca00a415286730c7221c444c800312fa0d242b5856908ee105407584890f7614643de803f8ae22792001c2a5060200ec010810d05ba0274012801900fa000c2b089c903c600f600e803c80530c0401d8021021a0b7404e8019004a0b0c3c38029033e158414489f70db9) (q (ReplayFast.packedGroup 6 0x1e34010800880b30394016404f856a000e15282af000600ea026c0df0059012e0a1802c8093019c0554043825a040a01ec0c1005900ee0ae8852806b006403c813a805b1dbc3b8800510e900a60b386c8803f00a4058801f00421f5c08e8330805304f4013c03b004314ac157800b000a15c40ab4013837212bc0e980ad05e209f430f862300de28542e1831b03fe069a004c06b0f150006157803d001204dc025801301620004014875902f2117400582b50186055c45480230f8e1f3c00e808b054a000c4a080208027012c15282b5055e00842a8854f05660004061803d00861f640ad8777026e002c01480130eb211740bc824d02c21f1c3e780270d2202ec04484170dbe14640e9833f0d6a1332013c035005a0d9c1b5833f010a0ed4432899d00b9008e01188a280431eac00f87b480030abc00080098096010a000c04b007a002c09b87c30e0e1f3409e815505661ddc03f82a5036205143d58691000219ac33a867110e221dc44c82ff0c12219c09f87d901e6024401380210982229c27f852f00b100060258145007a04dc059800b0f9a1eac0d887070f861f6400486a30d5a21c443b889900ca03cc17f860901220084000804f019e013409985dd022e01a419d402181661c1c3e1800b0226044407580f700b61f3c01087c6804f02cc38387c306520ccc3e3811301d603dc3e7802188520222004c00b0f9a06c438387c3027e028c04d86990dda0024194832f0216072c3fe827f004e00840158455093100863e387cd0e0e1f0c32380fd141e03fc3e783430c4610a4010860500fa02140f9804911bd009e13f81cb078e0604013849f0bfe0f9c36b410b8b0e042c2c6878f030203f2004c13f0982234425e84ff001212cc09540a38666033c468409b801618844bd831503621f343e1811100aa026203fc13d0519012e157815f027a058c0518551013600f40af82af026e04f40b180a300fe1d640bc854f054a1eac15f82b50566000c0a780c30016012c3e389410036174c4a44163855e057c3ff416182f222444c789ae82bf00140aec61902ad01fe072807e818b03dc43e403d807a00140628042807b0abc05f87d9027a00f4051415b80861f32097c39707360fe208ec12f0239047e106811e82b30834437415591f204720a9c20d103d01b6036811c82a3251c08e414f91f604720a6c20d0a2105160e2811c82870b4c08e413190c623941f885470da1044e503811280d701ac427405982620162097c50f05aa15e4137812f05ad01e60e48078827b0b6c08e413b84b62702080c74f055e040439c413987be03dc3f7858481cf039c19841258372096c1e08124826f0ad439c40d981ce036448e4113820a0a6c09b829880d30a4c013811300d1032629b80c8826f264407e413585aa0472096c12d093d04c623c8566825b113424e412b87de0f8c1f0810a809710d4025412781ea25643e741258a0226ca079c17105f203ca065c0850b350276065809c81e703cc0a8847f02a900de1ff86d9006e0a3208fc565074a0fe207ac41f010a0224208816501e9047608e82af0f4d04763d480050f25046e155878c822b1f5c0028852818b031421f411383760962013c055004d044647481f703e6094c13281cb00d2279c082404d84ca01340fb40b1906620d400286fe807b039c01e40038572000c3bb405981620162004c0b10011042e058885c821302c4319410781622032082c0b1133d040e05884fa81ff02c445f40fd8162204a015c0b10055038e058865081bb02c42dd40d7816209e2057c0b10b3102760588490813302c4341409381620b32034c0b10b45018605e80fe80a30a7c3df403d800a0de2014c0fd003e040c06b80e30d2203741f281610eee035c07186910382037416c83e5028600f4295800b05721f2c0288227013a02640d68107005100f651281430452024c113402985b206b410380690b1e11cc01e80610052027414e40938f8202bc0494103803e0acc3eb4101800a1d42049c207012503f600f8792816303f405887c881ff039c2b240fd855e208a07cc48f088d03d6247848a815712a405540f1895a02aa076c41d015503a621280aa81cf11ac05540e1879e02aa06cc46d0155035621980aa81a315fc05540c5886202aa060c191015502fe2b980aa817b15ec05540a1815610bc05040b7810a01d205ac43b015502c6002882680370bc400d40798a2601e2055c0ab0fa2001442340ab855e2112054c9b512c100e601c83fe81430294025406b856e1f540028850807301ac01c409b80d6026a04fc06b063d0276035815a813301ac135409380d6024a04ac23b0089015e3ef84168037006c02b408f937e015a046c7c500ad022e0f18056811323c402b4087899e015a042c34900ad020e29280568103137c02b407d89c2015a03dc4dd00ad01e626c805680eb135c02b407189a2015a035c72b0e5e0014157870880d3005c1054067817a157a02fc3c704ca14ea02bc05f00ae1f4a032c2f701d1018e07b840880bf0abc425405d88ba160a011c66f0045015e002884c808f060402a849f014207da01fc00b0fad00ee3c0849280730ce419a881c804f09940fa400b8aea1f541598777056a0a9439c87ab00761f1c02d800b0f9a01743e783410fb21f4c01387d101ee122431285db00ce05e408c400b856a1ce41598777054a) (ReplayFast.packedGroup 6 0x34003883301560024056400d800e0004006800380de0a7c001400d80de000c003800d002a213a006c00d0042006400b87bf0d8a202c01d8179019a1174011883d0e521fd413e89410242004c2e98029036a0272006c06f00060a7c003806f000604d4006884f0af2014a006c7bf0042043400383e500de000c09a87290fea005c00684530dba0c4c036400d803200ec00e81bb036a003437986eb0de21bbc31388630d3a171c04c805f078e0604021400d803a06d40dd803b04fa04841788019000e239c2c6802b10e21624244800d01de06ba015c1b50376006401d866b0d9201cc081858700be041a00ec03b00320bc400e827d02422504003802910e2162444c82a90912241c473858d039603bc03b809300aa0604132849f017207da014c03b00320bc400e827d024217fc33586950d46011c03980a301ae0414015847901f50086003801e803301bc0018007000204d405e80e700d9003624482f100620062005c7bf10c20542002c0050005002605d85c4800f00340108007101600ec0028003001214ac014802d017a02941688565023e002c01b80d5107a030c3a7805b018a0142016c03b000a000c0038009005206e4280825b055a0112010c833002e002412d8007101600ec0dc80050006140415680a90e9d005e01d80050082000a003c007001b00ec00282af0005001e01d800500060144006803b000e028400b874f12b2008200bc03b000a0ab4001400d8076002400280030052096c280851901920142003c03b000a000c00382d1005220cc00681e5053e1efc01687f506a20bc413e82ad0e9e033400b883d01d202144ed805702b20a32016c993001100a601d80050236000a010c0f51079005e1ef803b0b0a25ac09c8a130c3e12041a284b110c6191c1c380e2801b00ec0028003001a008405a80d1007a002429580d9002e0124078402180760014001800d007a030405e8017066203841cf802c801b00ec0028003055e003402c83e507fa00e2006c03b000a000c157800780760014001883300820ab43a78007053e00a2003c00904b61ca43fa803b0a02001c41e847b07be251403180f705ee0be434086790cfa0c4406e80af0c12171c00680c7036500361ef825b0a021a3403c8130800f00ec0048007010a00342ff86c90069003601d8009000e004a004c00900de018402e800c8027226443888bd01961222004c0090076001401f800d855e213a004c021009e0224045803b000a00fc1688579001a009c02980090066004c14f802e80270034009803a8013001401f82ab0011014e059802101b5013e01d8005055a00fa024c0e10299009e4278027106501061558040804b03ac0878024808b1d3c4de880a8083013c3c64033895e14fc19486750ce217ac43388ef09720854109807e805f1efc01087bc805b03640348049005900a615787be803f0004035874e8007000c3eb401d82e2052200bc0d9003900562bc801e801703b40054011875e00e2007c03300d1003601d82d1005201ec2bc800f0022003400b801507a2142440a80670aca014c041839506ca0104153804500e9005e0078011005201ec2bc801507a21424017853c801f003c014857900f6005c1e8850900ce027c029853d005e0d841b28123008100be289802700520174010833f010a01f2008c027005215e403d805d004200bc032807100220f44284853d0a2601d419f807d853e20cc41e87bf08f6101c17880d280e301c41e8801080e301ec02e857900420044284833700a6151429e8095010e0a9c07c836080cb00a42bc807b00220f44284853d00a6020c05b829f008900be01086b2804f15e40134029805215e4168802680530084198857901620b44010805d0a5614244c08029005e014c3c682ad0d8a0222029c08104e500be295809a8053030405d8564803b03042b2401985820bf42b5400b825e265a001c2b50006006400e80bf026e0004092800a8033007405f8137007600640ad87c700520a9409387aa8053007405f80010076002c010802900a6140403280a68053002c28c801902b610d400087cf05661ddc014813a803b000415a803b0032056c005802100e21f1c04782a50f5601f43e7801d000600bc03280910c3a249203ec01902b60a943d5808f095e04dc07b801902b60a943d5808f056a00ec005827d1362000a038c137000200640ad800b00420acc3bb80710f9e108409280a5023e0a244fb4071826e0acc3bb805b00020084032803b054a1c143d585ff01ee04a200cc2a5056604dc0728001001600843bb8065005e140405487c700fa02340728001001601d403881c90a260064435813a811b002c09b80010042019428080a90f8e1eac07280f301be04ec33e8513011903ce3d586c90da619dc30480df0c5d039601d82a500161eac15989410eed037e19f8085038e1f3a046c60512421c3c046402d828e00b2067c18b00590306167802c817711cc016409f8aca0e5400a8011002e027a03fc45d00fd02ce0108492815b106c0ad40038566000a055c06f140501ae000806a8137202c010880881171ca4010872481131d3c010874c80ff03340bc814080f3125c084853909da14ea037c005007501ae156811480d3052c016406787ae09d2030c7d500bb00ec010805d00420e3419882d100c1019612b81530fa9017600287d68013))) (q (ReplayFast.packedGroup 2 0x5e407a880b00b6002c2e9864d0d2a252c08c897f067e0092005c007000200ec002801502360794275801a801300ec002829f000e00241d7800b00760064008895900120ebc003804b00020164036883d07fe0c4c2eb800e8023004c08083af000e012c067804d00d2025c02680108027003415687448013) (q (ReplayFast.packedGroup 1 0x340038001023604d43df80091282009a004c00700021efc00f803b003200244ac883c801300ec00c8005000e04d4000800d004e1efc00f811b0012) (ReplayFast.packedGroup 0 0x60034058803b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295253 : (runProg 6 (evenMask 217) (s2295253,get4 s2295253 0) p2295253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h64 h90 h92 h125 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2295253 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4105,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u29 Z1032 29),(R Z2169 u122 122),Z3509⟩,⟨(R u7 Z305 7),(R u57 Z1251 57),Z2394,Z3724⟩,⟨Z523,Z1606,(R u50 Z2766 50),Z3902⟩,⟨Z776,(R u37 Z1907 37),(R Z3315 u127 127),Z3989⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4125,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1123,Z2252,Z3575⟩,⟨(R u7 Z344 7),(R u92 (R u90 Z1422 90) 92),Z2463,Z3764⟩,⟨(R u92 Z591 92),(R u101 (R u65 Z1698 65) 101),Z2824,Z3929⟩,⟨(R u1 Z823 1),Z1957,Z3338,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2269,Z3618⟩,⟨(R (R Z436 u89 89) u105 105),(R (R u29 Z1473 29) u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3822⟩,⟨Z678,Z1773,Z2909,Z3949⟩,⟨(R u90 Z895 90),Z2028,Z3395,(R Z4049 u127 127)⟩⟩,⟨⟨Z188,Z1199,Z2347,Z3670⟩,⟨(R u90 Z482 90),Z1553,Z2681,Z3866⟩,⟨(R u71 Z745 71),Z1865,(R u126 Z3200 126),Z3969⟩,⟨Z961,(R u57 Z2070 57),Z3445,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2193 u44 44) u59 59),Z3515⟩,⟨(R u71 Z321 71),(R u92 (R u90 Z1326 90) 92),Z2408,Z3752⟩,⟨Z540,(R (R Z1629 u28 28) u64 64),(R u126 Z2793 126),Z3910⟩,⟨Z795,(R u37 Z1911 37),Z3321,Z3994⟩⟩,⟨⟨⟨Z61,(R Z4131 u127 127),Z61,Z61⟩,Z1128,Z2257,Z3589⟩,⟨(R u71 Z365 71),(R u92 Z1427 92),Z2485,Z3780⟩,⟨(R u29 Z605 29),(R u50 Z1726 50),(R (R Z2858 u117 117) u127 127),(R Z3933 u60 60)⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1973 7) 37),Z3353,(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,Z1177,Z2274,Z3645⟩,⟨Z447,(R u29 Z1508 29),(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨Z703,Z1799,(R u57 Z2927 57),Z3953⟩,⟨Z917,Z2033,Z3417,Z4068⟩⟩,⟨⟨Z263,Z1205,Z2368,Z3696⟩,⟨Z488,Z1560,Z2693,Z3881⟩,⟨Z758,Z1869,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3973⟩,⟨Z973,Z2124,Z3452,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1087,(R (R Z2217 u105 105) u123 123),Z3525⟩,⟨(R u71 Z332 71),Z1355,Z2437,Z3756⟩,⟨Z548,(R u92 Z1650 92),(R (R Z2802 u114 114) u117 117),Z3918⟩,⟨Z800,(R u101 Z1933 101),Z3325,Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1141 7),Z2261,Z3599⟩,⟨(R u71 Z369 71),(R u92 (R u90 Z1434 90) 92),(R u57 (R u50 Z2493 50) 57),Z3787⟩,⟨Z626,Z1730,Z2869,Z3939⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z3382,Z4038⟩⟩,⟨⟨⟨Z156,(R Z4164 u127 127),Z156,Z156⟩,Z1187,(R Z2299 u61 61),Z3654⟩,⟨Z458,(R u126 (R u90 Z1539 90) 126),(R (R Z2641 u113 113) u123 123),Z3830⟩,⟨(R u7 Z720 7),Z1818,(R u92 Z3097 92),(R Z3959 u127 127)⟩,⟨Z924,Z2049,Z3430,Z4072⟩⟩,⟨⟨(R Z269 u5 5),Z1224,(R u126 Z2374 126),Z3712⟩,⟨Z497,(R u29 Z1566 29),(R u37 Z2710 37),Z3885⟩,⟨Z765,(R u37 Z1883 37),(R u126 Z3301 126),(R Z3979 u127 127)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3495,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1098,(R Z2221 u123 123),Z3545⟩,⟨(R u7 Z338 7),(R (R Z1365 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2811,Z3923⟩,⟨Z810,(R u101 Z1938 101),Z3332,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),Z2265,Z3614⟩,⟨Z410,(R u92 Z1445 92),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3803⟩,⟨Z656,Z1753,(R (R Z2884 u52 52) u64 64),Z3945⟩,⟨(R u50 Z877 50),Z2023,Z3388,Z4043⟩⟩,⟨⟨Z160,Z1194,Z2336,Z3661⟩,⟨(R u90 Z476 90),(R u90 Z1543 90),(R (R Z2646 u113 113) u123 123),Z3837⟩,⟨(R u71 Z736 71),(R (R Z1842 u44 44) u52 52),(R u126 (R u125 Z3187 125) 126),Z3965⟩,⟨Z940,Z2059,Z3436,(R Z4078 u127 127)⟩⟩,⟨⟨Z293,Z1231,Z2385,Z3718⟩,⟨Z509,Z1572,Z2753,Z3897⟩,⟨Z771,(R u101 Z1890 101),(R u126 Z3305 126),Z3985⟩,⟨(R u92 Z1014 92),(R (R Z2164 u105 105) u122 122),Z3503,(R Z4101 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4106,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u29 Z1041 29),Z2170,Z3510⟩,⟨(R u7 Z306 7),(R u57 (R u29 Z1253 29) 57),Z2398,Z3733⟩,⟨Z531,Z1609,Z2769,Z3905⟩,⟨Z777,(R u37 Z1908 37),Z3317,Z3990⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4126 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1124,Z2253,Z3577⟩,⟨Z360,(R u92 (R u90 Z1423 90) 92),Z2482,Z3775⟩,⟨(R u92 Z592 92),Z1712,Z2829,Z3930⟩,⟨(R u1 Z827 1),Z1958,Z3339,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4149,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2270,Z3619⟩,⟨Z440,Z1500,Z2594,Z3823⟩,⟨Z689,Z1787,Z2910,Z3950⟩,⟨(R u90 Z901 90),Z2029,Z3397,Z4065⟩⟩,⟨⟨Z247,Z1200,(R Z2353 u62 62),Z3674⟩,⟨(R u90 Z483 90),(R u29 Z1554 29),Z2690,Z3868⟩,⟨(R u71 Z746 71),Z1866,(R u126 Z3204 126),Z3970⟩,⟨Z964,(R u57 Z2074 57),Z3446,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4111 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2194 u44 44) u59 59),Z3519⟩,⟨(R u71 Z322 71),(R u92 (R u90 Z1328 90) 92),(R (R Z2432 u109 109) u127 127),Z3753⟩,⟨Z541,(R Z1630 u64 64),(R u126 Z2794 126),Z3914⟩,⟨Z796,(R u37 Z1912 37),Z3322,Z3995⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4132,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2258,Z3591⟩,⟨(R u71 Z366 71),(R u92 (R u90 Z1431 90) 92),Z2486,Z3782⟩,⟨(R u29 Z609 29),Z1727,Z2859,(R Z3934 u60 60)⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1974 7) 37),Z3359,Z4035⟩⟩,⟨⟨⟨Z152,(R Z4159 u60 60),Z152,Z152⟩,Z1182,Z2275,Z3651⟩,⟨Z451,Z1514,(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨Z704,Z1813,(R u57 Z2928 57),Z3955⟩,⟨Z919,Z2034,Z3424,Z4069⟩⟩,⟨⟨Z264,Z1212,(R u126 Z2369 126),Z3707⟩,⟨Z493,Z1562,(R Z2699 u114 114),Z3882⟩,⟨Z759,Z1870,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3975⟩,⟨Z976,Z2126,Z3458,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1094,(R Z2218 u105 105),Z3528⟩,⟨(R u71 (R Z333 u69 69) 71),Z1358,Z2439,Z3757⟩,⟨Z551,(R u92 Z1651 92),Z2806,Z3920⟩,⟨Z805,(R u101 Z1934 101),Z3327,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4137 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1145 7),Z2262,Z3601⟩,⟨Z387,(R u92 (R u90 Z1435 90) 92),(R u57 (R u50 Z2497 50) 57),Z3789⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u50 Z1732 50),Z2875,Z3940⟩,⟨Z865,(R u101 (R u71 Z2000 71) 101),Z3384,Z4040⟩⟩,⟨⟨⟨Z157,(R (R Z4166 u60 60) u127 127),Z157,Z157⟩,Z1189,Z2329,Z3656⟩,⟨(R Z461 u26 26),Z1540,(R (R Z2642 u113 113) u123 123),Z3832⟩,⟨(R u7 Z723 7),Z1819,(R u92 Z3098 92),Z3960⟩,⟨Z926,Z2051,Z3432,Z4074⟩⟩,⟨⟨Z287,Z1226,(R u126 Z2375 126),Z3713⟩,⟨Z499,(R u29 Z1568 29),(R u37 Z2712 37),Z3886⟩,⟨Z768,(R u37 Z1885 37),(R u126 Z3302 126),Z3980⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3498,Z4096⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,Z1101,(R (R Z2222 u105 105) u123 123),Z3550⟩,⟨(R u7 Z339 7),(R (R Z1366 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3761⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2815,Z3924⟩,⟨Z811,(R u101 Z1939 101),Z3333,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4143,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),Z2266,Z3615⟩,⟨(R u65 Z415 65),(R (R u29 Z1469 29) u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3817⟩,⟨Z657,(R Z1761 u114 114),(R (R Z2885 u52 52) u64 64),Z3946⟩,⟨(R u50 Z880 50),Z2025,Z3390,Z4045⟩⟩,⟨⟨Z161,Z1195,Z2340,Z3663⟩,⟨Z477,(R u126 (R u90 Z1544 90) 126),Z2678,Z3841⟩,⟨(R u71 Z739 71),(R (R Z1843 u44 44) u52 52),(R u126 (R u125 Z3188 125) 126),Z3966⟩,⟨Z943,Z2060,Z3437,Z4079⟩⟩,⟨⟨(R Z296 u69 69),Z1233,Z2388,Z3719⟩,⟨Z512,(R (R Z1601 u93 93) u127 127),(R u50 Z2754 50),Z3898⟩,⟨Z772,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z3306 126),Z3986⟩,⟨Z1023,(R (R Z2166 u105 105) u122 122),Z3505,(R Z4102 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4107,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1046 u5 5),Z2188,Z3512⟩,⟨(R u7 (R Z317 u5 5) 7),(R u57 (R u29 Z1254 29) 57),Z2401,Z3743⟩,⟨Z535,(R Z1627 u28 28),(R u50 Z2772 50),Z3906⟩,⟨Z778,(R u37 Z1909 37),Z3318,Z3991⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4127 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1126,Z2254,Z3578⟩,⟨(R u71 Z362 71),(R u92 (R u90 Z1424 90) 92),Z2483,Z3776⟩,⟨Z599,Z1723,Z2839,Z3931⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1962 7) 37),Z3341,Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2271,Z3620⟩,⟨Z441,(R u29 Z1502 29),Z2613,Z3824⟩,⟨Z701,Z1788,Z2911,Z3951⟩,⟨(R u90 Z907 90),Z2030,Z3401,Z4066⟩⟩,⟨⟨Z259,Z1201,Z2366,Z3689⟩,⟨(R u90 Z485 90),(R u29 Z1557 29),Z2691,Z3875⟩,⟨(R u71 Z749 71),Z1867,(R u126 (R Z3210 u122 122) 126),Z3971⟩,⟨Z970,Z2117,Z3449,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4113 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2203,Z3521⟩,⟨(R u71 Z330 71),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z2434 u109 109) u127 127),Z3754⟩,⟨Z546,(R (R Z1631 u28 28) u64 64),Z2795,Z3915⟩,⟨Z797,Z1931,Z3323,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1135 7),Z2259,Z3593⟩,⟨(R u71 Z367 71),(R u92 (R u90 Z1432 90) 92),Z2487,Z3783⟩,⟨(R u29 Z618 29),(R u50 Z1728 50),Z2862,(R Z3937 u127 127)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),Z3372,Z4036⟩⟩,⟨⟨⟨Z153,(R Z4161 u127 127),Z153,Z153⟩,Z1183,(R u37 Z2278 37),Z3652⟩,⟨Z453,(R (R Z1526 u26 26) u62 62),(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨(R u7 Z707 7),Z1814,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3956⟩,⟨Z921,Z2035,Z3425,Z4070⟩⟩,⟨⟨Z266,Z1221,(R u126 Z2371 126),Z3708⟩,⟨Z494,(R u29 Z1564 29),(R u37 Z2703 37),Z3883⟩,⟨Z761,(R u37 Z1874 37),(R (R Z3235 u61 61) u64 64),Z3976⟩,⟨Z982,Z2135,Z3467,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1095,(R (R Z2219 u105 105) u123 123),Z3534⟩,⟨Z334,(R (R Z1363 u28 28) u59 59),Z2444,Z3758⟩,⟨(R (R Z569 u28 28) u44 44),Z1656,Z2808,Z3921⟩,⟨Z807,(R u101 Z1936 101),Z3328,Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4139 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),Z2263,Z3602⟩,⟨(R u1 Z392 1),(R u92 (R u90 Z1436 90) 92),(R u57 Z2506 57),Z3791⟩,⟨Z652,Z1749,(R (R Z2880 u52 52) u64 64),Z3941⟩,⟨(R u50 Z868 50),Z2011,Z3385,Z4041⟩⟩,⟨⟨Z158,Z1191,Z2330,Z3658⟩,⟨Z467,(R u126 Z1541 126),(R Z2643 u113 113),Z3833⟩,⟨Z728,Z1831,(R (R Z3099 u122 122) u123 123),Z3961⟩,⟨Z932,Z2054,Z3433,Z4075⟩⟩,⟨⟨Z290,Z1228,(R Z2377 u109 109),Z3715⟩,⟨Z500,(R u29 Z1569 29),(R u37 Z2716 37),Z3895⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),(R u126 Z3303 126),Z3982⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3500,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1102,Z2250,Z3572⟩,⟨(R u7 Z340 7),(R (R Z1393 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u92 Z588 92),(R u37 (R u1 Z1678 1) 37),Z2817,Z3925⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),Z3335,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4144 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),Z2267,Z3616⟩,⟨(R u65 Z418 65),(R (R u29 Z1470 29) u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3820⟩,⟨Z670,(R Z1763 u114 114),Z2906,Z3947⟩,⟨(R u50 Z883 50),Z2026,Z3392,Z4046⟩⟩,⟨⟨Z163,Z1196,Z2342,Z3665⟩,⟨(R u90 Z478 90),(R u126 (R u90 Z1545 90) 126),Z2679,Z3854⟩,⟨(R u71 Z740 71),(R (R Z1844 u44 44) u52 52),(R u126 (R u125 Z3193 125) 126),Z3967⟩,⟨Z947,Z2061,Z3439,Z4080⟩⟩,⟨⟨(R u7 Z303 7),(R u57 (R u29 Z1248 29) 57),Z2389,Z3721⟩,⟨Z515,(R (R Z1602 u93 93) u127 127),(R u50 Z2760 50),Z3899⟩,⟨Z774,Z1905,Z3307,Z3987⟩,⟨(R u29 Z1025 29),(R (R Z2167 u105 105) u122 122),Z3506,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4109,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1050,(R (R Z2191 u44 44) u59 59),Z3514⟩,⟨(R u71 Z320 71),(R u92 (R u90 Z1325 90) 92),Z2404,Z3746⟩,⟨Z538,(R (R Z1628 u28 28) u64 64),(R Z2777 u62 62),Z3909⟩,⟨Z788,(R u37 Z1910 37),Z3319,Z3992⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1127,Z2255,Z3579⟩,⟨(R u71 Z363 71),(R u92 Z1426 92),Z2484,Z3778⟩,⟨(R u29 Z602 29),(R u50 Z1724 50),(R (R Z2856 u117 117) u127 127),Z3932⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),Z3351,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4152 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2272,Z3644⟩,⟨Z444,(R u29 Z1503 29),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨Z702,Z1791,(R u57 Z2926 57),Z3952⟩,⟨(R Z913 u114 114),Z2031,Z3408,Z4067⟩⟩,⟨⟨Z261,Z1202,(R u126 Z2367 126),Z3690⟩,⟨(R u90 Z486 90),Z1559,Z2692,Z3880⟩,⟨(R u71 Z751 71),Z1868,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3972⟩,⟨Z971,Z2122,Z3451,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1083,Z2214,Z3524⟩,⟨(R u71 Z331 71),Z1341,Z2435,Z3755⟩,⟨Z547,(R (R Z1632 u28 28) u64 64),(R u126 Z2799 126),Z3916⟩,⟨Z799,(R u101 Z1932 101),Z3324,(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),Z2260,Z3596⟩,⟨(R u71 Z368 71),(R u92 (R u90 Z1433 90) 92),(R u57 (R u50 Z2490 50) 57),Z3784⟩,⟨(R Z621 u5 5),(R u50 Z1729 50),Z2863,(R Z3938 u127 127)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1997 71) 101),Z3373,Z4037⟩⟩,⟨⟨⟨Z155,(R Z4162 u60 60),Z155,Z155⟩,Z1184,(R u37 Z2291 37),Z3653⟩,⟨Z455,(R u90 Z1538 90),Z2639,Z3829⟩,⟨(R u7 Z716 7),Z1817,(R u92 Z3096 92),(R Z3957 u60 60)⟩,⟨Z922,Z2048,Z3427,Z4071⟩⟩,⟨⟨Z267,Z1223,(R u126 Z2372 126),Z3710⟩,⟨Z496,(R u29 Z1565 29),(R u37 Z2706 37),Z3884⟩,⟨Z764,(R u37 Z1876 37),(R (R Z3237 u59 59) u61 61),(R Z3977 u60 60)⟩,⟨(R Z991 u28 28),(R (R Z2138 u44 44) u58 58),Z3479,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1097,(R (R Z2220 u105 105) u123 123),Z3536⟩,⟨(R u7 Z335 7),(R (R Z1364 u28 28) u59 59),Z2450,Z3759⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2810,Z3922⟩,⟨Z809,(R u101 Z1937 101),Z3331,Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1151,Z2264,Z3613⟩,⟨(R u1 Z398 1),(R u92 Z1438 92),(R u50 Z2560 50),Z3792⟩,⟨Z653,Z1751,(R (R Z2881 u52 52) u64 64),Z3943⟩,⟨Z876,Z2022,Z3386,Z4042⟩⟩,⟨⟨Z159,Z1193,Z2333,Z3660⟩,⟨(R u90 Z472 90),(R u126 Z1542 126),(R (R Z2644 u113 113) u123 123),Z3835⟩,⟨(R u71 Z733 71),(R (R Z1839 u44 44) u52 52),(R u126 (R u125 Z3186 125) 126),Z3963⟩,⟨Z935,Z2056,Z3434,(R Z4076 u60 60)⟩⟩,⟨⟨Z291,Z1229,Z2382,Z3716⟩,⟨Z503,Z1571,(R Z2722 u61 61),Z3896⟩,⟨Z770,(R u101 Z1889 101),(R u126 Z3304 126),Z3984⟩,⟨(R (R Z996 u28 28) u52 52),Z2156,Z3501,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,Z2251,Z3574⟩,⟨(R u7 Z341 7),(R u92 (R u90 Z1421 90) 92),(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨(R u92 Z589 92),(R u101 (R u65 Z1692 65) 101),Z2821,Z3926⟩,⟨(R u1 Z817 1),(R u101 Z1941 101),Z3337,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4146 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),Z2268,Z3617⟩,⟨(R u65 Z424 65),(R (R u29 Z1471 29) u61 61),(R (R u50 Z2566 50) u58 58),Z3821⟩,⟨Z675,Z1765,Z2907,Z3948⟩,⟨(R Z885 u26 26),Z2027,Z3393,(R Z4047 u60 60)⟩⟩,⟨⟨Z164,Z1197,Z2344,Z3666⟩,⟨Z479,(R u126 Z1546 126),Z2680,Z3861⟩,⟨(R u71 Z742 71),Z1852,(R u126 (R u125 Z3194 125) 126),Z3968⟩,⟨Z958,(R u57 Z2067 57),Z3443,Z4082⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1250 57),Z2392,Z3722⟩,⟨Z519,(R (R Z1603 u93 93) u127 127),(R u50 Z2765 50),Z3900⟩,⟨Z775,(R u37 Z1906 37),Z3309,Z3988⟩,⟨(R u29 Z1028 29),(R (R Z2168 u105 105) u122 122),Z3508,Z4104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295253 ok2295253)
