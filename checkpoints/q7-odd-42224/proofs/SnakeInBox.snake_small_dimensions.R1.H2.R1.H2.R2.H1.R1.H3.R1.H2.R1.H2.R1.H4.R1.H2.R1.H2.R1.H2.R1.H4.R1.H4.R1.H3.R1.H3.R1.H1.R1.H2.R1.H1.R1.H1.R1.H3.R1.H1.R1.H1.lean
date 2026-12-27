import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (lf 8265006124671624773776) (lf 1459212463857246212) (lf 62129454243881)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372936) (lf 15906513101) (lf 110621361578709332567638062)) (node (node (lf 99516339626117) (lf 1867956) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 122060287959190) (lf 8523800631)) (node (node (lf 33537319477275) (lf 15033172047) (lf 33537319477275) (lf 33537319477275)) (lf 35738222026781) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 160531180961796) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 2214731785) (lf 15302098972) (lf 2214731785) (lf 2214731785)) (lf 32438747488291) (lf 53331750395977) (lf 1974385)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 1008925627771322520) (lf 68727664902204)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3227927))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 8412526040113757855876) (lf 128107132035269) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 132505178546321) (lf 141303419314385)) (node (node (lf 17593863946260) (lf 13087801408) (lf 17593863946260) (lf 17593863946260)) (lf 531458844581478422) (lf 68725718605853) (lf 141304358887647)) (node (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 140200551833775) (lf 123709890896033) (lf 3162407))) (node (node (node (lf 92919001325701) (lf 17046757502) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 1794253) (lf 139104396091565)) (node (node (lf 46731190542357) (lf 15033794656) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 50583239802948) (lf 811059)) (node (node (lf 7969822190145161576596) (lf 1867971) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 139103053766813) (lf 141304224555201)) (node (lf 87046201075363972919820304) (lf 141300197744825) (lf 61029808365639) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 3422855203) (lf 117111478853765) (lf 7584161865)) (node (node (lf 647185) (lf 11544002588) (lf 647185) (lf 647185)) (lf 128104447402149) (lf 15906611405) (lf 140203907735787)) (node (node (lf 7822230218758660702340) (lf 17047126142) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607919) (lf 123709622509781) (lf 8523849851)) (node (node (lf 51131384569877) (lf 16107044943) (lf 51131384569877) (lf 51131384569877)) (lf 1423172670715281436) (lf 105785658228184424664121374) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 40136939708425) (lf 1080992019110232232)) (node (node (lf 5436088337) (lf 139648446742556) (lf 5436088337) (lf 5436088337)) (lf 129204361732267) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 100615985488019) (lf 1597498) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 6376087579) (lf 141304224653533)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 53332689952801) (lf 3244315))) (node (node (node (lf 1122313) (lf 1409159) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 8560262142083443769540) (lf 68727060930667)) (node (node (lf 3422740499) (lf 138549740404776) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 88520954929301) (lf 116561118134336) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 18143888220177) (lf 139654083887216) (lf 18143888220177) (lf 18143888220177)) (lf 1144019320927797406) (lf 8302034753247350751392) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 12080840728) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 1925339) (lf 9298240007368016167116)) (node (node (lf 86321931657363) (lf 16912842876) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 121510599237829) (lf 2072789)) (node (node (lf 1269787) (lf 13422420040) (lf 1269787) (lf 1269787)) (lf 864792845495992488) (lf 123709890863261) (lf 1157564758318907584)) (node (lf 106113677910169) (lf 1153027620231119024) (lf 4353900032388126785574) (lf 3309887)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 6644129827) (lf 8412670172895966150788) (lf 132506789404901)) (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (lf 128104984289445) (lf 647239) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 123709622509721) (lf 8523833451)) (node (node (lf 720662262378037388) (lf 17046683727) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356244535) (lf 140202833862871) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 468414498119122952) (lf 7315742819)) (node (node (lf 10805715085) (lf 11274764328) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 101553310987325458780586000) (lf 508966138500743216)) (node (node (lf 7895918115861830975622) (lf 14227767354) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 14832853147) (lf 69827243663423)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 96114251527134608856825886) (lf 53332622835744) (lf 3211553))) (node (node (node (lf 40134925950981) (lf 12886007872) (lf 40134925950981) (lf 40134925950981)) (lf 56628003266595) (lf 8560262142083443769480) (lf 132507057873125)) (node (node (lf 10403094675) (lf 1409082) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 6107619411) (lf 1007735)) (node (node (lf 88520954929289) (lf 126456722931776) (lf 88520954929289) (lf 88520954929289)) (lf 855785096552431766) (lf 51132995575837) (lf 141304359002353)) (node (lf 53328528777233) (lf 35738356162593) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707295297670) (lf 6241787981) (lf 62129856929839)) (node (node (lf 117108525670547) (lf 12886376512) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 47834326425623) (lf 1745077)) (node (node (lf 10404368998033204142098) (lf 15302459464) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 9298154428528259072156) (lf 3195139)) (node (lf 106113677893785) (lf 1153027619828400288) (lf 130857454854310) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 1468229558850879559) (lf 132506789404841)) (node (node (lf 1433759) (lf 13892812828) (lf 1433759) (lf 1433759)) (lf 8560081976655523119240) (lf 1695943) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 119311307448473) (lf 8255135803)) (node (node (lf 1302559) (lf 15302557780) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 122610245099679) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 114912455614601) (lf 7449960491)) (node (node (lf 14026940553) (lf 11274936360) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 13745439023113) (lf 15435874362) (lf 13745439023113) (lf 13745439023113)) (lf 279253416822489110) (lf 53332555817045) (lf 572024230804963390)) (node (node (lf 14966841503) (lf 15436906598) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 123710025212065) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 15033491552) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109418018) (lf 876623) (lf 139104127639725)) (node (node (lf 15944596496403) (lf 1409103) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 51132995625029) (lf 1007715)) (node (node (lf 119309428007061) (lf 13423370312) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 123709890978005) (lf 141304358904001)) (node (lf 53330676293657) (lf 35738289045536) (lf 1594332549051342882) (lf 3178813))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241161) (lf 5167947789) (lf 69826438324327)) (node (node (lf 117108525703317) (lf 1695924) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681310224) (lf 531472590289027094) (lf 974935)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 4501284810151336230938) (lf 53332690034719) (lf 3260675)) (node (lf 106113677861009) (lf 46734412161093) (lf 130857387475110) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 1335331) (lf 117111747322053) (lf 7047274569)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277356552) (lf 14027432077) (lf 110621361578709332299202606)) (node (node (lf 117108525670533) (lf 15436513382) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849709) (lf 118761685827734) (lf 7986798679)) (node (node (lf 51129505521691) (lf 1867855) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311931) (lf 69825364451359) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (lf 58827831861283) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 1794139) (lf 68727664771132)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 1843297) (lf 3277079))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 114912455598217) (lf 16040943787)) (node (node (lf 1204243) (lf 15302197288) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 13745371906056) (lf 109964048269376) (lf 13745371906056) (lf 13745371906056)) (lf 4353710854812276670486) (lf 53332555767885) (lf 141304358887615)) (node (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833759) (lf 141302345441489) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 1925325) (lf 132507057627309)) (node (node (lf 46730922074117) (lf 1867948) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 50583239802900) (lf 679987)) (node (node (lf 7969822186296669536392) (lf 16107724912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 123709890928845) (lf 141303419248833)) (node (lf 88521357631641) (lf 141300197744817) (lf 61029808136231) (lf 3326269)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 125907571875973) (lf 7584161833)) (node (node (lf 385055) (lf 12080873500) (lf 385055) (lf 385055)) (lf 97318121824393) (lf 14832738445) (lf 132507192090799)) (node (node (lf 1237015) (lf 12214288438) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 119311441764553) (lf 8389615723)) (node (node (lf 3394345040695296950284) (lf 16107823216) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 1423205656064114716) (lf 105785658223678075989245982) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 44535120453641) (lf 1080992018976014504)) (node (node (lf 5436219409) (lf 11544100904) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 53331750363153) (lf 508967238281003088)) (node (node (lf 118209782145171) (lf 13422362682) (lf 118209782145171) (lf 118209782145171)) (lf 12416622757) (lf 6107586587) (lf 16980484317)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 1474695) (lf 22541129293829) (lf 22541129293829)) (lf 30239724216359) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168998) (lf 53332555702301) (lf 140754602934462)) (node (node (lf 35736342732825) (lf 139654889193596) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 99516071190675) (lf 17047060606) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 121510330671253) (lf 2072757)) (node (node (lf 32437539397651) (lf 116561655005256) (lf 32437539397651) (lf 32437539397651)) (lf 833265998702641304) (lf 139103322218653) (lf 1157563658807279808)) (node (lf 123705863954585) (lf 1153027620231119008) (lf 4353927054535982366758) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 1335431) (lf 1335431)) (lf 3615787041520735256611) (lf 1630279) (lf 128108608659657)) (node (node (lf 1433745) (lf 13087506460) (lf 1433745) (lf 1433745)) (lf 128105521160357) (lf 778319) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 12214460470) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 119311441666201) (lf 8523833435)) (node (node (lf 990879889489084564) (lf 17047347326) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738356244527) (lf 123710025162911) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 468418346611163144) (lf 7315742763)) (node (node (lf 14026940557) (lf 105564391079976) (lf 14026940557) (lf 14026940557)) (lf 97318390243469) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 7896026205551422750854) (lf 14362001466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307680279) (lf 14967070875) (lf 69826438225983)) (node (node (lf 12819095707) (lf 131956428636256) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608588390430) (lf 53332488618016) (lf 3277089))) (node (node (node (lf 22541666230281) (lf 13422878792) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 8560262142083443753096) (lf 139104396091627)) (node (node (lf 10403111059) (lf 12886310976) (lf 10403111059) (lf 10403111059)) (lf 4058562945784431853606) (lf 5839151123) (lf 974947)) (node (node (lf 119307817394327) (lf 131954281152576) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 68725718556701) (lf 141304359002337)) (node (lf 53330676293661) (lf 35738289143856) (lf 7181492323) (lf 3211569))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 7315529805) (lf 69826572574823)) (node (node (lf 117110136283283) (lf 1597620) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 52232641372183) (lf 138553767657652)) (node (node (lf 10404369013426501148690) (lf 126457259802696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064487979) (lf 1826911) (lf 3219847)) (node (lf 106113677893777) (lf 1614019) (lf 1071984270166769830) (lf 3293509)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 93469629776035) (lf 1468229559387799623) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 1827023) (lf 9372026984762366017742)) (node (node (lf 10256632915856673923090) (lf 123157516910646) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030800529) (lf 123709622395033) (lf 2072701)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 35738356211743) (lf 140202699579551) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 128107668906183) (lf 7181459499)) (node (node (lf 11879587985) (lf 13892911144) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 132505178579089) (lf 132507192074417)) (node (node (lf 18143619768329) (lf 16107044922) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581576742) (lf 68725987057755) (lf 572024230268092478)) (node (node (lf 8191210140627843104918) (lf 16107995248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117047) (lf 123709890961617) (lf 3227941))) (node (node (node (lf 9740061028098951421956) (lf 1867911) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 100616656707747) (lf 876635) (lf 132507057823949)) (node (node (lf 46730922074131) (lf 1695916) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 51132995624981) (lf 1007699)) (node (node (lf 119309428072601) (lf 14228676692) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719529) (lf 139103322218715) (lf 141304358772929)) (node (lf 53330676293649) (lf 35738154827808) (lf 1062977070777794724) (lf 3195197))) (node (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 26940786647049) (lf 7315628109) (lf 69826438324271)) (node (node (lf 99516071190661) (lf 14228553812) (lf 99516071190661) (lf 99516071190661)) (lf 11216124826914795094032) (lf 531476438915268630) (lf 974903)) (node (node (lf 119857371906203) (lf 14227767375) (lf 119857371906203) (lf 119857371906203)) (lf 4501284810151336165402) (lf 69825498701911) (lf 3285391)) (node (lf 123705863905425) (lf 46734143692805) (lf 1908841) (lf 3260743))))) (node (node (node (node (node (lf 286739) (lf 3260747) (lf 286739) (lf 286739)) (lf 2617548835) (lf 125907840344261) (lf 7047274537)) (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 117110136348821) (lf 16107602032) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 999917878962077846) (lf 7986798647)) (node (node (lf 33537319477269) (lf 1867983) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860061) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (lf 99517145063587) (lf 1646665) (lf 1080992019110461640)) (node (node (lf 5435957257) (lf 131951865233436) (lf 5435957257) (lf 5435957257)) (lf 1342130966160039970) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 6376104027) (lf 563017030879117372)) (node (node (lf 6375596059) (lf 15302574166) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 53332690051153) (lf 3326231))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (lf 25841275035683) (lf 119310502109321) (lf 130857723322538)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 17593863946248) (lf 12885549120) (lf 17593863946248) (lf 17593863946248)) (lf 105015777091735) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 864796144030826654) (lf 123709622460577) (lf 3227943))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 1794243) (lf 130307497500845)) (node (node (lf 10182728842672787832836) (lf 15436447846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040583343) (lf 46734747664404) (lf 549504032302579762)) (node (node (lf 7969822190145161576584) (lf 16913031292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 123709890928797) (lf 1157564759124345056)) (node (lf 106113677910173) (lf 141300197744801) (lf 4353927054535982596166) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 125908377182341) (lf 62129453998121)) (node (node (lf 647215) (lf 100066027552796) (lf 647215) (lf 647215)) (lf 101716168335497) (lf 8707854109071898083468) (lf 140203907735783)) (node (node (lf 17044108140563) (lf 105565330604086) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 119311441764505) (lf 8389615707)) (node (node (lf 121506572230805) (lf 16912449615) (lf 121506572230805) (lf 121506572230805)) (lf 1423205656265465884) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 44535120437257) (lf 1925227)) (node (node (lf 2951695242168969035784) (lf 12080971816) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 128654404575394) (lf 62127843385361) (lf 508967238281003056)) (node (node (lf 118209782210711) (lf 647226) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 4501428942933745877018) (lf 140754468831452)) (node (node (lf 3468267126628559306774) (lf 139652339056726) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823216672815) (lf 53332622934096) (lf 3326235))) (node (node (node (lf 22541666164741) (lf 12214919222) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 8560226109437932765320) (lf 1639371844329750604)) (node (node (lf 3025491222364862709779) (lf 1474732) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 101715094462613) (lf 123158187999296) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168982) (lf 68725987057693) (lf 1153061708313116862)) (node (lf 53328528777241) (lf 35738356260913) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 110512261243017) (lf 10201022488) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 1679437) (lf 62129856929895)) (node (node (lf 117108257235091) (lf 12215287862) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 990910679573102740) (lf 1876181)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399027) (lf 139103053652125) (lf 3162371)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 131407143297191) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (lf 11208532131) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 909391) (lf 131407411994799)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 123709622493385) (lf 8523833403)) (node (node (lf 990879889489084556) (lf 117661971955796) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738356244511) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 468418346611146760) (lf 7449960547)) (node (node (lf 10805715081) (lf 13087604776) (lf 10805715081) (lf 10805715081)) (lf 792728653582860428) (lf 101553901350691461298487312) (lf 141303419363565)) (node (node (lf 1253401) (lf 15033172026) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 122060556427418) (lf 572024230805094494)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 96114251522628260181950494) (lf 123710025212121) (lf 3326241))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 745549) (lf 132507057873069)) (node (node (lf 84672462880915) (lf 1597612) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 12470404365078758055954) (lf 974931)) (node (node (lf 119307280507017) (lf 138551351017536) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719541) (lf 68725718491165) (lf 141304359002305)) (node (lf 35736342700049) (lf 35738289143840) (lf 6913024035) (lf 3260721))) (node (node (node (lf 1207006483456303108) (lf 10201194520) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 26940786663433) (lf 6241755205) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 13423247432) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 531476438915366982) (lf 1040503)) (node (node (lf 87421711769747) (lf 131954818023496) (lf 87421711769747) (lf 87421711769747)) (lf 2287666513556575436826) (lf 53332690034775) (lf 3227907)) (node (lf 123705863938193) (lf 1630403) (lf 127558852591782) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 127008023060679) (lf 132506789388489)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 1958095) (lf 8855513644349823500462)) (node (node (lf 10256777031044749778962) (lf 15302311990) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607889) (lf 1008925627905638600) (lf 68726792364093)) (node (node (lf 2214846487) (lf 131955623329876) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 8265145767599913156766) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 119310502125705) (lf 4501501009324950700074)) (node (node (lf 14027071633) (lf 116559507521576) (lf 14027071633) (lf 14027071633)) (lf 1062946280693858444) (lf 132506252353737) (lf 141303419363505)) (node (node (lf 18143619751945) (lf 16912449594) (lf 18143619751945) (lf 18143619751945)) (lf 531458844581576726) (lf 53332555816989) (lf 572022031244836926)) (node (node (lf 1318945) (lf 16913301628) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 141302345474265) (lf 3309861))) (node (node (node (lf 9740205143287027277828) (lf 16107233392) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127004935774371) (lf 1486246157188972620) (lf 132507057823917)) (node (node (lf 46731190509587) (lf 14228488276) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 46734814781461) (lf 1007667)) (node (node (lf 6789122479188201341064) (lf 14362894422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 123709890977949) (lf 141304224686305)) (node (lf 87045020344130017658339344) (lf 106115691389105) (lf 1892455) (lf 3244349))) (node (node (node (lf 112711552966797) (lf 15302066200) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277372964) (lf 14027432133) (lf 69826438291503)) (node (node (lf 117108257235077) (lf 14362771542) (lf 117108257235077) (lf 117108257235077)) (lf 11216124835161333678096) (lf 122060287959238) (lf 8523800679)) (node (node (lf 119857371898002) (lf 14228774996) (lf 119857371898002) (lf 119857371898002)) (lf 4501275802401721630746) (lf 53332690001951) (lf 3293443)) (node (lf 123708011454617) (lf 46734412128261) (lf 7584161895) (lf 3342663))))) (node (node (node (node (node (lf 141839281831940) (lf 3293515) (lf 141839281831940) (lf 141839281831940)) (lf 2885984291) (lf 125908377215173) (lf 57731273269289)) (node (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (lf 92919941079177) (lf 13758931085) (lf 132507192090855)) (node (node (lf 117110136283269) (lf 16912908412) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 122060220711062) (lf 7986667575)) (node (node (lf 51131384602653) (lf 15435874383) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (lf 125905424130211) (lf 44535120453701) (lf 1049465172316979368)) (node (node (lf 3288604689) (lf 138548935098396) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 118209782161559) (lf 12885426234) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 6241869851) (lf 68726725247036)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 1630343) (lf 11275395112) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 128107668971721) (lf 1941613)) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 17593863929864) (lf 13893107776) (lf 17593863929864) (lf 17593863929864)) (lf 105015642742935) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 1144019871287591070) (lf 9445746397716005191888) (lf 3260711))) (node (node (node (lf 92919001391241) (lf 11543969816) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 1925315) (lf 139104127393965)) (node (node (lf 10182981046450943836164) (lf 16107536496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8781505959783715651750) (lf 50583239688212) (lf 2072805)) (node (node (lf 7969822190145161560200) (lf 17047249022) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 139103322218701) (lf 1157564759124213952)) (node (lf 123705863954589) (lf 869299194036617376) (lf 4353927054535982596134) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 7822338331541218279556) (lf 7047028777)) (node (node (lf 1216014783430770704) (lf 10469457948) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 97318121808009) (lf 663631) (lf 132507192058031)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 123709622509769) (lf 8389615675)) (node (node (lf 88521223348365) (lf 16913129596) (lf 88521223348365) (lf 88521223348365)) (lf 1564735) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 468418346611163204) (lf 7449976939)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (lf 128654538793122) (lf 62128917192721) (lf 508967238012370992)) (node (node (lf 6715326495144419672198) (lf 1695802) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217803412) (lf 14967087323) (lf 2089087)) (node (node (lf 12819112095) (lf 15302656096) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 53332622934048) (lf 3178785))) (node (node (node (lf 40133852209157) (lf 1105978) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 8560262138234951729288) (lf 1639378441399517260)) (node (node (lf 10134659219) (lf 12215222326) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 119307280507029) (lf 15302393920) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 68725718556749) (lf 140203706269886)) (node (lf 35736342732817) (lf 35738356260897) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 7379382255801213173892) (lf 105563317338136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707362447494) (lf 5436448837) (lf 69826572574827)) (node (node (lf 99516339626131) (lf 1474618) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 1761367) (lf 1876149)) (node (node (lf 50031738740763) (lf 123158724870216) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399019) (lf 9298167940976811344076) (lf 3187075)) (node (lf 88521223381137) (lf 9445602264933327044768) (lf 130857454854342) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 11476967587) (lf 1468220762757857351) (lf 132506789404873)) (node (node (lf 1433735) (lf 10469629980) (lf 1433735) (lf 1433735)) (lf 8560118009301034123428) (lf 1712335) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 123709622493337) (lf 8255266875)) (node (node (lf 990879889489035404) (lf 123159530176596) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956091) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 110514274869385) (lf 8255299691)) (node (node (lf 11879456905) (lf 109962437656616) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 18143619768341) (lf 1867834) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 1810525) (lf 572024230805094462)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 106115691372719) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 40134926016521) (lf 14362402902) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794660253730) (lf 876621) (lf 130307900350637)) (node (node (lf 1220629) (lf 13423181896) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1744981) (lf 974899)) (node (node (lf 119307280490633) (lf 139650862661696) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 105181121531399715726917660) (lf 141304358904033)) (node (lf 53328528744465) (lf 292768064666468384) (lf 7181459491) (lf 3309873))) (node (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 7315497029) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 1474639) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 531476438915366934) (lf 974951)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230954) (lf 69825498701915) (lf 3252619)) (node (lf 123708011454621) (lf 1613893) (lf 1071984270166769830) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (lf 1315073083908046852) (lf 7896134315035445444742) (lf 132506789388457)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034107016) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 10256777044239291965458) (lf 126456051843126) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7084346957107568115856) (lf 977398781112287384) (lf 68727664902236)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855906) (lf 128106595147913) (lf 16040960235)) (node (node (lf 14027202705) (lf 117659019165736) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 123709085524113) (lf 132507191877809)) (node (node (lf 144128933447761928) (lf 17046683706) (lf 144128933447761928) (lf 144128933447761928)) (lf 531454995955236886) (lf 68725718605909) (lf 4686022498755334094910)) (node (node (lf 18144022470681) (lf 17047519358) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117023) (lf 141302345474257) (lf 3326245))) (node (node (node (lf 92918464454789) (lf 16912539772) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 1679555) (lf 139104396091597)) (node (node (lf 15944596496389) (lf 14362706006) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 51132995510293) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 121510733455517) (lf 141304224686273)) (node (lf 87046200935750735069642768) (lf 106115691389089) (lf 61029942616135) (lf 3277117))) (node (node (node (lf 918820095555379332) (lf 126454038577176) (lf 918820095555379332) (lf 918820095555379332)) (lf 468396903785332744) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 117110136316053) (lf 15033860192) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 999917878962077846) (lf 8523800663)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 4501284809600976371738) (lf 69825498701855) (lf 3326211)) (node (lf 123708011454609) (lf 1459208065542299652) (lf 62129454243913) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5e2c2858114452e563ac868d0d8d2e465c8808e884f16b421384f49727023c0ee8b918f1a20fc3d74b8f8cba2daa5c6c66b0d8d2e2e049809107912e2624f866b0d5d1ee642087b88a0b10742824b878ede1fb23f3c2ed05ea0ec61d887e7011d1e4e41b8792970b13cc2f44b83895e0bd43574b8186d60f9a5bfc2430cd617da571c6f515c52df637c86fb12312dee49a893f0af624ca5bcc6630d9510461f98410941f0e3c1f649299252283c4474b778c2e1a343664b75837a0fb22b8c17f0ae12dce538809b06020fb25b8c04908a12dbe085833e96db1b6c38f4b6b8462176a5b4c1270a0129ae1a6834b024a29aa5b3c25f06952d961c7866b0e6d2d8e0db809a938b1bd44e24485890a11fc2244b6187720edc04d4b5f87ee11225aec045008e17da559c68d0eb618442f88b31008a0fd424c8ab29417282c30786031189282e50588b694930c5c52443c387820f0c04d4b5b824e05925acc06701812d5e24e84970d992d563918b538db613825a8c4cb09f12d3e024827e969b0cec4ff824313621a3430885f096971c24391484f909e026a5a4c10b168f15cc2804b4580d60a725a1c4d10aea13d25a0c7090e712cfe03b81ef032d1db641f876d000d1fc641e87f0967b252459dc6f111e12ce608a8142966f253c37788f0966b01b414e4b33821e050a3c2c83d0f092cc634685ee94a70d6c5294b2f8e1e2cb62a6872296570d84197480990121172594cb1912112c9e37889a0964b0e0c49f4b23869a0a341a94b218dd6242258fc4ab0865293e1a7834d05c2293a58ec031065d2c6e2a2893f0e1e0e0c3914b198dde26fa21ec501087a141a58bc9a1162b1bc44844b138dd6272a588c38f06a52c3e387893e961b174c2ea89ec961715142714b09883a17ba583c6db09c52c16089810f13e12c0e2548434960315cc2834aff849217a257ec1150e0e0cf257dc3110602026a57cc1cd0b652bde33586ca8f1f1e3c04741b5836a05f2579c24f15e52bd6047880b107e1e32579c32107221bec19d4af184c60d2a577c54709c52bb626584e295af038456b4aeb871e0d32574c4a90b652b9e20985ee95cb04ac1a74ae187022b82571c6fb1249200e401845c95c3072c1ea4adf8996138256ec1270a052b0e0698ac295b7049c1a64ad9871e0d2a56bc1cd15ab01640a34ad383e2065a4e2c6f713892b460938acf86be0d32566c2e907cd2b2e0a88294900b096c1a5477b88ba1dec40247738642043c08986fb000e1dc43b9878f011e2b2612583a306752b1e12785e8958b0b6c10c82ae958706c40be4ac180b2050a55fc60d095210ca55ec127069d2aee20e86130be927fe38289fe94070fa41f883bf14052ae637f870914ed0906127860704fd08fe11f800d04812ade0fc831706ce0fba55ac20904410ed604783b50fcf1e4c41b87e695671a342f787470b22107a558c68d0d9a2a8c1df85950e992abe32986c4955b163427e4aab824a026a554c1bd07a92a9e33585f0860f0c1c04d4aa580c610242274aa3863a0c2404d47ff8982026a3b7c76f0ffe1172550c12714bd2a7e339857b0e752a7642087709537108c30d841e95331c243904a97814602841ec4a95836a14cc2cf4a93899613da39ec431014a10ba39dc73d0da21cea548c6d70dba1ce2547c701074e0cf2546c38311612a2e20e85069513220c543c38310d92a1637588689507198415b4a8190021172433c22d10cd29fe37589548c7718ec1bf4a7d8b221d2a53dc3a712ad29e62a284e694ef15ec39c4a758de222f2539c4b70ba129c61de83bf013529be14e8215053d29b62a285b294d7097c04d4a69861e08c414f4a67844e0a6a532c22d061e0a7a531c3c306992986131829a8ff720dc3fd4a5f883a140a52ec70f0e45296e12d834e94b30eec3a44a57803629561f983f5089d294e12f8a4c94a30b5c527c1af013529361db834894970c1412f829c94930c1404d447d88a2113c23e8410948f132c2724a458cba0c4c25e87630d9d290e1c38726948310742fa47a790821e9a51fc30b045a0d8414a4a3d947a0c2c1878952947b234c18c88e6947708c43108298947314640768162946f151c2734a3586ca0d9c478495b92b6006a519c4bd08a128c6494884f00351d4e3a9894c8f9b1eac41b87cc945f0c643634a2d920218744824a2b86c60d944594a298dd61bc44cf4a278c420d9411a829a8f8f20dc3e34a25874e1ce2511c08f08ba1e3c510c8411001287e1a5834f036e04c250ec5471437074c2d74a198c2a17c250bc1b101a604ba50ac1cb07b5284e2b987349423093c2f34a0f8ad215742354a0d8aa61c8a505c60512e5282638285e70dc20cfa3cbc7fd0f03023c3c08796940f15342d74a05843209c2501c1f30135280618983ec93ff093c19d49fd87ee13924eec70513b927ee15e82bb042e0aba4fcc1d907a927de26185cc93eb01dc15e49f383a60f524f8c007011e1dc4420878e8eef001c3bac7770ee927be0488093078927b6003845d0eea20f440149eb8e1e1c824f4c36707e1279e04782fb0f1a20fc3e849e583ea079c04d49e383ee0fb24f0c6910e91277e30c82630539119e233801a93bb093c4edc5e70dc20cea4ecc11509f1275e12a86750bcd275608c857d0736274e27b86e306792746252854b0b65273e29e85750b5d27364dc85fd1375) (q (ReplayFast.packedGroup 6 0xf4a3a8cc4712ae1d444a94c478eaa1d7c4e44c4592121d544784c438e2a30d460881409883070c0d48140987f133429284e2987b1b9c4804c3b8af6047a616c1d7185930e626685390aee14b2618c4cb099e2a7654e811e8a5314a46184c118e2a06a46084c378f1a1e3c3f68771099e138c272847507fd30d60cf81a10e7130ce5c881e09863031c3ba4c2f892a124c39a4c2d80a60bd425780ac98571c542bf8c1097f31ac435684a517f130a638a83a9184719dc39b48bb9176308a613c239065d30961cb87389847003c00c8017104130861cb8c00983f0ee45514c1d871e1cda60dc38f07cd306633986fd0e6904260688108982f16c4353873a982b133429c84e298270d3c1f0835298230eac39c4859801e2162570c39715c1303e1f883eb07722bea5efc24302160d4a4a3c94717bd258e0078962981b104c33585ee98170e7c1d0877c981312cc3b7880a980f1c541cb8a7697c323e45f040cf86960d3c0db80cf0261210648a8019001e005c4204c0585c209b2601c71514ed300638a8bc285b30b6424e4bff8a72150c4044bfd872e0f4a5fdc4ab09422fb25fcc66f102529de37f8a7697871bf45e14bf78efa1fe420c4965801e25925fac49f0d612fce330872c97e30a945f7c17106fd2fb62bb857f14452fae02981d7028d2fa602c860d05052f9e0a3814100a62c125f2c04d04fd2f8e26784e297c3006400b800f10792f7e00c8017001e20fa5eec52902e12f6e380824b06751f360b887cd05492f6638a873706fe0b2c31c8bcf811e20e433f4b6b894a288a558c41309fd2a9631c80070f9e0a9254dc197032a03bc0be4a8180b218342548ad5086a137c2d94a4b85e60f624b3c3a70e020c84522895d0675259600c80171461258e00c80171051258602c8abe90b3006442c495d849625724afc81f0b0d25761238b0492b70fec273479789221e5c20d49598e020cea099c1b101a604ca4a0c4c30eae1742487c2ef0c92288a479c4c30eae1b3a46ac70916820f541e98723034214942c380a7116b1e04411489386160d9c1f3487186261d8c1f6485f80d21304060485d8dea2714133882480bf017c0604859802e211242bc707179d006e42e801a90ab216445a484790be224a421c84310e121064268840907f214441f483d909620f2422c85512b520de42b883690532114414482790b6209a412c8611049208642388209033212440c47eb90a61faa2cfc49914950fd602383f488d701142cf44238932108a20fc499083d108624c84208837124420d44198922106220bc491082d006600c846a801f003c2354017802e11aa00dc963003522d64af801a9127259400d487190e2006a420c90f003520fe4a0801a907b23cc00d483792ba006a414c8930035209e4b0801a904b259c00d4821916a006a40cc8d500351fae4ac801a88cb119400d43f587ea006a22fc45f00350fce1f9801a8eff1fac3bf47e38fd61f8a3dfc7eb0f7d1ed63f587b48f5b1fac3d647a58fd61e923cec7eb0f391e2e3f5878a8f131fac3c4445d90421172047c821011d001e41080068fe720843f9478790421e1a3bcc8370ef11e5641e879489ab20f426a47c5907a1f123ddc83d0f751e8641e87a08ff320f43fc479190821e42409c84115011dc642087708fdf21043f747db90821f6a3ccc8410f311e3641f878c8fcb20fc3f247c1907e1f02403c83f1031176641485d88f2b209c2ec4791904a176226ac81309a91176403845c811f1e54047478d8f1a023a3bec791011d001e3be80068ef31de4003477f8efe001a3f3c2f30fcd29ae1af8a6a94ab1d6c55849d58e0e2752400c495100111f652a847c93af1c144eb4a8f8c2a2daa494c92f125129a628c8aa494970fd454d4a4586422a3a513c61f14d128161ad8a4a8d3b1874522468580da289a341c4950d051a0624a86808967123c259467f892a19fa2c5c4950d091626249858a8b0f124c2c344c789261622258c48f096112d624784b4881f0fcc2074071808201c2037c04100dd125e24b84c6898b125c26244c9892e1322098c043026104ce0218132825f010c097459f85b62812137c04504dd09b6022826c893b127434e426b808a09aa138c04504e1126e24d859e8d37127434d469f893a1a7a2d0c49b0b41167624d859c88470fd4211441f87ea107a210c3f508412a5624d8a94942f010c50b4b8994e21d6c2ca874d171217325ebc60312552f56583872297a71d6c2c885ca97a3154c5a54bcf8996045427b4bcd8f461e4e3c9808e953b001c54e879e9797133c3724bc9876e0ee45b08077032a065c068810902fa003401d8469179128862c3845d1442206a3b8c771000d2f2615782b4978f017c14a4bc58e122ee25e1c6730e6d2f06127827e977f182c4dd4bbd8d561ac433782f514452eee2b9874e9773151438f4a518e1e2eda05dc0bb14a12ede2a28722976b04ac1a64b6d8a8a2db458546bf8b2a173435f874c97670c54181809a976305c41be482b800e17643bf87eb10551dd60b880070eea1ea25d7c5730e71200622e867f1002210441947d58faa20dc3d9448b80ce2d640b3848b006a020a5d6c57309f92eae096834c9753010c0228352974f1a443654ba5824e13fa427c92f109d2e8e561816097431c2438f4b9f86ba04941a64b9d8cba176a5cdc36b07e12e6626584cf0239) (ReplayFast.packedGroup 6 0x44c0a24cff80b210c267ec321191e288c176824b05012ef6337873695870f9c5d58afa819b1c3c5c380cd0e421c8c32485530a8a14fc56180d701b6038c377894f1306228447189af1012065c0c9877f0eb605a419389bf177a0de2561c6ef158533e602688090ede1e943f683ff09ca291c37186d5099e323c08f81a703460de2647c053009a332c1d283a314452b0e4a78983135e2024409875b0f7e26fc37a8c2918863394103c05305ea051c65e8283050202a411086af18ba19cc27286e318b1033638783850dde323c06680d701b6038c67c8649129e260c45088e3135e065c0c9875b02d226fc37a8bbd0e721cdc35186a5040e15cc29185811586269428085070a1e104c4b88cf780b210ca103c70f170e202467b877f0dc6081c1bf4cf981c6036c06b870f0e3e203c29f84db19ef323c3878b87129e228447189af032e064c3ad8169137e1bd45de87370cde20243bf83270dca08441bf4bbd871e0e9c6798355123903361c2870f170e253c5de86490e3a260c4d78bd315da138c3ad80cd0daa133426789bf066220246148c350f4a1e0408f805302852ef64a78bbd021b1c3c38f853f101e2e1c0864c8f8e1e2e1c350871b0b4615143b2876b0e3e33c4324898510b622844718af501ae036c071819700e601dc6168a7119e60d5448e86fb06421dcc1238c8f067e1aa409b8a6c8ee71bec1908ccb074a1ddc3b94cf3865e0acc1f34af599e22fac57a81c519e52e1e2a782138c961c7a066c70f19ee2e1c1c280cd0c921c7427384e30dc6133426788090ede1ed43f682131907014c17a8143197a33b462e8c82842733dc10981e119da067456040cd99ee1c3c38f880f0a7e33ec1098cf90d6203344098cbd101a01642584cfb85ea02a43584cf9901e33dc1098ce899ef1bec571875b123533a640786ad019a33a431c832719eb067c0cd837e84270bb46198c43033e06740a182750682084c48d4cf399e2139c60a8cee99e3123c24985ac99df288c3b782ed18c21fb46764c838eee1db43b887cb0f6e08845f482ed05ea1e3c1528c829953091c647833b067e0bb417a81a714452f4e2718ceb0daa13343f6876f170f2604617875b13212bd660a8b8719d519c637d8b7d15c6246c5e9891084271d6c492410d828e014c0268ad515ea043422e88130ede20e43fb880d0fda12c41ff86ab0d62139452382ed04ea1b5436f84170bd2162a086c14700a6050456a810d064e175c151863d0ce2320c3c6880b09621ac413d82750425320e0d381a306fd04360a38053009a050456a810d05da30dc65481a703461db43f6880b07fe12c427286ab0dc6320a676cc5d07fd2ef64c1870f0e3e151429f854f135e1d6c4df86f5185230d461980a9177933ae56a814709ce01341ff4af58dea30a456a81471886014c57a8bbc901f123c24a86aa819b1ac435680a919d206740cd8ac1028612c4026880f0eee0ca426780cc99d3078461987b10ce2204a086c6b10d5a12c4407880d10161ddc409810d0ce21e32673cc7118e71bbc4cc4c7187060bcc3878c7107b6075462387210e46192c324853f18e6288a4fec0d713f933964c18a2299c70e3c1ea4ce18a1e172a66fc8c919bb1bac4564cdb8bae1b9266cc66d0bc9335e523811e99ab27d45b04cd3871e2d8439c857313ed315e19083a70676092c12387150e7230fc522810f18ae2c143c78793009a1e9c40f814702e207346284c1f86aa0fc460f83ea99a30c84665838f07460fb43be82e9191e1dda667c2c3199b1e343e8c7d105f91afe1f686bf1545332e19d895d067933263b68283198f1edc1104cc5877633125c4cb8916e533161aa83ea998707543be4a9b8b2a163c04d807715351c662c889f707861d3238bc6db0e2e1c6440b880899831bbc4834cbf8eee32f61418205050132ee13482e698871bd46214cb9839a050265bc259050132d66428cb39946241a658c07d09191dce19086fb0efa1dcc125833e995f19c43564cad843a0a0a655c3a5067932a606d810d0281329e1dd834a994b0eec1a64ca3990a328637789bc95eb2bd4258498f931e00640078017108d25f603b8a7090b325f442c4c9f8972173264ec0530392051a4c5c98b0032003c00b801a992f325c3964bd38a1e2f4a64dc6f91525326625e85cc992f19844664c9582160d32649c6fb11d932461d783ad0f1d323e1238323067e04e41404c8d81de04045184c7780a631da645c6eb11dd32260e885b297f31ac45fc84af0f1d27ce1c089f2990f30fc2718557902e155a010c27d00420a02642c6eb1879320e31c837e99030b1c39b4c7f80b209fa63ec5390b5d31ee2ea85e898f315e42d74c7783aa051a63ac7550ec226da3a9c75312ad31ce24784950d5d31c61ca81c3149531be238846f09cd081e1038c6d841a09f2635c7f107fd31a602681468c7718ec3724c67891e124c2d84c6588ee139a631c76f0fda0ffa630c2ed00b2317e2548281059e1aba62ec04d00560a0a122c245041609f262dc4a50a8616b240bc4e308ea13922abc77b102e155a40acc3f0f1a1e4c40a881f0b0e132c52384e308ea155a62cc7c31036314412c4c578e2a30bc1d38c5593fe2f62629c18709c5314638a83a715fa1ce4627cc3f0b0d3136174827c9897070c1ca83d498931e343c987ed0f460ffc000804d023e050a623c2eb0726))) (q (q (ReplayFast.packedGroup 6 0x19c461b8a47048e175c15184170bd21a0c31e4caf9502248444688cf124a246c4268915122221c41de8a9b19312a061aa8cc507e223ac18989c8901f1c3c38f854f0a7e1c841c283cb101e32bc08680db01c620243bf8a81101e20243bf83270ef61eac66b8a2302e20bb415086ad05a20dfa66bc0d71a610436407870f0e3e153c29f85450e420e140868cd710261dbc67d87f70f62203441987ed03c2022c0d0819d19362b040a184170962013435586b107fe162c13a84e50dee33a636f85e8995f203c387871f0a7e1c841c28ce901ae036c07184db195e34cc69bc05305ea34d665e8cc8998f1db46634d3387961fa4698cd1d16e72dcc697c6ef11412dce0cc86ef16e534b61d28cca96e7065c03b898510b634945b9891d137e349c19083a7199532be1768cae8fd31e3c04787a70ee21fa40b883270bae0a8c372837f0dea1bec1d94ce9901e1c3c38f854f0a7e151439083850796043467d8ce905d20bb41f683f118660e3c1aa81a1033a310c5608143193619c413a8341124a246c48c8c61122131c665a870f18e233843914d238d121d1a67cc14702822b5467c4cef8c5e339a638ccb519de342438e8d07188e312c2a7853f18e2348c695c6ef19c9348e2a7853f0a8a154c38e870f08b218c431984b501ae036c07186ef1142064c3be877702d23486193837c896b12d43be87930f562ec427286e5064e0ca43bb8171009a31741bd83d1028d345e2a28d1097631b8c2678bb098e331c46844cef996a1c3c3908ce187063422630c59119c103360668c6111dd33562a28b4a99770cdc1404c23902632446118a229953044c0a04c6d85d60e7c1e94c61819a2f4a624c2670be12f4e3778936819b033434a469799aa0f9a34ac86906df1bbc43e40cd996a033447d870f06de1a543908723120a23dc2a2847b0a7e23fc3b1875711e224246238c4b1a0e339c3178a228d2b0dbc3878383070a3334466890511ee222c3b18759062623fc48485450dea30ac38f8c3906da20c423b847309ce13842d980d701b6038c37181d7027a064c0b4857907521cdc33e8bd88af31e3c04787710fae0bf465e436d8c8e1bd46158545070a222c47c884b11ee2334387862d08ae18bc3188d030e6a1cdc480857b074e0db437284cf0af2035c0cb819300ee01ec03e8be102f205dc41e809b04560a9c15b457989ce2fac624436f8e1e2e1c68a83cb06de1c8439188f70c92154c2a2853f119a222c47f88090eb62424291c6f5040e035c06d80e3032e064c03b807b00fa1a5a103c6f5185220243df88131886081c685436f9a2a0f2c3878b870e360e1446688f711160dbc34a86470e3a148c47f875b12121bd4614857901ae036c0718197032601dc03d807d02d21a5c3fe87f51012133429684e10b0616041ff805917a60bd425686af086619cc20d4bd392ce1e4c61987a3023e051234bc1691852191c47c884b11ee1dfc101883d02f205d400b8afb01360aa415b821d0d2e0eac3c08a8180a60bd465e4697864e1cdc1bf86a518d915e627184e718862f4c26684cf1446029c404805318ba32f43bf452391f2212c47b86a10b462bd43b280d701b6038c0cb819300e601dc03d807d02d230b45388a811952148c266852d17c213842b985790e9e1a5c04d8175107a080c3b8876d0f1e1fb463083fe99532bd407180db11f2212c47b88090efe080c1938ca9107a23b40bc817501a6005c1a9809b05c60aa43224a8195ea038c47b86d50dee13844818a810a4614b45f085730d261d3a540c76f19de1fb40e28a8107fd1a561b78385111623e442588f7119a34541e5870f170e1c7c2a2853f11fe200c3ad89090dea335c06b80db01c6136c0cb81930eee01dc03d807d04060c9c654883d0dca23b40bc8175161a2d8400b8afb0136240c15486951975335e387871f0a7e15145c38d0b19f604321b7c8f7070a34541e5870f170e192438f854511fe1d6c48486f5185219bc35687350e6e0bd40d583a706de1df466b863d01b6038c2eb87769a2b31c44784ccd870623c2066ccb5019a31cc3878c77199a34543914d13874e1cda666cd130e1e345c1c2871d1a42348c07180d7079633c468f8bef0eb22c646938c2b187220c423985b303ae04f44b38d1b07c20cbc10e827f05060b3c6664d2985fa0a0261cc70f0aee30e41b88b409a4f1bd45718861132622a44758d2599e6065a691c4e309ce133423b8d1319e220c2690cd170e1e18bc68fcbef0eb22c6437a8737071e0e9c68dcd1b1a3b1bbc4714d1b86260f9c1aa8d198dde2472624c77d18921e8408f8ac09a2f1c3c38f8d158a8a344e688876317df1bbc4dd46398c721e9c5f74d118dde26ba63bcc771a1120c622e88310c99343e05381469a1b13342704d0b9026206c40487b518861bd451181e107522b540a38739009a161c6318a469a131bbc4a74c5798861bd46818c5719ad340e1d4867b8cf61cda66bcc330f1e1df456a8141028e1fbc3d0804d186e0ffc0028cd698ef1c3c1c18c470e421c8c2a2847b0a7e31dc6258d031446341e1788d0583aa0f6a681c495130226246738757132131de387862f19ce1bbc68144b598ee1b5c36a86f90df61bdc1bb84e5072a1e3462487971016016425a84329a0726ec4d78757137d339e37a83970e6d033665a8ce7019a31ca679c07706aa2d846794d01838a) (ReplayFast.packedGroup 6 0x202406b80db01c61dfc0cb8193040601ec03b883d16c205d457d89e286531ab43e3873683370eec0cd89e285631bd437c890911fa0eec2c889e30b9a0ba45fa42a3970e23e442588cd0a8a1c7c3248af501ae036c0718197032601ec03b8b6107da0ba457d82b1056605d441e82030eda086c3db8243044209f212cc8fb199a1c3c68a808b0e461c8447b88f10a8a14fc2a78d07188e312c3c78a230f4e18c431984b501b6038c0b88d210ee101ce039836e833b06740d485ae83370ba41888b8882df0e540cd83d48113153444d407398e632d40668c7104b201cc045808901ae0dcc35f863d01161c3c07180db054605bc1948d1909b20c8422a84cd0dca0ecc3268053105e1ddc123837c89b3038c06d883108ee138437183b3010e02140298d3505d20fb41c7833b048e1ddc3d487cb17e10ece6968cd086532fbc19886ef1502346c4c2885b19a626ba0b7c70f0116036c07187230546035c5f783290c9a20c441784cd18721fc42708a8116320ffc0b7805906421b943bb820f06fb082c13f432981c6036c23985b3038a075c09e80d717de0f2c2bc8cd11a6a0b1c19483b28547035c5f7845b0c5e18cc15183290dc60ecc1be808500a634d417483ed071e0cec1bf82470ee90ece68d816f071e1cdc58c437d986e33420b7c88d109a245468d816f119d0dce38785450a7e153c26f84db0d062fbc15188310bae2602151c62f0c620ca437283211a310226045825907961c3c04484e309ce1b5426684cf08ee18f4418862f065234641518087010a02740298beb0286051c05480a705020ecc19b873685470a8c0268c5d0056050c13f8113199d0ca61aa8a81183a0faa151cc371a7a15e43c08059048b1fd41ff408981160964387871d0a8a14fc2a78683048a022422c8c2f06e509163418245106218bc318863304220a8c043809d00a6050c0a380a9014e0ecc68984d885470f2c151804d028e078461987b1057e340c3d3892502e20c841be42a3879618e43f4878f0f4e2ec2122cc431a7108461948bca82df25f40cb408d859e0b1c13e408b8e1e0e1450640738e1e1924325808b01b6038c15180731a6e18f406b80e101c6036c04684cd09c21afc0b78773048905be19386e5041e0844105827f04fa016417482ed07fe0fb43f6838f0f1a05bc1bf42458eda1dc43db87ed04420ffc5f482e905da0fc43c7835516e6233a046c0e101c6036c1228adf09c21b8c3e0877b0f56204c40687b10f3e200c1e58cd70eee023469581e102e2047c17682a1028a0dfc02c82d109621aba122c0e101b6038c3e084dd04891f0606b86bf8df6349c6628d1880e7035c07080e301b633c437788e31142261442d8d25032e24740398c2d0df6035c5b98cd085471c3c04580e101c6036c32586490a8a14fc26f84db0c7a200c151805305ea32fa151c0d710261fdc15182448ce3088413f424590061ddc66b83271a561b94176824485471be437b8d270836331467f86708117192c32483cb0e1e0a8c3918af509c6139c1c286e3099a133c31e876f01161fb4641408b89ce204c22e876f0f621f3c3f68ceb03c2022c67d8cf507fe000c15242a38c9619241e5870f0e3a154c2a2853f0c7a11743bd82a30f9e1ef43d58087010a014c17a8cbd05060a941108bb118ba1392151c81319f20a8c3d884e503c21b8c0cf819b83360de2151c8130f6233e4151804d03c206740a1463d8dde260a151c8130ede33e43d887ed03c233ec1ff42598e1e1c8438f83850a8a14fc2a7880f04b20a8c06d80e309be136c688868317de175c4018777064e1b94586820f041609f413f863b05d2323c1f68c1d0f8118ee16388008baf123c24888d9130610bc34e8968811b02341908d2d14450a8e1518089010e0214029881308ba1dec0a181470f3e1f3c3de87ab014e32f41418281054a08840008c5d02e2139452386e3023e0cdc1bf42a38d060f2c15183738d0634e41b98321159234aa1b9ca811226249415f8a22854730bc685408d8642023469d42598546035c06d80e309b61a0c35f8087010a014c2eb86e106420c9c1b987c10eda001c31e87b70f9219e4110825904fd175e37285d70eda1ddc3db87a9044205c4141863b0f8f0ba450747c196322fbc49283bd1a351afe34184591a6618e615f8d031a7a2492151c2a3010e021404e80530286051c05480a705021a0c1d984d90642314419b810f103618e439b44d985020a0c65e86bf086a136462e82210f6e1f043b682590652174c37246bf8d7e000462e84e5148e1b7c08f87a30ff61f1c20b82590cf2179235fc22118621ef427287f307fd0ece341828104860a0c65e83cb076631742728a47086a1b8c6578337049e1f94473884911b623844758a710d7d1f963f289bf139226dc34e89788fcb1f945a68c570d3a2acc4b94c5792ea26a455d89c0969b2d344d947e5935e261442d89a514e229f21d9c2210f6e1f943b68329099e043c06383b30c751a0e37a8a810d050a8e22c83cb18ae2a043418d3905460afc4928a9b86422b22492ca81124a248444688cf1236213448a8a9b10e227dc5384d3d88b20c8469dc3a3199534e667d8caf1a630c840898caa99f72b040ce8ad4986f11641908d2c8d071bec37b867115c62474490891b123e109455942a3950211641e58c330f02051c56a87fd0fea20ec02683ff195e)) (q (ReplayFast.packedGroup 6 0x342e0908a389a07049c286850299fb15cc5034b738a822dca0c4c185031216ca67cc575084d29861af8a6099eb0d7c092816499df0b142d985af015606ac3be4ce7858e0b0c2f34cd383e6334a670c6871611335e55d893299a7079404d4cd18de224c2667c50b09f90df655d837d1611333601c86ed090e103a5bbc6ef0d391ffe5bb8cbb0ffd33163088b30997f16443ab874699771a343a381b90e9132be05280a10b61323e28d851500e5320e67484f498ef04945314c71882a13d2630c0e115d9243e17b864b121d316620a84fa98a3206c2634c4383ae05124f8c24b048e27c260ec705022a105460e4c398dc217a261bc5450b5d30c626f878e983b0cfc606c6e309f12fe6382811517eb10545a84bf1821614025f4c1431793036c0718770976332ec0a24b8989be0cfa5bcc53b16e71c343914b6b8e461c8423d8b5d8a76200a5abc3d307b60e6c1cc81db14452d362be85751445260e0f981e516c2260a540c60115012b263248ac895eb0bbc4878a2315931c2c3904ac78cee19bc5114641856a19041574ab3839a281a556c2430bd52aae02b84ad141d2a0633a86ae94ab031408d4a0f8bfe105421949f58f42046a4f1c501069e0b840dc83c6938b14dc39149938db21c7a4c1cafb07d125f625485b092e72f0c36c85e492db1a9c3f287110e6d25a61ec873b14ee071c0ed86770cde1c4c5118bf90fca11ec2d649258ae616c248ac4150bd5236e1a5838f0e7520be388882e91b31ff43fc8781181619dc39d4871899613d2430ca91067521261cf82ef07b10326064811a905f1c4c511480f821613fa3f9c6df0bc91fa638987348fcb12bc5b547cb822a2bf437184f68f8f10542f247c18952183435747b783b20f623d4c1f30eeb0c5c1f847738a8e2bb238ec473144512ee20a84ba8e3308cc233439b87361afe0e383d48d3b0e0c47746838daa132c26785e90c9b1dc43fb8416860f0c6c18346398e2a24f2319c7f9100518c625e845281bf013406f81468baf1b7439b457986ba2d841a5834d04d22aaa291c359069d137e19183250ee112ee30384bb0dc227fa25dc705158d0c5618a84bb16f113661278280896b1c2424cc39d0e021ce222ac6ff0af61cd21d9c6ff09ea303439a43a386260fc21bec2e304d50dce1bb83790c6605c43d6880886df14fc391436d895e075c536431f8c6a1b9216ac54509961bfc2bd8b0b09ee04dc2d742bb86420e9c4ff42b1874a0e8c3be407380e6096649b80cd8dde23ba039c073196a033447d88690c16241430586050c1e17ec15882591202233447a869d11fd096638788f512062edc48082590e1e2ee4045888b11ee151446683130cba2e54484836d187220c423b847309ce2b7c2d985ad01ae038c47e81d70ae6065c0c9896715761074283807b01a623b4133883c84b31bd437c890904b223f2158c08b0e1e181430785fb199a0dcc48082b10e421c8c47b88f511e223fc23d853f1a0e311c6258a230f021e3c31786330ffa208c3d38ce717621064263890909ea0aec63088fc856317ec37a82b106de26da158c6f90bf60aec158837d05aa197418f868d16622d743628499097a1c644b64373999a29421b7c6f50df227145718861132625e44d684bd0a1e2aec20e82670bde114455684490d0e00cc1f98405002d0b562fd86f906fa0ac416a831f941631844d342d58d1a0b545988b5d1892196c32884990e3225b464c858f002e003c1fa40cd98e632d403980cd06de1c3c30586050c1e2fbc1b9831f1a390df637d8b7d123e0964488431f8bf60c4c1f683f116ae0e3c1aa86ef10b625c44dc891d06fa1bec4d784bd193229543668573063e26fa1bec9b9123a1bec5dc86470d8e19ac3468737137d0dce3058bef06e63472040c081032d0dce3b185fb1a221bbc2a283130eb2260c4c2885b137e1bd45a58ba1070a191c4508c3906e619ac31786c91062127c23b85b309ce04dc06b8a451a4a34621b9c70f1a3d0336066836e863f19ac39a42d58d1a17c436286c709860b5418f43299302288a066ccb5019a01ca15dc7570563268c4b789b104b3107459840cd8c1e18143058ce10e1e1c8c39085450a7e153c3238bef1a1231dc3778983019a20c467789be819b17ec4b889b9135e12f434686c480e701cc06688ee840f0c444fa419b80b2104c219410d8d161b2a066cbd300e701cc434807311f632d4066807304b21c3c08687230a8a23fc0cd8905119a23e4425831310e20fc41b583bb12121bd4669419b8e1e1c8c2a288ff0a9e14fc045888b11f2212c3908649119a081c484819b06d60a8e1f583f1062229c2103c88b119a23dc40483cb0a45043665a808b019a01cc12c88cd109623e4445810d120a0c4c1f683f117920daa086c08b111623e442588f7119a1c3c5c3810d06d623b41f583f10df60c8454d8d31071e0c4457d833b13fe29c40d982471212064c39c873701ae19bc61f8cfd10262fac62c410d8e1e2e1c045888b11f2212c47b88cd054623fc0cd8909021a191c38e8649040e0fb41db8b6100ee065c0ca82bb057a27ec06882170076119a103c6f518520f2c1748afb0332081c26684e109c600a406d8d351a6e01643c787ef19d9081e37a8c29040e288c06d80e31a6d0436466884b11f2022c445870f054623fc0cd8909170e23dc1e5871f0a7e0ac4194866f021a) (ReplayFast.packedGroup 6 0x9a41e38091036600b271aca610c3638ce378851c806302440d7815d006201c2718ccd5117938be0a98e289c5b0e5c4f945618ac2064a715c15b1c5307bc5274e278256035454a8d769bb704ac6ed80d49c4b00c401f844c943f005450f4db59b6a2422711c42115b9388655b8e0a959b05740248acd0501387e58589bc9c3b1bb44a44e1b87ee1b2424f842e949b0d7470b8269149938663cb84329a2b098c68a4e1783f207a404d4e1587320bbc1e94e1383de026a708c00f002e0064413412f801e04ba368c6d1176d383e18389de9c170d7c7054e0d84ce17d2705cd65078629aa533c25b14cd080604982009c1301a404d4e0786be3492702c0611a82058c05d803b052918ee317863a8b3f17e42cf85f09c071bdc37c89a69c0326ec6ffc60912e137f612f809a9bf7143c2e74df9801e005c00c88369bef183c4b84df5802e00641f94df381ae050a6f8c68d197d287e1338a1e9663185c5984def881213b26f6c60f0c1625d26f5c691013537a602180450691379e0858de58486378e1c783489bc31a342f84ddf8b6614942c448f985e60f6a2b0c8f90ac12d8e47c8b62949323e4524465991f21962333c8f90ccd35a647c8d689b3f23e46cf469791f21a5a68ac8f91a2935e647c8d78825f23e40974d4d91f235325d5c8f91755260e47c89828fff23e43ff4cd391f2334a151c8f9054515e647c8578860f23e41834ac391f22b0a679c8f919e5307e47c8c1e981f23e4607400f91f2003a00bc8f9002d2bee47c8afa803323e400c4b6191f22d8205dc8f901750f0e47c83c294e323e45384a6b91f229aa5d9c8f91765293e47c8a4e954723e45514a0391f2280a04dc8f90135279647c89e49bbb06e40db85008a6306440cb853102f9376e54a85009bb3101c27644718b5e11c42d84dd785ee0f6210fc0a50d5d001e00387bd043d375603782949b2b192c6ca4dd38c961c9a6e8c64b0aaa1c9a6e7c9f1067d37363d28bfe805b064401680709b9707c41f34dc98af62a4a510c7110e2611cc5104c53979220520c2c18518a501ce13980729b8f1b6c60c4dc5843209aa6e1c10b09f5370611682b69b7f18bc5cb4dbd83b61e026ddc24f06712cae1168b2a9b731b944c2c4f10bd123e647c86ef130936de062833e92b30c94087833e8adb0c844ac45618ada158400c4d7f937235fc4d7434181ee0cba19cc3410dae0ce26dac6ff11f9276626589d89b671b84369833a96932d2439c4db18ee220342584daf920a0bcc45646678cae36ba32cc6670cb200626d7c665003136b64828bc312052c7e02b8b1e92b30e9c4ac4be381b62f8a6d5c6a30cee16cc2d681d717d936a638985770e6a1a8c2d644818d9a12043634da78ca61cb26d2c73905a21cd26d1cd1911d9368602981449073023c41c4d9f87e20fac18e8a709b3b1bc44764d9b9246366637588ec96c701041f883eb05ae02dc5b14d978f261e8c08f4d958a921c9a10dcd6f0696086c16e83c69b270d741a64b919722077a6c8ca9113fd2a9e1218aa69b1f0d9c033815c92db123c4b64c238e02308a621c0531885363602a8b1e92d315ec4b44af585ee2bd2611cc2f184520562498814990f124c64346838dbe1a0a67cc4d119f133be6338cee97f7124c5fd4d718dfe35c2563c495158d1f9624787e4969b124c5a649d38e0e274a3e5c7070f952e5e2498b9697db124c5f647f38e061fca6a6c0111a9935f64c88a22949f35945274aa18a262a824b1c61512c535761ad8d7c965f0e145974a8185da2a021bec61306f90dbe386836e94830c3452040658c420192670c6211ab927863ac89e090bb21745714c758c2e33823a9cc750ea525963af8bf2925f24bc4b2459f808e167a211c04708451086023842099b31334267877f19b1362e10c826c99b31ff4404841719b130c6029804d1861362624f85b29b0f045465c4d85882a25e26c1c24f1839360641184c69aff25c469a89a48bff17fc20a87f38fe613e25e3c2631afd06c618b81b0948308bc5e3443b8a0e10ec28041038c362902078c10301e220f26bfc6150be935f6502825f060a35f40188296943f359450f441f808e107a6bec09300de28125d5cb611756026a6bdc131069935e61f483eb060a334a69ac5ff0ce634d26bbc12b0a0d35d625581db0b6535ce25585b09ae315ec53b86db09e935be1a781b7069535b60dc85069ad71c2439a4d53914204046a94d6987e20fa41de8cd29acf157429a4d65808601141a74d63839a15342d94d6184be0f041a54ce999d213e2032c06508161132098c0d30261357e37e839f0cfa1cda6aec0651ab708dc14f4d598e122f0a6abc5450af61c2438f85ad0d4611526aac225046620926a9c82701de22826a8c80b096527861de89e09a9f1c04648878f0afe1ce26a6cb61013604a41a64d4b80da0a7a0d8c06b053d04c60d881309a93163c3a54d478d0e17e26a2c267069d350e03881649a83058401781649a7f00cc2084d3d8aa62bb269dc297016e0a6a69cc7091659258e11b822707ea17d244cc89912c534de17983d29a6b105437f857b0bca1b6439a45f78c3610742fb4d3385ba0b8410d412f802e00641fa88370b22141c27e8511025d34b6583871e9a4f14f42bb85ae9a4b098c1a74d2182420d3a68fc4a90b59346e33985e69a2b0d9c18b830516c2026c1a8c12506a1)))) (q (q (q (ReplayFast.packedGroup 6 0x158408581271649383e28c88fa8ac32ebc01684211cae141c2b985609b9b1f5c17d4b259b9a2c947078739072e24ac62c89329c1f1b6c38a84f7126536fe6df89949c13019c0f7815c8ac314342b089309bfb38ac0ae4d8b83c6384a6b2c3870a8e2d2a5d7cbaf1aca144c0858d8b1b9b15ec47e4d8b993615844994d65975e35940aa4d739bd237f41a44d658a2601b41af834f04b6359447e857b143a391a6b2ce2f02ba30160748e58975f135c28e8127005a05546028d6501ae1c642108baf09c6151c4454baf8db62ebc2834d6d8e6e357c33c8bec9acb05541af84d70a3a049c1a6834f05c2096c01684211c4e20f4030815d035e0f1a602c4d70a3a049c1af8c0501d203d4612c34f04b620f2602c4d70a3a10841e74b259272158638a8c24879f049c1af8d65069a0d3c71782e102ba019c6b6809a82ab0f3c0aa8b27079e255c4db81550dd6272c2a289cb0ac22c3c3914561964a272a1e7c3cf02aa15844fac6f1129115861e7894d128a055409a86eb12aa1c242a285610e46252c2bd84cb0b5e06144fa4a75980a148a1e7c3cf1a2205521e7c3cf02aa29d41e784d71ae623245468e30879f05541e78d8b1b931bc46dfcc071261362e0aa83cf0ac21bc44ca456182aa00b42b04b7b8b4e0f521e7c155005a35cc1e7857b06b20cc409a8e4f1936042c5758ab90432270a1e7cd7302aa00b41e78cd50ac226aa1e7c155005a15844d5854507062dec1e7456186b2049c2898523069a108417085609ae71bac0aa4cf199aa15141e74c0b85b6362a0aac15511e127d66d285af0b5a30d40548b9282ab055447f472b87a60f541788b9082ab05540168331026a23dc4848903115a241c3028cf111fa15ec55c83a10e5623ec28c88f5082a13d458f84fb09a627d4605472b8a8a1caa678c9070a1a23ec604c69d19a90f3e5a083cf0b5d2cfe6ba85af0b5a1ce439d81c7094219f44174a958f46046a0aac15511e129562f086e482ab23fc4848155024e399c0aa812702161ba40168331026a14742128c09072e24cc5bd8c9b126105560aa88fe8d7b02845c84155921205547164659882a225210cc491099615ec54f8a770e761c44389867d14aa056a0aac6e902a9056e24883d908e22a541758415100105560aa8e670a3a10940168331026a390c604838f072e0e845bd89331262326c39585371c560d4c1a6815902b6065c59f819304ca085410c807d109e05dc32c892f0e5a1af415b415b8a6e24b409a815902b6065c0c9807b00fa28c40618179002e046c3168dcc981323f42bd8c0714ee1cec49c892d12621b6c38887130ce619f464d8a9514ab071c0ed882f0f26205c3d18a54952b0f6423885b105e230224e7c0411c1125a6179860b12d11cae67883a10af62bb464d85af14aa076c3d08c0a82ab05541a7802d069a0b8428984210ac335b41e341559c5a05540ad8159005a144c21088cd0dce141c2b98a950326158439582ab0c8a19ac39d8769872e24da35ec7690d7a19120aac1551c591c661cb88ee8a6327cc477415582b200b428984211c4e056c0ac8155119a01ec41e415582aa14c41a9809904d9055629881b3032100b66b983591aca00b41318523069635bc093812102aa383c2cf82e50d3e273c1128718939f098c2918155024e38d238ec2e50b3d00b638e894d005a22444e78955165e249a4e7c6eb1ae526461ac834d071e300c493483f81d603ec41f471d805a1c7444f89b71ae61bac4da8709070e1c8c2a986f1132d1c766df802d1ae6372446589ad1152074c4c889cf0dd6272c1c3854d140e0f6c39187270b6615f417882eb0e161c726e4cdbf005a35cc3758e5f02161bc4044cdc901120e1c44d889d1cd715ec64d40899b922d2c66a80889b9326ac6e4899e9cbf35cc0168dbf0dd635cc1ac834d071e177472f4e6981d603ec07f8829108e0e1c7244e5f9cbe1254378851d1c9210947348387145226ac2a386329cd3226c453889d0a8a18ca733c8bf180e22c26dfc02d1ae60d64093834d071e36fc4db88a903a60f541c38b129b7f35cc093852304d20d646a285130a1a00b46df889f132e398e37589b517a30e1c5e84dbf86b2049c1a6838f078e36fc018832e9c930f540e98e49113536fe07580fb105227cc518402d966e35cc3758e63136e23044da802d0e12268c3788997126a0e0c1cb8c4716960f4c54c8b410e6e153c1788dbe9cc735cc7318b1896372c6c4d04e639ae600b473185190dd60d647228e65071e0e5c1a68b7b126624c40858c9a9ccb1c245a08ab916f626541c18bb69cc700b47198d72805b35cc1ac8e2f01ee049c289802c9cc30e0c5284e5f8e6e1cec384857b1355397638a89269cb7252c493871515b1396607a883c9caf23f471fcc0711dd2b661318ad914ed35ce71f88f083a307446b94e3f9c7e23fa72ac1c1039e1df2729c397126939462d784710a72204a064c71108aa29dc31a83a101921b9235fc3a10d7d393e2bd887097ef12445fb46338af629dc6b88adf0b5a1c44389841908de18ca726c54d1c970e1c5a54e4999aa229a716c8ef1c5a222a723c89d180e223a720c77d18160bac1ec4e3f9c7e39044844e459356301c49e4e4391be301c4684e4191de23ec2868c0711f938fe4848c3d1c7b38dc66a89069c770fec2704e39838e16ba71bc69d120d00b61a7834d02ba) (ReplayFast.packedGroup 6 0x236e1af89bb139a19cc46d824313eb179c36c8c188637025c1af8623063611f4119829e83c70d7c09380b515ba296c0f149c1933627046ab8a8292df03dc50e88948ac31084016804706be053c5308add13ea26c44cb896f134610545a8810b0ac2058a4fac02d008e0d7c2108add012a053c4fa86ef1afd2a0e37589c293eb0d7c53089f506360a7c5378233046a209a530c0eb0242058a18dc35f060e0c6c0928a4f19e927d630f89b90c3e0d7c4fa4a39821637924fac9a502aa25c20a7c14f11fd278e61089349323371c27b414f829e23c242ace3d11f51dce51c80fd07e91ca62bd84f70db62b62333c2630c2a258c530440780da101c310844e82ab180c20a857b02a9025e036835f0c42299c228844f0816295c0908165017a293a04ac095012e0f1c6f4465f8c0610540aa443d9a6a1faa0aacdc3164902261798bfc808f00b4023894d01121bc44cb86eb136a05545e8889e82ab0d6407b88e1065e08e41148855024238a40b0408991fe011e023802d011225440aa83cf129627d4265857b09ee042c4c843cf86b2049c05a85031a8a0b8607581e381f60fd20aac8f101130554023802d029e0d6407580f701f603fc37582e103c60224085834d1a8a0e3c73442e19146266c6b289c283c7049c2818d4507e90556016814f06b202d43758e4502aa33543788e65072e24c20aac3830de2018c498414f829e395a064c0c91ca1053e093802d11de1c541cb814e808f00b4023894d02aa24d447f80f701fe227c4cb808b15d505564608155134624d438a839711fe078c6e48d5f0e721cdc37583d30b02161433c89b505e22d2c2aa832883c704d44c088ff072e1c5437589b50706357c39c85850e55055605a835911fd011e0aa81e3008e252c47880d701ee03fc44887731291011e0aa8047005a049c4788523069a0b841e783c683c705544a28047005a0cc449380b512962cf42bd8715026a30ac7278c9b08aa178408586790422058408d81bd1ca21e7a0aac1e3008e00b40aa80ff087a395a298c38111dd10f609389e3069905560f18047005a10f405a86f11c6e23f448388f702a910f637481e28873101c30e844883c7011c21c843d0a62078c498899f11f60e5c1c180f71c91078e01681270a06104c06b81e301ee148c121865e887b10e4023843d0dd6395a21ec02d024e140c37581e38bba10840938e2d01ea03a41fa834d069e23bc170821518420f1c46681e302ca28b448084370879197e32f88c91aca221a32fc6050dde17a436f8e1e8873011c21c802d016a14c66df80639c8a33c40318e648873011c375802d11de301c47e80b5824e02060b18161016a293a023c04701010996298888a808f011c1ac802d11f623bc1cb8c0711fa049c28086e90ae62d0448342019c9a241a0aac7090af62d2c2a4853b1abe35ac35f86791446076c1ed814d815616c2023c35911e2011c0a68359005a23bc38a8397180e1ce45a388fc829f2d1c39c4047808e02061ac88f0808f011c1ac8e3e808f0d6402388fc80c70e5c499404786b200b4093804711162d1c50e4047805a0d6409388ad0c0a1774711804703c6057c024815515ba104c21c814f120a0f3c1a98243050217ac174866b0d92233432e8900808f00b42ee8e2306b2049c45686051bb6140c2098047029e2414100806303de026c333835304ca0fd4516890108162e74466406382be01a421f89cf0872018c41e826506a60b5c17286cd0d921d9c32f87290cc20202100c359005a049c45686050a06104c0a78905008e1774711821d0402057c0de81ef01360afc51688ef0e2a0e5c39b873907b20f54466866b0cf20ba41788e3717da19842a18d890d9108061ac8049087e273c21c827f0506090c1748353119a0b941004667837a0e3c05d82dd07aa23345418e368b3315dc63e443d8bb6199c2cc843c879f06e428042018d921b34330876682ab10fc56e414f8ce617942f586d904862c445e1402d829e00b40aa8957079e26b44db89091c6614644d084cb0402035c07b8aef115108060aa814f12120d7c10081211aaa0cba100c155029e24241af802d12ae0f3c719806d02ba053c0aa835f005a255c1e789091c6601b462c8201069931661af8c589c5720cc3404e2789a6031427c4205840a17a21e7c9b7024e143428989a1084224241e788a916022872678c57b19e108060d78201078d384e1c0888a9aff35fc4dd4e0f801201845d782ff045e37f612f82948ac303ec52d8854829f053c68885609b930e1c575c6eb1369158647f814f829e34242b0414f8ac20554575810b024e04840a7835f1c6614646e44de586be372659f8e6b065e08941198844967f0cbc1128233106d2bae2b08b3f02aa2bac6e4857b0a322654036835f18b222742a386eb1c9626aa6e4c06d0a320d7c62c8de50dd6372450e8cf1114d37964ca8a1d1139316607b8dfc967f15847198aeb82aa0d7c016850d0a260d3421083cf16020e3c57587390e2a24c2575caeb0e721c5449c4aeb8e721cec38a8495111e24ac2a38b3e879f03dc1e74561805a158457585730af6252c09385130842141a575c561005a2544575810b024e252c6f289490a3231644a14de59936252a592c4f50db61b7c39c8de50bd12bae2b0815506be2bac5924baf80c203d4704815d03c6026a592ce5d0e7115865d7802d1c1e)) (q (ReplayFast.packedGroup 6 0x25b46e640638192056c1ce836900c6265455c899e81930c6c06488bd0dd60f3a064c15b04020e74064893104eb1c545a48a44840313bc18d815b073a032409a844f06d21bbc23e84b50ae60804277844f1bee09d44b8405d8042017213ac57f0ae60e74277827517e20ce225ac9c312720e0c66a447d873a1cc21b4c6eb0635080620e85050216080213ac4930496091c1b485a70b4a0f6417882751c310da66ba83690f1e0cf426f86e31c750c6e61e885484030ce419e82430dba1cdc33585f882b700b425a892306360e0c48540c9840203240a7c6f111fd0326100850d0a320324016815b128a243445988911296250c0a7857b03a2274c53b8a910e7611f408c833b059e152c417415b8402146428680c9005a12ec0ad88b9115e22fc45b857b073a074c24c86dd067627541ec81d108e20b0c417415b805a08042868519019212ec35f81d3112e15ec1ce8a4b09321b6c388871302b5225e1ce89f31265056e27a815b0e7512ee4468887112e227444a839d0af612ec4b489d51ae229dc548873b0e221c4c48c833a840308044a680c9113e265c73188fe8403032410088911292247c4aa808b124d247e37588f088fb1ce46c88a910e7616b468f87110e260cec250847c922f39344914265838e36f2100c0c9005a09944888201073a248c1c3831a84030804724838719412446697888a84cb032413248c196a61cda132c6eb096a0e7413244b5805a3662064c02d026a05fc064850d096a260448d88c1129a268c1ce8911136a2d042c2893507062a6c39544b58192143401684b5121a252c4888955029e2ae225ac0c90a1a00b44888917115e22fc464857b0969245e48b895112de15ec1ce81e313aa2ae453b8d7115221cec4c687110e26247c19d496f8a1a1a124a8c50d0d7d245e47689170af612d4483491f92d22466125885103b6056a48bc50d11f9244637480c88d7f2464603890a81930324217cd1111fd052e37588fe8193032445988bd02960f3e4648a8d19a9052e37588ad019300b4064890d029e0324684814a819300b404b80c9005a052c2178513079e245c4ca857b0dd612d44cf43cf885e144c2128135079e1a1637789a4885f03dc28e842f122e1bac4cf870911ba0cbc11c8229108a048c06a893102d20c841c18378885f1bac37789bd0e5233520a5c8f1029610bc47d8513084a177431988fc885f23ec217860f11e910be0a58c3d0de623dc47a89070e1215145dc8b410e6e35d42bb857f0cd618bc1d08831120a12841fc861115ce10ba1d0c709170e2b1a10cc7790f3603920a5c02d026a052c212851307420f3c10c899a8b5311bc27043cf843218ca1d0c3cf134d052e505802d11da147427781350296240a1b4cd75033a1e3c3be86850f42000408e40c9819200b46888368873f02a45c841e3849e18146c88dbb1b662e12064c02d06d20324684414d814e05320a7c3a7124d032606481e3118503260a785dd005a04d42d484ef0af6147421286bf073a0e841cf8913122e132c5498e4f08322fdc3fb87fd03b61e9406446bf8b5213bc28e814f005a1afa3b9c33b067a045c4f846bf884a177431989170bba1094319897b0af6126436e86db12d20cec27a873b133a090c209866b0c2e17ca319ce4f14ee124420c87110e2618cc3fb8543102516a60168097029e00b41b486ef1a321dcc2d4899519aa1bac4d545a98bba144c6fb8c6d07aa0f4c35f81db05e61e5c488897b12d61e3c42885a90866014413a84df0675244666a88db8dd626f2428c4990e761c4424a8bce857f0afc13547738dd61ca2398c499168218e2394c9bd0e3b0e0c49b46858ee2137c267833d018a138a0aac8e9070623420a7c02d029e13bc2bd851d084a05544c388c512a2266c48f839d093218cc4b486dd0e221c4c2a1873b067611f6125880082ab00b423e81548ac31b9439885e688fb00b40a781350af6025c10c88af117a126436e833b1c9e178c39d42198af629dc6b88a910db627fc27b8219122d053e0168369029e1bbc4dc414f805a053c1e789430a26252a1e7c135079e144c48c88bf089f18141ce814a879f244445b839d1416052a0a7c02d029e0da218dc91719aa248a0f1c02d0dde0da20a7c02d029e055648688b3049e15b4493414f8dde230c0168097005a04d4303891d0297093c4ff8dbb13ba0c9454884950cfa15fc08e879f0f46137c3c982f10041025e1ce83971215011e1af81271a0602d452d87728083178c357402d9652053c3788041129a011c1af814f005a025c1e78e5a812f01044a6804706be00b44a8809700da250c210815515ba252a04bc02d008e0d7c0a78a61008225444a6885103c6108c4a5857b0cbe250c18d809711b501060a7804706be00b4227804100ce1bc40a583cf04c629ac6b7871d0135052e023844f00ce053c1af802d029603ac0908a4f02c1052e0168047089e01b42108add029e1bbc4d7806d00ce0184020814b0af60d7c23e899b0cbe25aa23eca6b071e11f4601893888fb15ec1af865f0fd625bc51c8a5a829701841af883714b6052c59f444f829e011c01686f10ac20d7c5308667135e0d7c13183cf0a46042c53086670e522692022c35f14c2113c23e835f0d0a299c205804507e515862b0802d008e0d7c0a78a61012a078c2118097063627044d989e3136127064d289c10af6) (ReplayFast.packedGroup 6 0x296c17048218a222b723f1c8951182235a3d5c623146518ce45088c111c518c61c38a0c8a57132c638403d860e219c14b402f805e00f431841738a56133c0b945a98b5208b41128233103116a6455823904522082064c1210699001e00388ff15d6001c39783cb019200b443d8e5313021c2439b89350706312c5a5872107a60f5429f890f0a87029c207c2c713cd0ca60ea878e8193001c47f8aeb07961cbc016800710f603243848737126a0e0c5a58c4b18da341c194872084f715b455387368193394c003c72f079600b4064840f105621a447b827b116607641ea863301c2036c07185a9000e150c26d820904161f8c372427b87961cbc016882b10d2076447b840f120e0324139897b122e22cc1ec87ab1b5e09ec1788147028a036c4b988e1185623ba459c82b0e3118ce0ec83d510aa22ca2d4c6330b5216ca459c1d90b320f640a38a971166151c2a187e3128a1ce42bf899a91672c1c319482b881e328a3dbc82b114d103e3db8c08807300e420747b78a8a1c2448c81d9136218cc2a2870903b21ce45d087370f6e22cc2d9862f05d611cc5f649198e5e0f2c016891881931cbc1e580c88f570bc417587aa922f038c63442118cba1b3a064c02d190a245c10880c913630e5c5e9482b8202211a064c2731366076406487090a8a18ce39c8577092618ca064c1d904e6263447480c907aa08b42a385430a7226dc39b8a770e720f644a2857f1336028c0a3814501ae038c06d84db065e26c41ab838b12460c842b686e5041e2c3431a882a8423096410849b580b2183c1414259872e09623b3c397127908460168c850ece26cc0ec89b50422151c72580c8936b232445c87090a8a1ce42bb8632842326d44fc87b705d20bc417581d910aa26dc39b866b04220e0c4e0893a842321544db87390afe1e4c3ef80c90716150c10849c18a8a2ee43238d890d9526de38480c90a861f8a4dac1d9136a232445c870917721ce43258577128926d60ec8a4a9367220c48cce6110d9245e4838e6111dd18ce31989188d7f1b7436d89170676205c35f873a8aaf155c58349a786ae32523d5c85519961eac36e8d4e932f03bc4cb499b90aa269a4cbc10100351eae26f8cca819307642cc88550b6603242528944819307642cc8855019218cc2d988b301c228dc6378147085a1eaa064c1d90b5e15ec2d98633116616641ec885507aa16a439b86a701920b1c720878f0ff21e843ed899b00b2183c5fd838b0c6a265a4cdc8550f1e1eac22b846f0e62105c4cd45a98db616a43f149b18fba1f7c3d087770ef6047c1918cda934f1f8c64089e68fc71c54388871307161f8c40447ab8966203440588130f1a1c4433d42118e6e0764633857f0f261eac3be87a10f1e15ec2cc8bed1ada18d4108817117b20c84193811f179205024d1c2491791266e30284e709c22f2436f8afe932f08440a3814504fe047c071895c928b0f6417b8944930f2d7c270497b83b223dc0708547193a139c31985b31c8211bc3f88cea92e71a840ec85af0af616cc24f86330b3223dc38d83d50f6e22cc17482eb1c8223343c987a10cc21eac3ef817107161c5439b866b0d9225cc08f832118a925ce0ec814500b228b447a496f8c5e20024b6c39710d925a616685e690231e244084957995e0512194c47b0c5e14fc1944951899a133c0b8494d8a8612942d9494590920f6425a857f182d24660648736922f1b6c3888c8691c3238453b8737023e0b1c5e648e18a861c444178bff058e1e9461d873a913f1c4c2bb8738805b00b458a802d136e255c44f8b1b1395227e0168b20829f03ac07d882480c7018c5a8414b80ae27c2031c7f7083100b6016814f005a052c4a68063132e26d45e8889f11fe0d9407b88b711c124363398972829700b40a543cf841e1b92016c3cf0de200b447846bf859e20ba016c3cf0de200b4486890711da38dc35f490d8dd20f3e0318c85079e25244cf8e4d113623ec3cc88dc879f3214031802d079d126668e88cc879f12644868b37122e151c139813517a20f3c48386e306ca08b444884e2922f2f44474490d922e2432448c0d7065d126624c8891146a23c407b832f045a234a45bc22d065d1e661b288c0893312643cc88b6918308b41a048b79c7a08b4430c32f10a303dc697479986ca38f224cc889119a126407b832f119a08d44de815519a912661b288cc879f0e7442a83cf073a22cc319833b0f32074c69383d9093216ca1e7c39d0af60f3c430479986761e6419e46338afe38e2064c3d90b660b1c0644499858603221e7c39d10aa15ec24c863313aa393c39d81db082a0b3c1e788509167076c1ec88af815616ca44bc6eb11f918ce1ce857b0c66393c39d8a910bc60cea3ccc8550f32138c36d8b990e6e1e8c16787928f332154062811d0f3e1e8c3cc879301ca0b3c01488c090ab1254249873a80c7018c217480f8c0e105464145a789a214b2031c5a71676018a24cc57b073a126436e86db0e221c4c19d89d509ea1cec2d882cf0bc61cc63f2867f100220ec25387808b4f169c031802d1b3a1bc4483869d0d7f1c241ce8b4b16f612622d3c6e900c512ee33989f4896b2b1c4178736889f1cec39c8713158d0f3e39d87390cee316c417436981f6309a18dc24f0c0a17ac5048413101d018e0318b3684030b0c163815b8bae0cea064c0ab011e))) (q (q (ReplayFast.packedGroup 6 0x21fe4bd88b090430d6456d47e386760cf412a825316091f2e2a788308f5715ec3e5476988e235442d8463b95322d2c23d85250c7518c631785d78ba61792268c11509a109ee380827a89a3303457e43c789a213da1b9c4b90cc632c2170c1150bae2dfc19c421b81fa37ba0aac03f07e5052e3bc8a94820f01440a540f3820e03cc421409588f60dca022c821118900f665086f5007a2f4400385a30e121bd439783cb012a086c0aa82e1068208a411c8631008a03240908129078e148a022c709185e01145184631871e0e5c4e142e18e1230bc170888e82ab30bc0aa89d511a1086e07b80eb01f6222441482670452086a04ac939072e0e0c62388e0807b1bd41e7872f079621fc44180951312219430c82631ade00f2170c397008b0e0c0ba402f9942266c37789b30dea001c1e789b70c621774022848f05c2108c01780450dea001c2d18c2f1abe1f8c4d2844f0ed22352022c6f511b222e445883970706150a017c7ab0a36188c01780448c6318c465149b393661bbc39449b38dde26dc4d986f5000e168c4e649d5872e05d24e6cc2f02ea0e3c1cb888f11a20d0411c82291387032451849c181420a0a4d9c9b3136f1c54384893c936718c44de499b9106262454388750dea23644b6854293131bd454387090c6221d400385a312da05d24bdc35715e125161ab8d248baf1c042eb8afc921b143c21040898dea022246cc6f511b1239649c893719ae24aa33bc6eb12010ff61fe84e682b719dc125815a834b06940d18a910679238642a893911aa1c5439c48d98d42022437586a1187a0222282c8fd120623d4093850491ab0f541e980a711c121ee265887a86371c1418d404580da011243dc6d519b112d642a84b4909319bc6d547738e0e1dca2abc7090aad1cc624a873083c71bfc0f140458de20112407c703101d1f161398c8e8ecf37a456146bf875a2f6a247c38713350e7e247839e85c30d6417044bb8dfa12ea319c6fd121900c60db80308bff002470245f78e0617fa2a8c3650c6514ae0048bae88fb1d646cf40c986b20322227c7030a550f660fc8d8e871703dc60242db86c60d02096c2db1b89040e1cb8c8a819f182c14040cd808604b404d4089819a0f3c4e3898d0112241c3b389b7019e248c22785f701c6040c08a8afd13a61b7426f85850e6e19dc3c74103931a1d9c22785f701c615444db80070b46040c089813710921e3c58287930fb6137c40f838b06761c54107847d0dca13342c34103931a26dc1ec844f0bee038c1398339067a090c19184df02061f0c17782568aa30f5470a8329026e137c19e444f936e001c2d181cb01c21f14424811502261e4c40f8c4f0e72113c2a88b068bef26dc00385a30bee070c65445f78d7e25ea1ecc6730bfa2f0c4ed86dd0db60954129833d160a044c0718817105d033e04480cd138e0f3c3b3813506ae23544e18263069e042c472810309de033c43d410387b2070c4e189b7131a001c4d581030e721cec22788d90db619ac40b841b0bee286409e89771bfe128c21941039356270c4c685a3020625dc30489450e6e1ab451086ae928b270c3358a191379239617488e9045a0a5419780491be5235606689c7184224f23e2c1cb01c205021e7c0cd120e022406689c711060d941e787c5114e03dc43dc32f045a23a23e2c38112790f3e43d892311060d943b3898d000e168c1e983d51c2a0bdc474822d0682229c0e08e550f261e843e2881f079e19cc2fe8bc30e76243436e8713067a13cc2c343cf84e624f438a8a450ada0c845cc83cf04ad21ee44183650ece263400382e11356132c1e983d505ee0bbc474822d0682229c0e0887b0e6e20bc448881690f719ac33989c304c6167a066c0cd1312022413989b3128a150e3848737000e168c2a183d3058e23522a1c70916821cdc1e983d50b0a150a066c709011203344d98c2f16821cdc5c3866b0cde19dc4db89c101c621ec6d688e50486098c476833906760c8c58248e59432240243dc9b3019a1c2439b887b185e2d045c3866f0cee26dc4e080d7011209cc0aa822d065e0d5c3778709185e2d045c387370cde19dc4db89c101c62f0c48e88e50a7e160c38f878f0d4a137c1ec8137067927066208c3f144526de0ea8dd6936702241c7839717a2025c477888f11a20d5c116832f100a32324d8c10b16a10336044825917a203344cd887b8e1221ec39b499b870638dc0aa8799111d21ee43d8720819b0964384887510da0e0c06645578e221c4c2ab497b8e6e1ce433b88148aaf1b6c2ab496f8b4605d2066cb4b170e14fc1e983d5186a2bd2044ccb301121c2406688c7128a2d2c6368a990a9e14fc4bd896f0e6d05d60ba873893032f7c0a240cd819a22b437788c2819b0bcc4c080cd16ee0f4a066c39701992606179871d0ed20f4a4bdc397127525ce1cb88b0811302244b986ef120925ce61080cc928b0e0c49d4089937a1c74044491981ee0582044c9bb1186022449b490f8cca195c5f048e58cde2b1c40981130f86239419e432983860ca2472c3390646095a470c1a1172123060e18cc2916732f465b47b7914e03bc3db487b8d4a0f4a395c059050105d663683d503421caa094c12902ea03523d5c51b00da1eac0b181270845219e033816690571c2439b48218e1218c445188c111c90f1e13483c685c3144409380b51042) (ReplayFast.packedGroup 6 0x155c2b984c31936042c09b834d15da14dc36985d1025e147c30287a70dde09620ecc04303ab1a1447e41cb8086075405881d90dd623dc0e588ec83b3263449181cb839607620eac04316fa1c6403c80070e36072c3e2820d0386075437783d306de179c164891c8bcf010c4d2412f8e961d242b9866b09ee2f7c2f34043808604bc0b8cc3d120d04be021837300861c6c0e5820d02e21242021c6eb19420bbc377812f008605c62c88df10f9a1d5c65f86910b22348c06681cb0f8a06f44fb853714ba24a2021c6eb0086248c4c681cb02e224f2021c04305df1bbc03c83d507a60dbc0e181d513762b2404b82ef19c9010e377812f00f21bbc6f881cb008504be38c89ae80871d5c65f8a7d00862aa438b40438d2216443ab84ef0842141c02181b7013604bc450484f81c234f2426c3c30aad1f363e68506902b141c21d84208397072c3e247cd921a1402268c70709a10f160d783c48f9701ac22647a780f20f4c17487290e42191c367861d12011ca638788ee8e2f1d5c25e85911bf51b4e1b786d90ba61c8c3e58720841b1244106837380f20f540e1837289231c6447f437380f20f4c47b86d3120908362d18079000e083447e8b7d07aa0f4c1b781c303aa0b24476420d911613bc106432980f20f541e981c303aa279a106c75714fa16441e58729197e08343448691109a0f144f281b306e6359c42041d9822a01e464d8afd06720f541e983230586070c0ea81d918a60ca222ccc990a3e172a164c11509a2215c19c8491098e0b0c45a420d8e1e01e419086fb067a0cec698837906ee05c41b7810f0592083422c87cc82e30c8437d8079067a0cec69883d507a6043c09b82c303aa0ca43c087a70e2e0de40b889510a4e138a3e2c07907a91ca603c83cb127a24cc4968719126a0f541e981bd03861b4c49d8757197e1ca453e82e5036627bc42747298b221d1c447868906e624a429a892e8e3301e44fc43738ad2327a097c9e513ee15741b98689025d1b4e04b836f15e9150e59089ca892717f42f3448d9c2623ba243c66b1775103e32182df09390f3e26684e280f301e465a40b1912e26aa03cc00701622424058807911fe398405888ee8727124c243407981621a740588079120a23dc1e783db06de2b2404b8813065202c41c988ee879f02c448282c5079e0e5447743cf816223dc2a140798162212c1c787570aae352453e874b0e92024426188fd0ae61a3434483fd12062f8420a88f5081e0f6c50a81bd111615a403c8a73079e1f14456440f85d22404466865d0c3a23ca107c4df041e1b921b9c9e50ad227da058c0b105ef001c58c40b1871e103c5e98393072a02c438783831a2e1c8a058c70f070602c417b81cb03aa0dcc1b78ac9012e34aa1b9c1bd026a135c45287230a6e01cc4738373118d0bde1c183db01621c3c1c1836f0e461c842a78bef05ee1924695437386ae20141168997065d02c638783831752135c09a87570aae29f43a587491a9215cc34686891c06022c39187210a6e191c24380b107b606f403989410a3e0dcc44e8887134e326a1b9c1bd09862ea42468c9b021604dc1a68a4706ae0fdc4558373117512360488df9117e01e41e74487892221c44bf40b18986135c24381f5016222744518899089e123445084051129121e04e86a1090d155e3ab874b0e9216546f5440f881e2f4c1c88e611235103e1c78bd307060e4c1ca83910116244c44685431242233c3ab874b0e9235242ca840e8a87025c1b78ac915ea3414511440f909a1a443448bb30136210403b866313f50f3e18383ce87fb1be4438420f8da6083c19f432781c60ff212cc357118505d62b9885682070dbc391872716aa1c2c23b877a812f153c6e940078a86025c37a825907aa070c0e583d3014e040c20780070b4624f438a87370e720b1c0ba88c10652036c07187770f4e0c9c5ee83788a87025c37a825907aa070c0de83d3014e040c20788d909ae04d43848b4b0e6e14dc163848780e6279a207cc2f0e1226320bac8550dea155c40a873882071bd400388d90dd6040c57088ee812f05d437580970e510f3e03580c082eb14c437a800711b238dc081c5431209025e37386ef1c6d01161c38906807322b4466861f0cba08c418782bd173a00be2438038805b05d401e8cc117a200b404b802f008900b61e7802d0b4625cc08140978e12103c38486f512de00b2017c397012e00bc477440f8dea30ba1e7c6f511b209cc1e78719131a0f4c1ea80a7127a1c5439b8c35081d1c661e7871882071c2446c8bd102051c663848bd104e6236401685a302050f3e37a83cf007a01141c78397073a242c468835f1bd2289c0338a6a808b00f402286e71511011602281758dce00f2022c875005a168c441888912da0112081c6f5020500f64cc88b9114223644dd802d007a1d7438c403d805a22e401e89bd0e3a05d245ccbd10cee26f22a1c75d0a8521fe481841d11f905d62d187090dea21545a0873702ea0f4a3eac53f1a191c662b58bf311c5150e445856b192d0bee375890482eb0b1c46a41038e6e0f4c1ea82c7014e30d417d87d503bd011638486f511b205d42a1403d82061c62017c397127a0e3c1ac803d005e21fc022402d8dea1cbc1e5802d000e21da01ec359005e00f2444cbd111051c6638c8097072e24c41cb838f12da0d64017803d1272)) (q (ReplayFast.packedGroup 6 0x1a1c32246198c321d7c18c86530d0e1b1a51ac9eb02c928ce02384211a05289650e83e9076e27aa510c96300ce26ba50fc9af07dd221e1dd8886943b0d741f583f1063a26ba50cc53712c928564d3874a9307260c4e1428d84860a3460d833a94170d9c1f1835113cd280e33985fd082a2ab42ee49f986be258a4fbc125013527d608a8a44918b099c46289f396ca0d2a4ecc413083a27644d4484b862e2d620c1c84b030513ae42584ea912f212c44b46c390961b0a320c84b0c811026425840893df212c6c5415590960552008c84b00212546425895093d7212c70b4935909624d24f3c84b149127964258d6888fb212c23e469790961a5a4f1c84b1af1277e4258baa9307212c4c147ff90961ffa4edc84b19a50a8e42582a28af3212c2bc49d5909633ca4e6c84b183d270e4258c0e9373212c57d43f390960fca232c84b08c926ce4258a5688cf212c233445f9096117a4d7c84b16c102ee42580ba8787212c1e149a7909629c24cdc84b14d526464258bb2931b212c55149899096280a04dc84b013525fe2a2872692f7105c63d49738afe30d42d748b58dd620f23e5c007116a2112392c62309821f2a2eec4150c0619cc2fb810b1bc618ca207cb070e490b662ee82d8802b177400a423f8bba103a097c23f025d25be6f0812e902b177440a427b84f604ba170c2e1025d25164a2812e92db25ec097496395e204ba4adcbc7025d199e333812e92af351409749519a2a04ba4a0ca1f025d24e650c812e926b2934097492d9c1a04ba494ce07025d167e2cf812e923717746054913951604ba486c5dd1b59242e550812e9207351c09748ff92c604ba3ffc7ff025d23ce584812e86fb0df409748e798ea04ba470ccbb025d0ece1d9812e8af315e409748cf972a04ba462cc49025d23062ee8a0a917f2a3c09748b9957604ba45bca5f025d09a6134812e84c3098409745ed8bda04ba12ec25d025d099e133812e883b1074097468f8d1e04ba34cc699025d1a4e349812e8d0f1a1c097426384c604ba30cc619025d185630a812e8c37186c09746278bba189a309c613025d185e30b812e88d71774235426f8bba09ba136c5dd04d912762ee849c84e3177413845f98bf204ba2f9c5f3025d17c62f8812e8beb17d409745ef8bde04ba34dc5dd0d351a36346812e8847177421146258bba1892210c5dd084118a64ef812e8c231844097453f8bba18a224bc3ed07d60c2c1b543cf8a7e0f3a241c483092d028e13e80a304fd19ee02c8bc0848301644da82410cf609fa45ac6ed104d22ae0eb895690b72cbc414484b90961bbc42d402d800e00b20dac019055d034606881b491470e144f5489996c60582275c06d024e22245298e1689d313a42758166912f385c0a98a52880f1464203488d80da0d9c14f48898a262d6a443c7591c4121d60308d5a80f3096c03c46c38eb20c4c36148558e1a14ec38f415b875a056a429c715144920ee33f883b0aee15fc39888010a9216cc0eb87808d870fb466986910d8e1b2c3a68573093e1b0c5ba85b0909b14dc41cc647174120860e48da0837f044c0df81408cf70b0c3cb45278a8e1bec0708147028228dc60a8b070b5e149c21680a50226008c23783ff0fda201c3c6876f0b120eb433d45278a8e2be20c1c3f107d60ee4524416f8eb21d22063c6f1007900561ac8015024229d41a640958e1e0e0c1c883210df60cf41bc816f07aa1c8439180c70a4e060c04a464195f6026c03b8641040d203e328865b001d1f3601483fe8f8b075c02985b301560a0a38cc60f0df2093c20a880f041a2d0c2f5857d0dc217542e98db3067e0b4408b871889b7136c372404780da143402341b58a6606d23d3c2ed05ea1e4a3a2c1230a051cae1dd88208e332c7c511878f09421dc402884328e2f35046a14025804a03143bb411d867e0cec0d3811c881310242018df48d7b241c1c2888a8d0b1be447e423f847e08542cf46818dfe2642126c675049a17aa31dc0570c630bd41404275874e09d22f3c7151a25175e3a4855785ba191228fc70f0dc9131e08a84cb09f2215c19f8afd048e093c12581ab17ee10640298be90fed12561908d311b9d1246071895a88b3181c395439785ea0bb4511439389821b321b9c39707061c2437a8b410e6e0f4c54c86a50c750d5e2bd84fa86531bc44344307833e1af217bc7210e4611ec318883085df19b42eb42c981c2361a12cc4f709ea04645fb42118c3e0842106c6f9082a180c2f441d986aa0d2a0e5c49510721a020e1c65b0d9d040e08a89aa80f3089c14b404390061c345b5401386ae22da008c9fb00ee026a003c011187a001c71b8011996a001c1c18bd280130c1c18780110012004c40c40078086001c48482f70087010c65a82ef06e5010e38c80431a221242021c04303b21be465a83930f8a070c0de87190396001c26b81350eae040c64d83fd026e104c576853700f204bc6628b3110b6147c4a0884c825f26e4377890280f3076437c8cb50f8a04d400380430e3206f40e183930eae040c64d813700f204ba081c36f09ae15cc2638459103e14dc081407983961d5c03c86f907a60ba402183930f8a06f435084d7026a2bb429b86d308b201cc2b987450652113c67385fb0d9a130c25e8853109904be3ab8cb503b21be402183930f8a06f435084cb0396135c09a8ba90e96) (ReplayFast.packedGroup 6 0x2a4408c81170db61c4c388866b067613d412182cf0826178c2f987310bf616b4042878d011e096441787830f9211d421a810700b6000c12b40858af61bec53b87130e761c444e9811915220cec16786db09ea178c39885ad048619ac20985f30bf62ae40428b57195e10d423a88010ede1ac4416864e96bb02a42d64085810a15ec53b873b16ae1b6c389871109ea1cc420c85ad0fee1fe4409883508f61ac433f4b5b8ec607f41f74b578af6053226cc2f109b12c561ad8319162a1d8c1f44b158ec62c5231ec1410c7a050a4afc77b12bd28be3bd881e92f71d8c51746c9822a044c3be8aa90ff225ea146c28d053d18c602986308bdb17b43644b53935e2d9c4ef45c58ec617125a4c7630745139e2a984e6968f204c7154b3f811622a21ecc0eb02420f6259dc12101d23824094809a81eb03d4074882486e726641b98a4b13412cd633987f30c66379c2f5404b85ea012c1414667925204843334b3198e623ea0fac1f501352c962c78a4890b3156c2b388588b2707b42c9842e8fc702743f14a1b8ae6286c2c8465f8af6197a58dc3bf134e279c0ff83f0962b26bc0ff818296230d841f483eb03da279a586c38516e5249624f892495a703dc56942dd835e0b72584c24f0c0a04545044b0593221b2a57dc1ed03fe026a57cc4bd08a12bd6261842e943f07dc1f645c58986171450f42dd85ba026a545c62315152bc62c8874a8e871b3c3a186c889ff11ec27f4ae38ab6239e2b3869689ff18bc4184373933218144a486e7133e0dcc49842698a36049c45c841d09fe09a447340b58df202d448489ad03f60d640938a4e8e2f024438b40b58df224244d6851101692b6e093835d03fa059403489af15b5217607f836302c102d65718359157a049c05a8d4101d6217254ac1f71399121625e86170a1e10745268a950ba211442428d3e949b1d8c0ff81ed1499102620e8ccf0c2e1022507cbc915d91fee3fd881e89f71fc440144f98ac61564420404f882a12a450784f909f6013c269857d0eee1df231ec0a115b1010e31e8042907718f441d45278c7a149a04ac63d01291c6631e87188f4f18f43d343978c7a0e5a17bc63d05ed125631e8494860f18f418346d38c7a1b4a4f6c63d13d91f8e31e87e2820f18f408348d58c7a2352577c63d1b2d20be31e882e8ee718f43b942658c7a0992575c63d172521ee31e887a95cf18f46184ae18c7a2ffa4f8c63d13e12b7631e8b56876318f41d842b18c7a0ac256cc63d18652b2e31e8cca958718f46484abb8c7a318a418c63d1061288e31e8a2288bb18f422e476f8c7a1dba3bdc63d0ef5204e31e8812901318f440447818c7a1e023c9c63d0f251e3e31e878e811f18f4047478d8c7a1e324aec63d12b9200e31e88028efb18f43be4aaf8c7a2f9a4b3c63d12cd1f9e31e87e6955b18f45864aa98c7a2c121dac63d07692a9e25c85d0943b256c1318ae5083d22d61318938834707fc4d7414b8346052a34bc0170032003c45a41e983d22872334c6e1066a17a2155c4bf089505f634b83e7077226bc03b82b5055619a4230848902fa0652551c51109f92a862a28bd4952f14445d248f7897e07fc217463d8c7a23da54ac41d0a1e1122547c59109f9239e28985930136273c25f8450881312f428a858d083a239c2048448951b107466740bd8b9602f42e34a8b897a1b3a544c6f50e69293604d898d0d1e1b32510c51b03fa1742293c1cd0a4d1f8e38287e28cbf1bf432f4a038dfa280a12cc70704b119ee303867a82b71c040ad41a58e02069231dc367144118a61b3862883d30d740f446018e0631c2126c60104991836306863a86af1bfc1ab48678c462932429c36710cd1d162898744909707e442545e78e02179a3b5c70110a513ae1ae84ea83070d6c0c1448f8e36123a3b2c61f171d086e28c821a8b47168c3b2451d8b461472290c5a30a4115be2d1856e8b9f168c3b544c58b461312264c5a30991126e2d1849a8b3b168c2ce442f8b9e10ba2e4c5c9085d17362e6842e8b97172c21745c78b8e10ba2e8c5d1085d07ee0fd842e83ff07fc21741e783ce10ba0f5c1eb085d07b60f6842e8b1b1634217455d8aba10ba2adc55b085d15662ac842e83fb07f421745098a1210ba288c511085d143e287842e8a37146c21745bf8b7e10ba2e0c5c1085d16ee2dd842e8b8b171421744c3898610ba2e1c5c3085d12fe25f842e897b12f421745b98b7210ba2dbc5b7085d164e2c9842e8b2b1654217458f8b1e10ba2c8c591085d12e625c842e8ac7158c21745698ad210ba2b3c567085d12de25b842e8eaf1d5c21745658aca10ba0fac1f5085d15ae2b5842e8b6b16d421747638ec610ba2dec5bd085d145e28b842e8ebb1d74217475b8eb610ba0fbc1f7085d1d863b0842e8a2b14542174a878d0e2aba541c41d0be929f63078cf694eb045427d4a4d86322932539cc6719de15245ae4a718b6616bc0558b4c94d712842a485b284f70e9c13d4a6186c60da252fc31306c623863ac88e0861b0c3417f809a944327ac12f8acb14a518a6510862893c3188c6a5451f8642147a433c1f910cd238623e83e903f2269a3ffc9e111c226343ff43d986b20f644d7834c94af278404d4a4d86ce2cd2525c61112dd289634687488e2f049438b41e9944a07a44c64745883a1d12524c68d0e8d28e628588b6946f))))) (q (q (q (ReplayFast.packedGroup 6 0x122e0fc847488ab26bc264880508bd0d2e09784eb08461464225835f097e26bc1a5444186be177a201c35f194d016e1af8d0b0a32188431184eb006a0a2414881550882100c10b82230916016c1dd880480b713ac02d81f913d626bc173866b137e269449b871508a9016e1af805b01f2020c42584d2891704bc1af81fd0c6633d427480f90ba21724041875b0b42212c23489af01361a6c173447f869218844cc421b884600fc01d822f11ba146410d863310a6112c23f84c8869300d41448291025e0d7c2f0848b0692177411b803b006e18942d58887024e26844ca865f03fa2d6c0b389af0b8a2d622eec035108a088c46e4349825e0d7c0908ae5069232944ca838f134224c432f8715162a2f0c4ce448b825e00d431486350916177441288870c4a18ee11888188b3b0eec1af874b07de16740fe45dd825e00d411182270c4a221c475448b8c6a18a409784211a06178401a848b106e088c46f448b8e5e18a409784211a0600d4144829106be18ec0fe85170c6633d407c848b08ca168432c85dd003519660fe8b5b0ec62bd44d7448b83fa00d4148812f06be088c113862516b61d8c4d784c30916174231dc12f06be197a31ac5e1006a0d7c01d8633025e00d411b8625110e08bc475812f006a08bc2108d0306be197c46f463383fa145c0b34629824203b42d545e1806a0a241af8d210bc21fac11188d68bc7300c28b45e1806a08bc46b45df94a628d22d5c35f14a627ac0ae4287806a0d7c1438067135e0d222d3c9050c3e24022cfc4150e0633a4300820d0bd606a436c867506f21e040b68d808ac301b428d8164806b00d42b08182887b10f441245618f5618ea2a6c4150c06152e37b8ce8862f0d1c1f3422580ce134a01ac035044a097c4f5835f062e0594033828b09a726bc1f34317844a097c4f5835f024a0d1c4f383e6853f27ac1af885313ee0582112c35f14160a5403389af0449041e2bd868081eb15cc6bb4035912e04bc1af81070a221d6c3b1851b0a2e1d842e1854d07ce0e3c4d7806716b20a5414f825b068e17ec0ae80d7006a134c1a780f5062e25ac4ce8a03134103d607a80e90e122f0c00d43179a7a0c5c454863311490d3e4d489ad180224ca18bcd3d0cb1041e44b812f06be152c08389e7062e282c0928e0b16a6096c145815d0a3a03f427b4107820e04bc2a5889706be0f9c4d783bb00ce168c14f86e70c49041e2a5812f112e0d7c18c810711c21d7c4d78067052a0a7c12d83470c3e1b040ae8b59006a13dc37983d905b60d3c42344f78842340c27b454b86be152c18c89e08a97152c2a6c31707c6266a2a5c4eb00da04bc44b83cb06be0f9c4468295077617ec31082430b461bac4d28c450af612ec48244f781da13c641b87eb0cbe2092269c9c7139625dc50189aa869f216c51842258c760f9a097c35f04c625440978225052904be097822580ce15e2097c9510c52098c1af8579012604bc4b683d9044a08cc55e83bb09a504be333826306be27e455e838f07760d3c11184f7025d0d3e131835f157a27e41dd834f02420e3c2bc809312a218a4269822f09e213de3358db511d613d639b871511a113c6131859e89a7119c34f859e88eb0d7c1f344578dce271a213c509151d101e0fd81eb01350f1e04a893a808f01b402384070846199a1e2c7470e960f0c17283c484b3145425e85d084af2b640a241d18e220c7a0c0c4bd0d8904663718aeb0b5d041e1b38800800715ec08c8003074e11d41fe893d0df615ec6b5800306661c24083878303020e9c1ce82590dc6152429d81d109e21b9412b863508320d5e3fc880283a30cfc2f184190fee1f6c1e38812820f11d400183a7020e153449e41078df611d400183a70af6169c00183af0af61bec3c183ad0dc61e3440585af039a16b40e884ef030211d41d3839d04b20d5c27a8b43066e1b7c2a584b308ae11cc3988ba10846109c2f4895511060d8c08342598af60ccc1d683af17ee17842ef85e30ac1074637d857b00060ccc1d683af0996151c1fe825909c21b8c2d6825708de20bc372418188ea000c1d3893d03a2000c1d683af0af61bec0c08d6a83a3000c1d3888f0de21094277851d09a6219423a857b03a2267c42b8c9b1106042c0f8891883a31f4400183a703a2151449844d390ca1f4423a8003075a15ec37d836306c21bc42698857089e220c2a2825889a71bec2bd8003066611d41d7899f117a21dc0e8860f00b204540a18145115613dc19f85ab09a610d401489f090cb000c1d3882d873a249a400c31907cd1f4600183a708ea15ec37d85a79ad624f2250c3631b950f1e31783890e41074600183ad075e0e742bd86fb174216bc37185ad0c5e2bac2508115078e288a0c0c7090af615345038d3903a22e842d681810c5e12842d38a228f570c144f547838006193e1d388ee884f000c2bd86fb0c9d096637184cb09c2109c12c473b945621bc1b088648dc72d742d7454b8cde2b1c3f284710b5a152c57546db8f1a1f42327c24f0c0a17842b083338dc60ccc27b45618ac20cfa2f0c57b0dbe095c27a4561930a158223ac003074e322a12bc6d90bc2115208cc003074e334447741078c06021466f85fd126e17ec5eb886d00da08d4203829f12920c644ce408591f621a445688f5080e240202dc06d0a32059a001c7ab0af61bec4e98a770e76) (q (ReplayFast.packedGroup 6 0x57407e88fb11b2382c4844035801201841af8905144e2332004c0390242049400489050b4e00d2004c009002613bc1af88d911f6011c20f88f51406256a01cc009002613bc1af813504e624a4211803911b2280c0424039802613bc494842300be09cc48285a701061bb401c408380da146c57c400980be004c1af890901f6090c12d8263107a04845318e0b069a23bc04e806703f605ec097838f0ac2145c0bf853111ea00ec47d84cb023624142618009144e041c04180c08237105437c8c390b3d041e48285a70012196c3a140fb86be348441e8a5b007e03c637688fa80bf017c076c6ed120101e61af887500f220f201ac35f001200d443a883c80cb0c34466405f80be23ec480803f824a0484085801309de0d7c05f806d0c42199c5338423107a08dc032803f053502fe37c84ef083e23d45fa895a80bf2b3c02f825f04b602fc076853106be222c097852b01e2026c094883c81db02fc02f825b04be004c277835f0a62222c4f7838b02c20574036851c817f23bc05f88fb14a232d205fc35f00be096c05f83c3025e019c477826304860e3c0098135066203b441e801d01fa058c28c88f50a9a03ec0b5814b0baa083207dc20d0dc21b641bc40ed86be017c12d80bf078604bc0e98067013a23bc009826304860e3c09a8331018603b406a8d0b02d223d42a680fb0afa046c3d1879307ae0b041ba86dd06f503ee50386e9120d02fe0098e3f1211017e02f835f184a0d7c690405f86be018405f88cd045e017c295848c817f0d7c07d835f0bfe0e3c00980bf1212178c477401386be07540c18513002610841318abc81f70f0c52088cc817f23ec0168908802702fc0ea815506be2b9412f814901d6041c0c1850d1662004c44540bf82aa075409385070372060c286821506be296c07d884508ca004c24d8829017e0f0a07dc1d5024e08540a8835f00c2086c2958217037a074c0ae80fb1115086e0ea835f04be2af210bc15103aa085c0aa4013842a151c0a881d50026060c286802d024e141c10d8a1b1211086e50d8b18830705540c181d5037a054410bc01319c5060e0aa81d5024e0d7c0b2806d00ce2af412f82630306026a10ac15503aa049c1af8511157a097c131817b149e026c2b08183837210845d2417b80ce07ec0b2415595a207520a8c01b11e2006c684414986be049c59d80d51aee06cc299817a80270d7c0938a5b003605240a8883f0026234a0a8c149003623c20a4c35f024e296c0a483810706054470988cd020e383c41e41518dd623a43db8012829323bc375848f127904be44580bf87163822032cce1017e0192063c6ef018d041e1af8abd04be2cea02fc2ff1bf900ee1af85fb0bfa180c4ba89710076289c46b403b807608c446b403b80c200d43f586ef04e600e409080ed01aa2c8c033835f007606cc14b803f84be026a01dc35f00120a2c6b7403586be096c03c8d6f0011006e01a801b051e0d7c14381510449006e1af803f157a00fc1af828913ce006c01a805f0882042c0908107029204bc06b803b08ca20dc2658e6b1616209442387550b3904be0a4805f0882048401a812f046a08dc41e412f80be0d7c0a4801b020e1104090810b007e04bc01a815510ce221c278822f0306237a0aac05f10a60d7c0b381f1037a0a7c01a8441024205240aa801b020e04bc211803f0512279c14e86250896127c264846108c6117c11782150b3a1d542d985470a8a229a10ac3b70d360ab41734149820e017c0978423007e0d7c14489e7053a006c26b8035001a085c11382150c46052414f8853076e3584173869b08c61044264844a829300fc1af828913ce0a7410a8623006a088c00d810700be1104085812f02920f9c1c783bb11d613a473589a8842b00d4113801b020e017c220810b007e0d7c14489e7053a04bc37b8625110e26945a88e6b1b09060e0c1865f137d060e7358978820f041c01a82270446238a083c03500be0d7c0fe8167007611040908827006a00ec090863a80bf00fc1af81071a42017a083c03f0036135c08388670a3a2c52083c035044e088c44b803f06be0a244f3829d025e189428d83e7071e0eec1a788eb18062a7c49d405f806a09cc02f85a91079017e02d8034807f00d41af825f050a27ac18b803e80b708cc11788cc807f097c4f5801b0b5600fc0c1803504b60e2c19683bb071e04bc48488ef0e2a2f0c4828b150ebe1af45288906807f00d412f89eb00bd006e02d8215003600fc42283d911f5017e1428474807f016c00d8a0513d600d4097835f007e00ec01b85ab053e049409389e70136108c14e805f068e2adc2e1851d0e4a086a00dc215006a04bc1af8a33020e006c01d822f0b56042c09289e7053a090c46f854d11ad085601a835f042a29bc4f3828987720d4200dc2890a2e041c314812f146600d4233883705220c6414282d90036282c52c843c8523041c144851706be0a741218629025e28cc41b87eb06be153408585ab194a13da144c1070c5204bc5198a0513d60d7c2208cf50216279c537829d0fd620dc121854c820f04bc51984230c5228144f5835f0a3229a467a89b313ce29ba02dc12f006a0d7c1488289069213ac3118423043611fc28c8d0b00b6112c220810b0696100c22a848b106e006c083882489171bc401a812f0446122c1c7890511d613a637b867309e9) (ReplayFast.packedGroup 6 0x93c30286fb120225640a489dd141217ac2ea85d3022a044c20283cd058a110422581d70276023c3eb8d28889729cc3fc8777082e053c56a4441929e1bec30289dd049e25640a485d5141204542f58405058a0ba44d2838f0db226ec3b183ed087a06f40fb8735114215cc18d850901be31cc0708aae887b093c37d86e1137e36cc19f838f022a2bc44d24427849e181437d8959029228242f586d90baa174c48081150226104c3918721134a101421e847b0ba61b643698831133214ec29284270e6a26fa21ec47b072e0dbc208c6f11331101622c80210c9904de09c8137029e2ec41628aa888071d6c58d8b1087eb26bc1f443d986421b921ebc06112c50f0e25e861714990e2e4b284988707198c24c4315862a12621c0c7570b221d32151c2a3093108e611c8498818f031c434437385d20dca193c0e315c230541938a2286e71b3c1a8c65d093103b607688fa869f00a455d430b897a0c2a189cbf309310a2637488fa84f7198424c4277960a126212cc00911d908c604a88ee82eb1884118888c815b093c2fd827b015a2efc6fb8277137e000c25e8289129e1d8c52681750a6e09644de80030ec62e8432382910d9d09662b38a870ab638420bac0030ec612f41ba82590b9a21f40ba8998851302b413b89bf04f21bc44804279807a266213bc0ad177e17ec127824312dd07463ac87fe82ef025449b40ad8c160d1c18983c704f6182c1898243049e17ec1a38ded0dda2674265860f0df609e413b82470496254c0e885f50be2104c3498699051215141fe8adf0ae615f44ec8b51161622040858117005227ac3bf89f10fea02741ff89a7013611b423b8479094e06ec4c5897f015a05dc0c288a485131a6434989530eb62764440834f0a360a244c541d1899627240e88a4512750cd611d84988627093c121831306e609ec2658313068e093c30586fb0bf6091c1258243066a1c240e88a4516a2104c2f9866b105a1cda19ac24f048617ec4b783348627093c12185fb12de09ec189876300060cd6377890886270d4412782430bf625bc13d83130931074638486fb066e0cd439b86e503a219fc3c8883280c704545e4806286271bbc189865d0d9e12f4001890886a3093c12185fb04f613bc20f85f4869314bc21743478dce330213dc60f049e090c1c083510486183c127860b068e0d2438485fb04f623921b9c6ed06e50e062fd8df7150626921a8c6e706a10dee6fb841d13490dd625e8a20869f146c2038405096e0d3c229435f8032003c00b83f486a325dc45c89aa869f10bc2ca89ce85131d6c2c782888697001c43e43478c1e17ec1a38971134a2efc20e868d0be50d264d689bf117225e21a3ca4b18ad0a361468296866708c424c432d8fca1aaa18fc8b504c627ca18bc1fd0eb60fba14ec51b0a2a0a72185c407085d03965768adf0052039217fc53b1b522152109c54904250b9e254881314461fdc20d873d0866008c0508a6d046d0b661e78a2f189d0b5e37a85850e710b062ea82491a350ab65ce84988557270c24c429f8d7a23ba12ac24f0e0a284450485d51551013e20a8d8d0e06307408a825304aa013a14ec8fb0537001c434429186261262147c2d70e910a2e3fc877c851323dc50a428786c607f43b083ea850b2cac24c42758616126212dc9990dd226f211bc4fb0801015602a8433015302a40a242358a1213f2119c183102508be004886883b7076c2d942278aee1fa20edc5250b61071e0e381db0f1d089629c84e08447138426784cd13d9086e168896883eb142413a41e783ce07d210bc8ed000623f210ac71504f507b625686b083d71d8450f41d593e20cfa0b4c60b0ce6093c0b4416b838a0ebc0b541d38a3607f40b341af86660cfa0c1c637063d05ee4eb8255073236ca02ec05d019d05ae08981a50afe06b201ec007007905a625d85730635058e0e28c7882ab15cc30041518e161c34401414f803e009c13f414b864a36da0a4c6fb0c0a2842097c325179504a61918ac31595046e39a8737075e161a083c54f18c903f63078c7e81f7273c44440698ec60fac07d83e8807f132c28d809300d200fc4fe816681f707b44c640eb812201ba030c2630c360182065c47708e610d205fc267016b185c54140998aee1c4c2cc8da50dc625cc575408589521f0424385ac8107132c2bd83b28103032c08a84d480f31d8c57d83ee80cb15cc217406186b60ee44d789e71689017e3118082808f163c2ad85cc807f026c4e781fb0556059420989b0806b0d64040400b826a031c1ac8c77164e0d64092834d06b231dc49f800b1cc22c4a005c1250a460d6463b81af0016049401a8957104a053c58e815c806b090c05a81b9035e232c092819901220264136800d006a25e438b80710a2205744d680d7041a105426588710ba6011a01ac51b0a0205840b289ad01ae012426586050502138c1798537139212f42e4400b86b20494075834d03660352004c90101e200fc01a801300120184333870300be0d7c00585fb0c4223d420a807911f6019426588d9033207ac0ae80d7089e0bbc02340798a2e03f40b14065806a002c31088f5002600240308667082a17ec381805f06be23ec26588d9017e242422782ef0352011c06b815d03f60f0c6b94047902e30fc01cc81318a1002e004800b00f20194004806106be00d402f809103d6))) (q (q (ReplayFast.packedGroup 6 0x52c2c8817b043f144418d41eb86c60a8a0a5c14b03d6087c416822a843f24fc0f5c14b064227fc0b4c39114f5052e0bd80f106c6030c0fe80230a22093c302822b071e0fbc1748281009205940858a0881e303c4478814b0186008c115838f02d22bc4484416982f6030c01185110df6052418d86d91425052e0bd80c3004614443b1875b120a05a448440f182f6030c011851104560e74484802b8b220c6a011ccb50296030c0bd8135049e181437d822b029217ac50486e10dbe069c011802b043e1e9c3d181eb082a047406280f083d708ac12786050df628240d381eb0bd605ec09a80c3043e0bb43c087fd05d207f41c7841709e612ec1f683e70eb60d8c484421f83d61ab4357864b085612c4408805c83d70bd410f40f1885213944ca86f111f900ae0bd8605049e04d40a5822b0df628240d381490baa1b8413f828105ea1e9c176877d0f461eec015811d00020882015c6fb0c0a093c0a585eb05020bb41158a09034e0bd43be82e904fe008c0a485d50db20e3c061817b022e13cc3bb8735029e00ac52380f1120226fc1b1831680471814127817b026a052c11586fb0bd628240d381eb0292175436c80c31296253c48a811709e61cd4011827f05020bd43f382b10eee053c015823a8047008c35686af0042192c0528db080470bd43f382b10eee053c011823b948e38720f5c39905e61abc14080a5085607ac02e414b851608ec0a58177129d052e11d828b02960f1c4a9414b84760f4414580c302f60dd428d814a86eb1bec302824f122a250c04a892a82970dd41e8828b0846030c25e861d0dda11241fb8c73049e181437d84cb029213940a7814b09c21f542a78aac86eb08ec1458373846223c211dc3d10516108c061817b049e181437d8373084e1d8c202823b145a146c25e8375089210e429b83f715be23ea202c0c305160f441b98405084f05ec06181fd0df61814127891512ea241428d83630dda26740a486e1067e042c0b080d701ee34f4452437393760dcc4804405868e05ea1e8c28b135223f41b9894b012a24ca1c6c99109310dce302817b018627741c7836300d10dc63b18a00853f12f430e86ce8517108c061817b049e181437d8c851356271c48a89770a3612f44de84390c3a267c228829f00922554140828b06e50d1e0fe836305e32d2424c429f8ec6132c48a89770a3612f41ba861d0a6e261a145c0c30eae08ac1ce89ca847723f448a88f4845718144ee41eb8f0a1df2061c24f0c0a1bec50481490bd627740d385d501860e640f58719022e13cc11582f305e20f443c68768845700841408777195e1df20f5c60513ba030c0a485d50dc2093c50481a70df617ac0bd813507320e7412781eb07a2071c13e80210f7208820f5c24f03d61e4c0478781103e1e8c3de87fd030e047420b8001085619c20f5c4d9014a015c0c387fb082d061e6ef85b081870a2c0f581490ba61b7c36c86e10c0a27741278a09034e1bec2f5817b026a126414f821d047608ac11e827d05b61e9c3d18187023a030c41e4187834e000c2798186853f0a7c24c828b03d605242e985d50dbe1b6430289dd049e28240d386fb0bd605ec09a8347080a000c08b84f3030e09f40108cc6830f0b1417a87a70fce1f7c1b881870d521f9442a852d0a7a0e320c3c5ad0b62061c57544058c0a09cc20282e9058a0bd43c087fd082e1094254853f0d56191c15e8ccd0bb510163e086af082e12bc3fe878900b90d1e1c7824f0c0a254c49d8457165e229412a8904853f07ac373829e85b709f405182c50db50a7e1458b3703d6126432e860513ba0e3c377829f0d86242415d88ee853f07ac377829e851707ac0a486d9196a2edc078c6ef01e107ae0f58677137a18144ee817b129e0e3c127860512020954450825b965e24da12ac2db0942087462641eb8cee05dc4de41e1857624da0bdc24f0c0a282434a86fb161205ec2f58959022605242ea89dd080a0b1419384170cf6016412d81eb160600ac12a417b8d2a07840bd824f0c0a1bec4ac8a09029217ac4ee85d504b718141278405058a044c12d84170fee1ff43b88781009a053c687425b858a044c12786050cf607ac09b86db07a22b520f5c0a715aa053c663417b849e18140bd8a090292277431881eb02261b642ea85d300b2116433d8137028e0bb456c8255005610d425186a91446150438f41e1868e07820f5c605049e18c437d8959029217ac50485d5080a105c08982ed0515078634a81e104b626f40f589bb0eba093c0a4843d079b15b449b425b83d6093c30286fb12b2277450481490bd6045408985d50ba61014162832704b6105a193c7f70ffa1dc43c0814f17d5096e4ee82c5137a26ec24c825b05e2075c255894f143216ca12dc24f1412044c12a8781064e096a0f5c24f0c0a1bec0f58959141205242f58631022a044c2ea840505da1df412a87f9009a105c13f84a9005610d20f5c60503d605ee179824f02f618c4010825483d726f44a78149049e181437d85eb0baa1b8412786050df6256419f8115080a1bec12786e1067e36cc1c785d50ec20ba417682f5155207ac1f688a1037a037a0f0c695049e181437d8427088225640a489dd141217ac31885d5022a044c20283cd05da1e9c3be8aa90f661fe4026814f082e09fc56a802b160610d40f086a9030e264a220c695084e) (ReplayFast.packedGroup 6 0x24ec24c8a3d165608b41f3899701de04041c78d3302fa0f244908b8b036e06e41908afd0ada0a344d48243087601bc51f40b9920a03cc4408149133a001c4a9813b08061bac4e3893b0e1e02e44d38bb90c8e12641168206817304ec05c80f3110205244ce800712a628f41f3414989ae04de0818904817324140a489c7037a04dc4a989db03ee07cc1828103186e15cc05c893b05be1c3c0afcbb90c8e370424c414981e6220438d8149000e28a448241498e5e04ec4a9875113b60ef44f1413b82760d84482407780ee126209dc953120a04de0798881000e040e378899c81f323540d5803881e724143cc849881731d3c3a389a70b9d029615a8498810319cc01140338e222ef2015c3210046093c30286fb15e62a6c4ff838f074a00cc04081350056029405080b9026e03cc07c8255120e1c3c2a28bb9119a16cc32386a30d86241207cc8a70e1e2edc2a28bb90d7a16cc351849914be2292079c081014a02e430280f311361bc444540f3849e0c844ff838f04aa03b205ccaf3166d02960198af3165e03e4127856d064227fc0198b2f00560e3c57980230cd602944838c450e91029604083630c0a1bec54d824f0ada0c8419f89ff074a00cc09a80a50a8e023c06b810b071e2bcc011832f159a08740de827d043e0b6a052c033014a1bac14440a5965e28a4483402b849e15b40158542811f2bb460a84e317321e8c3d08793103a1624371402b864227fc0b480810c0a093c019838f0ada2cbc01540818df618141278033064227fc1d2838f067e15b454d8af300460294442816901e6272c387808f029202042d280b90e3e18bc0e5805301562ec2040c115030e16cc0ed881d103615242a280810465023e1278605037a075c09d808f05021f5c17482fd07da1a842d140f3849e15b40528b208173093c31886a7095203ca052c0b90df618141278033064227fc1d2838f15362bcc011866b02be21bc050816f014a040c44140a58df615b454d870f065221dc2a28bb90b6618bc35180a5039505be302824f15e61bec54d832113fe0e9405c815f014221bc019838f067e15b4011866b050205bc15887810f4205ec43b8b990306072c570821f8d4e16ca0bdc15f065105be17a88810eb21d342b9814c81432bac05080a70501057e37d8605049e00cc19089ff074a0e3c19f8a9b15e6008c335815f0e9a15cc0b78149849e0e942d8847103d60524047878d0fae202c25980591a51057e19089ff071e008c3358bbb00661bec1278605064227fc1d2838f067e2a6c579802302be2cdc3ac816f0b5e05240bd8545138d05ee302832113fe00cc0f584710b5e1bec127833f022a256454d80230292271c29d817a83d7014c0a68bb082f70e9419082b1144613540c1416f966e008c1278605066206f40eb813b011e0a043eb82fd05d209cc35385ad0a6e01cc3788b8082bf1d5448f4149849e18c42d8897d0d4e03ce01086c8817300cc19089ff074a0e3c37d824f067e15b454d8af3004619ac3028b2f01e621bc0b48955039a037c3a480b90ea103ce37d860500662cbc19089ff074a0e3c127833f1536008c33580f30292220c0e680df017205bc4e3414981e60c844ff838f026f008c33581038eaa1d22079c033165e093c2b6854281730734127866d0c6227443648a230952076a019c32113fe0e3c127856d15e6008c335803301e6150c37d8321067e15b405c874d0b22040c2c883210df60cfc54281150161040e081888281e700cc19089ff071e093c2b680f302d2272c143890881f329fc47840f395e6093c2b68321006627fc1c780230cd61d2405cc7530eb62552019c3210df6093c19f856d15362bcc01186050e1e04dc0798135029200cc1c28b0d03d61c845648dd10d4a204c404827d00421e7c3df8221000a082c6dc811c80670c8419f810b04e62cf43ad8b3103fa145c019885d111500ce28b856501f21744276815f088602e40198070829315b458b40f3826e1bec127856d0046181458b824f06420cfc08589ff074a0e3c2b68a9b15e619ac07981eb043e04540bd8148843f21bc0bdc17b093107ae3878385161a1c84391862f0aaa2d1a079c70f0cd6093c336849903d621bc43b875b02f61d341c28b0d1ba216443918397144621e443e853700421834434811713da21cc101851501e637620f5c49902160454318814902f60e145868dd1144505264a4894b0a12164428041378df61c3c19089ff074a0e3c127833f0ada2a6c57980230cd6022c0a481eb170e126409b817b166d04de011866d049e181437d88850c6235f426683cf0dca175409b41eb81161c3c1c78321093207ac0b488a9139207dc1b841eb8cd61bec0bd821f12a505ee3ad874d0b2216544dc8a1f10c6045444e4149864227fc1c78af3004619ac0a4817b047607f43ad81ea8477008c335832115e627fc1c781491a1205ea115c4cd17321e94404421f8cd61d5c1c0874d129615cc2658a5510e105ee47881fd0eb61d342ca814b893226e41f6414981160c844ff838f049e15b43028169005722a412a89088047093c37d817b0186008c28880f1029608ac0158149067e087c0858af30ada05a43a981fd06c6272c0b080ff01ee2cfc4d041498dc2052210fc21f0ae600ac37d81490db21cd449f421f82f6030c10f8022805705ec06180230a2200aa0a5c0c30046)) (q (ReplayFast.packedGroup 6 0x1bac4de82a3154103de1b3890108061bc45948999196a1c2415c828501ee283448842b992020a8e2a88015870a24da008c90106ba004459483bb0dd631dc4de8b2f12220a2c250401192021bac48086f113321cbc1ae801b137a2cbc48882dd03e20d0407b82a3057205ec56985a3104e004400a8578861f1bd437c86fb12022ca44d2872b1239004618e81f309ae0244049871b120201a41aa847d061e2ee4323801108c611a42b74301837201a466a8998854b02745a08033172d065e0cb891085271d8c2424193832624420d1c50f0b1a10ba034c3550ec627340d18068825b04b432241378ec6213c4888a95026e368a05fc9991202182c4dd860f12e21bd430285fb06aa0a4c4d2837b017e236c38488f30cd61a3c39a873713be15cc1c784c1063a244c6bb83e70216209c0de8e2511220502149c2d511b501f603e8910851f02b41e6427b8abe24420fac6fb03e908162ea820483f70c5c4aa416d86ee0de4152816d065502f607088fa808f24dc4d289f5123900f63ae803d0ab60c4a01ec6e7017a011c59486e9166200f448f41b984f2253a086c605118502f605e81fa81e3090c5a740bd851e24443ae86530dd61ba402386e70e5a14dc05e8293052204341f6837504f60c0454281e9068a0f240dc830b083e0e0407888ec8703194c51b812d120503c6078862717190d162dd851b0d961b3c313868686032cc463088fc84f70a443ae86530e5a04341f883ed071e02f429b828f12221bac3748047165209ec542836b135e0d1426186cb0d9e19ac34388150ae623ec37a80e1160e1cfa13dc6530eba1cb408683ed06ea011c13d4293817a337213dc1e90a2237741e440bd8dd21bac47d83190eba194c396810d07e21bac05e8a850c3209ec2108537051e24440708aed07021b2c367864305260c021c0c5b70b7613f447e43758d16155a086cafb0b820432147c75d0ad6369a13dc319151507ee473838a817b07f44f4404784f61d7439683810eba02f41478afb008e1bac1ba81fa870302f426189a70eba1d2c2ca8a56851f0c245d341fb8ace2f8205ec75d03f609ec37480bd0ace12e4553828f0dd6101c5428b31000e23c2147c691051e1b2a05ec3750d2e07ec3ae858f0ab6172c05e83c483f709ec3ae81fb0b6a1cb20fdc3750eba07ec25c84c30b761b9c3a587470d22026c0d985351c2107ee48f83810eba0dd41c88007150a07ec2e6804711cd0e461ba875d04f61ba442c872c87030dd4571875d078a17321bac75d0d121d1c32986890eba165413b85950ca61d7426185d701350dc65f78904857b2e844aa405b857a016c0524105820a24421b4cb2516510cae22e87ce865320d43be858b17050c9e1538d7a83ef07dc488431b870a297218ac38f1ab10bf62b185cc858f021c02b88b2856b1bd4614417584ea05d2103c15f07cd07ae385864917710746317883a834f1e5c4b08aea829b15d463e403f807e026a061c091007d028e18d833104e62ca409a87590522028c103814d13ca0dac06183bf134e0ef419581a6829b0744346875907961bec35081eb134e1d342b98ab3112a223c4da8d311536053436d41eb8df61a8404e81eb112a223c4da8d3115361b6a103c759066204d410e80c3077e269c1de81a7114207ae55985731491069e3468759062a0a4413981f3040e262415a817d06d61bc400c80730a5e2922061c7591449028e1488b290eb20f2c35080c303d6069c05141eb8cd6093c13986a1084a016422c86271a020b1c36d86cd0902027426241a78df600ac30280c305222ca43ac86a10cd6093c1e582fd13fe0cfc1c781a705a20fb43a683b1037a15cc0f542fd849e256437083230bd20bf46808281058e0c9c36d8417022a310a17ec24f064625640268cc68147181412786fb011a09fc051827d009a0bf43648b890fa50c6e59483510dde0c6c1488329069700ac47743298c22233a18dc6ef11e21bb400388fa81b3044406c8140838712e40e140798632187c1ad8d5d00f10c5e4418007133d0c4630387c6847708ec04d42b18eee0ac2187c9b7161e272a186c0b9118d003e00c800e860b0c840ce8caa81bb133c06e84e285cb0b944cc4303866a02ec46142fb85220fa2007c017001e0bea180c6bb0d66061a17dc7cb10850b961a5894e85c316041d9417582ea126216fc90f09310b761b4849885b7298424c42bd861a126215cc98309310ade24b8498856b190424c421184221262008c01109310ace3b2849885530e8c24c42a78ece1262103c20709310a8e4ea8498851b224c24c428b93721262144ca2709310a1e532849884ab28ec24c423d947e126211dc2a9093108ce1538498845b0acc24c422986061262110c3010931087e32b849880f701ec24c41db93f612620e5c2b9093101f603e8498836f199424c4187856e12620c1c2bd093105f632a849882f708a424c416f847a12620b4c30f0931057e1888498829327fc6dd810b156219a209dc0db166504de08a84c716a20c8c192841900c61fdc59c804d0ee1040e268841305c103ce45f849881df0b9424e40bb845a126205cc93b120a02e445282fb138e1bc4045899c817303cc44080b912a6001c09b40b98172272409d890502061bac4e387090292168c4f187a901de02ec16e815e829307dc077c0b9120a1bac37783cb13921bd409d80f31102) (ReplayFast.packedGroup 6 0x1fcc2f285eb1056045448085d3059a0e3c4768079115a016453e840908de08dc51180ab18b901564768a7510d1006600c88ad062e2f0c05c89070dee0b2447a8603082a20ac33589010c3e0acc0b483511c35006600c8317120d00660f488691202181437b8d5905ae078c55c882b0e7219ac33c867d0ae6160400c88f5082a29f402c840908de2e5c4098803015601543cf8c5d0222081200cc90510d228b425e86ed11f6005c42788f103ee1d8c2e680190d8907a64808317120e2f0c48281e3157223b40f488f10dda1a74016431794ee00f448642c989de108c4568a7700be2f0c05c41ef94fa16b420d857706ad068e22581a282a7054c0f78a4e840b047c3bb84150492081413f42bd85460f1a143c059068109be2f782f1083d081e1cc835d0af207e410341fb863a0de41f741a387020de41e2415788c615ba05bc399077a0fba04ac93506ba03a40ae8197015e15e2034c2c90a4d003e426800e8033003c3238537007a2e840ab4017818e001c598400f807a0c4c143800f07220064297855907ae0c2c00b8095062d005e189800f07220a1c00c852f06160f5c2ac8069097a23c400b81a3166214dc47e8c6110d1006600780690c7e12245f0400f862607ec0be800e802f2bec1d8826e801f003c2448e10801f0a1c25e83130912194430e880f06be006400b86cd07e6112422685b50a3602dc1e0844b001d0a1e1a8828700d22402143c2bd133225c418982f1134a0a1c227857308850a1e189848906d20a1a178c2a307990af62ac8489050f05f47084279854608d2137c7630b72110457d41fb8a5e0f3205dc36316b501a624486470a6e00f4335863f00d202ec1aa836103f6156427c88bb004610ec1c041fb84de01a405d836106aa18fc335848904f2210445d802303f509e663983d704de01a405d836306c20d541e5866b0c8e14dc0fd8279050e0d4448e428781c2008c4588385081d09e639d802310d509be01e815786a226f205dc0690cd600f405d835906ca1bc40ab895504d60e041a8827882af01a405d836506b218fc335848903f6055c1eb8841004622ea0abc0bb0d6a01a41b283590d6e12243238537007a15c4297815715320e44203842f06a209ba0fdc6470a6e0a1a0abc385070e249a05dc63f0912191c29b803d001e15641eb8c7303f6025443780e11a5902563238537148501a604a806901760d4401e863f0912191c4de85370e4e0e1c1eb8e1081770d444a7409586a21ae431f86b3091202540ab80bb05c60af20abc09506a218fc24486470a6e055c15ec2f1001e1564172428797420e020abc66b007a1a3c0ab8390812b1ae4359866b0c8e14dc01e809505c61a3c1c880bb02af2e8413540958d721acc2038157012a02ee05d8296812b0d1c1a886b70c7e1ad424486470a6e00f4137842f0a5e21044c78947012a24ba137c03d0cd6145c14383811186008c48e426b9192008c4914157868e0d4431f84890c8e14dc01e815704d609bc00c83810ab20a1e13c82bc82af101c35b86b50d66122401e80bb050e0cbc07f885102ae0d242b842f195f60bc2225c3b30762026a221c313079911061c883c0801f003c4a341e98ec607a221ec399078d10ee5d0898e88730a44363442b86ce07c41f843938c2e0e4a1bfc71506fe14a439c44278a120a8c280419580ee065220ec5730216244a0c0c6170301007e014801f0681102620a8430880b19ac1e0417f87760f342fc82a3083d03be1d180ee80d701ac25f8077018103be1e680ef078d02ce059819680ff05fc03f4191832224420cac1951221100e2b4891087af157448841e583ca244203bc077122101ee03d8910831b06344884101820224420c7c18f122107ce0f9891083df07bc48841f183e22442074c0e9122105e60bc891087ab1cbc2d143c98e5e0f221e8c74f16510f363a38b28878f1d2c59443c58e922ca21e0c74d16510efe2ca8b28877b1d6c59443bb8d262ca21d9c3bf16510ec61de8b28874b0f0459443a38b2e2ca21cec59b16510e6e34c8b2887330eec59443918d222ca21c5c68916510e063468b2886f71d0459443798eb22ca20d3c1a715b100fe203803e85c31c4c17040638e0e018a1bbc6df10f50526382814880bb182c02e43758dfe2cd2120c60f04810d1638384c682371c0408d41af8e0e06ba100c3ad040101e600d80788527102414943118e060c421a0c60916050c2e28d830a85831bf41604225899a0892134c61304d10cae36b8668834b0ebc0d242f386b60f5a01dc03b11810bae28d8ada842305a410842cb80363572059c0b3090500b60168b308027004c4ad84ef083d0b0e1658aa483cf079c48842658b1e2ca2117c7150dea02341d48736838f1754249408582e2002659880090d3a1b42004c69d16621514391870b16f225fc5aa84771012071c00488ed07360e6456e8265115e1e02004cb31000e21a40168b29038e0e3c2a287230e162f544bf8b79001222b411782c3010a010a161cb310a8a2de4391870b12fe2d5423b8830845f15145aa847705e620c20e3c5450e462de44bf8b550dba1c2c23b83d507a6204c1618007038e0bac456822f11d90b0e19d82c3038d0c4e3ab8b288573142c30b8a8d083a22dc2b9810b0b62051424f8b708547164459440438a8a2d545648d95008600a463540f7850a03dc06b80ff1332)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec03086a101b20d8446180a302d602ac0808105000626940108243049e02d2055c1050016253c0268355123a036403083611186028c5f581d71886014c06f810f1332151407187c50b66331c0558cbc820b0134005894f06aa247406c806106c2230c051816b0d421bec4b880590de226642a2849102760414088c1d7095616ca082c9f10502040610086da81e3259c49b40df800626940f082b881b3002c4a78061052201341aa891d0df60d84461876307da06f40fb80df01e2269408a80d91042125449b40f18016253c0fb81bd009a0d8446180d712e22b54070841081af002c4a7876306c2230c1aa891d097a143c0dc800f02fa0e0c2e3858d1c21027e33580230701018603080d71376002c4a7804d06c2230c1aa891d026a03c40fb83ed05161bc44cc809f077e24dc03983c100560f5c20183bb1c2103c649b810101e226ea080c00b129e01341b088c306aa247437d89bb0e1205ac0ad82ff042624dc2b68a45074e091c01984b510062fac0128c2c81af26ec38d80d707aa24dc078c00b129e01341b088c306aa247437d870f1a622a6c109841101b700ac37d854503d60db451183290f1e089460a84cd0fe22f2428f81e30416258467c824081af002c4a783bd01831044005894f009a0d844618355123a26ec04fc09f0e122e1c06b81150181035e0ad86fb01ae036c07180eb01e202fc12b40f180a62b9c0ea40eb875e30d40d281ad067200cc2c1824713d9035e31e8c350281030605487090df62e1c0ad811301820f3c06b8631066e2d0401982d881af1c243c083a11046046a060c113021e1bec04f815b0e12038c09c80bf0f1e2aa44ae87db09be09fc1c4820b09b61c8a05fc63105ea091c66440a98df6027c3848b87064215b44fa8a45074e179c698876b048e043c01982d901c60b0c1bf409f8116027a026c04d00c31bc401ac03513310136208800b129e044402683bd0e121d8c4dd80eb123a02a41c78bc3017e2efc7008061118502fe08880eb123a0134005894f01520f8c4d783bd0ec626ec384838f178602fc277807709ae07dc37a882b168200cc06088c306060a14131894502ee035c11e810b0342012409f40c1826a01cc29b85bf1742030432386a5009232b40c140bf80ee002c4a781f70ec604d44a08d53065e065c0c8821d060616fc0988bbf018203c460940a98016253c02681f702220ef43848763137603ac48e813507ce0a9c1748275134a230c5df8b87017e19cc60c837514061ab4357858109e61924409880d0962014c05440bf8016253c1f3815f04420a9c4a083271a9a354c0c8807b104d0136075891d02221c6c005894f017e01341ea86f113321514080832f052220e40c1818f00ee134a080c04d0de203ac48e81110e360f5400a8300809b02fc19780eb123a002c4a7839903b2090c1a6810b02220de44dd80d70202080c4028267118617f45608141039a050c082804d13321a0c585410181d62474005894f07320d3406b810b1972354a05fc0bf02f6096c6a940bf82f60874075891d02221c6c005894f050a0c0c11c86f1104e26642a280bf02021bd41ea82d517421a844d28bb515ca0e3c1db8b41105609b404681d082031514075891d0222002c4a78379073226ec0ec8bb50486269413f827d15da04f417681eb129a29c205fc0bf06f22efa075c0eb126d027e384855301c22e84324864b037e0f3c2718c23101207243d6814702e6027c0c540eb81d61bc4045899881d7002c4a7811102421d8c4dd870f077a0e9c5e18153066204d40fb800b129e230c181828504ea354c08083e704ba34cc11e82970792186c075412182a60444005894f165e0484005894f11861c3c38d83d506060a1413a86f113322ee43238183031e01dc22583e682a70c8437d83310222002c4a78153134a0454698804715360cfc1de824718861e3c37889990a8a283a0a9c1110016253c0a981e9024304841bc41e98df604440a98a9b1a6200ac387871b13762efc1ea821303d207ac20841e989de0ca43f887f90836258420881e386da288c11287cd079d054e08881350016253c1de83a702a629143b5810b0ae61bc403985bd0a0106e625e850f0526164c011898d15ed06662b9840482230444005894f033206e4225893702be2cbc0f983f08373002c4a783e907d60a2c12d81e483330444005894f0e12066448e893703660e1459641b3855607940f9828b07e906660888121126d05b60f9809a8243000c4d286f5026a0e9c52285e70ed6227c085857302420cbc37880d713322db453c854508ee18bc424883082430c0c01586f11226148428041118016253c088838f02da0aa41f882ab1376057c13a828b123a24dc22588c3033206cc37d870f06421afc57e81210ed600cc0bb817b045a354c0c84177865e1bc406b8999170e0b620b6c38f0016253c57d83b1076e24dc48e81538642002c4a781f701162bf44cc81f5134904861c283210e1226ec2b68721048e1924325816c82230fa41f5822115f503260ff877480171bc45988cb5001600d62a9831b126d002e1e582e502220d6416e81e9037232d40bb855103c6002c0bd8827019204841d28035126e026c0a9870f00ee27140cb41e98e3a32d2088c1111969078e197817790a20414172411182ee247203cc8f5007a241c38486f50c06105454485850b02) (ReplayFast.packedGroup 6 0x7fc10a8113060a179c2fd81b911ea0b3c317890504260b9a0ffc8fb178a241a0fdc86911ea22b44b0890483f30694017c02f030507d647d886911ea2b5c45641d1816a2f820bfc26103a104ce0bf81c9026507be2548ba10c9619240f741f3915a21a447a8287120905ee3078cfe802705ec05c400b8026002a0e1c1c3001505be0b7800a83db0ccc005417582ea002a0f4c335001503ce079800a83cb0a7c00541e3863e002a0f0c2df00150766134800a83af199c00541d5943a002a0e9c6150015074649c800a839b256c00541c98c26002a0e3c37d001506fe45c800a8373184400541b78422002a0d7c2b3001506b647f800a834b0ab400541a38512002a0cec2550015066e10f800a832f187400541938816002a0c8c1b70015063e206800a8317176c005417d86a2002a0bdc61f001505de310800a80230ef4008417384960bb4067416d842a23ba0b3c6ef00150596376800a82bb04e4483415380a210c208ec7a1023a1dda029c7c30f1e014c17a88b2823b091c191811c81870d740fb82eb11fa030c2bc40379b2600dc1f3414b8cd609da0a4c6f5075219f4415414785ea07b20a1c38511dd05063808ac3168104fe38a83d882271dac20e8a44821f043c0af8113051504f61bc8291021d04e659788ee820b0fbc1c7844b00ce0a540828164826f09240e386a504f904ce1dd85f082630e3c3f1844a809b0e04148804c824716bc1458b74824307940b64113889607941f5410f87d20fc40f9844a821b0c241f741098722026e1ae839913d607ec5cf809a820b042c121834281ff0e8c48940fd843619d412882a119ce0b4a07bc19d0afa2a4a078c23104b101ee0c1818700ee01ec2358dd481bf01644c080fc81b301dc42f40d7810a23c2069c1950212065a068c3c7077a0efc2dc814a8193032422540c184ea02da05dc077032a03440cb40ab86ba07f405540b783ee0fb205ac3bb078902be25f8a20815b022c47740ab816e028e14583bf087902761488b9a80e30d740d9406580ca2412030c6f700c2324a032c03d120d018637c86850546141202dc41910e101361bc83930345012e1ad804b04ea02da025c39906b62d9c57d404786ba2d6a01bc125051500d6114838d077e0c2a018c2a3174900ae13a835b07cd009600682af00b5002e0058900802b09d4215401184ca10f2007c28709522ba41fc85ad03ae2d340d3400b91b6009400585450821002e007887d004a002c12d88508017002c4a7800f10fa0b6c00a80f711862efc01289bb06c60c3c197821d02f61bc4413899903d624dc387831b00222e1c48e802b060a2a6c08c803115d22bac05389c0806325c43a289a50aea2d3456f804b15750096012800f10fa00c407f8034806300c40248015001e21f4005894f01ee230c5df8363065e087401281fd13760c3c14182e907e20f9c1de838f0de21c2441589990d4a154c38f4031801e21f4005894f06c600943198034804b002c4a7800f10fa07f400a89bb06c60c3c42880f7065e00941f883e7077a0e3c384803103a605740b3862b0a2216f45e18197032600dc09980d3118a209a018c00b129e003c43e81fd06c600941f3838f07e20ef400a80f711862efc428832f043a26ec187804900622474040882b04fe19ac12185f10bf210fc315403183fa26bc0578191032e0f5c2de8ba2804b0054007887d0016253c07b88c3177e2144174802500620124005894f06c632b4197403190a20d8c19781fd02ce16f41168196804b003c43e88510016253c1b181fd07d60094005894f001e21f44288363065e03dc018828a804b07f428d889903a50056005894f001e21f41a38937165e005402380250016253c007887d06c607c4428832f05b605ec4138937009a004448e404d926e230c1988003057626943a28123006205741e4809300e10056007887d0aa2009438480151659011e007887d0016253c02380bb06c60f9c12d81f0808f002c148894e804b002c4a7800f10fa0de41b1802508960bea012c36303f20aa2007c00b129e01341aa8361123a230c0078bbf004a028c005894f009a0d5448e8361001e0a3c46140258016253c0268361001e04341aa891d118602b43078df7177e1bec3b184bd05260f0c4d28115026e266419c851500ca06ba007c025013a0304005894f009a0d5448e809d004a003c49b81f5008d003e005894f009a0d5404e804713320274005894f009a0d5448e86fb00c20e3c415866b004a0f7c1ee83e106c2230c09a893700e60aec2b6808b001e0f5c20180d704861b2c7088971093e066c481409d8016253c0268355123a01841c7893706422bf44d2844b013a009437d8361118634c454d833d1596042c213899901162b6448b402580c20e3c005894f009a0d5448e86fb06c2230c012844b126e028c04e870f064200ac6988a9b13762bf419e87970426036c4d2810b12c2266451c8970804b002c4a7804d06aa2474030838f0df60d84461870902d620ac44f80ab137600cc1098ac710062fac6218631185a091c01240ab8016253c0268355123a1bec3848061071e1ce42b9882b0cd6000c4d283dd07c20d8446186f1133215145dc86470c5e1b2c363849f0156111c0a486168157230c4b8862700b2032c0f740618016253c0268355123a01841b088c301b2028c05580f1001601344a78355123a)) (q (ReplayFast.packedGroup 6 0x62c3f881bf043a0ffc1218be4802f072403582f3115a0134482860b084a038c00b824304ce20f404783f707fe062c55d87ed043a058c3c682ed04f9023e0e4839915be23f443f88f30256141c2b9839d06f6048a00bc1c9084a06fc2fa88fd08262b7c5a18aba800f059400b88f1011e001c002809d120e02cc198816511f61c2437a81650aa621a447a88ad017a1244307805915822b5467d884f01ba06f454e811f015232f43d187a7120902760478005120e1c2437a816511f621a42a98ba10c8e213c04e408f82ca005c4788007000a02bc0fb86f502ca23ec483886911de23d4384808f115a183c02c80730a6e0f5c2018ba117c612445f080cb015218b448282b50176036c4da86a90d4a0bd453e87350e6e2e5c1d5879681b701646638209041632f437282f5099a137467d8a22817f1bd44da80df014e30d456c40bb819610d411186a9197902be003800503ee0bcc07681c9084a1bd40b28907115a1c24039853707ae100c5d08be10c8e021c316806b120a02bc5c384cb05c22bb41a78ade8167098c0e981cd05960d6c20f89df03aa02ca047c35b03c5001e06b808f01da001c48340b3835a34ea003c1650dea1c242a28973000e005c43488ad11de23d416a860f03de0dc402e821d136a08bc3e286da811f1bd40b28005039223ec48387091772020c323808e815f072447e887f11e624b4335883d01ea1cd204ec1c9011f23f443f88f3125a19ac39a85731aee20f4035c19302de062a002cc850009018e0f4836310c100160b3800480bb05940dc829100af05f40fc4033837200cc0474005800a01460b288fb015a241a017c165004f02b447d40079742191c0174005800a001c4768907004e0dca021c0e9107900ce1c0831302fa0602013c04303ee0ef407f810f06d600cc01380510b9617340ac80b280a307dc1de83bf01760a2c22580b680670f5c20181e117c20eec0968132804f146c1de80af0b9628842258265096e0742002c08d00c6001c649804311da241c47a88ad013a04d40b288fb0e1207dc1e580a9120a2e1c00283a7148a15b40198c110456091c09f85d908ba1f541e783fb018a0862002c60f0e120014265805707121f743ef87db00a2009c06d87790dca045c3ca833d0c92051c56140278c1e1c245c383fb004e1f540a3805d0ef5015e3848b870e422b241b7881308ba202401380510efe176409740518646091c3068ac30675009e30783fb00a2291c21a80270d520a0a002c60f0e12015c1c487dd0fb21fe4403841b017e0474002812f0f2a116c03540578c1e1c245c3815b0e422b241b78803102620243fc881b0836046c05f86a30866015c56181410f0206a419e832501d5036e19183250ef102fe1fd8152815306e43b1829102fa0fb45b286c6813b001c483806311ea010c47688ad0c1e21a40b288fb00b204ec0fb83cb19260274482815b0152045442b8b39028a161407180bf15b102a605480590276036c1c487dd0fb61fe420d817b14fa0fec25681290eed036e3848b870e422b241b788030ef61fe440f841b02361a8c53e409d8ec60272063c3d708062f82043c763097a0a440be86ce80c707240434007800e018a047c381062609ba044c165004b2cc414d88f0800f010c04483bd002a02240038043077a05fc0f3816504ea07b415b802f0766112c0c8819b00ee029401281b507ae034a046c16511e200b671b802c8113074c043c16d11d901ae337811a800f001c031c8f111da08c448340078086001c0bf81e700bf0ef413a80c100d6112a003c04300c6059459881d311e2001c063808903da05f403684bd00be05a42f6829880c7010c47688ef120e0f2c0e98c9302ea1c240b288fb084a21a4031811311f9018e265811510ae040c5a88585075a106431e87f701c6083c031405d958600ca021c16701ae059c64288ed01e607fc483816511f622b42a28c93079603fc48280db0c1607ac47e8aed15be03dc014804311ea33e41fc881310060e5c41987bb0f82162c043808d05a22ad43b9404382ca23ec2a28adf15da00a426581eb084a010c02e8189030a12940a68aba80bb059447d88ad0a8a182c5768425029e00a464980f703d6023c335805d02320ca42ba87f1065a192c1ff405d810e092c54d82ed071201743c387e0811f059447d88ad0c162bb4212814f0392324c07b85ef0be2104c0478b431c4e25343bd879b01c9053e03183230689036e07f890502ca23ec456854519260f2c27780db11ea183c57484a903d616b40d0814f026a04e40b9841b0ffa1fe43da8329010e07720b9cabf163e01440d381dd04960bb43d887c109be0b4419d408f915a324c12180a1011e0afa0a7c8f5120a22b40b288fb03e607d40fd8869085205cc00740ff870206e41bc817d0871036e0b288fb0a8a22b4649804d038e06fc48282430c16036c09c808f840623bc1908a9b060a0cfc04780c5029e086206dc60b11de1c3c54d8d31170e036a079c8ed03fe03b407f80f282ff0e6c0bf40f3920e23f42a28adf07ee080407940ff9926241c07f802f0403191c3948bb881ff074c47981bf0776090c100864703c22ee407f86dd16dd08060f68275158a061a0ffcc8503fd035e0b280d683ff059c10b88ed11de07fc2bb876a805f05940f68275005e03ca0ffc8ef120e1c240b288fb0a8a23b427786f50ada) (ReplayFast.packedGroup 6 0x191c0f086ab074619ac1e884fd0a0e0f942258521142e09ec0ca4025800a09d40f6800b00f6060c0c383e100ee01f411f83d107460e7411d8be0802f32140018017007e0e64483890506f2009408483c1037a33f40f8403f802e000c0ae890506f2005400340178006005c0ae8399007d005e07684d7002e000c0118904807f24141bc817d05220fb40de812107221b2c49283c0804704f41b58013004300fc0224003990a000c07680050dfa19cc11385fd00160f2c48388f50e1215145c3882b03d612a44b988130d5e29b43e982c5072e029c17c400381da013400286fd120e1c242a2800b11ea25cc26b813508420f2c022800306ba014c09388ef0116052458081188007001445686fd0e1215143018973174223b40018023049e19f433c805b01ba00842558c8880430014011867d049e1bf4080877d0042047202dc0050dfa1c242a28973013202845358830809b03b402d805d0d420f5400285fd0ce61bf4005890711ea21a40268709170e35ac0f5836d09520d6c5f686af05da22b202ec00501da002c47a8869120e151437e8603022212445f1870912e6135c1e58045115a016447781490f1e1b6c65e877080b703b402d80050dfa19cc113890711da21a43848b8706da07ac0b58c22808b002c02280b880b703b426b800b06e201140034057800a180436f831080a7001447a865f11f9011618c8044809b002c48388f510d212a46b181b2808b07b405c801300ad010e009836701720c64002817d03da061c2358296807f001418c800b02fa06bc0f68183031e061c03b846b00de0a62014c0290009002e64281670016241a014c8ad010223b2005c1670015009e00285530e122f0c60c8ba103561924325801981c2213c16c400b82ca009c005401791f621a403488ec801f14dc069400b801e018c48380050016003c01f86050a3600a400b82eb00e20ef4384800500e20ef41ae81f7120a23f43398019071e30641f3857305d20a2c3578125093e05840dd818d0b91005e00b800e807f05d4456400f82ce003c4834039877a0e6405180b6801f002c007842502ca00a40fb886911f62414019807311de14dc063870f0c5a2e1c01c8399077a034201cc00517c6181460c8bc3058206ac01c82d901c61dfc12282228073160457680e313d900ce13980068053065c043400f80160014456817703ee021c007805f061a23b43278d588017059c005402587320d7404d83790219002e0058017001607c41ae8071004a0f541cc8036804b0d740f8829107ce03644d7401782ea001a005c1670016002448380050dee15140078425079621a445688ef0c0a1c3c5dc8647004a0dc45168291002e08743e28033029230ac01486db0f0229e40838c5d048900ce1cc83790d8e0fb41c88120805300142a286050dee1f140a48c2b0db61e3c4d1827c804b001437b870f177218142a28be306da2e1c0128225182a058c07183ff0fda1e343b68137041603f2012c0050c0a07ac3b788130fda1fdc01283ff19da245c0e28396804b001430285450dee29e456f84e101c6105c36f8aff06ed005e002800f0522065c0d28187030601ac1fb891b00ee2b7c4d788fd06a604ac06682331079003e0bb827503da0d6c14b81b104be26bc090802a80170024003890704ea00142a286f703da05dc476886911de0c845f1870f1772191c0c3818b08d60fdc0ce8adf14f2111421b88fd01c6140c27e810b0ae60cfc19e86e304a60ac2004c16701d9001e00288ed069622b2002cc8502ce0014003800f002e0094005816516620cc448388f1115a154c004804500660dc46d7860b005223d41ed8d3716aa1c8c0e781c10e1e0ed416882cd0d5e10b40674029884a076447e872715be2bb4325872300520ffc3f88150804b005c0028007001e0594598890711e2002401983710016059400480331b5e22b409a8331004a23d434e860b07a623e4564836f012e067c3b7845d0f5e1f2416381de804b002c0b28009006636bc212829d03b2018447e869d07b60f4c564836f012e067c40180390ff2016a00bc00f0119002e005806d03ad003e0038005040e003c0b288fb120e154c0a18b4a801f001c007803f0009003e0038005120e003c00b890506ba07c402188fd0e12059447d86f5170e23bc15a802507ce0e3c15289ae8087049c28889571a82010c0b040178ec601c2007c6f5001e059447d8907000e00143848bb90c8e005c483870902ca23ec0f8835d0372020c46288fd024e0a4402e83e702de26bc1db883d00ee03a406a8179012a055c0ed400f800e00140078206807f0e640f8835d004a0f9a007c1c9000e07c4002835d02ca1bd4007899f0af2024c04880fb135600fc0b2899f0c72020a012c15f0af1003e37a8007000a059447d80c3000e003c002401787aa01c2007c16511f61c240e4890b010623f2003c165004a241c0178005000e005c059839910d223d4456804d0c1e059447d854500b20f2c07f890515d20714477870f1772192400782ed18bd005e002800707320bcc0768017009b00441de80b503ee05944568be1080601ca00bc54505e601340e48425066221a445689050c160db4477870f170e2ee43238649011e038c00b86d50d0a13840df83f707fe090c0c587ed0fde08743b7827d02c60bb4029408f8a8a07242128a79182a2bb41fb880311fa))) (q (q (ReplayFast.packedGroup 5 0x1cd40588573152d004e00a80030002005c3848273001623d4014835d11de00641c280051406004a00cc00504e600a45e1838f003d005e00287090dee24141488033002e011a00ac171000a000c0058709002a006460c85810b0a001430286f711ea21a420a8aab14fa0bbc126878f0946204a00cc0050016005400186f7000223d44348905082a008453e849f000a1d8c384800b02fa0a4400b80b70d96213c3358078802b001400182730c0a1c2400a8c190ae635641c7800b0582000421083cb11ea23f44348029003608d40fb88fb11de01cc1d4853709222f8c66380be802f05f43b1838f077226bc39b84c30295005647e8005000224143b188690016000c13984210522001c00a838f016e23bc00287090dee022c18d88a3161a23ec27f8a1304690056002829102fa1d8c00588f500b2181438486f708421cdc39c866b0cf215cc3658235093e130c47d8435135e0fe405b80bd19f60062001c001002a07f46428003000a22b400b89068043001400586f711ea21a4476841517f2134402a873300f1005600a8021000a19cc00588f5115a21a42fb811511da0d6c50140218002000e002830d001623d44568603001a000a009c0050e1219cc37b882b18322dcc5648dd10025005e18a828c802706ac4af400d800a0a440be8763002606bc0db81ed0d8e070c1fb849f098610d402481a305320d6c23582e304e2072c006807e802b0014000801711fa005435088ad190a241c384801b03fa24341c7828c803700140008c85120e1c24005842110d230640138573046a23ea00bc8fd002a3214483870903ee00144568bc3071e00ac32788ec802b0014456830d007a004c005842102fa06bc4bd83f70cd6000c00a801b00850056483870910d22a242b9823511f602f427340038ec606dc2618013002a03044d78020800332140128003002e000200fc1f106ba00da00bc35d0732241c4778b2f03e200da000c0170016000448388f510d212a46b14001800a005c00580450d4200941988421120e23d443488ad03f607cc2548a81082a23f4477870f0426000400f84d70a8a14845d685ac803f016420087f50fe21e2c3ce8075185a1df40e28ad5028a031407340018002007c56a8ac117d607145774045802e002c012835b00060e6448388f5095209d41f381bd14da03b2012cc850006241c0128007027200fe002827503da0d9c0f8828d0896019c03b829508d60292012c005002e002c47a84a911da17f44348d63009e23f400380050006005c35081ed04ea009401f81e1033603ba01fc0050306061c03b823f08960f12012c0050006005c00588f5095217f43508421004a) (ReplayFast.packedGroup 4 0x19447a88fd082a002400286f70d3a23bc1b7870f05ed004600185110061003e0b2802c801b003400088ed04620192000c00111e1003600080d6801704d4001c167011200060b380010006003400583bd0155002e0028001001a000c00584210022005400b8013001d005e0088d9a801f0ef40058c85000a25dc13588c9135619ac127800e802b0004001800d077a0d9c064836703fa0ef413a83ee80270a8c5514011800200340018007000a23b437b803f04ea07b4477832106ce07f41de81050116145c47d400f800a180c37b84150a960cac19d820d071e1b7c0aa83c0801b05c4017800d0002000c01c400d800a0034005800100061bdc1de842111ea21a4476800f015a23ec13c88fd082a04542688055002617da007c00511da21a400588f50002000c1de81f7006622b4477832101820594225813111f601dc00e800f092100360018001002a00441cc800d10d22414002800b11ea0ef40f08291016e0af447e884f082a23ec53e849f0d9619ac1c5839100ae2f8457d857305f900560058001000600341de800511ea21a448288ed1b06027c17888fc801b001418680010006002c47a88ad0c06012c0064013871e0662006c001001a008a001c00100060054009800500ca19cc13986f700161084642897704d60d7449e87151406)) (q (ReplayFast.packedGroup 2 0x22b400188fd02ca00240058005000200342fe88d9010a1a74477809706de34dc56488f9188e03e41ca830707fa0e7c0208280800700240b280030002021400688d9054614445b48006801f000c48380f1000100366428165001a00040428371001e0044001831302fa00d40f240118006001421080110076) (ReplayFast.packedGroup 0 0x2ce3214483800f00a2000400686a11b5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h3 h22 h26 h28 h33 h44 h50 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,(R (R Z1737 u33 33) u50 50),Z2654⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1934 101),Z2830⟩,⟨⟨Z483,(R (R Z4028 u26 26) u50 50),Z483,Z483⟩,Z1210,(R (R Z2219 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨⟨Z655,Z4118,Z655,Z655⟩,Z1503,Z2394,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z889 u22 22) u26 26) u50 50),Z1814,Z2689⟩,⟨⟨(R u7 Z339 7),(R Z3974 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1034,Z2022,Z2859⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R u57 Z1248 57),(R Z2275 u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2434,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z916,Z1856,(R u101 Z2736 101)⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,(R u7 Z1132 7),Z2056,Z2902⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4066,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R Z1366 u28 28) u155 155),Z2339,Z3245⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,Z1597,Z2476,Z3498⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z950,(R u101 Z1891 101),Z2794⟩,⟨⟨Z453,(R Z4010 u22 22),Z453,Z453⟩,(R u71 Z1172 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z595,(R Z4092 u50 50),Z595,Z595⟩,Z1431,Z2365,Z3306⟩,⟨Z782,Z1639,Z2606,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z819 1),Z1753,(R u60 Z2664 60)⟩,⟨⟨(R u7 Z306 7),(R Z3961 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1000,(R u101 Z1939 101),Z2834⟩,⟨⟨Z490,(R Z4033 u26 26),Z490,Z490⟩,Z1217,Z2250,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R (R Z1521 u22 22) u26 26),Z2406,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,Z1822,(R Z2698 u124 124)⟩,⟨⟨(R u7 Z343 7),Z3979,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1053,Z2028,Z2875⟩,⟨⟨Z531,(R Z4052 u93 93),Z531,Z531⟩,(R u57 Z1254 57),(R u37 Z2291 37),Z3198⟩,⟨⟨(R u7 Z723 7),Z4143,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1568,Z2444,Z3445⟩⟩,⟨⟨⟨Z141,(R Z3902 u22 22),Z141,Z141⟩,Z921,Z1865,Z2755⟩,⟨⟨(R u1 Z401 1),Z3997,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1141 7),Z2061,Z2908⟩,⟨⟨Z573,Z4070,Z573,Z573⟩,(R Z1388 u89 89),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z769,Z4164,Z769,Z769⟩,(R Z1605 u93 93),Z2483,Z3505⟩⟩,⟨⟨⟨Z185,(R Z3942 u26 26),Z185,Z185⟩,Z961,(R u101 Z1901 101),Z2800⟩,⟨⟨Z467,(R Z4015 u22 22),Z467,Z467⟩,Z1182,Z2154,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,(R Z1442 u124 124),Z2370,(R Z3315 u124 124)⟩,⟨Z790,(R Z1654 u94 94),(R Z2618 u179 179),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z830 1),Z1763,Z2674⟩,⟨⟨(R u71 Z320 71),Z3965,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1009,(R u37 (R u7 Z1971 7) 37),Z2841⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,Z1222,Z2256,(R u57 Z3116 57)⟩,⟨⟨(R Z699 u94 94),Z4130,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1554,Z2414,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,(R (R Z1842 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z362 71),(R Z3983 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,Z2033,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z541,(R Z4056 u93 93),Z541,Z541⟩,Z1341,(R u101 Z2311 101),Z3226⟩,⟨⟨(R u71 Z742 71),Z4148,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1577,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,Z930,Z1869,Z2780⟩,⟨⟨(R u65 Z418 65),(R (R Z4001 u22 22) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z577,Z4074,Z577,Z577⟩,(R Z1392 u123 123),Z2347,Z3292⟩,⟨Z773,Z1614,Z2487,Z3545⟩⟩,⟨⟨⟨Z190,Z3947,Z190,Z190⟩,Z969,(R u37 Z1907 37),Z2810⟩,⟨⟨Z473,(R Z4019 u26 26),Z473,Z473⟩,Z1199,Z2185,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z621 u5 5),(R Z4108 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1450,Z2380,Z3319⟩,⟨Z796,(R Z1658 u94 94),(R (R Z2642 u113 113) u123 123),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),(R (R Z1788 u3 3) u33 33),Z2680⟩,⟨⟨(R u71 Z330 71),Z3970,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1226,Z2264,(R u57 Z3124 57)⟩,⟨⟨Z705,(R Z4134 u50 50),Z705,Z705⟩,Z1558,Z2421,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,Z1851,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z367 71),Z3988,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,Z2051,Z2889⟩,⟨⟨Z548,(R Z4060 u93 93),Z548,Z548⟩,(R (R Z1362 u28 28) u155 155),Z2330,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u71 Z751 71),(R Z4153 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1585,Z2465,Z3489⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,(R Z943 u3 3),(R u37 Z1880 37),Z2788⟩,⟨⟨Z441,(R Z4006 u22 22),Z441,Z441⟩,(R u71 Z1165 71),Z2122,(R u57 Z2923 57)⟩,⟨⟨Z588,Z4080,Z588,Z588⟩,Z1423,Z2356,Z3299⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2511 u33 33) u50 50),Z3598⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,Z980,(R u37 Z1912 37),Z2817⟩,⟨⟨Z479,(R Z4024 u26 26),Z479,Z479⟩,(R Z1203 u22 22),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z632,Z4113,Z632,Z632⟩,(R Z1470 u157 157),Z2386,Z3323⟩,⟨Z801,Z1723,(R (R Z2646 u113 113) u123 123),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1749,(R u60 Z2655 60)⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1935 101),Z2831⟩,⟨⟨Z484,(R Z4029 u26 26),Z484,Z484⟩,Z1212,(R (R Z2220 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z656,(R Z4120 u50 50),Z656,Z656⟩,Z1504,Z2398,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1817,Z2692⟩,⟨⟨(R u7 Z340 7),Z3975,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1041,Z2023,Z2862⟩,⟨⟨Z523,Z4048,Z523,Z523⟩,(R u57 Z1250 57),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1564,Z2435,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,Z1857,(R u101 Z2742 101)⟩,⟨⟨Z387,(R Z3993 u50 50),Z387,Z387⟩,(R u7 Z1135 7),Z2057,Z2904⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4067,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1367 u155 155),Z2340,Z3246⟩,⟨⟨Z764,Z4160,Z764,Z764⟩,Z1598,Z2478,Z3500⟩⟩,⟨⟨⟨Z182,Z3939,Z182,Z182⟩,Z952,(R u101 Z1892 101),Z2795⟩,⟨⟨Z455,(R (R Z4011 u22 22) u50 50),Z455,Z455⟩,(R u71 Z1174 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z596,Z4096,Z596,Z596⟩,Z1432,Z2366,Z3310⟩,⟨Z785,Z1641,Z2613,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),Z1754,(R u60 Z2665 60)⟩,⟨⟨(R u7 Z314 7),(R Z3962 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1002,(R u101 Z1940 101),Z2836⟩,⟨⟨Z493,(R Z4034 u93 93),Z493,Z493⟩,Z1219,Z2251,(R u57 Z3110 57)⟩,⟨⟨(R Z674 u142 142),Z4125,(R Z674 u142 142),(R Z674 u142 142)⟩,(R (R Z1525 u22 22) u26 26),Z2408,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1825,(R Z2699 u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z3980 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,Z2029,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z535,(R Z4053 u93 93),Z535,Z535⟩,(R u122 Z1329 122),(R u37 Z2294 37),(R u122 Z3201 122)⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1569,Z2450,Z3446⟩⟩,⟨⟨⟨Z153,(R Z3904 u26 26),Z153,Z153⟩,Z922,Z1866,Z2767⟩,⟨⟨(R u1 Z402 1),Z3998,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1145 7),(R u57 Z2067 57),Z2909⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R (R Z1389 u89 89) u123 123),Z2344,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z770,Z4167,Z770,Z770⟩,Z1606,Z2484,Z3521⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z964,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z469,(R Z4016 u22 22),Z469,Z469⟩,Z1187,Z2161,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z605,Z4105,Z605,Z605⟩,(R Z1444 u124 124),Z2371,(R Z3316 u124 124)⟩,⟨Z791,(R Z1655 u94 94),(R Z2619 u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z833 u145 145),Z1765,Z2676⟩,⟨⟨(R u71 Z321 71),Z3967,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1011,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,Z1223,Z2258,(R u57 Z3117 57)⟩,⟨⟨(R Z701 u94 94),Z4131,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1555,Z2415,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R (R Z1843 u44 44) u164 164),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z364 71),Z3984,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1114,Z2034,Z2886⟩,⟨⟨Z545,(R Z4057 u93 93),Z545,Z545⟩,Z1353,(R u101 Z2317 101),Z3231⟩,⟨⟨(R u71 Z745 71),Z4149,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1578,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z932,Z1870,Z2781⟩,⟨⟨(R u65 Z424 65),(R Z4002 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1151 u151 151),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,(R (R Z1393 u89 89) u123 123),Z2348,Z3293⟩,⟨Z774,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨Z247,Z3948,Z247,Z247⟩,Z970,(R u37 Z1908 37),Z2811⟩,⟨⟨Z476,(R Z4021 u26 26),Z476,Z476⟩,Z1200,Z2188,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R Z625 u5 5),Z4109,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1452,Z2382,Z3320⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R Z2643 u113 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1791 u3 3) u33 33),Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1020,(R u101 (R u71 Z1999 71) 101),Z2853⟩,⟨⟨(R Z514 u3 3),Z4043,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1227,Z2267,Z3158⟩,⟨⟨(R u7 Z707 7),Z4135,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1559,Z2427,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1852,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z368 71),Z3989,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),Z2053,Z2892⟩,⟨⟨Z551,(R Z4061 u93 93),Z551,Z551⟩,(R (R Z1363 u28 28) u155 155),Z2332,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z754,(R Z4154 u50 50),Z754,Z754⟩,Z1586,Z2472,Z3491⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z3928 u50 50),(R Z162 u3 3),(R Z162 u3 3)⟩,Z945,(R u37 Z1885 37),Z2791⟩,⟨⟨Z444,(R Z4007 u22 22),Z444,Z444⟩,(R u71 Z1167 71),Z2124,(R u57 Z2924 57)⟩,⟨⟨Z591,Z4086,Z591,Z591⟩,Z1425,Z2358,Z3300⟩,⟨Z778,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2590 u113 113),Z3599⟩⟩,⟨⟨⟨Z290,Z3953,Z290,Z290⟩,Z982,(R u37 Z1913 37),Z2821⟩,⟨⟨Z480,(R Z4025 u26 26),Z480,Z480⟩,(R Z1205 u22 22),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4114,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R Z1471 u157 157),Z2388,Z3324⟩,⟨Z802,Z1727,Z2647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1750,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,Z997,(R u101 Z1936 101),Z2832⟩,⟨⟨Z485,(R Z4030 u26 26),Z485,Z485⟩,Z1213,(R Z2221 u123 123),(R u57 Z3014 57)⟩,⟨⟨Z664,(R Z4121 u50 50),Z664,Z664⟩,Z1510,Z2401,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,Z892,Z1818,(R Z2694 u124 124)⟩,⟨⟨(R u7 Z341 7),Z3976,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1046 u5 5) u22 22),Z2025,Z2863⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u7 Z720 7),(R Z4141 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2437,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z918,Z1859,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),Z2059,Z2906⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4068,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1373,Z2341,Z3257⟩,⟨⟨Z765,Z4161,Z765,Z765⟩,(R Z1600 u93 93),Z2479,Z3501⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z954,(R u101 Z1898 101),Z2798⟩,⟨⟨(R Z461 u26 26),(R Z4012 u22 22),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1175 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,Z1434,Z2368,(R Z3311 u124 124)⟩,⟨Z787,Z1642,(R Z2615 u179 179),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1758,Z2666⟩,⟨⟨(R u7 Z316 7),Z3963,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1004,Z1957,Z2837⟩,⟨⟨Z494,Z4035,Z494,Z494⟩,Z1220,Z2253,(R u57 Z3111 57)⟩,⟨⟨Z685,Z4128,Z685,Z685⟩,(R (R Z1526 u22 22) u26 26),Z2409,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,Z1831,Z2700⟩,⟨⟨(R Z360 u136 136),(R Z3981 u26 26),(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1074 u69 69) u93 93),Z2030,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z538,(R Z4054 u93 93),Z538,Z538⟩,(R u122 Z1334 122),(R Z2299 u173 173),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z728 u143 143),Z4146,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z155,Z3906,Z155,Z155⟩,Z924,Z1867,(R (R Z2776 u22 22) u50 50)⟩,⟨⟨(R Z410 u137 137),(R (R Z3999 u22 22) u26 26),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2910⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,(R (R Z1390 u89 89) u123 123),Z2345,(R Z3262 u123 123)⟩,⟨Z771,Z1608,Z2485,Z3522⟩⟩,⟨⟨⟨Z187,(R Z3944 u93 93),Z187,Z187⟩,Z966,Z1905,Z2807⟩,⟨⟨Z470,(R Z4017 u26 26),Z470,Z470⟩,Z1189,(R Z2165 u105 105),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,Z1448,Z2375,Z3317⟩,⟨Z794,(R Z1656 u94 94),Z2639,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z840 65),Z1773,Z2677⟩,⟨⟨(R u71 Z327 71),Z3968,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z2845⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,Z1224,Z2260,(R u57 Z3118 57)⟩,⟨⟨(R Z702 u94 94),Z4132,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1556,Z2418,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,(R (R Z1844 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z365 71),Z3986,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1123 u94 94),Z2035,Z2887⟩,⟨⟨Z546,(R Z4058 u93 93),Z546,Z546⟩,Z1355,(R (R Z2325 u105 105) u125 125),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u71 Z746 71),Z4151,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1579,Z2462,Z3475⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z935,(R u37 Z1875 37),Z2783⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4004 u22 22),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1161 71),(R Z2086 u33 33),(R u57 Z2921 57)⟩,⟨⟨Z581,Z4077,Z581,Z581⟩,Z1421,Z2349,Z3294⟩,⟨Z775,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2503 57),Z3548⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3949,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z976,(R u37 Z1910 37),Z2813⟩,⟨⟨Z477,(R Z4022 u26 26),Z477,Z477⟩,Z1201,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z626,Z4110,Z626,Z626⟩,(R Z1468 u157 157),Z2383,Z3321⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u113 113) u123 123),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z35,Z35⟩,Z864,Z1799,Z2685⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,Z1021,(R u101 (R u71 Z2000 71) 101),Z2855⟩,⟨⟨(R Z515 u3 3),(R Z4044 u50 50),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1228,(R Z2270 u124 124),Z3178⟩,⟨⟨(R u7 Z710 7),Z4136,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1560,Z2430,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,Z1853,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z369 71),Z3990,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1128 u94 94),Z2054,Z2894⟩,⟨⟨Z557,(R Z4063 u93 93),Z557,Z557⟩,(R (R Z1364 u28 28) u155 155),Z2333,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z758,(R Z4156 u50 50),Z758,Z758⟩,Z1588,Z2473,Z3495⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3932,(R Z163 u3 3),(R Z163 u3 3)⟩,Z947,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2792⟩,⟨⟨Z447,(R Z4008 u22 22),Z447,Z447⟩,(R u71 Z1169 71),Z2126,(R u57 Z2925 57)⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,Z1426,Z2359,Z3304⟩,⟨Z779,Z1637,Z2594,Z3601⟩⟩,⟨⟨⟨Z293,(R Z3954 u50 50),Z293,Z293⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1932 101),Z2824⟩,⟨⟨Z481,(R Z4026 u26 26),Z481,Z481⟩,(R Z1206 u22 22),(R (R Z2217 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4115,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1472 u157 157),Z2389,Z3325⟩,⟨Z803,Z1730,(R u60 Z2652 60),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3668,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z817 1),Z1752,Z2657⟩,⟨⟨(R u7 Z305 7),Z3960,(R u7 Z305 7),(R u7 Z305 7)⟩,Z999,(R u101 Z1938 101),Z2833⟩,⟨⟨Z486,(R Z4032 u26 26),Z486,Z486⟩,Z1215,(R (R Z2222 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,Z1516,Z2404,Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,Z1819,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z342 7),Z3978,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,Z2026,Z2869⟩,⟨⟨Z529,(R Z4050 u93 93),Z529,Z529⟩,(R u57 Z1253 57),(R u37 Z2285 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2439,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z1861,Z2753⟩,⟨⟨(R u1 Z398 1),Z3995,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),Z2060,Z2907⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4069,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1384,Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,(R Z1603 u93 93),Z2482,Z3503⟩⟩,⟨⟨⟨Z184,(R Z3941 u22 22),Z184,Z184⟩,Z958,(R u101 Z1899 101),Z2799⟩,⟨⟨(R Z465 u26 26),(R Z4013 u22 22),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1177,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z598,Z4102,Z598,Z598⟩,Z1437,Z2369,(R Z3313 u124 124)⟩,⟨Z788,(R Z1653 u94 94),(R Z2616 u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),Z1760,(R u60 Z2667 60)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z3964 u93 93),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1008,(R u37 (R u7 Z1962 7) 37),Z2839⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,Z1221,Z2254,(R u57 Z3112 57)⟩,⟨⟨Z689,Z4129,Z689,Z689⟩,Z1553,Z2411,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,(R (R Z1839 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),Z3982,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1075 u69 69) u93 93),Z2031,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z540,(R Z4055 u93 93),Z540,Z540⟩,(R (R Z1335 u89 89) u94 94),(R u101 Z2304 101),Z3211⟩,⟨⟨(R u71 Z739 71),(R Z4147 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z156,(R Z3908 u93 93),Z156,Z156⟩,Z926,Z1868,(R (R Z2778 u22 22) u50 50)⟩,⟨⟨(R u65 Z415 65),(R Z4000 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2911⟩,⟨⟨Z576,(R Z4073 u50 50),Z576,Z576⟩,(R (R Z1391 u89 89) u123 123),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨Z772,Z1609,Z2486,Z3524⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,Z968,(R u37 Z1906 37),Z2808⟩,⟨⟨Z472,(R (R Z4018 u26 26) u93 93),Z472,Z472⟩,Z1191,Z2170,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z615,Z4107,Z615,Z615⟩,Z1449,Z2376,Z3318⟩,⟨Z795,Z1657,(R (R Z2641 u113 113) u123 123),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z843 65),(R (R Z1787 u3 3) u33 33),Z2679⟩,⟨⟨(R u71 Z328 71),Z3969,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1018,(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,Z1225,Z2262,(R u57 Z3123 57)⟩,⟨⟨(R Z704 u94 94),Z4133,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1557,Z2420,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1848,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z366 71),Z3987,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),Z2048,Z2888⟩,⟨⟨Z547,(R (R Z4059 u50 50) u93 93),Z547,Z547⟩,Z1358,Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1584,Z2463,Z3488⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,(R Z940 u3 3),(R u37 Z1876 37),Z2786⟩,⟨⟨Z440,(R Z4005 u22 22),Z440,Z440⟩,(R u71 Z1163 71),Z2117,(R u57 Z2922 57)⟩,⟨⟨Z587,Z4078,Z587,Z587⟩,Z1422,Z2353,Z3298⟩,⟨Z776,(R (R Z1630 u64 64) u160 160),(R u57 Z2506 57),Z3550⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z977,(R u37 Z1911 37),Z2815⟩,⟨⟨Z478,(R Z4023 u26 26),Z478,Z478⟩,Z1202,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z629,Z4112,Z629,Z629⟩,(R Z1469 u157 157),Z2385,Z3322⟩,⟨Z800,Z1712,(R Z2645 u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z885 u22 22) u26 26),Z1813,Z2686⟩,⟨⟨(R u7 Z335 7),Z3973,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1022,Z2011,Z2856⟩,⟨⟨(R Z519 u3 3),Z4045,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1229,(R Z2273 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,Z2432,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z912,Z1854,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z370 71),Z3991,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,Z2055,Z2895⟩,⟨⟨(R (R Z568 u44 44) u140 140),(R Z4064 u93 93),(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,(R (R Z1365 u28 28) u155 155),Z2335,(R Z3237 u191 191)⟩,⟨⟨Z759,(R Z4157 u50 50),Z759,Z759⟩,Z1589,Z2475,Z3496⟩⟩,⟨⟨⟨Z179,Z3936,Z179,Z179⟩,Z948,(R u101 Z1890 101),Z2793⟩,⟨⟨Z451,(R Z4009 u22 22),Z451,Z451⟩,(R u71 Z1171 71),Z2135,(R u57 Z2926 57)⟩,⟨⟨Z594,Z4090,Z594,Z594⟩,Z1428,Z2362,Z3305⟩,⟨Z780,Z1638,Z2600,Z3602⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1933 101),Z2829⟩,⟨⟨Z482,(R Z4027 u26 26),Z482,Z482⟩,Z1209,(R Z2218 u105 105),(R u57 Z3011 57)⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,(R Z1473 u157 157),Z2392,Z3327⟩,⟨Z804,(R (R Z1735 u33 33) u50 50),Z2653,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
