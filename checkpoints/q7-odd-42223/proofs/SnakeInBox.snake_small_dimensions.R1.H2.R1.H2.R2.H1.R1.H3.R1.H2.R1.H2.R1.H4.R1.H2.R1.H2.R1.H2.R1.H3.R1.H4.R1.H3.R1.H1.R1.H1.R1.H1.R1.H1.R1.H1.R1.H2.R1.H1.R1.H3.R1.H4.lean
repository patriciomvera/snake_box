import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 12819243183) (lf 123709622509781) (lf 3187075)) (node (lf 14228553884) (lf 9076653868811560468630) (lf 140202699612375) (lf 3342685)) (node (lf 12819112095) (lf 140750441808032) (lf 15638257893) (lf 116560312827956)) (node (lf 12148121765) (lf 14027432133) (lf 1007667) (lf 139652339056726))) (node (node (lf 24740957888517) (lf 106114751783085) (lf 6241869851) (lf 3326223)) (node (lf 1253401) (lf 69823350956091) (lf 9445746397716005191840) (lf 85772107743256)) (node (lf 53328528777241) (lf 125358017413317) (lf 7449960491) (lf 139650191573046)) (node (lf 15637733541) (lf 1958095) (lf 17114783975) (lf 15637733541))) (node (node (lf 1695889) (lf 3959857203) (lf 6510321693) (lf 3326247)) (node (lf 32437673631771) (lf 106115691405495) (lf 59930430971941) (lf 98966515908636)) (node (lf 88521223381137) (lf 44535120437257) (lf 15906676909) (lf 123158187999296)) (node (lf 15772000427) (lf 1728595) (lf 17114816699) (lf 15772000427))) (node (node (lf 10805715081) (lf 434212) (lf 69825498701915) (lf 3211591)) (node (lf 14832378013) (lf 7084410014100092207262) (lf 495453140528414758) (lf 105564659515436)) (node (lf 1400999) (lf 876635) (lf 9372022478413690945710) (lf 15033172047)) (node (lf 792728653582860428) (lf 14832804037) (lf 141304358756543) (lf 792728653582860428)))) (node (node (node (lf 4630814725) (lf 16040452267) (lf 123709622509721) (lf 3285391)) (node (lf 47830836387863) (lf 549471593488007194) (lf 9371950412022486253726) (lf 3318163)) (node (lf 14966579355) (lf 46734143692805) (lf 1908967) (lf 126455917625396)) (node (lf 1368103) (lf 13758931085) (lf 67076786634802) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 12953460909) (lf 14832853147) (lf 3326231)) (node (lf 17593863946248) (lf 69823350956079) (lf 1859683) (lf 102264782405656)) (node (lf 35736342700049) (lf 56630687899719) (lf 9224444023324234498218) (lf 13893058618)) (node (lf 96768164659336) (lf 53331750363153) (lf 16577781943) (lf 96768164659336))) (node (node (lf 2214731789) (lf 3959840787) (lf 105180088500219139439820828) (lf 3178801)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 468429893160960036) (lf 109961632350236)) (node (lf 123705863938193) (lf 468418346611146760) (lf 1957999) (lf 13422420040)) (node (lf 1417261) (lf 6107619411) (lf 8188166236) (lf 1417261))) (node (node (lf 14027071633) (lf 34638307581975) (lf 69825498701855) (lf 3244363)) (node (lf 2214846491) (lf 35738356162593) (lf 131407143297191) (lf 116559775957036)) (node (lf 29140078338053) (lf 1925325) (lf 17248919761) (lf 15435874383)) (node (lf 1062944631225090188) (lf 51682885648454) (lf 9445881521099734106334) (lf 1062944631225090188)))) (node (node (node (lf 40133852209157) (lf 8781505959783715651750) (lf 119311307448473) (lf 3326217)) (node (lf 10256777031044749778962) (lf 1126004372998078618) (lf 53332622934096) (lf 3211631)) (node (lf 1318945) (lf 11953868503918762827780) (lf 15638241481) (lf 109963377180726)) (node (lf 1433767) (lf 1695823) (lf 2023603) (lf 1433767))) (node (node (lf 253969) (lf 12953460909) (lf 1810525) (lf 3178785)) (node (lf 14563877015) (lf 69823216705591) (lf 15504023779) (lf 13892780056)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 7315693645) (lf 125356808634426)) (node (lf 127555161342088) (lf 15101206733) (lf 1007723) (lf 127555161342088))) (node (node (lf 5435957257) (lf 12550856883) (lf 123709890928845) (lf 3211583)) (node (lf 120409073901723) (lf 140200686117023) (lf 1062977070778040484) (lf 117658213859356)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 13503584176538449985582) (lf 123158724870216)) (node (lf 216197523944275980) (lf 14698586323) (lf 884828) (lf 216197523944275980))) (node (node (lf 3422740499) (lf 34088551759894) (lf 105785658228184424664121374) (lf 3178833)) (node (lf 2080595991) (lf 4362469408) (lf 9076843046387410583718) (lf 126455380754476)) (node (lf 1315079681447600132) (lf 128657491869900) (lf 1153052362330144976) (lf 117661971955796)) (node (lf 3288719399) (lf 122610110881991) (lf 9445881518900173848766) (lf 3288719399)))) (node (node (node (lf 10268844169) (lf 1369129474381430828) (lf 1794139) (lf 3211535)) (node (lf 118209782161559) (lf 1564735) (lf 123710025212113) (lf 3342703)) (node (lf 53328528793625) (lf 125907840344261) (lf 7315742819) (lf 117659958689846)) (node (lf 15503581351) (lf 909391) (lf 1859795) (lf 15503581351))) (node (node (lf 647215) (lf 1450129) (lf 6241869853) (lf 3326245)) (node (lf 10805780617) (lf 69823216672799) (lf 1892579) (lf 125354526933016)) (node (lf 123705863954589) (lf 1646665) (lf 15906726117) (lf 12885549120)) (node (lf 1342130966160048171) (lf 123709085524113) (lf 8523833435) (lf 1342130966160048171))) (node (node (lf 2951695242168969035784) (lf 3557179428) (lf 1008927827197329612) (lf 3350935)) (node (lf 17594132414476) (lf 140200551866543) (lf 1062977070777794724) (lf 139648446742556)) (node (lf 8265006124671624773776) (lf 647245) (lf 17114718439) (lf 14227767375)) (node (lf 95119232770189) (lf 50583239802948) (lf 69827176546366) (lf 95119232770189))) (node (node (lf 14295670937) (lf 1107989974220161190) (lf 123710025195679) (lf 3342675)) (node (lf 6375858207) (lf 140750441922736) (lf 7047274597) (lf 105565196386356)) (node (lf 1876133) (lf 7315529805) (lf 1153052362061512880) (lf 139652204838996)) (node (lf 4228243495) (lf 9076798002144061571222) (lf 141304358772929) (lf 4228243495))))) (node (node (node (node (lf 2483101701) (lf 16040468655) (lf 119311441764553) (lf 3195139)) (node (lf 1237015) (lf 1531963) (lf 140202699612319) (lf 3211615)) (node (lf 14966595743) (lf 1613893) (lf 128108608659657) (lf 117659824472116)) (node (lf 15369347237) (lf 15906513101) (lf 811091) (lf 125359358771296))) (node (node (lf 9887797112474236461060) (lf 12953460911) (lf 6376087635) (lf 3211543)) (node (lf 18143619768329) (lf 35738356211759) (lf 9445746397716005126304) (lf 94568200896536)) (node (lf 35736342732817) (lf 125358554284229) (lf 16040960235) (lf 105565599039546)) (node (lf 11879637129) (lf 1712209) (lf 17114783959) (lf 11879637129))) (node (node (lf 1433759) (lf 3557187603) (lf 6241820749) (lf 3260715)) (node (lf 32437539397651) (lf 106115691405487) (lf 59930162274341) (lf 100066027552796)) (node (lf 106113677893785) (lf 468418346611163204) (lf 15906480301) (lf 125357211287616)) (node (lf 129205167038635) (lf 5839167571) (lf 16846250171) (lf 129205167038635))) (node (node (lf 11879456905) (lf 12148162724) (lf 53332690034719) (lf 3227975)) (node (lf 14832345229) (lf 9371810785588751483038) (lf 468430992672604198) (lf 109962706092076)) (node (lf 1859755) (lf 1486246157188972620) (lf 16040960209) (lf 15034081376)) (node (lf 1062946280693907620) (lf 990910679573217476) (lf 140204578824415) (lf 1062946280693907620)))) (node (node (node (lf 306264566675865605) (lf 12819226791) (lf 119311441666201) (lf 3293443)) (node (lf 47832447000599) (lf 105015911211163) (lf 1843297) (lf 3342687)) (node (lf 12819095703) (lf 55530236715013) (lf 15638257865) (lf 139650057355316)) (node (lf 56628540203047) (lf 15906611405) (lf 2056439) (lf 139653278580836))) (node (node (lf 112711552966797) (lf 11879686289) (lf 14967070931) (lf 3244315)) (node (lf 2147688456) (lf 69823350956063) (lf 6913040483) (lf 105563317338136)) (node (lf 53328528744465) (lf 1468220762757857351) (lf 1941613) (lf 116560715481146)) (node (lf 127555161342116) (lf 12396576851988690042896) (lf 16577650871) (lf 127555161342116))) (node (node (lf 3288473613) (lf 12282405043) (lf 123709890978005) (lf 3244337)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 486445941139210276) (lf 10469629980)) (node (lf 123708011454621) (lf 114912455614661) (lf 69826438324327) (lf 13893173320)) (node (lf 59926672416811) (lf 5839151123) (lf 999532) (lf 59926672416811))) (node (node (lf 14027202705) (lf 34088551858214) (lf 69825364451415) (lf 3260747)) (node (lf 2214846487) (lf 4362584112) (lf 9076870068535266394310) (lf 117659287601196)) (node (lf 55528894341157) (lf 1794255) (lf 17248886993) (lf 15436734566)) (node (lf 1062946280693858444) (lf 51682885648406) (lf 9445881521099734106302) (lf 1062946280693858444)))) (node (node (node (lf 40133852274697) (lf 1450033) (lf 123709622395033) (lf 3244301)) (node (lf 10256777044239291965458) (lf 1126004372998013082) (lf 53332622934048) (lf 3244399)) (node (lf 18144022470681) (lf 11953940561512800755716) (lf 1908937) (lf 12214460470)) (node (lf 1499303) (lf 663631) (lf 2056419) (lf 1499303))) (node (node (lf 647185) (lf 11879686289) (lf 6510321755) (lf 3277089)) (node (lf 88520954929289) (lf 69823216705583) (lf 15772459235) (lf 116558433779736)) (node (lf 87046201075363972919820304) (lf 117661570236615) (lf 7315693613) (lf 126456320278586)) (node (lf 127555161325704) (lf 123709085556881) (lf 1007707) (lf 127555161325704))) (node (node (lf 3288604689) (lf 1499315) (lf 123709890928797) (lf 3244351)) (node (lf 102265185861787) (lf 105015911309487) (lf 8707908163813707907236) (lf 123155772080156)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 16040943847) (lf 125357748158536)) (node (lf 486415151055323172) (lf 14698602707) (lf 2089087) (lf 486415151055323172))) (node (node (lf 5570224147) (lf 105015642841239) (lf 105785658223678075989245982) (lf 3342673)) (node (lf 6375596059) (lf 141300197744817) (lf 9076870068535266164902) (lf 139649520484396)) (node (lf 1315106069726666756) (lf 1679437) (lf 1153052362330144944) (lf 123159530176596)) (node (lf 4228259887) (lf 122609976533143) (lf 9408965512754617893054) (lf 4228259887)))) (node (node (node (lf 13490069641) (lf 1369121227842879504) (lf 6376104027) (lf 3244303)) (node (lf 118209782210711) (lf 35738356244535) (lf 123710025212065) (lf 3252619)) (node (lf 53330676293663) (lf 125908377215173) (lf 7315742763) (lf 123157516910646)) (node (lf 15503646887) (lf 1712335) (lf 1859763) (lf 15503646887))) (node (node (lf 1216014783430770704) (lf 12953460881) (lf 6510321749) (lf 3211559)) (node (lf 14563877001) (lf 96111964126363120197550110) (lf 1925347) (lf 126454038577176)) (node (lf 106113677910169) (lf 44535120453701) (lf 15906726061) (lf 13893107776)) (node (lf 1342130966965370923) (lf 14027399313) (lf 8523833403) (lf 1342130966965370923))) (node (node (lf 9731940489) (lf 434226) (lf 995415378645057692) (lf 3178821)) (node (lf 10805813403) (lf 140200551866527) (lf 1892455) (lf 98967589650476)) (node (lf 1368229) (lf 745549) (lf 16040911023) (lf 14228774996)) (node (lf 130303739125901) (lf 6174711890) (lf 69827176415294) (lf 130303739125901))) (node (node (lf 14295670941) (lf 1107989974220161174) (lf 140202833862871) (lf 3178845)) (node (lf 3468267126628559306774) (lf 140750441922720) (lf 57731273498697) (lf 109963242962996)) (node (lf 12148121765) (lf 6241755205) (lf 1153051262549885104) (lf 123159664394326)) (node (lf 7449468967) (lf 9076770979996205891734) (lf 17248821441) (lf 7449468967))))) (node (node (node (node (lf 4630585349) (lf 11745452199) (lf 119311441764505) (lf 3227907)) (node (lf 30238247673875) (lf 549473243359494186) (lf 140202699579551) (lf 3244383)) (node (lf 10671579287) (lf 55530505183301) (lf 15638257893) (lf 123157382692916)) (node (lf 15369412773) (lf 14832738501) (lf 811059) (lf 126458870415456))) (node (node (lf 9887797121271134789636) (lf 1450159) (lf 8255168603) (lf 3227927)) (node (lf 2147688470) (lf 35738356211743) (lf 9445746397715736690848) (lf 98966247473176)) (node (lf 53328528777233) (lf 125358554316997) (lf 15906726059) (lf 109963645616186)) (node (lf 11879620745) (lf 53331750395977) (lf 17114783927) (lf 11879620745))) (node (node (lf 113261375897744) (lf 3959873587) (lf 6241820701) (lf 3309867)) (node (lf 50031738724379) (lf 106115691405471) (lf 486445941139456068) (lf 102265050841116)) (node (lf 123705863938201) (lf 468414498119122952) (lf 130307497500845) (lf 126456722931776)) (node (lf 12550791339) (lf 6107603027) (lf 16846119099) (lf 12550791339))) (node (node (lf 14026940553) (lf 1499191) (lf 69825498701911) (lf 3162443)) (node (lf 990879889489084556) (lf 9371810785588483047582) (lf 495453140528185382) (lf 11543371820)) (node (lf 1017911383730471076) (lf 1695949) (lf 17248936113) (lf 15301640271)) (node (lf 8707655931444491223180) (lf 1761367) (lf 140204578824383) (lf 8707655931444491223180)))) (node (node (node (lf 1122313) (lf 16040452263) (lf 123709622493385) (lf 3326211)) (node (lf 47832447049751) (lf 855786745484361882) (lf 53332690051153) (lf 3178861)) (node (lf 14966579351) (lf 55531042086981) (lf 15638241481) (lf 102266795671606)) (node (lf 161631833538599) (lf 14832738445) (lf 2023651) (lf 139653412798566))) (node (node (lf 112160656195725) (lf 1450157) (lf 14967070875) (lf 3277083)) (node (lf 10805780631) (lf 34638576148527) (lf 7181475939) (lf 109961363914776)) (node (lf 53330676293657) (lf 1468229558850879559) (lf 7315742821) (lf 117660227125306)) (node (lf 1044931881714614408) (lf 123709085556937) (lf 2056315) (lf 1044931881714614408))) (node (node (lf 2214731785) (lf 12550840499) (lf 123709890977949) (lf 3260721)) (node (lf 102815008792731) (lf 140200686117047) (lf 130307497435301) (lf 13892812828)) (node (lf 106113677861009) (lf 110514274869385) (lf 69826438291503) (lf 116561655005256)) (node (lf 59926403964965) (lf 12470404365078758055954) (lf 999516) (lf 59926403964965))) (node (node (lf 7674638256168252833928) (lf 34088551858198) (lf 69825364418591) (lf 3293515)) (node (lf 4228128799) (lf 4362584096) (lf 9076870068535266394278) (lf 123156845821996)) (node (lf 55528357404677) (lf 1925327) (lf 17248886961) (lf 17046683727)) (node (lf 1433647) (lf 47834259308566) (lf 9445881521099733975230) (lf 1433647)))) (node (node (node (lf 1188963496839159812) (lf 35737416622125) (lf 1008925627905638600) (lf 3326221)) (node (lf 100615985504407) (lf 1126002723126591642) (lf 53332622835744) (lf 3285391)) (node (lf 35736342749213) (lf 11953940565911115702276) (lf 1925227) (lf 13893025846)) (node (lf 1892519) (lf 647239) (lf 2056403) (lf 1892519))) (node (node (lf 385055) (lf 12953460881) (lf 53332555816989) (lf 3178789)) (node (lf 119307817394327) (lf 69823216705567) (lf 1876195) (lf 117657945423896)) (node (lf 88521357631641) (lf 126457663258823) (lf 7315497005) (lf 139650460008506)) (node (lf 1400875) (lf 14027432081) (lf 1007675) (lf 1400875))) (node (node (lf 5436088337) (lf 1532083) (lf 123709890863261) (lf 3277119)) (node (lf 119857371906203) (lf 105015911309471) (lf 1044961022799544484) (lf 125354795368476)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 17114718443) (lf 126457259802696)) (node (lf 486415151055323148) (lf 119861130461395) (lf 69826438225983) (lf 486415151055323148))) (node (node (lf 12147990681) (lf 105015642742935) (lf 123710025195735) (lf 3195219)) (node (lf 4228112407) (lf 141300197630113) (lf 9076870067985174806694) (lf 100067638165556)) (node (lf 1417381) (lf 5436448837) (lf 1071986469257216176) (lf 125358553464916)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 17249067233) (lf 7449485359)))) (node (node (node (lf 13490135177) (lf 11215908654132681342992) (lf 6241869907) (lf 3260687)) (node (lf 100066162573463) (lf 35738356244527) (lf 9445746397716005191888) (lf 3187075)) (node (lf 18143888220177) (lf 125908377247941) (lf 7449960547) (lf 125356540198966)) (node (lf 15503646887) (lf 1695943) (lf 1728691) (lf 15503646887))) (node (node (lf 1302673) (lf 1466419) (lf 53332555767837) (lf 3227943)) (node (lf 972865490711134344) (lf 96114251527134608856825886) (lf 1876069) (lf 139648178307096)) (node (lf 123705863954585) (lf 40136939708425) (lf 130307900350637) (lf 116561118134336)) (node (lf 102816082665643) (lf 15101206673) (lf 17114816747) (lf 102816082665643))) (node (node (lf 10805715085) (lf 3557179428) (lf 1826911) (lf 3227973)) (node (lf 88521223397517) (lf 140200551833775) (lf 61029808136231) (lf 100067101294636)) (node (lf 1400997) (lf 745551) (lf 17114718383) (lf 14362001487)) (node (lf 130304007577741) (lf 5704925252) (lf 69826371108926) (lf 130304007577741))) (node (node (lf 12080873624) (lf 1107986125593821334) (lf 123710025162911) (lf 3244381)) (node (lf 10805829787) (lf 1153027620231053472) (lf 7047274569) (lf 12080242740)) (node (lf 15369347237) (lf 7315497029) (lf 1007715) (lf 125358687682646)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 141304291655872) (lf 7449600047))))) (node (node (node (node (lf 2483134469) (lf 12819226795) (lf 123709622509769) (lf 3252619)) (node (lf 30238650343447) (lf 549473243359494170) (lf 8265145767599913156766) (lf 3277151)) (node (lf 12819095707) (lf 55531042054213) (lf 15638257865) (lf 125356405981236)) (node (lf 125906229502117) (lf 15906480325) (lf 679987) (lf 139653010145376))) (node (node (lf 95118293082253) (lf 12953460911) (lf 14967087323) (lf 3277079)) (node (lf 1677901832) (lf 69823350956087) (lf 9445746396616225063072) (lf 100065759117336)) (node (lf 53330676293661) (lf 1630279) (lf 16040943787) (lf 12482895930)) (node (lf 15637815461) (lf 53331750395921) (lf 16577781975) (lf 15637815461))) (node (node (lf 1187857) (lf 3691405331) (lf 6241755165) (lf 3326251)) (node (lf 50031738707987) (lf 140200686117051) (lf 486445941139456036) (lf 105563585773596)) (node (lf 106113677893777) (lf 468418346611163144) (lf 1067481769849749676) (lf 139650862661696)) (node (lf 1053944579064430763) (lf 5704933395) (lf 8255283293) (lf 1053944579064430763))) (node (node (lf 11879587985) (lf 30239992635415) (lf 53332690001951) (lf 3195211)) (node (lf 1302559) (lf 1581121) (lf 495452590436827174) (lf 13892943916)) (node (lf 1351717) (lf 1794253) (lf 16040730801) (lf 15302516836)) (node (lf 1062946280693907596) (lf 52232641470487) (lf 140203773386943) (lf 1062946280693907596)))) (node (node (node (lf 13745036271621) (lf 16040583343) (lf 123709622493337) (lf 3350935)) (node (lf 10256632915856673923090) (lf 1126004372998078634) (lf 53332690051105) (lf 3244397)) (node (lf 14966841503) (lf 55531042021381) (lf 1908965) (lf 105565330604086)) (node (lf 161635054764071) (lf 8707854109071898083468) (lf 2023635) (lf 161635054764071))) (node (node (lf 112161730035853) (lf 106114751766673) (lf 9224371956933029675162) (lf 3326235)) (node (lf 10268893321) (lf 34638576148511) (lf 7181492323) (lf 10201194520)) (node (lf 53330676293649) (lf 1468229559387799623) (lf 7315742765) (lf 123157785346106)) (node (lf 127554490237064) (lf 14027432137) (lf 1040507) (lf 127554490237064))) (node (node (lf 3288473609) (lf 1482931) (lf 121510733455517) (lf 3309873)) (node (lf 120409073885339) (lf 140200686117039) (lf 1062977070778040516) (lf 116558702215196)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 13503516619794991923246) (lf 117661166649416)) (node (lf 59926672416805) (lf 14430150867) (lf 8188166236) (lf 59926672416805))) (node (node (lf 1812127763) (lf 30239925518358) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 6375612447) (lf 35738289045536) (lf 8781695141208057757862) (lf 125355869110316)) (node (lf 55528894275589) (lf 1925339) (lf 15638077617) (lf 17047347326)) (node (lf 3288719403) (lf 51682885550102) (lf 9445881521099197104318) (lf 3288719403)))) (node (node (node (lf 1188989885118226436) (lf 35737416605713) (lf 977398781112287384) (lf 3162383)) (node (lf 118208171548823) (lf 9224227823600260169882) (lf 53332488618016) (lf 3309935)) (node (lf 35736342749209) (lf 117111747322053) (lf 7449976939) (lf 116560447045686)) (node (lf 12282355879) (lf 778319) (lf 2056371) (lf 12282355879))) (node (node (lf 647199) (lf 1581233) (lf 6241869909) (lf 3309861)) (node (lf 119307280507017) (lf 69823216672815) (lf 15772475619) (lf 123155503644696)) (node (lf 106113677910173) (lf 126458200178887) (lf 13429720636300764741676) (lf 109964048269376)) (node (lf 32438747504683) (lf 15101206729) (lf 8523833451) (lf 32438747504683))) (node (node (lf 5436219409) (lf 1482805) (lf 121510330736797) (lf 3326271)) (node (lf 1286173) (lf 140200551866551) (lf 1062975421309026468) (lf 126454307012636)) (node (lf 8264866511433774596240) (lf 8560262142083443753096) (lf 16040943791) (lf 139651399532616)) (node (lf 486415151055273996) (lf 1744981) (lf 69827176546398) (lf 486415151055273996))) (node (node (lf 14295474329) (lf 855784546461073558) (lf 140202833862875) (lf 3227987)) (node (lf 6375596055) (lf 106115624206496) (lf 1908841) (lf 102266661453876)) (node (lf 1482917) (lf 6241787981) (lf 1153052362329948336) (lf 126458065109076)) (node (lf 4228243499) (lf 8191327264458147414166) (lf 17249067201) (lf 4228243499)))) (node (node (node (lf 109961364504713) (lf 11879702701) (lf 8255152219) (lf 3293455)) (node (lf 117658348617879) (lf 35738356244511) (lf 8302034753247350751392) (lf 3219847)) (node (lf 35736342732825) (lf 116561924391109) (lf 8255299691) (lf 126456051843126)) (node (lf 11208532105) (lf 1827023) (lf 1126035161941164210) (lf 11208532105))) (node (node (lf 1433745) (lf 3691421747) (lf 6510321741) (lf 3309863)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 59930162520101) (lf 94568469331996)) (node (lf 123708011454623) (lf 44535120453641) (lf 15906676941) (lf 117660629778496)) (node (lf 12550774955) (lf 8265082710607389065360) (lf 17114816731) (lf 12550774955))) (node (node (lf 14026940557) (lf 3557179428) (lf 53332690034775) (lf 3342661)) (node (lf 14832345243) (lf 140200551833759) (lf 495453140528414790) (lf 102266124582956)) (node (lf 1466533) (lf 876623) (lf 140203773452463) (lf 14362992726)) (node (lf 130303739076749) (lf 6174711876) (lf 141304358985967) (lf 130303739076749))) (node (node (lf 14228553880) (lf 1107989974220062870) (lf 140202833862815) (lf 3277149)) (node (lf 10805829783) (lf 1153027620231053472) (lf 7047258185) (lf 13893009460)) (node (lf 15369412773) (lf 7315628109) (lf 1007699) (lf 126458199326806)) (node (lf 11879702699) (lf 9076798001593970114710) (lf 3162371) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9b23c7c31b07c5 0x6c23c8c3eb0b0e 0x1d523c9c5090336 0x1123cac4f90336) (w 0x79a3cbc1490272 0x604131428b8516 0x185c34e86488f33 0x14c3cdc03b0436)) (q (w 0x1e7e11685728f3b 0x18323d0c5b50b95 0xbaa306c0010c1e 0x14ac2e547a38426) (w 0x1e9e1b7845a8f4b 0xd8c302869b0cd1 0xfc17047a98002 0x8fc12e47ab807a))) (q (q (w 0x1ebe11f825a8f5b 0x18123d8c24104b1 0x1862302c0010c0e 0x401d86030d3e) (w 0x1ece09382ec8c0f 0x8e40d980650af5 0x1ede0c287b58a1e 0x8e43dcc02703d5)) (q (w 0x1ef61de84a28f77 0x79a3dfc12d05d9 0x96a3e0c1eb02ba 0x640d847c38482) (w 0x61c26847c58472 0x72c17547c78a82 0x6aa3e4c2850b96 0x14ac2e747cb846e)))) (q (q (q (w 0x4fc0a980448f9b 0x1f4611681aa8f9f 0x9623e9c23105f9 0x59c12c47d582d6) (w 0x1f6622084928faf 0x18823edc50f0ea5 0x1742310c03b0c1e 0x1f7e29587dd8862)) (q (w 0xf0c3f0c44507b5 0x1f960a780448fc7 0x1f9e12c81670365 0x17323f4c24d04c5) (w 0xf3c1fa47eb888a 0x115422683708fdb 0x7ac02f857a8fdf 0xfe23f8c5410466))) (q (q (w 0x11742eb47f3879e 0x1fde08f82f08feb 0x13b23fcc1050139 0x13423fdc4b10a0a) (w 0x2fc14347fd8a1e 0x1ffe1e783fa817f 0x27a400c2a705d5 0x200e13c827d0216)) (q (w 0xd8c30c869f0ccd 0x42406a48058076 0x202611b8578900f 0x15ca405c50d0e0d) (w 0x1a54321480d846e 0x1d6c022462d8c5a 0x203e2cc83e28c87 0x1322408c31b099e))))) (q (q (q (q (w 0xd52409c4ab09f2 0x11e42174815876e 0x60c28881ac902f 0x8b411b86e09033) (w 0x8a40c081a89037 0x207e2d183f8903b 0x20861db85fb0af5 0xc92411c3c307b9)) (q (w 0x20961aa83530702 0xa42413c24f04c5 0x5dc1314829858e 0x6cc0ad81b09057) (w 0x20be1118044905b 0x20c611181970361 0x112419c2c904ed 0x80610088358202))) (q (q (w 0x64c41bc25304ed 0xb242c8827e9073 0x112419c1971066 0x92c13142c5858a) (w 0x20f6411877a9077 0x20fe16685a50bd5 0x6ca420c1930351 0x94c13e48439036)) (q (w 0x6b2423c193108b 0xc6c26a48498322 0x21362c582909097 0x15fc2e6484f84f6) (w 0x214e2da85cc90a3 0x16bc42ac5330b95 0xcc42d383fa90af 0x216e28986fa90b3)))) (q (q (q (w 0x104c205883d0ee5 0x21760018260907b 0x6ca42fc19b035d 0x1762430c181045a) (w 0x12c42674863854e 0x219e0bc81ae90cb 0x21a620981450179 0x21ae11681830365)) (q (w 0x112436c1bf03c5 0xb0413d486f832e 0xb3c168804490e3 0x75c28d81ba90e7) (w 0xb4c13b41d183a2 0xb5c13d41d7832e 0x21d610f804484ef 0xb1243bc4650bb5))) (q (q (w 0x183c33742c38586 0x20f2162c62906c6 0x33c1b8460f8822 0x21e60df8294907b) (w 0x11243dc04f05e1 0x168c2f6487d819a 0xb6c022487f88f6 0x6043f4488185b2)) (q (w 0x76e0ed80e49107 0xd8a442c2d3051d 0x12d426848878cce 0x222e18d84ce9113) (w 0x221243ec1bd10f9 0xb541484885837a 0x2214022888d819a 0x22462c085cc911f)))))) (q (q (q (q (q (w 0x1d02449c2b104d9 0x15e244ac143028a 0x176a44bc55d044a 0x16ec14248998b02) (w 0x96c2c383dc9137 0xd140288342913b 0x22861e183ea913f 0x147628b851d0989)) (q (w 0xcca451c5af0b95 0x180a452c3370a16 0x12ac26348a78d3e 0x180433283629153) (w 0x19c10180448c03 0x22b61de84a49157 0x15ea417c23b105d 0x164c2f548af8a26))) (q (q (w 0x22ce0cd84ec9163 0x12cc26748b58ab2 0x89402248b78a72 0x22ee0bc84d09173) (w 0x129a45ec11105d9 0x13aa45fc5fb02a2 0x1352460c553096e 0x230e258831b0a06)) (q (w 0x112462c31d07c5 0x1952463c10300ce 0xafc464c61d0d2a 0x8d417f48cb8076) (w 0xa42467c14d119b 0x172a468c2510582 0x13c2469c4c70afa 0x12c42d383310a06)))) (q (q (q (w 0x235e04c827c91ab 0x22ea3f2c13d0fc9 0x131a45dc4b10a0a 0x29246cc5cf0afa) (w 0xac0f548db8106 0x237e0c484e291bb 0x18261b186090cd5 0x64c13c466b8cfe)) (q (w 0x238e05981a891c3 0x9ea472c2370af5 0x141426848e78132 0x164c28884d091d3) (w 0x23b614c827891d7 0x208a477c30707bd 0x160c1ee48f1860e 0x12ac26248f38992))) (q (q (w 0x23de1e183d891eb 0xd8a47cc11f05d9 0x61413146698cd2 0xf6a47ec59711f7) (w 0x49c17848ff8786 0x240e0ff81c69203 0xbfa482c16b0f61 0x12ac26f49078532)) (q (w 0x186630c803a9213 0x292485c7c30e69 0x884022490d8116 0xca42714221845e) (w 0x2446045826c921f 0xf6a489c1931005 0x245e12e89158b0e 0x181a47ac30711e9))))) (q (q (q (q (w 0xf6a48cc087010a 0x10ec1ed491b8afe 0x247e25787a8923b 0x9e2490c5810b9d) (w 0x236c41949238b16 0x249e14d82ec924b 0x20d2494c5b510a9 0x20d613e827b0416)) (q (w 0xf8a495c3a9068d 0x14ac2e8492d8b1e 0x24c62918578925f 0x1732337c66f06c5) (w 0x24d62da89338882 0x7a48ac91504b5 0xbe205cc0610172 0x12e42cf49378452))) (q (q (w 0x156427549398b42 0x20c1f6493b8b42 0x24fe00e81b0927b 0x19724a0c29904d5) (w 0x17fc000465d8d36 0x16bc2ed49438d3a 0xf2422f83e8928b 0x8e400d81b0928f)) (q (w 0x252e0df81649293 0x25360ba81bf03c1 0x253e25884b30ac1 0x17042d282d70bd9) (w 0x254639187470e1e 0x24524a9c89104b5 0x8dc17f49558862 0x2566258893a92af)))) (q (q (q (w 0x133a4adc5af0b99 0xf0c1f6495d8a1a 0xf662bf83d892bf 0xb1c17f49618b9a) (w 0xe841cd857892c7 0x14e425984d092cb 0x1e9a4b4c50f12cf 0x1ebc38747a786d2)) (q (w 0x17c42c585ee92d7 0x17c600c806c8bdf 0xf0c4b6c32907d9 0x25c611a830092df) (w 0x25ce16e82df0089 0x126423f882f0aed 0xb2402249758bf2 0x15243fa42c98596))) (q (q (w 0xa642a485d892ef 0xe2c291837092f3 0x9e24bdc5790af6 0x143c26c497d832e) (w 0x9e404a886e92ff 0xb0417b486f84f6 0x260e218895a9303 0x134e0c184b109a5)) (q (w 0x9624a0c1891281 0x26162e889610986 0x26124c3c57f0b91 0x170c1b84985847e) (w 0x21cc2ae85ee9313 0x126e24d81530f9e 0x262e2aa853b0aed 0xbf24c6c01b00d9))))))) (q (q (q (q (q (q (w 0x15642bc498f8222 0x1fbc36249918a0e 0x264e21889528fdf 0x1cb24cac5430aed) (w 0x265e397873508ca 0xa3243ec87d03cd 0x6f4146c2930b2e 0x1564458893a8527)) (q (w 0x24ee13483ec9163 0xea30ec6950c39 0xff215ec2bd1192 0x12921fbc3f70b1e) (w 0xfda1fec39f0736 0x79a464c09708fa 0x60c26c47cd8f9a 0x169c3fd49998a82))) (q (q (w 0x185c34e86309337 0x6240d846318076 0xb0c287826b0032 0xa424cec2f70532) (w 0x20bc066899f84aa 0x20124d0c5c1058e 0x1d9a4d1c46d08d6 0x143c2bd49a58a1e)) (q (w 0x26a64d08962934f 0x21cc11d83bd0aed 0x1b724bac9750bde 0x150426c49ab8f5e) (w 0x26be2aa85ea935b 0x9442e181c3051d 0x7404c88689363 0x26ce394804490d3)))) (q (q (q (w 0x9ea4dac09907ed 0xba4dbc5ab0136 0x18ca4dcc5f1071a 0x127a319c64d0d2a) (w 0x1a42326c413076e 0xd8c2a786670d3e 0x26ee21d88528d2b 0xa324dec5c3051d)) (q (w 0x14ec1b880cf03b6 0x33c4c441db8a86 0x262612a828d051e 0x9c4dfc1bf03cd) (w 0x21f643e80e49383 0x21f401581d91311 0xa3a0ecc86d1382 0x1f0c391487d837e))) (q (q (w 0x7660ed81d89313 0x63a0edc23310e9 0x18f433383630a96 0x1a14341869b0d3e) (w 0x7ec21b844308de 0x10ec4c3891c8ccf 0xedc203849c8d0b 0x111448a487588f6)) (q (w 0x20f24e1c6c7130f 0x270407285430a76 0xb4c16a8045004e 0x1cec4aa89c303b2) (w 0xac3e641d992d6 0x17142e181bd06e2 0x10ec44780450b5a 0x1cec44a8141026a))))) (q (q (q (q (w 0x7644b589c304a2 0x1a74346853683b3 0x2622332c3630cca 0x1a7431a41d983b2) (w 0x17fe00081730bfe 0x1f361eb825700fd 0x16bc2e441d983b2 0x22562c284c6907b)) (q (w 0x5924e0c59309d9 0x19c10049c3896a 0x72440d81d880cf 0x17c42b4830083b3) (w 0x245e21d89168403 0x9c07282010515 0x8043e049c58586 0x143c3984201804e))) (q (q (w 0xf7c0b384c30356 0x9ac0c4843b122e 0x1c3439a823f107a 0x271e14c843b10a6) (w 0x17ec4e4c7c30e5d 0x21cc4e28301138e 0xc1c1a149c58402 0x7644aa89c4938f)) (q (w 0x272e21d85c8938b 0x25120e0c1c103c5 0x273615c826d01ee 0x27160ec89c505ed) (w 0x271417b82010591 0x1f0c394420183b2 0x1ebc38a82f70582 0x272a100c1d90402)))) (q (q (q (w 0x25fc39849c58a56 0xc0c4e5852b0986 0x24741ef81670afe 0x1f0c397843b122e) (w 0x80610087cc939f 0x1cb2301c6030001 0x66410847cd8116 0x274e2c684d693a3)) (q (w 0x9ac4a286670bb1 0x17ca333c2991222 0x258a4eac5a50b82 0x261436a49638bee) (w 0x17ec369899d0876 0x188a4c2c23f0602 0xea453c001114e 0x261c4c2461d8c3a))) (q (q (w 0x8040ec89870d86 0xbf24c2c1d91302 0x10ec36985fb0cce 0x199e2d7823f0d96) (w 0xc0c261897f0da9 0x199c41e83df0a56 0x261c4b186d9139a 0x1a843d68167047e)) (q (w 0xf0c04583ea8ccf 0x169c19884ea92c7 0x7644c28666933b 0x261c36189870402) (w 0x7660ec89810402 0x8040ec89870d99 0x199e3e186c483b3 0x11ec2504981930e)))))) (q (q (q (q (q (w 0x273648d85cc930b 0x275e39984fd0e49 0xbfa4ecc4ab09c1 0x1124edc2cd0bee) (w 0x7644c049dd8772 0xe842b041d98402 0x121e1cf84868403 0xefa244c39f0911)) (q (w 0x93c3cc43bf8736 0x231e1cf88c68ac3 0x2752455c3a11155 0xe844a7498185ae) (w 0x11c61cb8470929f 0x11ca237c39708dd 0xe642a74473872e 0xeae1c983aa8a9f))) (q (q (w 0x1e522a8c3990aa1 0x143c435479589fe 0x224e122889290d7 0x22120ebc25103ad) (w 0x13e4454488584a2 0x1fbe39487ee9153 0x2522269c50509a5 0x94442749498a26)) (q (w 0x1a561cc8694909f 0x223a24dc5fb0935 0x25944bd488f84a2 0x6305800092f7) (w 0xea305c61b0075 0x187c01d46178c2e 0xd8e33683628077 0xf3230dc6750799)))) (q (q (q (w 0x19dc1e6461f8cf2 0x185e34e8616879b 0x221a301c69f0c05 0x1a7c30d466d8d3e) (w 0x198e34d86628c37 0x18f2312c69b0c49 0x1a6c1e6463d8d36 0x63448000879b)) (q (w 0xd8a01dc6890075 0x196430843638d12 0x185632c86148c23 0x18ba314c6590c51) (w 0x196431c462f8cb2 0x190632c86408c73 0x195a323c6590c8d 0xe5419546578cb2))) (q (q (w 0xcb61ca832c8657 0xcd2197c395065d 0xe741994335873a 0xcde1ce83368667) (w 0x26a232cc39d1149 0x14c40b946758bee 0x250c30286350cd2 0x13bc2c684f28cef)) (q (w 0x13ce12a829489df 0x1ea2214c4290b8a 0x1644426467988c2 0x34422588168d13) (w 0x20a234dc3d10b8a 0x1704147469d8b82 0x205e12186048d3f 0xcd2259c4b30b3d))))) (q (q (q (q (w 0x20a61fb83f90b4e 0xdc2426c5c5085d 0xfe2443c1bf137a 0x16ac06a809b0212) (w 0x26a611482f6914b 0x11400c822b0351 0x9f413c809505a6 0x5d40c981650b1a)) (q (w 0x127a115c251037e 0x1a2a4dec4a70bc2 0x11bc02989d58c42 0xbac2e680ef0836) (w 0x277e2d7894505da 0x27861de85f50af5 0x278e1de85f5094d 0xc7a303c7610c0d))) (q (q (w 0x279626a84d1070e 0x11ba4f3c45d0bd9 0x18b40dc49e98d0e 0x11a4402462d8192) (w 0xc1c47949eb88c2 0x27b625584e291e7 0xdc221ec43d07b5 0x47c36949ef8e2a)) (q (w 0x20c05349f1825a 0x27d637f837093e7 0x27de2dd82a110ed 0x18061d586010ce1) (w 0x19c615482ab0c15 0x133a4fcc73b06e1 0x2572281c3190a06 0xad42ed495d8632)))) (q (q (q (w 0x27f61d1849493f7 0x176a4ffc2cb105d 0x15242764a018542 0x16ec23489fa9407) (w 0xe641cb85d693f7 0x4ce3188132940b 0x281e07680ef0bb5 0xf6a049c8a70125)) (q (w 0x11ba1e2c3c50836 0xa7c17648a78d06 0xf142374a09822e 0x24301863a878b) (w 0xe4c1cb84949417 0xddc1ba83de941b 0x284607a80a4941f 0x1862509c8170cd1))) (q (q (w 0xbc250ac2b9056e 0x20c13d4a17825a 0x286e1db84a29433 0x135a50ec3b10945) (w 0x1d6c1b84a1f8606 0x288e22e85da9443 0x169412582cd04f1 0xabe157826c944b)) (q (w 0xbb2513c02b071d 0x4a43054a29822e 0x28b6122826c9457 0x27fe18089ff05f5) (w 0x167a517c0130155 0x101c2504a3187a6 0x28d63b288049467 0x124251bc6e51009)))))))) (q (q (q (q (q (q (q (w 0xa1a51cc393072e 0x19ac2244a3b81e2 0x1e0c2fa878a8cd7 0x28fe0c38262947b) (w 0x22ce2d484b91165 0x8c40ec4a418a0e 0x28ce23d8a329487 0x29162aa85bd0bd1)) (q (w 0xaba523c58309c5 0x1a52157c245010e 0x3a41434a4983ea 0x292e2da87ea81d3) (w 0x92612483c70b11 0x3a614f80e905d9 0x1ee21e3c2470b11 0x10ec2e64a4d845e))) (q (q (w 0x29461a58570949f 0x1732529c44512b5 0x18bc3374a55886e 0xa14143851b0192) (w 0x295e143806f0c5f 0x175a3e3c4b50f8d 0xa9c2ed4a5988ca 0x26ba52ec5af14b7)) (q (w 0x170c2fa82d70b4a 0x298623d87ec94bf 0x8ce11983b51329 0x15d24cac2470c05) (w 0x92c13e4a638746 0x299e2c085d894cb 0x1284253847f13b9 0x29a61db835693bb)))) (q (q (q (w 0x19a2535c0ff0139 0x21c2536c32b0cc6 0x8e445c487184a2 0x21f612a887c9173) (w 0xa94537c11b05d9 0x29ce2da870c94e3 0x29d6041845d1051 0x244a53bc4b109e1)) (q (w 0x51c4b84913849e 0xc4c306865e94f3 0x29ee19484de8cbf 0x15ec2b882030401) (w 0x29f62dc85d68407 0x137a53fc4b70b3d 0x2a0e1f48a818b06 0x2012542c2130351))) (q (q (w 0xf3c1f14a878b72 0x2a2e18588169513 0x2a1a546c3c307d1 0xe141924a878b6e) (w 0xfd4086809c870b 0x15f42e443fb87f6 0x2a4622e87ec951f 0x1392549c329068d)) (q (w 0x4843ec4a958312 0x2a661e1891c952f 0xaa454dc2ab1009 0x2a7e0c484e6953b) (w 0x1312550c52d0cd1 0x225412c4a8f951e 0x2a8e40b825a912b 0x15f42624aa58c16))))) (q (q (q (q (w 0x119c22f8804954f 0x2aa609782f088bf 0x29c4151812f1009 0xbda555c2eb05e2) (w 0x19a2556c2990222 0x17342e5837f0866 0x2ac62d985cc955f 0x2ac45554ab38866)) (q (w 0x2ade1ba8804956b 0xfb255cc08b12dd 0x10ec2494abb8b0e 0xfb42c3826e957b) (w 0x19b255fc08b0652 0x11c2560c433087e 0xca41f74ac38d06 0x2b1e21f8804958b))) (q (q (w 0x214621d88511239 0x86a3e6c7cd0151 0x16c42d988050a6a 0x185c32485cd0ba2) (w 0x16c429785ca9593 0x19bc566c21b1597 0x19245648433087e 0xa8c15286210c2e)) (q (w 0xd4600d83508c93 0x1252564c5130af1 0x17aa567c051009a 0x15642d085e9021e) (w 0x10cc21f8aaa95a3 0x16c429a8ab495a7 0x2b2c56985cd0ba2 0x11ec2fa85e8956b)))) (q (q (q (w 0x2b5655385ca95a7 0x209a4acc50112b1 0x60c2684827830a 0x1fb256bc4b10a82) (w 0x16bc4314ad98806 0x2b6e09b804490c7 0x13b256ec22d11b9 0x267256fc553096e)) (q (w 0x2b6a4cec553096e 0x5ac10d4adb828e 0x2b8e2c284c895c3 0x5bc5514ae584b2) (w 0x2ba600e81b295cf 0x9e2575c3071139 0x1382576c19b0b52 0x182a577c1f503e2))) (q (q (w 0x25405e4af18c7a 0x250c32d831095e7 0x2bde2aa883e95eb 0x14cc12c85810b95) (w 0x111c5504af982d6 0x224440b85cb0872 0x10e45584aa18b02 0x5bc550825a9563)) (q (w 0x2582550c72704c2 0x2bf61838afb888a 0x1ffa57fc44112a5 0x2c0604c85ab080a) (w 0xb24022809504fd 0x1ea213fc2350446 0x5840d44b03895a 0x10d42308492960b)))))) (q (q (q (q (q (w 0x2c1e11f87d4886b 0x2c261ee85830989 0x2c2e299816b1129 0x2c362d8852d0b95) (w 0x2c3e2fb82cd05f1 0x28c248dc91b0b91 0x592518c5bf0b46 0x175a105c2070416)) (q (w 0xca423284df0afa 0x1b3636683709623 0x6ba589c5af1265 0x9f2031c1ab00c6) (w 0x17b258ac253033a 0x2aa58bc4770b7e 0x41404f4b198022 0x2c7600d81b29637))) (q (q (w 0xb3c58fc55d0bd5 0x2c8e16082f89643 0xbda592c3a30921 0xe1c1924b2795b6) (w 0x2ca6127882a864b 0x1762595c3870af5 0x139a596c2a90a9a 0x182c2a5863d031a)) (q (w 0x2382597c4ab100a 0xfb2598c2510582 0x94c4704a47948e 0x65c16e827891c3) (w 0x48422084969667 0x2a160b38a84966b 0x2b6a59bc44d085d 0x2ce618082f9059e)))) (q (q (q (w 0x2cee2e082d70bd5 0x9e259ec5af0bad 0xfa2085c27d0216 0x2cfe23288770afe) (w 0x2d06182830b0f51 0x243a5a1cb0d155d 0x1252487c4fb0956 0x4bc24b4b458752)) (q (w 0x15940d54b478752 0x27b22b2c19b09de 0x65427649ed89f6 0x88c56d4b498972) (w 0x2d2e17c82fb0447 0x9e25a6c59d07e9 0x2d3e128819705a6 0x2d46031801f035d))) (q (q (w 0x2d4e16489b70089 0x2d5601f801f1061 0xb2253bc50514ed 0x29b25abcb4b14f2) (w 0x2c6a536c46508c2 0x94413c4b598b56 0x16a453b4b5b8582 0x16342684b5d8336)) (q (w 0x2a0654083ec96bf 0x2d8625584fb098d 0xdc25b1c43b1229 0x1a2c2384b658ede) (w 0x5bc264468b8c42 0x11441b84b678616 0x15fc2e54b698896 0x2db6194875696d7))))) (q (q (q (q (w 0x13225b7c22d0ae9 0x2dc625584fb060e 0xb20bec17d0381 0x1ca41b841c18712) (w 0x2dd6373837096e7 0x25724cec5071339 0x12c4281495d8a7e 0x23a625888e88a07)) (q (w 0x2cca569c5a315a5 0x17dc5904b338b4a 0x23d627d88f49643 0x29520bec53d02f9) (w 0x16844584b778b66 0x2b762a18adc9163 0x2012443c255110d 0x140456b4b798d96))) (q (q (w 0x29b61cb8a6c95af 0x27724f5c39713d5 0xe5c4d143fd87fa 0x117e1cb845e9347) (w 0x256a33cc3970cf1 0xe8427749dd8876 0x16fc5b94b7b873a 0x133a5bec5c10b7a)) (q (w 0x33c4264b7f8b32 0x14ec2a98528909b 0x6245014b818386 0x2e0e1e783fa9407) (w 0x95425c81751295 0x18c631881309297 0x9e40b2820705c5 0x10cc4024b858216)))) (q (q (q (w 0x2c3445185cd0a62 0x10fc2e84b878b5e 0x33c1484b898a62 0x255438b4b8b8b8a) (w 0x27bc0df8428971b 0x38c4df838b0a76 0x38c3e044298462 0x271438b49bf8462)) (q (w 0x27bc226871b089e 0x26fc539838b0a76 0x57c14a44298852 0x1ec438649bf8b86) (w 0x1bd406f8167137e 0x115c22789ee937f 0x1bd44df8b8d089f 0x13ce2e184f288af))) (q (q (w 0x241438e853909ad 0x113c25d84f30e1a 0x115c4aa871707c2 0x1bd421486dd01be) (w 0x256c39040df9652 0x240c10382fc889f 0x25d422c4207838e 0xda41b785250a4e)) (q (w 0x113c2fb8675040e 0x384218871500f6 0x1bd206fc0df0852 0x26ba06fc0df1326) (w 0x14cc2e740e18b7a 0xbec11d8872840f 0x14cc38e44298602 0x115e01d8696889f))))))) (q (q (q (q (q (q (w 0x11662ed81fd0bad 0x17dc59c82230851 0x149611b82f68447 0x1c5c03d87c30de9) (w 0x1c8438d85bb149e 0x8dc18085fb0a4f 0x1492481c7150446 0x1c54481870d0586)) (q (w 0x13fc1838b0892eb 0x2abc0b488169327 0x26be12d82611596 0x272a4dfc2991289) (w 0x1ec38b8827089e 0x113c4d786f4889f 0x113e38d85af0e26 0x88c18087210bf6))) (q (q (w 0x25d411d86dd0e2a 0x9640e685ca92eb 0x1c324e2c2410512 0x14ec4f749039206) (w 0xa2c0678b098a86 0x1c54161802701ca 0x240c4ba823101be 0x37e4ba823105ee)) (q (w 0x33c06e8b0903cd 0x37a06ec1bd051a 0xe0c2b940db81b6 0x1704590428b8af2) (w 0xe0c22787208707 0x37436e80db0d12 0x1c5409b882f15b6 0x149a06dc0df0296)))) (q (q (q (w 0x1c5411180df0296 0x36e06d80dd8e1a 0x1e82111c5971641 0xb0c06e444f8a56) (w 0x1c5406f814701b6 0x376163869e81b7 0x33c2e2825510f1 0x149e158826a81bf)) (q (w 0x14a234fc54506e1 0xb94105820f03be 0x13cc2e18107111e 0xdc416188810976) (w 0x37c12a802b004e 0x8fc48841df837e 0xb9629e869e8417 0x253225dc5af10ed))) (q (q (w 0x14f6066852983b6 0x221a34fc1951295 0x77e06f802b03be 0x1cf243cc38b01c9) (w 0x14f4279488792aa 0x37c0df81df06e2 0x77c29e828c81bf 0x33443c44f3837e)) (q (w 0x19c0ba852903d2 0x6fc0ef84f3129a 0x2d3c02240df81be 0xb0c5a541df8216) (w 0x228c3b741e994f2 0x149e122852689e7 0x14a6284819b16f5 0x14f6123808504dd))))) (q (q (q (q (w 0x13ce29585f709e5 0x13cc287823712c9 0x17d455a876289e7 0xe441cf83a10bde) (w 0x240e14c82ea90f3 0x21e6400876f10f2 0x17d43b18a71158d 0x172c565876f0b66)) (q (w 0x85c2bc88a30ba2 0xe8443c8213042a 0x21e628783910736 0x22a24a5c16b1151) (w 0x85c30c496582ce 0x1f2a4bac66d042a 0x1c5253cc50f030a 0x16d45b9898110f2))) (q (q (w 0xe8445185cb0ede 0xdac1b6839f06ca 0x151c279873b0a56 0x13ce373836d06ca) (w 0x228a43cc29b05d5 0x85c4024ac78a56 0x2ce62c0825a9613 0x2dee2958b4b8b96)) (q (w 0x14ac44187a10e51 0x13ce2798b7b0dfe 0x1dba5bdc5ab0fd9 0x16d42d78b731302) (w 0xdb41cf83650742 0xc1c2654b8d86d6 0x21dc5568492971f 0x2a8c5a14aad88ca)))) (q (q (q (w 0x1bfc5c8cb670722 0x1d8c2d784ab1652 0x15dc2fb85fb0ede 0x8dc3b3876b0e96) (w 0x1cec28785090a26 0x13dc279839b0742 0x215c11686e69727 0x174c2fe8577134a)) (q (w 0xb9c279839b0742 0x1d6a5cac48b1726 0x1734366843b00f6 0x2e344c08729126a) (w 0xdb41cf83650742 0x10ec477472986d6 0x20145778aaa972f 0x17345a385310b66))) (q (q (w 0x2c3425583910ba2 0xca42394b9994e2 0x4bc02b84df092a 0x1a0c34886210aa2) (w 0x2aac337866d15de 0x29c45cc8433087e 0x1c542558391161a 0x1d9c3b5874b0e52)) (q (w 0x13dc28785090a26 0x4bc31047298ede 0x2e4c5ca87289733 0x17bc10989028e53) (w 0xe7c1d085f50aee 0x128a481c4f30736 0x84c2b682f10222 0x1b9a2b6c39b073e)))))) (q (q (q (q (q (w 0x143c3b3822d10aa 0x7c58281e2972b 0x2c160c0804100ea 0xb40d4816103c9) (w 0x2bf43ad8079003e 0x1b9c0c08b050d9a 0x1d9c3a58b9510aa 0xdb41b2850f0a26)) (q (w 0x2e34279836b0082 0x281c0298804805b 0x145c0fa837f0836 0x1764451895b05da) (w 0x16bc15388010bb6 0x1c541c889030ede 0x2e4c3948763005a 0x1d2c2558b90805b))) (q (q (w 0x142428987670ed6 0xb437f87630a1e 0xb437f8b3909ee 0x2dcc0b3886c8083) (w 0xdb41b287c304c2 0x10c42b684f306d6 0xe7c2008b7a8adb 0x2174055439d873a)) (q (w 0x254c2b680408e53 0x1065c9802d0dfe 0x1043738af91349 0x2aa2016c02d0dfe) (w 0x2012020c671042e 0x16ac473456d80ae 0x2156125882a8ecf 0x10ec36680770eb5)))) (q (q (q (w 0xdb41b289530882 0x1bfa1b2c76306d6 0x2dba1b2c36510aa 0xb4279839b0742) (w 0x84c1c88ab486d7 0x1cea1b6c6e70ec6 0xdac1b686ff846e 0xb42ba83650e2a)) (q (w 0xd961d0839b09e6 0xbc42188111093d 0xdb61cd839f12b6 0xe7e3b7873b0426) (w 0x1dac19484fd068d 0x201402680550a52 0x200456582a90e2a 0x110c21b8a0705d6))) (q (q (w 0x16bc1c8895b05e2 0x15d4109822d0dce 0x1d6c1d0839b09e6 0x1024209875f0e96) (w 0x1cec3b7839f081e 0x15d41b285fb0bea 0xe6c279802d0ae2 0xca42a743658742)) (q (w 0x1d7c3a585d707d2 0x10341b0841d0836 0x122c3ad8449073a 0x188421b86810d32) (w 0xaa438a8535100a 0xbac40088a31596 0xbc408f8129022e 0xdac373836d12b6))))) (q (q (q (q (w 0x17d439d876f0b5e 0x15d410983910bf6 0xe6c279802d0ae2 0xdae1b286b10742) (w 0x1d8c37f8213142d 0x13cc016857506d6 0xd9435883a10736 0xd9604183ee805b)) (q (w 0x22821b5c41b0b99 0x50c17b436d88ca 0x9e45ac88368723 0xe7622385d08737) (w 0x239a1cfc32907d1 0x23ea1d0c5ab04a2 0x94413e44f38496 0xbb2340c0830a53))) (q (q (w 0xddc24a46b18542 0xf4c42646e78926 0x100c3c746ff889a 0x12dc2e18b808e2b) (w 0x19403581b08e77 0x14140bc8b508e97 0x170412a89388eb7 0x1d8e01687968ebf)) (q (w 0xb0a022c02d0089 0xb444742c3805a 0x1dbe01687ce8ed7 0x20ba3cbc02d0fc9) (w 0xb441a47cf805a 0x76e01681da8fcb 0x19d2417c02d10dd 0xb424d4675805a)))) (q (q (q (w 0x20d601689a08937 0x220242ec02d10e5 0xb44b9486f805a 0x19e016806690e7) (w 0xdc2164c02d0591 0xb41154371805a 0x88601682208457 0x22e2440c02d13fd)) (q (w 0xb456d488f805a 0x239e0168b569173 0x9fa481c02d16a5 0xb4593427f805a) (w 0x25ce0168b689273 0xb92214c02d0851 0xb406f42e5805a 0x77e01681de81bf))) (q (q (w 0x1c52016c02d03d1 0x1c5622981e9879e 0x11ce24b841b08e5 0x20da4d0c55909d9) (w 0x2a924d2c1890532 0x60c26a49ff83e6 0x3d40544aa98962 0x1e0c47a8784956b)) (q (w 0xff63b183fc95b7 0x1214582c55d0089 0x2c9e43985ed0bd6 0x2d4e2e082510b3d) (w 0x15c25abc0830151 0x9da5acc5590a0e 0x1564569427784a2 0xc742a284d896d3))))))))) (q (q (q (q (q (q (q (q (w 0x2dbe25a859e8a8b 0x2e062fb8559107d 0x12925c6c31d06e1 0xf4c2174b91880e) (w 0x2e565c684d49727 0xa025cdc1970089 0xd0a5cec2d704a2 0x36c3614b9f86f6)) (q (w 0x2e8616b887e81b7 0x13ba4e0c9c115a5 0x13b25d1c5090ab2 0x270227ac4f50cb2) (w 0x292232cc5590a12 0xfc0ac49c18a2e 0x219e0c9886682b3 0x26da524c873105d))) (q (q (w 0x13c25d2c04510e6 0x1ac2b9419d833a 0x223c3c9406b8ae2 0x2ea618c8370974f) (w 0xbb25d5c1410089 0x6640224bad8532 0x16fc24085e8975f 0x1e7e284879e9763)) (q (w 0x112438c09910e1 0x17ca5d9c14d0276 0x9fc0d84bb587e6 0x66c13f4bb78336) (w 0x2ee61dd899084ff 0x15d45ddc3a30685 0x5ac3764bbd8606 0xd1444f8014977f)))) (q (q (q (w 0x67625c819c802b 0x92c25c81771709 0x28ec52b4b858336 0x116434a85d69477) (w 0x42c05b8ba694af 0x13c42cd827d1783 0x2f0e0cd85a90a12 0x96a58ac5a91629)) (q (w 0x29ba5e2c08f00e2 0x145c34a4a6f8556 0x18c25e3c433087e 0x96a5e4c2eb00a6) (w 0x48c3054bcb8486 0x4945a24bcd822a 0x16a404c8844824b 0x8f447648458336))) (q (q (w 0x59c109825905d6 0x74285885f0362 0x14a2285c19b0b52 0x16a40cd82511782) (w 0x2f463e1872c979f 0x152413c859b09e9 0x16a443b85d70532 0x2ce45e9c4650336)) (q (w 0x2f5e550873097ab 0x142c5e1c3331785 0x27dc3814bd9908a 0x2f3c37b884517b7) (w 0x27225eccbd90e16 0x142c5e180990a52 0x66c2d48bd90e0a 0x1c8c2dd8bd29787))))) (q (q (q (q (w 0x1d1c422873f179e 0x1c8a5e1cbc30e82 0x15fc2dd83eb0d02 0x11940cd85a917a6) (w 0x83c27a46818e7e 0x66c5e08a6489eb 0x29962d48bc30496 0xa045e0c161051d)) (q (w 0x20dc102828e9787 0x4bc30e4bcf85a6 0x29bc2ee82ed0a9a 0x2f7610b82f097b3) (w 0x189c312804117b1 0x1b22020ca6f178a 0x2f7e36b8bd98652 0x2f8633686231789))) (q (q (w 0x13925f1c58b0ed5 0x123c1764be583fa 0x28062dd8a0097cf 0x2e6c41b4be98e66) (w 0x2fae28981ae9737 0x20e416a89490089 0x211a5f6c1d70326 0xca41a24bef8b56)) (q (w 0x2f6e5ed86f697e3 0xbb439582990741 0x101436781270d62 0x4943738a9a97e7) (w 0x152c2a68b3f128e 0xca427e81271622 0x1bf437d86c10e06 0x175c2a5866e928f)))) (q (q (q (w 0x1b445438621086a 0x96a21ac6e7141a 0x6242708a878b0a 0xbb414c85d5106e) (w 0x1d3c36884fd024e 0x11945f9877f0e06 0x16ec1f5872c9537 0x2b143964b3f8afe)) (q (w 0x2cfc2ed82a10e4a 0x1f0c3814b3f97d2 0x265e59f899708ca 0x29bc17682a90869) (w 0x1d3c3688127024a 0x1254373856c824b 0x49c155854b05e2 0x2f7c2ed85d7165a))) (q (q (w 0xfbc2bf83c9072a 0x96a21ac12507d6 0x2fce1f586e78b0e 0x10d621a87090efe) (w 0x10cc502854b0589 0x16bc59e8bc506fe 0x2f6c53788a312b6 0x2aba162cb3f17d2)) (q (w 0x160452c8a050a96 0x4945e2862504b6 0x994050894714de 0x49458986d6824b) (w 0x2a6a092c077086a 0x2fbc20a812500ee 0x15c2092c9dd14ca 0x2014289812f13fa)))))) (q (q (q (q (q (w 0x228c2a4854b0a56 0x10cc59e8b2d14de 0x11942d7895b087e 0x10443b887770eb2) (w 0x4bc5a2440b8816 0x10fc219854b100a 0x256c59e8b2d14de 0x2fcc3ae874f0b5e)) (q (w 0x228c22c8bc6886b 0x10d42d7895b167a 0x1bec5628702886b 0x2b3221ac4350e12) (w 0xe5c01d89eb0c9e 0x2f8c375464f88d2 0x193c0238217105e 0xbc41768b2d0532))) (q (q (w 0x2c4c1bf848f0da2 0x1dfc2d785cb12b6 0x265c128843508ca 0x102c09280830132) (w 0x4964ee8a650bfa 0x102e4a282991071 0x160c2ed89a509c5 0x1cfa327c3e90afe)) (q (w 0x2b1439b49479142 0x1cfc4a3873d0822 0x1d1420580830132 0x211a4a3c12514ca) (w 0x1cfc4d2c5ab0132 0x496092894708ca 0x2fbc4a3c0790829 0x496594812493fb)))) (q (q (q (w 0x2a6e301863b0319 0xa642ea8a95106d 0x64c54282ea959b 0xca43278acd04c2) (w 0x2ec3bd875109fa 0x2fbc3e1872f17da 0x1f5c0d440bb8f0a 0x160c2718189111e)) (q (w 0xca4542c3ed0b0e 0x1dec382875109fa 0x14c10a8630967f 0xa3a5a2c2ed05d6) (w 0x223c0d44bc782ba 0x23842c58bc717c7 0x8ac3768b450532 0x1d043b080a10326))) (q (q (w 0x2f225e3c25101ae 0x16ec15086b1165a 0x28406b8bc70e5e 0x3625e3c7410ec2) (w 0x2f3406582f10096 0x2cb430286070c56 0x98430785810012 0x1b4c5e587c304b6)) (q (w 0x2284235846d178e 0x1dec59f84110ee6 0x20c04c8095016e 0x29943c287050176) (w 0x12e09287410ec2 0x2faa05dcafd0f05 0x27f400e81770326 0xb8a025c0b10096))))) (q (q (q (q (w 0xb8a065c10102b2 0x5d411581a9043e 0x76c0d440d98326 0x2fb439a412582ea) (w 0xf5c20a80b10f86 0x2a120acc04b134a 0x13f40418095016e 0x1de420887570652)) (q (w 0x2eb441c40b78f1a 0x2dc03b86d9024e 0x26943c081590ef2 0x12c3a3878714ca) (w 0x5663488550816f 0xf0c03a843d0db1 0x1c2c4a384110ef2 0x26943c08787016e))) (q (q (w 0x15c24a404b8096 0x201409782f1016f 0x2cb459e8a6f0a96 0x11944ad843f0866) (w 0xdf457a421f8b5e 0xc6c286834e887b 0x183e4ee87768c0f 0x193a4a3c3bb06a9)) (q (w 0x1044cb436586ca 0x2c441cc89f70dbe 0x1c92020cbd108ca 0x1065e8804113ee) (w 0x2f4402089f713ad 0x2f6c5e8846517d2 0x13f419483648083 0x219a327c46506cb)))) (q (q (q (w 0x20da4cbc01d0a22 0x251a065c5290196 0x2f3c5d545298a26 0x162c2c8888d017a) (w 0xc6c2888352911b 0x223c4164947803a 0x27f600e89d78a26 0x23b2532c84517a9)) (q (w 0x1f0c39682ed04a2 0x16a43688703024e 0x12e427a48ed8336 0x14140bc885e89eb) (w 0xfac2bf8bd290bf 0x26fc5cd4a8588ca 0x7405e8141026a 0x26fe23283650e6e))) (q (q (w 0x1b02340c8450d01 0x27743b84af59626 0xfbc1ca821e9623 0x183c4238083043f) (w 0x269403b8b1108ca 0x6c42898040967f 0x4d403380d9111a 0x28405e81931072)) (q (w 0x269459f804b04ca 0x2c4423284348083 0x119410f860e81b3 0x269458880410106) (w 0x11416a88388083 0xb1406c808303ae 0x11940208019003a 0x269413280a11622))))))) (q (q (q (q (q (q (w 0x2c4c368404180ee 0x102c0418bf281b3 0x10406c846515ea 0x20c5424041934a) (w 0x36603b8b11162a 0x3644768a6515e9 0x1cda020c041108a 0x26fc1b2809513fa)) (q (w 0x12c4d2873f08ca 0x2c4c36340d98e8a 0x106020868101b2 0x3663e18bed0e5d) (w 0xd9445087510106 0x114169872e843f 0x50409a87c31072 0x4945df4135817a))) (q (q (w 0x25413081930283 0x1e0a162c01d026a 0xb16162840b932e 0x10d656688bd0179) (w 0x10d404186e707d9 0x10d61b2832909fa 0x247c26f854b0f51 0xd141a383750012)) (q (w 0x9842358435001a 0x2f2c27e832906ca 0xbb402a861c8c1f 0x2f141a38acd0c4e) (w 0x10d44af800d0106 0x99405084fd0652 0xb143a8443588da 0x26943bd821f086a)))) (q (q (q (w 0x1d8402584450da6 0x1e143a08b2d12b6 0x2c043bd421f8b5e 0x1d843a883350c1e) (w 0x2544fe42c58f0a 0x87c3b982c501b2 0x10438287410096 0x11427a88e081b3)) (q (w 0x16a400c8b15012a 0x2545d3421f8336 0x32c05e4135826a 0x2540a082608197) (w 0xccc53b87830196 0x16a43a081350a16 0x364422821f0336 0x10602580410e0a))) (q (q (w 0x102025c50f13c9 0x219c412404190aa 0x269454c87808197 0x1043bc80410f0e) (w 0x1734560861881b3 0x1dc06c41359596 0x161c49e88388283 0xca4176829904b6)) (q (w 0x1d5c19a8b010f02 0x1e3403c870b024e 0x9840b38840843f 0x87c00e82f10426) (w 0x50436c8787024e 0x1d1c06c80790e16 0xa6447040d98082 0x49c06c85a905da))))) (q (q (q (q (w 0x1d1c3c381410db2 0xa8438640418082 0x62427740d9854e 0x14c05b41418a92) (w 0x87e08d8b98816f 0x9aa162c5911699 0x5ec436443583f6 0x7d4533826a82f7)) (q (w 0x41c06a44f583e2 0x256c5f38a5a8a17 0x1882307c5af054e 0x153c34a8699074e) (w 0xa3c2858294874f 0x189e53a85da8a17 0x2d7a048c6250121 0xe5c2ee46258306))) (q (q (w 0x2ca437c46818732 0x209602b84968dcf 0x2422177c12f05de 0x183c39e484589f2) (w 0x223602089dd0e2e 0x23b63058ae704c1 0x1b0a484c3211511 0x1043d78b1300ee)) (q (w 0x183c37a488d911a 0x1b0a446c041111a 0x16bc499891f80ea 0x183e020888d0c1e) (w 0x1be230fc60d0c3d 0x183c446c70f0f5e 0x1c6a307cb290082 0x104307893d8f5e)))) (q (q (q (w 0x27f65948704937f 0x6b2307c60f137e 0x18c24dfc175032a 0x1e43824a65940e) (w 0x29de594870a94eb 0x29c45658b091555 0x1043d78720950b 0x1063078a770c1e)) (q (w 0x183e53889751555 0x25d62dc84610bb5 0x5ca54cc81704b1 0x250c33486351596) (w 0x228c00484c3102e 0x10dc221826107ba 0x96c48a85870486 0x1ba231ac9dd0ec2))) (q (q (w 0x14ac0e7816710da 0x84c39588a304c2 0x1dcc09682f10f86 0x18d602086350d66) (w 0x254c12d84371425 0x1eee3dd876a90db 0x1622436cacb10d9 0x2c22509c817079a)) (q (w 0x18443394ac19596 0x283c1a083ab002e 0xf7c24b80ab00a2 0x1460fc84e0802f) (w 0x18d43a08b630e79 0xeae10482008683 0x2f8a31ac24b0f31 0x14c42e446738216)))))) (q (q (q (q (q (w 0x2b3629685c8941f 0x222257ac5410af5 0x280c2ec4b0982fe 0x4a430c4a038a4e) (w 0x2cfe157862e9623 0xb9c1eb834113f9 0x2b024fec9dd0ba6 0xbac1768215022e)) (q (w 0x2e664f882ec969b 0x13f419485d509c9 0x17545404bab86ca 0x2efe1b284fd0652) (w 0x2cba5e3c3c3073d 0x11ac2368531113e 0x1b4418388f50652 0x144c40a4b2f8daa))) (q (q (w 0x2f2603a86c8902b 0x2f3e209801d1029 0x2f3a5e9c52b1151 0x27f44d28755066e) (w 0x2f5619b8814979f 0x144c4478b1d0089 0x2c740cb81aa963b 0x2a5edc513111e)) (q (w 0x2e010816d0022 0x28aa010c009102d 0x3bc3184a2b822e 0x2c4608b8b108c63) (w 0x235a5f1c44d1099 0x110c50748d78b56 0x1a8406f86a2941f 0x215411586da97cf)))) (q (q (q (w 0x209c3984be997ce 0x1d444186be97d7 0xbc40948a9c97db 0x63450583dc97df) (w 0x9842c2824309c2 0x1baa505c3c304b6 0x1e725f9c6a30742 0xbb423681f51582)) (q (w 0x16bc4a285d905d6 0x1e764ad84370886 0x1e7417581f513bd 0x16bc2ec89fd0916) (w 0x145c5f088a08f3b 0x640d449df8baa 0xc861c4832097c3 0x9da0cec5a90339))) (q (q (w 0x16945ce42778b4a 0x2ec62d18bb0973b 0x2aa2464c4091191 0x16945a945058a0a) (w 0x14a600d85289553 0x1962214c5f70851 0x16a413f46598b46 0x1596284856484ff)) (q (w 0x2e12593c5a5164d 0x94c5e14b538b52 0x32e03c80ca970b 0x2a1d3c399074d) (w 0x16ac438400b8616 0x2f0e1268a3e90e3 0x77a524c5a51491 0x16d44e241df84a2))))) (q (q (q (q (w 0x2e3e27f8b8e938b 0x32a5dbc5a9176d 0x85456040cb803a 0xbac02986309583) (w 0x2ca437a463185da 0x3c444c826c97eb 0x63c29340f181e6 0x299e533891097ef)) (q (w 0x2fe62d4819b0501 0x2fdc2a786410d31 0x226c2ec81fb0a42 0x1aa2290c2450a4e) (w 0x14cc15087eb17d2 0x16bc35785cb0f3a 0x32a34cc4f30d72 0x2f1a065c4130a26))) (q (q (w 0x13f403a86d1165e 0x269419b80cb1792 0x27f426d8b2d140a 0x2cbe2878b088197) (w 0x32c5e4c8a30a56 0x32e34c85af0fd6 0x1a6627e84f90ea5 0x77a5f4c0750dad)) (q (w 0x66c5a9817700c6 0xb9c2e985a90a12 0x2fde5c5837096a7 0x2b8a5fdc2511362) (w 0x632571c2590606 0xf8a5fec90f165a 0x16542e185c5171a 0x30062ea84de97ff)))) (q (q (q (w 0x20c2ea8a9f106d 0xa64194895f178e 0xe845768bd4953f 0x212a5eac413003a) (w 0x9c2601c511096a 0x5060458a670282 0x289e1d88543144d 0x106c602c3c907d1)) (q (w 0x2aee55d8910980f 0x189e2dd86271125 0x2c3455882430ced 0x2a22604c25b1146) (w 0x5ac6044c0b8606 0x22c55d4c0982de 0x11bc30d86829577 0x145c25784de88df))) (q (q (w 0x30362e28b8c8c37 0x12ca607c53f099d 0xef424f44b38b86 0x14d4297866e9823) (w 0x2b2c1bf866a9827 0x21b260ac8a312b6 0x23ea60bc89d0612 0x10cc6094c1984a2)) (q (w 0x307620c8b8c9837 0x106c4e04c1f89b2 0x2706451895b06fe 0x10ba610c53f09b1) (w 0x982611c3ff0ff2 0x9144884c2582ce 0x30a60098346984f 0x30ae15582a90f35)))))))) (q (q (q (q (q (q (q (w 0x2d32616c89104d9 0x295652a89150886 0x13525a6c4430cc9 0x14440c28c2f896a) (w 0x62c48c4c318636 0x1d9a619c26b04da 0x294c5f34c358496 0x30e631a86e8986f)) (q (w 0x1c5c61dca53123d 0x30f615388550d4e 0x13e427f8aed0ea9 0x289a620c251187f) (w 0x1a84191cbfb0646 0xa6435486a314a6 0x1b025fdc8570542 0x19da621c6db01be))) (q (q (w 0x31162558b7116ce 0x310462283a10e9d 0x19b44538a56988b 0x28142458c45140a) (w 0x277c50548a78b5e 0x23c1f64a0b940a 0x19b43308623065a 0x229c1e18a0b11e2)) (q (w 0x283c21b8c431796 0x228c4ad87eb140a 0xaac15385af161a 0x229e14c8c410552) (w 0xc9c04c88c91735 0x23c4023889f0e5a 0x172c221852d100a 0xc1c2d7895b16ee)))) (q (q (q (w 0x229c393872509fe 0xaac150829917f6 0x229e61e88570552 0x12ac1948c0106c9) (w 0xe8457687710eee 0x1cac3a68c4104a2 0xa8414c88a70d66 0x27bc0ba8adc914f)) (q (w 0x1b0c43e85c30b8a 0x1c5c06c86dd14a6 0xa9c14c8857114e 0x32c5a98788914f) (w 0x1e22464c71d04ae 0xe84576877d177e 0xa646098629011e 0x1c7412887650d72))) (q (q (w 0x2f2c4ad84371146 0x232438383230dde 0x1c743988a530daa 0xa6445387530eea) (w 0xc8e15582a70542 0xa843548857186d 0x2bb45e748a78d66 0xa9c14c824b0196)) (q (w 0x7443048c984ae 0x23243f5891e90c3 0x23262d78339054e 0x1c5c2e585331871) (w 0xc8c45382a71192 0x9445ea48c98b5e 0x1cb2505c299123f 0x256c21b89df10d2))))) (q (q (q (q (w 0x16bc2e585310bae 0x117455086c50e4e 0x2a8436281450c9a 0xa9c1508a0b0dee) (w 0x37c36148698556 0x36442b86dd14a6 0x1c5a434c2a710d2 0xa64434872b123e)) (q (w 0xc8c45382a70542 0x247c39848699192 0xc8c43486b90e3a 0xc8e15382a10532) (w 0xb9c02089fd0d65 0x260c19148698ba6 0x2d4c5f4432390d2 0x2bb45f448a78196))) (q (q (w 0x95c12580cb14a6 0x1e72065c2a70532 0x18cc09848c98646 0x7d40298a070436) (w 0x4c62ec82eb05da 0x21a424585af10ae 0x2322319ca530646 0x2dc2319c6330eca)) (q (w 0x2132464c8f5039e 0x13d43cd484d8862 0xbac1768123022a 0x215c3ba44f58d02) (w 0x15962b2879e8d03 0xccc2b28bfd0eed 0x1dc40c087170e9a 0x19bc32085d90a92)))) (q (q (q (w 0x14ac298852d0872 0x16bc3ac85cb12b6 0x218628988608acb 0x13d438b89a50ac9) (w 0x98227ac6e910c2 0x13d438085659812 0xc8c3ba87590d02 0x1a0227ac6330d66)) (q (w 0x21a424581310c66 0xc8e2d784f50646 0x74227ac3191841 0x191c024860502d2) (w 0xbc460988050cd2 0x2b045e588a31596 0x7464ad84370886 0x1814319c16904c1))) (q (q (w 0x30640e886a48c8f 0x1aa435380df0d46 0xa8415382ab0552 0x294c35086af0646) (w 0x742340c6af0f3a 0x74615482ab0542 0x304c5d586410319 0x229c38186fb0e12)) (q (w 0x294c4ad84371146 0x247c57682a9054e 0x16bc50282510742 0x30ec37a479d8532) (w 0x21a450281d10f3a 0x1e762d782a70d02 0x32c39381d10ded 0xa84340879d0e1a)))))) (q (q (q (q (q (w 0x146454f40cb854e 0x74637186f10cca 0x21ac5af8019105d 0x2fca3cec50f0306) (w 0x228c295879d03a2 0x12f44ad84370886 0x247c128829915da 0x11f406a41d18532)) (q (w 0xdbc3d382970c9a 0xcdc0b0825501be 0x83427487970402 0x23ac2ba88151032) (w 0x143c20983b7003a 0x35611681830a82 0x294c3618add063d 0x1b740c189ad01aa))) (q (q (w 0x143c2e98a0503a2 0x32c2d782990646 0x3564348681054e 0x1b7c2a082530f39) (w 0xa9c06580d50e1a 0xc8c34082990542 0x85c10a8a648197 0x16bc52982eb05da)) (q (w 0x16bc50288690916 0x294c09840d58196 0x32c434848b0b5e 0xe2418f40cb81aa) (w 0x4c6027879a81ab 0x2f720e8c19102c9 0x30aa1c4c6711456 0x193617880ab009e)))) (q (q (q (w 0x19343cec5af1409 0x205658184c88f4f 0x28dc60c8b0d0ddd 0x10dc22188830dba) (w 0xa9c3d3812912b6 0xbc240cc2a90556 0x4a440248699582 0x110c475c869114f)) (q (w 0xaac4ad8acb086e 0x206640c879d0552 0x310c010c02104c1 0xf141e188230b12) (w 0x146428b86870bae 0x4a44028a2b0c3a 0x1e744fe848b0f4e 0x16bc40c82a90556))) (q (q (w 0x228c4ad8443086e 0x10dc3ce8868878b 0x2b2c453895b0886 0x256c21b8443078a) (w 0x294c15482ab0f3a 0x7d428b8804878b 0x228c2ec84370886 0x14c3ce85af12b6)) (q (w 0x1e9e176811705d6 0x2c345f543c5878a 0x1e743268129100a 0x110c21b82a90556) (w 0x20661e282a112b6 0xaac5658ac117dd 0x19340108a2a9047 0x206437b825b113a))))) (q (q (q (q (w 0x256c21b84431046 0xf143ce82a10552 0x17d443f40218f4e 0x1bac326c5c1078b) (w 0x25823d3c6f30dda 0x1822186c443061a 0x17444b085b106fa 0x2aa40ccb770b9a)) (q (w 0x208e17881318262 0x14c42e848699422 0x2c341868804914f 0x7cc17848f596ee) (w 0x1952434c869123f 0x1f8232ac2bf1032 0x2b023f0c7eb0afe 0xdf456049df8886))) (q (q (w 0x2ddc4ef89610ba2 0x1e0a4fec2a513bf 0x30643c54a059832 0x172c3908a0b8a66) (w 0x232a507c5ad0b82 0x85c4fe82831422 0x247c17888690042 0x247e29a85d090d3)) (q (w 0x258c238866d0d05 0x8a4fec021054a 0x1e0ea81d3000e 0xa3c1ea81630b3d) (w 0x1bca011c5c11716 0x37c36c41d390fa 0x247a1eac5c10de6 0x2b2c4028a658886)))) (q (q (q (w 0x4a408b82a316ee 0x14cc5024a9f90d2 0x29943378615000e 0xf1438d8b771596) (w 0x93414c828f036a 0x2a862d28b84940b 0x28450287191636 0x47c12682990522)) (q (w 0x21a4174812d0252 0x282c0034a05953e 0x2994505c66f0c2a 0x28143908b771596) (w 0xa64010828f036a 0xba4094811f049a 0x8a502ca9f10d2 0xf740bf830313a6))) (q (q (w 0x1c29585330e3a 0x9341eb866f0c2a 0x2b2c5bb83c307ca 0xf9458d8aa114ca) (w 0x1e12682910142 0x47c0038aa10d85 0x9341488b1b0252 0x1c82003c0a107ca)) (q (w 0x47c01080071416 0x29945658b770252 0x29944fe88cb03ee 0x845028b771596) (w 0x4a408b82830532 0x1e43482e9025a 0x18645bb8acb0cd9 0x2d941b98a0f0546))))))) (q (q (q (q (q (q (w 0x1c2e085c30b8a 0x21a409481170042 0x7de01087a6800f 0x4b40fb83d510f9) (w 0x258a0fbc021023e 0xa8c5bb81f70d16 0x4a408b82990042 0x18560038869025a)) (q (w 0xf5443e8aa10db9 0x18540fb83e51636 0x1c1ea82910142 0xa640108869023e) (w 0x1c1ea81d3049a 0xa640108869023e 0x74e2168806800f 0xe5c546864d0eb9))) (q (q (w 0x7de010876d072a 0x1d841eac12d1419 0x1e003829903ee 0x1f020fbc88f1319) (w 0x1144f780270a86 0x18562ae855503b6 0x26ca1e2c2990789 0x1c9450d81390292)) (q (w 0x155439987ef1572 0x17b42f785a10aba 0x1b144b1845d0bea 0xa64386872d0fc2) (w 0x23aa1e2c3c5000e 0x11fc30a464d9596 0x17d42f685eb162e 0x18542c887988c2b)))) (q (q (q (w 0x1b0c221864d0dba 0x292c5bb85cd0e26 0x16d414e829f0536 0x2ada1e2c299078a) (w 0x17344b080570b62 0x10ec24b8a1716ee 0xa8c1528615825a 0x1c393870d0e5e)) (q (w 0x26ec38d468b878a 0xf1434587998536 0x17ac23f8b04878b 0x1952345c5f50bda) (w 0x2af232ac43b0042 0x285c0f9865501f2 0x2a343ae4655825a 0x7da3e0c3950f4f))) (q (q (w 0x286445040298052 0x21a62d288e0900f 0x2aa1e2c299078a 0x1db441148eb809e) (w 0x28fc3c548238042 0x1bcc411812911ea 0x2ddc2e684430c9a 0x8439a85b50eda)) (q (w 0xa7c14d87210496 0xf14411c735053a 0x1ef21e2c0070042 0x1d8a4c6c76308aa) (w 0x11542f784a30aba 0x17d423d89fd8762 0x258c22e89fc940b 0x1fac3628a050e5a))))) (q (q (q (q (w 0x17d42d6870d16fa 0x28143f086c29417 0x283e2de85bf13de 0x1b7450cc1db0aed) (w 0x1934295847f0bc6 0x1b0c5bb85cb13fa 0x1c4c1b983b11496 0xa7414f829b13de)) (q (w 0x1c14c85f51416 0xf142de85bf0b5a 0x28143f086c48bc7 0x162c4704a0b96fa) (w 0x178e2f183c50532 0x1e642d68a4f0e5d 0xa6443483c5000e 0x8400388230bc6))) (q (q (w 0x1bf447a8706800f 0x178e3ae8804878b 0x1e6637a8b630e35 0x155440c884d13e9) (w 0x17bc34389fd0b1e 0x117423886c10bda 0x1c0c04588a10fc2 0x1bdc2e085f510fe)) (q (w 0xa943d78b770dfa 0x1c14c80210536 0x2c5c4f748198916 0x14544e985f5144e) (w 0x21b43d4871d0dba 0x2418184c30a56 0x98444e85cb02ce 0x10dc22184450d86)))) (q (q (q (w 0x254c2c082430862 0x206437a871304b6 0x1c1240cc0070532 0xa943d786fd0c2a) (w 0x1c40c87990546 0x150428689e08c2b 0x7cc56083c50db6 0x2ddc02386fd0426)) (q (w 0x44401486c09033 0x1bec40c82f10fee 0x27d407a832906e6 0x155454688a10e12) (w 0xef4381845d0ab2 0x21fc2f685eb007a 0xa642fa868b162e 0xa600386150b4a))) (q (q (w 0x201a1b9ca4b0d81 0x28144fe870308ba 0x27d42cb85a50bea 0x1bdc1b985bf0b7a) (w 0x185414c80290b82 0x3b45084029800e 0x1f061cb87c086e7 0xc4c01c8c1702e5)) (q (w 0x194431b865b057e 0x130c30180011286 0xdcc44e85cb0012 0x904121844304c2) (w 0x8412d89530b02 0x6014861504ca 0x1bf430a82650ca9 0xa600380010e0a)))))) (q (q (q (q (q (w 0xa20b9c5590be5 0x1c00087051376 0x21b43dd86ec8053 0x172c0b380090a56) (w 0x1cbc3698261113a 0x16041208443088a 0x2d8c3b0825b12a6 0x430a8029057f)) (q (w 0x42421684868627 0x17044e780288c2b 0x2d92000c0010626 0x1bcc28a8a271716) (w 0x24181886d0f52 0x90c36c8261113a 0x10dc2218445047a 0x1db44a9825b0862))) (q (q (w 0xa60108b630f0e 0x1cd414c80070e16 0x1c2c3e180210002 0x601080070002) (w 0x1c6a003c9df05d5 0x15541b843138bea 0x1ef4226898d0a2b 0x115450e46378ec6)) (q (w 0x17a42aa83710ca3 0x196e00087be8cab 0x19443f78b9316e5 0x11ec2f486c50aaa) (w 0x1eac4d947ef8b46 0x1fbc43f820f020e 0xbb408885f515a6 0xb9c396865b0e5e)))) (q (q (q (w 0x72c31647ab8002 0x172c04281f10a36 0xa1c14282eb16ee 0x4157826d04d6) (w 0x2cda316c2450b6a 0x19c2bb47ef87a6 0x172c29586510762 0x7c44ea480793de)) (q (w 0x258c138839508e2 0x287a40cc08b1576 0x11343de4823896a 0x18b450546558caa) (w 0x27ba426c87f141e 0x1d8c08386510fde 0x18b42aa855d05c2 0x11ec17387ab15a6))) (q (q (w 0x22f43284107909a 0x201c000862d16fa 0x16b42df85bd0bca 0x17d423d884d020e) (w 0x4a44ef879a820f 0x417682eb022e 0x1eae16b82788bcb 0x2b4a3f7c00105d9)) (q (w 0x11ec2e086ff0a2a 0x44432881070a2b 0x17d41f2847b0fde 0x1c0c3d78718820f) (w 0x1c24105871e8dff 0x128421883da900f 0xf0c1948a8d08ba 0x1bec1058710909b))))) (q (q (q (q (w 0x1fbc0888807109a 0xf5c05084170dfe 0x1ebc36148078002 0x41c434c6c1109b) (w 0x1c44575871c820f 0x45c09488190dea 0x256417682eb16ee 0x41c19986ff100e)) (q (w 0x122c00080210bea 0x1c143d78798820f 0x145422a8a328dff 0x1ebc40c86f70e06) (w 0x17d424580210c5a 0x45c0888b7705d6 0x145600082ed0252 0x289c4c5847713dd))) (q (q (w 0x10c418186dd1436 0x1c4c48a889d13be 0x45c10985150dea 0x17d417682eb0222) (w 0x14564348001076e 0x41a37fc65b0dfd 0x11c2083c6ff0a2a 0x2ca408345158d0e)) (q (w 0x17345a685ca820f 0x2ddc2be84ab095e 0x12bc57785e4895f 0xbb4175811713be) (w 0x1bf437d870909fa 0x90450545e58002 0x21cc593825b0b82 0x245408884310f7a)))) (q (q (q (w 0x11ec2fa800105da 0x2bbc1848aa48dff 0xbb444e81170252 0x96c17584fd0b0a) (w 0x1bfc3bf875d0e9e 0x1dac37843098002 0x297c39246ff8e66 0x2df437f83710652)) (q (w 0x9041ca8bdf14aa 0xec412d8a8d0b02 0x129c4f1845d08ee 0xbb421881110942) (w 0x105c2fa8001122a 0xf5c050830907ca 0x11ec5c843098bca 0x1bda2f2c5f5076e))) (q (q (w 0x1b6c36085b501be 0x143457783c48dff 0x172c295857b09ee 0x84c4ef84af0dfe) (w 0xbb417581170252 0xf1600086fd0e12 0x172c00484c30cbd 0x16041218261113a)) (q (w 0xce448a844304b6 0x1bfe2fa88748cbf 0xedc2fa865f0789 0x16f44fa43098612) (w 0x11ec5b48bb10ca2 0x1c1a1e2c5590bea 0xccc381895911e2 0xbb437d8111078a)))))))))) (q (q (q (q (w 0x1e8c4c843c58002 0x436083c5076e 0x17043dd43c58bea 0x23a436a86ef0e62) (w 0x59c261852b039e 0x904130889d0b96 0x412d82eb0b02 0x41c5948309078a)) (q (w 0x9042e0872e8613 0x196c382825b057e 0x41e59481070612 0x128a15fc10105c1) (w 0xb862ae85630ec6 0xc261e984811845 0xf1611f82410e19 0x41c1e9c11f0fdd))) (q (q (w 0x1694439868a820f 0x196e1dd88ae8987 0x197e022886f163d 0x1bca3b1c1f105d5) (w 0x45c17589df01be 0x1c8431687ef0e6a 0xf4c36c876d0002 0x1a316c1070042)) (q (w 0x1db400087ef022e 0x18b2003c021020e 0x1ee4022462d90aa 0x7b416a81670a56) (w 0x1e6c01482610b96 0x4a437987210e6a 0x8fc1208213022e 0xbac3f780070b02)))) (w 0x4316870b04b6 0x841e986d90eda 0x1820e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(5,3726571090403085459461),(10,79792941346134117385961476),(11,3579082728196762968068),(17,631423776869611571027643875485),(22,140750441898141),(29,1824000733125787664),(32,139653010686105),(34,11678236816),(37,1031448573710500004),(40,4058752127208773902383),(49,127554490237073),(51,12819243169),(53,1153052362330144913),(72,14647102120587623063570),(73,3173083191552138952708),(91,53332622581777),(92,13423091849),(93,8412724156710349512733),(95,698125016612954162),(101,954832945695694872),(106,116561655931021),(108,837769594772398143),(109,106115086336028),(110,1148524020402372778),(111,12550774941),(112,1153061708850094270),(116,549474892626935839),(120,571991241227755547),(133,1107986125593821343),(146,95118897168520),(152,23575861470594266705412121),(153,237708063957665923211175624720),(154,36875816517902552204034064),(160,574474000999981850562608422937),(172,1765480330611736622),(185,9408965512754148131006),(189,1062952328544780461),(190,129207985635501),(206,127558852591799),(224,108312365498509),(232,1017911384066048164),(233,14966554779),(235,102816619552918),(236,6494033124647932264501),(237,11879686302),(239,1107988324952621200),(244,1031445275377049801),(251,7674750846159809552524),(256,1144045712696983726),(257,77380624464303882124443856),(259,67076988043309),(261,391847256133115929),(271,15089873544343584096289),(272,106114751766686),(273,1148553157863170223),(277,102816619536537),(281,1153052360249286801),(292,549493036313698323),(315,140200283398294),(319,1040437629077037209),(325,1153052362061488304),(326,104466155389082),(329,855786745283059866),(343,32439284260889),(350,311984466314865314643757482000),(351,7084410014100092207265),(353,106115691405456),(354,999917878962077875),(356,106115691372688),(368,633902377953726277413049696413),(370,130307497607341),(375,436899745752399889),(388,5172633493307874108342654270357656),(390,6778691661),(393,1157565304181358646),(400,125357748953229),(401,1026937271796375576),(402,130307430449349),(405,179226167279687),(406,179227241021511),(407,179227241136199),(409,14362935495),(410,15436677319),(411,15436792007),(416,9371954912322101698613),(424,8560226109437932765329),(433,1824016129241759820),(434,6752080344761529720905),(437,8188059739),(438,572010484829167638),(440,15705260236),(441,4228112409),(449,1148553157863235759),(450,125359158362309),(452,980486897386778786308576092185),(456,869299193499590809),(461,7010587004609114628248),(462,7248388125),(463,463922444504809545),(464,968378386040152217),(467,274854729019146898384798203934),(469,1144045712696983723),(479,1008921229187940496),(482,102266795630643),(483,549493036112338963),(486,14647120165776485146642),(490,53331616079897),(492,67626139820100),(507,999917878962077846),(509,74356907868128918665347224),(510,633902377437140877206304964765),(517,8265046669162563010656),(532,17114341536),(538,499933647189983279),(542,4021768550024430632964),(551,1941563),(555,1652863947285708816),(556,69827176415279),(559,32040113316027771239383056),(567,237713202851810149244262924306),(568,12913288357932669026334),(569,866596112242180292797012377630),(579,1008928926708973726),(580,1144036915530088606),(589,1148541614870241441),(599,463925193149628460),(601,9076856556085707235506),(605,69825498636350),(609,1148555359033942160),(617,1062976521021980845),(631,1071984270166769830),(633,15369429173),(634,1044961021390299300),(641,1062976521022054601),(642,127008962543789),(645,9224353924389826543772),(650,14757962765303624187934),(654,499958389490360388),(656,4686022489956019560503),(658,12953567392),(659,69822948237350),(660,118760746303633),(670,30239120105491),(674,8560320691627646886052),(679,1648378493627318318),(680,1648386740300103726),(688,1482925),(690,572012683248181277),(694,262470492148165809931658051614),(753,529870376669163829950157144080),(754,1148541614467653792),(759,1153061708313116862),(760,7674638256168789745804),(767,450384154476036100),(768,32039854998555396720361488),(769,26373931012),(770,26642366468),(771,8449581680390435315910),(772,1806001730732277836),(773,1783468336479453200),(774,27447672836),(775,262472608100391528860559532077),(776,3350793),(778,123160269340827),(779,1751943139087859728),(780,1765453937969971216),(781,490951190235635782),(782,1805986334616305680),(783,3320801289020731703300),(784,1842015131635269648),(786,1112518865903722669),(787,534855084482621865781197496375),(788,3350807),(791,166075907614470545595552214958998208872466),(792,237713202408993703785947955224),(793,3557138437),(794,12282405037),(795,633902377953672232565032067217),(796,3350821),(798,3252519),(800,3350823),(801,954858789118541908),(803,218256615251986),(804,29319329110498870263422992),(806,222852783929048793222167642137),(807,6752080344761731047497),(808,9445746397714998100125),(810,5192928283521803709901256088854673),(811,3350847),(812,1148544913673740454),(813,1153051260469248145),(814,3252549),(815,77380661420849018376011920),(817,3252551),(818,32947139744651717431099436),(819,102265050800156),(820,1783483732595425356),(821,262472305979671137239970709532),(822,1769972933713313868),(823,1837526928123871308),(824,14610393306415957008400),(825,9076622340864584482952),(826,1148524020402225309),(827,269902968419197925831531970564),(828,38387305919409498479542276),(832,7822104104220903350296),(834,7248552021),(836,135802438246554),(837,9408965512753745215632),(842,4095654622005155168302),(844,125357748199527),(845,1013430326977323167),(846,1148524020402372762),(847,15503679661),(856,69823350923296),(870,1053962173263609884),(883,12885426228),(895,1148541614803312841),(906,8449622213886928822429),(916,29139205824517),(925,129208119943341),(933,127557375934609),(941,1040457421427097752),(943,140203236409531),(945,35738289037351),(947,968378385771675801),(951,123708011561121),(967,8449599696438547857609),(968,423386197889835030),(969,127005875372168),(970,900820541996081253),(971,123706736386201),(973,2877912777172151681040),(974,1040463),(975,1153052362330136749),(976,884795),(978,1941626),(979,963822003008692294),(980,3911115110478942191620),(981,9408947465916824043686),(982,3691421732),(983,450613),(984,3959857188),(985,53330676531229),(986,1153051262348198033),(987,1153051262348337297),(989,75566571431390861570900125),(991,53330676531225),(992,14361993295),(993,483381),(994,127554490146961),(995,127558718234797),(996,4501298322049729970221),(997,127556302192804),(998,64684393799417097904922632),(999,12953460894),(1000,127554960015524),(1001,1153027620231028896),(1002,55528894382125),(1003,11073396786),(1004,53332622442525),(1005,128106527227976),(1006,1810540),(1007,1941725),(1008,696349),(1009,5839167517),(1010,9076622340864248823952),(1011,1044931879700439090),(1012,12550840484),(1013,8187977757),(1014,9076798002144061595846),(1016,9445777926758532939921),(1017,9076798002144061595798),(1018,122604070322286),(1019,35737349365785),(1020,100065961246871),(1021,1108016365720871078),(1022,129757741858980),(1023,9076770979996407218326),(1024,69823350890544),(1025,9076761955202617360536),(1026,32039854985043496313012240),(1028,1153052362061512897),(1029,1049449226176331828),(1030,1153052362330144961),(1031,1022438076189417668),(1032,71335183677958597983772873),(1033,56631627382820),(1034,2109620689871418346621656369348612),(1035,218256615301124),(1037,11878793260),(1038,869294245496012936),(1039,9408839395470833500310),(1040,8707908161613006905520),(1041,129757741350981),(1042,436899744678412305),(1043,1876149),(1044,8191327264458147430550),(1045,1482930),(1046,15570698376),(1047,9076653868811560362128),(1048,1044941228704391304),(1049,106115154436246),(1050,1148524020402364573),(1051,104465886920854),(1052,12752183446),(1053,12282405028),(1054,8523710556),(1055,9445881521099196866743),(1056,100617126445192),(1057,1044925282630762540),(1058,60480052568134),(1059,16510279830),(1060,1044931882318594184),(1061,8560320698775009566884),(1062,100066027544604),(1063,855786745819775126),(1064,794709),(1065,753723),(1066,1499317),(1067,8523653165),(1068,8523368657784919367830),(1069,128105184821300),(1070,140200686117008),(1071,127008962437256),(1072,110513066713241),(1073,69826370871351),(1074,1062977070912282820),(1075,127558718251144),(1077,15369347208),(1079,140200551866512),(1080,968380035307593881),(1081,140200551833744),(1083,572024229395619902),(1084,35738087776304),(1085,35736275525641),(1086,137451705688237),(1087,9445881521098324631742),(1088,140750441865376),(1089,12550840493),(1090,1126002723462176941),(1091,995412078766850101),(1092,129757943210148),(1093,8707908163813708046537),(1094,105565331554368),(1095,1450142),(1096,753715),(1097,69822948237334),(1098,486445941139087396),(1099,1153061707910348975),(1100,69825297104947),(1101,571991241496346666),(1102,5704810549),(1103,468414498119122961),(1104,51682885672982),(1105,1040492),(1106,65894427130826513435558043),(1107,6778749005),(1108,59380540940324),(1109,131403519107230),(1110,9445746397715736297617),(1112,9445881511203122495678),(1113,130857454854327),(1114,9408947490659057287351),(1115,129208187396292),(1116,106114550341789),(1117,15839584485),(1119,8302025743848535761049),(1120,1108014716520554694),(1121,1040457422299799716),(1122,8449599696438547857613),(1123,122607426191521),(1124,3800484189480675581997),(1125,311984466277949306299178270736),(1126,1153027620230922385),(1127,1153027620230865041),(1128,1126006022265561242),(1129,59380608049188),(1130,1040457422434017446),(1131,968374537145335961),(1132,486445941139406884),(1133,10133700633),(1134,8707786537483153735837),(1135,752158319288533062),(1136,16510337207),(1137,6494001601654664929431),(1138,1153051262549885121),(1139,140750441865373),(1140,129757876101284),(1141,26940182568977),(1142,3726593612800409714704),(1143,55531511914569),(1145,468429892288585764),(1146,3726625151741696655376),(1147,50583374045252),(1148,35738288889881),(1149,15369412786),(1150,16846201013),(1151,6174728277),(1152,53330676416541),(1153,7932969247040450445456),(1154,55529297059885),(1155,1153027619291398207),(1156,68916889258322026468835528),(1157,139650460008501),(1158,47832447057945),(1159,463926292795432998),(1160,391847256133091353),(1161,1108003168359719064),(1163,53332018634788),(1164,23576082831512705255473156),(1165,7248511061),(1166,6510256210),(1167,6174646317),(1168,7248511027),(1169,1130507972357013670),(1170,869295345140760601),(1171,35738087776288),(1172,6778478637),(1173,3837359656632313847816),(1174,1112510068736827588),(1175,1941596),(1176,9445800448059164459184),(1177,8188076061),(1178,6510043165),(1179,140750441922733),(1180,869299193499730077),(1181,3210102802482041643047),(1182,123157516910645),(1183,1044945626281066649),(1184,105014568083506),(1186,8523595838),(1187,8449581680389965529241),(1188,13490241681),(1189,486445391383273517),(1190,102816149774476),(1191,1144045712361414830),(1192,77379443674465396205240374),(1193,753717),(1194,14831755317),(1195,140750441922720),(1196,140203236565190),(1197,1040476),(1198,125909249663177),(1199,47834460635158),(1200,6174711876),(1202,90716957892709),(1203,129208187396260),(1204,15772459172),(1205,105565330604085),(1206,463918595878494230),(1207,463918596079820822),(1208,140750441676945),(1209,128657961754837),(1210,69825498669118),(1211,131406605836410),(1212,131404458352762),(1213,9445777922363506688176),(1214,1107989974220161199),(1215,129757741613220),(1216,1148548761762881719),(1217,1810559),(1218,77380661308244735987212448),(1219,5704687645),(1220,105565599039541),(1221,9445881512850846253229),(1223,1153027620231053345),(1224,9445881510651823202480),(1225,59380406591561),(1226,216057726263300),(1227,125907571761305),(1228,127558718357677),(1229,1071983720276877478),(1230,129208120172745),(1231,137451705688218),(1232,9408947490659057287334),(1233,38387305910397901178519568),(1234,14429905049),(1235,1153051262348558512),(1236,106115624181920),(1237,100067101286444),(1238,1044961020786090148),(1239,549492486088073261),(1240,1058450378587562157),(1242,8191327264457341984921),(1243,968378385771675807),(1244,547232368000786663275567980689),(1245,6510256187),(1246,77077323026176458423263392),(1247,1044962118955540616),(1248,572018182417276977),(1249,1031422182612582564),(1250,32439150157850),(1251,3837377677628564643910),(1252,123157785346101),(1253,67077457846357),(1254,753749),(1256,8781690615065086386346),(1259,13490176136),(1260,495453140528439334),(1261,1148524020133920928),(1262,8523620437),(1264,9408902454662380519569),(1265,9408852908468805566609),(1266,8560320698774942449828),(1267,9445881521099733712991),(1268,14757827656764711682078),(1269,38387305919409498479771664),(1270,463926291855884326),(1272,1008892082800304153),(1273,10133643272),(1274,1053962173263806516),(1275,572010484829003835),(1276,1053962173263904832),(1277,69825498406943),(1279,23576378010956276609187844),(1280,69825297129531),(1281,4990047236500343923828955613192247),(1283,69827175915551),(1284,35738087579673),(1286,6510207008),(1289,8052418699641302172941567645597700),(1290,14462819353826146312208),(1291,53330676416537),(1292,9445804952206936744094),(1296,1053962173800874068),(1297,122604070322238),(1298,1148524020133961894),(1300,35738288906265),(1301,14610172622886114959385),(1302,34088820334614),(1303,40134322102289),(1304,1148542164492017842),(1306,564532698138107373520033136656),(1307,425883413369146834369548369936),(1308,6510313551),(1309,20272937941219549022894557490112069655),(1310,1157550457016320096),(1312,130857387499703),(1313,7121222423154057019445),(1314,1153061708850094302),(1315,3837386685926659637270),(1316,1148518522240049296),(1317,5704736797),(1318,8707732492637753811089),(1320,77380034168492421826535621),(1321,8523522077),(1323,38387896255756103330775116),(1324,572024230268117079),(1325,572024229194113079),(1326,69825297129527),(1327,1148547112696766647),(1328,77078097811945552831226054),(1329,1071986469256953937),(1330,5704884269),(1331,4685968438514153873433),(1332,8560302678878136598664),(1333,100066363900055),(1334,38387305919409498479984711),(1335,69825498456095),(1336,53330676473887),(1337,102266796204086),(1338,1008923424787791924),(1339,17046683700),(1340,125907034874022),(1341,4058752127208774099017),(1342,69826371108955),(1343,9224480051571229081778),(1344,4058752127208035762198),(1345,4058752127208505663558),(1346,240187571330339487295050465325),(1347,811061),(1348,990910679707459780),(1349,14647169698224553762867),(1350,51682885673030),(1351,486445941139406916),(1352,9076770979996407218271),(1353,3837386685927331012616),(1354,752161617890566214),(1355,53332622417945),(1356,218256615178244),(1357,243219671262838788),(1358,314468809833471633321965903888),(1361,26642653188),(1362,2877930791569721524228),(1363,554002134774620228),(1364,1148542163887808695),(1365,262472608100391528860559532080),(1366,58337164622344032837402711),(1367,1783492529762345038),(1368,745501),(1369,794715),(1370,283744370790965256),(1372,3800421139085892444185),(1373,391851654649405465),(1375,3800421132487614578713),(1376,27203708975713964217704478),(1377,14462814860124271362078),(1378,463922444504735766),(1379,1941631),(1380,1153052360450842800),(1381,876589),(1382,67077390770268),(1383,53332622319625),(1384,1153061709118496927),(1385,1148555359906701527),(1386,59380608049220),(1387,15504023725),(1388,9076798001594171465926),(1389,69521647352004485703180361),(1391,1108014716520554662),(1392,91882088771732427979923472),(1393,887266307975061540),(1394,468429891147571236),(1395,218259836543013),(1396,1044945626281050265),(1397,55531042054197),(1398,127006345191602),(1399,468430992672432175),(1400,1328604774115033104),(1401,7969817686545936883848),(1402,9445777926760881848493),(1403,9445881521098995540151),(1404,6778429485),(1405,5704810525),(1406,55531042054173),(1407,6509994013),(1408,968391031162069145),(1410,140203772854416),(1411,55529028624429),(1412,129757943210165),(1413,57181383073837),(1414,876645),(1415,140200686051504),(1416,14462598670296438546457),(1417,8523620381),(1418,15503646870),(1419,9445881518899301408958),(1420,40134322102277),(1421,117658147291287),(1422,110512596877470),(1424,1148555360443310255),(1425,1153027620029784240),(1426,114905475432540),(1427,9445881521097653280912),(1428,181),(1429,9445777915215808602288),(1430,572024229798092847),(1431,15839568053),(1432,135252883759287),(1433,140200014921903),(1434,53331682893849),(1436,1007669),(1437,9445881518900173562039),(1438,8523726942),(1439,1360493835177742709518763744966642320336429074),(1440,32040260867457414775480338),(1441,1783492529426800718),(1442,237708063994631475549702422552),(1443,436899746289295377),(1444,135255904026855),(1445,884789),(1447,135252481073327),(1448,1044945075854147736),(1450,8560190076241860485272),(1451,83015275585544),(1452,9445881513402145833161),(1453,1107991623756079270),(1454,127008962560183),(1455,1112518865903722660),(1456,486445391383437348),(1457,6510256181),(1458,1144042962843959422),(1459,3837377684774920298501),(1460,1148555359436939479),(1461,884819),(1462,9371846778646071795783),(1463,1126035162142490802),(1465,1053962173263855674),(1466,1053962173263740972),(1467,745557),(1468,386269332112014665571836854288),(1469,8191327264458348740791),(1470,140204578537530),(1471,1062977070777917636),(1472,1148555359436677303),(1473,74356907868130567932788888),(1475,38387121451959413522022416),(1476,6778789965),(1478,1053968221517553861),(1479,486444290798067748),(1482,70730720768154582065520804),(1483,55531847458889),(1484,1008892082800541721),(1485,855784545118765200),(1486,1148520721598955670),(1487,3837341646082565283910),(1488,77380661420837475383206071),(1489,140203236311206),(1490,9408807852129016725648),(1491,127005875224712),(1492,1053968221517455557),(1494,12818325536),(1495,127004801482896),(1497,106114550341785),(1498,631424986976139913709242269847),(1499,8560329687830308790408),(1500,9445881510651353235601),(1501,941309501624598596),(1502,589330793883374830065117896774),(1504,1126004372998078631),(1505,125906632220845),(1506,10256632928501460303895),(1507,463922444504834121),(1508,15369412735),(1509,434195),(1510,14610172622886114959389),(1512,117660227125301),(1513,130299040931876),(1514,68009493800227268136943769),(1515,1026922973514604573),(1516,7379400247656378327068),(1517,110513200857246),(1518,35737148063761),(1519,8486403079599613861916),(1520,792724804889419921),(1521,8302034752697192112285),(1522,3837386676580341112870),(1523,842256696155013144),(1526,842272646388613148),(1528,3837386685926861209608),(1530,12214255668),(1531,8633995065286209192093),(1532,1040435979809603734),(1535,9261296970277639069883),(1537,125908377215140),(1538,51683154124870),(1539,51133398310982),(1541,990910679707459653),(1542,9261319493223376789691),(1543,1044961022799618244),(1544,8302034753247350358161),(1545,1837528577391312941),(1546,38386936952996779717402652),(1549,15053034109838933213229),(1550,1053968221181878363),(1551,71335257478450639304687707),(1554,1351733),(1555,391847256401567769),(1556,3837283095438648614929),(1558,50581696077846),(1559,127558718357668),(1560,125908377215157),(1561,255039224433914812507084685316),(1562,968378385771700377),(1567,7379553414030281220197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eea003c47717c5 0x5bc302402182ce 0x41e44b83fc8053 0xf4e3d681691549) (w 0x27821fec40114c1 0x190c51082390a7e 0x2d82316c55d0aaa 0x9823b5c53302d6)) (q (w 0x16cc5574799839e 0x73c3d847a38cd2 0x1ef629987748f73 0x1fbe4ac8b690665) (w 0x1e665a58799142d 0xfba403c1790355 0x66c5d1481997be 0x21b65c68c0e90d3))) (q (q (w 0x150443587b5003d 0xc6c4d648758306 0x41a457c5130306 0x144c1db840d08a6) (w 0x22f62008984820f 0x1b422f9c5970be5 0x23e436748199032 0xb6416d86430c6e)) (q (w 0x11ec43f8ad30532 0x1efa31bc5c10002 0x4b417882170c92 0x4486877090ff) (w 0x190c22e865491e3 0xa6416c82db0f22 0x8e3b885c10046 0x13544b38ba913c9)))) (q (q (q (w 0x19aa321c1850a1e 0x172c26285b306f6 0x1ef427c84ab0ba2 0x1c3bb86430eea) (w 0x8c2c6858f0b42 0x2b2c12687730eb2 0x44408f86cf0dd2 0x18dc3b8808b11e2)) (q (w 0x8e00087730e2e 0xcd42df844d0611 0x44432885e51442 0x291447c82ed0d9e) (w 0x6242d1847b0cb2 0xa6c488826b0ee2 0x284011872b048a 0x21fc00087730e2e))) (q (q (w 0x437487590e2e 0xc262e08ba08047 0x170416b8bc104f1 0x1ef231bc24b0b4a) (w 0x1c5a321c52b0f6e 0x1ebc38046518f5e 0x438b80230cab 0x16d432185ca8047)) (q (w 0x2ccc5d286370e56 0x8c00086e90496 0x190e3e1872a8c6f 0x14fc2bd43098612) (w 0x2c9c51083b50f6f 0x17b42f584810aaa 0x1e821dac5a50b82 0x143c1da872b0f72))))) (q (q (q (q (w 0x1efc57c82990eea 0x1dcc09682f10426 0x1ba431b87010612 0x4d2184c0230002) (w 0x28448941359412 0xc2618480230b4a 0x17ac58b847f0c59 0x16942e082d70bda)) (q (w 0x1dd43e1872b0a1e 0xed600086e915f2 0x1c041da87990ee5 0x437480230612) (w 0x21fc2fa87728047 0xc2600086e90eb2 0xed62d282d711c1 0x172c2958b2f0f79))) (q (q (w 0x41da872b0b6a 0xdcc3e188ca8c5b 0xbc410b82150f7e 0x18b43804637825a) (w 0x1c5c2fa87730c6e 0x1d6437480230612 0x1962011c5d30002 0x3fc19a83bd175e)) (q (w 0x25cc45e86ff093a 0x207c2d183fd148a 0xc26200847b079e 0x22c30e851507d5) (w 0x178a1fec6d10d96 0x16cc1fe8447121a 0x14562e585d10afe 0x16cc1e4836b07d5)))) (q (q (q (w 0xdae3688b790116 0x2d7c26c8b171719 0x28d40c2850f12ce 0x14cc29a836b1562) (w 0x122c2e985150a56 0xbb415182a51596 0x232a28ac07b17ba 0x85c10a82ed06e6)) (q (w 0x2eb428a871305e2 0x2dac1fe45158ba6 0x2b2c1b5835b0a6a 0xa8c10a82ea86d7) (w 0xfaa1b5c36b07fb 0x11c62bf85b308e2 0x304c1e4841b07d5 0x1a1c23885cd0b96))) (q (q (w 0xdaa238c61d0c42 0xdae24585d300f6 0xdac30ec07b0d85 0x145408f81170252) (w 0x259c5c684d886d7 0x1c7420c81850a1e 0x188429585331826 0x85c10a8a090b96)) (q (w 0x16d4493871305e2 0x91414d87c88a2b 0xca438f462d8b6a 0x1c743358959180e) (w 0x17342e585330a6a 0x41c19987111596 0x18b438987190d86 0xdac2da8515023e)))))) (q (q (q (q (q (w 0x1e6a1b5c48b0002 0xbb402782a3054a 0x244228ac0a905e2 0x1afa316c2450536) (w 0x22c28a811f00f6 0xdac37286dd0dd6 0xf4a1b5c0230612 0x85c10a82ed054a)) (q (w 0x1d74381865985e2 0xe541cb83ee8d0f 0xbb4152847188e2 0x22c1788217042a) (w 0x1a1e24585d30d0e 0x1d7438183fd07a5 0x22c1fe84708f33 0x1a1c08b81290f32))) (q (q (w 0x1f9a343c48b0ba6 0x2a41f5800d0b0e 0x85446580f501f2 0xbc41768213042e) (w 0x1ee63198aa28f33 0x85417581f917c9 0x13f419487b91456 0x41c38887ef0e3e)) (q (w 0x143c3cc811f0d86 0x1c3457c85c10e3a 0x1c4c37a87190f86 0x1b6a083c5d30d0e) (w 0xdac08386dd0f5e 0x21fa083c0230612 0xa5a1b5c72f0e4e 0x1ec0b1c16303a6)))) (q (q (q (w 0x168c2f683cf0b3e 0x21fa343c5c1049a 0x1a1a3ccc7850ed2 0xbb414d836b0532) (w 0x1ef603d89f08d0f 0x17044f346878d0e 0xa6c32486df016e 0x1b943df8a170532)) (q (w 0x168c34387c98dda 0x12e43c246878046 0x167c618878309f2 0xf3c2d185c1049a) (w 0x1a1e08386868fcf 0x196638287610cb1 0x85c32c8a0d0c91 0x1d841e9465985e2))) (q (q (w 0x1964094812d0e0a 0x28aa1e9c3fd054a 0xbb438287610f72 0xf4e1e983fd0f7e) (w 0x41c34385a30f92 0x1a1e0948bdc8cb3 0x11c63bd808b08e1 0x4b43e4ca0d10fd)) (q (w 0x22f61528a288fdf 0xff434387ef08e1 0x4b428a4471917a 0x1b9437586ed0116) (w 0x174c32c847188e2 0x1f6430e4659820e 0x174c14188cb01f2 0x29cc09a461d8e26))))) (q (q (q (q (w 0x4b4389861d0e1a 0x1efc50b8215042e 0x1c6c31b86f5026b 0x174c32c87130dba) (w 0x1d7a083c1070046 0x1f243f3461d879e 0xe6422b85508cb3 0xcd432c84de88af)) (q (w 0x1ffc30e83270f32 0xf3c126859f0952 0x2b2c22b85a30b82 0x174c34383fd117a) (w 0x1d9443f461d91b6 0x13fc3cc84b10f06 0x1d2443f465989fa 0x9a405247c98ea2))) (q (q (w 0x1d7c3cc47e789c2 0x9342cf84a90fce 0xa6c1b585c1079e 0x5cc19a47998b46) (w 0x1e620b9c5a307e2 0x187420187c90cb2 0x1704126859f08ae 0xf3c2d185d306d6)) (q (w 0x22f41fe86870bea 0x17d43de829b1596 0xdac03d8b9886d7 0x41c2fa83d30bea) (w 0xdec262436b8046 0xffc201817287a7 0x2dc2e0845d103e 0xa6c32480830dbe)))) (q (q (q (w 0xbc43df85150532 0x1b942fa86ed025a 0xf3c2d1810706d6 0x17d423840b78046) (w 0x2de08380b70ba6 0x1b742fa81350e35 0x1bd431b8312826b 0x1b7438985d3026a)) (q (w 0x2de0838023016e 0x9e2083c0ed1569 0x13f427141358496 0x2ecc02041738652) (w 0x165c5994313829e 0x276c0a9876f0986 0x143c0d9436b846e 0x7bc0e5879a8367))) (q (q (w 0x172c14280e905d6 0x16f453f41cb8b6a 0x11c607f809e83df 0x1bba261c5330ba1) (w 0x234a28acb0d1596 0x288c252461d8a66 0x3e42b64637877a 0x125c50683790b62)) (q (w 0x2ac42e885cd152e 0x4b42208a1703e6 0x169428488b48adb 0x19662878af48c93) (w 0x1be2092c1930249 0x2682343c177184a 0x1b9628486dd8b42 0x169413c894910e5))))))) (q (q (q (q (q (q (w 0x174421f86688f33 0x1ec35047bd9596 0xa1c07985da8f93 0x186c33240f3856a) (w 0xad62e585cd06fe 0x1aca30dc5a50f55 0x13fc44a46818d02 0x295c24782f08fcf)) (q (w 0x16bc5378acb1582 0x167a40fc433087e 0x21fe2d383cf049e 0x25142ec89c105d5) (w 0x170c2cf48b58b5e 0x245615088b491e3 0x2b32493c3bb0af1 0x170c60649438b62))) (q (q (w 0x59c0b5884292c7 0xfc61f883329087 0x25ce009812b0151 0x2cea4c2c45d1589) (w 0xac4313498d8ab2 0x26860e9828c8c4f 0x29aa4d9c31706e1 0x94c57649c1815a)) (q (w 0x29945bb8668939f 0x10742c449d39596 0xdfc33584bf13ab 0x9044298b0d0b96) (w 0x16840f749df8b6a 0x21ee43d80aa83df 0x9824f3c11f11da 0x16bc5a189ef8052)))) (q (q (q (w 0x1da4502cbcb13fb 0x153c4f786929417 0x14c4335841b0bae 0x16bc451895b161a) (w 0x43b489e71416 0x279e15482ab1796 0x143c4cc89630f75 0x43bb87b90de2)) (q (w 0xd840e785368f77 0x1a3c515844905e2 0x1da40b387bb0cfa 0x14ac06b84bd0002) (w 0x256c451826106fe 0xa8439982a90916 0x73e45a82a70e3e 0x111c21c864d0261))) (q (q (w 0xaac154895b05e2 0x1b5c326c11f11f2 0x172a0e7c769039e 0x1e32347c5cd1836) (w 0xb944bf47bb8b5e 0x17142e1837085cb 0x283e00080ca9417 0x16b43d24a1187ae)) (q (w 0x1e943eb84d08f4b 0x1e96120850f0b26 0x282c287859310d9 0x1e9439985c50b86) (w 0x286e4ad878c8f4b 0x1ddc3d285650f11 0x17043c687691422 0x2bc40c745658e8a))))) (q (q (q (q (w 0x9ac07481f100a6 0xa6c122887905da 0x2f5461f4a1d8b6a 0x292250fc2510f12) (w 0x2886129819317c2 0x1dda2b6c56d0f65 0x14cc56a4a238196 0x28a62fd8784944f)) (q (w 0x23ea519c5a30bd5 0xb1c3c64a3f849a 0x293e2da85af0e66 0x126e2f2849b0dfd) (w 0x181a37fc445040d 0x125252ac3b7081a 0x11741d1856f131e 0x15742b985770bde))) (q (q (w 0x17222b7c2fd1172 0x222a4c7c5b30866 0x1f843bb488b8a1a 0x2ca43d7870894c3) (w 0x29ce583878894d7 0x3d4027800313fd 0x29405582ed05e2 0xe824ffc261025a)) (q (w 0x24743bb4a7f85ae 0x84c510491d80ee 0x1aec48e86d71202 0x9842c3816713fe) (w 0x2ca4384876904b6 0x24763c68a6b0e3e 0x14ac13080210de1 0x256c45187a5103e)))) (q (q (q (w 0x1f0c3998a6b0e3e 0x1da432686d70682 0x1aec3df89e70f12 0x122c17385d30082) (w 0x8648e8b290e12 0xd065948aff0e11 0x14ac2fb88350add 0x17443c68a4f0e66)) (q (w 0x1d144ad85cd10a6 0x8dc2b7481f8042 0x172a2b7c0210e8a 0x1c7c1e28733167e) (w 0xa6416682c7149e 0x843a287690ade 0x2ca43848bcb0dae 0x1d5458c8aa28adf))) (q (q (w 0x123c28b81e90cd2 0x12ec4a285d90efe 0x1e2459487090ed2 0x16bc219843f0862) (w 0x4c10c8058906b 0x184c325860b004a 0x7a43aa8b191426 0x7b4234848d0efe)) (q (w 0x44445c8b3d14b2 0x19943e985170a32 0x20d414c89af0de2 0x15bc3c685af1146) (w 0x1c245e583d70ed2 0x10cc21f84311652 0xd0436b86bb103e 0x9601087450f12)))))) (q (q (q (q (q (w 0x1cca02cc2410511 0x18ac064805901be 0x7a43aa8b191426 0x2964234848f0efe) (w 0x145c28c851b167a 0x228c4d786f10cca 0x942fb878d0b5e 0x10c45e583d70ed2)) (q (w 0x1c2440f8433087e 0x1b5c3c486bb1652 0x9601087450682 0x150437887b90f79) (w 0x207c21980250a56 0x1b5c59487090ed2 0x1b5c03b87890682 0x2d8c3bb40258682))) (q (q (w 0x965948709004a 0xe4202cc193100d 0x8dc1c840c98582 0x2ecc1118a4883db) (w 0x17dc4ed85a5119e 0x8dc5874219846e 0x1f0c59187328683 0x1d1411b8b290e12)) (q (w 0x28143c6448d8042 0x943b4848d0bee 0x843a28b290e12 0x84535871e8043) (w 0xbec11782c28043 0xa433440258602 0x123630289d2845f 0x227428dc00904c1)))) (q (q (q (w 0x184e20889468adf 0x2d65d980b51065 0xc5618a800904bd 0x18ae1608251051d) (w 0x1cca3aac04d068d 0x28a2016c6d7005a 0x1ebc38f477f8042 0x1c24010878506d6)) (q (w 0x1aec00087451652 0x294c120802c86d7 0x1c241b5878d04b6 0x1aec00087451652) (w 0x43a285fb0eee 0x1aec01087850eee 0x444492876e805b 0x1c7c35d80210f0a))) (q (q (w 0x255c5948709047e 0x90438f87330582 0x1dfc5948709047e 0xdae594870904b6) (w 0x1dbe59487c30e11 0x5bc3d4843912a5 0x14b42988bcb04c2 0x14cc37880df0dae)) (q (w 0x2ca438487690b96 0x1c2459c876f0e66 0xed405b477f9652 0xc2419b8a5510ea) (w 0x1e240e7878d0bea 0xdac3a286bb0efe 0x1c2401680210f0a 0xb63b787331652))))) (q (q (q (q (w 0x9620e7c20f0401 0x22b2184c24113be 0x22d43c6436b829e 0x1aee14c886f076b) (w 0x1e14016840f06d6 0x282c530887d0042 0x70c4d0436b8dae 0xa4c02241c386e2)) (q (w 0x1e140e1869b085a 0xef435d82938042 0x1b5c53080210f0a 0x1eec31b469b86d6) (w 0x112c1b8898b0f1a 0x76c35d814f094e 0x1e142078299021e 0x129a31bc02d0042))) (q (q (w 0x70c149844b029e 0x103c1b5869b0c6e 0xb4010878514c2 0x10b44cf42938dae) (w 0xed20e1ca0b0386 0xa4c0e182990bc2 0x1e142fa83b48387 0x1e321b5c2990042)) (q (w 0x1e143bb80cb0bea 0x32e01680a10042 0x18de01085f50f09 0x3442258c110089) (w 0x26c4148879706e2 0xa9c38f8251110a 0x103c31b878d076a 0xa4c0e1836b0196)))) (q (q (q (w 0xb401087851416 0x1c242b2887c8197 0x26f2068c2e71652 0xed4437814f0766) (w 0xa64530840f08a2 0x843c280cb01a2 0x278a065c6d7005a 0x1e14016814f081e)) (q (w 0x14e42b940d18042 0x17d411c85550a1e 0x843c287d50f12 0x112c1b88b290e12) (w 0x1c7c11f80d108a2 0x22d43c682d710de 0x1c2401087850532 0x1f5c4b340d19652))) (q (q (w 0x8fc3ea87890a1e 0x1e14228844b06e2 0x70e59487090042 0x843c28a5f1435) (w 0x112c1b881c30e3e 0x843c2843108a2 0x14cc50f88d28387 0x843c2878902d6)) (q (w 0xa4e5948709005a 0x127c2b5856909a1 0x7140e987970942 0xa3c14884b502ba) (w 0x94414987a506d7 0xb40108785081e 0x32c37881c301a2 0xdaa149cb290e12)))))))) (q (q (q (q (q (q (q (w 0x1e1420787a504aa 0x1c24068802d0042 0x32c37881c31652 0x1c24149871f14e6) (w 0x32e06586f11652 0x17b412a81d30521 0x32c53040d18b82 0x37c37840cb8dae)) (q (w 0x2ca438480cb15f2 0x278458285728387 0x17a20e9c5f5111e 0x113423b858f05c2) (w 0x14e429f8371000e 0x843c285f50b82 0x2d7c0ae8296800f 0xb6c066868b0b22))) (q (q (w 0x143c00381d3007a 0x32c2e081c30f12 0x288a003c0210f0a 0x32c003878d00ee) (w 0x1cca003c02d0142 0x2ca438480070f86 0x32e5e5848c800f 0x1da40658a430de1)) (q (w 0x15bc003874502a2 0x843c2840f0eee 0x5765948709005a 0x217438f85210f19) (w 0x54417f82990592 0x1e1401680070e8a 0x293c2e641c38042 0xb40a8823705fe)))) (q (q (q (w 0x10c400387450bf6 0x1cca0e9c0210f0a 0xbfc52782c30386 0x57445f83bd046e) (w 0x1d140a885fb03a6 0xb40108785000e 0x22a400484c4800f 0x8629988a88013)) (q (w 0x1a72016c237134d 0x1704519415d849a 0x140400341c3858e 0xa4e3c9800683a7) (w 0x802170c4db0669 0x136c19b420189b6 0xcde2588006866b 0x1a1b5c4b7000d))) (q (q (w 0x13ac00343b38ab2 0x12362788006876b 0x1a258c4ed000d 0x141c00344b789de) (w 0x13b62d4800689d7 0x1a277c509000d 0x168400344f18b4e 0x66e0cd80068a03)) (q (w 0x1a25cc4b9000d 0x157c00345078aa6 0x14862ad80068a13 0x1a198c331000d) (w 0x13a40034195832a 0x6660cc800689d3 0x1a2a9c859000d 0x230c003455991aa))))) (q (q (q (q (w 0x157e45d80068ab7 0x1a2b2c991000d 0x274400344d389a6 0x15ae45980068ad3) (w 0x1a2c7ca41000d 0x256400345038a06 0x169e56880068b43 0x1a2d4c8e9000d)) (q (w 0x2674003463795be 0x1a6e43280068d17 0x1a34ec8b1000d 0x136c10146bb95ae) (w 0x1a7e34f80068407 0x1a36bc73b000d 0x1d7c00346f18eb6 0x1c7e58a80068e13))) (q (q (w 0x1a399cbb7000d 0x1414003419d833a 0x1cee5c080068a0b 0x1a3a2cb59000d) (w 0x1e7c003475b974e 0x1da65dc80068ebf 0x1a3b7c4db15b5 0x9fc00347778ff6)) (q (w 0x1dfe42f800684ff 0x1a3c2c9bf000d 0x2bb4003478996ba 0x1e4e5a480068f1b) (w 0x1a3cfcbf9000d 0x230400341418282 0x1eee50180068f4b 0x20623eac99b000d)))) (q (q (q (w 0x21a400347d789b6 0x1b7636e80068ff7 0x1a372c6e5000d 0x273c00346498c92) (w 0x7be0f78006900f 0x1a40cc87f000d 0x136c1d54007931a 0x73e26d81ce8757)) (q (w 0x136e222892104bd 0x207e2ae82cf0bdd 0x123241ac5af135d 0x216627784ed0336) (w 0xd4628983bb06a1 0x124a42fc40307e9 0x1c3a432c469140e 0x1084609486981b6))) (q (q (w 0x16d42e58853138a 0x21fe0ca84b690eb 0x174244ec4410ba1 0x110449748ad888a) (w 0xf3c278859e9163 0x6fc06f850a9167 0x22ee11a85f08a17 0x74612a81c503a1)) (q (w 0x9e245fc0131255 0x23060cd856b12f2 0x1f3a461c08b1125 0x233e17b8291019a) (w 0x1f3c46ac095106d 0xb3410c42f385e6 0x201c00c82c88433 0x2476161829091d3)))))) (q (q (q (q (q (w 0xa4c13e800d13e5 0x24960cd84ed04a6 0x90438d8a7f0e5d 0x169459d492b847e) (w 0x25665d980bc928f 0x154a4c5c0190179 0x13bc25b45538806 0x15240c484dd131b)) (q (w 0x2aec5338271064e 0x17a24c8c08b054e 0x4ec3e7499b8766 0x14041d985ea8277) (w 0x59c29585a8933b 0x26860bc8c02933f 0x1c6a4d3c1fd0aa1 0x304a1a0c7af0682))) (q (q (w 0x18344b3852b183e 0x16040b381690b96 0x26be5e5825b04c2 0x26f6287817912cd) (w 0xd043a089af0045 0x143c35b86ed0ec2 0x24e400688308683 0x1d0415d8237020e)) (q (w 0x11644e282990712 0x106c21086d3128a 0x2b2c29a86691562 0x1e1c2d7895b1146) (w 0x143c3dc86530682 0x1ebc38d86ed0ec2 0xb2440343418d6e 0x1e0a1c4c19b1292)))) (q (q (q (w 0xd06376834115f2 0x186a210c8b90ce9 0x1cbc271818904a2 0x194e2e587a10afa) (w 0x9dc3bd808312d9 0x96439785871256 0x304a418c7510f62 0x2e3400a84190c22)) (q (w 0x194c29584d90606 0x26943bd89670652 0x59c0b480cb0ee6 0x2843b0850f1062) (w 0x1d4427e876b0f06 0xd043d7871b0dda 0x32e299894a802b 0x1c6c1a086ed0816))) (q (q (w 0x272200ac0150f5e 0x1922205c09904ee 0x16940cd827d0b36 0x184600a87af0e36) (w 0x1fec3ad801d0665 0x184404a840b0ca7 0xd043d7871b002a 0x215c3c48782802b)) (q (w 0x74399440b8666 0x102e04c840b09d6 0x1444308c7cf00b1 0xc5618a889e8e67) (w 0x14d433489a30cba 0x152c2a688a30b0e 0x11ac54083ed12be 0x1d4427e832906ca))))) (q (q (q (q (w 0x102c42b87830e66 0x20c04a80990ef6 0xc544d1440b8ec2 0x2a041f6854d0b0e) (w 0x18a42368bc50652 0x14d4334865d1826 0x11ac27e8acb1146 0x1cbc0e68288862b)) (q (w 0x1c403780c904be 0x257c222808f0da6 0x228c6098629062a 0xd94235846d0f9e) (w 0x1d843bd83290b9a 0x1d4438d85af0142 0x1bc43889c880df 0x1be38d87870082))) (q (q (w 0x1bc165840b1071 0x1e1c020840b0e3e 0x102037c4bd0e36 0x1bc288871b0c22) (w 0x1bb43d78341002a 0x1c63f5877280df 0x102c03782cb1071 0xd0400a87870082)) (q (w 0x1be37687af0e36 0x1e1c03788570f05 0x1c200ac6ed002a 0x28ea037c5af00f2) (w 0x224c4518b7714ca 0x16bc12282b114a6 0x1c14037878680e3 0x215c376406f802a)))) (q (q (q (w 0x1b4a12fc7870193 0x54382806f00ea 0xa26223891e80df 0x10a417c814d10b9) (w 0x1d445686d28683 0x5438280790ee6 0x1dea205c6ed0a66 0x259c1b88a310fc6)) (q (w 0x93c037850d12ba 0x1e43b980750da6 0x102c3c184b502fe 0x1e402580150e0a) (w 0x102c3c184b502fe 0xeca025c0150e0a 0x1be1fa85ef05c2 0x102e25c81950dc9))) (q (q (w 0x1c6c14c82451865 0x2c02389db05fe 0x144c3a8801f0172 0x1bb43b081a90f96) (w 0x8dc2fb804b0d6e 0x5b421c861e8017 0x22a42e780850116 0x1c6c122858904de)) (q (w 0x12ac00581890326 0x1fa439785b50816 0xf5c02586b702ee 0x1e0c37680150e0a) (w 0x65427787ca8017 0x2c12f40b982ee 0x2e4382400b8f06 0x1434425425f802a))))))) (q (q (q (q (q (q (w 0x1e1c518877a8c23 0x1c6c3978527157e 0x1640c487e9171a 0x143c53c896709aa) (w 0x97c3088751046e 0x93c005817f096a 0x54382804b0d6e 0x5459787048017)) (q (w 0x1bb429987830a56 0x1ec369400b8016 0x2e00a87050016 0x17dc1c1842101a1) (w 0xe0e29988ac84bf 0x6443c388b90851 0x1dcc1c186d30192 0x1d420c8c6ed0016))) (q (q (w 0x1dcc3e585130ede 0x1e0c37685330016 0x1e0c299819112ca 0x209c382400b8dda) (w 0x1c1405c800b002a 0x13b45ad400b802a 0x64629588ac8173 0x2da1c1c2a71169)) (q (w 0x1d0402586b70326 0x2f243c144218016 0x1bb4210878710ae 0x2d42210c0150e0a) (w 0x1d0405b824b0f32 0x108402586b70016 0x143c00a8705030a 0xfc100806a8853)))) (q (q (q (w 0x80c18d831d077e 0x17f4451852b09b2 0x143c4b384290f0e 0x1d040008773030a) (w 0x1c1402586b70016 0x92c30d4203802a 0x1e1c2da80b70e5e 0x1e0c29988570b96)) (q (w 0x12c35b86ed0406 0x54382800b0e82 0x2b1c2d442038842 0x3243c18429830a) (w 0x32610180150e0a 0x1e1c28087ab016d 0x93410184210192 0x2c3a080150e0a))) (q (q (w 0x1e1a00ac04b0d6e 0x80c0058741122a 0x80c20580150e5e 0x7cc07a81308017) (w 0x2c0e482f105da 0x564f88761014a 0x1c144e480df0015 0x43b9801500f6)) (q (w 0x6043d88704802b 0x12e397800b02ce 0x5435b825b14e9 0x1cbc3698a4b0ee6) (w 0x3241208a748193 0x1adc3698a4b0ee6 0x2ba2064c72f002a 0x2bac18441318a26))))) (q (q (q (q (w 0x1e0c28788888407 0x1c1409887510406 0x8b406480d700ea 0x14ac025800b0ec2) (w 0x16d400a86b70b96 0x5d4005404b8e5e 0x624487877a8193 0xb5c30d87670f1a)) (q (w 0x1d443d7871b04a2 0x8b402580c90262 0x5435b80410016 0x792020c78305ce) (w 0x6406f81bf0382 0x8b4025886b0016 0x26b42a080150d6e 0x2c02081830a1e))) (q (q (w 0x2f0c05d87508083 0x1d443087730da6 0x2c020870500f2 0x5602580150d6e) (w 0x2c3e185610e09 0x78c10485728083 0x12e0c185410a1e 0x2c02080df0e5d)) (q (w 0x1d04160893c8083 0x2c11482f7002a 0x7aa05dc0150e82 0x8a4451852b184a) (w 0x32600580150e82 0x17406485f70f0d 0x2c11482c105f2 0x213a064c0150e82)))) (q (q (q (w 0x2212098c0ff01fa 0x55c022882f0b16 0xb0412880c90262 0x2c02080bb127a) (w 0x1c1200ac0150e82 0x272400580151106 0x1da2005cb290e0a 0xa4a00ac65b17a6)) (q (w 0x238c419404191d2 0xd0205dcbb3032e 0xbb410e40c98bee 0x24c01a8031020e) (w 0x8bc33240318152 0x24e1f38588806b 0x10cc21f8a6f1581 0x28344ff410792b6))) (q (q (w 0xac43dd421d825a 0xe9421f84968453 0x124c02b845e845f 0xe6426f4309892e) (w 0x1c5403e4341872a 0x17921f3ca55066a 0xedc2fa88970f2e 0x117e50787588843)) (q (w 0x8dc41084cd15d1 0x10843b6845f0e72 0xedc5348355066a 0x143c20989a1003a) (w 0x133611b893e8843 0x143c00e8c25035d 0x19d43e187268a4f 0x125408881210d96)))))) (q (q (q (q (q (w 0x1abc00583970726 0x1abc1ea87390eda 0x1ce21eac00b0a4e 0x1d6400087c10936) (w 0xf5421086af07ce 0x1d243ce82570eda 0xd0427384fd0312 0xd0212bc399072a)) (q (w 0x2a1c12b876509f2 0xf562c1834084af 0x13ec4e343e787d2 0x28e2210c3950726) (w 0x13fc4e3449b8876 0x26041f98b9c89cf 0x1c4c3ae819b0ff6 0x90411f83e90e4e))) (q (q (w 0xecc1cb83950b0e 0x1e743b6825b04ae 0x149e0c185a887e7 0x123627883310919) (w 0x18522f2ca8d0eb1 0x51c48e855d0386 0x207c2e08b210b22 0x19d40a585f71172)) (q (w 0x1036206800a8387 0x2a0a5c14b0015 0x103c00545f98bf2 0x17ee2fd800a881f) (w 0x2a0a4c1490015 0x114c0054145828a 0x17d62fa800a88a7 0x2a1d6c3ad0015)))) (q (q (q (w 0x1144005445588aa 0xec61d8800a88a3 0x2a23dc47b0015 0x11e4005447788ee) (w 0x11fe23f800a88f3 0x2a23ec47d0015 0xedc00544998932 0xee61dc800a876f)) (q (w 0x2a1dec3bd0015 0x101c00544138826 0x1026204800a880f 0x2a200c4010015) (w 0x112c005415182a2 0x1136226800a8897 0x2a23ac4750015 0x4f4005413f827e))) (q (q (w 0x4e609c800a827b 0x2a0a9c1530015 0x129c005414f829e 0x127624e800a894f) (w 0x2a250c4a10015 0x127c00544a38946 0x2e252800a893f 0xefa243c48b090d)) (q (w 0x122c0ab43bf8916 0x1056245841482af 0x2662245c48b0bf9 0xfc18944a58a1e) (w 0x17f62fb881e8627 0x4c20a6c14d1175 0x144c26641318202 0x7de01e81f6899b))))) (q (q (q (q (w 0x21b212fc2c704bd 0xb9c521461186ce 0x3ce2dd80f28c2b 0x1143e785210af1) (w 0x1274253810302a6 0x12e40ca848c8c3f 0x19d623d89b4891b 0x1ade1ca839309cd)) (q (w 0xf561cb83d5073d 0x15ea369c4fd0eba 0xe541f346ed876e 0x13f41ea43e7872e) (w 0x1284034849c87ab 0x1c56198885e8e0b 0x112c1b8824f03dd 0x156a0f7c3e308a2))) (q (q (w 0xc0c0f7455b830a 0x1c6e3ce876c83df 0xf9a1eac3d50b42 0x1fec38943e789fe) (w 0xfbc3ce808b0eda 0xf543b283e787ce 0x1d7435787490666 0xe54200840f081a)) (q (w 0x7bc3b643d5872e 0xfa43ce83430782 0x1bf41cb83950726 0xf5427f81ef87e6) (w 0xec4228849c8e27 0xdc4522871a8e4f 0x178c27889090896 0xe401b80330e26)))) (q (q (q (w 0x1c9c1af835d06b2 0x1c4e3a4876507aa 0x141c03385ef0e35 0x2c225837112f6) (w 0x1c4c27583b7093a 0xd02389c3d50e4e 0x1cbe27c83418956 0xdc2389c7650e26)) (q (w 0x127445b87338896 0x1c9c1db831b0a1a 0x372389c71307aa 0x34c0aa8045038a) (w 0x93c03c807b01fa 0x112c2508705085e 0x1b4a069c5bf07a2 0xdc452285010b46))) (q (q (w 0x1c9c3ce876d01a6 0x34e389874907aa 0x1bf206ec18512cd 0x1392069c3f301a6) (w 0x2d440c4819509fa 0xce41cc839500f2 0x143c1f986fd030a 0x109c21583e281fb)) (q (w 0x1144407895c87ab 0x143445b83d506e2 0x1d22215c40d0636 0x3f6069842b01fa) (w 0x11fc1a0888f0ac9 0x1d941db879d0eda 0x7ba1a0c0d301fa 0x1d941a087490e5e))))))))) (q (q (q (q (q (q (q (q (w 0x1d220f7c75d01fa 0x10341f886af07ce 0xe543ae81ef081e 0x34c07e8765072e) (w 0xd0623d871a83df 0xd3a0f7c0d303de 0x11d4198868b1366 0x12da1f3c3b7081a)) (q (w 0xdc2215c5790346 0x1484283804508f2 0xd3c1aa83170856 0xedc20680d30a52) (w 0xdc422884a6862f 0xd3402283d50206 0xd3620680d30036 0xd5c4d9847913ad))) (q (q (w 0x10340698521069a 0xd5a1eac317076e 0x89423c834d1366 0x34c1ea8579111e) (w 0xc5e18b83b7081a 0x15e4447847f0e35 0x1d241db83170a0e 0x7bc27b84ff09f2)) (q (w 0x34e06980fd0eca 0x1db207ec3f30df9 0x34c0f7c79d0bea 0xc5e19985a081a7) (w 0x1244220807b0d95 0x3f406983970726 0x34c24d875881a7 0x17920f7c1ef01fb)))) (q (q (q (w 0xd361ca839701a6 0xd342f181950ab1 0xd6401c80370066 0x27921a6c35f06ba) (w 0x34c19b81d3030a 0xd361a683f30dfa 0x1d621eac8c70939 0xd343b280d30d6e)) (q (w 0x169c2d685ca87e7 0x15943a2888f0a56 0xfcc3a4871b03de 0xfcc07e83b687e7) (w 0xfcc273874887e7 0x34c3ac83950726 0x1bf21a6c34d0eca 0xe4e1a682571076))) (q (q (w 0x27041f9c3b70015 0xe4c20383f703de 0x95c0bb86fc8727 0x2a1c9c393069a) (w 0x4d2215c3b902a6 0x10ac48182c9032e 0x269435780010e72 0x34c3ac824b0b56)) (q (w 0xd3412b86fd03de 0x4fc0054479880e 0xfe41b8809d075a 0x17b42ca85bd0b7e) (w 0x101c0f7879d0eda 0x25c3e7409d88f2 0x740a880bd05fe 0x168c04e4097880e))))) (q (q (q (q (w 0x7bc04b879d0eda 0x25c42e871a812f 0x25e20381ef0856 0x127204ec0d308bd) (w 0x135418c834b08b6 0x1d412784b51462 0x101c0f781850a22 0x1d6400086af0726)) (q (w 0xd3412b86fd01a6 0x25c39c809d0eda 0x276397834c812f 0xcc04e80971469) (w 0xd741ac8039006e 0xb1447d409786be 0xb8400086af0812 0x25c3a48421146a))) (q (q (w 0xd7401b80d30eb2 0xd7c019803906b2 0x2761a682570dfa 0xe641ca8a9514f1) (w 0x28d427e82570dfa 0x34c3ac834d0842 0xe41ac835d006e 0x27439c835f0066)) (q (w 0x1e9c1a080970e92 0xe541cb80d30eb2 0xde09f80448067 0xbe2019c0fd0065) (w 0x43704039846e 0x143c3e340978d46 0x161413384e2813b 0x1f606b807c81a7)))) (q (q (q (w 0x129a07ec19b0eed 0xcc46541ef8762 0xb16019891884af 0x182a1a0c0330ced) (w 0xcc334434b8066 0xd660198616869b 0x186201dc0330075 0xcc310435d8066)) (q (w 0xe4e019866e86bf 0x18221cac0330cd9 0xcc1b143978066 0xe66019866a86c7) (w 0x20121d6c0330cc9 0xcc50a44218066 0x117e019867088b7 0xaf2099c0330265))) (q (q (w 0xcc31742bd8066 0x126e0198a3a88f3 0x2a92272c0331555 0xcc55744e78066) (w 0x178e0198b408a53 0x2e1a2f2c0331685 0xcc5e646098066 0x87e019821e8c17)) (q (w 0x2a1230bc0331689 0xcc30746198066 0x1886019879a8c1f 0x23b2317c0331581) (w 0xcc31846658066 0x19a60198a2a8c63 0x2a72335c0331621 0xcc619466d8066)))))) (q (q (q (q (q (w 0x19c601988148cdf 0x23d233bc0331829 0xcc3d4468b8066 0x1ade0198c128d5f) (w 0x72a257c033095d 0xcc30041cb8066 0xad601982b48c03 0x1ef2365c03313a5)) (q (w 0xcc41a46d38066 0x1c4e01989fc8dfb 0x287238dc03310e9 0xcc326472f8066) (w 0x1a3e019868e8c9b 0x1c218ac0330629 0xcc10140718066 0xd601980348407))) (q (q (w 0x1e8a083c033020d 0x13409940338066 0x4ce25c8818809b 0xc4439cc65d0699) (w 0x13c41e787148e83 0x1d16280899a8e2b 0xf9a3a4c1531199 0x13c4198885f09d6)) (q (w 0x112c5b24331879e 0xc6c0f488b708a2 0xf44225878e87cf 0x1d664b38b948ea3) (w 0xeb23aec1931385 0x153a3b0c37f0a2e 0x13b407e47658d26 0x1da600d81ac81fb)))) (q (q (q (w 0x1db62d1847b0bd9 0x72a376c5130dd9 0xa6c43c82ed00a6 0xef400541cb848a) (w 0x1dce1db83548edf 0x10823bdc5130ae5 0x54c02247838546 0x101c24e4787827e)) (q (w 0x1e6e1d9875e8f2f 0x17b23cec47b07e9 0x1f423d1c2df08fe 0x1e9e0c0819b09de) (w 0xbe417d813f0f9d 0xb240a988808f53 0x1eee51984868f57 0x8dc06447bd8212))) (q (q (w 0x5b418584c88f83 0x144c11b897a8f8f 0x1f4628988968f97 0x2a3f1c1890355) (w 0x11ec21585fd006e 0x169c2434037876e 0x294434d442b8e8a 0x16861d985a103a6)) (q (w 0xda2d3c4770e89 0x72c3954037880e 0x10fc21986188d37 0x133c1c085708fd3) (w 0x20160a480448fd7 0x1b2a407c4fd14f5 0xe540ac48158f72 0x20660fd845682b3))))) (q (q (q (q (w 0x207e277819b0c6d 0x208628983b706ad 0x3dc0fd851d08ad 0x257c48784df113e) (w 0xca42558307178e 0xb244be89028a3b 0x152440748318b56 0x146428b880e906b)) (q (w 0x213e2d885cb0a33 0xe6a42fc0190eb5 0xe4616088d10722 0x15d22b4c5210ad1) (w 0x2f2c01a44e989d2 0x984298852d1562 0x2be4438cb4b10db 0x51420984a690eb))) (q (q (w 0x15043af4879876e 0x227e1d8831e9113 0x203205cc19b0171 0x14cc3f3480d8bf6) (w 0x2a2c01948bb82d6 0x234c296825915ca 0x232e1cb89e8918f 0x136052804d014d)) (q (w 0xbe2466c5fb0f55 0x234611b88cd0bf6 0xbfa469c7cf05f1 0x1d92471c5fb02a2) (w 0x16dc1f4832d0cc6 0x119443b85dd0afe 0x23a602a84908ecb 0x2b3c1a4837b0d29)))) (q (q (q (w 0xc9c25b84f70eca 0xe9c24881890a92 0x7ec2bf83e909ba 0x1e44046889904d6) (w 0x21dc2dc85dd0b6e 0x18fc0c743a788ca 0x7ec26e83a70076 0x2342bf826b07d2)) (q (w 0x1e4443b85dd1132 0x23a4249408d88ca 0xa640888524874f 0xfa604682a70df2) (w 0x1a920f6c1ed0df1 0xa641f481ed121a 0x23458986c1054e 0x7b62328b3c811b))) (q (q (w 0x1aca046cb290119 0x2f9c35443e98f92 0x13763d7808c896f 0x1b022dbc3b70ae1) (w 0x17763d785b99652 0x122234ac5fb12ad 0xd9c1d884a3021e 0x1f261db84a68ecb)) (q (w 0xef41614899881a 0x12841db841691d3 0x181430548ed8946 0x240e029862091eb) (w 0x243610b82150695 0x21cc437820f057d 0x21be1dc8044857f 0x17a438282bf0941))))))) (q (q (q (q (q (q (w 0xafe2d184090eda 0x269430983350efd 0x4f40224613803a 0x5a43574919829e) (w 0xde41a1492b9596 0x168c3ce434386fa 0x1f621bcc401079e 0x2b9c294479d81f2)) (q (w 0x10fc2e5852d118e 0x95a463c5cd09fe 0x9fc020493986e6 0xb2400c88408083) (w 0x2d605a82370a4a 0x6413fc2c905ed 0xbcc05d81a91083 0x640d1827e85e7))) (q (q (w 0x65c5d980b5017a 0x9d417b40b585e6 0x2d404a87cf1766 0x291a05ac2f3032e) (w 0x4ec05d41a38652 0x2f205ac0b51102 0x1c1a05dc01d0826 0xe343b2413b8a1e)) (q (w 0xb2441b427f805e 0x67e05a819f0032 0x1b8a179c83312b1 0x8643ab817510ae) (w 0x2d40bc80b50ea6 0x1df442b86ea871b 0x291c40c8a808ecb 0x24f632780409033)))) (q (q (q (w 0xef449fc9b9094d 0x5d447185fb0592 0x25260a880b5034e 0x238c2fd876f0591) (w 0x1dc4a4494b82a2 0x1d9249ec93d081e 0x2d449e817502f2 0x1041708b01071a)) (q (w 0x1e2c3b5870a8ecb 0x5e40bb82190de6 0x1d9402080b502ea 0x9fc0a64765871a) (w 0x17ec16488e7077a 0x1de4327815111c6 0x5d446b87710432 0x6840d3804102be))) (q (q (w 0x144c1c68765016a 0x57e16588d4829b 0x2d40ad882d0f9e 0x1054468414d829a) (w 0x64c0a683d7099a 0xb241de84a682b7 0x238c2fd8489084e 0x1f3c0a882191296)) (q (w 0x69e0ad819302be 0x9fe3be88f30e9d 0x9fc4af836d16d9 0x13dc02081670432) (w 0x64c0af87cf0362 0x69c0ad82f30106 0x144c05a8179029a 0x64c0af87cf0362))))) (q (q (q (q (w 0x2cc4204041934a 0x2d402081a5033e 0xb544b381c68083 0x223c1168095106e) (w 0x5e44e1805903fe 0x1d4c059c2530326 0x2d627b84fd09f2 0x5361168af90dc5)) (q (w 0x1b8c0c981750355 0x2cc3a9814d15f2 0x64c0bb81ae829b 0x57e03c832282b7) (w 0x640598a490eae 0x53437d824b02b6 0x53602087370142 0x1b8c11587c30e49))) (q (q (w 0x1f6c59486fb0196 0x94c524414d829a 0x69616a8044833f 0x67a0d3c1fb1535) (w 0x102433a419f8032 0x7fe5078770838f 0x90c0b48b2d11e9 0x86612d82610b02)) (q (w 0x1df413fc50f00b1 0x85c10a82ab0cca 0x86417882ed0426 0x1f0c396822b0dd6) (w 0x2c4c3c042198f02 0x103c03b86d104ee 0x11400c8313017a 0x9dc0eb883905aa)))) (q (q (q (w 0x10410c873e8597 0x64c368861b0eb6 0x1e403b80af0e06 0x2f44165809504a2) (w 0x10439f878103fe 0x1c0c279815e83ff 0x1cfc3c080a103fe 0x1ec4381415f8082)) (q (w 0x86619a819a83ff 0x7fa165c3bd00d9 0x1cb4339816702ee 0x94c0c9819f0c36) (w 0x26940afc15f0b4a 0x57c1298766833f 0x640a780bc83ff 0x43c17089b485e7))) (q (q (w 0xbcc3f280450176 0x94c46b81970336 0x57c2d580990812 0x283c385409983fe) (w 0x27dc37b40bb8e02 0x57e0cf810f8e16 0x2f4208864f0df5 0xb5402280190626)) (q (w 0x169405d870b02be 0x57e0cf88470e3e 0x57c16982dd021d 0x1c2a087c839033e) (w 0x57e38085a506da 0xccc37d896f0f11 0x20c0cf899707ca 0x53427d851c85ab)))))) (q (q (q (q (q (w 0xf9413987990ca6 0x67c16a8707012a 0x2382139c70b021e 0x43c0cf808302be) (w 0x57c13a827282bf 0x43c05082d50646 0x17cc524415f8e02 0x2592139c5a510e6)) (q (w 0x6440c81a90a2e 0x11742338273008e 0x62454083ef0a92 0x194c447890f0652) (w 0x25404183e50df6 0x13dc2e98707021e 0x1d2a139c513033e 0x6420883550326))) (q (q (w 0x62411c81b084eb 0xcd413a86fb121e 0x1c1c0cf815f07ca 0xf94329815f8032) (w 0x9cc0cf810f012a 0x9cc43988e084e7 0x223c0d842738b4a 0x193c0ce41b1832e)) (q (w 0x6c400e83330df6 0x216a0cec19f07ca 0xb4c0d8c78d0c9e 0x6744fb86f704a2) (w 0x9cc385810f012a 0xa640d8419d833e 0x15fc37b85db04a2 0x43c04183eb13ee)))) (q (q (q (w 0x67c139870b08ca 0x6c40af875a8363 0x2540ce80450032 0x143c059410f821e) (w 0x1dca087c10f02bf 0x2ca0cec01d0826 0x2b0a0d8c4bd0276 0x215c3854273872a)) (q (w 0x49452486db04eb 0x19041c942d584a6 0x152c182818d0627 0x27b426f83450a9a) (w 0x13ec194836508d6 0x292438f870b0956 0x7400c80af0df6 0x1c1c0cf8265001a))) (q (q (w 0x1b6a1b6c2530362 0x4f4385812510ae 0x1c1c17980bd1492 0x94c087840f0362) (w 0x25416a40bd86da 0x6c4383836d017a 0xd9c2f08488827b 0x26e449f802f093e)) (q (w 0xef4207823900da 0x23842d28274805f 0x49436d813d005e 0xdb405e8095015a) (w 0x43c0cf83e500ee 0x17d2017c1b10e0e 0xbc191870b021e 0x2c1205ec1b10142))))) (q (q (q (q (w 0x165c2f585ed08fe 0x16940878a4910e6 0x28401783230e16 0x129a09ec0bd0362) (w 0x64036893f01c6 0x2c4423406d829e 0x169444783bd00da 0x28401783230e16)) (q (w 0x4f401e80bd0362 0xf4092402f821e 0xbe09e802f0032 0x672036c3031775) (w 0x41421740b18a26 0x20dc23882fe817b 0x15ec29181ce81c7 0x143c1de81058af2))) (q (q (w 0xe6c344410f8bf6 0x6761288b5b027b 0xbfa0d8c3bb03ed 0xb820e7c5fb0f0e) (w 0x22c1e641f78806 0xdac478427580e6 0xbce014834c85ab 0x181a1b5c5f51339)) (q (w 0xedc206855b066a 0xe362fa876c86db 0x12321cdcb290db5 0xedc24e43bb89d6) (w 0x10563e186de879b 0x96c1cd44278736 0x243c0d3880e885f 0x77c085885e834f)))) (q (q (q (w 0x2d9c0d384ed0336 0x99421785850486 0x67c27f842704a2 0xf44eb41a78736) (w 0x7421382511492 0x2b8a01ec1a70dc6 0x6be0d7835302ce 0x2254121851b0879)) (q (w 0x6ba1a9c25915ca 0xc8c20881930a26 0x13e419a803d0de6 0xf9405086e10736) (w 0x1b8c00e84bd033e 0x1f140ef403d834e 0xf4276819b09d6 0xf621381a70dc6))) (q (q (w 0x66c0ef817900c5 0x219a031c4ed03a6 0x20da0d3c1df0032 0x7420d2c1d7034a) (w 0x69404a804502f2 0x109c0d3858d0f8a 0x1bbc287803d0dde 0x1d6201ec193007a)) (q (w 0x12d40bc8aa907a2 0x25c37484270a1e 0x2dba0d2c6f3007a 0x2d7a0d3c3cf0b56) (w 0x14ac2878b6f184a 0x9440d2839b1146 0x26f45c641af884e 0x75e28783d116fe)))))))) (q (q (q (q (q (q (q (w 0x6bc2c98963099d 0x1ba4451852b03ae 0xf404b81a50a1e 0x7ec0c641a5884e) (w 0x137c271863b035f 0x6bc27141df8c06 0x104619581af89be 0x10be0c681f90ec5)) (q (w 0x7d60fe81f505d5 0x84c29583b70ae9 0x154417888a30e26 0x13842a481f50cd2) (w 0x5bc301863b085e 0xce427c84ab06a6 0x2f2c4f78693161a 0x13c5ab8280885f))) (q (q (w 0xbc4176821b0532 0x109c12886e10cd2 0x10f6325803d0d46 0xedc37985f50ac9) (w 0x84c0f987bf116a 0xdae2e0836a88cf 0x285c14c82a90de6 0x66c21e846705d6)) (q (w 0x2f2c4f7842f09da 0x1b841cd82650a26 0xf404b86a3084e 0x2a22217c1a50dde) (w 0x13c01844678802 0x117c1cf82f11632 0x11644a2854f0cd2 0x112420d841d0bae)))) (q (q (q (w 0x228c4ad87130a62 0x192c58688710b5e 0x2f2c4f786930cfa 0x7d60fa85508063) (w 0x11c60c489d90335 0x138457781f905d5 0x2ed419944898956 0x10f424487fb0766)) (q (w 0x13fc0fa8471173a 0x2f2c4f78693161a 0x1bcc2e082d70b4a 0x1bbc21786e30062) (w 0xf43518097034a 0x109c13286e10736 0x70c0b18aa88063 0xb342fb85ed04a2))) (q (q (w 0x22e44ed403d8b4a 0xf436f89350d7e 0x120c3e78b2107a2 0x17dc2df85ed08ee) (w 0x1ba42d28031059a 0x1bac40786e2807b 0x70c20a40979132 0x1e1c228809682c7)) (q (w 0x2bfc2fb899d0eda 0x15240b186bf012f 0x16941668b21107e 0x58e01884ab0bee) (w 0x58c0d2c5c10829 0x17dc2de8af682c7 0x1cec2c98648884f 0x25a0b1c03102c6))))) (q (q (q (q (w 0x169459082cd0952 0x1afc2fb883f0a92 0x1baa04bc0310386 0x1b8c1e083cf073e) (w 0x14fc04b888b1552 0x17dc2f6845d133a 0x10542d28031059a 0x2dd40b186ef034a)) (q (w 0x1ba401e8031084e 0x25e1298b6e807b 0x58e01e88a30de5 0xd0c1d6846b1809) (w 0x28da0d2c3290a32 0xdfc219812b140e 0x15d41d18491092a 0x11942a485170a9a))) (q (q (w 0x70e29585af14b2 0x23821a1c5fb0dd9 0x70c375842f8b56 0x1a8c29585130686) (w 0xb9c40d88070082 0x62407141c38062 0x69432789ed0bf6 0x13f421786eb0652)) (q (w 0x206c40381c30dc6 0xc417381630082 0x105201ec03d0de6 0xe6c01e80310582) (w 0x22e41028390807b 0x58e315825105ea 0xf41eb804100fd 0x1ea20d2c83b0062)))) (q (q (q (w 0x233401881c38bf6 0x245c01e40318062 0xf40bb86da807b 0x26ac01881a502ce) (w 0x17ec0a883008063 0x69622e849e807b 0xd32102c7cf120d 0xcca17ac5b10b66)) (q (w 0x13bc2f7869d08f6 0x167a1c8c5f50766 0xe4a20ac4b504aa 0x10f64a185c90a62) (w 0x18142f180110689 0x1534331853d065e 0x11842ec834d03f6 0x13fc26e89eb056e))) (q (q (w 0x11962da88c68023 0x2a241c0010645 0x14055448980ce 0x11a407d40058622) (w 0x1d42043c08701e2 0x15c30040f1881a 0xc462fa887881f7 0x2b9c25f89d50699)) (q (w 0x14b4298825912b6 0x8fc234c5af1146 0x133e40d877a891b 0x1284253847f10dd) (w 0x42424344f38f0e 0xc41cd4109885a 0x7a4286897a8063 0x224a1cdc3b701e2)))))) (q (q (q (q (q (w 0xae404344878936 0x16ec11440878232 0x1bd404687028233 0xb0412888ce811b) (w 0xedc44f416382c6 0xae609c88048453 0x160424dc16904b1 0x146e36985cb0c0a)) (q (w 0x17ba291c4010c4d 0x118c1ca45658f76 0x27ac2a884570d22 0x12ac4f684df03f6) (w 0x7e60fc818c88af 0x14617581fd00a1 0x12ac27f85330989 0xfb407b839e83fb))) (q (q (w 0x2a6c31f83cb0076 0xca426f81fb035e 0x263c28a815888c7 0x72425e853310ae) (w 0x46c097835c8a2b 0x178e20d84948bc3 0x1546349845f0aa1 0x14560fe83050a29)) (q (w 0x12422f9c46114f9 0x632212c425083e 0x10742484601932a 0x16c41ca44238846) (w 0x2b2c1ca4425884a 0xc2c30085890846 0x137c19d842509c2 0x12ac0fe83050a2a)))) (q (q (q (w 0x178c24b430b89fe 0x46c097834a8847 0x190456583930846 0xcec182830b0c7a) (w 0x7f4255851509be 0x18640c6411b89fe 0x46c31d85e10846 0x145426f84e10676)) (q (w 0x7f418284ab09fe 0x85425580508237 0x1a92028c4ff0236 0x13fc3e3411b805e) (w 0x1acc20086b4831b 0xc2e0b58a9883fb 0xa6404c842f0d69 0x11ec2fa806e8677))) (q (q (w 0xa9c1e786bd0b46 0x1a9c35986b503fa 0xa9c53b406f8532 0xc2c5fa4423960e) (w 0xc2e211872108be 0x11ec1fa85950719 0x1c0a1c6c4090b46 0x1dc438c8b0700f2)) (q (w 0x1bc14c830b071a 0x1c2a037c2e10676 0xc2e42b8b291176 0x8c19dc4010fd9) (w 0x72418585a308f6 0xc2e028833905c2 0xe362e089290e59 0x1dac05b81350e05))))) (q (q (q (q (w 0x152427081890392 0x4d62fa84ab0bd6 0xe3409a85a5016d 0xa6402884ff0392) (w 0x4d442b8780826b 0xbb410b806f0616 0x12ac19c818d05e2 0x2324178406f80a2)) (q (w 0x85c231406f80de 0x63448784ff05e2 0x1082037c4ab00de 0xe7c1f783c90112) (w 0x15405441358652 0x2f5a185c013068e 0xf3c29143478f86 0x8c61188030871b))) (q (q (w 0x1c041fac0010d49 0x170416385ea8847 0x10be1e78708884b 0xc2231c19b0de1) (w 0xe9c1ae4491935a 0xac444d43a788b2 0x195c15d4515848a 0x10fc48f42bb8726)) (q (w 0x2acc1fe85238c32 0x14bc559860e8bc7 0x1bea300c6850a6a 0x2a30dc70709fe) (w 0x24448646279232 0x9c413580eb048e 0xbb409d86dd0312 0x24619b84bd05d6)))) (q (q (q (w 0xe44300842f0e01 0x1c0c04882990df2 0x1cbc37b83830e16 0x1c02048c0a10df2) (w 0xc14183860f08ce 0x16cc21884c50606 0x13fc2e585d10afa 0x1be456587030a66)) (q (w 0x24405b86a4860b 0x9940e483830e16 0x1bec18287070df2 0x14d420d862e8123) (w 0x20044ad82ed140e 0xa9c2d788a3128a 0xa642188c2c860b 0xfdc2f682bf0106))) (q (q (w 0x435284090bea 0xb8423d83790e02 0x1c2c2e087030b46 0x2440e586f7060a) (w 0x2acc29140918df2 0x24637c83fd0122 0x17b400580670af5 0x17d41db840708f6)) (q (w 0x16cc2d1880b0c32 0x14ac29985350b5a 0x256c2e885cd0e16 0x17d424e406787fa) (w 0xedc05d847b057f 0x101c299870703d2 0x7a61db82be8177 0x228c38582bf88f6))))))) (q (q (q (q (w 0x19c21884070176 0xff404880670fd2 0x108a033c6f90e06 0x18ba048c413081a) (w 0x2ee17682f1054a 0x3ac08a88a10891 0xc44385442381de 0x18bc09188010d82)) (q (w 0x19ac35284230842 0xe541cb867f0176 0xff456580670bc6 0x2042188c4310df2) (w 0x14ac29987071016 0x2ddc20f87010b96 0x1f4415c43978862 0x2441db85f5094e))) (q (q (w 0x19dc38586f90bc6 0xc4422184470d82 0x178c0488431072e 0xcd405840918df2) (w 0x17d433585a10d4a 0x16cc38383950176 0x1c2c29585330a6a 0x2444ad85d10b9a)) (q (w 0x19c2f183e507fa 0x692048c6f91596 0x24ec0b941a58222 0xc46194857d0afe) (w 0x2ec02ac0550ea9 0x172c60385350842 0x13f419483110b9a 0x1c2c2e085f5133a)))) (q (q (q (w 0xa6c15382a50dee 0x1bec56583fd0532 0x1be403385e30122 0x1adc1ce83928123) (w 0x2b2c30b835f1562 0x1e421cbc2eb042e 0x1c2a1cec0ef01d6 0xe741cb80b71322)) (q (w 0x178c1fe809105da 0x9940e486f900ce 0x5442fc82fe80cf 0xefc032882c8123) (w 0x108e2bc828b00cb 0x1dc20c1c1830061 0x121a217c6b50002 0x9142da87a11566))) (q (w 0x10fc4ad44878562 0x5644074487890e 0x143c31245238316 0xec4056849e8b43) (w 0xad9212 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(2,97926090784102505085403161),(3,9445881518896750977126),(4,3984965150914137309189),(5,9445732883617782431840),(8,172883715272957970601425144729415633281040),(10,77380661200134150908846116),(11,3579082728196762968068),(16,56631627194404),(17,1148534464755277849),(18,1153027620029702304),(20,1787984580960362514),(22,1153051262348558529),(23,824257698123489332),(24,1409068),(25,217710416633932),(26,269902968419188923580549472274),(27,9445881501855260352608),(28,17181450430),(29,222654191878160),(30,106114684493920),(32,12953510041),(34,11678236816),(37,1153047410500821165),(38,29016581061174612428267542),(40,3800484196077745479725),(42,468414498118836241),(44,127558718251184),(49,125906632237158),(50,8560230614686961631329),(51,864790088193048621),(53,1153052362330144913),(54,941360630995689542),(55,31133566426178101128306720),(56,572003885880107053),(62,12080840733),(67,572010482681241625),(70,7896026217644439642164),(72,9408708776785370882144),(73,4501446958981254103063),(75,1126035162142490807),(76,100615582384214),(78,15369412781),(86,37887501119561020261478456815992889440),(88,110514207400032),(89,127558718251161),(90,900820541056557159),(91,1148517972080861209),(92,106115422937190),(93,3320756242577218707488),(94,75566055071195379098968215),(95,698125016612954162),(100,140200685994137),(101,56631627259949),(104,9445881518896952336540),(105,3837386676579804274711),(106,116561655931021),(108,837769594772398143),(109,106115086336028),(110,129208187396277),(111,12550774941),(112,1153061708850094270),(113,633889984766763080407412162712),(116,549474892626935839),(120,1031444725486919776),(121,69822948196383),(125,3911115112128210075697),(126,130857253134438),(130,77380624446275187211894887),(131,572010483352477741),(132,122609909063777),(133,1107986125593821343),(135,628942758081449613916476596320),(140,74357498213433237096063031),(141,824257692217802776),(146,100616925069448),(152,102816619438239),(153,1126018118638280806),(154,2150190462048136690001355865268240),(156,88521357631584),(157,128105185050676),(158,74658179966225108746682520),(159,106113677910112),(160,574464024742419781414476505113),(162,88521223381088),(164,88521223315552),(165,106113677893728),(166,900820541056540744),(167,88520954880096),(168,106113677860960),(169,106113677795424),(171,5940563246247708852321),(172,4649079464413601824814),(173,127555631227016),(174,1148524020402397338),(175,15369429145),(177,9482752459908975091869),(185,463924643527991334),(189,1062952328544780461),(190,129207985635501),(193,15369281580),(198,454917443333496837),(200,15905497117),(202,1368166),(204,11745419366),(205,12282290278),(206,7121298999197706797208),(207,12282175574),(209,3837386685926860963862),(210,8117540284307367256097),(211,9224403479381239324850),(215,10847153946333888954422),(216,110511657197708),(217,125905893884040),(224,108312365498509),(225,12953567328),(227,9408807860375689306208),(229,4362559543),(231,869299193499730016),(232,124257364730020),(233,15638241382),(235,129757741752531),(236,6494033124647932264501),(237,11879686302),(239,31435871780650792723300356),(244,9408839397669923790944),(246,69826371133527),(247,9445723876418326364256),(250,1648386740300103745),(251,977399330935201895),(252,161632437583911),(254,8006571527915635900440),(255,104465886814294),(256,1144045712696524903),(257,3726674688589691265052),(258,1153027618217639999),(259,67076988043309),(261,391847256133115929),(268,117661100335271),(270,53330676457497),(271,1842025578270933025),(272,106114751766686),(273,1148553157863170223),(276,116562259910752),(277,102816619536537),(279,53331481927712),(280,12953460780),(281,1153052360249286801),(292,549493036313698323),(299,38083487868852574695440400),(303,140204242903227),(313,38085074460002242498494494),(314,119989208389033215431745559),(315,140200283398294),(319,15369429168),(324,5167751197),(325,1153052362061488304),(326,104466155389082),(329,100617126215782),(343,32439284260889),(346,36876074884939264656195628),(348,95668317429856),(349,2150158270166100473065945606504478),(350,38083524784860919274651664),(351,9408830388271578685536),(353,106115691405456),(354,2029349027436348702724),(356,106115691372688),(357,6493974569610130817120),(362,9076856545638803193958),(368,13423403111),(370,1031444174590025892),(375,436899745752399889),(377,32040260867456313921413138),(378,26576117836),(386,69823350890541),(388,262472608174219037550970257440),(389,3837251568588969656337),(390,6778691661),(392,4538362960727824130103),(393,162185079373900),(394,172880558234758665501125160153226246725656),(395,1148543813423792230),(400,125357748953229),(401,1026937271796375576),(402,130307430449349),(405,179226167279687),(406,179227241021511),(407,179227241136199),(408,968391031362732128),(409,14362935495),(410,14362927207),(411,15369789542),(413,9076798001594171441248),(416,32947139699590429638017028),(417,1062960025931481184),(419,125356808249373),(421,217706389553168),(422,217710416576588),(424,110514207752337),(425,3837377677078271795236),(428,213858098855952),(430,215507366297616),(431,224853215133712),(433,222658218901580),(434,6752080344761529720905),(437,1148522371134308448),(438,8449572673190710648928),(440,15705260236),(441,4228112409),(444,1148536116775272544),(449,69825834000439),(450,125359158362309),(452,110513872101478),(454,64987622018051469314842679),(456,1148527868893773920),(457,224307486343244),(458,216061149134924),(459,29016618026729151119212568),(460,32040076413534074370097180),(461,77379702032513057519173728),(462,391847256132952095),(463,463922444504809545),(464,968378386040152217),(467,118479416344720868509450270),(469,1144045712696500327),(470,4021867644610805334060),(472,14027432032),(473,17114718310),(474,9076870068534930620518),(475,14027399264),(476,114912455172192),(477,14430052454),(478,14026940512),(479,941364485729419361),(482,102266795630643),(483,549493036112338963),(486,9445732885817342894176),(489,3984965149814424313933),(490,633891799004123791236437123168),(492,67626139820100),(499,628943666104088004931225632864),(500,815235101075144728),(504,122610110759111),(505,9445732883617312669792),(506,810731501515186228),(507,999917878962077846),(509,74356907868128918665347224),(510,35737819275309),(512,119311441764448),(515,119311441666144),(516,119311441272928),(517,2089062),(518,119311307448416),(519,119311307055200),(520,807225765499196306453617508406),(521,119310501748832),(522,1126035162142490811),(528,3911115109377417396240),(529,9445804950007376642145),(530,9445881518900173611195),(531,140203504705719),(532,125906229125222),(533,77380661420833627024703585),(535,963886878691082305),(538,499933647189983279),(542,1837535724955205722),(549,121510733455456),(550,121510732996704),(551,1941563),(552,121510330736736),(553,121510330343520),(554,121509793472608),(555,17614380569795092138529374129323819024),(556,69827176415279),(557,1765480877145907216),(559,1783495275789672464),(561,1031434278112788582),(562,454916893577797685),(563,990910129817288800),(564,69825766793266),(567,237713202851810149244262924306),(568,824250548412547173),(569,866596112242180292797012377630),(570,122610245099616),(571,140202699612256),(572,20272937941218944043462400363630657554),(573,140202699579488),(574,122609976205408),(575,140202699120736),(577,1026937271796539457),(579,572010482949873692),(580,77379443782596875762671712),(581,141304291393633),(582,69825766809653),(584,1044961020786016300),(588,122610379268192),(589,29140413947909),(590,9445732885817342951520),(591,8191345279406278180960),(592,9445732885817342558304),(593,9445732885816805687392),(594,15369535661),(595,9445723876418527690848),(599,56631493304364),(600,9076870068534930358374),(601,9076856556085707235506),(603,684579032150540312),(604,1859686),(605,69825498636350),(609,6778748973),(614,110513871962265),(615,9445804952206466089004),(617,1062975419295572070),(621,486435492557258781),(622,69825498636343),(626,32040113293503725050454064),(627,238716071031472132),(628,71335183583371458252169318),(629,15638012006),(630,16577388646),(631,1908838),(632,16577650790),(633,633902377252655413823825887328),(634,1044961021390299300),(640,17114783846),(641,1062975419899781222),(642,125907236135014),(643,16040943718),(644,140203772993638),(645,1126019766160867501),(650,69822948237354),(652,490951190168395849),(653,3984933618566698475538),(654,38085000704554443385512009),(656,16040452198),(657,20937491124075682171474582873693413415),(658,12953567392),(659,129757741424742),(660,217711490449505),(670,30239120105491),(674,8560320691627646886052),(679,1648378493627318318),(680,119687751796449950673780752),(681,7933059333877948137574),(684,1031442525658071142),(685,1031441426146566246),(687,15839567974),(688,1482925),(690,633902378359559146783848513633),(692,855780697969082470),(693,130857454461030),(694,53330676260889),(695,5704687621),(711,130855374086246),(720,135805525598381),(723,9445881521097921052768),(724,129757741351014),(731,9445804952208547586144),(732,10469408796),(750,10469433372),(752,1765464384605634593),(754,217711490408545),(759,1153061708313116862),(760,7674638256168789745804),(761,69826371133531),(762,17249067104),(764,141304358510688),(765,17248559200),(766,140202632290479),(767,450384154476036100),(768,436895897461645357),(769,26373931012),(770,26642366468),(771,8449581680390435315910),(772,4685927911613991731216),(773,1783461189653897245),(774,27447672836),(776,8634121187518869840077),(777,1031441426146582681),(778,869289846576422965),(781,1026930678283706420),(782,57181383008292),(783,633895425929192633554361434208),(784,220701673461628944),(787,77379443782596874621624416),(788,3350807),(790,391848905669009433),(791,3320756242576816054302),(792,29017724844893168734535704),(793,3557138437),(794,12282405037),(795,1108014716520022118),(796,3350821),(798,3252519),(800,3350823),(801,116560715481141),(803,218256615251986),(804,140202900643942),(806,69823350677529),(808,116560447045685),(810,116560312827959),(812,1153047412648313005),(813,1153051260469248145),(814,3252549),(815,77380661420849018376011920),(817,3252551),(819,102265050800156),(820,1783461189653897241),(822,38387305887873854989656080),(823,31132127499067310207008772),(824,257522056869060610790890029060),(825,9076622340864584482952),(827,4685905389770114441244),(828,38387305919409498479542276),(832,954846692409614360),(834,7248552021),(835,12886253632),(837,454910294695854096),(839,224308560142381),(842,106115624075360),(844,125357748199527),(845,954865381221605431),(847,12550774886),(855,477431043624943620),(856,69823350923296),(859,224307687669805),(861,15369347174),(869,26575806509),(870,1053962173263609884),(875,129205167038566),(882,140202900504678),(883,12885426228),(886,1153051260469248096),(894,69825498357805),(895,549494685581025309),(898,9445732885817342435424),(906,999917329072070758),(909,224304331923501),(915,9445732883618118344800),(916,29139205824517),(919,56079455576119),(921,1053963823135424608),(924,178677753790540),(928,32039855012065095822385156),(930,1153061709118423142),(932,1153027620230799456),(940,8560320698775345209508),(941,100615918256230),(942,1031424931928555684),(943,1153052362329661542),(944,4095668131704727093292),(947,968378385771675801),(948,8560194570494498078865),(950,9445881521097653338208),(951,9445732883614561083488),(955,1108016365586137190),(959,125906363416678),(961,262470491963639815252983660560),(962,1044931882184147046),(963,106114550341728),(964,125907370434662),(966,104465887019110),(967,8449599696438547857609),(969,135255904026726),(970,900820541996081253),(971,77379443800615123703898208),(972,1148528418180448422),(973,1153061708178497638),(974,436883800618950685),(975,855784546460942438),(976,884795),(977,77380661420849018107584608),(978,1108014716520284262),(979,100617462063206),(981,1153027620298219616),(982,3691421732),(983,450613),(984,3959857188),(985,53330676531229),(986,1153051262348198033),(987,9445777926760882086064),(988,26642653229),(990,5192928283521508552986680471281761),(991,53330676531225),(992,17114341529),(993,483381),(996,9445723876418057928800),(997,9445728381117667025089),(998,64684393799417097904922632),(999,12953460894),(1000,1153061706299678895),(1001,1153027620231028896),(1002,1071982619825324134),(1003,64684910749630317694517270),(1004,53332622442525),(1006,1810540),(1007,1941725),(1008,696349),(1009,127555161325607),(1011,486444289992597540),(1013,77380034168492423705805005),(1015,436884901674197017),(1016,9445777926758532939921),(1017,9076798002144061595798),(1018,122604070322286),(1019,35737349365785),(1020,100065961246871),(1021,140201021595750),(1022,129757741858980),(1023,9076770979996407218326),(1024,69823350890544),(1025,9076761955202617360536),(1027,12752183398),(1028,1153052362061512897),(1030,1071986469257093216),(1031,495452590436966473),(1033,56631627382820),(1034,5704687661),(1035,218256615301124),(1036,2555846084784310705146827488018448),(1037,11878793260),(1038,869294245496012936),(1039,135255702298726),(1040,972888033585070176),(1041,129757741350981),(1042,436899744678412305),(1043,1876149),(1044,8191327264458147430550),(1045,1482930),(1046,15570698376),(1047,9076653868811560362128),(1048,968380035039117456),(1049,106115154436246),(1050,1076416942367760457),(1051,104465886920854),(1053,12282405028),(1054,8523710556),(1057,8559901795280186941477),(1058,60480052568134),(1059,16510279830),(1060,1044931882318594184),(1061,8560320698775009566884),(1062,100066027544604),(1063,58830785011785),(1064,794709),(1065,753723),(1066,1499317),(1067,8523653165),(1068,124258102992998),(1070,140200686117008),(1072,110513066713241),(1073,69826370871351),(1074,572024229395660831),(1076,100059853537308),(1077,15369347208),(1078,490947888277717021),(1082,6778429469),(1083,572024229395619902),(1084,9445723868168767873120),(1085,35736275591185),(1086,137451705688237),(1087,130857454583910),(1088,140750441865376),(1089,12550840493),(1090,1126002723462176941),(1091,995412078766850101),(1092,1153052361859899494),(1093,1062975421309165769),(1094,105565331554368),(1095,1450142),(1096,753715),(1098,486445941139087396),(1099,1153061707910348975),(1100,9445723874768790487136),(1102,7248551965),(1104,51682885672982),(1105,1040492),(1106,65894427130826513435558043),(1107,6778749005),(1108,59380540940324),(1109,131403519107230),(1110,7248453661),(1111,125908377215149),(1112,15905595421),(1113,9224389968582357172326),(1114,69825834000446),(1115,129208187396292),(1117,55530236583981),(1118,35737819144217),(1119,3837359656632313913361),(1120,74357498019806492343877734),(1121,572004985391734809),(1122,8449599696438547857613),(1123,549494686386561077),(1125,32040076422541273759055902),(1128,12953509984),(1129,140750441922718),(1132,486445941139406884),(1133,10133700633),(1134,8707786537483153735837),(1135,752158319288533062),(1138,1153051262549885121),(1140,941358437811839072),(1141,26940182568977),(1142,633892403614634591978979000416),(1143,55531511914569),(1147,50583374045252),(1148,35738288889881),(1149,15369412786),(1150,16846201013),(1151,6174728277),(1152,53330676416541),(1153,220701673461653534),(1154,55529297059885),(1156,68916889258322026468835528),(1157,139650460008501),(1158,1783461189855322142),(1159,463926292795432998),(1160,391847256133091353),(1161,1108003168359719064),(1162,69825834000443),(1163,53332018634788),(1164,95668317397088),(1165,7248511061),(1166,9224241334399142150288),(1168,7248511027),(1169,1130507972357013670),(1170,100617125937177),(1171,9445804950007443751057),(1172,6778478637),(1173,3320756235979477786642),(1174,1112510068736827588),(1175,1941596),(1176,9445800448059164459184),(1177,8188076061),(1178,6510043165),(1179,140750441922733),(1180,38083487868852574695399440),(1184,105014568083506),(1185,7181475932),(1186,8523595838),(1187,1153061708312830135),(1190,102816149774476),(1191,1144045712361414830),(1192,77379443674465396205240374),(1193,753717),(1194,14831755317),(1195,140750441922720),(1197,1040476),(1199,47834460635158),(1200,6174711876),(1203,129208187396260),(1204,15772459172),(1205,105565330604085),(1208,140750441676945),(1209,436889297707253777),(1210,69825498669118),(1211,131406605836410),(1212,131404458352762),(1215,129757741613220),(1217,1810559),(1218,1004359347591520278),(1219,5704687645),(1220,105565599039541),(1221,972865490711134353),(1222,130855172620390),(1223,7248552027),(1225,59380406591561),(1227,125907571761305),(1231,125901397082149),(1232,15369674953),(1233,38387305910397901178519568),(1234,14429905049),(1235,1648386740300103743),(1236,106115624181920),(1240,1058450378587562157),(1241,1053962173867958469),(1243,968378385771675807),(1245,6510256187),(1248,12215132311),(1250,32439150157850),(1253,67077457846357),(1254,753749),(1258,549493036850831410),(1262,8523620437),(1266,8560320698774942449828),(1271,218259836542994),(1274,1053962173263806516),(1276,1053962173263904832),(1277,69825498406943),(1280,69825297129531),(1283,69827175915551),(1284,35738087579673),(1287,116556756066369),(1288,8523522113),(1291,53330676416537),(1292,9445804952206936744094),(1296,1148518522105921689),(1298,1148524020133961894),(1299,57181383196717),(1302,34088820334614),(1303,40134322102289),(1310,1157550457016320096),(1311,15369461941),(1318,8707732492637753811089),(1321,8523522077),(1323,38387896255756103330775116),(1325,572024229194113079),(1326,69825297129527),(1329,1071986469256953937),(1330,5704884269),(1334,38387305919409498479984711),(1335,69825498456095),(1336,53330676473887),(1339,17046683700),(1344,4058752127208035762198),(1345,4058752127208505663558),(1347,811061),(1350,51682885673030),(1351,486445941139406916),(1352,9076770979996407218271),(1353,3837386685927331012616),(1355,53332622417945),(1363,554002134774620228),(1366,58337164622344032837402711),(1368,745501),(1369,794715),(1372,3800421139085892444185),(1373,391851654649405465),(1375,3800421132487614578713),(1379,1941631),(1380,1153052360450842800),(1381,876589),(1388,9076798001594171465926),(1392,91882088771732427979923472),(1395,218259836543013),(1397,55531042054197),(1399,468430992672432175),(1401,7969817686545936883848),(1404,6778429485),(1405,5704810525),(1406,55531042054173),(1407,6509994013),(1411,55529028624429),(1412,129757943210165),(1413,57181383073837),(1414,876645),(1417,8523620381),(1420,40134322102277),(1421,117658147291287),(1422,110512596877470),(1426,114905475432540),(1428,181),(1429,9445777915215808602288),(1430,572024229798092847),(1431,15839568053),(1432,135252883759287),(1433,140200014921903),(1434,53331682893849),(1436,1007669),(1438,8523726942),(1443,436899746289295377),(1445,884789),(1447,135252481073327),(1448,1044945075854147736),(1450,8560190076241860485272),(1453,1107991623756079270),(1455,1112518865903722660),(1457,6510256181),(1458,1144042962843959422),(1459,3837377684774920298501),(1465,1053962173263855674),(1467,745557),(1469,8191327264458348740791),(1470,140204578537530),(1471,1062977070777917636),(1473,74356907868130567932788888),(1476,6778789965),(1478,1053968221517553861),(1479,486444290798067748),(1483,55531847458889),(1485,855784545118765200),(1486,1148520721598955670),(1487,3837341646082565283910),(1494,12818325536),(1497,106114550341785),(1502,589330793883374830065117896774),(1505,125906632220845),(1507,463922444504834121),(1508,15369412735),(1509,434195),(1516,7379400247656378327068),(1517,110513200857246),(1526,842272646388613148),(1528,3837386685926861209608),(1531,8633995065286209192093),(1535,9261296970277639069883),(1537,125908377215140),(1539,51133398310982),(1541,990910679707459653),(1550,1053968221181878363),(1554,1351733),(1555,391847256401567769),(1556,3837283095438648614929),(1559,127558718357668),(1562,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46a2f1c02f0de9 0x189a307c7010002 0x112c4fa4617876e 0x98e34382628c33) (w 0xc2312c7f10061 0x16ac19d45418a82 0x18ae20d83988c4f 0x300c0c9850f16a1)) (q (w 0x10343c7463f830a 0x259c60e86ae8c9f 0x90c130816702d2 0x1ada329c3e304b6) (w 0xaac039808f0c52 0x25141cf83ef180e 0xccc3c483150652 0x1ab4329840103fa))) (q (q (w 0x143c31f86a50c9e 0x10c434083d703ae 0x1ae456585af0b9a 0x228c29a852b10ae) (w 0x45431841d784ca 0x296c1fe82ed072e 0x16bc0eb86a7054e 0x2cb408a890283af)) (q (w 0xa9c1c1880105da 0x213c35643158b5e 0x2a42314c8af0a4e 0x175c17086b503fa) (w 0x22bc2d085270c52 0xf5c35c83ad0ec2 0xdfc29580310b5e 0x18d435241fd9146)))) (q (q (q (w 0x7f443685278062 0x1a9c21c88a30d02 0x75c2d785cd062a 0x2cb415488b483fb) (w 0x18c42ed42a98b5e 0x18a615084b6862b 0x16bc15481fd062a 0x87c17841d783ae)) (q (w 0xaa42d781070d1e 0x19b428b8b3c820f 0xbac178812f091e 0x123c2ed412f887e) (w 0x18a417641fd85d2 0x228c083812f03fa 0x75c4998ab30b9a 0x61c01841d78b5e))) (q (q (w 0x7f61198030830f 0x2112119c53f0fd5 0x101c19a42e98652 0x101c244431586ae) (w 0x1da2244c47b0eda 0x56289801502ce 0x2dca314c1d70d55 0x11cc24a463f8f42)) (q (w 0xb96172803088e7 0x7ba24acb290e01 0x21e439b46539232 0x1b4232bc9550d8e) (w 0xfe2332c6a10116 0xf3c20085a308f6 0x145c22381588cd7 0x16d455885cb0b9a))))) (q (q (q (q (w 0x11f410285da82b3 0xc2102c5fb08ba 0x6f401841e183c2 0x145e16382f8837b) (w 0x9ca30ac6150061 0x5a33ac63101f2 0x245c21d80ab0006 0x58c2c58b30802f)) (q (w 0x5ee0bd803082c7 0x10c42958b7f0c9d 0x193e18d895b1146 0x19fe29a860505e9) (w 0x502340c8830061 0x6ea344cabb064e 0xc20ddc1cd0f42 0x8b401841818302))) (q (q (w 0x5d60ba8030839b 0xc2116c5430061 0x7ac018453b8a76 0x78e0f1803083d7) (w 0xc2015c02b0061 0x79401841e783ce 0x6fe0df803083cb 0xc22a1c1c90a8d)) (q (w 0x9c01841dd83ba 0x151e40e8030804f 0xc2347c86b0061 0x2374018469d910a) (w 0x1afe4d880308d47 0xc20edc1db0061 0x76401846d3929a 0x8ae115803083b3)))) (q (q (q (w 0xc2110c2210061 0x293401846db9352 0x1b7e3e980308dbb 0xc2370c9370061) (w 0x5f401846e390fa 0x37e06f803082fb 0xc235dc6bb0061 0x18d401845458a8a)) (q (w 0x1ba65e180308c6b 0xc2375c8610061 0x129401846ef915e 0x2de0e480b6894b) (w 0xc232cc6590061 0x940184125824a 0x1bc63af8030804b 0xc236bc6d70061))) (q (q (w 0x1e14018469f8d3e 0x15862b080308de7 0xc2269c4d30061 0x12c01845058a0a) (w 0x142e28580308097 0x8a04ec09d0061 0x1e6c01840238392 0x1c263d380308393)) (q (w 0xc2389ca190061 0x1684018471f9112 0xe1c1c583e28063 0x1c44316874e870f) (w 0x1c5c00086a68717 0x13e438443e38e1e 0xe161f083848b43 0x269c316c1f909c1)))))) (q (q (q (q (q (w 0x2bbc0298ae08e77 0x1cec029c2eb05da 0x180c32586930c76 0x12ac27c8243102e) (w 0x12ac029473b82de 0x41417f405389f2 0x196c1928350820b 0x1ab4000874c864b)) (q (w 0x136e29984da8cb7 0xbd23a5c94f0ae9 0x1ada2f2c5e51712 0x8fc43446b786be) (w 0x27bc2f2475185ce 0x1d7e35f8bf68eab 0x140a3aacbcb0ea9 0x22dc5b283350a7e))) (q (q (w 0xc6c30380f107ce 0xf9e20683b70a1a 0x6b2281c4ed103d 0x340e683550432) (w 0x984055816702d6 0x10341db87af0e42 0x138a10cc3e70f16 0x734330832b0fc6)) (q (w 0x59c0b7816b0c06 0x13e42558bcb06a6 0x144c10c83e50662 0xf5c19c83e70f16) (w 0x7cc475821a8433 0x192c0b582f105da 0x242210dcbcb0052 0x1c82303c4010896)))) (q (q (q (w 0x1d1c330c7af11a2 0x86e130821b0ec7 0x2ac1b980130c41 0x6f40f1476583e6) (w 0x59c16086df0f0e 0x1ebc13087350e42 0x15042fd82310f86 0xbb23b4c21b0f16)) (q (w 0x1da43a382f10eca 0x139a3b2c2190eae 0x8541768b1906e6 0x8643ab82f1042e) (w 0x340d942198eca 0x6ce13081670156 0x8dc2878b55039d 0x6ca3b2c2c109cf))) (q (q (w 0x1d1c10d878b046e 0xec43db41b38432 0x1de400087628433 0x19fc29441b38366) (w 0x86e28d8acb0c0a 0x15d228dc21d0365 0x1b740f183bf0756 0x150435d831d12d2)) (q (w 0x143c11b84a50306 0x2b2c30280328757 0x1bbc3ab822f0756 0x10fc01a852d0f16) (w 0x1cd43d088530f62 0x1ca4559821b01be 0x1de45e5851b0e8e 0x6cc57f80170db2))))) (q (q (q (q (w 0x11d420b41b394ee 0x1cd21d5c4a70946 0x1ebc3e187210eca 0x146e11b8924882f) (w 0xce459484170e15 0x105e00087470142 0x1c8411b81050711 0xedc286870b0f5e)) (q (w 0x44420b87571652 0x43a385fb0366 0x2ca43d7870a820b 0xd140518818882f) (w 0x1e2427e8329109e 0x4a43ab87810666 0x171448540a3822e 0xc0c5c680a3034e))) (q (q (w 0x25a46178b290e16 0x4143bc825307ce 0x105c390850f0366 0x28e594870b184a) (w 0x118a0d3c18305c9 0x8dc27382c9021e 0x105c39080a30e8e 0x284082877907ce)) (q (w 0x2ca4330870a8147 0x1cd457c80de820b 0x1d1c08f86d90f86 0x6cc594870b020a) (w 0x2202051c0a30f16 0x1ebc39a872102c6 0x444594870b0f86 0x48436c812d0e8e)))) (q (q (q (w 0xe9a051c1b30146 0x41643283950cf2 0x4142308603074d 0x32436c410590ca) (w 0x326118815113ba 0x29404188331099 0x185406486a10222 0x43c00b8786821f)) (q (w 0x185408880c90d42 0x158436040c9902a 0x32606485b8821f 0x1ebc36081cd02f5) (w 0x104c0f441638a56 0x22844af8bd908ba 0x9dc3b380830da2 0x1b6416b80010d42))) (q (q (w 0x1b1c12883d7141e 0x1b0c21d84310192 0x30d4361416382c6 0xf0c14c829b0da2) (w 0x1a84074858908f2 0x3a606486c70002 0x1b540c3882307b9 0x110c29586af0a5a)) (q (w 0x25fa0d9c6c1086e 0xc0c18786d5030e 0x3a42c381b307ba 0x10dc221852b0492) (w 0x58c36287c30d82 0x9ca074c4af0b8e 0x2cbc360416381ee 0x3a429986d5102a))))))) (q (q (q (q (q (q (w 0x1db43eb40e98a56 0x9b42fa86750532 0x1b64000860107fa 0x32436383d7141e) (w 0x3a607489cc830f 0x174436c8431057d 0x1a8420483d7141e 0x32436380e90002)) (q (w 0x11ec52e86d88367 0x16b40c341e988ba 0x2ddc5328acb0b02 0xfdc0418bed0b96) (w 0x4350840903d2 0x3a43d086c505c2 0x1b620c3c0c90d8e 0x61c36181c7141e))) (q (q (w 0x1a841eb81b305c2 0x1b0406486c70002 0x110c2d88272830f 0x17442e58b7701ee) (w 0x1b245ec8bc712be 0x1b1c1eb8a0f01d2 0x1b4419a80b10192 0x1b1c00086a1030e)) (q (w 0x3a434240f78192 0x3a45a540f781ee 0x16943d140e981ee 0x61e0e686ec81ef) (w 0x7620d9c5dd0d85 0x102a00bc0170222 0x1b1c50886d901d2 0x17e406840c98192)))) (q (q (q (w 0xf3c2a940e9858e 0x1a5c2a785d6838f 0xaac336803b0836 0xee2d782a912b6) (w 0x256c2d7841b0bad 0x1b1434f81070cee 0x102c36c80c90f86 0x1ebc361856b0a92)) (q (w 0x13bc3638b290d82 0x92627681b283d3 0x2432139c33310b1 0x26843eb42778f72) (w 0x3ac07786a1134a 0x1ebc3618277022e 0x1b1c06481e90d9e 0x17d42d280d081d7))) (q (q (w 0x34636286c30db2 0xa6414f82a50556 0xafe059884c81df 0xbb417880ef04ed) (w 0x1ee41a540ef8d8e 0x1a8428782be84ef 0xff414e80d0857f 0x1ee4094866908be)) (q (w 0x3ac1758299057e 0xafa068c6c701de 0x34636380d1043a 0x25e1e785ab012d) (w 0xdb4075c39f0d91 0x3be06486cf0da2 0x3bc2008bff012d 0x10744a282a10d8a))))) (q (q (q (q (w 0x256c33b84310836 0x1b0406486cf03d2 0x135a04bc6c701a2 0x172c5c6852b02fe) (w 0x164c2d685bf0b7a 0x2e7a14ec0c90d9e 0xafe603839906ee 0x3bc0b1c16307d9)) (q (w 0x17442bf85b30a6a 0x2f6427e82bf0b9a 0x1b3c368836d0d92 0xe6a077cacb0192) (w 0xde417083b70912 0x1b6414e85f501de 0x1b0a077c0c90d9e 0x19dc04b841b14ba))) (q (q (w 0x7a406480ef12b6 0x25e36380d10d82 0x2ac006850f02b5 0x1b3c03c86a1025a) (w 0x34436080970192 0x1fbc35040ef8d8e 0x25c06486cf00f2 0x1b0c36380d10d82)) (q (w 0x2f641f6409781de 0x9840b387fc81a3 0x106c3b040ef896a 0x228c2d785d9128a) (w 0x3bc04e86c082b7 0x25e04b8541012e 0xaa404ec66910f5 0xa4325805308be)))) (q (q (q (w 0x96c586873b0486 0x1b5436387af04c2 0x342172c1e9012e 0x1a8404781ff0162) (w 0xa64155832705ca 0x188c31d8053035e 0x180c39d864b0a52 0x161c121816f0052)) (q (w 0x98458686c30b02 0x12ac27c87af04b6 0x1b1c04b86d503d2 0x23e1bd839880a7) (w 0x1b02068cae706a5 0x1b52029c56100a6 0x7fe02980970a66 0x1d02172c41f0b96))) (q (q (w 0x5b4187c37b1596 0x32402884c7098a 0x7a425584f90d8e 0x14602980970daa) (w 0x6bc28f83cb078d 0x2f64407863d0c0a 0x112419c86d10cfa 0xdec18784670732)) (q (w 0x1b3c26280090606 0x7a425584f90192 0x10c402980970daa 0x130c17281ff00a2) (w 0x14602980970daa 0x14e5e586330435 0x25e55988270d82 0x74c16a86110d99)))))) (q (q (q (q (q (w 0x3243678249066e 0x7fe04b818283d3 0x86e04b8667021d 0x134402f85f70e95) (w 0x129428781c10c4a 0x6f40e0c23103d6 0x86c11881ff03c6 0x25c2a0809700a2)) (q (w 0x1ec44cf87a0812f 0x4cc18b41ff8d8a 0x7fc360855b053a 0x1b3c028824901d2) (w 0x7a2074c0970192 0x23f436081ff0b8a 0x10520f4c5970b2a 0xf44285421b8492))) (q (q (w 0x324367821b0b3a 0x152440641e983d2 0x14ac20d85d703a6 0x7a44ad88a30cee) (w 0x32402886c103fe 0x3a436c85af012e 0x177441d86c281d3 0x193a074c0e902fe)) (q (w 0x31c30641e98a1a 0x1c6c4e281690732 0x1b62063c7b110a6 0x14414c82c7128a) (w 0x1b4444580ea83ff 0x97c2e0876d0b1a 0x1442fd80c90d9e 0x1d44452829081d7)))) (q (q (q (w 0x100412d8bff047a 0x1b241cf86d1079e 0x7fc07586d903d2 0xe6420c841b083a) (w 0x3a436780510862 0x1b0406386c50a56 0x25c29a852f104e 0x126c33f40c78192)) (q (w 0x2f2c06385cd1122 0x1b02063c8270d82 0x31c41385cb1672 0x60c02581c0818f) (w 0x31c2fd82310a82 0xb82025c051012e 0x14201bc379006e 0x88c5994097846e))) (q (q (w 0x25c2d282cd039e 0x10341f9409780a2 0x211401b86d117b2 0x17bc3c385490766) (w 0x1b5406486cf0bfa 0xde02885f70096 0xedc3e887cb09e5 0xe42063c5f7081a)) (q (w 0x19941f780c717b2 0x117423b847b0da2 0x3243678091006e 0x14411b80970d86) (w 0x246207898a806f 0x20c048866b0cc9 0x1b143c3824504da 0xa6416382cf10ba))))) (q (q (q (q (w 0x1b3c04b86c3006e 0x1d1201bc0510192 0x100c17086e50b26 0x168c1e783f907fe) (w 0x2d9c0c6810e8123 0x13fc4c684ab0cde 0x1b3c20183f10d92 0x62402586d50192)) (q (w 0x144c493409784d6 0xa2c31b86cc818f 0x3a6028823709de 0x1ffc20280970d41) (w 0x179c06380e905c2 0x9ac0c480910902 0x1b1402386c3048a 0xa64163885d059a))) (q (q (w 0x168c2fb80c90d9e 0x1b82048c051046e 0x14421286c51252 0x25e2d1804b0daa) (w 0x31e02885f70dc1 0x2894361818b0589 0x31c482818d0d82 0x12c36a84ab00a2)) (q (w 0x63437040e98312 0x1b0c13382690cde 0x11c07486c5173a 0x157427080450312) (w 0x101435080970a92 0x1b3c36482e10ffe 0x20c04884850192 0x13e402885f70b46)))) (q (q (q (w 0x25e02586d50956 0x225c1ab801b0089 0x144c20189b3075e 0xecc277828a81d3) (w 0x121436680e9012e 0x8dc06486cf0902 0x168c041809101c2 0xeca04bc0510bee)) (q (w 0x17bc1fc83ff03ee 0x17dc0418091012e 0x32436783cf00a2 0x28b436140918b46) (w 0xa6416382cd0d8a 0x24a4063409780a2 0x1b12063c04b0daa 0x17dc04b80c70a2e))) (q (q (w 0x2460488051046e 0x12c36a8929021d 0x25c57387b0812f 0x14b42988419069a) (w 0xca063c04b0daa 0x16243d883cb0052 0x1b0c2558245012e 0x1b342de84270856)) (q (w 0x1b54298852d018e 0x1b4402885f70096 0x1e842da80370122 0x164408482908067) (w 0x2df416384250bde 0x1442fb80330d8a 0x1b7a019c0370122 0x15943618103160e)))))))) (q (q (q (q (q (q (q (w 0xb1c2e089470bde 0x1442fb804b0daa 0x31e0198367006e 0x3263d88ae70bc9) (w 0x1b5406380e18d8a 0x17ba063c0370096 0xb1c2e0815d0f7a 0x31c36080970d8a)) (q (w 0x1442fb803306ce 0x4ac0524033806e 0x5402280e7057a 0x133435086651222) (w 0xb9c11f818b046e 0xdc02885f70ba6 0x6244228bd90aba 0x24436884ab09c2))) (q (q (w 0xcc1d984f90a92 0x2ca4360804b0daa 0x1b0c2d28b5a802b 0x6240288283002a) (w 0x13e42a484ab09c2 0x12c36a80330766 0xdc59486c101c2 0x11a200ac04b0daa)) (q (w 0x6d428a40338482 0x8c441d81e30d86 0x1442e588570a56 0x1b6401986c10b76) (w 0x60402586d5002a 0x1b6401986c110ae 0xde02586d5002a 0x12c36a8af90b71)))) (q (q (q (w 0x14416081b28097 0x15d2048c0370d8a 0x1a456381eb0342 0x65c0ab820100ba) (w 0x1afc292819d0262 0x1b0c46880b90082 0xdc36280910bba 0x12c11880150db2)) (q (w 0x1e1c36f401580a2 0x52025c5fb006f 0x28c35e40518296 0x246390804100d3) (w 0x1de204bc4530029 0x21d4575801500ee 0xc4a05ccb290e16 0xca442781af180e))) (q (q (w 0x2e43c58063016a 0x9042e5873506fe 0x96c4a985810b0a 0x1c2c39080990eae) (w 0x265c39040999652 0x205409240b98132 0x51457980770ef2 0x2e43c58875002a)) (q (w 0x1c8404c8413003a 0x1a60348b290e16 0x5204cc299100d 0x31e43a80b980ee) (w 0x2ca438586130f16 0x38639080a30d7a 0x1de05180770d79 0x16c411781f30611))))) (q (q (q (q (w 0x49c48087b30882 0x1d5c03b80151266 0x28c35e819f01c2 0x1a404887470e42) (w 0x1dc5b1877880ef 0x1ebc594870b00d2 0x2122034cb290e16 0x51400a407782f2)) (q (w 0x12a425588588123 0x3860b584da8147 0xe5a073c5a700d1 0xff417688f9022a) (w 0x31406086b681d3 0xa1414385cf036e 0x3c40d340c18b6a 0x48c21040eb8636))) (q (q (w 0x2ac4144862e8213 0x43e07482a505e2 0x15f4098c7410989 0x18742e5844702da) (w 0x2ac456585330986 0x1ee03d8014828b 0x1be20a5c0670de9 0x205439e4157910e)) (q (w 0x248412d415d8df2 0x676217873e831b 0x17c20d0c65b0e6d 0x120c3ba41a783b6) (w 0x13c419941b38e86 0x7ba0dbc79310fe 0x194a0e0c3b107aa 0xedc2bc41e9881e)))) (q (q (q (w 0x7de326801483df 0x15ca0ffc4750f2d 0x524253421b8a42 0x8ec2bb4223877a) (w 0x6f401b4249877a 0x97e22888c4806f 0x99e388823d1061 0x151c118816103c1)) (q (w 0x12d40bf884a83c3 0xf611b803c82ff 0x152441e852b0491 0xa6425185d90862) (w 0xef40a98749040a 0x248a102c5af0bf6 0x1f0403442498b2e 0xa2623d806884d3))) (q (q (w 0x14c425f89d50731 0xa7658685cd0b96 0x174c2fa873b0391 0x14ac11f8b0d15f2) (w 0x117a0e4c5810b96 0x1a41548945013a 0x27bc1a0841b0392 0x2c3457c8bcb02de)) (q (w 0x9842c085cb1122 0x13c310409d84b6 0xbc4055837303e6 0x1d5404e404f91f2) (w 0x18442cc825e813b 0xc6c28688b706e2 0x1882078c0f1081a 0x9443cf416f84ee)))))) (q (q (q (q (q (w 0xd6c1b085368393 0xa962fa806884bf 0x18a162c0df0029 0x1d842c2863d0c5a) (w 0x12f4558825b0c16 0x173415485cb04ca 0xa8439582f10b5e 0xa8439582c505d6)) (q (w 0x123c31542c585d6 0x1734097867685ab 0x2c43a6412f8b5e 0x18c1d0839f066a) (w 0x4bc559841d033e 0xbc42e6837f05aa 0xbac150872b0532 0x172c0eb82c50a5e))) (q (q (w 0x2ac408440638b5e 0xb1429780630213 0x172c2e6837f0552 0xbac15582f10b5e) (w 0x14bc084801480c7 0x18c38086e900ea 0xbc415082ab0e56 0xdfc15481d705d6)) (q (w 0x18e2d785cb0b9a 0x18e031821304fd 0x18c38b87af0929 0x1ebc059871680c7) (w 0x75c03184f7092a 0xa9c182815a80c7 0x1c02084c5af0b9a 0x45c13b412f9792)))) (q (q (q (w 0x16bc2e682ed02b6 0x97c08f8448822f 0x1ee433d868d05e2 0xaac22f835902de) (w 0x172c2e6837f022e 0x1a8c3af41178b5e 0xa640c181f704a2 0xbc41768213042e)) (q (w 0x14ac38b81170252 0x16bc2e581090c86 0x874031812f097a 0x18e1548063025e) (w 0xc8c084c09d0929 0x1082031c0630eea 0x1dd2097cb8911d6 0x102c03441098212))) (q (q (w 0x288408581da82b7 0x16940ba82530326 0x206594808082df 0x1c5c04080750ca9) (w 0x1acc031806902de 0x32c24a40818212 0xcca084c0810eea 0x66c3fd859b0f32)) (q (w 0x1a41f281090c92 0x8c359410980c6 0x18c0348109033e 0x2c1c3ba41098102) (w 0x125408487170102 0x9440df875c8103 0x2cc35941098306 0x5be57f87008167))))) (q (q (q (q (w 0x2cc031802300d1 0x8e040850f0212 0x2043e188270e01 0x1c5a011c0230e56) (w 0x202031c0230caa 0x1a6c031824d11f6 0x1782011c0230e2e 0x1bd2031c26b03e2)) (q (w 0x18c0008b630236 0xdf417682eb072a 0x1a144b085810b62 0x18e21d85cd1566) (w 0x139410f882506bd 0x183c37a8a710546 0x25841be839300c6 0x17342d88ab30d0a))) (q (q (w 0x8c5b180230876 0x2061b4861080c7 0x24e2059c3b11655 0x1f0c10b8215047e) (w 0x47c17888f904b6 0x47c02741098c9a 0x37c398404f8212 0x27402780150f86)) (q (w 0x4263e1873081bf 0x16ac04d847d07f1 0x88c2d2865e8237 0x1c742e080f781ee) (w 0x117c1fe8069147a 0x114c17881290cd2 0x543dc80010046 0x1f0c39880df009e)))) (q (q (q (w 0x408b418385d6 0x37c0c18215042e 0x170407b80b6822f 0x37c08b8069147a) (w 0x8c22987c30e62 0x2de02780150002 0x15f407bc2bf0b99 0x45e34c880f0652)) (q (w 0x1c14c820b0e39 0x7d408b850106d6 0x1f0c398804f0bea 0x10043be840d0ea6) (w 0x1a4c56580010046 0x174c05b80df0f72 0x175c10b8550800f 0x19a420d82f105da))) (q (q (w 0xaa42d7895b0cee 0x1ee4565800700d2 0x87400080df009e 0x11dc0344007813a) (w 0x172c29580ee809f 0x1e003825b0b02 0x5204ec45106e1 0xf9419940b78572)) (q (w 0x1cf206fc19f0f12 0x283c01140ef8046 0x60e2418022822f 0x13d2018c5410061) (w 0x1045aa41f18a1a 0x7de0e6865883eb 0xd0a06ec50f01b9 0x954285421d846e))))))) (q (q (q (q (q (q (w 0x88e2d785d8843f 0x118a12fc4130c2d 0x3b41ce427781be 0x9fe02084e681db) (w 0x6e2004c4ab0011 0x8e419241b98376 0x8e612988c08377 0xe9a056c40f0159)) (q (w 0x13ec22b42a990ca 0xb1620187f28573 0x1a216ac5c100d1 0x168c03442e58b4a) (w 0xc262de8068860b 0x1a2187c5bf00d1 0x177c03443178a02 0xc962fb80688647))) (q (q (w 0x1a216bc2d700d1 0xecc03443418bce 0xd162aa80688687 0x1a21a5c55d00d1) (w 0xb1c03442cd859a 0xd4e2848068858f 0x1a21abc48100d1 0xb7403442df85be)) (q (w 0xb3e167806885bb 0x1a2168c2d100d1 0xb6403442db85b6 0xd662fc806885b3) (w 0x1a21adc47f00d1 0x17ac03443618bde 0xdb62f6806886d7 0x802034c5e900d1)))) (q (q (q (w 0x174c17142018ba6 0xdce2e9848a85c7 0x52066c0cd0029 0xac00a40cf819e) (w 0x1d603a80148057 0x520a1c1430029 0x9c00a4147828e 0x4de09b8014804f)) (q (w 0x521bbc44d0029 0x52400a437988aa 0x4e609c80148293 0x55200ac0e50029) (w 0xd0c2b840d781ae 0x22ec39b40e5854a 0x24c44d94155881a 0x1274081804f111e))) (q (q (w 0xdf61db88990a26 0xba62a482e90685 0x1c4a1c8c34b06d5 0x223c56443998a76) (w 0x144c05983508737 0x2cc18a4351911e 0x11444783510036 0x1cfa00dc513076e)) (q (w 0x2c12284071222 0xb6c080870f0e46 0x128a080c29905be 0x11218ac14906ee) (w 0x2f1c39f43518272 0x5921cec45d0512 0xb5c3c643a18b26 0xebe2a48360874f))))) (q (q (q (q (w 0x6fc10f80cf0529 0xf0e16b836a8767 0x521e3c4eb0b6d 0x17c36943cb804e) (w 0x17e14a842d0946 0xc1414482c51051 0x263214ac3cf0802 0xca40c482c58686)) (q (w 0x1cdc1998abb04e2 0x492138c73f0116 0xa121e8c095015e 0xa642c68165036a) (w 0x9041e8883704fa 0x1a1c11587230b6a 0x1d0a0b2c19304a6 0x19ca0afc15f10ae))) (q (q (w 0x1a1c1728847015e 0x5940af819304a6 0xb8a0afc0790df2 0x9e4085801f007e) (w 0x94c0c986810352 0x6fc1d083b282cb 0x6a627589268327 0xc020dac4ef11c9)) (q (w 0x89c10d422b8286 0x2f608680bc8437 0x436187830906e1 0x89e17282cd06d9) (w 0xa1615282e500d1 0xb8e08680e706e1 0xe1441043a1854a 0x20221c2c413003a)))) (q (q (q (w 0xf4628983b70bf6 0xb3e16882cf0089 0x83c100882d0032 0xf56182836c85a3) (w 0xcea1e1c2e50785 0xe7a1eec289060a 0xc14034416382c6 0x186424a43e78512)) (q (w 0x75c000802287db 0xf861f0831e8047 0x1bda1bac3750e81 0x72437a43f18d62) (w 0x2d3a0e4c299054e 0x4f61288197027a 0xbfa1f9c1bd051d 0xdaa1fbc2cd06b2))) (q (q (w 0xcca1fcc343064a 0x1c0a201c3b507ce 0xdaa202c73f000e 0x94c37a440b8686) (w 0x1c12a86f70396 0x105e1958844882b 0xdb2127c24f0829 0xd6c3e744158512)) (q (w 0x107616a86e28833 0xc5c167810d07f1 0xcd443b80b0883f 0xf4c21e442587ca) (w 0x11ac4d1835f0a62 0x15045de435f88da 0x1be41cb84a5039a 0xf4e050850f007a)))))) (q (q (q (q (q (w 0x154176803d0df1 0xf4c38384ab06be 0x15242a5854d08da 0xca425d82230bb6) (w 0x15621286fb09fa 0xf4e200892d0675 0x1bd4352808b07dd 0xd841ad88d2884b)) (q (w 0xc3c1ea8702884f 0x1144fa880f06b6 0x107c1a583450956 0xf562a485fb059e) (w 0xf542d7897905f9 0x1bec1de85fb0e0e 0x9fc37a43d5876e 0x88c04587070532))) (q (q (w 0x13f41948a81108a 0x157c1ea427f8df6 0xfb425185670ac6 0x9fc29085070f0e) (w 0x17ec206840f0d4a 0xf5638183d70a92 0x141c3c383ed0941 0x1282215c5fb0a42)) (q (w 0x9fa216c5fb1306 0x155c35283ed079a 0x10ac216878702a2 0xf5c2a485fb07aa) (w 0x15242d787f50e06 0x1cc41d3871c879b 0x96c11e8241047e 0xa460668290874f)))) (q (q (q (w 0xf5616a82d907e5 0xa4616a82db0521 0x172c1f6c52b02f5 0xa64153841c87e7) (w 0x10b60b082788857 0x1082224c2dd04f1 0xa7c2978535042e 0x1e8455982f103e6)) (q (w 0x9ea226c12d0f7e 0x2f6a229c2e505ae 0xb94489411b8236 0x454532842088ab) (w 0xff42d985b10246 0x180422285cd021e 0x54e0a9897088af 0xeba22fc1470089))) (q (q (w 0xfbc54083af88ba 0xef420f44638532 0x119e1a185790516 0x112137c08b04dd) (w 0x1d0a234c91d019a 0x281c052446d8bf6 0x9341ea404d809a 0xd061a084a288ef)) (q (w 0xdaa23cc2c706d9 0x9541d9447b858e 0x144012874288fb 0x2fc1e540258e86) (w 0x1c1c2da8241059e 0x1c1a05fc2991652 0xf2e3a18b290c2a 0x1ae4105838d0ef9))))) (q (q (q (q (w 0x2ca438388990172 0x1dd404b80bf0532 0x14401287310796 0x1eac38e40258e86) (w 0x14436f8743004a 0x1ebc38e40258e86 0x2ca438382d7017f 0x69a105c2e70366)) (q (w 0xb740228027077a 0x1cc40e5871d05be 0x1c35c80910416 0xb9c0d98b290e0e) (w 0x69c20e8108834f 0x1c1c01282e70366 0x1c35c80b91652 0x11b45948707004a))) (q (q (w 0x6cc0d3841c804b 0x1ae405c802505ce 0x2ca43838025000e 0x9659487070212) (w 0x88406681bf0519 0x87a0a1c14305ee 0x79a0d3c3710b86 0x17140d3822d0056)) (q (w 0x8c412a81bf0766 0x2ca438381090e86 0x1c05c86b8834f 0x9405c80628367) (w 0x1c1c0d380070d72 0x2fc38340259652 0xd6423340bf9652 0x1441638694834f)))) (q (q (q (w 0x8dc27781a683cf 0xca44d38a808417 0xc02110c08b1222 0xa3602882370bf6) (w 0x9459488150e0d 0x20c0c481a285bb 0x94416b845304f2 0x6cc3a141a385ca)) (q (w 0xb743ba8b290e0e 0x51c11a82f68367 0xb541288b4f08d2 0x6cc16687c30e62) (w 0x2fc594870705ca 0x2fc46881b284f3 0x2ca438382790dfa 0xd6c12f4025804a))) (q (q (w 0x1f7c1be88208367 0x127213cc187003a 0xd6c25142dd8fbe 0x2d40d1810885ef) (w 0x1c35c819f074e 0x1d4c05f8b290e0e 0xd641668038816b 0x2d40d1c7430073)) (q (w 0xd0c2c740b5817e 0x67c1f280b1066a 0x2ca438380070d72 0x27a05ac0b5017e) (w 0x20cc12482270512 0x10409f8787032e 0x68a04fc2cd06b2 0x26205ac0bf016a))))))))) (q (q (q (q (q (q (q (q (w 0x1d841d682230a32 0x4fe323834c8133 0x228c04c81a39596 0x256c5e584470872) (w 0x9400386b9033e 0x2fc05a8b290e0e 0x44458c40998ea6 0x24ac16085ff0db6)) (q (w 0x10e4120873104c2 0x256c5e5825b088e 0x2643a180410d72 0x2ca438380250ea6) (w 0x9f204cc0bf016a 0x66c3ad8253012a 0x2694058833509da 0x1d0c00386b9003a))) (q (q (w 0x26405f8b290e0e 0x2ca40848706812b 0xfc41880e2816b 0x17ec1e881cf041a) (w 0x2d412882c1046e 0x2fc04c80950082 0x6a4145841e812b 0xe4204cc32509d6)) (q (w 0x1c1a05ac2d505b2 0x2542208b2912a6 0xb6c0224025804a 0xa440224095841e) (w 0xb5423e40bf88ee 0x42616a83c281c7 0x1f7c1b883450e25 0x129c1ad804f06f2)))) (q (q (q (w 0x2e15283b70016 0x1bda0e7c7e70e6d 0x104c3e4420d81c6 0x10e02181b2841f) (w 0xd141ad84990731 0xe640fe83708367 0xc241a283e683fb 0x128438280d68493)) (q (w 0xdc4187844b017a 0xf3c20087270492 0xe3a05ec289052a 0xd141b889b3045a) (w 0x35c027805d03fa 0x35e44c83b70206 0x14cc1838aa7040d 0xb5c216829683fb))) (q (q (w 0x7a2103c2e505aa 0x1b5c05a89f508a2 0x7a616a831701ce 0x35a14bc447114d) (w 0x127204ec04f013a 0xedc04e87270e66 0x2ac4210409d881a 0xbb42e5829f0a5a)) (q (w 0x128a14fc5b5052e 0x27e4027831506a2 0x15e429d822d0696 0x1cdc28983b7030e) (w 0x3bc37c815715d6 0x93405f42d79036 0x9459482d6817f 0xb661a186f085af))))) (q (q (q (q (w 0x1cfa16bc2a505ad 0x13c47f849d080e 0x1f7c29d822d13f2 0x2bf439b83b7030e) (w 0x3bc16b8445004a 0x66c16242d7854a 0x16d414e87b0860f 0x2632120c7230482)) (q (w 0xa640c48361130a 0x940718240853b 0xd4616b86f907ae 0x1cda1bec1970891) (w 0x13e427f834303de 0xd420f7c2a509ee 0xd4601286f910ea 0xe3e1a8807b05ad))) (q (q (w 0xb54371829904e1 0x9ba138c3390e46 0x9c41228911053a 0xccc39f82e90116) (w 0x35c24e426f8672 0x10341db81870fbe 0x1c3c137873704e3 0x1aac15280bd08aa)) (q (w 0xd4416b802500f2 0x1d437c426f871e 0x942998b8f02d6 0x1d432b86f8853b) (w 0x150c376429d853a 0xe6c44780b3068a 0x144c1db80431042 0x23bc39b8413003a)))) (q (q (q (w 0x9bc012829d088a 0x66c4c640b381de 0xccc27f851d05d2 0xa761f280250e6e) (w 0x7f2059c2a50165 0x2541b641fd888a 0xa2418282d507ce 0xd0c021839a812b)) (q (w 0x2c1c38742d7876e 0xd4613780250dce 0x264a059c0b302be 0xd142b8438f8a66) (w 0xde41c8c7df13f2 0x4e41cd439986ee 0xe9e1a18899076e 0xe421d9c07b0df1))) (q (q (w 0x23b21c8c4510896 0x150a1e1c13906b6 0xd141a583430036 0xf0c447839b0dda) (w 0xa7428983b70732 0xd44059826f0e7e 0xe3c077401b81de 0x101c1cc849c853b)) (q (w 0xa7439b8513076e 0x9bc012801b0512 0xa76172837c8037 0x6a16fc2df136d) (w 0x22a41d3401b854a 0x14cc04b816b039e 0x94137801b0766 0x2c6c229401b854a)))))) (q (q (q (q (q (w 0x1bfc2da8723040e 0x73e07086f90496 0x7f439b817717b5 0x73c16f888f03de) (w 0x3bc07086f90496 0xd44059826f004a 0xe440e0401b8036 0xedc07282250a86)) (q (w 0x1cdc27b81ef0a06 0x55445d88951152 0x14cc00d835102d6 0x98a00dc26f004a) (w 0xd4400d86f90496 0xee42f8401b854a 0xf540ed8045004e 0xbd2059c0910522))) (q (q (w 0x17442e580290886 0x1eb2014cbcb112a 0x38638c8035806a 0x38428e80350e21) (w 0x14ac298818705b2 0x2f2c5868b770052 0x9c00c82ca806b 0x11200cc1cd0122)) (q (w 0x1bdc12a829107aa 0x6401a86f50396 0x8b4171403580ea 0xd427c82d90a76) (w 0x104c00540358fc2 0x14740a640e18122 0x67c014852b05b2 0x13e43ca82c48053)))) (q (q (q (w 0xbc07083330052 0x53416c402980ea 0x1114477892f030e 0xa607780350052) (w 0x2f2c5868b7705e5 0x14ac4c940358f5a 0x9c0d881eb0cb6 0x73435480bf0292)) (q (w 0xd435281810396 0xd600086a7061a 0x174432d852b030d 0x3bc01a844511de) (w 0x15bc58686ae81cb 0x254c21b84431796 0x11c20a4c0010d4a 0xedc08585790a92))) (q (q (w 0x147432d8bdb0a26 0x60412585a10e12 0x39417281cd0292 0xa940778029085e) (w 0xde40e58b728053 0x128404a871106ee 0xa24048801901c2 0x9241f2819f0812)) (q (w 0xedc16e86ec8033 0x3960a7876e81c3 0x64250843111dd 0x6614484090122) (w 0x23bc38881cb0e49 0x39404a8019088a 0xa2407781cd01c2 0xa941f2819f0812))))) (q (q (q (q (w 0x66012801b0052 0xd417681150d15 0x13e425584e10316 0x11c2a483430532) (w 0xb5404a83e706da 0x1a9c0e582a50d52 0x3bc0008289060a 0x111405b84a2806b)) (q (w 0x196c1de88ef0862 0xb7c14e8b1d008a 0xa940a481810496 0xa41448019006a) (w 0x6600d80ef004a 0x2c41cd83350685 0x52a014c3b70086 0x115c03a4035902a))) (q (q (w 0xd4014838f0e22 0x5341834029854a 0xe1410740358666 0xa7448c82a5006a) (w 0xe3c40a802f0496 0xa600d80250052 0x52a01ac2a505ad 0x24a43924043960e)) (q (w 0x384112825e8293 0xa9407280950292 0x10241448025071e 0xa600c80ef0052) (w 0x12401081b903a9 0x2a34317868b065a 0x198c33a80ed0c8a 0x2c345bb80bb06c6)))) (q (q (q (w 0x115c18683fd0d96 0x41c785330d4e 0xd0c085839a8093 0x11204ac2e50336) (w 0x6ec21884450786 0xedc04a83351236 0x124125829d054a 0x196c29986a5085e)) (q (w 0x640008815071e 0x6c014802501de 0xedc3ee849c8093 0xa242038533054a) (w 0xa41c7865b0092 0x6c07780250032 0x1e9414583708033 0x39c18b834309de))) (q (q (w 0x12605c80188053 0x148a04ac40f04f1 0x1c0c0b98b0d1562 0xa5c25582e107ba) (w 0x25437b86fb03d2 0x9400c87af0396 0x126152801b0092 0x12204acb070049)) (q (w 0x10e13280250086 0x92024c0790031 0x178c00c80bb818e 0x10e00d80490086) (w 0x6c02181cb096d 0x17a024c02510ea 0x4440df821f0896 0x11dc16d82ed008a))))))) (q (q (q (q (q (q (w 0x107421582d5049a 0x72c0e682a50d52 0x10c00c80490d4a 0x4543c140498036) (w 0x3a421c85b10246 0x174414b85cb021e 0x2540a5807b0a66 0x6400d82650092)) (q (w 0xd2c2bc4049804a 0xedc0e682a5016e 0x1ab4206800b0a26 0x149c43a84b70406) (w 0x16641c385428017 0x1ab4258840d078e 0xd0c0cd8503054a 0x2c2c06584f709fe))) (q (q (w 0x124353800b05ca 0x2e01280190086 0x10c0058b290d49 0x1ec0e5820c8017) (w 0x1f32024c0070087 0x188415280bd0026 0xa8c14d842b0e4a 0x47c47c88bd05e2)) (q (w 0x35a02fc0a10092 0xa94070809d0366 0x17c2068049039a 0x23c51340498142) (w 0x172c2d984c31596 0x1ec033405f8a66 0x6400d80070092 0x25608f810e811f)))) (q (q (q (w 0xe6c3ef835b0939 0xedc1528343078e 0x27427c8144813b 0x23a065c339081a) (w 0x2c00c8049012a 0x1e8410640498036 0x42442986f6811f 0x1c0c19482e9057e)) (q (w 0x1bec30d82e107ba 0x14b4152818705b2 0x1ec37a808f0a56 0x1c012801907ae) (w 0x23e00d80490016 0x13e430d840d0139 0x9400c83d700be 0x23c00d800b000e))) (q (q (w 0x216202fc01900f6 0x1bdc2c98159101e 0xba4051810906d6 0x1c0c17286fb0666) (w 0x7cc15280bd04e2 0x1bd447c82f10532 0x23e08f80070142 0x4c02b8a9305b1)) (q (w 0x13fc3d0829f0a56 0x7cc38c87110e1a 0x27608f82f111f2 0x47c04e8bad0839) (w 0x2f413880a108aa 0x23e050808f054a 0xa41f5806f0e9d 0x16b42bf80f901ea))))) (q (q (q (q (w 0x85c47c85cb04ae 0xbc43d08213042a 0xa94299811f0666 0xa9405e83d70196) (w 0x9400d8049011e 0x17c00580a10032 0x6616a84788017 0xa2414a89c10941)) (q (w 0x14417e401b8802 0xb3c1ac81528053 0x70c00540498016 0xc1420a400b8092) (w 0x89c20c83f68093 0x1304130405f86b2 0x1ce4002408f913a 0x132c263843f095a))) (q (q (w 0x2a3a04ec98f11b2 0x263c24b894306ea 0x35e18b840a8197 0x1cda072cb630df1) (w 0x10ec07286eb11de 0x326064872281cf 0x1aac07380b901dd 0x3bc03c86f910ea)) (q (w 0x1b9a073c6ab01ce 0x3a6077881b002e 0x3b624b852b14c5 0x38a074c0e90015) (w 0x231a07ac6f915fe 0x210c12c410b8b8e 0x3d40644145847e 0xcfc15c40f58df2)))) (q (q (q (w 0x32a0a4c22f0752 0x14ac0a4809d0006 0x1c8c34f817b0156 0x24d454b8b351286) (w 0xf5c03d84410242 0xd0c3c9409d9036 0x13dc27c83170197 0x39c07480f5013a)) (q (w 0x1a9a04ec00b004a 0x3ba073c6a90396 0x2acc07d40e98d0a 0x10ec0938901092e) (w 0x7ac01380be81eb 0x2e5c07a80750d52 0x14c40c081cd1376 0x18c074852b0a5a))) (q (q (w 0x1e8425b40bf81de 0x7cc07c862081eb 0x24043d987d9168e 0x2e407dc441024e) (w 0x119407186a88243 0x1ec352414981f6 0x3ec0908149029f 0x48606885e481f7)) (q (w 0x110453888250c41 0x49c17887b303e6 0x54e03c85e28293 0x55605c88750292) (w 0x53e1eb8121029d 0x52443a85270d4d 0x2fc07d8155029e 0x52636b89f481f7)))))) (q (q (q (q (q (w 0xd0c0e680ed1139 0x13dc05c81270882 0x1ec425b40ed89f2 0x3d607680f50982) (w 0x39e31a869f01cd 0x39c352808f01e9 0x2fc07d84f901da 0x23e04e800b004a)) (q (w 0x1c000804301dd 0xb9427780ca8087 0x2824577812e817f 0x1bdc50b8b0d1566) (w 0x2fc25584f901c6 0x15b403d80430dea 0x2c0968007004a 0x274047800101de))) (q (q (w 0x4e00984208087 0x52a047c0830f3d 0x14cc074409d805e 0x9457c86f900f6) (w 0x272065c0430016 0x10c065807515f2 0x2c1c03340e3804a 0x1a9445d86ac81cf)) (q (w 0x1bec03780be81db 0x3b4003812d0296 0x1c37a406f81ce 0x10fc09840ed8d4e) (w 0x17440b685b30b62 0x12ac27c80210b96 0x1bc19c80ed017e 0x14cc03183d701ce)))) (q (q (q (w 0x8403d80e88043 0x9406580e30a66 0x2272010c0430016 0x84021806f8a66) (w 0x1c42010c00b004a 0x40c22f40438f5e 0xb1c05a82fd06da 0x11a205ac32505aa)) (q (w 0x16440a3828f038a 0xb1c16a80b505fa 0xb3a05ac237064a 0x32e17c8301028e) (w 0x1f3c167813705f5 0xc9403780cb046a 0x1be01280210016 0x262020c0410e2d))) (q (q (w 0x11ea04cc343046e 0x1e8437b40e385aa 0x3a609b845e81cf 0x20c04581c70e05) (w 0x3ee118822a81eb 0x32e19282310195 0x782081c06f0042 0xc04167805d00c2)) (q (w 0xc940c082310dc2 0x1f0c25b405d8042 0x4be1a5857280c3 0x4c60818aff0015) (w 0x24d437b82c705f1 0x8c400581030262 0x2e010832500de 0x2a010c07507d1))))) (q (q (q (q (w 0x228c005c06f00ba 0x3a2037c53300bb 0x1bc0124103827a 0x4c6589800a80df) (w 0x1cfa09ec45b1289 0x1be20a3c8c3071a 0x9c369414f813a 0x82410041558586)) (q (w 0x5ae4ee800a82b3 0x5120b6c95b0015 0x60c0128513003a 0x5540a141738016) (w 0x1d342328b130e56 0x1bc118802502e6 0x820a1c00b01de 0x1040a187011266))) (q (q (w 0x3bc00585af0142 0x1234012404182d6 0xec430f41438016 0x21a20aac5fb08a2) (w 0x1ebc468802510ea 0x181c0a4417385ce 0x10041c681550dee 0x526277806f0016)) (q (w 0xa6402580370ad1 0xccc46181410dee 0x2c27781490e06 0x12e2fd806f039a) (w 0x2e0c2c8858b051d 0x1bdc10282c3006e 0x17ec0378401071a 0x175455d40378016)))) (q (q (q (w 0xca413f814987de 0xb8401b87030116 0x1bd400586fb0096 0x1a94468806f0ac2) (w 0xde03781730ac2 0x10341e8897701c1 0x73400585af006e 0x11ba01bc5fb00de)) (q (w 0xa1c2ed80c3018a 0xda025c58901e6 0xfc437c4037807a 0x1c1a382408187) (w 0x3160058629004a 0xbc433680571851 0x13e417682971562 0x84202bc00b004a))) (q (q (w 0x2c341af40e1837a 0x1be40948b2d1402 0x16bc20286f70186 0x9427c84ab0016) (w 0xf5c03780c50c6a 0x15a079c00b0c52 0xb4c0704057823e 0x1bdc15086f881c3)) (q (w 0x2c0c081648253 0x314094415580de 0x2ac400941298016 0x4e08f82970152) (w 0x1afc1b8802b0da5 0x1be437d82ab0026 0x2c314806f004a 0x21d402640138532)))))))) (q (q (q (q (q (q (w 0x5540948013000e 0x175c4a284590a96 0x2dec041845d08ea 0xf5c20085ab0ffe) (w 0x2c31482e10b5e 0x15c07b4013804a 0x1bec194880f0a96 0x2c25585af0df2)) (q (w 0xaea015c02509f2 0xe7c1f783c90112 0x24a026c329128a 0xd7c1a6830b102e) (w 0x20f4298804d08d6 0xca42a6854b057e 0x1cdc43a880f16ce 0x1a04202802b000e))) (q (q (w 0x13e400980f30506 0x941eb806f0956 0x99400586290b5e 0x13634f86f68027) (w 0x1bc37c8057922a 0x1a7c06240898016 0x1c241eb80890127 0x1bc0e6801300de)) (q (w 0x72c37c4013806e 0x22606286f70dea 0x31638781470e45 0x314079c0d911f1) (w 0x1be4246870e818b 0x203c045814881ef 0x1cdc39f870f0652 0x3b415381408253)))) (q (q (q (w 0x2c3148405111a 0x920a0c4ef0666 0x5207bc00b01ee 0x20a419087f91382) (w 0xa9c22e88f907a6 0x3dc076898314b6 0xb841e784010b5e 0x31207bc00b0c52)) (q (w 0x1bc07b807b07e6 0x3de00586290b5e 0x3dc1eb869f0111 0x312044c06f039a) (w 0x2240a3c07b0d3e 0x18a403781cd01ee 0xac20240898016 0x3141f688a28057))) (q (q (w 0x4a4003802b00f6 0x941eb806f0956 0x502015c00b0c52 0x4c044802b028e) (w 0xdc314806f039a 0x11d44d940138016 0xae2068ad9069e 0x127c05b819701c1)) (q (w 0x88c2ed854908ba 0x22600585af00de 0x138c0c481750325 0xa6435f802b064e) (w 0x1c8c128802b8112 0x1be443a80970066 0xedc005806f039a 0x12ac2d58513081a))))) (q (q (q (q (w 0x226012833109f2 0x1bdc06181a51401 0x198c2a484168187 0xa5c295834d0aea) (w 0x944518ab1161a 0x260c061802b0016 0x7340448007049e 0xce4005862900de)) (q (w 0xf94289840d076e 0xcc427c84ab0b56 0x60408d402b804a 0x103403783cf0056) (w 0x11ac18981f88057 0x152411184e10bae 0x14ac29685310aea 0xcd41a78303098a))) (q (q (w 0x16bc01284ab09f2 0x24c37c40898016 0xf5c39f80890e12 0x10341db806f039a) (w 0x4c01582650a26 0x22402b4093806e 0x24c00386350e06 0x1bc0e682650056)) (q (w 0xedc00580370c52 0xae0098513081a 0x12a02bc1430e1d 0x12e2d782b1048a) (w 0x14ac3ef8c0b0989 0x1ec025872302f6 0xf5c38780570df2 0xf94206806f039a)))) (q (q (q (w 0x9419884f90956 0xdec3a0404b8016 0x172426280090836 0x15242a585750a56) (w 0x3b452d82a70446 0x9427c84ab0b5e 0xfcc06c40098016 0x26004807b11f2)) (q (w 0x16bc1eb83310096 0x2c314806f039a 0x12e28983b70672 0xcd41aa800d014d) (w 0x1cfc387808b081a 0x1c3c46187230d3e 0x226037800b0e7e 0x16bc1eb806f0011))) (q (q (w 0xa9c34440098016 0x24e314840501da 0x24c34f80f300f5 0xac02580890012) (w 0x4c19c83b70a26 0xdc03781cd0c52 0x175431840098016 0x21d4487880f03f6)) (q (w 0x2c012814d06ca 0x9f2009c19f0142 0xa4c0cd8253015e 0x57c2f1801309da) (w 0x73401283330146 0x1bc03c8265006e 0x4e004819f07ca 0x4c289801d1059)))))) (q (q (q (q (q (w 0x4e004806f039a 0x2c012848d0df1 0x4c387800900f2 0x2b4414402b806e) (w 0x1bd201bc3cf081e 0x11744a282a7018e 0x2c0128983006e 0x2c1c185e2806f)) (q (w 0x1c0c15380548097 0x2c2d780bb0bc6 0x15405d804a80ab 0x240158079006e) (w 0x237c0d640138026 0x12ac27c881302ce 0x208419383030de6 0x4c289801d0162))) (q (q (w 0x940e68009081e 0x1fdc15f400980de 0x1534111401392b6 0x294c077402b8566) (w 0x12e2c58280806f 0x1c0202aca530015 0x240128b2910ea 0x226146805580aa)) (q (w 0x24e37c814507c5 0x65c34e82d30095 0x34041809304a2 0x1c8c28980ab014a) (w 0x18a457580330e6e 0x7640888091016e 0x15403780251036 0x240c180890df2)))) (q (q (q (w 0xb0a025c00b1652 0xcc3804055840a 0x12c04480ee8123 0x12e0b580098012) (w 0x10605c80410011 0x8402080610d49 0x1c5a010c06f0096 0x12c24a804b0286)) (q (w 0x250c29881048083 0x2c00485af107a 0x50c4344061804a 0xadc136408985ce) (w 0x1614042853d031e 0x2c01284c90ce2 0x2aa042c06f02e2 0x940438609001e))) (q (q (w 0x88a007c00b0012 0x2c00782b7086a 0x132400180aa801f 0x94042800f0b0a) (w 0x3e1c986410c72 0x3c00288bf0021 0x123c32e8663065e 0x1742968a57069a)) (q (w 0x9426e85af0096 0x5b4219843f0016 0x123c09e400f8012 0x216004800b0256) (w 0x1bea049c2750149 0x123c03d80a501ea 0x13fc02e852d14ae 0x5b4219843f001e))))) (q (q (q (q (w 0x2c00480250b5e 0x2a2007c0210112 0x1406988130006 0x2426e804b0656) (w 0x2c6401284f90016 0x24c2c482470c0a 0xe5432e8663010a 0x2c2d7804b069a)) (q (w 0x10fc21980250956 0x2c3401240038012 0x14001816c800b 0x10406d8021001e) (w 0x13b42778238801f 0x40c36d40418016 0x236c5cd40858582 0x4ac16486db026e))) (q (q (w 0x240378421008e 0x10cc21f80898042 0x1bdc002802b13f6 0x2403780a1010a) (w 0x1b6a049c00b0042 0x25d424982990222 0x24037800b08c2 0x20f429880890147)) (q (w 0x27ec01580050126 0x28402080850dee 0x16bc0108009004a 0x3c03788550016) (w 0x8428d800e800b 0x42c068834c8057 0x10cc02580250a5a 0x172c020c009087e)))) (q (q (w 0x9400584f90b5e 0x12ac5b384108113 0x3404d81248127 0x1cc19380a707fe) (w 0x18440b8589035e 0xf3c2d5845d0126 0x1cb432086630552 0x2ab421e834d072a)) (q (w 0xcc05080850146 0x1bc25584f90462 0x2242e485311286 0x2401085af04ca) (w 0x1401580250016 0x5801e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,8412192735803147214873),(2,125358621335580),(3,4362510361),(4,1867872),(5,1867902),(7,125357279068188),(8,172883715272957970601425144729415633281040),(9,172881056776389199139262751546009553600537),(10,990879889287643164),(11,53196315114235139595796505),(12,9445840973306367795326),(13,77379369991119729471766624),(16,15301050392),(17,116558434132033),(18,1867876),(19,79724055724060),(20,9445602264932789518364),(22,1153051262348558529),(23,824257698123489332),(24,16577765420),(26,905307646197547104),(27,116561118486557),(28,106115154034784),(29,38387305941917050518102032),(30,12953264224),(32,1026880645404270645),(33,109963377180725),(34,11678236816),(36,9445858983856384753760),(37,1867861),(38,810704011912445996),(39,122610244370528),(40,106113677393948),(41,53332354179117),(42,7932969251439100551264),(43,1026926280371077173),(44,127558718251184),(46,1867884),(47,9224241332198910705760),(49,116560312934465),(50,8560230614686961631329),(51,864790088193048621),(52,9445859000902036996222),(53,1153052362330144913),(54,941360630995689542),(55,1867821),(56,572003885880107053),(58,12147957788),(59,1044961019443929224),(61,14295670812),(62,12080840733),(64,1044961022799683789),(66,7121285486197720055836),(67,572010482681241625),(70,7896026217644439642164),(71,855784546460549143),(72,7822230205011543621691),(74,3542067626367602892825),(75,121510329843740),(76,110513871634534),(78,7084360456354396536877),(79,869295344202006624),(88,110514207400032),(89,497708419642519864682628874268),(90,106115422470172),(91,95668316930076),(92,14295441436),(94,633890287736096737166556397597),(95,12281954406),(96,27807581513141479828332560),(100,7084387449367006019637),(101,106111328157724),(102,102815008776220),(103,120409073868828),(106,116561655931021),(107,1153058956312035430),(109,106115086336028),(110,15772459189),(111,1031434278112796774),(113,9445840982102460817534),(114,864790091011891264),(115,102266661863476),(116,106114550341660),(117,1031441426145869868),(119,14228652116),(120,125908377215072),(125,1153027617746944028),(126,130857253134438),(128,348486034023162925492795563587565005570073),(130,314473646127131479387121270788),(131,69825498456109),(132,1153052359041409150),(133,4021845124963602341941),(134,16845996158),(135,3542067626367602917405),(139,14228119617),(140,74357498213433237096063031),(144,3837377684225902837813),(151,9445795942806511280254),(152,15301615645),(153,1126018118638280806),(154,2150190462048136690001355865268240),(156,88521357131804),(157,128105185050676),(159,3911115109377887281170),(165,864791196093284397),(167,864790094769717293),(168,106113677860960),(169,959350837631959092),(171,995412078767800384),(172,1076488965278654567),(173,1032294),(174,954868686198931501),(175,959372286028357696),(177,20937491124075077708564778857842417734),(183,954862083559292957),(186,1351724),(190,129207985635372),(191,1044961021927170229),(198,7248511029),(200,15905497117),(202,1368166),(204,11745419366),(205,12282290278),(206,963886881375977558),(208,954873085051469896),(209,405365751462338578),(211,8560158541694794252384),(212,9445804932963335544934),(218,1153051260939149414),(219,130857454600294),(222,102816082649132),(223,12550758444),(228,463043981889210116470131384372),(229,4362559543),(230,1450028),(232,124257364730020),(233,15638241382),(235,83571407069208),(236,6493974536619681030188),(237,11879563308),(238,130304007315500),(239,31435871780650792723300356),(241,1062946280492531756),(242,8707655929794820931628),(243,869297540876206108),(245,1062946280089681964),(246,69826371133527),(248,125907840344228),(250,1044945077666242735),(251,140752857989164),(255,77379370009135229238321248),(256,1076488965479981159),(261,106111328632928),(268,9445777926760680521824),(269,9445795942807652130918),(270,129755862540384),(272,60814736653244685496054321486259175449),(273,8523726910),(275,9445858987704877244542),(276,116562259910752),(278,15906480172),(280,12953460780),(281,9445804950009323208909),(292,1153050711652548704),(295,12013019161),(307,64987142371189699713089587),(308,12953264254),(313,1017931176953176166),(315,125907504652390),(319,33234614845373203191244281526606004249),(322,9224444015624162623584),(324,122609975935072),(325,1153052362061488304),(326,12952797212),(338,17248010336),(343,32439284260889),(346,36876074884939264656195628),(350,38083524784860919274651664),(351,2150192938532899581043749792825372),(355,106115691405438),(358,106115691372670),(359,106115691053182),(360,591806069499017777152989012071),(362,16845856894),(368,13423403111),(370,16577388670),(375,436899745752399889),(379,77379369959565393478533216),(386,16577650814),(388,16846250110),(389,3837251568588969656337),(391,16846119038),(392,4538362960727824130103),(394,77379443796107671557111836),(395,16576921702),(401,141304090452094),(402,17248559230),(407,179227241136199),(409,14362935495),(411,15369789542),(413,9076798001594171441248),(416,633897541549340921010334974048),(417,16040050790),(418,16040943742),(421,16040452222),(422,217710416576588),(425,131403384602726),(427,122610245099646),(428,141300197212256),(429,122606217838688),(430,215507366297616),(432,1153052361390276734),(437,9445859000902036734078),(438,9445859000900962992254),(440,15705260236),(441,141300130111585),(443,121510732496924),(452,110513872101478),(453,64684910866706863630016537),(458,216061149134924),(459,29016618026729151119212568),(462,552179290609664534924084453440),(464,1053954471447281760),(469,5192841618348624176098336503431264),(470,4021867644610805334060),(471,1153025966668111967),(473,959372278041575452),(474,9076870068534930620518),(475,14027399264),(477,14430052454),(478,14026940512),(479,941364485729419361),(482,102266795630643),(486,4848025797992390409435819585306676),(492,67626139820100),(494,968391031161602144),(496,121509726716101),(497,954868686333870134),(499,9445858996502446194784),(506,810731501515186228),(508,9224480028478732746854),(509,74356907868128918665347224),(510,35737819275309),(512,119311441764448),(513,42540367076656659825509152104693678176),(514,963875885453852697),(526,104466155028524),(527,918840436520370278),(528,3911115109377417396240),(529,9445804950007376642145),(530,55012766304930989133578292),(531,9445804928566228402272),(532,125906229125222),(550,436884901942632473),(551,1941563),(554,963870937719177342),(561,633863385114819247494014689302),(564,75564985011397773837336604),(569,105785658232683075817701406),(570,122610245099616),(579,572010482949873692),(584,1044961020786016300),(592,9445732885817342558304),(593,9445732885816805687392),(594,15369535532),(601,9076856556085707235506),(604,1859686),(615,9445804952206466089004),(617,1062975419294990380),(622,69825498636343),(628,71335183583371458252169318),(630,16577388646),(631,1908838),(632,16577650790),(642,125907235553324),(652,490951190168395849),(672,15906676780),(674,8560320691627646812204),(684,1031442525658071142),(685,1031441426146566246),(687,15839567974),(694,53330676260889),(724,129757741351014),(752,1765464384605634593),(761,69826371133531),(765,17248559200),(772,4685927911613991731216),(778,869282694717415468),(784,220701673461628944),(787,8191322759758202986592),(788,105563317854232),(794,12282404908),(799,1053962173263855724),(808,116560447045685),(817,3252551),(822,38387305887873854989656080),(835,12886253632),(836,70122383470058209267867673),(839,15369044012),(842,106115624075360),(847,12550193196),(861,15368765484),(886,1153051260469248096),(887,125908377215020),(888,1153052362329079852),(894,69825498357805),(900,100617461481516),(906,999917329072070758),(911,1153052361859317804),(919,56079455576119),(936,869294787197820956),(940,8560320698775345209508),(955,1108016365586137190),(959,125906363416678),(963,106114550341728),(964,125907370434662),(974,436883800618950685),(976,884795),(978,1108014716520284262),(982,3691421732),(983,450613),(985,53330676531229),(986,1153051262348198033),(991,53330676531225),(993,483381),(999,12953460894),(1002,1071982619825324134),(1007,1941725),(1019,35737349365785),(1025,9076761955202617360536),(1030,1071986469257093216),(1031,495452590436966473),(1034,5704687661),(1045,1482930),(1046,15570698376),(1047,9076653868811560362128),(1050,1076416942367760457),(1058,60480052568134),(1064,794709),(1065,753723),(1073,69826370871351),(1088,140750441865376),(1094,105565331554368),(1095,1450142),(1105,1040492),(1109,131403519107230),(1110,7248453661),(1112,15905595421),(1113,9224389968582357172326),(1114,69825834000446),(1119,3837359656632313913361),(1125,32040076422541273759055902),(1128,12953509984),(1140,941358437811839072),(1141,26940182568977),(1142,633892403614634591978979000416),(1147,50583374045252),(1148,35738288889881),(1151,6174728277),(1160,391847256133091353),(1162,69825834000443),(1175,1941596),(1177,8188076061),(1178,6510043165),(1180,38083487868852574695399440),(1184,105014568083506),(1192,77379443674465396205240374),(1193,753717),(1195,140750441922720),(1197,1040476),(1199,47834460635158),(1200,6174711876),(1204,15772459172),(1205,105565330604085),(1209,436889297707253777),(1210,69825498669118),(1217,1810559),(1219,5704687645),(1220,105565599039541),(1232,15369674953),(1233,38387305910397901178519568),(1245,6510256187),(1253,67077457846357),(1262,8523620437),(1266,8560320698774942449828),(1274,1053962173263806516),(1291,53330676416537),(1303,40134322102289),(1311,15369461941),(1321,8523522077),(1323,38387896255756103330775116),(1334,38387305919409498479984711),(1335,69825498456095),(1344,4058752127208035762198),(1345,4058752127208505663558),(1347,811061),(1355,53332622417945),(1368,745501),(1369,794715),(1372,3800421139085892444185),(1373,391851654649405465),(1375,3800421132487614578713),(1379,1941631),(1381,876589),(1405,5704810525),(1407,6509994013),(1412,129757943210165),(1417,8523620381),(1426,114905475432540),(1428,181),(1430,572024229798092847),(1434,53331682893849),(1438,8523726942),(1448,1044945075854147736),(1455,1112518865903722660),(1459,3837377684774920298501),(1467,745557),(1497,106114550341785),(1509,434195),(1528,3837386685926861209608),(1535,9261296970277639069883),(1539,51133398310982),(1554,1351733),(1555,391847256401567769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xae38187150df5 0x1cac048806f0c69 0x1bc0058025010a 0x1400780210142) (w 0x1ec01540058096 0x15240f68b3d08ba 0x3bc004806f0de2 0x3e005804b000a)) (q (w 0x1c02b40218a56 0x44336870e8057 0xd34331832f117e 0x88c0f685d70be6) (w 0x2403786f10a92 0x9427f800b0b5e 0x14b4298802b0042 0x462958005004a))) (q (q (w 0x152437c88630de9 0xdcc03786f100ea 0x86002800b0012 0x1eb438883bb0e31) (w 0x1bc378854903da 0x1304005800906e6 0xce012852b09fe 0xcc02bc04112b5)) (q (w 0x14ac00886290042 0x14005800906e6 0xecc077401180ba 0x1882010c0050096) (w 0xc04382eb05de 0x2cb403d86f5054e 0x3bc037802b0042 0x2c2d780090096)))) (q (q (q (w 0x94002852d0022 0xe542f082ec8007 0x1bd41538975165a 0x16bc004802100ea) (w 0x94298852d0022 0x2c00280030c52 0x21145368b3c8007 0x1bc39b84cf0a92)) (q (w 0x14b4295800b0012 0xa015c0250a62 0x4427c800b00ae 0x25ca001c05d004a) (w 0x17cc33681c90106 0x1bc400785490446 0x14ac1b9806f0dee 0x1448a85310a5a))) (q (q (w 0x8400581d7004a 0xc03787090012 0x99402580ef02a6 0x3e01080050006) (w 0x285c53788eb0c11 0x94004800b025a 0x2c2d781d7165a 0x3bc0a9800f0042)) (q (w 0x1400182650096 0x1a7c064400f8042 0x14004806f004a 0x59c0df81e28023) (w 0x2c082824304ba 0x2d9c037852b0012 0xdcc064802b0082 0x14c4296800b0b5e))))) (q (q (q (q (w 0x12ac0378009039a 0x3c002801109f2 0x8f44174011804a 0xa6401d8259008e) (w 0x14c4296800b116a 0x9426084ed004a 0x256c08581208043 0x94004804b0016)) (q (w 0xac27c80208057 0x3c00880070c52 0x14001800b004a 0x4c4004400380ba) (w 0x1625e80038006 0x27d2004c6bb0005 0x954259859f0b8a 0x13c4005c003147e))) (q (q (w 0x1ec38186f7079e 0x74c04084dd090e 0x3e1468003066e 0x14ac29c83570c7d) (w 0x1ac0d480690666 0x38c08683b50476 0xc5c1a18325083e 0x74c04080db001e)) (q (w 0x2032007c003066e 0x12842008185079a 0x16a410d845d0f0e 0x228c565852b14ae) (w 0x173421884470872 0x2042d78b130bf6 0xc004833703a6 0x15e41d18b348023)))) (q (q (q (w 0xc9420f823b034e 0x20400780110686 0x3e001833703a6 0xcdc2008bff1165) (w 0x79c37b40118006 0x72c0a5804c8043 0xa012c6f90dea 0xae00780250852)) (q (w 0xcdc0e983430769 0xe82019c003062e 0xcdc0e980810f4a 0x16a201dc003062e) (w 0xc2208185125e 0x6c19181b68083 0xccc18e83e10266 0x74c0c2803309aa))) (q (q (w 0x104001855b066e 0x3c012802b00f6 0xc3c18489f4801f 0xf458980b88037) (w 0x3c352802504d2 0x6140ca8b50801f 0xc2ad800303a6 0x9da007c00f00f2)) (q (w 0x3c012c0030712 0x4407882728057 0x245408386f71306 0x1be4352824f066e) (w 0xbc05f80030012 0x46007802b0df2 0xa015c7b50005 0xc6c001402f8a22)))))) (q (q (q (q (q (w 0x10618c80028067 0xa023c1850005 0x1504001404b8a1e 0x15e25a8002809b) (w 0xa02ec4d90005 0xc74001406189a2 0x1ae29f800280d3 0xa037c1790005)) (q (w 0x14e4001407389aa 0x216347800280eb 0xeb2043c4910005 0x2d7c0014089800a) (w 0x24e0be80028123 0xa04dc9e50005 0x1bbc00140a19612 0x2a625280028147))) (q (q (w 0xad2055c1f70005 0x16a400140ad800a 0x16602c8002815f 0xa05cc5590005) (w 0x1e2400140bb8abe 0x30e3bb8002817f 0xa062c7d50005 0x1409d40c78efe)) (q (w 0x32606e8002800b 0xa068c7590005 0x1c7c00140d381fa 0x36e119800281b3) (w 0xa06ec9a10005 0x141400140e184ee 0x3ce2a2800281db 0xa018c0310005)))) (q (q (q (w 0x1dc00140f589a6 0x3ae075800280ef 0xa07bc2190005 0xb400140fd92d2) (w 0x40e0bf8002805b 0xa06fc0df0005 0x20400140f181e2 0xe0f880028103)) (q (w 0x4407084ef0205 0x14ac057400f801e 0x33c00a40119146 0x3c6128010819f) (w 0x14e55980528023 0xcca007c00f0012 0xa9401d83a10492 0x13bc07884b90102))) (q (q (w 0xfe2007c011001e 0x30a008c2d5058e 0x5d4057403b8332 0x21c06a81ea815f) (w 0x2ee56380ba810f 0x2ba061c0530e01 0x16bc40a89cb0a56 0x3c07780630df2)) (q (w 0x15cc227872a815f 0xd0c192823701c6 0x2ec2778317001e 0x261c074861481c7) (w 0x26ec00886f68207 0x250406b4011862e 0x8dc145810d018a 0x8fc2778343064a))))) (q (q (q (q (w 0xc0c07640c58022 0x35e381843b11ee 0xee18b83530075 0x35e01d810301ad) (w 0x31406b88150021 0x40a008c0bb01c6 0x4438b86f5102a 0x4600780bb0076)) (q (w 0x4201dc04100b9 0xf644e540119652 0x184181852b0876 0x18c446404180e6) (w 0x10205dc011001e 0x11c00780ef0972 0x4605d801109de 0x2ee0088ac70439))) (q (q (w 0x2c40e684e90359 0x5d4026801d076e 0x1be40a5800103ae 0x2c600780ef09de) (w 0x3c08b815d0d3d 0x2ec05881171312 0x264058c00f0022 0x1bdc12a80b28133)) (q (w 0x1bd400086a50e5e 0x3c07786f90296 0x43d783e28003 0x96a000c035001e) (w 0x2640004035878a 0x6d2000c0110162 0x14ac2fd869511d2 0x26600880511146)))) (q (q (q (w 0x1a2408c84f10e05 0x1bd435286f70562 0x26427780350972 0x3d201ac011007a) (w 0x33400a80d503ba 0x5600781d903b6 0x240a5811712d5 0x1be2004c00f006a)) (q (w 0xa9406c403587ea 0xa9420140998686 0x2c618b84b90686 0xd0c15280db0219) (w 0x400480b10972 0x1c02000c01109de 0x26000800f14a6 0x262058c0110415))) (q (q (w 0x2400880b10296 0x4602680868013 0x1ebc00789870e2d 0x659480090002) (w 0x260008025015d 0x23a012c0250001 0x1014111895f0532 0x2fc05c8549064e)) (q (w 0x1c8c128819b01a6 0x1be407786290f86 0x21e000800f0046 0x5d409c88ab0355) (w 0x66c06984ef002a 0x20543e18723010e 0x9407786f902ae 0x2400780230002))))))) (q (q (q (q (q (q (w 0x2401280368013 0x31a004c15b001e 0x24007c0df003a 0x2e440140098002) (w 0x92c276819b01c2 0x400780090002 0xbc116803a8003 0x37403f400982ea)) (q (w 0x166c020400f9652 0x11200ac0471056 0x20b2012c7cf025e 0x3c017801d046e) (w 0xde3a8825a801f 0x68a01dc52b00b9 0x27c02f40419796 0x58400f81ac808b))) (q (q (w 0x5d40f581e3004e 0x7e11b800f009a 0x33c234805b1059 0x344074858b07c2) (w 0x744040800b00e6 0xf3c02b806f04aa 0x121c37b8237011a 0x2c4c37a800f000a)) (q (w 0x6aa005cb13006e 0x1340ba81e302c2 0x5d40258010804f 0x30c008c00f0462) (w 0x8dc02c400b8016 0x2e4ee800b0096 0x32a008c3d70021 0x117400c40598016)))) (q (q (q (w 0xc9449a8a970dee 0x3cc1df405b8d4a 0x12c0ba80ab0056 0x5bc192804d001e) (w 0x4600880590016 0x1084156818b04d5 0xe8c11084730256 0xe5401686830d22)) (q (w 0x2acc565852b0a6a 0x1bdc0738245055e 0x1bec27e86a5016a 0x1bd40008325001e) (w 0x4601b80110016 0x1c0c2c083111221 0x1bd402d83051266 0x400786fb0d4a))) (q (q (w 0x46005801115fe 0x8dc17f81f501d1 0xb34192800f0096 0x2c92015c0110016) (w 0x14ac113802d08ba 0x110449985d10b5a 0x2c008802b064a 0x108c1a282d08023)) (q (w 0x3c025823705fe 0x2eca015c001064a 0x8dc01584230696 0x2c192800f0096) (w 0x3ec00f400b8022 0x1c02008c5fb0096 0x175c22e833b15f6 0xc0c2a480110b5e))))) (q (q (q (q (w 0x1340548031101a 0x4025800f05c2 0x15c03780d08023 0x25c250801f88ea) (w 0x154014402b8802 0xa62fd80710dee 0x8dc01488810de9 0x17ec028802b0e02)) (q (w 0xa401e807c8053 0x2c381804b0022 0x96c1de82668023 0x17ec00780ab0f5e) (w 0xd2400680848053 0x2a405583030746 0x14627e802b8bf6 0xa6000800b0052))) (q (q (w 0x3c01480510e9d 0x4600080110016 0x176420d80f91195 0x14ac2b985490bae) (w 0x17344518acb06fe 0x8dc02585fb0b5e 0x28ba008c0110016 0x2a1c4074029823a)) (q (w 0x9fa028c0010e22 0xca455d84250baa 0x3c37d86a50dea 0x1ebc02840558002) (w 0x228c29585730a92 0x23442fd800f00aa 0x44005804b046e 0xaa008c00b007a)))) (q (q (q (w 0xef418a402b8016 0x12412482cf13ea 0xf600d83590512 0x2a0414c8549084d) (w 0x1c0c194808b184e 0x13f41ac8021007a 0x11437a800f0df6 0x302010c0010036)) (q (w 0x111401486f7048a 0x12438080190532 0xb841ee8289060a 0x400786fb06b2) (w 0x2a0414c83ae8033 0xca40458abb084a 0xac01080190e06 0x3dc00d80450dea))) (q (q (w 0x1a9427e804b046e 0x441ac800f0df6 0x18200cc0010016 0x941ad836d0b26) (w 0xc40ba83bd059e 0x1341ac804b0156 0xd0200dc00b0022 0xef401685790fbe)) (q (w 0x3c0214021859e 0x8dc1ac8020804b 0x16140b481de8043 0x2f2c194825b04c2) (w 0x427e87af0e32 0xac1ee86508057 0xb840128037130e 0x4400d8019001e)))))) (q (q (q (q (q (w 0x2c01c80010016 0x20d4084400f8022 0x844ab40198b0a 0x440a883590096) (w 0x2005c00b001e 0x2ca4005400f9506 0x62c07c82bc8017 0x2afc55d83ef0616)) (q (w 0x22c23140118116 0x427e8329184e 0x7341c080648037 0x12c05180ab0152) (w 0x2c37e814a8043 0x1bec0038736804b 0x94010402b8016 0xfea010c00b06e6))) (q (q (w 0x100407882e10062 0x25aa012c001079e 0x94016c14b000e 0x9600586290042) (w 0x214181800d17e1 0x101401680010152 0x3c401584fd004a 0x400586290042)) (q (w 0x5e0e68016801b 0x12c010c1cd004d 0x3bc01a8815004b 0x36005800d004f) (w 0x15cc1df803f0401 0x734051806901fa 0x13405580a902ea 0x1be2016c0010096)))) (q (q (q (w 0x41c018c00b00a6 0xb60058373005a 0x11d4343805701a1 0x2c07882e10c4e) (w 0x301c02040378002 0x14d401b84050652 0x12c37c88a312b6 0x4078802b004a)) (q (w 0x7c31340378016 0x402580f105c2 0x85c4d18134803f 0x7c20283290026) (w 0x2cb456585cb0a6a 0xf5c0068025006e 0x3c401584fd0b5e 0x2c0008629005a))) (q (q (w 0x4e0188016801b 0x7640f181bd016d 0x1c8c0268175039a 0x4c52988150f86) (w 0x340778023006a 0x282006c00b0c52 0x12c45180138a56 0x1ec018400d801a)) (q (w 0x4c2e84017804a 0x5c02580310882 0x6c0084013804a 0x46000832909fa) (w 0x89444780b705ed 0x96c00c8722802f 0x6600580010f86 0x1be400dc00d08a9))))) (q (q (q (q (w 0x1cfc008870f0032 0x3c4170873707ba 0x1aac0068013054a 0xc2008c0010016) (w 0x44077804b002a 0x5a009c00b004a 0x2dc4764015854a 0xdc41a5804f03fe)) (q (w 0x15ec07b857900ea 0x3415283b7002a 0x1ebc3e18950802b 0x55c00a81a1073a) (w 0x3415280ef0df2 0xdc200bc0010016 0x5600a800306ee 0xd2c2b180b70755))) (q (q (w 0x6600687df054a 0xf9c3878ab90339 0xdc41878019050a 0x6841ce80a100d6) (w 0x5c0648047002a 0x4407786ab0096 0x40068013054a 0xb9413d40178016)) (q (w 0x1ebc12d870f047a 0xd6c08084a301fe 0x3415286ab111e 0x2c0ab86f9076e) (w 0x15ec295818c8033 0x3415286f90032 0xedc01780ef088a 0x4041b640198016)))) (q (q (q (w 0xa943768091111e 0x64400583b7005e 0xc1b8830f009e 0x3400c80c9008e) (w 0xe00586ab01de 0x137c27181fb06b9 0x29c052833d0226 0x160c1ca83ff0106)) (q (w 0xf6c29a852f0782 0xa2401483df16ee 0x23fc0ce88ad060a 0xc0d082e109fa) (w 0x3bc0098017088a 0x1aac00680250022 0x2aa001c00b0002 0x172008c0a900da))) (q (q (w 0x24e2009c033005e 0xbc42268215042e 0x1c09687bf00ce 0x2c0128003001a) (w 0x9402986a4802f 0x14d40b14017802e 0x17342e8857f0b66 0x13f43818329057e)) (q (w 0x2b2c17086fb07ba 0x5c1eb800d01e2 0x254a00cc001004a 0x1ad41948acb057e) (w 0xb8435683dd09fa 0x3400c800701e2 0x5c01283d70006 0x117400740198002)))))))) (q (q (q (q (q (w 0xdac1b683290a92 0xa6427e8703021a 0x23e437d80bd01ee 0xb9402580f1054a) (w 0x1c3fb814b0426 0xc0128017001a 0x1e00580010032 0x2b2c4a98447027d)) (q (w 0x1c3528bcb1562 0x2c01380250032 0x15b4007c07b000f 0xa6420e40178006) (w 0x3449a87b30d52 0x6600b800f0006 0x3c02388b10025 0x1e742104013800e))) (q (q (w 0x16c410a8217074a 0x2acc17884970f66 0x110400986ad1266 0x3c00c8017024e) (w 0xe2c39240138006 0xca418880ac802f 0x13f4558872d0e1a 0x146404440198002)) (q (w 0x72c3d084470e32 0x107400b801910a6 0x2ac417083dd08aa 0x1c07588f90532) (w 0xc0078013001a 0x115438840178002 0xc003800d021e 0x15f440787188033)))) (q (q (q (w 0x152429585cb012a 0x13c1b683610122 0x32407b810d06e2 0x1c02384550096) (w 0x23e414c82f10426 0x3415280bd0032 0xc08f801701e2 0x2c0008013001e)) (q (w 0xca41528010802f 0x3417083dd0d6a 0x13f400080eb0d5a 0x4c00b80eb0d5a) (w 0x111c2e640118002 0x48c1cb84210622 0x2b2c08783fd022a 0x1a00cc0011562))) (q (q (w 0x3c00c86a70036 0xb8435683dd0d6a 0x4c006801101e2 0xe0008003002e) (w 0x2c001885101dd 0x11c0648014801b 0x26a007c02f000e 0xc025800f00ae)) (q (w 0x360038047001a 0x174402583030075 0x11c006844512c2 0x2c00180ef000e) (w 0x1e005809d0007 0x36005814f0005 0x2c37c815f12d5 0x14010400f8006))))) (q (q (q (w 0x59c0304005800e 0x16042e582610a56 0x14025805704b6 0x160018079001e) (w 0x1e002800b01dd 0x2c002806301c9 0x7403b400b800e 0xd9c1b7831f0402)) (q (w 0xe00280010006 0xc7c0f2836902b1 0x6002800101aa 0x4004809306e1) (w 0x2ac2ba82a50006 0x734054800b0452 0x14026804b02ea 0x3440a80068003))) (w 0xb290002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h81 h84 h92 h94 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u71 Z1163 71),Z2250,Z3318⟩,⟨(R u74 (R (R Z491 u66 66) u73 73) 74),Z1393,Z2420,Z3749⟩,⟨(R u71 Z739 71),(R (R Z1658 u92 92) u94 94),(R u120 Z2674 120),Z4025⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),(R u57 Z2925 57),Z4146⟩⟩,⟨⟨Z264,Z1210,(R u37 Z2285 37),Z3390⟩,⟨Z546,Z1557,Z2484,Z3939⟩,⟨Z771,(R (R Z1761 u66 66) u97 97),(R u37 Z2716 37),Z4049⟩,⟨(R u84 Z1000 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3036 121),(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1242 57),(R u62 Z2345 62),Z3506⟩,⟨Z602,Z1580,Z2554,Z3962⟩,⟨Z795,Z1831,(R u120 Z2792 120),Z4072⟩,⟨(R u81 Z1056 81),Z2064,(R u121 Z3144 121),(R u81 Z1056 81)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2385,Z3644⟩,⟨(R u74 Z691 74),Z1600,(R (R Z2616 u59 59) u179 179),Z4002⟩,⟨(R u81 (R u65 Z849 65) 81),(R u37 Z1885 37),Z2858,Z4118⟩,⟨(R Z1123 u94 94),(R u74 Z2161 74),Z3247,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1171 71),Z2256,Z3324⟩,⟨Z500,(R (R Z1472 u30 30) u157 157),Z2434,Z3756⟩,⟨(R u71 Z746 71),Z1727,(R u120 (R u84 Z2680 84) 120),Z4029⟩,⟨Z917,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4153⟩⟩,⟨⟨Z288,(R u84 Z1219 84),(R u101 Z2311 101),Z3430⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1562,Z2488,Z3944⟩,⟨Z775,Z1773,Z2748,Z4055⟩,⟨(R (R u84 Z1017 84) u92 92),Z2029,(R u121 Z3040 121),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1254 57),Z2351,Z3545⟩,⟨(R Z621 u5 5),Z1584,(R (R Z2565 u58 58) u178 178),Z3968⟩,⟨Z799,(R (R Z1844 u44 44) u164 164),Z2806,Z4103⟩,⟨Z1076,(R u57 Z2076 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R u71 Z369 71),Z1358,Z2392,Z3665⟩,⟨(R u7 Z707 7),Z1614,Z2639,Z4008⟩,⟨Z881,(R u101 Z1892 101),(R u120 Z2899 120),Z4122⟩,⟨(R Z1127 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨Z156,Z1177,Z2264,Z3359⟩,⟨(R Z515 u3 3),(R Z1496 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨Z758,(R Z1734 u33 33),(R u84 Z2689 84),Z4038⟩,⟨(R u84 (R u81 Z944 81) 84),Z1958,(R u121 Z2938 121),(R u84 (R u81 Z944 81) 84)⟩⟩,⟨⟨(R u7 Z304 7),(R u120 Z1223 120),Z2329,Z3469⟩,⟨(R u74 Z576 74),Z1566,(R u121 Z2516 121),Z3950⟩,⟨Z780,Z1799,(R u62 Z2770 62),Z4059⟩,⟨(R (R u84 Z1021 84) u92 92),(R u120 Z2051 120),(R u62 (R u57 Z3110 57) 62),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),Z2366,Z3608⟩,⟨Z641,Z1589,(R Z2589 u122 122),Z3972⟩,⟨Z803,Z1867,(R Z2830 u56 56),Z4107⟩,⟨(R (R Z1097 u30 30) u150 150),(R u121 Z2096 121),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2406,Z3689⟩,⟨(R u7 Z716 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2644,Z4012⟩,⟨(R (R Z885 u17 17) u20 20),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2906 120),Z4132⟩,⟨(R u7 Z1135 7),Z2201,Z3262,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z1204 u20 20) u56 56),Z2276,Z3384⟩,⟨Z529,Z1553,Z2463,Z3825⟩,⟨Z765,Z1750,(R u37 Z2706 37),Z4042⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121),(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z316 7),(R u120 (R u84 Z1227 84) 120),(R u62 Z2339 62),Z3496⟩,⟨(R u74 Z583 74),Z1572,(R u121 (R u81 Z2529 81) 121),Z3954⟩,⟨Z788,Z1818,(R u120 Z2780 120),Z4068⟩,⟨(R (R Z1046 u5 5) u17 17),Z2055,(R u57 Z3117 57),(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2376 u126 126),Z3613⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1594,(R Z2593 u122 122),Z3979⟩,⟨Z808,(R u37 Z1873 37),(R u120 Z2837 120),Z4114⟩,⟨Z1108,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1108⟩⟩,⟨⟨(R u74 Z482 74),(R Z1389 u92 92),Z2412,Z3706⟩,⟨(R u7 Z725 7),(R (R Z1654 u92 92) u94 94),(R u60 Z2649 60),Z4019⟩,⟨(R u84 (R u81 Z894 81) 84),(R u37 Z1908 37),(R u120 Z2910 120),Z4139⟩,⟨(R u7 Z1146 7),Z2219,Z3300,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u71 Z1165 71),Z2251,Z3319⟩,⟨Z493,Z1447,Z2424,Z3752⟩,⟨(R u71 Z740 71),Z1712,Z2676,Z4026⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),(R u57 Z2926 57),Z4147⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1213 84),(R u37 Z2287 37),Z3424⟩,⟨Z551,Z1558,Z2485,Z3941⟩,⟨Z772,(R (R Z1762 u66 66) u97 97),(R u101 Z2729 101),Z4050⟩,⟨(R u84 Z1002 84),Z2011,(R u121 Z3037 121),(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1245 57),(R u62 Z2346 62),Z3522⟩,⟨Z605,Z1581,Z2560,Z3963⟩,⟨Z796,(R (R Z1839 u44 44) u164 164),(R u120 Z2795 120),Z4073⟩,⟨Z1058,(R u57 Z2067 57),(R u121 Z3149 121),Z1058⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2386,Z3645⟩,⟨(R u74 Z696 74),Z1603,(R (R Z2618 u59 59) u179 179),Z4005⟩,⟨(R u81 (R u65 Z856 65) 81),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2888 120),Z4119⟩,⟨(R Z1124 u94 94),(R Z2164 u122 122),Z3251,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u71 Z1172 71),Z2258,Z3325⟩,⟨Z503,Z1487,Z2435,Z3757⟩,⟨(R u71 Z748 71),Z1728,(R u84 Z2683 84),Z4033⟩,⟨Z935,(R u101 Z1939 101),(R u121 Z2935 121),Z4157⟩⟩,⟨⟨Z293,(R u84 Z1220 84),(R u101 Z2313 101),Z3445⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1563,(R u57 Z2490 57),Z3945⟩,⟨Z776,(R (R Z1787 u3 3) u33 33),Z2753,Z4056⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2034 u56 56),(R u121 Z3041 121),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1265 121),Z2356,Z3547⟩,⟨(R Z625 u5 5),Z1585,(R (R Z2567 u58 58) u178 178),Z3969⟩,⟨Z800,Z1845,Z2817,Z4104⟩,⟨Z1080,(R u57 Z2080 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1080⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3666⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2641,Z4009⟩,⟨Z882,(R u101 Z1895 101),(R u120 Z2902 120),Z4123⟩,⟨(R Z1128 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3259,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨Z159,Z1182,Z2267,Z3375⟩,⟨(R Z519 u3 3),(R Z1497 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨Z759,(R Z1735 u33 33),(R u120 (R u84 Z2692 84) 120),Z4039⟩,⟨(R u84 (R u81 Z945 81) 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121),(R u84 (R u81 Z945 81) 84)⟩⟩,⟨⟨(R u7 Z306 7),(R u120 Z1224 120),(R u62 Z2332 62),Z3472⟩,⟨Z577,Z1568,(R u121 Z2519 121),Z3951⟩,⟨Z782,(R (R Z1813 u67 67) u97 97),(R u62 Z2771 62),Z4060⟩,⟨(R (R u84 Z1022 84) u92 92),Z2052,(R u62 (R u57 Z3111 57) 62),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 (R u81 Z1276 81) 121),Z2368,Z3609⟩,⟨(R (R Z646 u69 69) u73 73),Z1590,Z2590,Z3973⟩,⟨Z804,Z1868,(R u120 Z2833 120),Z4108⟩,⟨(R (R Z1098 u30 30) u150 150),(R u121 Z2102 121),Z3211,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u1 Z402 1),Z1379,Z2408,Z3696⟩,⟨(R u7 Z720 7),Z1641,Z2645,Z4016⟩,⟨(R (R Z887 u17 17) u20 20),Z1905,(R u120 Z2907 120),Z4133⟩,⟨(R u7 Z1137 7),Z2214,Z3263,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z1205 u20 20) u56 56),(R u37 Z2278 37),Z3385⟩,⟨Z538,Z1554,Z2465,Z3854⟩,⟨Z768,Z1752,(R u37 Z2710 37),Z4043⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121),(R u84 Z952 84)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u120 Z1228 120),(R u62 Z2341 62),Z3500⟩,⟨(R u74 Z587 74),Z1574,(R u121 (R u81 Z2532 81) 121),Z3955⟩,⟨Z790,Z1819,(R u120 Z2783 120),Z4069⟩,⟨(R (R Z1049 u5 5) u17 17),(R u120 Z2056 120),(R u57 Z3118 57),(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z2380 u126 126),Z3632⟩,⟨(R u74 Z679 74),Z1595,Z2594,Z3999⟩,⟨(R u81 (R u65 Z840 65) 81),(R u37 Z1875 37),(R u120 Z2839 120),Z4115⟩,⟨Z1112,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1112⟩⟩,⟨⟨(R u74 Z485 74),(R Z1390 u92 92),Z2414,Z3742⟩,⟨(R Z728 u143 143),(R (R Z1655 u92 92) u94 94),Z2650,Z4022⟩,⟨(R u81 Z895 81),(R u37 Z1910 37),(R u120 Z2911 120),Z4140⟩,⟨(R u7 Z1148 7),Z2220,(R u120 Z3310 120),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2253,Z3321⟩,⟨Z496,(R (R Z1469 u30 30) u157 157),Z2427,Z3753⟩,⟨(R u71 Z742 71),Z1724,(R u84 Z2677 84),Z4027⟩,⟨(R u84 Z905 84),(R u101 Z1936 101),(R u57 Z2927 57),Z4148⟩⟩,⟨⟨(R Z272 u5 5),(R u120 (R u84 Z1215 84) 120),(R u37 Z2290 37),Z3425⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1559,Z2486,Z3942⟩,⟨Z773,(R (R Z1763 u66 66) u97 97),(R u101 Z2736 101),Z4053⟩,⟨(R u84 Z1008 84),Z2022,(R u121 Z3038 121),(R u84 Z1008 84)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u57 Z1248 57),(R u62 Z2348 62),Z3524⟩,⟨Z609,Z1582,(R (R Z2562 u58 58) u178 178),Z3964⟩,⟨Z797,(R (R Z1842 u44 44) u164 164),Z2798,Z4074⟩,⟨(R u81 Z1060 81),(R u57 Z2070 57),(R u121 Z3150 121),(R u81 Z1060 81)⟩⟩,⟨⟨(R u71 Z367 71),Z1341,Z2388,Z3661⟩,⟨(R Z702 u94 94),Z1604,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨(R u81 Z859 81),(R u101 Z1889 101),(R u120 Z2894 120),Z4120⟩,⟨Z1125,Z2170,Z3252,Z1125⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1174 71),Z2260,Z3327⟩,⟨Z512,(R Z1494 u94 94),Z2437,Z3810⟩,⟨(R u71 Z749 71),Z1729,(R u120 Z2685 120),Z4034⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R u101 Z1940 101),(R u121 Z2936 121),Z4161⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u120 (R u84 Z1221 84) 120),(R u101 Z2317 101),Z3446⟩,⟨(R u74 Z573 74),Z1564,(R u57 Z2493 57),Z3948⟩,⟨Z777,(R (R Z1788 u3 3) u33 33),(R u62 Z2758 62),Z4057⟩,⟨(R u84 Z1019 84),Z2048,Z3105,(R u84 Z1019 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1268 121),Z2359,Z3548⟩,⟨Z628,Z1586,Z2586,Z3970⟩,⟨Z801,Z1848,Z2824,Z4105⟩,⟨Z1083,(R Z2086 u33 33),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1083⟩⟩,⟨⟨Z386,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2401,Z3668⟩,⟨(R u7 Z713 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2642,Z4010⟩,⟨Z883,(R u101 Z1896 101),(R u120 Z2903 120),Z4130⟩,⟨Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3260,Z1129⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z1184,(R Z2270 u124 124),Z3380⟩,⟨Z525,(R Z1498 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z761,(R Z1737 u33 33),Z2700,Z4040⟩,⟨(R u84 (R u81 Z947 81) 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),(R u84 (R u81 Z947 81) 84)⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1225 84),Z2333,Z3488⟩,⟨Z579,Z1569,(R u121 (R u81 Z2523 81) 121),Z3952⟩,⟨Z785,(R (R Z1814 u67 67) u97 97),(R u62 Z2773 62),Z4064⟩,⟨Z1023,(R u120 Z2053 120),(R u62 (R u57 Z3112 57) 62),Z1023⟩⟩,⟨⟨(R u7 Z343 7),(R u121 (R u81 Z1279 81) 121),Z2370,Z3610⟩,⟨(R (R Z647 u69 69) u73 73),Z1591,(R Z2591 u122 122),Z3974⟩,⟨Z805,Z1869,(R u120 Z2834 120),Z4109⟩,⟨(R (R Z1100 u30 30) u150 150),(R (R Z2112 u73 73) u97 97),Z3231,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u74 Z478 74),Z1384,Z2409,Z3699⟩,⟨(R u7 Z722 7),Z1652,Z2646,Z4017⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1906 37),(R u120 Z2908 120),Z4134⟩,⟨(R u7 Z1139 7),Z2217,(R u120 Z3298 120),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z1206 u56 56),(R u37 Z2281 37),Z3386⟩,⟨(R (R Z540 u67 67) u73 73),Z1555,Z2482,Z3866⟩,⟨Z769,Z1755,(R u37 Z2712 37),Z4044⟩,⟨(R u81 Z958 81),(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121),(R u81 Z958 81)⟩⟩,⟨⟨(R u71 Z320 71),Z1235,Z2342,Z3501⟩,⟨(R Z597 u92 92),Z1577,Z2541,Z3959⟩,⟨Z791,Z1822,Z2786,Z4070⟩,⟨Z1051,(R u120 Z2057 120),(R u121 Z3142 121),Z1051⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2382,Z3635⟩,⟨Z680,Z1597,Z2613,Z4000⟩,⟨(R u81 (R u65 Z843 65) 81),(R u37 Z1879 37),(R u120 Z2841 120),Z4116⟩,⟨Z1118,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1118⟩⟩,⟨⟨(R u74 (R (R Z487 u66 66) u73 73) 74),(R Z1391 u92 92),Z2415,Z3745⟩,⟨(R u71 Z733 71),(R Z1656 u94 94),(R u60 Z2655 60),Z4023⟩,⟨(R u81 Z897 81),(R u37 Z1911 37),(R u57 Z2923 57),Z4141⟩,⟨(R u7 Z1149 7),Z2221,(R (R Z3313 u124 124) u126 126),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u71 Z1169 71),Z2254,Z3322⟩,⟨Z499,(R (R Z1470 u30 30) u157 157),Z2430,Z3754⟩,⟨(R u71 Z745 71),Z1726,(R u120 Z2679 120),Z4028⟩,⟨Z908,(R u101 Z1937 101),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨Z287,(R u120 Z1217 120),(R u101 Z2304 101),Z3427⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1560,Z2487,Z3943⟩,⟨Z774,Z1765,(R u101 Z2742 101),Z4054⟩,⟨(R u84 Z1009 84),Z2026,(R u121 Z3039 121),(R u84 Z1009 84)⟩⟩,⟨⟨Z334,(R u57 Z1251 57),(R u62 Z2349 62),Z3525⟩,⟨Z618,Z1583,(R (R Z2563 u58 58) u178 178),Z3965⟩,⟨Z798,(R (R Z1843 u44 44) u164 164),(R Z2804 u126 126),Z4078⟩,⟨(R Z1073 u69 69),(R u57 Z2074 57),(R u62 Z3166 62),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1355,Z2389,Z3663⟩,⟨Z705,Z1606,(R (R Z2620 u59 59) u179 179),Z4007⟩,⟨Z864,(R u101 Z1891 101),(R u120 Z2895 120),Z4121⟩,⟨(R Z1126 u94 94),Z2183,Z3257,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨Z152,(R u71 Z1175 71),Z2262,Z3328⟩,⟨(R Z514 u3 3),(R Z1495 u94 94),Z2439,Z3813⟩,⟨(R u71 Z751 71),Z1732,(R u120 (R u84 Z2686 84) 120),Z4035⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),Z1957,(R u121 Z2937 121),(R (R (R Z940 u3 3) u17 17) u20 20)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1222,Z2325,Z3449⟩,⟨(R u74 Z574 74),Z1565,(R u57 Z2499 57),Z3949⟩,⟨Z778,(R (R Z1791 u3 3) u33 33),(R u62 Z2762 62),Z4058⟩,⟨(R (R u84 Z1020 84) u92 92),(R u120 Z2049 120),(R u62 (R u57 Z3106 57) 62),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u81 Z1270 81) 121),Z2362,Z3550⟩,⟨Z635,Z1588,(R Z2588 u122 122),Z3971⟩,⟨Z802,Z1865,(R Z2829 u56 56),Z4106⟩,⟨Z1089,(R u121 Z2093 121),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z1089⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2404,Z3670⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2643,Z4011⟩,⟨Z884,(R u101 Z1901 101),(R u120 Z2904 120),Z4131⟩,⟨(R u7 Z1132 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1196,(R Z2273 u124 124),Z3382⟩,⟨Z526,Z1499,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨Z764,Z1749,(R u37 Z2703 37),Z4041⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121),(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z315 7),(R u120 (R u84 Z1226 84) 120),(R u62 Z2335 62),Z3495⟩,⟨Z581,Z1571,(R u121 Z2525 121),Z3953⟩,⟨Z787,(R (R Z1817 u67 67) u97 97),(R Z2776 u56 56),Z4067⟩,⟨Z1025,(R u120 Z2054 120),(R u57 Z3116 57),Z1025⟩⟩,⟨⟨(R u7 Z344 7),Z1288,Z2373,Z3612⟩,⟨Z652,Z1592,(R Z2592 u122 122),Z3975⟩,⟨Z806,Z1870,(R u120 Z2836 120),Z4113⟩,⟨(R (R Z1102 u30 30) u150 150),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u74 Z479 74),(R Z1388 u92 92),Z2411,Z3701⟩,⟨(R u7 Z723 7),(R (R Z1653 u92 92) u94 94),Z2647,Z4018⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 Z1907 37),(R u120 Z2909 120),Z4135⟩,⟨(R u7 Z1143 7),Z2218,(R u120 Z3299 120),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u84 Z1209 84),(R u37 Z2284 37),Z3388⟩,⟨(R (R Z541 u67 67) u73 73),Z1556,Z2483,Z3868⟩,⟨Z770,(R (R Z1760 u66 66) u97 97),(R u37 Z2714 37),Z4045⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122),(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1239 57),(R u62 Z2343 62),Z3505⟩,⟨Z599,Z1579,Z2548,Z3961⟩,⟨Z794,Z1825,(R u120 Z2791 120),Z4071⟩,⟨(R u81 Z1054 81),Z2059,(R u121 Z3143 121),(R u81 Z1054 81)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),Z2383,Z3641⟩,⟨(R u74 Z685 74),Z1598,(R (R Z2615 u59 59) u179 179),Z4001⟩,⟨(R u81 (R u65 Z845 65) 81),(R u37 Z1880 37),Z2850,Z4117⟩,⟨Z1121,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3239,Z1121⟩⟩,⟨⟨(R u74 (R (R Z490 u66 66) u73 73) 74),(R Z1392 u92 92),Z2418,Z3746⟩,⟨(R u71 Z736 71),(R Z1657 u92 92),(R u60 Z2661 60),Z4024⟩,⟨(R u81 Z899 81),(R u37 Z1913 37),(R u57 Z2924 57),Z4142⟩,⟨(R u71 Z1158 71),Z2222,Z3317,(R u71 Z1158 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
