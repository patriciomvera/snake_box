import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707362447494) (lf 14832738445) (lf 2097384)) (node (node (lf 14027071633) (lf 14363033684) (lf 14027071633) (lf 14027071633)) (lf 62126769446959) (lf 68725718556749) (lf 3522845)) (node (lf 120409073885339) (lf 4362526745) (lf 128108474179749) (lf 3539303)) (node (lf 8265006124671624773776) (lf 141300197744801) (lf 9298240007368015970476) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 105565599039546) (lf 10000375941) (lf 10000375941)) (lf 32438613270563) (lf 15101206733) (lf 2072701)) (node (node (lf 99516071190675) (lf 131956697071716) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 139103053717661) (lf 3359031)) (node (lf 121506840682645) (lf 9224227823600260169882) (lf 9076870067985174806694) (lf 3416479)) (node (lf 55528357404707) (lf 55531042086981) (lf 13577312605488510992464) (lf 13087506460))) (node (node (node (lf 11342651529) (lf 14362869824) (lf 11342651529) (lf 11342651529)) (lf 90673421238059478307602444) (lf 12544200349672429731860) (lf 1720442135784570942)) (node (lf 7822122132367603810436) (lf 3959840803) (lf 53332689952801) (lf 3227973)) (node (lf 12819112095) (lf 68723839311901) (lf 16175145129) (lf 11274616839)) (node (lf 125905692598437) (lf 13356277897) (lf 1007699) (lf 11274936360))) (node (node (node (lf 1302663) (lf 16107724912) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 1108007568553853078) (lf 3252619)) (node (lf 88520954929301) (lf 99517749035156) (lf 1859683) (lf 3318163)) (node (lf 88521357631641) (lf 106115691405495) (lf 59930162339885) (lf 1753223)) (node (lf 56628003282983) (lf 1925327) (lf 1126035161941164210) (lf 14362705964)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 2751782949) (lf 647239) (lf 8389615707)) (node (node (lf 3422773267) (lf 131955623329876) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 123709890977949) (lf 3326247)) (node (lf 981886983952621714) (lf 3557105689) (lf 1892455) (lf 3408241)) (node (lf 3422871587) (lf 140750441922720) (lf 7584211051) (lf 14362542104))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 16174948497) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 138554572243056) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833297) (lf 9298167940976811344028) (lf 3359035)) (node (lf 990879889489084556) (lf 68723839311931) (lf 62129454243881) (lf 3539325)) (node (lf 55528894308389) (lf 14295867589) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 24740957888517) (lf 131954281152576) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577765) (lf 121510330785989) (lf 17249050865)) (node (lf 87421443301523) (lf 12148170899) (lf 12986944727638820388896) (lf 3162443)) (node (lf 12819095703) (lf 68723570745373) (lf 15906726059) (lf 12080701492)) (node (lf 99517413499013) (lf 15638077577) (lf 679987) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 1753167) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 14967087323) (lf 3482023)) (node (lf 87971199107220) (lf 3691307031) (lf 7181492323) (lf 3490145)) (node (lf 123708011454623) (lf 106115691372703) (lf 130307900350637) (lf 15301927012)) (node (lf 96218610196643) (lf 1053962173398220994) (lf 7986798647) (lf 131952938975276)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 1695943) (lf 1007675)) (node (node (lf 14161191059) (lf 15436791910) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 123709890928845) (lf 3391789)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 108203214782563847118569510) (lf 3359091)) (node (lf 11476967587) (lf 581699) (lf 132507192090799) (lf 131951596797976))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 5704933395) (lf 140754468946156)) (node (lf 99516071190661) (lf 8855234388183685070992) (lf 6510338139) (lf 3277119)) (node (lf 2214846491) (lf 33539064438813) (lf 1908967) (lf 3441023)) (node (lf 95119098552483) (lf 15369543813) (lf 9445818464107209818288) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (lf 1062946280693907596) (lf 120960574963860) (lf 17248952545)) (node (lf 118208171548823) (lf 12550824099) (lf 123709890896033) (lf 3178833)) (node (lf 1318945) (lf 4362592303) (lf 68727060930667) (lf 12483354682)) (node (lf 6641602578041397330052) (lf 127557309087880) (lf 2023635) (lf 138549740404776))) (node (node (node (lf 5436088337) (lf 15301640271) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 9224371956933029675162) (lf 3195149)) (node (lf 1269787) (lf 1107989974220161190) (lf 15772442787) (lf 3424613)) (node (lf 106113677893777) (lf 864796144030826654) (lf 139104396091597) (lf 16912449543)) (node (lf 127005338443943) (lf 7315529805) (lf 16577781975) (lf 105565196386356)))) (node (node (node (node (lf 4630618117) (lf 125356540198966) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957384) (lf 62128917192781) (lf 16980598971)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 123709890863261) (lf 3375413)) (node (lf 121506840682651) (lf 1126004372998078634) (lf 9076870068535266394278) (lf 3187075)) (node (lf 15235080355) (lf 1630403) (lf 1076488969238724782) (lf 98966515908636))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 14698602707) (lf 8255299679)) (node (lf 117108525670533) (lf 3691421747) (lf 1004422578034032798) (lf 3473729)) (node (lf 6375858207) (lf 35738221977629) (lf 1908965) (lf 10200743943)) (node (lf 125905692565667) (lf 1630279) (lf 974947) (lf 102265856147496))) (node (node (node (lf 918820095555379332) (lf 15301640259) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 1108007568553951430) (lf 3162371)) (node (lf 6715326495144419672198) (lf 11363464594523139899412) (lf 1013431976714698912) (lf 3473749)) (node (lf 53328528777241) (lf 4228341791) (lf 62129722662957) (lf 1695879)) (node (lf 8412526040113556504708) (lf 1679555) (lf 2056371) (lf 105564659515436))) (node (node (node (lf 10805715081) (lf 16107044943) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 68725718605853) (lf 3244303)) (node (lf 50031738724379) (lf 4362526773) (lf 13134550210374361710628) (lf 3359079)) (node (lf 123708011454617) (lf 4362592305) (lf 139104127393965) (lf 94568200896536)) (node (lf 127005875298467) (lf 15906513101) (lf 17181884648) (lf 116560312827956))))) (node (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 15906480269) (lf 2056315)) (node (node (lf 14027202705) (lf 123159530176596) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 68725718556701) (lf 3490079)) (node (lf 120409073868947) (lf 3691323417) (lf 1062977070778040516) (lf 3359083)) (node (lf 8265006124671490523280) (lf 141300197630113) (lf 9298240007367613317292) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 13087752250) (lf 11074183301) (lf 11074183301)) (lf 58826892337187) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 139103053652125) (lf 3424567)) (node (lf 121506840682637) (lf 35738222026805) (lf 1908841) (lf 3441021)) (node (lf 55528894275619) (lf 55531042021381) (lf 13577312605488510992432) (lf 13892812828))) (node (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390292645) (lf 12544182333624451366932) (lf 1720442135784439870)) (node (lf 7822230218758660702340) (lf 12282405043) (lf 12986944728738600517664) (lf 3211591)) (node (lf 14966595743) (lf 33538661785629) (lf 1908905) (lf 11275395112)) (node (lf 99517145063557) (lf 15638077639) (lf 1007667) (lf 13892911144))) (node (node (node (lf 1433735) (lf 16912449603) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 9076798001593970114710) (lf 3326211)) (node (lf 84122774184073) (lf 99517749035156) (lf 6913040483) (lf 3375457)) (node (lf 106113677910173) (lf 106115691405487) (lf 139104396091627) (lf 15033171975)) (node (lf 56628540153895) (lf 1794243) (lf 2023543) (lf 123156845821996)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 778319) (lf 8389615675)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 62125695672337) (lf 139103053766869) (lf 3195179)) (node (lf 1286173) (lf 4362412057) (lf 108203214782563847118798918) (lf 3441009)) (node (lf 3422904355) (lf 1153027620231053472) (lf 7584211047) (lf 123155503644696))) (node (node (node (lf 581639) (lf 14362820666) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 8855446076609906966672) (lf 1711436585126035516)) (node (lf 86321931657349) (lf 106114751733905) (lf 9298167940976811278492) (lf 3391803)) (node (lf 990878240020267148) (lf 33539064504365) (lf 62129454227497) (lf 3359103)) (node (lf 55528088969221) (lf 15369609413) (lf 132507057856689) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 138551351017536) (lf 42334217805837) (lf 42334217805837)) (lf 130303739076749) (lf 121510330785941) (lf 17249050849)) (node (lf 100615582834835) (lf 12550856883) (lf 123710025212065) (lf 3195211)) (node (lf 14966579351) (lf 1564735) (lf 9224444023324234498218) (lf 12214255623)) (node (lf 125906229502117) (lf 127557309087940) (lf 13651140118577370775602) (lf 125355600674856))) (node (node (node (lf 927837191354318982) (lf 1753295) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14832853147) (lf 3514795)) (node (lf 84122707067016) (lf 93696104730988573316399126) (lf 15504023779) (lf 3514795)) (node (lf 88521223381137) (lf 105015911309487) (lf 139104127639725) (lf 15435874311)) (node (lf 100616656707747) (lf 1679437) (lf 2023655) (lf 138550008840236)))) (node (node (node (node (lf 873787397950718084) (lf 116560447045686) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 1827023) (lf 8255135803)) (node (node (lf 10403111059) (lf 16107880560) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 139103322218709) (lf 3457325)) (node (lf 85837127663781805736230924) (lf 94905178124558541550665754) (lf 128108608413863) (lf 3391859)) (node (lf 12013838499) (lf 680003) (lf 1080995317913796814) (lf 138548666662936))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 14430150867) (lf 140754468946140)) (node (lf 117108257235077) (lf 8855301943827497320592) (lf 6510338079) (lf 3350935)) (node (lf 4228128799) (lf 68723570860077) (lf 15638257833) (lf 3473791)) (node (lf 99517145063587) (lf 125908377247941) (lf 9445818464106941382832) (lf 94569274638376))) (node (node (node (lf 95118293049477) (lf 1753155) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 117112082825364) (lf 17248952513)) (node (lf 118209782161559) (lf 12550824083) (lf 141302345474209) (lf 3244369)) (node (lf 35736342749213) (lf 4362592287) (lf 59930565189677) (lf 12885426183)) (node (lf 8412526040113757855906) (lf 127557309071496) (lf 2023603) (lf 98967589650476))) (node (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 1810525) (lf 3293453)) (node (lf 32437673631771) (lf 1107989974220161174) (lf 1876069) (lf 3457381)) (node (lf 123708011454621) (lf 860289795624386718) (lf 132507057627309) (lf 16912539772)) (node (lf 127005875314855) (lf 5167947789) (lf 16577781943) (lf 13087703092)))) (node (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 62128917192721) (lf 16846250171)) (node (node (lf 29139004465157) (lf 131956428636256) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 139103322218653) (lf 3424565)) (node (lf 86322065875085) (lf 1126004372998078618) (lf 8781695141208057757862) (lf 3219847)) (node (lf 8338730055520019054755) (lf 1728707) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 26941055131685) (lf 14430134419) (lf 7986864191)) (node (lf 117110136348821) (lf 3959857203) (lf 1843297) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 68723839311925) (lf 15638241449) (lf 10201653272)) (node (lf 125906229436579) (lf 1468216364241534982) (lf 974931) (lf 105564391079976))) (node (node (node (lf 9961593105864873607174) (lf 15302418532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 999917328870719638) (lf 3187075)) (node (lf 7895918115861830975622) (lf 99517816152213) (lf 1153045214564941984) (lf 3490133)) (node (lf 35736342732817) (lf 4228309039) (lf 68727060930637) (lf 14227767303)) (node (lf 8412526040113757855876) (lf 1794253) (lf 1859795) (lf 13087637548))) (node (node (node (lf 11879456905) (lf 16107823216) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 68725987057749) (lf 3260687)) (node (lf 50031738707987) (lf 3691421737) (lf 13134568224772871192612) (lf 3408231)) (node (lf 123708011454609) (lf 4362592289) (lf 9298240007368016167116) (lf 98966247473176)) (node (lf 127005875364007) (lf 14832738501) (lf 17181884648) (lf 14362771508))))) (node (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 8707854109071898083468) (lf 1024123)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 123709890978005) (lf 3522851)) (node (lf 837756402579759250) (lf 4362510377) (lf 1062977070778040484) (lf 3285391)) (node (lf 1335331) (lf 106115624206496) (lf 1957999) (lf 13892780056))) (node (node (node (lf 13221666949) (lf 12482895930) (lf 13221666949) (lf 13221666949)) (lf 10994736874783114616866) (lf 132505178579089) (lf 1711436586065690684)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 9298167940976811344076) (lf 3473719)) (node (lf 720662262378037388) (lf 35738222026797) (lf 62129454243941) (lf 3473789)) (node (lf 29140078370853) (lf 11953868503918561476612) (lf 13577312605488242360368) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (lf 130303739125925) (lf 12544200348022960848916) (lf 1720442135247568958)) (node (lf 7822230220957683957892) (lf 12550840499) (lf 12986944728738600452128) (lf 3227975)) (node (lf 10671579287) (lf 68723570810925) (lf 109412288176133265261609002) (lf 11543830572)) (node (lf 125906229469349) (lf 15637995657) (lf 811091) (lf 116559507521576))) (node (node (node (lf 1433759) (lf 16913031292) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 53332287332377) (lf 3350935)) (node (lf 88520954912905) (lf 12148048020) (lf 7181475939) (lf 3408225)) (node (lf 106113677910169) (lf 106115691405471) (lf 132507057873069) (lf 15033491552)) (node (lf 56628540203047) (lf 1925315) (lf 974951) (lf 125355869110316)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 3288670245) (lf 909391) (lf 1007723)) (node (node (lf 10403094675) (lf 15034138720) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 121510733455517) (lf 3244331)) (node (lf 18143888236557) (lf 1405152774043533336) (lf 108203214782563847118798886) (lf 3457393)) (node (lf 87650737709102135901454371) (lf 140750441808032) (lf 62129856897071) (lf 125354526933016))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 1728595) (lf 141304224768221)) (node (lf 99516339658901) (lf 132504104607913) (lf 9298167940976408625308) (lf 3473723)) (node (lf 990879889489035404) (lf 33539064504349) (lf 15638257893) (lf 3383707)) (node (lf 55528894341157) (lf 15369674949) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 9887797112474236461060) (lf 1695939) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792728653582860428) (lf 117112149942421) (lf 17249050817)) (node (lf 118207768879251) (lf 12282388643) (lf 141302345490641) (lf 3244363)) (node (lf 14966841503) (lf 4362592315) (lf 1941613) (lf 12214919222)) (node (lf 125905692565637) (lf 114362498449544) (lf 2056439) (lf 126455112319016))) (node (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 16846151899) (lf 3547567)) (node (lf 87971199107208) (lf 135802505322663) (lf 15369789603) (lf 3375461)) (node (lf 106113677893785) (lf 105015911309471) (lf 139104396091621) (lf 15436144742)) (node (lf 127004935774371) (lf 5436448837) (lf 2023639) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 14362787894) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 1958095) (lf 16980599019)) (node (node (lf 1220629) (lf 16913186940) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 123709890928797) (lf 3522861)) (node (lf 88521223397525) (lf 138001528610971) (lf 127008828350631) (lf 3252619)) (node (lf 15235063971) (lf 811075) (lf 1080995317913600174) (lf 92369446043676))) (node (node (node (lf 92919001325701) (lf 138550948364346) (lf 92919001325701) (lf 92919001325701)) (lf 1053937981860438178) (lf 14698586323) (lf 139105000063196)) (node (lf 117110136316053) (lf 8855301943827497287824) (lf 123710025162911) (lf 3375425)) (node (lf 6375612447) (lf 68723570860061) (lf 15638257833) (lf 3506559)) (node (lf 125905424130211) (lf 125908377182341) (lf 9445818463007429755056) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 1753283) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693858444) (lf 990909030104334484) (lf 17248821441)) (node (lf 118209782145171) (lf 1482805) (lf 141302345375905) (lf 3391829)) (node (lf 18143888220177) (lf 4228341815) (lf 68727060930661) (lf 12886007872)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 2056419) (lf 100067101294636))) (node (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 16040583343) (lf 53332555817045) (lf 3162383)) (node (lf 32437539397651) (lf 1107986125593821334) (lf 13134568226422340206660) (lf 3506533)) (node (lf 106113677861009) (lf 1581121) (lf 139104127590605) (lf 85772107743256)) (node (lf 100617059360931) (lf 14027432133) (lf 16577650871) (lf 12080242740)))) (node (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 12396644407632502292496) (lf 16846119099)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607919) (lf 139103053717709) (lf 3473717)) (node (lf 121506572230805) (lf 1126004372998013082) (lf 9076843046387410583718) (lf 3375485)) (node (lf 1351717) (lf 1859779) (lf 62129856716849) (lf 102265050841116))) (node (node (node (lf 10268844169) (lf 13893107776) (lf 10268844169) (lf 10268844169)) (lf 90673421238059478307651620) (lf 8043744303020015894674) (lf 7449862207)) (node (lf 117110136283269) (lf 3557187603) (lf 53332690051153) (lf 3547567)) (node (lf 10805829787) (lf 35738221912093) (lf 15638241449) (lf 10469212167)) (node (lf 99517413531813) (lf 15503909063) (lf 974899) (lf 11274838056))) (node (node (node (lf 1302673) (lf 15435874371) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 1108007568553951382) (lf 3195139)) (node (lf 7896026205551422750854) (lf 12148162724) (lf 1153045214564843680) (lf 3359067)) (node (lf 53330676293661) (lf 4228309023) (lf 68727060930605) (lf 14228185172)) (node (lf 1368103) (lf 1925325) (lf 1859763) (lf 13892943916))) (node (node (node (lf 14026940553) (lf 16912449615) (lf 14026940553) (lf 14026940553)) (lf 62125695688749) (lf 53332555767837) (lf 3326223)) (node (lf 102815008792731) (lf 3691421721) (lf 13134568226422339960868) (lf 3424615)) (node (lf 8264866511433774596240) (lf 4362575921) (lf 9298240007368016167084) (lf 100065759117336)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 2097398) (lf 123157382692916))))) (node (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 663631) (lf 8389615723)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 139103322218715) (lf 3227943)) (node (lf 981871590655615122) (lf 4362510361) (lf 1044961022799544484) (lf 3375473)) (node (lf 2617548835) (lf 140750441922736) (lf 62129856929895) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 13893058618) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318601250) (lf 15101206673) (lf 1711436586065559612)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 8265136760400524181660) (lf 3326265)) (node (lf 990879889489084564) (lf 35738222026781) (lf 57731273498665) (lf 3506557)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 13577312604388730732592) (lf 14362574876))) (node (node (node (lf 24740957921293) (lf 126456722931776) (lf 24740957921293) (lf 24740957921293)) (lf 97318390243469) (lf 12544200349672429617172) (lf 1720439936224313406)) (node (lf 1237015) (lf 12148170915) (lf 12986944728738332016672) (lf 3342663)) (node (lf 12819095707) (lf 68723570810909) (lf 16040960235) (lf 12080021511)) (node (lf 125905424130181) (lf 15637979273) (lf 811059) (lf 14362673192))) (node (node (node (lf 1695903) (lf 14228774996) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 720660063086346376) (lf 1499191) (lf 6778806307) (lf 3473761)) (node (lf 123705863954585) (lf 106115691372719) (lf 139104127639781) (lf 15301640199)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 974903) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 1712335) (lf 1007707)) (node (node (lf 12013707411) (lf 15302574180) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 139103053766813) (lf 3309867)) (node (lf 51129505521691) (lf 1531963) (lf 108203214755541699262988326) (lf 3482023)) (node (lf 11208532131) (lf 565315) (lf 7584210991) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 6107603027) (lf 139105067180253)) (node (lf 117108525703317) (lf 132504104607889) (lf 1826911) (lf 3522875)) (node (lf 1302559) (lf 68723570860085) (lf 16175145191) (lf 3408255)) (node (lf 55528894275589) (lf 14295801989) (lf 9445818464107210014896) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 120960574963908) (lf 141304224555201)) (node (lf 100615985504407) (lf 12282388627) (lf 141302345474257) (lf 3342667)) (node (lf 8191210140627843104918) (lf 4362592311) (lf 62129722712165) (lf 12482723847)) (node (lf 125906229436549) (lf 127556637982856) (lf 2023651) (lf 131952670539816))) (node (node (node (lf 5435957261) (lf 15034081376) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 14698569883) (lf 3178765)) (node (lf 87971199090824) (lf 855784546461073558) (lf 15504007331) (lf 3391845)) (node (lf 123705863938201) (lf 864796144299262110) (lf 132507057823917) (lf 16107233392)) (node (lf 100617059377319) (lf 6241787981) (lf 2023607) (lf 102266661453876)))) (node (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (lf 1044928033423917192) (lf 1712209) (lf 16980599003)) (node (node (lf 29139004465171) (lf 125359358771296) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 139103322218701) (lf 3178801)) (node (lf 88521223397517) (lf 855786745484361882) (lf 9076870068535266394310) (lf 3449251)) (node (lf 11476983971) (lf 1614019) (lf 1080995317645164718) (lf 94568469331996))) (node (node (node (lf 10268778629) (lf 12885450816) (lf 10268778629) (lf 10268778629)) (lf 1053944579064422562) (lf 14295916691) (lf 140754468831452)) (node (lf 99516339626117) (lf 1466419) (lf 1008928926708908190) (lf 3408193)) (node (lf 6375596059) (lf 35738221977645) (lf 16175145189) (lf 3539327)) (node (lf 99517413499043) (lf 8412670172895966150788) (lf 1007735) (lf 100066832859176))) (node (node (node (lf 774704907479523460) (lf 15033983072) (lf 774704907479523460) (lf 774704907479523460)) (lf 1433647) (lf 120960574849172) (lf 1157563658807279808)) (node (lf 118209782210711) (lf 4094074917) (lf 1153045214564942032) (lf 3424597)) (node (lf 35736342732825) (lf 4228341807) (lf 62129722662989) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1695949) (lf 2056403) (lf 102266124582956))) (node (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 8781505959783715651750) (lf 68725718605909) (lf 3211535)) (node (lf 50029725442067) (lf 1107989974220062870) (lf 13134568226422340206628) (lf 3539301)) (node (lf 123705863905425) (lf 4362592317) (lf 130307497500845) (lf 92369177608216)) (node (lf 127005338427555) (lf 14832771277) (lf 17249001705) (lf 13893009460)))) (node (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 32438747504683) (lf 12396716465226540220432) (lf 1135045110511911098)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 121510330736797) (lf 3522869)) (node (lf 121506572230797) (lf 1126002723126591642) (lf 9076870068535266164902) (lf 3391869)) (node (lf 55528088969251) (lf 1613893) (lf 62129722499121) (lf 105563585773596))) (node (node (node (lf 11342585993) (lf 116561118134336) (lf 11342585993) (lf 11342585993)) (lf 90673421184014633310388236) (lf 1744981) (lf 1720442135784570974)) (node (lf 6641530511650192507012) (lf 3959873587) (lf 53332690018385) (lf 3178821)) (node (lf 10805829783) (lf 68723839311917) (lf 1974505) (lf 10470088732)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 1007715) (lf 13087604776))) (node (node (node (lf 1433745) (lf 15436636262) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 1108003719927611542) (lf 3227907)) (node (lf 1253401) (lf 12148162708) (lf 1153045214430625952) (lf 3490139)) (node (lf 53330676293657) (lf 96111964126363120197550110) (lf 68726792429613) (lf 1753095)) (node (lf 56627600613411) (lf 1794255) (lf 1728691) (lf 116559775957036))) (node (node (node (lf 11879587985) (lf 16913129596) (lf 11879587985) (lf 11879587985)) (lf 62125695688745) (lf 68725987057693) (lf 3490077)) (node (lf 102814874558611) (lf 4362526761) (lf 130307766132901) (lf 3457383)) (node (lf 8265006124671624773784) (lf 11806208975238779502624) (lf 8855504637150434525356) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 2015464) (lf 125356405981236))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb407246b1823a1ac2502c58b1407138c2864a019342189a4d4c5f1077a145a1afc3bd13510c7632085a304fe18fc2d18139051e0c741af465d8cba00024b1c03b12c51abe35e86ae8d531cb4354492f80fe24ba4ffc5c709ed233e39688ce85330aa414c806a93fb08ac18c49fb8c360c624fcc22d033527de257845893eb17d406b82f293e70014062440187fe100412847178e2e189a4f8c0d308b527be02080ee93db186c117831893d706a445049e9868e0cbc3ce49e7820e0c6a4f2c05f00ba0dca230c0d1096a116e22d85d108c1278e30286268cf717c41de8460863b19ec02d4317863a176418b49e183521f924efc5730b610ede1cb83b68193027c06480e893bb033422e494f85e60bc4067894e87f7008c06243f787f60fdc1e549db8bbe11724ecc0ab01dd275e1b4836700d527560d681a50f9524a6155892893a7034c07649d1807602124e7c55f0aba2282256c4eb0a2d12a625683db09512736257845c939706c4115824c939308ac0cd49c785760cbc16c49c58c0a190a32cc7190cb20002360c7150d81270e02082189383181431149bf88be118421c84b681cb01e400d80e5008526f614f83868d9f182c23f862687ab1b3c1ea49bb8bfe26e62fe89b78a7e195a4dac5d1089d24b617a82f304e224b249fc32f127d26ce17089b18bbe114a4d7c5c30b8e18a44d6c6f309ed26ae2a189a980820f3a4d3c5871169269623d8440934714fc30049a18b8211024cfc6290e2f1c5c220499d8caa17f24cdc62511da169a1b2c36501fa0c5a34bc2a5052e01aa149c2930d2e016a4ccc159099124de31186f3926e1bca4cbc5550c4919de33b805a932b138c2854993816a0b7a45cc8b905b1264605d82de931f14c42fc498d81a603aa4c5c5cd131319342fd48bf8bb21734006808b117e0bd413882f2930f056404c847d099211042cf85c509ed26160e282dc917b192445e498381aa0bd2366c6cd07a92606069845e8cd3024c334497f89c6156427b444389f21714221497d8c9a18da4bdc0d305e525e60f582f08d37175c1d4844e8cd3051408443b18762141a333c69b0d3a199c33487230de618a42df84f691a30b0c17a416782ce23424bbc0d305e9060e2f585310305255e30583550bce255c312497589ee16fc31241db8bc20c8421a81da8e0b0c6418b861d03b7051408341d383a600140ed46b1811a11ac083467b8cf61c1435849738a76071c10b49718166114a364c2af053a01aa32dc65b0d920f524b7c4e309ed231e30286248c8f0aec19782d9118e1892137c5470b2a09d4137831883070ef44a185db0a3905fe0bf805d0305191632385b70c890c46308831092db17342ff47178e461b5e38b86d692c70a7c4b1467f8cfe01ac07e836d063519fe114867e92d7162c2d046cb8d960f5233fc36b063119ae335867e92d30c9441a4967838a0b824b2c2c305bd258e0d8821292c308ac18f495f894225762198450926b0d8c49a494b827a0c6c18f814112950a5614a806a92b7150c30049598a7e17e24abc64312ab238c38e49038432063c10d46f992061be24a9c36105e525462a1894c929f07bc035494d8bde17fa19bc33706761faa4a5c26d00d524f6019893c85c706dc1714949836e0b724a3c2f90f6d251617c881292870ef42f8845e928318142af8624927f182c313493d8bfe24ee2f585ed077d24e62e6831a8d2709043498624926f1c3c3924403875a141a127c92b00250166126824f0806016249ac36500d51b66379870f0db11a06340836705ef174c17b493383d60b3417749318cfe1bac393492f84ce24b60a0806a8d030d9c177466d8cda1a02349c7250e1e1a4a495c39707320f3a494c29b00d5249e38486ef8e421bba492c1b305b9248e16382dc924310d422843f587a20f3c1fa83b68d231c84348491f8592247605082de8547247414f82a3109124763ec82ad0fd1246e29c85fe8d171c6c34544fb89c613ea48cc2c505b921464288012922f192c30048238c9a1802378c7170de11d464118751002524560e282e4922705e407649118bda17fa487c7f10c9a2012486c5ef0bf91cae395837e9217238c371490985920b7a483c0b50ba60b7a482c5ed0bf9240e396870692030d5432148ff8b1a161c47ec05b07aa19dc38d86ca91f70f9c25548f985e20bd40a480da91ef174c17048f589261142374c6eb0dd123ce280845291e3130c38fc71f0e421b92477c43308bd23b6462870891d7168c31f88e991c61c1a46bc2c901520b7a395c8d70e551bf638b86fc91cf14ec28248e58a4617fa471c72d0e55238605e82e491bf0b0c17948dd8c32178246dc58b0b451a8e38b86a291b310d42f048d78e5a1ad234fc66d0d3d1c462e586270e221cb438e48d5814610dc22848d38906189a468c17700d5233e38885ca919b02ec171467d8d8e199602d86650cf9232e0cb8202919305a40bd806a918f22cc39146db8cd61b6a462c7210e3d230e37688c18e5a1be2350c72d0d4122fe00981ff01160bd245ec5410bf522ee0898111009203d407986618002016c32e871b0ced197e00086610cbd22e634e88b78e1e1bca35dc66d0d751b5639086d4916b00041ea865f0e2a1b32459c6670d3522c630586248d2f19d438c8696915f064411a83e587ca004a0f2c1e50b1a1432456c3ad089d22ae17c83010ef5) (ReplayFast.packedGroup 6 0x218c3b885ff0a62229c2c585e509c629dc0ee850d0df6230433c86ef0e0e1ccc53484f70b4a29cc31f855708360d5c5184a778bde17fc29888a709c60b0c17882f5069603545398a3f05be1cbc01186ef0e2613dc0db85590fd529d60ce8a3e94e7290451b88a694e31e4c184880494df293c4514a6d8b16179431f4a6b877a1482534c54f09ca13da533c42f08ea1102532c5890a9e168a531c3590c8523ae294858b11d523a6032805d05691d5e47485a281af001c3ab4009942e002418480d686d30e341c483690d2d25fe3ea881912fe206a530c5ef0bf528ae41e8a2a94bf148443b4a0f800e283a4f0c1a513c129761a883530cc529262f789589453138c29384f681af035c50b8a49121a1fb440485ab945216aa516c7f71459296e0d384f694b30bc417a814914af022c06d4a5590220044003800f0e19035e50b80090c9a192406b830b1091035e50b800901ae19341858820947309c40c781fe81af193450b8a491012243c51c88410c9a211c2948a4f01ae2112529c1a70ab213dc528c9270b45035e2c582c30bde193451f82df033a008c06b8a410696237c17880d5031e1c0a06bc4e30bca17bc325872f0e661bbc33c84f70a1614342a683b903ba18d417a85d70c2e035c25b8458949f17bc48d4a4d814a1c0a525c465013211f42204a4986160022523c27103fd2916275852d0a09290e0068005018129063088a34947f0b0c16e40098efa0024486864d060a1e02004c77d0ef600244864a3d8dde1c2446d40098efa1dfc32687810c220d343268649147a1e043c8828d058617bc284858b0a5228d439986830b4615342ff85390f1a15643bc82dd036e0b7c31a81c900121c3a51ec5ef146e1e3a51dc5890d5528e62f78a378a6217fa51ac5e50b16190250bca1706061e4a519c5ed12b124e61c68939071128c625884b311f9285e4c38303142d0a1614280470481282e4338a1d141528be00786dc945b004400780070dfd28ae008800f000e1c0a514c6370c66176439d838d04920b7239dc6330c2e18dc2bc856b107a2874008873a944f162c4234a1785ce1e0432685ab0f0a285a508c827143a284250bca1d142d289616480a505bd288e29885189443106447e4a1f8772116a50ec6330c6e185430b8579000d286e29785fa9433238c3204a178c6618dc30a86170af22856008800f0e1d284e1de83cc942318cc31b86150c2e15e4008800f0ea1283e008800f0dbd283649e85fc941718cc31b86150c2e15e43abc0110ead2826326864b1085281e48288948cc3087c33049ed834e25fa4c3c2ff06021dda49ec5eb0bda2242110c221062116ae32686370c66262c1c4838d0b5624e613383731257017415848cb828a024c06e48bf809e0932432c5d708a1084e165822b036207ac0cd85cf05ea0bc4067836b00d600ec150821290c30d8442f8385052e1a5c067885a90bf0a7c1c2485b85960bbc17985cd0be60c6411581fe90af08ac4fd801090ab0b4c4f6800e90a3109c042484d8c3a11c241cc2d305a20f8a406c3a90842124420247f381fa0db418b47db852e0a943c147bf8ba624e23d0c7cb0aaa1f3a3c1c93500d603f418b410388d61874081876585a20c7a3aec5d708a51d662ef84548a3f1e540d487aa820718741f1810305a60c7a28dc51b0b9e147a081c10307c51d5e007871a8e93177c1688745872e11522b7c251049a15942b78011000e075a39fc83d045e001c41e822b045e1cee00787028013002445f46478c16191a396c06112551c86208893c80271dbc00947158eca1c52389c7730e251c3e39d870e8e1b1d3438647038eaa1c0a37fc7490dfd1c6e3ae88508dd71d8437546e18eda1b8236fc73f0dbd1b763b486dc8d971d0c36546c58e8a1b121f4c75907d10e6601983988b5309d42d4442b882210aa38cc03111950efe20883be8d671d6435943bb88120e441dd43e98eae0fa2008c01107d1001e00383e8801f003c1f4401390c2004a38ac85700251c4e43280128e1f1e0c009470d901a004a381c83900251bfe3f980128dd7215400946e190be004a36fc7a100251b7642d80128d971efc00946c58fb6004a359c84d00250f8e1f1801287330e64009439b8736004a1ecc3d900250e5e1cb8012873b0e7400940018d660002353c6b30d4d1a2635986888ce71b8433946878e2a1a1a35ec7150d891aae38d86ca8cbb1c6c32e46718e3619c202dc71900b5063635e818c8d2b1af434a45cb8e42172a342c7210d5519d6375867482771bac09d46838e1e1c3233cc70f0dfd1516396854488cf1cb423345cb8e26172a2a2c7030a89119e36e84668ceb1b7c233418d8d0a063209dc6830275016e33a805a8cc719e402d40018cc600022d4c5470b5216524a5c465130d22ee19888ba917f003c45f467f859619fa137c41504dd24ae033894a87eb24ac1fa493d873224f20f2c5e903c903260b080c883cf00a40f3441f880e107a1d3c38f074d0e961c783a4877700ac1dd441d880e10724a4c6511345237e2f788de92770b1c4a4442b873224ea021c02d0085103e207842a81b700bc06d40dd805e037206cc02f01b1232e13588ca840300c410041ff806207fa0fec03103f9080e0188202896f104c25b443d873610f22c9c4150b25165620a85948b2f10542cb44b9882612e21dfc399077d166620a859881cb)) (q (ReplayFast.packedGroup 6 0x29e437686f111c61c2c18e444188821b92576caed12991c7e38f862a95f7117417a8271029a0dba57cc52f0bfd265629285e50b162652502c52514092bde05a81cb14952bb62f7891d106a28dc29c8543106220bc3dc855515d92bd625d865695e714c4578c5eb0bfd2a16379862a905311cc48e8835150a20b423d847f105620a43ce843301761142542c65515092bbe23f89e295db0a3429189df15b7162c5684a7989ee06740d48a3f0fdd294e34b8386923b299c48e475181621d424fac45b08be26fc2ef814d13e924762ff852314f219244198a371062162c56d88210a8614e43dc882f051a0c2c18282ff09c61dfc3f788070586247452987d695d706f416e466f80b619bc026491d85ba072449d891d0ea129fe2a78a7e95d310cc2274ae78b1628d4322860d14612b9605682de95c702cc229801f01d52b86307863e95bb0ebc2274971875e25c2510c41b144128a60d48a28943717ac50d46f98df2169253ccadd0f72150c53c4adf8c2e122c319498f8bd6263a56ecadb1042243417f8806942328443eb44418daa110256dcaa110552b664b586f98df2142a56bc6f10e1625aa56ac17105560e32550c5ed150719342fe4a7994ce17ea53bc5390a0529d652388de94e7124c3258632839b06e40e683e494970b844d982c9058e292a533c5ed105529362ef845094970ed41cb4a2d900e182c40f49fd86760ca43f749df86522a0a4d3c0ed01d605ac06249538a8617fa35cc6830d71218e4108335152e0ccc3cf8771949a1f62380c6c307751b9e516830514f5154e13585528b930b444fe4553832e08d20c6c18d0aa5110e0de891884bb06f451f418d831a281c32a8a7883bf0b2c4a9419f921a207a0c6c9df103e17bc0c688a90a821f44185884b0ca617f20c6ca7714e6277c40f889d08fa056423280990a4621f4431877109c6150c3e88309100a29d42c585e503be106420d819f098612c425986e30e021bec37e86d50dde110c3988a4b14d217242e0843107aa28c451a800103c209740c646e38a1a142c0f0867c833f11f423280990dc61b9446086d50dde111c5258a670862067a0efc52309921b8c37388c10d06143410585a4833f138c1d183a103be0eec361865d033e06220efc50f0a16077c4d3467d8cfa0eea4efc3030aa7150c3e8413f827e0362212c55315410aa6154842513bd2b4e1d685070bb6114a554c6050a4614e4298882f1062155427186230e3a1c8c39288c10de21a0c55484f695a3231c567c8ed0b452a16482882a95070cec19f83410fde1f5c3ce8a83039206dc3a88a8512112b3616182df147e06dc54f4acb9586157c564c8b70e4a1892563c62511da1682552c09909062a944694ac5854e0e32561c55f14b52b062f685f8957f1574143899a957b072c0e781bb15692aee16f82e505920b1c0e581cf0d892ae62f6891a933b267444c4ab7933a1f8a55ac797144a1b12551c7ad016e2a8a559c79b016e1c32558c46508f62a943114aaf85860b82556c3030616202247fc5a70b46106c20c88fe955711ec31187230dae1bc45554a4d858628fc16f8023036e2932555c2c3147e0b7c0ce809509ee17144d24aa98b1617942d182070a192a9e298880094c70b0c51f82df039206dc531413581f204d2552c7230dae111a551c7ad014a1b82550c4e514b52a7e05b80a50e35234e305833511a51b3636686bd07752a763458676953717cc27781f90a312a0e16e82e505920b1c5414a9983960b72221c6ef0daa0e8c0d58442952f0ca419787f0952b0d543204a938f52029405b8714890312042ad862295230b0c4b282dd039e072c0dd86c5014a1e5a547c2c90e192a36368841c950f139c54345878b0e142a0c4ca690312155c3554a2f90fe0044003800f0e25035e43380d6942b185c30a8785000e28522b6c56d145d2a2e5158571109115b62b6857510f60044003800f002528be45088730ae200440038a2e8e771cec3ec4a89850e0a343ec435b86ba0d6c33b4a87833e13da542c0a5150702dc3a84a158f0a185430b8a148b57169c2d5841b0ced2a0605280b70e1d29f61c982bf10150fbe203840d0b490fb61f783ed088d0e761cd839d0bc1131e203840b098d298e052801294770d2c51a44759012193c40b4135885e11d42588466826704cc09a864287270e4c1ca88ce930f18442598a628b57169c2d1841914750d5e30883570b1e19020c4ca6909fa0e84355400980121f440c485ab130e1eda53dc7c314f916ae0c487b714f61eec2d5877705fa1ed253dc64d130e1eea4acc0b70d13072417241898bde06243e7864912b1062653d87b50f8a2434161864d0f7218443dd85ef05ce1ef43e08a3712361f343e58525142e162c2f284e30e5e1ccc37786790a1614341dd81dd0d8e1af417882f50d1205241b7825703ce06240c385cb09ee29a42178a7f8aae1b3253dca7b0eed29f60038011001e1b2a53dc94b060e1eea50bc34d1481252e326890c8013285c004881f0bde252c4548a718a7e17fa4a5c81f106a252c5384a778a62229a4a5c88b12962432539c5391145252e16185ef0f2629dc13c8287051a1fac4258655147e0b7c1c2889d033a072c0e481b70696228c389852b014a1ec4539872f0e6a1b5437786e9129529de3c98a7714f30c2c4254a7794de14ac53a88950caa227430885ef10fa) (q (ReplayFast.packedGroup 6 0x2d024c0c5f51301218e4ef88628e5b017439649838bea260a5a9c5f517452c7e5af8b52953f02ec54f4a81815a2a02428c61b163d10ae019842a877f00cc1df4587809e2142000c42f086200042c34bbf832e07fa2c3c6c707aa0eec2c34bbd811603b24b9c03512e6086c13282029777233c3764bb987ea2ede05881c305c108be117831e976b17342e98318976715ac3184bb18de618a25d2c5410ca2180256bc05d0076167e06e80ec890b12142488010828b167c0a2454585561512505c36105960bc233ec58b0a4a2ea447c86ed0de2106c460870b132a282c33e46cd89621b32505c55904fa168a493ca0b0fbd23e62ac8ad717510b5e38f88f8841b0b2c0f7836b05e1082e1a58b0e84132eac5d282d70f6a0c2c2f785ff0bfa148c29c8aa7121e1ffc2f2858b0aaa082459e86fb11821bbc3838b5b041a168a104c555041608242d1892716b50b5e18482d717432bcc3e642d786120b5c3e5894b95721f1a16bc58b0bca0c2406f8b2b05ae23044718b3d132a07741dc8ba112961f425d0c58b0bca17bc3028ba1146a12bc3e3834b175f0bc45d6c5df08b10b5e279830901be2cac2cd86ed0e3a252c3e887a105ae2d6a5d5c0df0de92ea60d6855916b12e9606f86f517490b5e16b88c6974f0e1c1c4829b16292e965d287ed06061ed25d2c2fd06121eda412c7cb0ffe0bec40c44eb800a006c41280250436141c13284eb040525564aa8a40974710ec06a8462966b0bd40a482f091572cd445587809743181431f4b9f902e0c0442148b98ab206b445c8b58973b0d140d682d8973710dc5cc85df05c12e660d981c307352a162298451073e11cc54284f48e3f00bc01882f48993056423f871f09912c8610a8b2105652b262aa8ac916b525e61668978972f022c1794b9596221fea5c9cb110dd52e4644280db95722202049c09301b52e3e55c888c971b17942c585550a4a2c4c2d1834b0e0e0bc446081dd16792e2e2aa847b0b4623b43114b8987f2103a220c15d08fa1102589c6050aaa2c4a5c3c91913bd2e165128b750e2a2496163892496eb02dc5ba4b83962221025bfcb7f0afd2e06588889496ff0f9c2534b7d962220525bdc55515a12b3656687de96f31864162831a96ef1e6c5128b73058e1c345598b7583860b925b9c79b144a0b7416f81b315652dc6588889296df2274324889a96db11fc3ba482f87fa0eda37ac951105d1b6e2aa8b5b0dea1bc436d872313412dae2aa8afd16b52da648d888496cf1e9c55c87aa96cb246c44b4b6396c6194c32688a896c72124324884a96bf194432a8848969322943298846905f2d5c417854312222d2259fc38504ee2c52417c82f167e070c0d9854316bd2d8641f864d11152d7e2ff85ed1102235c3754b3b8e06194c0094b3388a2113c0548396905f2cfc0de81c512b606742a185ff0bda2ccc5af8b3b1082194c2f6893d111a223c3f0889308f62d6c4e7882e96bf17fc2f688950c9a21025aec69f138d2d6e2aa8b5886b7179c1ad86770966190a5acc4e30a4a13da220c441098522ae455877c967f2cfc5abcb110f112d1e2aa8605168d2d562f28a04967f150c59f85fe96a7210c329889a96a320fc3298888969f210414487e0969b15743ea4b478c462cde2f28b46966b2cd459b8808966b0c1c59a4b4b8bda21025a4c81505fa1fea59fc5ed0bde205417e85ed167d2d1e2c58b458e3a230459e4b439082194c4494b3f8ba62cfa5a0c2bf06aa0baa59fc2dd0ff52cf627185250a192cee4e0884096731e24440846511192cde3f882fd0f012cd645587ec966717bc2f6881506021e222cec5430082086a2a2c03f04350516510859d0a89036e0a280da96631c94341871d11c614942c5896b097e18fa597c2cd03f20bd2596c0e9003603b250cc6050bca162c4638ad10e3a0de450c49ff8de227fc16c4b2b96521eec183877696530c141848780928f2c9c4a387ba964f0c14592c2fb10112c8e16683988007000c00681d69643085403d8216941f0d1c19c884a93070b3c4c147a38f46283a17bc5330bfd0bbe17b82ee963f186430e8a2e963b09b4138819a935b06ec49149a19342188a35fc0d30bea23ba32cc9ad12810e9632c86bf07492c6e12d84c9098601cc09c8662963306a427e4b17894615c431a423784aa09342b28236962b05c40b1806a962714943f74aa98caa05cc1c64a678aaa231a4e0c6550c0124760a580d892171954482482f8de22702414c6431216130a3abc7570c811fbe51a858b0ead0c7618e8807123a20d458987b90fde2084302834f14ce148c29f85390a6220cc4178831051a28d42c585550ead1fbe58987b9063a201c48e88350bce299c291853f0a7214c4419882f106215540f1858b09c62aa428686fb0dde13dc0d488290fdd299e53385fe962720ac588c5ed12a52c3e4718a34961b255451a4b0b8a662bc2584c53b0bfd2c1e0b680af01d12c162e88452960717ac29685fe8a6f194429b860092df15540d4896e94a705c40b189d714a52c0629d85fa93831c8c4e04aff8b7e188a57ec6f10e46231a15ec2bd0cb92bb6294858d0b49181e2a886070c4929e62c7858911f923c64788626904b006c0118216863b0c74419874f8bde29c218ec82b15da17bc2ff8523123a20d430285ef05ce1d3c4128ab912a614c441787b910621554271858b0bca) (ReplayFast.packedGroup 6 0x4b406185a906d60c54035826f1536148417a80e3078602122d4c5f303f20bc20fbca13001608ac12587db04a207dc277838d070a16a45114bc788021292509c00b000a060c11587db131e092c12681b70ade2f0408f8251105e05cc0b681711712010c5098bc6979b08243bb4bc78ff62c9e3e389eb86121e224e4c22b0496094400580050306258442b48bf92c20c62428cb270fe20bfc3f64083849608ac00580050306020c4e4825304a206dc0d88299117e1fcc30c881f100a0bec3e84083801600140c1822b0496020c5e48851139609343e8818f036e20144f589fb177717bc5054a2f8a5628f45144a238bd6288a4f5c24b001600140c18083179208ac428824d036e272c51787d090a3001400581830456092c0418bc905a21f6c12489eb0fa20a5407e8317063e24bc4288b7387fe04a24f5c84b060a201416882dc8107020c4f54a8d9182238c4ca8a6d077227da517c84b060a20124f5c24b0456094c128800b036e20140d887d10fb60c1442545198a62146428e8269077a10f42f085958c361652041c6190c6a08ac005824b04a21f6c30c825303620b4418c8267056a020c03d831f028e065408f800503062f0400684a3076e00442a583710b2e17bc2f08a13087925de2f7897693932f24517465b8cb62a32125c00b000a060c02a824b10ad263e0f689c8919b162c5bd42958016272c15082948bb70944126854d033a13da226c7cf13d6200a224c605146a1fbc397828d0dde2d6c422411f978e002c168822b023e175c18c85db049611340c78bd5063e051c2248251119a14c44c785a90a312336005800503060b444668bcd17aa047c2eb822b063222fc1258bc1089a06742168b7306c22eea5eec1e3168d2f6e5ed88489777067444a8605112620543fd888f11222d6c2f382b909c62eea5edc2ff10392f663e587cf16261f32224c92f04ce01ac03d808308920f4e1e983cd0a620efa226cbc7023e176c168822b0bae0c64125831f028e2f54005824d163a24bc035807b010617fc29883bf079a1126226844902592f060dc8bc104a52f5e401828d0f6922fe168822b06320c7c0a3824b001600140c18299117e15ba5eac433023d2f062b48bc0849708ac005800503060b4402a804f002224d427887650c36051c33f8371163a09d4125854a917f08ac005800503060b440d889cb117e015400884f10eca2c740a3806a96e7225444987fb111e22445b98840979b002c00281830c32128431a8bc98af215ac0084bc78ba2047a2b7c2510ae615ba466c1b711992f062bb80108f07224c2aa888e823f08ac005800503060b443c1801110ae13c43b2861b028e17842f78961023e25fc0db89cb0bda17bc3e3881505f61fea5dac7b50f761f2c3e887cf0f9a2dce19d8b6a823f047c08d845092c3099c4b04a2d945a2acc44f852911412ace293852b114928b63e587cf0a4a1f324fdc2fb103d25fe11582d100162c7412689618fb60dc249cc765002123ee2aa84fc8f070ea424f844e83ef063c0cb81f7117e1e0a41cc63107fe18ca23ac2c505bd0d961ee88fa8307040430e883912c10366147827f0815014608580511026235c05d8bcd05be177c547802708a501465e3881d02161d344088a25179a06745e082df16e602dc0568ab30f6e27ec0c889ad032a063c3ea8819050e156449c836501b228b40c1881708ea186c30e8bc914aa25fc18b812900a224d24bfc3150caa0e2223ac81706ca2f1c40e837506320c7c1a586b1020211d440f8605087e25fc2f0890b087911d623a863292ff14ac3f785eb1035060e1b28819178e207429587d50ab20a1c21f8bb5069625fc18f86b102022f543f7881b0bd617840c1843c97ab181440f8bd38c9a18ca0c1c7ef0306206a4bfc8190faa15642e6897e976b2f1c40e88190faa156418c8bb512ff180c30c881f102a11ec4bf8622945b2c5408a899f86c60c5a49cc10b144a2f0416f8ab3135a20645b987b7178e20745e680b713f61f54056877d012a201c516893902e6048440b8465133e207c31985cd0bf924e65e3881d021628945e68bc105be2dcc3db80ad0efa02dc4fd87d5156626b440c8a2d1271267e199852b0ab2182c4cf4a2d900e14ac2ac809517a61194326881f145a0ccc4cfc47b159617144cf4bd38caa205a5e0c10b144a2f3454781c3039e20640e487d5058a201c5e7864d103e28b41998bc117a32bcc40d4bcf8ba617f25e6c2e505ba0b1c5594bcb8abe069c3494a8f858e2a3a4d0c6d5118a26825e4c489093229525e3c653146620525e2c90510291d9630d876494d7127c2468a5493f702940db870c93bb1874080831a8a9315244fd497f8e461c94378868312fe168c2c28a6a887710ec4ee4bc3869e20625e0c4e30f6e1f542938aca97472cd4178819b04da0dba30fc39d07ca0f8c30f4b31836e072438949c985a213bc0d889c8945f15cc2b28a2e909b04044264b1b8bb6140a53cc5d315c91b362f28b308b070e4436642138016084a17bc5f305ed146e20884150a3515f62be83dd0b050516203814491ff0fbc47f44c7898e2c6a518c40d14f128862038a2091d71794475440b881628c2366c40b0d9925be294896e874b0e3c1d2499d927a2672576c2050011215e1688856925b1c7c49646cf866a1b3a309c27f15d904d630981348e930b4c3a44b418bce)))) (q (q (ReplayFast.packedGroup 6 0x20ec3a9861905a2166c27882330eca0c6407e834b052a0dc42a58257163a15342b3819d108a2d6429282010dda23e4145812991c604a215ac00b0bda0944420819b8c9a066a128c5ed10d504065c08b0b12a617b443589530bde17442e7837505a2166c0808251036a060c58e85750ace0dc4008814d091e2132080c0850c320b443df8319020206440cb82330462004441c85f7164109460428953085617b42f785d10b9e0dd430c8299124a0b442cd8005062a18d4319854d0bee0edc227845107fa02bc2bf82330eca03f41b88b1d033a094c15a8250876f166c41783cb07ea01f45c443158b360a5404289530bda17bc2e783750c32249416884a3091e004411987650a9603f42a68371163a0674129893d056b0dd42c58b590a4a1bc43858b4f0b45060e27681828533192c24d8632852b09d42cb42538ffe0be440c425190020c1c3c7424b810a186416880110202123c18f8635032e08c40fb857e840315645d4852514a107de0da853b1641066e56a8935174d060e0da88e682531064573411f966a083403540c38a6226a2042caf301070214100808304560214005824b02521fcc12883dd0b260c5414c800503062f0414a81f7001608ac002818304962f0404287f3052a04a41288299023e0f742c9831503360d2c2e485d505a200340ce8253056a20bc1ff83f900be01ec03f812d0186216c06983d283ef09e45168621176a07dc2248305076e1ffa224c58703ed0ede4008555074728f45ac41f7908a211c42481f70fe10a66005822b049604a404287f304a2066c1a585c90b9a0b44126818f05e1094614c857304a1066e125822b010a1fcc14a812907ba020c005800503062f042c98315033608060db8a3e833718841008bb5033615341288279074621144238b1310910e8e2c38555060a1ffa100c19d089a093413c82010a3224e20cdca2d0c422ed40cd83a3114222944018a2906762bf218ac3610629066e42384491091021609483dd023e002c002822b049600340cd87db04a20934200857307f206dc2c98315126a05c4042812d007a030a18ac22b0496002c3ed824d031e2cfa0cdc1290106002c00281830456092c5e0819b062a0edc497854703620a5412980fd16e5151e0058315049600140c1822b1782020c094819b0a8e15cc12981b7128e1ed22a3c3b704f20d2c5ec43b78456272c12887bb0ae6151a18ac19b0252020c310800b000a060c115824b17820c5c07e82950f761edc1a7820104a209342b9856e840309e414c8bd8833708ac005819b062a080418b80fd05322f6a18ac22b04960c541264201801604a4115824b0402094c18ac1b710a10806102857311d225820cdc205001608ac12582d10b3621440db824d11d208040cd85d5117d0bb623d846513410806132820083ef15545174129801600140c1822b0496004442b84f10eca186c07e81f704a2152c14c82670b2e07dc115800b000a060c008876501fa04a44e441f7849608ac0058005030600443b280fd052a215c1a5808317820edc33f82ed0f961eec3ed81f7049a1f340ce88b285db092c115800b062a06dc12687db05a208ac0058005030600442788315036e066c42b824b049a09e43b280fd076e19fc5e08083108a25fc16881f905da2e344234315849608ac0058005030600443b280fd052a15941db867f12ea2f0449c831492eb002c00281830456092c5e08a2d0a5607dc4224939833a09343ed884503521fc218ac67f076e153400580050306215c1a580830456092c5e089390fe20c542248846927319fc005800503060044125822b0eca03f414a88570696020c08f8bc10fb607dc1b0882512720bec3fc88011552078c3fe847b168d24e640d88b396b6181458786ec8cff0edc0058005030600442b2824b04561d9407e829510ae21243e787db06c2093440e81b70b2b0bec40143b7801600140c180110aca0edc125822b0eca03f414a87cf01062f04450854d0b2a200c18a833b114a2bf45144595849608ac0058005030600443b280fd10ae13c40db8a6312fd161e18282ff1006298c40e43b7801600140c180110aca092c115876501fa0a5442b84f11782020c1db854702520c543da81b712fd151e1ba86210a8e15be0ce81b71769151e1a5822b049a09e45ec43b78106002c0028183002215942a6824b04561d9407e829510ae0d2c2788bc105a20a345798a2d076e066c58e8201147e0e8c28cc3c3060a2c4c3ff43c3913e06a440043a386ea0e8a1dbc24b0456002c002818300221d9407e8295178215945798a2d01060dd42a68857069606740db83a388920c1440041ab8a5606ac1d188fa856b09340cd826505690c5609481f7131e251a137c69d116622dc3918974825313bc08f800b000a060c11582d1001a1fcc0fc85f302520a6428c412b876e0f4a094c00b000a060c11582d109de07e40cd81b7131e092c2b782510be604a41de852104de165413a82f0825304a41e182d1045613bc0fc819b036e17cc3f9811f0496002c0028183001a10f42f085a906d60c54035812b02d6030a1e1c22b001600140c18401023224e2094c22b049609442f981f909de020c310811f001600140c1812908022f1c008861b0a8e19fc54d8521078a161a094c00b000a060c11582d109de07e40cd81b7131e092c2b782510be61fcc08f800d0252) (q (ReplayFast.packedGroup 6 0x50c07349818bbe21bc4c04181828206041b74a398366070c38a4a2f8366070c38147458366070c38d463987361d122dfc5bf0c72143250ec8df14722342509c2cb07c2291c1794a0f85960c64178892d84d62efa092c161024900b6016892c821304240a3812493eb02c438149e183921c524ebc2c30e3e18644b289d5814202c41ce49c981561bfa4dfc0530e3525ee057897a935317cc5974337866e201419f87d2931f27f419c880492ff1864318497b813e02ac38d497581fe04924afc0bb12bd14be297864914c1258605480bd0739253e420893586161f1a459c2ef0ff521ce0038011126914860ba816500d50bbe17785e30bf90bbe45983750a42178c3268af30f3a20d447c8873129e0bbc2f28b488fe70bcc20a867f007a03b2177c65501a61e8c0198939063a194c2ff8b11078a03b4075817502ca0e0420a8383012a01ac177886f04d60084011824d0fe5253e2f288a68fe71fcc32389cf0aaa1f9249cc0d303bd24d6007870e8db3001c00780110db911162dd85b909ea1b64222492f875e114a0c0c05f030124a601e8928925b00f4035492982d603ba48ecacf0c4922ce45984ad895a23e62f285e7103523ce2f3880891d3179c40a48b392a222ca087c10f0625239e46289e2919b25dc28989809193027c38148bf860a1f3243fc0d310fe2442459caf30bca1f34182884690ff10cc35f8ae30a2621bc4bb4873957220d62f288908f3b17943c7433985aa0ce454b833b10410ce641a884a864721cc19c83230f3921ee44a832f105520d6191883490ef20fc19d888a90e72084196879e90df0b3c591486b865a1ec2433c007001e00443754861801e001c008871483a3001c0e843b3876a0ecc42bc3e910ab003c0088396909b003c00880070dc120f627685e0905f21242b18a8a904f00bc019845e902300bc01882ee8f7f1efc1b447f7893a28aa3f9c9d513c21eca3eec91d08b104061d68b1b1159019e0338100810b019c042408380ce020a3edc06712511f0e0338bc8890b019c24247bf80ce294a3d1c06713e91e160338b1486d3019c1b4400780ce001a007c067001d1d960338a1c8d93019c42a469780ce1a5a109c06704251ace03387da8023019c00846b180ce218233fc06713ad19f6033894e8b9f019c49645c980ce26fa2c3c0670d91059e03381668ae7019c464446b80ce24d2035c06700d50426092812d08d604222b7c33710960d143ec4567941e1ec419d879e8a8f2eec18e45218bca12b4184851b8f9a14665888890895b14c42f185fe882b0e041794413957222421fcc5b907f1104629584f687f315642958a5a87c30b2c17a43df858626121ebc6ef17510dc63268630862b192c2fe42518d0e2972125c5f5059625ea119c1c30a2d08362f68b0880cf21ac588806683fb1494466406780ce1f0a0fbc28907f107ae2ae86248337078c5024129815a2592033c0670fee0c2417d8785102221ac208841313e1047e3958a4080d302d42ff8a4b11e606ec0e784370735019e08f883d04a208140cd87dd00ce21fc19f831500d20b0c51f86050465019e128820500d2019c0f581fd058628fc4d682df039e04a2033c19b023e20f41288205062a0f841eb81f70b3615fc0348067058628fc16f802303aa06440c782f106de186418f86b10c6907f608f83151079066e08f883d062a10442098a3f0336092a08fc1fd041a047c40883710c9a21fc3028251040a0b0c0348a3f04672594011823303d626b4094c1ff025108ce0ce81f70822105443981d51592063c0ca8a5e841b047c40883710c9a21fc1028a3f12ca008c0fe87dd04660ccc0ea831d031e2eea0fec11f1022259451f82c306e2193443f86050caa21bc0fb841108262a641258873123e02a45a9852b0aaa219c59c8aaa823f0814173820d03fa0dc42f3864d10fe07dc294858b03c60f7c3ee82870aba0ccc2d1831d0e0e0b14460811f167a21ca1efc1e303fa0dc432a886f0c9a21fc0fb83df07c20f5c25682dd05be2a641258873015202945a3886708fa1e8a256c3df07c20f5c16282c70592209c125833505ca1e8c1818a8083fb0b9c1b8864d10fe094410281f7082201a420a84ad0bba0b1c16481fd0d66148443b84490fba0c0c12587850a2f02c417244ad85ce081410683710c9a21fc30281f708921f7454c82dd10e6067456444498b1614a414383f98aba2b421dbc0ad05c90dc6482886a83d714b40f5420d90ee14c4106435d867e2b2a18ac2ff10210ad62fa897a85330b14572429581762592125c1b703921aca119c3df07c20f5c1a283490fee1e8c4b28a3f135a08ca08fc3df07c20f5c1a4811f05be0b743d1823380462894359420d882201a420a85eb0a2e146c27781fc83ef21ec1288a7083d7104420a85eb0959066e5a9886a82530bd404586b2823f0d144d687f68203128c247801080db0b442cd8b0b1702186408082b500da0f5c1f0883d0c9a18c43198b010afe08ac14f831f02320e32036c9250016066c3f8883710761d4c04287d9108e186414c8843056a0b442cd858b046607ac106811f12f207dc036834b108a14945d4820111f21bb413e81288467002c0cd88470b16186414c8843124a1fc441b883b0ea602143ec859b101208cc12583eb094618d42ba884517520804376828b04fa238c33e835d15cd08ce423858b106e) (ReplayFast.packedGroup 6 0x1c6c3a285168b57071c2d5464580b62df400545cb83da14722e0c2c5124a0b7c5db80a10e1916fe0d981c30e1916ae0da870c8017002c42187c900b60bfc40b445b8aaa14ac31186f31631002e00588410016116c3dd446f8bbe10dc36882e081cf17ac073400b8016016c23789470f6a11643e341478632051c18f44c587fa15fa22dc00b00b6214422cc5ed0866209c05a845305ca235c16f8027058e0e5a194cb03103504ee3f583290fad002e005813b08832a2c42042e98162275a09dc00b02760d2c02d880906aa20844dc88510f7504ee00588411516188400587550f76016c404813b02162a5c3f8844105d221042f685ff02c2148c410812f095e078c2c585bf14822d0439980c70cf2116c1dc851088832d8c21ccb4b0bf90ba6085805b101221043aa85ed0bfe058441086110c861ccc33c85311572211c0cd884482c310e400689d48277188400587bb0f3e2a5c3f880ad05320b945128ae51042174c16386110bfa17fc3818b630a4607240e787d9151221142ac85310fde211a097caf3108d002e02d846f0f6e05844a387b502d6042c1a789bb0f9e04bc25787c70bda10ec2ff800b063a0afc308853115721f343e58a4109c61cbc39985cb0cf210b44ca83b908b1002e16282df087202c400586ca825f1f144dd87cf08fa0574085834f0e821f043e385ed0bfe2bcc55c85230f9a1f2c2c584e30c8a1cd439986e90cf213144ca8b3d07720eec36381e508360ba4332812f02761724079802f019a10e418e425788fa057441485c108810586237816102d72a2c3e3416188de1e5402d87b7069e1d043de87c1153612bc25884b30f8e17b421d89470f6a02b414c85fd0d460b9416f85ff063a19240a8816102d61b442ef82c70a461f3c3e588270d9601ac0e482570f660c942ac828906fe1ae42d54a9b88de1e5402d87b7069e2a5c3da80ad05320b9451282df063a174c16386110bfa1b2c32186490392007439b87cf0f6603bc35d8325051205441bf4a9780b6251a4ddc6490a7e17e62fc85ed0f8d11be17f846f00b62a5c25788150bda10ec4dd85ed0e9a057408589470fda17f4324881d051a10e418e832708d20dfc35a88e314822f4221cc619058a275416e81950322178418c831f0872051e0a38106952f016c54b89470fda2a6c1a584691553186416282df06320b7405080b103221c3254dcbd1153620743248bc495371d340ae828d0b16191439b86bb06fe0c9c19e8815063a1f542f6893b13a91a260588688947b06dc36f46a58c92268a351c0ad15ca0b9407782c7147a00741cc45bf8d461cc4352867903c614a42df8a3488df0bfc23742d385a603fc117800e88df016c3cd88150bda21442ff85fd0a4626ec056846f0c920b9416f8819103a0b14547828d063a11a40e486110faa15643f78bd0952f2054545c5ed137529ee51085a488df02b41728a2508dd287e50f850e9407078c5014a5f814202c43654a5387ea009c1e74a518376073c3704a3d8ba62eb24eac2c50c32275416f49d7836e1c0a4dcc2c50c320b7c16e8319014202c40c8870288831844220831d012a11d2237c1bb08dd26de3e382ff1029264e23a89de919302ac464486d89fe18c2403c2c511b91d8e31988390c62123c2b18a7a8da3073c0dd86ca88df073c3864469869e0d3440343f184522efa02dc95100b50f86161804107c20fc220ec5cf01d10fc605a80eb05c22edc01781b317320e5c22943e18142032c075415b823a0c7a0a9c04100c70eb429e83ce806300bc018806100c620441f0836e81cf294c2fe405b94be11a442187c90bde18842fe85ff16de039c094872b0f5210f4416805b148e223202dc327069a184414685230ec621b444c858b142e1fbc39b87330d7619e4341837f0b4a056c0a983f10a72107444b86d1167a078402d44698bde25342fe89b701ce04a4395843d08d211bc420472b8586264a234c5ef01ce17f43248129129a10f418e853108d211be4a680d314a2237c0c0c3c5030203b2234c7c7069a224444987a7142e0a340ae83270e5510f616185ef08de275c30c8469001a28fc0ca81910879039e52f89b9147a039c4204a3d8bde17fc4dc87f1147a208430882bb0a6217bc2fe862116c617fc4238539108a210427185ef01a629441dc89950df61bf42e58731085a27345364a3d937217bc2ff853108d221024dcc5ef121a26e45388656937326e407387c71372039c4d3c3050ff5039e069843301ce2b8c05189a71479294e57c8656937317bc2ff8a531371298e1468b8c94bf17bc2ff89b98bde26e24f9c00d13e5294e2f785ff14be14c43e387cd0bde17f432487cf0bfe11a4528831d0772285c29c873314a61f2a52fc5ef0bfe14c418287fb0bde17f43248803100217fc2348a51063a0ee450b85390e661ffc529c679132929462f78a4b81a61e8a3fbc48b0fed291e16185f301a60f043d189a9014202c41cc446f858617cc4eb861905ba003400284ef0322291c21ec5e1063e11bc21e4a478be6034c3d189a90731049607e8124947b17d4069843313022bec17949a78c320b2c2fa80d308660f8438f839d03322372477c4e30a4e2b0a234c2cb0bea034c38f8a1307c20bcc006800503ea063c1b6806b005a0b744d343c18bea034c07580e900f2173a073c0d30bea23bc219845d08a2114c23483c1096e))) (q (ReplayFast.packedGroup 6 0x206c29d81fd1031062e1a786050696062c020834f174a20741a5819710361c640fe8bc30a7625b418c41978e9a07c40f68167177a1c320c5c09501561e6c24186270e5219b408880f10a8625b418d416b808a05ac1a6831d05960d2c408837900ce17bc0c582f305e2034c065818f032e008c1a841978bde0f941ec83e30dce2e9458481f30026088c36e418b86960d34033831d0bde0b2c17980d306a20d3418e82cb069617bc17980cf0196034c178881106f210fc2318255018a0ca416582f301c2033c06580d305e2204436585a9032e07d4507831700d6186c30e811d03150956070862101560084382826b00d61f1c5d28b090862154c150825513a2108c2bd4463859617bc17980d3134d10c61f3861b13cd0d4e3c1880686a319f44d387c686532e944bc8b0903e6004c2318223971a1b820c5c6e70972108c26c416b808a02261ba88270ef501161a7834b008a0224234877d1552207a044c04502d608e41a6834b00ce0b0c51f8089058617bc46f82f10bfa0c5406980cb129a063c10887130162073c00e80ef09aa22f2044c77f0f2611d430c8b7900460c6404681910e1d021e06988948097069c2ac83a2808b05ac1bb8379069e019c30286b50be611a43a5880f10160ca43db8089033a07142df8819010e02844a0855f0e521a4c34a8045047a012c3cd816f12e9012e302835306a2120c024804b008e297432f84e70446062c47e842f0e2102261bb837b08d20b1404482e0865311a4162860506ee0dec1a7806705321e6c24186270e521c8c34a86f101120b840ce83290bd6206c4778bc30a6e20742ae852914310ca61a7846905321e6c407874b06ee0de41a98351069a17f42ff86510a4620742ae8a1915a20a1411e881b0b1219dc296868b0d6e2062044c605069e11a414c879b0906189c394866d1016203c3a5835306a2025405880a10222044c38680490096011c0c28a5d0cbe10c407b808911fa1c4427284e906522f0a2f9c6b506960d342f9831c8da30714368498389c6149c52d48bd83aa009c1e9467d902219f401d817701dd201e4498a1911211ad621f86b48d6f2a1c11346b5869a1dfc1a7877d0696246419ec2c50bde237c4b282f10116008c19e80c082d70d3c1a6834b02d51a4634881bd0366070c36246918f6607240db86ca82d70c7416282df05ba008c0b5891f0be61c340db87d48be7247c16282df05ba008c2f788df05e2034c0c786ea82d7008c3be877911be06dc045870e80cf0dd432288e702d617cc033819d0d220c0451f8ad48d2317cc1ba864512e5087610e87b08be7019c0ce83750c8a0c2c17f8a3f0ef915c61ba8a8a82d70c943bd406786ea10fc033864502d62a2c3c4416b86ea10fc033864502d5110e19f83411326110c4ef416b86161bd40b5446386962f0c36e85ef172d0cf64b28a3f031e2a020bfc3410eea0cfc4ef899302fe1de2192c30b0dea1ed210ec0b70e2505fe0428a8082af17cc2fa889080cf05fc2318067064a055c2b88b9f061617bc16187c9117a2bac17b889b0fc62264144833d06fe1ad435b88e30d22290410e831c8ec717b4446421d8c320b1423a82dd147207140468897063e156410e823c8ae30d2c1a7834d102e0c74161861916f22ad418c432580ce118c0bf87a9170a0c2c3e4415f8dea1eca033c17f08c61914180830b15aa17bc1618965147e008c033810b0182022c46f82f504e2003437a8af303fd019e180830b15aa259451f80230bde260c53a831d02be201c3ca87630f9e029430b86150c921b2c03385710021057e192834d06020c2c56a896502be0a241bf86b511c6285c573892505ee2a8a573c30b174129d64b28a3f004617bc30c8a75100e1d8a56acbab0f6d29d616282dd0dea0a2423a8795014a1b443e58559129a2bcc29183a30f99260e4c187b30f6e1e5449d8a7512c9260e4c18b76956b25940468ab4900f249445e880700251d8e3e787950c921d8a55ac5ef147e00c40118191073921ce05280b70025110e55a8925088621cc16e4ab58f2a1ecc0428a75814a284605b86ca930714544928a3f04ba21ce0118ab4900f02943d74515924a0b9416f81c3037a0b2436245138c661864508446391ce118c5ca87b488c70c2c0bfc64512e61914473877b15aa081417f877d0bde0b0c0bf8b390bfa17fc324852315722bcc3c8878d0f1e0a341d185590ef224ec16e88730046030412bc08b14ea260a0bfc64511ce1dec17f877d058617bc1028ad5159e1e2c31082dd004621cc0bf87750182095c006808b012212bc46f82f50f1209c423181ff0a2a144c40385e10bf618b4576487385860b745408873135a06dc3c8878d0ef22a242ac852b07462b0a56ac97305fe25943be48738c9221cc50a84a30ae315c431b4acf86960d3c3be85ef0586237c17882df05ba022c0c780230e1d2b0e579878e9537097c28645058a72141254bc5791455275655c884093772e0c3dd49b995e6221a4b9c78916221dda439c649162e18cc318848f0ac621ca473c645104d20a62bc8634904f1bd459547d78162073c17245cb8a6613bc2e54735800a1cd23a2cb1111191cd629d89728d8f239c39744b7828612da35cc2f9102919963fd89250466247c37546458c8a199442046458c8a002c17c8b95124a247c1198b928d472c443d346659622002a28bc925123e) (q (ReplayFast.packedGroup 6 0x1d340b04167862a10f2038c0450bce17940fc807102ce086e17780830f69059e0b381f391f22c2c3db416782620bdc10d87c6826320d458887cc80e307e40f980450bce179417785b90b6e16f41468167063a092c40288010fea1d1c1ea8b030ffe1554295839506ba2dec4cd871d0e521c8c2c4858f0d521aec378831306220dfc5438131044a01c454e424b895a166c1ba8af30586178c41a82b501a625dc13885fd129a0dbc32b814108c20f140764167851a0bbc2db8167100a1fb440088b305960ad4069836d06d626a458183c10ffe025415085550a561e641a084831336111420b839f077a00b41e6416782ce12b20f8c3c103e223320b3caf30bc60dd401882c50b3620d415a80d306d617f40b3865683f30c9402241f3808a179c2f282ef0bc60d2c1a6831d03f20ddc12581f309ca1eda125c5e306ea0814125885111d21d3414c816084970c9c1254377959e1dea0f9c2cb056a0bc40f987c683f301142f188e503f1092e12588b2864b2bcc3ce41f9808a0d3418e83770c760de41a585e705de10fc19284ad0bca0bbc2f182cb056a0bcc17888950ff6224406581f915a207dc5bd86eb0a9a1f8444781c914890c9618e83250ef9139e217867489cb17043f6404b850e012a0e3c1c70e69108e2f4842286bf14d41af44d98bea24e2000c5bb000112d61668ba2874714941d14481838e13aa231c5f50f45108e2938a02833717940cd43f1955a2b52080c53902010a8605682a087df17ac2e543d586ea263a1b8c61906e10cde1618a8e864f04a4165861916f2259418c891f10222464058819107c6041c03280cf10b622ba0f9c1f311210c861618341067e05fc4b28129123e0b740588a3d0f2d0a462c58b7b051a061a140c543122d0946588888e81072c2c4004035840a14240c3833b06820cdc3bd8799010605bc15080ef064e00d419086fe830f14942c585550c0a231c5b581fd158e1c741488281080e23044718a050c8200a40c3834f04a10e562aa89df0c490e462f7831486fb0bfc3be437b8ca224321a8c2cb05e2283c18b861b07e2154a10ec7b1014a087219ec38f072a13d2193c085025a049c02980ff0dfd0c96165877b067a0b72190c48909320b4e169861b001d0c6e512869105ba0b941638a1084cb0b1454c404b8a52012a0fbc33f03ed094e069889084a309440f34197806e276208fc7930f221e3c531878c80cf0d34193811e808b019c022830701be0c92033c04501be1bd40338375008a094c325819684a7011406f80670dea021e18587d115e60dd4185830115aa021c3288197920a253a043c7cd0586110c3e780871432293c51640878f9e0b0c3d0855d15321eca022caf3063609940438067174a0c840cb804510020be440d419790060be440e4045808a021c132831b0642065c58485ed010e0d420cbc253032e0d4c033864b120a0d421a9c80505f2207a1a8c6b90ff50c8621f83210653150c4a980410ba610ac5dc43219612174c4c2431b8dea0996043804504c90c364a388510f690996033830d04ca17b44db42659292062c18a85ff04ca14e40cb881905fe1f2a186c81b05fe1f32132c7d1042f0bfc40f418b903a0bfc3e7403b807603ba043c18b1616062c0438067087e0dd42f7803116220efc1078543008226ac52983f50b3a085c01282650445062e579818a8543027c4e4418b83160a8445f88008543062c2f78067062a0954022891b05420c143e58949032e1f3a150c7ff032e25244014255900a0c143e8418b810e0b0c0338375031617d4069803111a20bcc138816782ce03b416185f501a60bcc46882710bfe00b41e284b513e1062e0c58af31121088e0b380e901de033c016421b8586034c1e089a914bd083e2f78b0883e302c4050839a832f14942aa860514320df43f7418b80ce17bc18a818b040a2c44584889500ce253429185ef0bfa194428482c308860d4a0c5c067010e17bc18a8045031629bc02280870316019c2f785fd0ca2065c52788a0832f181402280870316019c4a6852305aa0b9c25d858b146a1cdc39787330d76231433c86830902065c3f783ef0b4a15442ae81ed03e20d045c38129157a1eaa0f8c62706fe11dc038865a83db0e441ca850a832f12041be828d0c4e181c3de87c1061a11dc35383d48317019c4a685230bde17f43288315031622a43e8828d00961fac51f891f1661062e033894d0bde17f432884e30a460b0c302818b02521ebc1a084830c4e1c7446088e3138a12bc449897701a6077450f418b971a15541be8a18810f022437a80670eee062c56182c3008a019c043879102fe0a3458985290f1a286454c855d0ef1021e328816a808b019c1a78045010e207c3258bc4810f01141a6831d06960b2c0cb80670bde0bcc18a8086832f019c0c5c7930c9605ae4828788808b0d34022831d06ee0de41bd834f0696019c1ba816b11561fb43a68947174a207410d818b032e25b40f68041043203bc0b38263063107b60f8819712da086c0f685ab011a0c6a0f8c1970082085a0f6c81903fa2bc440d41978a7607c20c5c34f174a207410d874d0696062c108820f12da065c077816704d60c620cbc20f031e008c0cb870d0e320234190418b869e2e9440e821b031607b210dc5d3161217fc0f8c8190a6607f440d41ed80822e9440e874d01de059c13281f10436) (ReplayFast.packedGroup 6 0xccc410417782ee148432242c18aaa2212150caff09ed0a4623684b8851b105c2d042898a5227b212bc28903fd0956304847709cd08861608220845f186c117413b82760cfc4b44225801e03020fcc0850dc1059e0e4891f0039010e0c78a58803f007c06f86f500850116042831c8087007c0fc804504aa010c00f822502ce17b44868a3f0586259446b8257017a1b2a12bc433032a178430a86170c5a1a6c008401b8a72006a022c0450085021e006825680fb2b7422783a910ad010e043857104a9007600981b70fd1006e1d683cf079601f4021801d00362b4a144c5ef05862964032827114ae237a12ac935003d092e14487ce808b089402287c4844b0c2c00f410188e60402043c01f01be1bd40434223817a1baa022c071008a1f3c2f285e70f9a14bc3db40838bae185430b8082843711dc2178716842f06b401a40938596024c179420f817a02a438a41f986ea0c041f841f385de239a049c09306a1021e043816683e32cc43f5418b95ba2cca0a9c2c51321022617282dd058e2a7a01ac55f0cb100c61da80b308ad009e0138396803f02240188035003e14ec3908152803f007c01a8375149e0c32087c5d70c361874041c3b3089d00d6041801f011200c401a82ef06ea1914087818b05020d4a0c5c2ef06ea19142f78b11062a2252087c01f06ea0224018803501060c3417783750c8a243432582548107020c128801f011200c401a8083021e061e5858518821f0bbc1ba8645174a081419d818716e1020e00f8089006200d404183050f95020e00f80890062020c1ba810f0f9a0c3443f87c6821f0c1401a4083803e0224018803505de0dd432280830ca2243418640838a1200d419d82ef145a0a4418287ce806b1ffc1ba80830c8a00d44028375010619143fd864b1209020e2f285e71166200443f87ec806b18840878205174a020c40185e5030e00d44fe410f86ea0c341ba837b17ae200c087880110fe1fea087c5ef171a07f416588628063022401882ef008a251417780450bde2da41778045021e2c2c0c5410f85de01141ba85ef0c8a0c5443b888b110e07c41028ba5021e22220f8c2ef008a062e18287c48063007c01887f88113007c0444161814e02e438740698f8618d2033c49f091a0b4a00fc06900ce0dd40f8818b003e07cc0b0864483e702d40fb8773042e1f4200fc3750c42007c0f98644803f252400f87cf120e254a00fc0b51326181400f8b0303f224543e68b0d016a1d0c2378af708a21ecc239855d0c5507e6234834f058a259c3db401f816a264c0fc801f041e02d4585876d042f2e6c228804101de134c4ad420f9742007e4a480b5132618140878a350f961da43978b9b118a114422984730c56273c3f281bd05c223dc16382c90bfa007c36e41f9869e2f0c3db810f1616206a0c5c06903e2019c1ba8205031607e4005845911d107e605a821703ef0c542e888f483170814034806706ea18840c5800b03e7039c47c418b80ce25240c581f2803f134c00f41f385fe2f4200fc01f01dd062e03481f1040a019c0f981f70316181417f828d0a521d343f78af7169907de102806703160bfc1468b13103107ce05a847508d107c616a803100d2019c0f885170f8907c617f881280d3019c1be897280cf07c403382d500620dd4034872b0bde1f144458b0b062a221c2f2805a80d30b0c2f7871f05aa00c40f88067088607cc2ff806907c21f2c3a787cf021e14c43e641f386ea1f1458588870bca19145d2820f1112043c44241f180ce25ca087c5e5030d019e033810f05aa00c42f781f103e60c543958887148e22020f9c2d50062043c03381f11116229c43f889483e30b0c2f7871f06ea1794322837b062a222c45480b500d20b84451822300be10740658b3100961faa033c2d50062043c3c3879300ce2b0a0aec0bd01521c3a033c0670f2219240b5406787221e2c16185ef0e3e0a343c4843312be1dd40ae80670efe246423a88dd0c3206544b0410f821e055c3a7862106ea07c432b85fc83e307c408782d5006207cc161871f160601a444341f383e2043c16a803105860c844dc80b50782223c57982c3016a0b840ce83c1129a148c38f86050c422294146855504462dec4cd862500be161420b8723083a1bc406584fd08220e7c27083d308a6115c3ae8037086a12443708191002206dc2be854a83e32b0c087c3750bca043c322837b0bde0b54018810f12ca0b0c05a8889051a2e344a685391109043e16182d500621e1c08789910ee9043e2f78a71021d05fe4888788823f19442fe410f82fe17bc2f285090c0a18841618375023e1e44294858b051a07c43bc81cb04ca2abc3bf80bd01520d3452080670e1e1cdc397873309da12d435788c50cf2077428685c7021e189a0f8c58b03ed00ae01580290a1d00c602285e50bc601c4018880315f22002018c0450bce17942f1807106ea07cc018874f05861e4444988a501a626a40f8894c83e7178c47c8af91039060644a80d30f25059e18583070f6905862f38b7d0f6d04c63e68925154501c65798071008a17940984071861601142f385e500e207e4112821b03e60bbc2f1843f06ea00c40c0812902ce0584332422585de08945798800844b081421f8225095a06062f1831506ea0b0c094824b01a60ad44a6818108c5092e51b8890844b178c14c816711d2))))) (q (q (q (ReplayFast.packedGroup 6 0x287410885fe85af0b0c16e82df004602540ce85ef10ea21743b5899111ae02d43d6823d0dc21e3c3f38185124a26b40c787cd113e0b5c482801f108e26743268a0b114e03c441843538caa1944423807111490d4601b86e0869f2edc0d986e0861b0b9405886e0850b0b9416e82c7154508f60e481b70dc1074e00f884680db187430d884c80b7193403640179096181408f820505aa1d4c41b81a5050e0d142ae86250d260c3439487230d2a1bc411e8a4f108a14ac02d81d314d22a1c1208285157e005c2c7830f00de089c346868f0cbe19cc04b804c864f0ce42b7808511920214096812700a603fc381422f88fe08ba192c32711dd0c461c6838702ea11aa079c61106260c4407980f50cc1059e192833b02cd0d363298321864217f219dc65313450c9e2af8bb082cf222457987cf0ede0dd44528893120a10cc2f68ab916c625c44508605064e207419d80b512ba059c239833f91de157c49b433b8b2a1f3a193c0d313021fca0b3c7e902ce0b92192c375064a2c445a14325920a18042a088928647150430043218bda220209fc0e1011604fa18ac8fb09f2138c4524301875e0ea442a42e985d227a443542e9900a0cd43cc428185021f62171c3e90022001c00783970736113a120c56104820fcc27e41e18b1a078428842db8c222a52144c5770ad228aa142c8210c16188419c81a905aa081418685ef159228dc423411f823e2122140c56b152d047e29f8841023e2b02137c2c705c5095e05e892e8213050408441f797562ab43dd400385be000c16e413b8de623ba08fc8490c922d7c220400b84de047c00582571089002e0fb884b0c0a04ec005883f016a1d5457b891516061f643dd88470aba0a1c294858b1239095e0fb884b0502202409d800b107e02d43aa8a670aaa1c7412b88c10bfe148c579884709c6066c5428b9b0f750a06005883f016a0b0c1e0884084df002c41f80b504dd07de005883f016a07dc137427f851e09fc47e400b93aa10fc422832915e61eec423828110960a142f2800a850b04ec5798847129221242f28b6b03fa162c533820716890a065798847087e0ca43dd88450d4a21242f28645062a0a1437d86ef05121f6449d8281123e27d2140c93b123e0b940e4870284df191442088f305860f0212bc5eb108e17442e982570e461bc405a82e108a606741cf83ad09f6211212bc8c7027704ec48f825710420cd43cf83b70392275a09dc7d90c420d2409d82990f3d095e16282df05ba247c174422f8aba0d2431541f38d821b4a0ecc6d5118a28020ebc0850ef1074e295891c809f021402a804f00a611ac31c874913ba1b2209bc359062604dc321419388d615220a3c7850452267a087c64b03e5023e16185ef04ae296202dc6050aaa265c13789ff0e45000e001884901ce1fc4177805b0f761bd45d2864480b71fc4177885116520dec02d406d8c961912001c023000601b40d8870301461bd2036c00300da14ec180406d8fb201b4047800301ce1fc4011819d03b2003405f8095108a15641778b0b108e2ea437b86f10d3e1c8c16c85c30c4a212c140864480db023c00180e70fe2008c04a819d014e1c0c0da884500da208415d82d90d3a22dc5d48b0b108d01b6036884b0ab2043c13782d90b8e085a087c5230a4a1c841f7884680db1884036408f8006039c3f88023011e1f641958345068620843cf80a700da1c0a047c0e70fe2008c0d88703011a023c05385670646186418f82450c6a122c24e873e80d30234047822e8007000c03480e70fe20bbc539800b04121e02001c0690006039c3f88023033a212c087870309da06e40c881930fb215740a385ef128d051e04a88d90c8e208416d8146821f039c3f880a3165501a600180e70fe2008c034884b021e074c2b3410f8c0617342eb80e70fe20bbc0118095033a075c394869f138e2cac41080a30c361c0c08784850c89075e31384730bfe140422741d38ade029c0dc870280d3185430b8a2b093a020a001c7bb01ce1fc4011819d108a074c0eb8003032206540c9806905b702bc59540698fe2025405f88510bde0b6c2f088d90896051c03488211096155432342db8a560bbc30182db1096159c2aa899704de1c8c16c86f10b8e104216dc5cd062a1912142c5eb0bde211c0cd880884f70f6c1f3857e8223186431940e7833a0c8401180a90e0606ec0db82db031e06440ca87d901ce1eec54488450ab214ac08886f10e16168c2c28a23144d04465ac812e81e3056413d40e7908a02a438181850f7602ec3cf80b50f0202543a9883b106e047c421815901ce03c44108111109609ee23f821e8223188408840f18f02210c078884b02232d8c19240f18f3e056423f834904f6187418f80f1022219ac3938aee84f7051c193869b1455039e38181850f761e7c04a875508e609ec4108103028e180c30c884b0abe0d2431487230de2260c073884684f711cc3c0879f108605643dd8753107620dc19d821f0fee212a10fc3310abe182c31487290cda1a5414288bb043e09ec11e433b90920d942b186150c422d8c318411f823e2122193c61b028d047e5a5811e864b18dc3198617105d0c860548a2e8617282431843079182238c5aa8995146a29b40ee83b9069612bc5d743019222210217fc01f0c9a1f62141c1cf03760e6a125c283049504ee09d884b0fb2) (ReplayFast.packedGroup 6 0x182410d405b8c9a1912012c0b9004a20c400f8847112210cc49e8095009a200405785fd0f5a17fc32688a70d9e1ca434f89c70a861f3445683c2804b009405c40598c322f4a012c0b301461b8416880af004a025425d804d10021db402c881b00b61f34182884702ae0d845dd82f3125a06640ed85d70c3a186c180844e80b70bbc32283611266033c07087db07090166370804d10021db417382f905720bec42387cd00b20b443f3804d10021eb41a1807f114a1db402d87db055605941c4864d114e08bc394869f173a0b6444f819d09da14ec0c1850703260ff42c0405b85a20e14290816503d208c4218859304ed01661b1846b0a422c4456b4025809a200417780a70f5a009407d86e1017e08ac02d88a7068e041c40d82f905720bec42387cd053e06c44e5805900ee01d4577896310be03b438e81dd0696031c35082ea820f08ac168804d1002084c2f787cd060a211c0ef83610e09016e11c830f009a2004177805a820b0c3c02dc05b0a2500960128ae9112103ee05180b98f1e01fc452804d0411029e05c80a703f101fe00f807f108d01b607d81710f0a11ac03640fb87120e34157846a80cf019c093404d809a074a07bc611120103c619981ea80f7017c032817c809b04a440d804d11222c4409f405782aa044a026c78f01e201341ba812910361db448f81050fce041c3e6807b1132015c1c086531692193407d8287114e221c07b87ad015a2b9407782c706a1015e3b68129009a1e3c48f8105020e01ec44c87cd0fce03c4279881b00ae229414385fd0b9a29e448387ad110e03dc45386330c6220e45bf407b82f2195448589c1071a099c03d806b056205342d684dc80f7017403d859e820f249411986e081f702d416f85df058e25c437040f1913e247c083404d81f6146402687e701e21e3c082c91f127608f418640f18f9a04a4181881a80ff194c02bca33112101363e6812910360134181878e809b013402b88870f9a1db4290816d0f5a05e444c889100fe241445282870252206c32680f7114d01fe14e8653070d01b614e838680af1db446b805705ca0b7c2ef82c7004e114a02bc11d0f9a235c026815100da04a440d887510ba1db43b58095017a02ec05a86e10f5a1e3c0c282c7135a24ec16e889f0fce06740c88195063220c4198810d070e01fc02b811b114e157c078821f113211cc098857302d215f413481050a962034426843508e212bc4ab411b80fe08443198631107205f42458065109a158c158410d8236061443a885d0ed60432026c06d10ea21743b58389009a04743e6814f030a0b1c4d6893b05be0b744c8889f0fce025405a81910f5a1e3c18c82351061053e46b876d0dc202f417282df004e26c208ec8d7124a1b840e188e0809b013407dc413113d01364438389070a1934453804d04f20dd4094881b06a6194c5a488990a3603de2aa84830c0a188c39286830e461bc438e88e30e4e21d442e876b156606ac5438b8b14ca169c2c7841b08320d6c205865d0d5603dc12a404d89e6221c1c4838504f2193445383750252206c43a885d0ed61eb41a9865316920a1451288990aaa067411e847b0c0a1f9c311871d0e521c8c392872711c61a543788683023a1f34516842503562a1c18a8b8b0b4e0e842c7841b06b6102c338868b0cba1aac12a804d01f6089c11f411d96ea2494370410794a226b4186406d8252206c3b685d905ba0b7c011806d106204741c4838504f206cc08387cd130a24940de82ad0fb6227c37087e7114a023404583310ab2053c25789570235041e0d988310bb20b7416f8023012a21d442e876b020e235c05a8a51047a1b843c7889f0fce061411ac64d114e04360788252820f06cc41885d905be0b7430185cd0bae046c443812910360afc0118095033a21d442e876b11a6120c19a871d0d52041c48f8a51047a1b8444f87e7030a2f2c10f810d06aa0c4a083c88702161e3c060808b133a0cd40ac81068367176416f82dd0252206c3d68aa3015a06cc3c7813f86061f3208ec11d0b9a0e0c2fe411d8bb20b7c094813f02a201b441882dd004602540ce881b10ea21743b58387023a294411e86e1113e1f9c0c281b30f9a039432688a706061e3c5728913016a1eb444c888708fa087a08ec5d905be04a409f800d0142235c551878f110e047419a811a823b054430185cd0bae195444c810702371934453410788ca11f447889cd112101b62ec82df05ba186c036800d01422894046808b062e03f41c283870c3618742e685d70eda041c11488910ae612dc22e4107846a017c032865502f903f61218263046901b630c88a70c3a01b42ec82dd05be008c04a86030eda294411e86e1113e1f9c0d981910abe0c5c16b878f020e264408a80fd023604744438389070a161c13c88a5145a15f41a7839f080a105c21085a711320bb4384434f9562094e32a8898820f041c032805d027a094a16bc5d905ba0b7c01186e103220c5c0d9823d0c3a02b4083806500ba0594129c389070a194c15842118c9e124c3194131870e0e2414e857281e3069c078412983a60b5c443890d06a622641ba82d7110e0b0c16f864d0ca62d24453860504221eb40988aa3025208144d6878f113e28b423285551555084616182dd0bde084448f834f04a62872108c10b05ae0b0c16e82df004617bc060808b05ea)) (q (ReplayFast.packedGroup 6 0x135c034431f89be01a20bdc17b00d105a60b48068862b12240344313890e01a20bcc17900d10c462678068861b1344034430189aa01a217cc42700d10bde265806885e3133403442ed893201a2175c49700d10b5e24a806882df05bc03442d1893601a2160c49300d10abe32a806882e705cc03442a98c9601a2067c64f00d1025e06780f1012d0a964c4810f0bf509562aa84e315b107ae2a180bf922e02fa040c1eb049901b60538163043e08441b1838680d31d143e480690ffa0bec1828817108601b4329890c80db1d143e480690ffa0bec40b85ef060a210c184878b00da226c12a8231010220b45dd80e101f508de4d7823684ab226c3a287c900d21ff417d8817060a210c184878b00da076c416808180d21ff43a287c905f6205c2f785ff16ca0abc03487fd065e1d143e481a916d6031a033c0ff00cd01b603680690ff900ee0ba803a80db020440b806d05a22432036c081102e17bc3f18255112e0abc2ae83450bfe2c2408a852300d909563f18081102e06b415785ef068a2dac16b406d80da1f22040c255054a166c040425584aa0a9617d87c884ab1f8c12a81ad055e226c1a28b6b030d09d619788b084ab225c106888c846f199c16c406980d21e2c11b82dd05ca02c4160423780d21e2c48f82af033a08dc160871515ca26b449d87a9112e1f8c1a4811b16d609d211bc19d00d21e2c15780b1039e072416f88970fc6174c162831d0c160ccc2fe82af05a22b2408d420f923e02d4046c2df05ca177c163802708a50206168832280f71814294855d050e162c3ab406980d22e3c44b406d850e2b6a034c2a5041e220c00f82af023618140348b1f009615543f182550f52120c3118b47111a1c740f185ed060e205a034c20f1106007c42182a502360abc06f806d0fc624ec12a87a9090601a448c8a3f05ba0b9440b82c103c600845a3889b158a0a9c03d823680d3083c44182af0236181403687e304aa1ea4241819d00d2226c2aa893716b501a600f8843023601b43f181c905820b7c49d8715011a095406f8ac5054e01ec1c3814100d60204524837300d2013415485b110c2091430e831e84ab24ec0858a2513c20952036c20f1106007c42182a502360abc30288ef0de21c8c17584830f522504157833300960c74036889a85d70cfc15742a58e8a1f22107c11b171e225c13a82a5040a012c3f182eb05be24ec10742a58f9224941524275803e2c7c13a42eb8f920b0c181881685af031c2ff42d1803e2c7a160c2c705921c52157c2af003e210a157c89d0c9a09d2156c14d07110a9646b87151472238214ec3b90a150a162c8806a82af088407940eb81d6055c16685e085070cb416c4277875629da13ac7630bf909a61eb86fa84c717b4546811a84ab0b9416e82c71525094e1a38aee847f0cbc11f8832849f0bec3e74243814e08cc0b28210847f0d1c1a287af010a1fa20b3c5ed112501de0b38790805f00bc03b40e1805e0382055c02f0155029e01780a6847b00bc3df406d805e01b20bbc02f02ed08d60178282828f00bc0a3404f805e013a013c02f004d08ce0178310831700bc0c54231805e1482115c02f0fb5089e017861e843f00bc3c241cd805e073210dc02f0739084e0178368842300bc34b4203805e0e5a0ffc02f07c507ee017824e83f300bc1f241f5805e0e6a081c02f020507ae01786b283d300bc1ec41db805e1ac20e9c02f0cfd071e017846a80d700bc03540f3866203ca0e1c98101a62cb20d9c0b7014a21cc00e892283570b044444133896604cc26141a58fba117a0c9c9050dd50136284804c81c31424070402594360092047c509011d021e28480868127142404941558a12071a0a8c35f0049053e43f80248187030c012413f8a1224b2098c67b004904a62848a2c823b0bdc012411b95e6009208acb03004904365228024820f250c01240fb83f60092078c3bd004903ae2778024819f17c401240cb8a6a0092063c531004902e628481fe8137142410140978a3a0092030c5090b2d00ce28483be805f1d842f6809700c200cc01785c8812f1d8400f890b0ea901fe00f870280ef0c441c482ab08d5016e30580f0809b09d42cc402583a6267405c804d1002009440d82fb0a35009601289510f9900962f788e5009a200417784bb0bde016c453802508e601fc452876b0bfa17fc29c889f0786181422d85550c460e7c39487230d3e1bc42088a870b8e01dc3d684a9068e10fc16c80950136025c22983a5086a0fac2554077809a20041828847040a17bc06380af00ed016e02d85fc804b009405c40c78eda05b449480ef01d219fc01b80cb019e1b8403582cd018d03865dd81df06c20b2c358892d019605b43824025804a12ec49e8891009a200458885ff0f9a0bec40d80d314960f1407540c783ea0bc205fc2ef10461912059c16d13dd02ae08a8146814f0e341c482a508d5009650680250172146403bc887009a200417784bb00b6229c053847b012a1f3403b8831057624fc39488910d3e02aa03bc7cd009a200417784bb00b6229c053888708f6025403f88a5016601dc3f3855d034a18ac394869f05b20ae4182881b108e136444840b3809a27cc3e68891127a02cc40d80d3142502ce02682fb100102ae026880105b22ae41e140a7809a20041978345068e20c43f387ad00ef027c05581f880eb) (q (ReplayFast.packedGroup 6 0x11cc23d86ef0ff213d41cf8ae884bf24143fd42178b16168c51a827906960e1a0f3c803129a2a9c29c87ff121a17bc54188050a460abc3fd860509c6155418386ed0e3a13d4311839f08e611ec57487f8823b0e241c689e50292099c035407382f2033c1c440358aaa182c3108375040a138c292803500e60ba44cb871d0e4a230447186830b161794320835700560d641564073840a00d4056829f0aaa182c1ba810b00e6068417782bb04ea1c7439288c111c60e4c341852506f501ce1028035023a02b414f81a10a4a138c2aa860b00e61bb438e84f50c460e7c239847b0ff226d44a940738b16238c03985ef060e1fea0d0c2af05fd01ce16d8316806b149427185550c160ccc2c58217072e00d40fe839b158e1d1c12f835506b20684039834103cd05462c582ac823b04743cc400189c60e84000411d823a148c292893d0bfd04762aa82750e461bc41df80ad17520ee408e839f0f360bf43ba81510f4d0efe1ba82390aaa09d439286830e3a238c354832f05760bbc39e8205026e0d5c156858b030d0dee2f284e30056261c2c58357132a098415683bb0d7a0dea130c4b115c106d61308a9a82bf06d40af43bd83d61eea152c0cb05490ee60d684fc853717440c5402f853600ba1d2c4bd0b410e7623f899886f30b4431943418d0e0daa198c3310c6e175c30a84c5089d0ab62d182ad0b410bfe0b9838c805b00b44e942cd932e0afe546871c84b7168c2d0825b055b01cc1494277859a20f2120c0cf0661057e2768240815b02b43ea837901be0c0c0af420783c625bc4618b54815b09dc15f87e906f2082417f87eb04ee0d043ef8605073a0b0c16e8965040e02b45128690840f0b0c1bc80df06820ab410382dd12ca008c2f782ff0fd61e5c06083350116077c18e4341840e0bfc3f583b905860b744b28991074a1e5c0c78341066a151c3ec43b984ee0afc3f4820906f1081e13b82bf0fd20de41dc87df040e0a5410442078bde0bfc3f5839d0f2e11fc13b82bf0fd20bfc3f585ff12a6046c29185390f66162c3f28b7b16d6081c5a343b985fe1fac13b86050bde0afc3f4839d08f6189c3f0871d1572046c18387e4874b235c05e86c485ff188417f8276873b1f842f68ab705590de613b8379073a1f9455c87e0873b09dc17f8605074a1f7c23d82bf0fd20e743d985550a56188c38e87230e4a230437886830236162c5aa8b5b040e168a1d7c5390c010da602c837107fe0da20d3c1e30aaa14ac302819b168e230437e84730e0e1cc40d343a58ef20e741d2820f0fa50a3e08d8605132e1c7447188c10b16179427181fd130e0a3c1b743a58f660bbc1d282fb0fa90bfe17f87ea874b0ad43f0439d8a8624443f04379855e0ab215ac0d30d7e17d42198ae308ba21bc15a897702ee09c40a6802c857f194c15640198666299c38e87290e461a543788018808f012402382bf06f10e6e59b8a66872f255402d4395803e2102191c2bb06450e460bc80ee870311ec36d428385760a0a171c1f903fe07a41ad82e286ff0abc2fe4379844203ca1bbc04101d90cae4498a411055076624181d886470cac45c41d7886e07d20ddc085037505863bf877503ae05820a9c7b90f2a054c3e2429b853608c218cc9190f721dfc49282e5123e1d4218bc7ed00a301443cd40258ca6009208cc119028d090629e840282ef274c06981770b9d069e2c58a6d0b4204f62578417064503f64d6891f0fae1c6a07ac1c70631006647186a9066618142ac81a7050e14ac55f8acb17960fe42128a87048213f456885c70b8a01bc1ab8019026e28c41bb80f301ea11e431e846681f30b141c3838904561cb409e861b062e246449280fc81eb03d407c837886d315fc1f3835283a305040e843658d12247c38d417b82d205ec0354255803e20fa0e8c26d00d506ee4bd8085024e04b407f89be83730c4c17581d08367034c0bc80ed038600f601e81d3056901c631085cd06d2007c03881c50a760a941b2407186d206cc0dd807083670da40d981b900e301c41b486170c2a175429c82550a06003c01341b386d2185c30a825503650df6482889284ef24143f0425580e2175413b415784aa055a1bdc25514fd09fe12a827e81e70954079437984aa22d2000c25500010a4e12a829286ef0954337436f84aa1b8a0c4c25503110db612a86aa86d7095433140b984aa22ea041c18f017101c630a861709e615b41b484ff0aea003c00380110106035c038898b0e050da630b86150baa0da42ba800f0022001c10185390a0d0da62ea8504821f19340874365921e2c021b1c0651255020e30a86170766175429c808283a3007c51540838a0618bc04141b380220742056c0ad0ef21194085835f15221f9432686530fd606cc2aa852b15550d7e05280b7055a007c49d8702855b007c3ec429185f205ec034425590d20a442f689530f82046c55c88710a4e095453888788523179408d4255852221f42068409080e0952148c869003e2a8441d414385ee18cc148814305590bde18982f7055a12e21aec93d018e2622198c2c10c65055e1988156826f184409b4217868a085a03dc5e500f5078629481e085b7179c16d40f78bce03da0bbc05f02ed0ba618782e882fb12ec0be435b897612aa1a9c4bb094d0d4625d84a4869f12ec207433f897612a2034c4dd00d10cb626d80688647) (ReplayFast.packedGroup 6 0x2f404382e4815302a4326817b120a033c245849d10cd033e054864d01ea235c48282b10dd502a6054813b019e069c054801d01fe007c001811f109605d43dd859b15ea2104073811f12ba2434239880917ba2832054c919124602a404482dd0bbe062a054c923003e02a42ef82c904ae1c0a054cb4b05c202f40548226819f021c09d81d681832db43c940038006030407582e70436033c0bc8243071204741c6814d842205341ac421b800617f42e685d1018203d412081a78112062a067c0c10676000c2fe85d305be0b7401185cd0c0203d410d8321019e004c09e818d8f26063410e40cf82f618cc41c80cf06260892075c003018203d414d86210112069c482827700260b4c0bc80ea8537000c2fe890d0b9a207c319883902f60c4c52a4277800604f410d40eb81d6205209ec5550c0217f429185d30bc624f416e858b033a04f43788b5a834f0a6c2fe40eb8182000c482896504ba03aa060c003003e030448688088183000c00f821b0182212c08f895b141a069c3dd421b800606e64828601033314e4447417b8c2a0c6a075c0f500060b0c2f78341011e05ec52c40c18e7606e430a829f0615000e15780eb063a0b1400f80c1000620fa060c2a9055e007c425843f0c0a03ac18e800b058a05a4132847505ba05d41af80230aaa1e7c06084830116024409088410c461c7422f8a8d01e103ae00f8353061e0abc0b482a90016212c1b188090ee2218c3cf80eb11a61c744208199157205d20ccc5ef0c0a0c1c09740eb8bde0b0c30282af02d209541a880a9017a0cc410d85e104ee03ac0cc8175059a29621b1c2af05ce07da1a9c30f055e0aa41a98aaf033a03fc0ba801f1096218c15781690552212c1adcb6b02350d4e157801f03ef07dc0534331855e177c1984351855e007c41f82af0bb20cc600f800284f722a40b3c167150605a2056c63104f6072a013c027015905ce0b980ac81130224056423984720cc213dc23904f50d3611c8368837706ec056433f905202b219cc365015908f611e80ac865708e41b1406d80da02b2121c2430159019e03380ac86372ecc05640e181c202b2144c2890159013e02780ac85470a8c056426f84de02b212ec25d0159099613280ac810b021405643158bb602b2186c9bd01590bb657580ac839b073405642d3958a02b2159ca9901590ac63b280ac8557217c0564211842202b20edc1db01590a5e14b80ac845b08b40564249849202b214fc56b0159014e02980ac84db0a7c05641d584720752127c2390561072611c82b280ab015405641bf8af202b20dec565015906de0df80ac836306c4056413b836e02b2043c1c9015900760de80ac802722244548233049e2dc4136881d129a04ec06380ad002624ec51f81c912ca023c043801c84db2dc43e7826d027602b400983030f2109b6488889282772284302847b16e21f3c4e786230276031a119c26d02d1004e48f86891276004a067c0cf06f105ee07d817a81f308cc07c82ab038d0a8e27889f8808b011405640cd855e256a04fc16d013e03340744295909202741368295103a0ae41be8b6305a60d1c394869f05f60b6412787cf033a22845ce82a30b390a5614a82e3849e2282169c25316c50a5642489510f9e09b404e81a9121a2d8c1a38aef0e521a7c141831d09b2224a136c89304d30abc482424f9572224a126c24f1039091e1348b54848b007c420864d005f00bc119423f849a02b211ac80912a21eea114c23f0025087e07e891f135a087c1da8202844703b404580ee843f02d44d9823508a507862e68146839718cc41c8352820724641b4837100b207242bc824502060d4a0a3c5fd022f193408b40438086023a08cc1d3070d045e00f878081ff072c05640f5927602b2055c36d0e010206294858b08361064259836f09d2102c2c181e0804f021408c8171043e051c055822901fe045c04080270eb211542eb80f48427154413f8a7a83f30c4c36c41e988ea0c720e0c34d111105d600f884482e705bc19c8327010a0c5417682d30e0505a600f811e82570044003800f073104862f683948213078c4608b548077150c4d5804107560f441a7817515ae2ef401d40a38a8626ac02083a907a20d3c0ba8ad7014600ea072c1c10159026e481809a814f002c3c0407f91ae01fa044c2391276029c15780e5041e235c04481c90d2207a40fc81ff0e1e0d6c14a830314d5022646b843f05ca022412340e592760cfc51289590211029e053821302420cfc482816902f60c3410885fd070e174c13682dd15320b7c20081bd039203940954121927605cc512812105ca07240844213920a235c49d822302bb2f3c16f40a7927608e410980a7041e235c2fe85d30ba20b7416f82570d220574181870c848f02f4171410983d207fc1a840a784260424190838d053e0e241a580a7158a08e44828815048e0c0c18d42478f4e225418e88d30e3a238c1958a0c82130e241c680a702120cfc1b54109842224ec5128a810212091c172436b814e04741c68389042205340b5835981da01a41e486008683084c05642ff88f6188a153c2a7015904f630287230e161cc431185a10c7e11cc09e41e783ce007c3f842e98a9a25fa0f3c33b03cd097e35e836a83cf046c12f8375121e0abc0f387ed10061fec5ca8ab90f6a04a43ff81e309c615540cd8b470df6)))) (q (q (ReplayFast.packedGroup 6 0x1c7439288c10d0602042d04053875a0302027c75f10a618842ae855b0aa2000c06c81e70146094c04380af160e009c0b689e308e6049c0968921009e19a2013c0af10f6021401381db00ce037437580530249028e294858b0bca1c7439288c10d0602042d240339622061c4a880250066028a067c58b0bca18142aa84e30a4a033c27a86ed0de2238c391870b0c7e0e9431140cf8a4a138c2aa858b0bca18141cf838f0182188c5a3871d0e4a1c9c36680291182238c34186e90266142c31f8a3504c2168447f83bb09821af426340c188e611fc22b80af010d02a61a38483013a08da050c2eb067d023e1a0823106ce0a5c1c34087810e24143d34087810e1ec4326808e810f2d9c01287af010e079c00186a30f2a024e025811a810f046c01287af0c0a02a43d580a10d46147c3ca8ac9040e021c4f4879b0bde024a054cab90f4d024e5dd83610596077c09f809301aa1c12050c79f0d460c143ca409b855e2832047c01f0f3d021e1a3834513d21e6c5dd81db010e03ec1184089868a090c4f44087804a1ebc10282070f3617bc07040838dea1f1a03fc19d035a0b740f340758bda223a036c32f0666013600181e6804b166c19d8168803b026c10c400d96e21f3a002c4f1045a152a001c0cf000a03d400180b10142064a001c003000a05aa001c003000a00342e980750bf500360018005120a020a001c4f3001a001403f8003004a00740268611063a01b4081404d803a01fc002802501220224006890501be03d40678087018e150c2c5808f0116067448c831d01521ccc33c804d16a902a616d881481172d641d186ed04f2238c51d8386810f001400689891316174c49e863105ba138c292819d049213dc1c3820b0dd90076001807f000a009404880890642241423280df01ea033c04a808714c217ec2e9893d05ba138c292819d003a13dc1c086ed103e04243e84087818e150c0c6808f08f62d1c026c81503c61f1a012c00d000a241406f80f50006009415382d30a7e022c1c385fb037a05042e9804d05ba16cc043842902fa2894375408980fe1534044808b0123059c009408b801a001401282a705a614fc1c385b50b5e05042148285009902262a6807f000a0c8406f80f5019e1554044808b031a298440f408b801a001448280df01ea033c31885d913160bb4063808f102902262aa854d000a241444a86310bb20bb40d340838566223a03ac905033100360028009803e10e2002c0cf00fe0014048801f0012030416185ef0ee20b74521825d010e1c0c04582f305ea09c4041812e801301fc00f8005019e000c329864d01ea004c004881316c22b3416185ef147e18143d282b3010e11fc0d5871b0c46022c38e82f303be238c1a5807506390026326807f0ca6004c006800505aa002440f83170c0a022448c82dd063a20542ef833711a602a438e826310310226001847b08ca033c04a819d01fe206436d8bd08013193403f8653002603d4044800d0122033c00182c30bde28fc12e82b3010e039c389808b03be105400440e7833a17bc161809501ce1b7404582f305ea0d9c041811a81cf11ec23281f6801b024403f800500061df43c38117001a1e4c161847b05662d5c302878d0eee1554295862315561b3408d40c1803e2022048c0df0122193407b4091800a033c0508091103e07c451f409181be03dc00280cf01620cdc050807f00060dd416e82b3034a03d40ce80c106710016067807f00060014073831d04ca246407a819d010e2a0400f80a70ca619340098091123e0ce438980c18dba181407540918f261e3438780c10c0a1554048862303161c72073c00501ce03de00f80a681cf039c00280cf00fe194c32680f500262a040cd8339123e1c4c1cc81f50dbe234c38e86eb11c617b44fb80f68337033c07a8a8100fe1c3c3c387930eea0b24048860511a60acc38e878d0317098c3c440e7800a033c03f80b701621dd43c381170f26234c38e88e3001a0d5403aca410235003608b801f0349001603f800d0316021c00f8919063a001408f864d0349001600f800510822c4418187ba800b066c00180e7019e00340c580b7010e001406f80950c9a0b7410d8465112a214c3af87a708f6155419a8aa51342255c03a84c907421cbc259841b14620b6a10dc5df0ba6046c2ff818d08f6182c2aa82bf0c45066e006818b0152223c58883030f9502a604380a881cf00340c5808700fe039c44280a98566177405440e780fe033c006818b016e1e94043800309e609541ba865305ba07045b081ab0bbe11fc30286230e3a098c440400d819e01fc00182c9014a00343d282b3110a09541ba865305ba07045b081ab003a11fc30286230f8a1c74460819b1371003600682c905ba0c0c073400d8006119400f80cf0592025403f800d0c4211ec0d282dd033a07de36d811a834f0c0c3e3400d803e0b9c0fb800d01be033c326818d122222520d2c11f0ca6004a0c5c0df05ce03d41cc81f502771bac2f681a4819f145413782e505be021c16486cb066e033c181870e819f033c13782e5010e2aec16f82c90dba07fc2ec819d08ea0c7403f8003027619340e5863102da09241c6413b8e360dd4389860b01d62cec0c940eb88f61554311811b0e461bc45ac40e781fe00743e540cf803e09bc172808712121c0a054c539076101fe05480f500fe) (q (ReplayFast.packedGroup 6 0x1140f3858b048e012c10081dd0fa209e42a189c280332e04002803b003225343e8804513f6079a00cc005007600642fb87d1003e212c02281e705de10fc17d881f01be22540c08035059e26040e18037046205b41c1898d0d0209ac1fd8021047d00d601e817680331f4402281e705f6067a00bc005007601140f3801f002e212c00c87d105f6207c0d988948033007c00b80cd1095005e00b8005007601140f38019055e1804121831d008200d40654041855e090c18e806d057600ec2aa82750e3a1aa417788e3026e0d5c39286830c0205e40028041010e08f40d08389023a0532020c5230aaa007c05481a9018e1d040a84019800a00ec00b804503ce007c00c8a670e461bc4020880912a21eec4b7811a808300ec53387290d3e001400f82b905f61eec2a1804100ca06740d881b705b207ec04e8067044501962ce827903fa061a00cc56702de065c0b9401780760064002804503ce0d140d68b6b003e019400b81870f75019e0b7808680cb06b41a28b6b0135006600f80191095011600f80df014e01141348895055e04f2022c0030ab213cc21f8025008a181417f871d0e461c9446088e30de21a0c194811b02521794271858b16b225ac5368a35005607b40da82610b4608ec2598144808b10fc00184f30652046c02587d08077007c012803b02ea14e402283af15ea246c55c811512da17442f7842b00ce1eec0aa804107a20c4418082f105f20ddc11180dd11961c0c03284710306240c0e4828880cf007c404800b05f61fc2022c539001602fc3f8403b804a00ec157860112b614e402288a30bfa24142e6806700d305e41c4838d0286099c195829100d5019e0bd80a103f218ca022c067055e1804063853912b61f2c291804503ce0bec40c81b3111d0116001837f050e157453c8adb0692021a01dc00500ce009402281e70006046c034891b0a722ae42f7842b104600ec44a87c710a61d7c03040698236000c033843f004a0ca43b388590f960184451864d1506173453c80ac80c30a1c302855d05fe028c4754045800a019c21f82d500d201d454188a3111e011404382530e3a1ca4471869f015e12bc21d8061008200dc3e580c505f620644c083c080c310ec0438a8311460bbc002807702ca01840bb80d313b501861a3809d05aa206415c82d9104a0674030407785aa10fc4e980ef01da0fec068882500c308ac2ce404580ce01a454188a30c0a0bbc21f8025013e05b40cb86dd0166011438e87230e4a230447186d70d0602bc03089d301da20640688077146a0d2c1c2822b05f61f2a03bc0c701e20fd2030c4b3095e21643b3804101c61f2c03b84bf0262162c094826100c1011623d82ff127e157402240b382da0b5407480b301a62092057c60514da046a03bc0ed01d2010404a89a5085a1714083845f0b1604a414e407580ea01a6012891b157217bc215803b102a0bec3e34067804a0b8a030c5a10c26156c109404f804a224a00cc2af140d0016030804f003e006403082fb05de00140348808800b0bbc030800500ce207c15a889480cf19344868bc480c3001400f80608033001400f801900c32d84190403184da0e3200cc005003e013c00c83bd1095006602780190c9a2414013c1eb0f8d006600287d117020016310801f004a00640138067001620fc3f8807705ae02bc0b788d5064e114422b8921149a21942e8839f016a05d401883b31612075c3dd8017051207341518005021a09cc03040b5803e002c3f886050aaa299c38e87230e4a230447186f10d0602d42958b1880ef007c00587f10c0a18842b38077108a1554533871d0e461c9446088e30de21a0c05a896f10a2053c42040b5803e002c3f882ef0ea61eec0c3858b09c614945368a35175206d4044c139055901de00f80770f7604845844077803e002c3f88b25003e002c3f882ef00d30ad442040678032019c157802706420abc300852302f2181448685fd120a24f42c5807707920c7c034847305ae12bc04486c714d901de0bc8391044603b405780dd0112052c0a4832d00d20e2c239841704f2278c47685a480cf0abc30081e7064217f405a8391078e2c12013c01f004a037c03b4019803e009406f8019004e019c03bc0771091020617d81e680cf283406781b8804f0c8400cc621004a2bd40138019063a0354040801f16a2019c4a88813040a1d6c0128605110a06ac060871d0e461c9446088e30de21a0c0c3858b0a4a138c5368ba903ca12cc15640d58c42009457a8027003e2d4400c831d00ce1f1408d80d501b622140d580c081ab1c8c378896f17210306302899704a6188c1a2808708e605b40dd406783ce000c10f829912322214043819d00a70d241ad4019803e009c5a8884f0eb6014c0f380030a2e1f1400c80fd1109014e00f802716a218840128af505aa014c0338035110a0206106888080cf061c029c0270f8a014c442891b0bde0bec409405380da007c0138b510eb614ac14740278c42009457a80df004e01da019c2fb0019009e01380cf0235009e310802515ea00cc01385ed1222031c48d85e5056a1f2c40c82fb009f083c0f340278c42009457a80330c0a188400f8b430f8e223c08a804f14da1cbc46280530a9a157400181e704a6021c58380270202278a029c60500a6188a027c1150a52162c2f2875f10a6181402780530c46) (ReplayFast.packedGroup 6 0x5c4b2830300e101d61c6838700a6071a039c1e700320c24000802e80cf231437782a0806700cc40140238046035a02cc05900cd011e0238632806700cc40e4071804a2072035c01f0095018612880610ffe1f2c18480010f1901a61a0805900a6084408c406780a601aa030c067108a01a4039806111ae005c0464061910a01c445182510f96009400188a110b21d9c030407380e2228c01288a1000609443e58287139e08bc392868300e50186030811a80e7046c29488da80e3019c422864d120a223a034c269111d019e1ba8174807f0f3c1e5803f069d01762c5871d0e4a2304471868303ca29b40448a348097017403287bb00960c243f8406580021bd202ec0010f01012e025812e8087259451f82c30bde010a025c9bb014e000c08f804b06062114527880880b7042c0be405982c6021a02bc123010d015605b808680a705c404340478942021a022c0a5010d010602a8086807b127c043403b8946021a016c47d005900de00f8b60806b070412a402f804a1e42016c09902b2044a015c78d0a561e42011c48f010d0066012800c802f02ec0434015800a0094006800300460c7400a82c7135a0b743e5819d002e1f44199802c802f193400a89ad0f960b1c16e819d00460c743088003002e0094017800c802b00643e8864d002a00d401585f8806b009400680190fa200540ce864d00460c743088003002e1f2c017c08b06b900ae038886c802b00643e882dd147e0b9415b85d305921edc4c486cb002a02dc0438023063a000c29183550c9a184400b8025001a1d043de802b02ae1ab434286830e5e085c063402b8a460094006800305161fbc063401980460c74000877700321f14012800d00061d043de833300b61c7439486a90cda00ac16e8a3f05ca0adc16487b7012a1b2c1aa8015016e0884043848301e6011c02b402b804a00340018023063a0ccc0ce802b039e1f2c016cb6b174100ae01680028047000c23a8919004600ac016c94b03a900ae48c819d08ea0254162800100321f1452189ad032a063c0c887cb005600b43e881110c32056a016c0190f8a11d404a8919033a06540c789ad0f9600ac0018017004a0034302808b141900ae0008777004a003432682af0fa211941c080c7012e1f1a00cc003004a003421f802b061e0b14016815305ba00643e5819d003e1eec32680530fa100ae1078777004a0034001831d005609e4125827d05161eec46b802d0f9600d41c3838d006e02ec05e80870d960b1c16e818f00761f4409e822f126200ba01dc141004a00ec0be82c1047100ee02f803b0bde0dca01dc90514b2279201bc31d02ba00d601280030056092c3dd802d0f96235c006828b04fa083c3bb864d055e1f441998a670e5219b4046802f8e821ef404a80bb017a021c365815908fe061405c402b80060094006802b0fa20ccc01687cb03fa046a016c8d7135a1b4447086ca8057007c3dd80218c9a006648287c6802f0094006854d0aba15643e887cb00e218c43268004801700043bb4005803e1eea000c025003e001401d84f3000200345b888490012079c226800b1152181400b8b1f08f600640108345004f0c9408d4021803e00944248295010e05b4006802104220e140e982fb10390086012801f10920a54043800b11522c7c23d80c9004203444494021803e0094424816d01d22cb404a82291676278c042872916ba0c7200cc005000200240f3801700ba017c00f802510920a54043816d16e22d0c016824c802f2414000804e80170094326837c801300940008005087e0242000c01f002e0004087864d0016079a000ca0d002e007c01280df00020aa400c800903ce000c0538073121a05e41c6811d04ce27941bb824e8013006418e801700020aa401d80050042009c0048179120a023c17b811d06b1009e00b8001055200241548179120a050c196402185520c8c04e80870bfa0b442e686328033005c00082a90bca00ec00f80df061e0ba400c80210dee1a7c482802700b22102013c03b004e079c0d682a9000a007c01282d1010e02741a182d9057217f42f78809005e01a2013c2a9003e009406f80a701f201a2010c52509c62d640ce81ad14b60c640f34019855204144bf831304860a02000c03b003e001421f84f3002e0004308831d0032079c306860f021e0ba401081a9120a09143e340218b1614942f28b590dda1bc4460870b132a07b44b584190155006601280df0006029c14c834c800310fc00f80df0002079c00180a70ab2193448f808b033a01fc1db82e50bb20b1c05881ff039500062c5801f00021cbc39986ef0cf22ea408789051082023c40a8423004d00060878001120a1d7a000c58b0bca19041a5863f04c2007c08780010a9e155c1748559063a0d541ab80190352008437688c10b062652010c4b30b16149427185e509f20e3c2c1827f14421be200cc235120a0c343e340018b16179431f84b30c82006451480008033149427185e50dda1bc4460870b132a06d44b583bb0836097a000c58b0a4a138c5d48b59067a13d40d781a300021c1c12d40018a4a138c2f288c1132a00041dd88cf057a1b0a00bc03b000a007c02281e705de005c00c86050aaa0bfc38e87230e4a230447186f10d06046c27185250b162ea44b7802b14da28d44b585a3096606d420d82928033001401d80190236))) (q (ReplayFast.packedGroup 5 0x1c94393802904b21b3447186830dd204cc156401180d60024326803515be05ec4828866801f254c3e8400780160024003800d1026000c04040078056008c019802b03ce0bec0358001001200c43268adf02f600d400880070256003c0eb813a806b01ac00481bf093a25f2018c0610032149400284e3003e007400482fd004e00c430282530aaa0172019c02b0066008e011820900e100ce01581e705f60bf4000803280570024001401d80d60034004804d0612007401580010bde051a015c01d007600043c985ef0056254c3bb402b805e002400181e70c0a01840d48ac900da00aa00ec01d00760dd401a80010f261df430280610e72138c004800303ce00bc10385550a4a0174311827508e605844ae8788806b002c409888b00160024030800303ce00d4103800c80770004561403780021e1a00ec01d0002045c0f08046803b18840058009006e249c0bd801c80671ddc065817e8063000439c402b8c0a002400181e7001601843c3802f0f120584219895d08a611cc1cf845a804700043be400b8046007c00480250006002c5b1890d0065002e00280230016002400181e70612007c0258009006217bc015864d011e051a018c0090006079c018809d000a008c00580610a5606a4177801f009600ac326803b063a184414186990d3a230409a88b714fa062436183bb132a283201dc01f009600ac32680090006079c00280230016090c17d877c80630014011800b0012000c0f383090012007c025803100d219340154031800a008c00580090006079c1848031003e012c015864d178900c6004800303ce001401182fb001500ae011802780021e4a011c009001a000c0f3830900c20034004800303ce06a4012800508f61814000802f0056155422d82ff00ce0e7c39187090de225bc20880c709c21e2406180f10b0a0a341e5400580d60004002402183ae01f2002c009009a001417d830900421df2002c023000a000401180090eee008400181e705fa1eda011c0cd00d500862f7837e801b00040068019002a2f32006c01900020024001820916ad002e00f804b0016002400181e7001a24f41528b80801b0064000800d1701007601d8022801b007c02580090c9a0c3401881410006003402d801d0bde08240a3401d80121934018807900be09b42a1801c801b00243268031061a0d2c030852509c6000c136807500a60c740e88a410e5e1bbc18a8057008218cc1048a14801700843e84009801a0184049800b0012005e37a801480170034032820900150036012823300c20094006801700e618141a4847f004d01ce012827a802f01cc012800d000200bc13d86210026) (q (ReplayFast.packedGroup 4 0x1c8400588810f12001c00b400d801e007c4f5400b803600340048025007e254c1fb89b4800f046c04c8465069211fc2248aef03b21ca439186e50cda1b5c1ce802d088e0fb4024806f000d000e0008009000600161578600800700240128005003e1c8400c80130016000c44a400b823600ac0214003804e008c00f80030016014400a811b00f60d540f480550dd50016008800503ce007c08d8345009e1124041401980120094006801b005200fc017803907b60f7401e80208023007c44a400583ce007c0088005164d004600782fb06121df2007c6f5003e1f1a005c00b001e007400c85dd00210016005826d000a08542a281ef03a6016415540238592011416f4007883e07cc003401d8032007401382c90046080a002c0e5000900be0af80048037006c002402b87be0012014c0630009009e4d6800480471204002401f9572001200ec915000900664c280048023141c0024007800e0e9a007c1c5000900361d68004801714f400240098a720012003c4f3000b002400580050006079c0068309006d001600880010236018400480070006079c00281a9001e0074030802f004e0d1c5b5400f800e002400181e706120016004800303ce0bbc00f801d000a018400c85ef0236162c2928011001e181423f834704a607f41cd85550e3a) (ReplayFast.packedGroup 1 0xd600040048822800300040048004800300040088009000600340f3804d003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u101 Z1940 101),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R u71 Z369 71),(R Z4132 u43 43),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1191,Z2346,Z3458⟩,⟨Z635,(R u28 Z1400 28),Z2583,Z3792⟩,⟨Z808,Z1642,Z2803,Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u100 Z2048 100),Z3158⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,Z1220,Z2374,Z3572⟩,⟨Z691,Z1499,Z2646,Z3875⟩,⟨Z871,Z1729,(R Z2880 u64 64),Z3967⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4071 u43 43),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1102,(R Z2140 u58 58),(R (R u63 Z3233 63) u64 64)⟩,⟨Z488,(R u57 Z1253 57),Z2444,Z3635⟩,⟨(R u71 Z739 71),Z1516,(R u124 Z2691 124),Z3899⟩,⟨Z903,(R u100 Z1848 100),(R u57 Z2924 57),Z3988⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4096,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),(R Z2221 u108 108),Z3322⟩,⟨Z573,(R (R Z1338 u92 92) u122 122),Z2488,Z3756⟩,⟨Z785,Z1580,Z2772,(R Z3924 u43 43)⟩,⟨Z924,(R u101 Z1896 101),(R (R u121 Z2945 121) u122 122),(R Z4009 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z972 28),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z404 1),Z4136,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1197,Z2359,Z3506⟩,⟨(R Z651 u69 69),(R u28 Z1408 28),Z2594,Z3827⟩,⟨(R u1 Z825 1),(R (R Z1655 u92 92) u94 94),(R u63 Z2808 63),(R Z3952 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R u100 Z2056 100),(R Z3183 u58 58)⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,Z1224,Z2378,Z3589⟩,⟨(R Z702 u94 94),Z1504,Z2654,Z3879⟩,⟨Z879,(R u100 Z1749 100),Z2887,Z3973⟩⟩,⟨⟨⟨Z264,Z4075,Z264,Z264⟩,Z1115,Z2148,(R u124 Z3301 124)⟩,⟨Z520,(R u121 Z1271 121),(R Z2461 u64 64),Z3661⟩,⟨(R u71 Z748 71),Z1520,(R u101 Z2736 101),Z3904⟩,⟨Z907,(R u100 Z1863 100),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4116 u43 43),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3335⟩,⟨(R (R Z595 u92 92) u108 108),(R u28 Z1349 28),(R u57 Z2499 57),Z3762⟩,⟨Z794,Z1585,Z2786,Z3928⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z422 65),(R Z4142 u43 43),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1202,Z2366,Z3528⟩,⟨Z675,Z1469,Z2619,Z3833⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),Z2836,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1060,(R u57 Z2074 57),(R (R Z3206 u94 94) u122 122)⟩,⟨Z480,Z1231,(R u63 Z2385 63),Z3610⟩,⟨(R u7 Z707 7),Z1508,(R u124 (R u100 Z2681 100) 124),Z3883⟩,⟨Z891,(R u100 Z1754 100),Z2909,Z3978⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,(R Z1126 u94 94),(R (R Z2166 u108 108) u122 122),(R u124 Z3307 124)⟩,⟨Z526,(R u121 Z1279 121),Z2476,Z3689⟩,⟨Z758,(R u63 Z1562 63),Z2755,Z3908⟩,⟨Z911,(R (R u100 Z1869 100) u108 108),(R u121 Z2937 121),Z3997⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4120,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),Z2325,Z3373⟩,⟨Z599,(R Z1389 u92 92),(R u121 Z2532 121),Z3778⟩,⟨Z798,(R Z1604 u127 127),Z2793,Z3935⟩,⟨Z950,(R u37 Z1908 37),(R u121 Z3039 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4044,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1021 u92 92),Z2025,(R u121 Z3138 121)⟩,⟨⟨Z453,Z4148,Z453,Z453⟩,Z1212,Z2370,Z3563⟩,⟨Z682,(R Z1495 u94 94),Z2642,Z3866⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z3962⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4066,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R u121 Z2102 121),(R u63 Z3225 63)⟩,⟨Z484,(R u57 Z1239 57),(R Z2434 u127 127),Z3617⟩,⟨(R u7 Z725 7),Z1512,(R u124 (R u100 Z2687 100) 124),Z3895⟩,⟨Z897,Z1765,(R u57 Z2920 57),Z3983⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4091,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),(R Z2217 u108 108),Z3317⟩,⟨Z540,(R Z1313 u58 58),(R Z2483 u108 108),Z3712⟩,⟨Z771,(R u63 Z1569 63),Z2766,Z3920⟩,⟨Z915,(R u101 Z1890 101),(R u121 Z2941 121),Z4002⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4124,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2339,Z3385⟩,⟨Z609,(R u28 Z1395 28),(R Z2565 u58 58),Z3784⟩,⟨Z803,(R u28 Z1611 28),Z2799,Z3941⟩,⟨Z958,(R u101 Z1934 101),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 Z1941 101),Z3105⟩,⟨⟨(R u71 Z370 71),Z4133,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,Z2348,Z3465⟩,⟨Z644,(R u28 Z1402 28),(R Z2588 u122 122),Z3801⟩,⟨Z810,Z1652,Z2805,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1030,Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,Z1221,Z2375,Z3575⟩,⟨Z693,Z1501,Z2647,Z3876⟩,⟨Z873,Z1732,(R Z2881 u64 64),Z3970⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,Z1103,(R Z2141 u58 58),(R (R u63 Z3234 63) u64 64)⟩,⟨Z490,(R u121 Z1265 121),(R Z2458 u64 64),Z3644⟩,⟨(R u71 Z740 71),Z1517,(R u124 (R u100 Z2693 100) 124),Z3900⟩,⟨Z904,(R u100 Z1850 100),(R u57 Z2925 57),Z3989⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4099,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1158 71),Z2222,Z3327⟩,⟨Z574,(R (R Z1339 u94 94) u122 122),(R u57 Z2490 57),Z3758⟩,⟨Z787,Z1581,Z2781,Z3925⟩,⟨Z926,(R u101 Z1898 101),Z2999,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z975 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z415 65),Z4138,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1198,Z2361,Z3519⟩,⟨Z652,(R u28 Z1411 28),Z2615,Z3828⟩,⟨(R u1 Z828 1),(R Z1657 u92 92),(R u63 Z2811 63),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4057 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,Z2061,(R (R Z3184 u58 58) u64 64)⟩,⟨Z477,Z1225,Z2379,Z3591⟩,⟨(R Z703 u94 94),Z1505,Z2660,Z3880⟩,⟨Z880,(R u100 Z1750 100),Z2898,Z3974⟩⟩,⟨⟨⟨Z267,Z4077,Z267,Z267⟩,Z1121,Z2150,(R u124 Z3302 124)⟩,⟨Z522,(R u121 Z1274 121),Z2465,Z3663⟩,⟨(R u71 Z749 71),Z1553,Z2748,Z3905⟩,⟨Z908,(R (R u100 Z1865 100) u108 108),(R (R u57 Z2929 57) u58 58),Z3993⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4117 u43 43),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u101 Z2311 101),Z3337⟩,⟨(R (R Z596 u92 92) u108 108),Z1367,(R u121 Z2516 121),Z3763⟩,⟨Z795,Z1590,Z2788,Z3929⟩,⟨Z945,Z1905,(R u124 (R u121 Z3027 121) 124),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4041,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z424 65),(R Z4143 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1203,Z2367,Z3531⟩,⟨Z678,Z1470,Z2630,Z3835⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1677 1) 37),(R Z2853 u127 127),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1067,(R u121 Z2093 121),(R (R Z3207 u94 94) u122 122)⟩,⟨Z481,Z1232,(R u63 Z2392 63),Z3613⟩,⟨(R u7 Z713 7),Z1509,(R u124 Z2682 124),Z3884⟩,⟨Z892,Z1755,Z2910,Z3980⟩⟩,⟨⟨⟨Z290,(R Z4087 u43 43),Z290,Z290⟩,(R Z1127 u94 94),(R (R Z2167 u108 108) u122 122),(R u124 Z3308 124)⟩,⟨Z529,(R u121 Z1280 121),Z2477,Z3691⟩,⟨Z761,(R u63 Z1563 63),Z2760,Z3909⟩,⟨Z912,(R (R u100 Z1870 100) u108 108),(R u121 Z2938 121),Z3999⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),Z2329,Z3378⟩,⟨Z602,(R Z1390 u92 92),Z2541,Z3780⟩,⟨Z800,(R Z1605 u127 127),Z2795,Z3936⟩,⟨Z952,(R u37 Z1912 37),(R u121 Z3040 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1022 u92 92),Z2031,(R u121 Z3149 121)⟩,⟨⟨Z457,Z4149,Z457,Z457⟩,Z1213,Z2371,Z3566⟩,⟨Z683,(R Z1496 u94 94),Z2643,Z3868⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),Z2859,Z3963⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,Z1077,(R u121 Z2106 121),(R u63 Z3229 63)⟩,⟨Z485,(R u57 Z1242 57),Z2435,Z3619⟩,⟨Z728,Z1513,(R u124 Z2688 124),Z3896⟩,⟨Z899,(R (R Z1787 u36 36) u43 43),(R u57 Z2921 57),Z3984⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4092,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R Z2218 u108 108),Z3318⟩,⟨Z541,Z1322,(R Z2484 u108 108),Z3713⟩,⟨Z772,(R u63 Z1571 63),Z2767,Z3921⟩,⟨Z916,(R u101 Z1891 101),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4125,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2341,Z3386⟩,⟨Z618,(R u28 Z1396 28),(R Z2566 u58 58),Z3786⟩,⟨Z804,(R u28 Z1612 28),Z2800,Z3942⟩,⟨Z961,(R u101 Z1936 101),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R Z4026 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,Z1957,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z386,Z4134,Z386,Z386⟩,Z1194,Z2356,Z3486⟩,⟨(R Z646 u69 69),(R u28 Z1405 28),(R Z2589 u122 122),Z3823⟩,⟨Z811,(R (R Z1653 u92 92) u94 94),Z2806,Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1046 u5 5),Z2053,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,Z1222,Z2376,Z3577⟩,⟨(R Z699 u94 94),Z1502,Z2648,Z3877⟩,⟨Z875,(R Z1734 u36 36),(R Z2884 u64 64),Z3971⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,Z1109,(R Z2142 u58 58),(R (R u63 Z3235 63) u64 64)⟩,⟨Z491,(R u121 Z1268 121),(R Z2459 u64 64),Z3645⟩,⟨(R u71 Z742 71),Z1518,Z2722,Z3902⟩,⟨Z905,(R u100 Z1854 100),(R u57 Z2926 57),Z3990⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4100,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),Z2236,Z3328⟩,⟨Z583,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2493 57),Z3759⟩,⟨Z790,Z1582,Z2783,Z3926⟩,⟨Z935,(R u101 Z1899 101),(R u63 (R u57 Z3010 57) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z981 28),(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u65 Z418 65),(R Z4140 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1200,Z2362,Z3521⟩,⟨Z654,(R (R u28 Z1418 28) u60 60),Z2616,Z3829⟩,⟨Z833,(R (R Z1658 u92 92) u94 94),Z2813,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,Z2064,Z3187⟩,⟨Z478,Z1226,Z2381,Z3594⟩,⟨(R Z704 u94 94),Z1506,(R u124 Z2675 124),Z3881⟩,⟨Z882,(R u100 Z1752 100),Z2904,Z3975⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4084,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1123 u94 94),Z2152,(R u124 Z3303 124)⟩,⟨Z523,(R u121 Z1276 121),Z2469,Z3665⟩,⟨(R u71 Z751 71),(R u63 Z1557 63),Z2753,Z3906⟩,⟨Z909,(R (R u100 Z1866 100) u108 108),(R u121 Z2935 121),Z3994⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,(R u71 Z1169 71),(R u101 Z2316 101),Z3339⟩,⟨(R (R Z597 u92 92) u108 108),Z1385,(R u121 Z2523 121),Z3775⟩,⟨Z796,Z1591,Z2790,Z3930⟩,⟨Z947,(R u37 Z1906 37),(R u124 (R u121 Z3028 121) 124),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4042 u43 43),Z35,Z35⟩,(R Z1018 u92 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨⟨Z440,(R Z4145 u43 43),Z440,Z440⟩,Z1209,Z2368,Z3534⟩,⟨Z679,Z1489,Z2636,Z3854⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),(R Z2856 u127 127),Z3960⟩⟩,⟨⟨⟨Z181,Z4063,Z181,Z181⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R (R Z3209 u94 94) u122 122)⟩,⟨Z482,Z1233,Z2415,Z3614⟩,⟨(R u7 Z714 7),Z1510,(R u100 Z2683 100),Z3885⟩,⟨Z894,Z1758,Z2911,Z3981⟩⟩,⟨⟨⟨Z293,(R Z4088 u43 43),Z293,Z293⟩,(R Z1128 u94 94),(R Z2168 u122 122),(R u124 Z3309 124)⟩,⟨Z535,Z1288,Z2481,Z3708⟩,⟨Z769,(R u63 Z1566 63),Z2764,Z3910⟩,⟨Z913,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4000⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1175 71),Z2330,Z3382⟩,⟨Z605,(R Z1391 u92 92),(R Z2562 u58 58),Z3782⟩,⟨Z801,Z1606,Z2796,Z3939⟩,⟨Z954,(R u101 Z1932 101),(R u121 Z3041 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R Z2033 u36 36),(R u121 Z3150 121)⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1217,Z2372,Z3568⟩,⟨Z685,(R Z1497 u94 94),Z2644,Z3873⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),Z2869,Z3964⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4069,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1098,Z2112,(R u63 Z3231 63)⟩,⟨Z486,(R u57 Z1245 57),Z2437,Z3620⟩,⟨(R u71 Z733 71),Z1514,(R u100 Z2689 100),Z3897⟩,⟨Z901,(R u100 Z1799 100),(R u57 Z2922 57),Z3985⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4093,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R Z2219 u108 108),Z3319⟩,⟨Z545,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2486 u108 108),Z3733⟩,⟨Z774,(R u63 Z1572 63),Z2768,Z3922⟩,⟨Z917,(R u101 Z1892 101),(R u121 Z2943 121),Z4007⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4128,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1186,Z2342,Z3390⟩,⟨Z628,(R u28 Z1397 28),(R Z2567 u58 58),Z3787⟩,⟨Z806,(R u28 Z1617 28),Z2801,Z3943⟩,⟨Z964,(R u101 Z1937 101),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,Z1195,Z2358,Z3501⟩,⟨(R Z647 u69 69),(R u28 Z1406 28),(R Z2591 u122 122),Z3826⟩,⟨(R u1 Z814 1),(R (R Z1654 u92 92) u94 94),Z2807,Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1049 u5 5),(R u100 Z2055 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z473,Z4160,Z473,Z473⟩,Z1223,Z2377,Z3587⟩,⟨(R Z701 u94 94),Z1503,Z2651,Z3878⟩,⟨Z877,(R Z1735 u36 36),(R Z2885 u64 64),(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,Z1114,(R Z2143 u58 58),(R (R u63 Z3236 63) u64 64)⟩,⟨Z493,(R u121 Z1270 121),(R Z2460 u64 64),Z3651⟩,⟨(R u71 Z745 71),Z1519,(R u101 Z2729 101),Z3903⟩,⟨Z906,(R u100 Z1860 100),(R u57 Z2927 57),(R Z3991 u43 43)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),Z2299,Z3333⟩,⟨(R Z594 u108 108),Z1341,(R u57 Z2497 57),Z3761⟩,⟨Z791,Z1584,Z2784,Z3927⟩,⟨Z938,(R u101 Z1901 101),(R u63 (R u57 Z3012 57) 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z421 65),(R Z4141 u43 43),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1201,Z2365,Z3524⟩,⟨Z656,Z1447,Z2618,Z3830⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R u63 Z2815 63),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,(R u57 Z2070 57),Z3192⟩,⟨Z479,Z1228,Z2382,Z3596⟩,⟨Z705,Z1507,(R u124 Z2678 124),Z3882⟩,⟨Z884,(R u100 Z1753 100),Z2907,Z3976⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,(R Z1124 u94 94),(R (R Z2164 u108 108) u122 122),Z3306⟩,⟨Z525,(R u121 Z1277 121),Z2475,Z3670⟩,⟨Z754,(R u63 Z1560 63),Z2754,Z3907⟩,⟨Z910,(R (R u100 Z1868 100) u108 108),(R u121 Z2936 121),Z3995⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4119,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),(R u101 Z2320 101),Z3372⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1388 u92 92),(R u121 Z2529 121),Z3776⟩,⟨Z797,(R Z1603 u127 127),Z2792,Z3932⟩,⟨Z948,(R u37 Z1907 37),(R u124 (R u121 Z3029 121) 124),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4043,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1020 u92 92),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z446,Z4147,Z446,Z446⟩,Z1210,Z2369,Z3545⟩,⟨Z680,(R Z1494 u94 94),Z2641,Z3861⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R Z2857 u127 127),Z3961⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4065,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1075 u69 69),(R u121 Z2100 121),(R (R Z3210 u94 94) u122 122)⟩,⟨Z483,Z1235,(R Z2432 u127 127),Z3615⟩,⟨(R u7 Z720 7),Z1511,(R u124 Z2684 124),Z3886⟩,⟨Z895,Z1763,(R u57 Z2919 57),Z3982⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4090,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1129,(R (R Z2169 u108 108) u122 122),(R Z3314 u127 127)⟩,⟨Z538,(R u28 Z1299 28),(R Z2482 u108 108),Z3710⟩,⟨Z770,(R u63 Z1568 63),Z2765,Z3914⟩,⟨Z914,(R u101 Z1889 101),(R u121 Z2940 121),Z4001⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1177,Z2335,Z3384⟩,⟨Z606,(R Z1392 u92 92),(R Z2563 u58 58),Z3783⟩,⟨Z802,(R u28 Z1607 28),Z2798,Z3940⟩,⟨Z956,(R u101 Z1933 101),(R u124 Z3083 124),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R Z2034 u36 36),(R Z3155 u127 127)⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,Z1219,Z2373,Z3570⟩,⟨Z687,(R Z1498 u94 94),Z2645,Z3874⟩,⟨Z868,Z1712,Z2875,Z3965⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4070,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1099,Z2117,(R (R u63 Z3232 63) u64 64)⟩,⟨Z487,(R u57 Z1248 57),Z2440,Z3632⟩,⟨(R u71 Z736 71),Z1515,(R u124 (R u100 Z2690 100) 124),Z3898⟩,⟨Z902,Z1817,(R u57 Z2923 57),Z3986⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),(R Z2220 u108 108),Z3321⟩,⟨Z546,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2487 u108 108),Z3739⟩,⟨Z777,Z1574,Z2771,(R Z3923 u43 43)⟩,⟨Z921,(R u101 Z1895 101),(R u121 Z2944 121),Z4008⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4129,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1189,Z2345,Z3456⟩,⟨Z631,(R u28 Z1399 28),Z2580,Z3789⟩,⟨Z807,(R Z1630 u64 64),Z2802,Z3944⟩,⟨Z966,(R u101 Z1939 101),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
