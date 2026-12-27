import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2475566 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101167352037526) (lf 140754468831452) (lf 1204357)) (node (lf 47832447000599) (lf 6979919880) (lf 105563585773596) (lf 47832447000599)) (node (lf 1318945) (lf 1810525) (lf 126459138850916) (lf 1318945)) (node (lf 129204361732267) (lf 130857454854310) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 9731907717) (lf 35738356211743) (lf 17249067233) (lf 9731907717)) (node (lf 17593863929864) (lf 15906480325) (lf 139649520484396) (lf 17593863929864)) (node (lf 123705863938201) (lf 139103053652125) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228259887) (lf 15906726059) (lf 4228259887) (lf 4228259887))) (node (node (lf 1302673) (lf 140200551866551) (lf 3195163) (lf 1302673)) (node (lf 120407060603027) (lf 753749) (lf 138550948364346) (lf 120407060603027)) (node (lf 15369281699) (lf 1843297) (lf 15369281699) (lf 15369281699)) (node (lf 11879702701) (lf 201219084509230) (lf 11879702701) (lf 11879702701))) (node (node (lf 10403094675) (lf 1153027620231119024) (lf 3187075) (lf 10403094675)) (node (lf 2214846487) (lf 119311441764553) (lf 2080894) (lf 2214846487)) (node (lf 11208532105) (lf 9445746396616225063072) (lf 11208532105) (lf 11208532105)) (node (lf 3959873587) (lf 1153051262549885104) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 10000343173) (lf 106115288719513) (lf 69827176546398) (lf 10000343173)) (node (lf 100615582834835) (lf 8560226109437932765320) (lf 117658213859356) (lf 100615582834835)) (node (lf 53330676293661) (lf 68725718556701) (lf 53330676293661) (lf 53330676293661)) (node (lf 129205167055019) (lf 7047274597) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 110511187435657) (lf 96114251522628260181950494) (lf 17249050817) (lf 110511187435657)) (node (lf 101715094446217) (lf 15906480269) (lf 109963377180726) (lf 101715094446217)) (node (lf 106113677861009) (lf 69825498701911) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819243183) (lf 68726792429613) (lf 12819243183) (lf 12819243183))) (node (node (lf 3288473609) (lf 140200551833759) (lf 3309863) (lf 3288473609)) (node (lf 981886983952629915) (lf 990910679573102740) (lf 116561118134336) (lf 981886983952629915)) (node (lf 15369281669) (lf 53332622934048) (lf 15369281669) (lf 15369281669)) (node (lf 12953460909) (lf 16040911023) (lf 12953460909) (lf 12953460909))) (node (node (lf 1946361877) (lf 1153027619828400288) (lf 94568200896536) (lf 1946361877)) (node (lf 4228112407) (lf 119311441666201) (lf 126457259802696) (lf 4228112407)) (node (lf 11879620745) (lf 59380608049188) (lf 11879620745) (lf 11879620745)) (node (lf 3355738132) (lf 2072789) (lf 3355738132) (lf 3355738132)))) (node (node (node (lf 11074117765) (lf 4501284809600976371738) (lf 140203773386943) (lf 11074117765)) (node (lf 118209782161559) (lf 1794253) (lf 139648446742556) (lf 118209782161559)) (node (lf 88521357631641) (lf 121510733455517) (lf 88521357631641) (lf 88521357631641)) (node (lf 1417261) (lf 15638257893) (lf 1417261) (lf 1417261))) (node (node (lf 95117487743109) (lf 140200686117051) (lf 3326217) (lf 95117487743109)) (node (lf 7969822186296669536392) (lf 14027432137) (lf 125356540198966) (lf 7969822186296669536392)) (node (lf 8265006124671624741008) (lf 140202833862875) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16040452267) (lf 130307900350637) (lf 16040452267) (lf 16040452267))) (node (node (lf 10805715085) (lf 1581121) (lf 3277119) (lf 10805715085)) (node (lf 121506572230797) (lf 712726) (lf 138551351017536) (lf 121506572230797)) (node (lf 11745419427) (lf 123710025113761) (lf 11745419427) (lf 11745419427)) (node (lf 12953460909) (lf 15906709713) (lf 12953460909) (lf 12953460909))) (node (node (lf 86321931657363) (lf 1026937276964864197) (lf 109961363914776) (lf 86321931657363)) (node (lf 10805829783) (lf 123709622395033) (lf 123159530176596) (lf 10805829783)) (node (lf 828759099600830600) (lf 1062977070777794724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 34638307581975) (lf 8389615675) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 7231862348606289805445) (lf 12550750362) (lf 1153061708313116862) (lf 7231862348606289805445)) (node (lf 963857191877664914) (lf 14027432133) (lf 1409068) (lf 963857191877664914)) (node (lf 123705863954585) (lf 139103322218701) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707655931444491223180) (lf 1908965) (lf 8707655931444491223180) (lf 8707655931444491223180))) (node (node (lf 112711552966797) (lf 140200686117039) (lf 3260687) (lf 112711552966797)) (node (lf 87421711769747) (lf 14027399313) (lf 109963645616186) (lf 87421711769747)) (node (lf 93469629776035) (lf 140202833862815) (lf 93469629776035) (lf 93469629776035)) (node (lf 35737416622125) (lf 16980484269) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 14027071633) (lf 106115691389105) (lf 3285391) (lf 14027071633)) (node (lf 990879889489084564) (lf 122060287959190) (lf 1835104) (lf 990879889489084564)) (node (lf 15503581351) (lf 9445746397716005191888) (lf 15503581351) (lf 15503581351)) (node (lf 1450129) (lf 1153052362330144944) (lf 1450129) (lf 1450129))) (node (node (lf 117108525703317) (lf 14362935495) (lf 139648178307096) (lf 117108525703317)) (node (lf 12819095707) (lf 14967087323) (lf 139652204838996) (lf 12819095707)) (node (lf 1044936280432230536) (lf 60480119693350) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 105015642742935) (lf 68727732019293) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1335429) (lf 855785096552431766) (lf 2089087) (lf 1335429)) (node (lf 47832447049751) (lf 114912455614601) (lf 1277980) (lf 47832447049751)) (node (lf 53330676293663) (lf 68725987057749) (lf 139653278580836) (lf 53330676293663)) (node (lf 102815948431523) (lf 127558852591782) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 10268778629) (lf 69823350956087) (lf 17249067201) (lf 10268778629)) (node (lf 88520954929289) (lf 13758931085) (lf 102266795671606) (lf 88520954929289)) (node (lf 106113677893777) (lf 8265136760400524181660) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449485359) (lf 16040943787) (lf 7449485359) (lf 7449485359))) (node (node (lf 1433745) (lf 140200551866543) (lf 3178785) (lf 1433745)) (node (lf 120409073885339) (lf 6174711828) (lf 139650460008506) (lf 120409073885339)) (node (lf 125905692565667) (lf 53332690051105) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953460911) (lf 16040943847) (lf 12953460911) (lf 12953460911))) (node (node (lf 10403111059) (lf 1153027620231119008) (lf 3195259) (lf 10403111059)) (node (lf 4228128799) (lf 119311441764505) (lf 116561655005256) (lf 4228128799)) (node (lf 15637733541) (lf 1876069) (lf 15637733541) (lf 15637733541)) (node (lf 3422855189) (lf 1007667) (lf 3422855189) (lf 3422855189)))) (node (node (node (lf 11074084997) (lf 12416639129) (lf 69827176546366) (lf 11074084997)) (node (lf 118207768879251) (lf 8560262138234951729288) (lf 125354795368476) (lf 118207768879251)) (node (lf 53330676293657) (lf 123709890978005) (lf 53330676293657) (lf 53330676293657)) (node (lf 837765199746654370) (lf 57731273498697) (lf 837765199746654370) (lf 837765199746654370))) (node (node (lf 13490069641) (lf 106115691405495) (lf 17248821441) (lf 13490069641)) (node (lf 6789122479188201341064) (lf 8707854109071898083468) (lf 116560447045686) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 69825364418591) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040468655) (lf 15906726117) (lf 16040468655) (lf 16040468655))) (node (node (lf 5435957257) (lf 7084410014100092207262) (lf 3326247) (lf 5435957257)) (node (lf 981886983952621714) (lf 1761367) (lf 117660629778496) (lf 981886983952621714)) (node (lf 1368103) (lf 53332622835744) (lf 1368103) (lf 1368103)) (node (lf 11879686289) (lf 17114718383) (lf 11879686289) (lf 11879686289))) (node (node (lf 46731190542357) (lf 117111747322053) (lf 100065759117336) (lf 46731190542357)) (node (lf 6375596055) (lf 123709622493385) (lf 138551887888456) (lf 6375596055)) (node (lf 15637815461) (lf 6980149284) (lf 15637815461) (lf 15637815461)) (node (lf 3355738132) (lf 1876181) (lf 3355738132) (lf 3355738132)))) (node (node (node (lf 13221601413) (lf 12752216234) (lf 140754603065566) (lf 13221601413)) (node (lf 100615985488019) (lf 1925325) (lf 100067101294636) (lf 100615985488019)) (node (lf 106113677910173) (lf 139103053766813) (lf 106113677910173) (lf 106113677910173)) (node (lf 130303739076749) (lf 15638257865) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 106115691372719) (lf 3162383) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 15101206733) (lf 138550679928886) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 123710025195679) (lf 11208532131) (lf 11208532131)) (node (lf 12819226791) (lf 15906676941) (lf 12819226791) (lf 12819226791))) (node (node (lf 10805715081) (lf 4362584112) (lf 3350935) (lf 10805715081)) (node (lf 121506840682637) (lf 6308945942) (lf 1638472) (lf 121506840682637)) (node (lf 12282290339) (lf 123709890961617) (lf 12282290339) (lf 12282290339)) (node (lf 11879686289) (lf 15906513073) (lf 11879686289) (lf 11879686289))) (node (node (lf 117108257235091) (lf 954875284611965060) (lf 116558433779736) (lf 117108257235091)) (node (lf 12819112095) (lf 1008925627905638600) (lf 125358553464916) (lf 12819112095)) (node (lf 1044936280432230564) (lf 1892455) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 34088551858214) (lf 8523833403) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 1122313) (lf 1564735) (lf 140203706269886) (lf 1122313)) (node (lf 1253401) (lf 14832771277) (lf 109962706092076) (lf 1253401)) (node (lf 123708011454623) (lf 139103322218653) (lf 123708011454623) (lf 123708011454623)) (node (lf 1062946280693907596) (lf 15638241481) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 918828891648401540) (lf 140200686117023) (lf 3293455) (lf 918828891648401540)) (node (lf 102815008792731) (lf 15101206673) (lf 116560715481146) (lf 102815008792731)) (node (lf 1351717) (lf 140202699612375) (lf 1351717) (lf 1351717)) (node (lf 35737416605713) (lf 15906480301) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 14027202705) (lf 106115691389089) (lf 3309935) (lf 14027202705)) (node (lf 990879889489084556) (lf 118761685827734) (lf 1867876) (lf 990879889489084556)) (node (lf 15503646887) (lf 9445746397716005191840) (lf 15503646887) (lf 15503646887)) (node (lf 12953460881) (lf 1071986469257216176) (lf 12953460881) (lf 12953460881))) (node (node (lf 117108257235077) (lf 15436677319) (lf 94568469331996) (lf 117108257235077)) (node (lf 14966579355) (lf 14832853147) (lf 125358687682646) (lf 14966579355)) (node (lf 1044936280432214152) (lf 7382818854) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 855785096552431766) (lf 8389607532) (lf 855785096552431766) (lf 855785096552431766))))) (node (node (node (node (lf 1335443) (lf 104465886920854) (lf 69827243663455) (lf 1335443)) (node (lf 1252030385236410391) (lf 128107668906183) (lf 109961632350236) (lf 1252030385236410391)) (node (lf 35736342732825) (lf 53332555767837) (lf 138553901154406) (lf 35736342732825)) (node (lf 129204227498147) (lf 130857387475110) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 110511187370117) (lf 69823350956079) (lf 141304358772929) (lf 110511187370117)) (node (lf 119307817394327) (lf 15906611405) (lf 105565330604086) (lf 119307817394327)) (node (lf 123705863938193) (lf 9298154428528259072156) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449468967) (lf 130857723322538) (lf 7449468967) (lf 7449468967))) (node (node (lf 1433759) (lf 140200551866527) (lf 3277089) (lf 1433759)) (node (lf 120409073901723) (lf 696340) (lf 1572928) (lf 120409073901723)) (node (lf 11611185285) (lf 53332555735073) (lf 11611185285) (lf 11611185285)) (node (lf 1450159) (lf 17114718443) (lf 1450159) (lf 1450159))) (node (node (lf 84672462880915) (lf 1153027620231053472) (lf 3219847) (lf 84672462880915)) (node (lf 6375612447) (lf 123709622509769) (lf 117661166649416) (lf 6375612447)) (node (lf 11879637129) (lf 59930430971941) (lf 11879637129) (lf 11879637129)) (node (lf 409636) (lf 999474) (lf 409636) (lf 409636)))) (node (node (node (lf 13221568645) (lf 12953526425) (lf 69827176415294) (lf 13221568645)) (node (lf 100615985504407) (lf 8560262142083443769480) (lf 126454307012636) (lf 100615985504407)) (node (lf 53330676293649) (lf 139103322218715) (lf 53330676293649) (lf 53330676293649)) (node (lf 1053937981860438178) (lf 7047274569) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 13490135177) (lf 106115691405487) (lf 3227913) (lf 13490135177)) (node (lf 7969714099905612644488) (lf 1712209) (lf 117659958689846) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 1576329145188270110) (lf 123708011454617) (lf 123708011454617)) (node (lf 11745452199) (lf 16980484331) (lf 11745452199) (lf 11745452199))) (node (node (lf 3288604689) (lf 9371810785588483047582) (lf 3178801) (lf 3288604689)) (node (lf 1286173) (lf 770135) (lf 123158187999296) (lf 1286173)) (node (lf 56628540203047) (lf 53332488618016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1450157) (lf 1144045712696983726) (lf 1450157) (lf 1450157))) (node (node (lf 5704458261) (lf 125907840344261) (lf 102264782405656) (lf 5704458261)) (node (lf 6375858207) (lf 123709622493337) (lf 139651399532616) (lf 6375858207)) (node (lf 15637880997) (lf 59380608049188) (lf 15637880997) (lf 15637880997)) (node (lf 294932) (lf 16913301716) (lf 294932) (lf 294932)))) (node (node (node (lf 11074183301) (lf 12752216218) (lf 140754603065534) (lf 11074183301)) (node (lf 118209782145171) (lf 1925339) (lf 102266124582956) (lf 118209782145171)) (node (lf 123705863954589) (lf 123709890928845) (lf 123705863954589) (lf 123705863954589)) (node (lf 792728653582860428) (lf 1908967) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 112711552868493) (lf 106115691372703) (lf 3211535) (lf 112711552868493)) (node (lf 7969822190145161560200) (lf 14027432081) (lf 105565599039546) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 140202833862871) (lf 11476967587) (lf 11476967587)) (node (lf 16040583343) (lf 15906676909) (lf 16040583343) (lf 16040583343))) (node (node (lf 14026940553) (lf 4362584096) (lf 3277151) (lf 14026940553)) (node (lf 121506572181645) (lf 122060287959238) (lf 1736788) (lf 121506572181645)) (node (lf 15503515811) (lf 141302345441489) (lf 15503515811) (lf 15503515811)) (node (lf 12953460881) (lf 17248886993) (lf 12953460881) (lf 12953460881))) (node (node (lf 117108525670547) (lf 1026937276964839556) (lf 125354526933016) (lf 117108525670547)) (node (lf 14966595743) (lf 1008925627905638552) (lf 126458065109076) (lf 14966595743)) (node (lf 1044931881714614408) (lf 7382827111) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 34088551858198) (lf 1702429936701104186) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 40133852274697) (lf 69823350956091) (lf 17249067261) (lf 40133852274697)) (node (lf 17593863946260) (lf 15906513101) (lf 117659287601196) (lf 17593863946260)) (node (lf 88521223381137) (lf 121510330736797) (lf 88521223381137) (lf 88521223381137)) (node (lf 1062946280693858444) (lf 1908937) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 918828892453707908) (lf 105015911309487) (lf 3211543) (lf 918828892453707908)) (node (lf 120407194837147) (lf 1008921229187940496) (lf 117660227125306) (lf 120407194837147)) (node (lf 6778363941) (lf 1144037465621479582) (lf 6778363941) (lf 6778363941)) (node (lf 1369121227842879504) (lf 1957999) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 7674638256168252833928) (lf 141300197744817) (lf 3342703) (lf 7674638256168252833928)) (node (lf 990878240020267148) (lf 122060220711062) (lf 1884262) (lf 990878240020267148)) (node (lf 1035927981531652258) (lf 9445746397716005126304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 450611) (lf 1153052362329948336) (lf 450611) (lf 450611))) (node (node (lf 954846693886673028) (lf 15436792007) (lf 100066027552796) (lf 954846693886673028)) (node (lf 12819095703) (lf 14967070875) (lf 138552827412566) (lf 12819095703)) (node (lf 1400875) (lf 131407143297191) (lf 1400875) (lf 1400875)) (node (lf 104465954168998) (lf 8389607516) (lf 104465954168998) (lf 104465954168998))))) (node (node (node (node (lf 10872832132) (lf 12953526455) (lf 69826438225983) (lf 10872832132)) (node (lf 1252047977422454807) (lf 8560262142083443769540) (lf 116558702215196) (lf 1252047977422454807)) (node (lf 53328528777241) (lf 68725987057693) (lf 139654889193596) (lf 53328528777241)) (node (lf 129205167038635) (lf 1908841) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 10268844169) (lf 69823216705591) (lf 17249050849) (lf 10268844169)) (node (lf 119307280507017) (lf 14832738445) (lf 1490998) (lf 119307280507017)) (node (lf 123708011454621) (lf 1826911) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449600047) (lf 1941613) (lf 7449600047) (lf 7449600047))) (node (node (lf 11678236816) (lf 140200551833775) (lf 3260711) (lf 11678236816)) (node (lf 120409073868947) (lf 6174711828) (lf 109964048269376) (lf 120409073868947)) (node (lf 15369347237) (lf 53332622934096) (lf 15369347237) (lf 15369347237)) (node (lf 12953460911) (lf 17114718439) (lf 12953460911) (lf 12953460911))) (node (node (lf 1220629) (lf 9445602264933327044768) (lf 85772107743256) (lf 1220629)) (node (lf 2080595991) (lf 123709622509721) (lf 125357748158536) (lf 2080595991)) (node (lf 12416508041) (lf 7248609381) (lf 12416508041) (lf 12416508041)) (node (lf 409620) (lf 2072805) (lf 409620) (lf 409620)))) (node (node (node (lf 10000375941) (lf 549473243359494186) (lf 69826371108926) (lf 10000375941)) (node (lf 118208171548823) (lf 8560262142083443753096) (lf 138548935098396) (lf 118208171548823)) (node (lf 87046200935750735069642768) (lf 123709890977949) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053944579064422562) (lf 7047258185) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 900803498022609028) (lf 106115691405471) (lf 3293449) (lf 900803498022609028)) (node (lf 7969822190145161576596) (lf 53331750363153) (lf 123157516910646) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 123710025195735) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226795) (lf 15906726061) (lf 12819226795) (lf 12819226795))) (node (node (lf 5436219409) (lf 9371806279240076607646) (lf 3260721) (lf 5436219409)) (node (lf 86322065875085) (lf 6308945942) (lf 125357211287616) (lf 86322065875085)) (node (lf 161631833538599) (lf 123710025212121) (lf 161631833538599) (lf 161631833538599)) (node (lf 106114751766673) (lf 16040960209) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5704491029) (lf 112713432342661) (lf 1245208) (lf 5704491029)) (node (lf 10805829787) (lf 119311307448473) (lf 117661971955796) (lf 10805829787)) (node (lf 15637880969) (lf 15369543845) (lf 15637880969) (lf 15637880969)) (node (lf 1499191) (lf 8523849851) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13221798021) (lf 104466155389082) (lf 140754602934462) (lf 13221798021)) (node (lf 819742003801809042) (lf 15705260236) (lf 105564659515436) (lf 819742003801809042)) (node (lf 106113677910169) (lf 123709890928797) (lf 106113677910169) (lf 106113677910169)) (node (lf 1062946280693907620) (lf 15638257865) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 95118293049477) (lf 140200686117047) (lf 3244303) (lf 95118293049477)) (node (lf 155033153011739) (lf 15101206729) (lf 1523770) (lf 155033153011739)) (node (lf 11476983971) (lf 123710025162911) (lf 11476983971) (lf 11476983971)) (node (lf 1450033) (lf 16980484301) (lf 1450033) (lf 1450033))) (node (node (lf 11879587985) (lf 4362469408) (lf 3318163) (lf 11879587985)) (node (lf 720662262378037388) (lf 999917878962077846) (lf 1753174) (lf 720662262378037388)) (node (lf 12282355879) (lf 123709622460577) (lf 12282355879) (lf 12282355879)) (node (lf 1581233) (lf 1153052362330144976) (lf 1581233) (lf 1581233))) (node (node (lf 86321931657349) (lf 127008023060679) (lf 138548666662936) (lf 86321931657349)) (node (lf 10671579287) (lf 977398781112287384) (lf 138552693194836) (lf 10671579287)) (node (lf 1044936279761125512) (lf 6980165670) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 30239925518358) (lf 2072701) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 145137145610249) (lf 35738356211759) (lf 141304359002305) (lf 145137145610249)) (node (lf 17593863946248) (lf 14832738501) (lf 138550008840236) (lf 17593863946248)) (node (lf 106113677893785) (lf 139103053717661) (lf 106113677893785) (lf 106113677893785)) (node (lf 3288719399) (lf 16040960235) (lf 3288719399) (lf 3288719399))) (node (node (lf 148437157003280) (lf 105015911309471) (lf 3277079) (lf 148437157003280)) (node (lf 102814874558611) (lf 1744981) (lf 125356808634426) (lf 102814874558611)) (node (lf 11611185315) (lf 1144036915530088606) (lf 11611185315) (lf 11611185315)) (node (lf 106114751783085) (lf 69826438291503) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10134659219) (lf 869299194036617376) (lf 3252619) (lf 10134659219)) (node (lf 990879889489035404) (lf 123709622509781) (lf 2064508) (lf 990879889489035404)) (node (lf 11879637157) (lf 9445746397715736690848) (lf 11879637157) (lf 11879637157)) (node (lf 483379) (lf 1153052362061512880) (lf 483379) (lf 483379))) (node (node (lf 1237015) (lf 6979977289) (lf 102265050841116) (lf 1237015)) (node (lf 14966841503) (lf 122060556427418) (lf 138553498501216) (lf 14966841503)) (node (lf 102816082665643) (lf 130857454854342) (lf 102816082665643) (lf 102816082665643)) (node (lf 104465954168982) (lf 8389492828) (lf 104465954168982) (lf 104465954168982))))))
set_option maxRecDepth 65536 in
private def p2475566 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a284c08105a1 0x56c0bc450b826a 0xf2c20a450d872a 0x49408a80468a1f) (w 0x10cc230844c822b 0xf62226c03f037a 0xfc41fd4511839a 0x7a60ee81e88a27)) (q (w 0x79228ac1dd03cd 0x42412a451783be 0x764019819c8a33 0x147608582548a37) (w 0x6740cd8135031d 0x14860ef81e68a3f 0x572291c1d104c9 0x4f40f24525826e))) (q (q (w 0x14a618083fe8a4f 0x2ec10a452b874e 0x3dc03180968a5b 0x111e22c84468a5f) (w 0xdaa298c1d707bd 0xadc14645338712 0x14de18282c68a6b 0x14e617780730161)) (q (w 0x14ee0e681d7092d 0x10f621e84650881 0x5e2220c1c3008d 0x7ea29ec1c302ae) (w 0x3cc023453f8466 0x55c29f45418352 0x8be11780468a7f 0x10522a1c1dd03e5)))) (q (q (q (w 0x14ec0bd4545846e 0x15260a982008a8f 0x9820a8c15102e9 0xff22a5c26901e6) (w 0x54c003454d87e2 0xfbc1d483fa8a9f 0x154e13b82da8aa3 0x11a2aac15b02ed)) (q (w 0x7140bc4557835e 0x156e0ab80468ab3 0x5ea2aec22b03fd 0x11a2afc1790266) (w 0xd822b0c2390476 0x7ea2b1c2b705e2 0x7fa2b2c157047a 0x3cc2ab45678482))) (q (q (w 0x10322abc2150432 0x8b411745698652 0x15ae0c18218845f 0x15b61218245008d) (w 0x5e22b7c23d0425 0x5fc2b745718366 0x2ec11f82148adf 0xff22b7c56f008e)) (q (w 0xf8c206457387c6 0xa04025827e8aeb 0x3ec17e833c8097 0x15e60ef81ea8aef) (w 0x9e22bdc3ef07f5 0x11a2bec27d072e 0x99a0d5c0570356 0x76c220457f841a))))) (q (q (q (q (w 0x16060e280468883 0xb522c1c10104a9 0xeb41eb4585865e 0x162602b80468b0f) (w 0x7542bf458b81ea 0x8ac10a457f8252 0x163e03681ec8b1b 0x63a2c8c0910401)) (q (w 0x6720c7c1ad026e 0x54c0fe45938072 0x165e05181708b2b 0x7fa2ccc1d707c1) (w 0xb122cdc0910416 0x86c0fe459d80da 0x168604881fe8b3f 0xb6a2d1c06f0a6d))) (q (q (w 0x41412a45a58122 0x16a604a82008b4f 0x7f22d5c21b03fd 0x3ec06545ad82b6) (w 0x16be09e85328197 0xfa2d8c1df0a4d 0x6fc0234435886a 0x2040fa41bf839e)) (q (w 0x16d60ee81e48b67 0x1a2dbc27706fd 0x16ee03b85b980e2 0x16f602380f303fd) (w 0x16f62de81570401 0x7da2dfc06903cd 0xe7c1ef45c183ba 0x170e18383fc873f)))) (q (q (q (w 0x1bc16145c587e2 0x7260e482608b8f 0x10b229fc2070a7d 0xb40bc442d88be) (w 0x17260cf81f288bf 0x172e0ec802b02f1 0x17360ac83c90701 0x65609f81830329)) (q (w 0x173e03f832705b1 0xff22e8c57303cd 0xc0416045d387de 0x175e03781e68bab) (w 0x1722ecc20d04d1 0x75413445db804e 0x177e04880b28bbb 0x11a2f0c0670585))) (q (q (w 0x11a2f1c2470492 0xa1a2f2c2350466 0xb3a14fc29f0536 0x55c0fe45e780fe) (w 0x7f4046855a8bd3 0x51c1b8455b83fe 0x17b607e80648bd7 0x14522f7c01b0519)) (q (w 0x33419245f180de 0xc961dd83dc819b 0x17ce023803301ad 0x5d22fac2fb0429) (w 0x7c416845f78276 0x10e622c843883e3 0x93a2fcc1870425 0x17aa2fdc0430082)))))) (q (q (q (q (q (w 0x118422145eb876a 0xf82219c03f0866 0x81c12f44438732 0xa6c15283dc88c3) (w 0x17f604882d68537 0x66a2ffc3cb07b9 0x11a0cdc2a5054e 0x7540e182630226)) (q (w 0x1806104825e854b 0xb0a301c32705a9 0x181e03786058602 0x2d4153800f0079) (w 0x1112304c0270bb6 0x11a222c44f08b2 0x60c10941cb8396 0x74c0e08046889f))) (q (q (w 0x116605f82148383 0x7fa305c3090b8d 0x15c2a0460d812a 0x150618182c080af) (w 0x65a215c42b09b1 0x10e401f4185830a 0x183e04082ce8873 0x1732292c1ad0a49)) (q (w 0x81c29e45cd872a 0x18461c483688a7b 0x156a2e5c39d0b95 0x10dc01f455b8416) (w 0xfe21d803e886f 0xfd6232846307e9 0xfa217c457085d 0x114c218403f88ae)))) (q (q (q (w 0x10ee229844a8863 0x1a225c187052d 0x7740fa4453818e 0x86010805c88af) (w 0xa5a229c4530429 0x9c02344638bf2 0x2b40b380ae88cb 0x2b60a581f700fe)) (q (w 0x2a60ba80a902e5 0x21e05b843d010d 0xa5a05bc06d03cd 0xee420041f7876e) (w 0x15a61f98568887b 0x9a41318235037d 0xe001807c8bf3 0x1032309c3bd0701))) (q (q (w 0x129a30ac0e301ca 0x27230bc3e503c2 0xe415540e981d2 0x186e03382c48c33) (w 0x84230ec23703fd 0x104a108c1e1044e 0xc242e9461f878a 0x1886111840c8613)) (q (w 0xc960e982b50649 0x7d2311c2ad07b5 0x1602312c1dd0446 0x4dc0c6458183b2) (w 0xac41554627835a 0x88408182548557 0x18ae083809c8c53 0xde2316c1230bb9))))) (q (q (q (q (w 0x52c1bd43798296 0x18be07881fe86f7 0xf7a318c02b0511 0x18bc0d54633873a) (w 0x6ae11b826304c2 0x164a317c2e105a9 0xf0c1c04593839a 0x16de1e185b68c6b)) (q (w 0x7f231bc06f0589 0x143231cc15b0416 0x234059463b8416 0x82c2aa463d8416) (w 0x18fe18084008aab 0xea40f283e307f5 0x1a42e84641827a 0xb8c16d45d1860e))) (q (q (w 0x22429c46438122 0x80e04682028c8b 0x7540e185e5008e 0x802324c20d0c8f) (w 0x774293464b82b6 0x193e09e83688c9b 0xebc0c246518752 0x6bc0d981388ca7)) (q (w 0x3be07785888273 0x16260a48141000d 0x72a2e1c3ef0b85 0x1a423941cb8352) (w 0x3413a465580de 0x2bc00480b2801b 0x26607b80988013 0x5ea07bc02b02f5)))) (q (q (q (w 0x8e42874657805a 0x196e11582608cb3 0x6321a3c2ad068d 0xa8413a465d835e) (w 0x19860a4817a8cbf 0x89611283bf0815 0x5ea031c0630131 0xfbc2044099828a)) (q (w 0x102607f82dc877f 0x198e10080fd03f9 0x11da332c3290599 0xe2c1bb46678aa2) (w 0xabc086834c8cd3 0x19ae04a82dc855f 0x7f2152c2a504c1 0x14f2336c157047a))) (q (q (w 0x5ca017c043005e 0x55c0e1802f0016 0xe441c1400b8a7a 0xa9431685e4805f) (w 0xb7414282d8854b 0x18b611581fc850b 0x862017c15b005d 0x414a84530cba)) (q (w 0xda2002c0c7000a 0x61c10c40c78716 0xe2e1c5836a88a7 0x93232ec2f9067d) (w 0x50c0c2466f835e 0x616214843c8287 0x19622dbc3930b6d 0xec40a146598846))))))) (q (q (q (q (q (q (w 0xec60ef85be8287 0x2a2c9c3bb0b25 0x81c152400b840e 0xc0e18185d2854b) (w 0xe92338c0c305fd 0x19ce0c383af0786 0x19d61dd83af052d 0x19ba309c14b0c25)) (q (w 0x43a337c21901fe 0xeac14b44338866 0x30c10a46778766 0x19ee0b683d88cf3) (w 0x84a33ec1d704d1 0x76c2b041898312 0x62233fc26904c6 0xfc22d4189845a))) (q (q (w 0x8b601b819c807f 0x99222dc3ad0801 0x75c12f468183ae 0x1a1609e81ec8d07) (w 0x1a1e1ef829d07b1 0x7ca344c0c30ad5 0x64c1d2468b844e 0x15bc1268139036a)) (q (w 0x8bc2b6821901f2 0x1a2401c8033052e 0x7742d941398306 0x3e40e581948307) (w 0x4e622781390ad6 0x11d20c9c5cf0819 0xa5a0cac4f300da 0x15ae19081cb8626)))) (q (q (q (w 0x18422e7c1e10d15 0x88c0f94689827a 0x51411641f383ba 0x1a2e18d8400845b) (w 0x37a346c0890401 0xb3a347c03700ee 0xdc06e46918652 0x157603f855c8d27)) (q (w 0x16e02a805b02f1 0xf5a0d5c1ab0a89 0x7da1ebc3b70562 0x1440984545875a) (w 0x4c606c80dd01e2 0xe020d5c41f0355 0x5c21c2c3850afa 0x240588057002a))) (q (q (w 0x82c32540098046 0xa60148046883f 0x14322bec5e30ab5 0x474023464b8b02) (w 0x1a5e10d82548d2b 0x11a288c3950a21 0xf8234cc129022e 0x56c32441db83b6)) (q (w 0x82c0ad81fa8c93 0xa04025801e8d37 0x19aa216c42d003f 0x25604a80650aee) (w 0x1a76052811d0b79 0x1a7e0ad83950705 0x1a862d18303091d 0x94a351c66509ad))))) (q (q (q (q (w 0xe5c0bc81b70b3e 0x1a96105815b005a 0x80433180a70c95 0x802053c15b0416) (w 0x167c12a45e78bce 0x179a353c1090b3f 0x2fc2f945e782b6 0x121c2e184f68be7)) (q (w 0x1aae1a182548d53 0x2ac0138409008d 0x7fc100869d0366 0x8020d9c0910416) (w 0x1232204c0770a9e 0x160c055448d8b46 0x9ec04a80070046 0x8040a9821b014e))) (q (q (w 0xafc179809103fe 0x1a8a04ac61b0416 0x6ca04ac09505d2 0x44434a454f80ee) (w 0xc0c27e45838156 0x15242dd81b28c37 0x47405541b38416 0x86c2cd45bb804e)) (q (w 0xb8c243810904aa 0x1a7617784d48d2b 0x9ec35181b30d29 0x1a8a0d9c095014e) (w 0x25434e81b30122 0x16ec2a785b8812b 0x166c11f80470a92 0x12020d9c20b0aca)))) (q (q (q (w 0xfcc25a81b30b46 0x29c174827b081a 0x8c03b85828367 0x82c2d581b2881b) (w 0x153e16684ca8367 0x153c17181b30991 0xb3c26541b3812a 0x2540d9807f0122)) (q (w 0xba413d82dc8367 0xc9c19484cb0122 0x25605380950366 0x10ca053c5cb008d) (w 0x954129804d0372 0x25604a84d88367 0x1382167c07f05a1 0x14c2de4095812a))) (q (q (w 0x14e04880b1015e 0xa32246c48d09e9 0x1024029454f8572 0xdaa204c20b0122) (w 0xe241bb4565827a 0x1a5a246c48d0b07 0x153a2d5c1ff0202 0x1c4204454f873a)) (q (w 0x136a204c20b00a6 0x102435145b987ce 0x168c24545cb812a 0x52c246448b89e6) (w 0x122c35180910402 0xf9c1f4820b0b96 0x152400480068403 0x82c04885a90d36)))))) (q (q (q (q (q (w 0x9c325448b82b6 0x198c0fe81b5008e 0x82c245815b070a 0x179a100c0950402) (w 0x1222194c3290416 0xca40ad820b0d4e 0xe442c48554891b 0x15562c184ce8723)) (q (w 0x14e629c807b000d 0x1aa22c1c6650995 0x9ec01685390d42 0x14c2d284090a92) (w 0x14e610580950122 0x16f22c4c61b09dd 0x1e410580af0b76 0x80429c86a28b97))) (q (q (w 0xca619485888a73 0xd0c1df83bd0709 0x56c27e85d30b3e 0x82c2e5807f0d22) (w 0x14e4245848d0652 0x160a194c201012a 0x120204ac0950812 0xca426880950b86)) (q (w 0x140a04ac4d90402 0x25427042018716 0x88c10e84a2812b 0x936079824c8653) (w 0xa5a1a1c0770d25 0x72a1c2c0bf08a6 0x93406b80d90072 0x116410c818702fe)))) (q (q (q (w 0xb5a06bc071017e 0x1aac310408f811e 0x61e1f782230ba6 0x137c126c3ef07c9) (w 0x64e0c9845685af 0x136a1c5c095094d 0x9fa1dfc5b5027a 0xb041c78255068a)) (q (w 0xf9c269822309b6 0x131435182e90716 0x13c1a6427f89aa 0x12543378214809f) (w 0x4e406b8006868b 0xc0424184b70686 0xfcc2bb83450582 0xf9c0c982d9077e))) (q (q (w 0x88c2d1827f012a 0x1a8c1c5862500fe 0x64e1c4837481af 0x35e26a80d70989) (w 0x9fe06b830309bd 0x12ac264818709ed 0x35e04a80d704fe 0x35a0c3c38f0c9d)) (q (w 0x77416b40d787d2 0x25406b84a704ff 0x84c061844a81af 0x1bc2194343842a) (w 0x79c0cf804d01c2 0x115c0f9825304aa 0x13c426682230136 0x25406b84af03ba))))) (q (q (q (q (w 0x185421941f387d2 0x95402681a3068b 0x10260ee83e48717 0x254257845387de) (w 0x138406b81f309fe 0x35e2ce846e812b 0x122e04a81f389aa 0x147a246c51b0add)) (q (w 0x66c153829b0362 0xa6e1da83e08337 0x122a24ac01304e5 0x12be2018251057e) (w 0x4c605f813100c9 0x13362e786130815 0xdd2278c39d0a69 0xcac0424405880a))) (q (q (w 0x2160f782cd05a2 0x53a195c4050599 0x19a4112843f088e 0x2d2042c1ef010a) (w 0x9f42784225804e 0x160407b8046880b 0x2e403240f7873a 0x45406d40938126)) (q (w 0x10ca05cc21702fe 0x18e426e40e581ca 0x11ea10bc46f022b 0xc6c18c830d08c6) (w 0x113c3478006887f 0xac2a7444788b2 0xdb61c7836c889f 0x954129804d01c9)))) (q (q (q (w 0x18541f181f481cb 0xfcc30b40e181c2 0x11da278c4b708c7 0x117227fc4fd0122) (w 0xc441c2443b8876 0x212098c131063a 0xee434540858656 0xb3420383748657)) (q (w 0x101c1bd81fa8a37 0x86c16882cd00fe 0x166c2d6840486f7 0x1016178820b005a) (w 0x1862203c017000d 0xf8229ac2b30776 0xe8410c45398776 0xe3c31c84e88743))) (q (q (w 0xe3c25484e98712 0x88c10d86670aca 0x15be2cd84d68a9f 0xb141f281e306d5) (w 0x15de10d84e907de 0x13f4042c0850a09 0x13ac105859b0b5a 0x11bc10d84e90aee)) (q (w 0x13bc28d84f48aef 0x13a4105859b0b5a 0x13d610d857708e6 0xc2423e8121088d) (w 0xca425984478926 0x153c27a846b0956 0x13d626d82230436 0x9bc00380bf0171)))))))) (q (q (q (q (q (q (q (w 0xd0c09c80390a6a 0x1544234830908ce 0x11dc10e846d0436 0x86c20240b988e6) (w 0x12cc2a88446817f 0x88c10d80bf0652 0x2fc20284aa817f 0x13d405c82230436)) (q (w 0x11d420284b08173 0x88c10d84f50172 0x25425784728173 0x2e205fc40304a2) (w 0x13da128c0bf0baa 0x2e418082510ba6 0xc6c22d40b9817e 0x1a2c33c83b7052e))) (q (q (w 0xb12137c42704a3 0x9bc23383438caa 0x87410d80bf08da 0x19e423d426f8172) (w 0x116c20083b903ee 0x109c1b5813d087e 0x86c31b84e9017e 0x86c05c826f080a)) (q (w 0xdec280443f817e 0x82c2cd85ad09f6 0x9be137843f0436 0x4f421fc38f06d5) (w 0x87413784b6888f 0x18dc128847c843b 0x2fc10e8329084e 0x135405c82230436)))) (q (q (q (w 0x6f4222810e8173 0x68c0268615021f 0x6f6205825304aa 0x13aa10ec3ef0aa2) (w 0x10142d684fd010a 0x127a042c20b0b36 0xaec2ed80330aca 0x21411e823f008e)) (q (w 0x1a9427540858242 0x2141c4838f0a0a 0x8742478253036e 0x11bc05c80bf0682) (w 0xe2c20540858c6e 0x94c10e84c107e6 0x2e405f8341010a 0x1852042c4db0c6e))) (q (q (w 0x6cc12a81e507c6 0xc6c21e8469027a 0x11d4213834308ce 0x21405c80bf0682) (w 0xef42a283dc843b 0xd7c1868327081e 0x9540db81010ac6 0xadc178842704a6)) (q (w 0x1214195849a847b 0x4f424c423f884e 0xcac241425186d6 0x9461c7842704a2) (w 0x6e40f280e50ae9 0x3961298341027a 0x944072823d047d 0x21405c80bf0c6e))))) (q (q (q (q (w 0x21625384db043a 0x102c30a81a3021d 0x17c404240e5809a 0x95407081b2821f) (w 0x21405c80bf0682 0x172421941a3821e 0x13407280e107c6 0xd040d1825304aa)) (q (w 0x43c04280b9017e 0x2161f3804d89aa 0x166c10b837b09ad 0x88c10d84a70416) (w 0x6e41a240b988de 0xc2412982550376 0x2e405f834107de 0xc240de40e189be))) (q (q (w 0x2e405f834107de 0x124a05cc4df01c2 0x21405c40bf8272 0x38615184948173) (w 0x183a072c09b03e5 0xe8c313410f864e 0x38e07180e88347 0x3a615a81d30a71)) (q (w 0x10f20d9c5150965 0x181420041bd883a 0x85e17f829683a7 0x128a10ec0f30495) (w 0x9ea111c1dd03be 0x143a11ec2dd050a 0x12da11fc0470ada 0x14b4023424b8482)))) (q (q (q (w 0x37402880d884a3 0xea409e80c681bb 0x5ce0a08172818f 0x94a137c0690a29) (w 0xf020dcc21f0372 0xfac26d403f807e 0xad61c68376850b 0xca609586990129)) (q (w 0xff41f885090451 0x1154196843908a2 0x42c1a480ed0872 0x8a61cc829a81db) (w 0xf7a03ac0750261 0x3ec10a41318572 0x3ee2b6823f082e 0x8fe09d813d0a8d))) (q (q (w 0xa5a14dc32705a5 0x4a411742d384d6 0xb6a195c26904c2 0xfcc1f2408b8116) (w 0xa8c13a42db83be 0xbf406542758026 0x161419d80948197 0xe5c0bb42a385aa)) (q (w 0x8d42204177805a 0x982196c26904c6 0x10c422e4343838e 0x5ce0a98172868b) (w 0x15f21a4c0230cc1 0x7aa1bdc4230afe 0x834195438b80ce 0x9461178250872f)))))) (q (q (q (q (q (w 0x9a413181cf045d 0xe8e17485de839f 0x29634c80a50a7d 0x32a1f7c6070801) (w 0x1674042406180c2 0x2e62ce80b8810b 0x1372065c1d70885 0xdcc13d43fd8a1a)) (q (w 0xf361b983cc84f7 0x137213ec37304f9 0xdfc26e43c7878e 0xe0e1c184dc86ff) (w 0x5721c0c38109b9 0xdcc292415d86e6 0xe4e1c984dc880b 0x13721cac39509b9))) (q (q (w 0xf0c26e415b82b6 0xf261e484dc8787 0x137213bc27709b9 0xdf426e415582aa) (w 0x5660ac84dc86fb 0x1372205c55309b9 0x18d426e440f8b9a 0x10ce2db84dc8863)) (q (w 0x137221cc67309b9 0x144426e441f883e 0x111632484dc8887 0x13721c8c39109b9) (w 0xbc26e44518d3e 0x11562d684dc805f 0x137222ec63b09b9 0xdcc11e4467899a)))) (q (q (q (w 0x5de0bb84dc847b 0xdce1e582390831 0x11a61ce82b90c61 0x11f2236c0690c55) (w 0xffa05fc4a3017e 0x7542ed4475860e 0xcac08b81be83ab 0x234023432b839e)) (q (w 0x974101844088f7 0x824196425d841a 0xdee11b837a8413 0x179223ec5e504cd) (w 0x1a6222ac455004e 0x75c10482610466 0x8bc10a4209841a 0x3f407882648467))) (q (q (w 0x1a6405940f1812e 0xeb41e183d881fb 0x12161ca842903ae 0x3ba247c3c30749) (w 0x8ac2c682630386 0x104a077c2070cb6 0xb8c02941c3878e 0x22e13b808a84c7)) (q (w 0x117a08bc1170881 0x1964023445f841a 0x69e0d383c08927 0x89224ac3a90d11) (w 0x5540bb42258252 0x63e0c7819882ef 0x159a24fc39d0cad 0x155c06c44af8112))))) (q (q (q (q (w 0x11541fe40dd81ba 0x55c2cb853e88ab 0x170c23c44cd8d32 0x25426c84830ba2) (w 0x8b6116800689bb 0x1d624c813900ea 0xe9c03a86410509 0x138416d857b096e)) (q (w 0x42c12b81b709ba 0x122c26c8095098a 0x122a03ac09508de 0x1d603a84df07d2) (w 0x119a04ac3e909bd 0xebc1164285844e 0xa4c24c8139070a 0x117a09cc483052a))) (q (q (w 0x9dc1c1422d83ae 0x10a40eb8396870b 0x10742138074872f 0x10761e1858680eb) (w 0x1362175c2eb09b1 0x109426c4127824e 0x109e21384d8884b 0x1362176c2ed09b1)) (q (w 0xc6c26c434f869e 0x49609284d88637 0x1362090c12109b1 0x108426c4317862e) (w 0xc6618c84d88843 0x136218ac31509b1 0xcd426c42b38566 0xcc619884d8866b)))) (q (q (q (w 0x1362199c33309b1 0xcdc26c43398672 0xade15b84d8866f 0x13621aac35509b1) (w 0xaec26c435186a2 0xd5e1ab84d88577 0x13621a9c35309b1 0xb9426c42f185e2)) (q (w 0xb9e17384d885cb 0x136216fc2df09b1 0xc2c26c412d825a 0xc3618684d88617) (w 0x1362187c30f09b1 0x46c26c432f865e 0x46608c84d88237 0x1362097c12f09b1))) (q (q (w 0xd8426c412b8256 0xd661ac84d886c3 0x13621adc35b09b1 0xd7c26c435d86ba) (w 0xcf61a0833c86bf 0xc8a15ec3410579 0xd0417a43238682 0xbce1a082f285eb)) (q (w 0x17aa03ac42900e9 0x10c19443418732 0xc4618886708653 0xcb21b9c42306e5) (w 0x4a40ea432d840e 0x22e174808a83ab 0x8b2112c20d0449 0x83422a422d873a))))))) (q (q (q (q (q (q (w 0x117e10684cc88ab 0x119e178812d06c1 0x11c22083c907bd 0xd8407a812f0917) (w 0xa6414b44cd86b2 0xe12145c28d0516 0xafc042415582aa 0xa6615b83e0810b)) (q (w 0xd621c2c3190801 0x18ba26cc35b00b2 0xaec2b044dd84ee 0xacc18a835889d3) (w 0x141d08296862b 0x33c00782a900fa 0x33e214838480fb 0x122a154c2b306c1))) (q (q (w 0xe16215812f0236 0xa5a19ec2fd0679 0x122e18683a18632 0x8ba06ec0c301b9) (w 0x73e0e78261025e 0xa6227ac02b02e9 0xaec1ee4299873a 0xaec1ab847c8a03)) (q (w 0x141615d835e88fb 0x942286c2b70519 0x62622d83230312 0x11a128c39d07b1) (w 0xf72191c11b025e 0xb941ac450f8382 0x1794097832c8a23 0x14962f282608a37)))) (q (q (q (w 0x46e08d833706bd 0x84a19bc3310385 0x234055452d845e 0x14e61c683748a6b) (w 0xe4620f80890721 0x1c42dd8093008d 0x4ec24f40938112 0x5660ac85588a8f)) (q (w 0x153e1ce82b7051d 0x12c07581a5007d 0xb34168866906ea 0x3ae215847c807f) (w 0x72a23ec5d508b5 0x128409d843d0b26 0x2a20e5c5b10a2e 0x4f41b483870a16))) (q (q (w 0x2a41f385028153 0x1dc07f86270b02 0x30c06e86710432 0xedc14b80050cf2) (w 0x167423c8401074e 0x10f425083e909f2 0x140a054c0750ad6 0x2a426183e70396)) (q (w 0x72e22d80a980ea 0x72c18f847d09f1 0x992054c0750152 0xacc13941cb845e) (w 0x81c0ad862c86d3 0x11f6215851a887b 0x75c23e842b04c1 0x4b4133447d840e))))) (q (q (q (q (w 0x3c06d450b8856 0x834341451b81b2 0x155e21586808aa7 0xcfa113c2270b65) (w 0xa44159835d01fe 0xbac15b83608ab3 0x158e15d822e85d7 0xd741ad82b705ed)) (q (w 0x67e0cf844c8acb 0x90c122811d0be5 0x116603884590ada 0x178c2b681b50439) (w 0x11a10ec413082e 0x115208cc12b0232 0x1cc0034445888a 0x2ac2ed800f07da))) (q (q (w 0x54c0fc839907aa 0x1794013817102f6 0x82c0eb85530852 0x179412f400f814a) (w 0x5c41eac027014b 0x5c6105825d08be 0x82c112847b015d 0x59405240af8d32)) (q (w 0x82c00780b3004e 0x3e0b881570d32 0x1a64052c1f904bd 0x3c105808d0882) (w 0x117a007c17102ae 0x3e007832d022e 0x45e01682f10165 0xf601e82a70ab1)))) (q (q (q (w 0x58401385e503f5 0x2aa0b2c00f0416 0x5c6105853f0d32 0x1a07ec53f01f9) (w 0xfa4275425d802a 0x139c0a2849b0aa2 0x1156007837b09da 0x89222fc56905d9)) (q (w 0x86c2f2845f0716 0x1a3422a80070b2a 0x82c31684b903be 0x139400781630276) (w 0xdec276827b0c86 0x1cc0b84225888a 0x504112438b8112 0x5241124455801e))) (q (q (w 0x138c1c58455000e 0xbb405a4225801e 0xfa427f4455825a 0x199427d849d0aa2) (w 0x51413d86430136 0x117e222800f0292 0x82421480c70a0d 0x117c063c5030942)) (q (w 0x3c0a4837b028a 0x540b88455088a 0x826112800f0416 0x179415d860906c1) (w 0x82c09f850b0856 0x117e096800f02d6 0x142c21585050bc9 0x117c003447b825a)))))) (q (q (q (q (q (w 0x1994176845500f2 0x190c26b838b0416 0x1156104844504f6 0x4fc0a0837b018d) (w 0x11540038445001e 0x31e112838b0412 0x13bc27c866508f9 0x82c04485a90c3a)) (q (w 0xaec01e81d48413 0x142c21585e5054a 0xdec27c8665025a 0x1c09f859109de) (w 0x3c0b1816b0416 0x179407585da807b 0x1994096850b016a 0xdec04884f909de))) (q (q (w 0xf400a801102e2 0x5ac10580c70412 0x3f201ec00f02c6 0xe7401e40c78416) (w 0x3ae1c58006807b 0x157a07ec2350405 0x3c10581330c8e 0x110405281788267)) (q (w 0x3ac00a8171011a 0x14f434c800f0416 0x11a417940a58266 0x840fc857f06aa) (w 0x1104023827d02f2 0x5c4057808d0122 0x82c00b80150022 0x14f434c800f088a)))) (q (q (q (w 0x1802008c03d014a 0x86007801782be 0x4ec11585790975 0x840fd408d801e) (w 0x2240b88067011a 0x4cc0528011000e 0x82c01e853d0d32 0x55c34c80168023)) (q (w 0x15e42604017801e 0xf611b84e08043 0xc0c007813b0041 0x10a4115803d08fa) (w 0x5c40338017065a 0x5e0ab86990022 0x7e40ab869904bd 0x82c007815f002e))) (q (q (w 0x8b4179847c802f 0x8600b8011057e 0xbe42f282bb06c1 0x11ec285842b067e) (w 0x3f4220812d06f6 0x23601080170416 0x802052c69109d9 0x13ea052c0a50cca)) (q (w 0xe1c09d82d106d6 0x82c07e844102f2 0x84063807f002e 0x1222057c00f0282) (w 0x8b41bd80a50b46 0x5c222800f0276 0x4404680c700fe 0x8410580b5023e))))) (q (q (q (q (w 0x440a480068023 0x840638089001e 0x224057825d015e 0x16440078021018e) (w 0xf52008c20b002e 0x5a410581650146 0x1602007c00f0022 0x82c0a981730cc6)) (q (w 0x5e01180988023 0x12da010c5ab0155 0x82046c0670a42 0x12bc04680890416) (w 0x8627080270416 0x86010857d09c1 0x2360558023000d 0xa4c1508035031d))) (q (q (w 0xcf42b380c8806b 0x19433580f905fa 0x14c17380910126 0xd413840658416) (w 0x4ec09e8019092e 0x12d40ef84cf03d6 0x641cc83488033 0x15c19480510ace)) (q (w 0x2ac2c885a10b7a 0xb8c264806f05d2 0x24410580230162 0x2442068481001e) (w 0x16f200cc00f0416 0x8c05580190086 0x19200cc0910416 0x55c0ad82e904f6)))) (q (q (q (w 0x1c2d4860d00a6 0x82c04885490032 0x16942d182e68033 0x82c2d4815b04f6) (w 0x1cc26480710902 0xd600784d70032 0xe6c0bd836f051d 0x16f402b80590aaa)) (q (w 0xd401683a305d2 0x16a4306814b02b6 0x135c00780910416 0x82c02b849e806b) (w 0xe8c00c80150b42 0x169200ac20b0046 0x166c004815b04f6 0x152401a8007002a))) (q (q (w 0x2626b820b0122 0x2417383050bc1 0x1dc240807b0992 0x2442a48035000e) (w 0x3c26b80190416 0x9c09580b28013 0x3fc13d85fc802b 0x16f402381170033)) (q (w 0x16440ab815b002a 0x135c048820b05ce 0x6402340158ade 0x9c2c8815702b6) (w 0x24410580b3005a 0x2200cc56f09ae 0x15bc080821b04aa 0x1a5c2b740198032))))))))) (q (q (q (q (q (q (q (q (w 0x55c2c840358012 0x11fa028c4d70416 0x12442b381e703be 0x2ac24380670172) (w 0x103401a81010212 0x24105802300a2 0x24400c82e3002a 0x82c2a4800709ae)) (q (w 0x79a00ac4d70122 0x86c00480210aea 0x19c04882dd064e 0x82c2d4815700ca) (w 0x2626b80150ade 0xba4004827b083d 0x2626b80910032 0x5601682f10a19))) (q (q (w 0xa409582cf0165 0xc341ae4019808e 0x73424f40218662 0x561ce80148053) (w 0x55201ac33306b9 0x6940a740518726 0xd72029c37506ee 0x15e21183730646)) (q (w 0xf7a02cc42b0531 0x10c00c4065872a 0x9d4147401985e2 0x1ce1e3841a80e3) (w 0x7d2026c59d0099 0x14ec128407b8442 0xbc409680b48127 0x28e1f982848133)))) (q (q (q (w 0xda2052c3e909a9 0x10bc22440af856e 0x10d2029c053003e 0x10d2063c103021a) (w 0x31c12b86290376 0x32616f82d4818f 0x1a12075c42901dd 0xec424840ef80d2)) (q (w 0x3c23c84c30152 0x2a607582070356 0xd0a07ec3b1096d 0x83433f86990472) (w 0x40e0d4841481ff 0x1262074c0e90931 0x17e424c410d83a2 0x4ce08c835e822f))) (q (q (w 0x57209fc1f10569 0x10c02a81498abe 0xf7c34382bd00b6 0x16e0a3849880ab) (w 0x4ca0a3c2b708cd 0xed424c4133856e 0x556192849882a7 0x14020aec3bd0325)) (q (w 0x6bc19c80470b02 0xf141d2861f082a 0x1954163415f875a 0x2cc02f80b482c7) (w 0x2ce0bf849880bf 0x12620b2c31301b9 0x51424c4169839a 0x5ae1dc8498828b))))) (q (q (q (q (w 0x12620b8c3bb0931 0x67424c4173875e 0x5fe0cb849882f7 0x126201cc0390931) (w 0x147c24c418f8332 0x62e0c8818a832f 0xea0c6c1910319 0xdc24c403b8322)) (q (w 0x6060c08498806f 0x1262018c0310931 0x70424c40338066 0x6160c284988333) (w 0x12620cec1bf0931 0x148c24c41a58896 0x6ae0c886268353 0x12620d7c5930931))) (q (q (w 0x194c24c41bb8392 0x160c88004837f 0x12620a1c1430931 0x123424c41c18cea) (w 0x68e0c881a28393 0x12620dec1bd0931 0x8a424c41cd8682 0x756221849883a3)) (q (w 0x1f20f5c4390931 0xcac24c407d8322 0x73e0e784988323 0x12620f8c4590931) (w 0x66c24c41f58a1e 0xa601484988337 0x11aa00bc0170931 0x5e20fcc4ab0b3a)))) (q (q (q (w 0x167427141498292 0x1c402e41fb88e2 0x11dc2ce84f680e3 0x1ee041807a8403) (w 0x103a041c1dd094d 0x74226420384f6 0x760d080a101c6 0xd841ae832f05ed)) (q (w 0x51e21581468413 0xa6200cc019008d 0x22c003422182d2 0xe74098405180a2) (w 0x89609384828117 0x62114c3170905 0x66178802d0c7a 0x120a0a8c14102a1))) (q (q (w 0xc1c164807980f2 0x19741af42358602 0x434134423786c2 0x486090848284a3) (w 0x131212ac06f0d09 0x9761b182bf009a 0x10cc13b82a30515 0x9c6174802d073a)) (q (w 0x138212ec25d09c1 0x40c2c54275866e 0xedc18c83dd0552 0x109c0af4285884e) (w 0x122c10e835c82bf 0xd72145c42702be 0x1674237812b0916 0xa2c213815f014a)))))) (q (q (q (q (q (w 0x11c07c82168517 0xd4c20b84130796 0x109c14582b30576 0xd3c20040f982be) (w 0xcc42a2842701f2 0x136410e40f981f2 0xcc4186821786b6 0x3e40af8427052e)) (q (w 0x85a145c3b7043b 0xf7210bc0f9084e 0x7ea081c3cb0206 0x11c13e844f0a72) (w 0xcd41de83c70232 0x85c142810301ea 0x87418c82b30552 0x109c07c828b07d2))) (q (q (w 0x40e0e385fe81f3 0x15c1b0833505ed 0x105c19c8492838f 0x3e415d8561084e) (w 0x840af83a083f7 0x109c07c81030646 0x110402c402183f6 0x8402b81c70672)) (q (w 0x109c0fd81030646 0x3fa010c0f907d2 0x8607c8021084e 0x122a081c06b0585) (w 0x13a420b41c782be 0x71c07c842700ae 0x15c19881f680af 0x1762010c15f0042)))) (q (q (q (w 0x33c14b4057825a 0x1b40e940cf83ee 0x109c18d845a80db 0x3e4081848281f3) (w 0x100402b846f0602 0x13540eb8427075a 0x13ca067c0cf07d2 0x97207cc4cf009a)) (q (w 0xfa407c84d50042 0x33c07cc02109c2 0xfa407240cf87ce 0x24417382d881cb) (w 0x33c19780e508de 0x33c18684008123 0x13426a4103884e 0x3e61f380f8809b))) (q (q (w 0xee06d851b0075 0x9a422083d30069 0x33c18684270802 0x3e4096820d01f2) (w 0x25c10182dc806b 0x3042f28565049e 0x99417e80c3017a 0x82415d83d30076)) (q (w 0xfa40c282910042 0x3e40938401006a 0x25e21380cf061a 0x99403e847d0bf5) (w 0x110401d80d901b6 0xadc1ae833305fa 0xa440938401012e 0xc3407c83e9030a))))) (q (q (q (q (w 0x8401a80cf084e 0x1f612a84b08077 0xf9c256864d09f5 0x3e4067830d030a) (w 0x404087835c812f 0x25c03e8081013a 0x120c034818507ce 0xc3401a846f0076)) (q (w 0x3e415b80cf084e 0x25e28a84aa80fb 0xec241806900fa 0x1f61f4803508de) (w 0x1f603e847d01f1 0xadc03e832f0a21 0x1f6067830d084e 0x9ec005852f05b9))) (q (q (w 0xc8c19782ff070a 0xc341f480350412 0x3e4213807d019e 0x27403f823c817b) (w 0x120c237839500d2 0x824080832f0076 0x33c18683e9006a 0x27605e842700fa)) (q (w 0xb641ab81cb01f9 0x40c1e980910a5e 0xcbc17f809d0576 0x33c213830d01f2) (w 0xec241803508de 0xec07e84828123 0x8da04ec03508de 0x109c02082bb025e)))) (q (q (q (w 0x24417b80f90042 0x861f4807d006a 0x28400d85f70b1d 0x81408083d1012e) (w 0x6ac2b283590882 0x14b417e8063018a 0x2741178401042a 0x1f404882f70042)) (q (w 0xa5401d848300d2 0xc3407c83e9030a 0xd423780cf084e 0xc7401c82aa8043) (w 0xe61898482806b 0x76a01ac26b0069 0x37c241403b8572 0x75c215805680c7))) (q (q (w 0x138421180fe80fb 0x25e19a84e08123 0x6bc14b83310621 0x120c25b81690272) (w 0x1a409d84e107e2 0x79c0f282d707ca 0x26c0f9864107ee 0xa5c01a84d2813b)) (q (w 0x14cc06e838f03d6 0x1a40f1848306d6 0xd60ef84b700ce 0x113205ec1c90905) (w 0x28407181a10092 0x2f408285a704ae 0xe9c01a81ed0276 0xfec25384b70602))))))) (q (q (q (q (q (q (w 0xf8c0ee81df0ae6 0x26c32081f3013a 0x27c15685ee806b 0x102c193807f0696) (w 0xb841c984dd04ee 0xa0c301834a8093 0xe741ed8175055a 0x4ec1de814b074e)) (q (w 0x14cc1ba837706ce 0x12617080490712 0xddc0d3843b029d 0xc9c039838906ea) (w 0x1a8c166850909c2 0x3b2039c21b09ae 0x78c16b83e507f2 0x74025836b06ce))) (q (q (w 0x1cc02484d3071e 0x95c0db81a10c82 0x135401a851d0216 0xf9200ec3f70b3a) (w 0x138201ac3f103be 0x39c04340498842 0x5a41ca801680e7 0x2762e88472810f)) (q (w 0x135204fc405031d 0x5140bd40a18a82 0xc602081990062 0x10620983c50ad5) (w 0x149c2dc40bd837a 0x168c2418075017a 0x2e427084df03be 0x1382060c32709aa)))) (q (q (q (w 0xfd40634085810a 0x100c2d18483017a 0xc9c1f28075010a 0x70c0a680bd83ba) (w 0x31e042832700ea 0x7c407d8031000d 0x12c409e816b017e 0x120c251807507ce)) (q (w 0x151402084008063 0xc40f6806702ca 0x1d424184a303f2 0x150c10f80bc8063) (w 0xc9c2d18031018e 0x28426a80850182 0x1d412584168063 0xc9c26a80850062))) (q (q (w 0x28426f80a10182 0x10605084de8063 0x167423782cd0011 0xc040de40a189aa) (w 0xc601880a0817b 0xc601885b5094d 0x135404280bd0581 0x4f42dc40858082)) (q (w 0xc60208031010a 0x742ce809509a9 0xcc4270401d89b6 0x13541f5801c810b) (w 0xb2c13c401d8b3a 0x1352017c009005e 0xeb424740a18172 0x2e007800a8173))))) (q (q (q (q (w 0x56205ec16903a1 0x75c02c40bf872a 0x461cc801080b3 0x4ca045c1d90115) (w 0xa4c0cd40c185e2 0x33e0c48020818f 0x138206ec42309c1 0x104427040df8482)) (q (w 0x39e1e384e081c7 0x1382076c3c509c1 0x8c427040f98796 0x3fe19d84e081f7) (w 0x1382081c24909c1 0x8e42704105848e 0x43e11d84e08217 0x1382093c24509c1))) (q (q (w 0x109427041338486 0x51619c84e08273 0x13820a6c41909c1 0x105c270414f882a) (w 0x57e20984e082b3 0x93a0b2c4030799 0x2ec24141898806 0x34606884828177)) (q (w 0x120a061c0c30905 0xc7c24141998642 0x47e08f84828337 0x120a08ec11d0905) (w 0x1dc24141238246 0xde01b848280ef 0x120a06ac0d50905 0xcc24140d381a6)))) (q (q (q (w 0x44e08984828067 0x120a088c1110905 0x49424141a7861e 0x36606c8482824b) (w 0xb4a06dc0db0905 0x3d40428581073e 0xadc175839d06b2 0xef40c980e6835f)) (q (w 0x6de07c814e8327 0x18ca0dec17303e9 0xe541bf41c38b02 0x4940d3835c838f) (w 0x45606f8114824b 0x9601280770169 0x36a03bc0df029d 0x4d427a40b58066))) (q (q (w 0x4c206dc1a3031a 0x66420041318726 0x151414b863f0b8e 0x166209ac4d50852) (w 0x121409a4199872a 0x83408f8268826b 0x69e01c84008347 0x10a40d383ef09a9)) (q (w 0xc06c41c9826a 0x8cc10c8123031a 0xe14a80c3000a 0xc0ca8521097d) (w 0x61c0eb840f0346 0x8421485a30072 0xc0c384f28007 0x134c0e483a702d6)))))) (q (q (q (q (q (w 0xe1f483e7026a 0xac4002c3b70331 0x1414b4039852e 0x161c98429083a) (w 0xf640d6818b0219 0xf0c1d680b9019e 0x1415c82b1052e 0xe2002c3930852)) (q (w 0xe4c00280c38862 0x161f480030852 0xc21483c30071 0xe6001839306fe) (w 0xdf405c83d7052d 0xe40618393026e 0x1400184290726 0xd34083846e800b))) (q (q (w 0xa1c006828c8073 0xc041568038801b 0x840d384010332 0x13c201cc0050852) (w 0x3c416e82fd0432 0x75c144865f0002 0xa540b581ab08a2 0xf3c00682f50706)) (q (w 0x14148837f0072 0xc1c9842907ce 0x3da006c3e90042 0x340b381610a96) (w 0xf241c1842903ae 0x36001839306fe 0x3434c84290cf9 0xc1c9837f0792)))) (q (q (q (w 0x12b2006c00d041a 0xe633284ef0be2 0xae41e9854b008d 0xf241be80a68173) (w 0xa0c05f80b8814f 0x3cc1c980a707be 0x10a40eb826904c2 0x622053c00d0006)) (q (w 0x9841e480f30bca 0x8cc0eb83d904d2 0x29c01d840105f6 0xc00283930852) (w 0x69c10380388077 0x1421483e90042 0xec001800d04ee 0x29e103803a8073))) (q (q (w 0x86402180db0115 0x84a021c1d70466 0xac06d807104b6 0x103c02382b90116) (w 0xf9c1c98043018a 0xbd40eb82950852 0x141f48021041a 0xec001800d04ee)) (q (w 0x12f2015c03902d6 0x8425386650146 0xc00682770726 0x71a001c02b014e) (w 0x57c00280ff04f2 0x110408580470262 0xc073814f021e 0xf40ac40058852))))) (q (q (q (q (w 0xadc2158530801b 0x42c023402b873a 0x5240138039821e 0x322013c1b502ca) (w 0x8426f403b812e 0x57a038c52b0087 0xe3c1b3408b812e 0x29e32684b28147)) (q (w 0x2e626f83e90099 0x774260843d0965 0x52c11640bf83be 0xba4058807f0b82) (w 0xb404c866509fa 0x12cc0f48067041a 0x60c2594099801e 0x1302058c21b0456))) (q (q (w 0x11dc1d8846d0aba 0x84a061c00f040e 0x3740a740b38166 0x22c13c40c581ce) (w 0x7423b40c986fe 0xb9c0a2808e819f 0x36601c80c4811f 0x36e096842b06bd)) (q (w 0x94a078c033008d 0x852079c543033e 0x4cc05940bb8176 0x2ee09380ba8167) (w 0x177207bc10503f9 0x48c0234107825e 0x48c0ce8524824f 0x36208bc1170226)))) (q (q (q (w 0x4d607383df0576 0x4de132835107b9 0x52e1ae807107b9 0x11c13285ed000d) (w 0x3540688033006e 0x5fc0bd818101a6 0xc201bc10d037e 0x43423040d187d2)) (q (w 0x444059804681ab 0x4e409a4111823a 0x30208ec1d7072a 0x6bc2a740c1828a) (w 0x4d6110802d00e2 0xc8a06fc0df03f9 0xcb401e82070bd2 0x53e1d38058828b))) (q (q (w 0x36606e813101b1 0x18a098c133036d 0x3c605d80b301e2 0x2ce05980bb008d) (w 0x30205dc1050299 0x3b40454045808a 0x2ee07c80ba8183 0x1c40e0808506b1)) (q (w 0x4ce07381d4820b 0x20410d829b0299 0x3da040c1dd0b66 0x1140e140f782ae) (w 0x57e15b80e702af 0x4cc26b803f09a5 0xfe1b383a70442 0x5c40b0c275052d)))))))) (q (q (q (q (q (q (q (w 0xfc1c4813302e6 0xadc0828298807f 0x62082c16905e2 0x6608c80090416) (w 0x141201fc049007d 0x9ec047412b8256 0x4ac07c80e7008e 0xb9c04b81050116)) (q (w 0x11bc26d803f0092 0x19201fc4d50b3a 0xadc0ab406581ce 0x1a241b680e709a6) (w 0x22e02483a9027a 0x1240af408f89b6 0x111c00c84ea820b 0x23c053820b01ee))) (q (q (w 0x840f9803f09b6 0x4fc02580f28033 0x7741c4807b09a6 0xfc07381c6807f) (w 0x4d201fc27909ae 0x9ec0b0404b85da 0x25c01d80c1062a 0xbb426d804b007e)) (q (w 0x193402484c50032 0x14c269403b89b6 0x5cc0b0403f8712 0xfc0998065053a) (w 0x124025804902d2 0x6601d801909b6 0x64c03b85b1096d 0x64024808b0966)))) (q (q (q (w 0x6623784db0076 0xee073815b0701 0x84262801d0031 0x52c04282968033) (w 0xe415d8155037a 0x43409c8265021e 0x19611282648097 0x12a03bc0f90055)) (q (w 0xe4097846b0c9a 0x12e106803d01c6 0xcc05a806100c5 0x18411483ec80c3) (w 0x18432684a680c3 0xf401c812f01f6 0x16fa030c4db0032 0x136c02580610446))) (q (q (w 0x41c00c803d01f6 0x12e00c80390272 0x83c18581e103f1 0xfc40bf817d052e) (w 0x83425b816d018e 0xf8408380710436 0x52c1ae80ed00e2 0xf407d81390576)) (q (w 0xe4097810f0882 0xd72030c04b0032 0x1841d482bb0a52 0x4e401c812f0096) (w 0x6a2025c4db0032 0x702030c0190272 0x3e40a68137010a 0x75c09c80610646))))) (q (q (q (q (w 0x47402584950032 0xa5a025c4db0032 0x25c06080e9024a 0x16cc02e84fd02de) (w 0x11dc09c80330576 0x86c02581dd041a 0x6412c825b0072 0x1862d884c080bb)) (q (w 0x3ec03080fd00b9 0x64106847709b6 0x4e4032405d8096 0x11dc02e826f03ae) (w 0x12c2598019041a 0x18e07e847680bb 0x6409c81070071 0x4b4031407b80ba))) (q (q (w 0x43403281cf04ce 0x17400c804b0272 0x12c259864d00f6 0x6409c814509b6) (w 0x44407840198042 0x9c4265404b80f2 0x18e2af840680bb 0xe7424f8645046a)) (q (w 0x188a032c2ef005a 0x2ca03dc34d074e 0x10da045c17b0066 0x18a4079821f085a) (w 0x12dc0298114811f 0xabc2a6808f094e 0x29e1fc8408811f 0x14c105801b07f9)))) (q (q (q (w 0x23c05384a70502 0x6e237836702d2 0x12c0ba80d30159 0xbbc016839d02f6) (w 0x1e40b484d3096e 0x15cc0f2813b0a9a 0xa2029c367074e 0x128c25c808f8416)) (q (w 0x79409d80530116 0xe9c0b4854d0ae6 0x82c032405386ce 0xfe420484d3094e) (w 0x14e1b3816900a6 0x684314804f0899 0xc1c08482570a32 0x134c04784a6809f))) (q (q (w 0x15cc0f2813b009e 0x11bc00d8053060e 0x12c25b401b8082 0x13e28983ff0602) (w 0x134a025c04b0945 0xc04025820b00ca 0x16d40f285170ae6 0xe3c0b4804f06ca)) (q (w 0x5a403d84748097 0x12c084830701ce 0x6c2378389070e 0x131400c84db0082) (w 0xe5401d401b89be 0x131400e801a8077 0x6c06884c48037 0x174263401b8032)))))) (q (q (q (q (q (w 0x136c32084d08097 0x37c260404f8036 0x12cc105815b0a2e 0x4f432085af0c9a) (w 0x11aa029c4db0036 0xe241b3405d803a 0xea4326805d0076 0x136c0278053019e)) (q (w 0x34400c401b8036 0xe9c036401b8036 0x15c40a4403b8c22 0x6e00d84c4809f) (w 0x14e214810b036d 0x9940ac80f5024d 0x17606e80fb0262 0x172032c5af09b5))) (q (q (w 0x48c01c407b83ae 0x6a045c26104d2 0x12aa047c065000a 0x36426940a7801e) (w 0x39c062810f0882 0x2fc0f240ad871e 0x6c09e80ad0ca2 0x19604784db00ca)) (q (w 0x19ea047c113024d 0x434045803701da 0x34c01c81a8806f 0x17401b81970066) (w 0x10a40b5818500a6 0xde00d8065021a 0x804029c10d0345 0x19400d803701ba)))) (q (q (q (w 0x6ec0948038806f 0x6c106842904a2 0xc140b1403980ca 0xa9c0d240ad8032) (w 0x3ec109817b0bea 0x6140f480fd0276 0x43405484ab02d6 0x6c05684730caa)) (q (w 0x137c01b803900ca 0x4340454037812a 0x83400d403981ba 0x6c01c808b88de) (w 0x171425b409580ca 0x6c03280dd0322 0x22c23780370032 0x3ec25b408b812a))) (q (q (w 0x25608680dd04ca 0xa5c07f80810979 0x96c0a684a700ba 0x3741ee8171037a) (w 0x44c02380f9021a 0xd2c15682070246 0x11c07c814d064e 0x404089812304b6)) (q (w 0x6c06e8035012a 0x6401b808b00ca 0x6e032801b0072 0x6c04585d10031) (w 0x2e42624019806e 0x149c26d401b8032 0x6e00d800f0106 0x136c21f809909d5))))) (q (q (q (q (w 0xec05240378032 0x2e4268846f00ea 0x12ea01cc01909b6 0x66c0f280eb03be) (w 0xe9c26f84290802 0xefc25380d70c22 0x136c00d813d0072 0xee23e84a68073)) (q (w 0x2e426880e508dd 0x10f403040478032 0xefc0238003094e 0xe400d801909b6) (w 0x11e23e84b28073 0x6401c855109b5 0x176336808e8073 0x136c00c85510035))) (q (q (w 0x11bc07784da8037 0x14da00dc01b0072 0x6c40b2403980d6 0x1d40ae809280c3) (w 0x6c26884c702d6 0x19626d8019009a 0x1ae27583970971 0x8fc1308075006d)) (q (w 0x1ac016839d009e 0x7bc00d853b09b6 0x1340328463041a 0x13aa01bc01903de) (w 0x1404384fd00a2 0x6c01b804b041a 0x7cc00c8665009a 0x13041f98210800b)))) (q (q (q (w 0x5f422b822f00e6 0x5fc03a821b0066 0x47c029825f02f6 0x199400d84c5041a) (w 0x6421f813b0b46 0x136a019c09b09b6 0xcc06b40378146 0x14ec0028037074e)) (q (w 0x1600d8019009a 0x5e41de838906f1 0xe74105809308ba 0x12940b58075005a) (w 0x136c00d84d1098e 0xb41ce804e8067 0x12a421480030376 0xcc106800f0966))) (q (q (w 0x1b2001c01b0032 0x1344237816b00ea 0x1d426f40338036 0xe42538207022e) (w 0x14ec001803308de 0x1400d8019009a 0x1d431f82c08007 0x3c253403989a2)) (q (w 0xde01b83a70072 0x45c03a859d08ed 0xdc01984a7040e 0x6c00280030b46) (w 0xe26a8019009a 0xe00183030031 0xec00c802104fd 0x11bc00e84c4800b))))))) (q (q (q (q (q (q (w 0x136a002c005003b 0x11440f7809b007e 0x1400482cb04f2 0x1914031854e8067) (w 0xcc1ce802d0052 0xbb400d81690416 0x114c2534005800a 0x1402180298032)) (q (w 0x35a019c4d5000b 0x6c215810d00ae 0x64002804d098a 0xafc00180058066) (w 0x8ac02e80d48007 0x66c0c24033840e 0xd601a84b6806f 0x137c00d80290066))) (q (q (w 0xc26a801b006e 0x1a8a00ec01d0037 0x774253820b04c6 0x2e400e8079049a) (w 0x6400d84d5098a 0x2e200dc003000a 0x1400c801b0b86 0x7741f482d6803b)) (q (w 0x64253800309aa 0xb6c07584b68007 0x1400c85d109be 0x7426280030036) (w 0x14007846e800b 0xe00e84c50006 0xe6c001400587d6 0x6e13680028033)))) (q (q (q (w 0xa00ec3e70005 0x54c00140298732 0xde1b880028067 0xa01cc3b30005) (w 0xeac001403b8282 0x10e0a18002807f 0xa025c6770005 0x2f4001404d839a)) (q (w 0x1461a48002809f 0xa029c3910005 0x16c00140118022 0x16e0a8800280af) (w 0xa02ec0cb0005 0xc0c26a4003805e 0x102017c00509be 0x18e00e8041800a))) (q (q (w 0x16200dc01b006d 0x2c4237403780c6 0x1334172857b09fa 0x155c2158071056e) (w 0xdc03e83a7072a 0x130201bc063044a 0x15ec27e846f044e 0xe9c03884cd05ca)) (q (w 0xe5421582b700b2 0xec0bb406583ba 0xb402f8025000e 0x96112820d05e2) (w 0x19425580b708d5 0x18c01280370446 0x2842624025800a 0x960028025006f))))) (q (q (q (q (w 0x77401dc0b708dd 0x41400284d503f2 0x662012c063004a 0xe9c21585570ac6) (w 0x18c26f82250af6 0x1401d84d480bf 0x18c03e805f0446 0x32201bc005006e)) (q (w 0xdc01dc0e70092 0x960318395004a 0x12ac03e86550a29 0x9403180050612) (w 0x13542f884a4806f 0x140508025006e 0x134405f85d6806f 0x284012803709ee))) (q (q (w 0x1426a4037800a 0x12aa032c5f100bf 0x19603280050c16 0x1401d81050401) (w 0x940318065072a 0x860318021006e 0x7ca012c09d09ed 0x168c0124037800a)) (q (w 0xc0168052804b 0x6a001c021006e 0x6e02b801902e2 0xd7414b857b0109) (w 0xe9c038803f0072 0x8602c82b70856 0x2140b281b50aad 0x1c4025803f06ba)))) (q (q (q (w 0xadc21580590056 0xae02082250006 0x9601580050049 0x29c2da81d70a8d) (w 0x14048820d0606 0x1bc0d94039804a 0x3c015800509ee 0x15ea012c0250072)) (q (w 0xa6201cc025029e 0xc8c010403b8882 0x8601c802500ee 0x10ac08d80710075) (w 0x941788147056e 0x36c17c80cc8073 0x51c15b8019053e 0x9f401282f10056))) (q (q (w 0x145402340198072 0xac012847700d2 0x1400180190042 0x740174019803a) (w 0x9603d80348043 0x84012800509ed 0x150405b8476804b 0x11ba012c083004a)) (q (w 0x9bc259402b8ba2 0x96012802b08ee 0x75c133800b011d 0x37400c82070052) (w 0x2e0128021007a 0x3402e8327068d 0x37418383ff074e 0x84012800b0186)))))) (q (q (q (q (w 0x15407680268017 0x83401481d704ce 0x3600180dd0032 0x3402a80f90d31) (w 0x64106802903ae 0x2c010800301ba 0x2e00e800b001e 0x2e005807d006d)) (q (w 0x26c01b400d898a 0x27c0ba400f803e 0xc02b80230026 0xb402d4013806e) (w 0xa4414a827302ca 0x660028003006e 0x9cc0c7829300c1 0x7e002800301c2))) (q (q (w 0x7c00d8043052d 0x13c1ed80490032 0x18c0098007015e 0xa402b8169009a) (w 0x1a009c0050066 0x5a41058011002e 0x4e00980370052 0x541ac809704f9)) (q (w 0xc02482b705e2 0xd141e04015806e 0xe341ba81b9001e 0xc05084d3094e) (w 0x1c414c4003800a 0x12402280150b02 0x140508003006e 0x4c00680310007)))) (q (q (q (w 0x40c2ad400f800a 0x1c028858103b2 0xa410580110606 0x2c01b84d1001e) (w 0x46429a400b80be 0x8c02881c50b02 0xa41058011000e 0x1e007800b006e)) (q (w 0xb4408c807f0119 0x4416683270176 0x28402480090416 0x1c00280370062) (w 0x17a003c01d001e 0x1c0338009858a 0x2e00280a0800f 0x1402680af009d))) (q (w 0x1c000800b0092 0xc002800d0062 0x6002800d0062 0x48408184650155) (w 0x19c03780f703fe 0x17c01b80090416 0xc400080890142 0x1401b8007001a))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2475566 : (runProg 5 (evenMask 217) (s2475566,get4 s2475566 0) p2475566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u120 := (R (R u33 Z4095 33) u56 56)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2475566 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1391 u89 89) u123 123),(R (R Z3208 u94 94) u125 125),(R u65 Z21 65)⟩,⟨Z503,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3965,Z503⟩,⟨Z758,Z2329,Z4153,Z758⟩,⟨Z1053,(R (R Z2642 u113 113) u123 123),Z1053,Z1053⟩⟩,⟨⟨(R u84 Z179 84),Z1559,(R u120 Z3298 120),(R u84 Z179 84)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1937 101),Z4016,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z797,Z2375,Z797,Z797⟩,⟨(R u7 Z1137 7),(R u101 Z2736 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1592,Z3443,(R u71 Z320 71)⟩,⟨Z632,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4063,Z632⟩,⟨(R u84 Z894 84),Z2435,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 Z1212 120),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1654 u94 94),Z3866,(R u65 Z418 65)⟩,⟨(R u7 Z710 7),Z2251,(R u33 Z4101 33),(R u7 Z710 7)⟩,⟨(R u84 Z999 84),Z2487,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z1248 57),(R u120 Z2911 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1426,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z63 65)⟩,⟨Z522,Z1867,Z3972,Z522⟩,⟨Z774,Z2348,Z774,Z774⟩,⟨Z1064,(R u60 Z2649 60),Z1064,Z1064⟩⟩,⟨⟨Z185,Z1579,(R u120 Z3305 120),Z185⟩,⟨Z586,(R u101 Z1941 101),Z4038,Z586⟩,⟨Z801,Z2388,Z801,Z801⟩,⟨(R u71 Z1163 71),Z2771,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1598,Z3505,(R u7 Z340 7)⟩,⟨(R Z649 u69 69),(R Z2165 u105 105),Z4070,(R Z649 u69 69)⟩,⟨(R u84 Z906 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u84 Z1219 84),(R u120 Z2839 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u26 Z452 26),(R Z1658 u94 94),Z3941,(R u26 Z452 26)⟩,⟨(R u7 Z722 7),Z2258,Z4109,(R u7 Z722 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u122 (R u121 Z2978 121) 122),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1473 u157 157),Z3257,(R u65 Z67 65)⟩,⟨Z529,(R u101 Z1891 101),Z3979,Z529⟩,⟨Z785,Z2362,Z785,Z785⟩,⟨Z1076,(R u84 Z2677 84),Z1076,Z1076⟩⟩,⟨⟨Z285,Z1583,Z3359,Z285⟩,⟨Z596,(R u120 Z2049 120),Z4044,Z596⟩,⟨Z809,Z2411,Z809,Z809⟩,⟨(R u71 Z1171 71),Z2786,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1606,Z3610,(R u71 Z362 71)⟩,⟨Z687,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z4077,Z687⟩,⟨(R u84 Z944 84),Z2470,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u120 Z1223 120),(R u120 Z2897 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z467,(R Z1759 u97 97),Z3948,Z467⟩,⟨(R u71 Z736 71),Z2267,Z4133,(R u71 Z736 71)⟩,⟨(R u84 Z1017 84),(R Z2590 u113 113),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1358,(R u57 Z3112 57),Z1358,Z1358⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z3262 u123 123),Z87⟩,⟨(R Z541 u67 67),(R u101 Z1932 101),(R u33 Z4003 33),(R Z541 u67 67)⟩,⟨Z791,Z2369,Z791,Z791⟩,⟨Z1125,(R u120 (R u84 Z2686 84) 120),Z1125,Z1125⟩⟩,⟨⟨Z293,Z1588,Z3386,Z293⟩,⟨Z626,(R u120 Z2056 120),Z4053,Z626⟩,⟨(R (R Z859 u89 89) u113 113),Z2418,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1184,(R u120 Z2794 120),Z1184,Z1184⟩⟩,⟨⟨(R u71 Z369 71),Z1637,Z3823,(R u71 Z369 71)⟩,⟨(R Z701 u94 94),(R (R Z2219 u105 105) u123 123),(R u33 Z4089 33),(R Z701 u94 94)⟩,⟨(R u84 Z950 84),Z2482,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2907 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z479,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3959,Z479⟩,⟨(R u71 Z745 71),(R u101 Z2304 101),Z4139,(R u71 Z745 71)⟩,⟨(R u84 Z1021 84),(R (R (R Z2619 u35 35) u59 59) u179 179),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1384,Z3166,Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1392 u123 123),Z3211,(R u65 Z22 65)⟩,⟨Z512,Z1851,(R u33 Z3966 33),Z512⟩,⟨Z768,Z2341,Z4157,Z768⟩,⟨Z1054,(R (R Z2644 u113 113) u123 123),Z1054,Z1054⟩⟩,⟨⟨(R u84 Z181 84),Z1560,(R u120 Z3299 120),(R u84 Z181 84)⟩,⟨Z577,(R u101 Z1938 101),Z4034,Z577⟩,⟨Z798,Z2377,Z798,Z798⟩,⟨(R u7 Z1139 7),(R u101 Z2742 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1594,Z3469,(R u71 Z321 71)⟩,⟨Z635,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4064,Z635⟩,⟨Z897,Z2439,Z897,Z897⟩,⟨(R u84 Z1213 84),(R u120 Z2833 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1655 u94 94),Z3867,(R u65 Z424 65)⟩,⟨(R u7 Z713 7),Z2253,Z4105,(R u7 Z713 7)⟩,⟨(R u84 Z1000 84),Z2541,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u26 Z1296 26),(R u57 Z2925 57),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1428 84),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z64 65)⟩,⟨Z523,Z1868,Z3974,Z523⟩,⟨Z777,Z2356,Z777,Z777⟩,⟨(R Z1070 u69 69),Z2650,(R Z1070 u69 69),(R Z1070 u69 69)⟩⟩,⟨⟨(R u84 Z186 84),Z1580,(R u120 Z3310 120),(R u84 Z186 84)⟩,⟨Z593,Z1957,Z4041,Z593⟩,⟨Z802,Z2401,Z802,Z802⟩,⟨(R u71 Z1165 71),(R u120 Z2780 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1600,Z3506,(R u7 Z341 7)⟩,⟨(R Z651 u69 69),Z2170,Z4071,(R Z651 u69 69)⟩,⟨Z917,(R (R (R Z2460 u44 44) u64 64) u176 176),Z917,Z917⟩,⟨(R u84 Z1220 84),(R u120 Z2841 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨Z453,Z1749,Z3943,Z453⟩,⟨(R u7 Z723 7),Z2260,Z4112,(R u7 Z723 7)⟩,⟨(R u84 Z1009 84),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u122 (R u121 Z2980 121) 122),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z3258 u123 123) u125 125),(R u65 Z68 65)⟩,⟨Z531,(R u101 Z1892 101),Z4000,Z531⟩,⟨Z787,Z2365,Z787,Z787⟩,⟨Z1121,(R u120 Z2679 120),Z1121,Z1121⟩⟩,⟨⟨Z287,Z1584,Z3382,Z287⟩,⟨Z597,(R u120 Z2051 120),Z4048,Z597⟩,⟨(R u65 Z840 65),Z2412,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R u120 Z2791 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3613,(R u71 Z365 71)⟩,⟨Z693,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R u33 Z4079 33),Z693⟩,⟨(R u84 Z945 84),Z2472,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z1224 120),(R u120 Z2901 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z470,(R Z1760 u97 97),Z3951,Z470⟩,⟨(R u71 Z739 71),(R Z2270 u124 124),Z4134,(R u71 Z739 71)⟩,⟨(R u84 Z1018 84),Z2594,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z3118 57),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z141,Z1553,(R (R Z3263 u123 123) u125 125),Z141⟩,⟨Z546,(R u101 Z1933 101),Z4005,Z546⟩,⟨Z794,Z2371,Z794,Z794⟩,⟨(R Z1126 u94 94),(R u84 Z2689 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨(R Z296 u69 69),Z1589,Z3388,(R Z296 u69 69)⟩,⟨Z628,(R u120 Z2057 120),Z4056,Z628⟩,⟨Z864,Z2420,Z864,Z864⟩,⟨Z1196,(R u120 Z2795 120),Z1196,Z1196⟩⟩,⟨⟨(R u71 Z370 71),Z1638,Z3824,(R u71 Z370 71)⟩,⟨(R Z702 u94 94),(R (R Z2220 u105 105) u123 123),(R u33 Z4091 33),(R Z702 u94 94)⟩,⟨(R u84 Z952 84),Z2484,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 Z1228 120),(R u120 Z2908 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z481,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3961,Z481⟩,⟨(R u71 Z746 71),(R u101 Z2311 101),Z4141,(R u71 Z746 71)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1388 u89 89),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1393 u89 89) u123 123),Z3225,(R u65 Z31 65)⟩,⟨(R (R Z514 u3 3) u9 9),Z1852,Z3968,(R (R Z514 u3 3) u9 9)⟩,⟨Z770,Z2342,Z4160,Z770⟩,⟨Z1056,(R (R Z2646 u113 113) u123 123),Z1056,Z1056⟩⟩,⟨⟨Z182,Z1562,Z3300,Z182⟩,⟨Z579,(R u101 Z1939 101),Z4035,Z579⟩,⟨Z799,Z2380,Z799,Z799⟩,⟨(R u7 Z1148 7),(R (R Z2748 u113 113) u125 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1595,Z3472,(R u71 Z330 71)⟩,⟨Z641,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u33 Z4065 33),Z641⟩,⟨(R u84 Z902 84),Z2450,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2834 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z1656 u94 94),Z3868,(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z714 7),Z2254,Z4106,(R u7 Z714 7)⟩,⟨(R u84 Z1002 84),Z2554,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1437 84),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨Z525,Z1869,Z3975,Z525⟩,⟨Z778,Z2358,Z778,Z778⟩,⟨(R Z1072 u69 69),(R u60 Z2655 60),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R u84 Z187 84),Z1581,Z3353,(R u84 Z187 84)⟩,⟨Z594,Z2011,Z4042,Z594⟩,⟨Z803,(R (R Z2408 u39 39) u45 45),Z803,Z803⟩,⟨(R u71 Z1167 71),(R u120 Z2781 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1604,Z3545,(R u7 Z342 7)⟩,⟨Z652,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4072,Z652⟩,⟨Z935,(R (R (R Z2461 u44 44) u64 64) u176 176),Z935,Z935⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z2858 u103 103),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u26 Z456 26),Z1750,Z3944,(R u26 Z456 26)⟩,⟨(R u7 Z725 7),Z2262,Z4113,(R u7 Z725 7)⟩,⟨(R u84 Z1011 84),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R u122 (R Z2998 u90 90) 122) u124 124),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z3259 u123 123) u125 125),(R u65 Z69 65)⟩,⟨Z535,(R u101 Z1901 101),Z4001,Z535⟩,⟨Z788,Z2366,Z788,Z788⟩,⟨(R Z1123 u94 94),(R u120 (R u84 Z2680 84) 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z289,Z1585,Z3384,Z289⟩,⟨Z598,(R u120 Z2053 120),Z4050,Z598⟩,⟨(R u65 Z843 65),Z2414,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1175 71),(R u120 Z2792 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3754,(R u71 Z367 71)⟩,⟨Z696,(R (R Z2217 u105 105) u123 123),(R u33 Z4085 33),Z696⟩,⟨(R u84 Z947 84),Z2478,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u84 Z1225 84),(R u120 Z2902 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z473,(R Z1763 u97 97),Z3954,Z473⟩,⟨(R u71 Z740 71),(R Z2272 u124 124),Z4135,(R u71 Z740 71)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z3129 u45 45) u53 53),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z159,Z1557,(R u120 Z3292 120),Z159⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1934 101),Z4009,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z795,Z2373,Z795,Z795⟩,⟨(R Z1128 u94 94),(R u120 (R u84 Z2692 84) 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R Z298 u69 69),Z1590,Z3424,(R Z298 u69 69)⟩,⟨Z629,(R Z2059 u103 103),Z4057,Z629⟩,⟨(R u26 Z882 26),(R Z2432 u103 103),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2806,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z386,Z1641,Z3825,Z386⟩,⟨(R Z703 u94 94),(R (R Z2222 u105 105) u123 123),(R u33 Z4093 33),(R Z703 u94 94)⟩,⟨(R Z969 u67 67),Z2485,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2909 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3963,(R Z490 u90 90)⟩,⟨(R u71 Z748 71),(R u101 Z2317 101),Z4145,(R u71 Z748 71)⟩,⟨Z1023,Z2639,Z1023,Z1023⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1425 84),Z3231,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z515 u3 3) u9 9),Z1865,Z3971,(R (R Z515 u3 3) u9 9)⟩,⟨Z771,Z2345,Z4167,Z771⟩,⟨Z1058,Z2647,Z1058,Z1058⟩⟩,⟨⟨(R u84 Z184 84),Z1566,(R u120 Z3304 120),(R u84 Z184 84)⟩,⟨Z581,(R u101 Z1940 101),(R u33 Z4036 33),Z581⟩,⟨Z800,Z2382,Z800,Z800⟩,⟨(R u7 Z1149 7),Z2753,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1597,Z3503,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z644,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z4067,Z644⟩,⟨(R u84 Z903 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u120 Z1217 120),(R u120 Z2837 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z440,Z1657,Z3939,Z440⟩,⟨(R u7 Z716 7),Z2256,Z4108,(R u7 Z716 7)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u122 (R u121 Z2977 121) 122),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1469 u30 30) u157 157),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z66 65)⟩,⟨Z526,Z1870,Z3978,Z526⟩,⟨Z780,Z2359,Z780,Z780⟩,⟨(R Z1075 u69 69),(R u60 Z2661 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨(R Z189 u67 67),Z1582,Z3357,(R Z189 u67 67)⟩,⟨Z595,Z2029,Z4043,Z595⟩,⟨Z804,Z2409,Z804,Z804⟩,⟨(R u71 Z1169 71),(R u120 Z2783 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1605,Z3548,(R u7 Z344 7)⟩,⟨Z683,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4073,Z683⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),Z2462,(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨Z1222,(R u120 Z2888 120),Z1222,Z1222⟩⟩,⟨⟨(R u26 Z459 26),Z1751,(R u33 Z3946 33),(R u26 Z459 26)⟩,⟨(R u71 Z733 71),Z2264,Z4132,(R u71 Z733 71)⟩,⟨(R u84 Z1016 84),(R u122 Z2587 122),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1341,(R u57 Z3106 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1497 u94 94) u125 125),(R (R Z3260 u123 123) u125 125),(R u65 Z71 65)⟩,⟨(R Z540 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4002,(R Z540 u67 67)⟩,⟨Z790,Z2368,Z790,Z790⟩,⟨(R Z1124 u94 94),(R u84 Z2683 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨Z290,Z1586,Z3385,Z290⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),(R u120 Z2054 120),(R u33 Z4051 33),(R (R (R Z621 u5 5) u9 9) u45 45)⟩,⟨(R u65 Z849 65),Z2415,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1182,(R u120 Z2793 120),Z1182,Z1182⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3756,(R u71 Z368 71)⟩,⟨(R Z699 u94 94),(R Z2218 u105 105),(R u33 Z4087 33),(R Z699 u94 94)⟩,⟨(R u84 Z948 84),Z2479,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2906 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z477,Z1799,Z3958,Z477⟩,⟨(R u71 Z742 71),(R Z2273 u124 124),Z4138,(R u71 Z742 71)⟩,⟨(R u84 Z1020 84),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3158,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1558,Z3294,(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z4015,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z796,Z2374,Z796,Z796⟩,⟨(R u7 Z1135 7),(R u101 Z2729 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1591,Z3427,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z631,Z2117,Z4059,Z631⟩,⟨(R u84 Z891 84),(R Z2434 u103 103),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1210,Z2824,Z1210,Z1210⟩⟩,⟨⟨(R u65 Z415 65),(R Z1653 u94 94),Z3854,(R u65 Z415 65)⟩,⟨(R Z704 u94 94),Z2250,(R u33 Z4099 33),(R Z704 u94 94)⟩,⟨(R u84 Z997 84),Z2486,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 Z2910 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z493,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3964,Z493⟩,⟨(R u71 Z751 71),(R (R Z2325 u105 105) u125 125),Z4151,(R u71 Z751 71)⟩,⟨Z1051,(R (R Z2641 u113 113) u123 123),Z1051,Z1051⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2475566 ok2475566)
