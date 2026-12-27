import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2479355 : Store4 := (node (node (node (node (node (lf 1335429) (lf 8560262138234951729288) (lf 1245208) (lf 1335429)) (node (lf 720660063086346376) (lf 9224371956933029675162) (lf 139652339056726) (lf 720660063086346376)) (node (lf 127005875298467) (lf 9076870067985174806694) (lf 127005875298467) (lf 127005875298467)) (node (lf 855784546461073558) (lf 16577650871) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13490069641) (lf 114912656949392) (lf 1490998) (lf 13490069641)) (node (lf 6375858207) (lf 16980353237) (lf 6375858207) (lf 6375858207)) (node (lf 129204227498147) (lf 16846282987) (lf 129204227498147) (lf 129204227498147)) (node (lf 35738356244511) (lf 8389607516) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 11879587985) (lf 119311307415701) (lf 138550948364346) (lf 11879587985)) (node (lf 123705863954585) (lf 123709890961617) (lf 123705863954585) (lf 123705863954585)) (node (lf 1450033) (lf 7449927727) (lf 1450033) (lf 1450033)) (node (lf 140200551833759) (lf 9445881521099197104318) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 100615582834835) (lf 123709622509781) (lf 1884262) (lf 100615582834835)) (node (lf 160535408902181) (lf 6980149284) (lf 160535408902181) (lf 160535408902181)) (node (lf 12282388627) (lf 2056439) (lf 12282388627) (lf 12282388627)) (node (lf 125908377247941) (lf 3326223) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 13221568645) (lf 15705260236) (lf 100067101294636) (lf 13221568645)) (node (lf 972865490711134344) (lf 191323345494100) (lf 138553901154406) (lf 972865490711134344)) (node (lf 15637733541) (lf 860263) (lf 15637733541) (lf 15637733541)) (node (lf 1107989974220062870) (lf 8523833403) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 148437157003280) (lf 14295916691) (lf 125356540198966) (lf 148437157003280)) (node (lf 14966579355) (lf 69825498701911) (lf 14966579355) (lf 14966579355)) (node (lf 837765199746654370) (lf 7315693613) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 69823350956087) (lf 17249050845) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1220629) (lf 972894631594852500) (lf 116561118134336) (lf 1220629)) (node (lf 15100813457) (lf 9445746397716005191840) (lf 15100813457) (lf 15100813457)) (node (lf 4362477613) (lf 140203773452463) (lf 4362477613) (lf 4362477613)) (node (lf 4362584112) (lf 141304358772929) (lf 4362584112) (lf 4362584112))) (node (node (lf 118209782161559) (lf 119311441666201) (lf 117661166649416) (lf 118209782161559)) (node (lf 15369347237) (lf 1062977070778040484) (lf 15369347237) (lf 15369347237)) (node (lf 409636) (lf 2056419) (lf 409636) (lf 409636)) (node (lf 127008023060679) (lf 3309861) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1122313) (lf 13758931085) (lf 109962706092076) (lf 1122313)) (node (lf 981886983952621714) (lf 14832853205) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15637717129) (lf 7047258185) (lf 15637717129) (lf 15637717129)) (node (lf 1532077) (lf 16980599003) (lf 1532077) (lf 1532077))) (node (node (lf 11678236816) (lf 981902380739747986) (lf 105565599039546) (lf 11678236816)) (node (lf 53330676293663) (lf 140202833862815) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449468967) (lf 130307900350637) (lf 7449468967) (lf 7449468967)) (node (lf 69823216705583) (lf 69827176546398) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 10268876933) (lf 770135) (lf 126456722931776) (lf 10268876933)) (node (lf 123708011454617) (lf 15772459235) (lf 123708011454617) (lf 123708011454617)) (node (lf 11879686289) (lf 139654017630382) (lf 11879686289) (lf 11879686289)) (node (lf 17248559295) (lf 141304157438144) (lf 17248559295) (lf 17248559295))) (node (node (lf 1253401) (lf 123709622395033) (lf 117661971955796) (lf 1253401)) (node (lf 1368103) (lf 7382827111) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 1859763) (lf 1499191) (lf 1499191)) (node (lf 1646665) (lf 3318163) (lf 1646665) (lf 1646665)))) (node (node (node (lf 10268778629) (lf 114912724066449) (lf 125355869110316) (lf 10268778629)) (node (lf 2214846487) (lf 139103322218701) (lf 2214846487) (lf 2214846487)) (node (lf 127555161342088) (lf 15638257865) (lf 127555161342088) (lf 127555161342088)) (node (lf 2072769) (lf 17114816699) (lf 2072769) (lf 2072769))) (node (node (lf 9731940489) (lf 121510599237843) (lf 117660227125306) (lf 9731940489)) (node (lf 10625756950164884619280) (lf 53332690051105) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819226795) (lf 1067481769849749676) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117047) (lf 141304358887647) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1237015) (lf 9076798002144061571222) (lf 1736788) (lf 1237015)) (node (lf 12013887651) (lf 15772442787) (lf 12013887651) (lf 12013887651)) (node (lf 483379) (lf 60480387940400) (lf 483379) (lf 483379)) (node (lf 125907840344261) (lf 3162383) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 119307280507029) (lf 16846151899) (lf 139652204838996) (lf 119307280507029)) (node (lf 15503515811) (lf 9076870068535266394278) (lf 15503515811) (lf 15503515811)) (node (lf 105015642841239) (lf 17114783959) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311039013061) (lf 3219847) (lf 119311039013061) (lf 119311039013061))))) (node (node (node (node (lf 10872832132) (lf 1794253) (lf 116558433779736) (lf 10872832132)) (node (lf 7969714099905612644488) (lf 1810525) (lf 139653010145376) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 1908841) (lf 127005875364007) (lf 127005875364007)) (node (lf 1107989974220161190) (lf 2056315) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 13490135177) (lf 123159329734800) (lf 116560447045686) (lf 13490135177)) (node (lf 12819112095) (lf 16980353229) (lf 12819112095) (lf 12819112095)) (node (lf 102816082649251) (lf 9224444023324234498218) (lf 102816082649251) (lf 102816082649251)) (node (lf 69823350956091) (lf 8389492828) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 7674638256168252833928) (lf 121510330671253) (lf 139650460008506) (lf 7674638256168252833928)) (node (lf 10805780625) (lf 141302345474257) (lf 10805780625) (lf 10805780625)) (node (lf 35737416622125) (lf 8523735087) (lf 35737416622125) (lf 35737416622125)) (node (lf 7084410014100092207262) (lf 9445881518900173848766) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 118207768879251) (lf 119311441764553) (lf 2064508) (lf 118207768879251)) (node (lf 11611185315) (lf 59380608049188) (lf 11611185315) (lf 11611185315)) (node (lf 12550824099) (lf 2023651) (lf 12550824099) (lf 12550824099)) (node (lf 125908377182341) (lf 3227927) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 11074117765) (lf 14832771277) (lf 102266124582956) (lf 11074117765)) (node (lf 972865490711117960) (lf 123709890978005) (lf 139654889193596) (lf 972865490711117960)) (node (lf 11879637129) (lf 7047274569) (lf 11879637129) (lf 11879637129)) (node (lf 549473243359494170) (lf 1702429936701104186) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 1302673) (lf 14698602707) (lf 126456051843126) (lf 1302673)) (node (lf 12819095703) (lf 140202833862875) (lf 12819095703) (lf 12819095703)) (node (lf 1417261) (lf 8389500973) (lf 1417261) (lf 1417261)) (node (lf 69823350956079) (lf 1153060609606910172) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 5704458261) (lf 990909030104334484) (lf 117660629778496) (lf 5704458261)) (node (lf 15101075617) (lf 9445746397716005126304) (lf 15101075617) (lf 15101075617)) (node (lf 4362477585) (lf 139654017663206) (lf 4362477585) (lf 4362477585)) (node (lf 4362584096) (lf 141304224555201) (lf 4362584096) (lf 4362584096))) (node (node (lf 100615985488019) (lf 123709622493385) (lf 125357748158536) (lf 100615985488019)) (node (lf 15369281669) (lf 1044961022799544484) (lf 15369281669) (lf 15369281669)) (node (lf 409620) (lf 2056403) (lf 409620) (lf 409620)) (node (lf 14362935495) (lf 3227943) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 145137145610249) (lf 15906611405) (lf 116559775957036) (lf 145137145610249)) (node (lf 1810581) (lf 16980353243) (lf 1810581) (lf 1810581)) (node (lf 96768164659336) (lf 860233) (lf 96768164659336) (lf 96768164659336)) (node (lf 2072763) (lf 16980598971) (lf 2072763) (lf 2072763))) (node (node (lf 5435957257) (lf 1744981) (lf 1523770) (lf 5435957257)) (node (lf 35736342700049) (lf 1008928926708973726) (lf 35736342700049) (lf 35736342700049)) (node (lf 7449600047) (lf 139104127590605) (lf 7449600047) (lf 7449600047)) (node (lf 106115691405495) (lf 69827176546366) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 14295441557) (lf 6308945942) (lf 138551351017536) (lf 14295441557)) (node (lf 11208532131) (lf 15369789603) (lf 11208532131) (lf 11208532131)) (node (lf 12953460881) (lf 7449976881) (lf 12953460881) (lf 12953460881)) (node (lf 141300197744817) (lf 3350935) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 17593863946260) (lf 1008925627905638600) (lf 125358553464916) (lf 17593863946260)) (node (lf 161631833538599) (lf 6980165670) (lf 161631833538599) (lf 161631833538599)) (node (lf 34088551858214) (lf 1728691) (lf 34088551858214) (lf 34088551858214)) (node (lf 6979977289) (lf 3285391) (lf 6979977289) (lf 6979977289)))) (node (node (node (lf 110511187370117) (lf 123709085556881) (lf 138550008840236) (lf 110511187370117)) (node (lf 4228128799) (lf 16980386013) (lf 4228128799) (lf 4228128799)) (node (lf 127555161325704) (lf 15638241481) (lf 127555161325704) (lf 127555161325704)) (node (lf 2072749) (lf 16846119099) (lf 2072749) (lf 2072749))) (node (node (lf 14026940557) (lf 119311307530437) (lf 123157785346106) (lf 14026940557)) (node (lf 10805829785) (lf 53332622934048) (lf 10805829785) (lf 10805829785)) (node (lf 12819226791) (lf 1135037413930401964) (lf 12819226791) (lf 12819226791)) (node (lf 105015911309487) (lf 9445881521099734106334) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 47832447000599) (lf 9076770979996205891734) (lf 1753174) (lf 47832447000599)) (node (lf 8338730055520019054755) (lf 1876069) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3959873587) (lf 60480119504944) (lf 3959873587) (lf 3959873587)) (node (lf 125908377215173) (lf 3211535) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 88520954929289) (lf 14967070875) (lf 125358687682646) (lf 88520954929289)) (node (lf 12282355879) (lf 8781695141208057757862) (lf 12282355879) (lf 12282355879)) (node (lf 100617327796375) (lf 17114783927) (lf 100617327796375) (lf 100617327796375)) (node (lf 128107668971721) (lf 3342715) (lf 128107668971721) (lf 128107668971721))))) (node (node (node (node (lf 10000343173) (lf 1925325) (lf 138548666662936) (lf 10000343173)) (node (lf 972865490711134356) (lf 68725987057749) (lf 138553766936676) (lf 972865490711134356)) (node (lf 11879637157) (lf 7047274597) (lf 11879637157) (lf 11879637157)) (node (lf 1107989974220161174) (lf 8523849851) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 900803498022609028) (lf 14430150867) (lf 117659958689846) (lf 900803498022609028)) (node (lf 10671579287) (lf 9298167940976811344076) (lf 10671579287) (lf 10671579287)) (node (lf 129204361715875) (lf 1941613) (lf 129204361715875) (lf 129204361715875)) (node (lf 35738356211759) (lf 16980599021) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 12013756563) (lf 990910679573217476) (lf 1572928) (lf 12013756563)) (node (lf 12953329817) (lf 141302345441489) (lf 12953329817) (lf 12953329817)) (node (lf 4362477615) (lf 69826438291503) (lf 4362477615) (lf 4362477615)) (node (lf 1581121) (lf 9408965512754617893054) (lf 1581121) (lf 1581121))) (node (node (lf 100615985504407) (lf 119311441764505) (lf 2080894) (lf 100615985504407)) (node (lf 15369281699) (lf 130307766132963) (lf 15369281699) (lf 15369281699)) (node (lf 12550824083) (lf 2023635) (lf 12550824083) (lf 12550824083)) (node (lf 954875284611965060) (lf 3277079) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 11074183301) (lf 14832738501) (lf 105564659515436) (lf 11074183301)) (node (lf 10671579283) (lf 139103322218715) (lf 10671579283) (lf 10671579283)) (node (lf 15637733513) (lf 7047274569) (lf 15637733513) (lf 15637733513)) (node (lf 12819325099) (lf 17114833147) (lf 12819325099) (lf 12819325099))) (node (node (lf 1433745) (lf 14430134419) (lf 138550679928886) (lf 1433745)) (node (lf 14966841503) (lf 123710025195679) (lf 14966841503) (lf 14966841503)) (node (lf 11611185293) (lf 68726792429613) (lf 11611185293) (lf 11611185293)) (node (lf 69823350956063) (lf 2089087) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 10268876947) (lf 990910679573102740) (lf 123158187999296) (lf 10268876947)) (node (lf 106113677861009) (lf 9445746396616225063072) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953460911) (lf 131407344877742) (lf 12953460911) (lf 12953460911)) (node (lf 4362469408) (lf 141304291885280) (lf 4362469408) (lf 4362469408))) (node (node (lf 118209782145171) (lf 123709622493337) (lf 138551887888456) (lf 118209782145171)) (node (lf 125905692565637) (lf 1062975421309026468) (lf 125905692565637) (lf 125905692565637)) (node (lf 3355738132) (lf 2056371) (lf 3355738132) (lf 3355738132)) (node (lf 15436677319) (lf 3195229) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 145140366835721) (lf 1712209) (lf 117659287601196) (lf 145140366835721)) (node (lf 990879889287708812) (lf 139103322218709) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127555161342116) (lf 128108608659657) (lf 127555161342116) (lf 127555161342116)) (node (lf 1581229) (lf 17114816747) (lf 1581229) (lf 1581229))) (node (node (lf 3288604689) (lf 753749) (lf 109963645616186) (lf 3288604689)) (node (lf 53330676293657) (lf 1144037465621479582) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819243183) (lf 139104127590573) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372719) (lf 69827176415294) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 117108257235077) (lf 712726) (lf 139650862661696) (lf 117108257235077)) (node (lf 11476967587) (lf 15772475619) (lf 11476967587) (lf 11476967587)) (node (lf 1466419) (lf 60480388137040) (lf 1466419) (lf 1466419)) (node (lf 17248559281) (lf 3178761) (lf 17248559281) (lf 17248559281))) (node (node (lf 17593863929864) (lf 14967087323) (lf 126458065109076) (lf 17593863929864)) (node (lf 11745419427) (lf 60480119693350) (lf 11745419427) (lf 11745419427)) (node (lf 34088551858198) (lf 1126035161941164210) (lf 34088551858198) (lf 34088551858198)) (node (lf 6979919880) (lf 3252619) (lf 6979919880) (lf 6979919880)))) (node (node (node (lf 13490004101) (lf 123709085524113) (lf 139649520484396) (lf 13490004101)) (node (lf 6375612447) (lf 139103053717709) (lf 6375612447) (lf 6375612447)) (node (lf 96218878664867) (lf 128108541542600) (lf 96218878664867) (lf 96218878664867)) (node (lf 1564735) (lf 2072701) (lf 1564735) (lf 1564735))) (node (node (lf 10805715081) (lf 121510330785941) (lf 125356808634426) (lf 10805715081)) (node (lf 15100813471) (lf 53332622835744) (lf 15100813471) (lf 15100813471)) (node (lf 16040583343) (lf 1957999) (lf 16040583343) (lf 16040583343)) (node (lf 105015911309471) (lf 9445881521099734106302) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1252030385236410391) (lf 9076798002144061472918) (lf 1835104) (lf 1252030385236410391)) (node (lf 1351717) (lf 7248609381) (lf 1351717) (lf 1351717)) (node (lf 12550856883) (lf 59380607877168) (lf 12550856883) (lf 12550856883)) (node (lf 117111478853765) (lf 3244303) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 119307817394327) (lf 14698569883) (lf 126458199326806) (lf 119307817394327)) (node (lf 15503581351) (lf 9076843046387410583718) (lf 15503581351) (lf 15503581351)) (node (lf 105015642742935) (lf 16577781975) (lf 105015642742935) (lf 105015642742935)) (node (lf 7969930299079227113608) (lf 100065759117336) (lf 7969930299079227113608) (lf 7969930299079227113608))))) (node (node (node (node (lf 11074084997) (lf 1925339) (lf 139648178307096) (lf 11074084997)) (node (lf 972861642219094152) (lf 191321466445908) (lf 139653278580836) (lf 972861642219094152)) (node (lf 11208532105) (lf 57731273498697) (lf 11208532105) (lf 11208532105)) (node (lf 1107986125593821334) (lf 8389615675) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 9731940485) (lf 14698586323) (lf 123157516910646) (lf 9731940485)) (node (lf 12819095707) (lf 1826911) (lf 12819095707) (lf 12819095707)) (node (lf 129205167022243) (lf 8389501029) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738356211743) (lf 17249050861) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 7748434236364146507923) (lf 990910679573217428) (lf 109964048269376) (lf 7748434236364146507923)) (node (lf 15100813465) (lf 8302034753247350751392) (lf 15100813465) (lf 15100813465)) (node (lf 35737416605713) (lf 140203773485287) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356162593) (lf 141304359002337) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 118208171548823) (lf 123709622509721) (lf 116561655005256) (lf 118208171548823)) (node (lf 11611185285) (lf 1062977070778040516) (lf 11611185285) (lf 11611185285)) (node (lf 3422855189) (lf 2023603) (lf 3422855189) (lf 3422855189)) (node (lf 1026937276964839556) (lf 3178785) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 13221798021) (lf 15906480325) (lf 1409068) (lf 13221798021)) (node (lf 12550627475) (lf 139103053766869) (lf 12550627475) (lf 12550627475)) (node (lf 15637815461) (lf 860261) (lf 15637815461) (lf 15637815461)) (node (lf 1581243) (lf 16980599019) (lf 1581243) (lf 1581243))) (node (node (lf 1433759) (lf 14698569875) (lf 139650191573046) (lf 1433759)) (node (lf 1318945) (lf 140202833862871) (lf 1318945) (lf 1318945)) (node (lf 3288719399) (lf 139104127639781) (lf 3288719399) (lf 3288719399)) (node (lf 69823216705591) (lf 69826438225983) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 117108257235091) (lf 1761367) (lf 125357211287616) (lf 117108257235091)) (node (lf 123705863905425) (lf 15504023779) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460909) (lf 139654017663150) (lf 12953460909) (lf 12953460909)) (node (lf 12953575601) (lf 141304291655872) (lf 12953575601) (lf 12953575601))) (node (node (lf 118209782210711) (lf 119311307448473) (lf 139651399532616) (lf 118209782210711)) (node (lf 1026915284114751620) (lf 1892455) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 294932) (lf 1859795) (lf 294932) (lf 294932)) (node (lf 15436792007) (lf 3244381) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 9731907717) (lf 6510223433) (lf 123156845821996) (lf 9731907717)) (node (lf 2214846491) (lf 15101305045) (lf 2214846491) (lf 2214846491)) (node (lf 127554490237064) (lf 15638257893) (lf 127554490237064) (lf 127554490237064)) (node (lf 16980123821) (lf 17114816731) (lf 16980123821) (lf 16980123821))) (node (node (lf 5436088337) (lf 696340) (lf 116560715481146) (lf 5436088337)) (node (lf 53330676293649) (lf 1843297) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040468655) (lf 130307497500845) (lf 16040468655) (lf 16040468655)) (node (lf 106115691372703) (lf 69826371108926) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 14295408773) (lf 8191327264458147414166) (lf 1638472) (lf 14295408773)) (node (lf 12013838499) (lf 15504007331) (lf 12013838499) (lf 12013838499)) (node (lf 450611) (lf 60480388137008) (lf 450611) (lf 450611)) (node (lf 1153027620231053472) (lf 3293449) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 88520954929301) (lf 14967070931) (lf 138552693194836) (lf 88520954929301)) (node (lf 12282290339) (lf 9076870068535266394310) (lf 12282290339) (lf 12282290339)) (node (lf 30239925518358) (lf 17114783975) (lf 30239925518358) (lf 30239925518358)) (node (lf 57179973951496) (lf 3187075) (lf 57179973951496) (lf 57179973951496)))) (node (node (node (lf 10268844169) (lf 123159329734856) (lf 102266795671606) (lf 10268844169)) (node (lf 4228112407) (lf 14832804045) (lf 4228112407) (lf 4228112407)) (node (lf 102815948431523) (lf 16040960235) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356244535) (lf 8389607532) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 11879456905) (lf 121510599237829) (lf 126456320278586) (lf 11879456905)) (node (lf 106113677910169) (lf 53332488618016) (lf 106113677910169) (lf 106113677910169)) (node (lf 8781505959783715651750) (lf 8523735143) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140200551833775) (lf 9445881521099733975230) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 87421443301523) (lf 9076798001593970114710) (lf 1867876) (lf 87421443301523)) (node (lf 6778363941) (lf 59380608049188) (lf 6778363941) (lf 6778363941)) (node (lf 12282388643) (lf 999474) (lf 12282388643) (lf 12282388643)) (node (lf 125907571875973) (lf 3260687) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 119307280507017) (lf 16846119067) (lf 138552827412566) (lf 119307280507017)) (node (lf 15503646887) (lf 9076870068535266164902) (lf 15503646887) (lf 15503646887)) (node (lf 135801968320663) (lf 16577781943) (lf 135801968320663) (lf 135801968320663)) (node (lf 8560226109437932765320) (lf 102264782405656) (lf 8560226109437932765320) (lf 8560226109437932765320))))))
set_option maxRecDepth 524288 in
private def p2479355 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x156c004802484f309e41ba45478346072a0a5c0b50a1902ce0a580b284230e040ae821089f70e1c27d414787020842014c029028e151a1e9c0b707a515f60ad857c8377055c0d48172815702ac0dd80308aff03e408f42e3864e0b8a2bec1af02e515ee0f182fe88530da41df425d890e06a421440b984ba02e208fc16305ae038c08f453581e214d229cc0a5051e0eaa293c2d90a71007614284d280130074004415182a2149a2b5c37b0ad514e60b1853883b30b3c0ec44078702101a2b8c3810ae10c2e1b181e4842f085c18581f28af303fc1bf851e8aef06cc0ae81828a4f039c293401d863600722a0c1d10755147e18b8540807f144428f8030804b00fc01281168377057407d81bb030515d6185833f05e115ce16b80f905f115c6116806d04bd0c1e18382e08adf0aa412840ab830e02ac0c1456d8652037c182456b81f606fc0c14569822a001c08c450782be141a2b3c36f0495159619584e68ac70c942734561867a0d622afc327060904060af8101030d15760af8002807f045401f8116880f0584203455b81d612e60728002830312e40c0455983520ed22abc0df05bd15561b5824a8313054c0a68511006201940c4455380c212aa252c06907020994252410386fe040a2a8c0550005153e03280888a9b03fc1bf81828a97008c08d405f80be02022a4c32709cd151e05b81cc82df03740b74005800a003408b41f7842e07da12bc05904a907de18581f68457095c12d822b06e602b428f42bd842e0af22a2c2d506e913be0ee84ee8a870ca42054541859e0bf229fc373048d14f613782488a7702c40e541038a22060c0c2810309e514e609380da8a6f057c26fc161000506860ed82eb06de09220c5c2a90761025e0d081cb012e062a059c0b303990d0e0dc84de813f02d40e64073813e01ca0d8c38903620d0c1d94535867a0be2299c1a307690fee0d183f087f30cfc1d841d983b20c541734029835606b401443f58712068c26b43f3863e0d321f8c3890969083e194831083cb0bac174820f03c90fb607883f302ed084e00f80308087084c107824a802f005c02142ff86e6092a0bac15702e90bee17d836305fd0a061c8828087af0fc41eb43eb87ea0faa1f1c3f507c50f761fc83ec87170fec1c5402987ba00a2140c227050113b613784ec860b0c1416f44d582ba1352298c43f061a10d2297c2af05910e360f4838c87bf0f7c014452d867a0f12265c317099514ae1b182ec8a530b3c1744527802e044a0cac195088912d619f83b2879b0adc1e64041808212d2292c10b0101148e03681848a430064044451f870201bc0c243f780d2095a1f3c36f06d60c8a1ecc01f0101097601483d907ee0f9a12bc25706ca09721f9c05901090f7e1f983de89670aa4259451d8876110c15484388a37039c08d45198506134a28bc05904a514560c2818300ca133a289c0fb030514460db81b5006112b60a984ac838306fc0e080308a1f01a404443c3809212621e0c01f00850d861e183610781142e16882e889f3085c1ae401d803a13e2282c32b0745134e1c283a0823f047c06d402180420462259c38507690ad601181188457096c12e822b0569012e025816a892f055c0bb424586ca0912140c28f050104ee0c38185027612ca1c6c023040102961c6838f014a11e424b84d30726110c1b5850b0a0a121a285c38d0726142c22143db87b600a2282c1e10a0a092a285c15902d2037c28540a98152024215fc217057d0c4618882e28a17066c20e4509833a060a217c36906360ba2203c06d030d0a4e0258236842301a40c240a587260e34221815909a60e441c7836d06d20d8428480490096101c149819908aa0e940cd841d0a1605240b481c901ba037c0ce819f090e10bc1768211030a025403080a48a1b05240e6450b829202bc0e64509871a0e4c251844280f701ec089450781ee060a282c159009205aa052c0a50121140e0ef82ea89e30b3c18b84f0801313d4075811705d20bac107800903c91406034818689ff0cac24a44fd819a054c0eb44fb864e0e7a27cc0eb022d13de16781db062a0baa27ac0eb03c60baa279c065006113c607282e889df015412444ed8036077410044eb867e0aa41db44e983de0c640f544e7870a0e7a272c0a904f60ad2019c1f5006607ca271c1db05cd138619f8354811f023c25344df86f6061226ec2af06f20efa26dc0530542089412344d982b205b226bc2a90769135607d81bb0301134e1c783910411134608c80d30235133e07d8030899b0b3c1734335866a0ba2265c2cf05d50836107820d0755132607f8116898f0e341d544c583d20df412d44c3870a0cb41cf44c186c60ba225fc1db05d512f607b815f030d12ee07b8112896303ec25881b509730d9c0c444b781ee057c0c044b5826a12ce0518030896306d40c044af829a03ec08c44ad829a00c2254c36f05a612a412444ab84de013c04344a9809e000a253c229008d08ee1b7823b05d51296112825a87c30b3c18b82f8814f029c14043d5809e08a41234015805200541ec83f707a90f4e01483d307c1128e0ac816a894302d40e5449f845e0dd224ec15902d1126e0ab81688933055c0b54497851e0a74104402b805600b40e14495870e0e7a249c0c9017a00c2151c05b04a90a4e14982a3041112460ed8244891f067c246c1490391) (ReplayFast.packedGroup 6 0x1404180408d87120ed401ac1cb039200d404642f586fe1652002c37f000907061bd81c083770c640dd421186fe1622002c317000906261bf8188837709a41c6406b82c201aa0d6c26f09dd06ae06683d883530e04108411f859e0cd202ec15d034606a402e81a3033a05740de811f06120c3c17a411f834604bc0d681ab056e047c0a481cd006e0d6c1ae833d067e0ca421f81bb087906f60c9815c80df01bc018415d88c605740de425d80e202620aec1a9075a0574273856504be0c941938409085609740748345862e14a20aec1a3033a139c193825f02ba0bd621f843d001215320aec19d04be0574154c54d08c1097e19f830905e106f61c281bc81730e04280409d86660822046c09d017101ae035808d008d096600f808a84a7094418683af05e908ae2be8535076504be1d681c5046604ba108c22d00da09620dec3b303920d4c27341bb86fe03fc1f0412f8036026622c82930801007602a84a88037119400e844d0036109c0d4807102ea06ec0e481cb025e00d404c80b8803b166c00e801b045608440de81f582ae07d20dec42d044a014c0de422b8456007426d859a84570074108c2650b3501760c9841e803b006c108801d0846112402e8476803b084400e8462842311642228211046a06a40e582b90ab20e240c984328423006c2104201809e15420fac463070a0d7a02ec3850352134c02e8558837b146412341b182ca127a058c0b107a500de01b80b882a306a40d1841e8037119400d845c827712ac2a84029862e156c264401b8052006c09d80ff06fe116c154825300b2164c25e81870b16137a09dc0ff06fe01a42038593097a162c00140b78046076c18d82008037006c1c0859a807b15b420a401b807a008c01480b70036008c05b845b0552094c02c84bd0b2e021a080c56d0825006e034801b097a165a05bc061009a021a01ec02903da166c034822a80370e04034822b007a021c0f6801b0a6d00f61c08069010e021401e813a805300a4232408f8ada1072020c389076500a622e80410052023c15382a908960e040348269097a07b412f857106e602dc001408f8052023c02c806904a6112a047c029011e112413282510895023e014804108a208cc047844b04e6008c275819d096e060407d8344811f0e0425e808f033a06040c280fb02c202ee0018097803201440d8408f808209a40f683b5071210c41c0815d09aa08440de8031097a02ac05b84e8805300a402080bb012e023c034859a812f09a4137847108ea11dc154838507f1023e014804103da166c04b82a7011d02ee05d805900d2064c08082a908b504060a883b5034604020a8c3890203094c21c40bb805202ec134826f08e20fd4061c193086d02ee05d82a9054e01040f6845b012f0e0412f84bd06e6166404b40bb808207b4014808f04e6014c055819301760584253808d028206741da8389018502ee02980bb010202bc2a380c38ade10e205dc0110032000c25b819d076a0e2421a853103e902ae00f80c30101023e1c08265097a166404b815d015610da014c0290082023c00e8488811f00a4080826901760aa428b808e8177007423f408f804609a404783b1010202ec061815102810ec62cc8151096d023e01184d5011e0d162cc81b1810202ec2c6408f896e067419f808e816f014404b4029820209a4020817100e202dc0d18193087e10e428e82530052047e0cd840a816f04041348041023e11f41548193016d047e08082690326047a0a8c19d023f047c1fd851c8283133c0c0411f867e0eda080c041046609cc0348101009a01442ae8381030e03dc0014101846609cc03481ed012e05840af80030032020405780c3017600c407d858f030102de21f80ab871214ca04bc0690702061c2a284e501ee167a02ec2b9039500a629d805d07ca0f8c014853b076e072c1a280b707bd023e1d983b7070a0aa423f4041811e113422a80410896025c21883890761025e0478455008203fc1bf815d03060674225844d0326025a020c0ff06fe01a413484070b26061c0808447000600240288019089e0204020811301ba039c107840c812f12cc229408f89ae120c03881410b4209cc047843b02b20e240d185470362025a047c05301fe0dfc0ae808f030602ac0ce848d082e047c0a8800289af11942d0859a87630aa407f837f09ae0ec40ce833d03060dc4180414181fe0dfc01183190992046406e814102d207240aa85088b4303fc1bf8069080e164c0c38101033a05540e5816b015e01242cfc0810b3b00640014097812e072401a80b88a7706b429d459b8ade116a080c37f0201151603e85448b3301342cbc0510005023e0ae8061011d1516061813a89cb08b4036804709ca15c2019c38f0a89004e0fa8033002500261b880ff001214da002c0ff000a14dc0c3418981fe06222cac0ff03120462076c1e301da0bb22c9c0ff0301164606680bf0061163e0ce81ca866b03a419a421384ca136a033c0850116019c1094581834a16022c6c0c3006114b61a4830086b314b41ac41c183821452002c01901fe06040c38569000a01040404009862e00222c5c0190a42021c020800d022513a6026800286030c0427482f88ad303fc2b485368b130c5c16784f50a6e0dd22c3c0dd093916160f082088b070a7419984c683bb07741264581828a0722012c317059e)) (q (ReplayFast.packedGroup 6 0x11041c4815906bd03be1b7820b0436092c13940df816e03340b0815f01be01a407740df82be058405b80cd01be05e4077c13d0101037e0b0815f037a02dc0668029031208ec1d784fd01de0f0406f808b027b003400140df80f20b14139821f04160bfa05bc2f5060600a40c4803b069a08ec081851106e205840af83af00ca01a401881cb016e03140de815501ba04f4045800301ce05b40d080df082210d427f846c81bf037c171848a8343121421e84ff0831037e2a480df083505b617e823d05fe09ca09ec0dd009205b205bc189016d01be089807b003e0f8a002c3d3005209e40028009055207ac00f813d00dd04e618d81a0819f03ac0f181388183033c060803087f308a400142cd843a0b321fac059092d0f46136829507a905360a6859085f70b3c18b84f505f6000a12cc0eb04b10e96011826f011500ee07f83f4807300ec01c81fe87230c6c25f403f87021444289803e815713ec221406b80c20134055806b00610e3e29b83f885330a541d54029800a018401440c9819200c213fc299075509e61a6827e82df089c1458490814b02940cc83930862161c13c40a5814a09e40b7839301ba127402e8436862b0f4c07f840703d509fe07f83b484f3066413c80a507220e3c1048333085e0d142ba844684f305bc0528391071e0e4c02e8209086e0ccc1fd834482df0e3c1c8858506d205bc1d282ec82df0a841c783910b0a0dac0b7824a84ef09dc13c427d84fa09fc1ba41c7850a071a15bc315059e138a134c2d701f207a20cac1c50329037e19480de80c709a4031405584de0152139c2b704e50a9615b82a4879f0adc1e743cb856e0f42111c2b70445087e15b821e85670adc15942c7858e1172165c2cb08b90b26164845c859b0b3422e40cf819e117205ec0bd08b90306060845c851b0a3422e428b85161172068c0d108b90986130845c84cf099c22e427184e21172161c2c308b90b06160845c8437086c22e42c5858a117210ec21d08b90ac6158845c855b0ab422e42ab8556117214cc29908b90a5e14b845c818f031c22e40c98192117214dc29b08b909b6136845c852b0a5422e43c7878e11721e4c3c908b9032e065845c85fb0f2c22e426b84d611720ecc33303b107a61a881e905f90076137801c845706bc11544098882064420d440383b609bc254407b8b2203ec03d84b087eb0d342bb42598636140a0adc15b03190926066825884770c6401182f4816f03140eb401d83b6007405b80e501d607bc0018225009e0922099c149061204ca0d0c1db034208ec1254373859e0dd2031c1e900c508f61d481d684730dcc1b28239047a0fd4045801f07f3144428a43f586ca0dcc2c880cd036a1452186c26f06190fce2c8808887cb0b5c1a6815f06e9021e04381ed09490976194825c87c714440eb43e1865e131a0bac05902e9074e0e984ad024701940c0403582c6048c01a43df844a0d441ba42fb81f20bea0e5c1cb08c10abe1578460868b0d142304117822e1182177c2ef07e50836177820c825f04bc230422b845611821ecc57308c10cd619a846087a715e4230411f823e11821dbc4cb08c100a60148460806700cc2304189831211821dac3e108c100260048460876315a423043af8b261182108c21108c106ee0dd846085eb0bd42304005800a1182180c30108c100960128460874315fc23043878a3e11821bfc4cd08c1040e081846083b30764230437d89e211821bcc4f708c10dde262846081fb03f423040f981f211820f4c1e908c10d261a48460868f0d1c23042d785ae118207fc0ff08c10d661bb846086a30df42304317862e118218cc31908c10d361bf8460862b0c54230434b85de0d3217dc2fb08c10be617c846085fb0bf423042f785ee1182196c2ef06950c76177835085ab0b5423042cf859e11820f7c2ef03dd0c46177831c83db0bbc0f6424387860202099c32b091a07341ab835d013604cc01b412d804601a409684b10b2108fe11f8243011509ee07284ba80fb164403e84b0816f09bc05b412d84d2143a077c12d001603ba12dc22504ca091a09dc3630851045e0118319022d021e0118265070201a425e813b010d02a613d80a880c708b4031825a861b007418d84f509710abe069830084bb0c3c2ab418d870e0d7a09cc56705d904a60c68139025105be024816e839703f429641c787420e1c205843d065a0e8a0d2c30d05e5067e21081a5081e09740cf81c507a2098415783790a1a02bc195839f07460e0c14182c7042a12340ce81c706b1067e0cf840f029611720cfc46304ba067c21081a58546116a0a1c1a5028607220cfc3af0812072c0ce819f09ba0e6420541cb839602bc14b8310875f0abc1bc832b07460e7c1418383062213741dd813d09250e36198850a86db0584291431184c214ba106c457042e118206fc0df062105760ab8159083d028e05181c2825f083419984cc80e7026c03940c386f6141a01ac0f501b5006e02e812f0826006c06182b70392051401a83b50712064421b412f891a030e0d1815d00ba030a00dc3ad038a006c097840283bb0594001401d83b60c6c25f801d0341015602a81dc86b7078c02a824c837b003c001408d88fe01a4202405d8526057402e812f056e06f4246819b039205140464353806e0d7208fc317023d0236046840a866b03fc1bf836906da) (ReplayFast.packedGroup 6 0x8b4035400b80d2025a003c0190a350006019800100a201640348011000e035c07280dd04aa009c183847a800f0044000805100c2001c00140018022005c00080690702101c03d84bd02790006008800b011a0184000813d001603140454001801a002c01981ef002e0334256800f0466004400080d501ae039401e8039006a09240da856b027e0cb410281e7044607f201cc017019a12b408c801101ca038c006800b011a0c0c01980dd00ee00e40c7819d0372043c077808e807b00440728017019a12b405f8118801b005c06684ad02320044019800d01ca0c44005800d007a0344045803f0a22024c166403d802e0334256811900220344045818f01ca012418180dd05fa0f240aa8178801b004400580d10116003404680610005002e01e800b00c2013403d403d80220394071807d002e0334256811900660c441388039033a06e40d9810f008613ac04740398a0e075c1bd80b6801701f400b80cd095a046400780330022000c07580e70016144405581d703320f341bd8577038e06842b6841a801703ac00581fb0621005e00b801101f600f407b8061027a00d200bc00f04660044082803d00d205f407b8061037a03ec0328031006607bc03c859103ae05fc084818f0332005c1e4827303fe00e410c8041040e0e5c1a583c50152040c04a404181220a9404a401783ae00441e682c50006002e0058016807b01ec008800d01ee13a2007c0550082003c00180610b3201ea007c055007a12bc2c88011006603ac006800b00f600d40328069095a00c408c801702fa13f4162800f04e500f602084af0b2200440198087019e01bc0de80c301d6003400580e700f6037c03284ad0062046400b80f102fa05fc27e803d043e080c102820b05660d2c2aa83c4807b01fc01e847a80ff0694208846b08de130c03f40418022034c02084d0819b06dc09140c3819e000a037c033010e07bc06784af0b2209bc276854f000612b4268405580660044181806f025a0c6c0f7800f00aa09bc2a980c303fa08540668101020e000c00880dd0066038c085819d036604340878329083a03be19f80ee821f121c1f8843c821b0c142708486821713f428383cd07520912083c5110446000c10582450a0d0336019812d03de09bc0fe855301a20874288803f05860914066410183720dec066c5070005030e2a9831b002204240878303037a035408080cd0372030a066c12d0022037408380cd0b22144409f833d031e0b84243847b087a0e240c5410780a60e92080c05301bd0156037831b08e6004406e8033060a157c1948477032e104a007c1ef001e0034073810104de015406f824903fa082c1114101820211ca037c011021200cc085810d020e01ba086c03302c201840c08343033a06cc23c83f1086d042e08580cf00df00cc008806f0005042e0198011020f03ac18840df81a209b404540cf80c2013c03d40bf862200ca046c4b107e501ee2588591010101be072831080a30044083801f0a220602020c4ad039e048a008c0410022014403781d701ee14440be85990355014602084ad039e019425b8181021616640404041829a01ea01fc1d70a9e12b2013c023003e00fc2344011804e004407d803501ee166201ac591049213cc0424011806601040e981130046006400f81c10a2214541b1818100c201940188071002202342328051000600d406d8435023a13fc208408d811a11bc24581f705f9023603f8199011901fe06f856f05f9010e24083f10871009e03e804103aa010c01182710a9607ec08980f7016e07041a183c100c2009c0014043808207440a38033008608cc13983c900fe097c237407f88ca01462ba803280870754019804300a201fc188811a80a301040e88147006602fc13982fd00a102fe0e884b704020744020818506ca12dc258807d010200640358002808707440ea80410066010c08d801f00fe145426083a700a1010e02081d1028e01f40198043017e06140c080510a56043417e8081048209ca05fc043008207440a381d500fa00cc030806500fe01e4089827b01e203ec0bf80bf04da033c11f82ed020608f41b482d1079a0d2c1e2410384ea0aca067c0cf0005010e02081d1028e075401983a705ca0144032807f00f2044c07880fb02fe0bbc05f826d079a040c1b58395072e010c104410386ea0f1411382b2817f06942334051828e0d0c0c083cd01e209b423c847708ce11c41c28253096901060208051022601ec0bd80bf0101037e245857508d902fe0af8598816f06641e640ab84e20c42028c4ad017e0104032808100a20d9c0a9838e808305840af859c806703fc0c480330226006400f8537020500ce0c48033003e04441d88102806702dc01680dd01fe0d3406f82a90172061c0ce81b900c2010407182d7055e0cf41a78207063e0c840b68033015505e626c843c81570bd41818029007606840bc8549015505e6077848a80670aa41a68033047215020b6c23107c903be1d982df0712150a020c0ff01be02e415481b9069a061c030819d016e033417a8303005203740c4803b047606f4001800d0016039c00b821501de0cf41aa816d090e010421e416d82da0ca41d98389081505b6237820f083903be066808b005203fc1a6823b066a0c0416a80ef0672087c16282c107560bd41818029007606840aac2e30916))) (q (q (ReplayFast.packedGroup 6 0x240108011008e013a021c00900420054012804308a6004402384ff08610096004802101c203fc074801100c2016c034802480130084004802f814a0042004c4010042005400480f301d201e4072801101920c842b1834d01c203d4044802f03d50026004845280870024010402f8086033a010c021005e118a01ac0f5006a03ac02bc0c5041100be200801500a10086210840101c2056c151843308b60d44112808f008e0dd401781650006015c07b8283053e0a4410485050041023e1ce81f480ff03a407080e301860c7c047807e811b030c04680ce810b159403b407989ce0c940714025819e082403c8024807f02f401f4017802e00fa016c0850059003e007803e8043008401f40f78af600fa002c005007d0046008803e8017002c01f406180c200fa043c087007d00be017803e804f009c01f40f5856e00fa052c0a5007d03ce13c803e806b00d401f40ef85f600fa014c029007d03b612c803e803b007401f40eb83b200fa074c317007d039e1da803e81cb0f4c01f40e3868a00fa070c2cf007d037e1bf803e81b70df401f40d9825e00fa06bc387007d03561db803e811b023401f40d386b600fa068c1e5007d033e2c2803e819b0c2c01f40c98ab600fa063c4f5007d0316197803e81870bac01f40b181ca00fa04ec08501c101e603c803e812b0ccc01f408f83c200fa044c2e7007d0096176803e801300fc0048024810b0b6c01f405f812a10ca02dc06d05aa027c17c404f89fe0ffa026c06d009e027c058403b891a069c02d402d88da121418d82cf005a07a423f803b004600a4216805f0636013201dc46d080a02741bc80dd002a114c01d8168805b121423680f101fe10b4042847f005a030c07f842d01fa03c40058023092e016404480c1011d02260008453018a0222061c0ff085a03f407880c30016008c0648270818703fc21680f1005b00b42024085890a005c04282630139021607f842d059e03e404280f107ea0dda042c22d04b2000a02fc27102ae05ac02480c704ae020a00bc085002d013600580230002030c2298591056a045c256855b009a017a064c00108a6164424b80590485030e16780fd03d211fc2b7806d00ea0ed201dc15902ae110401d842c817f014c12d40bd864a0cac03082e881770eb41e740b9875a0c7205bc3ad069d02d61dd846481670efc23240b1877a1192055c2b108c902861e48464813f0d1c232407586921192039c3b908c901b61ac846480d30e5c232404f872a1192023c39908c9010e0b08046801f02940074031873606c2010c2d100d9006e02e84588017002c0274015802a006c2468074802b01cc0218193002a11940d18432802b00541498459052e00fc1e3803100420f84034820880eb0194231407380ca010e00d8462802b02cc00d803f05b60a4c22c80b5013e12840a280a10946126403a80730842118c0218015042e0042050c4a1033a027c0a280b5029602cc00d803f052611640e28049015601941e5806101620a0c09c846d057a02841ed83dd051102c615d82bf054e11b409d8390815b0aac232403f807e097422f403f88be019401f84628157119405a854700ca1022053c3c708c9000622c80a701560eb400080ad016e08dc210816706be14342c0848f01620e2a05bc065015d02b6000849b084100060568459052610041288000815f029c23140ad814e118c22c80650a1a0ae411a40ab80ba1192053c459050a08d2047c15707860fb200dc0ab007e117c1498459073a029c1958565073e0e8c2328383050e023c1f7817100220fac184801a8157052c053c09500d610ca04ac1590319024612a845a80fb089c136828b048d01b603e8094808f01b4112827d04ee011c12081a8801f003c14c408b855a029a033c0c104ce019a042c1df0375013e0ed830d009e08a429e401786a2005a012c3d303d6093c000802480230f4c18b82cf042213d4008401f8182022c042801f09e5018e06c8090802f005c031800280d30c94155806881530004212409d880a0a4c23b408185b20204191409788460a4c1fe4007800e103a04ac0ed081d024e1d0840e812304ac094408f8256067a046c38d081d021e08f840e81030484207407f82560cea03ec331081d01ee0a7840e80f30cdc2074077832a103a037c2d901ea049406d406b8322103a005c36f035a100a004c00b001101a60a4850d091a02bc0ce82cb06c208542b04011844a08a41fc81eb0ab60042032c19b081d0186074840e80b713e41a94025862a03fc0124055817a0322028c1990889010e1c980a5087901061c4822a807f0c9c18782dc807b03041634039844a0984123403584d605ba019c175010100c61e38582805f0b4c0b18374805b016c24b4027814a0dca005c0ff0632002a004c34d01fe00240c14021878e0a6c263401b85e20bcc09880f2802f0c64134401185a60e42007c32f0139003606581d6801706dc28884ad0041000622d800b08b601a41c084bd0006116c034809708b6003c132800d000201c40df801b08c9003e006800f015e163c000400f801a116c03480890a42008c00f8537017203ec07f8031015a07b41fb400d88b601a40c080fb07020db425e80ba8003116c1c08069097a0004001800b880e03ec0064001800201a400c800b005a00bc07d8141026a044c08c80dd01d60c0c170844e801b) (ReplayFast.packedGroup 5 0x2e02e800a800b0d04002401186120012007c06b00be118a005c4590007002c0298015000a002c009829500fa09b412680cf001e029c123853f00220f440698003014a001c058806f003e02e41f38081024e05240a881c8802b00141848015002e004c14b4017800a002c00e8457002601f413683d501a600e4126853f000602a406780b103e609440378215054e00f200ac4630936037400982970016055c009807d04da0f54069824d0a7e000c067806f01820fb4293805e8027002c002801d04190036099800480171004004c015000f1114003819908c5001e0c7805e800b001c0048005004600a2004c0090131001e005800700260034053801900da029407080210326005c0e1802b014602ac05a809f04120a3404582cb059208bc11080ed03f2000c05880d48033029404a827e802f029c03680a501660134056820880270034004801a801b0664003c017000e00b4038800d08c6111421081490656115c189850d028600ea006c07100d6057422b831302d2027400983d707d1001e00580070042015403680170142063c012807702ba00bc216816b0092019c0f580d701e205cc0bb819d00b2149400640078012006c00b80e90012002c07080cb031e0094003842d088206bc251849b00920374020803300320332003c56501d20024070807b00c2001c06840178016009c010802d04e2008c00b842100aa055c0b5804901060164048402d8012116404b8157005900960c7815d004a00b60258400804f0024013801b80361112013c1f1010a00b2005c00b00120004222402180da01d4010402580121162005c199015e002601a800b004a00240f5806d01c203a417b809f004e033c06f80950411009e01a806d0016038407480c7001200940f580d701f20fe401382f7067a00c40018045050201cc023832500a205241ab831308ad00260048213001500d60058043006a013c0f58009052a09b406983d101c203a401f801101c6036c0de8088807f03a4103800301de03e4058803e809f00240058295017d010e2cd800b0012010c05280e9017603640278209018a0a841d5404f851e02fa023c0310016029407083ab0a720a74104809f009a018c19140438332002a01fc0b7026e0452018c0870015008607e80e6801700c40108463001600be19580428017011c03680e101d2031c005807f01620fe40ee83748017038417b80090016031c1ec802f03d500c6231802100620384074803f00871254219403180da038407480c700c2024c0468031000500be0ee83de804300240108005004b002c004402183ea1082004c021005e0022008c09500ad00260218025080a)) (q (ReplayFast.packedGroup 1 0x524000800b0006029c052801105360eac19281c9039a0d5c1ae809b000a004a004c0650007001c000800f08c60024006400180060002009c009006d) (ReplayFast.packedGroup 0 0x70012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479355 : (runProg 5 (evenMask 217) (s2479355,get4 s2479355 0) p2479355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u120 := (R u56 Z2859 56)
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
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479355 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z1868,(R u33 Z3946 33),(R u65 Z22 65)⟩,⟨(R Z593 u92 92),Z2325,Z4146,(R Z593 u92 92)⟩,⟨Z958,Z2646,Z958,Z958⟩,⟨(R Z1388 u92 92),(R u121 Z3041 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z2060 u103 103) u120 120),(R u33 Z4036 33),(R u84 Z186 84)⟩,⟨(R u7 Z725 7),(R u78 Z2374 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1056,(R u101 Z2740 101),Z1056,Z1056⟩,⟨Z1556,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1556,Z1556⟩⟩,⟨⟨(R u71 Z368 71),Z2158,Z4063,(R u71 Z368 71)⟩,⟨Z791,Z2472,Z791,Z791⟩,⟨Z1182,(R u56 Z2813 56),Z1182,Z1182⟩,⟨Z1598,Z3261,Z1598,Z1598⟩⟩,⟨⟨Z522,Z2250,(R u33 Z4093 33),Z522⟩,⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u121 Z1277 121),(R u121 Z2935 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1755,Z3390,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4000,(R u65 Z65 65)⟩,⟨(R Z597 u92 92),(R (R (R Z2354 u14 14) u38 38) u45 45),Z4160,(R Z597 u92 92)⟩,⟨(R u84 Z1000 84),(R u60 (R u56 Z2652 56) 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1392 u92 92),(R u57 Z3118 57),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z2100 121),Z4044,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z746 71),Z2388,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1070 u69 69),(R u56 Z2766 56),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1560,(R u94 Z3200 94),Z1560,Z1560⟩⟩,⟨⟨Z440,(R Z2167 u122 122),Z4070,Z440⟩,⟨(R u78 Z799 78),Z2484,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u56 Z1197 56),Z2850,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3300,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z529,Z2258,Z4106,Z529⟩,⟨(R u84 Z903 84),(R Z2589 u122 122),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2939 121),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1799,Z3495,Z1799,Z1799⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1938 101),Z4005,Z141⟩,⟨(R Z651 u69 69),(R u78 Z2362 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1012 84),(R u56 Z2659 56),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R u121 Z3137 121),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2112 u97 97),Z4050,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z768,Z2418,Z768,Z768⟩,⟨(R u7 Z1148 7),Z2786,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1568,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1568,Z1568⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4074,(R u78 Z477 78)⟩,⟨Z803,(R u121 Z2519 121),Z803,Z803⟩,⟨(R u84 Z1220 84),(R (R Z2857 u103 103) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u94 Z1636 94),(R (R Z3316 u120 120) u124 124),(R u94 Z1636 94),(R u94 Z1636 94)⟩⟩,⟨⟨Z546,Z2267,Z4132,Z546⟩,⟨Z917,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z917,Z917⟩,⟨Z1341,(R u121 Z2943 121),Z1341,Z1341⟩,⟨Z1818,Z3756,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z2050,Z4011,(R u84 Z181 84)⟩,⟨(R u7 Z710 7),Z2369,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u84 Z2683 84),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R u121 Z3144 121),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩⟩,⟨⟨(R u71 Z361 71),Z2144,Z4057,(R u71 Z361 71)⟩,⟨(R Z780 u14 14),Z2439,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z1169 71),(R Z2802 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1586,Z3245,Z1586,Z1586⟩⟩,⟨⟨Z493,Z2219,(R u33 Z4085 33),Z493⟩,⟨(R u65 Z854 65),(R u121 Z2532 121),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1750,Z3382,Z1750,Z1750⟩⟩,⟨⟨Z576,(R u101 Z2316 101),Z4139,Z576⟩,⟨(R u84 Z947 84),Z2642,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1379,(R u121 Z3037 121),Z1379,Z1379⟩,⟨Z1855,Z3868,Z1855,Z1855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u101 Z1891 101),Z3951,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z594,Z2329,Z4152,Z594⟩,⟨Z961,Z2647,Z961,Z961⟩,⟨(R Z1389 u92 92),Z3105,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z2061 u103 103) u120 120),Z4041,(R u84 Z187 84)⟩,⟨(R u71 Z739 71),(R u78 Z2375 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1060,Z2748,Z1060,Z1060⟩,⟨Z1557,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1557,Z1557⟩⟩,⟨⟨Z386,Z2161,Z4064,Z386⟩,⟨(R u78 Z795 78),Z2475,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1184,(R u56 Z2815 56),Z1184,Z1184⟩,⟨Z1600,Z3262,Z1600,Z1600⟩⟩,⟨⟨Z523,Z2251,(R u33 Z4099 33),Z523⟩,⟨(R u84 Z891 84),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z1279 121),(R u121 Z2936 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1758,Z3425,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1933 101),Z4001,(R u65 Z67 65)⟩,⟨(R Z598 u92 92),Z2356,Z4167,(R Z598 u92 92)⟩,⟨(R u84 Z1002 84),(R u56 Z2653 56),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1470 u30 30) u157 157),(R (R Z3129 u45 45) u53 53),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2102 121),Z4045,(R u71 Z320 71)⟩,⟨(R u71 Z748 71),Z2411,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1076,(R u56 Z2768 56),Z1076,Z1076⟩,⟨Z1562,(R Z3205 u122 122),Z1562,Z1562⟩⟩,⟨⟨(R u26 Z456 26),(R Z2168 u122 122),Z4071,(R u26 Z456 26)⟩,⟨(R u78 Z800 78),Z2485,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u56 Z1202 56),(R (R Z2853 u103 103) u120 120),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3306,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z531,Z2260,Z4108,Z531⟩,⟨(R u84 Z906 84),(R Z2591 u122 122),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2940 121),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3501,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u101 Z1939 101),Z4008,(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨(R u94 (R u78 Z697 78) 94),(R u78 Z2365 78),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u60 (R u56 Z2664 56) 60),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u121 Z3138 121),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩⟩,⟨⟨(R u7 Z341 7),Z2117,(R u33 Z4051 33),(R u7 Z341 7)⟩,⟨Z775,(R Z2430 u103 103),Z775,Z775⟩,⟨(R u7 Z1149 7),Z2796,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1580,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1580,Z1580⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4077,(R u78 Z479 78)⟩,⟨(R u65 Z840 65),(R u121 Z2523 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u84 Z1225 84),(R u56 Z2863 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1641,Z3328,Z1641,Z1641⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z2270 u124 124),Z4134,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2944 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3823,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨Z182,Z2052,Z4015,Z182⟩,⟨(R u7 Z713 7),(R u78 Z2371 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u84 Z2689 84),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R u121 Z3150 121),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩⟩,⟨⟨(R u71 Z364 71),Z2145,Z4058,(R u71 Z364 71)⟩,⟨(R u78 Z785 78),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u71 Z1172 71),(R Z2803 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1590,Z3258,Z1590,Z1590⟩⟩,⟨⟨Z503,Z2220,(R u33 Z4087 33),Z503⟩,⟨Z859,Z2541,Z859,Z859⟩,⟨(R u57 Z1248 57),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1752,Z3384,Z1752,Z1752⟩⟩,⟨⟨Z577,(R u101 Z2317 101),Z4141,Z577⟩,⟨(R u84 Z948 84),Z2643,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1381,(R u121 Z3038 121),Z1381,Z1381⟩,⟨Z1861,Z3872,Z1861,Z1861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u101 Z1892 101),Z3958,(R u65 Z63 65)⟩,⟨(R Z595 u92 92),Z2341,Z4156,(R Z595 u92 92)⟩,⟨(R u84 Z997 84),(R u60 Z2649 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1390 u92 92),(R u57 Z3106 57),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z2093 121),Z4042,(R Z189 u67 67)⟩,⟨(R u71 Z742 71),Z2376,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1062,Z2753,Z1062,Z1062⟩,⟨Z1558,(R u94 Z3193 94),Z1558,Z1558⟩⟩,⟨⟨(R u65 Z430 65),(R Z2164 u122 122),(R u33 Z4065 33),(R u65 Z430 65)⟩,⟨(R u78 Z796 78),Z2478,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u56 Z1191 56),Z2824,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1606,Z3263,Z1606,Z1606⟩⟩,⟨⟨Z525,Z2253,(R u33 Z4101 33),Z525⟩,⟨(R u84 Z894 84),Z2568,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z1280 121),(R u121 Z2937 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1760 u97 97),Z3427,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1936 101),Z4002,(R u65 Z69 65)⟩,⟨(R u78 Z626 78),Z2358,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1006 84),(R u60 Z2655 60),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u94 Z1475 94),(R u121 Z3132 121),(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z2106 121),Z4048,(R u71 Z321 71)⟩,⟨(R u71 Z751 71),Z2412,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1119 94),Z2771,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1563,Z3211,Z1563,Z1563⟩⟩,⟨⟨(R u78 Z467 78),(R Z2169 u122 122),Z4072,(R u78 Z467 78)⟩,⟨Z801,Z2487,Z801,Z801⟩,⟨(R u84 Z1213 84),(R (R Z2855 u103 103) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z3311 u120 120) u124 124),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z535,Z2262,Z4112,Z535⟩,⟨Z909,(R Z2592 u122 122),Z909,Z909⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u121 Z2941 121),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3743,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z2011,Z4009,(R (R (R Z164 u2 2) u3 3) u20 20)⟩,⟨(R u78 Z700 78),Z2367,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2676,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u121 Z3142 121),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4053,(R u7 Z342 7)⟩,⟨Z777,(R Z2432 u103 103),Z777,Z777⟩,⟨(R u71 Z1163 71),Z2797,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1584,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1584,Z1584⟩⟩,⟨⟨Z481,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z4078,Z481⟩,⟨(R u65 Z843 65),(R u121 Z2525 121),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1235,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1235,Z1235⟩,⟨(R u94 Z1647 94),Z3351,(R u94 Z1647 94),(R u94 Z1647 94)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z2304 101),Z4135,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z944 84),(R (R (R Z2619 u35 35) u59 59) u179 179),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R u121 Z2945 121) u122 122),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3854,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z2055,Z4016,(R u84 Z183 84)⟩,⟨(R u7 Z714 7),Z2372,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1050,(R (R Z2694 u120 120) u124 124),Z1050,Z1050⟩,⟨Z1553,Z3158,Z1553,Z1553⟩⟩,⟨⟨(R u71 Z365 71),Z2150,Z4059,(R u71 Z365 71)⟩,⟨(R u78 Z788 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u71 Z1175 71),Z2806,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1591,Z3259,Z1591,Z1591⟩⟩,⟨⟨(R (R Z514 u3 3) u9 9),Z2221,(R u33 Z4089 33),(R (R Z514 u3 3) u9 9)⟩,⟨Z864,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z864,Z864⟩,⟨(R u121 Z1274 121),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1753,Z3385,Z1753,Z1753⟩⟩,⟨⟨Z579,(R u101 Z2320 101),Z4142,Z579⟩,⟨(R u84 Z950 84),Z2644,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1384,(R u121 Z3039 121),Z1384,Z1384⟩,⟨Z1866,Z3943,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u101 Z1901 101),Z3959,(R u65 Z64 65)⟩,⟨(R Z596 u92 92),(R (R (R Z2351 u14 14) u38 38) u45 45),Z4157,(R Z596 u92 92)⟩,⟨(R u84 Z999 84),Z2650,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1391 u92 92),(R u57 Z3112 57),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z2096 121),Z4043,(R u78 Z284 78)⟩,⟨(R u71 Z745 71),Z2382,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1067,(R u56 Z2764 56),Z1067,Z1067⟩,⟨Z1559,(R u94 Z3199 94),Z1559,Z1559⟩⟩,⟨⟨Z436,(R Z2166 u122 122),Z4067,Z436⟩,⟨(R u78 Z797 78),Z2483,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1196,Z2843,Z1196,Z1196⟩,⟨Z1614,Z3293,Z1614,Z1614⟩⟩,⟨⟨Z526,Z2256,Z4105,Z526⟩,⟨(R u84 Z902 84),(R Z2588 u122 122),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u26 Z1296 26),(R u121 Z2938 121),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z1763 u97 97),Z3469,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1937 101),(R u33 Z4003 33),(R u65 Z71 65)⟩,⟨(R u78 Z631 78),Z2361,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1009 84),(R u60 (R u56 Z2658 56) 60),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R u121 Z3136 121),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2109 121),Z4049,(R u71 Z330 71)⟩,⟨Z758,Z2414,Z758,Z758⟩,⟨(R u7 Z1135 7),Z2784,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1566,Z3231,Z1566,Z1566⟩⟩,⟨⟨Z470,Z2170,Z4073,Z470⟩,⟨Z802,(R u121 Z2516 121),Z802,Z802⟩,⟨(R u84 Z1219 84),(R (R Z2856 u103 103) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u94 Z1634 94),(R (R Z3315 u120 120) u124 124),(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩,⟨⟨Z538,Z2264,Z4113,Z538⟩,⟨(R Z915 u90 90),Z2594,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2942 121),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3745,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u56 Z2028 56),Z4010,(R u84 Z179 84)⟩,⟨(R u7 Z707 7),(R u78 Z2368 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u84 Z2677 84),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u94 Z1541 94),(R u121 Z3143 121),(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z4056,(R u7 Z343 7)⟩,⟨Z778,Z2435,Z778,Z778⟩,⟨(R u71 Z1165 71),Z2798,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1585,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1585,Z1585⟩⟩,⟨⟨(R u78 Z484 78),Z2218,(R u33 Z4079 33),(R u78 Z484 78)⟩,⟨(R u65 Z845 65),(R u121 Z2529 121),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z1657 u92 92),Z3357,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z573,(R u101 Z2313 101),Z4138,Z573⟩,⟨(R u84 Z945 84),Z2641,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z3036 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u164 164),Z3866,(R (R (R Z1843 u35 35) u44 44) u164 164),(R (R (R Z1843 u35 35) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z2058 u103 103) u120 120),Z4034,(R u84 Z184 84)⟩,⟨(R u7 Z722 7),(R u78 Z2373 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1054,(R u101 Z2729 101),Z1054,Z1054⟩,⟨Z1554,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z366 71),Z2154,Z4060,(R u71 Z366 71)⟩,⟨Z790,(R (R (R Z2461 u44 44) u64 64) u176 176),Z790,Z790⟩,⟨Z1177,(R u56 Z2811 56),Z1177,Z1177⟩,⟨Z1597,Z3260,Z1597,Z1597⟩⟩,⟨⟨Z520,Z2222,(R u33 Z4091 33),Z520⟩,⟨(R u26 Z882 26),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z1276 121),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1754,Z3386,Z1754,Z1754⟩⟩,⟨⟨Z581,(R u101 Z2322 101),Z4145,Z581⟩,⟨(R u84 Z952 84),Z2645,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1387,(R u121 Z3040 121),Z1387,Z1387⟩,⟨Z1867,Z3944,Z1867,Z1867⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479355 ok2479355)
