import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (lf 3422855203) (lf 7896134315035445444742) (lf 57731273269289)) (node (node (lf 95117487743109) (lf 13422420040) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 6510223437) (lf 7449747505)) (node (lf 10537312403) (lf 106114751733905) (lf 1008925627905540248) (lf 141304358756543)) (node (lf 86322065875085) (lf 12953575583) (lf 1153045214162190496) (lf 3342663))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 6778298373) (lf 128107668906181) (lf 128108407095464)) (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 1522266157846519826) (lf 549504032302579762)) (node (lf 118209782161559) (lf 3355738132) (lf 12839492374438441861196) (lf 3195139)) (node (lf 12819112095) (lf 35738356162593) (lf 59930162520101) (lf 3293533))) (node (node (node (lf 1368199) (lf 16912842876) (lf 1368199) (lf 1368199)) (lf 1324114368627269666) (lf 1794253) (lf 7315693645)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 1761367) (lf 17114783959)) (node (lf 88520954929301) (lf 9076653868811560468630) (lf 140202833862875) (lf 3293455)) (node (lf 18143888220177) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 1491079))) (node (node (node (lf 110510650499205) (lf 13893107776) (lf 110510650499205) (lf 110510650499205)) (lf 22542605918217) (lf 15906513101) (lf 7449960551)) (node (lf 10403111059) (lf 8781505959783715651750) (lf 5973401673) (lf 141304224653501)) (node (lf 1269787) (lf 16980123837) (lf 436900847076180000) (lf 3227943)) (node (lf 123705863954585) (lf 125907840344261) (lf 9076870068535266394310) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 44535120453701) (lf 7047258185)) (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 6510223377) (lf 60480388137008)) (node (lf 10537312389) (lf 1466419) (lf 8255152219) (lf 1153061708313116862)) (node (lf 846764701413228684) (lf 140200686117047) (lf 6778806307) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 138549740404776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125905692565667) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 103915460059301) (lf 14698602707) (lf 1859795)) (node (lf 6715326495144419672198) (lf 135802505339063) (lf 53332690034775) (lf 3285391)) (node (lf 14966579355) (lf 4362469408) (lf 468429893160960036) (lf 3309923))) (node (node (node (lf 22541666164741) (lf 13423263816) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 1794243) (lf 139104127639781)) (node (lf 14026940553) (lf 7449485359) (lf 4353827965996922093590) (lf 16577650871)) (node (lf 88520954929289) (lf 106115288604825) (lf 140202699612319) (lf 3326229)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 61029808136231) (lf 1105999))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 468396903785332744) (lf 1695823) (lf 8523735087)) (node (lf 7748434236364146507923) (lf 4362477615) (lf 53332287234073) (lf 16980476092)) (node (lf 10537361555) (lf 106115557073053) (lf 123710025179297) (lf 3244351)) (node (lf 123705863938201) (lf 125907571875973) (lf 9076870068535266164902) (lf 13892780056)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 8338730055520019054755) (lf 3837319128084159971396) (lf 7047028777)) (node (node (lf 918828892453707908) (lf 14362001487) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204361732267) (lf 123709085556881) (lf 974947)) (node (lf 47830836387863) (lf 12282388643) (lf 122060489244826) (lf 141304358772929)) (node (lf 2214846487) (lf 12819292319) (lf 15504023779) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1597612) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 130304007577741) (lf 14564352149) (lf 2023543)) (node (lf 1253401) (lf 105015642742935) (lf 53332690001951) (lf 3211529)) (node (lf 8191210140627843104918) (lf 141300197744817) (lf 130307497681093) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 15033876576) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427555) (lf 1679437) (lf 139104127590573)) (node (lf 7674638256168252833928) (lf 12819243183) (lf 8191327264458147414166) (lf 8523833451)) (node (lf 119307280490633) (lf 12013887643) (lf 9371950412022486253726) (lf 3326231)) (node (lf 53330676293657) (lf 1728707) (lf 4353927054535982366758) (lf 15301927012))) (node (node (node (lf 6198790635083801870468) (lf 1597519) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 909391) (lf 140203773485287)) (node (lf 1946329107) (lf 4362477585) (lf 14564384969) (lf 69826438225983)) (node (lf 14698143899) (lf 1135012671898615964) (lf 123709622460577) (lf 3350935)) (node (lf 106113677861009) (lf 15369543813) (lf 7047274597) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778298403) (lf 3837319128084159954952) (lf 128108608430249)) (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 11745452195) (lf 1008921229322190992) (lf 1007667)) (node (lf 100615582834835) (lf 3422855189) (lf 68725987057741) (lf 141304291655872)) (node (lf 6375596055) (lf 140200551833775) (lf 15504007331) (lf 3178845))) (node (node (node (lf 13221798021) (lf 14362706006) (lf 13221798021) (lf 13221798021)) (lf 25841275035683) (lf 876623) (lf 7315742821)) (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486564) (lf 14497235092) (lf 8523800679)) (node (lf 396334361072549908) (lf 9076653869361651925158) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 53328528793629) (lf 141300197728417) (lf 1062977070778040516) (lf 10201653272))) (node (node (node (lf 9740205143287027277828) (lf 17047142526) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8486285992611741450374) (lf 6241755205) (lf 1135037413930598572)) (node (lf 3422740499) (lf 16040452267) (lf 9076798001593970114710) (lf 68727664902236)) (node (lf 7969822190145161576596) (lf 103366039781530) (lf 53332690018337) (lf 3178789)) (node (lf 88521357631641) (lf 55530236715013) (lf 128108608413863) (lf 85772107743256))) (node (node (node (lf 7379454317793767399558) (lf 15302418532) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104447402121) (lf 1958095) (lf 1144045712696787118)) (node (lf 1946329093) (lf 106114751783081) (lf 15101272265) (lf 572024230268092478)) (node (lf 51129505521685) (lf 1432179870104141854) (lf 1013431976446263456) (lf 3342661)) (node (lf 8265006124671624773776) (lf 1468220762757857351) (lf 7047274569) (lf 11544002588))))) (node (node (node (node (node (lf 286739) (lf 10469629980) (lf 286739) (lf 286739)) (lf 6644080675) (lf 8486430125394151096454) (lf 860261)) (node (node (lf 95118293082253) (lf 13893173320) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 6510223433) (lf 7315726385)) (node (lf 86321931657349) (lf 797232803100295312) (lf 1794139) (lf 1153061708850118878)) (node (lf 103914654638229) (lf 17114341567) (lf 1859683) (lf 3162443))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 10773348921001831055364) (lf 128106595131529) (lf 1925227)) (node (node (lf 1695889) (lf 16913129596) (lf 1695889) (lf 1695889)) (lf 103915728511147) (lf 1761491) (lf 2023651)) (node (lf 100615985488019) (lf 3355738132) (lf 12839366271999406604316) (lf 3227907)) (node (lf 14966595743) (lf 4362584112) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 1630343) (lf 17047060606) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 1925325) (lf 8389501005)) (node (node (lf 11879456909) (lf 139653412798566) (lf 11879456909) (lf 11879456909)) (lf 1433647) (lf 52232641372183) (lf 17114783927)) (node (lf 84122774184073) (lf 106115288719529) (lf 140202833862871) (lf 3326223)) (node (lf 35736342732825) (lf 9445602264933595545776) (lf 1892455) (lf 12886007872))) (node (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 15906480325) (lf 8523735147)) (node (lf 12013723795) (lf 1450033) (lf 48934106505241) (lf 17181941996)) (node (lf 87421711769747) (lf 12684992669) (lf 436900846807679008) (lf 3326247)) (node (lf 123708011454623) (lf 112713432342661) (lf 9076870068535266394278) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 44535120453641) (lf 7047258153)) (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 101553310987325458780586000) (lf 60480119504944)) (node (lf 702645114753925252) (lf 417827) (lf 14967070931) (lf 1148553160883421374)) (node (lf 846763051944411276) (lf 140200686117039) (lf 7181492323) (lf 3293515))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 8560226109437932765320) (lf 4501501009324950700074)) (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 14430134419) (lf 1859763)) (node (lf 7895918115861830975622) (lf 135802102669463) (lf 69825498701915) (lf 3326211)) (node (lf 12819095703) (lf 106115691421873) (lf 486444291670442020) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 1491023) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 1925315) (lf 130307900350637)) (node (lf 11879587985) (lf 4228243495) (lf 4353854988144777674774) (lf 8523849851)) (node (lf 119307817394327) (lf 105565532897432) (lf 140202699579551) (lf 3211543)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 4353927054535982596166) (lf 1695879))) (node (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372936) (lf 663631) (lf 69826438324327)) (node (lf 1220629) (lf 35737416572945) (lf 6510288921) (lf 2089087)) (node (lf 120407060603027) (lf 139101174472877) (lf 141302345490641) (lf 3277119)) (node (lf 106113677893777) (lf 15369609413) (lf 9076870067985174806694) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 11544100904) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 3837283095438648967176) (lf 7047028777)) (node (node (lf 253969) (lf 14362992726) (lf 253969) (lf 253969)) (lf 11611234467) (lf 123709085524113) (lf 974899)) (node (lf 1252017190694215698) (lf 12282388627) (lf 68725987057755) (lf 141304224555201)) (node (lf 4228128799) (lf 17114325175) (lf 15772459235) (lf 3244369))) (node (node (node (lf 13221601413) (lf 13423181896) (lf 13221601413) (lf 13221601413)) (lf 774711505958748292) (lf 647245) (lf 15772442795)) (node (node (lf 2214731785) (lf 125359358771296) (lf 2214731785) (lf 2214731785)) (lf 130304812884133) (lf 14161584277) (lf 1040503)) (node (lf 13745439023113) (lf 135802505322663) (lf 69825498701855) (lf 3227913)) (node (lf 1318945) (lf 141300197744801) (lf 125909316706469) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 15302312036) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 5436448837) (lf 130307497500845)) (node (lf 1204243) (lf 16040468655) (lf 9076798002144061571222) (lf 8523833435)) (node (lf 119309428072601) (lf 104466222563498) (lf 1843297) (lf 3178785)) (node (lf 53330676293649) (lf 1859779) (lf 4353927053985891008550) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 1695939) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402149) (lf 1712335) (lf 140203773452463)) (node (lf 15944596496389) (lf 11215908654132681310224) (lf 14564384921) (lf 572024230805094494)) (node (lf 14698111123) (lf 1564735) (lf 141302345441441) (lf 3178821)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 57731273498697) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 129204361715875) (lf 1728595) (lf 811091)) (node (lf 118207768879251) (lf 3355738132) (lf 53332555702301) (lf 141304157438144)) (node (lf 6375858207) (lf 140200551833759) (lf 15772442787) (lf 3195229))) (node (node (node (lf 7231862348606289805445) (lf 15033794656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 1486246157188972620) (lf 8389501035)) (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 118761350267028) (lf 8523800663)) (node (lf 396330512580509704) (lf 9076653869361651925142) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 35736342749209) (lf 106115288670369) (lf 1062977070778040484) (lf 10470088732))) (node (node (node (lf 9740205152083120300036) (lf 13087801408) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8486322024707295297670) (lf 7315497029) (lf 1067481769849749676)) (node (lf 10134659219) (lf 12819226791) (lf 1777753) (lf 8389607532)) (node (lf 7969822186296669536392) (lf 104465551409306) (lf 53332689952801) (lf 3227941)) (node (lf 106113677910173) (lf 1459208065542299652) (lf 131407143526567) (lf 92369177608216))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 128104984289445) (lf 1712209) (lf 1144045712428351662)) (node (lf 10182728842672787832836) (lf 106114751766697) (lf 15101272217) (lf 572022031244836926)) (node (lf 3394345040695296950284) (lf 1432213954964602910) (lf 1153045214564909216) (lf 3162439)) (node (lf 8265006124671624741008) (lf 1468229558850879559) (lf 7047274537) (lf 12215091228))))) (node (node (node (node (node (lf 141839281831940) (lf 13892812828) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 53331750363153) (lf 7315529777)) (node (lf 10537345173) (lf 864788446912544912) (lf 6376104027) (lf 1153061708850118846)) (node (lf 6936696433977169445004) (lf 106115691372719) (lf 6913040483) (lf 3195211))) (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 128107668906121) (lf 7449976939)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 1794259) (lf 2023635)) (node (lf 118209782145171) (lf 294932) (lf 12839492372788972978204) (lf 3252619)) (node (lf 10671579287) (lf 4362584096) (lf 486445941139456068) (lf 3277151))) (node (node (node (lf 1122313) (lf 12886392896) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 1794255) (lf 68726792429645)) (node (node (lf 10805715081) (lf 139654889193596) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 4353854988144777773126) (lf 16577781975)) (node (lf 101715094462613) (lf 106115288719513) (lf 140202833862815) (lf 3178773)) (node (lf 53328528777241) (lf 9445602264933595545760) (lf 61029808365639) (lf 1597575))) (node (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 13758931085) (lf 8523735143)) (node (lf 12013756563) (lf 35737416622121) (lf 5973401625) (lf 140754468831420)) (node (lf 10671595675) (lf 16980091053) (lf 436899747296051232) (lf 3178801)) (node (lf 88521223381137) (lf 15369576645) (lf 8781695141208057757862) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 15235080355) (lf 57729259986953) (lf 860233)) (node (node (lf 112711552966797) (lf 138551887888456) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664867) (lf 123709085556937) (lf 59380607877168)) (node (lf 1237015) (lf 417811) (lf 14967070875) (lf 141304359002337)) (node (lf 846764701413179532) (lf 140200686117023) (lf 6913024035) (lf 3342667))) (node (node (node (lf 11074084997) (lf 1491116) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 130303739125901) (lf 14698569875) (lf 1728691)) (node (lf 7896026205551489900678) (lf 105015642841255) (lf 53332690034719) (lf 3350935)) (node (lf 14966579351) (lf 141300197744829) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 1695926) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 1925339) (lf 139104127639725)) (node (lf 14027071633) (lf 7449468967) (lf 122610110881943) (lf 8389615723)) (node (lf 119307280507017) (lf 101717040758936) (lf 8265145767599913156766) (lf 3227927)) (node (lf 35736342700049) (lf 1614019) (lf 4353927054535982596134) (lf 14362402902))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277356552) (lf 647239) (lf 69826438291503)) (node (lf 15944596496403) (lf 4362477609) (lf 5973286937) (lf 69827243663455)) (node (lf 14698127515) (lf 139101174472861) (lf 141302345490593) (lf 3309887)) (node (lf 123705863938193) (lf 13758931077) (lf 1908841) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 12215189544) (lf 1597587) (lf 1597587)) (lf 2751766563) (lf 3837319124235667931144) (lf 128108608659657)) (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 1008921229322191048) (lf 1007715)) (node (lf 1252047977422446610) (lf 1466531) (lf 53332555816989) (lf 141304291885280)) (node (lf 6375612447) (lf 17114325167) (lf 15369789603) (lf 3342673))) (node (node (node (lf 11074183301) (lf 1409103) (lf 11074183301) (lf 11074183301)) (lf 1026913085091496068) (lf 745549) (lf 1071986469458690218)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 14564237461) (lf 974951)) (node (lf 18143619751945) (lf 135801968320663) (lf 69825364451415) (lf 3326217)) (node (lf 18144022470681) (lf 141300197728441) (lf 130307766132933) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 15436529766) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 6241787981) (lf 139104127393965)) (node (lf 1543675923) (lf 11745452199) (lf 9076770979996205891734) (lf 2072701)) (node (lf 6789122479188201341064) (lf 104466222563482) (lf 53332690051153) (lf 3244321)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 131407277777123) (lf 16912539772))) (node (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121824393) (lf 1695943) (lf 1144045712696983758)) (node (lf 1946361877) (lf 97318524526761) (lf 123709622509721) (lf 572024230805094462)) (node (lf 981871590655615122) (lf 69823350956079) (lf 141302345375905) (lf 3195205)) (node (lf 123708011454617) (lf 1630279) (lf 57731273498665) (lf 139648178307096)))) (node (node (node (node (lf 1409359877) (lf 11274936360) (lf 1409359877) (lf 1409359877)) (lf 6778331173) (lf 119310502125765) (lf 128108541542600)) (node (node (lf 1216014783430770704) (lf 15435874383) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 15771984035) (lf 6107619411) (lf 811059)) (node (lf 100615985504407) (lf 409636) (lf 68725987057693) (lf 3162371)) (node (lf 10805829787) (lf 9371810785588483047582) (lf 8634112179769926238370) (lf 3244381))) (node (node (node (lf 1122439) (lf 15302230116) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 1695949) (lf 68726792478821)) (node (node (lf 5436219409) (lf 138553766936676) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 14094467220) (lf 7986798679)) (node (lf 396334361072549896) (lf 9076626847213796245654) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 53328528793625) (lf 141300197695665) (lf 1044961022799544484) (lf 11275395112))) (node (node (node (lf 84122371432581) (lf 109964048269376) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 7315628109) (lf 1135037413527748780)) (node (lf 10403094675) (lf 16040452263) (lf 53332287348809) (lf 8389607516)) (node (lf 7969822190145161576584) (lf 12953559213) (lf 53332555735073) (lf 3309861)) (node (lf 123705863954589) (lf 1459221259950268420) (lf 127008828350631) (lf 11543969816))) (node (node (node (lf 1207006482650996740) (lf 16913031292) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104447385737) (lf 53331750395977) (lf 7449976913)) (node (lf 86321931657363) (lf 97318390276241) (lf 14564270233) (lf 141304358953151)) (node (lf 88521223397525) (lf 12953575607) (lf 1153045214564843680) (lf 3211591)) (node (lf 1335331) (lf 1468229559387799623) (lf 7047274569) (lf 105563585773596))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 1646665) (lf 7047258153)) (node (node (lf 112711552868493) (lf 123158724870216) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 5436416017) (lf 60480388137040)) (node (lf 10268876933) (lf 864788446912512144) (lf 6241869907) (lf 1153061708849987774)) (node (lf 846764701413228692) (lf 106115691372703) (lf 7181475939) (lf 3244363))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 8560262142083443769540) (lf 7315742819)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 130304007577771) (lf 1728659) (lf 2023603)) (node (lf 118209782210711) (lf 101717107957911) (lf 1826911) (lf 3260675)) (node (lf 12819095707) (lf 35738289045536) (lf 486445941139456036) (lf 3318163))) (node (node (node (lf 22541129293829) (lf 1597622) (lf 22541129293829) (lf 22541129293829)) (lf 127004935774371) (lf 1925327) (lf 13429788191944845590604)) (node (lf 11879456905) (lf 4228259887) (lf 4353854988144777773078) (lf 16577781943)) (node (lf 119307280507029) (lf 101717107875993) (lf 140202699612375) (lf 3227925)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 61029808365607) (lf 13422878792))) (node (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372964) (lf 1062963875027648652) (lf 7449927727)) (node (lf 14161240211) (lf 3288719401) (lf 6510288969) (lf 17181941948)) (node (lf 120407194837147) (lf 16980091037) (lf 141302345490649) (lf 3326257)) (node (lf 106113677893785) (lf 13490495621) (lf 9076843046387410583718) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 15235113123) (lf 48933703852041) (lf 860201)) (node (node (lf 918820095555379332) (lf 139651399532616) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745468587) (lf 114912724066449) (lf 1007735)) (node (lf 47830433718291) (lf 1499315) (lf 14698569883) (lf 141304359002305)) (node (lf 1302559) (lf 12819292335) (lf 13060772241828668530722) (lf 3178833))) (node (node (node (lf 13221568645) (lf 12886310976) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 14564352197) (lf 135255098540210)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 69825498701911) (lf 3178761)) (node (lf 14966841503) (lf 141300197744825) (lf 130307766132963) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 14362787926) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 1053962173398220994) (lf 139104127590605)) (node (lf 14027202705) (lf 7449600047) (lf 9076798002144061571270) (lf 8389615707)) (node (lf 101715631349909) (lf 105565532782744) (lf 9371954918371161129118) (lf 3277079)) (node (lf 53328528744465) (lf 1630403) (lf 4353900032388126785574) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 778319) (lf 110621361574202983892762670)) (node (lf 1677893651) (lf 3288670225) (lf 15101272279) (lf 69827243663423)) (node (lf 10671579283) (lf 139100905906333) (lf 141302345441489) (lf 3326271)) (node (lf 123708011454621) (lf 125907840311429) (lf 7047274597) (lf 125354526933016)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 55528088969251) (lf 3837319128084159971336) (lf 128108608659625)) (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 15772000427) (lf 941365585509941392) (lf 1007699)) (node (lf 87421443301523) (lf 1466515) (lf 68725718605853) (lf 141304291885248)) (node (lf 4228112407) (lf 17114325151) (lf 15772475619) (lf 3227987))) (node (node (node (lf 13221666949) (lf 1695916) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 745551) (lf 1941613)) (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 6936768500368374268044) (lf 14497235140) (lf 974935)) (node (lf 144128933447761928) (lf 7010591510958326464662) (lf 69825364418591) (lf 3326221)) (node (lf 35736342749213) (lf 141300197728433) (lf 128108474179749) (lf 3219847))) (node (node (node (lf 9740061028098951421956) (lf 16912924796) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 6715398561535624495238) (lf 7315529805) (lf 1135037413930598604)) (node (lf 5570207763) (lf 12819226795) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 7969714099905612644488) (lf 104466222497946) (lf 53332690051105) (lf 3277089)) (node (lf 87046200935750735069642768) (lf 55530505183301) (lf 131407277777063) (lf 17046757502))) (node (node (node (lf 7379454317793297612932) (lf 15033983072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128105521160359) (lf 1827023) (lf 1076488969238724782)) (node (lf 1677893637) (lf 106114751783085) (lf 119311441666201) (lf 572024230804963390)) (node (lf 1286173) (lf 69823350956063) (lf 1153045214564909264) (lf 3227973)) (node (lf 123708011454609) (lf 56630687899719) (lf 860263) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 13892911144) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 128107132035269) (lf 128108541313192)) (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 5839151123) (lf 679987)) (node (lf 118208171548823) (lf 409620) (lf 68725718491165) (lf 3187075)) (node (lf 10805829783) (lf 1581121) (lf 1876069) (lf 3277149))) (node (node (node (lf 1237127) (lf 15436447846) (lf 1237127) (lf 1237127)) (lf 1324083581899038754) (lf 1679555) (lf 8389501029)) (node (node (lf 9731940489) (lf 139653278580836) (lf 9731940489) (lf 9731940489)) (lf 8707709974640019669132) (lf 14497120404) (lf 17114783975)) (node (lf 396334361072533512) (lf 9076653869361651826838) (lf 123710025195735) (lf 3260687)) (node (lf 53330676293663) (lf 141300197630113) (lf 1062975421309026468) (lf 1409159))) (node (node (node (lf 92918464454789) (lf 12885549120) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 14027432133) (lf 1957999)) (node (lf 12013707411) (lf 16040583343) (lf 6510288983) (lf 8389492828)) (node (lf 7969822190145161560200) (lf 12953559197) (lf 436900847076180048) (lf 3211559)) (node (lf 106113677910169) (lf 13758963909) (lf 131407143297191) (lf 12215058456))) (node (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 5436448841) (lf 7449976881)) (node (lf 10268876947) (lf 106114751766673) (lf 123709622395033) (lf 141304358887647)) (node (lf 88521223397517) (lf 12953575599) (lf 9445746397715736690848) (lf 3227975)) (node (lf 2617548835) (lf 127008023060679) (lf 7047274537) (lf 13087506460))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c49d4aab8b2a0842554c69d0b4d2a9e092833a8e3b0014111871d0f6a1d622efc5df06812a962d38aa38d3a0c82550c2fd015d2a7e1498352953b0a541084a9b8d92049c19d4a998d8615143834a97807e01043eb86c306812a5600d8722952704842684a91815e2a3e187803f00820cda546c06f02bd2a2e1878363150d2a261878a87852e0d4a542c7db043a1fba541c6a706a52a060ba835494ff14dc29a89168aff15fc04e4a7d813a07542bfc7390f6a1d4a26bc47708e615fa268c4d10d4a135a53dc2c10c5e0ada53cc6c507fe135a53bc71f0ee51dae3b5809c8e7f1ebc39f4a758d662162539c21d107929c635b884e94df0d741c183c694db08744d44a6b8c7e1b7a534c6370b81257e19d8339023a257a533c249067129962fb860d111527d635989f494c71ab42694a61870e0e1405748fd91fa184c2fe882691fb23f440d4933860224ca52fc399073602ba52ec12102b9296e03480d094b30c3c1af835494af120c3464a558b221782529c693063d294636586dc949f264418f4a4d8a4e134a525c631053d29261128293056d291e1498210948b01b41434a43893a14a42624a418d961bda51fc08303ca063251ec7b50e3a001251dc3db0eef1ecc3bb4a39843a169a51bc06f050d28d608684c88e671ecc3994a338d7e1664357494186862502518c4d509ae12a42a74a2f897a12fc2518500945b147436e478d8f1a10ea515c21d0c0e09b2514c6370dd1289e25184f109712896242841692730cf419d82db1271288e07a813e9443084c13f4a1f80de10b250ec58b0b1a239250cc0451431286e31b85be943308dc1354a1783d60e0250ac3f70b9d284e17f82f7015d1d961798765013927e627489f88e771cec04e431b843a0c6a508c3f7141f16142e54a0d91c212f2505c21d01ea0c824f3c65513cd28261268338940f072c1d44a0589061592501c12506791e1e3c3843a9403070c1d249ff824213524fec121067527ee1b9833893f307144fbc055027d27d635a88c293e704841a3833a93e3185c2dd49ef83660ea20a4c14904fd27b6122833893d70fac2df47898f3e1ca621d87290f1127a611b85ce93cf023416049e580aa13b409d49e38d2a169a4f0c365052e0afa47fc1e111fd277e3088483082d2776090833c93b7164436283ff0c2a179a4ecc6170501275e2d386950db527560d2817493a70c3c1be835493a307c418083490791273e04e837b0ed71cfc3d7876a939b18fc36d49cb8346272606580ae8e8b001407d871d0f6a1d124e3c3eb096d271625284bc938716441f286150b7927063068800937f08bc1f885bc937b19c41c18704937712a426749b9823a02ba4dbc1b3074926d625284b69367164c2dc49b1820e12ea4d7c06507ce10b23c1c0cb05a602ba38fc71f0f0610ea4d6c12107fe13524d5c6650a5e1be24d4c5850b4d269e3db8720934b0bc4244868c9347101430c840093430d54286870a933f1b2c408499d8d961b6a4cdc62d0cf20b7c16c83529333189431485a4932f06a4286854e8df7105405b84108df31bec34786f8932b1a4c34c86f68aeb067c2ba494d83ea25324c9c66b0de5264634c86dc931f261c4bb80ae930f0a3c4c3498d87ca16e24c5c6650d0d0c8e1848322931305a449047858f0a10ea4c3c38f06a52616361833a91db0e5447649838a861b04383498185260d624bfc10512fb128c25c497b82da113a4bcc30f12ef05941c8835487030dfc1c049758a5e1bda4b9c19d12bb0d541ac81a112b925c61c9833a92df09241c7833692db04140ab496b8d5212e24b4c48d0b01259e1b686e692cb202440788110e1a1b9a4b1c287040a0a224b0c37d0675257e12480ae92bb0b5c057495b844e0a124acc6510b75255e35a86b7104e0ffc410495588c61b8a4a9c24d0509254636484d2929f0ffc36284d48bbf177c38545758aea07e24a6c7130795252e1f285bc92930914188833c928f091413f494587121b0c382494380320f341e7842c87030e040574941849224de49b8385127f1a9c19f493d848a0c4419b493b85a224e60d080ae926f0e1419b493585f20924143493385f202ba498c38306a924be25284b892471aa42ca8923097524b636084d292570ffc2f349298ca21b92493c4fd01fe056a492c5850be216a2491c0ff0031248625380e8923f1c34432491d8b361aba48dc1a902e924663338661122f027421d873b0f6e1e1248ac6a9095e16f2489c4a309a9244625386ae921f164430b85e2921b069407081289217070c1d449098946134a483c4a50d5d241627288849207128c267490181fe129c25c48ff83e602ba47ec5ff111523ee022813c91f3027402d87390f6a1cba3a1c7810e5b0274396874291ef14742b048f584260c7212dc20b04b523ce0f181f7015d23c610e831c91df07441d248ed872e02ba475c1cb074923a625686ae8e4b001404e87210f6e1cea391c0050e4a1c8a473c4a909b12396002843b0e461ecc3c348e382aa2386075831e91bf18dc36d48dd85c60e8a395c0050e5a1caa3b2c7390f6a1d9246dc3650dc923660f681dd015d235e1b481ef078d112e225801891ab120428d856491a71454294856091a3234426f84e71109234645484e1110d233e26f84eb0fd5233626d84df09ce2214465c3e5096d232642784df10a1231e30185f71175) (ReplayFast.packedGroup 6 0x4e25c0c21d06492dfe0e1813896fb07445bdc2ed07512de60e4856496631a3459884890e752dde17683a296eb099c00f826a96e70154134452d8a5a15825b8c70f0e2622e248fc91f10d92dbe23584710d152db617683a696d70f441e986ae96d311ac237856296cf0b9c02a848304d60b343454b658092009c1364b638986172a5b0c6510dd12d7e4d3811496bb064c0ca86f696b711c423786f296631a34344848116612d5e40f8b5696b319043c34b57801a005c00a87a096930dac5a44b558cca1ae43794b538c72161c2d343af867a0ebc1a04b518cc618e43444b4f87c218542dc4b4d8c921ba25a5c3730cbe1c125a4c3cb078a0e1c5094b47846e04341a04b2590c22c9258ec00d16392d161ba83770e4d17d62c285f50b4d2d0e3168676968307440e18808967f213400b800d002a1eea59ec2db04b12cee4ba884e967317842f382dd0cf12cde1698676966b197c3444b33890a11f45954b318cc61dea597c3f5082125d635d8974955f1ae45574b2d8e4e1dfc1fd4b2b8a5614cc48b4b29809e073c09f4b2780aa18441364b21801a2c82592c017002a00343db4b238902245a590c015002e1e6a58fc05513bd2c7600b80150f5d2c6e02a84e913bd14e63d28538963311b43a183fc962f18dc2d34b158d7e19c42f04b139166182c4114b11903a1c92587c6b1121229c2586c36301060ada585c8950e492c26174863b122d2c1e2c087010af12c1625285410a212c0e17e82f515212c061878293044a091410886a3067a0ce408e838f015e01a417e827e95ff03fc08c811702aa25bc03480ae95fb0df41ae834515f60f0417b8a13023a2bda57dc2fb06920f0257cc3f10072195c1604af7861e0cdc19d86c706a60a4c12c4a87862e2a1c00a4af5912e13ac3f44ae795ce225a579c88309ce225a578c7e309ca1ed2577c85109d61f7a576c7f509d622e2575c8cf115213943f64ae99172137c4584ae789be224a572c7f509da223a482cae5120a1f92572c4e109da1faa571cae10fda13b44434ae189d6139c3f24adf89a2134c362840295bb164c3574adb861e0e4c1ad4ad9862e0c542244ad7855a0aac01d4ad582da2962569c30b061a1c8a568c46309792b3e35989f504a61e9a212c6a3068101e61f885c10b7e00ec3548079084a12ea566c30f07260d4a54cc05f01a125ce1ae82f705fe25ca4d1c6a706a9263e18b8920822f0c5c253811702de03a24b9c381015e05941ab487f8dbe1b6c28b851f0d9a1e1a43ec31506b121ee35684bc8bd31fdc10e880a8bcb179435185e890f305cc22448778d5a0c5443ac3cd097921ce14782930f1602ba438c033011d21be51e87230eb21e1c322822290b7218414b800d10c20a4c14b80150f6d211e1b1898e9063139c5024819814a25ca00cc7cf00311ffe3ea88188fc71ee43f147bb8f821ffa3dbc7c30f6d1ed63e687b48f671f4c3d947af8f761eba3d4c7d10f511e9e3eb87a68f431ef43d0479b8f7e1e6a3cbc7c70f2d1f1623a89a2889f1f2c22747718f921dc21e7c043079d096e020825a880b11d4202440188ea1002201c47508051e2e3e5878a87fb11b41fe43fb88da0fea1fcc46d07f1113e3e2844e802f005c227400d801a113a00ac015089d006643b8018903321f400c47e38fc600623ffc84700311ede42d80188f6b21d400c47b390f600623d7c7ff00311ea643c80188f4f21fc00c47a1903200623cdc83100311e5e43780188f1721cc00c477190e20062224c44900310f3e1e7801887a30f4400c443f887e00621e6c3cd00310f4e1e980188edf1dc43b747678ee21d9a3b1c7710ec51d463b887508e931dc43a447378ee21cda39ac7710e6910ee3d3843a813b1e9c04e47858f4e1e82002c7af000912863d984a08ec31ecc3b0475b8f661d6a3a6c7b30e991d1e3d987468eff1ecc3bf477b8f6e1e12390c7b70e411dd63db879a8e831edc3ba47398f6a1ce239ec7b50ef5163e3d4858e89431e5c250443b8f1610ea04ec74101391ce639c809c8e4f1cf404e40058e4e00124afc34712bd26f635f89bc931f0c3c4c7499b88f2266a4b9c0ab12e5248e1e9892287370e6c54c4acb861e0d5252cc37d14b12b262528510935f13f44d749e18c9a27824d4c5f11351268e1e789a2930f0c3c4c3496f861e25ba2bac0cd0ae924d61a189348cdf11c4337453d88de14f229cc46f0a7114ee237853a891711ac2454ac787262aea3c1c4790f05272e23b89ca80eb00f403a4071807a01c2039c03d00e501e601e8078892f11cc24b449988e6126224ac473092904ae01f812a825f00fc0974129807e04a2096c03f0259096e16a825a84b3010412c467788f219da12bc04104ad153e23b854e87e70f341f9467588f219d233cc4790cf119ee23c867a8b3b0f4c2ce455188ee15422a6c4770a9910161e7840488030f3c2004403879e100a03bc03d00ed292e16c8a4a932f11dc4cb490d807e2432558c47708e62ac24bdc3690f961f141be8a8912f52b163328ac38b0a1732560c3890e220f2255fc7110a8615ea55ec6c507fe178250fc3ff143d1cfe39f809c934f00144d3874a95771b0c3854ab9861a0c2c10d8722956f1bd434482e70de61a240cd82ef0ed71dac1bc4ab58d4616fa390c72100092ace02f827e956315e444b4aaf8cca1bd2556c295057124ee0ca855e8197)) (q (ReplayFast.packedGroup 6 0xfc46904d2b807e010419e4d2999fa2b6a182c28119ce0c12693c281005a0a1a692c2fd00be348e115828893db0c444f64d21937e042468fc6a90979347625380db09792f0e5e184c88857019c1f4842a99fb038467e4d0b9a160ce4143806d14c13446187837d06be0cec19c82491a220c0405781a513a5346e3328bd49a331ae41ba866d0de9345e0338d15845e0a22689c6cb155d34461af8c9f0781343e18883130f6d34361ff842c9a1700f402082869a130df41e14d078c7e26a2682c5330ded340e35c8ac482470c4c5308123015d34062c285ef0b99048e091833a99ff01b41444cfd834a04aa67dc10509fa12fa67cc0f7009604fa67bc4ef097133d62a0870699e70c44129833c99e30a641084cef82b200ac0ae4ced80160962675c311079d33a600480130469339e14080c705092a861688aa099cb1b2c5164a038626280a671c591045e089c1e785e6963b1814345493f900a2c7219bc93f066d33861fb86bb0a5e172c34a86f2939306744e44cdf80aa13a409f4cdd85ae0b6c1084ba58d822e92473c4490f6a0f3c01f86c111cd336e25680dd0a21336600a800d0215335e10e830d01de0c8266ac6cd0c7a1b6a669c5150a561582668c4830abd333e0a3833c9783161c5e04ccd8cca173219fc34906020be453080af023a0cfa665c119124d332609086c909e6244a663c51d01ea293a65dc6bf1975322628b8c8898ef0c9418e80f101f21a6418589910e461b6c28b851f18ed331634c86da929b0d241b582fb1299330e28a852b0abd2c5e58b86e293731b1c4dc4aa3896e12e41ea80eb154616a2660ca3d0ee60f6a65fc63f133932f665585a6997719cc1c5870492a70d1c4a94cb987fe2f6a65bc347023a057265ac15f033e056a659c2c70aca158405e819b0e4d32c63b08726995f0b2416285cc995b0cf4356892c99571a744784ca3843208845698ca2995303c418f4ca7863a1a742d44ca584321c8a651c31f01e21c8264fc1eb193d328634b84c6993f076c0574c9d816a02dc3464c7987121b0c1e283c318f21e0a64dc02107b9320e64186da97c30ffc5f04c99816e02cc2b14c979786131264ac1ff0639324e3c381ff0e452c26178864316111e8e1fb84ca8a771e8c29d4c91839e04f261fcc3f063d323e08284be991b1a9425d4c8b8a26322636786dc990f1b7436d845d0a261e1a642c2eb03a60ea2294c5310a52245a641c6950b49320607a832498ff0c9418e8c7d81ee2b4a63dc73b0e4e1c8456980ef063d2aa6554831c94db18fc5364c7983461c1a63bc63d0f0d31d6066842898e708742d64c718c0e08741334c6f84260c92636c3e5138612fc635c21318d303ac1924c678a6a1aec33286f298cb0dd41bb891698c70f5425e4c4b8bf6312a62fc63b18bd31861748b09122e317e36686da98bb19a4331891695730c9455c831e98b700ac01a828498b3120c2fc898a98af071447b4c55846e1742629c47d122d314625188ca989f014c2438c46989b17e4625c6670d15312606a8112988f17e41fb8416988b04844ff84d10d5a1c0419d4c438e9a044a620c5ef0d7219945074ac58bde2b12508c6bb0cca284261fc0eb097130f634a86d8987700943a24c398a5e14c44e74c3787aa169261ac3110d8e094c1a04c338906158a618c4d5099e06b4094c0db02512cc655786950b950e9e1d386f912ea06fc0e986690cc61b4c48b8b31164611742af4c2f89a2135451886ad035e2a6a616c3f70ba1308e3688c2298570dd417483a696b318e45ac4c2987b22b4a613c4a3096d30963328aaf0df21b445954c238da6245a610c2e304fd307e34d85ca983b165c3574c1b820e12ec017815a98331b4c3794c1787ce26c2591c4891645305607a89f88beb08742fa4c1387ee172a608c72b0ef1303e24186110d1530360f583010795302e1148231089530262c885e6980f1ab425c4c0589fa12ea601c4fb097130061ad835306be05d25ffc1bf07492ff607581b302bd2fee3be83f897e70b545f94bf984420c825fbcbf50ffe2a7e18a8a9e97eb0c5c0b4835497e7082c14f4961861e25825f8c23713f52fbe1fc877f0f0d1d0e2e685cb047a1d0c1fc4bed833e04a25f5c10509712fa625b8be789722f9601b83f281e70124079813e93730d145308339067609544dc4be3893a127c4724be18d920484489429d853a08425efc31106260f32392c111021e1c923a0c3db0e821cc25eec3e517b216f25edc54312052f6635484ba97af14bc2af4bd58d7614bc37942dd85ba095a5e9c1250956253a5e8c2ed1215246634686890912120448c4bcf810606325e6c3fd082d2f2e0c881990ac12f2616682c904cd2f1e2c385a4978b19ac2e54bc38d36173a5e0c7870b121c8a5dfc2e5177b0dd41d14bbb859e245a5dcc2150e412ede08a813c976b0bac0e6c1cd07512ece10186a097630f0454d8a128f131e242914985871226125d7c055082d2eb632186d8975711ac2388686970f16245c34ba99132245a5d3c38913052e9625486ae974707343934ba18b2a16fa10fc049043e09b25cfc08900752e7613681ff04d52e6e0e28138973309041354b97811a119a5cac7ad0cdd2e4e4518017001a00543ff4b9181ea0c7a0e0c04f038204fa5c7c2e3078d2e360e883a897170bb44174b89843a2a925c3c2170b4d2e160de8b83832e) (ReplayFast.packedGroup 6 0x94c15b82e318e2214a586c363153d0ad61b182b5153d2a861238a46942f00441498315142e3754414836305260af431b8aa1133a20aa550cacd1029285e1b182e312e6205c1a986fd86e60e8a104c36304122a7a33dc2bd056e18dc10985a6841337541498011001626041b182b51bba19ec50b8dd1034e082437e86a30e2e0df46e6821316d9082615a8dd515420d8c008800b13020a4c6ee8209057a0adc31b8213161a0df45b6c85510ae341c4294209954219ec1b180110016260414982b51bba375418a82e301960b444b98dd1034e02bc067871b0e2e2c1c0c684b10d5e082415f863716da2c32550c2b506c6004452482fd01960b446eb8dd08cf70ad41b180110dce285c6e881a70cf62a84524467b856a0d8c008800b13020a4c6ee867b04260adc171897316db0dcc5b683a3102d2db61b9821d1b9d19ee15a83630dce285c6e881a70022002c4c082931bba2db41b180110016260414982b51bba18dc15e897306e619ec4128dcf96ee219a33dc3630022002c4c08293056a377450b8dd10c6e0af40d382d1015e033c15f82091b9e18fc46085850b52215c1ea8acd0cf618d4233801696db0d8c3738b0d14262db2586c373161a0e4c6ef88251352209a6efc85716ee3782586cde3161a377c5bb88689bbf344c6f54b6d86c60df41c083cb069a041451f4b0d917a26a44604a1786c60044005898105260ad46ee80cb161a0adc1098a1703660dcc6f38393102a37946f48b6d1bbd379e0d983731bc637a46f38deb96ee21b26f4cb6d10d5379e6f18d131bcb2db44344de3904a20a468388269bc321a46efca6d10cd37761148cdd057d27ae114865313d5376e17688229bb31b2c4ba4dd186c6062266ec64b1ba10ad61498011001626041b18315011a020c00b838111da166c43e81a7108e0e7466e82df056a18d2586c2930022002c4c08363062a08945248b0d011a005c2cd887d19ba375e0d380ae9bab0044005898106c61ba46e9c6550c9a005a6e8c653002d2cee59d88509b9f373c30385fb1175373e41285ef104d37361498363062a004466e82b712e60e726e5c63f0b5937261f38109097528960298a249b8f0ea41d28325063a0bac5a28dc581f22b4a6e1c36f16c126061b1816d15b226026e0c2ef05ce2caa6dfc6d30a561bcc33e855e9b7b183c02a8b2704d226a42d68b8705ce0f646ddc7210ebe09026dcc38306a536de1bf83569b6b00cc43d4db38c6e26726d8c16d031136be04482c09b5b1bdc16786f29b5701544244da9851e0ada6d3c16d06a9369631783529b4707ac03f818c9b4308744374d9f8e7e1d3c08a4d9d843a1a6418e4d9b8c8a366628c86de9b2f144c48b4c7d864a0c7463e8d3e9b2b086c10a87229b271cd43c04d91868a0cea6c7c54309ea15ea2bfc57f03ad363632985be9b17149c5634a47862a16641128a469b130d8c1aa4d8782da062a6c2c16d0a21360e35485b89b03180c3454d7f869201a40aa4d7d809e324257cc3ed15f12bfe0078afe9603004458049ad8d9226b267bc4a319ed0a762cd829c8cbb11d423c85e48cb31964221865c874f14bc1d34ab796b62ada630c2f118c124665b78918958b1af45624cb396d232ca57cc03315f12cce2378b329a771aec69d4c3988de30e262ec47118b92c8e2358b228a5311bc2944a7f88de29fa5b3c61116cd2e162758b8495ff0d1c57f4b2b88de2caa60fc6bd183d24ae1a1892a97df11bc5f74d518d523542688c3431a21048e0078122981b0d0c6064a6d8bf629b2633c6d318cd2fde1b18bf696030d1c58049399a5624e24d6c4f71359338e30b8ce298970b9c6254a118bde284243bc31710ed26f638789bc955b192c5564ab385fa2aca197c6a7065d10ae30d842a9a2f186c68b49ff8d9227fa14ec31505392d3e2c88b4e959f2b3c53a4819813e20626a2c4fb1ad9280e3648a0296e31b246a2491f96e2247a58ac59716292c8641b8b20822f03fc08b487188ca21c23e2c0430f89101602184048807010c2014aad84522ab26bdc363031a061c04481690f4d35be453800d1add35e610582589aef0a5c1ac4d7587ca12ea6b9c4830bf210425dcc31f063a03e45dc412f813e01a4097815c9ae30f6411085a89adf229c00b80150f4d35b63528bea9ad7008c07d42ab810200e41558466834b0d6c0d28c009ad306bc285854e9acf17e41fb8c1f983e13226b2c6a30b75358e12686c7181133fe1808cfe9ac30df46afc30f06712ace1158ab29ab318dc61b4d0b8d9233f2495c6190d8e09341ff892b0bce0c0417c8d589257093430c8d0b12552fbe297852b17dd342e35586a3049a18646854d5d8c3616e24d9c3e50c3626ca6a5c109145d30366a58c0d14c1302630b8c089ab718dc343432f8d5a0cbc26c4d598d56355a6a7c37d1a9d100602184009aaf298454d80ae9aab339c03982849aa70c3c124838f0671354625b84b9006e036c1e94d4f86c20c3c4e98d4d99fa0cea6a5c3c3078a0be464f4d498bf219946704d4787e612f26a2c4ab024a13626a1c48503a615926a0c4850ac528561b18169031517ce2f98585142934fe66a8c869a7b0f5c1ec88e49a7714bc4ba8697098906ae19e81ab067134e636586f29a6f0e4c3824d35805e09fa699c1250ffd34c6189812a9a5f201c1b488389a5b1c1438181af0a9930861098c209a43))) (q (q (ReplayFast.packedGroup 6 0xd544a6829f00262db40ba494d903e0d243c788a3088a02ac57d894d0366079c44b817501c229544498ae70a5e30cc441806f124d295623a84771be50cbe197884c89af1cac3c0432f9576229c40f834314aa227c33285f708ea11dc6e682370b9a17442c1869516aa135c6a7832f09461aba6a7c81f06861e3c6a788a289af207c1a18a55113e1e3c4518abb114e3774449852f07ee225c441871309fe135a6eec47508ee04841978d909b9b207c59cc3431ac1295640f847508f2093419c86ab0bd51f2e07780f70e551e3e59c878f10c21bac36a8a550e2a1f2c0fa85531b3313ec55847cb8f961bac36a8a550e2a11d405584771b9a37544418ddd113e366444984a31bee04a626881290971375640f847508e6186c6f04dcd8f961bac36a8a550e2a13bc27c8893110636646ee889e94ab1e3c430881f1b9a2952601c4a3187d29564268c03112632fc44d86cb0f1e218423a84770d9237dc52a8903112e13c46728883100a120c6ee889f0cca2abc345837305c6382a601c6cb1baa227c6018ddd903e185c32e884c9bab366444186650d9611cc23b8bd5112e13e42bb4d998cca17dc35986cb0f1e218440f84e107ee359c2e88aaf021a08dc1b9884d185b0d0c19b481f80f2207a52ac47508f217b42fb8a55113d197603c881f049a1972601c9cd113521ce1fb84c48f1f377c4538c0306ee0dd442688a710e6227c4ce88a70c8618ec3c786cb08d22d541d486dd0a0a2c223c7c8a7073e11a40d9878f112e074c48b851314a1300e6ef88a70d962abc44f884d10e701e440f8475049a1b1c60487cb997e226a3c7c6d508e611dc38b857c8eaf190c6cc4079909a1e3c43082ed0eae37a403c86d5088a111c2398477087a11e441b8ac7061e1c5c5bb83a90dba0dcc0d983550afa0d8c6ea478f80f2274c3b6c35d106d0c1e1ea85ac81cf0c5c1aa40a38c86147c36f407980f2028c1b188368147028c03cc0ab088a05d407380dd087a111c49f807908ee11e470b875714a214746018896814721340b4847708f22b1c45380a306fa1db2051c75704ba1f2c05680ab01460c1c4ce86370c7e226c41b8df910e51db623c8477158e229c18787571bd21e2c0b480790daa183c12e8469015a028c1cf81e7068a0f141e0871505c60c0c2a98af70242224c6ee889f0cca2abc5aa8ab70d16066c29a86430c7610ec38f876d0f1e0de404a82cb185a122a6eec6c70672094c6ff478b88ee11e43598e1680f301e43f48445088e10f441b836306ba24fc5e8886080f31d5c70d87570fd21e2c03c8b399bbe229a3c5c8370c7e226c2228447087a084c6fc81691bf501e63ab86cb0dd620dc3c58b39113e01e45578d6586e62a7a3c5c7e908ea11dc26d8de709ca24346ee407984ba18dc3ab863f113620dc03c8d65015a0964365889f155e2d540cd86650d660c7c1b987e90c1e0974184869d0b9a21341658d0b06820d3c086839f0276013c6f740798fd211140518447087a03ac07a893f02d21e2c04480789acb1d5c31f889b0c6e097455a8d6507ca187a59cc7e916721b1c4264b398eae18fc44d85910b8618ec321860f114e1b2c3598475088e11e42f58b39046e185444184ed00aa09ac17782e70cfe1a1437a86f3082e066c53f8b189bbf11dc23c8dde9c3711dc23c899d1c2f377c45347578eae20da685c3391a160cda6fec34503ce0f023abc75710c2228c1b088a30c1e1ba45b08637113632f610e8cbc8eaf228c5bb884d0eae0dcc55d88a71c320ddc6fe82ed08e611dc5da83a90366385c2bc475786e62aec453830f1c320d546fe855305da183c1d48757017628a43464757888a0ddc1ba846901562d1439f873b0eae075c0bb817501a636545dc8dc59b8a0c9270cc365106d385e307846909f21ba4441863700aa1a241358b9d0cca19a4658ccb1048137f617683a3112e385c1768dfc9c2f0dcc55d839f1c2b1c643734abb88ee11e455d4dff8f1602246ff4e1386ca2d82708c69716a9383e1b786e89c1b129c1e84e0b87860da441b42578416095a704c10d0995381e10e826c9c0b046419e4e038d2a1732700c23d04d537fe081818c9bfb1114223843d06ce281c49f49fd8d9227f26fdcc81127d37e611882290f152bd605e891690e70ae4160808910e521f643e8af49bef11d423b84ef1bc936be1158dae9beb08ac01882c09be713cc2684df19ae21d126f7c4690ed5379e23a847709b613946f3487d88ea11dc26d887c9bdb08744eb487d95262b9a26bc1f509ad0606080818110fa1e2a6f4c47708f21b2c56388a69bcf224c6f2c6c91205378e1b98dd89bc30f94213439d8dd60e726efcac71099377626888929473182c51c4dd7831206340b481090f15375644b851d127d2db65b688369ba31c4c0f7857c9b9f1c3c3844dcd86862132683c3670dcd2db64308367153e2c361be884c942f06ac6a980ae934f120c34346fd85c61bf24c0c21d117519ee3638253186a051419c42b5934e3122104c3630022002c4c08293056a37746ea82091542285c5b68b0d117a182c655867a961b0d8c14982b516da0af431b899d04122a8415a8a17062a0d8c1498b0d06e6341c6f58acd16ee2112683cdb906fa21625b6c315052608245b68b0d056a0d8c00880cb031a1664635821096db082455082b5142e0d8c008800b13020a4c6ee8237040a) (ReplayFast.packedGroup 6 0xf9c08484be96231a3c30a859111be263223bc1311bba11dc40b882310362b8c6fd882503a233e461981d10d260ea418f83a5063a1db417480ef033608645884dfb8d6e208425188150d6a209c34986b10b221abc18883130f420fc45064df981d612f26fbc981063911de23b86b510d22df445a44779bba11dc6fb88b310ca221c10e8ddb164d37de6ee847716fa219c42e821d164e0c6c5c580f501de1ff46de8d4b86de28a223bc13115c61adc35885911bee219444388511152015425186af06220c4c00c83f108ee352c4044df78b221adc3588b7d10c621146f9c4a31bdf0c3c3574de18dd22d8431b8a57106537763588ddd102e208c35b895709d6074441084a309e213540868de89bbb378425184f10d6a377450b89810f1537766f084f10946253c0868a171be637bc6ee88b29be737744334def89d607446f4c13901d625f26f0c6930d6a1adc4568de11bcf23c44554de18b3e18542c8844713192bb6098834f0d6620ac3598aed0d6e22c46efc4a309de30fa576c6b310da2294098869311722bb40e88ddf1bc2223c02a813d19f20ea418e8bb5074a0b9410a819718f5378635986b709e222c26efc6b310da22e40e8813115da1adc4588a750d62377c4478055027a043457f83f51635377e35986b71162128c46588bf1bbb08743c54dd7807e010c26a4c7998f225126eac69311e1374e0cb813c9b9f066c6194dcd86e60e926ccc591045a16f26abc2c718f52f961098be49aab08dc6a7c373066d344667e83549a1b0dbc4944c9f843a29cc2f48c9f117930fe3498c3e99bb0f3425b4cd99116138c4564c9f86de1b9a539ca73102530be1f887ae981b0c5c00c4be58c6e16ea5d8ccb30749285e251865c80f301e450b492b80f224aa499c07912652de603c8dd296db01e466e420980f208224e4c07913910cfe03c833e969301e466c4b0d80f23442091c07902452c0e03c8d56960301e46064aff80f230ba57ec079193d26e603c89b895e701e45d84ae780f22d22006c0790019005603c8014950f01e45434abb80f22bfa509c07914252ac603c8b02952301e4580497380f225ca00bc079002d2a0603c8afc94c301e453040cb80f2032a52fc07914bd23b603c88ec92bf01e44af4a3180f22a4249cc0791271288e03c8a3091ff01e447f48f380f223ca4aec07912b9211e03c8846870301e41c040af80f202ba46cc07911b124465ef891087c7019c1f18d0c93b319346b74955862a28ca453c21d0c7e169a44dc08d056e00d40c6448f8ca6226a218c06107c6123c21848a38212227e1f684be913708c41f785c0912f01e45448a87001a2daa449c3d5097d220e67189d890c3185c402484d896e00dc25c4837896e12e44aa8be4900b164467189bf1aa91fa651485a48f1f037c18a87ba8f171a4c25c80eb0641197627888ca86371a4c18d4515821a258223cc6070b4d11de0e18a2288eb12e401b8bde88e71a3c4e6446987ca12fa223c8ab088b194441c443d8ac211542b14181821a02b6187833c815700fc6a840798f161e3c45181810c6e01e4558878f114602b4055889b0ca220da055c3730f1e228c223843d0b3e196c1b2865c80f302ac55880ad10c21e3c451807908d211cc23b84f91baa15dc44d870d0c06229c1ba884d08ea227c4d4866504323404344823f05e21d845a240ab8f1e228c055889b088a2d8441b44458f1e386445140ab8f1e228c0558637030108061b286e8815702ac3c788a30303386437440ab8b3e220c55883730f1e228c22280ab088e11cc23b843d0cb60604402820108f215dc5f486e10d5a129c5404479815a2184441860d15620dcc234847708f2225c5798514840302b4430860d15620dcc234847708f2136c10088970a2b072c4d28a07090623544188c3305d21a1c28a819b0de2245c45386610e161afc44f420189b611a427784fb11261fa407a81c312160c7c192813919f20bc417482010e49207e1fb8d7283031e3c451836f110618345588373015a060432ec6e70e322aec42641818302213223ac81f0c3219720c0cdf7112611e423b8ac7114e1e3c451836f087a2d8444d86e90c6e1b9c40f84751106284444f824d0d8e2a842f585830d5216945f483d50ae612f46eb8031055a0602558c78f114602b44308ae7100a20dc1b7847308ee0e8c1d282f105d206cc4268b0d0fd206ec0e88897156237dc27c857d1126220c386860d114e1e3c451881f08ea11a423c86e916c218dc44d8a11113e093436385eb0b06169c6b8821918f52c3642680ad10c20e940d9878f11462b9c402883706de207c23b8479068e04140c68089161a13ec3738ac70e312c363c788a3103e10f40af84bf00de2d841f94ae7874a06cc0e181cb0fd2366444b41cd85e207324f9c6c9061e27ca4a6c77f07f118ae331862a816f02dc345487d8c1a1a323b6c1d3065f0bc41d4412989122de2056cb0d0f1e228c1978ae70e2602b4449884d129a229c40f83430d8e21f444f40ad815a0cbc364894d114e1b1444f85f70f1e228c5738713112e1db435286e90c6e262c241888308ea02ac23b84f102512b9e3b6878f0dce228a52ac3610dcd02b64a680ad114d21f633285f7112e21f42978bd50d2a1a5c2e684c7046e043419b494d8f1e228c23b84791b9d02b619786a7073e1e3c4518445015a02ac223836106a6)) (q (ReplayFast.packedGroup 6 0x107625c841d0979294e3588b110802302229ec53d0d62021435a8869108a1adc43184a311f2219c43284eb0d26180c18f80eb01ee03bc4be831d097a13c410c83d510ba1cac2418781114d23e630b8591137e37ec35747e99722203229ec6b5010a097435981310fd223e446088b503a22e945328a53075203ac07b80f501de20fc406853d145d2e9634984f1180523e6251808502621a4434986b111f2214445b824d174a221c306831f01d603d44048a2f07aa354445985a51a9620ea6a8c24d0c2e16446048d2119d52e962518d5091f3021412e86b302621a4c35881d111f2215c5d288490c1a0c7c1d480eb01ee03d4077882d145e1fec29ec36f16c20f5429e83a4974b128c27883ff186212e247cc1d10d262e94710831f075203ac07b80ef074a3864042825d0d6604c451787a587aa14f616381d109d62da435b82f11c52066c39f87a50e9e14f408a8505027a281447c4e298d2230cc2b188890d0a1692710c085049a128c3588d5189e20ffc30c8dd7129e179c2cc8d50974b02141268b3902621ac430b859113b626fc2f18dfb0ce2294c5d28e209c4f11642084e2587260c3c1a04e198c1a180c4444dfb849a11dc60447e98d6e1ad404281310d221a4c3588a71115a22bc1268dfb08022214604860d11560c7c07580f5107228bc403836f07aa1fa26fdc6b70d6a22b404286910c32294c07580f5100e37ec455860310720dbc37486370caa19342d28df907aa27126fdc59107ca26344e286490c9e37e26dec249015d31f60c3818b033e03040fd4b3993ea29d40428c7d0d62093459c4c7d8d6622e46fd86b31b7a22fc452868f0d2631f26fdc6b3118a38543598693063e03d4408836f108537ce6e683409b7b1acc35b88b109461ac44fa859114ea02141268c090c2e26fc675c6af08ef0c4c6754085810a11dc6de8473104936f60428dfa962f1ac46f94969945e1dfc1ea88a787fa104223bc0850d6620ac23b88290f171c3c52a408588ee229c3c58711010a0e241c58a710f82150c47984ef0af5021623b88a70f16021458b871113061adc35a87110d6233d453888ad115638ac10e8df9063603d4077880703de25a46de88848f1702143c588a69b7b18fc6de4ba789de387c613408588ee229c5d3808507122a5e70c8a70810b1adc35a87110d661ac44c187070e0a29c44568e250a8a19cc1f58a970ad2294c07580f5097a02144034a97896e37dc3568a9711e5386638883831305021635684b1152e02bc042835f031937de2c084b709221ab454b80ae92d313e44b44ba79bee229a58bc8a708ee386471387110d6e2e9c09881830d6e22ac10e860b0e221a4458b4e2788ee229c70c878b8d6622fc35b821d1162128c277878a9c3304c470c8df69c4b1c4435b86b50d6229c44568389128a33d43388df89c331c4435b8e19174f215c5d388ae9c33060c38886b70d6229c471686e30712192467a8df9801a005400b87b49bef1adc35986b10fae29d44fa88b10b2211d625184ef0d5e11d46134dd5802a003400b8018963f084c1344b139baa22ea505c6b70d26379a453ca0b163e2c4c34788a71b93273445948a78c1e331c453880a96272c7c5058dc911662c4c4534dc9963e1ad43498df7141613ac58f8e250d6e183c45388ab094637246fc88889b93183c45388530d6e22ac25184f117a637243d4831114652c7e35b86b50d622c7c70c4e2181d628bc70fc3f107d6337e2278b67802a005c1e64b1f89d61adc35a8b1f115a128c6fc8e1f11152c7e50584eb0b222c4458f8a711092128c6fc4b1f89d6183c35b86b50d622c7c0758df30262221428080550906224c20c4b1f963e37cc4424b1f96ce337c58f4a0b9c4a389c5058e20993f1a4c18e4a0b88ee1a4c4b38c9f1012282c4594c9f88ee259c64f8e2901ea0c6c4fc88889c5337544054c9f88ee259c35a8c9f117638a44064de9802a005c00687b2993f11dc4b38e2f094613c44a7860f021a11dc4b38e2f094613ac3878de9038a327c551880a9c5f1adc40388ab1c5303d418d4e279c4a11dc3498e271c522e444074e299c5211da716c64f0dc538a63878e289c5719c44a24e298d261b8c328831f01ea1fe2713c6b70d6a1ac44b38857118222bc2c884a30d5e0c4c1888e0b0ffd259e38789669bf3015430986b70d6a120c5b38b1f08320f546fc8cdf9652337c0de8b189c4b1acc35b88b1094627d453a86930d62388c47888be914f1a444534cf7909a1e9a65cc5950d5d30fe1f586530b812bb61f383cc88ef2bb423b86b71bbe20825b7c4a3187d2bb635b86b508ee2bb43588cf709b613b45b7886910c632e442e4cf788ee2bb45b78cf692e30c3c4b84cf78d6e218c2a186b510d21ac425184ef120624b41fa83ff021a217402a861313ca03ac449841483071c342a184a309de33dc496884d0dce15ec06d818302152dbe35a869305da183c5b78b7707520c7c5da831d032604d410a826b059632c270dc0db021511de347869308ee386c40e8829104637ec4128c7d863e03dc0778c7d194a34fa711c5911bdd386e3498e1b1c4623c44334e239c361a4c5be88f11165388634988f11179387e2788c3e9c3b0f9c25f4e1b8d6e1ad43588e1b1c3322d44288e191151386e35b86b50d622df44348863108a38662c88df29c2f005c3cb4e0b87e237fe08484bc9bbb) (q (ReplayFast.packedGroup 6 0x1abc188831311cd282e70f8d8d1bf124462c88d510c96010412985bf07e224443da44458a9624ac0a786b10e1a11142a187030ce628ac01f8a0a9457150c38684d10086282e47f8d8e888b152c0a7870d0d6e1a443718637088a28e445544458a96053c38686e30d6e11124edc4a3199212ec08380ff079e11dc519454b96de152a4d6c8f110a5152e5158a0a886304841ff89ad17a618544ed8a79162a12a4020825504a6152c1e880af08620032675c10300ba2d2e0f28156945724ac35b86b11456218c53a884494572dbc5154acf85da281a53ac4a3136216446758cc894571ac435b814f115224ac1768a2b115e1c6c588888516ee2d2c6074a2b8c1e0bb435b88a91456281c403883906de3782515c6b707ca323c5038806926f2a1464f492b810a1adc5b787ea829f1acc04287f50d6e22c4279814e86370d1471c8255126d053e35980850fea0c6c35986b71162128c25c884d029e24aa18dc6b3010a1fd435b88b114ea0484358831b068a2582495c6b30d6e22c453a81210d62332407f8477159e0cf223ac347049a24ac515431b8d661adc45880850fea13cc359886d010a1fd435b88b114ea04843588475063620ac1a3824d19de280c19e83110f4d0c6e35988bf05da0c6a23ac47506e61acc04287f50d6e22c453a81210d6234344158347049a33bc515ca2b181134363598dea945711dc19e44758d6602143fa86b7116229d409085d9105613cc23a45d9868e093419b44758d6621b41768475117e0c6e35980850fea1adc4588a7502420c6c0758157008a28aa23aca750d6602143fa86b711621ac423a88b9193e084c42185910242128c66484d30a7e34342ec834108ee26c61f889b09a1b30fc2dd864b1add11d62c884750c1e1acc43682ed010a1fd435b88b114ea048435a86931a1a2314588888f09ce120c18f8b7b01d606fc0e9815716ee303c02282cf16332c6420b4d0d85da1acc50388111a1a210a23ac6b30d6e22c43eb8a750d6211d438c4e43849a0cfa720c3c90e0e031c2a580ae9c7f151c3854e3d87e238ee11885be9c7307c40ef80ae9c6f11ec20c4b9f82062e7a4acc22d12b138d6279897e9c6700543f14e31994a1c9a717c1e5015d38a60068015002e1ea2711c83b0c9a37526cbc24d068e34c405786ab1a9719cc5864d319a56297c4af495b848a256a03fc22f00fe00ea62dcadd1c3d2f361678d96974b01740af406b80d62afa59cc06b015d2afe0f2815e94a70bb4607492b80c60d1c1268337067a2e9462d80cb02a9201630b89be8cbb018c677815b019600d413f453d81fa1eda0c1ca3f108d0216358853d03061ad459c8711010a26f442a85430cb90216358808503062ce429e8711026224ac2a1865d0d2620145e6492b8e221ac45298a7090c30d0c1268a0312562182529c24d07120d0c32e833706721514698480589de07bc55f465d87121c1a0c1c8050a7a27d44de86b50262060c460865d08e622ea32ec8050a7a27d44de85430d6213bc25189030cba100a402ca5314ea04c41a5853d010a1a3c3588a710a86060c2778b0f10ae240c1ff8e231a96185c2c888050026377a711ca710a861ac42778903161e1a3c12385d90bba352c6efc4a3137e1eec07186ae961b17ac3e285e294a7377c042824d161a294a710c4a311f1294e35b868f14a622ba6efcb3907261adc29e870d0d62260c3828cf50ce237e437186551071354633885970bd52ce635986b711622c366ef853c92d31c3c63c47e991ea09fa3d2c655053d14f659c868f0a7a1e9435a896911761fa44e688c08fd31ad43f449698f4a1ad459c853d116a13ac3f488c1137a285c445889d098204c4347869314ca120c18f80eb18be25a4643496786862c340208d608fd31a4c4b387e89a4f19242df49bd8d6a1adc45647a58a7a2ce43d289bd1a4e21424dec7a50a7a2ce4042868f137a349c5f28d4b939a214a5f2c6170b221a3c349831d17ca1b6a693c0850d261ac4126838906860cdc19c803f024e24cc18f831d01d6084c13f887b005e2f7a4dec53d16721a4c4de885712ce2f365c887fa937b1ac40428b390a7a1e944de84eb0982170c349824d07120f8c1a1833713da280c01f81271266386460187ff111a22f400d8483063e03bc18e8213043209fc39580450f022f32601c343049a0e2419b83e309461c3c38384cd106d2e96355824d0bce349c23b49bd8946185c2c889bf174a215c3e0870f137a38b43578ad9167d2e961268389068637ec19c47a58a7a2ce404281310d1e1ac435b8a71049a0e241a18339066e1ab418988f9025622ac0d687070e1e2734457453d9672021412e86910d1e1a4c35886b50d6e14f43d2885f10ca21a4431884509460f8c42e8e2310ce18246b8831f063a1b6c36e8cd501de0864289886e8f4b14f435a87a5116a13ac0e886b70d6a22b444e868f139a22ec50b8ba511152bbe02284148f4b14f4098868f0f4a2bbc428884b03a227344298b1110922e9641883a90a32144c6308dcf07491e96358808516722e94251853d0d1e1e944e688f911651e96358808507c6128c12e86b30d2607446018e19063e0ea407580f701de0e943d284bc9807021425186b111f10f8e12684a309e22f4c1ff86191bae133c2f38b150a8e1aac2cc8b6b07c600325d2c53d0d6e02143478a71049a294e52989cd1155) (ReplayFast.packedGroup 6 0x218c42e852f0c26072447b81b919a610f42b18787061e1b445ea8975032e131c265849b08121abc4cc859110cd23de49589370eea36b439341c9839235023bac92b0d321a5c18f8bb9098e1d2c62441d582a62194436881709b6217c363813102ee13cc27e840110c6217429781d50ac210f42b18485135a131c3ba819711ee25d23bac0d90e961d3c3ba873f1b5a1b2c3698524935b1a7c24f831f063a086c10a874491ef21b4365845f10d50756309852f10be23dc0ea819119422d720eac1d514f923de05c88f70cbe303a0eac0951b5a075434c86970eaa0c7c18e84c701aa365247bc0b900a609b4135821d046e219c2c885ea82a7136c0a988b9112a208c27e8bbf11ee2626404892b126e260e4aa83a9074a255e1758b4492ab06dc0e38726926f3654349492b861a32a247bc823026223dc6ed83a891ef05dc45c8bbf110e184c44a845f116e1b2c4ce8b5d0c6e15fc1758053017609b420c8213043a0f5445985910b7d054e27e815291c7144c28c831a8df70ddc5ff40d99892044c06c831e8bbf11b4596415382a6177c26d86fb114a20ac4478811118a072c47b851d140e0e940cd8d4305ca273a37dc6fb106f20a467287f68df72b3c400880308e6203a2efce1502a60d942ef88128d27371418e45df959e1fe20a9c45f02a60d8c421836310260d8c2ef431b8c4a24da0a9c45f0d8e054c41584f30d22204a0a9c693108604141048a3f1af6054c18d46938d8e13cc2ef8691820a053c1878209147e211c01f800700821f543da8de30681177e4208833106a11ce52885130a3228ca22fc3671c2911163638cf28117022c0c643e38c1a120c1748b1886371b1c1878d2b108d0c0e07e81030ffd095607e81030f69059e2528d84829f0c3c08c8988818f1b1c12a838f0681021606389bd0d6a215404287f1024227d4358814f068e25c20a7c0c70d6a209c58986b5018e215404287f1137a1ac427984a3199226c46eb840307ca248c6f740c786360f8c42986b1029e29c404287df02ce205418180c709ea128c22f870d106d0f8e18d814f010a1f7c0b38815018e164430b8a710d6213d42a184a3161e25546ef431b818e053c35883e3049a0c6c2a1844502420d1c27a8cac888b021422287ef0bbe11cc3f945df818e0c6c0a7870d0726260a222c6b107c6388418d43e3818e059c0a786b7010a1ac43ed88210242150c27a85de818f0f8c063844510a5152e0b480e8818f0f8c063845f88e6215a222c3e3018e059c40a8be510ad0f8e1f1831b088a04844d685d8888b031c04288e287c70c6c06381671052208c0a7839302ce207404287db0d221a3c34989571036139c1f188250c1233241fa831d1ae21b6c69f85a30e66105437d805687c7059c042892b0fb50c6e0a78393010a1adc2a587ea818f031c042831b0fbd0c0e27b83ff00de186450f8b15085e117c59f85471375031e0a781670d6e1ac41f184450e1e0e244a28345145632ec32f8a8f06d638e41e482e31c860c0c0638821104604846c88c35066e05740aa86ab06261e842eb84f7006e00d440d85bd09062c7441249ad8726053a430c12109e6332460d83ce900b1aac4028dfa888b053c1c983e310c204840b3814f0d6e1ad404286910bb2205c411892b104a180c4ab881b09ce120c6b8876d088a0f5427989da92af04842ec816712ae3322495c6b1135910c627b843090c30f8c0a783930a971adc0b38821049a0d1c0a786b10bb22a3c4f68119023a1ed46cb8ab310710f8e0a781670d6e021435887eb0fb60f8c3f0838906862a3c4308c0287c702140a781670fb61fb435b87eb0d6a1a4434986b109460f8c47c8ae30fca38643f7831f090603ac3b68d7118c61116208841907fa364c02b41678a9611140a78a9702cd152e222814f02ce1c441c48983088a053c1c480850d661adc0b3854b0e221ac467a892b1c561a3c4578df9139a22ac0fa8711071233d471584fb1c3e32ec38385451bed24ae388838913061faa0b3c92b02ce0c6e53884f316dd059e4958445029e1ac41c48345151e059c0908d91063628e2488c84106d2203a0b3c6b70a9622bc3478693088a053c4e688ab0b2222a41c4892b068a2a3c3588b1108020c7c0758839063a1b74109851d1222201c6978a0b03ce37f40c38167142528e609084f3199233bc23b49ad89e629d2495c0850a96238e3f9868f139a1fbc2c880850fbe1adc3f586930d62128c357831306220c7c3f180eb07e212f22a5c6930a9624ac47189ad029e1114387882d06d624a2471c14f088a1c3c65d86930d620e240908345151e38e472088e292571114042892b06d61f72515c389068a2a3c4b4492b829e111438786e691cf003400b8e328a97053c222870f0d6e021453887eb07120d145478c7906d620e2222c54b088a24ac2a58445010a28ac4734a3396f62ddc3b68a5318be06fc5dd4a2b8b222c5c2a549378eda245a495c4f304ba021449b48e789e61f7a2a5c4450d6e02143f584fb0d6e218c2a588af1152224404287eb088a1a3c27e888516f61b6c0df81d30c76190c5bb86dd179a294a2a5c6b70d26379c35b88631152167c1768a071072111c7078806888b24ac222854b16de239a2efc92d09a21ab41c985de91cf1adc45786b70d26379c35b8a71029e1ac45888401193e084c41c85911222282c2a084a51362))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc44286cb14a234e468c86fb0a32144c335891703a63502518c1a308e6054c26d84f30c4614bc59988af020a29442ab83a506e6053c4bc462394622eec31188c119ca2032311c34712de04c431186fb179a03643a68bb901d60c7c34c869f17aa2d6c262866b07ee321c4464bb9868e2ee41b9893d151e21d4031815503662da42b183a9017a2d12518c347020a2ec44b7814f12f20dcc1c880af14821f524bcc30f068e2ec449e8a8f066e29f40ec816512f205541ad836300c6112c5f941a388e60d1c0a981a3021a048408c811d029a13f426d845f177611bc29788ad110a201c2fe81cb1256281c17183a506e61bc454a8b45016228c441c8365130d2a56349821304fe08dc12285cd0f6a163454a4bbb97ca2eec4454be5979a131c2658697093a11b453a86f70de634640e583770cd60ea42b1843d15e92f3644288070396072437d83a506ea12120d1c4fd0345264e1ba80bd1846264c48b41a388e6054c0d1845f166714bc295846f068e136c27988ad110a201c2fe81cb12560e941b983750de20cdc11b85cd0d3a162c18f8b3301f2159428d8a1c8347054c26d81a31116117c5ddc80d039630ca0d1c47308be13cc26d834712de188c0d180eb020e26541b9893d066e1e5c3da823707ee17f464b4995932a0c7a311c00f1576045c0d980af16d202c421e83a506ee0dd45dd4485887a2da44038c230e5a334c379866b0f19068e187834702622ee41b9837706ea24f4547833b0d4a21d400d806302aa06cc5b48563087a12f41ea83f107da12145e681f90346067456483a9001a02f4311873f0e5a1e343a7849d17a703642634bcd81622eee6118b54890b221440388ab090a24ac718892497730d1c51c834712de00f40318069015e0e4449e87970f6a0fdc69d487587a221d25d8c06903ca05525b7c1d91c5d2cf66a980ae94fb2a3c6de83368ddb1a5437685cc947326dc0aa49bb800e018c0aa81b303ca076405782491b9a0cda4c4c557074923f618780ad167a0cea41bc30f06a60ce4336c2d51af111ce0a984db026219b4239886d102e2194434886b19ca13cc27e886313762172239c66d02a611cc45c88b5112a208c45b86cb1a3226243e7883b06c604140c144738cda054c23984db106e20ac462881103961474503892b126e2ec241bc83709b613f447e84f30262291c51c847114fa227251cc52f0df628e46728b19101928e6297880f1472223259ccc43168911ce336815309b604c4239882b104e207441486fb0d9613cc27e8821103614bc5ea83f70cd6132c596cc870e9a0362239c4db02ee054c09884f308e6229446188b10bfe26b427e888f07ee13142648a250a6203643a7873f05ca08f41d18b1d859e1742239c1530cda13cc27e88fd08e611c444e889114fb338444044738262136c0a9817709fa29f4589888b08e62302589c10502ee04c45898b190a5e053c10483630f6a28fc003884696331b2c5aa4b17993209b2589c8af1376223253ec83f107220cc4ddc52f14f919b60a984db026226ec42f886d102e219443485ff16261ff427988630a5e13f442e83f719c2072426584c50cda1a5c24f8975032e1cfc58ac74f02252c4e4dd886510da205c26d815310d217fc42f84f310c614bc27e810510ba0fdc67084cb14861314512866b0cda126c34b84bd12ea0f540cb8c5308212c460ec8184961f210c519c2091af526ee4dd88b9112a208c5198809130724ac49b8bbf130528ce519883a952f02cc2bf49bb82a6136c54b88a51056230c4dd8811039624ac49b83a9074a0bac17284f309fa1c9c458888f0a62065c3d149bb952e28cc421420b841626ea54bc4f302a6136c22f8a97104e20743fb8821039614bc27e88fd1036072467086fb074a234c21e866b17752a5e22f84f302a613f452384db0a5e29e41bb8131152e072c5038b6905d623da54bc4db0a5e04c4406880114fb0fdc4d684c494f334ec23683a694eb2034538c3f71001291e4488807039624ac50383a512af24dc4ab4a39839223da519c36f1c2928ae01e8b38874f0bb430783a6944319445d0420b8682082c1a94a0b843a371a4ddc34106a60b5412c499985be2c320eac3a503961fe20a9c4db02a60d1c0ea886d10ca13cc1f1c8630a5e09343638181937a1a5c0c084c683ab054c12686c703aa22541f18809068e0c3c0568339029a0dcc1d283a305c60ba413f895504261a4a1f1c1d502a604143e78347049a1b1c187814f00f220ec5238ab3003107560a981d5068e093436384db07c626642008c0913762044458888f117e072c30483a9074a2354619876d05d20b8c1b985290bb22d4c0a68a2093771b1c1268347137627ee0e589db874a0dcc6af41d582ee054c4dd81050fae0d1c12686c7061e053c03c8843148e07521f1c12107c617640df8dcc93771bec1f189ba937b14bc12686c712ea1bcc1b9865f06721aac58649bb8d8e09344cc840118120d1c098830f015a0ce40a683731c320e8c171827f04260c7419286990d3a0c2c1868975110a37c44554999868e0934363806f0c32254c143821305c60c741d1830913f50f8e26d8347049a1b1c2e184c1024213dc50185d9067a11141b9830907460e9418f81b303a603ac0aa804500c60f8c3cb41d595661e9a0a9c6c709b604c40a9885f10da205c43281d50ffa24ac49b84f309fa) (ReplayFast.packedGroup 6 0x24de26f852f113a2304494c6cb133a34e437d88fd935a189459684c691ef054c47b897d100d23de0a2845f0f4622b43638c9e8f47054c4be4559995616a2195c165162105160a2818390ca060c4118895130620243d182091075060e41188951306202441d83630f9e060a175c92b126d0516175881706560514431885f026204144944145828a048436485c311fa004c005820c88ef10f44698916883b1b240908aff0eea056c23b840286570bac679895705d71074082814502a60bac1958a471416288a195c105061e1b2409084a30676134c1b9852719510bae20e80ff020e04140a2820d0ab20bac40e88f685d710740758105020e03fc0a2820d0ab20bac26f852f026229341954559900e1ed40e5883906ca35941d2420d861e1b2409084a3015a34ac5b5820d0d5d10760a98145061e1dd420e85591042288e414881d1445291e4578ce5100d15660a9830f0eea1564505ca47159e203c4018a228ab3054c18787751416137c46888af00d61b2c2ac837310722a3c4234a0b82a60c3c3ba8a0a949b04346704a0b829e054c526803f14ee12fc1048aed162510760a98145061e1dd420e881d08be208447bc9930fed10760a2830f02a61dd447b84df1122117c41c880706ca10740e58a0b11552f2e31b8c7291ef05140a9845f061e1dd452388f714f3072c5b4899291ef0c3c3ba8a470a5e04c44d688f7098e0d944c3810d14f22bda23bc06508ed1dd6364812102b605640628938828b04c40a288171796041408380ff0ffa1dd43db4b8199ca21aa3bac0eb10be2e043ba886297030c4436484a30d5e16545c0886699eb14bc2634bcb828a2f2c679c86b0d96054c4be8cad9a36218a5e5c14512af205c42f8153026225f4431845f12531ff43bac4df0a5e24ac49b87690eea36b44ba8bd506f219ac0dc8cd319591dd626f852f0d2e1b443698775098e1e1c28d8bca883b1c6449441a388b633020a2c30f0346207420e8145020a041c07f87f70f42072c4c988210d92128c4ab86ae99db14745274957841a37ca20ec1a3103a170c0a989570fee264c41081210839264e0e5852f09be0ea437d83a50ac610f44698992883b1b2448984a3083a100a4abc1a3103a054c22f882914462084090895694471b2c29784df14a214642898d191a721bec335891703a60ea44bcc0bd0ac5255e2e180751025068e0d180eb020a2efc37d8acf063e0c94401830b061a086c3908c850e750cae2e1810501d604c4195831f0d3223dc1b282eb100e041c07f89751aca1eba195c0eb0d920c9419581cb074a0dcc4bc831f106a0ea4186895685d7072c1d28325063e1a641868b5b140e0bac6ca8b44865717a470987f8834704c40d1810d02420cac5118acf100e14bc26f8ce1935a131a65dc3e7007532b621e87869447117c5114c9f923220e2511c91914ed068e0a98c9f14462b3c40781a314c6201a0d1c6c90bfe244c1fa81a2995329041d281cb101d288e64f81530262288c47b8ca186ca385253cc37314f123de41c87f903aa20d429784df03960ddc47b82eb0751288e2e186c919420d944c3897906e60e445118403145626dc0ab4ca18ff220d40e589130946371c20184bb07ca29ca64fc45f149b170c0a98a4d00ea24645a5c6a5097124661b1869080eb0d8c364807504161b241c889190086288a526ca4d14ef210441c8a638a5e2c62526c6c91082128c5268b1893ff0bac393497986ca082e187820a8ab31bdc2ac83a492330e441c780af14562d2a47ac6ad08ee27fa239c5850be2173a0d1c6650d92172c2e88695046e2abc37983730a4e298c1a0407582421b2420189ff1446134435680a9013e07646b48157068233b403a4153834621b445c815308e613cc45888c309b613f444782b509b6230c27e888f07ee290c2fe8347021a053426584c9183e14c434f869b0b9e08dc47a88c3111e0fdc2fe88a504fe0a14171861d090624646b986610b3e311c22d8a7719350ad61fb85fd068e04c44bc8811039624ac1d28373066e08dc2e7869d0d36163418f84c5099203e429882b492f31f5c4bc4c63893e03542644c5383fe173a624c22504fe0bd417e80ae9843040c07e87b29617092413f41a3834621940a988b508e62c2c086812109fa22a426d88870bfa0fdc3328c1e961722d427984fd16151e8e08187a297cb2a4441d4b0b9616054445484db068e097444385fd07ee041408380ff1772202400c8c431806091461083a2961713f445484db112a0d1c12e88870bfa0fdc5f2880912562ee429a85371806310c1d283a30366071c0aa8045082e10542298027143a173c65781ff1615310e1b986f118aa0cda604c3911279300e4958325063a03e434c869d061634642e78bff8e421d7c11f4be58f9e25e23d1c0fd0031068e0d187a30a5e13cc43147a38346054c43484db17ca0434090886309fa1e8c42e4be58346054c4348473068e136c279886309fa21742fe83f71773131434b869b0dee35542e74a3180c6040c5d8815503b202ba4bcc347020a2ec44b7814f12f20e4405741a382a6136c09881a309fa28c40868121166611bc29585330a5e22bc36586db14a2155c58483a896672eec0bb8b33113a2304471c6cb14a234e44ce86fb1b5a238a599cb33098e132c34f8697093e11b41fb86f3111a19ac643831d063e1d1c6b54b339122)) (q (ReplayFast.packedGroup 6 0x1b1c48c869103021b1c1a3810508e6043408e862311a201ac59e462392a6093436388af14a2276c2ab896b1a72197c5864183841a05140a98183112e188c26f8a468c4704c4523852f0d0201bc311810d16651a06523852f068e262408684c70d3e1a5c18f8bd501d6057c0d983a90d02158a4c4c34702b603ac08380ff063e32a41848373151e0cec49e86a519b9225e0a98d6d028a0d1c0a9891908e6047444b80691679225e239811d020a0d1c0af81e5167911ce082834702b605645d8806312721ab45ef84ba830705141a381530d92048420e81831292100c03783a7924e041c1e7420d828a0d1c0a983a70f8608341f1c69110c6137c1f1420d828a0d1c0a98869041a218c29784df11c6217444b86a5182e26240378347124e1edc239893c912f0d1c29784df11c621744c4806f068e25240ad892710c3041c3db447386e626aa106c869068e054c364818308060d1c364812102a602b411b818307ea08342398866874f218444b83a692a714bc2638697137924a612686c70c2e338c4a9489782a605141a386c712321a440c0c181112d236e2cc89988303137c0c04897849a1b1c1a389fb100d06062978153028a0d1c36389190d2209340c0486182a605141d383470d8e2464348824d0d8e0d1c0828beb12d61ab458681ab06720b7c0578069157d1a4612686c7068e04840c18a030bb2252432e83ce88bf0d1c20e80fd12510e9e44b845f074e1a940a2815310c2137c2978691113a20340e58563087a1bec1d483a5017a0dd423b8c230cc62f52348c52f09be0d1c2f8869108da0fdc4c9880111b6262608689779c22131a46dc06f068e249c60d815b0f5e03ac49e83731329218644b845f074e1b243528145068e054c456880703960e941d4837305c625dc0378861066a09fc1098719135220e431b88da90c30d1c60d886092ef201c0e585f1074a0dcc1d48585068e23445e686f10b9a08dc19b8977028612e24bbc5850b9a08dc171827f04262a8a4a6c06f126d225e22f83a70d9210140a28153112e01bc4c4893787ca186c21648978d9223443648131112e2274456888b101a14bc0e481cb177624ac37d8b390749225e1a388970a5e29e44008a750bfa1a4244bc6c90d4a1a9c35183471156201c4d881cb140e0e941718373151e225c03489370232047419a87b5015e089c6784937868e24f453e81170f69225e35289b10d920d1c4308119066a1ed4113827e90c30d1c0ad893d090b03fc3da445f874e1a940a98bea874f054c0a28347112e117c49b8861123210140378347074e22b4406852f09be072c18783a50ac60dcc23d89ed067610a408c8aec874f101c1a385850be20e9c26f8891100e072c1d2830f06e60ce44af82370162173c4a68b44874f17c42c28347090a0c3c1d34485868e201c37d81cb140e0e94657830f06e60ce44af823701621734378848490c305141a3812108be01bc4304937828a117c03783471232054c082806b196a2cf222fc145068e24640a984030306117c49b4957893612e244bc145068e24640a9889712ae25dc202842f131322ec44c880b132622aa217c06f068e186c4ad842f085a0fa44a18bdf02320574066893892ef01bc1a3812110c3252409084a3124e2182106c34700de04840ae891912ee032c68b8927041925de1a3806f0242057419d83370d5a23d412484d31396345a4abc145068e24640a98403030624de49b8347061e14bc4688bbb021a0cec1b98d3b11d629d249bc347110a22b4448880711a217f450381cb12560b8c1d28bcd061e0dcc378895f067602c40348119152a2d1244bc145068e24640a98897061e354c1b38977015e04140354929868e048420e81831292040c1e74919807e010405648fd823203f40ad4897828a0d1c0a984030306225c45588bb111214bc26f88e38bfa0fdc348489782a61c640828c8f0972129437186491c3d1e8e6a487968d2338245dc467b893613121d3c6651a022fc44d541d5901a3524400418382422bfa0a2c18303aa051440b83a70ffa2e04650882e8bbb065c26343a790d21b1c0a9845f10d61b2c1d38919105d0e9e082814f061e1b1c3e1885f0242244c2518be1018e0fd4269885d0a4e139c30986f71b5a28941b9876b186a063c1e78ceb015d07560ea8145104e1a44082810701fe1fdc3d081cb0622373433d41d58d2205140ea830f159e041408380ff101e238c3d78a510cf60dcc4c48ca883ab1e8c348814502a6041447185dd09be07540e5889683ab1b1c07f8107020a0c3c40187af0cf616641b983910d5e07542528175074d17762ee880691c722744c1880c8f471a440a2815309821b240908105020e03fc48984a311ea0f3c35785990bba2032348c691103a1e8c410852f11fa238c41448fd8d221e8c41084df0a5e20740a9813108be1fdc0e585630df60e941d480bd06ea1cfc25c874f09362f4a47bc74f01b11a465678690912f2da44c145dd83960e941b988970bba22444c145dd8d8e0c3c09083411226128c2ee86ae912f22744c14691828a054c09888f70a5e137c3488803112e24a44074897901a1fe41b286c710060c3c25c84a5094e0e9c0ba80a507222a7c44b889f0f5d0e9e1b284df06aa0dcc1d3469191ee051422f8131126e23f41b186c709821a4247ec1310df6137c2978841106a1b2c4ce88fd1a71) (ReplayFast.packedGroup 6 0x1fe02f807e943f13dc50f4bcd86de28725ddc3671b61291e1b28a46829f04040a74bb989fa305a2f9c6bd0be514f61b1853c900b1a9c4024ba38d8637ba5cfc6171b312e660f88d7e93d716544f54a778d9229da063c30f018d25c63608e3e92b31b0c712478f8d8625c2232c30f0f1d1076232841c84af0b5412b48db8b2225623cac8db0f2a20f25c0c30d063d2cf6307826a96771a24345845709152ce61788b33838e0ea24eec6c913b926de1d183a505e20ba44db4b318ec208fa596c64f16412c4e00a800d1c2d06560ca857e962306ec5d14aff973a2e62577c169030d2bb602a826a95d311fc53f4abf80d2057a54ac5eb07ea13224f4c3f513d129e606e835a94131b1c50444ad82d231f450a80e9011a12b429e4a77895604942694a7582da2b641aa4a6985961732526c65516491e5632786e88e6b1cd43ca44a195a612843504a478c9a0a5c15c4a238b2616ea50ec6550dd1283e05a801f18f5282e369852b0ded07e622c81f88637084c53440658636019442c49ff820e248a4fdc3a905d627fa4dbc1b7135923de3328b3086370c6c03288509193164c693431b80ca0c6c422469189e625f218dc9b700ca1a4409888c906351a4603289b711ee215c251869091ef13cc26d81310637212c42b884f0d96294447b85190a260ddc1ba8bd5063626720eac1d5100d276e4278d491091272e5f38c26936f01944db8e14937b041c70e49b786ca20b24d6c73b0e4e328c34948f78df6213c297884b16761be41d1869705920514263873f11ed2666031815a932f0d9c3fe49958be2283a4c9c22b0505262611582250f7525fe17a8da892f303fc430495789ba18041fb8c9692a714bc26e8cd0924f166c3a748fd84120d8c35684a5094e0f441a988a3052e0032474c3650d5a12942538681052e1ba432a893e8d030d4c340835891b72c845a6883c91a3193422747e98b321d3e18a86ae8d2333945f587fa841b19941064681834e05d2311c31711d114f618b81691aee005226bcb7500b111ce70f84bc883b00cc1f942dd820614f215ac4d707f507e622e85ac8307179c2f08181840a0b720a9c0bb0afd051605c897880eb19945294065828a01941a3886d117201d440881cb02a61b1c12683a905c60e941b985d913da0ce408c87a70612018c3f44153828a21b40a9806500ea204445c81cb068e060c03782b5080a0ea4171818101d603fc08383250f4e084c4a3418180de0d1c3eb815b02be32d408c81f9019a10a41f3884303021e9a15ac06f068e1b240908cc9083a25241d341839186072c447840309ce332445883f7074a0dcc0c1834701d603fc083831f0f4e1a7c51a893c8307139c1fb82b5021a255c2644075828a21b40a980650fae041403a86c708e60464421818300c62a843d34183868e057c0f2869080eb04140bb88b9068e1f5c461818311622ba403a888f00de01ac47e815f196a02bc0d9824907520b8c13f8843044a08ac3d34075826217f41fb82b5021a132434f869b093e0c7c18e85cf004607fc3a24065828a20ac43680650c4601d44084623959e22e203ac14502a625fc03a840718da22fc305845f843a32ac18e83250b52169c185830d004a068a03ac153028a05dc098888f0802184c03a88bf043a32ac18e83251ae20366185830d0e8901d608287d710861a0425f84b907e23832032c14510da22e44158153118601d457488b101b201143a7888f00ca188c0a288c31086054c098817711a204143eb83e508bd1d3e0a2886d117217fc45283f7144a105420b88db1022072c1d483a505d60b9465987270aaa1d3a46dc3d502a6323a06cc14510da22e406c8623959e204206cc0d9028a230c4218153026205dc31188d1917e087449288a9863a0c94185830d1875188e08287d707ca188c22fc4bb094e117a03ac8b910861b2409084a309a6265c03a881103960e941b9830f06b60d041478d7880eb0484421810500e903660a2886d1172230c2ff88a5111e100c2738cc911620fdc51280d91022072c1d483a505d60b9439385310e9f065c26540d9828a22e445287d702a604c40bb8105135a13142648531021a03640ab874f03b2079439f82c3015d1f3e10488428d231f5c42346818b221b1c1888253045208442f5828d052a19e2311c3e904622e7a22fc20907a108362e6869516a906061228c48828b05140a9818108be1f3c3488623049a1b1c4328347015a046408e89db0366057c083820d0031188e12686c70f9e0d1c03180690c46046408e8019015e236c4f646238d8e111419e83130031117e0c0814502a6249c45b86cb08be188c1a386c9024210744a480ff020e0062311c40511a201bc49b8dc888bf21940a2834704ba054c4ce845f1012188c03786810242101449b863f1165188e45a8895110e100c3118cc91151117e36588b5068e060c08288a9097e0f5422f888707ca372222fc5fd07ee2bbc22f492783021c6448cc83b112f0d94373468180de0d1c0ad8927020e2f9400c4623925617f41fb88e3180614d422f8045082a105c2298027143a172c2e7866b1925117e47183f70bfa117c08684c9183e1a7c378831f17fa0e9222fcc4307c726dc0ae420d989220ea0c0c145068e054c10681810f860f8c435845f19ca1ff222fc8690d9605140a98cad03071b2422f4181841a05141a381530306))) (q (q (ReplayFast.packedGroup 6 0xbac3c34df1917622744c08855107e31dc192880d01d635fe1b18bcf1afd35de0e888b5101a0dcc3e9885506c608244238bf5179e04243d94c498e1a341a507c1c301ea280418f83a906ee0dd41858325141e04fa5d3c89d174e20340e18a0106ee29441d4851f0a2e31825d3ce31174e139427688ad142e222a5d3c855061e0dcc0bb855302620e7c042889d14a2267431b845d1892084c62f883f0f122a2c28185070a0a2e9c70f88ad156a17046bb84c69893215444e8c7f168a02c46bf48d9839a2f2c3e1885b994a31fa3e1cb45074a31241d144ad8c7e18142d242b5898e131408782b4809f073c0278565017a09b216ec3df19f508d641788d9046a219c1048df105ba08c43db84ad029e211216ec2091be20d8c3e182dd1cc20fc442d4b97891a2e5a6efc21506160c7246cc7c31bbe23644178363130e2112730c4bd0d52129472585be9bbf20bc16ec2091be20b725e5c0ef17010b761b18e62846b21ac4178e61041208d43f08df11cc620bc1048df1105e082473087c305ba216e43b87b702d2377a16ec60b043a18fc2d386950db20874305801b19ae07e431f8b87135216b43908cc10ebe01545938269058a090211ac0850c1620bc1048e610f860b7473281e916de01941ca828f17ea0d5c1a987b702da1ab4104859f04ba21ec11a83d507da2f2c42d4e6584120b74731c209031a061c04481690f6d39861b1882e979f07b45e74d2f8a0e1a8242dc2090a7a216c69787b693e316444f843a780de13cc1a386c9024233244a483a702b5046e255811b09a934ae1e583c303e20e02372c36b0dc92fb60b6818b1a56022456c4a3b804e28ea599cc5f1912028c48b8c61166505060a080db17d92d9e1f383df16cd397e35784a71801397648d83569cb727fc30d894d137e089c1e74e598c9e393a72bc3e518de16fa526ca4d105d3956354859b19bd394e2d28e518d3a0c7a727c44f002e003400a83cd07a212da51ac92f097225de3528bfc8d771aec4bb4997864a03d44cb433d8d5a126c51a833c9c9b199c11e85d09c97194c3258b24992301446484a4d8c9a2932724c1a30b510a8e1aa82a306b5391e06e83549c8b0bbc17389169c871b3431e86d89c830d4c6b487049c7f08243ee4e3387aa26d2718c6cb0d661bd41d1867f13392bc626d84b9097e128c25383e715e138362c889c3119626fc1138e0c9c5f0fc45174d7b8d8635ea715c209011a020c044838110ea21dc6d38a869c4b1a24346866702a532b63308cac9c4332241d183a5036e318270ec0f901e2180c31f86db13c60864391887e9c2f0e046d24e15852e25cc15e4db786c62bf41478db69c23347c2df4dcb8c06372a56dcadb0cda25626ffc63f1bfd3826329864b002937fe30189d69bf713bc6134df78d4a12da6f9c6f30df20b1c6114df1821204043db4deb820212b26f3c24517c1315e0e884eb0ac2066c5b485650dbe1b7422b86cd122d2bd60e884eb0a3a2e341638c890dbe1b7462b856516d2115c366819b15e9352e1258d4a9bc707cc71c80648d6f1adc1fb85fd0b9d374e0c98dd29bc3035c3504ddf9b2e257258ec2cb1639292e3618a4b15b532ee1268a090d56179a256c363062e12b257cc22b011232ea53dc363011200ec53d8af89baf1ab42528bfc9447192c5114dcd8a3a281253cc31714f12a9e1898aa69a230c3c1c9878f06c634426e4cd8f063d35de0868d76857708ac15d4cbb80ce32ea6e3c5270995371611382809b7b1e1c3678c8697b713bc5ed4ca5844232926d8c6c304920e641a04d9996da16fa6cbc18b0182061a6c9c05f045600ea6c7c699139935fe3e98847107d35ee1c983389af317dc2e64d7786760d0413b834e9adb0d3c19d4d6b979a2ff26b4c63105b219da5fec44f002a2ff215dc08105752e0e0c98b828ba72a2433b440d8ba6173420683f89acf224448b491b8a1a246a6afc65f158d355636786a09aa31b0c56389a11235292e52587049a871b0c4f64d418c7e275a69dc6450dbd34c612182109a5f022415f4d2b8316061c041895c9a4f2854046853c87df0fbc49f4d1b841220b268cc2090f65343600780070fc533ce59c89ac8ab308742ac4cdf909a12dc1ef8cde99e320fc104853d0f6533ae41682090a7a1eea23bc66b08ed01c61f2842d084e0324038802d00562f72670c62f06b1337618b83ce99a32fcc1a04cb388ba1e22656c58b0b9517e62fc85fb103532a663f8d9501de2ae2651c2371a05327e084818c992f04040848018846b08d401c8dfe9927107425f4c7d897212dc4268101079931b6282849d098931261748b1093ff0f9430d894b13fe2f72622c3f1020e12fa58ac039079900160028b149887129470f84bf020e0f444f58016974b041c5d24c3b861e0d8c5458da711cd308608081090fc5306e5bc86e8982f1b1c1268340980705a43d946338c66083c2ce4bfd801a005c5b54bf18d3a169246dc61711b52fae3e980af184228fa0cac36706ca1fe205cc3a5074602e40ca44758d8e11d203cc30f00f12f4e3618bd2943f186450f4a218452288223bcb6908ed2a5635b8a9492af1af44ab4af3951e2bca0a9c46b02a5083635c820c91ef1ae447b465d800e197247cc6c711f111d630b847480f334ac03c4be58d7a359a518c6c918891bb60038a308d1f1a3c3764be1802231225e9c3471a61) (ReplayFast.packedGroup 6 0x2e9c4618a5d14ea336436d889d140232247338b83161122b61dc88ad104e0d0c42a43b98772209c456c28b116a227445688c1160a21a4479870d1186260c4068a15107d2c1614588b5140b1c4c52a48ad913a317c41f88ad10d228144068c891433028c7304a05851622d40f78e71140922b641f87f105da2ddc5e88d7707510ee63f8889d143223041dc88bb118e37fc31f822104321b6c34a86cf0d9a2f2c2d286df08b223921dcc3b910d22864460828b116a1fc45d388c3107e297445684e510aa1e3c688810d101a03d45bf4a75851622d452e8405045a1f4c27c861b07ca24dc4a585c11cca019c2ca8879160929763608bdb142e100a28bc0f50c7a19145e5831f064a0c2c11088e50a2e293a50cc3b910d223cc14588b50e1a230c3f8889d107e384c45d8a15101a070c4db8c2b06ee33ca50ac2010caa19346f483650fa639c45f648f3912e20fa1dcc3b9051622d43e9883f05f60d741e583c303ee0e021dcc83f10aa0a2c45a87d305f6285447983b9130d285642a837d06ba0f024d2c06f024229744a08e389303137c67a497d868a0f041718a13023a055450c833692a70dac54089871c71222e05984168c0b0d3c1a6851b86fa0c3c1a9428b8516146c26d84df12fa22b228dc51b14ea254c460451b942a231c45d8aa914ea230450a851b101a0a2c3e98213130220fc413836f0c0a0bec4f3888b0dd1181653a88c10a36203450a88bb107e0dbc10c82211302231c44e8869134a18143f881d111de2e345e582c70e4231ec3988dd3033630cc02d460594ea18144604a75942a231c28d880d11760a2c44e863f1cd220fc4ce89cd1552317c36f88c30d2a084c4c08221043214642d2882711ca0f541b18a05041229d45e5887b103225fc5f587f0986f0dbc6b5864d0dd1254e31b8201107d222e3268bed1bd118ae115897e8a370a2c50a88bb118e2e54460889d0a361fc427580f5038a04e446a862b10d234b41b08aa50dce1ba44c082210e1e20fc41388c30c9a195473a8cd31bd22f0461b89c48a370a2c34888ad1b1a13f4678888a8393120c66189530a5e146c2b181c9037231746f9868a99e3227450a88bb010a137c6cc886909062e544608cf11186254c2978563039205e40dc89ad063e1a646d64cf18e1e33c43734d9989be072c503876d18660ba429889ac9b1b285446384df051622ec5ca88c1113a12fc49783d51b1a21a40e5892b194e23544698ca504422f045ac85a49b1b20fc1b586e90c9a19546f44d2d8c6e1ba4678c36b107d2e5631f8a2f8a3a1b7a50ace7f118228544068a2f05161f4c5ca84bd07e20fac43b8a2d0d96366441f88c306ba36e44988a9f052e39625cac6a90d5a1294253883f06ba1a0414982970f6637a470f82311b192856517828b142a0f9443d84bd0d521a94252883f0fa628140f58afd03b60e041478e5e942b28bc1458553142a20fa532ce6918be267436f85190ef62e5250ac35f0fa638ac50a8a050412079c71787b2945f39fc460828b0fa621a451783f107ca0fac445883f09ce29941b988771a5a20341b18da719e134b60e58dcc94cb21a441f828b11d60e9440681b3140b0d8c60143a185d20e845028c330a26066c48b4a2f90d239fc2a9871b0516021425f84bd0d521a9425284a31d02222c5328a2f107e120c0328d2d0cbe294c34388270c6e08b42df4e8189fa1fc40e8883f16f6209c30d822d129539fe709883e928f089c4a34e7d9c72052c4a0494d89fa253273dc36b16c139e603783490511297627b8a5c9cef05f46db4e7387960f1417f83809a3303f40818d1885170a2c41f4cfb998a0c7a5c2c31506fa33ec4e9428b851639cc3d98e71021620340758ced11820d9454f860506fa2152145ce71101a03ac00d8107006a00c43f88cc711820d9470986e70402278431b86551bd2140c252884d09b60a2c434862b838a22741d48a01141e07341748b85139d0a2e45d8365038a227438788c30c062a9446a89810432209c17d82b7051618aa73ac10d021e22b442a86c906862582315c31f12561a6434e862b11c939ce738880d01fe1fc473988691cea2bd44604e7581ba0c5c738880d113a0d94709835511760dcc4db4e7381ba0d744e988549ce304240808d18980708240c38c9f180539be1a48d2a9cdb0d846844d1580c634526e2c2451b8939ae57e8db7051e05fc15e44a1810a12826abc31f06160c940e88139027e0e941d48197016a007c6ab4a75907e0d8c3e980890106023467888ed14e939a636785130db1396643c8de89b331b2c1c188c29acb0f2c1e28387126512ce25284b31b310c1e31b830695eb2bd44754c9f8112327a67dc343048a342a5bcc3631b6e062243ec3e519f5181643486e90c0a222c27e89bd12021ecc27e887d125e2de441f487d90d2041440681cb16f620fc4138a9110a9181641f864d0caa1814082810701fe20343d98d6511d5181672c8e6911761814203800d138a24bc1ea841d005e00e437484fb0c6e196c45a861d090621f417182b718e6209c1418289068e096a734cb4d07e227140064e599cb22d8441f4e59880e1f4c1f989c5097a129c1e88c1b107d21f6374863710f9232625b8ba11192129472c4e67921621a2732c6530c96398c0068e090f65398e5b68ba09b331aa42538d9907a12a5e1d1826704da064c1658a969cc3)) (q (ReplayFast.packedGroup 6 0x19945f2810d1a9e23da42ac007079a0f4426d84b6907f02a460045c38b862cda319c5c30c6520de2e18d6882af38340ab48279a96055a406c9f102ad20162e18ada8fe3170c72047e98b862d0a3ebccbb02ad1f5660b81568fa72a540ab47d19412055a3e6cd6302ad1f2646d81568f8f1fa40ab41d58b8607523e0c5c3106d1efe49481568417170c10541838306055a063c0c702ad111622281568f7b30740ab44318862055a3dcc90f02ad1ece40281568f4b170c4fa45d98bb2055a363c8f902ad1b165cf81568d7f287c0ab447588ea055a358cb0d02ad19b62e1866c8cef220c0ab46759542055a339cce302ad19c655e81568cd730d40ab461f9372055a30ecb4f02ad18664e181568c2f253c0ab425184a2055a125c24b02ad091e123815684a7094c0ab43ff87fe055a2ebc5d702ad185633981568bd719c40ab45998b32055a126c24d02ad179e35f81568bcb1b140ab45e38c2e055a2f0c61902ad176e36381568bab18540ab425b8b86096a12cc5c304b1174e2e186768b3b17ac0ab45978bca055a2c8c5e302ad15b62f38156889f17840ab44058b8619d2201c5c3118d0f8e2ea815687c3176c0ab43b98b8616721a5c59702ad0ca62c881568517170c20240a78b861872052c5c30805010e2e1861e80830f1c1e282fb069900fe0128414807b26a401385a4802303dc5fc400f8bda0f541f985a50c3216140ab40078f82010c01f80410022003c003830f06820df43db8373007a34340528a010f5d0296008800f000e0c3c01f804106820df43db803d1a1a0dcc05288ef0031029605287d50022003c003830f06ce1ba4683879b186e12940b68d8506b215b41568bba807b00fc02089590fae00440078007061e0d041be87b70d6602b401e87c900ca0d1c3de84fb13061ebc0f4896c814b00fc02089590fae00440078007061e0d041be87b706e638c2021c7c1007e01044ac87d70022001c00786c70d921f34021837306fa0ca43db80a70faa02946ec8018814b1f540ab8011000e003c14580a50f5d0a2e0bb85530d961f3435887c914a21bdc37a899d0a6a19ac65940a78fae0044007800702ae1ac435280a70f5e0d9c37486650df2149c3cd8d85179a2342053c011001e001c3db80a500ca029a052c011014a029e5008d0c814b00f401f84fb07c5010e3e086c90f9a1b1c0ab86b10d4a00fc02089590fae0044003800f151e0a2c1a5813100860d0c3de80a502161ebc07a80a7140a1f52053c5ff0f92294455c831f1912147c34e84b90f0e13e43358c130f8d0296052828b0f82010c22787d50d9200fc020895915aa154452c86c702ae2a3c1a187bd0bfe1f341a584e50d621f5c0088007001e029c3e383b914da1e6c3e883e112f5113e3898d0687731f0401f8041014a25643eb86cb0d621b1c0ab86c90f9a0a2c1a584e500862a3c1a187bd0bfe2b542a880a70f8e29641cf8011000e003c3328ab70f3618dc5cb897a814f0fdc02a8417082a11ec2298dd10faa1b2c5aa8c4f1c9a32b453f40438d921f341a58a8f0d8e055c358803f008225643eb830f0022003c00387b709ca04c43e4834f0086283c3d7404389ca004400780070f6e154c021803d0f9205dc05387d5133a294422e83b90f8e13e449b88d90fa10ee63e485fd07ee31b43c4858b1789029e053801106ce1ba41a98da71b4a1e94227434b951e00fc02089590fae1f240088007001e1ee41a283470f6e1ef44c18d450f5d0a2e3e08a8f0d6200fc020895905161ee41a2806485171f0436487cd0022001c0078019007e01044ac87d7151e1b1c0ab828b069632843df434b8a5e2c643ea428b8f821b1c0ab839f06861ef42ff87c10d921f3401f804112b21f5c29784df0d8e055c35887c90d7608344d5828b02220b2c36886d30ed62c8c0e785628517010c020803f16aa1bdc37987d306e6197c36385eb0d560d0202fc05f1325055e42a828b116a055c434834b03ea1f4c540883e86e32a5c1d4415782ae20fa0a9c6890d1a064c167815282af055c14588b5069607a41b18d191805055e1dc88c1101a22740ab8491104d055e42a83b9073e055c1b8880d06962a441dc88c1113a1fc445d8e1d1b9112466448c5f1431055e41f83b911820d2c14588b50fa6174c0ab837309f622b447681f309222c1a0abc3b911820d2c14588b50fa613ec54f87f1113e1ecc07f8117062e0d4c1aa828f01c237c447f80af02ae01a4413489f820e227a3f8c34b051622d427d8c4512021eca2e9c3b9073e1fc4461871711e621544c385d3158d23ce1b988f307262152479c3b9115a2302461c7f10772230446183730e0222b2461c7f1051622d42b387d3118614342858355109a2b62461cde9150e0a5c72e47f186960a2c45a84fb0fe122b671888c28fe30ee4460880d06960a2c45a889d0fa6215462f80a319120c3c4c387871c4223fc1758373104e0d5455d891b0af50ee641f836506960a2c45a889d09f6240450a82010dce203432686550e1a37a446184a51306213442a882715221eca1a5c3b9069639fc46043b98696230414588b5115a21a447988bb0e1a230c3f8889d11b10d2e14588b50fe2297407a880d01d622b41dc834b1afe20fa52ec8ad07720d2c14588b50fa620fc52e880d108e39c41b18bce94bb0a2c45a83b9115a0d3c434831f0d32273445d883f0fe2) (q (ReplayFast.packedGroup 6 0x124440448b99076211c10483630106325c45c48f990760d8c64f8ab0917327bc0c647ed86ba23e415b462b86ba076c4ae890f1b51052617e82f5015d01964c982490292250200cc06510ca20ec1ae862b10a20df400c80c1130e02ba060c19d15950066032886510760d741a1837d061e1f445448019101202840f880c10fda03d458388b9130a24c42e980e11aa12c1e007883b00ca219417d899d0c6e31bc160462b80ca219441d835d05f618ac1e0834310a12bbe2f283ff186118ae032886506fa214200cc06510ca2bbc41d820906d2257450a816902fe18ac00c4aef907608244328369192e2bbc64f8018956320ec1b18209160e00643f8c16907c3365c463818685770c3c1c986c30fe10196042839f07c21fb4032800f10761b5438d8851061e0d1c1c986c30f1e2a446bd8d53116a093408e8bd31a6e006455882ba94770d1c45ac1190f1d12b61898e0487c30f84459800f112a12b420388878c0618fc6ff86db0442086434a85a5179622d422c8cc0895b0f84459800f112a221c6ff8bcb18be273410c86950d9e34f425643e187c228ec41d822d07ca186c2de86a90b2a325c25e4a3b82620e7c41d82091bd6325c71780188a2f0a5c32582be87c3003c5a0880901ea225428b88b307c2293c1d483a51912147c0cb8c6087c304c41f081388a2f03d418f86990a2e1b6a43fc6030db61a542d285a7014628ec43f4abf83e22afa5b3c1f10c3d2b8e090878e957b0c3c6bd49c387ca01bc4e1894d044e08bc14588ff094603fc25d4a5b8b2a0f4a51bc349146d24561f28bdd122a12f24fac3290d5d26ce47c890f054a0594530490787fe046a45bc6a90b7d19de2788616870b0d0c1b08e6d06fa274c1e282f912e5003e007883a867f176c12686c7094e19da153c64913650546034815c819313f44fa40bf869209144f6833f070a236c4b18993017e032452d403393260572007c2a7116e2d9c432890710462b8c1b586e916c219546ea84a5001e08ac1128019120203fc27e8d46801f12941b58b6111661ba432a8637120e208c1a482fb02a2003c5dc8033092a25fc55e400f801e39e41f94151894a271425b80ff02a2041c27e828904fe0064053824696cf22dc1538865120e208c1b58e7b11661b9c48f885106860c3c1be89d30fa2328c6854b198b32176c18886ae95d703ac4e24ae390ca0dac14b851b10a124661d380a519910a9e45b82a7104620ec483c90716320c72483c69d0402384c31b88b3163211e21f1c6c31a6d0f8626d8aeb18a22b8a153c8b716ce0a9c404883b116e0d9c3748675179a193464b8a191ba90a9e5b3839f12321c641538443089a20ec7118200854f2dbc2f38919112a1b8448388b3136e20ec1b986550cea388c2528b7910a20c3c5d189a100bf0f8c2f386af13420d541a983e10c2a05c4153805f015d2de6583887906a9241e32785e3065226fc6ea8b07120d2d9e5b38b6f840220ea5b5c3670dd12d9e1cf89190e321b8441d86510caa388c252885116bb2b343198ba2969f18dc5544b4387020d5259bc8db07912c8e3c88b3a9633087470988b287630d241d88933162b047419b4b0d8cca17dc1fb8c5510d12c1e18a8c0c960b0f041aa816512652c0e2ed8d6096030d1c3e84afd8dda29a608e80ae93e3199c53442bb906e1fa415d454b8202152a0efca8f13e2077c4874299862a0a646984ae78602296a340c013052608243404adf8bb633f46684adb8bb60d0256cc4a30bca1aba50fc87b1b46287a55ec99314b60e0457d4819870202bc40c83c0800f001c6b249a5800e26924bec00712f9254e00389529543001c73e4a95800e39da547c0071ce52a060038e6e94eb001c73544b3800e12ca530c00716f1297e0038de294bb001c70a4157800e055a50fc0071c2d28660038bec942b001c6db4a13800e2d9a504c00716dd27fe0038b1493eb001c72d49f1800e34aa4e4c00718f9270e00389fe9373001c62148fd800e23f2217c007085d25a600389689327001c71c497b800e31e223ac00708e924ce003893292e7001c4e4433f800e0cfa4b6c0071605257e0038b0092bb001c57e494f800e2f7a4a1c0071815187e003861e926f001c5b54929800e2b9a43cc00710f1248e0038ad8921f001c5094877800e21da1e6c00707990f4e00383d28893001c22448ff800e250a225c00708950f4600383d091f3001c4b9443f800e10fa479c00715bd23b60038a8091b7001c53040cb800e032a46cc00714bd2346003895e8f07001c3c148c7800e2572423c007108d0e0600383808cb3001c49140af800e02ba017c00702120fc401c802f0cb2284c53d43ed87da119a461cd1b0ff523062998b5d0ac122ee27884ce915b03d45cd489d800e220c3f1839f087e112422586eb0d6622740324883915a220a45accd51796264436e86df063a004436782191b4121d6003887488cb0e7c23248ad873e11943ff80070d960f4c1e6899d0c6e21d40758325042616fc45648838f4e001c1e883d3110522b64e687a8913b13ec7274465800e1edc42a83d107a61dc42328a0f0f4e220e5d187ba88cb001c1e883cd0f5e31f41b388750dd2220c00c8dfb189213e43da87a70f2e1eec232889d0ca21e6a44ec007087e112422587a90cb628442ed8d6a910721543db88830ee2355a441c00701d621d2434c3f70bfa) (ReplayFast.packedGroup 6 0x21465285a1061a1a8406b831e887702142368ab915a610ea1cdc5db073510ee21d88e50b1e378252fc0c5015d292e0b683e0941f14342a74a05894a232a45dc5e5094622ea4fdc3db13df1ddc23649e992021eea3a0c74100b5273e1ea8aea9397197c2274097812e36f2432c09710c900be04b802e8923025c2484887812e221a43fc09710fd270e04b8a0e8f87025c3e141c9812e07224dec097152d26de04b8a6486e3025c1b849ad812e355a4d2c0971961263604b8b589307025c7224955812e37ca48bc0971665241e04b8e2091cb025c47248e3812e26da452c09718c9228604b8b108173025c05c4899812e26b2448c0971b3d220604b89fa90df025c611484b812e260a3f3c09717811dae04b876a8f73025c4aa457f812e15fa3b2c0970ec91e3604b8d3e8f13025c69e4787812e31da3bdc09718491d0e04b8c868e7f025c63d473b812e2f8a392c0970e491ce604b87428e5b025c5a24729812e245a393c0970f1110ee04b843a8e3f025c38f46bf812e1ca233dc0970ef519c604b878c8a1f025c396450b812e1cfa238c0970e75027604b809c88df025c39c446d812e1e1a235c0970e4d10e604b886e886f025c5844433812e273a218c20504b10e6e12687b884672c9400a8017001a22720c0c177021500fe00e803e82f30f141e58387121d055e28586ae8137143c3574097810a025a04cc60b0ab1025e04b846b1131025e11988a108de11c404b8d391149025e0bc888107ca0e6c30c85d50652055c21c84370866026c04c809708da137c2758d670fce191c33886bf08620602236c17911020e6c194846f08da285c44884c51096126c5d1446b84662284238846b0c7e19ea40ec4a31395055e21c84370866026c04c809702f20e6c44084f911c62eac3078603103a055c5d448e382f222041cd8233114210e421b84330136026404b86370c7e2ea446bc5d50652263245dc3ff117521fe31f887e90e71ae4471485f8d722c3241ac6bd156101961a48064901b13f44e1480389f2337a3d5c6bd10e5055e2f181568f0b17ec72644e989d232420d0c393149503060d080c08ee30d2455f475d89ee241a38dc1f115cd1c661a289a4800f0d0c00347158142297a389c4fd1379154e2a9871483f7154c0fd45018aa61402388c5530e3115e62a9871a8933154c24c44958aa612522a7c5530a9d15362a9854c801f15e4007457d8afa003a2bdc57b001d15de2bb800e8b03160400741f383e6003a0fbc1f7001d07760ee800e83c3078400741e383c6003a29fc53f001d07d60fa800e8ad315a400744ef89de003a2b9c573001d13d627a800e89ff13fc00745718ae2003a2b7c56f001d124e249800e8ad715ac00745458a8a003a2a0c541001d150e2a1800e891b123400741e983d2003a0f6c1ed001d159e2b3800e89f713ec007470d8e1a003a327c711001d07be0f7800e8c3b1c4c00744f989f2003a119c17911020e6c3ae889906521754327878502f222041cd83290c3a18641f2898d0ee2271432884a5006a08cc58c884a8f0b05e4440839b0f0a18743d58771094a1b1c42547c7940a003a3d5c3290bc2193e324898c8c3b193c30e4771802e005400687708f0b22643aec47108d6180c34388350eb318dc100467b8c061a1a323c5e507fe15b20bcc60d02f220741cd8bab0c6e20d429188990c7e08044504523845a20320bcc40708da11ac30986470fce1d7420b8411009a02141ea843308de11b433d88a502f2003c27d8759098a1a7c24f831d043a08542914179810a11bc23687851122131424d869f08de11ac2af8b6902f2200c08284bc8f0b13cc613467b88de11b423580850cf6003c5ad855f16d21a6434b8179098a200c71a88908cf711bc23684fb1bf6224433d84b68ebb11ac23686470fce0e6c26d84e1112217942518901109a1f1c3b847599122128c2a188f30242212a323c6131595148e60883dc82f305e418f439b88de11b4235808513d21a7434d839b001e148c44085fd1562139c448841107aa128c5064523960e22944f485851132160c238846b07ca17dc34386370b7e20d4425823104521dc42538ba28737154c4f485850b1a1a5434e847108d617dc1cd885f13de1a1c21c843708660c7418f802304461d643ae875b147a1e143d580f10a461b74323439b8bee2c1c45289e90d3a11c4235871107361f9c4258389106a1a2c17188d71722200a1cdc84b03ea2c1c4528711068a2b041cd890f10692c1e04289e90d2a2d6a4f4c0850bee27a2565c4ed175d2ac6270887293df17fc238846b05da1a2a4f4c46d08e2172a4ecc4eb03a20ea41d086df0d0a15921d0c4eb0eda144c28c81d116d20ea44778d571b7a0e8463080f70e6623f602d8dd28a5315942b080bd0a5123e60b68d889167383c5e689d8912b082447e89c8912711f428c856490cb2f2c2758085115a03d40e2831f027e0c9434c830b003e21445af852f12ea32646d6876a90a32e0c68241df86ba077a411c21d124919661f284fd0cb1202636480db01be0d044f484d48017004c005810a8c5708744498924805f087463b40199366327c0ed895d14ea00bc147887b06a5003e42888650032208c0078895107622cc3158808907718fc3038dec8c5720ec1048c9715620224118862b11f122e62718c4690a30064411800f10a2376c44a88b91013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd608b830f17a60e244e84151996e24ca08bc473061e045c2d78249132605441458771048a121419a842f116105461a3812102a225b2217c347130a28c408c88d0866b121408b85af04921dc44c98245061e27f454a8119066a041c3cb4335822e16bc1248771061e264c24289fd152a0d1c08e80af066a046423984c1051609142178aa10c9e1c3c5d2810517521ea45ca87ae9543041c3d34a95868e261458e815c93fb121423981170b5e09243b88993048a08dc1878347128e04344c28cef01fe1e9a4a3c4e107ee17f435a8bc2890b11cc35a81170b5e09243b88237068e12144a3810d023a050c49982890bda27f41fb84e1178527f62d78249128e045c3b8833502321214122823708e6041c260828b0f2e10bc56287a8928f045c2d782490ee2264c122834702ba33bc037894701fe1e5a4a3c347090a11cc270885e890b045c2d782490ee2264c122830f068e251c0ae8cef00d225b42424947822e16bc1248771048a046409088d1820e1ed23b8c993068e1dc453481588b5f0c3c1a383b104fe01a446d88d1066e050c08b8b4a876f137c180c52f0d75045e27d8aa1061e11cc1a384fd022e24cc18083b1023a2f4c122827502aa0cce0838278822f13f408b8aa1061e0d1c1e088db071201a42a9827f048a0cc41998155076e03fc49b43b780622a6424a84610dd109e60528cc904f1051e0a388b0822f13f408b41479a0622aa08bc347076e11cc0a38117029a029c14443ad8be62c2445f4117861e0d1c4c283ad127a27f423984fb022e041c13cc0ff04f1045e27d83ad068e0c3c4c2893d128227f42398aa102aa2e640318279022e02ba13cc7b50f2e2c243d34147875a0edc1878347028e0a046e282891a2a092403480af11a21a8c2de81170799051e1878347075a2a842d7814706760cdc55a8279096a05520a3c5af068e0edc08c814d028e251c370ca9510e916be1878347075a27f41db84730dc216bc5d5811d029a09fc12483350fd213ec2a986af0e1612942a64bab930a154c27d4ba9820e1ffa5d3c037129d2e7e1a3827f00ca01a459b4b9b970610ca316c34b0c5a2b643584b9786de271437383f30ae6327a5c8c3d517e121c636e86090a321b6c31e887114ca1d0a58bc36314952c1e27784a30d822baa48ac61b12292c0e1138304952b08bc1f88e10951b07cc23ac1e1015d0e9e03783a7129a0a2c23a43d1894e0f4253ac599048e191a3bec4fb12010fbe27f8a8c86ff187437342a185fe243c17b835d0d4e268c54f835306fe05c415082970f5e0fbc55a46298c520fec5ea877d0da219ea314c6ef0d4217143144a678fb238fc6104235846a1ff2314c62907f61dfc23642f985f2264a530c4fd1195037e06f8e46942b28542b04a5d865216ea519c52f09be26cc58b45c58a5e1a6c26286950b8a2f5250fc06f09fa057a4d3c65f134d285605d855e8b2f197c2cb49b38a5e051235fc3430c3a001c58381e312660f0a29cc6bf0a71226e1ea84fb191d21c64eb863d063a329c61480968fdb1c7c397453d85d23132239c343049a2c0a1bfc317168605bc05740e78026002400c881106ba0df454480e70d4a268c43c80dd1ade28744628b6f08e622fa073c35d06fa2a2418b80130012039c4628e1313a6261c43c816f01c202bc6b7890f0676021c32a834319d20b02073c37d062e0064408837f01ce07d447640e78032204418b837d06ba2a2400980090fea03d429e833b068620ac1928213043a22fc073887902de35bc704890f05720b041478087015d14f61ae837d062e145e070835486ff0dfc66381190fe90dfe6c88a6680570a5c1ae864b0b26145c15c85bf05fe21c200cc2090032110c226853d0f4e0a5c04487ed06ba29744ff8035143d00661ae89b300322a540158d6f02da2984041808912462d0a015c209011a06240b481650f4e00d444d802b05820a3c23080d1015d00664d9820906ba28cc50a8a7512ba05a40b6837f0f4e35bc32a801896ff32941924b6f8daa2dba5bcc6db0d321a5436686cf063e169436f80f108b21e246604b6f918a18fc4628b5b9bfe086443f86090db61a6434a86cd0d9e0c7c2d280f10f112c76037888e94cf331c3fa433f86fa274c6fe8d0a807f021412e85db0d9217f445884e107ee0c7434e830b064a2ccc2e782cd007e2ffa182c61b12950b4e1cf82d30bee299a169c5db049a1b1c1cd85e3067e1ecc0d584a705a60524339830494cf299c4628b79010a22c41458b5b16de0ea41d187f503a606fc4a6888f07ee2c742194b7994ce231412e891916d21fd25adc08504ba22c414584df16de1fd44a6888f07ee189c5bc86dd16b635ca5bcc3f7010a1a6434a831d063e32bc35b802318c607fc5ff46278d9a189c36d4b6f84ba2da662f89d88c4f189c3128b3294cf384c421496d8d92236c533896c96b72d6422c859f07ba24643b988b105161c7c4a685050a0e1eac4474b59804e009419240fd820603f43d34b4586220c4c3d34b418a261ca2023c2ef008e09b23dfcca511420cbc235447588ea04643df4b338bfa304a588c1ed015d2c361c08352961313842978872960f236c0fb800695d7150c2674ae783c607dc05746d98c7e1b6434a84789597149438f879895831c343734abf86be07bc1e34ab18d82150c383406d80da0a0a54bc35d151e0f0c0fb838094cb) (ReplayFast.packedGroup 6 0x2f4c58089ed05161ed40a78807000a033e68b80cf0855053e0a58a3b0d860d1c1c989ed0f6a09541878bd307e201fa0a5c20504de201c0ad814f029620e41b18209193e1ed2137c0331162081427d8ce5115e1c4444b8838840b00cc1028862822f09e408b415b8066218c1a3878f12de22c4359815b022e24f41c880af00d21c540ae826f09f5056e1a3896f04fa13ec0ad815900d211d213ec03310c609be13e826f100d09f61a3896f029e04145d886ed015e30243da426f868e1e3c4588ce511d622bc1b9893d022e09bc55d815500c62272137c3470f1e22c4359871514fa03041b28838840b0d1c102811901fe2aec0ad80c504dd08160428347040a047413c87b5022e018c0af81b30e2a0ea405782e30492354c13f89ff191909e6548883884e72d2c6a94205868e081449e8373074a06cc0ae806904f108163da8117133100161a38ae30dd609c406185f7068e081413980050f1d081613880c3063e03ac18e82130dd60d1c187878f17a604740588205140e139c0e588eb058e373c219427383c21b0c35a834706121a745698bd3072635ec4f682370f6a17341c986c3068e197c38583e304e6199c3dc42738a4e0ea4171827303e6159c2b5815f00622a62139c4e7186508160f084fb01f907860318069040a1ed207ec34702be07cc05781511071001612e810d007e00141a3801b040e1ed201fc6b507ee1384264869f093e0c7c07c8272800b1ad412e80fd123222c41fb84e1125607843d38005021a1324139869f01f20c7a002c24503fa138449583f7068e04c412e893d12920dcc01f83a50746084c0db82e304fe011420a8b59000a09ca0f0c4e112560fdc35a834704ba006c03181e104e604340aa80eb063e1a74185827c84e71ad45e18c1f09920b3413941e189c224ac1fb86b504ba06cc1d483a506e60b1c0f0810d17861324139cbff0d3e32520f0c6b50e2a0d1c19b8a7d046e078416983ac81fb0d1c40882731162048436489490f4e03f44dd427d96661adc13dc2cd17fd09e64b78275872202ba139c4e107ee20441a3884315220d8c3d380fd00c608ac044803b02a20cac1ea8a09015e0524208847b153109be189826e84e303fc189827102320d1c137c96f04de02bc07483910d4a0cea138c119068e01a445a86b50e2a03fc0aa40c38d6a030c019885d02320c4c1a380ff04e2223c3618bd3067601a41b98a3884e30c4c07f811912420d1c3758abb0e2a09be0b7896f015d081e18882451af5054617a8b0a829b20dc56340c3829a223c10381510185081e03180690f2e08161888bd282a309bc3cb82251065030e0a6888f068e030c122879702a20c3c5e94151820e05441f8803b010220ca0a8c0a71a4a20ca061c14d111e0d1c0618797062235ea061c347050a029c13f814d111e1b0c08383f10076030c03c414d8bee1ad41a386eb0cca2464442814d0f2e018c08381510e2a081403c86a3040e09be1158832840f09fc14282e3014e1a241f88a1a840b08dc12482f908e905460aa815f021a136c18084fa829b2a4441940bf86120c72032c0631a4500ce0198331028601940a8827d017e1a940a684b882a3019401983470662050c0a6811904e227fc6468d6081231ad413a4033812208140328473068e24640a88033006a08ac199810d023a24cc14382371072251c419420580ca0d1c1028963126607c61c38b14806700cc27d8151090a11cc48c806508961ed40f8826f0b860ec44a2833483e311cc0a8803309f624d40328213068e0a1c11b81f1013e047419980eb04f20c8c5e941f1890a11cc48c87b50892112c3cb83470a9a251c086833304f20e2436185d30e1500ce0a8848508e6246449a8993068e00cc65b810d1266258c14387970f6a08dc4a3415188e624641458485126a264c1a384fd135e32dc47f893312c50246239834707561c6438984fd19960244019810d03e2054410387b5076e1e9a103c37d068e37dc4f641f188e61c6414584fd08520d1c6658493091a236c6fb89ed089611247274033868e00ca0a8c34707121b0c4f6844b089210fc7274091868e332c27e871900ca09cc13d89ff129e107c1ef8207044a154404883891a8502461a38ccb08e602440f8899311b625041708405089a0692048c4fd068e287c08280910e36236c0a883c106c2154a2a8c473068e07d43b88cb7020a160400780910c9e154438d844d11b602bc20282e0875701941398347090a1e8c1d585af0f4e1b0c6b043ab8f46121423980a519920eac032896d11a21ed24b6c47300ca09cc1a3886989c221a2468c227014d1e8e2398065045e029a24ec49d09911dc60fa84fb02bd0eae03284850b5e1e5c11783aa8b5f019411383aa890b046407f83328757029c2394033928200ca199c3471282264c0aa433180ca0d1c138806911b60cda0eac1d5102109d62fb8274822f03fc4684065868e01941988333022e13ec0ae42758cca380c55741178756019408b834700d209d459b442f80de13fc0ae43318756092408b83308757045c0328007068e2e7c49983ab16290cc608e833113a202ba19ac7a30f4d0cce0328335022e11cc1a3842f173e0f2412288db066201a45cc833302b910be08b8065000e0cd4239834712660eac08e893d066e09d465b8155066713f419942f98a5e0832032c2f900c905461a381510791)) (q (ReplayFast.packedGroup 6 0x31fc2f1821314b908be4178121019e1f74187822f05c22b74364883909ca270c3fc827b10821b2c36d864304e909ee3248b6a845f20bc09086eb0b3e033c3ee8813045e0dcc1c8838f0cf202bc1cd80b10bee199455786f90d321a3c3e1831d063e1d6c0ff80f7044509d636d8d130c760ddc1ba891716aa294428283a10e4d08be4178121019e1f741878813010a1b1c2fb8665045e09d413d83050d5e20cc36484ed10722f9459983f7021e0cac2c685d106ea08fc5ff8761114233e213dc82f010a19942fb85830b2a17343cd801b05320ba45de4275845e04840428813019e1b1c33287dd061e004c13a86af0662160c5f98341021a049406d883916660ccc419852f0c3613e45ee4275905e048433280cf0fba0c3c40986a30d920c1441c8833120a2f944e1810d0a961fe2117c82f0242033c3ee8213039a31fc3e14121819e1f741878813105e210c361839304ea09ec1178883094e2e8c56e85b306622fcc090427b9026033c421827507261b0c3ee830f04f61b1c56e829d06622fcc14f8959021a049406d883906660b646c5433389ca021426583f7122a20ca198c00906b629e443c8c5b09790a764098843019e1b1c2fb8ba30b061b0c1878add04ea0e4c3ee879b00360fc414e8ac706620a7c1ad81a9123602bc03fc10900fd0cc60548db102561334426429d810a197c2e985cd05860a665e58bff0616325213dc813019e210c13a830f010a1aa424d84a709460c143cd88391066241420083f10f9a16fc1fb88350a4e1324563810d1b621fa213ac0130b2a089c122829d17460c1414c89590946100409587cd035a174c56341219a3a2562067c275046e204c00284c104f620f4143828b010a17dc06788430cca08342e884c3129a0482067c81304ea091411b8005098209ec41e828705160d1c18788b517a61e3c3cd810d019e048213ac81304f620f41438005068e0c3c6bd884304ea186c434883284eb09ec41e8813068e0cc435189bf066609d408e8119015e1e6c113829884eb25bc13a83368667204c1a3827b107a0cc435189bf061e35ec04280690e2a256c55d879a86630d1c256807900d2339c4ad822f0f350a1e1a385db0bc6093425680790ce6339a13dc813068e0c3c417827b106601bc198824d0bc22c0437e82868663204c13d883300de0d1c41785f10662210c6518d030cca068c109821904fe0b8c1d483a31b0202ec1ba8b310e59068e18e8ca715520c2c1868b5903450cc6409800509820a2c13d883300de0d1c18786c3116a0e4c5e989ed029a1e6a13dc085102600142708609068e0c3c199869d0d3e0c2c1868d710e4609ec2ed824d066202b46bd8213021a210c55484c70a6a263213dc5f304f62cca199c08510260014270831f063a008c1098219066216142f983f71666318c13d433190260d1c187882f0bb60934580807906e601a446e827e865b0e4c105432b8dea1be434a8b628647178453a43018b2a0c12170c5db0f790b4e66b860705a611e42d68b8719821a7400842d38c7e184466b8b8718e62d4c7348788850b1924596427d89c60fdc63684c90f5619ec088853a84bf097c3444279868a1f72138cd290f1d09be3278ae7079109561e083c30aa62b9a103c61b09f230fc5118a0516922f72102c84d1c3612e20f9c30f06ba35840f0cd0b134506be01c8d3482b70d0c1c388db126629120aac34b0c69053e04d8510829b13f41f38c751749052e27d877d13fe12fa090c005128e030a08bc7630ce101ae23186e880c70fc4117803a800b0014279811700d606cc1b983a500c5045e035800502420d1c0ae8cef00de01a447a89dd049209340a580ae81fb01ac00286c902420d1c27a80fd11ea2774124824d022e24e4057842f029706bc0528a92822f01a40f9815c81fb001427a806b0d9204841a38cef0cba07cc196893880d727cc0024063800a0d1c3648121129200cc0318861000a03fc031c3470d9204844a4803300c61edc1898a03154e1dd412684f7014a01aa031c30f02420d1c0318155010a1b2449c878f0e2901ae1a3877509ea048425580e916e2069c3c78a0e800b052c1a3820702960d1c45a8839000a052c1a381e113fe0f34035827f1566052446c8b1480d720e40a581e1000a00dc1a38151029e093403588071412056c0af8d250842029a035c14f115620e40a5824d0bde161400283d502ee01941b288af0c7e1692032c393061e0d4c1aa891b0299001641c814b0d860d1c002824d095a01943558311104e1ed455988d9015e04742ec406582960d1c36184ad03c22f4c0d58ab31bce1ed2002c065029e0014053806f0f8a052c1a384ff0852124c5e98309063e0c740758213196a03f2032c005029e029c27e8005029e029c03787c5068e10a40328807020a0b74035849880cb00cc0a788ab080e052c1a3817710fe22bc3c78897022e15d450f400582960d1c0028bd3013e01a403288391bce349410240d981b20c72032c14b17a601a41a38270800b0d1c18983110f6a00146928838800b0c4c18887b504aa10040a586c30066218c1a388d90fae20e403282f502b6001212ac14b04de09545e9426f80de0d1c1378271849a0a1c17e883884df01bc14584fd08590956356831306222ee43da420584e21ed20adc34715f900160028806829f052c361803310c60d1c18783931476) (ReplayFast.packedGroup 6 0xb42ed86c91a2619945aa883903362f5429a80bd0c8618ec338867b0ede1e441bc809505960b1c2e883f7167502f655b86890d0e0b1c054c0bd0ec900b604f808500b2210c0168665015208dc6d985d10b9a160c35784a7094a128c41c83f710660f946ae85bf0cda20fc21840a98cca027c02c839f06720d041a18345102602a432180cf0ff2048425181250156382c3cd412180b233f452c40a98d96021455b402d9086016419486af15b2126c2538839005a0d0c1a288130fba13940908341021a33f409587d3015219e4318835a8243129c194823704a636cc3cd83f10b7e360c10985d504d20154419402d86522b6441c86af094e126c02c808506720cec3e8823704a60434409879b07e226046d985bf1b06084c01a802d0baa09a43b8883300aa1f7204fc0590c1e17dc40985db049a0d0c3d98338813b01d4421809f013902ae1888cb8813f027c35285db0d9220e402c83610cca17dc37486e70c6e18744c58689119a14bc4d58bd5017a120416386bb032e21ba04fc059013e1fe4187836113a60d4c37486e7169a0a1430e8bf301360ce41a0820f01560d1408684db115a1f7204fc59f00b20db456a8794813b01d4421883d013a29cc04f80590c060c3c1b089d306a61ba431b8da51352169c5f9858306720d0456c834519f9027e3018075108602142ed86c90cca161441c8b330345027602c883d0c06021401983430fba027435285db0d9219942c2883905b22ccc27283371066043435d852f0d7e13e41b68204813b01641a1883d061e1f44651833880eb01d4361805907120d0c4f680330fba259c3c7878b0ff22104663864f156233f40d0407580ea0164409878b108202745908ad509221fe204ec30f0d86016404e8add107a20ec409409d889a0c3c3618389094e128c04e8631128a1c2c327854d013e06b40d48b43076a258204ec30f0d860e246dc835b034a30044b081a9076a1c1a03ac6c300b201d43c58841013a00cc4b387dd198e1fe204ec0590f162104187807508a2110c22086c30712204c06787f914b20d7c5668bf306720d041a28279021a33f4251809d1c3e285c25e883301d6279204ec813107a29cc31f82d280eb114422180590c9e01d441e8e2d10821b0c02c83890c9e1c1c2a2809d1026048406787f882430c3c327894507122ac452c8abf06be170c4bd8acd068a2b7a067cc8905d6317c236409d8d860e241a18d53126609ba03ac0590c9e251432f83890c0601d4420863f0d120b8c55f8b5b0ff101d602c864f14a9016641780cf1716183c5bd8b7703260164135826d173a0b2c10d8075176a1cfa03ac0cf105e2e2c307805916ee09ac1658b7b0326048441e87dd00ea20cc04e846b157203ac06bc4fd08d102765bd81c710fa1fe203ac0cf105e2e2c307805904da086c1098b7704d60b2c5ce8b7b0326048441e825d080e01d439087230ebe11c43dc824103a602ec71280430d1618dc2e485c107aa104a03ac7dd105e033c5bb8b8b0c1e016413582cb046e2e745bd8193061a0c7c07580f100ea210c361809d134a15fc27389df0b92294a04ec40703a602ec27d868b0d2225ac32f8839080216742708c4680eb101c11b807503a602ec27d868b0d2212e44b5865f0cca1004352859c80eb269403a857e80b320bc04280cf16ee2dec0c98b8b0c1e0484059827b10962efc396846f013a1ccc3a38ab90ea6007409a81d715a603ec02c800301ae294c52b86250cca1bbc2c786a084f7033c4178b7b01662ddc0c98b8b0c1e10cc16582cf04ce2dd410a827b17962df402a8721164509ee41780cf1716183c5bb8b7b0166064c21982cf0d1218dc1658267042a084c5ba8121107a1f7413d883300b21cc4390830d063e03ac27e83e517b216fa13dc7dd019e20bc0428b8b0c1e2ddc5bd80b3032610cc1658267042a0b3c3458b750242210c41e8a53081e102c2e8827b0eaa075c49587210e96044c194830f17462b6424d84c9107109ee0428ab91b2a03ac631869110710486067882f043a182c5c58e0718e215645bd831d16ee2d640c980b315a60b2c3968432819f033c3ee8121107a0a7c419860904f6210466a8bcb139a37fc31f86950d9e08643c485a485b308dc561824c84f7033c3ee8121107a20bc14f88330c1209ec187881305b20b841b38b6b1a0e18dc19588430e22266c19985850cca31042d284090d0d0cce2ed824d0c5a196c23183310d621aa42cc8ad1020204243cd433189de309a195cac103a230cc24185271abe1a1a14fc29f1082033c41787dd024220f413d82d905c22dac2038637060b180c5e58aa9039a1efc110821903761c841d2873111f90b863fc80f5038624ac500831f064a04e409f8b8307520c2c1108b5f016a1c9216cc2e907460ea41ba81c303a2210c166c19515810a7e2038121107a033c44387dc853b0b3c16483a284f7033c3ee84db09d6139441c84a30d9209ec29f8d85040a134a13dc27b019e1f7427288390d92128c276883309b6048441e830f105e021430186af0f7a249c4268af10b061e6c4e488090ff20dcc47142758b9609d42e7427b819e1f742728839094613b441984eb100509d6166823e845f128c36484ef0d5e16544e441218242033c3ee882f045e1294251883909ca270c3fc8275050a2daa13ac82f10262104365899d039a18dc32187c304ea))) (q (q (ReplayFast.packedGroup 6 0x8420a1c4f302850946147802c8287128c6138901109a0f32053c27f050201bc05340bd8e9203ea04cc4df09d6139c3ef884f1092128c5dc809909ce212427587df09b6050c40a825110ae108c429802d017a1fec08282dd180e2c5c67540bd8a3a1e1c7218a4f0dbe322410c82210179108e30d880c84a3026426f884f09ce212426d8a17184e214c1ea85f10b0a00b43ac85a482870264273884902860f541f2882310a5050e26f884f09b6309a08fc0ff191a046a04cc4df109e128c273884909d61f7c26d85e50c2e1d7408f87130f7610c404c8143145609443238423097d026626d84eb0fbe137c42784e710920c8c40a80990bda175422f88528133136c27587df09be213c2738849064620541ff842d07aa0f9404c8852856f0adc01643238bca1d741ff806f0bc20c8c4d788fe80bf1b2402f4571908a001440b456b912a00b2245c3f1079905760ae80db02bd102e01688af10c6111c30e86e4816f02dc344868b0c86102c245873504f502de17780b68ab31aa45dc86588aa3398c016454d915638d4405452194e2201a27bcd7501490cd61aa8353106e268419a870a89af1b0c02f448793e21daa1fec5db00bd0f66343868b131a1dfc39983fd0822105c1ec80b500ad0d9605c87e080bf00b402f87e11cf61fbc3ac83650b3e1f6c5428cab08f110de73d802c86cb017c3f0805986c2016202fc07d01721fd41c9830f02ce00b41b2835515122a7c21b8201143a1f644738acf094a268443c809b0fb62d7402f4437979a30ea03ec07d099910ae46d83c280fb1c3430e87f500fa1f8203ac07508550fb6326802c8757195401641d38ba6268205cc0b90fe6135c03e40b98d9601f464586dd0df6267421b85190d660e8c1d481d30aae22943128d3880fb01f43f9802d0d96267431b847f07561f6405c83730fbe299c1b18c3b061e08245258d27011a1f8c0c688a30ae20fb205cc6b301721bda23fc3751c610eae03e87f307560e941bb8916875701f43f981b7122d05ee27c88ca80fb01f43f781679c2600b20b0c651005901f60168365073e00b4374864d143a08cc25286370dce180c2a6807d0fca13e427b884d0b06248c35785db0fbd01f6252859f080e01f45f389b480fb140c30185670756059c3ec807d0d2a161c2a886890d1a19a4359847f090e29fc45286f680fb2b240b081670fb2140c30186d50b4e169401383d507ae271407585510d122d4434686690cf619c438f848708e21cdc3cc81b700fa14840bd455185d20bc44718377113115361cf85850be200b425684f709f20eac50887e48a97267468986430c760dd41bb89170a772d5452885050e4d14c65b0802c8a5b13dc016451b8d920eb227bc6e9143a18dc32682331c661692180c4a3094e0f442008673060113d64ce83a90c8618ec0e981bf177e2d0452844d78dd60e7c269c711099b1b9c256c365005912ae49186ae85930b24346449f8c7e180c241842905930b2434344898d6a2652106c5fb0cca120c24484810722126410686f90de608f434a86970da221bc2e5867b08422fea24cc5fb0cca120c24484810a5e14cc39c858b16562fbc3c24485821204043d444758412327c3d481011a4d114620b8c9b082108a6114802c889f005c0068015079d10c62cc83d2845b08b4016426d809209b2217cdab102910ae3d987d08853183452b44218a62177220fc0bb1115106e2978bd507221be434c86970c521312209c6410c72183c359848300aa10642d18b270cfe37041778c330df2064c4aa440f8a2636fc73444098d961acc33486f5058e1a2a202c51917590f8e6138a270946133c4898c310a7e08145d38803123a27221efcc270d82150c3868903083615da1dbcdad142a11c21dac58d047633321c2ce3b00590dae494802c86bb0f1c17cc35d00590b6e35684a909560d4c54f8937052e123c006414785be0b6c2c840e797061daa060c36b005901b62f0806c80b30d0c019830f06fa146c4e98d0b00b239ec5a68bf280b300cc1a1837d061e274c68582370a3625a423986bf0c66100c1da814700b20be44214059870a00cc1a1837d061e274c685823712d211cc20186bf0a3618cc1da8147049201645c282fb078220640d980c105f2039a1dac34306fa0c3c4e9838500b21b2454d8aa7013605d2073c25d01620d0c019837d03e608dc23987a50fea204445f80e709d603d43d381750036349428180a71a0204fc46a84070cc21fb402d43b193de0f721d6c4ef12050eae27787ea873700146648820871f0e3c2b243918a5630621c7c5050ac50e1e0df81d308e10de60ee8b10844f089c18043678c6e295a02cc34300b20df41878b0486bf12f41af84be81571b24055435f894614021adc24b146d0cfe286833583521532199c2190d9e1e22195c8b714190b8631f860319050b5627c84b685a72a34007429f894613bc25c428589f2281213dc4d7167909e61ea887a84df1a1c1648764841f06f429641a58b2a1d3a0d0c53f15922434479415b89061a1c52b82c9136d04ae31b85b50b62272c34341218bce113a05ec0f1087100b6016882c81531b34367846c813f1a240548686813b184c5b940598a360c3c1df895d05aa0cfa016c02d06fa016203ac24d0bc2056a016c07510860274420802d197e20f2016c0751086021402c809d10821b2c1cf809f061e) (ReplayFast.packedGroup 6 0x14c07580b7101e12b432584cd01762d743fd40bb80c6202c02985850be22044388852d188213bc27c8520816f018c6e4880a80c7018c07580b70c6e058467d880e816f1fec07d806301d61ff402986b50dd602dc2c186a90b2a02ec3d781070fb20804426880f09b60c7c52789ad0d321a7c27784f90db6201c400845d0c4e09f205dc3930d8629e406e80df01b60aa43c78959100a08dc13b85c107ca12d440080a512261adc40340b78e6e2e8c25384b30c0e129c2588655021502ce35a880114e2138426440638ffa014c03187f70ff617fc35a80ef040e2dec07d81930dd602cc2518ba30b0627c4219876d09de13dc58340b38dd61ff402987f70ff6201c0598131069e2af4336827081672dec0c982ed0bfe1ad40598433189627c416782cb0f0a1dec34a80b70aba1b72059c19318be0bb404a876d017602cc1bd89bd1c4a1a2c5ce826b0ed21dbc10d86430b8e2b4c39d8d550ce1081e3fe806316ee1fda0e9c5a3061e1b0c2bb8355065a074c07089d480c71fec116825d0ffa014c07d80ef18be018c3ec89d9040e2f2c62f85f70d6a200405284ed160e084440380f714e202b436e89910dbe1a54367831d0c861adc0ffc1ff11c9018e18785c314762f4c03487af0102018a108c31f0d3e1a6462f8a4f0db6190c393829f0a0a20d440341738906139c20c40fb8ffa014c4088167101e317c4ce86cb08fe294468986430a962d54289819b0eda1ca2001c00301f505be3708087862e0d4c1aa825102e605bc05785dd0292021c16040ef82ce203a056cc6d0e4e11547134053815a202c02980ef101e192c301821106420c1e0758201060e12f2108c69d0b4e054e31b820081df02b440580531bfd02b6029838704220ca40b3880f063a0c2434c86db0c6e1abc39b83d080a7084c02980ad101618644e040ad8c06014e0eb80530fee084c3fe80ad1016088410c87f7070e03bc0a943878bb61fea0ebc30f0ff5054e407864b095a1ef4357858304021d2431b893f0b4a0f544e284b7141a03ac26d8ad30ff609340a987d9039a26b43e1896482a70d1c66740ef810a18fc4e68cd505c21b7c34b86cf08b22394393867b13f62f2c24f876d070e139c4db84830f220f62056c2110652178c29186530cba26fc3188637101e24fc1e8899d1022179c25540538ffa084c12e85e905da18644008053026201541a78b3d015a03bc5bb8b7b1b2a0b2c45040ad846e279408687fb0bb602b2029c7fd042609742f482ed0c322004194821b042a08440a981670ffa203c5bb8c5f063e2ae41d48699061a1d543a181930e42075c3af809500a62bfa0a9c25d0bd2086c10a874501a61ebc39b863705da2ddc5bd8a5702a508462cc83150f320a4c10882530ff51e6610986750fee183c114880b0f32192c58c87fa8f3335044074677894619da3cac1f50b651e461d483a5058e1084238477b85ca380231cc37d0ff5098e2f886b50cca340c1068391047a36044c582ef04c618e4320877b1ba61ca2261c4c316bd1e362d9830f16cd1e26505852b1b5a1daa2a8c2290aa11dfe08481010f9e1e9a198c4ef066216041ea8e3681db043c07681388eeb016442c477184a20ae2018c03102151d8e5e587628b1f163c1b18da70b351d8e42d875d8f1a366c0544753800a213a300c6011825166e00b8752852b166c14a863485ab0f9c16a47598966232a3a9c015001a0b5a3a7c3ed17f90b5e44187e285a30b5c16882b688eb18a42dd446388c612da016c475005907ce0f9802c85b70b6c016415182a200b2103c2070059006600c802c8e9328740164739952e00b2015c02b00590a86150802c8e6f38f40164735972e00b238dcaf900591c66693802c83bf077c01646818d0200b2151c2a300591c5647c802c8dfb22cc0164149829200b20bcc1790059148e291802c8d8b1b1401644b3896600b233ac67500591be64a9802c8083010401646f7993e00b2377ca8f00591bb64be802c8dcb279c01646bf943200b235dce4b00591ac6704802c8d1f306c016429b853600b233cca7b005919ce6c9802c8cd325fc016465d944600b232dcd11005919666d7802c8cab26e40164201840200b2329c7c9005919464c4802c8c9b291c016464b91d200b2324cdc30059191e5f0802c8c6728840164631987e00b2104c209005918b66fa802c891f123c016462996da00b230bcaad0059184654f802c85570aac016460993d600b2303c943005917ee5fb802c8be72bcc01645ef95ae00b22eeca870059176657d802c8b97243c01645c995ee00b22e1ca91005916ce476802c8b63292401645af94de00b22d1ca890059163e545802c8b1728fc016457f93c200b22bbc987005915d6423802c8107020c0164081810200b2148c29100590ab6156802c851b0a3401642b1856200b2152c2a500590bde17b802c85eb0bd40164297852e00b214ac29500590abe157802c88bf192c0164089811200b2149c29300590dbe1b7802c85f70bec01642bf857e00b215ec2bd00590236046802c810f021c01644318ca600b215cc2b900590b06160802c85670acc016422b845600b2112c225005908c6118802c85530aa401642fd85fa00b217fc2ff00590da61b4802c86c70d8c016442d86fa1f0216fc43916f10b7616f85d28537166c54e428f89de24b2045c1090115090e2cd82430536)) (q (ReplayFast.packedGroup 6 0x26fc2008b45045d006606f80090b3e00ac06987f501aa2b94447885900960064192404b801203ac2ba81ed161d0066462808518be2f2c306831f149e1a6434f830b0db6117413e80190e3a22c438b8cf9009606cc19840df8056034c3fa88c5010a03545728c5f1796223c41580f51912028c18f8a4f08da1a6434f874d15a61b6c67c804b0c6e148c0da813b04fa045206ac02b01a61fd4462882b080e221c45f861b01aa002407a831f0d320f9436d831b06490356015882b118a034c3fa8407110e22fc30d8d2102f61aa458183d081a72314015882b10b20d1c06980d5117e2dbc00481e9020a0fba06ac02b1056034c1d3885881a7034c42c802b105603f44628085111e138418f8a4f0d321a7418586db08ba035445f82870bee0fdc313827518da045a06acb6f001207a40828b0e81a72164015882b01d60d1c27d827301772a340af815900d229a203dc0f5001100ae015807b00121dfc17683a903662c3a05bc24f051a2aaa059c8a9194d01ee0158009003221b2032c5f31a99018e1ea803d89ba207a015c60f0922231401588bf043a00c60a98aa8805712440b388c4805307bc004c03d0056203c014878b00122042014c7c70079002601887d9001200a42f487f71016180c275826300c6201c03288010c42027458d8483082608dc1fa85970d0d019625184f11545018e01487f70012202c01887d909d6098c2f480850c0628cc03186970da6278c4c086410826044462e841a80c70024405860300521fdc2f48a330a5e00c43ec84eb007a00ac4078085073e25d46d680e70c960c1a018c03d0056203c37c87fa8057002401485e91bfe202a014c03d00521f6401987fa805300f431c8029007a1fec17c835704a20bec187834300b224c412a4029826200f43fd8473061e0d0c02c8d0b05f60be412482550f1e0384032400b87aa2cbc095400981de002c015803d0ff600241be802903a6267a004c03d05f608b462f800b0056021400480b30c6e190c15c825115ce00c440886cb0a7500c632785ae805300c405986430c7618dc01585f70016021400486d5007a0aec3ca837d016e20443ec87f71a2619945aa83b50a4e066c031802905820b8c2e5868b03c611ec2be40638a4e018a018c0b30c8618ec31b802b0bee002c04280090daa00f432788111a262d541b9852703361fec3ca87d9016e1fdc1da803100c7084c11882290f5e034c03188070a6a260c13688e4806300f432788110ff60c3c2fb802905820afc2e583bd054219b40d540298fee00f43ca87d90a4e01ec01880d300c6201c29a867108da260c47287cb1b2a2d94024802880c713bc53b4031807a004c3d7803100c502de11682fb06860ae41288254816700ac0058085001200f44ce88110c9e0aec3fd402b807a0be401586ad094a129c0598681185d00ae194838703ae1aba005c2f9007900262cf803d0016200405b82f9005600243fb82fb017610c449f84a501be03541c386c506520fc425540df8016200405d860d0c6e120c343865f085202dc01e802b086224fc73480090fee139c2cf839f070625c4403840101be178c194812081bf120c34382c90cc2207c6238021193a0ec43b285191276224a05dc03d05f200243fb82fb016e002c400859f0026148c05d80d5070605ba06ac4830bfa139c36a803d1022154c365898b081e2d5433284091502101431d868b16561f6423681cf016a1ddc67c83dd02e502ee01e80090fee0bec05b82f90a46004c005862d0f5e0f4418b80dd01b624c440886cb014a344c5aa81d506e6149c4d184d880130024005880104ba00f417c863701763164408838303a61fea05dc63700162004309815a801302dc01e82f900121fec1a285b303be264c1df877080270be41498315161a0bfc15c4009816e002c40080090ff61f6402a803d05f2184c009823704d60b8c16082b900620a4c03187ae80270c3c01e837d0026018c3d782931555018e39b83f11a3d004e3ec80eb0216279439b810d084900263ec803d05f2002c40080090026034c18b87fb06fa035411b80bb01ba036c03140d580aa184c273826b04d2086c6ca821505ce03540de8c33033204f206ac46b1afa05142618a24816f00f431c822d045208c43d7803d05f202dc3fd8345023215dc2e440b780162004109822d0fee08a411887af007a0be405b87d9013a08dc3fd80bb862e168c28b831707a2263c1a088790d92387c28084ba816f0c5c01e80ff01ba036c3ec87fb013a0df411b806393460d02005c03d07ca018c05984bd00160be41f284bd007a02dc3d7863901bd02de50b880707ca12f401e80350c32298c4088383016e1a8c3558334816f2e8c3fd40b38d52129425385510f5e1cdc218845f127d018e1f284fd097e13f408380ff0f5e08a43ac405387a2301201ec063101603ec05d819314d6018c40587630fb2366c645875d00a617c401e86d710e229940d1403d80c6202c66a80b700a616142f885a7007a169436d8ca507aa27ec34b80d5097e101c27980b3100d064e031880b0176335407d80530b0a17c40c982070b4a1b7c22c8726840f02ec031863f1015064e05b80631016014c2c285f10d6a1b3c36e85050a0e1a8418c892503460f5441a84bf09de201a05dc80f032612b42668ac10175064e3fd880f00c6014c256864b099a2d7438840fb80c6) (q (ReplayFast.packedGroup 6 0x2f2c14e8bfe840b13b40558095059a18dc10242cd8862117c2cd420589ca22f445581ef8db61a640f7409588821134142865681270b441008093012a081426d84eb09da139405583df088d0816049820505a20b3c4d680f505ea002204ac095040218dc3018bcb155208741d283a905d21efc0cd820509d630cc18242058e1a133204ac1d103860b32049c2d1040218dc00c82050c062aa45e58ca50f86025404987be840b0064168839f040a13ac38889c306030654373420580320b3c1688201040a0bd61b782be840b058425280091386136c272820510a6111c29f895085a302e400c84d70fbd0b3e25687490b360fb410042bf84121afc080810908910aae386801881bf0024104830301bd039e10480f905521ffc0448d87052e2e4c15580e68577022415b80e704a2297a154c3170fe103e608481010ffd03c607c80f111c90a9e2c68d7885430d8c00442998bce0ffc57540d981b20c9213bc47f176a32a4450872d074908be19787c317962dfa0aac29702a9080e22984570b5906ee2548dee80f71d8c6c7831f00f6021466a8bcb02ee0c7400881bb0d9e080c36f872708b20b82101c219043a10e20ddccd50dba1b6c32285a11a5e1c9a016c20906c603bc5fa82d70dee0de42b9856904a22a0c38340278d9e021464589cd005a2f2c36d8637051a009c07b81bb045e080c14e82cb0a4635e434e858d0e3a0c720ddc6cf010a1b7401380f70a0e07341d183a505d206ec450873f18fe2b4c5d9402799161b3c04289cd005a09dc14686db17961b742828507039a0c7c192869d06161c7400f8027027e04ec0dd829907460ba4341867f0d0a228444884190ec2131411f85cd0bbd0a6604286cf139a00b436d831f0d3a18dc1178203053a0b2c6bc8522840708bc64586cf139a00b413b828d0db618dc36e85050a0e073421a8203170610cc2a5852284072f2c04281cd01ee080c34e830b053228f4397877307ba1cfc39581bb032e374c3c083a9098e016c341867f0d0a10344534203810a1a8418e82030e3908be64586cf010a27340168277051a322400486dd06e60e7c15088210a0a141c263881502220434098834f045e0734219830f0a960502150c4ef0ad508be1ba8019102a0c3c117865a851b0734176860f16ee2dec654879311420a741658aed167509de27680ab09ca136c64586cf0db618dc0e941dd8a860062016c28d104a1b3c28186db0c6e322c644800904120d8c242802d0e32077413b87a8851b140c17683a90366070c0048363005909de0a4865884e713f419142718066214a136c4a509f612e2135c18d0011095e11b8ada84ab0be41a9415788be1cda04dc1250946026c0ab80e9096a29da127c2570c69084656a8008840f12946f741ff8d962f520b6c16d001102ae0ff8131120a128c27584db103a0a7c42684b710921b244a780ab18b6215429f8cda83ff04c448284db094607fc4468463040107fe098890509b6128c4e38887111107be064831e83d30944573804083bf317c5e586dd149e1b7c4c886950d9e03dc321831d03fe173a09bc4eb0e4e11b40e180f518fe0c7c09b801f15a5075e2c68c5283ab0fa41c241d39196285c0ac86a9094e1cdc3da41ab841200240e181fd010a03d41d283a9063e0bc417482ed0d321a741868325139a088441482990e7e1cac33a85cf17061e0427684e507f1064e30786030bee19d441241418bb61f546b6412d833e050414f812c82df08d440b415d845619a20adc3f7178505661f282850aa105160f48008825f01a40ae812e8257206c6a48820824322346a488ae822f12fc082c105001103f600480fb87a22722077c20906c615ac4e483d10212022437b84bf06f200e416840e7821219e206ac3690011034e0e78c9d027d0326075829e80970b8444d80088063108c19483e5019203fc2538c048057082400440198062231400c804b10da00ac415885901a61fd400284df01aa223c0738009145a072c50388eb0a3a1b3444982c70a51039e06987f5020a21641b180df8b1615d206ac02b1056216406987f5068e00c4462806f074e332c45f8b6f0012041438d85c30f4d034e025886d0062231400c802b16d1012e01888c5003200ac42c882b00661fd42a98cc700120da44af4031805620ac42c805909a60066015882b10b200c400c87cd0bc6093419485db0d8e26fc180401981a600c400c802b1056012c30d80d5123e0a9c50b83e5050a13e40bd828b084e166c2308d8281ab00c406a8018809700c400c804b01ab0584371404b81a61fd400c8031123e2b940e68649001203d4500890b17060b1c21940318062034c3fa4031917e012c01840d3803212b43a4820107da35bc252802b105621642e184fb0efa33da018c0190c0600c2025c8bf0056180c1108219026221640428bcb0e561c843c0875f0096136c27684e515ca22c41fc86c907c60ffc2c28274809722fc110821900560064415860301a6002402584f916d61bf431b892f136a2e4447040d397961c843a5802b003220ac07a877510da070c0e68a01075204e45c182c70e4a0452025cd07123e012c084810104121192025c36f0426012c04686e5031a062c17a897280971bf439a892e8033231406987f501aa223c5e58c5f003222fc6ff82e10666273200cc0df00120354015882b10b2006419485e30f9a) (ReplayFast.packedGroup 6 0x80214ac167022f21ac24882348227031c07584fb022621ac41d88670922045c4978901180e311470f86bb0f6e181c52e821b852a175c14d411389f6031c075892f149a0802063c845064a031c431811310d6124410ac1050d21044e10e816710cd031e0988085064a084c10e821b042a219c1d384e115720c7c34c869f061a1c843a583b1098e043408980c7031e02bc1da816710d50ed662f84910e8605141508083020a09aa1d8c31f0d32219c1d88167149e21aa1d8c8670a0a059c43586db18be190c21d43a790ce186442e43a182120f421ccc10109710e5e1fb84e308290e5608081090f6d0e4e01e8862871b0a3c1964385851e0e1441b835287170a8414980f902da0d621c4c16506ad0e1e19f8354870b0a3c00c43838946118c40e437b8c6e29347198c7286f310742bf41ad894619dc45d8aef035a24bc199436f89aa06b4199436385420d8a1b6c65f06550da60b4843e86c70a3c3e04331851e2c0216fc1e5015d019e150816502d205b40a480f90f6e019c044815d015e07b424980d085bb0234160418586620b74197402f99aa1e1c017892b04320b7a0bbc1ed118d023e0bb808e82eb05dc0ba4009830a00220c4c1890011062e0c58008830f061c00441ed83da00220ecc1d90011076e0ed80088107020c004408981120022081c10300110426084800882fb05f400441eb83d600220f2c1e50011079e0f3800886830db4004410182020022046c08d001105960b2800882c7058c004417f82fe00220b5c16b001105a60b48008867b1bac38843358dd6154a199c6eb0a9d0066385801886631c0c00c432f8e0e0062196c70500310cae38480188647151400c431b8c9e006218cc5eb00310c562a48018860f0e5400c4305872e0062181c38d00310bd61c5801885a30e6400c42cf8a8e006215fc61500310aee1c1801885530e2400c429d8e02006214cc6ff00310a3e1c98018851b1c3c00c427d8bce006213dc6c1003109de3618018845f13c4484420d91820eda104c4ed0825081635e827c83f7183c13d41f38d7208320f8c6b9093107be270887281370c4c04d41d38d661bca0e8c02710c90736013899683871a9419e415b8d7a056a0d5c6b90b89067635e8b328327129c32a418d8d7a18020b9c60d02e5004e114801281770d1c05d414d845211d2030c0610299055e1be81f2826f137c4d9411f80421d02085c6cb0de903ee27689f6816f08a405b4075868601d207cc3150d01039e279811e819b0be437740c9810219ca055c59302ad022e1a281f080ff0304488407b89da02aa016c3790011009e03d808b005a2f440048649011600b45e8800916f606cc013807e8117009c50083a50012042c0d9807f84120d8c07c86f7055221d2016c02d038600240d98373004e042c1b186f70bf500b6013810b1052009c03d808b02160dcc01680191386002442b85fb0aea0fc403f402d805a0ea417481cd0dd610ca016c3730192022c09883771706006407a802d0011032604589ad004e03d40664027804e23bc6458b8d058e073462f8b7d0742315a013c0c901ce00245e5807b0b3e04c4013828d01f60c7c470831d01ee084c166832b07e21c740fe8719079903260738009179601ec2cf8503019207f414680fb063e0c7407b871c81f7317c34c89910db603be321872681cf022c07d40c980f605dc252850318be039c321872714a22644064801881cf12944ce86db00321a64064c541159228340b5848a818b1aa425785be816b150400c4095863e18dc662408b80f604c426d84ed09d6139406480aa80f7025400480b500f6022c09883630412121415480e70f51022e085807b012a00240e884eb11de0ea41b982e3135a03ac1b1820917ea03143d4808b04562df4412408b81120d8c15b82c10c5e38a4045818b033a0aea062c36304122fd438a8d871b6a1ea203dc09501de07441d483a506e60b8c085807b018903be03d80b502160254004813106c6082415f80f90e321ffc073c6f706f20e5401640b5812a002405a807b019a042c1b1820901f20aa43ff86f706f215dc42b40cd83a20ea417183a506e6042c062c4eb001204c41cf8857135a0d8c18780eb0b1e0f840468165031a07ec06680c501ce0d4a05ac019012a002405a81d107520b8c1b1810b041222f42428277133a0aa441286370cb21ea205ac019012a002408588bd04ee20941b18209090a0aa43d480890dee05741bc4095826203d404a80191386136c27684eb09ca03bc0554095816a04c408588bd198e025407d40b583860ea405a84eb038603d4098810b012a08bc00c410b8262024a05ac1c301ea2804163813f170602d444c40fb838603d41d481cd138628041748b9a81df032407d84a50972213407780090216070c66d822f0a7e22aa07dc0c90126074c0048ddd01f6064c72a81ab026d074e0e1822f117a22ac42986cb09461b24187854b0f7a200a09bc8ab10a6128c3648dee81930a1416681d2812b13b405584e509b602540e984db09da13940558205117a22ac0f784a30a860a3c08680270c76190c0648137149d081603d88af09462c1c14c83f50be208142448bcb03460a7433f8ca511420ea2102c5850be2021416789a8812b13b405584e509b6021431b8095059a081403d88af09462c1c14c840307ea26a42c282cf843a086411084890b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x22920bec33f117a0bb427a415d8072051401387ef073e0cfc150815d03ca0764057830704a205f41ab87830af2111a0aec02b039903e614785a2807303e401c8145067e0cd207cc86701f207ac0ed80af0b96079c06a838104a20f0c1ab816902fe18140ae85b10f5103e643380f910ce03541e381cd0b960a4c1c4438b83d6076c057817d8c2209441ef8357062e05fc0be887b13fe0ada01cc86701aa0aec30881cd03d6076c2e580af04a20f7c1ab831702fe05f43d4887b00720ada0a2c1450715110617d834307810e2e1c588670052035430881cd839a040408487a88717219c01480f981aa03e41c0411382ca044a0a2c0270fde051427d8105180e0e2c0e6c2a1030e09ac0b4844081f3020c0e6826b02da05a408480f90f51115619783c70646172a19fc45510ce115c2328acf104a1b5403c80270fde12b44298277000a0c3c14784c106aa2c0419f838488cb1b5422a886700f2117615584cc88af115443380270fde065408287490dd20fb47148037925e271427e816d006d115622a8a550c3a0a340e884570fdd116633a814288af1be44294455868208043a483ed1c5205b415681eb118e0fe449142dd87560b72156c16d039a06241c082ad06ad114e15d832e889b02bc0f583c6888f0cac196827b067d1116046826a888302243d4443983d60f02215cb4302ca02ba0bcc17903b607ac2e5842a886b07ac057442784ee0a3c19d42d185a20ce2182c30508490f7e18383de884b0a840b283548827020c057440d89be2f5a204c3db178d100e08483e710f50fe6256874902120224374818b07da05b400643f3804e218a1f7c05502e50fa613e8319049e16721f1c083061e0e2c4e981690ffe0f86084826a87bb0c3c30f43bf85520c6c1e441038112040c1354075911a120c2738857077e0f741ec886b004e1db40e58a0711d61fcc2b182e903362264287877900e90f7e128835280eb120c273807511aa114434883f7115d0f7644684e7077e0f6443580270fe6041c07f85c30ffd0f6601983430fe6145445643bf84ee1b2409040758c1a223430788290c0622f42fb80310fe6009c435807510ad0ef6013886a874705a41aa435b86b6264a0f0c30f049207846a9438389e622ba0abc07910d60bec17c885700660d0c0ab8d0906fa09241e0833515cd01fe03f808301120e0430887ff062e05a45a1424d80fe13e4014826b030e301c1c5808902d21ffa0f7c3cb078607ac1c0414b8066215a09bc4ef0052324c1354079826e22f401387f30c06215c1268829000a0d1c260807902961614145806103de1bc40ce4061868e22340d184fd00de084c66581510b862ea43ff8cb500c202ba03cc0270fe6180c42b824d10520d1c00283a503662aec03c8a11111a068c50f821301962ea2126c027043a32ac42580b381b235c40d140798bb60e8c1718027068e093403c806904fe084c47180b282970dcc42b830f160104de09b814a86f313bc1c142338e9208ca0a5c39f02960cf619e84cc82970e7c013836509f60ef40a5437589f60dd20a5c39f004e0d943be84fb113a041c44f84bf180e052c1bc8a34826f0e7c09b84f9004e0d943be8713113a0ef625682010d1e184431b84a5125e26d41b980eb07aa0ef418f88530d322abc58c43bd8c06394a1bac105032a24bc3474137826e02e601380b8826f04dc1cf83b703960ea437d88eb06ea0bc444c4137873e0edc1de88ab026e0c3c42943b7832a0eda09bc6fb10a614bc26f86b30396212c4758a07087a20941b98375026e255423b8b00877b13042a6884b104a001442943b7867a1b9a139c3ed0dd108ce1f68232835b13c413981ac876b05a40c343ad913220920bbc177102d0e9e0ee827b07590e3613b838c802b00342278017002a0f4c2ce430384fa0cb217ac30305ea02ba1bdc59b16490cde13b82a9065d0a9627881ac853b05b44e942958692079c1e542458b8625e2065c24509fa01bc323827f023a32dc0658336845f128c277827b03ba08bc47942358dce1ba414e8ac914990736041818880d70f9c1d883e510ce0f546708a1307620d6420381cd052601ac3f084fd12f224ba035c085094a144429383b106aa0dcc035886b198e290405a41cd86b20e2c15687b70202062a035c0850dd218dc30185ad0b4a293411082190b061a6c2c2892315922b64293886309ca0ad201bc41d031600dc03583f282ef05dc433860b043a068c0bb8867043a182c06287e1063a01546ef869d061a381c04e8d71058a36ea0bbc295039a0974062834f0fc208d446b885d00aa0ca439b82a501d603d4150887707161edc0b48177030d0a96194813b064a0c7c0868213108a0c2422285bf0bb61edc1e8862318b50a5631b829510ce07340b086bb10d612944ce80b5092205b428842358fc2136c03d84e50baa218c1ff8070839b073431b823510ce0a563058cbc846b073414a816104690a560e680c50fc2331c0b0886a839b03143f0829510ce235c42e8c15046a0dec0e686e8852b087419280f5040208d2089c189054a0d5a063c4fb020a12e2062c0c70c1e04c40428113022e0a5426d84f309fa218c42e801d074e072413e80c502ce08045a78866818b084c10e886702c20ca4062873713ea0ec66878844874f03641bdc21d10ce0654298401d804a00740b94295822e183c14a886706f6) (ReplayFast.packedGroup 6 0x764057405787da055201dc03b004e00ec00a802f0072015c3f9860310ae0014260806d02fa0a2c02e806080db215c00284df068e180c082817d00da22340d184fd00de287c1098cb502a20b7a036c15b10ad0176241853d09ba072c471876d1872158a02bc03b005e005401c80570af2180c31f89d705c21b6c53582210d9e1b3428c87df13f6269c1c640578c0618fc12e8a6b05c237fc36d83a30a32144c11086cd0152136c27989fb0e6610a4241876d05d21a1c02b89b7188e1d4a01dc02f0af200e4301886b002a00ec0428cc70542017442e8845051e03e41c6830f0aee02cc32f833f0ba60b6417e806c817b09bc346405d805e00e431f860300b900ee4358579039a18fc3f086030076217402ec4830d0e197c1c68844807700ac08284fd09721ab41e8833f07ce032201bc089045606bc01d4015802a205c0138015102e1f6c05e8037005e072c01c8603074a0ea440a837305d20bc41d6818f095a168c187857702ee1d245ab835506a602bc252887900ba1ba40fb81071ab217ba01bc7db032a0414374803707560baa00ac015004e00540178039017a0afc2758131069e03d410e88ad064204344228309084d0afe0ca86e904b318dc52680c58c1631cc4e78b88802b02f40628015159e00ba00ac093007206543a486e90c6e0fb4176860b020a1a2432f821d0c1626a413385ad04fa08dc1ea89c5002907b614782be818b1f8405e803902a603120aac31902a903162fa80c4807f07b401f40bd84b20ef405e4259817a009c05e802f198e05ba05ec0bd105200e43ed81cd102a0a3c18782a104b20afe0b6835484b30a84082828f061e168c0f6844516ad02f612c80bd0fe600bc01c8085043a182c65581a309ce35c44788325194e036434f80eb07aa072c50388eb05ca22042108383097d09e613c85ac817b00bc01c860b043a275c31e864511e20c946538c8b061a264401286710a3a02f212cc03902de073443541f78b06161413e86ae83db079419f41e9822e205a025c2bf060500be017804b06c200bc025831b0dcd04763018038805f00bc02583390239078e2318be8823b0964017804b06360cc4097834906360be40f4804106a6078c353832f023904be18d82fb077d022e0fb84fb0115047618d82f903d20d4c1ab831702e9022e1a4812e805f012c18d802f066e012c18d802f05520c8c2e582f903d900be42b808b04e2012c18d8039005e096419b863f0c0604c408e82f6805f180c18d83230b960c441df89cd0d321b3c008802e86230aa440a42f786360be439c81e90c09096615d804a83db15dc0f6411d86360db2045c04b06360cec195807d10ae07d413b82a9068a0f2417f85cb05ee0f7408e808b04b20c446c8433b863620543ed834503ea0cea195c04b063600e41ae87df05520cac0e683bf805203541e3432b8c160c6c17185cb06460cac31f8b3486bb012c15d81f5063613ec2bd81f506360c8c2e5835c865b09f418c832c8713073401c436d85c6172c344832306d904b6277812c86770efc117c3890b9504b60ee822f025a15ea0f6cae7078d04661a281788097117419d80270072012c3f987df039a299c18782a1067e020c0f6404b8676012c27d803907c2215c209834704ee238c1b989ed1aa60c3c21380bb02322ea2209c34709f6041405d8c0705a10f8627d803907470b844e683d50d32238425f41ed83da09aa1b8c65f00310cfe150830507be02ba168c27705a10cee19d845d10d50cbe05a832e867700e40e6833a85a30924168433b908a00ac1508577051e0c3c1828355015e05a404181ed07c21eda059c02b054231ac115887707461eda025c0390166205c025833b10520aac4718373102a1b8c13b83ed07560cbc05a8b56867700e402581cd839a1e1c10c82211912335447280f117010c0664480f085d70fb45ab40b3807202cc02582ed11c60bac63883a905961ee20e6c51f1a7502ce02580b3007105de1478610816708740bb80b319021f82059c21d18d213ec315404b809602cc40b80270fb502ce0e680390c1608740138cab016501f603e87f2839b07344358271907600e2025c04b04e2073441442718072012c138860b02620874176837084e321ac0e6c2ab0601012e0258038807f0c141ef841304d500e619d833f117a00e40e6803f198e09c43f7433b839a0cfc45e8039007e1474433802703961fbc4298005145e137c2b2868507510c1e0e5851d106100fe42981cd007e032e1a1803306fa0be422081e115cd00fe01f8853039a032c433403f90a600e444481cd007e219c01987ef01ea01ec495831f06160c941be825d05f21c7422081b319f100fe42983071112073401387ef000a13841878347007e217c2ed4307839a214c183833a87130c8c19b4307860e214c0e680cb804e1fbc1a3806f199613fc1c480cb02a21ea408380ba8713089411587a8860f214c0e683070677219c19cc31b06860cc617d8738860f214c13b81cd061e00fe19f88bd1112009c3f78005068e097401c8e190146241c1b987d10676043401f41cd904a0cfc45e84910071056e13b830f051e109c19c810d046e056a0bec30f0661057613b831b00520aa41a183c912660c8c197414580520c6c15d80d5078900e601c814502ba0cfc45e86cb004e1fbc429817d104a00140ff86630dba322c71885190eda)) (q (ReplayFast.packedGroup 6 0x11e42d486411982011c10f82e70cfe1bd4379819b0ed5027601c8067043a002403e806b01ba0354014832501d609ac0c38137015210740418cfd115e223443d88db1422095c04e40dd80f600e4033821d19ae03d417c832103821a7418580dd06fe223206ec21d0c162c9c4f280fb1ae20b9c392819116bd02860848101011f230c3dd406b85f20dfc42b4067801200e4033806b102e32fc03c408180560542035c06700121f1c035882880cf02040338009007232fc004813900f221ac3be87130f6e0dd40048201095a0ec414986110b860eac1ac81a702920e742d880a1011d01ae36589cd0071019e01c8133010204e4004807910d613e410084ad149a129449789b505aa01ac03380dd0301054613584bf030e02240b483cc8103020409c80390266002427d807910d6080452684a503c504e601c8133027102e64ce80088103002405c80808297061c135816901120b5a040c1350272020443540a9832a09cc1358445083a02a2040c85d001200e425684cd040208cc1bc84a510c6078c508856f0ae6159c33a851110f205c40a488450aee02bc0408a98827b040408487fe827300243e38156826b00e4099ccbf0011038608081090f7502f61b784ce816707ac1d9808d815e09441ab406d902a06b4427406586820dfa017c1d10fe500960e88364802b0aa413b82fb05f22584187847313a60f040cf83850a1a03840ba4011837a073c2ae80bc801300940048011198e00ba004c0250072004400a800910760354098806d04ee0aa418789d3067e07ac032406d808a0bec40a4009802200e441d801500120eec01f403782fe0d5a004c01501aa00241a1802b061e274c0f680f902d22d5c01b87a0801300e40088025002a37fc10980d502621b541a682fb0056002404182c1056e0a5c32b846103122a641b4400980720054008802b05f618fc30180d50daa0cfc18b8aa90426002405782510cd20ae404680890896195a004c02b02ca1eec04480088097035403682ff0166172a01bc109088900260848008804b00e400880370c1600bc10e863f1b961b645368b530b4e39a428c869d0cf611b419087ad0eee00941ed842909060b9c3378686806f00441c48036808b035415d803f078100de008801501aa00e408e80370fb60bec53382bb005618fc01f8445008a0c5c13c87e3042602240048351056d01161aa835302da0a5c473403f857603541c54037802a03540f38105007e09ac044887680230054017803902fa004401b860b043a011427581c501ea0542022c25d0fe60be442b8277068a10b43c6403782fa20a40088015005e00dc2758172806f00540be882902961fca00cc5e11cf1004601c817d010a005401781cb0fe600dc12e821d19ae215c13b82a9008a004419080eb0272012c00c8407013a0fbc58d8621046e0f541fa8d1f0ad9006610e860b010a2d4c190801110ae335c275888d026635f400c826704d204d40c7813d0b122e1c2d48685071e27ea0c7c48103f2159209ec21d16a633044728c730d0a0e3a00cc88d046e063c11c8723027a110c00c81af115d063e5a98dbb0b122e1c2d4864113f60f6c3b9846f041e14246974133843a04ca025c857055203540258b2705c60f1c0ed81eb0399012e42b82a9065a03ac30584eb111a04cc6be8b530096063c2c48b870b5219041ea89fb07b612fc3b984f10e7a22bc1fd849c831f182c06a87210e461d7c09e824108e2099c0c782e3089904f61738bc90d161a2423d8637131a140c5098b93011a119a099c10d026619ac134823715b60c4c20187fe82731fcc0428857008a004466b821d0c1613ac4d4892508b62d4c09c8cc10e42239404e8b27090608f4177838f037a11c209cc23b054e19fc133404581aa0c2419f81eb07c500de0be81cb0fe600bc275801501aa20a417d885704ee0aa41a189ed088206cc0ed81eb015e29f41688249021a0c4c09c813d0ffe03ac022803683b306cc0e781bd088a09ac0c38471172602240b5872103fa1ffa0e6c04b015d072e00a80d502fa00e40f38105029620a4305885705521bb20ddc27d06960c642c8401984fa0d2c18c859d00320fd46e341af84fa22ec1ff8299059e16741a58b9282fb00540bbc28d14a905ce42b815f84ee0f620a8ccd717120c840798c150d3a0c2c724411981aa04620a0c0d505f60a52037c06f0bc205040af414383b610d20a0ccb512660d6a059c2f503b60f12036c3c3079607ac17a405781aa0aec13b83431aa6274c1878165085624cc21c403b804e1f7a00ac057007600540178039016601b2064c11f0b4902ce04984ad03960ea417882e9074a0dcc30186110dd2050c31b87531552137c110821912562354469872b187223943bc8c33081102a64e2887b12ee12f2036c03b00ae024c0ca86e907da1d24030c10500c200fc006887680c305b401f818b0112248a02bc03b005e015c0988061108a09dc256817701f201b43a4837b077206ea030c02f00ae13ac09880a9108a018445640a9807606543748a4d02da08d41aa83f907610186086830f051e050202bc03b002a00bc01c80610982015c422806d84ee12b4187828f070e0e1202bc7e10c060974256867500ae1d244bc8b250dd22714497863707aa13f45e3885d090605cc164868d0d0e327433782f30ece1ec2030c7e1002a09742b8405d83ca) (ReplayFast.packedGroup 6 0x61c0c5892f0052076c0f582b10a020cd405785e5028e0f0a0d7cdb3040101ce08081cd031e04cc07b82fb0312031406a816b030e076c0f58073015e092c141407180b606bc0b98175039a02a406082af03da085c159834d044201c427c8ce5066a07ba110c3d100b6113c1e781ad19ca087e08084bc8003296c000421d938e0002055c0ab00010866166800083ab0754000401380260002005c00b000100c6018800082b3056400040b7816e000210bc2310001083e1168000841b281400040098012102a104c559000105860b080008407002422842018a4600020fec737000107e6318800083ef18a4000414d829a00020f6c2290001059e0b3800082f705ec00041e5886e00020f1c531000107666ba8000839b1b1400041a5834a00020e5c2870001072616d80008383089c00041af91ae00020d6c285000106a6004871c834f002421d41a3922a00020cfca610001064e52e80008323108c000418f8bc600020c4c329000105f6259800082eb175400041738c3200020b8c4690001055e2a8800082a72324000414f8d62000209bce57000104d65d0800082671974000407180e20002097cc450001047e0c98000823b18cc00041039362000207bce1f000103ce247800081db185c00040e78c12000206bc94b0001034e68b800081932b7400040c5937e0002060c45f000102e62de8000816b16d400040b38012088a054c4310001029e1f58000814316dc000408187e2000203cc5b9000101be2dd800080db16fc00040678b82000202fc595000101762c9800080b70f9400040598c360002028c0d7000101260d48332808f000419485bf07d2387a01cc1f509f6041406a8080804b02d4252814e80370aec0974019942e0002004c59f0003006402380090002339403c4019803200940048001008e339402440198032006c17c85b30aee264a00cc019026a21ac012c047067a002200cc01b008e00e400c860b01320144012884e80a3002435980470072000410e860b0392068a012c039043a128c2798aa28033006c02380090072205417d83490032340c620823707ea029c1098651124a03fc25383d5180a039c4ed4019808e00243598099023a000400c8849039211644274019869213f400c806f01fe194200dc001008e002402e8025008e019c00d84eb00be233a00dc06701821d2400d805107fa054c0544051800200e430580f502a62e2200dc067026600e40238009018200040e280f519a604fc1be80590aee274c2d1861116ae04740b8887911aa0144057801b145202c402d811f0e622f1c33d406780020024023802f99ca00ba02ec001008e002401287df00ce03040008047001200e427580f500da27e4131805c80db0004023811d09d6071407a813f007223540288a2900da034c2c280c880a3011c00081c5001213ac46a8cd3090630cc028853318ba356c100406d808e00040e284eb11aa047407a813f007228a40698aa5023e08641108bc700d9019e02380090002019c67287f280cf011c0008cc710ad017602384eb00121acc01c8001038a334c079884911aa0a94427852f083603b42b186630fce239433e89fb042e16aa027c105010215dc02e40018002011c00483b7009e000405c8048809f00040ba8049801201e44354001820600040048039008e047410e804f0412068a000c0010092080431b811d026e013a024c03900ce182c00080d5009203140508c7307aa12f443d86a50e921d3c37440678092019a036c04709d60024359884900da14bc21e873b0569019e01c80010c06013c109881505f602ca027caa9007101260a980018206011c004803909d6055c13180470072055c3058103026a13ac004821d0002013c359839f00ce0124369820f0f11019e01c860b008e13ac00482030abe103429388af1176223402a83d70831012601c81570c16040c09a8009043a000435980f700ce161c2d386370c4a1bd41b9804881ef367401c40678cf6011c01c860b09d6002402786b31182083439485270a5e2f2445786f511760b1c593888c800304d40ab810300ce00e40048047043a182c0fc8cd709d61494565879d0b0e1b443a685a70c4a074c5ea85330aae00042504067807200240238103026a05cc0ab821d0c1607e466b84eb0d660354369852b141636b41b985a3009218dc5c38b8918e603ac07b8cc103b230ca024c0d500fe00dc1358067027a0a4c15e4001800201245db41758c7e00e20b9c13510ad055e09a800902ae20a20b2c637058100de06a81db03d6172c1c080af04a200dc15e411383b6172a081c10302ca044c081416594ce03541be85a30272076c0f58577015d04e62228139030d054608481010fc504e60b688e6820703543ef810503ce061c0818169011d04de10980d5061e0df402c85a3084a0a742e582dd16ad02ce06082dd0c9a2cfc0b686e704020ab40ed80b2826701643ed411383ce16ca033c0d50226172a032c1f500660d14414861d06d5006617d8018808f01940338047001201e4435803904b20802023c04700ce00e441d80f18f2a01aa06ec02901aa09ac0c3808302ca0d341c085cb078102a601c860b001219944d4825f1a05011e0328046813b0c2c078406584e2019a023c07d013a011c032824d005604f2023c4070072019c0048cd7043a182c359839f01ea0c8434c869d0616))) (q (q (ReplayFast.packedGroup 6 0x9600586c909460294022835f10ea029c4a78025024a2dc4055850d01d100ce00e8178805f0104019802f0082001e0198006808307940258041008e215c00580190bf2079c36586651a262d5419a837300fe1a2c06a8b8e80ff002c24181f11035010602380410032339444687f3182a20a2020c00b066a0d3442b8d1301aa0dcc02081130785011e023804b99ca215a023c047066a0502024c3f70405011e023800b0032339403a404780160cd400c80d505f6083c023888d18b218dc03f40478016035468983730082083c0a1804902fe19a200cc1e5018e002c046804b00b606b427c804710ae0df418782f904aa168c4e985770cda2e4c573848d003237dc2c08cfd075d011e02c8047041e019a046c09500961e5404684910016064440a40958096023401ac4f900b605ec0b886a9094e03ac0c08035012a01b2025c04b018f13f402d819f0e2608340ab83d0818b002c154827705f21f0204ec1ed0269012e00c808d00961fcc45788cf038a02744148857115a0be4086837d018a002c13b820a818b002c29781f30ac50276046885703a2057a025c08d013a331c025409d811a027405fccc70fbd02e60758cec816b0c6c154822f077d0236046809b80b613e40ac84bf074212da046c08d00af13f40828170800f0df406a8057068607840a18335000d012606a8048811b023405a809b00b602fc02d813d0141026e04d805f00b6006405c80eb012a04da05fc21102ad02f600581f3131502e61be84bd0d4a02be00580d513a633f4105409b80161ad404d839f01aa02bc07581090202299c1e8843f0f4211241e785ff165202e43658851017e1ed436484f1017902fe00586b50356121c6ec40b984ee0c3c07c8bfc816b016c06a80b503da055c0308134816b0384057c05b014102ae355805d17f9028625e86a5097a21ec35484a507a207f405580a917f902761a181c100b20bec10780d30502035c67f83d304921a8c091409b89d6026a04cc1c100b6026204dc8cf02a2289a04cc1a3097a08ac1e8408d80b2016c06a820f01ae07e409980670d461aac0308bfc80f301e403685ed163d0036079800c80ff01fc160408585562952038c2a1041e0c2434c8305067e1b6c0a4808302c901860b682ad009307ac0ed83810119007601780d4802f06540f1400b82ce002c00e827d03120c3c10386af002e02ac0fe80a90019011e05480c11725002e42b801d008e002c27d827d0312012403080a90182393a030c189001609f427d804903fa055407b815707a2087459f4049894a188c0d281030891011e00e804704fa01c40f48049159e2052024c27d00160624150802b00c207f40aa83d10d5e0c24491831d01ee0122038c189031e031410781cd0cea027431183cc808f09f4005804703ea013e18d82bb05f21152023c04f00e2002c0c482bb05f218440238061080207f466e8ad8808f013c13e800b03120aec17c861100c207f402383d1042602fc35740618c6e02a406086df0a3a0182023c27d031207f40238623089101c613e800b031213f40ba8173010a060c0f68217094a0f3c07f81d8809f09f400581890692063c062820f05f602741448281094a01a412582470d5e0bd405789930892039407183150361007604c801d001601c4435809b09f6072c414884b0542013a04dc09900160074038886b039620a456782a101bd01c600e85db0312267431b8070813300743c6800a80e307f4038400b8016026405480c10016176c6eb800b0bb606246f74099831207f42ed8071861e1abc00bc4a507a2039c12981ed0536005a024c21300d9009618984a3004a04945b8804901d10116040810906bd0096224810101360d7a005c02500161f7c01381771089002e0058856804b059c038400b8daa0094005801d041e0d3401d8815108a12440a240258016007401d8845008a0094039c4911029012e24887da804b09f40c4818f018a02744918024808b0c6c0b9827d0312012c096834d0802063c06281cd00e615b412383cc801700743ef803b198e2114005820f03da085c1a687bb008a05a418b82bb0545002e0b98849013200ec42287df198e09f40c4860d0906002c1a6881507de0f54036863708520b8c022400b8402002c0e64085842e07b4107827d0312060c1e7814f00f203dc18c824f0375007642b8071003a021427d80a103da085c4f440a1908a062405a808101422674425863704022052050c4fb03120414063826d0d5a0f4408f809d03ee086a042c01d0d9601c44228ce50dba322c718851906ee085442781ff0eda3172038c01d06ca009c422401d90ae01c400e8039092206bc40a401d80e20cd4672810503ce035400e8217076a023a00ec173109202646728085081e1b2c0a08815080a317c6ef8743034e007455c409d817204cc07b407190ae01c410980a1133a190c31d831d064a322404e40a180e207b410b83d11b66033405080e109790336038820f03da062403c89ff0202033406e40718d9606bc067807111be004a067ca510a3e033c40a40b59b6601b2038c071035e0d3406a81470316020405a83cd02020334014818704d605ac0b1808301ee172c0578291057103361a68335006e03320c5c0710316129c10f418b81aa062c01480e110ea0224135418b81c20d7a0a3c0d5031204cc0c980b901ee02041e6816b0202) (ReplayFast.packedGroup 6 0x2c003801910ba120c00b886b0af2083c12e87e109d6002400a82770026003c2938c330abe00440de81cf0a26146431d87290586174c1c6401384ee0304005800700ba0c3c03680c907aa128c1c9400f80160614004c00706ca00240b3800c8013001c0058365001e03d43328cc700260c7c01a869d033a002200cc00703820e5404c400f800e005c1b2800f000e009c0b7400f8016001c1b28017001a0974007809b014a01ec0048027000e002c35c86650bee1b2c0e98527155e005428d83f318ce0fdc0ce8cad0ba202b42c68c3d0596010411f4015800e2112007c00706ca009c003800b002e003433281ff07e6128c36585f703a614cc293825d108a1b2400780a500121364241810d0d1613a40128764801f001c0e08395144d003600383bc8013001c013885c800f001c0078795000e002400d8007001e002400a800d10290056005834903ea0c6c00c80a505f60f2417a83a70115003e0048007001e01f400e833904ee00640bb80b5111a0054414401d800e003c035401b810a215a007c0070012006c19c800b0032001c004800f18be028c05283a70066124400587db104203d400e400f80360024003815d001d006e0058019000e0024052801b0146317c1d388490fbe002c07a884f003b0c7c527869f0409006e004800700360d340a2401581ea03ec0d9804e801f09dc0078277055202ba007c31b03ba114a004c007001203c40048015000e003624880388013002c00a825d000e006400780430016006403e807b0bfe097435a839f0f8e223442b801d0012003436480f513ca0be4086837d0415007600580550cca0fdc45c801d189e32b43c28ae8801b035412e87c710ae0e7c004821100560df400586c90b46082c0068d32801f0054248800b001e1b2c5aa8535000e1b2c36e8c5f01de2672007c00b0032005412e86cb000e344c5aa804306e6149c01b80130a4e00a400780d50422168c6fc800d01ce1114080843e806f213c248800e802b001c00a803d03ea1f1c01f800b003200dc40d84e1102a0d1442f403d8016006400a84c1120a1ad4003839f0f8e19942fb803d1052206c3ed810b07ee319c5f2819d195a1744088858d059608fc04f80418ebe190c33d403d8016006400a84c1120a1ad400387c70bee199401e888d07ee2f9447b85d1021a0dcc11b8c2d10ad00f600580150032001c332803d0196002c3ef884901ea39440ce403d8016006426089050d962d5429b86650d6a17dc0858373073e00a406a84410fbe21241fb8be5033a1744087858d05962ffc3b5841f19f1005600380150f8e00f401fc06510ad00f601c801380161b2c33286b502162d546448c5f0146004a01bc00b1a260dcc17c85d8802b001c00a88210196213a00ac00b000e006405287c7002a00f401b8828807b005400387c7007a032c42b403d8016001c00c80a5006f002c36584a309de19940e9852709a20a7c42680db0301005600580070f8e199401b88290d96074c293800f81aa00a400c84ef0946005410e800f05fe125a01bc0d500320bec00ac00b014a13bc251821d109a03f40768e4f0a7e37940d04013833614e2003c01302ee00dc0098007002a0d1406240338922206a00ac007003200540178033009612443f94015801600640038043006e004c00580d504ee0aa400c830f0422082c2bb85a30c2202bc212833f001a04940a185cb010601dc21f849501a1001e01b8013068600540038037802605dc0058013003200dc01f8043008a215c039800b01aa006405282bb0c220414020884f007a0f54050404184f6072427981030236023a01fc019008a010400584e70d6a120c2fb80750a3a1d5c62f8c8b145a04a42b2869503721ca46578c4c806f002c009801915c200fc1a68043008a1f7c01b804b982a00ba01bc03f008a0aec00584830032205421783ef188e0f54427800b04f617dc01b8637015203043438061167d00de06a8067006e084c1e082e3164d011600c8848807f006401f800b017e01d201fc2fb041e0354022805f007e0b04025808305e900fe06a82fb018200fc533813880bf002c24180d505f6083c12e85f700320e7c02f82f5016207ac04182c10c6e02a434682c9002212543b280d1037a066447d4061859e0dc202fc0d5009602a40608061167d004600584830bee30cc008855e8097035430882fb041e0b04043808900020f3403640458576035417d8019008a02a4060806116250116308820f0582021c04487968083002c17d820f0692079c06a85d905ea01a4041827f04b60ada019c88d198e1f92017c829198e1f6a012c00b058a0b1c048401d80161eac34d818c802707940208045005e010400580190bf22b840218013111a1fcc0908829017a305431b80470049004e00586b90cca006436581ff1a721014009812b110a303c6e0863b18b1004e00586b90cca34e4293833500322b8467280331a260dcc3658405003a029425186c909b2043419381270b960f1c0a182c3016e012c62c8637004a004a025c00b0d72199469c8533072217e43f2881b017a35f431d8728808b002c00c8345014a33240228ce5111a2c244574045866a0462012c019008a1b2401280eb14ce04043cb83cd0002279402a8079061e0df45a340138032004c022804b0f420f4428083988097011401281010f41011e02f81ed00dd)) (q (ReplayFast.packedGroup 5 0x2413684fb120204bc14f84bf0972301c43a875307aa03dc24d822509c20fdc2088835048611ec29382d2800f000c0058007001213ec006825d0022041c07f897918d60004009815300b6010c0b0806e8027000c0038011020a0034248886a8023000c005800d04ba003e00484fb04da005409784b912d6010c0a683d0801b000c00388170032001c001800b001213ec00688170d6a21142b880bb068e13841fb8249038612e2004c009003e2b3c001800b000e007c12e801302c2003c021885d008e25e4001800700161a44011806310c5003e003800302c2016c10481d5023a25e402940098016007c00882ed0bfe003c00b802100120d9c446402180ae000a004c00b0006029400f85ff001e041400b888d09ce215c66488af004200241ea80228013002c00483f7082210542ad804d12ae098406c4023813a0282010c00b07ee1ad42ff84e7190a0ea41d282e5004211f40118c390ac1008e52185550a4a132c3cf81970a1500860048411082e008413280d8803f059c001800b003e003c414819100e9007e001800b0bee003c00b88290322029444684e710ae0e6c1a3801d90be056a008c007001e005c435400f8006003c0084019848a2112008c6d50022004c005800916f606fc3b68c8b0eae317c17680970e521ccc333823d14a607ea009c007022d004600984df09ce004400d881a8027000c0058c8b0eae317c2fb8013002a1c7c3b9801d0032206a00ec00b0906012200dc003001600660618848802b014400140138016000c00880a507361a4442740118006289c0188820801f02e4082400d800e000c005881703222172004c1310007002400a800308ba0032001c00b002a000c35a8009002217dc24887db1912317c051846d0ec21a4c00780a50fca0e9c3f583f703ae0c047288274801f003c0d6821900250056007801501260032009c20f00b6004a00ac00f00061b5428e8af5060e1f9402d8acf0dbe00bc31b820f002701640334003801e002400b800d00060044533802b0542052c050802d010221dc1ef400d801a1fca001c007001e00240088003069e004a001c75718be025c3ad874700120974038831f063a008c00180b2802700ec005827706c50046013800f800e00440078009002a21ac2488012802b247c2664013800e002c3f0801101ea003c2fb831f06160c341928c5f1912028c0d48671006a007c5ac875100f6217409f813b072e06d408a4011800e0044003800f0fc2002400580070bee1ad400c80a500f621741d3886307ee32b4056800b000e17dc35a801703be21aa007c0070fc2003c0038cc702ce21aa007c007001e004600b816e801f) (q (ReplayFast.packedGroup 2 0x441488570322006c002834709c20072000c0030016001c006810501d60c94109810702fa067c2fb80ff00020c7c34c86db0c6e01bc021801b001213ec25b83cd1912028c62f86b50d3a0c2c59c846d120e06943b089f1114a09ec11f86b70ea500360068003001e002a006c00b0bee002c00181910036) (ReplayFast.packedGroup 1 0xc00586b5000e00340758105000217fc176831f07521a740db81c716ee27c442584328003059c001800b0bee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3968,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z819 1),Z1813,Z2657⟩,⟨⟨Z285,Z4103,Z285,Z285⟩,Z1018,(R u56 Z2025 56),(R u56 Z2869 56)⟩,⟨(R u106 Z473 106),Z1225,(R Z2274 u124 124),Z3247⟩,⟨Z683,(R u93 Z1582 93),(R Z2487 u110 110),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z884 26),Z1858,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R (R Z2086 u33 33) u42 42),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z529,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2350 u42 42),Z3319⟩,⟨(R u71 Z739 71),Z1614,Z2548,Z3747⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4015 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z943 u3 3) u27 27),(R u101 Z1891 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,Z2170,(R u121 Z3037 121)⟩,⟨Z573,Z1393,Z2411,Z3388⟩,⟨Z769,Z1653,(R Z2593 u122 122),(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z180,Z4069,Z180,Z180⟩,Z973,(R u101 Z1934 101),(R u56 Z2807 56)⟩,⟨(R u65 Z424 65),Z1177,(R u60 Z2231 60),Z3199⟩,⟨Z599,(R u93 Z1530 93),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨Z791,Z1750,Z2641,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),Z1819,(R u60 Z2661 60)⟩,⟨⟨Z290,Z4108,Z290,Z290⟩,Z1022,(R u56 Z2031 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u106 Z484 106),Z1235,(R u37 Z2284 37),(R Z3261 u125 125)⟩,⟨(R Z702 u110 110),Z1586,(R u57 Z2497 57),Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3997,(R Z61 u130 130),(R Z61 u130 130)⟩,Z897,Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1107,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨Z540,Z1374,Z2383,Z3324⟩,⟨(R u71 Z746 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨Z155,(R Z4038 u27 27),Z155,Z155⟩,Z948,(R u101 Z1898 101),Z2784⟩,⟨(R u71 Z367 71),(R u7 Z1139 7),(R Z2194 u171 171),(R u121 Z3041 121)⟩,⟨Z577,Z1437,Z2424,Z3420⟩,⟨Z773,Z1657,Z2613,Z3919⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,(R (R Z994 u28 28) u148 148),Z1958,(R u56 Z2815 56)⟩,⟨Z436,(R u56 Z1191 56),Z2241,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u93 Z631 93),Z1540,Z2468,Z3609⟩,⟨Z797,Z1754,Z2645,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,Z859,(R Z1839 u164 164),(R u56 Z2666 56)⟩,⟨⟨(R Z298 u69 69),Z4116,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1053,Z2052,(R u57 Z2920 57)⟩,⟨Z500,(R u121 Z1276 121),(R (R Z2325 u110 110) u125 125),Z3300⟩,⟨(R u7 Z710 7),(R u93 Z1591 93),(R u121 Z2516 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4004 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,Z1870,(R u101 Z2742 101)⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,Z1118,(R u106 Z2147 106),Z2999⟩,⟨Z546,Z1384,Z2389,Z3352⟩,⟨Z754,Z1641,Z2573,Z3825⟩⟩,⟨⟨⟨Z159,(R Z4043 u27 27),Z159,Z159⟩,Z956,Z1905,Z2797⟩,⟨Z386,(R u71 Z1163 71),Z2218,(R u57 Z3116 57)⟩,⟨Z587,(R u93 Z1490 93),Z2434,Z3430⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R Z2619 u179 179),Z3928⟩⟩,⟨⟨⟨Z188,Z4083,Z188,Z188⟩,Z999,(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨(R u26 Z446 26),(R u56 Z1202 56),(R u106 Z2251 106),Z3231⟩,⟨(R u93 Z641 93),(R Z1552 u90 90),Z2479,Z3613⟩,⟨Z801,(R u106 Z1758 106),(R u60 Z2649 60),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z873 26),(R Z1844 u164 164),Z2683⟩,⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1060 93),(R Z2061 u120 120),(R u57 Z2925 57)⟩,⟨Z522,(R u26 Z1296 26),Z2343,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z723 7),Z1597,(R u121 Z2529 121),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4009 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z918,(R u37 Z1880 37),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1124,(R (R (R u106 Z2166 106) u110 110) u122 122),(R u57 Z3010 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1389,Z2404,Z3382⟩,⟨Z762,Z1648,(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4049 u27 27),(R Z163 u3 3),(R Z163 u3 3)⟩,Z966,(R u37 Z1910 37),(R Z2801 u120 120)⟩,⟨(R u1 Z401 1),(R u71 Z1171 71),Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z595,(R (R u93 Z1498 93) u125 125),Z2442,Z3488⟩,⟨Z785,Z1728,Z2630,Z3939⟩⟩,⟨⟨⟨Z192,Z4092,Z192,Z192⟩,Z1006,(R u101 (R u71 Z2000 71) 101),(R Z2856 u120 120)⟩,⟨(R u26 Z457 26),Z1213,(R u106 Z2260 106),(R (R Z3235 u64 64) u191 191)⟩,⟨Z665,(R (R Z1574 u27 27) u29 29),(R Z2483 u110 110),Z3641⟩,⟨Z808,(R (R Z1787 u3 3) u33 33),(R u56 Z2653 56),(R Z3961 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3969,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z821 1),Z1814,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,Z1019,(R u56 Z2028 56),(R u56 Z2872 56)⟩,⟨Z477,(R Z1231 u120 120),Z2276,(R Z3258 u125 125)⟩,⟨Z690,(R u93 Z1583 93),Z2488,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u22 22),Z1860,Z2700⟩,⟨⟨(R u71 Z322 71),Z4129,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1104,(R u121 (R u106 Z2093 106) 121),(R u121 Z2936 121)⟩,⟨Z531,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R Z2351 u42 42),Z3321⟩,⟨(R u71 Z740 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,(R u101 Z1892 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z363 71),Z4161,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1129,Z2188,(R u121 Z3038 121)⟩,⟨Z574,Z1425,Z2414,Z3390⟩,⟨Z770,Z1654,Z2594,Z3910⟩⟩,⟨⟨⟨Z181,Z4071,Z181,Z181⟩,Z976,(R u101 Z1937 101),(R u56 Z2808 56)⟩,⟨(R u65 Z427 65),Z1182,Z2232,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z626,(R u93 Z1534 93),(R (R Z2460 u64 64) u176 176),Z3506⟩,⟨Z794,Z1751,Z2642,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1825,(R u60 Z2662 60)⟩,⟨⟨Z291,Z4109,Z291,Z291⟩,Z1023,Z2033,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z487 u90 90),(R u57 (R u26 Z1244 26) 57),(R u101 Z2313 101),(R Z3263 u125 125)⟩,⟨(R Z703 u110 110),Z1588,(R u57 Z2499 57),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,Z1867,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z331 71),Z4141,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨Z541,Z1377,Z2385,Z3327⟩,⟨(R u71 Z748 71),Z1634,(R (R Z2566 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z156,(R Z4039 u27 27),Z156,Z156⟩,Z950,(R u101 Z1899 101),Z2786⟩,⟨(R u71 Z368 71),(R u7 Z1146 7),(R Z2195 u171 171),(R u57 Z3106 57)⟩,⟨Z579,(R (R Z1443 u90 90) u124 124),Z2427,Z3424⟩,⟨Z774,Z1658,(R Z2615 u179 179),Z3920⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨Z440,Z1199,(R u60 Z2242 60),Z3211⟩,⟨Z632,Z1541,Z2469,Z3610⟩,⟨Z798,(R u106 Z1755 106),Z2646,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3980 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R Z1841 u164 164),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),Z4117,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1054 93),Z2055,(R u57 Z2922 57)⟩,⟨(R (R Z514 u3 3) u27 27),(R u121 Z1277 121),Z2332,Z3306⟩,⟨(R u7 Z713 7),(R u93 Z1592 93),(R u121 Z2519 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4005 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z911 u90 90),(R u37 Z1873 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z339 7),Z4147,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1120,(R u106 Z2152 106),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z548,Z1385,Z2392,Z3353⟩,⟨Z758,Z1642,Z2577,Z3854⟩⟩,⟨⟨⟨Z160,(R Z4044 u27 27),Z160,Z160⟩,Z958,(R u37 Z1906 37),Z2798⟩,⟨Z387,(R u71 Z1165 71),Z2219,(R u57 Z3117 57)⟩,⟨Z591,(R (R u93 Z1495 93) u125 125),Z2435,Z3469⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R Z2620 u179 179),Z3930⟩⟩,⟨⟨⟨Z189,Z4084,Z189,Z189⟩,Z1000,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨Z451,(R Z1203 u22 22),(R u106 Z2253 106),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z644 93),Z1553,Z2480,Z3632⟩,⟨Z802,Z1761,Z2650,Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u26 Z878 26),Z1845,Z2689⟩,⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1062,Z2064,(R u57 Z2926 57)⟩,⟨Z523,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2344,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z725 7),Z1598,(R u121 Z2532 121),Z3743⟩⟩,⟨⟨⟨Z87,(R Z4010 u22 22),Z87,Z87⟩,Z921,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z343 7),Z4153,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R (R u106 Z2167 106) u122 122),(R u57 Z3011 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1390,Z2406,Z3384⟩,⟨Z764,Z1649,(R Z2589 u122 122),Z3898⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4066,(R Z164 u3 3),(R Z164 u3 3)⟩,Z969,(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),Z2223,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z596,(R (R u93 Z1499 93) u125 125),Z2444,Z3491⟩,⟨Z787,(R (R Z1734 u33 33) u42 42),Z2633,Z3940⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,Z1009,Z2011,(R Z2857 u120 120)⟩,⟨(R Z462 u42 42),Z1219,(R u106 Z2262 106),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z674 u142 142),(R (R Z1579 u27 27) u29 29),(R Z2484 u110 110),Z3642⟩,⟨Z809,(R (R Z1788 u3 3) u33 33),(R u56 Z2654 56),(R Z3963 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3970,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),Z1817,(R u56 Z2659 56)⟩,⟨⟨Z288,Z4106,Z288,Z288⟩,Z1020,Z2029,(R u56 Z2875 56)⟩,⟨(R u106 Z479 106),(R Z1232 u120 120),(R u37 Z2278 37),(R Z3259 u125 125)⟩,⟨Z699,Z1584,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1864,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R u121 (R u106 Z2096 106) 121),(R u121 Z2937 121)⟩,⟨Z535,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2354 u42 42),Z3322⟩,⟨(R u71 Z742 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨Z141,(R Z4035 u27 27),Z141,Z141⟩,Z945,(R u101 Z1895 101),Z2770⟩,⟨⟨(R u71 Z365 71),Z4167,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R Z2191 u171 171),(R u121 Z3039 121)⟩,⟨Z575,Z1426,Z2418,Z3412⟩,⟨Z771,Z1655,Z2606,Z3914⟩⟩,⟨⟨⟨Z182,Z4072,Z182,Z182⟩,Z982,(R u101 Z1938 101),(R u56 Z2811 56)⟩,⟨(R u65 Z430 65),Z1187,(R u60 Z2233 60),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u93 Z628 93),(R u93 Z1535 93),(R (R Z2461 u64 64) u176 176),Z3545⟩,⟨Z795,(R u106 Z1752 106),Z2643,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z853 65),Z1828,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z293,Z4112,Z293,Z293⟩,Z1050,Z2048,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z493,(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),Z3293⟩,⟨(R Z704 u110 110),Z1589,(R u57 Z2503 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4000 u22 22) u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1868,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1112,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z544,Z1378,Z2386,Z3328⟩,⟨(R u71 Z749 71),Z1636,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z157,(R Z4040 u27 27),Z157,Z157⟩,Z952,(R u101 Z1901 101),Z2788⟩,⟨(R u71 Z369 71),(R u7 Z1148 7),Z2203,(R u57 Z3110 57)⟩,⟨Z581,(R (R Z1444 u90 90) u124 124),Z2430,Z3425⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179),Z3924⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨Z441,(R u56 Z1200 56),(R u60 Z2243 60),Z3225⟩,⟨(R u93 Z635 93),Z1542,Z2471,Z3611⟩,⟨Z799,(R u106 Z1756 106),Z2647,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3982 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z866 26),(R Z1842 u164 164),Z2676⟩,⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1056,(R Z2058 u120 120),(R u57 Z2923 57)⟩,⟨(R (R Z519 u3 3) u27 27),(R u121 (R u93 Z1279 93) 121),Z2333,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z714 7),(R u93 Z1594 93),(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z914 u90 90),(R u37 Z1875 37),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u106 Z2158 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z557,Z1387,Z2394,Z3359⟩,⟨Z759,Z1645,Z2579,Z3866⟩⟩,⟨⟨⟨Z161,(R Z4045 u27 27),Z161,Z161⟩,Z961,(R u37 Z1907 37),Z2799⟩,⟨(R u1 Z389 1),(R u71 Z1167 71),Z2220,Z3158⟩,⟨Z593,(R (R u93 Z1496 93) u125 125),Z2437,Z3471⟩,⟨Z779,Z1712,Z2621,Z3936⟩⟩,⟨⟨⟨Z190,Z4088,Z190,Z190⟩,Z1002,(R u101 (R u71 Z1997 71) 101),(R Z2853 u120 120)⟩,⟨(R u26 Z452 26),Z1209,Z2256,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1562,Z2481,Z3633⟩,⟨Z803,Z1765,Z2651,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z879 26),Z1846,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4122,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1067 93),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z525,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2345,Z3317⟩,⟨(R u71 Z733 71),Z1604,Z2537,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,(R u101 Z1889 101),Z2758⟩,⟨⟨(R u7 Z344 7),Z4156,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,(R (R (R u106 Z2168 106) u110 110) u122 122),(R u57 Z3013 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1391,Z2408,Z3385⟩,⟨Z765,Z1650,(R Z2591 u122 122),Z3900⟩⟩,⟨⟨⟨Z178,Z4067,Z178,Z178⟩,Z970,(R u37 Z1913 37),(R Z2805 u120 120)⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),Z2228,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z597,(R u93 Z1528 93),Z2450,Z3495⟩,⟨Z788,(R (R Z1737 u33 33) u42 42),Z2636,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4100,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1012,Z2022,(R u56 Z2862 56)⟩,⟨Z467,Z1220,(R u106 Z2264 106),Z3244⟩,⟨Z679,(R u93 Z1580 93),(R Z2485 u110 110),Z3644⟩,⟨Z811,(R (R Z1791 u3 3) u33 33),(R u60 Z2655 60),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1818,(R u56 Z2660 56)⟩,⟨⟨Z289,Z4107,Z289,Z289⟩,Z1021,(R u56 Z2030 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u106 Z481 106),(R Z1233 u120 120),(R u37 Z2281 37),(R Z3260 u125 125)⟩,⟨(R Z701 u110 110),Z1585,(R u57 Z2493 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1865,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1106,(R u121 (R u106 Z2100 106) 121),(R u121 Z2938 121)⟩,⟨Z538,Z1370,Z2382,Z3323⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z153,(R Z4037 u27 27),Z153,Z153⟩,Z947,(R u101 Z1896 101),(R Z2778 u22 22)⟩,⟨(R u71 Z366 71),(R u7 Z1137 7),(R Z2193 u171 171),(R u121 Z3040 121)⟩,⟨Z576,Z1428,Z2420,Z3415⟩,⟨Z772,Z1656,Z2607,Z3916⟩⟩,⟨⟨⟨Z183,Z4073,Z183,Z183⟩,(R (R Z992 u28 28) u148 148),(R Z1957 u110 110),(R u56 Z2813 56)⟩,⟨(R u65 Z431 65),(R u56 Z1189 56),(R u60 Z2240 60),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z629,(R u93 Z1536 93),Z2467,Z3551⟩,⟨Z796,(R u106 Z1753 106),Z2644,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z856 65),Z1836,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R Z295 u69 69),Z4113,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1051 93),Z2050,(R u57 Z2919 57)⟩,⟨Z497,(R u121 (R u93 Z1274 93) 121),(R u101 Z2320 101),Z3294⟩,⟨Z705,(R u93 Z1590 93),(R Z2511 u33 33),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4002 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,Z1869,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,(R u106 Z2145 106),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z545,Z1381,Z2388,Z3351⟩,⟨(R u71 Z751 71),Z1639,Z2568,Z3823⟩⟩,⟨⟨⟨Z158,(R Z4042 u27 27),Z158,Z158⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨(R u71 Z370 71),(R u7 Z1149 7),Z2217,(R u57 Z3111 57)⟩,⟨Z584,(R (R Z1446 u90 90) u124 124),Z2432,Z3427⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179),Z3926⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,Z997,(R u37 (R u7 Z1973 7) 37),Z2832⟩,⟨(R u26 Z443 26),(R u56 Z1201 56),(R u106 Z2250 106),Z3226⟩,⟨(R u93 Z637 93),Z1546,Z2478,Z3612⟩,⟨Z800,Z1757,(R u56 Z2648 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,Z868,(R Z1843 u164 164),Z2677⟩,⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1058 93),(R Z2060 u120 120),(R u57 Z2924 57)⟩,⟨Z520,(R u121 (R u93 Z1280 93) 121),Z2339,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z722 7),(R u93 Z1595 93),(R u121 Z2525 121),Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4007 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1123,(R (R (R u106 Z2164 106) u110 110) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z567 u28 28) u140 140),Z1388,Z2401,Z3380⟩,⟨Z761,Z1647,Z2583,Z3868⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4048 u27 27),(R Z162 u3 3),(R Z162 u3 3)⟩,Z964,(R u37 Z1908 37),(R Z2800 u120 120)⟩,⟨(R u1 Z396 1),(R u71 Z1169 71),Z2221,Z3166⟩,⟨Z594,(R (R u93 Z1497 93) u125 125),Z2439,Z3472⟩,⟨Z780,Z1724,Z2627,Z3938⟩⟩,⟨⟨⟨Z191,Z4090,Z191,Z191⟩,Z1005,(R u101 (R u71 Z1999 71) 101),(R Z2855 u120 120)⟩,⟨(R u26 Z454 26),Z1210,Z2258,(R (R Z3234 u64 64) u191 191)⟩,⟨Z652,Z1563,(R Z2482 u110 110),Z3635⟩,⟨Z804,Z1773,(R u60 (R u56 Z2652 56) 60),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,Z880,Z1856,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨Z526,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2349,Z3318⟩,⟨(R u71 Z736 71),Z1606,Z2541,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z938 u3 3) u27 27),(R u101 Z1890 101),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z361 71),Z4157,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1127,(R (R (R u106 Z2169 106) u110 110) u122 122),(R u121 Z3036 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1392,Z2409,Z3386⟩,⟨Z768,Z1652,(R Z2592 u122 122),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z179,Z4068,Z179,Z179⟩,Z971,(R u101 Z1932 101),Z2806⟩,⟨(R u65 Z421 65),(R u71 Z1175 71),(R u60 Z2229 60),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z598,(R u93 Z1529 93),(R (R Z2456 u64 64) u176 176),Z3500⟩,⟨Z790,(R u106 Z1749 106),Z2639,(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z284,Z4102,Z284,Z284⟩,Z1017,(R u56 Z2023 56),(R u56 Z2863 56)⟩,⟨(R u106 Z470 106),Z1222,Z2267,Z3245⟩,⟨Z680,(R u93 Z1581 93),Z2486,Z3645⟩,⟨(R u1 Z814 1),Z1799,(R u60 Z2656 60),Z3967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
