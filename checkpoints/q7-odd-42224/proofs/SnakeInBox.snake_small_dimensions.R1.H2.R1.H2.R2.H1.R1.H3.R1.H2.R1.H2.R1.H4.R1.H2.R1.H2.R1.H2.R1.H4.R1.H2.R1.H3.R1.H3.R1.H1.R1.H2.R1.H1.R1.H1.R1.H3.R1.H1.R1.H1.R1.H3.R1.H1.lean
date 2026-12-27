import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (lf 286725) (lf 101716168335497) (lf 47834326425623) (lf 3260675)) (node (lf 1216014783430770704) (lf 106114751783085) (lf 8265145767599913156766) (lf 3244369)) (node (lf 118208171548823) (lf 1614019) (lf 128108608659625) (lf 10469629980)) (node (lf 53328528744465) (lf 7315529805) (lf 2056439) (lf 2064579))) (node (node (lf 565253) (lf 129204361732267) (lf 119311441764505) (lf 3293455)) (node (lf 3288604689) (lf 12416516248) (lf 9445746397715736690848) (lf 3211631)) (node (lf 7969822190145161576584) (lf 125908377215173) (lf 16846282987) (lf 117659019165736)) (node (lf 106113677861009) (lf 909391) (lf 8523833451) (lf 15435874383))) (node (node (lf 40134925950981) (lf 792728653582860428) (lf 6376087579) (lf 3309863)) (node (lf 1812127763) (lf 173726729863196) (lf 59930162520133) (lf 13422878792)) (node (lf 237595) (lf 8486430125394151096454) (lf 139104127590605) (lf 16912842796)) (node (lf 125905424130211) (lf 123709085524113) (lf 140754468946156) (lf 139652339056726))) (node (node (lf 110512261177481) (lf 11745452199) (lf 69825498701911) (lf 3350935)) (node (lf 5704491013) (lf 140200551866527) (lf 1892455) (lf 109961363914776)) (node (lf 3468267126628559306774) (lf 745549) (lf 140203773452463) (lf 1572943)) (node (lf 10847144907794660253730) (lf 14430134419) (lf 9445881521099733975230) (lf 10847144907794660253730)))) (node (node (node (lf 1204357) (lf 6789194545579406164104) (lf 47834259308566) (lf 3350935)) (node (lf 1695889) (lf 106114751766673) (lf 53332689952801) (lf 3342675)) (node (lf 1253401) (lf 1613893) (lf 128108541313192) (lf 123155772080156)) (node (lf 88521357631641) (lf 7315628109) (lf 2056419) (lf 117661166649416))) (node (node (lf 11074117765) (lf 102816082649251) (lf 123709622493385) (lf 3211543)) (node (lf 9731940489) (lf 8254873643) (lf 7181475939) (lf 3342703)) (node (lf 102815008792731) (lf 117111747289221) (lf 1941613) (lf 16912810024)) (node (lf 8265006124671624741008) (lf 1958095) (lf 8255135803) (lf 17046683727))) (node (node (lf 40134926082057) (lf 1062944631225090188) (lf 14967070875) (lf 3260715)) (node (lf 945853788618670227) (lf 8523341883) (lf 7248584772) (lf 14362402902)) (node (lf 10738704538) (lf 40136939708425) (lf 1135037413930598604) (lf 109963645616186)) (node (lf 125905424130181) (lf 1008921229322158224) (lf 2089087) (lf 139653010145376))) (node (node (lf 9887797121271134789636) (lf 16040452263) (lf 69825364451359) (lf 3293509)) (node (lf 1237015) (lf 141300197744825) (lf 60480052543526) (lf 117657945423896)) (node (lf 12819095707) (lf 1679555) (lf 7449976881) (lf 15033958496)) (node (lf 783718705347707014) (lf 6241820755) (lf 141304359002337) (lf 783718705347707014)))) (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 9076798002144061571270) (lf 3326217)) (node (lf 1695903) (lf 12550824099) (lf 436900847076114464) (lf 3342685)) (node (lf 2214797321) (lf 55530236715013) (lf 7315742819) (lf 139648446742556)) (node (lf 123705863954585) (lf 15906480325) (lf 1859763) (lf 16913072200))) (node (node (lf 1122439) (lf 1053944579064422562) (lf 1008925627905638600) (lf 3195163)) (node (lf 14026940553) (lf 1126004372998078634) (lf 13060772241828668530722) (lf 3277179)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 7315693645) (lf 13087637548)) (node (lf 53878888644643) (lf 6510223437) (lf 16980599003) (lf 125358553464916))) (node (node (lf 9740205152083657170948) (lf 4228259887) (lf 53332555767885) (lf 3178813)) (node (lf 696339) (lf 8523341855) (lf 128108474179749) (lf 2064519)) (node (lf 1302559) (lf 43985364631560) (lf 7449960551) (lf 117660227125306)) (node (lf 1368103) (lf 5704933395) (lf 69827176546398) (lf 16913317990))) (node (node (lf 112710479126669) (lf 3288719405) (lf 123710025195735) (lf 3260743)) (node (lf 47830836387863) (lf 141300197695649) (lf 128108608413863) (lf 16912678936)) (node (lf 14966841503) (lf 1925327) (lf 7382859824) (lf 17047224446)) (node (lf 2751774728) (lf 119311307530437) (lf 141304291885280) (lf 2751774728)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 9076798002144061472918) (lf 3162383)) (node (lf 5435957261) (lf 507942) (lf 141302345441441) (lf 3318163)) (node (lf 828750302635278472) (lf 11953940561512800755716) (lf 4501501009324950700074) (lf 13087604776)) (node (lf 123705863938201) (lf 1695823) (lf 17114783959) (lf 14362992726))) (node (node (lf 1122313) (lf 97318390292621) (lf 6376104027) (lf 3277089)) (node (lf 7674638256168252833928) (lf 483373) (lf 15772475619) (lf 11543830572)) (node (lf 981871590655615122) (lf 1468229558850879559) (lf 13429720636300764741676) (lf 117659287601196)) (node (lf 12013854883) (lf 6510223377) (lf 17114816699) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 7449468967) (lf 12839352759550854397980) (lf 3309885)) (node (lf 204805) (lf 140200686117051) (lf 8707908163813707907236) (lf 94568200896536)) (node (lf 2080595991) (lf 128107668906121) (lf 8523735087) (lf 16912957498)) (node (lf 6912548903) (lf 14430150867) (lf 141304358887647) (lf 6912548903))) (node (node (lf 918828891648401540) (lf 3288702993) (lf 140202699612375) (lf 3195211)) (node (lf 5838725143) (lf 1153027620231119008) (lf 9076843046387410583718) (lf 102265050841116)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 1007715) (lf 14362894422)) (node (lf 101716168335525) (lf 14295908548) (lf 3195139) (lf 101716168335525))))) (node (node (node (node (lf 286739) (lf 97318121808009) (lf 52232641372183) (lf 3285391)) (node (lf 1187975) (lf 106114751783081) (lf 9371954918371161129118) (lf 3342673)) (node (lf 711652314142883974) (lf 1630403) (lf 128108608430249) (lf 13892812828)) (node (lf 10625473221738958618640) (lf 6241755205) (lf 2023651) (lf 17047249022))) (node (node (lf 9463472261) (lf 102815948431523) (lf 123709622509769) (lf 3326223)) (node (lf 5436088337) (lf 1531963) (lf 1153045214162190496) (lf 3244399)) (node (lf 972878685320454280) (lf 117111478853765) (lf 16040943787) (lf 123156577386536)) (node (lf 123705863905425) (lf 1712335) (lf 8523833435) (lf 15436734566))) (node (node (lf 22541666230281) (lf 1062946280693907620) (lf 4501428942933745877018) (lf 3326247)) (node (lf 10403111059) (lf 1564735) (lf 59380406698052) (lf 1105999)) (node (lf 270365) (lf 8486466157489704943750) (lf 139104127590573) (lf 139649520484396)) (node (lf 125905692565667) (lf 1008921229322191048) (lf 17181942010) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 12819226795) (lf 53332690001951) (lf 3178821)) (node (lf 696349) (lf 1144019871287591070) (lf 61029808365639) (lf 10201194520)) (node (lf 10805829783) (lf 876635) (lf 1076488969238724782) (lf 1695936)) (node (lf 96218610196643) (lf 14698569875) (lf 9445881521099197104318) (lf 96218610196643)))) (node (node (node (lf 1335429) (lf 8560118009301034123428) (lf 51682885550102) (lf 3178761)) (node (lf 1302663) (lf 106114751733905) (lf 53332555735073) (lf 3178845)) (node (lf 2214797335) (lf 46734412161093) (lf 128108407095464) (lf 125354795368476)) (node (lf 106113677910173) (lf 14027432133) (lf 2056403) (lf 123158724870216))) (node (node (lf 13221601413) (lf 129205167055019) (lf 123709622493337) (lf 3227927)) (node (lf 10805715085) (lf 549473243359428634) (lf 6778806307) (lf 3252619)) (node (lf 120407194837147) (lf 125908377182341) (lf 7315742821) (lf 139649252048936)) (node (lf 1335331) (lf 1712209) (lf 13946306040904549089338) (lf 17047347326))) (node (node (lf 9740061028098951421956) (lf 1062946280693858444) (lf 1126021967331868826) (lf 3309867)) (node (lf 204819) (lf 69823216705583) (lf 130307497681093) (lf 15033491552)) (node (lf 87971467575436) (lf 44535120437257) (lf 1067481769849749676) (lf 12482895930)) (node (lf 125905692565637) (lf 1728595) (lf 69827243663423) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 16040583343) (lf 69825364418591) (lf 3342661)) (node (lf 1677910035) (lf 141300197744817) (lf 56631426072614) (lf 123155503644696)) (node (lf 14966579355) (lf 1794253) (lf 7449747505) (lf 15302393956)) (node (lf 1035923583015338118) (lf 5704933445) (lf 141304359002305) (lf 1035923583015338118)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 8191327264458147414166) (lf 3178765)) (node (lf 1695919) (lf 12550824083) (lf 53332622835744) (lf 3211615)) (node (lf 17593863946248) (lf 55531042086981) (lf 8255283307) (lf 94569274638376)) (node (lf 123708011454623) (lf 13758931085) (lf 1728691) (lf 139651399532616))) (node (node (lf 1237127) (lf 1417261) (lf 1008925627905540248) (lf 3244315)) (node (lf 11879587985) (lf 1126004372998078618) (lf 15504023779) (lf 10201653272)) (node (lf 102815008776339) (lf 1630279) (lf 7315693613) (lf 109962706092076)) (node (lf 11208532131) (lf 6510223433) (lf 16980598971) (lf 126458065109076))) (node (node (lf 84122371432581) (lf 7449485359) (lf 53332555767837) (lf 3195197)) (node (lf 1946361861) (lf 11732696719070832476190) (lf 130307497435301) (lf 17046757502)) (node (lf 2214846487) (lf 43985364615176) (lf 8523735147) (lf 123157785346106)) (node (lf 2751782947) (lf 6107619411) (lf 69827176546366) (lf 139653412798566))) (node (node (lf 95118293049477) (lf 3288719401) (lf 140202833862875) (lf 3293511)) (node (lf 5838675991) (lf 141300197630113) (lf 9076870068535266394310) (lf 139648178307096)) (node (lf 8191210140627843104918) (lf 1794243) (lf 60480387940400) (lf 13423370312)) (node (lf 26391030841352) (lf 118761551708356) (lf 141304291655872) (lf 26391030841352)))) (node (node (node (lf 1089541) (lf 10994736881380318609451) (lf 9076798001593970114710) (lf 3211535)) (node (lf 2214731785) (lf 507926) (lf 1013431976446263456) (lf 3342687)) (node (lf 972865490711134344) (lf 117111747322053) (lf 16040960235) (lf 109962437656616)) (node (lf 106113677893777) (lf 663631) (lf 16577781975) (lf 15033172047))) (node (node (lf 22541129293829) (lf 130303739125901) (lf 6241869907) (lf 3326241)) (node (lf 1204243) (lf 483357) (lf 15504007331) (lf 12483354682)) (node (lf 981886983952629915) (lf 1468229559387799623) (lf 139104127639781) (lf 123156845821996)) (node (lf 15235113123) (lf 101553310987325458780586000) (lf 16846250171) (lf 125358687682646))) (node (node (lf 110512261111941) (lf 7449600047) (lf 1826911) (lf 3326269)) (node (lf 5704458245) (lf 140200686117039) (lf 1044961022799544484) (lf 102264782405656)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 110621361574202983892762670) (lf 139650460008506)) (node (lf 3154436131) (lf 14698586323) (lf 141304358756543) (lf 3154436131))) (node (node (lf 253969) (lf 3288670225) (lf 122610245099679) (lf 3244363)) (node (lf 10256777031044749778962) (lf 1153027620231053472) (lf 9076870068535266164902) (lf 12886179868)) (node (lf 18143888220177) (lf 1679437) (lf 1007699) (lf 15033983072)) (node (lf 92919941079177) (lf 14497259716) (lf 3219847) (lf 92919941079177))))) (node (node (node (node (lf 141839281831940) (lf 128104447385737) (lf 51682885648454) (lf 3293443)) (node (lf 1302673) (lf 106114751766697) (lf 9371950412022486253726) (lf 3227987)) (node (lf 963857191877664902) (lf 1728707) (lf 128108474212521) (lf 116558702215196)) (node (lf 10625756950164884652048) (lf 7315497029) (lf 2023635) (lf 13893173320))) (node (node (lf 11074084997) (lf 129204227498147) (lf 123709622509721) (lf 3178773)) (node (lf 5436219409) (lf 4228341803) (lf 1859683) (lf 3285391)) (node (lf 1269787) (lf 125907571875973) (lf 15772442795) (lf 125355600674856)) (node (lf 123708011454617) (lf 1695943) (lf 8523833403) (lf 2064463))) (node (node (lf 40133852274697) (lf 8707655931444491223180) (lf 14967070931) (lf 3195179)) (node (lf 12013723795) (lf 4228341807) (lf 7248584802) (lf 1695879)) (node (lf 761885) (lf 1646665) (lf 130307497500845) (lf 12886425658)) (node (lf 95119098552453) (lf 941365585509941392) (lf 16980590828) (lf 126458870415456))) (node (node (lf 7379382255801213173892) (lf 16040452267) (lf 69825498701855) (lf 3195205)) (node (lf 696325) (lf 1144019321196232862) (lf 61029808136231) (lf 13892780056)) (node (lf 12819112095) (lf 1486246157188972620) (lf 1144045712696787118) (lf 14228652116)) (node (lf 127004935774371) (lf 1744981) (lf 9445881518900173848766) (lf 127004935774371)))) (node (node (node (lf 1597573) (lf 8560081976655523119240) (lf 119311441748167) (lf 3211529)) (node (lf 1433735) (lf 797232803100295312) (lf 53332622934096) (lf 3195229)) (node (lf 1677910025) (lf 55530505183301) (lf 1925227) (lf 126454307012636)) (node (lf 123705863954589) (lf 15906513101) (lf 2056371) (lf 125357748158536))) (node (node (lf 13221798021) (lf 129205167022243) (lf 119311307448473) (lf 3277079)) (node (lf 11879456909) (lf 102816351084699) (lf 7181492323) (lf 3187075)) (node (lf 102814874558611) (lf 7822338331541218279556) (lf 7315742765) (lf 102266124582956)) (node (lf 2886000675) (lf 53331750395977) (lf 17114833147) (lf 117661971955796))) (node (node (lf 9740205143287027277828) (lf 3288719403) (lf 53332555817045) (lf 3178801)) (node (lf 5704458259) (lf 69823216705567) (lf 130307766132933) (lf 15301927012)) (node (lf 10537353356) (lf 43985364631620) (lf 1135037413930401964) (lf 13893058618)) (node (lf 774711505958748292) (lf 5839167571) (lf 69827243532351) (lf 16913301604))) (node (node (lf 95117487743109) (lf 1450033) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 47830433718291) (lf 141300197744801) (lf 60480052314150) (lf 125354526933016)) (node (lf 12819095703) (lf 1925325) (lf 7315529777) (lf 15436611686)) (node (lf 1384489) (lf 6241820741) (lf 141304358772929) (lf 1384489)))) (node (node (node (lf 1597587) (lf 1400875) (lf 9076798002144061571222) (lf 3244301)) (node (lf 927837191354318982) (lf 102266595197074) (lf 53332488618016) (lf 3244383)) (node (lf 119307817394327) (lf 55531042021381) (lf 7449960547) (lf 102265856147496)) (node (lf 88521223381137) (lf 15906480269) (lf 1126035161941164210) (lf 14227767375))) (node (node (lf 1368199) (lf 7315267629) (lf 1008925627771322520) (lf 3178785)) (node (lf 14027071633) (lf 1126004372998013082) (lf 15772459235) (lf 10470088732)) (node (lf 120409073901723) (lf 56630687899719) (lf 7315497005) (lf 13892943916)) (node (lf 11476967587) (lf 53331750363153) (lf 17114816747) (lf 16913170516))) (node (node (lf 92918464454789) (lf 4228243499) (lf 53332555702301) (lf 3244349)) (node (lf 237593) (lf 106115691405487) (lf 1062977070778040516) (lf 85772107743256)) (node (lf 4228128799) (lf 128107668906183) (lf 8523735143) (lf 125356808634426)) (node (lf 3154452519) (lf 5839151123) (lf 69827176415294) (lf 17047715966))) (node (node (lf 112710479093893) (lf 26941055115281) (lf 140202833862871) (lf 3342663)) (node (lf 2080563219) (lf 869299194036617376) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 1318945) (lf 1925315) (lf 7382630448) (lf 1695939)) (node (lf 3221561352) (lf 14497259730) (lf 3162371) (lf 3221561352)))) (node (node (node (lf 73733) (lf 10994736881380318601250) (lf 123709622509781) (lf 3244303)) (node (lf 3288473609) (lf 311318) (lf 1153045214564909216) (lf 3228003)) (node (lf 972878685320454294) (lf 125907840344261) (lf 15906726115) (lf 13892911144)) (node (lf 123705863938193) (lf 647239) (lf 139654554501334) (lf 15034081376))) (node (node (lf 22541666164741) (lf 130304007577741) (lf 6376087635) (lf 3211559)) (node (lf 188435) (lf 3959791645) (lf 15772442787) (lf 1572999)) (node (lf 981886983952621714) (lf 127008023060679) (lf 130307900350637) (lf 125355869110316)) (node (lf 8338730055520019054755) (lf 123709085556937) (lf 16846119099) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 11879702699) (lf 53332690034775) (lf 3211583)) (node (lf 696345) (lf 140200686117023) (lf 1062975421309026468) (lf 12886147096)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 140203773485287) (lf 1597632)) (node (lf 6912532515) (lf 14295916691) (lf 9445881521099734106334) (lf 6912532515))) (node (node (lf 385041) (lf 11215841098488869093392) (lf 140202699612319) (lf 3260747)) (node (lf 87421443301523) (lf 9445602264933327044768) (lf 9076870067985174806694) (lf 13087506460)) (node (lf 53328528777241) (lf 5436448837) (lf 811091) (lf 15302418532)) (node (lf 97318121824393) (lf 1761367) (lf 3227907) (lf 97318121824393))))) (node (node (node (node (lf 1106053) (lf 128104984289417) (lf 51682885648406) (lf 3326211)) (node (lf 1433745) (lf 97318390276241) (lf 1843297) (lf 3277139)) (node (lf 963857191810515078) (lf 1859779) (lf 128108541542600) (lf 117658213859356)) (node (lf 10625756950164750401552) (lf 5167947789) (lf 2023603) (lf 116561655005256))) (node (node (lf 13221568645) (lf 129205167038635) (lf 119311441666201) (lf 3277077)) (node (lf 2951695242168969035784) (lf 8254906427) (lf 6913040483) (lf 3309935)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 9224444023324234498218) (lf 126455112319016)) (node (lf 123708011454609) (lf 1827023) (lf 8255266875) (lf 2064591))) (node (node (lf 40134926016521) (lf 1062946280693907596) (lf 16846151899) (lf 3244331)) (node (lf 12013756563) (lf 4228341791) (lf 6778798148) (lf 14228185172)) (node (lf 88521223397517) (lf 44535120453701) (lf 139104127393965) (lf 13087752250)) (node (lf 125905692598437) (lf 1008921229322190992) (lf 17181941996) (lf 16913268832))) (node (node (lf 9887797112474236461060) (lf 12819226791) (lf 69825364451415) (lf 3227973)) (node (lf 10182981046451145162756) (lf 106115691389089) (lf 60480052543558) (lf 116558433779736)) (node (lf 10671579287) (lf 1695949) (lf 7449976913) (lf 14362869846)) (node (lf 127005338443943) (lf 51132995625029) (lf 9408965512754617893054) (lf 127005338443943)))) (node (node (node (lf 1204359) (lf 8560118005452542083208) (lf 122610110881991) (lf 3227913)) (node (lf 1433759) (lf 864788446912512144) (lf 53332622934048) (lf 3277149)) (node (lf 18143619768329) (lf 55531042054213) (lf 7449976939) (lf 16912711708)) (node (lf 106113677910169) (lf 14027432077) (lf 1859795) (lf 126457259802696))) (node (node (lf 882795696314450053) (lf 1053937981860438178) (lf 123709622395033) (lf 3326231)) (node (lf 14026940557) (lf 855786745484361882) (lf 6913024035) (lf 3219847)) (node (lf 120407060603027) (lf 8412634141899923931268) (lf 59930565189677) (lf 12886310956)) (node (lf 6644097059) (lf 5436448841) (lf 16980599019) (lf 123159530176596))) (node (node (lf 9740205152083120300036) (lf 3288719399) (lf 53332555816989) (lf 3326257)) (node (lf 237587) (lf 8523341871) (lf 130307766132901) (lf 15436144742)) (node (lf 10738704524) (lf 40136872591368) (lf 1957999) (lf 116560715481146)) (node (lf 1026913085091496068) (lf 6107603027) (lf 69826438225983) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 26941189365801) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 2080579607) (lf 141300197695665) (lf 135805726957799) (lf 126454038577176)) (node (lf 14966579351) (lf 1794255) (lf 7382859856) (lf 2064576)) (node (lf 3221561382) (lf 50583239802948) (lf 141304224555201) (lf 3221561382)))) (node (node (node (lf 1597603) (lf 58827831877675) (lf 9076770979996205891734) (lf 3326221)) (node (lf 1187857) (lf 4228177943) (lf 141302345490649) (lf 3277151)) (node (lf 119307817394313) (lf 11953868503918762827780) (lf 8255299691) (lf 12886278184)) (node (lf 106113677893785) (lf 1062963875027648652) (lf 17114783975) (lf 14228774996))) (node (node (lf 1630343) (lf 486415151055323148) (lf 1794139) (lf 3244321)) (node (lf 14027202705) (lf 1126002723126591642) (lf 15369789603) (lf 11275395112)) (node (lf 120409073868947) (lf 1468220762757857351) (lf 59930162339885) (lf 116559775957036)) (node (lf 11476983971) (lf 5436416017) (lf 17114816731) (lf 139652204838996))) (node (node (lf 92919001325701) (lf 4228243495) (lf 12839366271999406604316) (lf 3277117)) (node (lf 5704491033) (lf 106115691405471) (lf 1062977070778040484) (lf 92369177608216)) (node (lf 6375612447) (lf 128107668906181) (lf 7449927727) (lf 126456320278586)) (node (lf 56628003282983) (lf 12470404365078758055954) (lf 69826371108926) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 3288703017) (lf 140202833862815) (lf 3162443)) (node (lf 5838659603) (lf 1153027620231119024) (lf 8781695141208057757862) (lf 94568469331996)) (node (lf 53328528793629) (lf 1925339) (lf 7248412720) (lf 14228676692)) (node (lf 97318121824421) (lf 118761551708356) (lf 3187075) (lf 97318121824421)))) (node (node (node (lf 4630585349) (lf 102816082665643) (lf 119311441764553) (lf 3260687)) (node (lf 5435957257) (lf 106115288604825) (lf 1153045214564843680) (lf 3178861)) (node (lf 972878684850667656) (lf 112713432342661) (lf 15906726059) (lf 116559507521576)) (node (lf 123708011454621) (lf 778319) (lf 2056315) (lf 15302516836))) (node (node (lf 40133852209157) (lf 130303739076749) (lf 8255168603) (lf 3227943)) (node (lf 221203) (lf 368669) (lf 1876069) (lf 1597575)) (node (lf 1286173) (lf 7896134315035445444742) (lf 139104127639725) (lf 126455380754476)) (node (lf 95119098552483) (lf 123709085556881) (lf 141304224768237) (lf 16913186902))) (node (node (lf 110511187435657) (lf 16040468655) (lf 69825498701915) (lf 3277119)) (node (lf 237573) (lf 140200551866543) (lf 1062977070777794724) (lf 13087473688)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 131407411994799) (lf 13423345736)) (node (lf 6912598055) (lf 14698602707) (lf 9445881521099734106302) (lf 6912598055))) (node (node (lf 385055) (lf 97318524526761) (lf 140202699579551) (lf 3342667)) (node (lf 118207768879251) (lf 1153027619828400288) (lf 128108608659657) (lf 109961632350236)) (node (lf 53328528777233) (lf 6241787981) (lf 8188084306) (lf 15436636262)) (node (lf 128104984289447) (lf 52232641470487) (lf 3252619) (lf 128104984289447))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1e343c387460f0a083c033020d040e0198102820b00cc08247eb84c21faa2b1c3a90ac507a601a81e883d700d40f54483874e120a197c301065d15961d48564890b0e9c2424481874e12021a1c30306850cfe181833e86830c0c1a0490b84ca242a436c3a710d91fe601987f892d715544b4c4a709d1259e2cd833d09e525961e680f3080d23a619e88e892c70a6c02e89148c3f187c040487981f6001443c862892c30f442bf495f81e60a7248bc501122d25762c184dc8bf317e4002495b814a19324acc30f069d255e2aa85d29283086c4a049558ade15dc2a9827b100917c624385f083fb07f408c495380de053a4a8c1d10539253e11182b08c6716ec15845fd824e00142fe8632916722cc09146bb8e9a1aea4a6c0630245252e02b8118929316ec28d851f0bbe161c158493392660a6a3f0c7e10101251e1f583ee928b12dc26e493d927a02021a3c48d068e10124a1c4b30b3613f24a0c1d3036124fe0408183127b186435686349277166c3fd4939810e021417249378aba177a250c3a70746128220cc1d90aaa13b2209c4130b0a106249ac59b067a1062499c0e9023924c60748039023524be074811a925b13fc26a492b884e040408d492984e609ec32fc2d30cbe020230fc6a50c3d249e1dc827b0ae90ad615082f4855f0ad42c682ae924b0b6417d4923853e0bfa490c83f012a0a0417d491f85861f9248ec1d303de07c413d804c87d715f41f584c6923707444814919838e245e25984da89b3071c25984d8922b03a408c491387520e9c38e87a30bc60b0c4464821851620822f2c05d0171178e2f285810bc507fe0ff82f492230f34204490f876615da442c05b11091aee35d8094921b03a422d84149217148c1174909844606f2483c3d308ba1012482c06f032a053a2fac6ad0bea0012333c6ab0ccd240e16182989203093c2b848ff81ba038c0c148fd80c6084247dc3b30ae9183e355860e91f3105c20c83df090523de14282f68cff0fe41fd83d908650d9633f836491eb14a42e248f38b0a0fca478c3d911df107c1fa48ed876a0d42475c58f09f923a6031835c91cf12b425787e291cb03bc07587e691c70124470c3b306a5237e22d841a91bb03cc14d48db8336209246cc33509d5235e14482810129235620183508c9b09f43268080908716b43d5878311521edc421858b11a5186e30d808091a70c9c1fc48d1866a233e25384e6919b162c1fc48cb8b5a1eac3c188a90f6e210c464c58b118f171c462c39107f1230e0b5813c914b151c45248c1871a171a45fc2c305f122f613b888891770e4c26e48b98766125233dc67b06c922de1e683ee916b0c3c26448b3807207d244ec0c3113922c60cb814e915f140426b48ad80ee053a455c2bb0e2122a62d688a901c61c42454c5b30b5a1d6c3c187ab10860ae43b8874300ee053c0cb80dd0de5229e0cb85c70cfb0e540a7460386ca180c33e48a580ee092a451c1d5058a0a62450c31b083e0fca44fc261036e08c244ec1670279226e19284da913315e426248978aea0d342a7833309f922561138248912721fc0e4820f09ae136c1c88027065922461d98350911f12cc2cd833d09fe13e2446c1d90531222e280820a911307640f7488783b207c232fc61f0d4a197a442c1c9041d189600280e70bea1ab4312488387b60fe2440c4b3064213fc26d487f83920cac26d467787b60fca2fbc5f70cee0d9243ec55508c2175a43dc4a7098921e635785f890ef0ee42bb48758686140c19f48738a3615941358265056121c619e88310b1e13e2437c50f0a2a130a436c16b0892120a435c3cd080d21a61a7809f0699214e142885290cf0b2414d482d834a20b2432c28305ea099c108486386421352430c5550add217e2c485c490bb17ac3ff485b867a106a33cc67906c92166281876c90af0b7c170809490ab0b243b84853837e0822428c223056d213e1ec83f4909b16cc2dc87d4904b0b54412484b88c2175241dc2b3056e059441d4849832e0462423c42d0235211608c8199832e06643b448438b5e16c41bc48418bd60be441fc2db05ba025241ec2110366084a41dc263012920e61ec8599082d20de25984d4906b150c26b48338b161712338c6a50ce120c619e859b082d20be2c082b2905b17bc17f482b8642136a414c019104f0c04181835c904b0b5c04a48238642206426d48218506025240fc5330aed207625384c690370f6c1fa433186be0d741c583309033163c1fb48178c5218c63578630902b14cc26448138432191431e48118a861702322c6af0c89203e14f828504111dde3bb80188e8f1d1c35d8018901b17a43b446498d4a1922405c42d023d20260b58138900f0b242ea480581020d9430d86af0cf1200e1ec880186120fda1f8c58f07e2136a3ffc5ad0b811ff61ec84168ff712cc28084f48ff3059c06181028fef0f6420a47f58a5217023f9c1d909d11fc61ec84108fdf0f741fa47ed8072044a027c081009e1864356860a8c4719d4304c0810c12188a3f5c1b703d51fa61258247036a08c21f1c3e30b291f9e00280810bf21abc30d45ff800a17f62ff85fc8fcb03a414d47e3800a0d942fe86ab0cf5193630c86ad0c990dd61ba80188fc3186c2fdc5fb0bf2074c00247df81e610223eec1df0aae13a23edc3b108aa12523ecc44f08ba123a3ebc32107e5) (ReplayFast.packedGroup 6 0xb2c15c87370eba17142d785b10dc6035445687048ebb1edc4f082b90e6e1e5429485430a8e14fc3d886e3086e13143b280cb01b212ac2f785ff0f5e27944d6827b0c091b8e3cb875c859717ac3b240e181c2037436d8a030b8e1b942e1898b0db218d41bd85410dda09dc4e582ca8c6b16c42d786e5001a18d2165c6e513161b6416585c30b5e171c29485a50dc609dc2a5857703ea0b24460809f0baa116c4d0849f0dd528262d785b113350b2e2d282cb04de174c12c81ee940f09b417d46c78d8e1cba502c2a105fd280e45485c2940309dc39740e181c2037436d49ff85a20b3c30d49898b3e23d210ec5ff0c8e0872070c0dd01c227fa31ac6e50b5e16c44c440e18dba17bc37589e50b4a0b24433829903a617544e080bd08be03ec31a862901c217e231ac6dd0bde1bac4f289e10b4a1b8c36a82c90baa174c4df89c10aa628044d6827b0ad618644d0863508a2060c24a4a018dd21bbc2cd845b0bde14a42e2858b0b62052444e841b082a0cf421a49ad8aee26b41dc861a93ff1bcc2f586dc93fb01240f849fb889a123a4fcc4af09d5203640685eb0bde1f22406c80d0ee127de18283070b2927d6002865893e70d942fb86070cc60c663be831893e307540f949ef8f5217ac3b049ed8762114424644578c061a3c22b49eb8bf218f24ddc59b09fe26ea4f4c743127b1f3c2fec5430b8911061e7844d08be110a060c44101810b362d2815d0599055e0aa81570ba9061649e8184818303042fe49e787420e7c2e849e58b4a119416649e389560fac2bf49ad8aee15c41d889ac93c3169416589df8ab2174a4eec9cf09920c4c33c435786ae135a42fc85f09b91a3638e868c93b716bc2e249d98a9e13d24ebc5310cf51a360068017002a1a324eac6750675274e11e814e93a315542e849cf8a56273625484c49397154c2958570859b0b342ea492d863a24b24e4c4c503de12940e884f4851f023c042828e938f16bc4e2c53b0b891d76006875c93371d8c4cd4983801a260a4e1c5310aed27062d2884a937f16944ab49bd89e613e4134856493770cf4259888f09e609a42b281e90a3606cc26b49b981a203943f1490f84ee14cc48749b7861e131a4dac6071367113422883649363153c2b849af876a0eb44d049ad8aa619e24d5c4b30aee15d4294854f09aa13cc18489a986660d324d3c6050cde0ce24d2c1d9094e13aa4c2c00d1309268e0b481710895268622f84651009267e02481f491d723ac20d4991807a07c24bfc797132225fa4c7c00d131d2676021827b03e9266e00b8015001a1aba363c5c30b62171c2a3853f0ec6264400b86c69333075414c49878e9a261a4cbc5331169261e4c88986931726444c54995876220124c9c45b0666104a325c0050c9608624c8c5c30b8e16bc2d885470019263e00a80170d11205e0608127102e03ea4c6c5290aed262e2e185c70b5e16c42a38989802e005435849878b86171c2d785b10a8e261600b80150e8d260e00b80150d492606024889092ff170c2e385af0b62151c3aec0170eb925ee0ea897a92fb11042fe497b83a623924bcc2770aed25de1ce8623067525d626d84d707220cb24b9c1670186041a4b8c58b07e908060e8829d01d2046c100811c92df0a1414f82f48a930cac0168549049525b61118633002d224e2de844a90eb104c20a859b068120be149829106e51fae462824707260fe23b9c5bd0ee60aca3c1c5b905611dee02a80b885030a04144877a8f0312a42bf477f8b0e20ba30ec45f08c20d94301861d0c0e1df6255857e8ef7209404a8129055d1de614882b68eef162c1fb47758246046421081068b07164c1fc44f789ee160c27d4773826e0dca3aec0150d691cc62c982910dbf0c041fc46cb843e088c33080948d8f005435740198d960062359c6d10dbd1ac635986b08d5f1af435746b58d8e1dda356c6c90d591aae36786aa8d4b1ad4352469d8d9a1a7234cc6d30d311a3635b868c8d131ae434446878d821a1a38cc5b112d91bf61d2887486f31b141bc4303806e0c0a35fc0350fd50d0e1d28342867f0e9419f4341874a0d02330c6c50cc10cee1ce833a86730e7419c4337873a0cda1bcc6bf06f1005e00b8378801b00341bc4015802a0de200cc77b00311b7e3c080188d631b7c00c46af8eba0062356c77900311aae3bf80188d4b1bf400c469d8efa006234cc78300311a3638c80188d131cc400c46878ee60062330c77500310dce1b9801886070c0c00c4305860a00621b4c36900310c061808018860f0c1c00c46078cc2181a32dc6610cb5193e330864e8c871984321463b8cc218ea317c6610c5d185e33086168c23198430840818d320202002c699000919a634c86688ce71a6433946018d4a1802258c6ab09610f5e35583d68c7f1aac31f462b8d5618aa337c6ab0cdd19e635786788bf31abc2fc46858d5e1a32332c6af0cc9194e35786528c331ab430c45ab8d6216aa258c69d09610f5e34283d68c431a241eb461d8d0e0f5a040c6210101186630c80808c0b187404040058c0a0012300c6010009181e303800490e700344494827875221ca198c827066121c62cd887089b3140426c496d87b6112a44ac53f112921d618188748ab70e842ad446f873e11ba236c39f08d90eee1cd83ba865b0c041964065806201921e2c3a307890f261d183c8878f)) (q (ReplayFast.packedGroup 6 0x215e11f8b39029e004446d876e8ef316cc2e142678386092429e8b34847f088c008800b10a20a4403b806f002e209442b84bd0ef216ec0b482e304ce09ac11f85269673004400588510b66171459bc5470a7e005a59ac545002d23b602388ec815705240a680ab00f12cce2a185b10b89214609885bd105e2142598c27b04e62682597c5a308be17442b3848c8f070b643c14b2d85aa0aba595c3cd08c21012594c5d504b61742593c043022508ae16a822b05611de62dd8778964b087c1204b238b7a04c415946338a3e18ca035c19b00d6053a590c461080a2acc19c804d0c2219d2484c291097606fc48449d983a2276258fc13111252c762c784d496370a7c02e81189633010c55645498652152258bc04511d904de0078136948b12f45224b158b7216d42db8984962700d401b84f695430e941d484f68c3b0e7c30e49df93ce277a4aaca1312a915260158548935f0e7c4d74a9d87422a724cac39b1329292e1cf8aa093430e7c4d0438d83920e324b6c39f14951c063808804910b0a444b64873910a21ca569c50115a52a5e1398a96957313fc55c473185261cc209bc5bd026d0d6e282835a948b0a4452244418b461102496c4b31259263e39a898e930b1d344c244f1806a13c2568c5bb15a11bf601b86fc868700dc1a14341806e0d02588c14f029201cc0968698960f1eac0068b06940b0f3c1e886070cea0d9419b8a04936f129c4db4b0f844e0ada586c53f0b812c2e1d9834c96130c442634b078f56005c00a869895c70e2c1e247738a7e171a09bc1370526004c00483770ee62b8c15b4b05866a29fe53f8408871b1414192835b071a137a56dc28b15b5292e230845f1495221628288849607140c27a4a5d8a022972580c30906990cfe01b833e95ff11845474afd8b26104202ac28b00aa084a57dc2f705f20a0c55d4af98976079427a4af7876a124a57ac30d06221f8a579c86d083514660748910842f154410b851895e314cc43d4aef838a084a1adc05b064a0d6a576c2b90e812bae0e48212871b0e341e34ae98a9e13da573c33d06b92b9616489be95c7098c1174ae193fe186c23285d495bf0ea41d385dc95bb29c42034adb80c2084a1aac4f506aa13f256cc42d07f513c6278834095af002400981ce95ab038c06a86e695a712cc0e481c1060613e24c1c703130513ee2cd8503067a13ea568c5b30b7a0b2a133c26304ce06f2567c54310b922ee1ca88ba849b0b0406880e50caa195c2ff8649139e074c25581b103de093410d4acd889e117c2474acb87661232514c4a914512b26294830910660fe255ec597157920b614f828510592afe29485c68cc7198c06a86da8cc71d6433187490e8a2afc2f78753158f0ecc562c143028a1252560c44f08be1232331c1450eb2198c55f474b870a2b0a331cac10ea61d64071874f085a0d143a2874b0bd61d6c4e781430fb6033c0a080df0cc615e42be84ab0c3a17fc221867a8cc7131c184831707ee198c1e585f70b4615fa561c5f50cc60c5a560c745158217bc3ac4ac18eb22afe15f8986957b158416d85de9577066c55d40fd81fa046255dc18b01292ae6259888f1482259a55bc09d013e15da55ac19712452ace04f809b092528ae51584049563021c0324aaf82f2044a556c18102251f860ea87e0955705bc0814aa9853a13ac553c0e90666105a552c0cd01b617e2513ca2702252a8e05e85f89543118c22e8804953f0c241fc4a9d8ab2154c4024a9b8766218254cc30b06992a5e2ab8574952b0cd41a848cf8aaa233a468c55511a12a4e18484c2952317142c484d6951f0ecc2494a8d92ae15e427346138c32184c0334a858b422a12545c3cd0809275e29589d695130f641f94a878aaa255c2eb85a113412a162d1880495070c341a64a8181d2104a53fc57d09cd009e1fb8027023d29f62d185d094f70c8c1fb49958772265253cc333081526e62268451137129de19a84e694eb14cc2b84a738b62170a4c3c9870e5929c62bd8a4294df066c536c28b05fd29ae2b484c494d327d41604a6784ee267a532c5af0a95298e3ee88e494c3070c0e5837494bf1d3429d85411309297625984f894b703a422d887494b30fe426985c494af10b41fb4a558cda0cda527c261149d294e52886b3129f0a444a74a51852604b41594a4f836e08ba526c5670699292e19b866f0cf5188e27484e703ae188c19b4a498b260fd2523c0c5020d27362c3859109e613f428181b903d114be29789cc948b08b40de4a4388c21742520c26903d128fe261857d07dd28f628a857e94770b244e04a398592223251bc2c7058a181251ac079029d28ce0a9815d091d28c612c825303dd28be2ad8574945b12a42614a2b8afa13aa514c67b095617fa513c29703e5277e33c89ff13be2012512c073029d288e164895694430b241554a1f84da15c250ec17901de044a4f8c27313e1286e2a985d2943301241a84a17821a07c250ac2c90531284e1cd83a10add284625584c4941f12cc27f84d681c3038438f8a0d81ba1b5a505c2c90ba5216e2cd885a940b154427349dd83a607ba4bdc29912f60a6a01ec03d03e9038607089d38de203743da498b81de2306163829a8f2b273c4ee85310cf10b2e3d38017001a005435940e181c21d3c37382cb0b8e1d9415c873705761c144e98a048ebb232c2e142cb8e9e) (q (ReplayFast.packedGroup 6 0x33608b87350f561e9c3a6836715a206e438e83a5075203343d18267154213f4281858f071a17bc2e1438d8f321b943ce843308c225941fa8796819b06e408b874d0e6a1eac46a86e50aaa0a740ee80cd0f320e343ce846115b90e363d383a3074e2d0c06a8702819b1b943d3871d03760e941b7809101120e9c1fe8b470826106c59083e107b20d1421181390f2e256c066866100360e34303879f0cea0cdc46748d58dca1e9c38e81bb074a0dbc0488089074e03cc0758799168e104c20d826716420f843d18345084604e42aa895b0cc2006c1c6879f119e25a419b81dd03ff181c33a411783721e9c1d283a70752093408b86e511ba0a6c3cc80e90836099c2c587a30bce26fc3d541178f4e09340dc829b01d21c7414f87a7049a0e941d481ff022e0be417a85eb040e1eac27b89bf0f45045e38e80630f0a00e407483a5074e05d40d281170f3a104c1d98a8f11aa1e62535c19712dd07fe38e829f0232065c15d8702837307440dc8b4d0e9906e60dc871d06e207fc527896f032e1c0c35f81d1053229ac5a28b3f81c61e5a0ffc36715a21c7414f83a506de024c04883a9055e0ac42c88291052607ac09c84f3032e07fa535c7990f4e0ea41d38b3f0f560b3c168871d03760e641b886bf149e29ac119896f105a1e7c0ba81970f3a1c0c2308acd09260ee44ca864d139506e60e886e5169a1d340dc895f0f3106e638e83a5074e0ea40dc8b470ff22c8420d85030b1e259a5a6c7a7049a0a625a3c3a501220e9c1b38ad10566164c149810308352c863d383a506de02441d183a70ff2104c20d83e107b204e45a18434837307441d2809301220e9c1d481eb0d7e004c0dc81030836162c2f382b1168e1eaa58ac0cb01b2181a535c71d074a0ea4259850109e52736161877e8e3b06ec38e4913866a1012475c073029922ce18484c88e6b0dc41b78367130a0e9c1d48b1505b2179a362c7e10539099e1d283a7075223aa126c3a707520b0c1648afb0f5506ee3d3837106de0d9c48989850b6606ec12685fd0e6909363d381bb0ec62d642f7879d06e20dbc1b38913130a16cc13b81ef03a207643d18aa109fe1e141d988f50aed06ee3d3876316b217bc3ce83a9074e0dc41b783671226261459f87ab074a1e7c45987a303761cd413b853303de07d45a684c50aee074400e84a50afa0ecc27e859b16421e620ddc7a706e20dbc1b38913130a16cc12686e501aa03640dd8982849b1e7c119824d0f2e1d8c3d383a9074e0dc41b783671226261459f87ab11661e8c5ac85ef0f3a099c3628b4505861e6442584610af229ac2eb48b383b225aa362c09303da1e9c1b8836f06ce244c4c285b3129e07a43cf8233049a1e5c3b183a9074e2cfc3d58b590bde1e741d28aa10a16273415982b116ba2d14216879908c21b144c186cb828a050c24746c58d8a0244044819714a2046c02c86ca849b244c071824c84cf042413387630f4e0ea41d3837106de0d9c4898985167e1eac3cf8b590bde1e742d981ed074a024c0f781f51112074401c801d0f462a842858345139a22cc17482f105662d7408d8427085a1e643cb83cd16412d761b78913012225cc0618b4502721e5c09f824c916722cc16182ed0fd522ce1b7809106e20d9c17a82b3032e260c09c80e30186202e405879684cf1d8c3d383a9074e0dc41b783671226261459f87ab16b216cc0f683a5012609b417582f305de07bc0fa888903a200e43d18aa10a1627341598b4d0dca22cc1338118969b07d400e81ef07322d34065804305a21f825adc9dd0aee07d42fa83b30772182c0264b598f4e0dc41b7836712261de44c24b418fb62b0a56fc3a3074e069424f49138ec61e9c1b7837107460e9c1b389130f560b242d28b410baa1e64230879d16860aec4c149138ec61e9c0f685eb0b5a2b7c4894b57819617fa0ddc13f04661e9c2e285fd0a521e7c50880cb14d106de1d283a9037606dc27e4b558af627425a9c5b30b892d4625581b0969f06dc0f44b4d968223743cc4b4b809a183c3024b49885a20025a3ca150e99100620084ea96132c243124b45874a0e9c2cd84210fe12d061d283a70752223414c829b0f46074407488ea894306942504b3d817a0a7256fc59715bd23ae2cd88ea946b163c20d47838ec61e8c3c18a3516791e0e3b18223037e0a143c182430a861e7a59ec73507520e9c59f87ab07462d0c5a085b311ea2cf25a1c5ef033e127a5a0c73515e21e7a59fc2d915f717ac2f1495b8ec62bec3cf8a350b66256c3d585c50b8614a42a185ef0e6a2cf63ce81c10aaa0e6414885710ade09b413c827107620ecc54387850586141415881b7041528d62d9800b0ef20ba4178894f01120d9c51a4afb8f062bc439a495b8bd62b7a3c1c4a70ec60e642d982910466088c0df894f050a1e0c16182430f5614a42aa829b0fba175c2b8856f02ba256a537ca6f104a2bea59dc7b1167303743764b35939e0d92486c199029d24262dd85b90ac9221648685d484bf097c2b2485181a217e23f5c7e50231099e2138972847f22143f5801100162144111823f04ce0a8c0d5813f0502091c59b82470a5208cc3da87cd09920c5416080d113e9221659c876e847f0044005885100ee08fc442485783ca24223f5c22310ae253c008800b10a2221459c87ea91b7091c29484c48fd7162c3f582810edd) (ReplayFast.packedGroup 6 0xcc4016835c8fcb1f9449a4afd8b0e2bf24f6c76913da10842168b090ec21bec3b3875f134e1184537829b1096175c56580f90532096422a8a8496131da43b789ed0e2e10b43af84210ece04241f2813f16e21dac5848b7385922d8a584c29b10960a6407b857903a62c225b8ca6316df271c5b6c58b0b622dae3cb83f896d300ac19749ed93da1da24dac4ab095226d24f6c71713da269e1648745134e1dba4aec29301fe25724f6c7610eca22345b48345084e1d9c595833913da19b25b4c76f16cf1d843b2875f13721dac5b2872f040f150c1034b6585722d8e4d3874483ff07fc19c416582ca0b8a5b0c313116e2d7e1c484c8948304c40a441b389f213cc0d98a4095f7028457d49ed88c2212c2d085a313da19e25aec9af06992d6618784c9128e131c1c4844d0af212a425582990cf6174c12c863f03c12d5614c829b01ee1f825a6c57f0b9613a2579c3e115e603224aec3e112b92d1e274857913a12d165aa84069687018c190850506b92cfe018811e966f25c45314b2182b6101a555cab303e509d613a8aaa963f25c42e24afb814a124a57bc45f13f52ba656883a495cf0f5405e840895bf2bc43a146df860a1b7a56ec05d032a046255dc5550bad2aae55981f490fb00c443e4aa1817a1892537c17f15ed269e2f987788ce719cc320439d873a269a531c5f30b8526e618789b894b316c42d7800d00eb01d40a749b9898e251c25484ab1371251e1878946946b16cc2e0499387b62c7a4aec12d0191235e006801711ad256e19583f6926f16d449b494b915a0cb2490c32b0396137247cc1a1031e025241ac1c7106923be210884e91af005435848d5823a048c080805d01291a760068015002e1a72450c55b000a1a9a445c2c30a9e116c2f1487d80be0252420c50110e520fe0e8833315d11bf627e86fd09e920ee2a3822e905b003c00380110d5d20963a282bb0df520860748992901714ec26e47ab87b222823d3c33b069901c6038814e8f470aec387479f801a005400b86ac8f3b0054006801700311e6600681cc8f2f0cac19383790f0b005400b83008d57005400b800d0d551e0e19183fa8d0f005c3434763806600dc20b474d82be2a3a39ac29300311c7655584108e07125421c846e8dcb22a44b887b6849b0f641264089811229ba330c0891041196e0448b36847f022411f44a181122aea006c089001900560448014888f022446b428181120a0200bc089002d10fe04489208753022441f43a7811223e21d2c08910750e8e0448840873302244124095811202521c6c05b063e2b9a1bfc53f160d0dc618483fa86df2b4c44543678966271c4de40b7816202dc108435984ca1592133c4470b29093620f87d6840f17cc2e341bb86420fea0dcc7bb0a861ce208bc48f06fe124a044c0890ec5033619a8b0a8187027c2ba40898f4e02243d580938b5a02462f585c28113030c04980910b920b9406180cd0f320b0c3d383a507460e9c1b38ad105360a6407481d104ce104c3d1855512ae077c0ee85d70af210fc2d0815d022e06e404481bb0dca035406e87030f2e2d0c1ec841f0cfe2964016832e837702f43cc83a7074a03a42098109084203ec3cb862901ca17e2044c0e904ce1e8c2aa83a7074a104c38e83670412082c1ac85070112109421080570f3a0cb44ca88610a5213744ae8a3481131e1401c839901121b9403280eb0036298c30383b706ca15bc1c2835283731e9c1748778822f1e9c13682eb02071fd42b840cd81860334161810311ba1b92081c7a70bde2b7a066c0c305861e9c38e879d109621f42cf85790f460a640e88aa10a021e7c47a84c481871e9c38e80cd0b0a040c3d580c30dca045c2f781b90f321674079829d03a22a84281838c8373030c37280cd02061eac2cd87a30f4e045c2f7879d0b0216142e2852910c20ecc3c288ef01ba1e5a0dbc65b0581045e2c085c30f4d030e08180c30f55040e3d383a707522bea061c0cd0f4e0e8c1d380c30e9a09345a685a510ce26fc0e885d501d21e8c133879908c21e745a185ef09421c0c2158b3e81871c7414f85810b0e1e9c0dd836f012602441b882b10566030c527822f002604e40cb878305ea2a842cd8207020e0462061c71d053e1e9c1b7809112de20b40ba81970f3a1c0c09c80c302061e642308a8f091e1e1422980631015040e1d283a70826108421387970f0a114c45c40cd874a024c1b883a706ce0ea40dc81170e9a1cd456887ab019a040c0db82b3055e16442c9829109fa106c11787a312b61e620dbc71d053e0d9c568836f012206dc1588291052604e43308197129506de3d3871d01260dc446a879915ba2a8428181b70f0a08bc4b7882d02ea2bfc3ce4add8f4e1c740dd836f012602441b887a312b608bc00987830271256e2aa87a70e3a25bc4168175032e1e74381887d08c2290c56682d1059e124c2d0899491ab1e9c38e81bb074a0dbc049809106e20e9c20d826707c21e8c09c895b032e25bc11741038e3a0a7c3d3836715a206ec1b7809301220dc41d183a7020625cc06181391686065c3ce896f05ea09b446a82b1045e06dc3c148d5874a0e9c1d485910b2613f420887a3084e155447d878482070d9c568871d074a024c0488371074e0acc15785930522291c208822f022a25ba066c1170e9a0d9c5688091019a1fe408180c50565)))) (q (q (ReplayFast.packedGroup 6 0x1c343678197053e217c08c80e905360b0c0a482f502ce198242fc0e30e1a065c01c806300ae01743c783b306a60c240a787d110be2f342fe807890bf150459b885f0b12081426a4be1857e1cfa5efc063053e084a5eec8a901221db25edc09d0c992f665478bd782aa2c3a5eac2ff05f20a241cc4bd38b861de42e38bcd0eae151c15c873e96d30e6404a812916d12f4614f8bbe95d7015c5754bcf89422ecc10f8147048d2c9e13b803c900f1694403417b82f62c9a5e6c5b10b5e1aaa459c52911652f2e5d9814a97930c8456c41ff938e0cac441800c81db101c20280ed03fd1a0619a8680978f06040218495014a07d2515c31b15b101060ec83351456236448384ed08c612bc2568299053a096c07b8040841f018c281820e915f12cc45748c38892230a5e2c5a50afd2f0e139827b0c3d2f061f080ff082d010647688050c360eb42fc804106a12efe17f82f703420e62574c131029a2ba4039882e977b17ac3bc4bbb853a0a640ad80fa9773164c5be478586460c6c3c24b81970214145a1887f03820c0a552caa50e5d2e162c585b10b5e0fe4462800d065d29de2ab81d709d91f9e0ec829d111a056c30f862d01ba039406887e701f612bc53b4b83808e2d6613d81f28fcf0764446829d017a056c3f349ed859227b2505c5a514151036206833e955b01145564aa58a7e2d62207c40f067d1d2e07980cb01b20a740e981d90bf219b419c84090afa13143a584c6954703cc1e68409053a074c0ec8339154a19b2362c98b0d8929fe2e5857e911705ac159468181e6237453f888b081518fe2dd8b848c2b09ec13988048c27199c34043878b720ac413285de846f118420540998aa22e0a033c021057e019c13c82710132078414c829d154627fa04cc63d0c8217e404080bd05a20a6a033c2370ae215dc1c385590132019c309861505a218fc0f08298976f0e643194bb5844e0a041234bb38942087c5964b038b2e2c0a5d8c22d05612ebe2a2853d002915a62b48888975b14a45a94bab86d60ddc2a54ba9879a2e9c233867b0fc619bc07b833908112e9e1e6886b080a03dc0ff4ba5880e101407c839c974709dc0f74ba183b20a725cfc5d10bae09445424b9d8b6616c409e4b3f80662cfa424c033006221225cdc2c71733057414d4b97951e1e425cac0f30f7d26ce29e89b291bf116c205469b91be2a3a236c69b08d92e4e3c588b50f852e261ef8479171119f633e85c48ac7251c5be42658a4609942b14b7d86f200545be421b843615fa404c44910112e462918a4e843706bc14e41e384362d420dec1e303792e362dd8b8c95d305340a4807700de2ba25b5c39316d5000e00181e08d63003c00386b0971f0a6414d81df03ba23925c6c51f056d2e2e14983029713106c3fc844a970f2d3c1fc4b858b7a1e5a5c1c4ad09cd049e22f812693db16944f68866970314144114b7f8b6617f2016c02d06010c7e020831e8cb7196c2e24b7d801a005c4fb4b0f82a60a6a557c159053520d62808834940b0f34502485181ca214210bc52d042d23a628188e88dcb16b4372439f873e2c3a078c0f1155d26661678998962308fc58842178b4e085a474c42711d121062598840871b140c1c64a7b885a29ea5b4c5b30565246628089189637068458d49378b2e24da5a7c39316d109861308b4e906b12cc41a4b7196e22cdc39e4b7b8e1617f437b4683809a1a0c1dd4687802a00343434b798b5e16c44c14b778a6a1f8a540c1ad03c104ee54085bb0029032609d80c896eb13f4199840896e70c4c1f749d9942a27642e94b6b80560cb25b2c5330f852d8e13287e8930f170c2d9898696bf2a742b74b598a8e266a59bc5410b891a0e308868296571d9403f8a8d81ba1b72517cab302250f5e1eb857e938314fc1138242936b11441d88494936712d426b49478a8e171234dc6070d3523ae2d1845f0ba921c61c18b5e80ff01fc3b848598b1616f42dd8b6a907f1a84517431f808e1f82017c063063e00ba03fc07f0ed1202e2aa8a8c8fcb06fc0f2820c8c4312d4405407f8ede01fc3b38b7313822d8a03fc8ef00fd0596303862080ff1dbc3b2816516e601fa3b0c3ed1369081e51484c680ff1d843f281ed053201fc2308b2b0bae216441f84e50ebe1db42808b590ed501fe14d80e905321f94084876716ca1cbc103876101ca034403f420783a20774103876d0ebe140c43841658eca2cdc3f2894708621d9c03180e316561bec42c82c90e8a08fc0b286af038a01cc475802f112a04c418f899a928f109c103875e80ff181c30085f90c5a03ec03f807b14662b842d089b2840f1d8407280d1040e1dac1878947136b26d4263439f87420e7c2eb4b3796ca1cba42cc4610532175c41f84e510b120fe23082990bae20fc272876c964b09fc59247e58fca1da2515c3351455296e2308aca910b221414d49ed94b617523f2c7e513da2cdc3b74139856204e415b4b71931e271c39e4b678722152a5a3c555168d2c3e54e8a850ba52c261e683d101f504e60b4813887c70a4c1f14aa183a62a8241fc299165620fc2eb41658b660a4c0968a51056e087c0b2814895030a4c0968b0f0029298e0ec84ed053a0ccc540496983b225a24d3c0d101ca0fac1f7857f062628a23f2c9ed0e2e269c531876f08c21d9c22d888d0eda1f945b34a638baa1dbc2cf8a628663) (q (ReplayFast.packedGroup 6 0x1672008c5ad0b85001e01880070d7a1e84368400f85f60be414282a0800f0044003800f0e8e1af401a82bb0d4900d601880350bde1b4201ac19f0022001c00787470572053c368868900ee1dcc539837880670e3c1e240318022003c00382370d6a038c3688007001e00443578007001e004435282370d6a05f403f80190d86065c01886c9084e1b04137829f0d6e26e43668275039a2b3c3ab8acf0da61b0c4cc80330036155444380470fcd00ce56786d3011a022c0418037006a00cc2cd89430836153c2b285210a46164c5058b0d0d760d5e17482b084eb05f403f84270d8200440078007046e1ad4361801904de0a7c35b89b90d9a065c01b803504ea1ae413b81ef11f607642a789430d9d09d64a5854309be1374259850884df21240be4031846e01fc1fe8431068a05f4003800f00221a940cb86b502120064018803304de08cc13a80e501a2046414f86b7039e2b3c3698a3b0582183c32a427584de08cc11b807f07fa10c41a28007001e004435a817d0212006436182750d9a03941ab86b716c20344307865505821ac414c8621146d1ac61a286c303b2074c5d3860708ba2cd2310c1ef013a07c2307c60f123a17fa1abc0350062203a13ac011000e003c5998acf06ae1b4c2d987c484df1ae411b807f07fa10c4003800f00221a940be81970d6a042400c808d0116020c01886c3006604640a4829f173a1adc0e682b90d76290407280d106ae1b342978b610ec21884435848f04ea03e449f87e104de07ba310c6c308c2117430185ab134d0d5e59b83790c4212d429d8356846f1b44416807f02fa1084364842d0d820044003800f003208dc56386a4846f02340458083000e003c0cb8093029e1b4c0a48a3b173a1aec2e28a410ec505f600886b1000e003c3de82370d9201fc20f86c107b205f40088007001e0064368876d046e1b2403f841f0d820f640088007001e006401b8033151e116c2e2858108351db6294803700662a3c22d841b0b36166400d8a9b0da50e9e2cc8b8882fb0044358810b000e003c00880190d6205f43528175046e1b2403f808d0116020c01b803305360a7416187d1086a0f641d386d310ce1aec3b6875708351db62c385810eda1b423e8c011000e003c00c86b1030205e412b82370d9201fc20f86b50d86187c31c88fe8ce70ce433981e0846f0044358807f07fa10cc0088007001e006411b8011000e003c34c83a7874e1af23e5c181145d08de1a280f308c2237411b8407059e0b442bd829d148613942a786cf073a2c4c58c85030d6d1f1651d87468f7b037435a475790da05221d3c0930da106a64ca8181092901fe008807f0d62001c0078019074e1b243de87c5035216141fa87568f8b237436447bd8022001c00789710d6a25943688461115106a60088007001e006403f86b1074e1b240d4881b0eaf1ad44b286bd0da211842e185eb0d3106a6008800700fe1ac404181a90da21d5c0a785c50ec70e541bc853f00f11d5e0088007001e035435241a9802201fc35883a7011612041618007001e1b24079808302ea06a408987570e8e219c34c85e10bd61b423abc6c90022001c00780190da22ef43698461046e0b441678ab3168a2a3c1ce43a7806e00cc209845b011a022c04186bd0da20e9c3b185990da621b440386bb139a1d5a1d3c08b006e00cc2c2858b01220e9a3d9c309065e130c28184a7003501fe018803302360044007800700fe1ad407187bc80ff23bc3648011000e003c00c87b30da601fc230808b0106023440386bb006200cc3688b3f02360bc43bc47b3806200440038033001e046c3d987bd8d4a065c35747b385760afc35e86d10bd6261a3d0c5ef0ef11db604680110b8a0ac4591863310760de23abc59b0b32006c55d86d28e7f25c42e1470d853e2efc17c828b07311bbe2dc85df0bc21bbc48582b1055e0a4c40446ef80260a4440482b280371f4400d87c50eda17bc5e946ab8bd60b644a4885c8ac70ee413d85768037006c3e886ef0f6614a438685ad0b89006e37787b30fa2006c35587cb0992131418480210afa12ac441858307f216142c583d90ac61ef439f82b90eae1db45de87d308c2101c05e80f30c49158e2b1853f0b891c36355870d00361f2c24385290a661cfc5a985c7163e17142f9858d0b1616045e685b107f201dc18d814f029a0d040cb818b027a227457984328ddf006c3e587d10d561c341f28a6f090e172459587a101ba034407286ef032e0524092844107d61d841f78313145213144c4857e94df2f743e946ab8d56038c3d94a5b939e2012355c6ab01aa1bba3c7ca9311051aae3e887a111de1ef415f82bb17a61cfc3ab876d0bd62d4c3e9853f0a8e234c355878f085a206a469c3b31582296c2308455092629bc0bb8a9d173e15d200dc7d100361ecc46985fd0e7e2dfc38689c7166e07fc35580ab02620ae43ab4b43885a2d0a5bfc01b0f66234c2fe8be091a7162c4698bcc90bf07fc393c1310155059e4e38b330bfa1e5c466401b8eda038c386801b0eae0ae439f87d1138e2ccc3558077029e065c42f401b82ce1c9c071870d0f421f444e38b7f0b662cdc2e287790e7e1aac29485eb04ee10dc52081310fa615dc2b881ef02ea065c05583b9076215642a98a9d03a61bbc00d88e513420b445f1caaf02c1059e0b3885f81ba1bba0b3c76d01c6) (ReplayFast.packedGroup 6 0x35437546c3859e1564480829880331f1c0c386530ed210fc3918285003222943ce8b330f8616c4355c5c5040714a41d740bb942a219c0f080eb13d500660c387c70ed210fc39181c7038a06fc3e1801901760f7406a870901261f241fc8309103a131c10184ab0ea603644f085f90c7a078450a46538a7e276a21fc43f13b607b45a985c50b8e1d4c2d8879d05761c245b68077029e0534179818b114a2b5c5ce443f8a52150c29f85470f861e741d7c4c90612220a101c7c70b6617144a3853f106a1e720c3c7690d86061a0fdc3990565061e10187c70dd6061c39183af0cc2063c003875305160a7c1d181fa875f0a7c55a83af0e1107ee3e48ae503f50ebe15d882d0ea50ea62948a34830f1bac10187af0f8e061c3e483af0ea60ae439d80e30e12066445383a90f3a0524482812b087d0ea632989530751194e17d86cf04da22221d7c0e30e1206644538a410d561e720c3c7af030e194c3d742038f5e1f1c4068203075e194e15c89e10c6f169450a8a0b0592201c0e98553173611ae07280e301a2192c4be82aa875f1f1c40682030f5e1b0c0c3c0e301a203943cd81870582195432985ff03a60a6431089fe830f1e6c13b8ba303ea27740e881d90bf218340c387b908d61f844ff804d053605742ea85a10b461f8c29a83af0aed11ae13b8047013e1e2c2bb84ff16c9061e2ff86370bf2076413b879b030e011c04f8ba70aea15dc233855316ed061e3cd87e113fe061c23580f917c5080e39182030dd61b0e06e87ae84071f1c3b4880d0f5e07ec2aa8a0b0ea616cc1018769053e214c02e805707321cd417a82b1032e20a4384821f057e1cea101c55514161d4c142828b05061cec57887c30406216c36148538ed20a7c071870903320bd4102c91f0231080e2c985870aaa282c3a982910526006410181d1168e0a74276845b080603a4199841b0f71080e0e480570b220a7c43982090a0a0bcc33081190246040421841fb8ed20a7c3d782030b22161c10284b903f621cc368854f1416214a0fdc4b90b220a7c0e881e71052211403181fb00ae25d2422c915053908163b4829f040a07440f38299053a20a416180e903fa0bd2102c7c30b0e16443b4829f040a018c2598845042209d439d826d0a9e29d2102c7c30b0e16443b4829f0f1623e418788450072015c1a7833304de081446a88538ea61cd61488734908b1da4142829f0412214c0e2801901c60314422870884071da414f820303a2079c4148a1505321d4c16185b305ea0acc4b7866102521cec361c2bf0e11080e36187c30ed20a7c3d78203041e1e2c18788d50ea623e414288e891f31f0c39d8533172523a614f820900ba0e6417a819701c61c2246ac9e10572201c433873b17360a141048039069e0d4c20188af876e25da101c769053e038c3848199112e03a408c8b1b0072018c101878b05ea0c3c45a839906a61d4c2b38a0a912f219c14d8753058616cc17a82b302521982361c769053e1ebc04587470972225c45786c312ea070400c873b01c60ae43848753025a25742d982b7067e242c1a048af8e8e0a7c0e881e71052285414c8753058616cc17a82b103ee293c29d801a912f1d1c39d84b90ed20a7c03182b9057e1d4c384819910ca216c14582f512360842447c5430b8d2206079886690eb076414e888d02b622240f88251013a2d2a114c85d105a063c22341bd852208a40de45e585161792436c013044608fc09c470d87b213bc2ca406b8b0601ac41b4007800e1c3242ec00717a9216e0038b6890af001c5e84849800e2f3a420c007179520ee0038bb4906f001c5db4835800e2ba2418c00717651e160038784905f001c4f6402d800e00b2416c007177d1b7e00386de9053001c47c480f800e2352044c0070111198600386608943001c2504809800e29823fdc00713ed1f9e003882e888f001c2234731800e1cc2180c00706010c1e003830686e7001c1b947e5800e20a21bac00706e90c1600383048503001c1404369800e0da23e9c00710e910fe003843e8753001c1d443a5800e0e921d1c00707450e660038398812b001c04a47d1866e27e23e2c1e50681055e2328157091d1ef620f84108e3b09dc2b844e18e3a105a132c4e104c9006e457801a870f13841c347a19606006a107c20f00351dce49d801a8edb276400d476395f2006a3abcb7500351d1e41a801a8dfb245c00d46d38fca006a0d9c1b300351b463fd801a8d9f24dc00d46cd9232006a364c8e900351b0e420801a8d831bf400d438d871a006a35fc93500350dbe1b7801a86cf0d9c00d46bd90b6006a35dc857003513ee27d801a86ab0d5400d46b994ba006a35bcad300351ac655e801a8c1f259c00d459d937a006a2cdc8370035165e55c801a8ac324b400d455f941e006a2aec9c9003514864d5801a8a1326ec00d45079286006a26cc4d90035140e440801a8a03225c00d44ff911e006a27ec8310035079e0f3801a83cb079400d433d867a006a27cc561003513de2ae801a89eb157c00d44bb8976006a279c597003513be2cd801a8973140400d44b38a06006a1e2c4ff00350de627086be83d713840f5434389fa006a1a0c4f7003509d627a801a84df13e400d423789e6006a0bec4ef0035023625c801a811712cc00d408389c20d0a03fc4e10a0d00de2708340806b1384284403189c2))) (q (ReplayFast.packedGroup 6 0xe6c0c2461b873625ea30cc39b13fd18261cd89f28c0b0e6c3ca4603873620122fbc39b0bed15861cd86028a030e6c33c436587360d92267c39b0c1111161cd861e881f0e6c30d4081873602021e4c39b0c310e5e1cd867a84bf0e6c302425d873624a2059c39b11c9013e1cd804e80eb210c2d885af0b6609741cb80751472261203ac39704ba2dbc42180750b661e7406e8a390db501d61cd8231006a0dec421839704ba07b45b780130b66167c05981970792053c03a812500ee111422081cd04be034407288e703560d14502857e816728e405943c9832e05221cbc25d03da2dbc00988430b6216bc2d9859f072e1b8c4c2879904660b244cc8a1510ce282c40381d3059a154c23543978462158401a825d16de004c42185b30b3e16042c4825f0e9e0ae415d87370e0a1bac03b84d1029e0e5c0cd83c884bf0e6c01a85b306f607b406e80d101ca097c05986db032e103c52c814900ee0734092872d0356110413b87e30aa623ec3a4425f93ca28544338a3b03a621e212ec25d04bd0a3e25c86ea84bf08c400988430b6216bc2d98589002a005c4c2868d005a135457284b884bb097400981c716de16cc12f874f05721cda12fc231006a210c0098b6f0b66167c2c0858901ba097c26a8393051e103e05988b10db50a3e16489570dd5097e0e384b90a0a2b9439682490e9109765b7871f0b661c5450682bb0dea0ae40cb88ad0e2508c600984cf0b5a16042d885af0a820054006801706060d9c42185b315ca297a10ac9e113ca03861d9834d06a6011c4bb40358bde171a009c39b00262dbc42185ad0b5e16cc2c085890462150445d84dd09ae0c2418e85c70bde038410a82bb05721ccc1d989e513c20d341a9825d006a15540f68bdb0ae909761cd84b90e2601240238977127e2bfa10ac7490e5a0ecc10a82498766155454d82350ae9085625c8715174609dc0e8850081c3167c2c08589049609241368285088e0bcc17782eb04be085444f803501c20d0c19f8101023a103c0b9812514421d241d98500846316c42d785b30b12005400b800d130a0c0415c84dd0a86263a059c74f01c61be2009c5b10b5e16cc2c4879b13361d142a088bb05721cbc2d785b3104a092c124828f04ba08c400980b28f37210c2d885af0b66167c4cd85410f351e76572874e8f371d14511801a8f33005c3cc44458e9e28e438f4267888a099a3c5c55704e215d23c1c46f0d270e6c34a86930cde19e419b80988edb0f1404588628ed30cf43de47538be6170a3a5c42f034a128a0aac155127d1cee1cd89b88193059c064472786d61c9a2cdc42d0b35045621381148bcb06842f245f3885225c2243c42d0f0510c62438430886b121c21a4433890e10ca24dc4870be50f2624383c8878f121c1e343c3890e0f0a241c4870905120624384808033126c00c449f893e006224ec49d0031128e25180188347068c00c41a7834e00620c6c18d003106460c880188327064c00c447188e200620d2c1a50031107620e80188933126400c4425884a0062211c423003110be2178018877f0efc00c43c18782006223bc477003111ce239801888eb11d400c43bd877a00620cec19d0031125e24b8018885710ac00c45e98bd200622f6c5ed0031067e0cf80188bdf17bc00c44298852006239ac5410ac11c8e277833d04dd1c260e3801a87370e6c50985290f4a279c2cf85c487430f641fc439b8f520e841cd856f0a521e944f787fe86ff17144a3837e8dd70b243b640b3973a0254059814a86930d2440e46cf864210b440c4349910e0d244d24613903a008443a42878196267c2fc827b13fe25ea13fc28704fe02521ddc37d062e184c1dd46ab8a9e0d0a33fc505113508b611683748b370c845a18a8901050fc614f88fc85030c8441183f107f1098e045859484730a042238239025221020c3c90b0685045619e8bc080cf107c27e40198f8e061c00c80670b62171439d837706d6152c15f82b90e121d4c064c36b10bd019e00c873b030e1f1c06480670e46098c08a808d04ee166c3e1853b0cfe0f14431467f8dd6267c3c5459b8e76166c391411580ce1c8c3ce81150f86166e2cd8653861220522cdc6eb07ca19fc1a2874b0f72107c54441158dd615042b08a670f15019e08a880d00ce1e741bd859b0f860c9c2a083f90cfe141458e459b8dd60f9440a853306120084065867f098a0d1410ec4ab1585019e0f686eb0f36143432986ab0b361f0c40a85330572036436184c5019612ac10e80668b3714ec25c859a8ca716bc5788652822b0ae43bc87528193006439d87c7030e0454391810907ca0ae43a982bf0b661c2413b88ef0332171406487b902921e744b981f513ba14ec01c801d0f86211c31288150f160d245734263803222f439d41158e76045418482630f2e20543e146ab8b5e0c2440a8653938a1f0a131c1150e760afc38488ef0332053c0a489c7169e25cc03188468243017409041158e76233408a879d04c60fe221fc42d1701098e2c98769053e0afc15c85c30b8a1c243a9880d106e066444b80e915b9045639d88cd01930afc2e28709072a243200cc7690f8e061c21f87230ca60064355858d0b1616c42d9879d0a8e0fe414f82850726091c12587e9037e00b404782630fde0bd4535811501911aae32985c50a8e1e742fe86ab0f85006637580190e12) (q (ReplayFast.packedGroup 6 0xcfc0d581dd09721ae41a085870b02209c15887091215027604e809f008a15d437f854f0b9e15542598848835f097c1e485ff0ca206bc26285330581028e00081030daa03cc14d82d1059e032c06c80430dea0a744338111030a028405185770aea153c2e785550a1e101c42483d3096612e437f870b06a60c3429981b7836e0d92021c6d5053a19ec0218113014207d23dcc467080d1a1621587ee889f10bc4a641038e1e040c37a8001089e1c1421586fb034a17bc24e800708b6201c37c444f82061bd400083cd0df606942f780070df22b944338a15178a278407b81af03c203944f541038002113c342870f0f960a6c07c8a0b0df61be407287b904f6040a3e5c70f089e000416182c90df61be40d285ef05f609b4081c5b30bde040a342c0010d0a1c12227c5550002113c38586fb0d0a1c141e680e50e1e17bc3e5883b100a21c45b9483b83a612ac53f8298900b1cfc3f447cb8b4228f239fcabf11691a1637d842b0b971c3c28ac5ef0e7d113e000844f0e1d115609a82ae889f1bec2f780130bfa1de437b82b90df10ed62f786fa822f1894040c3d501ee101a000c081080a00043b7839302120b3c168846102ea065c247811709261c3c2278461077211543e18a42810310142308081076a1b2c38743b5868e0e4c2308001021204fc0a782c9080a1d643b783e50586145404b8ab30d0a1e441da85cb052e101c1e58a9f06a5172e2e485ca8d0b10b4515848712e2294c03c451588c20b4416783830c321ebc342811708b20f4c5478ba48707212c3d7848e868f0e4c2028001059e0b44230876f0f6a038c435870f052e065c0408347079a14542308a8b05861724228844d0706180c2e5cb830be21ca414f82f88a2b168451e8a4287070e0c19c8a430cda168428043838b960e0a1c9c405000211841fe86f101e6259420387b5079615ec5218393068a100621983f4870715fc1c1851506720e7633783968727118407987cb08160b3c168839d080213941c9468f850620a21a3c84b079a0fbc1a38ba4880b10140408001059e0b4416482c308c21724402883b0772124c2bb817f0a5222ec34788ad16a61b6a347c00105920b441678081080a20141dc883b0aee14a43478b530e2923362bf80f70f7922ee24d85c6915b14a45a985290df229ac3968533112e1d52453c1e506e519fe0e4867e909722ec247484983a20a5c53c834089af022c26b468f880a020400082cf05a21184402884904f60ee414b8575091a15dc43584070a1e0e241e985610d1e212a402c461100a0e745d2890714e211562a98a9d132a045c24684550f5d20162308805114d212e246849302fe1162202c46101e6102c0008081080e15ec52182cf05a21f2c1ce83d3151e0444456439387260a72200c4610afa0e0c202439388022d321c1c57909c6290a040c00108c22d1414b8b4680f7018c216812280970f74004819707ea22c41fc8149085a0e4c0978825065d000646e84610536212c2eb80f901ee15ec2d185a10532101412c84e5132a123403d83c901022e943e1860b0c820e0c1a9831f009600040f0407b88c2212c2d185d70b420a6c07c829904b215ec20284e5132a1234249807b156605fc1a983830ac21a3c1f684589177028c246407b80f61184425883b0af6168c2d08405132a0ce4246866d0a020e242bb48ad87662b2c54e838306a5229e3d78a8e90931184555883b88c22bea418c5610d2d1f4607980ef04be02cc33787d08bf70a6c14c80eb0bf504ce14981fb0266025211fc3130f9108e64148122827708fc11c836d06ee04ec34c8073107614fc3ea423984722c44418884902622c1c2a387d4914b010c5ac489b83e224c414e489780261712415c575046a15ba1c5c50510550d761af838b06b922260f781d104e900ee13d803b03e906760ce8094910f004c2e1487987320ac243ac0970f8d21ce0e883330685218e42f86a7917a09dc29983bb0aee15c40fa8a310a5e13241d983b1003e156c18b86690d4d217e13b8533077626642bb81f5098a13241d983b10772007c2bc83170cca1e6a1ddc53304ee07d42648577156e007c1a583ba90bb0cfc11b485b96c6091a429c55514c5064e0c981a701291b8e2d989c7166e1b8a345c4590bee1a2a116c2c305921d3c5918a51056208b437148478b3211d42f0406180c20832421c85d05ee069c1cc48418892120a41bc3db0fad19c63388696904b004c4e38b3700291da627783d90ed10dc61b884c88ccf0c5c333839684630cd41d98a950812102c01f83d508c617fc12f40758a9e08da009c0130b6601d441282310386184a412c075002616cc0e58613904a1d12118c075046216bc2d8899b106e2dbc3b285b30e8a004c2d68612906f01d42d987450026071c412c2b90e5d184e0e680dd0dba0aec37d80770b8e053c24d819887370e6c309428787360a1a411c39b10e920161cd88d28fff0e6c52d4041873601023f4c39b17511f8e1cd8bc28fc30e6c4eb4615873618520aac39b02a91b161cd86c488af0e6c22b476187361d823e4c39b0fc5081e1cd82068f8f0e6c5c7431f87360c7a3e1c39b15091ef61cd8a288f730e6c5aa47af873624fa3d4c39b140919361cd864c8f4b0e6c57a479b87362b823cac39b150d19ee1cd87e08cbf0e6c32f46238736188a33cc39b1359187e1cd8a36830b) (ReplayFast.packedGroup 6 0x12742518485075605c45038576871b1cbc3a185eb06ae280c39b435d88ba2e9a1abc0550e721cbc0bf800101261d0a02ac055083e1cdc213818781ba1b6202ac0550e81001e42b868f000d015602a85c30b1616042cf85b311961cb4164888480ab1cbc02a87430bd61d0202ac055030d02760f78b3d121609ec0f1405580aa1cb457280550e5a169420b84ef0dd6219c2c7886e80ab105c2e4888b0be216cc35f84ef067a18c404e836700a9027619e84ef07c204dc27e88d5082101564458055013a0cf4277872f0d1213841c6805b0b1e164c1af83310e46183c1e38b9106ae2b6a02ac09d067a13bc39786c9022a018c14f8689005a0d741af8055078d1afe1ac85550b92222c2f885b303da0b44167841991ea23f220bc88b07fa0d140c381ed0a0a12cc39e8555094e1f741ac88cf05a20cdc47e866f0a5614c43f0896d0b4627421acc55510160a6c41085d6830f1c4c1ac888d030e201c433845b01d21afa0c3c5c9067a13bc445872f0e5a061c16b829b01d2105c35f43598e26172444585f105860b2439685b3030e0d64159834f10a50d662c3859317422a9c20c4187911617c42d984ef067a0d642c8859305222bf427e834f01d20a7415781d1030d0d6615882b3069e2104291835891171cbc2f7874090df03a427e486980b213f2420c4ef08222bf42c7858b06860984158483783ce0fc20e6c17905a207323f8c72f0fa317bc4434757885e069409147538b5e00c2340c1d912d2269419b866d0bf6096c14e86210fa118c640d8630890311240b5c16b0901191621483fa8657160c19587308c6313bc3f8417f8bde1d4a0bbc57702fe05dc32645e98bf2241228bc3d909cb13bc4424471885220da1e9c51714790e8e43d8a110ab6214435043a194962e92143c54f143d078e14e829902b6103c32281e30bf107360778aaf08ca0582093c58b0be6004c5c3407185862372029c0530db2036402485eb0e8607c40e9828680bf037439b4053832e246c39b87410bde17ac39d87430e7a0ecc1a3801316e2171421b8529153615dc2b7827b0aa629043968867042a1694166830b13bd009648d819705860bfc14d80e9023a0a640e880250fd6042409f81270e5a1d041cc85ef148201c402f80530862263c4ae8a450d1100960cb82c305fe1fac09f891b004a0b0c084873701ca0344093872d073201741608659039a06ac00241278e6e034407283a10e8218a42f785eb0c620a6c2fc82990e8606b42d28807059a049c15543a18e8217bc2f5829b0e860d1c16680fa869f05ac420405f81d2065c02f874300021ce4213811c80bf03a40cb83a300be0462092c56f04a61932018c91b0062049439685b3130e17142a58391074217a44748743069e1ce21d0c391123614a41a283b30ade153c1d083d911890e8636c873908660e4c46e88f307e61d0c161858f0b260f4c44585e6869f0e4c48a412592361b64018873d07ca0d144c581250e720f6448f87430b4a28544338a0b100e20bc075841d008a0c4418685530c39011612c886f135e0d4c1a6804509ca25da092c0f310ce24a2018c91b0db200c41a7872d07421d0c16488dd02490e8648f8740869f00c41d0834e880f12dc1488594869f0d3c018891b0db20fe42c783cb0b0a1d0c2dc82a30e7203cc1a2833f0e86237414e8409080e074419a845b02be1d5c35c891d0a9e1c4c12e88fa869f00c448d86d9069e23a439c80f310b2160c1fc83cb08120cd42c283cb0b1e1ce407985c911ba0a7416181d105620d643ab434f80620004092c3a10e7100fe045854d09b900c63cb8741007e16042c386810e86246c36c8345024a1cb42e28529099a209c1a783db068a00c454d841d08e21c643fc87d2869f13bc39c833f01e625441a0412592361b6416485a511ba1ce44ab84ee807f1a043a183db06560c2448d86d9007e1d0400985950996171201fc58d0fce1cb416488dd0e72169414d8a150ba61754074825908b6112c20d812506662884434834f035a00fc05946819036245c49884f3121a1a02498c91b0db2206c20e87390b6e11cc48ec8dd05861cbc2f685e0922f16dc184891b068a10cc2cc89171711246e3a0891b0e7a23bc39c8887122a000448e874280eb14a426684cb00ea15ba496c4f3046d246e48d89298e86247e2d685c3123b17ac397491b897e23bc39c8405122a10ac2e185c70b1616bc5b383f29233116c489491786662c2a48ac5ef0e5d24362f6872e8d03107421587390d021b62485c01d03e123f62b888fd0add241630c861a882f105c1ef84828fe30f6420f87f092030e141c0835291ff10a420e850b10b923f6052864c91f317bc2e148e9883a2a2204fc3f5013e0fea473c4b301390e2e25b838a8fe30cf427e88d50fe12396065867a91ab05bc24148d395f61932456c41d109d21ae0468526907717a42e1480580ae2bba3e5c30b0c0519f63e0896b0f7519463c6896b0f250f4e2ca85e707b61202083cadf0f9d02c61fd8ae3010a02c408d87ef11de041a1e4c08d0a361c3436042818a0a0a020d1c38507020d320c8c1a3032202520d7c3dd0609028e33e8b7c813f0f741918304813b12ec0f2872280b303a414e404f80b2046a021c1030daa03cc051811305360b4416780cb01b2010c37a829d03a20b0c43386f907fa172404e804f04be06bc1a285ff0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x21c011802500621d7c035805f0026271c59b81870f2e032415c874880d717bc171405f8f1a024c3c9853309920c241fc83d900021e22018c0890062170c4438a650b8d00c6043803102fe17cc2e2805f0ed614a4214837080bf17cc0bf847100bd00c604480870062126c03585c9010e022450485c50a5204fc012876b0a96147428d8af10d4e13cc38b84b30f4223c411b81d10ece13242628333167a00842be84ab0fbe189210ec27910ed045e2c585af0b621e141fc40a983820e2a018c087011200c4035c321030d00c601280870126022408b88f10f7600c42998af109660ae426480a9061216cc2e283f90b06152c2c283dd104e01ac3b187fa822f024c01283fd00021f3c29982b9015216cc2e284c90a960c2428f8ad90b060ac403880a4806300c400087bb10be1c82052c6f301470e4c3744089810e008c51580a30dba0224052831b0c8902961bd849b0b5a171459b85290ed6132406580d9043a1312051ca2b0f5605fc18d80250146024c1fc858b166e2bc43e783930f75028e044809306360db41b583fb07f2160c2c785850b160f7405185c503160bb41ca814d027a209c1588a4f06a9022646485c2810f1d940118025010e221c3d88533014a045c0f6822d0d860ae426484c50e9e00842558089053e1b9c06585f9158618f41be81e10aee0a6413c8618845b221c3d880250a661edc46584f30d62128415c874f05b2177c14382fa822f009444387b10e3e1a9c3d8885f004902964438af10f61021e3b280870f622bc42f587b70f0e029442f871e814b12cc2f587b70bde14cc26484c5061212942558021080a1b0c3d6860f0e461b242a781d10dce15bc2b8829d014a02ca043c7650f0e021c08b85050bd61edc2f783470f5a13bc19e8366822f17ac3db855500262cdc2f78787068e1e7408b81df0456202c27382c3094a294433f86b5052208b2115c555066e19d4337822b10c215c405283b1099e0b443ca422b8a5a14d44b68a7d072d045e2aa8b47053213a4276845f08ca0b3c256899512da14d42b740878eca1c7c2f587b70bde0d1c3d688bd0a11008e01280230eca045c04341e984ee207a043c0870e3d04661a282770a662bc428581f5099215742a7834b0ae5021e04385ef04ee0ecc15c8577175a1d3a08bc765027e021c2f585ef0f6e10141d987ad01561ec408b82491056128425c808b09de153c0f38274822f04fc05587b105721d3c52086e281570ecc29989cf0992131444c86c30aee0c3418884ab04f21e6c4d085f90baa2a3c0658154810f0ae43bc874e80631cac35387ce8047045c0498031068a008c2e2858b0b0216cc00985b112e20fe41848b4f029a22c41a7889d074d008e1a280930232008c4e381ff030e1e5c393808711de014c054c75100021d6a043c3450232008c0ff80ab138e061c3cb812f0dbe04ac39384d3099a00940f4814f00f2021c05680a90a52024c17282f5054208340f283b3057221843ad41e9938e0d141718119030e1e5c40d843303fe0f6c26984cd01260d3c0cd82f105e60194109822b03d20ccc1d982b90db6286438a422b8a520f2427741e98ff2106a0c3c1ff138e220c1fc8825002e0c1208cc391072a23141fd88b106ad008e1a282e31756024c2a5822b07f20fec2c283d907ba103421988b1032e0524011837500f20214054813d030e0ba43ba4023832e052428e851b175614a4005806b004604f444e8119011e0a7c0f48343004a0f261d989790e2a2b94395422b868a0b8c2df809306122d3c197814f029a22c4004818b09420d3c09e822b0b0e164c52487f9074f0ecc21989a908350b8e44385c7170a170a138c5b300261d5208bc031004a045c184827107ea0b8c2e285c30a52126c1d9834d0ade0ccc2a784c90ed6271c3cb84cd099624b419a876708420e9a171ca090b5a0e4445d42718612162c1ed85c500be14a4264876a822f0d1409f888307f20fec2c583d90b8a1d9c29483b3086604242bb827904e2017c3b584c9098a273c18683110956292c08b405f966e271c4cd40558b4a1baa018c025006201542e2883b00be271c3b583bb0e2e14a415c887b09921d1418483f90b0616143198b8d079205a40f382e280bf01542e185c500be01542e180251336206c24b899307570ae43a24171876e15da02fc391072a0fec24c814e80ab16cc309405385720092018c5ef11f2162c2d785b1118e005c00a800d0dbd009639780550e661d04012805f0e6e1d4c47c402580aa1ccc012874102e21cbc02f8737012600c43a185af039a17142e183ab076614a402982cf0ade15dc2e788d280bf0374012c0250e8205c402a87330e5e1b640cb841700be09b417a829f00a61c4a175cbd70f5d017e3a0872f0db2105c2f780550e660ecc2bb8529112e1cbc3a0841700aa1ccc48d87370bde1cec39e402582e21cbc02f86d9082e0ba41758024882f01543a0891b0e6e1ccc443873f0e79017e161805f11ba1ce406e88ad0e6d017e161805f07571d0402a87330e5e024c01887430b5e271c00085c50e720ecc294851b0a3a07342b7857715360a6412c84ef03a209d41a1850b066607b41c6cb170c990d5e1ec8432830f16ec1488bb082e31bdc3a080550e661cbc15d872d0b662b1c47c40558e82015439c83570e6e0e3400087f10e5e17bc2e485c70a522eac0c3842f034a) (q (ReplayFast.packedGroup 6 0x76444682c7053a285445185510706139c3018493066e2e0c3c14355858e0ad4274849480830044087813f057607c438787b507221e44020835507d310843df439183b2065c216889a86ab1efc3da859903b20a7407483d906aa2aa425387cc83e304fc15d80110ede16b40ec88a3111a0b1c0878109056a0b0c14e82310a9e07c422d85e70b321d9c020840307fe1d7c4d2876b066e2f244da8764870715444ca41f19146076450a888d058e0044087810905760ad43b786fb027e16b41c181d9053a03a4118839100621d940f882330b8a10b41e5c81b15490e46249844d07d20f4c4ca41f18eca00dc3af80410ece1084265413f83b2285445581d9142a1f544468855021e042400882c7053a228c118813f056a2e8c2a8802503e222a44da84e7054e15fc253893c866f15440ec888d058e0a744518391120e0cda1c8c55109c6100c2bf84930b5226520f8cba3004a065c09f81090f6e012c512869903560e42087c01103b2285408786f3053a03cc44682c7114608c445284450d2e0f2c0f8849887970764274410f821e1b7404986f0856b1ebc04d80a103e5043e0ec8011111a0b0c14e8a150462153c15a85e308b6152c3ae810e856b076414e80f301d2223416182310a9e0ad422d855d0b32179c2c5841b066613ac25788a5079515763b385eb0f7d0ad600881d9053a1574118410f8ede07640ba810f03e609b40f682b48abb07642a581f1821e07c22a5c1d9092613a62b581ee89a70ecc0c34011911a0b0c0ec829d142a08c42a7801109a60b0c36e88550ede03cc27485ad108e1d9a269c54b09d2178c23a8093172a1bc2008c1d9111a2854118854f09a621543b784e90021134e15c8025058606942a584e90bc611dc269454b8faa147e2f7875c89d320342f6876e89cf0f3c584862f06c9134e22382fa899b20343ea41b98f7e1eec3b381b9002617bc2e040c384f6030a265c76510721dc2256c7b111de1eea24cc703092508c63f984af111a076414e815b046204240f787e30c5a126405e8bba8933056c07b825104f6097c48585fe862314a42a18310881b25a43e689690ed610342e48969111a076414e815b046217ac0f782c304da097417d819705761c2a206c969111a1fcc256857903b20a740ad823102121f3c20285d1059e1eec22d8a630842109c3d8878d01c623ec5c18b310f5e26d21aac42107b216643fe87d7006d08c61aa81d9114a07bc139899104610f2e086810b1216289c12880b286ab0d54378439192162cf4312435592d21bb40ec801317460e9a19bc61503dd0c4638e8024848f160412342bd894e155446787dd031a0cdc11586750cde193c3f0856f0ae20ee413e40a5876610341d988ed04f60e442bb400380a6172405284050b4a0b2415e83e507b20d5437083b312ae201c4f085d311d6116c2a983cb05360a64074841b06660d3418683110a02187431e8002879727944f083b3042a0c344d08955072223b21aac0530b9202941ec82c90b4a107c44242bd857a014c16485a50ba6154c4f289e1100e1b9c2e480a5053603a41aa83cb086b1df42354355900e116c16485a512ae221435e8434857b014c15e86e7059214cc1aa831309910af611983e500620af436a424780261bb412380250b661b6c2d686f3059218d41bd805306ab14cc4f089e511d60e7c13c8678848f16cc36d85ad0de60b2431a85af0b3e162c2c480530a8e126436b8285014a132c36a8077048e216c44f888515ca0d541a186e1086a0ccc1fc83b31601132e2d982bb0db5126626584990dc1132e02985ad014a16b437985b30db6167c2c484bb859228e419e84a1942a174c0e886aa8933004c2d686f30b661b6c2cf8589093228e43754499868a07b4285448587661e9a230c27714e91156306804d13e2103a20bc3b3088a26843018639151e2b040c1440d92ee133c541836480a7014c2f786dc87a303944e78b6110f6131425587e8877f0efc25140538b8e170c3bc86350db6151c02943c988521f5a1d3c5fd00490e563f3859487270b140ed8298863708cc1f2803105720afc37c8707080a2ef438842538aee094c2b741c78a0a071c5ef41d78aaa0ecc1dc83b1031a0e4c5a385d70ba2075c2bc857b0b421f0c2738501063629521c9c55507660ee41d8846108ca188c25689a112da29da16bc2d708a90e4619d89770cda011c48085008717119447684ce86e3107c31841c3838600921b3c017001a0054181430789760c1a1abc1c700490d2e41e81ea868f26542b74217895a085a18dc46316410bce594884b081d08c60ec87f3053a12bc05941df866a2c5c4af80f303ba077c11842e980922564457835285c722e43c44287853e0a1c41482db05060bda022c70f008a1c2a143c2f905fe0b743304045808a08b60498710808b011402187070592201c4df8a0b08b6153c11686d50532074427d808701ba1c12043c3d9010d08b62f781a5033b109424e40458592010c2d281ed008a2b944338299100e27944f08a0b0572117c2a98817055606b44098a80808b010c38382c90b4a255c0e688670532201c50580eb03a2153c2a984fb0dfe01141878311061a18720b3c0dd0f6e059c3e7887b159220720c3c1870929063622f8a7c830f10e424940c9889a0fba044c3ef07a20f3c3e44087883a20ba035c0130bf9017e0c6819c8063) (ReplayFast.packedGroup 6 0x23e4387409181220932128c5ef0ef1093637d81ff008a1be40818705049a1c440218707083a172a126c6fb0bda0e1c1da40918df607fc02286f9049a1c442dc80910e1d093e12c8571049e094414c424d82121fe437d81ff008a1be40f6870b02061c142e48043039a0d3c38383d908361054199841f0dfe0ecc0558b17042e14a45a9870e842f1b0c3268576824310ac14f812080eb0c244d4807483ff07fc37c870f0a0e13f400986fb11f2221c2e285eb0a521504388898313ca278421b8217049a09dc33c42178aaa085c1a3424d8e1e1bec44385eb0e2207fc14786f883ff1c3c081870500261bec5de88f90b8a1c4429481ff0dea010c383824d0dfe2a6c25d41ff82061c14283870f00261bec2e2854113060f6c29484fd177a1c4438e85550272098c0ff87e68a0f271c38744fd80d61c3a272c8e90e0d0ed62f683b50b721ac408f448f928a088c148863f10f20a241214411892a123c1be845d0ccd10165a988b307f10ede1ec8066804b0a140124353876e0d4a08fc2d90b7217b40c985e1023e24921dac2d90bda15aa12ac4b300c6239c08a87e48207040c387411f88ee111a081c11f0272040a10aca330cf504e627984ef0e22010c3834103880a139406e86d5139e03440728215054604e438381030e22141c534809d8956074c14c81b104aa02721aec35d0f9104e620284e503da08542d9811f09fa0ed439d84110dfe163c2c983df07c20cf409c82610686153c29184610a86260a27ec7790429104606e86d501a2039408f873b0ec21bfc19e842709fa1044074845b053a0a6c247884b03aa0552272c70b09ca10140f6811f0e22010c38385090dfe08542d986fb0fa20ecc1d385c504ee26322cec97713021eba272c70b0b3a139437d459d823e13cc10a85078df617ac16c856a880b1bd410a811f0df618c400381bf0bde1c44202870701ca034425d870b0e76022437f83090d9112ee27785b3097607240e086a505260f8413144bb8972022c27786fd00360c2429d859d06660cf458586fe881b169c3c0438b8af216a411f84c68553278c0e982a916a1085637c86fb042a17bc44380450dea1c2c04987110b4a0e2c2c4858116f200d41b089970dfe010c25d8706871723e410ac0930e22169408f82c900861c1c277828f13320a6414d8807059a23ac505804103a203a422d854f042a1c2c05286ff0d7a163c25d421583da1c1c388811f0a12141c37f8333071608541858364851f010c38384ef0b4a1bd4022808b051d047e08f86fa856b11744fd411f823e1c3a115c5c90be1047e08f86f90456047c37c840d05720ad2115c5eb15ca1c4208fc11f0dea103411588bd056908ae08f86f50bd604fc388411f881a004c25f86350bd617bc3888555031a18f402186ff0e0e141408f8b7b152214a4361886104560ee41d8880b01320b44380411f8382072406e86a50daa03fc14f8063084e047a31ec40d002618e647a8a9a8c6b001c318c0dd0da9103631885ef0bd61c442aa840d0e1618c42f587110bde10144db82bc8c631c2c31886f5008a1be4319c5b30fea21ea318c13f045915a6118856910f503c606c80cb03a6181c33a804903ea224413d833b01e219ea317c8a50165188e34081d913210886110809486970d2c10844bd96321b12112c4bd044a149a30aca33118102264e784c9098e14c43b084ab0111184e1bb85af0aa115ee2d7857a85d30cf43b341c7861e0ba2012c1c7004908ce4028024806308cc01840238466008a01fc233007d01ae035802482cf059c01241078466041a09dc13b004917f61198aec8bef210c01245d792420092114c2290049174e436802486ff0dfc012427f84fe00922e8c2330f31173e38480248b7f1b3401244d989b200922d1c6d30049168635d80248af72c34012400f801e00922b9ca25004915ae11986ee8abb20d40124559975e00922a8c65b0049153653580248a972c940124549936600922a3c233172115163a380248a87251c012453f9382009229ec811004914e646d802489d7253c0124137846604da274c8f700491396567802489c708cc52744cb90120092257c2331401124e4b78024888f111c012444192fe00921ffc54900490fce44a802480df01bc012406d80da0092110c221004908ee11d8024847b08f40124227844e0092112c22500490f3e119854c872314fc01243838a7a0092039c0730049088e1118024850b0a140124079846601e2146c233051908be119822e848b0914012407780ee00921bcc54500490d862a380248487090c012424b849600921aac543004907160e280248397072c01242898512009219bc28b07310c66161887507310bce1ec842109c90ad64478024850f0a7c047818f101d096e4778706843f087c012420988ca26520dfc5eb050d009e14f84bf057e00940df8209004e074448182f6837f07140df881d035e2002013c5eb053e12fc10481d106f20a7433e8651048603a41ec8bdf0a52151c01387b307e50826104820b00c601fa12cc2590483096c14c415f82be2e620f8c241004903261dc85750142124205fc3cf08be168c1b085d10ab211040ab82f301922b2c425825f0cca008405f83190bfd04fe2aa8230821f17dc34f85388083168450d401184620764451888d058e00440878109027e0aec15a81f1012601041aa844d08a2))) (q (ReplayFast.packedGroup 6 0xaa0cdc19b005506560ca802a832f065c015407780ee00aa098c131005504ae095802a825304a40154147828e00aa097c12f005504b6096802a890b172424d42e58b920b92241c5c9090511fe2e48564804f179c013447d8bba009a23cc5e1004d11de2ef802688eb178c013447388ee009a22ac5ed004d112e27b8026887f11f401342df85be009a170c2e1004d0b7616e802685b70b6c013443388f2009a20bc47f004d105627c802685b30b6401344058bb6009a1ffc5d9004d0ff62f5802687c713cc01343d38b6e009a1dac5b5004d0e9e2cc80268747107c3fb43878b5a009a0c2c59d030904660f68118870315f43d4437f8386123a1b8c2d1155d0d3e2de83e2863316ec18c42618522174a027c42d009d045625a8260815f13bc08a4033815e00ca078c6cf01e1017e02f802a868f11cc01343298056157436d432581be033c3e443238bd62b94013431b87a6180a0acc159102d0c66113886a85e70df41c084c885df11d401342ed8eaa0ae414242ad87be10dc37683b3068a1694164886713c22794403882f12ae0104074845b084213bc20d87b106662d741a8830b082e043c55b402381aa0374011802a851f1dac12887cc817f113405f426387b6076a0a7c14f005505260a4802a84c30e0c2eb425b84c2149a12ac0010f7d058e2c2858f0b4a1282082c163115a0412126c7630f8a13bc19f419183221094407423f834a248a11cc30f06260c54304422d81ba00c2102c29f05060bd2101c57507661e420ffc1f50e51076e21583f4833f07142a5419980021c820b6c15f17b1059e0cc802a827725cc15b82af02da291a09cc28505fd009e3ea8027013b20343ae4027804e1bcc06e87b7019603643ea803100d61f3c09c858b013a0fe433683090bf212ac263413980d61f3c2e2820306fd027601386f301ba1f5401881670f6e162c372811707f210cc3c9830907fa1212025c1d3142e0a72013c7d500961edc454809d13d204e40cf849b00961edc013872b013a03942b489cf01c60344015876102761d6c45182a90c2a17fc0dfc6a304be156c493419f899a04e63ea809d0af602743ea804b0f6e22a429e87cf0b8e14a41b08b07086e012c3db80e501a2273c508823f099102763ea809d0f9e221c3ea804b0f6e22a415f802b013a1f3c59b80270e5609dc3b8819705721d6c084880d01ca03440f78a4103a607640ea8b0703ea17fc2fc850d0d4618342ad80c311f6013204ec0270e56012c3db85330e3a093c4e783a280971f541f28031004e1cac09c87cf0faa1d743b8880d013a00ac0258197116215cc34c80770c262c1c441881b085a2d3a04ec9cf0ad20aec0a2814301be033c04e88b90c0e1e4c33a88f106721f0448387db0f9104e63ea83e5002600c41d34121835e0fda08fc1af07e9009e01387d4820f0c9436440f1864210fc1ee8a56804f009c3b8880d01e1015e21384ef04a9009e3ea80570062009a081c2f50586258c1cc4027804e1f3c03587d480af1f5401387cf00d61f5401387cf01c600ac3b889c70faa009c3e78013166e065c14f8b070292053c520812b0cc20bd416189390fd6015c03c40278ee2040c01580270f6e041c3c9830f132e238401c811e820f040c01580270f6e039425f834500c6047c08385330992273c26283090626034425586c906ba1f0208fc197053e08142a64103804e038c3db40f1800e1d6c15c8285156a0aec015402787ca1f540138031857e00c401540278faa1dc414f84bf004e00ac02581970a9a04ec458814900f605a45a788830279009e0138ac70f25009e3ea8771050a0f941a2842d01e2009c4e7881d028a037c0a1841081e3018c142829f09660fc40f38238812717e422a4091833e00aa036c6f111ba1efa021c2bb0cc500ae387806d0df6024c08187050daa00ac37a81ff0e1615a438880430e0e22b41b886ff01e227f2036c1030e0a07fc38580910e22010c38383d90e1e01b420286f881570bbc29f409180da1be43878bbd0df501b637d87a3045a00ac37a81ff0e1615a408187050086169416482f30e0d00ae015870e808b0b0c16c839905da0a6c2f880e9024100ae37d802b0daa040c38281bf0e22010c12d402b81b21bec0ff80450df2040c382802b05860b64055871100860c64383813907b21074442859f049900ae048802b00d902ae04886fb03fe011437c81ed0e16040c38282c305b20e6438880970086073402088eb06320a6414d870701d203ac1ec80670dfe0ecc10b85310c06076c3e440918df607fc02286f90e16040c3828af10e1e2ef42d988f90e220c6c05583710dfd01b637d81ff008a1be40818705050a0abc3bf821f044e088c048858d05261a9403688f9023e0ffc388804309c901b637d81ff008a1be4157822301220a4c3528227043e164c08481030e0a0fd403684330646160a036c59302061c141fa858d0df60a1420f86ff04c6260c1e1844b08f6116c04a8a8f00da05d43bd426382061c14194858281231bec0ff80450df20acc2d9870e80571bec048858d049a1bec0ff80450df21c2c081870500562bc4387831b177a0dc438880ab0dfd00ae37d81ff008a1be414882930d4a0ab40818705050a07140f8802b0b05024637d81ff008a1be40f680910b0204e4131870f0b862d4c2f585290e2207fc385804315360af2131c6fb049b) (q (ReplayFast.packedGroup 6 0x111c3df80f305360204161838f087a05ec3ac80d30d8910f622a82a10bed0e3e04882fa82330e3c0298023055a1ca422a843d117a0f8c205846d02321e42236c1a508aa10bc3a5849d077a0d1c165443d85b2102615c8758871f0ab422a802300a606941c7840901c61ed421582fb088e11cc24e440b87c60ed4225847687ab0f4c1da82ca871f1ca415681a508aa0f5417d844708e611d42a7823107c6112c23c83d3093e0b2c1c7814e88130b6402143d581220e96279836686570f8c1b3832a820b107417783a3020a12721c2c409081610f41ea846c8647153c01342e185c2086c04a42ed8b3a046a07dc16701f5091644f8244855f0e4434642ad813a1dba029c0530de103b643d8a1101d90aae046833d07c10a3e1f183b508f909c642681ac84770b8410d8547029d086620a80268047008c3e641f18122115416c82f8828f0b0c4b18366805b2134275821f04360abc14981470b0600b40f840fb885614f2011c76b0046035414783fd0bde1bb400087bb0046038c1764023851e17bc1fe80010f7603ec10c810900462cea111c51d0a36183a10cc0fb04320ae43aa42198dda0a3c1fe85ef01f60004256821902070a7c0cb81490252198408142198e4a2e8c0e980bf01ca03442da86070a5a14d41b241ad8522088a07dc28f07fa17bc00087bb01f607340d687b107b208643aa85a505920c8c433880713c223ac02084ef0a2e03a44ca845b083e106c3c6833313022c5c5ae839f070a085a10cc5b316a6150c1c8869d026208ec0cd83a507d21f9a0d6c0dd01f505661b0848e81f70a3c1fe85ef00021bb425682ad01f609c42e240fb8bde0ff400085a505922854191886713ca2784475804102b20aac0d682190c8e18ac258896101f50ab614785ef07fa000437681970f760e441b0869d07be08ec3aa8867100e03a422d83230d7a0ab43c6423b826213f4015839904760aba176c8ef0f61008e01188f10f190a3e2e3828f006216b2147cb39051e001c3aa82bb05d90a3e2d7803101ba16bc15c875500621c942e38529051e16de06880e50b6b09dc5ad45af8b8e16b61c8836114e61a72176c00705da141a2d3c33f036516764b981488b33213423a82b108f209941f1458d80ee053a0fdc1fb025202522b5c19b0129069e0d38a6c85c32134170856a8437213416f821a8ad704a4159454780de0252212c4250f7d019e07987bf07b203a43c8862300cd100e07980e9052e07642fd866d0f7e0edc19d88ed0f210fc6239866087d316342a180730b8a05341c8813100190f861f1844b076a096c1a1432b88ee0bf420a828c860b038c3da42cf80e6053a07ec76f01aa1bc407e82bb0eb103f63c8829f01fa12fc57880e300fe0a1411487b5046608ac022884d09d60bd435988290526086e10f82b081fb1f3415f829f050a08a4115884d05b20bd40ba88291172087c22982b106561ed206bc7290f221f3406b821b07d2141407e421b81161ca43c885050e461efc37883050f6a0f34079829d12ca2444199833904de19d41f1864311ba0b3c2e6821b03c10c1604585050eda0c84054887f0b7e06bc35988dd05860afc15c8759118a0a4c0968ad10565035e394879101ae1efc0f381d10a8e07444af86f081af1f3428281070de20c1420f87b50ede035c20143058116079418281d110d10c161f0867f06090fa6107876e820f041c02b420f80c60a7c3ab40fd81161c8c3df806307d200043b783e3053e20a41f8820f0cc203f435b454780c61dbc14f88291089100e37881e503ce0744045829d053203a407982c30f7e183c201867f0d65100e0e883e10d7a100c2a38759142a105c1ff80950336003a2a3c909052604b415944038572151c3ac812d055d0fa604581e70e461efc00083e3082a1b421d6c83710510c3e14282830cc220a415f830e82470a7c1d681970246124c17a82b90cc21d64187c1290291048e0918791053e0b0c3f5829b00ba03a41cc811d0eb2201c505830f0e7600041f487b4861f10ac21287b50f7e0c3c45a840314990eb60918791053e0aec06782bf01be038c3ac82850f6a08a42b5814300022b1456687bf075a081c210880282470a7c031875700021efc2138123032e0aec15f8759045608a22c7c06f00e60e6427586b3052604b40fd4573885202444b8814f029229241118073025a1aca2b5c1a5008a0bd22b2c41d012214f629e83fa8a7f150c29f455d885615442c581da8aa3206c2a84307890a152a133c3d914f612ec3b480af09de1f9c18382668a9b16bc1c885c48a9716cc2a18a3514e614fe1c8899a8a7b2d3c0a745278d6604b40a4452387c611da286c2310e510d9e16e82db01290b5e1f1858907a60ed41b3823682df107c0b7408f86ee023c11782d689770edc25d87688a1303541234507853e065c17f40c18b4a0aac06085d487470f6420e83a705de0e8c3e9440587ca1de42e284050e3200c455244fd80de00aa27ccb4f029913de22d80e90d7913ce037814e89cb008400e88e08447088c1308131056d13362948aa509920c2433b44838aa206ba0b7c3b70ed205bc40d8482897705bc24144b5825a1aba250c1310291126e072882288fb0234225847d06860bbc19f448f80ee092a0a5c12902e500ce019814e8057052c015414d829a00aa0c4c1890055062e0c5802a80df01bc015407380e6) (ReplayFast.packedGroup 6 0x241fe86330085068600480b30342038c38f41a1853e0ff409c84e903420d9a0b5c1930f6a05ac10ac0dd0de105ae0048023007a02cc0c987b5028e1ca44e780e50ad203441f5876101120c4c10a8529098215fc2cf816b086e1f242b082a90b5508564e78a11049e17fc32a81bf0c2a0b020b5c03d0012064c3da80b30046051c39480e501a21d8410a85690e761e440cb827d07c6112c155802702d6052213ec0090166064c0cb858d0595051e0cb829f028e124a138c2c310ea0d9a10ac2c306ce0a6414d8097042905461428506819311dc23c82fb0a9e116c1368447019207bc0a8867a836303a407983b70f7d01ee259807b10520a0c1d640ed831615aa059c2bf0326008c01e80b301da1bc406e86a681db04240d840b384e2064c01180ed007a14cc37880d9098a087406584ab049e0014059864103c20a72138c009032e064c2fe87290eb20a7c16c822f861e0bd20d8c5330b6e1a9a0c9c00903130e1c1fe85c282f70d9c0c582f882b3187c3e3415385ee0bfc0cd83668233197c14d40ed95e2008a004c0ed0dba1dbc116800881db1dbc00480ed01ef0f9401840ed804600240c9803d0eca14cc4cb875f15e220544e784c506120c4c18a84ab0d921d9c068835c805f2134096859505660adc16f8525045d003601780ed001a1cc207ac3e307be10cc19e841a816b0624034c12b029100be09880ed029a01cc3f3400980460024253876f005e1d941c385c50a521e3c55240098012035401e8009016a1d9c084876f005e1d941c381930b8a2a941ed840109661b1c0f680f50e8a262c46e895f05860b14034845b07fe212207ac3870b8a2a94098840505660fa439840b5807a002401787650ede064c06a83d907c60e1c0f685c50a522a9421987190ed204c43af8745076604243fc841b0666262c2bb825307190026017876f032600f401186dd001202d407a8bad10f502d636e8765016a03d615d8744816b0e1c0f682fd0a86266c2e28883103614a4184842d145a1d7c1d988e104a615dc2b78ab70ab609f432786a880131dbc017876500460e1c2a185c50a522a941ed888310360c2421684c3065e13e408c8009001604c414a402f81ba00ba034c38707c6009c2a78418805f00f4011876f005e064a028c19503120252017c0e300a21b7439d875f00c600bc3a284a701ca029c03483cd081a15fc153829b01ee0e2a034c4a70fba1d7c36e8767084e01a40ba811b01d20a6c15381550afe0ee405089c30701029e25381dd03620a9414c4069936a129c3ee8381081a15fc2d482a70d261f2414d80f5132a1262017c27105d21abc03981c5005e0fcc0bd899a80a3038c0284057862628fa028c6dd070a1d14072873b0ebe12cc031805102ea01a402b820d04da09fc0a8892b0ece0f3420680a704b20e4c2ba8489174d029e3d783b90aea15dc2a7855b0a620d043508333120e140202bc6dd01ca1cec3af81c5139e0fac02b80d10ec21d9c30a8b6106ba1df41c985a90f5e265430280a1107d01a60ba86dd01ca1cec3af81d104020a7414c842702a60b1415387670f5e0f3407b83b9014210343be85770a620d72028c6dd01ca1cec3af89b500a202d40e289cf00ae03443b087670c2a125415a835d07262652028c6dd03da1cec3af806304da09fc0a8818900a20a6c14e82c5054e24ac3b383cd12221df433940518dba26d4072873b0ebe03a408d84270ece0f3415a80f7081a0d741b283930c2e1844267899500d2014405340b5936a12cc03180e502b208340e8829d053203a415380b50ece0f3415a88cc816b109c19e835f016a046a1c2c38704e203b414985c50d5e2a94039817a85fb0e4417042eb84e21acc174c29301d904960928576855f093c175419383261c5a11dc361055d064e01e80230476008c3b78387038e064c156c0dd0ec902d605a83c68327064c3b78023007a0ab429483870b890b862258318855b038c0a180cf01be051445c8a11168213220c9c03d0046064c11dc8630a6607a445e8997098a0bcc1f184a50afa1d7c2978ba303d211840e881d50772153c1d082e90685064e3b7803d00460e1c0c98765038f171429483af1549064e1c388f5032503b6076823a83270394068876107d60fbc189873b093628442628851000a17fc25486290cb20d745dd82c103aa18540df417b8262053208cc4a5094e0f8c2ca40ed832a0b82069c4150a45020622a808107e20e3a01ec2ad0a3e0ab40698119007a0afc22a809105f100f608c80d3055a00f422a8285071e0bf40d280ec8233034c156803d08aa069c1b340ed81aa1bc2069c2ad007a0a7c37880d301aa115406d80ed0cc211cc040840881db11541c740db850a0e3a069c2ad058600f414f86f111ba1efc14d80dd01a5020622a884d08f2161c2cc403d855a0464040803d0e52115406d84750a9e14341f1840b082a09dc23c8193133e0f4c3c882cb077a127a040c03d02321ca4011845b05de1efc13b8533164e267c262857d01d900f608c8729055a115404080db08ea153c28683e3082a11e40c98589109a0bec3ac826d088e0544451803d093a008c394811907c605ec079895f03a2074c1c2833304de142c1a2842915461ed20bdc7bf084610743c881c70f69036e1618367012e23743df861b0536036c069c0e907461ed2040c7290212115422d847305de)))) (q (q (ReplayFast.packedGroup 6 0x1334419406d8852107419f802103da002447f816504dd00ee010802300120014036842b02c6069407d83fb0612145408483e50eb2169457282c91332145c433827d0baa1efc26482cd0076119c29887fe82c7058c0bf834500120084011806d034a10ac08483e5027e037c0678141028a226c0e986070bfe17e43358171062e14c41be84c50aee15e4049c27b012618640af85d482e3008c00484c9098e1f842bc857d0886116c23387690f7d058e036802103da142c0048023034a10ac02182510f2204fc06f80cf0282051444d81d103a617fc0b18309103223cc1378a89067d058e00480230992131c3f085790afa110c234867b063e0d4a094c091029e0524037812905420e6422382f4817b16ec130408784f605c2036c0bd00a60014036817f01aa15ca010c021010e1c5a07dc971035a03ea043c021000a015e39485ef00ad00860108087041e00143b78685090e15743574139853e113a043c021010e1dbc2f98429000a0f2c2e240fb829e0fec0a48073025a0c02043c021010e01b6004842902fe1d641648ae50b4a145c036408780a600840bf800501aa0116048811080430084022842b0ede03ec5a987450012064c1648087067e058c1fa40fb800a0f2a022c021008a03ea093c5ef0271011601181a5000a0a1415d8493047e198c2f78044804302f43b7800900a60084002854b0b662d4c29f83db07ea125c44980d5026102f60028053017a035404882510223053c2c680c995a2163a05ec00900a60354048802d11f2049c0a7408d829e052403984b4804300843a240578b8616c411d85c6805b1d64164808700d9008644080870ecd007e259872309f60234135847e800b00140118997003e243c1dd401f803e008c0048997068a14cc15f8815098a273c018857d09561dbc39487b50246159402987bf019603cc3dc87a4803f008c2998009102a0c341d98253043a273c43d8001057e05b44d08977151e0d4408882ae800b00b40118533000a09dc1dd80dd03d20bcc0fa8815156e007c3414005805a008c40a8309000a00c43c886450f69001601185330012131425588150042093c57880dd01a20f4400286010c8218b40f08bba805b015c011802d10c5015e02b8791005a00c202bc0bd005a015c0048001004614cc43d82b900621ca43df87590246032202bc0310f6900b601185330012015c07280d1017e00b205ec009004614cc3b7875f017a1c5c13b803100ae039405f89cb142203443e440bd804614cc004887b000202f43b386530d91064e00482c9137e00220bdc60f04461c8c0b2c26908fd054e0758164824b10844004119867a0b24403886702c613da089c2ff05ee066c1cc405788a214dc02b410d809603642f440ef897602bc3b440c987b213bc19e841f097604dc27040bd8ede08b436e40b38a021862057c4490291019e0bc81810916049201ec153051205ec223403786ce0be2016c7bd098900260598009007a008c0648193005a00dc06a86f10086213416c84eb139e0f942b480df019e05140a188b90f2202bc3df87d90822019c10340af87b202bc53d86b2806f00b406a8193006e1bc2034c4b317bd00de064819300121ca414f802d004602cc01e82bb0cc605140a182d91172124c3c8882900f6086c40e8593169100b601180c9032602cc01e8069006e00b2033c3b110e2125201bc6f1019603642b4804b0bfe02f432a8067097a0b02016c0230192064c01e80690de200b400480b301b200dc08980bd8766032c06c89cf01de0a7414d8aad03a2095c16180bd11722a3c0c3887102be180a05ec179022202f4267835105062752077c3b301de03cc086810b11c2061c24c830d1061044e3948791096606c414e829b03a2095c0738285019602f40898039042208342d182f1038a1acc2c68149025e005205ec175030205e42c6814f0292103c1658073025e17e40d586b2806f03240c9802300d21bc401e80b307ca02f40ef87bf07b20e9c1a280370766129c3ee80d9103a273c0658159053a07743d285ff0232061a0acc0e902161a6a08cc18102f2056408c40bd81b221ec40e80bd0a620b0418b86690cb100b600480b30192064c394828500d200f40118153005a0f8c00781750316066c173809501a610540f3858908ea1b0422d84fb172d003e1d2800e805b0a1437883e501b209c400781750316066c04a802d0eb220744e780bd014e032c26987a4817b036443d881d014e14c40658ac280d303240c980090166051c394802300d2065c2c6810907ca00f42b483e30342142c3c884e504fa0b0c05e829d03a2039c165814f029204ac1e9829481cf0f8c046844b04e902f614b80bd02b607bc07387e30c4d09f614c8aa1053506860a387290ad20f8c0cb858d07ca10b444d827d03a2074c0ea81a10f7e09fc14182cb12e2053c0a4812b052b01bc224821984320252141c3e3076a02342258343004e0ccc46f427f939e042407480bd01f2046c3128039004200ec0fa84c90f5e103c298856d030e14020d0c3e30ed20cf41ff84330686023416540698046064c00480b3028e1ca40cb81a1074a065c2c6840b05f60b2c034844684fb0b0c16e82db053621f449741a1821205ae1a4839a819305ac182816b15aa05ac01181a1001202cc1fe8387007a09f41f1804305b2037c06780d310520514064427d8046) (q (ReplayFast.packedGroup 6 0xe0108109002a00240118003000200140b5896b0aaa0af40ee818d153614ac2988324800b015c00f80210012005400087ad0046000c002807b008626644e780df019e050c0a2807f0f0e109c19e804f09220ec41dc81e303a619ec01d82d111d5013e00a800908b6117c232841300da0162021c01500ae007c010800900021eb438f80430f0e0ecc56280028087015c3b28005084e018c034833d09660cc200fc01f0ede010c03d87448087005400283070011007e001801f001200540118005008607b40108109000205ac0a1814500fe02244b880731036150c130808d05c61e7c1c8857b0632089c27a813b1052013c08e81cf0155023600480150002022442740738012005400087bf00e61e4203fc003028a050c45c8014803f008403f80150012008c0018001003e01ec33182bd175a2a6a00fc009002a0004010807f0046000c03d8663003e23bc390407b8576000a00fc02100120054477829f0002000c03d8789076605b45608bad003d01fe00a800900060014394828505761d64115885680e7005400480030046099c08c86628043000c56a80030042035436e4021802a002401180030042266436589cf158a117c1044021802a0024011802100e6091c000807f0c720af203fc01500120084039824700021ba4001816f0dc20ecc0b68ac111ea007e00a83b300120004002856f003e085a039c6f100430354001401f8aa6007a001c003002a00140048021090a1b1a010c0030edd007e55b80928007000c02b80150012008c00f80cb0096043458a8b19178e18843488871052e23ac22c401f8012000c00a80050042007c03989e113ca23f42aa80230012036426284ab017501ce0108073003f00240118003002a007c00285290a6214ac59785c50ac2167c32b8157058227840d48602804300240018015000a008403380730b4a27844f288fd0aa6008c004801501b2015c43884c50992032c30e84ab151e2b0a039c0030046001426280d90582032c25589f48043007c00480230006005402b8529071214ac2e2868b0b3e117c21d818d1652159c0c3818102f2097c06c857f09562d5a00fc003002a002401080d9003e032c0868b190806188200fc0030046002400a80d900021ca400f84a700fe01cc3ac407f8046129c02b801500120b244338bc5014e23ac0a94073800a0a1401180c90a72087c0768110803f000c01180210012005406c80010f7e0f6402b84ef003e1d642d282c91416219c403811911d6096407480eb08b61e4405d841b09560ccc26283d7034601ca00fc005003e1ca2039c50f072d007e0648111029a062c0cd812d003e0252010c0570f69007e2d0819f0dbd000e00180050012007c01082470a8617141c888d715ca0ca2010c0030046007c00a8009000a015c0cb8021000205ac38f896b053e124c57282bd03a21d3c1a2839900fe01bc05b85e4803f1bc4001801f0012001400a819700e6000439487bf053e124c21082c3126501ce001816b0045007e02b80090dce04fc0464003800a0054004802300e6007c01082470a86171400083910dd2235c2778003065100860028197029e0b3c0108b4f11060fe42c58482804310b408b8551013d007e00a8009000a015c373819700021eb4010871f053e124c161804111d60a640e8801f0f0e024c01c87ea812700541d9802306a2238419d830d073900860118057002a0024039899900021eb437389cf00421e1c1d9816d09ca029413e818702aa028404d81f48043065c0028057001204643a785b3035a0082046c057002a0014004871f04560542039c6f100e600540048057032e1ed43df842101de14f2044c42d08421e22039c01500020022036c1d3002a008c33d85ff0fc2158a02bc0e300ae00540118009017e169406880e5139e0fac11c808880af039406880150012008c05f89cf000a022418981b6806b025c1cf4021829e0524039812d0d69005601080150f6a008400a8765000a17bc220401580da024c0b380150ede00140468745004600244f080351422273c07280d1018100d60028529029e171403b8a08802b01b40118057139e00541518023000a00244cc80d101ca0b0432a86570bfe19242558940802b01b401189cf0122001409185ef006a14a41b0839114221324072831301a21f240a78149086e08f400a813d02d20e3a091c00900da008c4e780050eb216944f080e501a2278c060c64b10ce0b2416680c0819301dc06440578012015c036876f000a048c06e808d0e8a219c0a0800905920104166880713c21694011800502c628fc189812682c700241648041100e008c036843910e2115a046c5b3035a02320a0c0230a5614c400480050b4a219c16489e1100e0b34093c4e70869048e02b806d02ce2a3202bc00500ae0024011806d01220014049829f024e048a049c0dd00a501b60048023004201b407181630f6a010c06a80df019e26640a2814102ca13242628a110af217fc2fc817105e60c34049857682e315f42bc800900462b0c3de8087088611a412f41658bde0ea20b1c0e300421ed403680050042038c38f82850bde08fc28485c280d30a14034406d8042038c3b2403b8012008c3e485f90082272c13d861880430084011803b03da0014004876f0a9a058c20e84290ece1d7c28588d1038e16242c0806c82c7008c01d800507ea) (ReplayFast.packedGroup 6 0x2dac12540378116049c30780ff04d2022c093847f0c1d00b600589d2804713bc0458127067a06cc09e401f8026121453985c1003b0234052899a8017002c1f2803100d6002a006c1e70281002e00584090019006e0d28455053e069c01b400b803a0034005876f0036022c00f83e3085601944268455034a0b64205847901a6033c239802d077e025200ec01d0edd006e42683e30116051405580230036112c04f81af0b2a1f9c14980cf06d20f3c03f4023811608dc00f80f101561d8c027833e803b0034005840907c6007c08483e505460b640118729174609dc15f81d503ea007413e803b0f22011c32f81550e99008e15f80228077007c014c42d022d008e0a2801f053e03c4045819700860bd419f813b046e07dc00d400d8016007c045800d085600a401f876f08aa069402e802f035200ec01181a301020482017c093014e0b2a006c00b003e022c00687590ede00bc01f879107660aec0cb858d00ea0b2c22583b5014e04541f08225035e0ccc19f8125069901d600f819707c60f4c05a80af029e01bc1b38218801b002c3b7803f0f220ecc562800c80cb0f6c1a7812f01be0dca014c01f0856022c0a281c5103600a202ec34709390036006801e809f2e2c386400d832e163400680a705c100fe00f842d024e048c01183db033d00be1f1801f01160a7c0a280ab038a0a14014821304160f6c1e9805d03ce07942ca8367012a20a41b980c7018a10fc0b9402d8ba200fa010c0130b89007e03d80890de21dbc00f80210f2200b4533872905720afc0048758805b1bc43b78455005a071415080d5007900b6378876f01aa013a010c76f068a048c032800503da0a8415f8074803f1bc404483e30116007c3c8802d0766008439481450156028404f81af0d660ae415f8759052600ba050c1450116032a016c3e3076600b439480d91302012450e89f1002a03cc4af8aad11c9007e1f1834502e214a4083800504ee26c400f4089801601ee07b806a80eb10a422a80910342128c2c583c1065501c622a803c80cb049c0b78022809f115409183e3011600f408282a1067e0514055817f00ca09bc0f28300805b06ac03a817e8047071c0d181c507c6022c0d9830301de01fc06783b50896096c073401980f60fdc3bb80a71771002e3b7800b005a006401182bf0856022c02781db07f623bc2c281170102169a011c1a50856008c0a2872904ee07fc15f803911de0bb2011c2630246022c0b480a1019e146c04581db11de161442e4019805a10ac00c81a3038e047a00cc02d0032022c13182bb0eb2008c16580cf01ad008e0458029014e045403d80bd0d66029c1498022805b000447787be80370514045801b0142146c04483ce803310ac08b80188053028407680ce8017002c37880d50de200b415c8759021a0244456814f01f605243df8029025a01c439886b3036a0ac2086c22b00021efc27788f100421e4439483b3028a20ac058854f04da050c0fc8112805b1bc40918791021a0244016812914ce1ca2094c12301160514055801b014202241e7851b049a149a086c791011600041d987bf09de008439481450197006c03a80a080171bc400581c50e52032c4ce810c80171bc400580d50251002e09187910de2022c005872902b214a404380cb021905663c886f100f6072418488e3005904a637881230f2205f43948999025200040e689810f7e0ccc4bb83d909de056458c4129825200b20bec1230116051405580650d6504be2de817c8017002c0a2828501da04ba0c5c08b069e01543a4412f828a09342d18ab108fd01960bf814501da033c142808b015604bc0a4818b0336019404a81e70419041e02c81230346071c0d783f881af024c03d4003820e000a002c00501ad045608a800283930dfc001407580ea000a078c0f10005071e0e58002838b0d5c0014025804a000a0dcc0050371070e36780028383132c00141bb8622000a0dbc355000506c62a28002835b136400141ab8b9e000a0d4c5d70005043e002810e8347070c00141a18792000a035c06b0005067e3eb80028327221c001417f8b7e000a0bec407000500fe01f8002815302a400141718eda000a009c013000505be238800282d70a04001416989ae000a0b2c67f0005058e575800282af166c00141538e6a000a0a2c4b90005050e3b9800282831b44001401b8036000a045c08b000504f62af800282771ae40014127878a000a091c503000504762cb8002822f06ec00140ff89fe000a07dc859000503be2ac800281db152400140eb92ea000a06fc95b0005033e3cb800281830dbc00140bb86b6000a05bc9c7000502c62908002815721fc00140a78706000a052c53b0005028626d8002813f0704001409b8392000a049c379000502362a0800281130c9c001408189a2000a03fc4d5000501ee26e800280e7137c001406d896e000a034c31d00050166190800280af1414001404f800603c404584b910fe076c0218585035e0cfc0f286b88087000c2778421053e065c143811d101e198407f81e706dd00ee001808b09ba135c3cb83e109e20a3a011c0030116175c1bf83190c7e06bc0be85948033069421581490fde03ec46180b100310086001827701161e4410180491302153c43981f2803f000c04583c51111005619d89770cde060434a849880130b640404005897e))) (q (ReplayFast.packedGroup 6 0x67c3bb88f30b1a206c2c983dd16fa070400c4023826e008c04f809b06e5008e0008131026e0ddc02b8023011e0dcc330805b041a07ac2718b2c804704c42de837700ae01b40de829103f60a2c03084e3056d00860ad865e803b08543da8001001e1bc439481d912be23c43df400f815201640b583f9013606ba005c2b90e29000e064824a8003002c0008003002601ac0078765057e0ae406e874500a617140b3801789420072007c001000600362f781928007002c182876f0006003400084550122003c2fe8759109a0b641c780d3029e02b4146400f8002024422a803d0542003c00b849f085e00ca00bc09108aa1274007c09108aa11cc279844706ce0e3a001c76f001e0034005800100061ed406e872901a21bc43c8809104ee2e8c0ff831f0072057c1688bd706e2058407480f9084a046a001c00d0002000c3948999008a18dc3ac400f8ede0d14006800b00020244007802d085e1ed4394827701ca03444ee8ba303fe181c0e880390cea03fc08d83390a321efa007c00d001600043da8729133201143ac82c90b4a04644338a15100e01040dc80f900fd00363b78001002e003402f83e300421154007829f03220cfc09d81d105320a7416180e903fa0bda007c001002e0024204800108aa003402f800e802f1dbc01080170046102414f81450016022c14281c5046603aa011c017028a000402987590592022c46e87bf09de015200bc1030059005616a8204800b024409c4001801600143b28001002e038c005876500461c5c00a875f076601ac2578ba3105603444ee857703aa039401540158e2e002c3b28345002a1d9c06e806b095e2e8c06889dd03aa03942ff8ba70b6a057c29681be80470f8c04581b1028a008c3af83b3016208d4415803f0a9e2172011c00d02a6008c36e8051036202dc4cd84a10755008e00582ac802f1dbc002c0010312001200ac1270116183c011854f03750016002800b00021ed439480170f22005406880dd01ca0ecc13b8ba30b6a20ac4ee81d5005714b4450401580161ed407183b300161ed401d88b9091a05d40af8015079a037445b845d061604443ac88a30f5e010c13d810f0a1e23ea00ac015006a00ac1b1833b0ce211ba01dc3b300161ed42268451009a0f3406e86f1032e0b3c1758759114600ec024404d80161ed4228844d076600543788197059e0bac3ac88a3007603841f380498086043c28885130afd010e2b1831b0add00ee0af82c7161e2a3a00bc72900161ed41f1808b068a049c00b82771746034406e81ff13ba074407285f504ea182c2a780c30099005e00587b501c6002c3da801701ba1bc409381970292053c240807700de0d9c01d844b082a010c1654017824e022c08e860f01fe068c22581d1053a03a407a802f002e01a40394015876601244c08a1d13e20052021c0b5012900ee1f182d7004d00d6015833b0cea19bc31d81bf00fa060a015c8ed030a0754139824111f50016000800b000600d41f1802b057e1efc0028345067e10c409d81d1053a03cc3788197040100160f680048057038c015400d87c610540064035806a0afc01d403f849e08742b7854f0286074414c829d02b60ae432f403b81ba1bc42048197053e0b6417a86610202105c0a5403583da008401d85290056114c00288b90766093c0bb402b828e0852010c1ed068a0012001c00b0f690006000801f0069000601a8021007e04240db8529006e022c0008003024e05ec2db8198800706dc15f8529043a0abc57b89b500060ecc0b68b5e800706dc38d81bb1746154c06881d301ca1f22000c001021206dc052808d0a52022c0a282bf00061e7c21b802b00861e22015c197053e059403188650056021456d828b013e0bd4356813705c900ae03c8095025600aa001c2bf0002042400183b302da087412787af12ee12541f6834c8007022c0a284ef00aa000c14f86870e92062c032866100b900fe01a8037007e0374051403f806a008401f8001036e14a401b8047076605b405f824f043a15bc4bb8a991539011e06e86e08043008401a4037804200c40db40358ede095401a80370a52002c01681090f6a0afc01f8791017e010e1d9816d043a01ea01bc035081200b401a800b0f6a0afc0cb803701a2008c3c8872904ee2e8c0b68074806f0a7c115882d066e0be201ac037005e09540168035008e010c027407f83a611aa021c00b028a0714142829f035a010c1058b6b06da091201ac02d006e002c02387b501c61e4401d872900161ed40cb80c9045602fc0b6899900fe0dec01a8a0711f619e4287810e806b0b0c01a839880ff2b4416582cf0056098409683748077002c0e28285007606b2023c1ab004500de1b58377006e0f3c01b802d0456095421b800b007e01fc01f85290212002c3da87590f220aec0a8872902da282c043804680ff14a4084843704520a7c3da87910e5205b41d9808701c601ee2b78047855e26d454e4037805a00dc20482bf008d01d618f81fe80cb16f41ef89a3031e040423d813502e501760a28163114e0302023c197094100de01b8254808700940234037805a0ddc1b58037008e010c027c00b0f6a1ca43c88759142a05b41648807114616940e9804108d5011e0058145050a0a7c0d681630659010e1ef84ef005a002c04583050b7a065c1678394807f022c093817a8077) (q (ReplayFast.packedGroup 5 0xa6446c82c30afa246423a40098012000c06a80528013000c003800d00121d6415c8003000e014c006800b08aa036c016400b8002036413840098006002415081f0800f000409f800100060014005800f0aaa001c008871a800f00042aa8005002a17bc003801100022b943a44015800215543c88011866a2c14405829709d9003e0058003000215540298001000a03cc582800d0f21002e00080030016003c3908ae50ea21efc2f78006801f00040d2800d0e520a7c5728759002a0642005c003001600343df400b8006003445689d28007000c0c480030016003c01280010a1a1ca42ab80110001003e0028023028e0ae43ac82d9032e0a7c117400b8006002c01283b3001e000436b8a97002307640088ba1111a2e0c010400f8002002c28687290aae07645d080d9009618ba005c0050046002c3c886f105721d6416c8001000a077c3df83a707661e2c151884d001e2a3c0c3845b02be11bc01386970a9e111413c8202801f05e40c0865f02160a6a005c0250de20ecc14281c503da00140078367012e066c037824b0a52024c2bb825300160f0c32680b902f205743f6400f80020ecc14281c503be1efc1d3800f0a5200bc2b783d308660c8a007c001074e092c121806f00ee099400783d5004d003e219841704420b2a005c3b3151e019c24640038006002c03580190002001415f8ae5003a040c3a4400b8016001401480010aaa003c023402980d6000a012c0050f21008e07e8000803b00042aa82310e3600661248000801f06341d98a9b0aea1e2c29a852d04f202cc3ca400b806e000e00180330001000e0018001000a03f2001c001000a002c14281c50f222a6c572852900061d62005c00104921e42002c00b001a0012005c00f000a062400582bf0031002e00c8005032e008c00e800b0026171405b8149011a04c4346402380020a7c0318057032e0014432834b04da155400988f50ae1003e002800f0019007613b80010aaa075c2ba400f800a06240078ad50002007401180dd027e1b5a011c001027e1c7a00ec001000a006400e8ae50db6008c00985c5016e023446b401d803208b4002401980d60012007c00f11e2000409f8198800b001418280290de20354002c019000a00ac0004005804a001400e4033827e1ca2016c0010e520a8409f8070804b000400c8025005722f439440258002007400c819700ae0a7c03180250bfa1d6400a834b0516213409981fb0b220a440b286b2804b000400e819704aa08ac21388bf06b10066000801d00320094394850d111a2e8412c815b027e0044169825d0cba2774428401980021ed40ab8729117a065c02c842d0386) (ReplayFast.packedGroup 3 0x7000a00040018717117a01aa003c00b000a002415f80068013027400481670002000c0098ae50e8a005c2e2400b800e001400182bf001a0ae43a280010006004c2e280b70a52023410e899b086e04c400880830ece002c00a875e8017002c00083cd001d00560048149029a06541e380bb00f1004621983df1125003e19a89130766033404c84630f161f2a006c003003d002e01b80048013000c0048a8d0ec9002600383e500620012003c00300d61dba002c76f0007000c00481a5000e1154007800505de0672002c455000a003400087910a1a1ca43df854f03b2002a007c003000e006c004400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h18 h26 h27 h28 h32 h33 h44 h52 h56 h58 h60 h62 h64 h74 h94 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R (R u26 (R (R Z1310 u18 18) u25 25) 26) u28 28) u58 58) u154 154)
  have u10 := (R (R (R (R u26 (R (R Z1312 u18 18) u25 25) 26) u28 28) u58 58) u154 154)
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1004,Z2185,Z3323⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1210,Z2430,Z3691⟩,⟨Z526,(R u101 (R u65 Z1692 65) 101),Z2677,Z3969⟩,⟨Z776,(R u37 Z1908 37),(R u121 Z2935 121),(R Z4100 u62 62)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1053,Z2253,Z3388⟩,⟨(R u7 Z342 7),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2486,Z3820⟩,⟨Z597,Z1752,(R u101 Z2740 101),Z3991⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z4122⟩⟩,⟨⟨Z157,(R Z1123 u94 94),(R u37 Z2291 37),Z3505⟩,⟨(R u1 Z398 1),(R (R (R u30 Z1524 30) u32 32) u62 62),Z2547,Z3916⟩,⟨(R u30 (R u10 Z658 10) 30),Z1814,Z2796,(R Z4015 u62 62)⟩,⟨Z894,Z2055,(R (R Z3206 u94 94) u122 122),Z4146⟩⟩,⟨⟨Z186,(R u71 Z1167 71),Z2388,Z3613⟩,⟨(R u10 Z458 10),Z1595,Z2594,Z3948⟩,⟨(R Z728 u143 143),(R u37 Z1875 37),Z2850,(R Z4068 u32 32)⟩,⟨(R Z940 u3 3),(R u121 Z2106 121),Z3260,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1017,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u71 Z322 71),Z1222,Z2444,Z3706⟩,⟨Z546,Z1712,(R (R Z2698 u120 120) u124 124),Z3973⟩,⟨Z785,(R u37 Z1913 37),(R u121 Z2939 121),Z4106⟩⟩,⟨⟨(R u65 Z67 65),Z1060,Z2260,Z3424⟩,⟨(R u71 Z361 71),(R u30 Z1456 30),(R u57 Z2493 57),Z3825⟩,⟨Z628,Z1756,Z2753,(R Z3997 u62 62)⟩,⟨Z809,(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),Z4130⟩⟩,⟨⟨Z161,(R Z1127 u94 94),(R u101 Z2317 101),Z3522⟩,⟨(R Z436 u74 74),(R u27 Z1566 27),(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178),Z3924⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1822,(R Z2800 u120 120),Z4053⟩,⟨Z906,(R Z2062 u120 120),Z3211,Z4152⟩⟩,⟨⟨(R Z272 u5 5),(R u71 Z1174 71),Z2398,Z3639⟩,⟨Z493,Z1639,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3952⟩,⟨(R u71 Z745 71),(R u101 Z1890 101),(R u56 Z2863 56),(R Z4072 u32 32)⟩,⟨(R Z964 u91 91),(R u10 Z2124 10),Z3293,(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1021,Z2217,Z3359⟩,⟨(R u71 Z331 71),(R u121 Z1279 121),(R (R Z2459 u64 64) u176 176),Z3749⟩,⟨(R u10 Z557 10),Z1728,(R u37 Z2706 37),Z3979⟩,⟨Z791,(R u101 Z1937 101),(R u121 Z2943 121),(R Z4112 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1075 u69 69),(R Z2270 u124 124),Z3443⟩,⟨(R u71 Z367 71),(R Z1495 u94 94),(R Z2511 u33 33),Z3870⟩,⟨Z635,Z1763,(R u56 Z2765 56),Z4004⟩,⟨(R (R (R Z833 u18 18) u25 25) u145 145),(R u56 Z2025 56),(R u121 Z3137 121),Z4134⟩⟩,⟨⟨(R Z165 u3 3),(R u7 Z1137 7),Z2340,Z3598⟩,⟨(R u26 (R u10 Z450 10) 26),(R u27 Z1572 27),Z2583,(R Z3936 u62 62)⟩,⟨Z705,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2807 56),Z4057⟩,⟨Z917,(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4160 u62 62)⟩⟩,⟨⟨Z288,(R u56 Z1186 56),Z2409,Z3647⟩,⟨Z500,Z1651,Z2630,(R Z3958 u62 62)⟩,⟨(R u71 Z751 71),(R u101 Z1896 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4078 u32 32)⟩,⟨(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148),Z2145,(R (R Z3311 u120 120) u124 124),(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),Z2221,Z3382⟩,⟨(R u7 Z338 7),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2480,Z3756⟩,⟨(R Z593 u74 74),(R Z1735 u33 33),(R Z2722 u181 181),Z3986⟩,⟨Z797,Z1958,(R u121 Z3037 121),Z4117⟩⟩,⟨⟨Z141,Z1105,(R u37 Z2278 37),Z3472⟩,⟨Z386,(R u30 (R u26 Z1505 26) 30),(R u121 Z2525 121),Z3902⟩,⟨(R Z647 u69 69),(R (R Z1788 u3 3) u33 33),(R Z2778 u62 62),Z4009⟩,⟨(R u65 Z851 65),(R u56 Z2031 56),(R u121 Z3144 121),Z4140⟩⟩,⟨⟨Z182,(R u7 Z1148 7),(R Z2354 u62 62),Z3603⟩,⟨(R u26 (R u10 Z454 10) 26),Z1583,Z2590,Z3941⟩,⟨(R u7 Z716 7),Z1864,(R u56 Z2815 56),(R Z4063 u62 62)⟩,⟨(R u27 Z926 27),(R u121 Z2093 121),Z3245,(R u27 Z926 27)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1198 56),Z2420,Z3663⟩,⟨(R u27 Z512 27),(R Z1655 u94 94),Z2644,Z3964⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4088⟩,⟨Z998,(R (R (R Z2168 u74 74) u110 110) u122 122),Z3319,Z998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1008,Z2188,Z3324⟩,⟨(R u71 Z319 71),Z1213,Z2432,Z3696⟩,⟨(R Z540 u91 91),(R u101 (R u65 Z1698 65) 101),Z2683,Z3970⟩,⟨(R Z779 u32 32),(R u37 Z1910 37),(R u121 Z2936 121),Z4102⟩⟩,⟨⟨(R u65 Z62 65),Z1054,Z2254,Z3390⟩,⟨(R u7 Z343 7),Z1447,(R Z2487 u110 110),Z3821⟩,⟨(R Z598 u74 74),Z1753,(R u101 Z2742 101),Z3992⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4123⟩⟩,⟨⟨Z158,(R Z1124 u94 94),(R Z2299 u173 173),Z3506⟩,⟨(R u65 Z424 65),Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3919⟩,⟨(R u30 (R u10 Z664 10) 30),Z1817,Z2797,Z4016⟩,⟨Z897,(R Z2058 u120 120),(R (R (R Z3207 u94 94) u110 110) u122 122),Z4147⟩⟩,⟨⟨Z187,(R u71 Z1169 71),Z2389,Z3632⟩,⟨(R u26 (R u10 Z459 10) 26),(R Z1604 u91 91),Z2606,Z3949⟩,⟨(R u71 Z736 71),(R u37 Z1885 37),(R Z2855 u120 120),(R Z4069 u32 32)⟩,⟨Z944,(R u121 Z2109 121),Z3261,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1018,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u71 Z327 71),Z1225,Z2450,Z3742⟩,⟨(R u10 Z547 10),Z1723,(R (R Z2699 u120 120) u124 124),Z3974⟩,⟨Z787,(R u101 Z1932 101),(R u121 Z2940 121),Z4107⟩⟩,⟨⟨(R u65 Z68 65),Z1064,Z2262,Z3425⟩,⟨(R u71 Z362 71),(R (R Z1473 u25 25) u157 157),(R u57 Z2497 57),Z3854⟩,⟨Z629,Z1758,(R u56 Z2754 56),Z3998⟩,⟨Z811,Z2011,(R Z3129 u62 62),Z4131⟩⟩,⟨⟨(R Z162 u3 3),(R Z1128 u94 94),(R Z2325 u110 110),Z3524⟩,⟨(R u26 (R u10 Z443 10) 26),Z1568,Z2573,Z3926⟩,⟨(R (R Z702 u94 94) u110 110),Z1831,(R Z2802 u120 120),Z4054⟩,⟨Z909,Z2064,Z3226,Z4153⟩⟩,⟨⟨Z284,(R u71 Z1175 71),Z2401,Z3641⟩,⟨(R u27 Z496 27),Z1641,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3953⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u56 Z2869 56),(R Z4073 u32 32)⟩,⟨(R Z969 u91 91),(R u10 Z2126 10),Z3294,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1022,Z2218,Z3372⟩,⟨(R u71 Z332 71),(R u121 Z1280 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1729,(R u37 Z2708 37),Z3980⟩,⟨Z794,(R u101 Z1938 101),(R u121 Z2944 121),Z4113⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1076,(R Z2274 u124 124),Z3445⟩,⟨(R u71 Z368 71),(R Z1496 u94 94),(R u121 Z2516 121),Z3896⟩,⟨Z637,Z1765,(R u56 Z2766 56),Z4005⟩,⟨(R u65 Z840 65),(R u56 Z2028 56),(R u121 Z3138 121),Z4135⟩⟩,⟨⟨Z178,(R u7 Z1139 7),Z2342,Z3599⟩,⟨(R u10 Z451 10),(R Z1577 u32 32),Z2586,Z3938⟩,⟨(R u7 Z710 7),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2808 56),Z4058⟩,⟨(R u27 Z919 27),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4161⟩⟩,⟨⟨Z290,(R u56 Z1189 56),Z2411,Z3649⟩,⟨(R u27 Z503 27),Z1652,Z2641,Z3959⟩,⟨Z754,(R u101 Z1898 101),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4080⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z2164 u110 110) u122 122),(R (R Z3315 u120 120) u124 124),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R Z1047 u5 5),Z2222,Z3384⟩,⟨(R u7 Z339 7),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R Z2483 u110 110),Z3757⟩,⟨(R Z594 u74 74),Z1749,(R u101 Z2729 101),Z3987⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z4118⟩⟩,⟨⟨Z153,Z1112,(R u37 Z2281 37),Z3475⟩,⟨Z387,(R u30 (R u26 Z1506 26) 30),(R u121 Z2529 121),Z3908⟩,⟨(R Z649 u69 69),(R (R Z1791 u3 3) u33 33),Z2784,Z4010⟩,⟨(R u65 Z856 65),Z2033,(R u121 Z3149 121),Z4141⟩⟩,⟨⟨Z183,(R u7 Z1149 7),Z2382,Z3604⟩,⟨(R u10 Z455 10),Z1588,(R Z2591 u122 122),Z3944⟩,⟨(R u7 Z722 7),Z1867,Z2832,Z4064⟩,⟨(R u27 Z928 27),(R u121 Z2096 121),Z3247,(R u27 Z928 27)⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1201 56),Z2421,Z3665⟩,⟨(R Z515 u3 3),(R Z1656 u94 94),Z2645,(R Z3965 u32 32)⟩,⟨Z769,Z1905,(R u57 Z2924 57),Z4090⟩,⟨Z999,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3320,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1012,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u71 Z320 71),Z1219,Z2434,Z3701⟩,⟨(R Z544 u91 91),(R u101 (R u65 Z1703 65) 101),Z2689,Z3971⟩,⟨(R Z782 u32 32),(R u37 Z1911 37),(R u121 Z2937 121),Z4104⟩⟩,⟨⟨(R u65 Z64 65),Z1056,Z2256,Z3412⟩,⟨(R u7 Z344 7),(R u30 Z1449 30),Z2488,Z3823⟩,⟨Z599,Z1754,(R u101 Z2745 101),Z3993⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),(R Z4128 u62 62)⟩⟩,⟨⟨Z159,Z1125,(R u101 Z2313 101),Z3519⟩,⟨(R u65 Z427 65),(R u27 Z1564 27),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z3920⟩,⟨(R u30 (R u10 Z671 10) 30),Z1818,Z2798,(R Z4050 u32 32)⟩,⟨Z902,(R Z2060 u120 120),(R (R (R Z3209 u94 94) u110 110) u122 122),Z4148⟩⟩,⟨⟨Z189,(R u71 Z1171 71),Z2392,Z3633⟩,⟨(R u26 (R u10 Z460 10) 26),(R Z1605 u91 91),Z2613,Z3950⟩,⟨(R u71 Z739 71),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2856 u120 120),(R Z4070 u32 32)⟩,⟨Z947,Z2117,Z3262,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1019,Z2198,Z3352⟩,⟨(R u71 Z328 71),(R Z1231 u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩,⟨(R u10 Z548 10),Z1724,Z2700,Z3975⟩,⟨Z788,(R u101 Z1934 101),(R u121 Z2941 121),Z4108⟩⟩,⟨⟨(R u65 Z71 65),Z1067,Z2264,Z3427⟩,⟨(R u71 Z363 71),Z1490,(R u57 Z2499 57),Z3866⟩,⟨Z631,Z1760,(R u56 Z2757 56),Z4001⟩,⟨(R u1 Z823 1),Z2022,(R u121 Z3132 121),Z4132⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1132 7),Z2330,Z3545⟩,⟨(R u10 Z444 10),Z1569,Z2579,Z3928⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2803 u120 120),Z4055⟩,⟨(R Z911 u90 90),(R u57 Z2067 57),Z3227,(R Z4156 u62 62)⟩⟩,⟨⟨Z285,Z1182,Z2406,Z3644⟩,⟨Z497,Z1642,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3954⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),(R u56 Z2875 56),(R Z4074 u32 32)⟩,⟨Z970,(R u10 Z2135 10),Z3300,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1023,Z2219,Z3375⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1282 u90 90) u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨Z579,Z1732,(R u37 Z2712 37),Z3983⟩,⟨Z795,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z4114⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1091 30),(R Z2275 u124 124),Z3469⟩,⟨(R u71 Z369 71),(R Z1497 u94 94),(R u121 Z2519 121),Z3898⟩,⟨Z641,Z1773,(R u56 Z2769 56),Z4007⟩,⟨(R u65 Z843 65),Z2029,(R u121 Z3142 121),(R Z4138 u62 62)⟩⟩,⟨⟨Z179,(R u7 Z1143 7),Z2344,Z3601⟩,⟨(R u26 (R u10 Z452 10) 26),Z1581,(R Z2588 u122 122),Z3939⟩,⟨(R u7 Z713 7),Z1852,(R u56 Z2811 56),Z4059⟩,⟨(R u27 Z922 27),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4167 u62 62)⟩⟩,⟨⟨Z291,Z1194,Z2414,Z3651⟩,⟨(R u27 Z505 27),(R Z1653 u94 94),Z2642,Z3960⟩,⟨Z758,(R u101 Z1899 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4084⟩,⟨(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3317,(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1049 u5 5),Z2250,Z3385⟩,⟨(R u7 Z340 7),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R Z2484 u110 110),Z3769⟩,⟨(R Z595 u74 74),Z1750,(R u101 Z2732 101),Z3989⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),(R (R Z3050 u91 91) u124 124),Z4119⟩⟩,⟨⟨Z155,Z1118,(R u37 Z2287 37),Z3500⟩,⟨(R u10 (R u1 Z389 1) 10),(R u30 Z1508 30),(R u121 Z2532 121),(R Z3910 u32 32)⟩,⟨(R Z651 u69 69),Z1799,Z2786,Z4011⟩,⟨Z859,Z2048,(R u121 Z3150 121),Z4142⟩⟩,⟨⟨Z184,(R u71 Z1158 71),Z2383,Z3608⟩,⟨(R u26 (R u10 Z456 10) 26),Z1589,(R Z2592 u122 122),(R Z3945 u32 32)⟩,⟨(R u7 Z723 7),Z1868,Z2843,(R Z4066 u32 32)⟩,⟨(R u27 Z932 27),(R u121 Z2100 121),Z3258,(R u27 Z932 27)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1203 u32 32),Z2424,Z3666⟩,⟨Z520,Z1657,Z2646,Z3967⟩,⟨Z771,(R u37 Z1906 37),(R u57 Z2926 57),Z4092⟩,⟨Z1002,Z2170,Z3321,Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1015,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u71 Z321 71),Z1220,Z2435,Z3703⟩,⟨(R Z545 u91 91),(R u101 (R u65 Z1704 65) 101),(R (R Z2694 u120 120) u124 124),Z3972⟩,⟨(R Z784 u32 32),(R u37 Z1912 37),(R u121 Z2938 121),Z4105⟩⟩,⟨⟨(R u65 Z65 65),Z1058,Z2258,Z3417⟩,⟨(R Z360 u136 136),(R u30 Z1451 30),(R u57 Z2490 57),Z3824⟩,⟨(R Z621 u5 5),Z1755,Z2748,Z3994⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R Z4129 u62 62)⟩⟩,⟨⟨Z160,(R Z1126 u94 94),(R u101 Z2316 101),Z3521⟩,⟨(R u65 Z430 65),(R u27 Z1565 27),(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178),Z3922⟩,⟨Z680,Z1819,Z2799,Z4052⟩,⟨Z903,(R Z2061 u120 120),(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z4151 u62 62)⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1172 71),Z2394,Z3635⟩,⟨(R u10 Z462 10),Z1638,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3951⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),(R u56 Z2862 56),(R Z4071 u32 32)⟩,⟨Z950,Z2122,Z3263,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1020,Z2201,Z3353⟩,⟨(R u71 Z330 71),(R Z1233 u120 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨Z551,Z1726,(R u37 Z2703 37),(R Z3978 u62 62)⟩,⟨Z790,(R u101 Z1935 101),(R u121 Z2942 121),Z4109⟩⟩,⟨⟨(R Z87 u74 74),(R Z1072 u69 69),Z2267,Z3430⟩,⟨(R u71 Z364 71),(R Z1494 u94 94),(R u57 Z2503 57),Z3868⟩,⟨Z632,Z1761,Z2760,(R Z4002 u32 32)⟩,⟨(R u1 Z827 1),(R u56 Z2023 56),(R u121 Z3136 121),Z4133⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1135 7),Z2333,Z3551⟩,⟨(R u26 (R u10 Z446 10) 26),(R u27 Z1571 27),Z2580,Z3930⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2806,Z4056⟩,⟨(R Z914 u90 90),(R u57 Z2070 57),Z3231,Z4157⟩⟩,⟨⟨Z287,Z1183,Z2408,Z3645⟩,⟨(R u27 Z499 27),Z1650,Z2625,Z3955⟩,⟨(R u71 Z749 71),(R u101 Z1895 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R (R Z4077 u32 32) u62 62)⟩,⟨(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306,(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1032,Z2220,Z3380⟩,⟨Z334,(R u27 Z1358 27),Z2467,Z3754⟩,⟨Z590,(R Z1734 u33 33),(R u37 Z2714 37),(R Z3984 u32 32)⟩,⟨Z796,(R Z1957 u110 110),(R u121 Z3036 121),Z4115⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1099 u18 18) u150 150),Z2276,Z3471⟩,⟨(R u71 Z370 71),(R Z1498 u94 94),(R u121 Z2523 121),Z3900⟩,⟨Z644,(R (R Z1787 u3 3) u33 33),Z2772,Z4008⟩,⟨(R u65 Z849 65),(R u56 Z2030 56),(R u121 Z3143 121),Z4139⟩⟩,⟨⟨Z181,(R u7 Z1146 7),(R Z2353 u62 62),Z3602⟩,⟨(R u10 Z453 10),Z1582,(R Z2589 u122 122),Z3940⟩,⟨(R u7 Z714 7),Z1858,(R u56 Z2813 56),Z4060⟩,⟨Z924,(R Z2086 u33 33),(R (R (R Z3236 u59 59) u64 64) u191 191),Z924⟩⟩,⟨⟨Z293,(R u56 Z1195 56),Z2418,Z3661⟩,⟨(R u27 Z509 27),(R Z1654 u94 94),Z2643,Z3961⟩,⟨Z762,(R u101 Z1901 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4086⟩,⟨Z997,(R (R Z2167 u74 74) u122 122),Z3318,Z997⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1051,Z2251,Z3386⟩,⟨(R u7 Z341 7),Z1437,(R Z2485 u110 110),Z3810⟩,⟨(R Z596 u74 74),Z1751,(R u101 Z2736 101),Z3990⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z3105,Z4121⟩⟩,⟨⟨Z156,Z1121,(R u37 Z2290 37),Z3501⟩,⟨(R u10 (R u1 Z392 1) 10),(R u30 (R u26 Z1517 26) 30),Z2541,Z3914⟩,⟨Z652,Z1813,Z2788,Z4012⟩,⟨Z891,Z2052,Z3186,(R Z4145 u62 62)⟩⟩,⟨⟨Z185,(R u71 Z1165 71),Z2385,Z3610⟩,⟨(R u26 (R u10 Z457 10) 26),Z1594,(R Z2593 u122 122),Z3947⟩,⟨(R u7 Z725 7),Z1869,Z2845,(R Z4067 u32 32)⟩,⟨(R u27 Z935 27),(R u121 Z2102 121),Z3259,(R u27 Z935 27)⟩⟩,⟨⟨(R u7 Z314 7),Z1209,Z2427,Z3670⟩,⟨Z523,(R Z1658 u94 94),Z2676,Z3968⟩,⟨Z773,(R u37 Z1907 37),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4094⟩,⟨Z1003,Z2183,Z3322,Z1003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
