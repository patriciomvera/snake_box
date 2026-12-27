import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2292447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 11208532131) (lf 647239) (lf 1957999)) (node (node (lf 385041) (lf 16107044948) (lf 385041) (lf 385041)) (lf 128654538793122) (lf 123709622509721) (lf 8523849851)) (node (lf 83418980732527781374738436) (lf 99517749035156) (lf 123710025195735) (lf 3211535)) (node (lf 86322065875085) (lf 1468220762757857351) (lf 9076870068535266394310) (lf 3293535))) (node (node (node (lf 4630585349) (lf 17047060606) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 2214731785) (lf 139654083887216) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 16846135515) (lf 68727732019293)) (node (lf 2080579607) (lf 8254890011) (lf 53332622934096) (lf 3326235)) (node (lf 6375596059) (lf 119310502125765) (lf 7584161833) (lf 12080701492))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 6912598055) (lf 6107603027) (lf 508966138500743216)) (node (lf 7674638256168252833928) (lf 1369121227842846736) (lf 68725987057741) (lf 69826438225983)) (node (lf 13745371906056) (lf 8523341855) (lf 1013431976446263456) (lf 3178801)) (node (lf 18144022470681) (lf 876621) (lf 7449976939) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 1695828) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 50583239688212) (lf 2056439)) (node (lf 15944596496403) (lf 16174686353) (lf 139103053652125) (lf 3187075)) (node (lf 1946378259) (lf 1614019) (lf 59380608024644) (lf 3260747)) (node (lf 123705863938201) (lf 7315529805) (lf 7584194667) (lf 10469629980)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1695943) (lf 69826572574823)) (node (node (lf 1216014783430770704) (lf 126458199326806) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 792728653582860428) (lf 123159866687640) (lf 8523833451)) (node (lf 99516339626131) (lf 507926) (lf 140202833862815) (lf 3326223)) (node (lf 121506572181645) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3244399))) (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 132506252353741) (lf 140203773452463)) (node (lf 5436088337) (lf 11879702695) (lf 16846119067) (lf 68727664771132)) (node (lf 10256777031044749778962) (lf 67074236170266) (lf 53332622835744) (lf 3178789)) (node (lf 3468267126628559306774) (lf 128107668906183) (lf 7584161865) (lf 1695879))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 783718705347707014) (lf 12470404365078758055954) (lf 132507191877809)) (node (lf 5570207763) (lf 11879702697) (lf 51132995575837) (lf 69826371108926)) (node (lf 101715094462613) (lf 17114325151) (lf 876643) (lf 3178813)) (node (lf 53328528777241) (lf 1679555) (lf 8255299691) (lf 10201235480))) (node (node (node (lf 7379454313395251101828) (lf 15034081376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 52232641372183) (lf 2056419)) (node (lf 46731190509587) (lf 98968060313746) (lf 1135030266232406172) (lf 3252619)) (node (lf 87421711769747) (lf 1613893) (lf 1892455) (lf 3211601)) (node (lf 10805780625) (lf 14027432133) (lf 7584194637) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 1409103) (lf 1335431) (lf 1335431)) (lf 2751766563) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 1302663) (lf 126458870415456) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 6376104027) (lf 1007707)) (node (lf 99516339626117) (lf 12416622761) (lf 8265145767599913156766) (lf 3211543)) (node (lf 990878240020267148) (lf 44535120453701) (lf 860263) (lf 3342703))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 123709085524113) (lf 9372022478413690945710)) (node (lf 10805715085) (lf 12819226795) (lf 68725987057755) (lf 139105000063196)) (node (lf 118208171532435) (lf 8389107741) (lf 123710025179297) (lf 3227943)) (node (lf 10671579287) (lf 128107668971721) (lf 132506789404873) (lf 15436144742))) (node (node (node (lf 40134926016521) (lf 13422461000) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 51132995625029) (lf 1085498367919587504)) (node (lf 10134659219) (lf 97318390276241) (lf 105181121531399715726917660) (lf 140203773386943)) (node (lf 119307817394313) (lf 12819243169) (lf 15772475619) (lf 3178821)) (node (lf 10625756950164884652048) (lf 1925327) (lf 16040960235) (lf 131951596797976))) (node (node (node (lf 86321394720901) (lf 16107823216) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 51682885550102) (lf 1859763)) (node (lf 46731190542357) (lf 4026966036) (lf 53332690034719) (lf 3326211)) (node (lf 119857371898002) (lf 46734143692805) (lf 61029808136231) (lf 3277139)) (node (lf 8264866511433774596240) (lf 14832738501) (lf 132507057873069) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 15033794656) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766533) (lf 53331750363153) (lf 110621361574202983892762670)) (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 6376087579) (lf 17114816747)) (node (lf 1237015) (lf 101716906541208) (lf 53332690051153) (lf 3162395)) (node (lf 2214846487) (lf 360328107062231048) (lf 7047274537) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 3154452519) (lf 8855378520966094717072) (lf 62129856716849)) (node (lf 11879456905) (lf 16040583343) (lf 68725718605853) (lf 16980476124)) (node (lf 13745439023113) (lf 516143) (lf 123709890896033) (lf 3195179)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 131957033582760) (lf 85772107743256))) (node (node (node (lf 9740205152083120300036) (lf 131954818023496) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468396903785332744) (lf 50583239802948) (lf 1007715)) (node (lf 10403111059) (lf 132503030833297) (lf 139103053766813) (lf 1148555359906676926)) (node (lf 7969822186296669536392) (lf 12752191648) (lf 7315677221) (lf 3342663)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 16040943787) (lf 11544002588))) (node (node (node (lf 112711552966797) (lf 17047347326) (lf 112711552966797) (lf 112711552966797)) (lf 1342130966160039970) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 29139004465157) (lf 99517816152213) (lf 69825364418591) (lf 3227913)) (node (lf 51131384602653) (lf 11953868503918762827780) (lf 131407277777123) (lf 3342685)) (node (lf 6644080675) (lf 15906480269) (lf 132507057627309) (lf 109962437656616))))) (node (node (node (node (node (lf 286739) (lf 126455112319016) (lf 286739) (lf 286739)) (lf 11476967587) (lf 778319) (lf 62129856929895)) (node (node (lf 647185) (lf 16912449620) (lf 647185) (lf 647185)) (lf 97318390243469) (lf 119311441666201) (lf 8389615723)) (node (lf 83418980840616371454885892) (lf 101167217803412) (lf 140202833862875) (lf 3244303)) (node (lf 121506572230797) (lf 1468229558850879559) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 1409392645) (lf 1409392645)) (lf 99517413499043) (lf 101553901350691461298487312) (lf 140203907735727)) (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 14832853147) (lf 68726792364093)) (node (lf 5838675991) (lf 4228210715) (lf 436900847076114464) (lf 3178785)) (node (lf 4228112407) (lf 119311039013063) (lf 860233) (lf 1597575))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 10847144907794660253730) (lf 5704933395) (lf 132507192107241)) (node (lf 1204243) (lf 1369155862660497424) (lf 53332555702301) (lf 69827176546398)) (node (lf 17593863946248) (lf 8523341871) (lf 1013430876934635680) (lf 3211569)) (node (lf 53328528793629) (lf 876635) (lf 7315742819) (lf 109961363914776))) (node (node (node (lf 110512261177481) (lf 14362001487) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160357) (lf 1761367) (lf 2023651)) (node (lf 29138736029715) (lf 8855234388183685070992) (lf 1135030266232520908) (lf 3195139)) (node (lf 6107144219) (lf 1630403) (lf 59380608024612) (lf 3293515)) (node (lf 10805813393) (lf 6241755205) (lf 68727060930667) (lf 13892812828)))) (node (node (node (node (lf 1335429) (lf 12081004596) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 1827023) (lf 62129856897071)) (node (node (lf 1187975) (lf 131955757547606) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 119311374549144) (lf 8523833435)) (node (lf 86321931657349) (lf 311318) (lf 140202699612375) (lf 3178773)) (node (lf 720662262378037388) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3260783))) (node (node (node (lf 10000343173) (lf 12080283700) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 123709085556881) (lf 8855513644349823500462)) (node (lf 5436219409) (lf 12819243183) (lf 9224371956933029675162) (lf 563017030879117372)) (node (lf 87421443301523) (lf 67074370387994) (lf 53332488618016) (lf 3227941)) (node (lf 10805829783) (lf 119310502125705) (lf 7584161833) (lf 1106004))) (node (node (node (lf 40134925950981) (lf 17047249022) (lf 40134925950981) (lf 40134925950981)) (lf 1035923583015338118) (lf 14698602707) (lf 132507057856689)) (node (lf 1812127763) (lf 132503030849705) (lf 68725718556701) (lf 572024230268092478)) (node (lf 88520954912905) (lf 139650795946142) (lf 811043) (lf 3195197)) (node (lf 53328528777233) (lf 1794253) (lf 7449960491) (lf 117657945423896))) (node (node (node (lf 1155085) (lf 15435874383) (lf 1155085) (lf 1155085)) (lf 8560118009301034123428) (lf 51682885648454) (lf 2056403)) (node (lf 46732801122323) (lf 1482805) (lf 1826911) (lf 3260675)) (node (lf 120407194837147) (lf 46734412161093) (lf 61029808365639) (lf 3244369)) (node (lf 123705863905425) (lf 14832771277) (lf 68727060930637) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 1695916) (lf 1335443) (lf 1335443)) (lf 3557072931) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 1433735) (lf 131956428636256) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 6241869907) (lf 17114833147)) (node (lf 702645114753925252) (lf 12416622745) (lf 9371954918371161129118) (lf 3227927)) (node (lf 990879889489035404) (lf 40136939708425) (lf 7047274569) (lf 3252619))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 25841275035683) (lf 132505178546321) (lf 1974385)) (node (lf 11879456909) (lf 16040452267) (lf 53332555816989) (lf 16980590828)) (node (lf 711652314142883974) (lf 68723570810909) (lf 123710025113761) (lf 3309863)) (node (lf 12819095707) (lf 128107668906121) (lf 132506789404841) (lf 16107233392))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 51132995624981) (lf 1085498367919390896)) (node (lf 10403094675) (lf 132503030833321) (lf 105181121517887267174711324) (lf 1148555360443678942)) (node (lf 6789122479188201341064) (lf 12416589985) (lf 15504007331) (lf 3195205)) (node (lf 10805829789) (lf 1794243) (lf 15906726115) (lf 138548666662936))) (node (node (node (lf 95117487743109) (lf 16912449615) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 9076798002144061571270) (lf 1728691)) (node (lf 29138736029701) (lf 3557064724) (lf 69825498701911) (lf 3350935)) (node (lf 1286173) (lf 4899512325) (lf 495453140528414790) (lf 3178845)) (node (lf 1335331) (lf 15906480325) (lf 139104127639725) (lf 11544100904)))) (node (node (node (node (lf 1089541) (lf 15436447846) (lf 1089541) (lf 1089541)) (lf 3557072901) (lf 62127843385361) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 4501428942933745877018) (lf 17114816731)) (node (lf 17044108140563) (lf 4228358187) (lf 53332690051105) (lf 3195163)) (node (lf 4228128799) (lf 468414498119122952) (lf 57731273269289) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 1597519) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6912548903) (lf 8855446076609906966672) (lf 508967238281003088)) (node (lf 11879587985) (lf 1450033) (lf 53332555767885) (lf 2089087)) (node (lf 18143619768329) (lf 516127) (lf 1013431976714764496) (lf 3244331)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 128108541313192) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 138551887888456) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372936) (lf 50583239802900) (lf 1007699)) (node (lf 14161240211) (lf 11879653521) (lf 139103322218701) (lf 1148553160883421374)) (node (lf 7969822190145161576584) (lf 12752126112) (lf 6644342821) (lf 3162443)) (node (lf 15100813471) (lf 1679437) (lf 15772442795) (lf 98966515908636))) (node (node (node (lf 918820095555379332) (lf 14362001492) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 46731190509573) (lf 101716973625493) (lf 105784551419033653416149022) (lf 3326217)) (node (lf 3394471143134332141588) (lf 112163408068740) (lf 128108608643239) (lf 3211615)) (node (lf 2886000675) (lf 8707854109071898083468) (lf 139104127393965) (lf 13892911144))))) (node (node (node (node (node (lf 141839281831940) (lf 131952670539816) (lf 141839281831940) (lf 141839281831940)) (lf 12013838499) (lf 909391) (lf 69826572574827)) (node (node (lf 647199) (lf 17046683732) (lf 647199) (lf 647199)) (lf 130304007577765) (lf 123709622395033) (lf 8389615707)) (node (lf 86321931657363) (lf 4228177943) (lf 123710025195679) (lf 3260687)) (node (lf 88521223348365) (lf 1468229559387799623) (lf 8781695141208057757862) (lf 3342687))) (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 123709085556937) (lf 140203773485287)) (node (lf 5435957257) (lf 7449468967) (lf 16846151899) (lf 68727664902236)) (node (lf 5838659603) (lf 67074370535466) (lf 53332622934048) (lf 3211553)) (node (lf 6375596055) (lf 128107132035271) (lf 860201) (lf 13422878792))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 6107619411) (lf 132507192107217)) (node (lf 1543675923) (lf 11879702701) (lf 68725987057693) (lf 69827176546366)) (node (lf 17593863929864) (lf 8523341855) (lf 1859683) (lf 3309873)) (node (lf 53328528793625) (lf 1486246157188972620) (lf 7315742763) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 14362992726) (lf 110512261243017) (lf 110512261243017)) (lf 128105521225897) (lf 52232641470535) (lf 2023635)) (node (lf 46730922074131) (lf 12148170915) (lf 1008927827197264028) (lf 3219847)) (node (lf 6107127827) (lf 1728707) (lf 57181181870116) (lf 3342667)) (node (lf 123705863938193) (lf 7315497029) (lf 8389501035) (lf 10469670940)))) (node (node (node (node (lf 1597573) (lf 1597612) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1958095) (lf 69826572574767)) (node (node (lf 1302673) (lf 138552827412566) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 123159866572952) (lf 1040507)) (node (lf 99516339658901) (lf 4161060886) (lf 140202699612319) (lf 3277077)) (node (lf 990879889489084564) (lf 8486466157489704943750) (lf 1908841) (lf 3285391))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 132505178579089) (lf 9372026984762365821102)) (node (lf 2951695242168969035784) (lf 16040468655) (lf 1810525) (lf 68726725247036)) (node (lf 118207768879251) (lf 4094074909) (lf 123710025212113) (lf 3309861)) (node (lf 12819112095) (lf 128106595147913) (lf 62129453998121) (lf 14362402902))) (node (node (node (lf 22541666230281) (lf 13422420040) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 14430134419) (lf 132506789224625)) (node (lf 5570224147) (lf 16174686383) (lf 68725718491165) (lf 140204578693311)) (node (lf 119307817394325) (lf 12819308721) (lf 7181492323) (lf 3326269)) (node (lf 53328528744465) (lf 1925325) (lf 7181459499) (lf 123155503644696))) (node (node (node (lf 15944059559941) (lf 15436734566) (lf 15944059559941) (lf 15944059559941)) (lf 8560081976655523119240) (lf 51682885648406) (lf 2056371)) (node (lf 15944596496389) (lf 33538661720085) (lf 53332690034775) (lf 3285391)) (node (lf 120407060603027) (lf 5167980613) (lf 61029808365607) (lf 3342673)) (node (lf 15100813465) (lf 15906513101) (lf 8389501005) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 1409108) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 53331750395921) (lf 110620845065368920025317422)) (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 6241869851) (lf 16980599019)) (node (lf 810731505810817156) (lf 101716973658265) (lf 9371950412022486253726) (lf 3277079)) (node (lf 1302559) (lf 44535120437257) (lf 7047274537) (lf 3187075))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 2751782947) (lf 132506252353681) (lf 62129856946257)) (node (lf 14026940557) (lf 12819226791) (lf 68725718605909) (lf 16980590812)) (node (lf 1253401) (lf 1423205656064065564) (lf 123709890961617) (lf 3326247)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 128108608430249) (lf 16912539772))) (node (node (node (lf 9740061028098951421956) (lf 123158724870216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 26940786647049) (lf 46734814781461) (lf 1085498367650955440)) (node (lf 12013707411) (lf 11879686289) (lf 139103322218715) (lf 1148555360443678910)) (node (lf 7969714099905612644488) (lf 104465954111648) (lf 15772442787) (lf 3211591)) (node (lf 123705863954589) (lf 1925315) (lf 16846266603) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 16913129596) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (lf 46730922074117) (lf 101716973740197) (lf 69825498701855) (lf 3178761)) (node (lf 51129237069845) (lf 5704884293) (lf 495453140528414758) (lf 3244381)) (node (lf 2617548835) (lf 15906611405) (lf 139104396091597) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 16107536496) (lf 1409359877) (lf 1409359877)) (lf 10773132748219717271556) (lf 62128917192721) (lf 140203907735787)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 14967087323) (lf 1144052860663447770)) (node (lf 1677910035) (lf 8254906429) (lf 53332689952801) (lf 3244315)) (node (lf 6375612447) (lf 468418346611163144) (lf 925801) (lf 11275395112))) (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 3154436131) (lf 1728595) (lf 508967238281003056)) (node (lf 14027071633) (lf 62125695688745) (lf 68725987057749) (lf 69827243663423)) (node (lf 18143619751945) (lf 1040447) (lf 1013431976714764448) (lf 3309867)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 131957033337000) (lf 11543969816))) (node (node (node (lf 92919001325701) (lf 139651399532616) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 46734747664404) (lf 811091)) (node (lf 7748434236364146507923) (lf 16174686377) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 7969822190145161560200) (lf 104465954111648) (lf 7315726405) (lf 3195211)) (node (lf 88521223381137) (lf 5436448837) (lf 9224444023324234498218) (lf 13087506460))) (node (node (node (lf 918828891648401540) (lf 15033172052) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 9076798001593970114710) (lf 139654554501334)) (node (lf 46732801187861) (lf 101167217918116) (lf 105785658228184424664121374) (lf 3244301)) (node (lf 3394471143134332092428) (lf 1630279) (lf 131407143526599) (lf 3244383)) (node (lf 6644097059) (lf 1695823) (lf 1135039063399416012) (lf 11274977320))))) (node (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 1712335) (lf 62129856929839)) (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 130304007577741) (lf 123159866687688) (lf 1024123)) (node (lf 99516071190675) (lf 507942) (lf 140202833862871) (lf 3293455)) (node (lf 121506840682645) (lf 127008023060679) (lf 9076843046387410583718) (lf 3211631))) (node (node (node (lf 4630683653) (lf 12080242740) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 132505178579145) (lf 140203773485231)) (node (lf 3288604689) (lf 7449600047) (lf 14967070875) (lf 68727664902204)) (node (lf 5838725143) (lf 67074370535450) (lf 436900847076114464) (lf 3326241)) (node (lf 6375858207) (lf 114912455614601) (lf 7047028777) (lf 1105999))) (node (node (node (lf 22541129293829) (lf 16107724912) (lf 22541129293829) (lf 22541129293829)) (lf 127005338443943) (lf 5839151123) (lf 132507192107185)) (node (lf 1812111379) (lf 132503030849709) (lf 68725718556749) (lf 69827176415294)) (node (lf 88520954929301) (lf 17114325167) (lf 843875) (lf 3326257)) (node (lf 18143888220177) (lf 1695949) (lf 7449960547) (lf 13892780056))) (node (node (node (lf 7379382255801213173892) (lf 15033172047) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160329) (lf 47834326425623) (lf 2023603)) (node (lf 29139004465171) (lf 12148170899) (lf 1135030266232520860) (lf 3227907)) (node (lf 10404368998033204142098) (lf 1859779) (lf 59380607778852) (lf 3178833)) (node (lf 15100813469) (lf 7315628109) (lf 8389533805) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 13423181896) (lf 1204359) (lf 1204359)) (lf 29139809902627) (lf 1712209) (lf 69826438324327)) (node (node (lf 1433745) (lf 139652339056726) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 1794139) (lf 1007723)) (node (lf 99516071190661) (lf 4161060886) (lf 140202699579551) (lf 3326229)) (node (lf 990879889489084556) (lf 1646665) (lf 7584161895) (lf 3309935))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 810740302977712260) (lf 132506252353737) (lf 9372026984762097385646)) (node (lf 9731940489) (lf 11745452199) (lf 53332555817045) (lf 139105067180253)) (node (lf 118208171548823) (lf 8389107765) (lf 123710025212065) (lf 3211559)) (node (lf 14966595743) (lf 128107668906181) (lf 7047028777) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 13893173320) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663461) (lf 14698569875) (lf 1085498367919587536)) (node (lf 369309464572100627) (lf 11879686313) (lf 105180088500219139439820828) (lf 140204310257855)) (node (lf 119309428007061) (lf 12819308705) (lf 6913024035) (lf 3350935)) (node (lf 10625473221738958618640) (lf 1794255) (lf 4501501009324950700074) (lf 126454038577176))) (node (node (node (lf 1207006482650996740) (lf 16107044943) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8560118005452542083208) (lf 47834259308566) (lf 1859795)) (node (lf 29139004497941) (lf 4026966052) (lf 69825498701915) (lf 3293443)) (node (lf 119857371906203) (lf 5704851525) (lf 56631493189671) (lf 3227987)) (node (lf 15100813457) (lf 14027432077) (lf 139104396091627) (lf 138548935098396)))) (node (node (node (node (lf 1597603) (lf 14362706006) (lf 1597603) (lf 1597603)) (lf 3557105701) (lf 62128917192777) (lf 110621361578709332567638062)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 6376087635) (lf 16980599003)) (node (lf 810733704834072708) (lf 12416524441) (lf 1843297) (lf 3326231)) (node (lf 2214846491) (lf 468418346611163204) (lf 7047274569) (lf 3219847))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 8265082710607389065360) (lf 62129856946225)) (node (lf 10805715081) (lf 16040452263) (lf 51133398294557) (lf 139105000063196)) (node (lf 18143619768341) (lf 1564735) (lf 123709890961569) (lf 3162411)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 132506789159081) (lf 17046757502))) (node (node (node (lf 9740205143287027277828) (lf 126457259802696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468400752277372964) (lf 51132995510293) (lf 1085497268139327664)) (node (lf 14161191059) (lf 16174686381) (lf 123709890977949) (lf 1148555360443547838)) (node (lf 7969822190145161576596) (lf 12752191664) (lf 7315677253) (lf 3227975)) (node (lf 10805829785) (lf 1925339) (lf 15906726059) (lf 92369446043676))) (node (node (node (lf 95118293049477) (lf 17046683727) (lf 95118293049477) (lf 95118293049477)) (lf 3154468899) (lf 9076798002144061571222) (lf 17114783975)) (node (lf 46732801155093) (lf 101716973740181) (lf 69825364451415) (lf 3211529)) (node (lf 51131384569883) (lf 5704818693) (lf 468430992672604198) (lf 3277149)) (node (lf 2885984291) (lf 14832738445) (lf 139104396091565) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 16912842876) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 101553310987325458780586000) (lf 140203907735783)) (node (node (lf 1140957193) (lf 138554572243056) (lf 1140957193) (lf 1140957193)) (lf 4228243499) (lf 14832853203) (lf 2072701)) (node (lf 47830433718291) (lf 8254890027) (lf 53332555735073) (lf 3277083)) (node (lf 2080595991) (lf 468418346611146760) (lf 7584161865) (lf 1409159))) (node (node (node (lf 1237127) (lf 1597524) (lf 1237127) (lf 1237127)) (lf 6912532515) (lf 5839167571) (lf 508967238012370992)) (node (lf 14027202705) (lf 62125695639569) (lf 53332555767837) (lf 69827243532351)) (node (lf 17593863946260) (lf 8523341871) (lf 1013431976714698912) (lf 3326251)) (node (lf 1318945) (lf 8560262142083443753096) (lf 1925227) (lf 98966247473176))) (node (node (node (lf 110511187370117) (lf 688207) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222823) (lf 414377900465750036) (lf 8188084306)) (node (lf 1220629) (lf 132503030800529) (lf 139103322218653) (lf 3162371)) (node (lf 1269787) (lf 12349472928) (lf 7315431461) (lf 3244363)) (node (lf 10805813401) (lf 6241787981) (lf 1941613) (lf 109961632350236))) (node (node (node (lf 253969) (lf 15435874388) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 123709622509769) (lf 2056315)) (node (lf 46732801122309) (lf 101167217918100) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 88521223397517) (lf 56630687899719) (lf 131407143526567) (lf 3277151)) (node (lf 441375855776923683) (lf 663631) (lf 1080994218401956012) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p2292447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15da4bec2d5058a026a4a0c469073922de16088b70111231e0e4852a91530cb417847018e020222374c5470ae51b96349814d11090fce0da8170864702243b387950dfd0c6e2fd898882f7109c32b414d8d262674336814d10120c444de82fc82cb12fc22d414d933a1a4c2d2884b10f225041ed88770d2a19fc336814d06020bf406f83130faa05ec0b28219104217ec4c682110fe208b40e4897d112d08b60a2813f009a261a0b2c25d02ca095a0bdc99d0d2619b40a682fd06261f5418080df109621e44a088770d2a08b444b817b0dca1fc20bdc1c9120605141bb825502f508b643c884b045905364ce86930b4a212c43c894107b621dc34a820d07e6053418987d50dca1fc4374837702f6225c116c99112f905ee07881c9097e051409f845b04a6028c4c3865d060e07fc18d832302f5053634988a910ba26742d283f30cda0bfc06f82bb049a212c43c89410d2e1a54335866106ae0d7c0d686e50fe208b44638147029a225c2898477097e2732372c8791096263a116c0350226004c11685fb0d7225f41fb81f1011e080a1f9c693041a267433f884b10f225041ed825d04ae0fcc0b2c87706261f5411c8235009a01244c383090676022438086e50dc61d7400280e50886033c0b2865f0a920f121f9c693109621e44a0899d138e083412b823104ba0114454885d0f6e1a5433686690cc20bfc4e189c50bea0fcc1dc83bf139227041c6814d0b060d7c156862c93930e1c4e449c581be1a4c42588791282271c454885d0d7212b41f883b91396223c1c389c4938f0fb41f586b89387267433682ff01be1a4c1068257046222a442e884b10f2250434a89c7118e043444b87f1097e270c4e6c88f139710fc22d49c38d26093443c89c30b6227264bd889c938f1a4c118824d1152217443c89c1138616c44e2c23b1139270e34a86930cd219842dc83870b1618b415682b906ad270634987d5133a19b417f80df111e048c09f8309037e0cdc1ac49a981e226a2454c5a3115126fe20b852a91531a4c1b7899d109621e44a088a9104219b42fd83010d72037c256846091530dbc349884b10f225041ed88770d2a083437485670fe2177c45449bd844a2082374c9ad0aca03ec074865d0a92152c00284590dce12dc374875f8ebe0f124ddc275064926e621f8458936f151c2b049b58a3604fa4d9c36f0b3e159a0d8c0d9036126c607e89af897e26aa4d6c5650cba1172489c36f122526ae1b78460935307244d3c053028926960ef8192933b1a4c425887912822644349899d109621e434a88a991521ae24d1c0df13430834179499f81ee11724cec693106e1fc44cdc32d11712666106899781ee0bca4cac2bb06a9264e0ef86b907f2064a4c8c5fb1041250e2db8656918f231c0f684851285263e410898d9152262e2fd86b88ec31ddc376c3c50dda1d824c4c0790521261e08e8121000a1b8c37287010112261611c8339060d260e1578209050106c60d881709303014c0a0497f8cb2158a4bec6b90d661a5446348df86ae0d7c1a488de92f7165411d825692f308ec2cd825892ef07a416d8975862e0d724b9c5e70d4d1c2e0d780bb0135040600281010dbe1e5438542cb8596026a495c693125525c617082cd013525be219809a8eb702ec156809a8dc31b843ad83c492db197c228856092d7151c2b149698f2e1b8a4b3c6810d4d25961c389290cde161a4b1c5c10b8e15824b0c1b5094e144a4afc43f08d925761cd80a5072d256e07b82f092b31a34192494b859e252a4abc33d061125560f6835e924b0c444924953870e11f24a8c75d0789253e2e6832a929b141c33c86d69297087c13449498cd611da4a3c4bd08c11bce3798764928b13cc3634943884a150a4a0c6950d2e0f6249fc359127b0d1c1a4809a927709c41008272927312f4295493784460c0249ac22305f924ce2ef84ad0d6124c616985f70cad24be11282d304e524b61f983f10d6124ae30f86d492530e1c33d8478924f1a1c3544925859e089413949238a8e16442b249218032247e1b083630775247615581ad0135246e164809a9233088417e491785ca0bf248ac5f70d650fa61de83bb07d20dea489c43f08b9244633c8476921f1c4438dc7970e352436173890b820e0bfa484c2cf044a0c441344907859e0b7440e490584f21ce43974903897e118239cc7970e71240618b82cf04d120fe41f801891ff1eac430809a91fb19e436948fb85ba195247cc33d0d8d182e305860311ef02241e287010f2e1d7247ac6930d6523ce0af832691e3177c35948ef89961aa2476c10d031923ae2cc88568deb022402c86ff0f2a1bd2474c4ad0d49239e3ac870981121bcc38448e5898a1492471c07501812386104824a91bf078c04d48dd85ae0d6a46dc1db03de026a46cc21705dd080e148828d04060a0246bc4350a7d235603a829091a70c441ab48d18012004c11648cf800a022437187970e01233600288cb8dd21b9a225c44b08f9232608c8308918f135426d83d8918b037c18048c386ea230600283c50dce1e4c3af48bf8d0e1a9a45ec31706bd22ee0938308917303f417848b78dfe1e543a048b5844a0bf2459c1e503aa026a458c1e706b522be1b7845887ab0f5400c48ad84760c1a455c12308dd22a626c84e107b1229e120860b0ae9130e20984c30a5522962ce85911131) (q (ReplayFast.packedGroup 6 0x1f063cc87c08f531e843ee479b8f5620fa3cbc7ad0f2d1e563d887948f271e6c3c9478d8f6e1e323c5c79d0f151e0e3cf87828f031e943c043d98f520f623a7c7a70e9d0d8e02183628f470104470438d88120e321c4c40907110e2e204838a8ee31ea43b8438588020e121c1c40107050e06200838087b31e8c1ec4017802e0f62006c00d07b1005600a83d88033211c00c480d908600623fbc84900311f063e080188fbb208c00c4797908200623cac84500311e4e3ee80188f1b212c00c478b8fee00623c1c80d00311e0641c80188ee320f400c474f907600621e9c3d300310d8e1b1801886cb0d9400c43c9879200621b0c36100310d9e1b380188de31d3c378474d8e9e1d323a3c74f0e8d1cfe3a7873e8e6b1d3c39a47278e9e1c9a390c74f0e411c5e3a787168e1f1d3c38746fb8e9e1bea1e2c783078902263c18088800b1e0c002476f8f061e02375c78d0dd51d8e3c6878a88931e4c22447318f261cc2395c7930e551c4e3c987128eaf1e4c3ab47538f2e2542371c7970dc51d2e3cb87528e6f1e5c3a546ff8f2a1bfa38cc7950e6d1c1e3ca871888931dbc22447038ee211221e2c7630789022638380888dff1bfc04446ef8e060222002c6ef00091bae37580048de31bc4002491b807e246a48fca1314311d76202875c87d3247c1f449658cf625924c9c4e11325281e2db8a0692d716444b5493785ca24da30bc4050c2d10861ff84208c2b101430a4619880a186227fc40309fd13ee20184fa89fb100c27e441f87fe107a211c3ff08451d6e206875a8e17102c385493585ca24d2034c03d00d1019e01e80668873101c21c4437880e10da21dc407087504ce01f813291c30abc470462b881a18aa124c0410491092e020824a8a27102c289462d881a18b2317c40d0c5d145620585148a23102c288438d86c60e321c4c363071118c6206863087170d8c1c5414b807a052a4b0c40b12c111ee49e85090db211ec29f48b18c6622c419b88ad060e1b1411c85c70eb9173653685cc9537182454cc5470ae92a5e4e286a8952b141c29e45cd865e22e43f085cc952719ec1c38580952310fc547c12308d9273e1c389ce951b170436147058e0a02224b4c129000a25a43884a8b8d0228143628307061222b427985c1047204a430a87170e9e1e42544c4430cbd2a1e091830a8dc71b8c0024a85865e0bba541c92710ce28b2540c05b04d129fe1b7839a94fb18243624a6d94da0d6a53dc23b04b10efe2dc83be94f318ec3208605057e23da53bc6010ae929d625e86a494db289453648f391e60632539c36f072d29c6343832f0d4d29be1b7856694db0cdc4de80df031a057c343832f064d1bce12183c50de61cd248ec0df137902ee05d891c94d712f43544a6986660bc2516c4c7096a0cbc17880ff01d6114c19786870cbe1a9c17781f90b8623023b2c507085e11fc29d46e7897a28b44e446498a1214fc32486d88b9b0cbc34382f1124e114c2e6865e858f0b64163809a8b9b26f407580ff065e0bbc0fc80050dce1e4c38e86f10e9e1d9434384b5098e29a41e2833b0b9a059c19448e380c2238a534c32f0d0e0c241928327137a0bbc0fb80cb033e03fc465c167000a232c38e475d878a18543ae87970f0d299e250849d0dad29961fa83f70519298e0d8815694c301940ae4a5f8d021a9252ec5e70d49296e10b87ba94b30fac1fa865294af0cbc46c4a5586320d7a529c43f088604a2528ca2908b1293e30f86508e471c8c0444a4d8f5a13ac23a41cf8112073c391c6ff0f2a1c8a525c6010ca1292607b89bc948f023c046834a948b189436a4a43866e0c2223dc40f0c0218fa23ac4750cca11ea520c67b070e11ea51fc119008a0552382c78d0e0928f6106829091c710cc4714a3b85ae0d7a511c5f90ca5286650c8a2286f70d841bd4a398b62187c32a4a37837e0d6a51ac61d0be2194a46dc52f03de236c49e86230db128ce07b845a946324f404d82c506b528be07b89ca929319e4283847f12921b5a516c65b0d4928ae2ab865e9453197422a8564944f0ccc45c4a25895a249a511c6550cae0fd42e883d8944306dc04d4a1f893e127423943f187e20fac1da491b86b20d7c0db891a943b103420587fb10da1b6450dc337115923ae47585af0b2e200a50cc36106c60ed2475c8eb0ff1285e3ce85af0f49285607e89ca8db70b6c48d46d98db6198436c4a13881a101c32a4a118d52283e32d845889d310fc237448780ca121a273c4e90796139a506c6810d51282e08c8476941304642758476940f0b7c0318270888b1114276846a940b1a043634a0380ea07740c946df8f2a1b7c0024a01852e18f24ffc1bf0a5527f619986ac93f7048c0a049f980ca09c24fbc4bd124d27d608e81408df31e4c37c49f38d5a1a94176897e93e312f44f7c6870d4927b633b861f0b0127ae33b85530ce927a61678356829702dc015814b00cd279e1fb807a93cb1a1c26286a893c70c4418149e18eca0f124efc0ef05e1277610b85a104b9276e07788a893b310641ce43ab88ee0eac23e4927865e249a4ebc66f0b15275641b80f71109274e07b814493a30dbc22e49cf80ca0eea4e6c54d0a9e23024e4c4bd08b5271632d845a9387048408e88ce9383085c17949bd865e0bc24dbc36f136d267620b839e93230464275847c931f048c184498d86fe) (ReplayFast.packedGroup 6 0xcdc184830717722862422c08d00ea064c55782fb07960f5c422447b88f628c25d1cb1517452efe283853e977b0e042bb4b0180a62c025ddc5090a06026c03a8aae9773012410c825c976f09740fa825a976b072409f4bb396f22a925d8c33d0d892ebe03c83fa930f1bbc4c38bad84720c2a5abc33d16ad2eae0908ba986760c22594cb17165217a43a94ba781ca046c09f4ba390e62e9c58b825704ba01345d185e90ea608e43804ba790e608641088ba50c821074439863d0c82104c5bb844301ca116c28f822c974b17a42f0855f13c21bc422180e508b90c8e31e8641054a0c8c20f4ba38c7a2ca41528700974321d400b800d002a1f72555caab154721845518814959b01d449e4ab1809a2a92411c86110452aae55887c715561ef2554c6970d2a1f1c0068aa895632b345584b9f885214fa5cec04d038e0512558cab10d712b3e5678b9b8bee17ec5cc4ab18d6a1a5434b8ab1159d2e664388017001a005400c4b41885e14fa566cb8f1682037c07b80f101ea2b343ed86b903260fe45cbc6b517271a5434b8ac6959b037c2d5868d16721ad43368301041a255c552813915992d062d5868d16722cc45968b470e021c243c28b930b562d1c3468b3116722cb45a0870097272d5c19b86b90bbe2e4c5cac2bb06b52d5e59c86c70d8a2d0c27d8605087e2d5a5c9c7090eda1c0434686410c7a2da420f8605134e1d4c0b1872294f32cb453c4b91901617ec2f98ac6971f053435a4b8d868a0d0c3804b8b846a0c2c09c825a971308442b14b87834604fa554c7c70d2a1a5c5544b85883a18fa5c1c1cb0a552bbe3208aef083a1c025c0c2231312005a5bfc12912ad2df65a1845b16f72d4c3bb4b7984ae007c12d4b778dc6233438086070ebd2dd62e5832a96e71a3459c8aa496e312bc2924b6f8a9e15da5b6c4f10a492dae1ff84050c7d2da61ef83dd08c12d9e0fd825696cb01240a24b6386ca0d9c33a4b61857a0a8c15382570abe18f23a6c74d0669253e4a7865e907b20f44f0427787ca1182119c277046607fa5afc2a716bb0a941834b5b8472096a5acc0490052097259fcb150e022cfc32d868f16af2d4c3a94b3f8e0216ac59f4b55882612ec2904b5388b60f8c22e47778dda1ddc2684b2d809a05140538ad9168e16ac596825c8e5f1b8c3974b2d8d1a2cb45a8c77b169d2b0e0b3849b8d1a2ce419e88ad1585058e2208163096e2d0c24d4b4f8d1a0cf44c786c7169b2d0c27d4a7994f205140248aa494f32c545a3868d16722cc4380871b0dfe1d242d582eb039229e42218167066a2a3619e832694f32c5459c845b0976147c28d8a79151a1d4a5a5c2bb04ad2d263bd84fa968f1a340ce8b11027d2d160d2813e96871104248845a96832cfc07280f516661b8a59fcb15164d2cde0e68b36967b110425784ef09352cee24c8b3a96231a340d28b10833b066c0ce86c68e471c8c0e84b3b8196232a59cc40508061b0a59bc04d057e10740564b358d1a13d45884b338422152c514865e95df190431e841315dd2cc6346833f165f18343624b27965a2c5c59389ac965b084410c86e308862cae32f855b08b92ca658b8567164f0dd43a94b1d8ff62c72592c6950d6d2c8e3008582964308ac1814b1f8bd21d7a58ec00d002e00543c54b1b8c121b0a58cc0d302292c5e2f085490ac52c5622084af08b52c4e30285e10c792c461a086c6961f01140a24823801a208a586c4b708b52c2e2c5886c961310fc0b24aa7801a2a9a558c5f70be617ec35a88710d2e2ac400a801700312c1e21086e10ecd2c1621186f10ed92b1e4148ac6960717443154b0186de0e7a0b2c0f102c92bfe346894495fb1a3453e4afb8b02161c15b862c95f303ac07f88c095ef0ab43154af586de1592579c4af09762782578c40f0a7d104620c841115b52bbe302875295db0df41cb4aeb8dde1d5c1c14ae984761654573c5470aed2b962d38ae386de26b2570c5f70d712b7e04487050e7a1c7c56ec27902ce0caa56dc4ef09ea23da56cc04d15af07340a249d793ae11f256ac145027e01344e14ad380920962568c443023a033a551cab115452b3e409881d0bea2ab60068aac959b0afc12e4acb8886116a564c8290d721ad42f785f50d2e2b1e00b8015001a1ea239bc1c9038a073419a87370e012b1611c830695871a34362832b0542172c044878f0c292b0649a87dc957f0b943ee4abd86e20e7a555cab115552aee173810905fd2ae608c8956956f104c47b4a7f8b4e29fa55ac5cb1567001439e827895631ad435c86950d2e17ec0064aaf8326063c0848170955b005400b8782921f032c0b3890f02512a9619e8aa512ad2aae35a86b90d2a1a5c2fd8aa9802e00543e04aa7802e00543c94aa594320c1a551c6b50d721a5434b85fb1047005c4114a1984722862550c4eb0a492a7e3bf84fa953b263c548833709d61b5a536c4991195286611a89c294270dc423048e78802239c1c24975811a0b8a4a8c5a51001238643388ce909718942a885dc90931d3c4674847859e25d2422c5fd0521210e23a84770cf60e2a420c0610866030241fc5490cbd1c0e27784f313c21bb4381883d8de220ee2a5865e9073179c4024663842e1f5a2c2c5850cc61622411c0150f35203646685ed0ebd1fde14682890be2005c006822e80331ecc00c47af8f5e20323eec7b50fed))) (q (q (ReplayFast.packedGroup 6 0x3d422b8bd5174615841ff8401080a100c43788110a8e0e5c3618b2c832f1c945bf811f010601343af8145119a029c2218b2b04b9047e5bf81971672047a0cbcbab032e23dc53c83fd0f4e219c43787e110ee235e46e8347127a2eec46b4197810e065a5f7c8f714f2219c4378b2d90ee213443582d7085e28e23b4c5490ac1065e19c898682371a1c35284c7096a2fbc08d80e501ea1da4596411b8ed21a1c35284c7096a12f43538331032e046a5f8c65d0aed2fbe3b486870d4a131c25a84bd0d4e0cc408d8549032e115c2b04bed8c3a1a643694beb809a11840a2855f014e09725f4cbe901ca03d446682338422152c1194be988b611845bf865d0886157c11988cc97cf0e5c4264be58ebe152c4664be385ae1732506c4bd14192ece182825a965f1d4c5c68b2f11ed2dfe1bb821913592a2e0628a8a96eb1f1423089cb08b60f9422189e10e2e2dfa5b3c32f0d0e26f417789270d4e038c079820f07ce0014466873d0ebe12541948327053e09e2561c6870e4f178c35346118e4e037c07280f50326063403a807700f2057c59885df10521e8441386f103e61ea40b68169002a25f404d827d0516083430883410e12013415f8bb68c231b14195863716cd020659a86870d462ec42e0833d0d8e13bc3088081009a0734295841501561d7411d825a8c230cf42e0885f0c2202243c788ad0c29184642f8ac289372cd442f86870d4e1a9419884c109621f9430889e10e7e2dd406f818d02be0cf424d83070656020411a827896eb2cd442f8ad90e120cfc3628ac3854a0a6c5d946118fca184406f818d02be0cf45ba86c48c23184459a885f15b21c1438f8957023a2b0a5f0c9e116661bc25efc33d06552f764378bd897b70b0c12d4bd9966623343af8bd7888228ac22c4bd590ce2e8e3af872511992d1e38d81668e4f1d4c5d141d18882116208fc7530ef627843938b4711ee074419f813f028a1b1c02484fb087e047c41e4bd38a9225b2308c33f0c221b1256fcb3112ae0cf409c8b11023a1b1c248876115be0f7c15f80ac97872f0c5ad8bd1838a04840a14bcf904605b449b879a96b72f0c47b82bd16b52f3630286c48ec31d842674bcb9662217c5a38bc7169e1c8a5e4c85f0d0e2b6439286a5098212c45e48bc7038a147c47b82bd0c812f1e0a28049178d2f263928ad910be2c5c10c8bc7038a147c31d864116ee09544fa4bc790be08b25e2c305064d2f0e0268049130e0cec19c88f697831fa408481110f5d2e8e5a38b509717014c1ce4b8992ae20825acc4c716af17ac3524b4f857e02a43204253857a1c8c0cd81990282094c1864b3f87fe100c2904b2d93c21bc411a8b8b060e0c2c15e82bf034623da55ec259155704e418546078346067c19541978e4a181c15e82bf0e4606640cb8141009209542b18b170cba033c41e4981867a0c1a08dc6870bce1a9425e84b5098e046c3b4c3ff080a18ea08dc7250236039407a84570ac21524460411b82361c962a58b888c0f190431e80a90c0e06640cb89810282107c024876b119a110c067460783a21c8c39286070ea5046e4d3813f028a0124026811b057a09542b18b170cba23dc5d3883c8237190431e841f0ed61da43b388cd0ea6046c30386fe94f3204447b49538002201c35c86b50d2a1a5c58e85fb0fe51d3633d895289f3180c2b940018b4a000203fc43f1155000655587d3110613e4000874d106a03dc03f474d8e9a01fe5a3807e8e9b0bac346863310e6037c07880f50fde06340af833d154a0cac45686c5064e02043a685cb0f22185203fc68d0c6621cc19e89570d8e0c1c08e84eb046a01fc0268ad9028a22545a880a7015214fc3718b59085e0e7c42d407f867a0c1c11c82350d1a1b1c5a18957023a126c4e187010e0a012438d877f028a059c0e48b4e80031f4c3da887510e629e4000807f032a25c4557835b01ea0cdc4c34a79903e1cde16b8a548003228c3da887510e6000407280f50e6e225453c809d009a073449e814306b6048c15d8971111a096c287823b0db2187c44d4a79930e0cdc19c835b0dde0aec5c588cc8003228c31988730e6e225456c800105760d6c19b8307052e1bfc3a0c74105851cde3da88750c920cdc49e898f11ae141c446464986b619244b8400185d621cc58a8ad914f200040248b5916f205140a08b5b08ba240c18287010cb61cdc38d8167064d29e64398ad9130e0cdc1ad82d7103d261e1838a19061113e63e98883113e261c3468a7906822c4459a819d0d8e22540a184eb09f2014c29e888d08fe216a53cca79106a2a5607b89c094f321cc53c80df01e203d43f7818d02be2a5415f8aa4952b03c407a80e505d62cc43468b1316661b7c00287490e7a0cd413c832894f321cc5988b2d0e0a1dfc380868d16ae21cc53c49878fa6220c4518a9501be03c43f78193157a2eac4c34abd8f6a21d415d835b159a207a4c3c0f7106a03c43f780df032601ac07a80e5113e1ed443a8873171623344c3809d009a2cdc49e825d04b622541ad820d047611ec171889b055a19dc36a866d06012a563e98a95155f048409f819b06112a5644f87d311062abc15f82bd0576228c4398b3f06b6225419b8307131e0c24129888d14322a54283847f0a7e216c2078abc955f220c3e9889f11462e8c44a889f0fa61ed443a8873103e11ec04e82d506b6) (ReplayFast.packedGroup 6 0x11cc0dc80d102652e8e3448ba2978710fc2354b1f8bc22c7a5ddc25b008a056a5d1c68b11ed2dd61b6839696cf19742b94b5b8aa219d25a8c68b0d852ade20e8ab6969f0aec31f4af9895e12ec57c4b47882e16b431f4b2d89e61482595c3470c552c9e33586b29603078c578c2db06bd2b7e34a86b2959b1a5c35a4843823213ac421471586160c1c37581a30e2a04a254bc2b5056e1b52545c43f088615dc3718755070129e610d82f285970b7c1654a2d87021d5c3af4a238bc223024a7c1ab026524e602480ed02891d2e1bc874b0ded23be16c842d1445237e335847291af189c36a48d5856e0922458c36f0b4e209e2b0865d08b11f1625a86a88f571f6455d87828c0f1fac08886068f1304241804773883a073449c45c78b8e197a305c6410c7a1074209860a8e6f0cf457f4727867a22b2387c53f076214f2383c33b06721bba001c5a50005184644b885d111e10bc23f85428c0f1fac0848794899f132c54b449b881e2c0223dc2d511a9049e221845c810301d40c9400392a6000c04087c90f8a1efc51689268103000c4a986870102217c415832f024e22045b384cf0d4d049e42f832f0d0e1c9c5b3408192a6000c040895b024e20cc39b880a824f256c34386a9097a131c25a808310521e8435385e31016049c41b831904a70d641af82d51279049e3ed880b104e18444f0408192a6000c197880b01021cdc419408181060cbc3ed88290f42209c405868716b20c641ac835f17560cdc16a897d127a06cc41b818d0d8e1b1406f860516862d6c3a98ad916a1000e4a980030f8a1f243438081023e1f4404186a90d4e12f425a84c70f9a049c4f0872104a60c9c18480cb033e059a129c7c70f320cdc19e86490fa9049e34385c5064a126c3de411f8d0e25ca040c7c70f8a1f243cc868706621ef43dc898501021f4416b835b066e0c24456811f0d46179409387cd11ae1f5436386c5162213ac30a8b410a7a1e243c887c309161d5c3848463070a0dbc4ae41278f7a1f4416b835b066e0c24343819717ae049a0cbc199034a1492093c7bd0fa20b5c1ad8337061226143e281270faa2a2c5ba41278f8e1f143cc893d013a17b447b411f8f8e1e6416b835b066e0c243e286870d4a29d425a84c70f9a235c3ea86c711622c4432f8a89087e04a427d87170f0902062f386870f7a2d644c283310f8a1a943928a75096a1f340408309024e2784390873f04f20cac303811e824f1f1c3cc8081024e065c04e82bf0c7a11ec30287d4832f1f1438282530e3e114c0628196824f181c58881270b961f543e5863b0a0e2bc2129c7c5164e1c0208fc0cb02cd02063e38799066e0cf41ad87d505760b5423d400392a6000c08f870701be094c44087ab10c21a1c4c280810d520cc440a87e505ae064c0c6835b00ea057c19b893d060e22b41958885046a171413c86c502eb1ce43c386148103220438380df04a61a1c351808110fa1c3c193815f02ea06343f2470f8f56218419b833d0c922212040c88104a61a8c26783e70e0e037c42f82eb0d0e020426284b1009a07343f289e102860634387811d02be040c1938025060a0962383c2530e0e177c440885f0f5621843438bab130a1dcc3548331102a0b5c46e833706120c1c456811d046a17945e38723014e04ec04e825d127a0834442828b0d8e1b1413a861506561e1c24c8b468ee7217c34386a307ce133c3b9804d173a05040a28761014e12545e2825a8ee726145d5887d10be237c47b84b90e451c1e56c808184a6177c44087ab10c21a1c5d589850e0e1aa41988081102a1f9444282d706b60d7c49e807503261d8e17d82908e0f217c35183e7096223dc267c6870b8a0c9440a849b866e2372129c8810f56218434386a70d4a0cc440a87e505ae2eac1ad8337131e0c2418388ad023a08d411c825301be064c03a893d110a126c36386c5099e1c1a129c33710be1eac430868704a6133c5e38723013a24f444286c70d8a1c1e24884fb0c2a1d8c3bf44cf87860f0426787750ee61124383819684a71a1c2588ad90982094c47b411f8bce047a46fc85f028a04fc02480530232048c552898710a221ec4428337129121160268b4f02891f86024814084a71bbc38284490e3e065e0b3894e823f21843d586870d4e205419887e50d4a217c392811f01be064c0c6806b00ea01dc03c8bcf0b7e065c43e825306b60aec4be8641036a2bc2129c85f0f56218419b893d0612221409b8ade832f12c42608b371785047e39288610f561a1c353881506621f94319885f0d3e2f2443e8bcb110a2f1c5a7825308f6023c16a884511bd046e08881090f35000e4a9811b0bce000a042c5c30cbd000e041811b0d0e17942f6800301be039407a808517ba047c59c83fd0f4e1f8459f881110ce21dc3248acd0325047e04180030d0e046c04280f50bda03942f28bd8810f0a9414d8256810b037c2f685e50d0e1a8c25a808510de1f84408818d11ba057c19b8326810b03d40728be081071a1c19888ee8007046c2f685e50d0e000c22d846117d61974220836f010610042028085010e2cfc59c857317dd020e22d844117d61d7c5f48bab11ed000e08d85ed0bca1a1c25e84b50006020c08f400396fe1d7c001811f119a01344fa4003800608444d684511079046e34386a70d4a0cc425e84b5098e046c5e9819701ca)) (q (ReplayFast.packedGroup 6 0x21e419e868d19f21b1c43284f310d233845538d1393362182683c875049a341a688c1df06a9343e25689cb10c134360e485249a1703ac1784d09849a000a683c69314393416087830283ff152c0ff4d0384120922680ccf9131e2192674c0570df21bba50ecce9143933fe11d830c99fb037c67dc20d13c533d611380310521339611289e290e333944388407081a33d2585c6610cd21024206823104762c2a233c4670aed33e6204840b081a22b4183830910da08c408c89d699ef0934204840b081a33dc43c86d919f2287267bc4090816103419e898112ae2bfc4568231023221944eb886c97d70a5c12c494589e625145f5852499eb33d43294ce5879e0f445678ce499df046423e4ce599ca21d4204840b081a33dc67788790db233e633b8337189a0c1c33482310b1533be2ef86810d4a218425683cf07a2101c20583c714ea132c677886899ef0934436823b143a260443c4cf585ae204a679c21704b130a6614875e99cb21c440987fb0bbe0b4c20684070caa16cc672886c99e303141854cef954e33b60f3853e99d704741854ce98cee31324ebc67b13ad339e1e783d1078e07b40ef8869098a2a9a672c5b7109e26dc4304ce389c2136400b4ce183ce137c29f4cdf895a28cc4304cdd86222462317c2b90c5d336e2d2880499b304341814cd7896a230266ac2171061334e2d0821906ee330a668c5a50ff9333e1b7885a941328243634ccd81d61b8a665c28d051233262ef820d0ac5331e4028217106533162fd85f3002d1fde14685f90fed330e2f3856699831acc1fa86b493b301444ec4c3381ee29e461982f2997f03d45bf4cbd81ca2b2a65dc6350c1a14ac29081cd15b532e634584ef0d8618d42904cb7897a2f2461e8563196b037c659c20d060532c626f8b8e995f10f422d4cad919a2fba1f6c65507da19423b1c38b08f906060c0876299570ac41444ca98b46329e1b78c36994b187436c4ca38d8e0a9c3614ca1809a050a64fc0890f1d32761af835905c224f264dc2dd06bd28862f786b2817300f41af8359055602e45104c998bda1304356469d96c60f541e9869c992f085410788cc992b19dc2c285810cd2154c5f982489927088c11587dc964708c45914c918bf217c45d04c8f8cce3236086831305fd322e0268c0896571a6c5954ad181ca2b425b5c04100861612381c4030e052cbe59c8b2e86472dac191460b96d6182a5bec40316f92a2e32e8a8a96ef10145bb4b618b422d82208c40308212cae1eb8b2a97af10145eb4ab787fe2ada0b1c69102c52b6e2018ada945b100c5164bd580162f52644c87711ed0006126800093cb0cc44f247c58d0a1f124dbc593136d1e261738788967b1a2c59e4c218b6230825cdc5f31735212e34c884a955b204c556438d80860e321c5c0430715321e0af8183065609d41464c7f90f2003463f44f98882110c378875913c20e0427c4c85895a116257ac5470b262bd2641c5f30d652ed60918bb4990308ec5434c7f90f2005c00a878c98fb17cc35c4b6796ce11ba540c2db150128b627984ef145930ce1098c328713010c1c44c7b89c21ae202dc2db00b609ca63cc35706b20b2460e4c7781e226ba573c59315cd26362c98547131931d661c8bee98e710641cf4c7186da0dcc4604c6f86be0d5c1a38c1c98bb0f3462e4c6d844208a41b24c6b839213142954c69844e09ca5f8cbf108dd319e34386aa98cb207c631c32f101531863408a7c98bf0884114878c92330b9448c4c5d87ae139262dc5e712cd316625686b498af0cf457e4c55868e188c36a458f8bce163a629cb8d0e0213d4363458f8a8e163c2b14c518bce297a627c5e714e93136206840b0da5312e03282729893018c13943a98b060ea42c5402f805e0dea623c4cb139531160048013045d310e07e80ef0f912a9e3f18aa68b1319ec2da83870b11082e15882b50415310604b8c3f81320d2a485c2e70626242a255c3d30f2e0d8c01f867908950ba600b82e8889f113c06984aa85d3005400683d905d22d8a603cc07061530f64e286a49877085c07182f298731a0c2f286a6986f117461ac65d0ac130ce2af8ba508821172259c4b309de1492618c6890cbd2f962a48be4985b0ccc4ef4bf38cee30b225cc4b917e530be19982ee92ab0c5c16789549257177c3a8c4ad0d711b7e3498c130cee24ac4b8834712dd0de636f875106f130b631483470da930ae0ae81ab02b130a607388cc984f039c1784c2584262332611c6930d6930760f18c1c9843186c2a88a92983f0b74188826a983b074c04d4c1b831a062c1fb807c92df28e4609896e9497173c2db8a4a9833016460bc0a3014a190260ac1df11792cae24e8a6716561b4a609c61f0cee1b4c0dd86d4982302940508528981f0dfc2354c0d81e2272a605c2d30ca130260e68142919f08e411a88ce980f09440a04c05837204ca601c43d08b1300625e852497ff179410888c097fb048c1bf84e897f705045fcc0e501ea1b8a5fbc0e502812ece5d9814297eb12c45f9c6850d512fbe35486a707ce12c43af4beb866e06fc1aa4be981c60bc25f0c4ad08b52f7610b856697b3168410b825697af183430288f684df00ac01a826e97ab089c03b829117a70a242eb828091cb07244724bcf887a27225e5c58f0c121ba254dc58f15352f2632c86a4978f105c2944bc588f2) (ReplayFast.packedGroup 6 0x358608780189abf043c5904d23846a348a6aec23b1531356e1be85769ab30fa401c83ba9a8b08646a24d5796f2015a6aac23b1319354e40983829aa31a045ac8bd69a9f0f9c2b348d58b0e160410088d49a9b08c44c04d4b8be6005400687809a77029c69d4d4984560c026a3c307061204944674d4586ee15926a1c36f101d350632f86bd0ae90eb61d6838a9a7f037c6574d3d81be272a0acc03d02b134ee055852896e313bc5b8496192c2144c24e818c9a731e1c30b4d37888e03142374d35844208a43d74d338f3624d440a4d3189c231fa662c03d198934be2fa8ac69a5b0ff40d9818a9a57088c694c22b0f5d349e25f8a149a4b042c3d44d23818a0402690cc9705dd2bae2008aea9a3f1a343624af9842e0dbc2b28d1d15ca15242a58af89a3b0dbc52889aa990b321435b4069811a06b40a9802d00d1346e651875d0d85346601680390771345e10986e280ab0e6c4ae805492ef25dc680cd010dad26564ca825a99c7003400b8ce29a2b1a6434d80169a27143c36b4a458d322912687c0b902b93406287809a8dbb1a6c28586dc99db07a40eb809a981716cc6054ce78d36142c3694ce3802a1f0243ac7d710ea1fca471c8190be62c2a0eec2d903ba238a670c3370c02337e27586d8998b018404d4cad92b621fa64ec0f7110131e64ad888498df0cbc44d4c4d865e220a620c59d0b46216261fc4d90d6930a62268674983b005400c4c0588fe15025c1c32d0fdd2e060068015002e1e5a585c015001a005c3d74a318842148250ec015002e00343ca497d870e187c2d88c9492e3187c2d8864e92df005c3c0494191ce0e6a49fc5af0b56216249ec03f008611e248dc87d09be1f9246dc89709be1fc2459c6b50be613644114879893a1b4a43ac4d90be62c72438c1a30285112e285844a90db08041244869842e1fca432cc0508e52186295849109fd000e0018ce28173000c05c46db80061b6a427c00319891fde00187f6908b000c6374829800632723fdc00318f10ba600182e88fc7000c4b747c78006307236fc0030dbd094e00182528597000c165477180062e02324c0030c910036001800c802b000c00a46b1800625f200bc003002d02ee00180ba8cfb000c51845e3800624f2243c00311b51036001891a858f000c163440b800625c2204c003127d026e001809a880f000c45943fd8316064c251817087bf178447b43cf865e25ca1e3c5a10ac5097e29283df0a5105461b483b8812f1a3419340038bc621d400183cf078e054419b809710f21a4c626867910ca263c3e3831704be0c2408c8861087e1ad425684e508b6077c06f8153090e055a1e8c41d1705099635d834a812f025c0a886bb187d097e2f188750816101c67087e30ee20ff441484ad108905463fd81510f8e198433385e310ea1acc35a82651052097c33d886d0f8e213c43c887119be196c5858a7c84bf198443286b104be21a2132c8710c66000c1e883c7062222d42ff425f909e21e443284f30cc2178c43a80030812103435a84ad0a4a06fc1ac835b04ca097c2c2867c8d63178c43a840b080e33843f188710c66000c1e883c70d6217fc16788d30d6a20a40778d0e8d63178c43a86b11a1e03c4430484f8816103436c4845942a2182409c6f10eb11fee3fd88710812102c2068b0b02a21f1c4c7830910ca046423e8c410cd621b436e8afd10f10546585830902321dc44148003062e204c17880df108a0d64438800300ca213c2d480450232102420581bf03da05444348475082e2f1c4a0886490271dc44148003065a1f8c40988ed83be211a422c7711052000c18b815303be344c3f1477180060c5c3b847fb84621fea3b8ccdd12161dc41148d048ff72c2c183472d826611f2386c0e301e61bc22f1c8610d0e21c404187e314ba101c20584ad097a33b4434458f859e17321fec407081607b429f43298bc62cba0fbc0050e5a0872001c0030ff505fe0338268813317ac356400383ee20a450e8871013209341e783d1078e1a1c0bf8331154e179c35284ad10c229d4001886883ef2874343832f013221c450e83fd079e0f441e386a70bd6178c4de82ef124e037c1078215095a07dc553818d19ce079c3e3886901c632b20fbca1d07fa12e4614400383ce23b4001417f943a21c42f388bf143905be2f584cd0d59040e2658a5e813302640af83cf012e05c40618103121620a2081ca1d0d0e21c419789bd06520c9c56182ef004a07dc14f8ab28133287443886870bce23a4081887907a2026404b83cf02e2004c1408a1d02de21c42d5869f049a18cc20483c7081a179c2fe881302fe08342c7856310da151433b82490b15040e1e88099012e0f3c0b880130502030c0b78173143a1a1c43885ab0f8e057c34f8633078e2cc468088130bfa179c39286a5095a05fc1068b1719860f8c08188450e1a233465f88608e1b21c459883fd0ebe1bbc2488b11033a0d040d44103804e115c375870d020505fe126828f02fe000a680ca1d0d0e21c419789bd06520bbc56180f303ee2aca67cc8cf061533de2658c3c98831024205840d13ad287650e8cf710d12c2e205840d066e0cf436c8878943b09344308b0b143a21e4620833d03da34043e34c418d7633e4414833d188234041ac83130f8d2c2e43a8b0b13020532683c23b153533e643a83cf07a2101c20583c71a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x7d455a4147828e03444a748d78d32235a5c1ce3b065e2e0a71dc83506621f6a71cc0511c6f0afc12d4843867a210a5d8c68d176138d61c1812509d138ce343865e9813013c6044e31824610fc2378a910616263c11a823b0472069c5758383009a2fec3aa4e2f975633e2716c5a7197e363457280e51c35284e07a8a12925b166c49646bd8d7a197a670c0a10e452d9e091898f16ce33842384e2b857e0af447b4d9b8d06366a2a6c4330ca90d060468509194a0b8a0d0c341064e068436340718c061532004c0090bc601c46964e298b3a330a19fc33f064a0a8436246378c6e25ea6a9c3cb07ae17fa5d1c43f12be13dc3af88c10eae04941c1846e92bf10fc4af846b024a354a364c6c30d920a645d14e2786de168c4d680eb01fe386c68e4159807e05625adc69916b5376619d8dd89c4b085c12e4871833621c264fc405193e185a459c6b711661aca5eac12311190b4604782d117a913f62378471092e13f2612c21b1849388e08881090f193886101807501351eae08887aa9c3f2b3c3594e1b897612bc22b8de6995732ac70d86d49c3b07f40fa8562995701dc6558bd49c3701dc5ea82b30511386626e84d707b131b61128e1918d91e163c284fc85970b2c1698e19801e001c0088782959f2e6c56785ef1039385e07b8c33186d385611f81f697932f242b143c78cb20f1a709c4ad1879129625285149c230ddc4604e0f870613a2706c3770ac1382e0788c469a97203c2fd8d4a9c1310cc4a14e07817602dc1384b7b8d1e1a445bd4d7f897635fa702cb0b0bde224a499c5a306de329c49984609c07018c1dc4e018a1a1b5a211c39b073a0dac2114c05885e141c6024dbf813a01625cfc6d30c3a36fc26e8b9e82a301140a84df39be61ad26ffcac7093a1ad26fec1650fd937ee36a86b514ce37e666086b30ba236fa315c5d9056618aa6fbcc59139536fe1ec8dbe9beb110422d4df3929a19e46608a6709c936fe00a8dbe9b971fbc26e88949927324c18142d9885a0b646e54b8783362e1a60ec7c51181252634c869b001a345460e44078a0e1b64203861f007e1d8a203c42909ba1b6429f8623080d1d8e28386610cd625243b14d919b220c0a6f8c4011786218a6f1c2cb1bc535260888d489bdf037c08889cb0f2d37b6342865e9bd713ac5484099898e02626f4c0a313a5379e5f285649bcb1a0459c4de380c603026f0c5ef154d377e22b865f0aae1a925ffc1d117ca15945ff85609bbb168c1b78ca70d4611826b0cd61103924be18a85b7125d376e41883871059358618a8225126a24346b0830283a312d40e84dd9834a0c226ebc36f1bab168c53782ed186d1d462ef8a290ea211626e9c00f000e1f02497c065125d2d2659c87531692346a6e8c3070612090411f89c29b9f15c41864dcd8032088c40e44238dfe1d9c211454d8a9a15ca6e5c5f90cad210e346884312ad324e649881e9b931b042ba4dc786060bf4172811a9aeb13343ae404b809635d26d7c0a104b91cd64c089590d8a0a942e58daf0c2a1cd43c84dc58bda15826e1c4ad139537063be86f900b136fe006801716c5369648689191b4a0c0a0ccc199061136be3468daf130136e60cf83089acb20c42c488248de718143794c3586ea17a461a44f9887e13e2666c0ff199929be2d18a6e939f16d44e74a31967e28c26b1cd651ac532ee3028cba9abb1a046dc4af98b4e2be220ac405082925de33c8976958b0d0c5624069836e01a22cac5951ab921d61fa8874939f120c4e74d25821a349236ec6790db9339e33c8ce6948b19dc5224dbd86263362648c5f71921340e1578d0288bf197422f4dbb8b56096a6dcc6890d162dee32d8b7a9b33131c6cc4a6382da298a6dbc54b01ca07da6dac13d073d1cce399824292df0054006896e9a97203c4278d4a9b671a5434b8aa69317136c4c54db1854a1d726cfc7ef0212367a6d7c3251b5b07ec121492d80a6096a1bdc92d06f531262db82cb1892026a61acc3508bd34960828d249b571a043624da98992369e1ba84589b4b043c3c94c0f887e303a6d1c7d704521e4a6d0cda1044a088411487829b431fcc11582230f152c8e4c08b230d8906260fa89808007062426c8003109e09fc1474d9f9b3e1fba34ec5cb0eb900d617e82ff157600d4111869c96cb03d45b24d9f82221f726cec0530b5e09726cdc5e50d4936662f686a48e671dbc3994d9794ca0fdc52c8d958566080a5bdcb7b1389364e11482210031364608481110031363e173878287330e641cf8597070936362d38d1c9b1712fc6c4c903028a00841ca4631856618c26c3caa90bf61ef2518c70915b61db45184d85854615d21cac4610a5605140528b69072a108402c86fb0ed9360e544855b024d230e10988c28827104c5bb4d819822050a3bac04504d91346466877509a135fe1ba84609afb12ec209852a9af72c5446046b789c217ec35b47858de21e126bcc68b09de1b1a6a7c3e31a9d341618a8919121a317c682878c9aef041c087878c9aeb01444674d6f9ade206210fc21f048a09b26b9c90d0f5d35c62d189629adf08941814d6d862a089466c46e98b221ba26b5c5a31a3935a6346865e9acf03fc53c412781d6049a6b2c40508061b22694cd290605282650483089087210c3634415956e18543ae8791082a1c226b1cbd717461b12565c0eb1595) (ReplayFast.packedGroup 6 0xd344c788890bc6181c33c807508f60a3417a8b210bb630a2011c023098217ac52f42b3880e226c34380ad0aba0c8c07688910566227419e895715fe28143628119111213ac3008763069a291c32883a50ca51d8e72e835b0ca2194c0f183a5886e0e941d8847485670c8c07688910aba1ec415983d70c0e3974326c35b0f8e188c315c6510ca6193436c46078f620d341a483471c42206a159c3230622200c18987cf130a2eac056855d10d61ec450e861d05660cdc1a685e3131e0c2418386510ca6027411a858d081e10cc47389c310ae01241ce42b3815a287430e8e4d06460c4c3e78ca51cc213ac3038888815b157419180ed11220f343b180ad0c56226440d807905ae23ac101828d069e0acc36c83ed0ca61936275864c8c57206c3b180ad079a157419180790c560d341a382028c5715741e687630c6601e431580ad0ede1b62315c62b15ee0a323b7c76f06460c4440183130f9e03b4448840711361d8c0568985175616ac2ae87b109d6143c358835b131206fc10685250a5212c458b8ab68edf0c8c18987cf015a18cc5d583cd1112048c5d681bf06b62bdc36c84eb0c0f2a4443f40ad87b60c8c18987cf01da2244203889b0622200c435889d0c0e2264011c6811756261419e895713022814362811d046a13bc3028bd71182105471581cd15b2013401180ac8c9b103c3268a370a51181e3b1855d01da2244203889b0ede181c07688910a5606fc40d88eb8ec60f342ae807905ae237414682b104051dbe1e6840f103601e416b828d0c62194a3b1c0ed1122101c44d864993ca1faa194c681083a0ca2047c08f012a07c22aec407113603b4448855d0c0f12f443f455d8bbe101c4f7889a89fb12b44f74407880e1ad43598cc109fa136450e85f3103513f619183130f9e03b444884070d660c4440187eb0392177c43589851272206c2fb88a50e4a181c56a440786460c4c3e786e51caa0cf41a08c7b0fd621fc2ae881a868317ec40d40ed81da226c4c5881a859b261437788cd02c3058456840ed86460c4c3e784071112048c4ab889d06460c4c3e784071112048c28b8311100621ac4c7833906760b341a080530286050439180e101da38ba166c32306220c4c3e78b671132101c44484870246200c0268ca102861fac0df88dd05990d063828aeb0efe13f2166c32306220c4c3e78b671132101c44484870f62079c1ad8649059a102c26b84dd06822872243c337131d108e25685df14bd101e5b3889906460c4440183130f9e1ec42118337067a22742438763129a215c08c8e4d00a6101c43f87eb01e20502211c46316ce226419185170622200c18987cf10d61ec43b7889d090e215c475805310fe2eac4c28309060e04643b185e3013a390c211476f8d0e118c5b383230a2e0c4440183130f9e2eac4c28981140a1b1411a8cf90fd6079c43f8d09095a297c2e086150f0e1e3c5fc876f169933e619889810472256436284b90d52172c6ba47638cf2141c3b186d696cf2d9c3f5832306260c4440181e7180b1a1c68484ad14b92eb6191831110060c4c3e7813f0286014c026801d175a34dc6024ca1838e3282602c32306261f3c0918311100621ac67c4bad975a2baa3b2c121038204fa243cc05090e1d92303c0f110fd0c8e7288e5f066e0c8c44d881b0c0e21fc2aec55d1caf22444c5c98b1caa1ad435984d50be6287272ac6970d2a28722aec0f1039212fc435814508c214ac0228021014a0c1c4c382311212200a191c87f0d0e020c3f583230b4a229440182dd1caa224425e855d01be395a72ac1e706bd0c8e04187eb1ca2397c19184bd1122079c72a845308a230dc2f3881b1476226272ac4b5098e1a1c19b886b0cbe0c242a58549023a23041bb80f508b90c8e72880830fd6397c19b8e5501be0c0c1068a29060e116472a80f50d0e0c8c44e8e5b9456297a191c36f06ea1a1c19b886b0f620d1c2f187c7013a2eac41d88290cbe0c244e188991cb6155c14b83229cab32f434383370f62116c230844106ea0ddc1838e55100636c444e8b010bc536c652f86c51b36179c6d84e55866e0c1c43582351ca9157653a855d08c139463e78e511035397e7318e5f06ad31462658c509cc7206c73187cf1ca3242c49a8b211ca1398e40d860710fe200c2d28cbf06b206fc43580f1173a04fc50c8e6304ae0aec1ab4e6381e2169465f81bf10d6084411646078c0e1faa730c6790da9397e167881a9cbb0b5c40d4e5b989e226272cc1c30a49231e25f88c69caf339440d4e559b362302729c0870eb90dee087837b076d3946181810f0f292f4e358809b00ea2f4c23d4b218456088c3ca4607957624d43038b210f29393e19e86810b4a260411a895717560cac362811d0b9609e4559873d0e722ee40448787057e18520bac23502ea09e2726c69b0d322872042c9bd0d520f9c60e8453010932363368c8c871b120c1c64b67810621fa2cbc59706fe2d9a725c0f5135939260e6804d0a5602ac12e4e479b320dbc5ff4e458b62186c3284e438476239a5adc67716b530766858c1c89270cbc4ad8687124e30e435383e70ec21564249865e9af7167407b89970436084c70b8375159635ea1f9c4a707e53906082810b01be27043c54e3f857a0afc3824e3d889a04b423c412986160c1c0d18128929f0cfc012833d12ae26044ac86c5018a)) (q (ReplayFast.packedGroup 6 0x60c44e85e3069201d423d8e41188a0ff20c1c68d166a2cc4363832b09de059c55b871d0e3e14ac64b87051c7e36ba0b4c0ad1062151447a8cd5113a159417984551ad100260e187cf03be02b441881dd0f6218bc15c834917a608bc7208008802717cc0e187cf03be025c0ee87b10026155413f81690bba34b431780750bc504ae04b83bf03ba22640e187cf0fd6136450e887f015a20c440d818311da200c2d585f303be12b428b886b130a06f40468195087604ac0b4818b03620a3c10682f30b722be442b838d0f2a07cc2aa827f199a177414687010c020aec5c2438d805a34641c68154851f077444c85ab0be602b44188097095a2b2c435828f052209fc15d879500360f7c12b825d119e1074050852a87bf02b466a4169815a20c406f810b05e61e541068002825705a409541bd8f6206f20c1c1c30f9e1fac476880303be025c25681dd113221ac3d8818300ee0f7c3ca8985025606f6358835a8257065409581bd09d61494290841d039d0f7e2f9855504fe177430085f3176223d444e43bf815a20c41d28e548387070c2038097095a077444c80ad106221ac286887f077e1fac26c84e1143a16fc6bd43bf815a0cb441843a589c215720e5c41d057e19020e1c0ad0c0e20c204bc87f03ba22644528097038612ec61a41c3815a20c40ee88a51132072c44d83a5012e1dbc109821b162a21ac0e18c37024e288a0e1c1c30fd602b44188cd510060774452844f113221ac1b7855f0ab6215c6b483df087e1f3c1df888887bf1a345988b351512147457781cd1bd10efe0ef831700ca120c0ae4097815a20c40ee8899114a072c44d81c30fd60e94227886b01ee03ac07f87cf03be06340af8b3d012e28a470d845906ea2f946b4409782be02b441882ed19aa206c40188ed066e025a0e5c4bd0bce27cc0e543a5874a1f3c44e81c30fd6113c3d881df03261ae440d8a03050e178c1ad43a5815a20c40ee889901ee1bcc0e5c4bd0749070e0ee88a5113202b4418844f0d92226c43f84bf01fa2b2c4e589b112062c5422d8c351112215c1b4843d07be22740a688eb0cf2077445284830386149427589110dae046452141c38906077444c80ad106221ac3d881bf0386072c28e82930c320efc0308337119205521dfc4830cf21b5c275850f0a42103c4bb8cc5077d1476377876311ed0f7e056883101fa12fc0ee889912060ddc61a8b15138a2b2c43587350386072c3268bd70a3a18fc362863b05320f7a39ac0ad1062077444c886b0a56149420e84f517ae1cd436248eb93b61f3a364c1dd113202b441885e7098a27f228dc065062e09ca227c1dd114a02b406f8831089e200c66a82f2889f037c22786c90fd5113e28d887f01be113c444843f13921bce5c7889a889f146c40d864910fe0b3c44e8679015a037c41889bd05e6226c106814d0d7231f465585fb022a2874285844e8c930b3c60a451b90fe02b406f883103ba226458a881b10d62cd428d8d7d0c9214ac25f87eb0ede335410988030f221f3c47683370d1a2cc44c086f30d891e460a28c330c8218ec0518bd68edf02b417988308c9302b441881dd113221fc59a864901be2c54435841d0a322b2c5988ab70dde1d8e6128b168e6b0bcc68b8b8c8a37192459a80ad106221fc06f81dd11322c540df851d0e6a073428d85cd1aa22d3a28dc735039a04d443f81dd1132037c324851b08c214740df8b35162a21ac0008b31116e2bbc31f83e519751cd643f80ad1062077444c80df0c92146c2308acb0a3a2cd458a886b0f9e1cd43f5810b020a1e5459881f3039e029c577863f0b820f94708473581be1b2605688a91061192659a80ad106221fc06f81dd11322c5440d886b16aa19240df864d039a1f3c4e088030d1a1b1c19b88468c9b2f5c36186c9138a147c31f464983ba226443f8b55166a037c58a8529083a2f5c34686c28bb730943af45d9897e39621a0c6b50d720d0472a41dd83ba1fac0568831065a176446c880283bb02b441885d91006085c0ee8a85113507762ec88030b4a02b4418821710d61ec443f8e2710ae206c1798d6715c203dc0758e1b1452136427087cf08b228740ef81dd06ea16fc46e85e3113a1a3441e84ef0565176632488570b6e176c16e80ad10620cb419787eb1136206c60a8ae10bee1f3c26c84e10ca221fc50e85d913320a2a324c5db05ba02b4418832d065e1fac44d881b182a2b843e784ad10fe03dc4d546198cf2178c68045db85ba18cc30c87cf062e09343d8835706be07a42f1889d0d1a176a30cc0ad195a20c2303c0f710fd176e19e87348a1b143444d455d865a1faa286c0ad065e20c220ac2d70c99101e05682f110610e962f38c3c86471a1425886a485671a3447c40ed8c2a1e4427784f5082a1d74260852b039a1c22056c0ed1122101c44d8649015a0c8c18987cf01da2244203889b0622200c43587b11756261415988990b56206c011889d1c9a0e942ae835b05761ac428685bf0bb6222433c8d128bb7048c64587090f2218645a3863f15d6111455b450d943a2bdc28686d88abb0e94435832306261f3c188880301da2244203889b05662264011889d175602b43d881bf0f8e1574444812317591576726867911ae1b5c2858a1c874b02b4435832306261f3c188880301da2244203889b05662264011889d1c9a206c2ae87b1066e) (ReplayFast.packedGroup 6 0x199c0df83408653004400780070f360a8c3d7879306521ed425e89270ad90d06550847c8653001c00780110f261e6c15181170f5e1e9c2b683410f5a120c3d28329062e2be43ce443b8c022ec2194c2a30ada077c01e803f02a6037c179820d08760ca43cf443b854610ec2b6c1df007a004401f87a11a4a0c4c0a943418f3e001c00780110f261ebc39b86e50681157612b80a304b1122637c88cd046a095c12c80a300ad0ca6020803d12010a8e24487ad0022374c08b8007001e1ebc151879b091a0ca43d080f713a604fc179801f0aba0acc2dc84bd0ad916e627580f7008600f43d3803f0a5628cc230840f014a10f432e83690e9a0ee4004858d1ba21b0418285748adb1ed407b813f0566048458a87a70022001c00784ad097614643c18ae10f6616743c8455d81ee15742758c010a4a1ed42568b8e8abb1eb40088007001e1e3433c8043007e181c23e8bcf0f690ca60088007001e1ebc6e9879b022e123415184890f5a010c01e87a7007e15b43da84bd180214ac65e84eb081e0ca43c6867908fa19cc21e845b08b2037c07a836906020bfc1dc820d062216343ce8e49130e069c2ae4329881e13ac25e8043007a00fc3408a5f09de13d41f083290f6616e421e874d08fa0024333862f07720da423080df06020834491462f8b6e1e7445686c10b2916e665e87a708b6197c07a8be48adb0044003800f0f5e374c3cd8117091a0a8c24487ad008216e42568b8f13021a345d882b30c0213ac317866f087a19941d4865f0ada0022317c043007e11f433086b48b731eb401f85250a5613ac207860709de26043468bb10c0218bc3a680090c1216e2317ccbd00821e9c337843d0cca0ea422d84590cbe002407a83dd1399181e3d680430022001c01f800f0f1a053433c84ab08fa1b4c3398df88b731ecc11d879d0b6e23ea2aec8cf157913ce33c847c874b014c53d42a389e61e840088dd3054604ec08e8007001e1ebc0e281cd0f4e1e6c1d2879d0b4a157465f8211119e261c4e1829904b515763d38259197e28621d2c03d00820e92279c0111ba60a8c09d8137000e003c3d781cd037e045c020803d05e608343cd848d0aba0c1c279879d0b721e9c2da80091ace37422aec2eb066e0c142ae859d0f660d6c1ac82dd0631157619b82eb0aba1e7418c89948abb15741ad45b984da1576167879e89e71e9c10a8a1885470c241858011000e003c3d78dd3066e07243c981bf09121eb43cd82a30f6a004400780070f36022c4ab878d029a19e473086d706b60d641f984f3022a0c641678c1a89e7024c045831111ea0d0432382e2854707343d381c505461c04020803d0022001c00784bd197a249c3d0878312121e7411a88cf17f21f82244c11708c61222227c123131e0c2c151823b15d50f7e0e68d80876f25ac0148560822f0044003800f0f5e010c01f844f022e0edc33586610cfe11e43d683df0dca1ed4352879b087e28ac4dc43df808619ac01f866108f21cdc3d64117889e004408b8dd3000e003c3d78043007e13cc2ae87ad08ea13ac1ef80df00860044003800f178a32bc3cd455d81be0044003800f176a272c08d879289e7045c003800f02290ede2278011022e374c003800f0f5e0244021803f09e61eb423a84eb0a4a06fc0e48793076e1e842ae867912c115760218011000e00fc00784790f3610f451943b7800e003c00887af022e374c2278043007e11d4275852503921e4c290840f038a07340df8091007a1e9c4b0867908f21e6c339843d197a0bfc180845908b60c441068369004e04f43ce83b7119e285c12c44f38116024c04884f311fd14360798a7889e7004408b8dd3089e001c00787af0022001c0078a9109e61e344e580f70f42048c1858a9d0cce19dc17f8009062208ec3ce444f8022045c6e98007001e1ebc22787ad0a1a0044003800f0f3612f454887b509e60532286c011000e003c3d784ad0f3612f435a87b4889f010c01f847509d612b40088007001e1ebc3cd84bd0f6a113c49e83df8cf20f7a227c66b0d69101e54881231369056609081c5027d045e003800f007a00fc0ac87a1080e05540ad8117062e10ee0088e40880f004400780070f3605643d087af037e113c20380fd0875113e008800f000e1e6c3d784bf0877077c3c941598022003c003879b0f5e00f401f831302b605640df81df01be1e4c25f8407808600fc4e58a4d0a490f7e15987b6877f16743d943a592121e7a1c6c66112290d0635b86b5190613641ec428f887e1eb2117c66d0d6907765c186a68257034c1f940ad866222fa04bc0b902ad002604b887f1136206c056883103ba0024448812b03da21ac2c788030387070c10a82ee83bb14341a08009112202b441884df0ab9070e3438a850d4e083c042412b825621fa0dec2dd06b504ae3e780ad106203dc04b812a836303dc6ee895a8307114432f86891aba23040bb8ad082d30bcc2308df51596086c461412b937a226a04bc81b0012395a009c68d129d002605688310026200c00488d8802700240e187cf015a20c443f88b90fd6192440d4009815a20c46378097015a20c41d280ad10620cb40e187cf012e0efc3f581df09b2287440d812b00120c5c167835e80131fac04b887f03ba2264056883100260cdc2f984ad159616fc0e187cf03be21ac3d888030b5600240b485dd04ea))) (q (q (ReplayFast.packedGroup 6 0x1eb60038e068f4f001c6f147a5800e312201ac00700691e8e0038cec8db7001c36d47a1800e21123cfc00710511e7600387fa8b6b001c2da4799800e1f1a2c2c0070b09094e00382528f2f001c5b146b1800e1ac21b0c00706c10d9e003836687a7001c1e94795800e24821eac00707a90d9600383648793001c1e440bb800e02ea33ec0070cf9178e00385e2858f001c163475b800e1d6a205c00708151c2e003870a8813001c204409b800e026a3c8c2a904911dbe1c08b6e8ec732fc0078cbd11811d362f38880833b13d40ce85248e6b16dc2198e028e1f219423c46f386220d7a36fc0070d1a0cf41b2836706c626044ab88ad131e08c408c83290f2e11f4365c60109d61b2a318c623068e1b622b4c5690c61002672280088d932d6c00446b78ad22c0a33dcb230011087e10f8008875b15a41d6467791aa0022326cc0b0011192652280088c5f25c4004462992fa0022312c9cf0011188652080088c3f3254004461b8e9a00222c4c58900110ea61d480088c0f2fcc00445bb8ad22caa2dac7e3001116ce54980088b632bec004458b984200222c3cc130011161636f80088b07293c0044581909600222bfca39001115f64f580088af727b4004457992ca00222b7c9290011091e1238008848b09140044387870e00222b6c6210011154e31480088aa3189400444f38c360022255c57d001112262a98008884b19dc00443fd8cf600221ecc5b300110e662da8008871715a42dd436b8b6200221a8c5690f45092e2b4824a8653162c00442a38b0a0022147c583001109c62c38008822f160400440938ad22292048c61f0011022e2bc8008808715fc00440418af6002201fc551001100f62b4838a80230d6c1ac82cf0631003e25a8df4800f01043d08011000e003c3cd803d13361e4a01ec04300821e8408b81e70116004400780070f3601043d0803d007e256c3cc8153062e23643ce408b83ce0044003800f01220cbc1fe87b50f0601e426f8c7d159a0f62021c011000e003c02087a1022e037c08a878312aa27043ce40418126024404588ff04e21eb408b8011000e003c1948dd305461e4c0f3828f01be0dac35d80930122010c01f834b05660cf45d884eb0c0211d423f87a50082002457e83510f6501060218041007e275a1b5c1e70f5a02440218011000e00fc007878d0a0e11d427984ab08fe05c43d2818d095a22ba147c007001e00441518793022e079c13887ad0122022c021803f06d61e34283867908ea13cc255847d08fe116c0b886730cd612b40c78b9f051e2efa1b5c0110546045c13887ad0652374c08b85170f4e35743d68043007e2eac4ab898105660cf45d88b4d023a13ac5a182a50efa1dec3bf84750eae1c6c382847f02ce1e94195804f0b9605143a980a906d60e621a8c35b05760b743ce823b12590d062f38ca8865300f401f848103da0c4c0ad42a384e21eb408b8043007e020c3da82a3056613ac194848108e90ca608b827101061ed415182b31762145c020803d0f4e0044003800f1ba603c45d58981054a2d343c1877f12121c145ce879c85471eb40088007001e1e342838606851f0fbc21c4271887e118c17581170022001c007828f0f26079c2b68dd302462a4423784eb04e20a8c1a887b50a7a14fc24583b1071e0d0419443bf8246255a1a8c95719610d06548849109d61e945a087b3024610fc0088007001e131c1a0878d0a7e103c2f3863b0c022dac36c8009066e373a1a0c1230126010c02087a70d761a041a087b1070616143aa862d0b7e1d4a1a0c30b0ade197a194c117054600441758007001e0a3c3c9856d1ba62a4427581e70f4a118c6f781930e1e00441758007001e1e4c2b689b906d21e9408b81e70116010c01e83b9084a01f44928d090f390a8e25689b906de045c175828f0022001c00787930ada374c13884ad1c3226e426f87b505461ecc2318def1c62179c3ce8cfb17910a8e1b482a306de1e9471885b70f390a8e021804105461e945fe83290f610a8e021803d085e0ee2138c01105d6001c007828f0f2615b46e98a9109d6045c0f3804300821634138879d054616642d58e190f621ecc194c61b0b0909c62c68041007a0c4413882dd077d0a8e3ce8a170b562d043d9428f851e1e6408b81ed007a00fc189815301be10fc049809108b6311c25687b5171e1aec1a58358851f10fc09180f11c16116c3da84ad12ae2e3a08bc011001e001c3cd87af06520a8c08b828f0f42349c3d6848313621e92147c011001e001c3cd87af065212fc0b982a3008200f401f83130c5e199c336867313ca1ed41a087ad13961cdc06f878d171e054c47a83f518ba13941478a67093a1e741a886d3121209c432185fe8683004400780070f36010c01f847d09d60acc3c68b8f11ea142c1fa84e4851f0a3c1948011000e003c3d789e50f6a0a8c18983410f3612fc0b98135022e1e9c1b7837506ee16943d284830f5a272c39b80df01d21e345c7830311ea0fd4272820d091e12243af428f800e0d04008800f0f360a8c08b868f06de15243d2865f09060a3a317c011000e003c3d782a306261e6c19484bf022e0bfc06f89cb0f5a120c4d787a48b7308d409444f3808600fc21e843f09e61eb21a0c011001e001c3cd87af065212fc1518043007a00fc4dc87ad1206116406f80fd087a1e8418982ff02a6) (ReplayFast.packedGroup 6 0xc4c6af40038006126c4174035865e070a001c831100200d444985ab00061a1c43e881910ce2d6404187e9011e0c4c6af8cd9041a088c58b87af0bce334c061872519ae1a92047c003006a224c43e88311002219c3e6868716b216ac2f38cd30e4a1a942568d09037e08b4072845717fd00d61d78865006a0ec441740358fd22064001869f0626200c6478d5f011e00d224dc87d1506000a1d8c3af10ca1fa443e88190006077c5f143af875e219443e87cd0fd2000c418880110ce0ec40df87990936225c5b287e3106220044338ab102891f8e3438d990b4a03945ff845708aa396a36ecb65134e0394723449b8ada206416b8831100210941a3860711ae1a6c58587e30bf216341b58653093621521d8c87d10321f3416b88311002219c1d8889706b60cdc2f1809d12a232fc4c343b180061a1c1d787cd106220044338d09095a0cf452f8a05130226142f68db10932393a1d7c83110020ebc3938896875f151c43e87cd106220042cc881905ae21943f48003143608ec46e85770aea1e641be86010c6213ac3438a910cbe0c2c443843d023219e436e847911ae1f8c585848d07620ebc2fc8a59175d1d8e22d865d001e11846cd836f0ec61d4c435c2370eaa2ef2432c87d0106000a401c2d70626200a42bc3310d51210e16788d286371a6c18d4831800620c4421484b87fa0e1c5e24831903205cc418882f19ca0c4449a8bc09063212c3e6883101ee21f2425c8190006077c6b688ed105e2474001832f0d0e0cdc49384ad11e521162db8c4a90871fa4041887c906326f40014221844209141ec8c1e90531804194481b8622245a401c79f06ae16d60f485e281b303640ab458798aa161c20585b48ff70aa443647eb854e185a3f1c8d70c460fb458547b7862e27e22b4c42501221b5214fc33309961ab2047c2e505ce1eba004c1bb06b1000e44a80030fc6002427084d91616381456f40098fc622540018893103231742fb82d711ea1acc34b84e507ee299452c82030ad215b2001c08f10021edc3e6887d0fc612b4004882f0006030c17387eb0f120c043f480df0b56116c32e89c51bea1d945ce88670ff632fc61a8211174a261c4708b7711820a7c2e747eb8006030c04788010f6e1f3443e87e3095a219c10687eb0fd21fee2d580f1135a0dd41bb8b9d0eca37d458b88cf1c56095a3f5c8190fc6225427084d916161a546414003903200244178d2b10321edc3f18895001220bc3f587af126e000c08947eb90321f8c44a8009105e1fac27084d91a922c2c3368c828fd7006c04788010f6e1f3443e87e3095a219c3f480f113962e744438987066e2a9443e8895112e05346f947b7801220bc189890b103224d43db47e3912a1f8c56687ea8f6f1edc69447eb912a2c2c4718b248fc722543f185fb10311f8e35c88948e670e1c71e462781221b4a047c009105e0c4466e887d0c4e2f040b987b70e66224c16e86f306ae023c0d6809b017a1f8c17382fd041a026c44982dd06ae1fac1ec88fb01220d2a3f5c24b15ea281c42a47e3801220bc1888cdd0c4e1edc5e08173022634d402d8a8104960f623dbc009105e043c6b94733801220bc66e8627178205cc18887330bbe206416788b519ea0b9c0894733801220bc44a831119ba167443e8627178205cc06f873305fa0b9c089802b0062206448482cf05221d462f9898305111cce61b837706ea219c1068d35162e158c061865d0a962c344604627801220bc1888d6e8637178c700809a843f0d0c3068a01060d071e0a28141038e270a0d5c98112ae090c08e872e82d7085c0b4c32d05dd0026004887d01ee0bcc0b48217100105a6004887d112a05a40b54133826606dc0d5835a82d303dc16e886705e6083440c8ae10bee12b4145816908c2271413a854906de157c525885482f316342c8858282d70934004887d112a224c0bc816b066e0d242f1834712b6027436d80f710ce0cb440c87e90b3a385c1798d6706de08346e888550f660e64031821e82f303dc44b82f105e605e418d867f17561cca18dc86718b203dc0b48605176105e6433812313962abc4c7813f02820d0c0bc8ce082d703dc349816b1bee221a0b5c0f705e20bcc1068693049a04d433c8e610dae143c28586db02d60d6c313808f16160c6c40c416b8d2603dc433835b037e30cc1798d6713a604fc6eb82130246047444386e3000e1bdc6df40098f9a002440087b710fa30544cd87e8801321f444a8867049a05ac4498217001225443a8838f0b0a359c0514009849a254444b887d042e1d4443387cf0fd200242ef85ef0bea1c942b3856305e62c2c01383750a9203ac24788c08f9f085c07e82f28013085c63d86b909b20bcc5858a291ad220642a382d700111d4642a836f14de1d444d6416b842e1f3443e88950f9e05ac44b467d84620ca20b5c2eb05e6206406f80fd0fd2077c4c987e3161613640c68a0302d619f23f1c24d0be61f842f1807508f6311469647e186b6192415d897a8f9f21f4598868d13022ec419e82b3046a18146ec89c10f8f03fc07e80eb156629b41954733867a29f436286c7060e18345a681f50e651ede16788188837106c47347b5824e03fc5f24619920e1e82051c23b061622b40d1897b19e60a640518ce880ff0df41c3807f1115001e0038618882b001c20a47b3800e2f4a3d8c0071085)) (q (ReplayFast.packedGroup 6 0xabe09a897917560abc12987a103a61ac2157c94d11021a1c35284ad12f2167434f895506221ff4684879903ce0d4c0e9834f064613043058649051e17f415783f90511182e2ca860b0c0623da147c4250c0e154c33486d9051e0ca428883870b7925e64a68881110a25e419887e5067a25ec3e48a5f18c212b44be8dc706221ff4684802303cd25f62ce8bb10c0a0acc248833d18c208341128d4f0ffa008c3b0497b862636f40ef828506bd25e662d888492ab0f2c1eb85fc929b254424786330d0e25543fe85a5129a2214393896713020cc411c82350fca255c5d886a5162212b44b0875d0982353c0f3820d1b7a34224b0c5490b96258c32f856317be00a406688ca929b2544343869b10061f244a689e50fca1a942568d090f323154303867904762a1c43d495592f222144a682d313ca1f9418887a0929b2544281894d12c225524bcc2d3044a26041188c1f12120c4467285b702960d7a29dc47f0a7525de163865292eb076c0f7809a92e3043403c89a492d3279420a87e492cb079c1ad496183de25843f2853f09aa220c25685df0662319a4b0c1e709ae14fa4aac5e305ae253c1ad49518bf217c4411494f85ae076c04d86230c62140c2998a350ca617e441142b18562026a4a6c645086a24f62f186d890ff16dc43f49298cf2141c36b426d80c609b2165c2cb0ca9248606f80ef19ca20aa48ecc250ab2197c06482f08103078c04043f1894e144a017c42f06d611fc1c3886d076a150c1de83f1005d21b60f781db10d9245e44289119142053448a882085c307bc170835a8c4f1094313474b8e960162391c8cd0ddd176e0508722878f0f1c2ed4035878e00d236ec3c70db91d8e1e38762838f0f1c0e347b5878e1ed2051c3c7014503b61e380ec810b0f1c04242cd878e0b320c1c3c7030514761e3851c80470f1c0114901878e2e8a47fc3c7183923f61e38e3e91f30f1c58f48f7878e38aa479c3c71af5066e1e3819a91db0f1c7174493878e124a475c3c7160d238e1e38e2c8eef0f1c3bb48e1878e386a46bc3c717fd23061e388c091ab0f1c6f348d3878e3742025c3c70095233e1e38be491870f1c6a341cf878e073a27cc3c709f122fe1e38c32916f0f1c45b48af878e31d2452c3c718e122761e38af291370f1c6294899878e2fba44bc3c7119d22561e38ba491270f1c5774707878e1c1a391c3c70e4522461e3898691130f1c5c6483d878e20f23b0c3c70ec1221e1e38b2890fb0f1c47b43c5878e0f12370c3c70dc11bb61e386ec8ea70f1c3a94877878e2782384c3c70e111c161e387048e030f1c3804089878e022237fc3c70dfd21ce1e38a188ebf0f1c3af46ef878e1bba437c3c715a920361e3880c90bf0f1c4e6484d878e270a116c3c704591bd61e386f4905f26044ab8737046a25a2215c08d085614fc2a184810a2920660f6853c90232cc459a8417072e0e7c02888e690031f944ad87b88f4f02544ba46b793b61f2233dc3c7095a169422e8c370886177c1f386b917fe207a254ce131a1112962548170880b0f1c21f89cb08ba155c32f84070f4d01c627f83c70efa1dec3ab8753070201c2201c31111ea0d5c1ac82dd05921c2c35b86d887ff076c04d43c7878e0ffa200c43103de000a1ffc40510be10041ff840310322132201c40310be129433d88728807200441784031099200620083ff06d220042c6836b17cd2006400865505ae2042400c4a510e6024443b467b900210ba201c67b085e0dac42f84031be20ed61c3847f076919ee252867b10e521562628856880b21bc2528873080a0ffc42a48779bca21da432c4350bc521562f388548fd314f405e853a8fc71a5451044a58fd212923a7c4db0d7112963f184a510ee1b9447a85070e9e174447e4863821e278a3f1c8650fc61ad2252c86310fa217a004c8870d6a12940d78008910f135429780090a2921fe21786568547340c151487d880610045e1474f8d6a330426a874e90db026c205856d0ca9219e24281ed0a85021619780848f4f1a1c5bd433f8d1a0cfa0cdc19b039d068634681a08e6720bc71343cf8d0e0f3a0ccc19b0331166e4178af8874b166c1d245ad8b5a38e22a0c08d0f4d126e2db849a8a2f120c399448d8a2e12320f8c51703e1139628b84e489c7145c27144378a2e10da289c5170a25144628b851089cf145c27340038a82000a29fc53f000514f629e80028a7714ec00145438a86000a0f5c1eb000507be0f7800283ab075400141d983b2000a0edc1db00051406280800289af135c00144d589aa000a29bc537000507b60f680028a6314c400144818902000a23fc47f0005121624280028a7314e400145358a6a000a215c42b000510d621a80028a6714cc00144318862000a217c42f000514be29780028a5b14b400145098a12000a282c5050005140e28180028a0f141c00144298852000a26ec4dd0005136e26d800283c3078400141e583ca000a26fc4df0005079e0f3800290cb100c202867f0d261b0c43b474f802e0054006874e90ab167431d483187fa0e1c138482f90be10041ff88198b4629ca400c4bd167d1fa63468b388fc712b459f47cd8b5e2e2a3d7c33713d119ee20183ff0cf614821e3c5470b220f1a33dc4bd10bd126e16e87b6878f1004202857287630cf433d43af924625e41c98ae88387179c1e386a4811f) (ReplayFast.packedGroup 6 0xf8e1ff83c789b234c21bcc33310420f1c617820d042e084c10d8809059e0a7c2c685a310ba146c4ef87d4853f0ccc35386590d061a1417885610d5a0a7c07383e3114a0de21e3cc2f0bda179419984b9184e0f1a06ac0d511090aa626a8c7e81ab0354451862b0a61035668287d50c561fc4078814d0d6a12b435985df0e3a0dbc42e837706ea0c4465e8df508b6233c06a858d0b6e0e642b188a109f207d441087af060d035668287d5029a1c741b7885d0d6a12b431587f101e2272c447845b087a1acc2ef8cc119ba0da4188877112d608344f182fd01aa1e34015826f04e60aa4125477187fa0e1c3b8847f076a14b4239477189ca072424e8cef027d1ce60d68a4703e11c7668287d50c561fc40788461095a132c38e47318b3a179c61b471d971e228a315c3111576246462f8e2306050dfe1bf854706de303c274898d0ae626dc4ae8397034a0a944b18635193d185622188c08bd7116423080df196628a22e2c5a306de158465385670ed219742a5802501d2116437884b7099221da2c0c7531a7114c604187f0892b342c3e286a914221ab434183e5078e0bba1ffcae110410fee19e868d156623345ef89590e3a1264196816686a711fc1a943eb8a06189a1bdc4d509b6208a1a9c42f0a0e100431883ff00050b861bd815c828f0d7c1818bc5028e14c423e42af813a234a116c53d07d6000a0e1c4d5091a287a0c8c4e503d90016002881482f70d242f186db023707bc1af40b386220d5c1ac81db0db501ae18981df021a36f43d083590692178c36d80b311a234b2011c5ff07ae1392002c0230bbe001444186b90d661a5434b84ad0dca208c27084db0fca01ac44085e1055e1f240e48b35166232e455b852a80d7001444180230bbe1acc35c86950d2e08b4411404b85a6250a002c023000a1d32023c3310971001600283370095001600280230bbe210c3fe80470e4e2212025c2d70096001401185df02da28ec18888ad0ff9012e00280230bbe08943a687fd0e4e221450d804792d2046a002c0230bbe001419b833d110a1d3416b80910c56046a002c023000a18cc3a64005808e0cc43f28023060e1a1c2ef888105ae05ec2f685e507b21ff44c28235000a0cac13a8279051a1cf439c8079078a1e1c247861510461b142c08884800b008c03583071102177c34382d702f60f643fe8235130a0dac42885e50612067c065804b000a1e3c30a86c5110a024440186530f92103c4c787cd073e0e141b98812800b0224002821906e60974055839e808f008c035830706121a1c2ef8325064e067c06581fb053a171455982790e761cf439880891b5a011c0c8888105ae05ec10c836b04ba21440558373073d06462f586a9092a0f120bdc6510b061804362888480d7008c2ef858d0b3a22040bd806b19a106160ed81ef0d62178c1ab411b85ae0d6c170894e8047038408d8023110201ac3fe82d70386220c343818511d21dc20c2c0e10236008c440806b0386220c343818502e61e640f381df05261f245d586a5064613040c88885068e10520c8c7fd0e4e255c5d889810eba08d46688960830b070c441868706a505b6148828b01620ac2035c2d7044a0c446728291147600c4058818500f5008e0e188830d0e038435383310fca008c3fe82250622210c1678b0105160ac41af40238386220c34386a706621f9435284ad01c2167408d898507f61dc40f381df064613043e48bab00d60d5c3d08337110a22b4011406b8fca077c3e481e70f3201ac148828d0456088c17d827d0f3606440b6882280d71f940358077166e21f4459828b04f61e243cd48b3841a2c5a3b8c35f0c170c4c68443fb858a1e646848dbd050622ca08dc1c311061a1c1a983fb07d60fbc20780e10c1616740e1888307b60f341e588b30f922eac32082bb13121dc4106822502361ff40c98b1703ce0c8c47b48b3821a26921fdc0e10c16070c44188b30fca01e42ce86870d4a12b41fd897106d224844c482c5059e1e6468487fc9243083466148b3838602b444142b1835a0ac2305c88107b6070c44180e11166163430589210ca6109c1f7842910a20a44106822b04461e6c06185630ace0c8c1b988ce92430f340e188830d0e03843a5807906a522ce44083cd01c2182c328865707de1d2e6ca828c8c170b5c440417b8b46334442882d302f5070e07086b30d2a1a5c41189c703861634668859d126222020e1c0e10d661b9435c86950d2e208c26d84e10fca0fdc25682af0f92070c440822d85ae365a0e1c1c9166a2cc429584b3156e224c58b82bb147903860e188830bee17ec2f988811046123c34b86b5116612b426a87e5045a163415787c9039226fc261852b0a4a10743058b170ed2038401487fd0e9624840a2422d8386220c2fd85f310461a5c45987e50d6a1354256848f0bee22042ce82af0f920724261852b0a4a182c1168b168c172eac55b86ed16620ce43bf898f09fd0abe1898935055d08b62ce87c9039214ac20e80e10ffa24944908b0e81c32eac4c2872504321c0411680e10dc50abe047828f92161e6a0e1c97903861f2418982530f460d1c1628356838725e44a688810b3a1a7c4aa8687026a0abc1068225050a1ff40e1896b095a25cc68483310fca1e843cc81e703a60d3c19184c1051e08c412b8bab162e23da157c687055e0d4e3f283310d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x9343ec8303021204443c181f318720264353859d0e621d7c4bf83770e5608720d9c20d0b3a25fc4b941b183662084067812902060b7434f896703620d7a081c1e702061f620d9c1b3102e10fc121897503da18c43de84eb151d090e0d9881704861ef44e584ad1bd60d2a121c243019d06ce1a9880f025232a20d8c31118c9033e0678129187a12b425e84cb0fb206c40f089bd0fb220740d9880a84ef0aec12d423d83c206ca0d8c1290fe630f426587d9097a12b40f38d08819f1fcc0948c3d097a132c3ec80cf03ce12a2054c8fd0e0a190460b80a90289033e09487f3187a132c3ec84bd098e12b400785ab03c232a4669873113821c9440784511016121408681b111820c4c0c6815702be046406741b18d0620fa094c5e70bca04a20a3c42f090a000a094c81d028e1ef40d88681001e09dc09487f30b4a2dfc11e81ed080e203c6a189d10886235a203c75f0eae0e3c21784850006150c27584ad1a36272c1c08ae8847b16945bf8681097a27240ce8443105d04a60d88147001e09dc3af8713103a1ef42ef8907047a21fc24d8737139208c42218128847b051c3de8317120e350c4a381ed06bd06c60d884bd104220740a3800f04ee251c4e489cb0ebe0dbc1bb8443102e1c4c40788cd025208c411a823f0fe602442c441b183621a844e241b19042003c13b875f028e1ef42ef823d101e350c0d889d10b4626b44058443184908f640e842f0c5e151c1a9865f087e205a0d8c80f1a86168c4d68461041a132c0bccdbd0fb1051e2f2800f0bbe05e43f985e7103a241c0a3887f101e350c0d884611016132c18887d903ce0d7a0a3c2770bce05e40a386810ea6251c4e484bd06ee110c1ca88c1039a226c11e898082f3179c0a382770ebe1d5c3a9881d080e05e448981231902383a203c5a516fe2b64202c889112105e640b85a516fe05e425684cb0fb2079c33d8d43085e11fc2a14179902e16942308763005e350a0a3c14704ee05e4410881d078a1e3c5d58083130a101430b887d102e165404e8ad90a0e024449e4179828e09dc2d586ed0e3e0f1439e86871756020c4c288f710fa1dcc02683c30bb62edc08e830515b9051e41081470bce20720a3c7f304ee1d7c2ef82dd028e0f642c14147826a1fcc16e8179080e16dc4078d43007a06c42cb8af513a2251c4058817041a10f41888679028d101e2a387f305ba1cac3ab86510cae180420785750ae608fc203836f03622bd41cf801f0439101e4078381085e101c4e5498d8d861b141a284fa84ef131c13b498b86b20d5c0ed840a9313023403343e587ca0f841cf4987815622da4bec36b10610e4e1cc839292f713bc3458b71194623440ce81ce92e3093c31e444997e211142bb812510bd03360668123089115064ba835c886710cc2a0491d806e0572422c2d310890c36186882092031964193489980ba31a2431c065090a056a397c49d0a2107ae35385e505de247444c41d983d6076404d4495897a125235ec5470cbd13a626d84d5173111ae0f5843100050e4e244824510610d2e29f853d085e122a0d9c313021a0d641af818d0366102a034c069077e1ee20fec123087e267c07b84e905e6050409f8029180e0e4c05086f480d307f43ed87370d760c4c0f6890d06b20d7c155846b049a01a40878793126a1f62034c303069606dc034848502ad11ae189890d0fae33743c98da310c5119e2428a6083fb25c423387d70e6e07f43f681ed04870c5c64d41fd8fca1a7c2338737087e315c1598957176226046b48b31024a18140fe8b7d048603fc397446797621af42cc823b115a1b04233865d0ad611aa35ec24d0cc616944e087e5087e359c07589790fde25f435e89011a9e369a35ec2350a961af4183490192f624024bec6890b8d25ee1b78a6f125626e24bcc5a50d0236646ef88d692e31fbc4b4ca85137a0bb4009446d888e0494236496191a2073c292494f8eae1d7a4a6c3131a21250e6cd8a5f11a2179c2f68a3092830c4c18887ba91a3234429247418dfe1d02233c30b08ce3502468c0a90a4122ce0f6835c830b061412945db827e176c0a048a58d02281436283090c0a06943768a9e90e7131c25a833d131e2eac5028bb1169a1814409c6ed0efd08e642e80530b560af415f8239109a0e96108825884730e9411c885c874b217402985ab04760e9449683c310e6086440948738282009411d8ceb11d9204e42e82bd109a08441d2439b842a03cc1794239824616ac0248121102608e4721839b06e22212409c5ab00922de412c82bd005225023b7c12302421bbc42687570edd0ee605a80af07711ebe1848307023a08d4371445f81f60ddc22f8d448ee3366c39286a50cb215846a2871d86ea2302315cbd1112d168610c8ad2861b24346af89350f1909562d08cbf04aa095c1088ceb119a18ac1e186ef0826110458a84af027211645b0830c8827225432084130c79095631585a104aa2c5c5558b151afe056447b462b8b420f0c65f8bd10a62096c10882bd109a2fec38043c3809a38da1e0c2350b5632fc439862b07860f0458b85e1049e094431e8bd1028203945bb462b847208d431588970de2071444e85251afa13c4460462b888603945a98b1502b221f2298cbd104ba096415e82bf046a21345fb8896897319cc173870e87ff33cc51f830a87c70f8c2f786e50d65) (q (ReplayFast.packedGroup 6 0x1c7a0bec1190add0586233881e813f091c3db401b813e006c2e1880a813f20840b0809f0fe5058600d88d91015027e40a801b10160bc407e80f70fb21ef40ef8317081101be23f8507125210042f1401b902a006c067881e80db07141a28510803701bc00d8475102a10443ec84bf039203c447a86b3104219fc34a8697155a0cf41ed86c702c20c1c19286c5067e05f42e581fb156601b456d406f902a006c23a84110fb203c42e9838f026a177c037859d0b4a164440e87f30b0a0b7418886f30e720d5a037c4bf039203c4481837506ee05140be8cbd02ca027c037865d0dfa158c37c88cd042201622e9cd431205104623a8815082212b426c84e1155a1a543598acf0b3a32f42e9880f1a8626ac4df84171b69174e2ce86950d66174c2e885df071e1e3c3b9879d0fe632fc3928c8b06121b8c19b88890c9220823cec31114861e723c7c173034225ac3f9820d19ba0c443d589e28ee7048c40b812107fa0e1c2d98329073208c412a87f2882311d461186b90d6a208433586610cfe1a5c19e84110e6e2b3c53e880f102e20fc1598387132111d640a82010bbe11d44078a6f041a32a42e280df0fb20c0426f822e88eb08042ef8815071e1dcc3c781190246205c23f838708ea13ac28382b310411e3e10085df0f1e1fcc2d28725197e0e3c3b98309066e20fc25683f509be135465e8aad0fb21b8c32480f1173a2224410483f98462e223cfc1bf03ce04fc07887d88f1f08042ef838f0ee602cc19b8309062204d408c8123102e11fc1fe83870ade12e42268c6d05f91dce17585910a8e06843f980b3066e25ac2b0802906120c1c08e8e1484031d3c35c86b309aa1a5455641a18b3232fc2ca86a10c02048c5488cff09d60cdc36086d91041006e40a87bd12161c7c1068da10b5e006c06f810d021e056e3ec878303e6081c10081a1102a242c38f8da10b4a0c4c10685af03da0d641af82bb066e121412e80451192056a0d0c5a5120612fc1ba83771396205c58a845b0cba110c2b188cd118223e42e0881d0b2a25f200dc7bd102a16bc18982ff02f2017c00d80cb890a07b40ae401b902a1ef439585df12161c7c6d085a5041a158c32c896b06260bfc33386710b5e006c40e836b0b0a0ec4410401b8f7a1cac2ef890b0e3e36842d2820d0ac60c4c17f8179003618cc6a980cb1042308c03583f509c9032e19e895703422404065882e8e570c4c17f866d0d6516be485871f1b420834189880f0b5e350c53789ad0bbe037c17f8a290cda321238fc31306060bf408781788ddb0cf441046e7839224e4350c5a5047616545748ceb07021d543d786e3054e0844185855d0edd19ee49c886e8c63076c3ad83568c5f263c3de45db812a0d1c730872f0db1172631989070b6e19422e3c5910b3a161440e45c385de004c17844058dc610122cbc5c90b8d147e6ab8dba8a2304846dc84f50351133e26f86b4895310bc3294467819e20520a9c8c902a50fc608683f1101506d6102880b03be203c39b8817090606d40aa80df138106d6407805f00c2077c12681b518360fc606f8466836b1cdc40b84830d760cf44568621036a0fc2233c9c10fe5114e0ef831700ca056c24188170e6e2084204cb010811081608681df0626242c6de815305fe00b41028782882320541b785a31756114c091841108ce0acc4c081b31761119e41086e5184623d461f84ad137e2b3a229c30912ae0cdc41086e511ea330461f85df155a26dc324441186de04ec09b839f0a3e26aa0f5c687065e07aa1fdcadb06862d74362434b838a2db20fccd9b0d4a17b443b41b3854a168c6b88411073e0e5c027857111cd068e4c082a512ae04742868bab13820bcc0fa83fb0c1e06aa0bcc2e51b1d04a636a81bb0a21033e067812910161a7c0d1881d0696119c41081b308a6319417781f503f20c1c32f8179066e19fc2b444678252033c405869f18ca004c542434b8252202c1a584c7124d0d2e0678129101603ac07f88cd06a606cc22984b50cbe1d7c2e18a70836704a4493880a834704a440580cf150a03dc07580ff05da1f1404c8ac311821d7c0fa81f90e260c1c18581a314a638ca0bcc0eb01fe114c26384b510be38ca094c1290fe6033c0d9820d004a08441a5845506ea156c0bc88cd0cbe0d4e34186850ebd05e607280e902f21ef21a5c0cf0366009410681290fe6169411e8459098e132c46b87d901ca36f43de423d8cba110c1a541b382521fcc2d280cf145206cc0e884591c5212b426384bd099620743ec823d0f7a03d407288d4836704a43f985a5019e115c5e48375019e009c09487f30b4a28a42f385e50aae20740d9835301ca03a454487bd0fb21a0418981df0f3e20821a9c1290fe608d46f688c0836706cc6a185e7103a0dac2ef80cf004e04a43f985a5145233c412b82bb0b0625e441041b382521fcc067823b0b3233c40d8854703660d2e6e288d68367033c2a384551c6506c600e802504b104a6188824d019e037c04187d906062aec6d0410388aa197a067c1290dce04a467b80cf03660d2c1a988210362207409487d90206101c3de41038252033c0d9834b06a6208408183110362207408684671a861cc2203c87314bd0d4e18880b30bc60cc458087d88697318c0d942438c7a261c31d41b383660bc440541b3899e04a406781b1103a06cc18882eb0f8a) (ReplayFast.packedGroup 6 0x1814487832b03f624146d641a180d21f9c19e868d14fa01b44ab830705662ec408e82310c0218142c487df03660dbc1b9836d0e05060e3ab88f882fb165c3a9416182c214aa0bcc4ef16a10586248852882b712bc22c415588b2110c22088c082530a9c6c240cf8a8e2b9c2b982a515b6185c64f878709e21d4a05cc61d02522fb2035c441096e116202fc68d1519008e3ea87370f95006e39b887a801322fc016400780121ef40038161102a16bc405880f0036350c6ea85df0d7212b44d582ed1ad500260b08023001211d44054009800e203c0b0800909be1ae42ef8815005b03dc6544023800e04d424681610012008c102880a8047001c407881502c203dc4d5892b195100263ec8007102a033c40f8023101616bc3de80f10ba611d2003c161000e205c004880b102a00b439b806b0012202c0038817102a017c01687370d761ae42ef80b9103a354c10f81550f7a263c1a281fc82ab12140f6853d0a86145420781bb172a190205cc007102e00b439b88150012202c21780b910ce1ef205cc98f0246265c3cf8337037a21a202fc007102e00b439b858d0b3a16942c8881d0fe610bc16e886d06b60d7c19b83170c5d00b60168007102e2054004880b00be01ae25684df142a1f6202fcb8f102900b64108815029a001c40b800910160e3c00d88f50d6a177c2568d670b8e272c4dc82ed01d60dd42b1896b119e152c276895e804702e400d4009800e205c00483130f7a205423a841116121f62004c009000e205c18182ff041a19b40bc802d00be1ef406587370e5620842ef8c2300d625ac66085850045017e00480490fe6001c40b838f1c622052024c24d0622278c17f82e71b410026003881701be002412683250f7a205423a87371042370c61140098012037c0038817071e1fcc02487bd02462abc09f81410142113a024c0df0e3e242c086810f102a08340ad400981be001c40b805f0fe601243de8313021a20543ec89cb095a12fc6118009090a2062024c123155e11bc09f8141088e0284024812f912e0c2a02fc007102e093440a843f064a22ac3de4007800e120c40a87bd019e207c02f880b0822001c24187bd102a11fc231838f0fb212fc07881c9025e2084036813f028a059448185250a560464010843d09d6029430d86a10dea0d0c469412f800e205424187bd0fb203c4067881f08fe1a4c47a8c231be6330419b85e309ca02744818d5306ee234c2c2405f8036017c05cc32d0fb1017e0b98007102a033c40f84830f7a11fc02f812f0b8e02e2097c0f7019e207c4cb821b042635fc58a812f197a27145d588cb00fa208433c86e50dae0cdc2f1830706120cac04e829d109904be4cb8213043603dc067881f003612b435c85df186e156c0aa405f81ee033c40f801b09d6017c1e583db18f6177c567859d02b2265c10d8213162a30dc2ad812f02ab114432f868f029323041908ad0825f03dc2ce8c370ab62c54109821b11e632f44e288d116ee104c28e82950b9d017e067881f00be12b426c8aad017f16fc6b380f7132e084c6fa8cbd1afe230202fc0cf103e1ae402f850b0173208403ec33d00f9017e2ef80f7019e207c00d8aad159e16fc2ce88f3132e12ec257821b042630dc460855b15a20c84544400782c2205400387d900be1ef407880b9087a19ac5f086b48173017c3de8815000e1f6409780bf01e2052435c84ad08c20ddc35980f10d7212b44e286e50172080453e81c90729052609785df029219fc3728697017229f45674149902a001c3ec805f0f7a04bc2a385910ac608342b0837706ea02fc3f980f100360524405821302aa059422d806f096e060c410415581e20e3c54584f90462090440e8907038e16dc3ba4149902a1f64078831108ea1ad466082fd03921394333813f093a282a097c0bf0fe6001c3ec805f003610241c383fd062212e417e82ff1b42113442540bf902a001c3ec805f0f7a03c41c789c10342202c23a81c902ca04fc21e817c80bf001c3ec801b00be0cb4405871f1216368412680bf115a0ff41c3836b0cee3564103802d0f0502fe00387d900360cb4405890b0e3e368418980bf06be0d5c3d181e90bc60ad415c88210e4e0ff41c3812f065102fe00387d900360cb4405890b0e3e3684126831300be1e9c45683fd070e04bc3fd83290c021d6c1568d1f0136331437280bf05c104be334803f0d6633042ff405f800e02e419b805e81730cf4372405f9be61bb2003c00709b2119c35a400780be1ef405c88c9000d02e63768337040a202c40a80f713821fcc23386790b8e1b5c730850f0c021b6c1ad81bf0f3204fc30383051531001e40a805f0f7a08144058467000e06fc0f38799061201f414988210cf20d1c4cb86d70436084c275884d1822274a003c05f0f7a119c26782051016205407b89c10fe6119c03e8821132e086c18382310172234c04e85e3000e0b241ad40b9873215e203ec0f7061214341798d7f162a047410988c10d121b1c0d186c480bf081440581df0172017c18b845310c5017e0ef838f0fe621a41f8899302aa2ab4030805f00fa064c26f81b51042178c3f040b988ce046409780b90292264c55683090d660cdc2e88e610dd902e60ef835f01721b6c1f8815c840b10443de831303be08140868d0e88cf19ac330867f0dca0cf45044409865a202a192c90b1b42))) (q (q (ReplayFast.packedGroup 6 0xcc44b98046899b04d408081b0842b1fc40eb8837020326f45428215041e04020b7c17b047626042ca859902de2212255c8dd000d05be11d830b115a0cec19b8981130a18040b780470a22001a023c6870662011c35386a90b8213342c0416f8c0208ec30187c9000e0f0c2888331008e05bc43e417b8d0e22b419d833704760c2c4c089850b2a180404184ab0a3a2d6400385110b2a180c11d85990faa0f0c6448441001e197c2a7817a8a3b020c19b80070a3a1fc445081e711b9147630085118db2141c28486b112ca142e3dc81230fcd12ae45683370b2a1804255803489f307b412944f58882294c38b8876895707b424fc6d90a12001c23ac6b106b500d604188ad066e08ec4c085990fe2075c01a883684a70c4c12942a999820aa2045c08b041e0bba045c2ef05e20854045446783da0c4c227ca3b000d100e19086b28363001441540a3842e06c405143b990c214a21d4c2570aba08ae14c874083af36f44a6820d1695070e3498c2306260d641ab87a303ae1d6c2ed417b827204dc0d88bb305322132080ccf1020105a6384876c811733c438a40738046199c39387d511ea308c33c85df095a1f2c4b5820d060234f43e4402382f605a435a84d90f721f2424f849d07ae05a435985df00460b3c3ea862714ce1b4c30387d11aa6178c2ce82d50b8a1f0c04582e705ca1f04140822b00e60a22045c6750afa151404584ab050215846658369077105ee0b48cc1080e338a011c1690d661ad420183e90c6616ec3ea802302f600f40e141698cc205a2160c6b5198213920bdc38f02f61aec1f4802307fa0b3a0bdcd070b3a0fa439b81798a8e18245e588a702f20e043ac87570e8e23e431d863d083a0b02028c41702f6105c4ec82bf00a219020c1c18307090b3e003833d0d1a0fa435d80230e6e1f2416787d10b3a29f41598b31166a1b146bc84eb0c0a2adc1d487bf089e119c55c861a88cf1f243e1848d06de2bb4239444f867a1a342ce86c50c0229f435d80230cde10f422787c306de274440880df19ca1eea227c68d08c616cc1cc87ba87530cf434686c50c0a180459a8b31056629f43e486bb00460c24183811904620ea4337843d065220ec1c387c713a21f0a1d4c2b309d60cf43468a7d1412186c24642cf922a05a600386930faa0cf455486950cfe19ac33483e90bf60b5c3e8844f0f760b3c01181690f7201e4146874b1306282462b83a9091905a634987bb0faa19b423388b502d1119e4a081698f7e004e19682f1002605a216bc5fb05ae365c570444f88ce113c3e1446787d21a4c01186930faa19fc3348463867a1c9c1c3845393021b141188828889f1a4c3ea867f0cd2113c39383b0889f0e3c319824d0b7910e607f8b7e88371bdc02b870117d62772209c9e9000d05ee473870916ea21da059c17b01651046280853c87d30fa435c83e91b0e1ad21f4c4db07d22aa4203440d8be6001a204c42f06d621b2203cc83000d100e19087d087d313541f443f18bf2001a1f4c4db19c50f2e4778006877b0dac2d943bb916a001a129c253000d0ed6115800687670dd45078d98868b17ec0034341926a001a14dc641053618ea0ecc42f03b10c965708006864317dc00342ff92ee001a028c38511ce1d5402883e50ea506a627a8345032e36e40cc81a885f3080432b42e1884a161a16cc4d705390b262178866858f005c006801506c50ad62448366855b322c315429d853a136c6e5429d9742137c55341d983b2000a14ac5a3104909ce2608b5684df003c4098b4c84db0cf44ac424b8d8614845b48bd7084108a665188d10e01087e25e81f909de328c4a142078b4e0dbc65f823d08b10816207853e84030b5c00341fd8bde34ba0c3c0530b3e29fc20d839e82970b1c3fb40bd877a0fa41dd80bd1239035e16c800680c723446518a3080b712f465e83230ee1010e47a8cdd00c6308c1fa805b084a010c4f182ff045219c4173836307aa15ec2ff405b8402337420185e3068e092c3d6404380b60bf411482011846061c34988f507ea33746fd87970bc60d1c06b81ef0f5a092c33a84e5008621e202dc2010d26308c0c3866705f2052c02d826f0056178c54b82730e161b5a0a5c2e70366044a031c20119ca27a4492814b00c6178a0eece4911d5076e217836b0769068618981ed06b106161d98066811b06843f785e70d0e077418886870bce02343dc800719ca1f9406f8a75080e06143f8408d8fca1a1c2f38a750092037c04683410fbd02360f6831110c6076c046840c83b71b6c1af41a18c6606843f8869303fa1f6c61188f519820c4410081db06ae0cdc2f1830703de02dc11884e51212354a0edc2cf0db6354c27281da84030d641af83490db507f612681a10fe206cc3dc850d000e0b3c3f28997041a07f400481bf0fbe0d6c19b85e3060e027411888d3073209b20fec59d132e084c07b88bf0a1a07f44e9813f023a1b8c37b8c1883fb00243f241b3862e001c16789e90b6a0d7a0d0c1a100d21f9c19e86bb0c660acc57e8bb109d618040d987b9060e08c42c487df0fca002410087db0bbe0c4435c81fd038d08060048ca9136633f43ed41fd895a246c29b836f18061ec20e3c35f036b0b3c00341b3862e07b4240853d06b2000c26d8a470872103431041a1867a01a4346824d0342315c4ab830705662cd45988bb109de) (ReplayFast.packedGroup 6 0x24c1cc8d610fa2017c3f6888101e202fc0798043067a068c0e786b50cd2198434a85b1070e263c44541cf895a13a401f85d10b66272c44541a38d661ae434a84e88293017c3f680f106de32a423085df095a132c35c889e817f02fc049888100be1fb40a480e300872284188805f0fda05346b080430fa20e64078893310b102fe188805f0fda0cc405f8007120e227c17382e519ca089400c802b006233d43a8890882930cf4346888100be1fb40498d610fa203c436384ef04da0cfc5d88d7f0d39024e440805f0fda024c0a487d113363584419414980be1fb425f824d01e207246c440939102017c3f68149034620cc33683110106227c34a809309d20bf42a38cc90d71068e440805f0fda020c44f86b509aa387a0c4c377118105ee4cd88328293220402f899b0fd903ce18880b281c7020c44f40bf80be1fb41968007116a20ca03ec225000d017e02f80bf1065017e03e805f03ce05ea02fc1cf0fa205244508173067a2ec41598d7901c6017c17681a281c73274179405f85e2038c079833d00be36e40c488ca82f7241c1af414980fa186208ac0f705e612f44e9801f072902fe03e8abb1232364c6c8407d839e1f4418888331102052444f811503ce01f434980bf0d6901f603e88a0822b0c4441981cf0fa2220407b811511422ec40d182b2822b0c440e780070022052444f83111066073c3e888810bc60d2405f811500eb01d400340bf895a137c27084d9017e2e6208ac6b9031e064c069811502e20b446a94149862220cc0e787d114922202014c0f70cb61a2422e8b53005205220abc157159e05ea0ebc5e306b5073e4838c1482fb163c00341578d2e30fa096c12d02ad05ee63d86b30d2a1a5c5cc40a38476028c4e0413b8512001a080c227000d031e20e863f014e149a044c44109de1a2c361860d167a067458a815b11a21bbc01380c710762332038c689179900d62ca823b0b3226144568337067605bc0398135006a04ec0e7817d0202075c0ef8007042a12f425784bb00e2237444f4071847622b419d830b13022614301817b09ea21f429480890b5a01c210ac33b066e180466f896083af1fbc3438a6b097a29d41978e3b0a5618d400388030fd905f609a85950c021a4c36c84eb18b22582080c073027604d42cc823b115a0cdc3f281d711060404415417b8c062ada09dc8ad02de01cc09d899b13ca00d419b85950c02001c0bd81c3062624346af8ac082f720d434986d9190633046ff413b806a01cc0b788ad066e05ac09d81c3105504ee4f288828153242c3ee403584762604442823b130200d43f88073133620dc045c313061900d611d8981006a228c4568073026a16640b7833b066e0c2c4c2859502e6075c1f181cf106e228430188851afa13d4044808b063a1af2044c603047622b419d830b130a0224222844911ee2de2044c6030ad611a432f85290d222ada01ac8ad00e604d42cc823b02de0cdc4c0803513ca0852039c599047605bc456833b066e0c2c4c089850b2a01cc3ea817b11461a1c09d808902fa146405486a50b82327c02680ab176505f609183b90a5605843be877b098212f4066817c827708ec2cc81bf02762e5412d417b82de08ec4c080730faa0c2c0918599115a0cec4c28595122e0f0c382877f01520ee409d825b04720e3c2d0876e815308ec1e18639082e05ea039c0a90b3208ec0b788ad06760cdc4c285950c02097c0e782c108421f4c34986d91cc201ca210c981130a1a1c3e484bd14ea14ac2e08635014a327a160c59904762614456833b0152097c0e7816f066e0c2c4c085950c02096c16087070e121c4c3e48a530b2e327c44e86390a550b0636c84eb1a75073e0e780a1014e096a12fc599047605bc456833b066e0c2c4c285950c021b64275849f011308ec19d852904be133416080890dfe1d143b3842100a62f6a266c04d1a762eca24fc595047616640df81cd0276022412d8745058618e42908475895a3422160c23b078614a45e3863902f72de43b740a982de279445683370b2a1804054817b0fa6276c0e486d909d6149425f81b082f702a40b788ad066e165430086931cc21b642758073039214942568c2280e7093403986b506321cbc0d78358815316640b789e5115a0cec11d830b130226143ea88a30246276c41b81c902e61b9435a86b3095a177c292817b091e13fc002877f01e202a4488417b8dca0b020b7c8ad06760cdc11d830b130226142ca8601049a011c0b7817b08ea1f5445189db0dca20dc35a8cc1095a13540028c7f01e216fc5ce816308c20dd4644447586161b64283849f0a06141c18583e90d26048c47a8cc1081a2e020bdc17b0db2141c2858475093f2f543e9447583ce137c4a9417b91461fc446d81e712a505be023823b115a0cdc4c0816f03da05ec45187f103420f8c41b835b11420aec5ec417b8b2a180445681ed066e127a0b7c23b115a26042ca860102de0cb445c8007066e07b444286d90a1211d20b7c8ad066e08ec4c0816f034220da0b7c8ad066e1654300823b008e1b64283830b023206c4275859903da05bc4468835181e0c4c42d88b3090a0aec5dd416f84760c2c45683370b2a180436c81b10a0e13ac2cc8693034220b4092843f0b2e2f0c2b5865f0d221acc2ef896b076e084438e8560808f08ec4c089850b2a1a1c0bd816f099a)) (q (ReplayFast.packedGroup 6 0x80401a8091037a076c3d0831904560d242f18347069e0f2c03a823305f60bd40c9818b1a5a128c06d86c9002908ae04886d9095613ac0df8c010009076e12682010172024431981db0bc61b6427588e50fbe36745d589851a761d020edc633013a27943ef8d9d175626143a041bd8b4a076c02981bd0456178c04e8219112108ce04883cb03c609fc148817b1a2a005c684849d0c4d08ae126820103b6083409a85690cda12ac1ab81bf063223144d341bd81220cdc36c84eb17a218cc0de8d3b0455076e1268201017208644f287df04660cdc2b48649051a1a6c0ed42338122093410080b91122263c04e88530bc6339c324828d03b70fc44b741bd866e2ecc0df84aa81731094048836b0c520b842bf861f07da02e434d8d1507460e9c00680150f2904f60de8415114604f440480d5106e0cbc5f48353184a2a1209ec415114606f40ed81c5039a169411986850646221400781d1027a2ccc2af825917f2097414b8700846716943438885097a32fc65e8d991b3607e43788233191106f620a88a3037a20241518a57106d0a8e20a88a3037a20242d282f1095a221465f820710ba0a8c3f88e0b111e1a8401742f185e21fc444281db082a228c0de8809037e132c70582070c210bc620a88a3037a20242d2888506d20dbc1038053098e32fc11388d6837b076c0df81bd082a228c06a8837065e076c19b8309026e0bc2151c0d506d220220edc63307b60ea415181db098214ac1f083dd0d4a196c22c88848753221431981db1222228c25e8d9a854718cc1d4883703b6035440482a3110a24445b288a3097a14ac65e88c103bb12f42d2820704220772210c1a509fd10563198916854718cc15183db922e228a151c48f03b60ea441b80d510121a1425883230a4a177c27684970b4a0a8c36e88848547223c0ed83a9106e0354404885d07860dac1c3858b110a31fc0b287f1040201e415143c38b4a1a8411d85a083b70ea441b80d5101222140ed87f116ca0f0a1b4c1e706d221747188611111e137426b858b18fd0f0e06a8809110a079c1b484ab066e1ebc4c788910eaa223c1c2804d005e29fc42e4369943612aa0edc3a9106e035440486331222228c07884cb188e269c230888f10ba0da40ed859906ea1d8a1d4cc79065e228c1f1832d0fe10d4e4578c9906a50e561f88b1c871b08340d141d78f3201d40eb40b987ae1a6405c437180862012111c55504461772112c5a504490d2e0cb8ba8867f110c074845a8677177c3924155962e159c4d685650bd223842a5815485ab0ddc72542a3840a0b5415142d78d2a101a0c3c36f030d001e16b80068297052c003431d9132001a186c845000d0c066cb800685c72544003404b8096001a16ac74b000d0206040800681c30384003416d82da001a169cd5f000d023e047800685a3200c00342c59086001a161cbe3000d0b061c680068557193400340118022001a148c7b3000d0a3620a8006851724bc003428999ea001a143cc91000d0a164278006830306040034283990e001a13fc47b000d09f6423800684f71ac40034277926e001a136c931000d097e492800684b72424003425784fa001a129c27b000d092e143800684730a0c0034237858a001a111c27f000d0856142800680ef01dc00342038406001a102c28d000d01e603c8006839f0a2c00341a38522001a0bdc5f1000d055e111800682930b4c003414385aa001a098c121196a251a090c4bd14a2251a03fc07f00331f4400383131216023c49a801881c701fc3e881ed04a6068418981ed06be0aac0d1804301c61ad427485f3148e0b8a071c0430d2a1a5c3578b99173610ac171407f80fe010c402813500e501fe071889f0086201444085a5197e0484334866b0cc219fc0a68b7313020cf44ab804d04621ebc4c781190eaa222c1c28a7f10b201fc30d86cb06510486071889f0d66010c402888101c6227c2d28cbf0bbe1c94098843d0cb6197421f84430882158c2b0888b119a0dbc22a8451159e0ff43b58859180e01fc08c8121089611e423e88a108fe13ac56c824a82632204071889f159e1ad40ab8dfd09a9021e2cc875311821d0c11b85750aba095c04382c281c7038c02180351009038e0218805026a038c3f6814903ce11d40a48043100a050c450888101c61fb409a817b10b238c403f888b07fa11fc25c8007026235246e681ce826311fc1fe844d0ade11cc09884eb0d62281419b8964839f12e43c483011a7e1c3a0bdc043100a081c44041498286220445084bd0d0206740bd41439102038c3f68043100a04d4212814910b2014c11381cf1116122c09189fb028603d40df8205191623b2102ca9109d614f454e84dd1291073e4408043100a038c3f6814910b2014c113893f039e079c283821506e2284c1cf84ad0409089e07289f4842b010c4028053042a02742f1892912920f6c112c36f11ad0856448833710e20d6c44b8276839f010c40288810292216425e82068293010c402838f1c62222c0378149024205ee25e8cbd008620142d28cbf0766016c46b855f1c92225c1d48890829312f465e8043100a0c2c2d28235197e322c1d98d9b11820d2c44b406f884a141c23f838711be01ba071c083110102fe406829e80bf252c003404380be1fb4440804302f5024e240853c808735843e8805f0fda22040a4885901c6) (ReplayFast.packedGroup 6 0xafc20e85310c82058444a408781161f5409e88a101aa20242d2888501e232fc4c28bab173a058c16687010422221a039c8a3011a221402d808702ae36f401884cb062601ca043c8a3011a016c0478313110a35dc3c680f30062021c0ef84bd031a121453140f39146023402d8313110a132c039c9e50d0e07b4227807280b7221406a88090b4a1f5409e88a10bce016c44280d51012342404180af83ce00c2046c4ad1146021e3438073027a022c3ea407394ba2282037c31706261fd2034cb5f0c7a0a5c14c8306808f177c0e740318fca01cc3f7804700621a042f386a5096a02bc5ac8069067a2292018c7f1010e1f6c02380af006216ac07987d6806301cc3f780470d0e041c35284ad010e1f6c05784f90f7200c404687d71a1206fc36e87df00de38c43f3410780e61fbc2f38046815f01cc3f780af008d03b606f845712420c0a05cc59d136632d46534099873201941c985170f29021e043816f0f71021e03987ef02261f5c04381ed02f9021e03989f70fdd017668587c501322b0c690875e808f00c43f680b90fae0f6403987ef05ba011c3f880910b060fb432a85df030a1a1c2f18a750869011e05c87d70fda01cc3f7803100d21f9c04387b9008e07b4240805d02fa1f6a02ec317044201743c9810702590176087805d02b9011e04387b900e61fbc05c87d7141a0cbc02387da810f01cc3f786810062021c53a898117620acc15285c101d9045608a81bf0b99021e03987ef01721f5c043831114921f6a043c7ed00e61fbc05c87d705ba00c41ec81970caa10bc04387de832f1a04300856d0d8a0cdc2a0408780e61fbc0348031010e1a043f680b90fae0f641d88bb11756151432f844106de36646b88b48830b15a4324869b154d02e62d281130fb61fb403987ef006202e40c284ad032e06b40df81ed03de10243dc85e30fbe1fc434086dc835b182c2274197840200c40cb87df08120d6a0cbc5a500e61fbc0d9898b06b60c4c0df86dd0f7106163f680b902261f6c03987ef006208040c2898b06b60c4c2048196830b00c43f680b900e61fbc10081ad0bbe06143f881b30bda366c19b86c50c0219441b587df06de07444c2875c830b0804048818510ca194a0d9c0730d0e1fba0d6c07313de1fba05cc1130fb606b43ef80730fde12f46cd83b30b4a1fb401880b90fe21a0452f819d043e070c09a8313036625ec09883370abe394c36241c380e61fbc25e8d9b0766139c2d287b91a1232fc65e81bf0de214ac5b881dc836701cc3f78681040200c41b584bd0626023c4a283550fce1e8c1fe83870a2e15b415a8116835b01cc3f784bd0b4a0dbc103813106261ee205cc20100e61fbc25e824d00620b4405c81978f72081c3ef4185812215a432486d90d362a9c28483f108520bfa0b7c07314921fba089c24d00e61fbc3318a848167065c44b4087884a0ff43f880690fcd02165998235063e07fa039c0730fda0c9416b820106420c046d986b280e701cc0428db3068a1d3a042c0730d3e1ad404386b280e701cc3f8868d00620cf403487e707fa08cc2d58ac506120acc5888d7900e2046427580510fbe186c337846280e700c4212869300e6181c47a86b519821fb425680b309ca123c18d849d14ce027436983370c0208cc2ef808481671a7c043c4d5081a0a72042c5ab060e26141a5863d0e02093c44340738c4e308c3598cc1093a3782023c07d062a3692018c085008e00c43ed83110e4e1f5a018c031035a1fbc023868114be16442a3896c806306b43f780310bce1fb2018c0730f7218cc2ef81ad0fde011c04287db0b22151c2f285ed040200c402483030fae08341da8157197e2bd43c987df0186021c059833713160d540df8b7081671a043628d790c0212a2018c7b9035a1fbc2c885470c6602143ed80df001e00c4106807d076a0b543eb81130186021a018c2010fb6068c018811305ce0bf2039c5df010a1f6c047820100e6041c3c98157039e094c3d1844e80e702143ed808f0606055c4858792808f01cc3dc87f1008e06b43f780850fb60b4400c80af8bce27c2039c0350fae06b43f787f1008e04d403984bd010a1f6c0da807d0092206c06f89cb08b630f43f3843d0bbe19e40e781a305120d443c9826904d603441d680af030a11e2023c0850fb606b43f780b30622011c3eb40b3810a1f6c0b780b30fad01ce04287db06220c4c03987d6810b06b43f782eb17061a1c4008a6b03da26f407f8a850d0e29c40be8085041e1f5a0d6c22b0fda0c9411587ed064223d411587ed038606cc3dc84ad197a2eac3eb82dd0a8e1a7c3f8868d1302197c11f844104ba1f6c18886f306ae1acc52381ad0d2e1a540f8829c84bb1a342868997119608345ef8275039d06ce3eb82dd062e0c84192841303660d7c52382b102da081408089e68387164439387f1029a08ec2ca8601115a0c2c19b8e610fce142c6aa812301461f6c0e181a0845708ac119c08d0fad08ae2a385910476341c2ca87f10c063514115821111ea308c2ef8345081a12b44db8561154e2a2c1ba848f118233c422d422b8b2a18dc4b541db88be0cfc417419183b60c8435986950d2e1984192800700460c4c6468191089d076e0ed83210d661a5434b86e50cc2001c00b800d002a1b7a0edc3210d661a5434b866d000e2c740dec3110775036e126813d026a)))) (q (q (q (ReplayFast.packedGroup 6 0x45c19483d90491042e085810504460f52099c5f5085a194a003c0070d2e100a003c2f90266001c1b587e304da005217cc00706d61f8c13680168267001c1b581330fc60034136c4270bea0be2099c00706d60d941ea82b506c60d841e4826d07fa0ef4418856d04921cd416e8099013604cc23e81bb035e0d6a136c16f0e6e2e02003c321000e1a5c35940fd862e077c1af40318062068c6228170800f1f8c0c883b5000e25bc42885f501f9001e1da826d000e208a07ec3b70d7203f41fb82011342068a136c16f0782166c58e83d905ba1ccc106832104da068c05a8436878305bc2fa89b1076f0dec35c43b590562b1c41281fd07671ae425683f71ad6083410081a2854b0a944b1875c86570dac2a6418f8d1a0cac59d86c6823301d40c7402789d6046430d401d804e007414843798bae068a0dcc47903720de21d8c601063d0eb601f830100b60ca4107838887530e144ae43a780f2068a05fc333187230bc6138213017d075629e87e903aa026a0f2c1e5072614fa0c5c17b05fd05ce0b984e480f705cc03d4031831600c20c7c18f006107560ea803083cb079401843a389be00c21d0c4dd00610e4e26b803083a7074c018407580ea00c203bc0770061042e08580308223044401841e383c600c20efc1df00610416082803082130424018410d821a00c21bdc4e100610de635d851286d31aec31643498d76145202dc6d300b50d1e36b805a86731b5402d431f8db2016a18dc50900b50c062a8805a85f70d2402d42f7868e016a17ac50f00b50bc62a9805a85d71b3c02d42e18d9a016a16fc62300b50b6630e805a8123024402d42d18da2016a166c42500b50aa634d805a85471a6402d42a18cf2016a067c593019d08a60ce8228853b151c1db40bd80c202f214cc3cd06010a5e26383b2852316a44ce41d9890a07620adc44102b50a3633384b8840f01f41034007879a001a071c16f01c50a0e16e887e82db121423540e18bbe038205dc0bb02d909fe16f8e0884bb1354566425387fa145a127c04319b508f60218cc6846705bc071883282c71ad43598cc1081a058a115c2a1156903e6281805a81cf03e407388c0843f167422f88970a3d05260a483d90639067e0cf890e841f141c02d4089895e0222103c1b50275064e0c98030831b063401841f188fe140400141e78e6e376a0f0c4d9006101e603c8030829b053401841dd82de216a0ebc25b036a260c09d41c38cca19bc3468452823f047c41a40938a02024a0d9cca7104906b6280853a81df03c4077882a82df05bc26a832482df1f8c0b741a78a6a12143298657071613ca0ccc37506ee20f20b7c199064a136c0b7419983321a7c192829d0f9e0dea0ccc19909b60c920cccb1d05ba0c840c483e905ba21fc4b7869f0d7212b414e837b032f03c44d5418983da22f20c2c9cb02ad058e34f84ad09aa0a740b1837a830330340ab416382c6055a0b7c191158d058e50a8ac682af135426d8b80828301fc0a0414d82e60b620a0c833144a227a080c6db020204ea06ec4fb0ef61c6c3a981670103172c5ef403b900e1eec040805b01ba1cdc3ff814d0cce19cc17382f705ca1e2c4f28957056600c408c84eb00ee11dc0a0848d075600ea0a6c68102ae07244728c6b098a12cc52f8d9b0bce17b40a688eb014a23140a2415780da1a043fe84bd14ea32f42ef88390402073c13a8681067a2f7c6bc81670e4207e206ec05b05f60bd46d086810e6e255c19e8bb113021ffc08c8d79054a113406e815f17be07ec2e582790e7a1cfc1e284c103f1053620c83fa82831cdc3ff895705660464275847708fa0e842464081900e02043dd89e500621a1c0a0814d14ea1ff20a6c5df10720a34100834f068e075c0c5414193ca00c434380df022204243fe878b097a3664007846103e632f46cd81888103279401886870ffa29d42ef8081107208040c040818d0e177c41c828d04020cdc2f18283010104f606f810d135e00c2094c36f0261041e1f5805a811b37640cc8bc6811704a40d3824280bb305c37a405b910a017402d814d080e0aa435a405d80ba1f5402d808b1145016e02e87d5027a22842ce805b106e01743ea813d1142041c046888502430564179850d001222fc109806902422134096c6f5028104860e68c1713a5044e0e68c170289041e02e87d500b62752046c05d0faa016c41b808d01ab083c11a8abd05e5023602e87d500b620dc442839b01ee265c56c8c0711220ce4426405d80ba228c16b888500b620dc06a803101fa02344e0880881e7135420840d580ba228c1f183c711421ae42ef834518fe123c046880900b620dc10b80d5110a0bcc07f80eb162e1c9438e8bdc81ab02342d2880880bb016c41b808d10120cbc4428495117200c40f0805c811b0234442409989060ff404c408d80b620dc0da8c15133600c2045c05b106e0cbc1bc849305dd01ce371841a80bb016c41b832f00ba0b0c450405b81aa2024039885d00b622140a6808b0faa0b5c35a8cc1078e31fc01889a909a9021e25e812108b2086411e405b81aa2024451807310ba1694442836f00b6179c450813d0faa0c4c098846680b701cc42e888506de035440485a50b8a22c42b38031095a08346de805a80e701cc04587d5010e00c4442813d1142035440485a5029a133c65f8bab04aa08d41e081cd009a) (ReplayFast.packedGroup 6 0xa041ad8101063d0a0605782fb076a09ec03a835f063204140a08281020d052e057814b0ffa1fd43dd8a25020a0d6c1008371065e0f72082c0af05f60ed417b827b020a0d7a0a5c0af0806052c1ad820114ae20ca0a5c2cd015e0bec1da82f704f601d41af8319020a0e4c1d08141029604bc21a8d0303160ca2082c07503260464082814f07e60752201c5a5015e179c201835b07630aec13d863d06360ec2201c5e7015e0cdc17d83b505ee09ec04e835f0632102c4f78403095a083c24081d4881720ac203cc4d11b1100e2e68cd3105a22ec46143fb92ea0d6a1fcc46f08e2125c223878487bb179c1ee431580fa0c5417c42d38dca058a14fc5e70b3a0bbc109821b053d01ee16981cf00f604ea155c09105550fde1b785a3104e0744263821c87eb0434189830285b3103458e422385460b6411143ed8bce02b21f5c3e90fa50f8e256814d13720a8c111888c87c323a40c943dd85de084c10d86ad0d4e131c34188fe843b0dbc2d18ca90ace15843b480250a961ed4370872904390cae3008222822f0dac19583ed022d0f6e1af83d986b20bec13d43d581be0632140c8410715040618d827a8017002c1408100812713540f68092879b0ed41ad4139836a03f2065c3a30d71013609c804c812f07b424280970195046e08d854287930c4c0ef835906be0bec20540418a7e010432943c78d0212c42778062875b0d6c2998652825f18042ca8090809b013409743a5846a2302115c22b031d0de61358265073226221a4c3b506a901ee1fc807a846f0d5c1ac823712e90cce0f78af0840b0b6c1da4033840a073c019807a84a307b40014063833a018a08bc2cd01220ed408b825085f3043418142e785ce2afa17ac7051916013408e86eb046a0e92171c5e713dd0b2e1078346856f0de409d426d87021ba2128c0910671076641a899b1105051e4ed87d2813f027c3d1411b81ce000c329849d06920b42083c65101cf039c020828681cf039c24e810703da051a020c4230081041e02085df095a297c2ef84ad02de0bd2073c0410bbe12b40b780e714be0bd2073c0410bbe12b40b780e714be220a073c0410bbe12b40b780e714be1f4a073c42f072601042ef84ad01e2039c1c483cd14be05bc403842f071e16341b5826d12d607c465f8211037e051422d82511515039e02085df095a297c1c9816f056e02fe4ed88348083010416f80bf01ce12740ec839302de0adc217810703e2046c0d88883185a1f2208dc4ad0236223441a8a2f0fa5046e2568a25105a30343df40e780820adc2e883f502de2e845128ac6808302fc073849d063e0e24083804105f60ed4205816d14a9039e0bd80e6820f25d417b811a81cf02fc1fa85df01ce192c1b585b7163a25ac10b8ac70082046c1ad40e7885e0f3205fc3f5017e16342c885a30b4a024408b82cb0ff102fe0bd816f01ce0fd417180bf0446214c42884ad087e177c17a896f020e151c71940bf81ce05bc25685df05ea0fd42e882b7012225bc412896b091e0e4c10d80be85c70aa4151896e81cf05bc25685df05ea177c25683ad06de0db40d882f90ac6084c171848f07260ccc3558a690d06039a17cc5df095a0be21d6c5df095a209c2b081b105f3196435582e306660e4a17ac85b1106168c1b788268447083c150805a823714bc17c8974808301042c884ad0bbe0adc1c482f5023601041e0872705ed046e0b7822305f60ed4205811a85eb0cdc00282b7071201042ef8313069e0bd41da809d075a1eec2a38e0d11a50eb6456804085eb10bc2ef84ad05ea07c452f82868447297c403404182f601041fa85df095a05bc1118005079205bc23380410bbe12b41c98a5f06cf1f4c42d80f1195101061e483c707b20adc1fa82cd075a010419484a1020d0ca600682c7002e00541b38328875b0b341e483c707b2175402083ac87930adc217836b07990f1e1e3831307920adc1fa85df095a05bc1008655081e14e421a853502f60d6c1da82f507fa297c3e9880710b61f345d0837d143d0f1e15b83c7079b080432a43c9856e0c4416e8655078f14e422742b7879a0adc18885d10c020fd41e38b1d0b2a0f221e3c00507260f3415b86010bbe12b41e483c70b2a25021e6c2b706260c4432285d10c8618041fa85df02de1f4c5d083c507260244436800505ea03c40f88ca910b50f262ef84ad07990f1e0788c3c856f191c32183c9078e0adc1e043c98bbe12b41e483c0879b297c04843c98c0205bc2b682df14be0f121e3c07d04d50dfe3ff837f0ff10f162ca8806878325d422743bd815e0d7a1dac2fb05ee026a1c4c5b7085e23ea165c3d9059a016c19c852d03760b2a1b0c1b303610be616f831e85eb001418984ad02de0bd42ef8a5f04da03c43e942f587ea177c256816f072605ec111426d94be09264e5888c8447297c5d0404182660b3404880410446296432a811700b61274271852c822f0b3433482a905460b1c08b422381220b34205879105f6122419c831f022e0aa415182f5058e0e2421383f50c9d0106048804104022962020c4ad0266010433f82a90546005c5d08b1d04921e4417b86a906620d5c1ad8313015e036c6714041808202441668d030672016c17b849d0492005c0bd85dc8267001c16686e501220ce402d82fb05ee102c04d81330d6a1acc24e85ef001a0b1c00a8017056a)) (q (ReplayFast.packedGroup 6 0x1ad40f08822828f051c37282d719821ad40f08ce3020a2b1a0a3c6e50159029637280a501a5027e0328399013e057209dc091100e216c16e8116813f30ac36d809e825f0c4409582db0db604b61da81d306b104ae1ab835f03c60ed2087cac90d6607840fe40fd92160c4c18182fd021e0b941e940a583be0c5c1ac820501f9016637b877b00b213fc052852282430564096411f921a1e0208dc36f02b6209c25d821c809f0dbc4db815b052217842f4804f10f904662ce836f082e056c1488397009e0e14473875711f20a6a082c0f70b3a048207ccd671a160bbc1098c25118223e425d8375104d01de0d181cf00ea01dc1a8817e81af0d1416c40d38d6621d435a40b58e4a18f437182a70e0102b635986b503c22b3a04ac2110dc6233437b80950abe056c47c4095897e0f4419f85c5012a1bbc15e821e812b12fc1a540578b4a12fc22f833f02aa0dd458b8d8d07a21c9437188c10dee015c12c889709e21762030c2a10671002e4f280038016000c03086e506b202b418f852f0d69018600583b503de050c1af400b8006018418b83e9062205bc37280d7041e025417d83b505ee0d3c06986b90fd214fc2ef840d08fe02d4620800b01f203bc4ed836081f3046458c819281a71b9406b82a10622135406940d78dca0c440b140d389b60302030c0030dca018404a80d307d21ad425683a309aa136c16b81811045034e030831303da000c372835b04f60c6c1a382a102c5018600186e505f601841f4831904ba1acc35a8005198212b41d180f113960b5c14282c702ae003400a82a1041e0d9439640618626000c372834f00c20b4c04982a1090208b4060c2d705d10186372820f02c5010e2ce824e800703040218061000606d4162810106ba20d40f681468183010c03083330769010e030800306220c5c3e98043017e016a04ac2a10595010e0018061062e1f4c188883513b60d341a783b5066e000c03083170fa601d40218435131e03044468267041e088c06b81e51741010e1a6834f076a0cdc0018061062220d418b87d30086263c446820f025610c442d80091105000e001806101a6010c16e81050a8222cc1ae809505be02bc18f853305ba194c18f80f9058a062c08d410580c2034c0218003062e0c4416e8101020a25d416f831f075a03e40bd811b87e22b1c6168ce2820b0c4418b801081a7000c03083ed00b706d40804003800604141da81ef00c20bec36d805b086a14fc07386570666039c19b82630d0e0cc44dd81ce80b7000c1da806100860ccc1888331023d000e08283b503de018417d86db05ee01d408d8003086a088c29f80e70405000e03082fb076a0bdc082811b05420ccc03a81ef0db6010c2ce85e7000604ac20785350c7604640c9860101a6129402d412b80ea14fc06083a104c2068c09d85d70bf9000e0ea8003095a103c352863b0cfe0caa08dc6db031201d40f7812b086a10cc08d412b80ea1b6c02185e70d0e1a9425681190326034c0b883d712aa080a08fc29f023d04161da80610666083c16883b503de018417d86db062e0414343833112e6010c21a83890237122c08d410580c20c4417082eb01f20ed40f782fb0db601d4082852d0742030413082b705d1041603a81190256064a056c63106b1018603080ad100e1694082814b063e18041e282cd029e0bc41a389750cd20aa41ad8ba1057609ec0ca8985177208b409780ad100e0184166889f02da048c5438231046a0fe41be82710b7a0e3c718888282db223423f885b030e220a0a5c5a5066e0ed404e889104320b544414105900e13ac18d820f04f62234091830908da0cdc080835b194206fc49c88ec815b018408280ad06e208040a5816d063e0b7c1fd416d866e0ed40f784350a7e000c02080e70122195c1c5898f08fe1ffa0a5c0ad06e208040a5835b01f20c6c4ba853305be0bfc0c58394829703e418d83b505a210d41e5818b163902b605685e70b3a052a056c0ad0bce0cdc1da86870d4e263c19787ff03620fdc3fc847f080102b62f3831b041e09ec3ff848701590416030810502da08dc18f828112ea0d6c1008a57054701fc41942818c0216541784237863609ec1ad8975052606fc0808237050216940d8807f01e204bc1d6833b0cf50a0618d827b0202083c4168e0b036108de616810082db0ed404e83370b4a2eac4c28741177222420a5c3b1015b02b408041058bce04141f685a507620402082c061026a179c1da81ef02950406057835a80c3040440383eb020a01820a7c2cd05460c0419c410587d60dfc0b5883480c3201c1bf8835042e07b4441806106b608dc13d831b063e18042ca82cd06020d1c0a682a90a7a14fc5d0814f07de064a030c1ed05f60ed4082827b00ea0534030816d10b60dbc57a830107c50186256820f0a5a22340608061199e26e2080c10106520dfc19886870f7625cc3e8812f04020a044ba82f7063e0eb407c817b07e2338a140c20106b60bec14083b486ff07b418983da8653040419487fd144e1fd2194c10102d6020c0d84101815e0404194894107b20ef2194c0af065208dc1ad83130402301403f4329815e0bec1da827b077a0c4c602807f025e0a0621a83cb0316010407c8ce2829713f46844101815e052c2c881010ffa1fd43dd8a25020a0d6c13d831b0a7a1214240837e820302bc20185950c02) (ReplayFast.packedGroup 6 0x265c6bf8b15042600a400c40a380061f4c16082ce8133000c39b80a3062e04cc0a4888d0132216a051c0031ace151c346899b13022ec419e8a8912ae2cd411f822a813f1e941d581af03760d5204ec2d701a61a5c06b83b71639017e122805e80670c9414c81390826071c0f482b1006500fe1cc88310b1200fc15c8368806f0c5c3128483013200dc04f409586220b741de40918cbe1afc183408781e207246c54079870e009a02cc10d0f9101363dd82210f81009e19e82b312ae070c0134039867a26145d88d790eb900862c88295013201e401c862480332a2437188c10eaa183c136400d81aa0e6c202400b80061cdc44680df026a1694399843901d628a4470885b12f611642418375074a0ffa001c003001a002c00c85e70d0e29d400240198032000c010800d0016036c03f4021801a000c4f28003001a1a7c0058019026a00c4010804306e2179c65b87fd0077012408481111a6500c6188803a80430084097803a8033003400189e50006003400580310b4a00642f3804d05c612f43e4404d8626043417c81df041a25fc1f0807504720d2200cc00b00621694001800d00320f2401a80910f8600141b780868063000c006800b1282008402183710bce32dc011c7c9062a1ff2005c00300162794006400b80060034005804d006220cc06d8833004208043fa86871756016404a85df0d4617942f682ab014620940528923041a068c03a83b500460d6c16f809c814b0dcc052835b037e14ac29284190722033a051c20104fe012c1da840f13fe0d6a04ac68714ea20aa02cca6b17ea1a9c1a98c391932177c3ab875305561e1c2a3865f019a0c2c18482410fd61c0437483df181211941c0404d800607ac00640238ca6194421b8263074d0086100812a8017002c006824d00421efc52d8a848043000c00689e5001a000c0108023106600c601882e2804700840ef800d000608041ad83b500ea1a1c01886a50046177c1c64031897a20aa011c02103be08041ad83b500ea21044128d6b105500860068a570015007e10b85a50061002e00f800b0019007e00f8003001a00840f587be8043000c00681eb00dd007e011812b036a1eea006c0030042003400f80590146227c0028bab130a169465f806104aa0bd471882350efe02a4072804d055a225c09b809481532b646bf8b1510fa21346038b16814700142d2806110b638c41e1809080c332fc4c2836f11c6014c108822718e621344764059804200343e9804f811e0c4c1a080a8804704ac0ef83d8803f0084006880700fa06d418882c506be0ed405d80b1016e081c2eb81d6802f201c02483110682367a00ac8070622012444181f301be01f40da8159002a091412d826b008a0e644fd811910b500560ac8b151afe151c453804f00b20a7416a85e1003e2b5c43e400d80061b9435981910d6a33040308043004600340e484ad0bbe03840b9807f01e22c242478d0d027e24e421081a50efe23f40898cbd016a2242006c6e50d6a12b435985df19820b5c05681e101c2005c0068015197e26145d58cbd11621c9417a88491c621dfc0e68095883a0ee2011c1910086018400180a30dca1ad425686b30bbe33040c880e102e601fc24780950626209c011845f067e1c941ba82cd1182180c2ca40a38dca330435a82d7018207841898ce280c30644001804300c2028c0e4819106e21b9435a84ad0d66177c68683d1137e03840e480f11612209c58a813f028a0ddc6e0842081471b9409780d280c325041a0806100461eec33383ba80c30184047809b92161e2a04ac4ad0bbe03840b9848f104e0cfc1bb8375012a083407e82fd0cce008a04ac8cf0ac501e61cc851a80b301640e6884d0241016609f811d109a2334089841d02c223e202bc3071a460c22018c3af0145008601881d90062015c010807900b220aa03cc03100ae000c25f80210b4a0cfc22f8035026601643df883301de2e743b2889704a9016662189c08043008435b882a8043000c25f802100e61efc07781c9181a31dc0b28d0d027e20b4412843d004d008625f86e50a8e164419f80730f7e03bc0e48c0d028a31dc3b28903162a20b40108059054202943718339047e29da039cc431151015e3728031000604d403985a500f220ac25f845f067e00d40998833012a04cc419882b026a23c402b407982d601ce03087f513361ff2030c317038e104c0f483b48063000c0188883106a01cc3e98a95106a1f4c4418807036a04141b8806102760aac2ef802c80c320d444187d301ee265c106821b00f20aa40528011037e074c0f1813f0136048c16f80611119029619b82af076901e614381a3039e01d403c83b51742004412b809d83a6026a039c13503be04e440382170b4a1ccc42d89c1014610e40758a2911c21164039889f01230244100811680e7169405182cd042e0274063835b0cfe0aec13d865f13ba06542a58557182e01ca04ec337076a0c1c184809d016500c6052824d00620c64060c12b028604b413d4031814a052c0ef824d0dca03040ae81e106f62b1c206814f0602042c018415d8dca1ad2060c2cd1382037c0ae837b03c21b9406040c786720d1c1ad860109d60aec13d80c717b2065444b415d8d72064c03a824b0799052e01a80a480630bec1da827b00ea00c20a3c11904623592052c003014a1b940a382d71982))) (q (q (ReplayFast.packedGroup 6 0x177c05d844e808f0dbc26484b7004e0fac07880030b3a171448989d10bc223e432d87570ea61dec3b2898d165e18241d4401190b61fe418880468013020c01383eb01e2004400489c100d5002601383eb00221694078800908c20dd46fa89c5197a32fc025c003173a16940438765165e17843924009804e0fac00489db00d500262568009071e132425b802707d603c400180110b4a2e7465f8067012600d6392806317ae18ec31e841f057a05a2004c011004e0fac0048a9500d5004601383eb01e200d4008805d06e205bc21788070096039c14381ad04910176008802707d603c423083770b3a30d46fa8035012e272c1c7876500f620b423f805d09aa136c5c88b930d65017635c809317220174079407b997a167404c8996802300d403d837100d605bc403842f0096177c0b7802707d6028c2c88409005e0044243888c8147132425b80f10006265c10d821312b630dc0bb84510ab62b4432f8689118101ee01a802707d601ec04bc027017e0faa03dc59d01e212b435c85df186e0ddc1c780270eca01740088337131e01ea02ec1bf12ea0514149805c80f703c400184c9096e0cdc03887530ef62d34159403580f6009c1f580f108c20dbc01a407b804e0fac256800900d60cb44ad4009804e0fac078807b19520024049c5df0d7220d203dc02707d600d64ed8824804f009c233807f00ee009c233804300fe01ec04783130146024c055804f090a0c4c04781ed03420d04054835f012e243416b836504f6037c01a81b70ade0612055c02703da0c4c25680a9009d02460018d07012223e43af87250a921a24544808681231d5c71a809081531ae4117835f042a0bf2051c36f0172022c2f085eb06de12dc26480a315ca274410886148147037c0748303041a2352049c341023d01ee0138313011e07b41a081c7121a1e2a013c083004d01ae1198834804f028c2d280030126117c05488350466341c0358825004e10fc6d4833f00f6152c6b4407b8006341c2d2807b010d024621f80030eae23341c1854b046a02445e14027800620b46ed802680d7169422f836f0b8a0cfc03585e911aa084404340a982d6028a049c0a30b4a000c0f684ad02d620d411986b90bbe2e4468385c50e4a024c412882d090a14f404584eb12bd028e4cd81ed0fea027e18b81c68133084c0018c250dc6230447c860500e22c4c31d80ab1111022e07d8b7e810f000c46086e300e22c4c15f888880f713dc4af407798a2000a03ac9cb001e23043a9886a80cf03c44e040658006151c30488a70485018e07881c1170e2e9c03888c080ab1694001860912d625c454d404d83ba2162023c22f077500f6001859d0bce1a042a3860918c2022c58d40338c0209b2015c003037614b413282b905fd008e4b480028043006c00180190d0204d40f5882b10aa008a00dc0190d3e0dc4100801b00421eec08a87f50062000c01e87f90e6e00ac03c87fe8043006c00c80210fea01bc01e80330ff100f62d181288067006c00187370ffe00843fa808f00de0dc41008019071e120c015836b04a60e1c6d082b5017a0be44188d0300f500ae25e80030d02151c2c88a75026217942f6806306ee28b41e38a890aee08fc460402193ee006200dc3710402006425e80030d02006c4fb802106de35ac53a820d0bbe073c0ce89ab08b2056c13a80df019207e402487210f7e31dc0b38bde8043006400d89f706e2080425e8003004220943e1804900fa0c4452f80870bbe01dc088810904421e02010c9f706e2080425e80030b6e008452f808700da0a5c2ef85e5197a00ac01e83770abe00cc024807d01be307c0e78b15046209d40ff88c08067000c39b8032807b000c39b894701be0124019c82d03ce009a015c4bd00060a5c34085470b220f1c03181f9145a1c8439f86e90aee059c309823f004b09e45ef40218b6e000c39b82010f7e1f2c024807d0622097c0158c1f004201341fe8247089a034404f402180061a041a8804714e9006e00c84bd00061a041b8813513ee006c01085a306de35ac53a85590bca17b40ce89b9135611640ad8a89004a13d40fc875303ee1bec3aa822903ea01541878dc9070900864fb84bd00061a04412807d10ae0fd200dc3170402000c14585b700ca126c186831d127608c439b87a9105a094c24180210a8e356c6ac401986e2000c00c88830ffa0c8419282c1000e00cc033803d091a2c9c00d8a1f037211ca033c321000610ec2e4403384020c5c019401986e20064033880703221fd2033c371120e02641c780a3015a1f4c41a80a918ee012403e85df1b3e04440d181cf041201d4033825a815b0dbc1908325095a064423087bf076603c45c9810e81470c5c0198835027a012204cc90706e20264051885b106a16dc03e8c1f0462260400140a380060c841928007095a06442a385910f7e20942e4804b0c02103c3748575165a14ac1c081cd038a1d5c12086ee81330c5c019885b051620d2019c3210065006600c880713360272014c68d00050066001890706e2359c00c836f13621ccc0ad8127041a084c05485df0132073c13a80a312b601b401488cb17bd02a62d1811a813304d40018733041a0dbc0ad89b10e6e0c5c0ef8355039e0cdc13a8309033e1a345ef401980061cdc04c801902662234052c07910b500660018d670e6e151c05180f712b6) (ReplayFast.packedGroup 6 0x6640aa401b843600042ce8b151afe02640148d8280230bb40758003000216740448c2501f223e42a4868902061da2007c0050fa6003c00280010272201c0ef859d042e270458b800a800b001400186810002313c00d40058002000c34084bd14be17b42f28c4f0e4e00e2000c02b004a16940028001015e000c008888312d220ac1898467004e0be43a6820d14be2c5c6a7876109220aca015c025000a0004001802b110625a40d8402b815e0e8c684402580021ff400280af013e00040018011110600944b4882a804b00043fe8011110606d400280af00060254024831100fa2204084811106aa00f415a879b048a0b9402f820b06f10046002800107462a8a004c00313022ec40ba8bde800300240008a57000a02bc0088025004e00040018681001216946cc8833040226043938bb1056618042758041085e20941b781d10549009e189844f00fd0096008800100061a040048d990d3e0014057824d1a1212b40a080e70d4a366c1008101066e36ac30081070ca610bc1c589850eba11040e885571c65004600080030012001405785e714be12b468480030012169400086811b32179c3928a5f096a004402a8cd3004a021c4ab8125018a20b403c81b2804b000c00280090b4a00043408d990bce297c25a8cd306260be407680b9041a255c1598b171622024413740118b4a2f7422b89c0800300940008011000a02bc004816f01c608cc1d186b9047a177c5678a6f009a121429e89c1094e0f52012c001002200242d2824d000a227c1008467020220d410b8025095a0534073802b034e09442178d1d10b5009600480010022227c2338835042e0014001868d015e1694164885b06de236457180df01d603fc042818d119a26142b2815f0e7615240124011800600140048011042e169458b868d1662359c17980eb16662acc00bc957067a2c440c7401180020014057800f07461ae41a28b97062602a2007c04f1069000600280af000600242d283eb197e001400084ad197a255c4c0833d17562ec411a822a8013000c0078681000a02bc004801706e20804161835f06b61fd403783370f7e0a5c6d58601071220941b781d10021005e0078009002e0f3c3fa4017802e003c2f3800314be131c25a8005015e00240be87bf043a0c5c4128ab910c5005e00785e70006297c26384b500061a040028010801f00140578009001e0dc4035816f0402201c0c483eb002e03dc0b78a2f13562234026847f085e16dc2a181f1123d005e002820103120fac07b80af06b6000c2568017005a01342178389050614fc15c82870a0a099200bc16f0bbe0f9c141885b0b460dbc571845d0426086c220844309a1003e002800f013a201a007c005015e027c1f580030b3a0024002868d1662005c065805b0bbe0cdc53e80710d8e009c413837506ee1a344c081ab03f6003a013c00509221ddc1ba8d4f186e158407b80f51b6d005e0018b31106a03dc62b82f314f2084c0d5400f8566004424c8bde8013001400180af0012003c1b88201012a0d6c19b82971b56281430084eb0082103c21787f90b460dbc0e88397130215c4152400f8012179c00280af0006297c256800f06260c5408683f501721fe40c68da1090a0362007c00300121a0400285e714be12d4263800f128200461df8bab12ae0acc5d8811d01b9003e00185e70172003c3dd87c3036a01f401e8062801f16740768731007a0ddc22880030d022cc441d81aa8013001400483a300f5002600b80058012003c002816b105500160048004801f00243fe81b50362062403940098006009c004800f0b4a0044265802f00fe080452f85df0bda117c01980350f860cfc1124035885e194c32b86010b2a0daa019c0110996003c2d28003005e117c52f85ed0bca1a040788e0b197a37d44d588cf00ea2d2468d81c1168900be03b8011801e0934004802707d600441c7802f00fe038c100842f00660a1c71880e7035a2232019c6570ca60dac30083c4805f009c1f580f1001e169465f802f138a0cfc6fa8c35009500be001802707d603c400784b7099200cc2f0802e8067132425b800300220e3c01383eb01e2003c2d28b9d197e00d2017cb9d158a1d9443e4011804e0fac078800f0b4a2e7465f801106de014c57289ab195227441cf83e5042200bc2218b048023216c008825d09b60b5c4b7402f804e0fac078800f0b4a32fc25684b700222b942e282111129004642d825d1a961ae2007c05d00220024013800f0f76250403b8082801f01741c780110996000c0788a5f0bbe179c2f285ed06e2382c0078201085e0a0c3ff87530ca600bc3aa803280bb009c00884cb0012000c52f85df008e1eec0cb87f88023009c1f580f1001200444d5806700ba097403d82d709b6272c0ab8b1d058e11fc188828d07750176004802707d603c400889ab00ce201c18880830012201c03e8311004e0fac07880111356019c2ce805c80cf216c3fc825d1a96011a008c009095a004403d880700ce0c44041c37113160f0415c838880f7097435c822f037a035a033c02707d6167400880f10012201c188807d00bb017440381b500061d94032806387323534135405d801201f40da83110092177c14482e705f9011e03e81b506220b1405d835e802312b401383eb01e2002400880470b462b8c1b880e3041a201c1b382c50622)) (q (ReplayFast.packedGroup 5 0x22b2005c001000a220c00485a500061cdc43d800b096213045d88079130200e41528851046a172c1b98016800f00143e480070002000c00280111056007c62b8020800f001c09980430002000c00287c91102077c39b887b002220ac00787fd036a0c5c13e833700e235e41838231007e214400a804502a6268c13440158002105c1ce8291070a0db44a74011800a1f2402c808f04ee0a3a007c0050002000c003813311022b1439b887b0086085c4e08b17001e214420b808d003a014402b81610336029c0508e24801f01e40014007800e00143e44007800e001409c87fc80170024000800314be366c2f680388013000400186810b4a179c56282730646072c59a833d1ac5001e00281b1080e00160008005001e006400487cf0016003c15180030002001400c8727000d002e0078001000a006400487cf0546000c39b888d001626a40e480f1118e1b9c42d81451206103c1c3836b02a1002e0008005001e00642d28003097e06a40ed400980020014007801900061cdc0058009026a2a541518007015a0f0a004c001000a003c00c80030e6e1a344c28bb1067a255c3938d79033e0204004400b80020014007801900061cdc2d2888d00161c9c03080a480170004002800f0032000c39b85a50fa6002c41a8313021a324c3468b35130a0cf44ab8727018620bc6bc819f1a8a1524004400b83be003c0028003000200642d28217138228a400585491861003e00780030002004425f81c901e20f444e284c3033a0004001859d01122f5c362801b165e0d0c45b8b128023004400a8003004a009c188804919ba0eec088810917622604338866706c61804304867c804f006c04e40258006000459a801b001e1fd439b8bb1130220b43008609028d0056000859d0006022400d800f000a201c082806d106a011c1628049002a177c19b80df1b3e044c0388d7f097e2714597401b800600042ce8b350112003c65f898112ae047411a8001112e233447c81ca801f006c00180010b3a003c25f83d101122cc459a88b70e022c4c44985e90ea5006e00080030b3a003c25f808901160f4419f8737004a06a45628722801f009c001800100221cdc007868d16622cd45d882b3067a29f430284ef0052006c16740298006000439b806f005a00a455b802a805b023c18a8341013500ae000859d06de046c0c183968053000c00087370b3a05e43fa882d006e2092013c0110002000c598868d000a1cdc4c08bb105660cf44ab82350c0a13bc0cf8bdf064e09e419a87190e9100962ce85b90422221c388401b87fa1f2a008c01100360bcc008c0010b3a000c044868d01d603fc0088b171452) (ReplayFast.packedGroup 3 0x38001000a20ac189808f06820a3a000c00300260002003c001000a1adc007400180121a7c00380050002000c00585a5001e30ec10b89c101aa00343868c8b1c9215743bc8d4f060a35e4269400f800a06c2005c0070002000c0048005001616743fe806d001e20ac286801100ca01a44c08e1d035500460038005001e20ac00180010a1a17a42f0868d0566255c08e8702801f0014188803a80171a7c00c80008013001c0008135000a00243fe800b105600c401d400b800a008c4414009800a220c0038001000601b439b8009001608ec1e18595125a184c3a08d3b0d82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292447 : (runProg 6 (evenMask 217) (s2292447,get4 s2292447 0) p2292447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h27 h28 h29 h33 h44 h50 h58 h60 h64 h93 h94 h96 h106 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2292447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R u7 Z305 7),(R Z4136 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u93 93),Z2256,(R u57 Z3106 57)⟩,⟨Z462,(R (R Z1339 u94 94) u122 122),Z2409,Z3384⟩,⟨Z683,(R (R Z1787 u3 3) u33 33),Z2641,Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z2034,Z2839⟩,⟨⟨(R u7 Z339 7),Z4164,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),(R u101 Z2310 101),Z3166⟩,⟨(R u27 Z499 27),(R u29 Z1457 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨(R u7 Z720 7),Z1846,(R u50 Z2660 50),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z935 27),(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184)⟩,⟨Z386,(R (R Z1203 u22 22) u32 32),Z2343,Z3231⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u29 Z1569 29),(R Z2486 u128 128),Z3545⟩,⟨Z759,(R u37 Z1876 37),(R u37 Z2703 37),Z3947⟩⟩,⟨⟨⟨Z185,(R Z4115 u106 106),Z185,Z185⟩,Z1010,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z441,(R u96 Z1228 96),Z2375,Z3318⟩,⟨(R u29 Z605 29),(R u101 (R u65 Z1692 65) 101),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3666⟩,⟨Z797,(R u37 Z1908 37),(R u50 Z2754 50),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z2811⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4142,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1123 u94 94),(R (R Z2272 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨Z472,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2418,Z3390⟩,⟨Z696,Z1813,Z2645,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z2051,Z2850⟩,⟨(R u7 Z343 7),(R u71 Z1161 71),(R u101 Z2322 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z515 u3 3),(R (R u29 (R Z1472 u25 25) 29) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R Z728 u143 143),Z1852,(R u60 Z2664 60),Z3920⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,(R Z964 u91 91),(R Z2086 u33 33),Z2895⟩,⟨(R u1 Z396 1),(R u96 Z1213 96),Z2347,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z575,(R u96 Z1589 96),(R u57 (R u50 Z2493 50) 57),Z3598⟩,⟨Z771,(R u101 Z1890 101),(R u37 Z2714 37),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z190,Z4119,Z190,Z190⟩,Z1017,Z2188,(R u121 Z2939 121)⟩,⟨Z447,(R (R Z1282 u91 91) u93 93),(R Z2381 u106 106),Z3322⟩,⟨Z626,Z1712,Z2594,Z3690⟩,⟨(R u96 Z801 96),(R u101 Z1932 101),(R u50 Z2765 50),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z868 50),Z2022,Z2821⟩,⟨⟨(R u71 Z327 71),Z4148,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),(R u37 Z2278 37),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z483,(R u96 Z1431 96),Z2430,Z3424⟩,⟨(R Z703 u94 94),Z1819,(R u60 (R u50 Z2649 50) 60),Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4029,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,Z2055,Z2858⟩,⟨(R u71 Z362 71),(R u71 Z1169 71),Z2332,(R (R Z3205 u122 122) u128 128)⟩,⟨Z532,(R u29 Z1510 29),Z2468,Z3501⟩,⟨(R u71 Z742 71),Z1861,Z2679,Z3930⟩⟩,⟨⟨⟨Z160,(R Z4105 u106 106),Z160,Z160⟩,Z973,Z2122,(R Z2907 u128 128)⟩,⟨(R u65 Z415 65),Z1220,Z2353,Z3257⟩,⟨Z590,(R u96 Z1640 96),(R u121 Z2525 121),Z3632⟩,⟨(R Z782 u32 32),(R u101 Z1896 101),(R u101 Z2729 101),Z3956⟩⟩,⟨⟨⟨Z284,Z4125,Z284,Z284⟩,Z1021,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨Z453,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2386,Z3327⟩,⟨(R (R Z651 u69 69) u93 93),Z1727,Z2613,Z3703⟩,⟨Z806,(R u101 Z1936 101),Z2783,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4010 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z880 50),Z2029,Z2832⟩,⟨⟨(R u71 Z332 71),Z4158,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u37 Z2291 37),(R u121 Z3142 121)⟩,⟨Z493,(R (R Z1444 u91 91) u124 124),Z2437,Z3441⟩,⟨(R u7 Z710 7),(R (R Z1840 u44 44) u164 164),(R u60 Z2656 60),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z922 27),Z2060,Z2869⟩,⟨(R u71 Z366 71),(R u71 Z1175 71),Z2339,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z548,(R u29 (R u27 Z1564 27) 29),Z2476,Z3519⟩,⟨(R u71 Z749 71),Z1867,(R (R Z2695 u114 114) u124 124),Z3939⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4110,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u65 Z424 65),Z1224,Z2365,(R Z3261 u128 128)⟩,⟨Z596,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u50 Z2548 50),Z3651⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z293,Z4131,Z293,Z293⟩,(R (R Z1046 u5 5) u22 22),Z2220,(R u121 Z3037 121)⟩,⟨Z457,Z1322,Z2401,Z3353⟩,⟨Z668,(R Z1734 u33 33),Z2621,Z3749⟩,⟨(R u1 Z821 1),(R u101 Z1941 101),Z2795,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3994,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z843 65),(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨(R u7 Z306 7),(R Z4138 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1114,Z2258,(R u57 Z3110 57)⟩,⟨Z465,(R (R Z1340 u94 94) u122 122),Z2411,Z3385⟩,⟨Z687,(R (R Z1788 u3 3) u33 33),Z2642,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,Z895,Z2035,Z2841⟩,⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u101 Z2311 101),Z3178⟩,⟨(R u27 Z503 27),(R u29 Z1461 29),(R (R Z2457 u44 44) u176 176),Z3469⟩,⟨(R u7 Z722 7),Z1849,(R u60 (R u50 Z2661 50) 60),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z940 u3 3),(R u57 Z2074 57),Z2886⟩,⟨Z387,(R (R Z1206 u22 22) u32 32),Z2344,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1571 27),(R Z2487 u128 128),Z3546⟩,⟨Z762,(R u37 Z1885 37),(R u37 Z2706 37),Z3948⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,Z1011,Z2170,(R u121 Z2936 121)⟩,⟨Z443,Z1231,(R Z2376 u106 106),Z3319⟩,⟨(R u29 Z609 29),(R u101 (R u65 Z1698 65) 101),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3668⟩,⟨(R u96 Z798 96),(R u37 Z1910 37),Z2755,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨(R u71 Z319 71),Z4143,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),(R (R Z2273 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨Z477,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2420,Z3412⟩,⟨(R Z699 u94 94),Z1814,Z2646,Z3822⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4025 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z2052,Z2855⟩,⟨(R u7 Z344 7),(R u71 Z1163 71),Z2325,(R (R Z3183 u58 58) u190 190)⟩,⟨Z520,(R (R u29 (R Z1473 u25 25) 29) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u71 Z736 71),Z1853,(R u60 Z2665 60),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z157,Z4102,Z157,Z157⟩,(R Z969 u91 91),(R u121 Z2102 121),Z2898⟩,⟨(R u1 Z398 1),Z1215,Z2348,(R (R Z3237 u59 59) u191 191)⟩,⟨Z583,(R (R Z1605 u91 91) u93 93),(R u57 (R u50 Z2497 50) 57),Z3599⟩,⟨Z773,(R u101 Z1891 101),(R u37 Z2716 37),Z3952⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,Z1018,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z450,Z1288,Z2382,Z3323⟩,⟨Z629,Z1723,Z2606,Z3691⟩,⟨Z802,(R u101 Z1933 101),Z2767,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4007 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z873 50),Z2025,Z2824⟩,⟨⟨(R u71 Z328 71),Z4149,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨(R Z488 u106 106),(R u96 Z1432 96),Z2432,Z3425⟩,⟨(R Z704 u94 94),Z1822,(R u50 Z2650 50),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,Z918,Z2056,Z2859⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),Z2333,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R Z540 u91 91),Z1519,Z2470,Z3505⟩,⟨(R u71 Z745 71),Z1864,Z2680,Z3932⟩⟩,⟨⟨⟨Z161,Z4106,Z161,Z161⟩,Z976,Z2124,(R Z2909 u128 128)⟩,⟨(R u65 Z418 65),Z1221,Z2354,(R Z3258 u128 128)⟩,⟨Z593,(R u96 Z1649 96),(R u121 Z2529 121),Z3633⟩,⟨(R u96 Z787 96),(R u101 Z1898 101),(R u101 Z2732 101),Z3958⟩⟩,⟨⟨⟨Z285,Z4128,Z285,Z285⟩,Z1022,Z2217,(R u121 Z2944 121)⟩,⟨Z454,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2388,Z3328⟩,⟨Z652,(R u50 Z1728 50),(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨Z811,(R u101 Z1937 101),Z2788,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4012 u22 22),Z35,Z35⟩,(R u50 Z884 50),Z2030,Z2833⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4160,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R Z2299 u173 173),(R u121 Z3143 121)⟩,⟨Z494,(R u29 Z1449 29),Z2439,Z3443⟩,⟨(R u7 Z713 7),(R (R Z1842 u44 44) u164 164),Z2657,Z3898⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,(R u27 Z926 27),Z2061,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z368 71),Z1182,Z2340,Z3211⟩,⟨Z551,(R u29 (R u27 Z1565 27) 29),(R Z2482 u128 128),Z3521⟩,⟨(R u71 Z751 71),Z1868,(R (R Z2697 u114 114) u124 124),Z3940⟩⟩,⟨⟨⟨Z179,Z4112,Z179,Z179⟩,(R (R Z995 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u65 Z431 65),(R u96 Z1225 96),Z2369,(R Z3262 u128 128)⟩,⟨Z597,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u50 Z2551 50),Z3661⟩,⟨(R u96 Z794 96),Z1905,(R u101 Z2745 101),Z3962⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4132 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z2221,(R u121 Z3039 121)⟩,⟨Z458,Z1328,Z2404,Z3359⟩,⟨(R Z675 u142 142),(R (R Z1763 u106 106) u114 114),Z2624,Z3752⟩,⟨(R u1 Z823 1),Z1957,Z2799,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3995,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z845 65),(R u37 (R u7 Z1974 7) 37),Z2808⟩,⟨⟨(R u7 Z315 7),(R Z4139 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1115,Z2267,(R u57 Z3111 57)⟩,⟨Z467,(R u27 Z1358 27),Z2412,Z3386⟩,⟨Z689,(R (R Z1791 u3 3) u33 33),Z2643,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z2048,Z2843⟩,⟨(R u7 Z341 7),(R u7 Z1148 7),(R u101 Z2316 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z509 27),(R (R u29 (R Z1469 u25 25) 29) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3470⟩,⟨(R u7 Z723 7),Z1850,(R u60 (R u50 Z2662 50) 60),Z3916⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,Z947,(R u57 Z2076 57),Z2888⟩,⟨(R u1 Z389 1),(R u96 Z1210 96),Z2345,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1572 27),Z2488,Z3550⟩,⟨Z765,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2710 37),Z3949⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,Z1014,Z2181,(R u121 Z2937 121)⟩,⟨Z444,(R u121 Z1270 121),(R Z2377 u106 106),Z3320⟩,⟨(R u29 Z618 29),(R u101 (R u65 Z1703 65) 101),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3670⟩,⟨Z799,(R u37 Z1911 37),(R u50 Z2758 50),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4004 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u101 (R u71 Z2000 71) 101),Z2815⟩,⟨⟨(R u71 Z320 71),Z4145,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R (R Z2275 u106 106) u124 124),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z478,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2424,Z3417⟩,⟨(R Z701 u94 94),Z1817,Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z913 u114 114),Z2053,Z2856⟩,⟨(R Z360 u136 136),(R u71 Z1165 71),Z2329,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z523,(R u29 Z1506 29),Z2463,Z3495⟩,⟨(R u71 Z739 71),Z1854,Z2666,Z3924⟩⟩,⟨⟨⟨Z158,Z4103,Z158,Z158⟩,Z970,(R u121 Z2106 121),Z2904⟩,⟨(R u1 Z402 1),(R u96 Z1217 96),Z2349,Z3253⟩,⟨Z585,(R u96 Z1637 96),(R u57 Z2499 57),Z3604⟩,⟨Z776,(R u101 Z1892 101),(R u37 Z2719 37),Z3953⟩⟩,⟨⟨⟨Z258,Z4123,Z258,Z258⟩,Z1019,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z451,Z1305,Z2383,Z3324⟩,⟨Z632,(R u50 Z1724 50),Z2607,Z3696⟩,⟨(R u96 Z803 96),(R u101 Z1934 101),(R u50 Z2770 50),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4008 u22 22) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,Z2026,Z2829⟩,⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨(R Z490 u106 106),Z1434,Z2434,Z3427⟩,⟨Z705,Z1831,(R u50 Z2651 50),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z919 27),Z2057,Z2862⟩,⟨(R u71 Z364 71),(R u71 Z1172 71),Z2335,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z546,(R (R Z1526 u22 22) u32 32),Z2472,Z3506⟩,⟨(R u71 Z746 71),Z1865,Z2683,Z3936⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4107,(R Z162 u3 3),(R Z162 u3 3)⟩,Z982,Z2126,(R Z2910 u128 128)⟩,⟨(R u65 Z421 65),(R u96 Z1222 96),Z2358,(R Z3259 u128 128)⟩,⟨Z594,(R u96 (R Z1653 u94 94) 96),(R u121 Z2532 121),Z3644⟩,⟨Z788,(R u101 Z1899 101),(R u101 Z2734 101),Z3959⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1023,Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,Z1316,Z2392,Z3351⟩,⟨Z659,(R u50 Z1729 50),(R (R Z2616 u59 59) u179 179),Z3745⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z2793,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4013 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z885 u22 22),Z2031,Z2834⟩,⟨⟨Z334,Z4161,Z334,Z334⟩,(R u7 Z1141 7),(R u101 Z2304 101),(R Z3155 u93 93)⟩,⟨(R u27 Z496 27),(R u29 Z1451 29),Z2444,Z3445⟩,⟨(R u7 Z714 7),(R (R Z1843 u44 44) u164 164),(R u60 (R u50 Z2658 50) 60),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z928 27),Z2064,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z369 71),Z1189,Z2341,Z3226⟩,⟨Z557,(R u29 (R u27 Z1566 27) 29),(R Z2484 u128 128),Z3524⟩,⟨Z754,Z1869,(R (R Z2699 u114 114) u124 124),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z181,Z4113,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z436,(R u96 Z1226 96),Z2370,Z3263⟩,⟨Z598,(R (R u96 Z1657 96) u128 128),(R u50 Z2553 50),Z3663⟩,⟨Z795,(R u37 Z1906 37),Z2748,Z3967⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4133 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,Z2222,(R (R Z3050 u91 91) u124 124)⟩,⟨Z459,(R (R Z1336 u94 94) u122 122),Z2406,Z3375⟩,⟨(R Z678 u142 142),Z1765,Z2632,Z3753⟩,⟨(R u1 Z827 1),Z1958,(R Z2800 u114 114),(R Z3990 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),(R u101 (R u71 Z1988 71) 101),Z2810⟩,⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1118,(R (R Z2270 u106 106) u124 124),(R u57 (R u29 Z3112 29) 57)⟩,⟨Z469,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2414,Z3388⟩,⟨Z691,Z1799,Z2644,Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z2049,Z2847⟩,⟨(R u7 Z342 7),(R u7 Z1149 7),(R u101 Z2317 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z512 27),(R (R u29 (R Z1470 u25 25) 29) u157 157),(R (R Z2459 u64 64) u176 176),Z3475⟩,⟨(R u7 Z725 7),Z1851,(R u50 Z2663 50),Z3919⟩⟩,⟨⟨⟨Z153,Z4096,Z153,Z153⟩,Z950,(R u57 Z2080 57),Z2889⟩,⟨(R u1 Z392 1),Z1212,Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z573,(R u96 Z1588 96),(R u57 (R u50 Z2490 50) 57),Z3551⟩,⟨Z769,(R u101 Z1889 101),(R u37 Z2712 37),Z3950⟩⟩,⟨⟨⟨Z189,Z4118,Z189,Z189⟩,Z1016,Z2185,(R u121 Z2938 121)⟩,⟨Z446,(R u121 Z1271 121),(R Z2378 u106 106),Z3321⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1704 65) 101),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3689⟩,⟨(R u96 Z800 96),(R u37 Z1913 37),(R u50 Z2764 50),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4005 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,Z2011,Z2817⟩,⟨⟨(R u71 Z321 71),Z4146,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),Z2276,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z480,(R (R (R u27 (R Z1367 u25 25) 27) u59 59) u155 155),Z2427,Z3420⟩,⟨(R Z702 u94 94),Z1818,(R u50 Z2648 50),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z914 u114 114),Z2054,Z2857⟩,⟨(R u71 Z361 71),(R u71 Z1167 71),Z2330,Z3192⟩,⟨Z526,(R u29 Z1507 29),Z2465,Z3500⟩,⟨(R u71 Z740 71),Z1858,(R u60 Z2667 60),Z3926⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,Z971,(R u121 Z2109 121),(R Z2906 u128 128)⟩,⟨(R (R Z410 u25 25) u137 137),(R u96 Z1219 96),Z2351,Z3256⟩,⟨Z588,(R u96 Z1638 96),(R u57 Z2503 57),Z3613⟩,⟨(R Z779 u32 32),(R u101 Z1895 101),(R Z2722 u181 181),Z3955⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4124,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1020,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z452,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2385,Z3325⟩,⟨(R (R Z649 u69 69) u93 93),(R u50 Z1726 50),Z2610,Z3701⟩,⟨(R u96 Z804 96),(R u101 Z1935 101),Z2781,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4009 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 Z879 50),Z2028,Z2830⟩,⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨(R Z491 u106 106),(R u96 Z1437 96),Z2435,Z3430⟩,⟨(R u7 Z707 7),(R (R Z1839 u44 44) u164 164),(R u60 Z2655 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4033,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z2059,Z2863⟩,⟨(R u71 Z365 71),(R u71 Z1174 71),Z2336,(R (R Z3209 u94 94) u122 122)⟩,⟨Z547,Z1553,Z2474,Z3517⟩,⟨(R u71 Z748 71),Z1866,Z2692,Z3938⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4109,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z992 u28 28) u148 148),Z2135,(R Z2911 u128 128)⟩,⟨(R u65 Z422 65),(R u96 Z1223 96),Z2359,(R Z3260 u128 128)⟩,⟨Z595,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u50 Z2547 50),Z3645⟩,⟨(R u96 Z790 96),(R u101 Z1901 101),(R u101 Z2736 101),Z3960⟩⟩,⟨⟨⟨Z290,Z4130,Z290,Z290⟩,(R u29 Z1034 29),Z2219,(R u121 Z3036 121)⟩,⟨Z456,Z1317,Z2394,Z3352⟩,⟨Z662,(R u50 Z1732 50),(R (R Z2618 u59 59) u179 179),Z3746⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),Z2794,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4015 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z2033,Z2837⟩,⟨⟨(R u7 Z335 7),Z4163,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1143 7),(R u101 Z2307 101),Z3158⟩,⟨Z497,(R u29 Z1456 29),Z2450,Z3446⟩,⟨(R u7 Z716 7),(R (R Z1844 u44 44) u164 164),(R u50 Z2659 50),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z932 27),(R u57 Z2067 57),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z370 71),Z1201,Z2342,Z3227⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u29 Z1568 29),(R Z2485 u128 128),Z3525⟩,⟨Z758,Z1870,Z2700,Z3942⟩⟩,⟨⟨⟨Z182,(R Z4114 u106 106),Z182,Z182⟩,Z1001,(R (R Z2142 u58 58) u170 170),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨Z440,Z1227,Z2371,Z3317⟩,⟨Z599,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u50 Z2560 50),Z3665⟩,⟨(R u96 Z796 96),(R u37 Z1907 37),Z2753,Z3968⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4135 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,Z2254,Z3105⟩,⟨Z460,(R (R Z1337 u94 94) u122 122),Z2408,Z3382⟩,⟨Z680,Z1773,Z2633,Z3754⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 (R u7 Z1962 7) 37),(R Z2802 u114 114),Z3991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292447 ok2292447)
