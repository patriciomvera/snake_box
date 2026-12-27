import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440913) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 138552693194836) (lf 3422855203) (lf 3422855203)) (lf 1026932878649892996) (lf 129757943210180)) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 87421443301523) (lf 3506533) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 136903762026649) (lf 62129722695761)) (node (node (lf 990879889489084564) (lf 139648178307096) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823216705583) (lf 69825498701911) (lf 140754468831452))) (node (node (node (lf 10000343173) (lf 3244315) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 139654620758136) (lf 11611185315) (lf 11611185315)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 11879587985) (lf 3162443) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 1008921229187940496) (lf 139104127639781)) (node (node (lf 31338296188951) (lf 3309935) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 6107586587) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 117659287601196) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 1008928926708973726) (lf 141304358969585))) (node (node (node (lf 84122371432581) (lf 3162407) (lf 84122371432581) (lf 84122371432581)) (lf 15503581351) (lf 8560262142083443753096) (lf 15638257893)) (node (node (lf 15944596496403) (lf 3424597) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 1531270608053633044) (lf 9298226494919463764140)) (node (node (lf 972865490711134344) (lf 3473785) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341803) (lf 68725987057741) (lf 2089191)) (node (node (lf 35736342732825) (lf 2031736) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744817) (lf 141302345490641) (lf 9482770506747171700960))) (node (node (node (lf 112710479126669) (lf 3473719) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 100344827939109294114897932) (lf 8255283307)) (node (node (lf 954848893111279762) (lf 3162463) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702701) (lf 1540282755446259734) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 8388976669) (lf 123709890928845) (lf 8389615723)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 13060772241828668530722) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 136353804124246) (lf 6644097059) (lf 6644097059)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (lf 3020201997) (lf 12396644407632368042000) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 136903761928345) (lf 13577312605488510992432)) (node (node (lf 1302559) (lf 102265050841116) (lf 1302559) (lf 1302559)) (lf 96111964126363120197550110) (lf 69825364451359) (lf 69826438225983))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (lf 15369281669) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 6107603027) (lf 132507057823949)) (node (node (lf 10330428900450345598996) (lf 3441009) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835849238) (lf 14967070875) (lf 9445818463007429755056)) (node (node (lf 14966579355) (lf 138550008840236) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 1843297) (lf 141304358904001))) (node (node (node (lf 13490004101) (lf 3326247) (lf 13490004101) (lf 13490004101)) (lf 11208532105) (lf 1794253) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752216218) (lf 51132995575837) (lf 1892535)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 140750441922736) (lf 9445746397716005191888) (lf 9482770504547611443392))) (node (node (node (lf 112711552835717) (lf 3391803) (lf 112711552835717) (lf 112711552835717)) (lf 102816082665643) (lf 14027432077) (lf 109412288176133265261609002)) (node (node (lf 17044108140563) (lf 3318163) (lf 17044108140563) (lf 17044108140563)) (lf 16174686383) (lf 119311441764505) (lf 1144046262788374758)) (node (node (lf 18143888236565) (lf 1245208) (lf 18143888236565) (lf 18143888236565)) (lf 1564735) (lf 123709890863261) (lf 8523833435)) (node (node (lf 123705863938201) (lf 138551351017536) (lf 123705863938201) (lf 123705863938201)) (lf 11953940565911115702276) (lf 59930162520101) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 131956697071716) (lf 11476967587) (lf 11476967587)) (lf 127008023060679) (lf 61029942616135)) (node (node (lf 5436088337) (lf 3211591) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 132506252353741) (lf 59930162339885)) (node (node (lf 819742003801809042) (lf 3391851) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638441930803) (lf 9150593986187843141784) (lf 132507192107217)) (node (node (lf 2080595991) (lf 131951865233436) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 12913288357382577635358) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3178785) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 119310502109321) (lf 66528037642341)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 12470404365078758055954) (lf 132507057627309)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (lf 12819292311) (lf 68725987057755) (lf 811091)) (node (node (lf 1318945) (lf 1572928) (lf 1318945) (lf 1318945)) (lf 9371806279240076607646) (lf 53332555735073) (lf 141304224751809))) (node (node (node (lf 13490135177) (lf 3522861) (lf 13490135177) (lf 13490135177)) (lf 11879620745) (lf 1679437) (lf 15638241481)) (node (node (lf 10182981046450943836164) (lf 3539287) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35737416605713) (lf 120960574849172) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (lf 4362559517) (lf 105181121531399715726917660) (lf 25233924200)) (node (node (lf 53330676293649) (lf 138550679928886) (lf 53330676293649) (lf 53330676293649)) (lf 140750441808032) (lf 9445746397715736690848) (lf 3195139))) (node (node (node (lf 918828892453707908) (lf 3277117) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 15906611405) (lf 130857723322538)) (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (lf 16174686381) (lf 136903762043081) (lf 1144045712696983726)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (lf 35738356211759) (lf 139103053717661) (lf 2072701)) (node (node (lf 106113677861009) (lf 131954818023496) (lf 106113677861009) (lf 106113677861009)) (lf 125908377215173) (lf 13134568226422340206660) (lf 3326217)))) (node (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 131956831289446) (lf 55528357404707) (lf 55528357404707)) (lf 1646665) (lf 13208364209916567371814)) (node (node (lf 10805715085) (lf 3375433) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 123709085524113) (lf 110016824868412175078228012)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 6241869907) (lf 132507057660081)) (node (node (lf 6375858207) (lf 1409068) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 140202833862815) (lf 141304359002361))) (node (node (node (lf 40133852209157) (lf 3227941) (lf 40133852209157) (lf 40133852209157)) (lf 11745419427) (lf 7969930299079227113608) (lf 13282160193960349040712)) (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 46734814781461) (lf 139104127393965)) (node (node (lf 720660063086346376) (lf 3375481) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023607) (lf 68725718605853) (lf 2089209)) (node (node (lf 35736342749209) (lf 1835104) (lf 35736342749209) (lf 35736342749209)) (lf 4362592289) (lf 1585320401457250336) (lf 141303956250849))) (node (node (node (lf 9887797121271134789636) (lf 3326257) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881714614408) (lf 6241755205) (lf 16712016073)) (node (node (lf 86321931657349) (lf 3178845) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681342992) (lf 52232641372183) (lf 13503584176538450182190)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 8389091357) (lf 123709890977949) (lf 206716307046456)) (node (node (lf 88521357631641) (lf 117660227125306) (lf 88521357631641) (lf 88521357631641)) (lf 42336097181701) (lf 6778806307) (lf 3285391))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 47832447049751) (lf 3195235) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 136904298930389) (lf 62129856946225)) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956063) (lf 1826911) (lf 140754468831452)) (node (node (lf 8265006124671624741008) (lf 117661971955796) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 117111747289221) (lf 13134568226422339960868) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 139652204838996) (lf 6644080675) (lf 6644080675)) (lf 1026937276696404100) (lf 129757943210148)) (node (node (lf 1140957193) (lf 3506497) (lf 1140957193) (lf 1140957193)) (lf 3020251173) (lf 53331750363153) (lf 62129722662989)) (node (node (lf 100615582834835) (lf 3359079) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 136904298930377) (lf 62129722499121)) (node (node (lf 990879889489084556) (lf 94568469331996) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823216705567) (lf 53332690001951) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3277083) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 139654889193596) (lf 15369281699) (lf 15369281699)) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 14027202705) (lf 3195211) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 1080978823225868432) (lf 130307900350637)) (node (node (lf 18143619751945) (lf 3342703) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579666835947558) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 125355869110316) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 1144037465621479582) (lf 141304358969569))) (node (node (node (lf 9731907717) (lf 3211559) (lf 9731907717) (lf 9731907717)) (lf 15503646887) (lf 745549) (lf 132506789404873)) (node (node (lf 46730922074131) (lf 3473749) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 972865490711117960) (lf 3506553) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178124557991190806554) (lf 53332555702301) (lf 2089175)) (node (node (lf 53328528777241) (lf 2064508) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 141302345474257) (lf 9482770506747171700928))) (node (node (node (lf 112711552868493) (lf 3506487) (lf 112711552868493) (lf 112711552868493)) (lf 58827831877675) (lf 14027432133) (lf 7449960547)) (node (node (lf 954848892909928580) (lf 3211615) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751783085) (lf 999917878962077846) (lf 132507192058031)) (node (node (lf 981886983952629915) (lf 3539327) (lf 981886983952629915) (lf 981886983952629915)) (lf 1423172670513840156) (lf 139103322218709) (lf 8389615707)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (lf 55531042021381) (lf 1876069) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 138552827412566) (lf 6644129827) (lf 6644129827)) (lf 179226167279687) (lf 1062977070777794724)) (node (node (lf 3288473609) (lf 3195205) (lf 3288473609) (lf 3288473609)) (lf 7315234853) (lf 12396716465226405969936) (lf 62129722466349)) (node (node (lf 118209782161559) (lf 3506535) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 9150593986187843240136) (lf 13577312605488510795824)) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 1720444884832075870))) (node (node (node (lf 13221601413) (lf 3440927) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 12101532530700077006856) (lf 66528037642343)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 5704933395) (lf 132507057823917)) (node (node (lf 10330428896601853558792) (lf 3457393) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579116744491030) (lf 122060556427418) (lf 1007715)) (node (node (lf 12819095703) (lf 139649520484396) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 53332690051153) (lf 141304358772929))) (node (node (node (lf 10268844169) (lf 3260715) (lf 10268844169) (lf 10268844169)) (lf 15637733541) (lf 1925325) (lf 132506789388489)) (node (node (lf 46730922074117) (lf 3424599) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622125) (lf 120960776315076) (lf 62129856897071)) (node (node (lf 10404369013426501156891) (lf 3375485) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104466155389082) (lf 68725718556701) (lf 1761463)) (node (node (lf 35736342700049) (lf 123157516910646) (lf 35736342700049) (lf 35736342700049)) (lf 140750441922720) (lf 8302034753247350751392) (lf 9482761497348356702400))) (node (node (node (lf 112711552966797) (lf 3506491) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 14832738501) (lf 16040960235)) (node (node (lf 30238247673875) (lf 3342687) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 123709622509769) (lf 1080995317913796782)) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (lf 35738356244535) (lf 139103322218653) (lf 8523833403)) (node (node (lf 106113677893777) (lf 116561655005256) (lf 106113677893777) (lf 106113677893777)) (lf 117111747322053) (lf 55531981545509) (lf 3211529)))) (node (node (node (node (lf 1409359877) (lf 3227927) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (lf 14362935495) (lf 61029808365639)) (node (node (lf 5436219409) (lf 3227975) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 123709085556881) (lf 68726792233005)) (node (node (lf 963857191877664914) (lf 3441003) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772796951) (lf 9150593986187708924056) (lf 141303419363561)) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (lf 140200686117051) (lf 123710025195735) (lf 17249067199))) (node (node (node (lf 7231862348606289805445) (lf 3326241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 128107668971721) (lf 62129454227529)) (node (node (lf 5570224147) (lf 3244369) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 1744981) (lf 139104127590605)) (node (node (lf 88520954929289) (lf 3506547) (lf 88520954929289) (lf 88520954929289)) (lf 12282290327) (lf 53332555816989) (lf 811059)) (node (node (lf 18144022470681) (lf 1638472) (lf 18144022470681) (lf 18144022470681)) (lf 1581121) (lf 1585320401457348688) (lf 141304224686305))) (node (node (node (lf 900803498022609028) (lf 3178801) (lf 900803498022609028) (lf 900803498022609028)) (lf 15637815461) (lf 5436448837) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (lf 8389140539) (lf 105181121517887267174711324) (lf 206716307046456)) (node (node (lf 87045020344130017658339344) (lf 139650191573046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1613893) (lf 9445746396616225063072) (lf 3227907))) (node (node (node (lf 253969) (lf 3326269) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 14832738445) (lf 1941613)) (node (node (lf 47832447000599) (lf 3490145) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 119311441666201) (lf 1974385)) (node (node (lf 6241361941) (lf 117657945423896) (lf 6241361941) (lf 6241361941)) (lf 35738356211743) (lf 139103053652125) (lf 8389501021)) (node (node (lf 123705863905425) (lf 136352864600136) (lf 123705863905425) (lf 123705863905425)) (lf 117111478853765) (lf 13134568226422340206628) (lf 3178765)))) (node (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 136354877866086) (lf 55528357404677) (lf 55528357404677)) (lf 44535120453701) (lf 13208337187768711561254)) (node (node (lf 11879456909) (lf 3408201) (lf 11879456909) (lf 11879456909)) (lf 8707655931444491223180) (lf 132505178546321) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 3211631) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680295) (lf 8255152219) (lf 141303419314385)) (node (node (lf 86441664369572614550798358) (lf 102266124582956) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117039) (lf 140202699612375) (lf 141304359002353))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 40133852274697) (lf 40133852274697)) (lf 12282290339) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 51132995510293) (lf 9298240007368016167116)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 53332555767885) (lf 2040039)) (node (node (lf 53328528793625) (lf 1867876) (lf 53328528793625) (lf 53328528793625)) (lf 4362543153) (lf 1585320401323032608) (lf 141303956250817))) (node (node (node (lf 86321394720901) (lf 3309875) (lf 86321394720901) (lf 86321394720901)) (lf 127554490237064) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 117108525703317) (lf 3195229) (lf 117108525703317) (lf 117108525703317)) (lf 11216124835161333678124) (lf 1540282755446358086) (lf 132507192090855)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 4362444829) (lf 139103053766869) (lf 141303956185305)) (node (node (lf 106113677910173) (lf 123157785346106) (lf 106113677910173) (lf 106113677910173)) (lf 55531042054213) (lf 7181492323) (lf 3293443))) (node (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 10256632915856673923090) (lf 3375461) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16174817457) (lf 123709622493337) (lf 62129856913489)) (node (node (lf 121506840682651) (lf 131951596797976) (lf 121506840682651) (lf 121506840682651)) (lf 34638576148527) (lf 53332690034775) (lf 17181941996)) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 125908377182341) (lf 130307766132933) (lf 3260687))))) (node (node (node (node (node (lf 286739) (lf 3358995) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (lf 1026937276964839556) (lf 1062977070777794724)) (node (node (lf 2214731789) (lf 3522881) (lf 2214731789) (lf 2214731789)) (lf 3288703013) (lf 62127843385361) (lf 62129722662957)) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 123709622395033) (lf 62129454063665)) (node (node (lf 990878240020267148) (lf 1277980) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216672815) (lf 69825498701855) (lf 69827243663455))) (node (node (node (lf 13221568645) (lf 3326235) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 12101424440460528091144) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 1080987069898653840) (lf 139104127639725)) (node (node (lf 31338296188949) (lf 3375473) (lf 31338296188949) (lf 31338296188949)) (lf 11437260579666835947542) (lf 14967087323) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 1144037465621446814) (lf 141304358969537))) (node (node (node (lf 10268778629) (lf 3227943) (lf 10268778629) (lf 10268778629)) (lf 1035927981531652258) (lf 876635) (lf 16175145191)) (node (node (lf 46731190509587) (lf 3490133) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 1531274456545656852) (lf 62129856929895)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 68725987057693) (lf 2089143)) (node (node (lf 35736342732817) (lf 2080894) (lf 35736342732817) (lf 35736342732817)) (lf 141300197630113) (lf 123709622460577) (lf 9482770506747171569856))) (node (node (node (lf 95118293049477) (lf 3522871) (lf 95118293049477) (lf 95118293049477)) (lf 10994520702001000833058) (lf 14832771277) (lf 8255299691)) (node (node (lf 954848893111279748) (lf 3244383) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030849709) (lf 123709622509781) (lf 140203907735727)) (node (node (lf 981886983952621714) (lf 85772107743256) (lf 981886983952621714) (lf 981886983952621714)) (lf 1423205656265441308) (lf 123709890928797) (lf 8389615675)) (node (node (lf 88521223381137) (lf 131954281152576) (lf 88521223381137) (lf 88521223381137)) (lf 11953868503918762827780) (lf 57731139264581) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 139652339056726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 179227241021511) (lf 1892455)) (node (node (lf 5435957257) (lf 3227973) (lf 5435957257) (lf 5435957257)) (lf 7315234829) (lf 12396716473473078755344) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 3228009) (lf 100615985488019) (lf 100615985488019)) (lf 11289668611578869858322) (lf 9150593986187843240088) (lf 13577312605488242360368)) (node (node (lf 4228128799) (lf 117658213859356) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 12913153249393756520478) (lf 1720444884832075838))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 114912455614601) (lf 62129454243913)) (node (node (lf 3422724115) (lf 3457357) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 6107619411) (lf 139104396091597)) (node (node (lf 10330428900450345598984) (lf 3482023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015642742935) (lf 1810525) (lf 1007699)) (node (node (lf 14966841503) (lf 1490998) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751483038) (lf 53332690051105) (lf 141304224751857))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 110511187435657) (lf 110511187435657)) (lf 11879637129) (lf 1925339) (lf 16175145189)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (lf 62125695688749) (lf 120960776315028) (lf 69826572574767)) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550750362) (lf 68725718491165) (lf 1144050660230742198)) (node (node (lf 53328528744465) (lf 125356540198966) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3162371))) (node (node (node (lf 918820095555379332) (lf 3195197) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 15906480325) (lf 15906726059)) (node (node (lf 47830433718291) (lf 3375457) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 136904298930391) (lf 1144046262788374702)) (node (node (lf 6241361947) (lf 102264782405656) (lf 6241361947) (lf 6241361947)) (lf 35738356244511) (lf 139103053717709) (lf 8255266875)) (node (node (lf 123705863938193) (lf 117661166649416) (lf 123705863938193) (lf 123705863938193)) (lf 125907840344261) (lf 57731139018789) (lf 3227913)))) (node (node (node (node (lf 2483101701) (lf 3277079) (lf 2483101701) (lf 2483101701)) (node (lf 93469629776035) (lf 138553766936676) (lf 93469629776035) (lf 93469629776035)) (lf 15436677319) (lf 61029808136231)) (node (node (lf 82209907429036952849055752) (lf 3293511) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125901) (lf 132505178579089) (lf 110016824881924623630630988)) (node (node (lf 963870386419859607) (lf 3178861) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638441930791) (lf 1794139) (lf 141303419363505)) (node (node (lf 4228112407) (lf 138548935098396) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 140202833862875) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3359011) (lf 1122313) (lf 1122313)) (lf 1324087980348203042) (lf 119311039013001) (lf 66527500738633)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 119307817394327) (lf 3539315) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 68725718605909) (lf 679987)) (node (node (lf 35736342749213) (lf 1736788) (lf 35736342749213) (lf 35736342749213)) (lf 4362592313) (lf 12986944728738600452128) (lf 141304224686273))) (node (node (node (lf 1155085) (lf 3211569) (lf 1155085) (lf 1155085)) (lf 96768164659336) (lf 6241787981) (lf 16712081641)) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672337) (lf 1761367) (lf 13503521126143666995246)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 3959791645) (lf 123709890978005) (lf 25233924152)) (node (node (lf 87046200935750735069642768) (lf 105565599039546) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 46734412161093) (lf 6913040483) (lf 3252619))) (node (node (node (lf 385055) (lf 3211583) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 8707854109071898083468) (lf 62129722712165)) (node (node (lf 30238650327059) (lf 3514795) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 136903762043033) (lf 62129856946281)) (node (node (lf 85837127537679366701088780) (lf 123155503644696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823350956087) (lf 9298167940976811344076) (lf 1711436586065690716)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 125907571875973) (lf 13134550210374361710628) (lf 3162383)))) (node (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 1315075282931302404) (lf 136355548954736) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 40136939708425) (lf 13208364209916567142438)) (node (node (lf 14026940557) (lf 3457353) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 132506252353681) (lf 139104396091627)) (node (node (lf 13745439023113) (lf 3244399) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680279) (lf 6376087635) (lf 141303419314353)) (node (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (lf 140200686117023) (lf 122610245099679) (lf 141304359002337))) (node (node (node (lf 1188963496839159812) (lf 3309861) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15503515811) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 84672462880915) (lf 3375445) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 1531274456545771588) (lf 8855504637150434525356)) (node (node (lf 972865490711134356) (lf 3424633) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524816023577) (lf 68725987057749) (lf 2040023)) (node (node (lf 53330676293663) (lf 1884262) (lf 53330676293663) (lf 53330676293663)) (lf 4362477601) (lf 123710025212065) (lf 141303956119745))) (node (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (lf 127555161342088) (lf 7315628109) (lf 1925227)) (node (node (lf 117108257235077) (lf 3244381) (lf 117108257235077) (lf 117108257235077)) (lf 11216124826914795126800) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 8389140525) (lf 121510733455517) (lf 140754200363224)) (node (node (lf 123705863954589) (lf 125356808634426) (lf 123705863954589) (lf 123705863954589)) (lf 46734143692805) (lf 6913024035) (lf 3326211))) (node (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 62128917192781) (lf 59930565189677)) (node (node (lf 10256777031044749778962) (lf 3391845) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16174686353) (lf 136903762026697) (lf 62129856913457)) (node (node (lf 121506572230797) (lf 136349643374616) (lf 121506572230797) (lf 121506572230797)) (lf 34638576148511) (lf 69825498701915) (lf 17181941980)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 1026937276964864197) (lf 130307766132901) (lf 3293455))))) (node (node (node (node (node (lf 141839281831940) (lf 3178773) (lf 141839281831940) (lf 141839281831940)) (node (lf 3422871587) (lf 131955757547606) (lf 3422871587) (lf 3422871587)) (lf 1630279) (lf 127558718357668)) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (lf 7315267629) (lf 62128917192721) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3424615) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 136904298930329) (lf 13577312605488510992464)) (node (node (lf 990879889489035404) (lf 100066027552796) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823216672799) (lf 69825364451415) (lf 69827243663423))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 5839167571) (lf 139104396091621)) (node (node (lf 10330320810210796666888) (lf 3408241) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437233557518980268054) (lf 14832853147) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 131952938975276) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 1144036915530088606) (lf 141304358904033))) (node (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (lf 11879637157) (lf 181426532859980) (lf 15638257865)) (node (node (lf 15944596496389) (lf 3359063) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651750) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752216234) (lf 68725718556749) (lf 1892567)) (node (node (lf 53328528777233) (lf 116560447045686) (lf 53328528777233) (lf 53328528777233)) (lf 106115624206496) (lf 141302345375905) (lf 9482770506746634698944))) (node (node (node (lf 112710479093893) (lf 3359035) (lf 112710479093893) (lf 112710479093893)) (lf 10994736874783114616866) (lf 15906513101) (lf 7449960491)) (node (node (lf 1237015) (lf 3277151) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 119311441764553) (lf 140203773485287)) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (lf 1423205655862673436) (lf 139103322218701) (lf 8523833451)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 11953940561512800755716) (lf 59930162520133) (lf 3547567)))) (node (node (node (node (lf 10872832132) (lf 3326229) (lf 10872832132) (lf 10872832132)) (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 179227241136199) (lf 57731273482311)) (node (node (lf 3288604689) (lf 3162439) (lf 3288604689) (lf 3288604689)) (lf 90673421184014633310388236) (lf 114912724066449) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 3359083) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 9150562459341049888920) (lf 13577312604388730732592)) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 12913288357932669026334) (lf 1720444884831944766))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 128107132035269) (lf 66527500755017)) (node (node (lf 5570207763) (lf 3178833) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 5839151123) (lf 139104396091565)) (node (node (lf 10330428900450345582600) (lf 3359091) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819292327) (lf 53332555817045) (lf 1007667)) (node (node (lf 8191210140627843104918) (lf 1523770) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588483047582) (lf 53332689952801) (lf 141304224751841))) (node (node (node (lf 13490069641) (lf 3326251) (lf 13490069641) (lf 13490069641)) (lf 15637815463) (lf 15705260236) (lf 16712016101)) (node (node (lf 10182728842672787832836) (lf 3490135) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62126769446959) (lf 118761551593620) (lf 69826438324327)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 4362559533) (lf 105180088500219139439820828) (lf 2039929)) (node (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 3244349) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 13758931085) (lf 16040943787)) (node (node (lf 30238650343447) (lf 3408225) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 123709622509721) (lf 1144046262788341934)) (node (node (lf 2214830101) (lf 105563317338136) (lf 2214830101) (lf 2214830101)) (lf 69823350956091) (lf 121510330736797) (lf 8255135803)) (node (node (lf 123708011454621) (lf 125357748158536) (lf 123708011454621) (lf 123708011454621)) (lf 112713432342661) (lf 59930162274341) (lf 3293449)))) (node (node (node (node (lf 4630585349) (lf 3326231) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 15436792007) (lf 13208364209916567371846)) (node (node (lf 9731940489) (lf 3342663) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 963870386419851410) (lf 3195245) (lf 963870386419851410) (lf 963870386419851410)) (lf 34638441930775) (lf 6376104027) (lf 141303419347153)) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 123710025162911) (lf 1153061708313116862))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 13745036271621) (lf 13745036271621)) (lf 1324114368627269666) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 10134659219) (lf 3227987) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 51132995624981) (lf 130307497500845)) (node (node (lf 119307817394313) (lf 3252619) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558553) (lf 51133398294557) (lf 1666398938913718322)) (node (node (lf 53328528793629) (lf 1753174) (lf 53328528793629) (lf 53328528793629)) (lf 4362592305) (lf 1585320401457348640) (lf 141304224555201))) (node (node (node (lf 42334217805837) (lf 3309873) (lf 42334217805837) (lf 42334217805837)) (lf 127555161342116) (lf 7315529805) (lf 16175145161)) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446929) (lf 47834326425623) (lf 13503584177088541573166)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 8389091373) (lf 139103322218715) (lf 206716307046456)) (node (node (lf 87046201075363972919820304) (lf 116560715481146) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55530505183301) (lf 7181475939) (lf 3260675))) (node (node (node (lf 148437157003280) (lf 3277119) (lf 148437157003280) (lf 148437157003280)) (lf 837765199746654370) (lf 1712209) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 3539297) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833297) (lf 123709622493385) (lf 62129856946257)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956079) (lf 8265136760400524181660) (lf 141304224653533)) (node (node (lf 123708011454609) (lf 139651399532616) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 13134568224772871192612) (lf 3211535)))) (node (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729796874311) (lf 131407143297191)) (node (node (lf 14026940553) (lf 3490121) (lf 14026940553) (lf 14026940553)) (lf 1062944631225090188) (lf 1080987069898653896) (lf 132507057873069)) (node (node (lf 31337759301653) (lf 3285391) (lf 31337759301653) (lf 31337759301653)) (lf 30239992635415) (lf 8255168603) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 109962706092076) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 140202699579551) (lf 141304359002305))) (node (node (node (lf 1188989885118226436) (lf 3326245) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12282355879) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1531274456545771540) (lf 9298240007368015970476)) (node (node (lf 972861642219094152) (lf 3449251) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 53332555767837) (lf 2039991)) (node (node (lf 18143888220177) (lf 1966192) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238511067168) (lf 141302345490649) (lf 141303419248833))) (node (node (node (lf 95118293082253) (lf 3424567) (lf 95118293082253) (lf 95118293082253)) (lf 127555161325704) (lf 7315496973) (lf 7449976939)) (node (node (lf 117108525670533) (lf 3277149) (lf 117108525670533) (lf 117108525670533)) (lf 11216124835161333678096) (lf 1540278906820018198) (lf 132507192090799)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 8389140509) (lf 139103053766813) (lf 8523849851)) (node (node (lf 106113677910169) (lf 131953878499386) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715013) (lf 7181459491) (lf 3350935))) (node (node (node (lf 11678236816) (lf 3440961) (lf 11678236816) (lf 11678236816)) (lf 1053944579064422562) (lf 53331750395921) (lf 68726792478765)) (node (node (lf 10256777044239291965458) (lf 3457381) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607889) (lf 119311307448473) (lf 62129856716849)) (node (node (lf 720662262378037388) (lf 138548666662936) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705591) (lf 53332690034719) (lf 16980476124)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 954875284611965060) (lf 130307497435301) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8617e8bdf809e09725eec4ad0af6136a5edc75f0f1d2f6602f81e5030d1f364a387cd000d223649b888c97af18c43a84bd5836216ea5e9c0f3025524fe028825c927b24f449f89288fdb24dc3f64abf957e12f244cc42309b6231c44c4ad78b6e232e56b88ca97a31ab43bc4bcf85da0f2255dc655157522ae4558446979b14b45e5c6730efd2f262b884cc978f139c2664bc58ab614aa57ec4830851253657e894c978719bc3914bc189021d6456ccad912792efe25383db09822bd42f84bbd8a1219645ddc0510879177631683dd0bba186c30b82310d8a293a2eec5db0bba293a5dcc53d097d2ede32985030eb92ed639684be976703bc07587d4973f0f6c5cf4bb1890210aa5d7c0f306492eb6204861a947b0bcc171807e92a70b6451e8076903b20742f848ff838616ea40ec95311fd206649f88188fcf1f9c40e47f78fee01da5d5c4091753175430b4165835205925d3c6b917092e9649c87549747129c3ab8abf097d2a6631d860294df2a642dd48fd890216ea45fca6f117d22964528446917f22fc47e8aca9743129c25e4b9f8baa17c25cec3db0c6617e25cdc1cf02512e661ed8acb959617d25cbc3db15a92e5629f8b9387b613125c8c2270c052e3e1e984c4971b18bc3ab4b8b826609525c4c6b90f01229e46f87d9888e1f644534b87845a186a5c2c06b05412e0e15d821304fd206e3ac8129128623d440d4b8187ea181a52bca5710312dfe137829e96d319045b44b7d96da08a412d86030c0e11b401283fe94ef078453b4b7b8c82095a5bcc55b09a1231e4ac88c696ef0e341a44b758a4e058243bc7fb123e21da5b9c22904b52dc6050807e96df0fc431f860696db08a41fd860696d7041c03f4b698446180a5b3c2e900fd2d9634d860096c703742674b61808e0fcc21e48a18cae1ca2175c2ff05d601fa3e7c7cf1142111a5afc6c90b021e425aec5d50be52d6e4a487d096b30b5c5abc4870e1d2d5633586ed058a0afc1a34b53811602241df4b518cbe198c2f845a3835214a42d14b4f894e13725a6c427011a108a5a5c72f0f1d2d2616182b904b92d1e4a888c1927e2302596c2ed16592d161bf832496871ecc56e4b4196662cfe40b807e966709a45994b3d85ce0f1c59dc2c104b92ce61f88600966f1b243834b359146111a599c39f068d2cc61a789e08fc31f8445f84c0965f0e941d3807e965b088412a4b2b84d60d32594c3690691205e0a883a106911f7e40b84470fbe22aa593c355135d2bde1c78af6964b16043c74b2386920d34586c1a116192c86170807e963f08fc1cf8334963b19645874b1b87360e7403f4b1984ba083c12f4b178a7a16ea58ac23f00fd2c4e174825c96230bc4113825e961f14243ae4b0d857a01fa585c22304b52c2635a8602960f1a9c3014b058e1a24a43f1c7e3127a1d42581c46d08d61de2580c50715692b4e56988c495ff1cec39e841695fb1f8449d875492a724b44a94afb87a206841e44af987e2181a462c5d50c4e17d23f2c8c50ea21f944a14af7872201fa57ac8ff125a230a573c23f15cd2bce11d833495e31754577c5f515db23f43f08aeb92761d42574c2b7034201fa573c39506692b96173823f04b9209e3f388269487290c47e4ae385ce01fa493c92715c3253c47e4adf91fa1f84493870e95bb1abc3bd4adb887e10f4231840495b316ec56bc7e311e12b5625384c095a723f43f0893b15712b4643f87e3127a1d52442c631110929961a889ae910b0efc5328884959f18c43a94acd89fe050240fc949103d2b2e39884c0952b2a5445f49e595960bb417889e49597267417d89a6959329bc47e4ac78d6a1dea562c2270ca20962561c4ff01aa04fa560c53f09892afe528893a957b089c4cc4abb8f5a1d7255cc6270ea52ade24b843e956b1ebc3ae4ab38f621d724ffc50909fe27fa558c62b0ea52abe06a800e9097247c4254aad9362270c3d889c095570bec3934aa98c9e1d72553c95711d92a961bf878e95471b2c3628aa180ee111c3fb8a9f9292228a54ec56509992a6e2b8877c9533220c479c8f511e52a5e4a68a95929e23ba549c9571249241e49f890690cb1f9c4324a918c9e180a547c53f039216da546c8fb12af25644ab4a8b920e24fc4ae4a89927e24f2543c619150b240c49c4a83834a02ec0884a818b0216da42fc93f10bd29fe4ae8a7d927e232a53dc6730ef529e606a84cc94ef07cc03f492f925e1cda53ac4a70a9612fa539c077007e1fd44a387e894e3017c15047ff80ee1f7c3ff4a6f8fc224ec3a94a6d8a8a16da535c213048929a6116825894cf0bd41e64a658eae1f9c4a24a6387a61302530c7e51189297e150829d042209fa52ec94f1299296e42e893894b3085c12b490392b2240a42ec95910b9295e49f887e8fab001c03b87d112921fda3e9c0070faa1f4a52ac92d11fd294e3f3888494a3253c45f4a4f800e111c3e98937114929360f883d094970974524c25f041e0912523c49d05fa1c9a3eec0070fbe1f72522c94d1487253c49d4a4185e21c8251fc07705ba28f63fa894710a528ee0f681dd00fd28e61ed84bc946f08440074a358abe15cc2274a3384661b2c30c4a3181f2160c1b98a2f89ba1cd41924a2d88fa150c2dd4a2b8a6615ec2db4a2987e2132a507ca19141e18ac5084a198c62189c50c4a2786722702512c33712d1) (ReplayFast.packedGroup 6 0x1e3a670c6a70ef1337e66f86b3089d337e6348a1099bb26fc35389ba999b1abc66649a7934e1a9c4d14cdb93221a9c4c74cd998ca2662401ccd717661fdc2c281bb1005335e1c383850fed33560e385ba98f31c3c63c84870fed1546664855099a70aa43c64cd18a5e16da667c45508a61312666c6b5142123a645587cf0fba222418488e907cd332e23e853b0b65332625f8459098115463ec88df0aa1236665d87f50ff62364473858d094e2b5425f84590aa1331e0b884be998b32ec2c64cc3938a1e7c4d84cc18d6a1dfa65fc76b031e0e0c0944cbd8372065c0944cbb8952145c25f482d895214bc2be882c96b7129c2558b5b01fd0e0e3b581970705063e0c6818f0f1d075e41881d699731dac2c2838298f31c3c384847d18f132de3b58381196b1b343c64cb3994a17e41f088d2996319cc3bc4caf8d062292656c36f190932ae1cb82ea99531b243c54ca78b721bfc3c84ca58cea175c2f94ca3895214bc25f4ca18d8e19d4384438387061e3a64fc3d308e932761f6863f0c01326e549870899331a843bf4c9787a20f2c1cb8a3c93a71ce439f89d2971f29445c74c9586ee0de43ed4c9389161f3c4574c918a0626ca647ca511725323635986a1089d322e3b5836f1649249e49387089913032429f84be990f1dac592463d8c7a180a642c76b18ed320e3c58a7f09b532061ed85f498ff1f7463ec52f0a7622aa63dc48308f231b263cc6c711a531de364878c98eb1f6c449840c98e7175430d4c71834e06b42954c6f8d5e1e02636c57d0b0a2a82635c1cd025d02d625580eb016931a6356844e98cf12ac25f4c658d721a942274c638d0a2e72630c07712421b5262fc0e71689317623e8aa0966b15e420384e292b319cc3874821904205224a7c3dd09892526169870e928f181c301846d07fd24de0d280bb022d24d602f829692671b9c338493184d60884496c23b042924ae06a810311c204e458f891f809601fa48bc2ed078d244e620844e9223138c3a38414921f013424d80a4921b11c423684d0921321e41a448f987460d1a46dc04301490bce17182f311b523d62eb892e91d3176449748e18202056c05e48db95ee01fc0a8834a91af149c1a6487982be003a10fc7cd0fa620dc452868d043d21ce43c887290b321e442c484f90f2213a424c879109120fe43c883e906721e4419482590f22092407c879101d1fc643c87f0888f23a4223407791d201da003c8e9000d1fbe47487ee912b23a444a47d7923e1f5a41dc91f107512c649b84b091ab24dc4864845926e211241cc9371071204e49b8812901724dc4054893926e224a2f0c9490bc1234e4a48b348fa325243e848cf9292245a45dc94911b5222e4a4888a90db25244364809929220223fac9470fe921064a38840911f251c4704887928e223a0cdc88703352146443885090b7253c42d482f929e20ba415c94f105521a64a788688ffb23d43fe47f991ea1fe245cc8f5119d227e47a889e88c324b423048b7925a24aa456c92d12112276496889c906b256441a482d92b220b2106c959041920064ac8800816b256405a473792661cda454c9350e6d216e49887368cd3244c3344835921e19a2417c9110cd1178647c85e08a47235c291482d91a6148a415c8d50a4512c645b84b0905322ec2584805917212c2230c8ad08c1111e4548446861b216c186420d906a08320cdc82f0335200e415819a900320a40cd47fd905a066a05ac8050169025640080948ff3200c04a40778ffa01da3fac7f500ed1f6e3fc8076800f1f6c00347d78fae001a2eec3d50bb92f0631b8bc0982b076460a4be18cae2f8262dc6410c092d8627f8b6096ff1a945bf4b5d8c4e2d725a2c30316892c463268b10976f1ee45db4a6b857629aa5f4c2bf17d1316636485d50c31315e25380f309b92eee2088bba8ff71fec03b4b5b800e2d6c408487790ee0e2262ac241058d2a7e2238a9f11c51f463e8800695d3010c12a494d8a7a2532433c95910cd02860508ae896430bbc5904c538ebe25364a68774925f256449742e585ee0b9403f4c5184d60d1a627c3d3097909b61368214989b0bbc03f4c4b8932172a451c4470daa228c4a4891a9893255c49c4c4785f22ffa013c04b17ee050c239802700e1311623884730539310e08584e2988309bc1a34c3f8ebe1d4c522ca450ee930f623284710e4930ee355860a987319b41a34c37809604e261ac64d0e5130ce17683d0986318dc3a84c2f8b16161c5504c2d897212f2418c83100ed30ae2d9841b09b530a603b81d310631fd44a38830984f1aac3024c2580f601e41d8438b871621de43b80768ff7247c3fd4c2387a611dc610c4070875278e293834893b7276c4f1858113b1307e02f817e983b089412f4c1b86d20f3260cc6430dc21c9a60bc1b107992afe2538abf0ea930560698101027912e639884b90be9304e11386068c0b089c3024c11894e12fa607c6c30e4d30363938729181711c4335844e981300b40714c078c561d42602c0bf180701440a14c0187960f440d58ae297ff0e5c1ca807e87570be457143a987520eac03f4bfd821605025fdc409094e1d4426f8bf9918e24e25fbc04b01492fd63268bf38d36180a5f8c72d09792fbe2038bed894e137a5f5c4810e1d2dce0248b7297d319bc13c4be78452180a5f2c22104d60a5a5f1c26b0429)) (q (ReplayFast.packedGroup 6 0x1ef44bf89750e7625cc4c0875f0cb225e471f86c91a42256c57c860714a225c44fdc3d313f5391e4aa86590592097c12b8e470f7639261dd896e9c8f19643ae84350e721cec4e64e4394a23042545c76b1bb5273e51289b092ab1ce44e283bb0cb20b2412f825712aa26c44e787bb137d273e39d87390eba10d44df89cd8e521c9c161866b0de125564d8873d0e761cfc32c82c904be095c11689550862140c30389ad137226dc4de89bb01e639024aac73d0e761cfc39c86591bc22acc4e686070c062be41e9867312aa26e44db89c30ebe273c45e89b513f7129c29e84bc939f1604463895718ae348436489fa92ab27244e589d1138e1d7c4aa49cd95661cf439d873f1c86273c4e489cb13a22a2c4e64e439376391472189b89c8b1cf44db4e438e7603cc4de8e418b021b2471e890b120e22e44ae80e509b938fe3ae896f130225cc4bc89771bc21eec559897512f625fc545c6c90ebe34845458e3d8baa189430c4e3b9bc21eec2524a25944a26b271cc05104bd38de027825e834b317437f8834822706940894e3581b613fc2694e33804a1012718c9b11c5f0d7c4e14e2d84523456111800e990710242c08d150e561cc46414d1186721d541ba8d1096e306745b84e2b8d5a38a634e844e99c71cb4671852a9c4f0af416082149c4b02e42954e23976a1dd2710c4c11c3f1cc42f84e138e66384c3ab45338a6615f42db4e1d890216ca683c5d71a0d2b0e0818ac29c3714cc2be85b29c330f6c45f4e178f9a385644483e49c27290c2f94e118d0a266a707c107028138360a1819f027d382e15482a50c31382631d86009c0f15cc356877e9bf307ac6fc4e0585e22e12701c9df13ba38063da8d529bff277c6fec7b51bf70bec1e44df983b601fa6fbc6ab172137d6045808d0e1d37ce0f383d09be3023404485b89bdf195c3934ac995922d726f6c04f087537ae542861c9bd31b1c3854de78c4a326a6f2c02300a5378e03d80529bc31ef43ae4ddf87a600d421e486181e610246ef84df0e6a1cc419388610c35377e46888cd10ca22b419387330c3535de592896312c2219445c8d769bbb1cd426f4ddb8f1e2a9c2db4dd981e610245f64dd792b62b842f84dd58256374e06180cb0fa1326e63b86c91935374632a87bb0eb9373e36489de9b9b0da40d883c69b472b846d14daf8d9236ba6e5c5830af62a826e4c5f10e561dd26e3c6550eb9371625685870d9210246414dc386ee37061bc8aa09b7f1b343638aa09b7b0084016825a9b770094018825a9b7312043168b369b6f035c6dac0df001d36ce0e18a6c9b6308b430e4d699ad223ba6d7cc771516187207dc0a901f536b63168409085130ae4798c2b09792a5e3ba8a970b6536ae31286c9175131663128c5897571b245d54da9881a2f726d3c72b148b29143a84da586721d4a6d1c3d30be136866a884e09b3f11ac2024d9d8b5e1c326b9cc770e56185a431c6ff18ba1d9c3c6485f90c6217c45c895d1ae5366e0a180b7022d366624085b89b2f23b447b895714a61e4437e83be8c7b1ad431e4d3f877e34fc3854a958a760f546658a950979361e3b38d869b2b129c26d4d9396960c8a6c8c229001d18f6113863c9b1f0ddc16783be9b1b224c657c675195d362e07381409b131b2463b87910ece31b26c3c769154136163fb886d06cd360e01a82c904a9360639886169aff156c2664d7d8ed21e2a6bdc3f316c531762438c5c9af303cc6bbcbaf0e6a13726bac9030c2d1c7e324860108c61ca438f82b90de135ce26e872d164935c620384e09adf180c581803107fd35b634287089ad7156c3be4d6994a212fa6b3c5810b6535963bd869d1ab21df268ac6171216241c45c895d09b603963968d2081c3038400480e495c7358c68a8bff03b62b8c1e44d6383d6358617c83d09abf1be42f94d5d94a2232257acaf50979356e5198bb29ab3156c6a24d57838604a26aac9571649354e353877a9aa322e44854d4f8efa1dec2ab8c8c9a9b158c3d7877c9a97326c6904d499206186a6a3c0e70af224426a2c56d089d2c1e3268b069a8713fc2674d4186a626ba69fc8b7110134ee15d8d3a9a7b05541a44d3b842609e25b3c2fd16cd2efe1ed85d508122efc56a88bd1186240c44e86170dee108a69cc40b1a6f224c4524111833e044269ac497088134ce2b280db0999218645688609a63132c2668d2f805e1002696c72f0f1934ae25684af149d34a613a82149a4f0c1418387d09a4b0f9444587ea9a472b5c62b4d218b021e2a68fc2f507a134762f887310979255629e8775129625444aa88c7118223cc08d89c49a37121c0e68b169a33198c4974d178e1e1c24551c48708fa2a8a08dc53d094e16045dc84dd023616da68acbff0795344e354869b089d3446624878e9a1f062c0cb85b69a1b0c242ec885a86170c2c255885a9a17175c2f84ce5860603bc6724d0981961f4a683c8a50bb21f4a65ac8d319ae32d45504d058a7a314a681c303123134061a989b099ff0dfc3c6491986fe0d0a223c447123133f6047812e99f712a425e4cf98da21e3267bc1bb01de04b267ac6c70f19153e453854e99e7151c678c6870ee933be362861699570f4465583ca99db192c1ff4ceb8e5a1db43b78cc9115533a6032803299cf01ac23a4ce586fa0c92659cca519661a0c46940e9818603a440d4ce38af2) (ReplayFast.packedGroup 6 0x360426f4e6985f238da712c6b505412ba61128ae89c2b2f2c38440bb8e9602ea546ce791cd2270419e89b11d0226cc5468e149a7316042be8d38951b27043398e77136a39743a489bd0c562a34603822d1272240c4ab86190e56348473f4e15936639744e08e1513761d244de862b1c4a26d460389391282240c4ab88b7151a1c1c384822d08fa121c30c872b0bb61e2c3c682a718d92a36603893912ae1d2c4db85811cda039c54683349c4b270408c8e251ced39b65a78bf9180d2dce3288b729c2b397470a89b51d0a18c43a88941116e1c1c243847d0e1224ec570893912ae240c463830f0baa38f430b8b5d1c1608b40fe8d89046a0da44238335112a01dc073840b0b0a2d3a70ac6310ea2250445b893b15c224e44ab84b30e0e11f4736878b0e561d9c3b485f30be21f3c00f8e149cdb16bc2d58e969cbb1b247424e258ce619441f88e2513861d7c57c8b6d0446003c736877512a22a246038e849c4b0fc42d48783191a156c5bc8a2909ce194457c8b6d0446003c7128e5d0b4a0e5c0d183351d13091c1e34e778b523a244c281c31d16270474789bb1cee3a5e3188e958ea2250c47985b71d27160473f4e918d0a0b343844e8f87e23a3632886009d1716a4379878313861f041b08359133226bc17689d29d131bcc3c18e890f822b8a744c5710efd035e06b800e9d033a047344c3398662662743c9291512301a740ce811d0b1d244de4e838b0a36fa740ce651cff1d2c4db4e7d8d421dea73dc90712ba3212531c73114c6181a011cae5047e0b9c73d802304ad39ee03d805315c939e639f8e689cef14b43bf4e75869e26ba739c5811b3139c62af8c8c9cd3046473784311cd226ca737c9c1067626b26dacdb5130939b629685451ad335a42684e6b87920f2c1738df89cd31cec39e89bd1ccf26dc732c62d0d92320a731c02f0c0d39860648b949cbf05544c24c738c5231ca72ec0bb021a16942954e5b86ba26c272cc35d1331320631485d51901395e24181d10b75379624185b8975b18a42ea8bac8cd719ac39f89ce96930f5c1ef8a4e9497175431483db1bb2394c2fa4a478b022c9439684da939b00bc1ff466b8caa1ce421887bb05f61d7439d873f148e19ac390872708ce128403d89cc8cd719ac3948a4b00f60b0c5a44a4b8de2112c25089cd813e292a335c66b0e221bc44e6807b16932d246f28256948f0bec72b825704ba008c029807b148e1274378866b0e51395e17d89cd0b8a12741e782c1048a002c0298b1884c71b1413186689cab0d5c4d74e5391722402728c40901e6368430b4e4f82aa02f2726c56f0aba113a725c35f13092a2e26784cd08d610024bacd01135d25ce1778043183910d63cc89c48863272432c874f08621d7c3b589af0e7e28944e78aad0e7625d417c82e715ee01fc1a4819d079510c64b4873f139e289421a84310cb21d3c39e89b712e626d427e8aff0eba1cec3dd8aad151626f44df89bb0d02352a4b9c74f023e2ab408f873b137a270c4d6858118ae29f44ae88c711da3484364897305f626fa724c04907ea10ea723c9c31c830d5c4cc4113848626f205dc0bb022510d639f8659137210d44e74d4b8c4a1b246a54e3f86ee1b4c3c64e3b8092379e114825e92ef072429f89769bc3140c55a4d5d8ebe1a046f3411f8b02047a21ac5031bc104961bf8c86824314b43be411f894e047c0928121086a2ee208fc53d0b6e23b447788c714a22d3c08f8c10952f11b420244318e7e10c2546c36916bd10d66ae8b4e886310d421882170e9e28944e787a50f761ef44dc89bf138a38ec54b8229151938ee2188223086a273c3d289c50f7626fc3de89b9144a085c3a78a8d955a39144dd86810ebe1cec4de86c912f22a346904a97886a273c3d289c50f7626fc3de89b9144a1d3c5568a9709fa13c44da8e4b136d2a5e21a89cf0f7626fc3de89b90f4a38ec4da853d138a2a5c7224e3b886a273c3dd89bf0f7a26e43d2873d136e271454b852d0a8a13340078d6981ae261258dca5d0ee92a2e32c83f1167228a421e843708e2013c71d49cb86fe3212465c2bd04f110d632c82c90eba13f428184f11196272c39f8a8b139e358c16483c9136e26e458d8435136a14f44e28a97137d2a2e4e78d6315ee0f224e5c73f1395274e1c683c8939726b432c875d09e2140c27e8969136a26dc4dc8985094e322445e88c718ae16044e4c7391389232e164873f13861cec46589d3139e19643ae8503139613c44e4858112ea1df41e483d1135e14b41b481b11515232e4b486590eba13c439c82c90e7e270c4e789b701e6271432c875d09fa26d427889b7094e140c4dc858109ba232c4b94c258d0225e24c0ccd70fee16143c749798baa18942f9443587920f4461281a100fe0b04162825d086a1c9a4bbcd690b6d25d61e48af7071e013c52549738efa0f4429681b10b6d25562c088c712ae2d3c18b8b2488630b2432c825704be08b44aa8e4712f638fc3ae84310a0613c44ba89730e72260439f896b0e7625e430386c912ee38f47208907062e25745af4a978ebe160454b4e3f92aa391c4bd873d12e638fc27e850312e225d472487a50f6226044bf8e4b8ebe160429e8a979c96348437f86f9152d392e4ad896114ba23cc3ba87030b6539264aa8e489c7f255439e8e4712f60b2432c8257045a39241d987a50f62))) (q (q (ReplayFast.packedGroup 6 0x3ef40288fbf0272036406984f3163e205c7da8fc29f8b16044db4fc3936e01fc5f089bf180e31245af4fbf9f7a014427981e503b23f041978dcf13b63efa6e7cb1f00fd276e31187511272255c32b8dcf0b02276c6568a069f832c5419a4fbf875a0adc12e4dcf8c46195c3a8893912ae1e3c3c8876b1b9d3ede7db85b68c2323b447888c712ae2a2426d87910c221d427dec4b30e96142a7ddc36f135d3ee63c68e3f0d9e31b27dbc53f13093ed611d800e9a9308b46a44ad78812072429f8ad71f293ece35582e505413ec613786709f5f0ee42db4fad9b0e24ba7d5cd210c2624ba7d4c1d902fd3e9e3bf877d0d4e1f227d2c58309c13e8e27f89b2931710244c54c1f82aa307c03f4fa193323e7e1ad89849f3b157c0c04f918b022d3a4d0c93912ae3e441ae89a09f371e343c8875f0b02282a7ccc9390ea13e5e4df8631137537960e38de4912b22544234f958b02365269bc94311e624e44ab88c70b022c945238abf0b661d9c3b4840d08a634da7c9c76711493e162358f849f1f3e3c3be4f919416322c4f049a19342322c4cd4f8f8efe3e3635787c89cb339644e14f8b935e0d3c4cc4c2d87b62b845288c2d17253e261ee84bc9f0f06f42db48079a82270a3e6c7cd100d3e1666686a707fe00c454c4f838b02321c53f8b4e9f033afc451878a9857129c4ad896114a222e46154f7f81b2003a7bec187006615cc1fe4f7b884e2d3401e4f79808a09527bbc57300c2061a7bac09f0e4504ee06c804103ca04ea7b9c3d30e4611dc2114b6387f62d8a60cc49b18313dc627481431edf01140288a8a8487090c19a4f6d83e2077c03f4a418c8a29024c9ca3513253dae082813e99d303646744b09844e2c2248fc13d0286042448f4f6983ca01fa7b3c0d901a6003a585c23b16153d9602081429ec7013403f4f61881a221c4444f5f842e0b2412b4f5d85de1ae45384b3581ce2cd27adc6a10c113d663cd877c9eaf11642114995896635644ca4f5587ee181a7a9c48b0b650fde1fb844e8d6f0fdc35b860a9ea3156c2274f4f806a10e27a6c3f309a53d2e0ca812c9e9308b47a3c36906693d1647585909e8716ec28b85909e83278c2274e2d9c5a2dea010c22504b2009401084d29e7f132c01784cc9a5f132c2668b031a5d295652a85f09e7b027c051825c9e772f2c2f84f3989ce28a279bc02f08713cd61fa800e9e6716dc22a85b8932b28047268994934f269c3bf485f8b02217a5e6cbcd0b753a5e2048e9699ab121c66a4f3186762eba797c0e706693cb62538c4e9e5700545394f298fba225a793c1e7122d3c9634086311da13c8e1b482c9079120f6003883d04393c863188da49e3f1f8c4ae4f1d8812136a78dc3e10be13c6640680d0921324241a44f1782e605bc2db40bb81760cd278ac1e7078d331e0b78cc69e271cb46544f11894e25de2c08976968f0f6c34084bd168e1dd2106c5d904193c3e07384e09e1b15ac3c04f0b87721e3a784c1d10ffd3b061128ec09dc30c0c7704f0789ae186a6e6c581164a37342db4f0595c22e7a781c62715913c0657685f29dff1e0c1d74efd860e03ac1934e6b8abe113a56fc63309022b7a6b1cd6315ee39aa548c22315213bee24087069df306540944927924e25e277bc2e50d620a7277ac95d18ed3bce39983229c4f1a0461f4be3847a2f8a595cb2b18a1313614e82970ce6085c2f94a4394862d72595ce27056e2cac0d38c4c9de31d7c5924eef9dde0efa776c6a31dd93bbe0e789689c4f09ac1108935069a389c0d3807e9ddb1adc2274eeb937e31dc4de4ee98d0217e2773c3f301be133a772c77b08e21df2771c181030a02640374ee186fe0c8a76fc4fd1451319e0618c668def1da42be878b0dee16ca76ec7591c4624ea76dcc4916493b661c7834a924f1b244934ed78ad61df276acd390c2d3b4e39384670e413b4629e8a449d9f1b743924ecd8c6a3b2e1ed8e209d9305640c14ec785f60f1a762c2fb07993b0e34e87809d8301941504ebf8f1e0ac43c54ebd80ee248275dc38f1d7309cc1a34e2394a229747114ced8c12180c2358cec9d6f09a414b4eb582b20d22759c77b1c0e38a62af8e289d631a743bd4eaf8ff6205407f48318fe2225a0eac83103a92f8e1108be295eb0d340d68af49d5b1ac434f844e9d0309bc34f86db0ce137de2838e809b8b0564295471f8d521c7a05ac0c3016918ee31d8df6977f1da46e24b7d8c5a2efa5b9cb7316f92eae3128baa9c0b1ac470240b5860e02d2574c2ef15d12e7e3148b9e9c9319447244e3b8ca238ea704c119139d20b63b4882c9a6713ec6994ccd8d4e38224d3cccd134d3aae3da8c6e91c303544704ea9805600a43044ea7857a0b143384d358a0a34d2677c4a909561f7444b88ab081633ba454cbaf10ca22a2752c7ad15b92bd615e83ae94c30f6c3bd877d0ce614b457a8b9e9203102425385d50c520f6c2fa88fb1202231c44f8a6109be109c26080e7006a02fc09f4ea384be0ad41224ea18ede24ba74fce0d022d3a76137834c9d370fc42674e99839223f2559c64f1565355e0798d569d2f120431684229d1710244fb4a5794ae04a2740c6550f721d7273cc0790096045c0a04e679cce26ca0d2c703034924261c7834d042209e2465c15f001a0024226890911960d3273bc62d081239b2385c091011e1c2a736c8c71206) (ReplayFast.packedGroup 6 0x4036660855f0ae601941158b7f089d402e3d68d5290c7161442b82a5055234b41914857812601dc431885705b93b562c08a8e8d2f1754313857d0eaa24ec570894514a624e44ab8903118a0f6c1f08ed50f1a31dc7dc86cf0d2e40260e882d1077d3b563b387851da910f656d803108793e263a9893b15c224e44ab872f0e660c141838e130f1a17d432f8b48800324e442e894311e624ec5288e5700021fdc1928d270e6a3e22803c2af0645401640880fc9427011c5095003811a16ea34bcf03118a0f84223c4470d2d3ffe0698ff09e1306f47844ffb97e21e327fbc02b08013fd63b984bc9f6f23147db4ff1820a393a794cf29081900064a188f300013fbe3af8cf31b7d3fb60d083ae9fc71f5c40680ce9eff114c25e40019cae343c3fb87db1efe204c00080fc9fa70f8455f845d0bf13e760ac8f9c83ab02440ea4a558b0214f46158ef09187230c3958a549fa3023c7f14fc5897a229400d84ab1016033a7dbc3db15c217e461685f508ba14bc39585d70bb23bcc452878d055e211411b4fb58d8608b43104d378eaa24e446389571f2a2c9420687670ed234dc448853b11a53df60328f7c98c334443c8876718c13dfe49d8a51127221743e88d2709560c9405484be9ed3216c3c386189e270f6c4624ee7951600c426749019202285a050c0a1138933a6253862f08121d4449c893b118e294426f84db097e12f40cb80a9003a03ec0678cb19012204260ac0790759284e1fa89db845633a24d0c89d1281184648189570c321cac65440a18e7e02844dc43339e261372050c0a1136105ee3a88c49195102864e0874914263f24509874b0c22028406d84cd099e15740bd804500a22a2c1fb89a102060ccc7e8800f044634a24d0cfd3100d05ee06d84cd082e3fc409f8e0d02860cc4199817b06923f446588fb71dce283c00787511fbe2682050ca130e961844050804b00a2201c7e280e7163e01fc60a81d9074204f45798f7e81431d2c4db85810c223fc405080e7020e3f144de8fb5136902863a586111fde050411d8af306d202847b4825d1fda276c4de4ff3844a003a7f7cff11efe04fa7e6c0dd001d284e50989b09ce318bc2048fee9b833f343a84a138e92284c4e04cb180a23fca509ce7114261d2c20b86111cfe16044de89851b82175431381c900a21d4449d894315c223cc2dc85b708ee14b421f84390cae0f4c3e48cb10be13fce32b8b6716c23fea738ce7113813cd60288fb69ce3284c3a584170c2239c479a805113763ede1f8865108793cd63a58ff29ce3284c3a584170c2226ec7f980510ca210f458583f5001e040c0a081b11f6e26d2509c6111792284c4e08e710e9626f44db86270ea224e44ab8fe70b02255c46380511ffe205c0738333169e13743968ca913fa195c5b3825c9ce31d2c7fb4a138e96105c3088a1300a23fc44dd8651087a2c2c79a4a138c222f243a58a13137a26cc4db8a1b8c5e3fd2509ca1b142627cc5048e651ce228747d387770c9a381c800cbe707fe18025e4c0db17913ffe3088f69902e050458f8f689ffb195c4df4ffb9632003a7fcca850c353fde4e089bd136626dc3138ff5881216047f7cfef0ea13fce4db8dc18b0237044e04ff18206034c09f4fef9e1e24e27f6cfd113813fae7ee89bc9ce339c47d34f498efa39c6738877a9e1f231c7878f489b432eb42048da09fd3130425f83db0a5a3e9c4dd4fe7935e322c4db4fa982a23ea27f2cc8b18921d627c6c35b0efa1dfc7c689989fc7024c2dc4fe18e4611dc2dd4cd18afa33427e3c22d1f8d184630889c49fbf088459082548c231cfc3084ad7936e26cc4da89850b022b5a7eece67137d3f6e1a889849fb308fc12a46118c2226e259fcfbd167d3f5e3e8884304693d264ab8f489f9b23cc4a146118c2226c27a4c8c71206136c39687310f1e3d2430d4f9b808a03647e64b3f83b201fa308c9c10c221d247cd8b3f01ce042c7e2cfc5137a26cc4db862f08121d445fc84e09fa7036c7de8b1f1fa60e8403f4fd58c5e3c7a7e9cfbd102e3f026e0cdc113793f467e889bc9f3713fc4da4b3f8c222cfc2c08f9b136d2cfe3a489bd0c222cfc7cd8dc1936626144db84090c5e072478f8751190624e44a186cf0da6231c4798a4717ba37947998dc0967f18447cd850b01b63ef459f8fd1936626bc4db862f1e3e322a59fcb1f167d3ef602581e502713e6e27489b48c2327043a489bd0c223ef427980511f9226dc2c08f9b01ce040c0838fb5969e2fe47da4f9b80a213cc7cd80d3027207640f28fc100fe0da419780a1163e3f427cdc4f31f36201a7e8c9db04b93f3e3a8862713753e6e0288b1f1f363dfc7e6c1391f9707647b44f9b963e08ec5798369074201fc7da8be11272255c7cd8bdb0d92287a7e4ce2f130918464e08611020e040c0738fbd00a213cc3a489bd1f6a24e44638f91136d3f1e10b825a9f872d3c7dfcbf90ea93ed63a88c070c46189c4dd89bf16162d9c71d800e8c2327047de84f30e923ed44db89bd0c220ee47dbc9b7094e16044de89850a7e16dc47788f114a22a2425e8751180e0f4c31186271376337430046118c2207244c24611894e16043088fb69f6b3ef40288fbf06d20dbc4d78335102e34f47e081e5027203647da4fbf8e9226f47de805109e63efc09c80d301b23f0c4ed800f0476096c1108f8a9f87)) (q (ReplayFast.packedGroup 6 0xfbc01944f5912210321d7c6c91206255c6b9421f844208f412c40f58e5a33246c34001937200044d840a18c6a2d42000c0f50002028410f873d138626b44db875f06ea3bc44ad8a5d138614041af8d411cb240944c2421f81ea02841d780a1000203d427a89ad1382289c4e1837506be261406d875f06ba350472c8ff11656003c0088045044a01945b1803313760f4c1f989b30c6a1d546888939127615f44ab89a915c21e343998305060e3e245a8821f0be113d627483af93b626b207ac00101420ebc280873b15762bfc39e80f51fd50ebe00080a109ea0eba524c55b19190ebe5e4898514ca0d6c4cc8f8d0ab615b422786a504de1dec3e482f1053a0a641108225001e01b447083af122513d627a800109d202844d689b70392407c4e044f5930a028400089ad15361f24513800101b615c47d384e909fe02844d689b7138226cc4dd8635203e3f940d889af0efe381c34e8f9d089d03d628080510cb22ef421f83eb149100064da89b1000203d44e1853d0ebe028427a902906ea2a9c4db8581094e29547788ddb12b606c452889b3180a2ee2553c73d01e913d628484f5135a0dd44e189b714aa26ca07ac001014238c407a47e58c6a1f945ca40f5936226b407a89dba042270207ace59144e04644e189c1130a14f43aa80f51a8224ec39a83071ffe2cac52884bd001e2e9c1e9804513b626ea000c9b5000226c2524c4a500f6028c5248f3c952b26fc4a4c6330d0a12044a44001a0520dd40008a9515ae2aec39d89bf137a1cf44db8b5f154e3b5256bc16709ea142456b8b078e7626f254ad02906ea000454a8abb0e7626f44c289bf0e7a105c4db8feb0b022d7c0288659177a258421f88b908c612945a781e51b152a5627a8509130a3fb439d8fea800326d400089b09303189c5d442d18c6a30b207ac3750eaa24e44ab885d128623cc49d8a51128a294c1688c6310c63df41ad8980800340a451380010232270416889b701ea2a542968f8e952b0a044e08a270eaa250c479893b14a22514529893912ae21741ba8c63167e26ec4c0872f060e2d2c3c68ba70afa072442b498186ea218c63183231efa072429983bf18c216ea168c7551272255c42e83750b022a546c940f586ea289c4e08755128a294c4cc9009128623cc49d8ae114a224e44ab885d02320b44583853b205626ec7dc8323064a260405484ab01ea13041e98fad137a191c5dd4fad8baa08cc7d6498189aa26643a389bd046226041f1821b11893ee64ab83750e5e2d2c7dc8f878e8e26f2583c4d506ea289c4e08755128a294c4cc900906b6250c479893b14a224e44ab885d0232318c7be8307174e2c1c4dd4f7d86463fec1924ba78e6a0c1425f84bd07c63f8a583cfa113320d3c7a48ba7160d318e2c28f8690af0efc2dd82a910ad31861528856952b0dd43aa893912ae21744638581203e40bc5188f950f22074420482af152a3182431c1d1077e024c2dd4001936a00044d843fd8c6a1d42000c9c120520ce4000850b083240c2000d02906ea0ce43aa893912ae21744a188f3128a294c8168281000226140e4853f151e0efc66888630b75000627989b309aa40a41ba83390eaa24e44ab885d127640b40508119167e26ec1ed8c63042e00044d78e6b008a03647be813507f9000631a83db06ea0ce43aa893912ae21744a1889f12762b844a28a530ed63b8465c8d110f1a07f41578b51000231ec63e842b16a61ffa735cb2b1cd6003a59fc227167d40b68148a27205240b42858419138240c64db902f8eaa24e44ab88c710ba0dd42c08d371f2a1e445a58615064540b681484f313820b461688755128623cc49c895710ba24ec26a8375023240b45288999136626ec1ed8c630432086c4c084ab01521302816c3750eaa24e442e8957064a2d2c2be873312762b844cc89b313763e2431a83db1f6f0a2c2f84f89936626ec31a8f8885a33e8426a811902ce3edc168902b8a5a3e9a168c3750eaa24e44ab885d128623cc49d8a511a1e0b447fd83230e6a0c1418384bd097e00744c042d1928623cc4a28a5303a2395c1df82d1133d3fee7fd84bf0e5a404c3c68815055e1fea7fdc0a901fa204440a88090ff6033c157801d1ff53ede1ba87551272255c42e84d506520c94397830516961e342c282af02323e9c296800113652e9e1148223135e3ffc00743fd844a0114032803307fa3df24c0c7dd0fae1f4440a80fd00ea01cc68789810ece31f259fcb07158d0ff659f83fd05c22e9a583cb070f913d7e1168f5e98c718d45708fb695bf1a141698adf18c540a605089ac9d6f0b8475b50278b023872415c4ad1055351e6a3878ea04b2cac06d84cd099e14b42b7855d1c9a1dd41378673201e003c0328031053d40461a390110699408e2278c99134540864e189b70ebe1604688501f8b020ce41ba87551a2224e44a1872f0e5a1d9c3b4885d118e255c47983231462136c3c885b9055e185423fcc5d0daa228c491847f0ffd26a642e8957064a351c5ed499b93520d4c4cd43af80f60eba223c457088d40761fa860a8c231b24308501b9b7e40666c3878ca02f1e443c787691b7d2a563c8878f0d9a1cb454a8d86a02b361c42d5013894e12ac07e5011834e05827f6c7ad1c53381c3be8e290ef539ae06981551a7a0d3413782691fda05fc0c0806b1cd5403e0aa8e9d089d) (ReplayFast.packedGroup 6 0x2aec22741f982361e0c1d989c30c0a00044b48fc51abe2e544df8705130a2d440e7821714de07e444188f31e2107e619f89851f8a25a40e789c307660efc6c282c90312329c227855f03f11c160e780c90a7e1c147d688ef1f1a1a5a7e2c9691f8a3cae19e89c091ef1d544a28a53187a23da669c1cf1fc930f60e78285077d28fe4a188f31276294461e8cd30b7523de0e7894311e633444a28a53077e1f9c49c8957025e2d4c47b853f0a763b545d3878f0b0a28fa47bc93b14a22ed461e4697839e29bc34b8d8f0fea1fa46ed857d1e5623b447b88ef12ae1f9c528878d025e3f8c2624f2b839e29bc34b8d8f11fa2ea45d389630fce3cac0974fe7839e34dc6c9411b87661e0c0008969039e14f43af8fe713820cf43aa89391276250c1ae88c714a223cc08d89b7187a0dd480cc74b13593f9e3c183b30a7a1d7c0008969039e357c7f34b858d5619243058b8505423fee01583fe9fe33ad42274fc59ff625a24edcfc5098918163c183b313b618147f8500394fe2d2a7fdca8d0cd626fa7f8cd5f1fe13ece1158fb29fe3270c29e875f000225a40e78fe79c0e376a4edc60500021f144ed4c3d9bb615f449c89451286255c52988f310ad276e4b489c31382073c3af853d067a1d544a68e591272251449d894306ba19cc4ab8a5311e6276c2dd847710ae34dc4df82f10e52195c32689b305a226ea42bcc6310ad297e6228473187a0afc52f4e838ae63a0a52bca57077d15462a88bb49fcb3f9434bc88311e6073c7d686969fcb21fc441881911e6400c0974a6f85ae121c53783be9fc7005c6df83d5007d3ee63b58ddb0afa2ea46b94fad8b0a318c6ed88ef1f1b29445da46978b76334443d887d10fe255c5288819025e13145da8ccf0d2d3dfe212842b0c5e103a34bc4211ae61a5a45fc7e714a223cc09788bf0989334e3968f7f1da928fe76a8cd3147d3e0e5a9812c9dab1dac3b3876906ce365e43988aa8d2f122c45888af11a61fd43b38cf88c0b1a5c3028d5f86ea18f639f89ac8c0b26e47c68697172a26fc54681cf0c7a2614064853f0e0a23b447b88ef12ae294c52883bf1f42131416b83d30c0a26ec6448ca307c21cb46b946058c9e1ad430247059daa391231ec9b91f1a1a5c5ca89bf151a073c31e852d0a7614bc38288ed11ee23bc4ab8a5315c20efc6c782d305ae406c4cc8d730b0a33043958d970f22357c4dd470593723e3434b8b950c7a14bc29d852d02ce26fc54681cf1f5e26ec7dc89af1f1e258c52983bf0e7a26dc2c08f830b7203c43828fac9f7326e44df8a8d039e1dc419f877f0ce63ee443d887d118e255c57089790e7a26dc2c084a709ba2c942dc879101e21d9c366847e9f73073c1df8ba705a60b5c4ad83671b0a2b8443885850fb216e43828ca49f5f26e44df8a8d039e33047c4899905a60efc43d89570f221b245834fad877e363c5d382d71542256c5708ca49f13381c4dc463d82ce26fc54681cf0ee23e2447688f711de255c5298ae1077e0b4c16b89991f1e0cfc6c285850f22376c6cb86c90df21cac4de85f30c7a26ea7c4c1cf1e2316dc703c5811c8936160e783bf1b1e0b4c6c24b959fda26140648f111c891a5e4dc8f8d039e270419e8755128623cc6688941116e2514529893912ae24ec34b89bf1b1e2ea45d3836906de0de44d7834704c234dc296877f1f4e19cc4dd863116b22e5269bc37906ea073c19e8755128a294c6c7894311e624ec52887e70b6e16ec6338bc10b02121c64a881301fe04b4094801314e52e9e1df82d7174d1a5e4dc8f8d13820cf43aa894311e624ec52889450fce073c3798697130a032429f8bc3958204bc45fc0171b251a5e4dc8f8d13820cf43aa894311e624ec528894514a624e44ab81cf117e26cc34b836906ea0dbc4d689af068e0d242d18b3f0a5a31fc34e877e967f205c5b386570b7611dc63f869d17851a5e4d986f3138226e43b883bf167e14b47d389bb0d2e34dc70389b68d2f33447818697050e16e43c8865f088d381e4e08f891f0d2cfe4dc83bf059227043b885b70b76160423b89b7167e26ec34b8f8698ff313c703844e989f157c6e24b3f8cae1a9c39186c30f1a3a343968c4e917f26e44e0833d0eaa250c479893b15c2073c59f836906de0ddc4d788bf138226e42db85bb05a231ec4dd865d1f4e381c7a04b3f9372270419e8755128623cc49d8ae1128a294c49c8957039e0efc59f88bf8a5a3e9c4dd83db0c6a17d445f85d90bae032c0618c7e967f0b2437989c11372318c2dd82d11cae11dc23c89bb19ba193459f872313321b0c16590189f1f1cf47f34f8d800225a27c4c75512762b845e58b5c9f0b36fc3834f538ffe31b445a8f529efb0ab430c4ec98d861c8a741c6b30efd364e26285bb025e02346678421091600fc6c5c7f11169360e6b9803f0ece1f3c3f44d738f1a3a0c3c74d3f9be204b217bcb4105ee29c2670c4ab125d07e60ac8f9d030a017c0fc4ccd99c23e146664ca78d4a09bc14c4c618abe3b22602c63314e52f261f084c4975314ec23e85ba8b5736fc80d9017059e16ac69f4ba79b1e0efc80d8585194d2e566c38aa11b7e175c4174b518ae62b5e35c877e957705647ce818500be0a540fc81a10695215e42b878c954f04bc6c183be94ab1da42be878e93b71da42be8faf0f1d000600089c489eb13d45f649a980a2)))) (q (q (q (ReplayFast.packedGroup 6 0x195400387b9102e175439f873d135a26dc1ba84a711520d7472c8305060e2c0c2d18c9096070bc42ea860d096626dc20b84a711520c1418385a31366125c21b86050e521ac471945a38c52292c2d1803910792bfe0038df712d12a464df880713762a444e14abb8be2342c2ec8ef3156f234c55ac843046d2a9e6e2806b089d00660dc801895232a4458386810ebe205c30686250baa357c6ae8eeb077a258c4ad895f14a61f9c5708a5d115a30942f8877518b2085c25d822d154d2a464e1800714df0d7c72c8969130a141c59581e91ece050c43e804510d6003a51fc5671711289e76b8f9f11ef26643bd877d1dca1a9444dc557089d1c7e225871e9107010405245a387b6129c20484271136294457085a2910328ec0c1487d9656061c0c0806502aa003a43dc8eb0b1921ae2ac8569201d21a6581840490af195c5b3884b047e095a086c10d029e02f2425c65716ce38dc03f481781f63cac1d980fb0e7e3822180c9071de903ee07d88170e760c02261ce1f09850c0607d8301102f289c4d643bb882e18121a1cea31b750c663b5870486030d0c0038df7137e26f41da80fb0686001c6fb850707660eec3278ab50eba1cf457f8319136601445de843f07ea12642e385c30b8205040a18937016e045c007852b00fa2a4458c8eed06010c661da80fb13861d7c4db862d08120c644d643bb800e26ec1dd89c31602205c32c89b2902f26ec1dd89c3000e1ebc39e89b7094e18b4530434381f6289218ccc771b5e258418c88b917d903ee3a480fa83f3012c0a140fb903225a41da8007137a1d2c20b80fb136614140288605137e1b243158705180e1cac3b589391282240c45b8619045a07e44cc82d30c3a1c344dd84770ca210fa0fcc9af03f224c41cf83428c3b0b4c6b640fb90321d2c4db84a7137a0c3c1da80070966106431784091ce21d4449c893b118e255c1d7861d14a22b845f689bf1c7e1e34367884b1386205c4dd83db173e12f422e80fa909720644de83b50c5e1d4449c89570e9626dc204861d0f1a1b3c71f83af137e231c5f68e71061e1dc41af8ce90a8e03ec1e983db1376193430086ab1cb1206639f89c0902f1ecc32686a71ade1f8230ec72b1206187478747e18c9a1a9c30040fb8b16161c25388d3185e20445a680fb0fc2226a3c2c50514ee04f40a181071ec51c1663b8c49180d1a5e3398b5c8c3b1e1430b46058cae2ada2f6c4ef18850eee31286810ebe0eec64d45ab894e3c722d1cff5173d07e619a8103135e24c47f981f88a431024364862d177e1c34384861708ae12142ed8aa0868729dc28280511c1e050c0a0807f016e126479b800e861b39c431784090f1237ac3a842e981720d220fcc335020e040c4d7893116423de4007414d88122fb46a8861c82371484255814c800f001c4dc401983961fda003c78307660004302811b12d23f140fc89c1000e1d544a28a531272073c61e88f70192030c0658a3f107a14ec25b820104063b5449740078f060ecc000896903f23f144e08755128222dc4a188f3127629444a288270fce073c08d89c30c0a085c1b4836f06ea0ddc1bc89af135a0d241a381450032261440b83091332001c094812f006a00547f3852d1f4e26ec10c8b5b1fd213044d98a730bda17bc0408b5900fe26fc17482bb0cae0962003c7830766181410b811b13860da41b789af06ea26b400089691f8a07e44e08755128a1f9c413893b14a2250c4798349028a00644c283091332168c0e78cd11272030c06583430a5a14ec25b8fa71376086468387d3000e0c347c9892e86870da41b789af06ea26b41a38377039e34dc2db85bb137e2cfc4d98c7b0cba31fa184c34918820c2200cc1cf019214fc0ba8ac100323f9a184c15916823d7422741f987661e0c0008fc512d2073c08d89c30c0a357c5ca89bf03f230f443d887f1106255c40c88f319a22ea4788852d17960c2409780150686381c6f843439ae616ac3b385850f9e36643f4803e86130ecc3c1800112d2073c7e2811b0c0a270c6af8b95137e07e461e888311e60c242438f890b710c261d98783000225a406580c3039e3f1408d86051386357c5ca89bf03f230f443d888311e63c442968ba919a2255c6b9876718fa1f7410c8faf137507e63c183b30002046c4e189690c0a357c5ca89bf1f8a26640fc8309135e1dac1a1852d0a5e14ec66089bb0d2e21ec4ab8f8e8d2f1dac0e783bf1b1e0b5c6b9896312be1f9c45b8129025e005434b80f11c891a5e5508dbf14e6301433a8efa8687073c7d68696861307e43c183b31332181400089691f8a046c4e18d5f172a26fc3828985039e0cfc5a883090a5a14bc29d877f198219cc35289bb089e05641a1887b10fa21fc440895714a2206445b8ce3025e130400a83db0bda2d646c14343839e0efc6c783671daa0b5c4388d7310961f644ad86c70bae20bc0ff82648613073c7d68cd314de36120fcc78307662664302800112d23f1408d89c31abe2e544df8705039e02fc06180cb03f226bc3b583090a5a14bc29d84b7198226ec41e8d0d10fa23bc4ad8ba68613073c537830910f6220c4ab88f31f710c263b581cf1bb615f42c28a6f0186363c3fb881f1ba6052418481ff068621ac43488f312b6215a0fcc7830766181400089691f8a046c4e18d5f172a26fc382898516a207e4296877f0d4a) (ReplayFast.packedGroup 6 0x5b44ae8a89177e1d4a0b6c8d90aa21bcc290881702da0efc0e2816e82db0d6c37987e1000e205c16482cf16822efc3a9893912762174570858902da031406689ad036a2d2c3c7879106461cac37c85f3098707f441e41b5832e06d4192868307c21ccc2f8416d800e1bcc3f0835b0592162440b8bbf0ea624e442e8b41077a0b3c261854902da26b40da879110021b2407c8ab78e8e26f22c4cb751331130e40b86f30fc22efc3a9893b15c2294449c885d059e130c4d681b5176a1e3a0dac589032e0c94194872f060a1e3463b86c7156d05be46c835b000e16a437985210fc2205c1df816f02e206d45df875317462f644a086cd116e2f9a5ecc7531746250445b8be70d922f644cc89bd0f0a26ea5ecc75312762b845288ba309861ffc80b88eb17b12f9e3c8878d0e121c343b3876908ae2a7c2c64bd994a23312261c3e10d06130a5dfc5ed13312d0637987e105a60b3c16b8007102e26b44cc85ed0b521d4c49c893b15c21ffc47584d9137a1e144dd8b410f1e1e4480b872b0df23c6a5a0c5a90ea624e43ff88eb09b226f45a085870e8d2d063ff88eb203616342a483e1157d136642e86c909b231da53bc75513811e163208b088aa3154437985210fc2006440b89c1135e3e2c3b585ed0ea624e44ab87491dd517b631186310f09154600c881713822b4440b800700321bcc3f0852112d217b44e08b4105a60efc53b89690de61f8440b8007003214842f689c103622d043a98939127625044ab8a51116e3a144c2856b0ee21b242a8861d017e26ec7ce8522968326644c28b2b168215ac7b38bd88bdb1bcc2f68a649777129c67742638cf2098a5d3c647174d249e312892684c71db41314bb78452398a5d3c4f317752e5627f8d7a971319046094b858abe33025b9c1f1186d2d6e2378ff68aa316a42a88c768bdb00642f689c114ef18ac7424785961226ea2f6c7e10a42006440b800712d20d6c4e0874913321d4c4de8b331272251449d86c9075e29dc4ab8a5314a21e343c884070e5a15e42f689b70b16331c1df8d8f05ae0b243a98943113e24ec57089990fea1fdc59987e916b602fc06680c50f0a1f4401e89b316e62dd64dd8cc1044e159c2ab8ca7089d2dce2ec83db0be21c0c2154b5b96661d4c49d8ae114a224e44ab816716b614b42b385571746113c4db826f09de247c1a680b920212d6e66089bb0efe19cc35c86a5089e145480d854907c2130a290c375135a3eec29088d90fc20da440b80070e9226144de87550ad61b2431589410b823ad445b861d0a4626ea4c7d0231d06268a4c1c98f1982260a291cc8d0efd14861ba89ad11b20dbc4d7816706f20ddc1b48817000e25a43a58749136e26f43aa89391282240c45b852305ae14844d9835b0a0a2d6c4cc4523902e1d544a088b71272240c315837906ee001c2d483b70fea22bc36485210e121c3422b848888bf129c5d18cc90a5a14dc6608aa1194226ea07ac7fb11ce03d4662878b0a4636fc2a48ccf02ea117c3874523895214dc2914b5b80a22ccc1a48a770f0a383c05c816100fe2dd42948c4a8f7315443c78cbd0f712cfe69383249607205c54880070b5207040648aff1b1e03cc07787fb11ce33143c790170a922ed257fc1c1019204a23f0c7e1138513663c883af0e5e1da419284d90b191f863f089be91ef190430147e18ebe205c3f088f711b21d5449c89451276255c5298a5d17b61e3467986c70d9a2a447758c2f0e8f1d1c4db4a9183960b5c1df4a6198ee17546eb48f786de26bc46c837511ee18ac52bce85135923de46c88170eaa0d744a088b71272255c1af837506d21d7c3c1801907661f0c0038985133226b41db8c411d6a113c2b487830e9226f437486c919521c342bc84770b9e077451d8b21047e09a416348d9803227023f0c7e112d2201c1ae800700320d7c4e088d90c6218dc4c28999137626cc0f48b2b14263d9c007886b10f92366003881700320d7c4e0875f0ea624e449d895714ba1e341ae86c3130a26640f48b2b1ece21f429685590ad21dd422786731f611f861b4837506be001c1ae89ad100e17064b48985133207a475a893118823d9c2e045518ece1da42a847b98f1a1e3c36688d88aa31cb42a845c190fa15a422745a38a8e1a343ba4019960e18342d1864f0bc6001c3c184b300321bcc3dc85c119ba1f845f3871f176e0ffa2e0c007003217045db89b28b83168c00c89c306be261425984191cb20bc41138b848033168c40b800700321ebc39f864f0e7a26fc4db89ad06ea170407988f68b8f219453045c1960225a200cc73d000e168c52b873f0c1a193c40b84170b8226dc6af89c3135a26cc3af80f30a063bac4b1896114a61f9c43288b9175e0ca462b83050466162c00c89630fce03cc2e38ddf0255171e4ad8a5115a9170630684170e7e193c4d68375138625a44d9875f0a0e2c740288bbd1dd610fc1f683f512c617042e185c710ca05040a1835d01ce24dc05b8999168a0ca4295800f044e26bc1168d29089d295e39e84190b46193c259873f136e10244e189bf135a1d7c31683751b5e0d74116899916e6089c4a345a39376168c58348f79dae23dc4c282d30382032452b40199ba600647c187f694c32d144d745a38e7a001c2d188a9136e26cc25380070f5e18a453048a98cb237822d1c9bb13862c1c5488aff0ebe)) (q (ReplayFast.packedGroup 6 0x259e00380e1137e1ecc6a749659cb21934355822705e20a8461d846f88de3fea44dcec90f1503ee07d89b490bf195c39140fb937603844d187b901f50c264df87b3130a0c244cc47b9937e1ecc513460595ea37120c9c9bd082226da07dc19312d2268c71780fb138517061408e5881f700643f080fb0c4e0d7430240fb86ba1d7c00c87e101f61d4c49c89570f1a1704302c807130a26643dc89bd0ab215a4740844e8b8300643af80fb0ea624ec52e85a315c2294449c89030baa1b3c2e089b30a0a195c02886051a6a101c1e9861b1f8e23122e0c3db173e3c4c1c1877313b50e0e29a8cfa832726d41b789af032603841b489a3070626fc4c287b30ad63c3475a8ec318d10e0e070836913460d6c1a389bf133209bc3d98a3f113631bc4cc419386ea064c4e3836f13ae28044d183690b81064e1ba89ad1376201c3f0819313460e0c4d1885f0a5a0ed400c83690b8227d41ed8abf0e96282a2e0c35d06be17020c9c9a310be0da41b7896d12fe0d7c4b2835d0ad2064c4b349a38f060ecc000800712e1217e4b487b99cb20a0440389c306be26644c281e916563d9c43e47ad9aea24e239dc323064a08cc1188bb286f3189453741d5824216da00cc9c10e7a006206bc0f30f71006639d801901ae07543d68a9b1681075631e837513460de40ea8119086226dc4de89bf01e616045af885f14fe28ba4d1c01901ae35344dc40d786f21cfc0ea81190862035c4dc89a31385035e00c80d713851ee62c087b895a30fac2274a6f8d921872530c62514c10de61bc89c08f73217c5d790031af10de639e8d5f0f7207541bc8b0320161cfc3278ad11366104c4db89bf137226b458081cf038a23b45374b03803235343dc43798f720de458187ad1c522d064c2835b1d4a2662581c73b16033fac4dc4ad182323f144dc437980321ee427c8378956b19b41a64a9d985e405a537c9b71ce626e2512c6930cfe22aa3dcc7b9138122060358880934b1fd4457848c93471d7c4d689b706ea03cc2c08d76933f1aa430048d98bb6185a06bcd4106be035c72c480181e6200206bc0d71309200642e88c7100122a64ab885d0ed6351c5a247b98f72270a43fcb5b09a520066ee8bae8f7300640ea8353135e1cf41af8119136e39644c2873f135a28941ba80f301ae26e42c08ef110be29fc6bc40d7965613e42b28a9d1e7e035a3d7c7890c311d2625684dc8e8f145c25684da8df312443588ce6803300644da41c581e621740e28fb5065107560ea89c08b13194457c45518ca22c2a290c0dd1e9913661fd80dd09a5117e364862d0c2d0eee018800e87071414028874b0e920eea184c6af1e1907563c183b312d20754184864f00022c046998fc8861307544b483b30f0606d4000830913860de63d78563115234ba184c77114de35020eac8d9136906d62838000832731047f8416f98ca1dfa07ac62f0c4e27ba070c16d01c203d446c833d0eaa26bc1a884d901961dac49c8705137a1d244d681d50e8d03d67dd80e183261dc40b6833f01c2236419e8755000e24e44a2893b128221744ab8a5315c222dc07a84d9152202fc06180cb130a15ac0b78bbf133221f46608a3b036226ec1518b33135a06d41b3416f867a2a441698bcb077e06c40dc8f9d0a4626ec318861d0d9a1f6c3e982190bb217ca07ac37506d203840c98985135a34f407a899916563fcc18440f591b2064c00380e1130a15ac1b48375135a3ad429189bb0c6205b419e8755128222dc72e861c81c3064c0b681c10192236419e87551272251449d895714a61f9c5288ae11b1e04bc09480e115220efc1698b03177e266407a8cbd0f1e1e4439687670ed22ed437c8cc909821f3c29680170fd2330401f8ecb137503d61c1816f18ce3aba070c37906d205b446c833d038203243aa89450fce04bc01a8a531b1e001c2d484b30232059c0708193076e0d6c1a38349177e2664134826f04d6051407a8081007601fc4d9815b02ba003c227822507de01a401940f58eaa24ec5288941116e2514413893912ae2a2422f80f4836b21c43fd8191036a03bc40044d982da0cf43aa894514a62a4449c8957127629443f380070b52064c3b887b887070324078816f1821075642e80f31e62071419483051a4e1b3455a41c590ba255c6968bae83271bcc3f0416d902e064c0e286f30fc2006473a89c1177e205c3798521038a1f8400c80070b5205b44c289c110fe1d4c7c5893912ae217449d856b135e0c0c3b58ee1168a32dc77583830f0a26ec26c82d7077e2f2c0ea41c58032205c4e08ad112d21e0c00380190de61f842a889c107662d040f4856b0b12188c31586310c6e2f640e289a51346267c5ba898e97b315ac0f48281137a26ec4d9852316eb3a0c0288f9d18c23d9c06c8223047a01bc04d82588b131bcc3f08b41000e15ac4b4887f0f06205c00c85210aa205b44e085a907662dd40f4858896eb1d4c49c8941116e255c16983bf179607543668708968305b44c244d995c2255c31880770ffe1fec42388eb102a13648098237000a07f410480fd1fa640520eac7531272250442e88b703160754387487f8aa226b22c4c985133215ac0e2ce6b01b221f20c5c18b031e1cbc192416d94ca205c0b6819390fe2a243aa88d88323255c42e819303222d2c192416f8a6e152480d416d8de61f8440b835b11b2) (ReplayFast.packedGroup 6 0xf9e29f833b01921d5449c89451276250c4ab87e714a223cc09781291582328c5da85b717f2108404680ef002e114c1f38889111e1fd43e78591070a33e25fcc53f11fd2f9e19d875495ff0f4462383ca9183230457f4a85950a060a5ecc7b50ef52f3634086330be12f2600e83e69787369c2f94baf80a2191c12d4ba98ca240720b2c52902c92c3e1e883c903e22bda329c653161d2e6e3268b08822304c405b811096eb16243288b6d1a292d0e4e1835913092d061698759127a1c3a199c8c712ae0cca454c37f11512cc63b58cfe960b0af43384b038eca24ba580c03b039a04b24a7c0cb129d2bfe4788a8095eb14f43af8581094e035c0798d2318ae0e1c1c281cd11a223243fb886514a22ee406586f8903b20743ba4add8ec219ec3ba48b3911a22ca553c58109c12a6e21d84771609236636288d8950b37e41348ed894e303246ab46bd8892113435e49278d0a249a531c4a7169e136c07b8f289477137426d80f918e9289e3c58791054e361a4e3c23b1fbd267e2708bf90ead0d0e094812d0026034405780ad125d00960128342933b3a7c09f499b933627a44ce835713a900060f98f6d0001261e0c68f4a87b300e41ec842a92cf11ec242901a926b271c5d648e788b217c245fcebd0dad21ae181836b1e61217e35487288d7f1dec3be855b18c91aee35186028bf7001c4da45ed8cae089c1f88c3a86cf0fdc4cf42658446095a074c4710d7d001e00380e9138906964a2893b12861f9c52888f3178503a64b3874501d2217c3aa893910ba1d0c13289af135a26dc0bbc3031e6103a63a2836701d207044c240e986ce0cfc0bb885f04ca3e7c2fd85ed0eaa251452983bf01d203244d681a5137103a61328755128a294c1df82cf15221f9c49c885d1f423e7c07489868bdb17ec1b38fa102ee217c4df879b0d5e1e042968985019217b44dc45fb82ee1e7451341a585ae0b3c00387551272251449d89430fce2944479812901de03cc0d245ed8eaa251449d88bf12850d9e1b381cf1372239c0bb436790be09943aa8939128a217452987e7077e17ec54882d3059e26644d6885f02ce0cfc0bb88e701d309943b889b906ce17b443788710ff603bc07483250d762e6a2fdc1770bf626fa35dc3051a1117ee7ac879b1d6505de0bb8fc8861314ec29784bb0611124e68683e682ef05dc40342dd8eae296c7984177892626e472c8177138614f40e7885f1cb22cac140826502320e941d18b2f135a1d5404082ef00be24e44a2893b1286217452987e711e63bbc2dd886b017e032c16e80e71c9e003c112804312e62ba476089350bf60914236866d0c8a1aea16ec329064a2cfc152872f10aa253438182dc90d714f42dd8a51098a388c09780170e06364a249ce5914c62cac435800f00ca089475b8a3b09262cbc0bb4493844a01941778a7111b624d43368493089d29fe0c28099030122063cd8adc88cf08c441e4177965634f41a38eb50692003c134826f089e0544032807f05de3b04233846d11b605dc021486b82aa21ac69e900f074a2202531c5950ab23712021c043044a00ca4e7c90314a2298c30d49c7950a1d5a43ec0c914e9198624d88a08af714ec5e44403991a337c34e8a1084cb099400389c4876f18ac30c43b58f3631ba132c3b504ca26144ed8007139227043aa89450fce2bfc07983b684cb09944d7836b076d099613283b78e8a26b2132c00706d2100c4e48a7f13b626e44e0887d07720edc1b88755128a1f9c0798129019624e44638c570af63ad44a088b7128623cc42e893b094e09944df8ba90e8226f43158d17139e1fdc6e586610df109963cd89c704c929fe473840294df032429f8ba2947f121c2dd49db8e8626da4e7c487179a2d62201c4031385271e35685730ef11bae0798fc28cdf19bc15f86ea91cf1e7476b484d895212fa3f6c59b189d09963bd8c39089d069603b884d0ff6239c3ed87ed025e328c0d2859104ca3664001803e834b1fec4738ca3025e16442dc8d9914e6005c260872d0e620692201c007138a1d1420149a3831a3be24b3c33d0f7121f60ca81991f85100e1d98119139e217c1dc89ad0eaa24e44a28943118e1f9c4798403137214f42dd84770e9e12cc08c87430e8226dc2868417137a03cc55f8dd9025a0f4c7a789b28807217c1d98119139e26b43aa89450fce0d7c4c28d410ee239641b4835d07721d0c75a8347136e09bc13480f3089e28ec201812890bf001c4e489c08f731ce44e046f99ba61ac6693820910b5100e2b484028c0b3efc6ca458f953e163a104c209064d100e05f83f5930a0fb643e89988613341c2fa42398472085217bc2171189001e00380e105ee0d6c71789bf1686266217bc00701c20bdc4038f8b05020c2217bc2f7000e03843dc42f785ee001c25987e11cb2006419e87551276297449c8957138626143af83ed0ce61a7c3588775089e14b46e2857917b60da475a43ed96561d7c1788019067a1d5449c895707da1b0c760800f02aa21ac1fa857916522f6a1facb2b05e2003c6e2900f0df2124442f840287db2cac178878d0f160da42bc8c411d6a113c2b486f91c0a01ac018829d001e09a40aa8a3b10d62a9c0c142f7800e1e0c25983b312ce1f844038e591c5e2594113898516561aac3258c3b07ea0fb4007900f02aa21ac75a82f70c09266e4cd835d1661))) (q (q (ReplayFast.packedGroup 6 0x8645274d1d94a22b8468e4eeb8206034c7de810d00fd1eb63178b8d08121eb276bc57908ee172276ac1ed00fd3b2657b83469d872ffc1e44c0d8cae0bec606473b81021cea75ec21b07be17d2759c0f709bd2a4e59b8a9319091d7632c85030eb93abe0c483aa9d4b1d0c2d04ea397fe07dc57f41e387920f2c0f183aa9d3f11342bb48a185e2228204cc2a1053202645864cfb868e33ec3cb4e8183c607dc03f4e7398921e2a453c8a70aa539ae32b87209a7f125c21f45c5893a171469f4da78cae369a72ec04f04b134ce3af8c779a6631da727c68b11a529fe0ac8a7e8acf155c2b3844e95eb1efc0fb81e315e938de5f98f549c5b15545144e2983ee0bfc1e64e1f9932381e741844e9c0b0f946fbc88d11493496692803e8ffb03c43fe47d58812120444f88b91b5a137c2708039095e160c3ea41d78112075a6f6c2271f1537ae19d8ba29bcf07dc5ff4de192ae04926efc6731b710c7e399831f0c351b2e36582cd0e193776481893907f9375e27c8aa89b8b18fc59c4da7892e1ca2691c5630ef9068e2e485d3034607dc57ac07f05d61b8c39343e78a0a07d42e9418d83860f9a08fc11f15e9062e0c6818a86cf11241b349358c5224d2613c6571b4d2c8e0d08b22937307c4691400180f600023e3c64d184d148627f85208b5316a43e347c18b521f023e2c5a90f89142e2d4850a8a2716a4289450d8b5214322bbc5a90aed15d62d485748a2316a428847c98b521f223e5c5a90f9512862d484a0894b16a4252449f8b52127a2d0c5a90b4116962d485a48ba317444dc45cb8b9626e22e7c5cf137117362e689b88b9317244dc45d38ba626e20f9c1f3137107de0fb89b883bb07744dc41e183c226e20f1c1e31371164e2c989b88ab315644dc45578aae26e22aac555137107d60fa89b889cb13944dc44ef89de26e2275c4eb1371141628289b88b87170c4dc45c58b8a26e224ec49d1371126624c89b8892f125c4dc45bd8b7a26e22cbc597137116662cc89b88b2b16544dc4491892226e22b0c561137115a62b489b88acf159c4dc47a78f4e26e22b2c565137107a60f489b883db07b44dc456b8ad626e22dfc5bf13711efe3df89b889f713ec4dc45638ac626e2283c50713711ece3d989b88f3b1e744dc47bd8f7a26e23d5c7ab137113b627689b889f313e44dc41ef83de26e23d1c7a313711ede3db89b889ef13dc4dc4c5b8d66316a6bac7b51ae936ee11388f69b63227c4a187508a07140c4dc42f389fe0bca6d7c939180d369e17d893e9b0b11e42a085ba98331e242db4b8b9eda08fc5c58ae68d2f198434b8c18964706741a44a7f94fe2c8c0c04d8380fe3f2c46d42c385860912351c6571c710a7e13786a3053d22ce22983e5116612226bdc72b1e0135de11e8bae970319445c04b0386062c0a0fcc1f103f135d617d8b0e9ae709cc03f4a8588d6119422042f387e216241118229001e0354267429385e628f41498151150935be0ef82ea9adb0b3c1b883be96e30a1c2fc49d393a60e345bb83cb05ce2dc26afc6a11d1d357632287b505f61a7436d87209aa33db40a04d4f8f6a2f426a6c4ff1451351e57b834899570bec65583c9072a3db269fcbff079d0a2e14582850e1134de1e083ab1a6b041c19a481d92061b2431584091b622072699cc49156134b61e3834902a20eaa57ec03b15f908e613882389a470be45fb400d801a09ac59590109a2b0eac1e34d0d84ae0954027865a9a1314b46294cff9e2a02ea67dc60d0e8133e611e8620937b16140c785b69187195c24d8dec903b102431786c91cee039c7a383ae8cdf14f431983db0d02230c396873110391836306866e91ef23dc4de4baf975e26f2012c60d004907160e289bc8f0b1e144de421f843e26f2666cccd1379306660c89bc948329044de4243848626f25c4cb8913792e9e5d389bc99df38b44de4ce99d0226f264ec60d1dd52f8e5f189bc8c7718ec4de4a99953226f238fc60d0e3d316e64e89bc926724cc4de4c5598aa26f25bdcc5b13792da65b489bc96df2dbc4de4b4796f626f2120c2411379187e30f89bc847b08f44de4411882226f2371c6e313791b9e37389bc8db71b6c4de47418e8226f2322c6451379190632089bc8c8f191c4de463f8c7e26f2321c643137929ae3068a6a848b183412246218c4226f2374c60d0dd128663068a18941f183450746e18dc226f2377c60d0ddd105e30684168de31834378465b8c1a196a20ac60d08291d36306874c91870f6c29e8b47118612f261ac2fb1869339e17683cc894714d4426446988d2128a44ac40d112a08da671c1cd1a7d337e781801f0be1334e30a8326999f07342dd4cc7867603bc0dd881a82cb188c1e984010be2191c2ea89bc817302e40b24cbd961e0f2c17c8af68e2f1c6c38b860297fb01440858bfd15ce3db2263c4c70992050a64dc38d068d324632c875c944f120470d90270b02150c2dc8de5036e36fc513870c826b3db409a8ae698ff13fc79a4c6f9b7e289c3844bfd89e62ff2634c7b10ef9312e1e58c4b07a1319657b807f189f05441a44c4b85fe2bda623c38d1e29310e0228de684cb08ec1324c3d89d2133261bc5010eb9304e3f88922980b1d8c2988774954b1dac552488f8daa248c2be858508fe228c2a085bb039a1ffa210c7890d8e16dc2dc853108fd06ce07781b30251) (ReplayFast.packedGroup 6 0x250c4798b7512762b8449c88c70c7210346ca84db17ba23bc398845d08b217da23fc9230ffe2474449847f090636a25bacf290b6d289e039836506fe0dd4363899d862626ba16fcf150fea214c16f4959845a0c846b8862081cb160449c88c7128623cc4ab895918ea28ec5ee80e513131b1c6df8c5d12db3ccc2d98543185125662c08939128222dc4a188f312ae289c6148d9891df16cc2dc81c70aa50d962c080f317ce24e446384e1080e217419d8073063a0c9c116812512ae13743968d210d8618843118385070e250c47989450fce338c03b8921108e335c4368c750e62250445b893b15c21dc41bf8375046e07f44778a2706c923be31186d50cbe17cc3208645142104960398581024a0cec0798755127221744638957063a137427083270e5a1854690431d8e6a0c7426e4137826e0c9a309c957118e1604398861309b504de7838f68824b01cc1bf8375026e049449c88ef0ea104960928137094e01cc1bf83750b02231c4818957169e3e5418b831d06421d5449d86131ed223be31383131c062752309c72b0c263482307c96d13aa277c4c482fb0f6a37ca09bc0730b02301c315893906660c84308412580e60dd41bf8581024a189c3a88939135e04dc189c9690db626c209bc90318b20c841994125935e135420b8969136217946ba8e65137d01ce039875f024a270a039c31309aa04dc20b807306762c944ae8fd515121d4431385e5936a25a44d98c7f13750c4e039812513861d7c4aa8f99094e04dc0398581164a256c4b088b9169e3e54189860f10b5049609b807306760ce44b489b10bca24e44ab812516be26bc36dcd75137d17961878751180e188c3178627137e33744d982c385f6309c3da872100a22c64161413780e60cec19c8137096625a44d88959138617944d986db12721d441fe8637137626fc3da8ccc8db701cc2f289b306720cec09b896912b2270c4d88957024a26bc6ba89bf0c6e1b6c3a845e580e60ce419d813712d225644e189b10b02106402886470bca1dac3b48767135e35d44df899d118e255c5a78f950f22039c203840d0d861884448824111a63db429d8ccb027223bc05f8e42933b01cc19c833b026e25a44ac89c3136217943b589af1aea26fc3b387690c8e014420c858111da24e4665875117ae234c5df89bb11220a0462d840d1b2a29f44ae87910df616cc2dc852d0a7e06c429189851f3a31845db8f6700de0be458c45e580e6191c19d896900a2106419c813712b2270c4d884a70b021e0c592895512b6258445e88ed127222e43a88b4f1f2a039c1898407081a216c44885e50a5a14bc29d853f11a6261432e85d703ce26ec59e8139010e1bb467c8f6692b3129c2c0875f17b614f44aa8961185622f447688b9136612f42d98f9500a2191c61145e5894e30ac7b0814f897e12f42d985e508a62f2209bc07306720cec18789b512d226c409b814f13661b6c3a883fd0c4618dc4dd89bf16da0bec007823d04462d1a36dc073067226c419d89690b0224e44a18941118e255c47988b7024a3bc45928791135e270c3968d7509ba26fc07c87010c6e12045138d990d9a14b4614877f1e2a25620a7c4d50c8e014427f899d01ba003c11e8b2d04b6309c5ba8999042e26fc4dd8bd70d0a18c449c8d7b1aa904de039814f13860cec4b480d5067226c42c08137169626cc5d284d10db611b43bf4ba58a5a15b42ad8701089e35744df4b4b80a213fc0a147018c6e370481346db81aa002426684d10efa13fc3da89b3080226fc31b87850a461d4446589391bc226ba09bc0d5001206c47b682e704821b6c26684d10efe13fc09b890d0802190412e46db8a5a15b42ad8ddb089e1dac75d89ae829f01cc19d896901aa0ce44d885810f060c3c3b8875f17b6256c4b0895d14ba23cc5448751029e26145a1854506c229b44d78775133206c433989171b762bdc4dd81f907fa3e8a0a7c0d503ce053c3ba852d099a13440c0818709fe05545ad89b3135e18dc720863b137d053e31186730ee616cc23b8701137e0bec1e38723058a1b6c726818102aa053c1d8407380e62e92517c9bb136a25a46a689b3010e18dc4df40878d4e1dfa039c0d70b0221744638957145e2c943c88b4b01f21cb43b487670d860c8c3aa84db045a0abc4a184070c2a227c479862108fe188c2d980730fea01dc51d8d870fd2211c22c842b007a000c11b40738b02255c5928755128623cc3b4885d118e1e443b38a2f01f22d2c19182af0e5a136c30a847f0b6616e411686c3080e1884311889f1de204940398df1038e07442158459115621cc1b24085810a021c2dc4f29812216ca039c0730b021d6449c89431282231c4ab88f3116e2c943c88f150e5a1da43b384db08fe10342d988911126234c48e845d0e1e1b5278dc7bf03ea0f3a78ac5811fa13c4e2968e570ac53bee3db8efa9d470bec75187bf07913a8e3df8ea283af04a40eb812a9e23351c0ad807e9e1f0f845274dd5976637543fb4f0d8c3e1c8a62ac6e318a933fe1c68cff16ed3c0638682870e0d3a7e2258e9e9df73a8c0f145c58f7e171215ac2b504893be65708a510c621a047104d1f8f7e347a77ac657092e1102765c00100fd2c4e1208b128fbb18d41ed85f11d9617e468587310bb2006c06284bd0fba14dc2a488aa9ddf294457084bd098a12a425580cd0972)) (q (ReplayFast.packedGroup 6 0x1d14116823b049e04e405f84d7140e28344fc8f670c56301c364898d12762a6c29f8b8e89af1d3c3e08e850766135c3158a1901c9135e3a787c10ea2135c49c44db97fa0144742874f026a0ecc1e38e3904aa0e643118651045a1f043a889391206122c26bc45d1985122e5038a0d18b2281222ec5810c2226fa22dc8c71d0a102440e8bed1322039c5738af31f363bac007445793e227bc62c89f6861b1d2c3a78745066a1f0411684fb140628044f589fd13f21d7c1868704884b287c51189f5103a282a210c7511272255c3c68d7b0ed6384220fc02d001d100e22d845708450d960f981e100fd0d0e3a58c7f082e3a1218ec0d31a7a2cbc1d283a703ca307a18bc4970ba50c4e22484910b9e06b42d342938f7e37ea0eac7bf1d89071e27d856314f105ae2828c02826f05741a540f7895e03dc26e412596ea30a42db408586761baa039c08500e60e141c3837f06ea0da426a87830e9e270c4d789b10ebe04944d981370f823f744df86370e021d4429685450a62150449c8943128226144ab88f3116e34842108dbf03623c541e68c7905261a244cc4137810a270c09289b3026e1d5449c88c7128623cc3af89571a4201cc1c38385127605ac0e3853d0a8214c44c289450fce0dfc4d7837506d216043c183130b72120c66b8aa11012198c0ea896901e60d0a0eac9b10e9e079c0ea4313810a270c09289b3026e1d5449c894311e61d7c4ab8d2100e60e1c1c2893b02d626141ba89b106fe26bc1b487830e9e06c40ea41c780e60e141c383750b02314c2db8b750b66197c614847901e61d24550416b8ebe16042a28a6d1bca314c2d9816b0cbe11e44158aa0826f04944d984d5082602144e1807306ea26c41bf89af06d20c5418b833b12d20bec09b89bb078e079c7b6898506c22664355822704d20a6209bc2fb0ebe16041fe8da1127219144ab8d210d8618841208f6d078d049604289c300e60dd44d8837f135e0da42c08783083204944da81c7137604dc19d896900a20c4c4df82fb0cae0f1c0d881e71eda26145898a6d0c4e3702189c74f0de61f0458783cb05bf0b9c7b64137810a270c20c8125136a071c4dd875f00e60e141c383750b021d5449c893b1286250442e88c712ae297447988b71a420b7c29685450a6215044c283131e2a04dc18e86810c6231e218ec385137e0d9445141378b0201cc3aa8939118e0c74481885d1276184c313813706421854270436586fe26bc361831d0cba1b3c3218959064e03cc4b48e3501b629fc56843138b021fd43ff8dbf154222bc44b86cf091610342dc8aa701e630a216fcadd18a62dd4340868d1ea504963af8073070a0e1c1ba8581094e047c29e82df118e255c4aa831d1f2a3eac09242df8a7a22f44768bb916ea16dc78b8c28824b1d543028943024a31d20eacd63078e0bec3e041c78bc6106404289c30ebe01cc2c084b303aa18fc0e38b390a5a19cc6298775062e0cec4a585e5118e35c20eac08513861d7c039858109aa105c2f2833b01e62f9c49c885d118e255c18e84e119a634820e3c08513862dbc31f83f116da2e241118999001e0d846b4414f8c822db467c800e824b23cc5ba40e5937e33745ec408580e60dd44d8858100e60da41ba837f06ca02143a8894311e6039409286db038d04964b7897b0f6a0bec1e681b103a903960428751128222dc4a188f306ca04940398385070e0dd42c080e51e2a2dd4243852d17961c3a042c07306fe26bc0398375136201cc1ba8365062618c44dd8637024a02140a78365042e13544b48d750f06188c3c286070c061acc1e986730d420b7c2018af916da0fdc20988cb001e2d5467c440393d6113c5d7847f11960c4611e800e85bf1d5449c88c7128222dc4a188f300e60e142c084a70c0a332c55f8a3b081a14bc78a8487112237a44694085829e02120e3cdff13a9053e2c0807306d20dd41bf812506ca0c5c16f88ed038e22f41888385070e26bc1898cd70ffe18dc318888b18ea26cc5538a7d1172257420184a71996361c39b8d210cc631f40a744039376188c4da8a2f14922ce216fc581118e2d3c27089af080e0c4c31b86310bc9071e0e382df090e16e40d889b1135e34b44c241c7838e26bc2dc848706250b7e189860e810b0d940928073070a0e1c1bf837506d216043aa8939128a24ec4a18941118e255c4288ae111e622dc16f8d210e561cb43b4876709b6107c78a808516ea100c206889111a63ccc22c845d0a861c2c2fb84250c1d100e5ba852d010a1dc46f286350c6e183c21287cf122a1a5420144258a5a1174201c9a7051e09843bf834b19b60564201441f98ea361c20f896c85bf160403987551272231c18e894311e621743118365024a0e141c383750d861e1c4ac8327144e0b7c31b842518ea2f744c4442580e60dfc4d78755128623cc2c0807306ea0e1c1c281251272231c18e878710ba188c3618959064e289c16f86fb0b72071c04280810b6614b437a86fd0c621bcc1b4842504c20d1a23fc22917011096039894510a20da43c1874f051e260c3be87c9068e3ad46328269131d0b7e2c08939118e250c479894510a21dc416f86d5123a246c491889311aa233c45d87ff010a2dd4296847f0c7218d421284d7125e178410589a7051e117434a4425928623cc5ba8df1113e24e44638d9517ba109422c88ee8c73) (q (ReplayFast.packedGroup 6 0x6b603f81a7035a2d44295844e84f7059c59583a1048e01fa13bc1191fb626144d7874512620e84007807f00960004495824884a701141298265044a04c47cd807f1fb60e844d742659f163e8458f8f9a84a701ec5748f9b1f41094602581f3028109362038ff88497009c4d8424982ce3e844e289b501f6038458889be848f26147b38fbc84231274052416195d2271c0074135980e24f44a440a39c76028c7244133817a056c6e7413185c23f62085c045183901c611d8223042a09941598b6705e2041c19a83a117e609ea013c24d004e094412481330781009e3a5824d026a18540818131083e04c409a8615020609346c881351032009c12380711d0a093410b810b184e1d1412589b6821704d40fc814303ce13bc1268615020604c41dd8819048e3a1420b807102160eac12e874f0cb610e425284490896003c0b082250e8a0e5437482c71a8e09f2098c247026a3a1420b807102160eac12e80270966093400582110446094c32b813109de07e41ca8745058e1ba42258405094a10e2098c07102160eac12e82530cae093411182211032009c12381350c2a040c073862309663a1410b813118120f1c623836907320c644e28751084224e450388c71f21094e1268223042220640138247026a1854073807102160eac12e86231d0a1d3c10b865b0e8a094c3898751127224ec4638a5115c209dc0a180bf061a2fb47c88e8a861b28145cc89ec84ef3db41e182c684a701c408583ab04ba09341118e8510321d3c655865a849726cc50d8900848f04d4038810b075607d430a8331078d04d6038810b075609743118819004e3a143a7824d04a6091c0818ae70c260cd43a280bf01a60da41c6830d0dde04d4282865b044e17f413b867104961d4449c893b12ae1094528845708b5092e3db824a826b0c340388253048e040c19a838d06d2042c3a281350756097431188191d0a1d3c1d98751137e24e44ab8aff08b61f045af8cc2861b01c401384b310321d3c186425380e2009c25988190e9e094c186cc270a163a8a129c24d044604d4038810b0756097431188191d0a1d3c32d8505078e0da41cc838d0ea224e44ab845b138a321c5af89de848f003c0388819004e3a141268217045200b411289b71376184c4cc80e7020e18441d589b304ba195c12989be80e3093411f82471eda0c340384253980e1a145214071847e3db4309807115fe08ec7b3838d07320da440c8e85138a26bc3b58705137e1ed45a1424b8ace1de2107c557089d01c6126823f1eda3a22013c027136a083c5728f6d049a01c40168613020e0eac186825c841f09341078b190756042e1cb8d3480e318e400740279d0a09343118253004e2ff432b8651082e042c4da84ff158601c421c847704961d14189800f1032093410b8e8504420cb41b4838d15da0cbc18c89bf0d0a26ac210c6c908410c6650b8a1106322772197cb5d142e284454989dc865b07c41e34313894a1194265424b9d0a2ff420b84ff087207d424c8bff065a170c2654071958613fc328865717fa093412582530c460f4c1dd842f07d6084411083130e8a20645fe8e85049a085c03881f11eda2ffc16386c3068e2bc450b8a0513ba1dac78f8d2080e32d2c06d807113720cba189ce8503ea18fc70784c701b6174c2e580710f56169c4dc844d17fe01fc37482c68217105c018802d136a13fc290863f03f210e423284a4804f0934125825310321d3c74289b3004e1acc1898229005a00a432d86130e8a042c50189f9143607d478d814317fe17145fb4313849a2064129874f1d0a003c11082230e96196c4fc87451406286c0fa8f1b0f7e2ffc571849d062626e2359c8191d0a040c3a583350e8a27e41b4838d1406275c50d876b1d461c144fe4027804e198e3a289c4804f198c3a589b3136e18e435984fb0c7e036c00781f5049a094c40c874f1d0a0884111865b1e361efc5ff849d004e174a359c8190d2b286c74246639d0a1d2c4d98819049a00b43a2863f136e286c4e2463f83ea13ec0a1463982060354309461595ce3542309cae71eda04e2308c40917da394c6404249849a09240258bff066918163158604862701c423983128c1f26fc32689ba8c0b1b2438287510e562a1a26bc0510a0a0502126c24d09ae2bfa2f0c5810c21135e16f8b8a865b0f3c70783aa861b0cb41e3424d861a135c11f8f6d0bc20504025824d065d178626b823f1eda041c1968d1489df3db40fc8b6b0279135e69b8b8b04aa0f06025832f97fe0f1a186c30d065e14244e0432f861a0cbc5ff83c10096097c3ad89c0865f1d2c197830d026a3a143a2873f144227cc5048e651d8e2872197c30d0a0e2702186c1351d0a0cbc27787ab0f7e141427d87b7061a0f1c1b48bff071a012c12a825f04760cb43118139017e1d4449c893b12ae1094528845b1ece115c4f589fd103a280a22bca7508ae265c1d7899088b7281c5068c8513b1115e53a898a861b0cbc3db84fb0a0a1efc3d584ef026a3a141d58d370782041c116824f049a04e418680bf08ae398c4a344579d0a283c3a889391276240c2128a5108ae122c53a8b9708b6285a197c74f026a135c19783ab1a6e041c3a5823b049a04e428584db81ba2aba197c135078e2ffc025832f04a9135e26b82fb0d45135e7428bfd082e13fc028813509b60b241d58d37020e) (ReplayFast.packedGroup 6 0x1cc4db44b184820952232c4850e1d116e6518a4e85bf2c3c16f8cbc875f18ac4ab885d0d9231dc39783af064a2cd43c84457875624fa0cdc1bb070e066a224c33b03862f02217c54511fd109e29481a90b41109637989e51cd5108627284cc883f13dc71643c58c56345a1e1c6651a310f061b89006875b0ce40de837311090ea6253863116b20ce41f083e3073235b41b882cf0e121c3c15785af06460c1453143999b9628ea1cbc90310ba28cc11983711de50e56687837306490d0e0e88a3e833703bc0c8858503350cd60fd8bb286630f9400e8017025d0cbe00388631a1e1f6c4058813202612f425f801d0152033a196c00701f50c6627b8a2886271edc3c0430d8e0e0aa44a942e1867618d40398c6d070a15f43c688a5055e1b4c4498efd0646103c18287d3169200e421342bb95ba1dd434688aa856705cc0b8881a84fb2d245e6427b8af2165c5ed83691a2909de541891081f3120438382a9085237d401e87e90fea03e47d2426d8be2342c2ea86d884cb18d43a88c2d1275089638482250e0d096e1758c1a84a70c1c67042518f7e07d41e8424983de0f42123c78b0f1a0e1c2c6424399360f146fc82bb19fd041e0898647020d08ee3df8da6844b024c4a941f38f6e348a0f0c5d50d9236ac2f8841b0e0d06d627284ca835b185c30d82af046906762be876919a23afc5ba89bd18510586583865302c105b62ad84ca82c7158c69741618d4e192438f9000827f02cc07984b082671efc74083ce826302ec1a44107872e2ffc1d58bde817b195c12340a385e21a8a000c0a30232090c05e80dd01aa036c00781330002041c0984001826602f406e80d5001e036c00084fb028207840984133817a037406a800f03f6028c4dd8e7f061e00d402889b30e8a3a144e285d50c52102400c83fd1ce224e44a185871206227c6398617084e1b4c36783d7046a040e42488aa817b02f400084fb01463dba05ec00109f604fc7068143020607a405e800f0263271c7d040bd800213ec0a181e9017a08947d040bd800213ec706814303e601fc0f481311f41028e00080bd014626d427d8b628147028c09980e1139206d44e040a3826639fc05e80451d0a000405186230ca2193c4d989c1081205b44da8163094e03843a8818903c224e449d8139118e240c52880bf0b5623640b0416d89f6037409f41638266028c32789c10ca226cc73f80bd008a3a142048623000226d425380e1035a1d444e289391276231c4818a510b5623640cb8161017e04e40f983a91f8105866648cbb0b1d028e0998e7f017a011474284d5082e08a4000825b045a08fc0b0807f03e6094405181390a0e13ec4d980bf138226d43168409180e24e44e7893a82c302f402281330002078409c80dd136a03843314133817a011400485e3137e183c588823b020e099205ec5e3017a040c0838133137e183c11d41338cc6006473f811902da26d41a189b302663a1205ec6630032178c73f84d502323a1420b80bd02da1794099c81d1b5d02f633181611cfe135474284170bc600044df860f00e2003c123819d09f6035405e813d099a04cc0f481e10aaa058a0cec19d12c9091e02885051a7d06763d98d5282c31e0c2f180010232012c12884fb136a038412489bf0c1e01c412340019cfe13540008103020e06740b083431d0a09b4326825284db39fc26a8e850476094e7ee866284772d9c0388c43001d05860008107047601fc12981611d09094e73f8745138a160439f89c10002039c129423b9cfe1d144e2858113761cfc4e08001020e039c11d82538c461d4449c88c712ae13743968d211d0a286c3648ffd136508ee73f823b00a21a544d9423b847e096c12e821705922d9c59089bf1332249c7424161809626ec39f89c11cfe0674000810309aa105c31387511272250448188b7047626cc5d6822d02c209744cc82fd152908ee02584ff16c210fc007823b1e790586083810300960582018c8c30062212a121c0fb0cc506d6083810301ce39fc26a81ad00a219447428b0b082e003c11480a3162a096a0d6c9b31d0a18bc5fd419d9cfe000407389b50e7e1d144e089c50b02205c7e1410d844a2662000c1ad15e60cd411f8001130a04347e58f670339000673f8001136a129c0da80bf0e8a25dc4e241b5835a00040da819d9cfe135409e813900a21cfc28540019cfe06b41218af304a6003c06a80bd0e7e1d144e089c500023f04099819d135e2d2c6458fd51365000602580010271094e0e481ad0486011406e8139027e13fc28089b3138218bc3f188f10e8a39fc5158243138a00042c08c831f823ccc6f286d30d9e062455041b594ca1d1459180011f8106b60d6823f047606d408681671f421d1413b800904a504364c282471f3636dc03f810d001d06d60d6823b047e39fc26a802704da26141238fcb1ece0ea409e8139036a0144285426d8232059c7d0874504ee01141244253938a00640d68113047608fc0078253008a03741d08ecb0271094e73f89c5004e26bc1d68c8b03423f544d98051159906b61298e7f09aa04640d68f8b1f421d1458f83a11f963bac4e2873f00fe003c0258fbd0282036c285855101f506b60d6839f057a2994403898504da003c7b380bd16a2055c22786a51d4d09b61108214835b009c13b827b100e3bac007822104da28d40d687451829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3274791870887d31d3c1f485190a3a26c43d2848a8a3b123428c87710e9e0ecc3dc85a886031d3c180851d07d31ef43d183e88a3b1ce428e451f83fe087228ec301091614663a787bb0f420fa61f489b08603371c180824908321d3c4e4801913621cf45838fdd03ea0f2a180c301138612344e482490e7a2c1c6e38163936e26ec20c89bf1fba29ec5d58163120a3c144da448d93861d3c3cc8aad07d300644e2430186d226ec1f489b106021e943de87bb0917271458382490832117e39e8fdc8603092439e8b07139226dc2ea875f0812371c4df830108bd11767b3817e87d31d3c00c89c50ee235041af8e59074a2cbc4c28b2b063a3f2c7b38f65001d092612483e9136109b61368708888b36dc4c243e98e9e00644e44373874a0d1a124cdd104910c865ba8ebf1ea50c6e6938cd684932c1c4df831b0f4a271436483b30e9e2ab43af87bd0e7e26b44d98e4509aa16046908373082e258c4ad8961135e219452888b906fe09241908969086235e21b9c9bf06361e944e286c907661d3c556875f0f7a1cfc4d689b309aa348420b896312b625844af886514a22b8445c88f3115a19641b98681184a31647af8d4a86e71ef43d289c50b020ecc3a78aad136626ec1908969086235e462b8db306d226d44c28edf167230e47264321936604645de89fb0bc90c6e64889b284931dc45a1816706ae26144cc82ed049218942ea86810eca271418d88fb124a252c2f88db90eea0f4c4d9852d0a7a26d427e84ca8637271436489570e7e0c6a124c7bd04910c6e4e28b311359090e2ea83db07c22eea05dcefb0e8a009c4e9838d1d0a326c5bb824301760c8418d8d3b089611343508c990aee1d2c74789c50f6a3f72190c027071a2ddc05d822d13a61ec44e087451d0a1ed477d8a0f0ea224e4481874b091611744e2431b99820bb41138e2508e60e346538f40859726744e142899bee0fa2103c943113e25143f3803b0852024409640a18baa18d40508aed03a102862ea863515de10242ea86350432081c05088cd118e227449c8b8d06720cf43094207881202c42ea8635120a242c4818ae1113e24e42f88423169a2e346038691067a12346c58f7a8143102431a80a11b622d32050cbad081218d42ea8617055e0864058869506721d5c49d80a115c21a142f840a18812175431a89391276250c463890315c2227c30b85f1084602843488d2b0cca2692078c4091e3a138425680f11541074631a8ebc81670f0c46940b186b618d43a8894514a6193c18d80b30596175449c89030c46194c0e7807507be21741908e7f135a08cc19483230162349c80240b38636193c1eb83db0baa18d43a889391206250c479893b15c2251452980b30c2e106c20e81d110861a8c2dd851b06ba154c46f87d90cfa2d7410c86b30512194c3fc83730fed074631a87510c9e24e448185d50166185c20d831b07ae0f6c4a188f3088a081c42288490a3222ac28d81bd03a21f6a28dc5830b7514663a8893b15c22a242ea851a840f18d43a8894311e6175449c89030c9e0f6c1eb831b0166185c20d84450c320f7c49d8ae11512081c497851911a6146e33e866905062d72222c8bb088a234c3b087670aa616ec2d981bd1e123d1228cc51d0a3216ca103c2071a4e08d2222c51f0a3616ca09ac57d1af902ce09a86350ea20c6c49c895701661114190857f037a074445f857d0ed23c2a2bfc64f0c6a1d4449d8ae1128a294c09a857f0d660efa329c321077d15fe31a8751128623cc32984450baa24e448186d5108a15fc45f87890f0e0dd42db85b90a32106c4978c73040e06b22bfc6350ea2250c4798939120617542bf83730b6e16e428d8519083624bc1038c728dab247464a86d68ca7395c24185838a2e16e2059c1350c6a1d4449d864f07ae0d7418d83db128623cc570894514a61acc19080b311a61f6448d86a311be1b5c1df85530ca502ce32783db063618d43a8893b07ae0d741908ae10d660f7c2ea89391206250c479894514a619f43678b5d04320a24059884311c61a8c1df83730fee16442c1437383320dcc2dc841b03591a8e0de81d10fed02ce367890310ba22ec3e885531cae1a8c1dc81bd1e121f6c47588450b2202cc2d946a38b6e0efc0cc87ff1e890c8619c83208167106c0d68d27167e02cc1e14583890637c43fc43219cfe26b218dc35d0c6a1d4449d8ae1026a24e44638957128623cc2ea89030c9e0f6c1eb84090c2e2f745d682af0daa19f45ae821907be2514529885d0d660c842c1831b11761f442a984af1cae0f0c183869486370abc42187f7046a395c0e883390aa60efc46e831b0d461f4a190c4091e3a138425787d11fae0ce4518832120121fda36ac8d30fb222ac48d88df1e121b5c2a98c19148d1ace143828516b91a8e25783c28d2b102430b82af035a3f5c42384af00ee199626f81971e39194e72b8dc28c9f175431a875112762b847db85f48c7f14bc25e4639897a12ac2548a4e8c470ac47be4615855a08d2309c1ad1ef61fbc42346118d2219f431a83db1ddd17f675287968b8b139445445c38ad633020eec1dd1da9169e4b3870e8b430b545ab458f844616222a8ce6f12d114a66248d208a4301cc4d645018d92102c44b88930a022cdc384809308fa1ffc1c38d888a0319e43458d391afa2292121c243071a34b2277c9ad098f) (ReplayFast.packedGroup 6 0x2662135c26b13310bb6176899880df0a040374279850209e214dc29b13310a7614e899880d701ac4cc406980d22662031c06313311ae635c899885330a644cc42a18542266234fc69f13311abe35789988d6b1ad44cc422184422662115c22b13310bbe177899885e30bc44cc46e98abe29fa36dc801080e071236cc75f14891b561b4873b15ed1aae0648dea8d332bdc1e34493958e2662221ce7b18b10a5e03e81df123d05a6274816884d309a44cc416994f23cfc0074147852e2662055c4a90afa1da422185030ea21b3449c893b1286255c4168a5111e626f408f8ca30c7e38745ba85b70fb6222c40f801d02d202ac3e98493028d1a5e364862b0a051a563e789150d3119ae3b38cf48b2f24dc08b80791a8d096e3df85790b2e096c3c7451b9746328c25f9013102a204c3fd88e50b222dd2059c0f30cb216ec28d88e511c6150429e813f016519a625487df202502de0a080b70285199668f89988cb33d0c2dc465587de21a2329c4890ffe22d2280c5d50d9224e44a0890312ae22dc6d58a33026a102c28088971126216465787070e12121c16c464f9b1a103a324c6350ea20f6c49d8eef15c21844685417b8c5616043b5817a8c7b195c34b82171cb917362c985cc88cb0b54232462d892e190c57a45a394ba29441f08bf10b4518a666089988c2f006419c837518ed17963be80870f91176e35589988b8f158c3bf42a98e1e0aa43834365892e0d922d5c3251359146628480d714ed142606b89c1067a25a406b89c10672141e00089ac8a0739cc3a844f98c9a2e42113c651044e38e209bc391026d13d60798dd309e90bd617f872281330bd4357809907910f9e24b83e689e32e144cc44ed88e2113a250c4a11e7a01ec04f848b96320912231c6890e11117e62e870684c7176c13144298c6e30c449e8bea86cb0d942e8431b937618d44d94315899e13341e9852d1b910c066088abf003a033a124c94311e624ec52e893912ae14c437b8c0482c7150467840898902234c5508891081e2d34214808b002e02242bf8b17051105862518a9f198904862f184e512ae32a43a584cb0af21084698891108c604442e5411f9d7e2dd43fb40d7960e04844df8655023e26ec2ea80d70c521ce44e28121137e14643a78019136205844b483010e7a30dc4db89b50b0210241ed84a71f2a22644668477115a185c17d8c0e82c304844df85190e9e1ce44e2801913621cfc4d680d7023e26ec314811902c21cf44db8dc705f619ac27c8861136a08b452c8a4a82c3391409089bf0a321d3c39c89c5003226c439f89ad023e26ec2ea80d70c5210642c080f31ca2368436182fb045a1c9c7698f3d0941047e09089bf0a32035c3a78739138a00644d886490e7e26b408f8b0705f61cf44db840902c225a433580f3154e23443f3886516022d144d78d63130a070c6ab812d018e00d412e822d0635058608f8739138a04844df873d136e160428c8b070e3e192406b8419186e26d40b090010b56270c33988c90ebe14f458d414d9876266208fc121137e14646e38739138a04844df873f135a035c28384ed09f225a44db89b501e619ac5838dd911a2047c2e34121960e117c06b8739138a13c44b481211376122c0b184ed09f226dc4da8bab0bca2412090c74f0e72271400c89b108be1ef40908dd713690486278896901ae18b439c89c50d9204844e1875f0e7a26dc39f89ad1bb203cc53e814d12ba2cc43c68315049113f664b89988243035c22f84fd09da26dc27889690e7e26b46ec88c914a2048227ec74f0e72271400c8ab3136113c639c89c50e9e00644d8845f0f7a0c042838aa888bf1bcc06b84190e72271422f8b06865314f43ba431b86520c6c1934249935e391406b811f1bb22c1a08fc74f0e72271400c89b1023e1ef44648a510242270c43e8d63130904863a78739138a00644d887bd01ae1dec63485570ad632344c289bb01922e5a08fc0d70e9e1ce44e280191362160408f8c57138623444638c690fce23b42968a71204e26147f689be81af1d3c39c89c5003226cc124850909fa13c42818969136a26dc2c080d713761cfc4d6811f18ae270c55688d10fce10c45388f491309035e31e874f0e72271400c864f1386194c5568249136613f44da850302421d9c3b484f1136e129c2c0850912d203cc62b88d11192231c3f38a5111da322425e898507c23fb446989bf151a035c6718cd68ca7193c4e18249136613f44da84f1136e129c2818739138a160428489690e7e26b40798c5711a223244638a7d0fce219452888ed12ba32244c28fed137e2a3406b8ccb1a42338c75f838719ae1b1c3ff8aa118fa18fc42683e30df1193e12489b309e226dc27e89b50a1225a42818739138a047c31e46138196030c68345099366142412445e587b6129c5288ae1172e12f41c18bcd0196030c2a38d068b53102444f8afd10c203cc11882330fa9160e20488d91c16372c078457f8d022faa2a9c9b5000e25a228ec2f5133112362b68d4e8603141c180448b9386122c28384ed09f225a44db89b5091a15ac4c280c90a391236246877d138514765be8b068917178c0b189c887d31d7c4a8892912ba1dd4383878b0a5a3b5a0b1c249137618cc37983e90e9e00644d8873f135a0c044b48b070e7a1b244db816301e62eac4e18e77120e1d7c340892512ba)) (q (ReplayFast.packedGroup 6 0xa464da800712d2036403287df1f5203ec4e283731f960fb451a86a50d2502b628489b5000e1d5449d8a5d1a820d7c1ae898512d21e647b382e5001e01941488fa906e202b460286730d250dc63aa893b14ba14f43b08add129a26ec33b87ef137d0b964b489850eaa250c479893b14a224e44ab853d1ffe0c7418089b7138a20243af89bd0b02047a148c9b50a121d5449d853d0b4626ec1af8985000e25a46a0835d0f323d9c4a188f300ca1f8c7d489b30fde36144df83bd0d0e10a2056c35f130a26d400389691a820d743cc8f670a7a14243aa893b14a2250c479894514a622ac40782910602003c0328fa905ca0a8c0568fcb030d0b9603288631e121ffc2dd83bf18c611dc16489c506e6360a056cd4106ba0d7c4c28799136a001c284853d0eaa24ec52888ab101e0c04007894311e60a4446988e312d23d9c3b8807505460dc41728377137e02b42d9430192d226140538fff060226da172cfcb00ca3ea40bf807f05ca056424a8882815b15e400385090eaa24ec528893910ba14f43b8874f07661bcc07087cb138a164467d8c1106020e8c05680a90b550dde1af8985136a001c4b48d4106ba1e647b38fcb0a121d5449c895708ee16bc5ed89c5063a003c0328fa900fe0bbc4414371936a14243aa894311e62514529853d127629446a0835d06be2614455829110c6001c4b4893910ba1dc42dd83bf059e0a944df8c93000210644d68965064626ec39a8a38852326d400389690f323d9c1b483b91d6a1bec2dd85b7089e11dc0cc806b1f521e84151837706e23f2c3dd807f138a26b41f6800f11f211ac0208883052200ca3d0c7ff18ba02044df807f04d21e82423cabd04d624b203bc7f500ee2224490833104d90dce1348372901709bc33845c38f06170c2788e830f922fd422747a78f4e2712349c88b1015159e0408af7108e261429f8cd4815714bc055449d8a8e1a4c3ba425b8ebe1efc24e81f71c52096c1b485cf0f1a14b43618c530ce6159a128c2fb04a1242e19d8be7038a24e2484c4fb0aad174675a89848b2718cc41e85f9194a2d2221fc1871309104627585930ba10c5e3df8316809b01e424c804d087e050405b8411022d0bd624d82f48f67157c4c245298ebe14a43aa45658aca392a2aec55d130909de2c982770a551c961348e811099159e24e82ff0e49155e2aa84cc833f03244da417786fe05da08ac7b30ace155c3be4111833e044421081148c23294457086108acf1ecc484844f0ace2f42484c7b31d611b7e36f8b0491d30f6c1f083e311d119f62eb867d0be524061648c1685cf0b9c1e348ff81ae270247dc88b021a051a47ac9b309022d02478c5c1136123be4df89b501c226c240fc01913cd1636181858d11c6207c46981490cce2462170c48305c11ef62738e9a8cab10dc21f86551c65184630887dc83d307a44c2475d8f7a1d72472c04b016e39e246fc08115ed237600c89b08c47188c0cc822491b314b42a284d301b7036c4c248d59bea29ca095ca73025523460e68df5025d17362ab85cc919f15944c2462d8f6e1d644d08bb0862f13dc316831683df07bc4c248cd938a2a944d747398f7e3a0439c45758f7e15d414948cb8be617c410d82191c2d1d1e1a3834904d2057c0ad807f0e6e222c03182a088ab1d1c2a784551ead23262ed8a9884db250445b893b15c209b2113c2ed044d230e3b086771da11db63b688f48edf1cac3b78f0f0be923066cb836287cf1efc1f340258016009206ec0dd16c62e542678ee716b60a8242fc0ed018204a2099c49110bd008e17d864d004604ca45fc4e50aaa34c22bacaf703ee312a24ac4950ae922f64bf80071401122e245825c806301e433088c300622a5a402c0af100900be264802f1b3d0b7619d82dc91771df47728e7d041d22e61f984f70ac6132a062c4ab018a12fa45ac5b10e1d0d0e1a18ca51ada372a457c8c11821090e1f18242861332942fc8acb0bea1a0c18485d90c7111b62368471099513e627c8998844f089c4cc409981322662085c10b13311af6776899885030a0435e40a381462662451ce251331170e2e189989143297c4cc489d8502391a18ec31d1331226656b8998912f22844cc429f853e2662006c00d1331222e5908998910336ec4cc486996f6266210fc21f133121965f1899890c333a44cc485994822662426cce7133103a614080e890972e6c4cc416f82de2662424c2811dc5211e7938998905b0a044cd404380862662415ceb71331206644089988d7f1afc4cc46bb8d7626623e3c7c713310ed61da89988bdb17b44cc48179d3a2662405cec113311e163c289988ff3329c4cc47ef9f6626623f1ca1313311f7e80689988fab3f7c4cc47bb983e26623dcd00f13311ade35b89988f472c244cc463b8c7626623d0cef713311e665958998804300844cc47919d5a26623c3cc4d13311de662889988ed32ba44cc475b850224223a4c28111951cfe4b989988e7b2f3c4cc473b850234ea39cca6713311cde48989988e5f245c4cc472d947a266238fceab13311c2e62289988e032f944cc46fd85022fa2172c2e513311bee62089988df32dfc4cc46f79666266237acb2d13311bbe58889988dd72b144cc405f80be266202ec05d13310a5614a899885230a444cc42e385c62662137c26f13311a9635289988d830a04360406580ca) (ReplayFast.packedGroup 6 0x184227806300b60b2438182a1042e2d743a0405b930a14fc28c894311e6072451689bb0c622a3c49d8ae1128a294c28483bf06d21de402d800f0e8a26b43a382170686276a030c9b5000e03ec4e2879313c5016e03c888b00ba04341504041815a270c4da8007005603ec4e28819136a001c01580fb138a2cbc3bc804100fe26ec28c894311e600244c2853f03922a3c49d8ae114a2251452989690a1226fc3188e99145a26cc1a3834904de056c0ae800f089e01a43a28743135a26dc1a18c11042e02fc4d44041936a001c01580fb00670dcc4e2402b801202b44e18f9f005609a435a862900f600cc15b834680670a743858299005201b2015c0ad1386146400489850392251452985091f3e1ad43148033045600ac2bb85271d520a841648b29077d00ce2f189b50a32250c4798009130a072429f894514a602b44e1800712d2142435a8629157a00ac2bb89e311ae0da413583bf05920a84000878500da091404b86eb04b226cc74c860e805718a435a846b0c1100264da80ad1386001c4b485090e9e0ecc004802b006601047418fcb18c2113c291852d191a1dec3a7805b0f9203f41e9860900c2026c3ca867080b71dec7418ced00b601861a38d3d146d016e7e5809b069a19c40d387130e2a01fc487900080833a0c1d9807b00822cbc15e82c50bca157c6468671089d01061a38eb504e6113a019c009136a001c4b480fb138a016c01983a50081016e3cc831d001d00ce4da800701f6271402d83a3135a0da405689c312d200cc03c802b1f9631844dd80090a32250445b8061080a113c04d80a70d3a019c03740a7936a001c07d89c50ce224cc36186dd141e18744df409b868a09d422e406f8cba00ac00489b5015a270c28c8941116e24ec528893912061424339869d156a19b44df815505a625243188885001e26cc38785b103f611dc23e80a50326085c10d82150c7208b411e824f0bd6308430d4061936a001c4b48fcb01f627144dd8519128222dc49d8a51015a270c2b98f77017e328c03086730d5a26fc1698631075a345c3a0405b815a270c4da800712d203ec4e2803300f200ac7e58c611376002428c8941116e0d1c69e800f0f3209d451a844f030e02fc03086ad00b6019e4df8f63129226ca030c9b5000e03ec4e289bb0a32250445b893b15c2294405689c30f021e6c4df8685129218c44d98e21091e327a02dc05b136a146449d8a51015a270c00389691f9600ac1a380091a7a003c13a8a35030e02fc6518c61089e1e644dd8941116e19cc3568a97137e0b4c4a489b3000226b45d383ad0789016e4da85191276294405689c3000e25a47e5802b068e002407d89c51a7a003c13a8a35030e02fc6518c61089e1e6401989bb128222dc4db8b9715aa26cc1e9848f014a11d416486730d5a26fc3188001135a187438783ad15461d02019c07f165e313a015c009136a001c05689c300b600ac03c815100660d2407d8b2f1389016e4da800700f600cc07d89c5165e01061a38d3d04e2003a019ce8300de1e6427887b9001d00ae05689c300fe018404b802b00660d340ac817d0a4500ce05689c3136a001c4b48fcb001214243a780331ece003c3748fff191a387c4db852d157e0f4c746850b016d00ce05689c30e9e0ecc13a8a35089e17943be87931d6900ae03f809b00c2017c4da800712d202b44e18519128222dc49d8ae114a2142407d89bb138a00ac22787ed1d6a1ba40ac89b706d202fc7b3834d18222e5c10989b3006626fc16986850c6222d444240338f3618f2015c9b5000e03ec4e2800900fe01844dd809d0136017c02a80ad138601044df802b11f20d1c1a689ad06d205540be800f03f600ca015c9b5000e25a413a8f6700550106226879b1c563b3a019c65d136a14644a088b7128a294c49c88c710ba02b44e1850905a62f2c4a48631110a1c3c2d885af0e8626dc55f80f707c60ea43e883970d4500ae4da800701f627144dd8009015a270c0b38519127629444a2885112d21424130866d04ea003c0538fff02aa26dc424877b094e14b43cd84bf097a0c044df801d101a0b4c34287d704320a3a004c9b5000e25a405689c301b21ba400480670052016c015844f1eb603ec4e28b2f06920d1c0a88d72801302b44e189b5000e25a406c86e91f5200cc4e280e1065a26fc6468e830ef6113c00486df1d71002600580091f9601fc02083bb0c021c7438d888280832fcc38b871d110500ce4da800712d2036405689c31f52146414886e90016250445b893b15c201040c3852303ca3f2c4dd8b2f068e1bf413985fd089e1e6c4df89490c6226cc02383ef0066085c6528001032626b2020c745015a270c51a865d0a5a26d4003896901b23ea414886e900160024284874f135a033c1a386fd04e617f403f879b008226fc07e83d30066085c3a181170276142c23f8193137503f655f89da819f26b405689c3146a14b44da800712d203647d4851905221ba40088167128623cc49d8a51127221742848369165e0104168803307a6131455f84bd0e6a12ac1ca8325019e32c407e42d1936a001c4b48041135a197400580090a3224ec05689c3042e0eec11489bb03260b444df89b30f3638ac5b38660832714644a088b712762b844a28a531272231c42e850905a61a1456f86310e1e2b242fc89b308ee0ea432381930875))) (q (q (ReplayFast.packedGroup 6 0x1182140c2fb08a102663da89b513660a0466680a70f6a11cc08a87b501ae14fc4e08751127626ec17d82650c22085c04c83d0896b05645bb44738f661df2228c1e707a10a066ae87b5199a23fc4da844f136626ec71584510f6a1e0429684730726099432482170a3a0a820c5c3d7154102c67e788fe810f00644d9818b1376021c4d6828101623a12043c01913760a0403989b7010e26cc0588f86810f00644dd828100e626dc2ad850909ce05b41e980870baa189c55c893b15c23cea043c08700323a144d68281095701cc55b4281822a0a042e340878ab60064043841f1e7226dc74285208317021c00c818b137e045474284a99f0e13ba0c5c0870a2a142407089b50ab63a144d68519128222dc1ba80190c6e0b4c49c894510ba255c52984a90d9a0efc0c58bcb0b4d12a600c863705a63852043c019095226cc317808701c21b2416989b50ab6385400c850912522a245584087810e0062254c0190952021e4df81150012156c04344a980321d3c1d986f301c226d42ad841f06ee1df2234cabd0d6e1aec22784690ab618a2234cabd003214244e184691d0a23245b789ad137e26cc1ba86371f0e1d4c4db841312720d7c03981c508ce25a2234c9c3157a1adc35d844f0a1211a404e89be88d31d7c00c86c90c561d4c49c89570f160d7c2bc855d08d112564da835d05a60d6c4e18709091f0e5c5e5447f80321d3c1d984930c520ddc2b144758c621872236c4f3082d11ae02f818288d30564295446789f6036c46784cc88bb036c61e44318ce61a2455e8602880b157426643ef81b6233c26943ed84d600340ac834c87830a245508039003a31aa1d0c46d1a610d961d08364876b0e5c3be43b18d860cba1d6ce5f102d011e02380d90285013e027849900be02921d4c06b05410e9e3d9844e874b05440d743a396ce37ba0b3c1670aed038e0b380e280db059c036417f82fe26120c1c183130906160c28984830306044c241ed83da26121cec56b13090e6e2b48984873315644c241d983b226120edc1db1309017e02f898480cb01944c240d981b2261206fc0df130907ae0f5898483cb07944c241e783ce26121cbc5711309034e069898480d701ac4c243958ade26121c9c573130905660ac898482a7054c4c2415182a226120bcc1791309055e0ab898486ef1e0c3e443738f061f021b8c7830f890db63c183b086d71e0c3a643678f061f0a1b2c7830b490d163c186f086871e0c376432f8f2e2712196c59913890c763d589c486371b9c4e24301874e271217ec39d13890b961cd89c485af166c4e242d18b3e2712167c39313890af63c989c4856f1b944e242918dba2712139c6e11389093e1d189c484771ea44e2422b8f362712109c79f1389083e3d289c484131d044e241dd8e86271208fc9bd023d00c617e8030837b175466f41a7889622820b2c5e302c9008e0138022832f151c2d141938c6e2ec204cc7b501310646319857e830f14141b2417d895218fa0adc0171a4905563af878c82770e1c0c84117977e23fa07ecd11003103ee28489b081ef10c473740718c9a01c2067c2fb047501763228b128087017402140ad8e660822053c31b11fd02762ed84f8813708a45d4407b865a26d203cc09d08d101be6ee8baa80d31df4033c77b1dca1a94107406383ba2612030c5951389016e2b6889880831e744e2402b88960d9a004c0ad136a1d3c1d989c3001226bc0158351130a010402d89bf103227141968ded0b86124a02dc519127221740038969000226b41b5850906060c8c192894514a60d444a088b7177e016c1528d6d0782367202dc1970a32250c479893b14a2251452989390a12001c197852d0a5e14ec2d68629077e26ec16b87fb15422054809876c808300ac05689c30a1200244d789b50a322514529800712d200044d68351127221741b5830306460c944a188f3127629444ab88cd00b626fc5df8041059e0cbc2968629137601841de800712d200044d6836b0a3224e442e850906062514529893b14a20d444a188f3064a0b3c197852f1fa2332c57088c70b72366438189b315760f4c25a8ba70eda0e644db406190ba0dac181832315c229442ea8231077a16e438189790be2337c10e84bb096a20fc675892e80b70d441b583b50e8214b4119832e808314240038969000226b41b58519128a294c1df893910ba0c0c1928351128222dc4a188f3127629446658bbf00823c2402d832e80832efc284800712d200044d6836b0a32251452983bf00c20d444c2893910ba0c0c1918325128222dc49d8ae114a20f041cb822f0e1a1c243c285b1008226ec33484bf097a007405485e70bde1dbc4974061837a0db41df40418cba19d402089ba80b716c463e870d0cbe1c3a020c4f11c0d00ae73a8009801226141ad80ad1386016c35286b9089e145433989b5000e25a40208009130a14fc28c894311e600ac07d89c5103226fc0e48a2d137618c42dd893b14a20314570894514a624e4481885d0a1200044d68d6d00c6019c43c8b2900c21bfc1df40678c6207ec43285d512f2337c41e4063800e004402e8d070be617c441e83d3060a07f40218395064e02fc28d40618ce626ec3a080fd1c7a25e41f1846680b726d400380410012261429f8519128623cc05689c3005603ec4e28819137e07244dd85bb12762b843bd877f1d3e) (ReplayFast.packedGroup 6 0x240c4ab8e6d1302055407989bb06d2008c4d64029853a0a64014806c849726b447f80d712d21544079899e81cb23fc0728705137e270c12589b30c5e10243a889391276250c4ab8ae114ba227c77881550f1e1b0c36786d306ca26ec2ea8379169a0f4c1ed89b509f60fbc1af825113610d96326825113620d743e382f10bb63dca072c8ff01ca04541bb40e591fe01cc1b28b25135a178c4ae8a890a3226c405d89af02f603921bcc58b0b0e30bc3ff868d11ce0aea125c4d5082e23fc1258365017a0dde38289be86cb3b6c058424b89aa105c47f82f30e0a26fc05e80730012092c4d643219272255c4a188f3137a0c82196c4770b5e226a02bc47900ad0bfe19683aa85cb035c4d985110902135432c42b582b2113a10ac06501b210fa0dcc00b1b7a0ad46214131847e04c20afc05f00ca2bdc3bc800f1cbe351a048c8cf09ca07bc043c87f087d00464e1807b0122029c4dd801102be1abc0438e2a82bf26cc00c81150a121d4c4a188f3028a0724299835b14ca006408a8753128623cc4a28a531272240c3a783b30746016c296855b1e2616dc278844f08f219744308c6d1b86175470583be828b0e5c3bf401180f600441cb877f0032142405387531272255c0a289af00220ecc4df8cad00f60e5c42e874f0efa0ddc23381b912d214944db414580f600441cb8019076626fc28480a70ea6250445b893912ae26cc4dd874f076a1dfc1bb8673028a06e44db815f09f6036c0f481c185ca0fba0afc379003214244b48b41090a111c0af41b989ca0e820a2c07b072e1dfc1da805b028a056469885bf1789057e00c866b05a611d45a088850d9a11ec0dc8a9c828b016c208401180320ecc4df8509014e1d4c49d8ae1128a1f9c529893912ae240c4a189b3137601ec3a7835b0d7e0ddc2b18a650efe11c402d8673089e145469884fb09ca16fc4b489b70a56070442f8bab028a057c6c784470cd62a44432800f0022164c2ec85f107ae2a8461787fc81230bfc1b28019022a26fc03d856309ee14244dd86310ea624e449d885d15c202443bf847100b619cc227816d11720f4c2f885f90e66175410b8e851f0e26b44db837506463cc41168969038e003c13582148123006428486310ea6250445b893b15c224e44ab84f7083212cc169868506f21c3c23b8447110a06c404885cb0af21e3c39585f10be6007c459444786ea295a1b2ce7500f626ec00c8115137e14243188753127221744ab8365135e26dc656844712d214964358a56888f158c27b8a6502df036c6bf816e86cb04544df89af195a3e1a17fc07b0032142417f89690eaa26ec49c895706ca26bc1b7876b190e0d444db83971cea3e1c64e86af0efd0d9600c85090eaa250c479893b15c2073c20c84b30e9e0ecc1b2852500b60e8c35f852d0ab60e5c1bb85bb1f0e113c29986f30c4e175432e84470be206f4297c4531c09149600c875512762b84292835b072d149627384cb07a63e1c31385d51f6e2b4a1b2c1cf00321d3c1d989b7150201cc29689ad07460d6c3bf877d06ee38ac0ac8bc506ca0d221d1c77f07461afa17fc0190a5e26ec17f83af936e01cc28342ff89aa3e1c73f807b003226b41ba8b9509aa0ecc3a784ff0a4a072419f8509157224e44a2835b075e294c02d89bf077e1abc164877f0ab60034227800f0ff2035410b8d4307a60bfa292c39701b61014292877e8a5f01ec00089ad0a5e00640398a6501b62f1c4db452f94ca0e5a292c77d1c560dda276c28516e1037606e8a8a88e31a942e344118d4a113a1d1c6af06ed0bfe227807b00320ecc17f8ad313ba238439b8ea71dfd0bfe7c3886113b10b965ad843e84f317645d9832484e708f469441378992273207ac13701ea23fc3398d08834304dc47f80f50ce614b46298187822a270a07ac1150f4e03d413c82b705ca14942aa8399030e14bc3d38279056e03d41728525030e0e642aa88ff022a09cc24b89b10342198c20889b5138614b44db89ad12d21aac31389bb06c2176a172cc0b04f309e41cc82e5022a38c2172c49b01e909e607a84970f4e13b413c872705ca0bfc17584f9065a0cba172c69f01ea045424b87a707460cb41978301105909e632b80f483433a0417281a081eb04544e18279137623fc23880f5041111c64d9847111fe04dc3ab893b0a860f6c4da45438ce614b468e89b488e315543c888cf022a11c41b08a1488e3045423886c10cba233c1b088ff026e19cc08a86f313ea08242ea81dd141624d45c684090f5a3c0c0fe8939055e1b5c10d88c7123a21143e98235095e3aca13cc5db04f2344a0d0c7bf0b7a0684740452f86be22f2290ce810cc9146e1628345091610b602584f8826f035c09b842c8a1b07bc1e844f985fa0b9403f449b8cae125c3df8aaa805f1414028816b005e3bd2239ce0912de25ac19c897c885b154412880fa84f30d841cc41a1856e0cba09bcea301f502663138aed16b901f606a8b7880bb113403e8279026d00c63da877b006202643da82fb07a20f240d0864309361c9c216805d08e5126e371861f17c201fa239c49b0e322bec03f403188e61ed423080991aa6090427c803100fd13e617d87b51bfa06841e844f195b21d52239c7b50ef6118404c8d530c86045406b86210e2219546138f870a1911863da8d6481331ed46b2809880af1a442a1805707ae)) (q (ReplayFast.packedGroup 6 0x116116832a804b26c42e0800b830a002c4df822b049d002e00586631359002e4d880a1001606144dd88ff004a002402d8f21128a294c1a88339039235b44a088b7128623cc49d8ae10fce18c44b489af008a113c2ad877f05fe19cc5ac85f107a62de40b680bf198e355c3ff89b711d6139c17240458d4a09bc3bd82bd068d0096790894514a60ce40e48d6d128222dc4a188f3113e24ec5708939118e217431881190012016c01285d5008a3d443bf8673037a17c41e984cb09d213fc4db89b317d6102407c40458cba1a943bf852d008a01f60ee89b6808b0ce40e48a2b14623174278402580b60d440128f51179618c47908941116e2d6449d8ae103920ce47a8894514a60d446b6894311e624e4463885d135e113c432851502d226dc5188a2d1542342c1e9807d1f9a2de2012c191135d002e4d880a1030a26ec0058007039e0cdc4da839700b6045c28c877f128a24ec4a086730d4a294c3f38ae1116e2d642278d6d05fe17c42f983d3003e2de405f8445066a04a2005c00b12d226ec3128185061e1bcc4d88315072e016c3be877f086a0094790893b15c20112012c0db096633646bf8b7913fe100432d810d00490c6e032810d0df1002e0c289b113760c5400586311e4224ec5708969008b0e5c3bf86a50ce6016c4dd80db089e2de41e982ff0be1002e1cb877d086a1dfc352805b096633644be831b01b61344266815313fe222c5ad8401008a0434258800a87f329441ed817d15c2347429d856a83b33b943bd877d0d4a0e9a0a9c1d902a6060218dc3ed0322264c1b280d90603034c007424f937e1abc3bd41ad835a03b420541918d4a0c6a0c2c9c31362064400389b513760c0447f835f0a3224ec5708185135a201c021c3ed0b36093c2b9844509fa0d24227856907f2010a0c2c007136a26fc178830f06a626bc1f6859b088a00cc02f85a30baa189c12287870ed209bc0c245a380be1914430873f030b15a42d38184860326c447f835f0a3224ec5708353135e0fb4180859b0066222c331874f0de626ec1048c25048a085c68641918322270a18ac0a111fe0a4600489b0832326c405089bb03220c5414888ff12d20d7c31389bf06a6168c4d783950aba0ef6430844e85230c5428488ff12d20d7c1de8673137e0d4c4d785a3072a1574227829110150ef64b4835f0eb224ec1a980db077a14b42d1c0db06ca26ba1deca5d15c237241e98d410b36079402f80430ad205fa18ac00911fd06464d880a1137623fc4b485090c621a04004819106be141c4d98da512762b8452e8314832318c43ac835f1282036c45b8353032226bc1de85a28b4f0e542ae844e8b4b1a0460286311b922f0c56e801f1c0a14bc23e81cd03760c36186870e831712043408c050c6213c46e48add039a06ec0c5431581b613fc18a45a3978214b41b24573849e174218dc31b10150d960f283648adf05640c2452f980a16ec56e852f1b910e763ac893b14ba301457089450fce2f0c2fc85f30a82175c197cdf706610bfe2ea820883cb07942cd41e3863a0cbc17f82108143028418e839d03c5149644e89e088d70bb410840b980be11ac05c843e865f0c74292832e856f0adc24d439d81420c740fb84f8842307bc1e640a1814215bc4e189b101420d741af88cf06a615ca050c1dd042226ec47f85a3136226d400389690a0e04544df863105a61a14003896900823c844a088b70e1e11dc050850506b607a41ce85d2814326dc4d983db014208222d1c21100d30104034406180c2173a108c8f10421167e02885051b36135a24cc553136108464dd8211136103d624b80f51b4d08464da800712d226d447f89c306be12644df821106a626bc2cdc3010ae1084617881e900be012c10844998d021424567893b06a626bc1c189b303d20c04019888b00fe017c24c8bf68b33065c52e8ae114a21a3c6338d1d17862b743ba83e304321d8c527459583d2070214dcb83053515de06485768aff2b8431886811df2184c2f8438387b618d45288ae11a3a0e0c2a3856a8aef1a0476e4573935e07b6019830100fe017c0f6846b087e037c2b44571806601fa2b7c0411a4515ae1ed86351d9a17e42f88d0b003617643e78837043915a61f6855f9cbe003a1b2c30100660d9421f455994ba2b846e4877515ba0f843b1876511811556013838d0e5e04c474045438ce6033a017c02f07cd03d607a85c88a4b07bc16781d48a1b0b3c1a344fd849e1bea25fc3690e5d070646784fb01b60702251c369190a041a016c05f03d60e4c1d4802d087d0ea635c83a8852b0564235818315ee0a541a5427f873a1df2005c00b04fe23ea171c4fd1bce0b8a175c2eb149911e617d850c88e31d7c298857d06410cbe19783470c1a0822213c32f03ba109a035c39500d610fa001c003000a03420c7c1d7031e206a231c75f0ffe3fbc475824681070d6404141bf8c561b24603893d08c505d619d8a6f0319046e6a3815100fd020e3af833b0a9603243aa8c531272251449d86770d0e255c3f3882714a206cc25184bf196a22ac0df8825025e046c0418174864f0cec079875714b60c9a1d8c57907611046797812c87df13f40ed81eb0e5a3b0a1d1c1eb00fd0b8e1e483cb05c63a020fbc1f71ac10e8617c84f886030c041bbc15106910d9602f807e804726cc08a89c311fe18bc20487511272) (q (ReplayFast.packedGroup 6 0x66c4db81d905063e1a04ac1cd0076120c04a428393761a3c0058ae118a6150429883570ebe25342ea82bd037a17c410c828305521f644698e05149e208c77e80eb029608cc580880285531b3c41741d9801626b403980b3136d062e47f80a11cb626ec347800b0ebe009c4d68073136e02cc76886d9136a14b422e40b39376189c7c340a1937e002c4e1801113621ed41404033871a04c41388ec6804b234c66b4013827e2292005c1d90142009447f803301ae004c00583b3137602cc7cb89bf0596062a11dc359135d062e0e185450eb22f0449d894312822b8452e88f3116e15dc2d240b3801608ec00982ed004a07641ac89af059e0f22012c9bb0142002c00981d90066035c165866311fe00943188759128222dc49d8a5d15c21a041d980b3135e0ba415884810552062a174c3ed059e14b429e89b506a20fd41748db48563250445b894311e624ec52e8ae10d0218c42ac85a4816726b447f86310eb2250445b894311e624ec52e89450fce24e442e86810eca0c0c672877505fa0ac4214848105521c1c0598b0112a50ac647f86310d021d644a088b7135a24e442e8ce5127629743b2877505fa3c940b18303180a2b844a287e712060ac418682eb064a206c096837b00362352186c6310baa28cc0de85f1044a1b1470242fd839a16c418642b18d0218c43ac893b14ba30144a088b715c20e741588ca5039a0aa45504025804a26fa0bcc1790695009611d851d004900ce17e89690026002c19c89af059e1cbc0198f6c86730d640ec42fd8026002c050833905fa08ec1aa896887170b3c397435583ce26d439780db035a13e4035849f00be26e21a8c1db03d615c219cc9bb03b2004c00583b3014214f447f833905fa08ec4df86810ab22baa19cc9bb0c4e082219bc4f907950cd668385f283b307644e180130016084c35f41d99386076419a88ff136a198c050853f001626ec19b80311f2e25a44d686ab156d0cde29f862712d226b4355807c866b004c005821318661cf40f884f883b307644e1431585da11420ecc00b0026084c0ec42ff874e1df217ec2ed0049061611d818485d703cc55b42e5913a26ba095c759127604ac3478941116e168452e8c0515c235ec33e839d0562058c46981bb05521fda145c68f0eb2250445b870705160ac63ac893b15c22f0c2d8839c84e3076c1d1415b81823952009c013041104ae29e8598804b0f441e481eb09f1004e095800b014226ec47f874f0c4e004c4b489c30d1e0af41b080b106ae085c10c821b1272251449d8943128226bc42e89030fce2b8452e88f3116e03044df85a10cc626b42a889bf1376189c2ea85f101421d3c00583b31466356c0128271031206ec67b83ab02b600d420c841d0cb629a4639427187162cfc3fb415b8a5e04b42a0815a804b189c2ea866f0049030617d823b059e0f341a481eb068e109c08d82710df9015e29f80c9018a116a009c00b11fe26ec313812b0baa02841588969002626fc34280c10162120449c8941118e240c45b80570b421c3c0ee8583136d004e47f874f025625a400982cb8cc639ba009c6630016084c53d89bb0142002c09588ff056226b44b486270eae250c479893b15c229444a287e70386084c5ae8219043635944da819f0a7e398453880c5194604bc0d987d100250ac610986270e9e17544b48663135a15443ab8939128a24ec4a089030fce2b8445b82b1137e1a144bc85a1037a08641da89b5173e0092158c21305031df43bd87b31c5506160c283c91ade0f2a095c12b001602844dd88ff05620a0434289b31386083e214835706c20b244d781e7041d0af63478098850326fc11d89c306c20a02158c8ff1376189c3a7812b01420ac437986850cb626cc1fe84811272250404c8903116e085c38782c904ae08b45d6807c8563002c3b88119076605a4137c355059509b66b289b4849f3dbc773825e841f0b3c1e3418585fa0bac27c412b93760284005812b030a06461b089c2830b002c01389bb014206444df8185135a1894342812b00a2175410982df135e0c0c10789b509fe077420b8c0712762b842f883d30872093c252856d0995093e01381f111c9083e31286850baa14fc6038099127224ec54482190436240c5288d1d04c6090c06283e11d42293a0c2c185001506460058051004e0bec11d865701f20f22095c051004e079c09589bf02d206140d689c3032226d20d6c0db169506463428f25180e02641ab8763128226bc14288b7059e0f1475783c6830b27041078b1c82d3079c10983cb07421142095c2fb0476195c07c83ce8183175431886850386301c04c8939128a24ec4a189410432086c48187e714a22b8447988b70be228b42d0812b11960f940ad80c1111204bc093888710820cec0d6412b84863222009c7eb11c600fc2c8808d0b69002e4d8801306b6002a08bc44108da10ea07ccb3b0915004e00989b080ef29cc6ea40259466356c0128dd30fd61fdc01f8cf6804b331c095401391fe028408b89bb004a002c2848009096603e44df8f970d0a0b4c4b481cf0a322d044a289410902121c23e8a530fce22dc1df8475056201dc4c389a302b6004c1368c13007d01de4a287e700ed045e4d888ff0142009400589bb0a1200241cb80db022e26fc5678941116e25244d984ff0999045e47f8025014203e6004822b0769) (ReplayFast.packedGroup 6 0x99476889391276250c2f4867b0d1a2174481895714a2297444f88f3135a26f45d08b93097a05f4129801b0e6a19a415d88d3107a1fc4448811f03fa3dec19587af081d02660138033001626ec32b8051184e028c4d6822d00e626dc7c384f301661754058824d087900a64da88ff001601ec4df803313ca026401489b1138626ec1fe893b14a20f6c019871f0f6a14b4262896901920a02014c0330051026601989e5137e00a44d889c30063002c01989bb0d5e1c7c3da80310a5a17543138969016226cc49c8943084a225c48188f30d8611dc4c086191ace16ec20581b1039a06ec4498aff0fb608cc4d640299362270c3578028812301fc134834a80ef0afc1a2403f847a1bd2014c71f0f6a35d40d383150e7a30cc0f88b0d005100ce04c841903c20ecc005803f0ebe00cc47f86f31f2e26ec3a78685015212cc1ab86d90ea224e44a2894103b20d844ab87e7116e26bc03b8e85135a06b44b48551038207bc06889b709ca024405f818f01ce09ec48840d1801600cc4dd86850de623fc7cb803f01321b643a88939128a250445b81c100ee24ec57087e712ae21743af836103c20ecc079818f043608d439884af03a217cc06882190f9908d600588ff137600cc3798f970ea2250445b893b15c224e4463868509be13743c487090e0e106c276421b801600fc3af803311fe26ec335878f1e62145c3998305060e09f20e0c5310a821684240819b1f0906b604c841903c200fc3b8800b11fe1d3c4dd80330d0a1bcc0f381c106e610a41648b0e81530264005803f0ebe00cc47f86f31f2e26ec34286d90ea224e449d894103b221745288ae114ba22dc4da8b9d1d9a33cc03b83db0a6a3a1410c821b050a2f3468589ad149e1c3c39988d3015212144218cd7046e0caa0a0c369078e04ae16481be813306b40f08141096626cc09580990766002c01f875f006623fc3798f9713761d3c27b836106ae25a40f788cf135e1d447428939128a24ec4a08551135a255c3f38ae1116e0bac03b818f017e134c0c083d307d60fcc0ac8e5f1dd2113c007821704e504ae01f8033001623fc3798f9713761a144b48a8d0db21d44095828b0a6224e44a28941050a1b3436488b718f23a140cd89ac828326ec01988ff00161bcc7cb803f0ebe06b417e81e107661d3c342836106ae25a44da86d90ea214d42a38939128a24ec4a0857f12ae1f9c57088b707c612ec11a80771d0a15444d68141031e086414280ef1942028217ec68505f906b60f089b3061a00fc1b081ac861b26d40f089bb00661a1447f800b0de63e5c01f875f05fa07d436c87510a9624e449d88c715c226cc11a850500a2135c02386471f0e039c56d8bef136d0bf676889b485bb002c121c07b136108d6005803f11fe26ec01986b3037d078672d803e80ef00cc00588ff0de63e5c03b89ba83b3250445b893b15c224e44818033001623fc3798f9713761a140f041a986762004203890a80ef1b34748403f807e270c0058011136201dc3db81a91a4626d20d4c7b7083200cc00588ff0de63e5c4dd86850ea20f6c49c893b1a3a255c5288ae10a5a38843ee85f1017e07bc395843f030201e42e7857903521e3c1d58c1a80ef00cc00588ff13761a141fe8941116e36e452b800b11fe01cc4db89bb00661a1400588ff07fa250445b8db91f0d00fe0058011046a00fc03b89b48133002c47f89bb00661bcc7cb8751128222dc49d8ae10d0a1b242ea80990e12090c3834077936207cc4e1403f801600444d889c3046a00fc026cefb135900fe0058011138608d401988ff0de63e5c3a789bb0d0a0c3c02689690aa22f5c49c89451282231c3f388b700ee050410c821b1f0e26dc07984f517da2f4c2068df5106200fa0a0c07711fe00cc00589bb17ae24ec5708939118e1bcc7cb86851c2617cc2ec8f87136e0b7419380f3070a22545f6407791fe00cc00589bb17ae250445b893b15c225143f38939120621743798f970d0a1b242ea8099037a28cc38487070be2086416a84530912356c03b88b1070e2cfa026c30f13621edc4d980510a0a07d416f8141135e0764323804d180108d617e82bd0066002c47f86f31f2e26ec34289c3135a02ec01389af12d22a343aa89391282240c4ab88b7197232dc2d087db108a0c3410c8235064b3164742430d91fe00cc4dd868501323a1217ec00b0022002c47f807300661bcc7cb89bb0ea20ba64db82cb8a023e1a15ec00b04df00444d8426d99ae2f6a0ecc00b06fe0762121c5f104360b5445941d9937600cc31285d50606002c3b58685190a110c530895b12be08c442d88ad048506b60f381ac834b1efc23c414b8192070c29f81a50ea902863ec8a4f1046052c05a4033806602844df811503210286019836111fe002c019874f0022270c4d881d90142154405d8b2683b326ec47f800b002226c44df89c300621ed40ec8a7b1e05076600588ff137600444d889bf138600c43138753128623cc01980a112d224ec52889450fce1ed410d826d038614fc0648d928317009c4d640a180160464008826f006700cc05089bf06ae26bc1ae8575136100ce47f80a1137e1d3c72d818b12d207647378357006626ba158c9bb0c4e3a120ecc0a11cb6062c1ab89af137e00cc0ec4283826209c20ecc0a111fe002c0c589690eaa24ec4a287e71272217454489ad00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2037c00b04de00fe0fa816b00a21bcc019800b137602e43af84db007e1bd41168c59120e2574397836919390086005802111ba008400c800300de25a403c833d136101e63a7800b0de61dc41b389bb0d0218c427b875315120fa436486471d0a26c47c380f080df002c137802191fe0ecc00180b9010e008405c80190eba000c2a889bb00160ecc567893910ba25a44d789ad168a01e4175402180321d7401985550aa200cc2aa8003137602e4340863100160ecc61f852d12d226b403c82eb10ca0acc0684019803201bc15e8021136101be00c84fb0b2a07d400186f301ae02e411d803305da1cbc57b804b03f2136c432865b163100ee3db8c328033000c2598033001626ec01d8011003225a419e868118a60d7c1a9852d135e01bc4d98865088a03544d6806381521bdc03140ed80ca003a06ac9bb0016004434080190c620cf4567893b15c2250c44f894514a624e44ab885d06be314c3af837501fa2a440aa866b0a2e1b342a7847b07ae0f645e6873304f100ee01d89b1017300cc4e187b7013f158c6b58cd90f0100ee47f874f000600ec2a88087937618c400586810ebe00cc4d885550ea21b644d789390a5a0d6442e81ef0e5e0da45ff870500be02e40898087087e139422285cb013e1bd203cc9bb00162b3c4a088b71272255c48186310d021d7c01985d50d9234cc3118ca88077000c4dd800b159e24e442e86810c6230fc296803312d226c44d9806f00f2139404389af0aaa21944d6803b01a307bc22280a9887e0604032855e810f26dc4b4800b02ee295a03cc00300de26cc4d889bb0d02002c3188c3f0a5a00cc03c89af0aaa21944d6803b03de1114043403b93761a04318800b159e24ec57089450fce24e44ab8c3f0ebe00cc0b881730a9a14e4094812f036603ac01d80390b260cd46df8cb51a0e07fc41a4079936626c44dd800b159e24e44ab86810c6230fc296803306b207bc03c85cb0af212fc5ed4079801626ec1ac8acf1272255c65b8941116e25143f386810c6230fc29686f3006611dc03c870f087e02fc65f8953007633f2037c9b313761a040058631187e14b456789390ebe01bc09089b68007000c06889bf09f6014477a83f300660bc432b89bb015e035c00580a9103e02f420383d313621424076821f001e03541f58353135e21842ab844e81db17543138ad30ea6085c49c8d4904b1034600180af004203b2058c507136e0dd4072402186be1652001c0af0016035c054881f006626fc17880030832125c32b802108e603444d880b101e325a44db89ad06ea146436d8938816312cc05840d18cae125c20c803305e212cc7c389b10163002c4dd86270ea624ec52e8ae11272255c2ea875f135a03f41ba81550d861b3c39186730eea17c40de851708b23812010c9bf0006195c27b8497001602a44b480d7103e00cc17880af022a0c3c3a580ed067a26dc3aa80d11272044c1a98957135e15944328021001e38bc0588e5f165103b605489b081a3002c3af89bb0baa189c20b8751086e24e449d83d31206255c57088c50be219cc33d868d0e461b0c0aa86190f1607f42c381030c2902c6005875f006605543c786c30af2172c031823f0161000e00580a9015e035c40f89bf022a034407880ed12d212cc00140f1801613943af89b1135a159407e857906be06d44888b5b150604440c140ed8c8a104c0058969103e11cc3aa8939136e26c44d683750389034600580a901ae207c05789bf022a3a144b484b30e96000e4db89bb0c4e002c2ea87511272250c44f893b14ba2b844a287e714a6255c463875f136226cc2848e3f08121eb43678e2f08aa314c34680d10f12161c1bc87d903962d4c1038b4d101a04bc07680031691034600589bb0baa1eb436784090ebe189c3a8893912ae38fc4a1889f128a1f9c4638bdb1e3a03c41dc84af095a00ec5a687d9025e0f7c78c40b3935e0dbc4d840b1873e09a416340a9937e0944054402f83ea00ba054c8ff137e1efc01982f1001602bc3af89bb015213dc067849b01ea06843618579062e189c28140a9815e26fc06b896901523a8c73740a99d4626b400587551272231c4d980a9016226dc0798409004613843c488008163002c3aa893912ae1efc01985c5135e096c57b8725068d02a642e87bf00660bc40058645015226dc2098177038a26bc1b487390e4a3152054c6450066002c27285c5015226bc45f83bc815f061c4df40a98f7e158424881a2814726d404cc9bf00660b7428e80290a7a23fc005875f13761d3c03d80990146106431a83db07fa09942898ed1127224ec4a182170ce619ec346886712ae294452e88f305420a644de8b93097a05f45d08261015e006c15d88d3104a20fc4398969136e087408f8e6103f615e40a4836300ca2444681800f021e26b2051c00b00f623fc01482dd013226fc05189b30066147432b896914ae14f4005875f1376189c76887510ce619ec34689391286240c47983211a72260436186d30e4631b423b8cce814714f400589bb12d22f9c19d8939128a24ec629814b0336294433d8c67014612ac00540a3937614f449d800b032e297449c890310ce1d7c01985d50c4e11c419082bb1a72209442788731302186c0a483630da608c41338d0281330b74014853d11fe002c3af89bf137600cc08c8027013226cc31a83db07fa) (ReplayFast.packedGroup 6 0x1e3443b82ad054e0aac650870900ae17bc1064099801623fc4dd80030c621d4449c8957006601bc052802d19721dac055830f00f2250445b894311e624ec52889450fce2a3404c857b015e02d424381cd11a216e440d8caf0bd2160440980a6816b002c47f89bb000618c43a8893912ae32e465b80ab128222dc259807b0066254c6508aa0815f26ec00588ff000618c43a8893b14a215ec49c8957197232dc3b580ab00de0c3c03c8941116e250c4798ae1128a1f9c6528cb315962a8462e8811039a23442dc881b0bce1604053c30b01fd026600588ff137618c43a88939006601bc052802d00f2240c06580c3013220f40fe8324813301e406180cb00161dac00188ff137618c4055875112762b84528809912710296019806f0de623fc3a7800300160dcc1f7406f801612cc03d89b100f2002c47f89bb000618c43a8894311e624ec528893912ae01bc29f81c3019233545da8a2d137a26b4001800b11fe26ec31887511272255c0558dbf0f1a250445b84b300f600cc65a838512a63282037c06f001623fc4dd80030c621d4449c8957135a01cc59889b70d923e1a037c033014a01e400588ff1376000c318875112722514259807b135a2a344d78073033626dc03280bf00de085c70c82ca80df26ec00588ff000618c43a8893b14a200cc03280bf0af60bb403c8a8d0156250445b89450fce24e44ab83a90ff2029c22786730f66056429588d10af231ba032c2ed00de0194086831b0752113c3d9856e80df0fb4037800e814f0ea43fc844f0f661dfa052c04d138500b64d7838d0dee1bec1a483770ef212d408d8e5f0e5a003c016844e80df397c6a3805f00dd01e64b4800b096601ec4d88027001623fc00189ad00e6029c00188ff001626ec31887511276294403c853f0156031449c8903006612043f280a504ca03342ea86c909860eda03cc00b096601ec4d88969004e002c259807b1362002c47f8003135a26ec31887511272255c03c876b196e32e45988aa506fe1c14363857d001623fc0018073014e3174052c8ff1376000c31887511286227c49d803307b60fe4327842280f325a401982ed03ce26bc3978af70096017c0528477001623fc4dd80030c621d4449c895706d219ac4a188f30ace26b444f893b15c2294403c857b1946234c3f580a707b610ac56580150079029e00588ff000601cc4dd86310ea212cc03d82e880f3079c00588ff000626b4039803300f21bcc05f80a7015e06041c987b3089e0eb44d740af9cbe26ba053c1e70066000c4d789b705da1cbc053838f15ee019408688db0216247c1d48433093d029e1f6800e8133329425c88e9061101e637988ff0e9e013400584b300f6000c01989e906e60c544bf406f83d605fa033c57d023d0136005875f0966000c4dd88ff1e4a0262010ca4f014204ec05a400391fe000c01089b48077096c57b40218016000c03d89b1004200cc0f7803b009a0b8c3df89bf00161d7c019872f06d21c14037810713650136026803b004207bc019874f0aa21cbc1768251137e01bc4d9805102d6141403380b701b226bc0078af700be1c02037c9bb0d0200cc61883831275019e1b4803300a2135c0b58505016e06ac06c800f00ce1f52026c04d00de3a8c4df406f809a002c01d89bb0c621d4c3408939127630fc4ab8a5115c214d42a389bb00761a04005802103de00cc3978555135e128c2b589b2809b00840f78033009a19944df404d809a26ec01d86810c62002c3a9893b15c230fc2a3853514a224e442e875f004207bc001807b006625a44d6803f0ad60d8c4d98c5f09ad01364dd803b0d0218c40058c3f0a8e14d44dd86810c62002c3a9893b15c224e44ab886710ba1d7c010800300f600cc4d6803f009a0d8a01dc02103de00cc01d4067801626ec1168443047901360bb8ce5168a2a9459880eb0b1900fe4dd8033001621bc43888390fb2175c6528d0b0d8e20d400f851e8043008400189b4805f0a4c29082c509350086010802f007e1d3c019804d137e1efc03382e30aa1019e01f802f004201344df854b0016019c2a18c5280cf152c4dd875512d226cc49d80c9191d01362a5800b137618c40434021815e00fc4e1804d13760084017896901922f5c49d8a51098a0f8c3188033007e01e405389450fce250445b89c30f6e2e8c20c81b3136e13ac03387b700660c4c0378cd901721732010c03f005e01e40538021015d029e4b480f71df6270a010c079005e25a44e1803f009a26ec31880c900162f5c49d8a5115c200fc29683130ce638841f187b7128a1f9c4a088b71272240c20c800300f600cc0d98021017221341b480a70c8e06a205cc1b11d0204bc15188d4814f03244dd800b17ae24ec528893912ae152429b803f06d219ac46988e3198a2a9480b88df135d01e60578079005e25a406489bb17ae24ec52884c507b626ca03cc52d015e00bc4b480c9007e26ec5eb893b14a22b844d98ecd00df19cc18989c2805f00fc03c806f005e029c054c251137d029e00589bb010f1a0436c402f9f2e00bc053406f807e00cc0374079807e00cc2a5806f83ea00ee01d89c2807f002c0018242804300cc00589bb0baa1b24519822480330e0436981548007000c00c8021007e01bc4ba89bb0d02002c3af80d7103e18c401989b10a12141c61f835f0c2e14b406d81e910ca)) (q (ReplayFast.packedGroup 6 0x11844df801b889214b400ccddf0efd00564dd86270016000c03980310a0226fa002c9c30e9e154400080030a8a002c4dd80050c4e30fc33d868d135a25a44dd86270016000c3a989391206250c479889f1276297457089450fce255c42e80010a8a01bc3af81c309e229b429982e1057620fc452888d000600040e189bb0baa0134019800b1a72324c198861b011a17d40fe812f018e0872002c9690002000c2a2800b03861d544a188f315022ada000c00b000a2374002800b0052005400f8001005a001400d800b002a007c4b48003039e0cf400c8c530a6215044dd86270eaa24ec57081bd0baa17c401b875f1272255c4a188f3007200fc28185b90d9e120c6e1403f80163a4c00140398016006c3af8003164a39fa01bc9bb0016000c3aa89450fce24e4481804d1c0a0cc43678889130214a4443840a805b005400f80010016007c4b4833d00061d5449c8957000a006c3af8f87136e111c5924019803e00541878507000a006c4dd8681137e006400f867b0ce6002c3af874f00060dc40198969039e0cf43aa89391286255c4798e3f0ee616dc278847718f6225c4d94015800a002c00a80298ee209ba00ac0291376007431385d50016001400d875f000601344da801f002a25a4058850701f613a46d28c3f11b2368c49d4015803a00a400f80050036002c704875518a624e44ab89ad06ea005436781548053002c002801b13761a3433d801d0ebe000c00f8509157226b449c894512860dd44ab8a5311e62f6c71f8c6d0ee6218a00fc0051361007600584a900050066002801b137619cc34089bf000a006c3a7800b00060dc401988590d8603ec00c401b801600444f440198a522ada002c033000a006c00c89c10f620fba00cc04d136a002c4dd80670006001401983970e3e3e5c3a88941116e250c479893912ae240c3b883b3009a006400e876b196e32e400f86c913021a5c09a82250d0619d469c8c6d114e073447e401f800a00cc00e801f0d4a1ae4339801b0016019c00183970e3e3e5c3a8893912ae32e400c8cb7151a250445b89450fce0ecc0898029000600cc005895318f214542274029810207346fa8bff0821007e0a28004803b0014019802d003723fc02689b50036001400c80330766007400589bb0c62000c3a88941116e00cc49c8957197232dc11286c9095100764d783ed088a019200dc48f000900663b88003006600a44df83970e3d001647f89c3000a00cc005875f00061d3c17683ef06e60ac43a889391286255c4798e850032373473f4019801626ec033800305621d4449d893912ae00cc08c8013135e007c00c8cb915c225143f38a890de60ecc02685310a822a843e78081039a1fcc429888917fe0b6c39781db1f82039c00d8059012a26cc1f282f710ad006e01b8127003a006c462401f93761754005875f0cf61b3c154834102a9004e1c682830e5d001647f8079138626b400580031376019c5f3894311e624ec52e893912ae240c42e833b0766013400285d5003e005462980570d1a0dfc5a28b0314aa004a00fc9bb0c4e1754570800b0ebe00cc33d86cf05523c0c0de86191662081410e8363107621c200ac0030a8214c44dd85d500162f9c49d8ae1128a1f9c49c8957067601cc3af804d0fb22294469888d1126029c00f885b060a0c1c3e9801507be00e405188c4802b26ec313800b00062f9c49d8ae1128a1f9c49c8903067601cc026840b06620c7c4628015025900161d98067007e002c00189bb17ce25143f3893912ae0cec3af8033013214b4298854101120014339867b1f0216b403580bf05d604a2035c9af137e218403d806b056a060200fc13f100a04a2002c9bb003e18d401f8003013214c4044854100162f9c49d8ae1128a1f9c49c8957067601cc3af804d00660d8c437887110da21cc44688390fb2175c00280a7066202942fb40a78006002c0e685ad04d900164dd804d00660f942fb821d000a0804414892e803f00fc00180990a6202242a08773003d029600a80a3803604ba00fc00b00062f9c4a1889f12762b8419d8939128a066c4ab807300660d8c437887110da007c44987d9081e2bf43fd8cd70da20552044c33b0016000c5f38939128a066c4ab886710ba1d7c026830316622d140448667078603ac681813f1041007e02689bb10de21c444687d90bae342c2f9801f07c902664dd8be7128623cc49d8a5d1272255c19d8add00ae0226005800317ce250c479893912ae217419d8b311dc22a94157888e807f002c00189bb17ce250445b894311e6227c49d8a5d15c20cec49c894503361f9c4ab885d00e61d7c02680330c621a04037824902c600fc1b1837f196e2a94699866b157616b4044832e80f7076c0f5872d15ee01fc13481790539019e4b4802712d2019c026807b1369019e4b480670016000c47f89ad00e6036c0f38f71136d019e026897111fe1d3c033407b872e00cc0f380db087e01ec5ad84d080f70e5c27f816e80f301344da406f801626ec3188e2680cf000c019800b01460c54379837280af002c3af8003006626ec6298add06c61a34438886d00ce1f62026c00309660134014800b096601ec4d8806f061e01e400588ff1376000c3188751128222dc4a188f31276294449c8957096601ec05580990a7e070c0648c89158233545da8a2d0e6a0f8c4de80b51b7e) (ReplayFast.packedGroup 6 0x15440cb80851359065e0cb89ac808f07bc2828051016e011c00780671aed02164e183b301f60214172816c810b1d7c00589b5083225a40428ab6832f068c0cb81ef13863e1c0d385510b3e0e441bb41a7936e03ec0f7875f0766106404289690a0a01440d340858eaa25143f38939118e217449d84a701e602140d48bed0b160e1420681d71122032c35884f4834f135c05b8596812304f41cc80908347068c47f41a580d600dc1e986730a7a2fc44a641279dca049a0c2ca7101e1049e09382fe827301440c289bf034a1a2429e8e23017e395409c82cf126e0d220d2c2ed02e21cbc216825e834712a4104410983ce0b3c1e383ab02120b441d24123898a048c316419d80ca003a0cbc00b13690636039844e82bb14f43af8119076624ec4a18a5d11e60ca40ce8689144a26fc419875f137a079c08c83b31d8e0bec1b48af702aa020436181d31fc10536050857d031a3342050c85d11a62a840508cd7060a08bc19140f7801603ec0b882ed029a03dc12b846f08960a6a066c00b02e20bb4066814c822731c40ef81090b3a05740d740af81f6041418880ae81ef05b400580fb05da053408283fe81eb26d468289c28123056414a81eb03b62bdc0484087810e033623782a0813326b445489ae801723fc742800b041101be1cb845c8017002c254806f1f0e104c04c856309f6033408a81c701f6044c04680f701ea0eec01c411381f611340078113047a019c1a182b904ad04b61cb813e823f07d418e81f7066d026606b8e850131037e01f80df09a1026604c820881fb084c0a7409991fe002c254806f013225a42a889ad00de045407d81a3137d01be096811f01fa01bc22740998ac606d40cb80990169068e20989b30c6e1d6449c89b7038a0dd40f989b0832f139413b41578aba1014007851102ae0b5c295418d865a16ca0c1c1590305002e06b800a800306e4000400380060f020bac00302e9061e23f8000805700ac000417f908e00020becc35000105e65fa800082ef22ec0004133826600020b9c7bd000105c655e800082df357c000416d844e00020b2c6b50001053e2498000829b21a4000409d813a00020a5c6b7000105260018694827f18a4000413d8d7a0002038c071000104ee2c78000825f228c000412d9b8a0002094c0030511049e73e800082433804000411f883e0002089c14f0001044671b8000821f1624000410d8006183a083c29f00010416621800082070bcc000410196ca000207fcd53000103f662d800081f7190400040f791ee000207acb69000103c6001818c81d72d1c00040e79096000204dc09b000103763e3800081ab17b400040d197e60002066c4d90001031e291800081872d8c00040b98f46000205ac3f7000102c679c8000815f33bc00040ab9d1e0002053c94700010296746800081472ce4000409999320002046cc8d000102260018cdc810f0534000407f8c12000203dcb6d000101e6377800080e71a6c000406f8d420002035c6070001019e111800080cb08a400040598c96000202bc6a9000101362ff8000807f0fec00040398c02000201bc603000100ce30580008063176c000402d8d4e000200ac3f100010046328800080173a144e1800b12d200444788209000226c43208469100d00461048011135a00541b08466802b23fc03989b706c2000427480db03ce0a5c09e891f075604141208cee802308244d6800111fe19045b68abd11020bb435e8b4704be090411e804b1eda01fc26d800f020204f448484e9098d002e4e1800b13620d4c47889af000219042348208801723fc0058011041200c44d68e6f005a14b400a89b30c6e0bac15940318a8a00b60008e6f0c8210c46294011801626b4008820880530d5c4d7801d859e078a008c33b07661d7c25581ef00221d541ab8939128a1f9c0008957119e005419d89b3135e19045b686371f0e104c4db80f3038a0da41c2818f017e060472f8159068e003c13a8b69121a113a00ac319000100460f788cf06761d5449c885d002200044db888102ee1af414a89ae8023004446784210b8a111443289ae8023000420f86bd1b89002e47f89bf000a0d844d68209137e12ac0d240058c760002001c5e3000323fc001800b00020d7c008400380f226c400180270009000e4d88005001626ec0018033135a005403982ed136e13a400e89c308c226fc0168031186226cc0288b950052088458c86f5045a31644828ae114d60a6433986b919b205940b6402989d200a2018c00b137e1b24002800300e626dc274874f006626ec49c89410a02255c45b8419166236e432d824f135e19cc00f84da805b002c2558002803b00144db8003001626ec0008545156e007404389be8053136c7b5800e803b1bcc00080030a8a002c3af84e900660bb44dd86d90ea219cc33d868d06b200744d78419003e136c06e401f84d6088414c401d9376175449c89030006002c4d98321184e34e45c340159376189c00e4005809a26d44d88003001625a400a8005151a11844df4005800600cc00289690002070c00589bb0eaa250c4798533128222dc49c8957002a118405d8f97137e26bc65c8cb71d0a1b2411286730cea1dfc62e852d09e10056001800512d200040e1800b138615141588e94800b1d3c2a8804d136a26c44b480030002002c3aa8941116e00144d6801d002a))) (q (q (ReplayFast.packedGroup 6 0x360201cc9bf000a0164003802d058500be081801d800e0074050402983e6001a00ec8ff12d200bc3318007005e00e400e8055000a18ac4da81751359007647f8969005e198c0028029000e00bc01c801d137e18ac2a88759128a1f9c00a89ad1aae05bc05f8b791a8a02da014c007005226da01cc213024d00be0178049007226dc4b4819f038626d429f88ae8073012403089c1000a0c3c01c83b3137e1b243158c07127225044ab88b7026a01ec4db858102f617845af8d2106660ab40ca83890ece117c727887480c3012427788fe809313543a5804880af04844df4049805e154402a88ff000a1b243158753127224ec528895710ba001c4b489b5135a03c45988011135e015c02480c7011a14b4052803707a6019c1dd84bd098a397c39a80cb0daa0d2202bc0110172001a02ac9bf00730484003401d802a001c02c801c805f00540038011003a26fc01488ff09de02ec00289b702f626ba014c16f1ab202c200ec02d0071001e014875d138601540034001802201440b580010159004e002854b0c561d7c3828697180e1b640cc893b0cee1a1c52880c910fa0582003c8ff005e004c003801d136a015c331855080af0014558893b14a225a443e807c803b26fc01780590052125c18e82b7019e0bec74081a100c20072017c8ff000a00bc009800700ae004c014800700220d844da874b00e9015e603893b14a225a44db887d136900be4df8029000e0d84017402981ae270c01480558106001a014c9c3000e00a447f8013136a011c4b485450386067c4db88af0cc5011e4da85510eaa25144b48047135900a601489c2808f1f9c0c240298e96001c26a801311fe25a44da80f11359004e0038361014d001e06b89c11386004c003802702da00a40b68357135e00140b68047137e07bc008805100aa04ac245404787ce125c3df83991819007e4e58004800f23fc00389c2803b369c099818c800f001400983b3000e007c4da801d061e198c3af8ea3137e18ac34481bf0d2e1c1460386d905aa0b340cc8877151214d42a38263154100760028013003e26d400384190aa226b402389bf0c562ac43448e551276250400e8a5d116e1d7c69986c9037e33cc3838385070e0b543294047819e01cc02b844f00920b9200fc8cf016e04ec2224007800a00440f783b3000e01ec02382ed02e226fc2a889ad1a661b243158ab106d20e141bf8387128226bc45b82250ce6026c00f8747001d004e47f8013015602bc4e18027000a14f40f3801100ca26fc3158c070d1224ec36c8e55021204e2057c16d002502ae08189b48147004422b406583ce001402c80511d8e0bec07c401380ca004c172406580ca01ee00882ed02e2095c734823f17fe09c4397406580260b944e08551002601ec4e18171002226bc3b2894d0ce600da009c9c1002601761c68663026209c457f8ec706e5004e009807b0aa201744e1806500ce00443aa893912ae003c72f875b000a3aec55a811b069a0d2437e8369059e0bd43af8c9c80bb270c3aa893b14a200440d240498e920124033819c809300140ac8749089a0044051805d001e0eac0248259048a1cec76c40a382b21134008823902360be472e873b0699004e009815f000a004417681710e0220ac12282591cba0124788800e80f726d403d89c11386028c09d8011002a25a422280b7072a15742278101137e2a3433140a38276111405b852d015619cc629866280f7001409d8011014e028c03d844502e602dc1b589950cda1434292407b814e23fc008807b014604ec057813b088a003c72a80b70182397c55a80e8816f005426840af89de11140b940a782e2043a002c0d70009002e0208176800b3a1447f82090016068c0028115014e23ba056c0b701c5029e0d1800501431edc0bb40938f6e09fa048c7b7029d021e0188086800b0014104408586be26c2041c36102d9001600289c306c203ec005835f136226d42a581a305da05c403a8083010a1542041cc530ce6033203ac9ad02da001c4b48083137d013e1f683f5042a0c02010c3990736113a003c7bf092e14740188728800b082400388f1001626d400287e11361001e00381a3004201d402740858216029a03ac9c31caa07bc07b82ed02e21cbc09e80eb05820db41cc815301a602ba027c02101f615444d68969135e1d541bf893903522ada010c1a3000e013c0104055871e0b9a027c251137e013c0f780fb0016270c4d986890c6e1b642968f8700aa034c06c800f00ce029a02ac18102a224dc1d58b730d3100862a881a3000e013c19f81ef01f6002c4da89ad138626cc4b487551272250446388b7010a26fc31b8689187e14b401084d518ae06a428785790f12172c23b8f0080431d544a088b70c6e1a242328c3f0a6a1d7c49d8a5d093a250c44f8a51128a21443f3893912ae07bc1d9802100aa024403a80ef031d02466df8463070a055202ac52d10ba02fc06584bb096e02f421f892f0416177c05680550406234c077811d051e224405080931efd00864ab8735060a02f426083dd0042349c04840bd92ae032c6e980210123238c3638246810b1d5449c895701f607541b48af70352096c4db404f81220332003c0070411011e18e82ed08d6013c27c40078346011c00589b501f626c4478800712d21f840b8803100a2125c05e82f11e1a0962023c1a3008e) (ReplayFast.packedGroup 6 0x15e449c89b509ca1d2c271855115060d2404c402b800a26dc00e8001136618bc04989c3005600be00286890ebe06fc38286970db20b3416a81990a2e1ffc43d402b8126270c3af81ef000a00a625f8704803b26fc08a89c300320d8412887bf03de0bec00e8aff135900760028115138600044d9862f0ea224e44ab89690f7e0d5c19d89af0076084200bc1790a35000e47f80170006198a00bc005000600a4109801d000226cc093802b05be26bc08c8481135a03f43158c311272250c4a08a89118e227c47988b704c61b2c01784f9010207c40ee89b711ca142c74b8dad081212cc00b8bdd007a04a43f48a2d036e1fd2017c0051286227c49d8a511272240c463800113661204109812703ba26dc74b8dad0812005c5ee802f025214fc06285dc805f00144a088b7128623cc44f84810c56100c51689010e1d00ae00289ad0c5615444b48759004a250a014c01d0006270c0148001136630c44a188f3090200ac344820e805700ac2a283590b7626bc0d8838a80570014176817103ce1cbc27c804b00be095453581468053001400e8001136630c44a189ad0c56000c2a88969004b16a403e401d937e0074001821301fd007600c81910032000c4e1815b137d00664df8031021a05c401b400391fe0064001801d000a1b24603893912ae04d43158941116e250c479893b14a200044d984811b721c340148969005600940c5402b800a1b246038941116e18ac00089b309021c344a188f3027e14b470e85bb0b0a06c4047800507661cbc4a98369054a1812014c0050ce600044d984810c561dc45468bf9024e1dfc29683930f6638742dd802b089e1614091865d07aa2a841668148803b015c00cc8ff000a000c0008019003a18ac60389391282255c45b8029005e27d4013802513a100be002862b0ebe1a247684029800a00740018c071272250445b894311e624ec52e8957000a1b2409a862b00020ecc4e189b30ebe33cc0aa88c30902234c3868b1710aa0a9c04782d8803b006400180050002270c4d9853d0c5e1d4436c8673003a0d5c1b089af1272255c086815c8033001401480190052270c017836106ae01744d7402f803a000a015c483199d00a60018551005200143aa893912ae1b2409a862b128623cc49d8a5d128a270c4d689690ebe33cc68d88c3033632d200ec4b3000226fc17d801c8053000c2a88755128623cc49d8a5d14a224e44ab8a89128a12cc00089c3137e26b44d9896901ea1d7c29e80470336253c339810d05f6007424e889d050e19fc14680950299007e110803680331bcc60383731286250447988b7000a00044e189b312d212046dc842f0d120fba001c0030032270200dc00502e2037403c803102f200fc02983451ee9006600280011366286c73f400380060064002800111fe26d44d689b309de18bc037801b0d92120400f802911da249470d8db90e1a1b2c345867905aa31b455081b71b3100a600288ff0c5e255c7438025800a1b2409a84811b721c34365868b0cf20b540128d88803f13a4061806f02ca04fc02d82ed02e204bc03f806d099207e200dc005000202244df810d0f6a0bec24684a102f900662a880030032001400088ff135a26cc4b4862f0eb2250445b801b00ad0066001805711fe00140018551000218ac3ac8941116e00144da89b3072e0062006c3ad001a003a001c003136900760b889bf021a021a003c005006205c414c8a6b04ad000e0028001076623fc4e189ad13661d7c31787511272251449d89431282255c3f38a5d113e22dc00386f30d9212043828249003e058c6dc83730e1a0e1c1c289af0cee1a24164895301162c3c0c989690aa2000a003c00511fe00044d9862f0ea2250c479889f1272255c3af84ef137e043417d8007020a00742a286d906c219cc0b8814b054201e4025806c803b0014274811911fe00044d9862f0766036c0f3845d080a133c0a1891f0a5a0e5422783d3006a0a8c4de865d085631ec0924007800a26fc17d810d11fe00044d9862f0ea2250c4798969000e10bc1b08477006205c4391829902f201da003c005000226fc086800706ae26bc17d801d088a019c11c802b00d6044413881370306056408d8349012e03e200ec00511fe00044df810d000e0d5c4d782fb136618bc00e852d072a157436c84a1089e19cc0bc81010e46019c1dd86fd1cbe0d3200ec00505f6000406f801d03d6014c7648a6b04b9007600282fb1d8e10fc07c809715ed001e00282fb000200c406e8171054200fc14c805f14d6014c12c400181ae00740138005003a00bc0fa85050052001c0008092805f23fc00e8027003a00bc00280070092084c16f8051002200e40b4862b01fa26d44d689af0a7e301c49c893b12862504544885d14a223cc45b8263008a01340ee80a51e5a26da022c30303120df46878045014501360028673011a145468b82c9059a03e462e8bd5079d0126002804902da00e460389391282255c45b800500a20044364862b000e13bc4d684f3166226bc16f804d150a1ddc0b3844d0a4e1d6c01b404d800a001c0288011018e1dfc5e58113166e0eac23b8e39009a045a024c00503ce001c0b680390d9218ac20c801100a22cf424582c90156301c49c893b1282240c4ab8a51116e04d4384870d0ce619e434584770efe234c08b852d11220f4c5d084bd0816)) (q (ReplayFast.packedGroup 5 0x1c4085800e800f001c4df400b936a001600680030016036c00b835b000a158c09f400d8006002c06d8e2f002d002e0058003000a158c27d84cc8017005c00180051386004c1a9835f135e233c0f483f4800b23fc002801706b6000c0058005002e0724284800d020626cc00a8bc0801b001400e800b01ce26fa002c0050006036c00b8509001a18ac008800b072e02dc5e588f48017002c4e14011801604b44e1400d801626fc4e18003002e01bc1cb83af003d002e00180110ee2004c00b80050006002c379810306a60d7c4d7800d1cce166c1b281e505de017c1ca849f17ed003600184e9187a030c2028395001a113a008c0db00020212005c01706ba0062001c0170a12005c2a9801700220d7400d80030016270a00dc011002e0d6c00d89c3002e00440018397003e26fc4b482d3039e14644a28a53069e0efc4d783690ba2031a00fc22b0ef9006e00b835d0023000c008801f1386010404f40118036007c4e181650032008c4d981710021008e00b81c90a32250c47988fd002b14b409f4011802a004200fc01706be006a008c0110065006e00b88ff025a270c00d8d41119e000c0f6401b92d2005c00d8003014e26cc00f89ad0086350200fc0051562250c31580030049006e4df80d70062000c086817101ba0354068801f007e02d422281568007006c001801d86b6005a001c01b12d2005c2fd8003030e38ba00dc0010932000400288dd000626fc31586c9003625a42598017067a1d644a088b70929006e0008499000a000409689c30ebe237400189bf0036233c38280170c2e02cc4d6817f088a018a00dc005000225a409689c30ebe237400189bf0d922a3429489b7002e185c80c40138b82005a001c00100061262003c6f3021a0bc400340038006270c00b802d028a0d6c0094017800226c2009c6f3021a0374178807901aa00fc6f1801a800700043b888f10139000606b88ff0006004c08f80050006004c18e8001136625a431786630aa226b45c6893903ba26dc20480f31002092c73683690761004e00180130142270a009c00300260074054801703ea00143af814101c9005e0fa8091002e00144e184bf0ebe1c1200bc9bf000a147401887bf002d00760028023003a004a011c013137e000c75185510eaa24e40028001136625a44d6862f081220041258789004500763158751127200143648001136625a473b80f3103a26b200bc1f5021a05c40138721002e0f3a009c003136e00740098005000226cc3178003014200bc4e14013800a000c01589b7003a02444e1875f002607d40144013800a000c04889c30ebe000420a89690e0a1a5c603801306d2) (q (ReplayFast.packedGroup 2 0x160028008800703840054001800a000400189c3002e00244788e2f02e234040f489af009e0fb40108107075a03b2003c0050002001c00689be800f005c2e08005002e002400380010006201c7188e5f075a07a406980210301001e0028001137e001c006c2910229001e00088f1137e001c001810d05e2) (ReplayFast.packedGroup 1 0x8ff002e00241ad8017000e00140018001008209fa004c001002e0014003800300d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h122 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4138,(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1761 u97 97),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z334,Z3617,Z334,Z334⟩,Z1076,Z2028,Z2764⟩,⟨⟨Z520,Z3782,Z520,Z520⟩,Z1232,Z2265,Z2871⟩,⟨⟨(R Z701 u94 94),Z3959,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1568,Z2388,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z4166,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1831,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z368 71),Z3661,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R Z2059 u103 103),Z2784⟩,⟨⟨Z552,Z3824,Z552,Z552⟩,Z1358,(R u37 Z2294 37),Z2907⟩,⟨⟨(R u71 Z739 71),Z4009,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1591,(R Z2430 u103 103),Z3295⟩⟩,⟨⟨⟨Z178,Z3498,Z178,Z178⟩,(R u84 Z950 84),Z1870,(R u84 Z2677 84)⟩,⟨⟨Z441,Z3710,Z441,Z441⟩,(R u71 Z1172 71),(R (R Z2141 u44 44) u58 58),Z2804⟩,⟨⟨(R Z597 u92 92),Z3862,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1449 30),Z2343,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z770,(R (R Z4031 u26 26) u90 90),Z770,Z770⟩,Z1641,Z2469,Z3311⟩⟩,⟨⟨⟨Z288,Z3577,Z288,Z288⟩,Z1023,Z1931,(R u37 Z2708 37)⟩,⟨⟨(R Z489 u90 90),Z3750,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u84 Z1209 84),(R (R Z2195 u44 44) u59 59),Z2837⟩,⟨⟨(R Z647 u69 69),Z3885,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1520 30),Z2366,(R u57 Z3110 57)⟩,⟨⟨Z791,Z4063,Z791,Z791⟩,Z1729,(R Z2511 u33 33),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z4144,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1093 30),(R Z2033 u39 39),Z2768⟩,⟨⟨Z526,Z3789,Z526,Z526⟩,(R u57 Z1253 57),Z2269,(R Z2881 u64 64)⟩,⟨⟨Z705,Z3964,Z705,Z705⟩,Z1574,Z2398,Z3231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z906 84),(R Z1843 u44 44),Z2650⟩,⟨⟨(R u1 Z389 1),Z3668,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u57 Z2070 57),Z2791⟩,⟨⟨(R Z569 u44 44),Z3828,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1366 u59 59),(R u101 Z2317 101),Z2911⟩,⟨⟨(R u71 Z746 71),Z4015,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1597,Z2435,Z3299⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3506,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z999 84),(R u101 Z1891 101),Z2684⟩,⟨⟨Z453,Z3718,Z453,Z453⟩,Z1182,Z2161,Z2811⟩,⟨⟨(R Z621 u5 5),Z3868,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2347,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z774,Z4042,Z774,Z774⟩,(R (R Z1654 u92 92) u94 94),Z2482,Z3315⟩⟩,⟨⟨⟨Z292,Z3591,Z292,Z292⟩,Z1051,(R u101 Z1935 101),Z2722⟩,⟨⟨Z494,Z3756,Z494,Z494⟩,(R u84 Z1215 84),Z2253,(R Z2853 u103 103)⟩,⟨⟨Z653,(R (R Z3942 u26 26) u90 90),Z653,Z653⟩,Z1553,Z2370,(R u57 Z3117 57)⟩,⟨⟨Z797,Z4077,Z797,Z797⟩,(R Z1737 u33 33),Z2548,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨(R u65 Z843 65),Z4154,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1799,Z2600⟩,⟨⟨(R u7 Z343 7),Z3644,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,Z2051,Z2772⟩,⟨⟨(R Z540 u67 67),Z3803,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1342,Z2274,Z2888⟩,⟨⟨(R u7 Z716 7),Z3976,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,(R Z2408 u39 39),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1859,Z2658⟩,⟨⟨(R u1 Z401 1),Z3690,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1149 7),(R Z2086 u33 33),Z2795⟩,⟨⟨Z573,Z3835,Z573,Z573⟩,(R u123 Z1386 123),Z2332,(R u57 Z2926 57)⟩,⟨⟨Z758,(R (R Z4019 u26 26) u90 90),Z758,Z758⟩,Z1605,Z2450,Z3303⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3534,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1008 84),Z1905,(R u84 Z2689 84)⟩,⟨⟨(R Z465 u26 26),Z3724,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1196,(R (R Z2168 u105 105) u122 122),Z2821⟩,⟨⟨Z628,Z3876,Z628,Z628⟩,(R u30 Z1503 30),Z2353,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,(R (R Z1658 u92 92) u94 94),Z2486,Z3319⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3602,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,(R u101 Z1939 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,(R u84 Z1221 84),Z2257,(R Z2858 u103 103)⟩,⟨⟨(R u30 Z668 30),Z3951,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1558,Z2374,Z3158⟩,⟨⟨Z801,Z4110,Z801,Z801⟩,Z1752,(R Z2562 u58 58),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,Z4158,Z871,Z871⟩,Z1818,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z362 71),Z3652,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),Z2055,Z2778⟩,⟨⟨Z546,Z3816,Z546,Z546⟩,Z1349,(R u37 Z2281 37),Z2901⟩,⟨⟨(R u7 Z725 7),(R (R Z3999 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2418,Z3291⟩⟩,⟨⟨⟨Z156,Z3491,Z156,Z156⟩,(R u84 Z944 84),Z1866,(R Z2670 u20 20)⟩,⟨⟨(R u65 Z418 65),Z3703,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2126,Z2799⟩,⟨⟨(R Z593 u92 92),Z3858,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1401,Z2339,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z764,(R (R Z4027 u26 26) u90 90),Z764,Z764⟩,(R u30 Z1609 30),(R (R Z2460 u44 44) u64 64),Z3307⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3551,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z1019 84),(R u37 Z1910 37),(R u84 Z2693 84)⟩,⟨⟨Z477,Z3742,Z477,Z477⟩,(R Z1203 u20 20),Z2188,(R Z2832 u39 39)⟩,⟨⟨Z635,Z3881,Z635,Z635⟩,(R u30 Z1510 30),Z2359,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z785,Z4057,Z785,Z785⟩,Z1725,(R u57 Z2497 57),Z3324⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3613,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),Z2022,Z2757⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,(R u84 Z1225 84),Z2261,Z2863⟩,⟨⟨Z680,Z3955,Z680,Z680⟩,Z1563,Z2382,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z809,Z4132,Z809,Z809⟩,Z1756,(R Z2567 u58 58),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z821 1),Z4139,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1762 u97 97),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z335 7),Z3618,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u30 Z1081 30),Z2029,Z2765⟩,⟨⟨Z522,Z3784,Z522,Z522⟩,(R u57 Z1248 57),Z2266,Z2875⟩,⟨⟨(R Z702 u94 94),Z3961,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1569,Z2389,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z4167,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1839 u44 44),Z2647⟩,⟨⟨(R u71 Z370 71),Z3663,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,(R Z2060 u103 103),Z2786⟩,⟨⟨Z557,Z3825,Z557,Z557⟩,(R Z1363 u59 59),Z2299,Z2908⟩,⟨⟨(R u71 Z740 71),Z4011,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1592,(R Z2432 u103 103),Z3296⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3500,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z952 84),(R u37 Z1875 37),Z2679⟩,⟨⟨Z444,Z3712,Z444,Z444⟩,(R u71 Z1174 71),(R Z2142 u58 58),Z2806⟩,⟨⟨(R Z598 u92 92),Z3863,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1473,Z2344,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z771,(R (R Z4032 u26 26) u90 90),Z771,Z771⟩,Z1642,Z2475,Z3312⟩⟩,⟨⟨⟨Z289,Z3578,Z289,Z289⟩,Z1032,(R u101 Z1932 101),(R u37 Z2712 37)⟩,⟨⟨(R Z491 u90 90),Z3752,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1210,(R Z2218 u105 105),Z2839⟩,⟨⟨(R Z649 u69 69),Z3886,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u30 (R Z1521 u26 26) 30),Z2367,(R u57 Z3111 57)⟩,⟨⟨Z794,Z4064,Z794,Z794⟩,Z1732,Z2541,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z830 1),Z4145,(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3633,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1094 30),(R Z2034 u39 39),Z2769⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,(R u57 Z1254 57),Z2270,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z710 7),Z3968,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1577,Z2401,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R Z1844 u44 44),Z2652⟩,⟨⟨(R u1 Z392 1),Z3670,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1143 7),(R u57 Z2074 57),Z2792⟩,⟨⟨(R Z570 u44 44),Z3829,(R Z570 u44 44),(R Z570 u44 44)⟩,(R Z1367 u59 59),(R (R Z2325 u105 105) u125 125),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z748 71),Z4016,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1598,Z2437,Z3300⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3522,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1000 84),(R u101 Z1892 101),Z2685⟩,⟨⟨Z455,Z3719,Z455,Z455⟩,Z1184,(R (R Z2164 u105 105) u122 122),Z2813⟩,⟨⟨(R Z623 u5 5),Z3873,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1497 u94 94) u125 125),Z2348,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,(R (R Z1655 u92 92) u94 94),Z2483,Z3316⟩⟩,⟨⟨⟨Z293,Z3595,Z293,Z293⟩,Z1054,(R u101 Z1936 101),(R u101 Z2729 101)⟩,⟨⟨Z496,Z3757,Z496,Z496⟩,Z1217,Z2254,(R Z2855 u103 103)⟩,⟨⟨(R u30 Z655 30),Z3943,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1554,Z2371,(R u57 Z3118 57)⟩,⟨⟨Z798,Z4105,Z798,Z798⟩,Z1749,Z2551,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3425,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4155,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2606⟩,⟨⟨(R u7 Z344 7),Z3645,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,Z2052,Z2773⟩,⟨⟨(R Z541 u67 67),Z3805,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1344,Z2275,Z2890⟩,⟨⟨(R u7 Z720 7),Z3977,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1583,Z2409,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z87,Z3475,Z87,Z87⟩,Z935,Z1861,Z2659⟩,⟨⟨(R u1 Z402 1),Z3691,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1158 71),Z2117,Z2796⟩,⟨⟨Z577,Z3840,Z577,Z577⟩,(R u123 Z1387 123),Z2333,(R u57 Z2927 57)⟩,⟨⟨Z759,(R (R Z4022 u26 26) u90 90),Z759,Z759⟩,Z1606,(R (R Z2456 u44 44) u64 64),Z3304⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3545,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z1009 84),(R u37 Z1906 37),Z2690⟩,⟨⟨Z467,Z3733,Z467,Z467⟩,Z1197,(R Z2169 u122 122),Z2824⟩,⟨⟨Z629,Z3877,Z629,Z629⟩,(R u30 Z1504 30),Z2354,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z779,Z4049,Z779,Z779⟩,Z1712,Z2487,Z3321⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3604,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1064,(R u101 Z1940 101),Z2753⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,Z1222,Z2258,Z2859⟩,⟨⟨(R u30 Z671 30),Z3952,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1559,Z2375,(R u30 Z3178 30)⟩,⟨⟨Z802,Z4111,Z802,Z802⟩,Z1753,(R Z2563 u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4159,Z883,Z883⟩,Z1819,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z363 71),Z3653,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1125,Z2056,Z2780⟩,⟨⟨Z547,Z3820,Z547,Z547⟩,Z1352,(R u37 Z2284 37),Z2902⟩,⟨⟨Z728,Z4001,Z728,Z728⟩,Z1588,Z2420,Z3292⟩⟩,⟨⟨⟨Z159,Z3493,Z159,Z159⟩,(R u84 Z945 84),Z1867,Z2674⟩,⟨⟨(R u65 Z424 65),Z3706,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2135,Z2800⟩,⟨⟨Z594,Z3859,Z594,Z594⟩,Z1404,Z2340,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z765,(R (R Z4028 u26 26) u90 90),Z765,Z765⟩,(R u30 Z1617 30),(R (R Z2461 u44 44) u64 64),Z3308⟩⟩,⟨⟨⟨Z284,Z3560,Z284,Z284⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1911 37),Z2694⟩,⟨⟨Z479,Z3743,Z479,Z479⟩,(R Z1204 u20 20),(R (R Z2191 u44 44) u59 59),Z2833⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,(R u30 Z1514 30),Z2361,Z3095⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,Z1726,(R u57 Z2499 57),Z3325⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3614,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),Z2023,Z2758⟩,⟨⟨(R Z514 u3 3),Z3775,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1226 84),Z2262,Z2865⟩,⟨⟨Z682,Z3956,Z682,Z682⟩,Z1564,Z2383,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z811,Z4135,Z811,Z811⟩,Z1758,Z2579,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3401,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4141,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1763 u97 97),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z336 7),Z3619,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u30 Z1087 30),Z2030,Z2766⟩,⟨⟨Z523,Z3786,Z523,Z523⟩,(R u57 Z1250 57),Z2267,Z2878⟩,⟨⟨(R Z703 u94 94),(R (R Z3962 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1571,Z2392,Z3225⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),(R Z1840 u44 44),Z2648⟩,⟨⟨Z386,Z3665,Z386,Z386⟩,(R u7 Z1135 7),(R Z2061 u103 103),Z2788⟩,⟨⟨Z558,Z3826,Z558,Z558⟩,(R Z1364 u59 59),(R u101 Z2304 101),Z2909⟩,⟨⟨(R u71 Z742 71),Z4012,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1594,(R Z2433 u103 103),Z3297⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3501,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z969 u67 67),(R u37 Z1885 37),(R u84 Z2680 84)⟩,⟨⟨Z447,Z3713,Z447,Z447⟩,(R u71 Z1175 71),(R (R Z2143 u44 44) u58 58),Z2807⟩,⟨⟨Z599,Z3864,Z599,Z599⟩,Z1487,Z2345,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z772,(R (R Z4033 u26 26) u90 90),Z772,Z772⟩,Z1652,Z2479,Z3313⟩⟩,⟨⟨⟨Z290,Z3579,Z290,Z290⟩,(R Z1044 u5 5),(R u101 Z1933 101),(R u37 Z2714 37)⟩,⟨⟨(R Z492 u90 90),Z3753,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1212,Z2250,Z2841⟩,⟨⟨(R Z651 u69 69),Z3939,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 (R Z1523 u26 26) 30),Z2368,(R u57 Z3112 57)⟩,⟨⟨Z795,Z4075,Z795,Z795⟩,(R Z1734 u33 33),Z2544,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4146,Z833,Z833⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨(R u7 Z341 7),Z3635,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1096 30),(R Z2035 u39 39),Z2770⟩,⟨⟨Z531,Z3795,Z531,Z531⟩,(R Z1256 u26 26),Z2272,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z713 7),Z3972,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,(R Z2404 u39 39),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z1851,Z2653⟩,⟨⟨(R u1 Z395 1),Z3675,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1146 7),(R u57 Z2076 57),Z2793⟩,⟨⟨(R Z571 u44 44),Z3830,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1384,Z2329,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z4017 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1603,Z2439,Z3301⟩⟩,⟨⟨⟨Z185,Z3524,Z185,Z185⟩,(R u84 Z1002 84),(R u101 Z1901 101),(R u84 Z2686 84)⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,Z1186,(R (R Z2166 u105 105) u122 122),Z2815⟩,⟨⟨(R Z625 u5 5),Z3874,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2349,(R u123 Z3050 123)⟩,⟨⟨Z776,Z4044,Z776,Z776⟩,(R Z1656 u94 94),Z2484,Z3317⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3599,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,(R u101 Z1937 101),(R u101 Z2736 101)⟩,⟨⟨Z497,Z3758,Z497,Z497⟩,(R u84 Z1219 84),Z2255,(R Z2856 u103 103)⟩,⟨⟨(R u30 Z662 30),Z3944,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1556,Z2372,(R u57 Z3123 57)⟩,⟨⟨Z799,Z4106,Z799,Z799⟩,Z1750,Z2557,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z4156,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨Z360,Z3649,Z360,Z360⟩,Z1112,Z2053,Z2774⟩,⟨⟨(R Z544 u67 67),Z3810,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1346,Z2276,Z2894⟩,⟨⟨(R u7 Z722 7),Z3978,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,Z2411,Z3246⟩⟩,⟨⟨⟨Z141,Z3477,Z141,Z141⟩,(R (R Z938 u3 3) u20 20),Z1862,Z2661⟩,⟨⟨Z410,Z3696,Z410,Z410⟩,(R u71 Z1161 71),Z2122,Z2797⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,(R (R Z1388 u89 89) u92 92),Z2335,(R u57 Z2928 57)⟩,⟨⟨Z761,(R (R Z4025 u26 26) u90 90),Z761,Z761⟩,(R u30 Z1607 30),(R Z2457 u44 44),Z3305⟩⟩,⟨⟨⟨Z247,Z3546,Z247,Z247⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1907 37),(R u84 Z2691 84)⟩,⟨⟨Z470,Z3735,Z470,Z470⟩,Z1198,Z2170,(R Z2829 u39 39)⟩,⟨⟨Z631,Z3878,Z631,Z631⟩,(R u30 Z1508 30),Z2356,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z780,Z4050,Z780,Z780⟩,Z1723,(R u57 Z2490 57),Z3322⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3608,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1067,Z1957,Z2754⟩,⟨⟨Z505,Z3763,Z505,Z505⟩,Z1223,Z2259,Z2860⟩,⟨⟨Z674,Z3953,Z674,Z674⟩,Z1560,Z2376,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z803,Z4112,Z803,Z803⟩,Z1754,(R Z2565 u58 58),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4162,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1822,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z364 71),Z3656,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),Z2057,Z2781⟩,⟨⟨Z548,Z3821,Z548,Z548⟩,Z1353,(R u37 Z2287 37),Z2903⟩,⟨⟨(R u71 Z733 71),Z4002,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1589,Z2421,Z3293⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3495,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z947 84),Z1868,Z2675⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3707,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1169 71),(R (R Z2138 u44 44) u58 58),Z2802⟩,⟨⟨(R Z595 u92 92),Z3860,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1413,Z2341,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z768,(R (R Z4029 u26 26) u90 90),Z768,Z768⟩,(R u30 Z1620 30),Z2465,Z3309⟩⟩,⟨⟨⟨Z285,Z3572,Z285,Z285⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1913 37),Z2700⟩,⟨⟨Z481,Z3745,Z481,Z481⟩,(R Z1205 u20 20),(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨Z641,Z3883,Z641,Z641⟩,(R u30 Z1515 30),Z2362,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z788,Z4059,Z788,Z788⟩,Z1727,(R u57 Z2503 57),Z3327⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3615,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1074 u69 69),Z2025,Z2760⟩,⟨⟨(R Z515 u3 3),Z3776,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u84 Z1227 84),Z2263,Z2866⟩,⟨⟨Z687,Z3957,Z687,Z687⟩,Z1565,Z2385,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z814 1),Z4136,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1759 u97 97),Z2580,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3412,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u1 Z825 1),Z4143,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1765,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u30 Z1091 30),Z2031,Z2767⟩,⟨⟨Z525,Z3787,Z525,Z525⟩,(R u57 Z1251 57),Z2268,(R Z2880 u64 64)⟩,⟨⟨(R Z704 u94 94),Z3963,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1572,Z2394,Z3226⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),(R Z1842 u44 44),Z2649⟩,⟨⟨Z387,Z3666,Z387,Z387⟩,(R u7 Z1137 7),(R u57 Z2067 57),Z2790⟩,⟨⟨(R Z568 u44 44),Z3827,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1365 u59 59),(R u101 Z2311 101),Z2910⟩,⟨⟨(R u71 Z745 71),Z4013,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1595,(R Z2434 u103 103),Z3298⟩⟩,⟨⟨⟨Z182,Z3505,Z182,Z182⟩,(R u84 Z997 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u84 Z2683 84)⟩,⟨⟨Z451,Z3716,Z451,Z451⟩,Z1177,Z2154,Z2808⟩,⟨⟨(R Z620 u5 5),Z3866,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2346,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z773,Z4041,Z773,Z773⟩,(R (R Z1653 u92 92) u94 94),Z2481,Z3314⟩⟩,⟨⟨⟨Z291,Z3589,Z291,Z291⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨⟨Z493,Z3754,Z493,Z493⟩,(R u84 Z1213 84),Z2251,Z2843⟩,⟨⟨Z652,Z3941,Z652,Z652⟩,(R u30 (R Z1525 u26 26) 30),Z2369,(R u57 Z3116 57)⟩,⟨⟨Z796,Z4076,Z796,Z796⟩,(R Z1735 u33 33),Z2547,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3420,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z840 65),Z4153,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2597⟩,⟨⟨(R u7 Z342 7),Z3642,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1099,Z2050,Z2771⟩,⟨⟨Z535,Z3801,Z535,Z535⟩,Z1341,Z2273,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z714 7),Z3974,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,(R Z2406 u39 39),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,Z1856,Z2655⟩,⟨⟨(R u1 Z396 1),Z3689,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1148 7),(R u57 Z2080 57),Z2794⟩,⟨⟨(R Z572 u44 44),Z3833,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u123 Z1385 123),Z2330,(R u57 Z2925 57)⟩,⟨⟨Z754,(R (R Z4018 u26 26) u90 90),Z754,Z754⟩,Z1604,Z2444,Z3302⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3525,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1003 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u84 Z2688 84)⟩,⟨⟨(R Z461 u26 26),Z3722,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1191,(R (R Z2167 u105 105) u122 122),Z2817⟩,⟨⟨Z626,Z3875,Z626,Z626⟩,(R u30 Z1502 30),Z2351,Z3052⟩,⟨⟨Z777,Z4045,Z777,Z777⟩,(R Z1657 u92 92),Z2485,Z3318⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3601,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,(R u101 Z1938 101),(R u101 Z2742 101)⟩,⟨⟨Z499,Z3759,Z499,Z499⟩,(R u84 Z1220 84),Z2256,(R Z2857 u103 103)⟩,⟨⟨(R u30 Z664 30),Z3945,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1557,Z2373,(R u57 Z3124 57)⟩,⟨⟨Z800,Z4108,Z800,Z800⟩,Z1751,Z2560,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4157,Z864,Z864⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z361 71),Z3651,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1123 u94 94),Z2054,Z2777⟩,⟨⟨(R Z545 u67 67),Z3811,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1347,(R u37 Z2278 37),Z2899⟩,⟨⟨(R u7 Z723 7),Z3979,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2415,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z152,Z3488,Z152,Z152⟩,(R (R Z940 u3 3) u20 20),Z1865,Z2664⟩,⟨⟨(R u65 Z415 65),Z3701,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2124,Z2798⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1400,Z2336,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z762,(R (R Z4026 u26 26) u90 90),Z762,Z762⟩,(R u30 Z1608 30),(R (R Z2458 u44 44) u64 64),Z3306⟩⟩,⟨⟨⟨Z267,Z3550,Z267,Z267⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1908 37),(R u84 Z2692 84)⟩,⟨⟨Z473,Z3737,Z473,Z473⟩,Z1202,Z2185,(R Z2830 u39 39)⟩,⟨⟨Z632,Z3880,Z632,Z632⟩,(R u30 Z1509 30),Z2358,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z782,Z4056,Z782,Z782⟩,Z1724,(R u57 Z2493 57),Z3323⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3610,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1070 u69 69),Z2011,Z2755⟩,⟨⟨Z509,Z3764,Z509,Z509⟩,Z1224,Z2260,Z2862⟩,⟨⟨Z679,Z3954,Z679,Z679⟩,Z1562,Z2377,Z3198⟩,⟨⟨Z804,Z4113,Z804,Z804⟩,Z1755,(R Z2566 u58 58),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4163,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1824,Z2639⟩,⟨⟨(R u71 Z367 71),Z3658,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1127 u94 94),(R Z2058 u103 103),Z2783⟩,⟨⟨Z549,Z3823,Z549,Z549⟩,Z1355,(R u37 Z2290 37),Z2906⟩,⟨⟨(R u71 Z736 71),Z4005,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1590,Z2427,Z3294⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3496,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z948 84),Z1869,Z2676⟩,⟨⟨Z440,Z3708,Z440,Z440⟩,(R u71 Z1171 71),(R (R Z2140 u44 44) u58 58),Z2803⟩,⟨⟨(R Z596 u92 92),Z3861,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1447,Z2342,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z769,(R (R Z4030 u26 26) u90 90),Z769,Z769⟩,(R Z1631 u64 64),Z2467,Z3310⟩⟩,⟨⟨⟨Z287,Z3575,Z287,Z287⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨Z484,Z3746,Z484,Z484⟩,(R Z1207 u20 20),(R (R Z2194 u44 44) u59 59),Z2836⟩,⟨⟨Z644,Z3884,Z644,Z644⟩,(R u30 Z1516 30),Z2365,(R u57 Z3106 57)⟩,⟨⟨Z790,Z4061,Z790,Z790⟩,Z1728,(R u57 Z2506 57),Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3616,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1075 u69 69),Z2026,Z2762⟩,⟨⟨(R Z519 u3 3),Z3780,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1228,Z2264,Z2869⟩,⟨⟨(R Z699 u94 94),Z3958,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1566,Z2386,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z817 1),Z4137,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1760 u97 97),Z2586,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
