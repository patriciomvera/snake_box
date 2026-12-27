import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 117660629778496) (lf 548899) (lf 548899)) (lf 11745452199) (lf 52232641470487) (lf 3211535)) (node (node (lf 5436088337) (lf 15435874404) (lf 5436088337) (lf 5436088337)) (lf 106115288719529) (lf 140202833862815) (lf 3375433)) (node (lf 14966595743) (lf 175926223028272) (lf 130857723322538) (lf 3424633)) (node (lf 127005875364007) (lf 1925325) (lf 1007667) (lf 15033630816))) (node (node (node (lf 882795696314450053) (lf 819267) (lf 882795696314450053) (lf 882795696314450053)) (lf 62126769446957) (lf 66526963769417) (lf 3211559)) (node (lf 87421443301523) (lf 855787295844155546) (lf 123710025212065) (lf 3277139)) (node (lf 123708011454623) (lf 565315) (lf 68726792233005) (lf 3408255)) (node (lf 97318121808009) (lf 14832771277) (lf 8523833435) (lf 126455112319016))) (node (node (node (lf 110510650499205) (lf 126457259802696) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833321) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 972878684850667656) (lf 34638576148527) (lf 1603336999258325028) (lf 3514795)) (node (lf 93469629776035) (lf 98530627489893313900199942) (lf 110621361578709332567638062) (lf 1105987)) (node (lf 129205167038635) (lf 53331750395977) (lf 14093884496544365527102) (lf 102266795671606))) (node (node (node (lf 647185) (lf 1695868) (lf 647185) (lf 647185)) (lf 1499191) (lf 53332690034775) (lf 3277119)) (node (lf 221197) (lf 140200686117047) (lf 130857387475110) (lf 3285391)) (node (lf 1368103) (lf 12101460473106039078920) (lf 62129722499121) (lf 983047)) (node (lf 130304812884109) (lf 132506252353737) (lf 3326211) (lf 12482797626)))) (node (node (node (node (lf 1335429) (lf 12885884992) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 12617969311018801217558) (lf 3326223)) (node (node (lf 11879456905) (lf 17046683748) (lf 11879456905) (lf 11879456905)) (lf 105565532897448) (lf 9371950412022486253726) (lf 3162443)) (node (lf 12819095703) (lf 175926222913568) (lf 68726792478821) (lf 3539321)) (node (lf 8486322024707295297670) (lf 1925315) (lf 1666398938913718322) (lf 1245304))) (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 14564384921) (lf 3375401)) (node (lf 118208171548823) (lf 12685099180) (lf 1013431976714764448) (lf 3490135)) (node (lf 123708011454609) (lf 1614019) (lf 131957302050988) (lf 1245319)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 1711436586065690716) (lf 102266124582956))) (node (node (node (lf 110511187435657) (lf 14362001487) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 1810525) (lf 3506485)) (node (lf 3959676955) (lf 69823216705567) (lf 61029808365639) (lf 3457381)) (node (lf 55528088969251) (lf 7896134315035445444742) (lf 132507192090799) (lf 1695751)) (node (lf 1053944579064430763) (lf 62128917192777) (lf 17114579134) (lf 109963377180726))) (node (node (node (lf 1187975) (lf 14362116182) (lf 1187975) (lf 1187975)) (lf 1396149973036711974) (lf 53332690001951) (lf 3440961)) (node (lf 2214846491) (lf 105015911309471) (lf 132506789159081) (lf 3408241)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 1657386792527724592) (lf 17046683655)) (node (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 3482023) (lf 13893058618)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (lf 35737416622125) (lf 122060287959238) (lf 3326231)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 11584834533905444192282) (lf 53332690018337) (lf 3293515)) (node (lf 6509830175) (lf 106115557171361) (lf 62129722662989) (lf 3391869)) (node (lf 1333091880732508196) (lf 6241787981) (lf 25233924184) (lf 11274838056))) (node (node (node (lf 1368199) (lf 1015875) (lf 1368199) (lf 1368199)) (lf 97318524526761) (lf 15101272217) (lf 3522857)) (node (lf 88520954929289) (lf 35738356244527) (lf 6913040483) (lf 3244383)) (node (lf 2885984291) (lf 1459208065542299714) (lf 62129856929895) (lf 12214255623)) (node (lf 8560118009301034107016) (lf 647239) (lf 208915598770268) (lf 13892943916))) (node (node (node (lf 3020038157) (lf 819279) (lf 3020038157) (lf 3020038157)) (lf 8855234388183685070992) (lf 68725987057741) (lf 3424567)) (node (lf 120407194820755) (lf 96114251527134608588390430) (lf 1612349146651181094) (lf 3457383)) (node (lf 3020234789) (lf 44535120453701) (lf 140203773485287) (lf 15033171975)) (node (lf 26941055082509) (lf 101553310987325458780586000) (lf 3187075) (lf 123157516910646))) (node (node (node (lf 1433735) (lf 14362312790) (lf 1433735) (lf 1433735)) (lf 11437260579116744491030) (lf 69825364418591) (lf 3547567)) (node (lf 2080595991) (lf 140200551833775) (lf 1925227) (lf 3539313)) (node (lf 88858040197222780681601030) (lf 647245) (lf 132507057856689) (lf 12483493946)) (node (lf 7449485359) (lf 1522266157846519874) (lf 3178761) (lf 126456320278586)))) (node (node (node (node (lf 11074084997) (lf 14362001475) (lf 11074084997) (lf 11074084997)) (lf 35737416605737) (lf 1777753) (lf 3359011)) (node (node (lf 1237015) (lf 1015928) (lf 1237015) (lf 1237015)) (lf 11585104749883086422042) (lf 12986944728738332016672) (lf 3211601)) (node (lf 6510092321) (lf 869299194305052832) (lf 62129722466349) (lf 3506557)) (node (lf 92919941079177) (lf 7315497029) (lf 8389615723) (lf 13892911144))) (node (node (node (lf 1188972292932182022) (lf 13422420040) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 132503030849705) (lf 6241869907) (lf 3522861)) (node (lf 119307817394313) (lf 35738356211743) (lf 6913024035) (lf 3375457)) (node (lf 87650737709102135901454371) (lf 13758931077) (lf 69826572574767) (lf 12885426183)) (node (lf 58827831877675) (lf 1695943) (lf 1720444884832075870) (lf 126455380754476))) (node (node (node (lf 112711552868493) (lf 16107823216) (lf 112711552868493) (lf 112711552868493)) (lf 3959873587) (lf 15101305051) (lf 3391803)) (node (lf 119859250970779) (lf 106115691405471) (lf 130857454854342) (lf 3309933)) (node (lf 10773348923201055662114) (lf 12101460473106039095364) (lf 1974385) (lf 15435874311)) (node (lf 103915460059277) (lf 132505178579145) (lf 3252619) (lf 12214796342))) (node (node (node (lf 3288473613) (lf 131956428636256) (lf 3288473613) (lf 3288473613)) (lf 104465954168982) (lf 123710025195735) (lf 3211591)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 8255299691) (lf 3506547)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 1085498367650955440) (lf 13423018056)) (node (lf 7449468967) (lf 48934106587207) (lf 3326217) (lf 12885450816))))) (node (node (node (node (node (lf 141841429446662) (lf 123158187999296) (lf 141841429446662) (lf 141841429446662)) (lf 12819226795) (lf 47834326425623) (lf 3244303)) (node (node (lf 5436219409) (lf 16107044964) (lf 5436219409) (lf 5436219409)) (lf 106115288719513) (lf 140202699612375) (lf 3408201)) (node (lf 10671579287) (lf 175926223028256) (lf 1941613) (lf 3449251)) (node (lf 6715398561535624495238) (lf 1794255) (lf 811091) (lf 1245284))) (node (node (node (lf 1105927) (lf 1597540) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 1549304248486510664) (lf 3227943)) (node (lf 100615582834835) (lf 104466155389082) (lf 123710025113761) (lf 3359063)) (node (lf 106113677861009) (lf 581699) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 128104984289445) (lf 15906513101) (lf 8523833403) (lf 11275272232))) (node (node (node (lf 92919001325701) (lf 13422755912) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 14967087323) (lf 3391797)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 13134568224772871192612) (lf 3375461)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 110621361574202983892762670) (lf 13422362631)) (node (lf 129205167022243) (lf 62127843418185) (lf 140203773386943) (lf 105565330604086))) (node (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 34638307680279) (lf 69825498701915) (lf 3350935)) (node (lf 761883) (lf 140200686117039) (lf 132506789404873) (lf 3309935)) (node (lf 30239321546787) (lf 128107132035269) (lf 1657386792662171728) (lf 1106040)) (node (lf 6936768500368374268044) (lf 123709085524113) (lf 3350935) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 12885917760) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 12617996333166656798742) (lf 3211543)) (node (node (lf 14026940553) (lf 131956831289446) (lf 14026940553) (lf 14026940553)) (lf 101717040758936) (lf 1843297) (lf 3195211)) (node (lf 14966841503) (lf 106115691421881) (lf 59930565189677) (lf 3187075)) (node (lf 1384489) (lf 1925339) (lf 25233924184) (lf 1245308))) (node (node (node (lf 581639) (lf 16107724912) (lf 581639) (lf 581639)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 3408169)) (node (lf 118209782161559) (lf 12886450348) (lf 1013431976714698912) (lf 3342681)) (node (lf 1008911880453079184) (lf 1630403) (lf 130307833036972) (lf 11274616839)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 208915598884972) (lf 11543273516))) (node (node (node (lf 110512261177481) (lf 14362992726) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 68725987057755) (lf 3522869)) (node (lf 6107389979) (lf 69823216672815) (lf 61029808365607) (lf 3539301)) (node (lf 3020202019) (lf 8486430125394151096454) (lf 140203907735783) (lf 1105999)) (node (lf 1053944579064422562) (lf 53331750363153) (lf 140203706269886) (lf 12214460470))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 1396149973036711958) (lf 69825498701855) (lf 3473729)) (node (lf 2214846487) (lf 140200551866551) (lf 131957033582792) (lf 3441009)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 132507192107241) (lf 17046757502)) (node (lf 1433647) (lf 8265082710607389065360) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 647235) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 999917878962077846) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 16107110512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957909034) (lf 12986944728738600517712) (lf 3342667)) (node (lf 53330676293663) (lf 7121298999747529801888) (lf 62129722662957) (lf 3416479)) (node (lf 1333088032240467976) (lf 7315529805) (lf 25233924184) (lf 13087604776))) (node (node (node (lf 1630343) (lf 1597564) (lf 1630343) (lf 1630343)) (lf 106114751783085) (lf 14564270233) (lf 3309867)) (node (lf 101715631349911) (lf 35738356244511) (lf 7181475939) (lf 3277151)) (node (lf 6644080675) (lf 1459221259950268482) (lf 69826572574827) (lf 12214919222)) (node (lf 1400875) (lf 778319) (lf 2089087) (lf 117659287601196))) (node (node (node (lf 5167751181) (lf 1695844) (lf 5167751181) (lf 5167751181)) (lf 450611) (lf 6510321741) (lf 3473719)) (node (lf 120409073901723) (lf 96114251522628260181950494) (lf 1612345298024710182) (lf 3506535)) (node (lf 55528357437477) (lf 40136939708425) (lf 9372026984762366017742) (lf 15033491552)) (node (lf 59926672416805) (lf 101553901283135817486237712) (lf 3195139) (lf 12214632502))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 4228112411) (lf 140200551833759) (lf 7449976939) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 745551) (lf 1085498367919587536) (lf 12886147136)) (node (lf 3154468903) (lf 1810649) (lf 3211529) (lf 12483231802)))) (node (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 53332287348809) (lf 3522851)) (node (node (lf 47832447049751) (lf 17046683768) (lf 47832447049751) (lf 47832447049751)) (lf 103916399583387) (lf 12986944727638820388896) (lf 3244369)) (node (lf 53330676293649) (lf 869299194036617376) (lf 68726792429645) (lf 3539325)) (node (lf 128104447402149) (lf 7315628109) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 1188989885118226438) (lf 117661166649416) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 132504104607919) (lf 8255152219) (lf 3178801)) (node (lf 828750302635278472) (lf 69823350956087) (lf 59930162520101) (lf 3408225)) (node (lf 11208532131) (lf 918844288368394372) (lf 69826438324327) (lf 12886007872)) (node (lf 10994736874783114616866) (lf 1827023) (lf 1720444884832075838) (lf 11543707692))) (node (node (node (lf 112159850864772) (lf 983119) (lf 112159850864772) (lf 112159850864772)) (lf 3691405347) (lf 15101305037) (lf 3440955)) (node (lf 270363) (lf 140200686117051) (lf 130857454854310) (lf 3162479)) (node (lf 95119098552483) (lf 12101424440460528091144) (lf 62129856946257) (lf 15436144742)) (node (lf 130304812884139) (lf 132506252353741) (lf 3260675) (lf 12214829110))) (node (node (node (lf 3288473609) (lf 15033368672) (lf 3288473609) (lf 3288473609)) (lf 101167352037526) (lf 140202833862875) (lf 3227975)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 7449960491) (lf 3252619)) (node (lf 127005338443943) (lf 1695949) (lf 1085497268139327664) (lf 1245263)) (node (lf 7449600047) (lf 52232775721031) (lf 3178765) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 12885721152) (lf 1106053) (lf 1106053)) (lf 16040452267) (lf 12617996333166656897094) (lf 3260687)) (node (node (lf 11879456909) (lf 983140) (lf 11879456909) (lf 11879456909)) (lf 101717107875993) (lf 8265145767599913156766) (lf 3424585)) (node (lf 12819095707) (lf 1441187619047604256) (lf 62129722712165) (lf 3473785)) (node (lf 8486285992611741450374) (lf 1925327) (lf 811059) (lf 15436284006))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 15101272279) (lf 3309863)) (node (lf 118207768879251) (lf 106115557187757) (lf 1013431976714764496) (lf 3408215)) (node (lf 123705863905425) (lf 680003) (lf 132507057873069) (lf 3539327)) (node (lf 128105521160329) (lf 14832738501) (lf 8255266875) (lf 11275305000))) (node (node (node (lf 110511187370117) (lf 13422788680) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607917) (lf 14967070875) (lf 3424565)) (node (lf 972878685320454280) (lf 69823216705591) (lf 1603340847750348836) (lf 3391845)) (node (lf 24741763391523) (lf 98531217821735768159698950) (lf 132507192090855) (lf 13422878792)) (node (lf 837765199746654370) (lf 62128917192781) (lf 17114710238) (lf 12214362166))) (node (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 30239992635415) (lf 53332690034719) (lf 3375425)) (node (lf 761889) (lf 140200686117023) (lf 132506789404841) (lf 3342703)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 1657386792662171696) (lf 1015815)) (node (lf 8707655931444491223180) (lf 132505178546321) (lf 3416479) (lf 109963645616186)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (lf 8781505959783715651750) (lf 12617996332616565440534) (lf 3227927)) (node (node (lf 11879587985) (lf 15436021862) (lf 11879587985) (lf 11879587985)) (lf 105565532782744) (lf 53332690051161) (lf 3244363)) (node (lf 1318945) (lf 106115691421873) (lf 68726792478765) (lf 3219847)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 3080313) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 983107) (lf 1122439) (lf 1122439)) (lf 91882494582086001678942224) (lf 119311441666201) (lf 3424553)) (node (lf 118209782145171) (lf 1564735) (lf 1013431976446263456) (lf 3359067)) (node (lf 1335331) (lf 1613893) (lf 131957301805228) (lf 11275395112)) (node (lf 8560118005452542083208) (lf 1695823) (lf 208915598884956) (lf 109962706092076))) (node (node (node (lf 110512261243017) (lf 15033172047) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 6510321755) (lf 3359031)) (node (lf 1270064576834289691) (lf 69823216672799) (lf 61029808136231) (lf 3359079)) (node (lf 55528357404707) (lf 8486466157489704943750) (lf 132507192058031) (lf 14362001415)) (node (lf 1417261) (lf 62127843385361) (lf 140203706269886) (lf 13893025846))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 1396146124410372118) (lf 69825364451415) (lf 3506497)) (node (lf 4228128799) (lf 140200551866543) (lf 131957033582760) (lf 3457393)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 132507192107185) (lf 11275534376)) (node (lf 3288719399) (lf 8855446076609906966672) (lf 3547567) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 1695811) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 122060287959190) (lf 3490077)) (node (node (lf 10403111059) (lf 16107143280) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909018) (lf 12986944728738600517664) (lf 3457357)) (node (lf 4362346513) (lf 869299194305118384) (lf 68727060930637) (lf 3441021)) (node (lf 1333091880732508168) (lf 5436448781) (lf 25233924184) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 123709622395033) (lf 3440941)) (node (lf 119307817394327) (lf 69823350956091) (lf 6778806307) (lf 3318163)) (node (lf 2886000675) (lf 13758963909) (lf 69826572574823) (lf 12482723847)) (node (lf 32438747504683) (lf 909391) (lf 69827243663423) (lf 123156845821996))) (node (node (node (lf 1207006484530069517) (lf 15435874383) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 483379) (lf 8389402717) (lf 3522871)) (node (lf 120409073868947) (lf 106115691405495) (lf 1612349146650951718) (lf 3539303)) (node (lf 6778331173) (lf 44535120453641) (lf 8855513644349823500462) (lf 819207)) (node (lf 11068532857727317475340) (lf 101553901350691461298487312) (lf 3219847) (lf 126456051843126))) (node (node (node (lf 927837191354318982) (lf 15033204832) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552431766) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 6375596059) (lf 7084410014100092207262) (lf 7315742819) (lf 3391859)) (node (lf 100616656707747) (lf 876623) (lf 1085498367919587504) (lf 1245251)) (node (lf 7449468971) (lf 14765719748) (lf 3227913) (lf 12483264570)))) (node (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 66526963769431) (lf 3178789)) (node (node (lf 1252030385236402182) (lf 17046683772) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 104466222637226) (lf 123710025212121) (lf 3342673)) (node (lf 106113677910169) (lf 869298094524989600) (lf 68726792429613) (lf 3359103)) (node (lf 97318121824393) (lf 100344827939109294114897932) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766697) (lf 6241869851) (lf 3309873)) (node (lf 972865490711134344) (lf 69823350956079) (lf 1603340847750594628) (lf 3440993)) (node (lf 11476967587) (lf 1630279) (lf 69826438291503) (lf 548871)) (node (lf 102816082665643) (lf 1958095) (lf 1720444884831944766) (lf 11543740460))) (node (node (node (lf 112161729912964) (lf 1695864) (lf 112161729912964) (lf 112161729912964)) (lf 3959840803) (lf 123160135155916) (lf 3473723)) (node (lf 2214813709) (lf 106115691372719) (lf 1071984270166769830) (lf 3211631)) (node (lf 95119098552453) (lf 12101460469257547055112) (lf 62129856946225) (lf 16107044871)) (node (lf 103915460010125) (lf 123709085556881) (lf 3285391) (lf 139650191573046))) (node (node (node (lf 5435957257) (lf 15033401440) (lf 5435957257) (lf 5435957257)) (lf 855785096552431766) (lf 123710025195679) (lf 3293511)) (node (lf 10805829783) (lf 1581121) (lf 16040960235) (lf 3375481)) (node (lf 127005875314855) (lf 1679555) (lf 1007715) (lf 1695896)) (node (lf 11879702695) (lf 52232775720983) (lf 3326221) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 12617996333166656897046) (lf 3293455)) (node (node (lf 10805715081) (lf 1015908) (lf 10805715081) (lf 10805715081)) (lf 106115288604825) (lf 9371954918371161129118) (lf 3490121)) (node (lf 14966579355) (lf 1441187619047604256) (lf 68727060930667) (lf 3506553)) (node (lf 8486322021408760414342) (lf 1794243) (lf 679987) (lf 16107372656))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 62125695639569) (lf 14564384969) (lf 3326247)) (node (lf 100615985504407) (lf 12886450362) (lf 8302034753247350751392) (lf 3473751)) (node (lf 123708011454617) (lf 811075) (lf 132507057627309) (lf 1245191)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 8255135803) (lf 139649252048936))) (node (node (node (lf 92919001391241) (lf 139651399532616) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 122060556427418) (lf 3473717)) (node (lf 1269787) (lf 69823216705583) (lf 1892455) (lf 3424613)) (node (lf 2751766563) (lf 127008023060679) (lf 140203907735787) (lf 647175)) (node (lf 1053937981860438178) (lf 53331750395921) (lf 17114710206) (lf 13087719478))) (node (node (node (lf 9961593105864873607174) (lf 123159664394326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307581975) (lf 69825498701911) (lf 3408193)) (node (lf 1279072873855795212) (lf 105015911309487) (lf 128108608430249) (lf 3375473)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 1657386792661942320) (lf 1106044)) (node (lf 8707709976289488486540) (lf 132506252353681) (lf 3449251) (lf 12482895930)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 122609976533143) (lf 3277079)) (node (node (lf 14027071633) (lf 15436054630) (lf 14027071633) (lf 14027071633)) (lf 1531963) (lf 53332690051105) (lf 3260747)) (node (lf 4362346527) (lf 106115691421857) (lf 68727060930661) (lf 3375485)) (node (lf 26940786647049) (lf 5436448837) (lf 25233924184) (lf 105564391079976))) (node (node (node (lf 1237127) (lf 1597560) (lf 1237127) (lf 1237127)) (lf 91882494649641645491191824) (lf 15101272265) (lf 3457321)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 1013430876934635680) (lf 3211615)) (node (lf 2617548835) (lf 55530505183301) (lf 1957999) (lf 11543085063)) (node (lf 8560118009301034123400) (lf 663631) (lf 1711436586065690716) (lf 11543371820))) (node (node (node (lf 7379454313395251101828) (lf 15034081376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 8389369947) (lf 3408183)) (node (lf 102815008776339) (lf 96111964126363120197550110) (lf 1612349146651181126) (lf 3408231)) (node (lf 6778298403) (lf 1646665) (lf 140203907735727) (lf 14362402902)) (node (lf 59926403964965) (lf 62128917192721) (lf 3162371) (lf 117659958689846))) (node (node (node (lf 1302663) (lf 14362280022) (lf 1302663) (lf 1302663)) (lf 1396149973036613654) (lf 52232909938719) (lf 3522881)) (node (lf 6375612447) (lf 140200551866527) (lf 128108541313192) (lf 3482023)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 132507057856721) (lf 12215058486)) (node (lf 4228259887) (lf 6107619411) (lf 3383707) (lf 12483067962)))) (node (node (node (node (lf 873787397950718084) (lf 1597519) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446959) (lf 118761685827734) (lf 3522845)) (node (node (lf 10335994003) (lf 139654083887216) (lf 10335994003) (lf 10335994003)) (lf 11585104751532957843482) (lf 12986944728738600452128) (lf 3178833)) (node (lf 6509830161) (lf 869299194305118368) (lf 68727060930605) (lf 3473789)) (node (lf 1333091880732491784) (lf 6241755205) (lf 8523849851) (lf 11274936360))) (node (node (node (lf 40134926016521) (lf 17047249022) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 6376104027) (lf 3457325)) (node (lf 119307280507017) (lf 35738356211759) (lf 7181492323) (lf 3342687)) (node (lf 3422871587) (lf 13490495621) (lf 62129856897071) (lf 12483354682)) (node (lf 32438613270563) (lf 1712335) (lf 69826438225983) (lf 11543543852))) (node (node (node (lf 95117487743109) (lf 16107044943) (lf 95117487743109) (lf 95117487743109)) (lf 417827) (lf 8389369933) (lf 3359035)) (node (lf 119857371898002) (lf 106115691405487) (lf 13208364209366475784230) (lf 3244397)) (node (lf 6778363941) (lf 48933166948361) (lf 9372026984762365821102) (lf 1106020)) (node (lf 11068532859376786243596) (lf 123709085556937) (lf 3227907) (lf 131953610063926))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 104465954168998) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 7449960547) (lf 3424627)) (node (lf 127004935774371) (lf 876635) (lf 1085498367919390896) (lf 1597592)) (node (lf 4228243495) (lf 1761367) (lf 3293449) (lf 139650460008506)))) (node (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 66526426882121) (lf 3195173)) (node (lf 1252047977422446598) (lf 104466222637210) (lf 123710025212113) (lf 3195219)) (node (lf 123705863954585) (lf 1597507) (lf 59930162339885) (lf 3383707)) (node (lf 101716168335497) (lf 14027432133) (lf 8523833451) (lf 11275108392))) (node (node (node (lf 92918464454789) (lf 13422592072) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 6376087579) (lf 3326257)) (node (lf 972878685320454294) (lf 69823350956063) (lf 1603340847750594596) (lf 3490145)) (node (lf 11476983971) (lf 56630687899719) (lf 110620845065368920025317422) (lf 1597447)) (node (lf 102815948431523) (lf 1712209) (lf 1720444884026638398) (lf 139649520484396))) (node (node (node (lf 139271) (lf 1015887) (lf 139271) (lf 139271)) (lf 20669939748) (lf 1826911) (lf 3244351)) (node (lf 6241394715) (lf 106115691372703) (lf 127558852591782) (lf 3244399)) (node (lf 94569074278532) (lf 12101460473106039095304) (lf 62129856716849) (lf 16107233392)) (node (lf 130304812884133) (lf 132505178579089) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 104465886920854) (lf 140202833862871) (lf 3342663)) (node (lf 12819112095) (lf 1441187619047604256) (lf 16040943787) (lf 3408249)) (node (lf 127005875298467) (lf 1794253) (lf 1007699) (lf 14362542166)) (node (lf 12819243183) (lf 48934106488855) (lf 3162383) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f41504a4784a626d251ac5270aed28a65148a34948b0ab418c4a43854a0b6c18c4a4189c6152c2bc4a3f8a8e14942bb4a3d850e0c7251dc25302aa276a51cc2ad11a128de0dc829292bf09e413b80a712bd19162cb8644946b15e42bd83ab09fa0e32519c52f0b7528c616f82dd00e928be4f785e704bd28b60ab81510f3d28ae129890094530ca41958364926f092449b4a2785e20bcc03a4a258156030a511c6a30df928860238092943f0ef41db8578943b147428b888294370f242b448c79436190e48088c70c8526162cb88c9919216b239bc73700e9191632289850b59286e46489769433026450bc45f0829285627f81c6942705ec2a684da9423093402581ae941f09cc0d7446187de11842024a0d8b2e16f2505c3310ce719cc504c70b0b9e000a503c583080919d637d8674940b01340d747018e021c0c37545f58df617d2501c54b09b124e614089388c53239c3144a0182ae14742f388fe93ff16744fec4550b591a4e349837891cb239418149fb89fa15e24fcc155032d27de25889a90c5612fa4fac25304d927ce1e5835e927709ec13c8207127527c61e486bd8b2a1af438049ef8b0216142d789ed8d9212fa4f5c4b70972230a4f4c5ab13cf24642b449e5867e134a458c243046601d2115c22b1162019a4a4c5a90d93252436449e38a1e16aa300c60100cd278619f89df8962133a4eec15713b726942c849d98b2a22dc46b49538cd219444da462f92a618ba2f4c5e90c5d275e1e980670d2e1c2c2ff49d5814a025a4e9c17d04ed274608c88de939f162c362898a8c5b065c2ecc5d90c5927361e4849a815b02b413d468d8d1a0de2315c9310c55272e0558416939300d40cb49c7815609e24e2c2ad04ed270e055828504f125064a088d6938302c40d3468f82ea09da2eec3790bba1a3a4dfc167058209a24dec201027e072a2f3c6450c8e179c2f487150d9226ee2d7857d097d26e612a89009213047c48449b7815609ea4dac16b04d126ce21085909363009c014826c935f16f44b185ac935b12fc4d5c57d0b5526a60b58190934f05ac0c949a5916e097a351c71f0d45268e0918249050e0c6a169c06705a6198630286e10cc12686080808d00e9267e0548414933b11e4208499b814e01d24ccc127095d265e0868302932b0aec180490d921a195a4c9c8e30e1d264611c8074931f05f426f4045808a0cdc1b5498d849e08ec03a468987ce12b22e8c5d10d120de24a8c0ab12a1262e25884be8ba71c342e94989869a139c1a449878b2e16aa4c2c7030e29121e27984f70979041e0838445090d260e1ae807d06b126062d1829292ff16042de497d8afa160426088db91b6097a4bdc155110925e6162826a92ef16042d64971837a25c24bac207035d25ce345837892e30b9c14e4615890217222f5c5eb0c29237e46f858e92df0bb41778074927f056c0d345e38c220de42f1869285af0b5c49f496d88ce16f24b5c2eb04f125a60bc82e704e9259e21f843d092d25964aa894492c71c7438746e785c60b9403a413b835e04ec0d846cd8dce1b324b0c2d504f1257e0bc807492bb22dc2c6495b85e609e24acc17d0359255e2a585c692ab1b242c689538bd21c124a8c347082d237e46f8308929f165c28e85aa929b19bc184494b8b3a16b245cc1d7117216aa4a4c6ef0e2d251e0ba827a928b12c42604943802e0ca4195836a9283236c260493f85b201d249cc179127124f60ba827483ff07fc49dc0ff00e924e616e82748c2f08dc0bc81ae8bdb17b430b48b98e2e18de37786368d8b22e43624937846e01d249ac4c512671ba4498c7130d8924be0d881af0276057a35ec49b0bce1af247dc127017919be33788fb0b1924b645a8666925710cc060447d88fa111a494c3e106d9164e20e85928d8f1c0c36347e38fc61cdc00b4927900a049c43a4925849615d2491c24b0af1248608380d68dcf1c7c373491f858a16f248ec06706f21804386868a923723b4184466d8cda1afe36086be8e23125438887130d7524662f286e8922f1c7437346558bda195238ec71f0e39245638187009227239c37e491182320c1a328c7030ca1243e0b584d08c9717b4325490d8e3e1c3a485c1430361242609280748de71bcc2c449078496047418d490589a21614136460980ce178c304490388aa1252480c15104bd23fe0ab825e8c9b04fc0c445ef8c9a17bc47ec6fd0b1923ee2f6870891f3093402381ae91ef094c13448f582aa097a479c8c50e2923c60f481e7027a072a477c30311db199c2f2c7130e21037e37e86ff0e0217bc2f285e70cae1c4433482950b5a037c18148eb91c61bf2474c6c311cf1c7c36648e58cca238e38f864c91c30c0c46fc7010bb31c0c33445d7800617642eb48dd896212fc46dc64711b31bbc36448d784aa097a46ac25304bd234e2f6866e91a3026413548cf82320c0a466c2870246232e02380ba91931c44463c5e50dfe163a462c5e70c89230e1bc86930bc3000c2f185e0918316742d548bf8b5622f62c688bb8e2222e638986fe916f1bfc45ac7130c8522ce033822d116317fc385863a915f019c30085d58baa174c00148ad89ca05f40d743898712005a455c16b09a222a62c28268914f05bc29b84d0914b101c2c3826a91470f14229849a914311342308494913f227c20e84211075227e433841f1079) (q (ReplayFast.packedGroup 6 0x3a6074829495af07c43454ad5896612f24dfc259137d2b4e2c184d295a3151c2e24acf8d1a12d42eb4acd84260af41804acb89c605fc26d4ac984462472563c601028e1752562c2c50b7508be31e822e8db3148c1bc86d8826704cc3794ac38a6616ea560c2e104f12afe1d783b309252af64d8873095770ebc1da8562829312d40a44ab990c2005400580130df12ade22f85bc956b0894180401790b200540058013002d2ace15685c695630b3416586008293052425f4aaf875e0ed42b34aad875e0ecc24c4aab84260ac41804aa981da03bc2de4aa7876a0ecc2dc4aa5864a0c9c3794a958b4611ac54a4aa38b460b1c29c85ba8d6b1e6435a4aa18a221a3254fc2b50b791ad6005801500261ad254ec3d309312a6e0b08a74953314d42dc4a978a0a12cc25f4a95859216f2223c0c708be111a48bc9170ac929ee3ff8a7a95271a443234a91857a0afc2ef45d187a6174434b468392621a0a547c5a3056a25b2546c153097d2a2e27e85548ddf1f3400a800b00261bba544c9330ac92a1e2d1896c950b21a40a987b28cf70f2c1e08a7c8687177c33d8342950705ac540c4b109a51f8e00587e294ff0efc2b44973801625ca53ec46308d62472301c1b70972180a028c21b00a2075a53dc0150026002c3764a798b4a0a4a52fc4fb00ce1b8c29f4a51878a2472504c4fb13e3000c31981ba9313086418047e3802a004c3f14973802a004c37a484f836a22ba425c2210ad109460358250906f20744268751115d20ce1f384ae905f085c283891c905705841368099033f02f40cf80be8d6f165c37e87090dfe1c7446985e5141a0c0c18085ad01de10dc239807f0c121ada413c23f0462297a411c1bf02b605d40a0481f81461c7c05d8969008e01d240dc2d5054a0a0c18988b1014e09e240bc23d050e0c4a408ca5900251e4e3c9884e8ff722d432747c790fe10744394793883a212a3bbc779083e1dfa3afc2eb05451d1602483e501251cfe12b85d688fb00fc04940d381a6116423e43f188c6119c34985dd07e2178425a86f28e3f028406780968e2716c42d5844f08ae1664346470d818a02ec21480ae8e17094c13540d581aa0e1a30ec01d00b5056650485d70c3a1a3428d81588e0710844f840178ebe005a37dc7530df51be63b386f88def1ca437b46f58ec61bd2377c7330ddd1bb639d86ec8dc31d3c37046db8eb61b6a368c7570da11b063b586c08d6b1cb435a46ad8e8a1ab2354c3b91311198e3a586a88c9b008c331432b80660caa18fc741063d0e36018864c869b0ee41a6434987720d221a5c3b906950d161d8834486870ec41a1434187620d021a2c32306890d0e191834286830c8c1a04015802a0e32005c00b0719004e009838c802f20ac00b46fb903e005a37cc833002d1bde3bb80168deb20bc00b46ef8f8e005a376c7fb002d1b8640d80168db7209c00b46d19046005a360c837002d1ad63c980168d5b204400b46a9902e005a331c73f002d0e1e1c3801686570cac00b431f863e005a1bec37d002d0ca619480168c7f198c31f46278cc6189a308c6630c2117f633185fc8bf3198c2fc43798d6a0de2033c6b500cd000e35a80028bef1ad42fb467d8d6a19f22edc6e10bb5188e37d86228c1b1bec306467b8df619ea303c70d0c0d1a8638689728bff1c2c2ff46718e161b6a09cc671027118c633886308c7319c431c461b8e06186a342c7030d09186638986188cb31c4c32c469f8d821aa2343c6c10d0d0e76377839c8d2b1bbc37646918dde1b42220c71f0881180e38f86028b131be42c4461b8dee162230cc6f50b111106356844087e31a841f846078d3e0fc21cec69507390de634883788273186c09c46038c3204e2033c60700cd17fe2ff80668bbf180c03340038bbe000a2edc5db000528a620d8a508c2b0b6c30a495f850a257a50fca1f14511a2e1da868a93d70c9c4f54907850e241a508c4e914210116219804493130cac4c4497984b225e230bc2810c2d05c60148170813b009c04e4173805205ca1f8c32507e115061da854087a70ebc1e9453f876a14fa2a1c3b50a8511de1d9847688e70ecc2394475876611d2199c32106650cc619083308077009401d4039804a00e21a2c02b06890d0e0158342868300ac1a043d1875e0f421eac3af07a9027e013809e9427139450949a187762682027c02d009d0fae1db83ea87db0edc1f643e9876e0fa2057c02f015d1936100864c830b00c40c24555877a15520c1c03103050626018818886770ca419d4553877a154a2abc3bd0aad12261dd8488890b0eec242434d86560d321a4c32b0691061e018818686970cac1a54a15840a2852083c3bb020d29de29a8a7589621342539c2e1063519861a384d88c0b181403345d38006174c30542cf8cc20b3a538c03f034d29be29784d08b9b117c2e64a6d852a190432bc71f0cad07fe04681fe94d7161425f45cf800605642e7870b0c391bce38f86f294d3091c11a807494cf06fc14e4a658142025a345c3790a7e1a2c38686dc94c71c7437e4a61808e0312209c0ab0825297e03a8a5d805e00c413a47378fd21cda52dc04d018929660e0829c94af151c2e34a5587420eac2bb4a5388e211b448e4a5189260d442024a4f87760edc2564a4d8b2e16b230fc1590c421c3430f46618cc2019a302c6e10c09292e13384089493) (ReplayFast.packedGroup 6 0x2724d2c58d04a6269248cc53512312fe644288930a1e22625fbc59712d92fd628784c4925b0c044968b0a93e700dc4f94bf3858a09a24f4c3090606097c11189e897e315e41d1857494db055c53641cf84aa1bf438486ff0cae192c2f2829904be073c2d54bef8a8e172a5f6c9150b152fae2de81fb0b712fa603386e297cf146c22885b097cb051c2eb4be389622d745464be1850609e25efc0ab0f15272625881550bd2236458884c10a060cb42bd836f041e27225e3c5270a4a2ae240fc1c10a4a151428043f1954a0fc2296c00d103d14a629483810a590fc61d983f0966308a4598440d87de10325bccaad16f12dee2728b7a96cf0c845e3467b876619ea591c3b316452cb61da8b2c94a30ebc5284b5180522d42576c3b315d9294e1d98a52903f0a1440f4a7d876629f2505c32114152bbe1928aee92772ee449d4b3785e62cda301c25d0c0529c611f8a708fd3138c5b347e38fd21f8a4b9c85d12e518761d4861c8d5300cc354434d80660d321a5c03306952f7618083090562046c2ef4185827e06125edc1bd05392f6608680be91cb239447b4afd88b2116c00a41038546040c57e4bd78832106c3c489cb10dd2c5635188e7162a10225eac24917412f4e16a827694e30574538434980660d225e8c17905ce09da5e7c1570a26262a5e6c3cb0236126a5e5c3cb09312f2625889e4978f0cbc4614bc588ce25b42bf8404978709ec08482769783165c2dc4bbf91d2133a5dec2eb0b8d1626204869f0b11194e32982709777117c24b4bb9805e00c413d4bb782f20bc413b4bb5847e00fc5d9c15d03612b4e56984089763052c2eb4baf826a05c25d6c2bd0a7a16ea5d5c2c5150d246628789189753200411087b296ab143c5aa8ba4974f18fc3494ba58a1e262a5d1c04d03612e8602581b0973f151427049af88be26ba206c71d0d46165c2368441081a2834079809c922f12242534711835202240d646cd82320f362cb84550e210f0e2cb850f122e14cc29c85ab0d9a1c3c1e183cd0e3a294c2de4b9d8b1e0aec56d4a6d84aa1674536825e9737094c4ed4b998b3214242d54b9782ae1b164ed85850d8a16424eec25313b92e56226846309292b3e2598ace97270a1c1248237146201d413ec0a704f924ae051892a972302ac2148416971f055c5174b61829e05623f3c9ed129d1f8605380be8e6b2d8439a87e10fce1c2437f864b0bca1fd459a814f0bae1c4c28d85090d1a2d262278b48966b097c2c0825712ee175c2d5844f08ae2cd25c6c1570a3a097c2c085aa9717064431785909713130419683f4970f143c5c2c58d1176261a5c1c97704bd1b1636284be92b30a144ac4b81809a10cc14280ab01812dfe14280a701852df614288ac81fb031407e80c096f70a140be81af018a030407e899096f307bc24d8495010603ec2ef4b77856e177a5bac1f103da13425b9c58502aa2dc64d2858c96df24542c64b6d829e17525b5c25f0b0a13025b4c25f03c7053c2eb41cb83d2078c29281ca96cf15143304b658a8a136a5b1c07b00fa15a25b0c58d0fe52d7e23f85c496bb1b142c84b5b92261352417c2410ae918ee15b82b90c1217fc31d882f089611445988693045a2d662cc850d0b5520be2ff863b0b5a16c42cc859b105e2474290822c96af1a3409785d68f531ea428e87ee96ab1b244c3482f8a2a20ba5a9c33f081511d6357847496a3059c0b188ae8ca7194c2694917922e16ea5a7c9310979254e0b582bb0b2e094c47b89531686193c38d8725116a16ac2d685bb141a2c2c480839b0a7610dc36c4b4384a6234c325865516860c02341c4bd0d060d625a6c59713f92d2e2258b498b3616b25a3c5ad0b560e6c5a2c44b0d192d0e134818d831a097a5a0c30106122bec15b811b12392cfe111811b06112cf62be84bc93cf11544f34b3b94d6097a59cc50f16212cde07e827893cf279c2d84b358a121a32599c08f06cd2cbe15e82bf1239141e2838b2e9663085c417891d165f16642d54b2d8a7214cc48e47118e2216b2595c16109a927a639f8a908d9b143c4f44537867e14dc3664b298c1a0272103c41504f6081c08582f6964f05540c84b2582aa13124f0c53513c12c8e233846905a52c864c382bb11dd2c7e1b3832d09792c16582840a963b0f2424c4a338e3a28ca0cbc151032d2c6e2cf8b1a954314145504b1b8b42247258cc03506bd24464698910962f16842dc4a51879e294258ac583099d2c4e47384ce962305544c54a6f94de171a587c119092d1b3636685668cdb19b41834b0d8a261592585c25311e92c263258931151a161448046cd8d9a133a583c2490639254e11282bb12a62652582c69f0da52c0e47384d28c5b18b41844b018842274257fc7c10b3a1f6a57ec0d705452bee15c8af982260c0a57bc26d04d2176c07b860f013d2bd608680c495e71a5433541c7840204fc0e34991849a2642578c253057609aa329c6910ca5266e1418a3104ee09e40c0899a95bb142c56e4aef87de230a0e1c1c302812bb6346846f0bbd2bae0a9821d0a2627da12dc25b0ba928d612383df1469246e48d85b09233261c48c856495d3236438b85aa95cf119c2dc4ae58b5624642b14ae38a1e05542d588f304bd2b8628e8a8c89ef13dc3794adf85860b042ef4add89662a3256dca630b7903a615980e906052b660fc81f10321))) (q (ReplayFast.packedGroup 6 0x984006852d0e3e043403a8aad00ee12641c888e1057e0af45ca8ca1163618245488a990d3a18341e9809d16a52e561c88aad0e9a2c6c3048b950b7214ec34948e191c2163a5e2c285178a32be4cb80ba978b1c74351828512d200b4021804700ea0ba449e86ad178a1b82656c4190232163c38488d319560c0a5e2c33f178932ae15689c298972974625827495b722343f885a3056a2b6c2c74b0382c22c0a654cbed0e45329e2478302994b0a7413b8201030926e619183251032119c20242d388d2102a0b4c219137226240a88c8f0322044c08d816905a53286013802b081531760168c5c993b082c62a4c8f84320c22605cc8f083232541428c9d101a200c2148ca31002119c0be86a30e3a327c2bf8c0b080d327664a817d191e1064650884d103a1d442c7870911a6192c64e842906922b6465288789823304406d8294994b0a1413d8277016e0ab41818301041e085c0d38c99028627f2650cca11929328e37e858a9943323c0be84190b1e1c244698285023227164e28302993f05f44e2896c993b0a140be804d09ce06bc10789c5060132566478419192a2034401879310152f2e08b8bca992b323c20c8c9510fe213440e87510f3a163c38488d30c962b345278c9911be0c0c64dc2231521326608781150bbd19f633e8624992b10cc64a4c97857e2be21a1c3b10685325664782610832163c38486ff0e0e234c2f286bf192a1da443187a7108e227408c890308aa2c0418180fb179a084c4ff82d2992b10642c787090c96234c64a87930f49325620c8793023220c43b2885f13d2324e0aa8886951f21c454787f495b305f427284de8bb31a2c56685d915b132465f5868b0b71323e43d889b085221bc2338809079b106408c83cd1131006600c801f06d1323614280ab08522e441a5804d0181322e1708c89934619ca643c595190b1c2446988ce99070d744c1803898e3002c00a8c7099030efc1ac4c7f815602fa63ec42113b531ee2108642972705f45c945198a32014c0eb4c7982fa2e4c0d74c778246047403a4c7581562582574c50f15d120be272882e98e71eec293852512e531c600986f698df02fc06280a9008e01d2636c2b7042e0c02635c00b002600543684c698a861b8e00186e298cf011c09280c498cb26444564c63850a09ea339c2850ce524fe538823f127e1bd2630c52f18a9317e0bf84de8ce72ee4513895e866719cc199403d807a031262ec04900e9316e142817d04f5316602180c095af13cc56b4c578906172262ac4e10d52136a629c4e50a961372628c55109c1313e2978bbc989b0bac13f4c4b82f201d2624c00b002600543704c4787a6124a622c013002a0ca2621c013002a002c36d4b5f8a962d7a620c9ad04bd30fe2a584e30ae530f611288de98770cdc1fa4c39802a1ab261bc54f00e9300e1968c02986b058415682749867152c26d4c0388920fd21bdc37b180524de1bd893695fb0dec57e4b9386f62e4a5bdc37b16f5266e1bd899a93230dec4c8400b86f6002a009c37b002520461bd88108a5b0dec29648b186f622c2413c37b104d00561bd801490370dec40d4a3186f628c20ffc37b03fd289e1bd8a2692df0dec4b746e786f61b9a4afc37b12bd29a61bd8a6892770dec49d498d86f62632484c37b12110b5e1bd82d680eb0dec03a4c3186720fd2048ca710de9022e0458091035d1916322825e982f223c3de881f11290e4624a83910931304615a83029817026413d4c078c462a4203ec07d0acd2fce08d822906112e2e08c8308915f0cfc2024861825e22ba429c5e513fd0dee430837b10a621846038c10949f2f944fec73f04bd219628a885d88ae16c2429c50f10a5205608b8498830704fc0c147b181c616ba3a4c09908150ef6051827a8777163c37f85e513f90dee1bd8860876f020c48e43ad807617d42ef437b90ba0dec3d8858d0e121bfc32585e5171a214a1bdc37b10ba0ef42c687090dfe234c32585e5076e21944c381cd16920e6c40a8749075a293c12f873f07761a32527c39b102a1d241d683bb10b330b436c43bd8b1a1c2437f88d30bca0edc52688648777142442943b7982e21641db83bb077a15dc2e587ff841e0ab4180479982d609ba1bdcc1710b20edc1de87ff06f61e6412585768f9b17945a6437b90ba0dec3e6858d0e12192c58588528fc709645f9477d8806134a1dcc15516690e16214841086f71ffc1bd877c870707b40c9437b8706293c20c837a87070ee41bdc5950e12192c42c83b7182e0ef42bb82450f62083c1418383070a0dec0a889b91716302c3f1479388aa26121dcc3b90f2525560a989548c5f18bc2c6479397221e4a617c15512a9293e0938a4e984f05540c94c1790ba21646138383182e2f1a603c597180d30b6349814f0bc130ae10f891c9853094c15d8268984f0e141bd852a984b10642c74c238d42084410f86009843107c2c548db91b612fa17cc5b305f125564aa898a983f163437f8931183b055c4c54c1b8c962c2a60cc9ed0b55305e2818b85180d30562f285aa982709642f78bf2982322fc42e4c0f84aa30360aa88db1621302e0b08bd2981325545e74c07877a0eec2e28864980b2f3c0ab88da9513144c5448bce98072f0c5e88074980316344464bff82aa22024d6c647118a236438a89ac97fb238c38e8af117f728642de45d38ba6) (q (ReplayFast.packedGroup 6 0x226c083887f106a1da408c81690f8e163c46f87090e0e234c32586bf0606293c5bc8455113905a608c80ab12a2211c20a84211366117c38386bf12062272083c09d113620343d380b7020e1f1c439809d101a226c43f858d0e0e1afc384864b11a6218c41a87690a760d3c08c8309060630f45278cb504262de434d85df08a611a454e410784c21e9c43f876910c622442c687090c9618c446981690f7e20d40558415020e04641848303149e088c10982ad0bbe0acc3fb82a304fe06f40c2453b813a203444d887f1122163438386870e12192c46986fd0d46218c41a8769108e0d2c2108b9110e60cfc4f9811906120c0c52782130bbe11a407b840a871f2aac563435d82ea2a3a04ec9e9016e027443d835d0b1a02b41c7817d10060a1438488d315ea27121c7c17d0ea60a14021804704f6028c05386fb00ea3274347435d813a21ec3a8881d109a27a414280b710fa165c1ae83b7113e013443a858d117e1c2437f851d0a1e192c2f287b510f22cd4274824112150d76401875313d20a140c580b70b1e1bfc2f2898706ba332405580a3014e0d3466288790a1e21d21aec8770ea22074426883d06960d745c8886686bb163c38386870dfa239c130833f07a618f4236867b006a0d741af838f13d6133c269853b16ad19ee1e9833f0b1e1c2446986fd0cf6026458a85b715ea0c0a33dc70911a61bf4473867b132e030a04ec09d1012202c4f480b7169a1c5448a83b70b2620021dbc285186902764f48285016e027444c8597076e02b443787cd193d0ede44c8597111a0edc1a6886f08ce04645a684550d9a1c3c38c841b0e3a1afc4218a99092e013444983bf09d20db21dbc0ab19562d34387871d142e283204ec9e9139627a405b88db013a107445e8c94813b062c2f1846713ae013404e8099076d275e2f184670b1e1bf43518ca1190a0af415f87070d7e1c74142818b198e026405383b7080e102c1a7857f07622b9c062810d0256237c24c839100ee157c4eb43d3867e0f4a4e5c17d050a04642c689478e12234c4e240ad82fa0a1405589cb015a251c62c832a998b01342748991008a3312665c02d018133062748cc099930134663c2850181331609d894291b7236c4f443d387a6162a46dc285016e30d21e9c3d30df91d262c0857d11b50f4e351874907a52c165e4841b067e2c12661c1350c4133061f2836c997f03dc2034cbd969a32ee656871a9973119c4bf897b04bd32de384858c996b088c08d88de93d327a4401887b0f3a1d4440e884d19671634658c709195b234c3258c9b949e2b3464c830319360c22103c0ab040e09e2570c4b115c132565a68870986b02ac06080bf010e24ea605c467080d27a64f48b539012163437f85e5169a202a3e6c7cd0e4127a65a989e8978b095c1cc8a0a93d31e8c3b0882d10b622644bd8119169a1c6c469864b13d12f06531858c972b055446b4b538c361e94595c8bd16992b6e04184988c37163437f85e50e12192c469811906060c241118b4d10be20c43b28a4f1521174e11185de89231bf4384871d11a616f42488302879b186c32d40b7879a203443f889b1816325421488731122106421988470ba6106444d858f0dfa1a8c4488433108e0cfc47382850132029c05b84090b0e160c269816115b61dac0d381ad132213aa56dc14313b5174e2c786fd0d460cfc38488d311ce20d43b4828504c2046418182ad04ea058426985830972101420484690ba5225e2748897179e2222547c15b034e08c411f807491c305e40d343cd879a200c6058877192a0a1413088e1013202ac05380b70866219c401887b0832163c37e88e70d461d4c3a8881d031620f419f8409162a160c29a84d310f205844c881a7028618f2470c877085210cc433887b0832163c38386870e12234c37e88e70ea2207442682850316098441e833f07a611b4238863d0cf60c0c180810d022a02ec01a835f06ba0e3c4f584d316ea20de09788368cf70ab42db8b2b04e918f62c786fd0e3a239c4ed85810b0a095c5d684d30c431754310817087a71c741e945b982c22f221e6c3cd0b72119c21488008b730f344048c0b100e106431e80990156200421985b90ff918f61e688091816201c64a8285083210a440084330ffa0cfc654858b0dfa0f4e35188e7080a15fc2c185bd186a134a1e6c3d3085221bc23383cc87a732540c58c0b083210cc1e9809901560edc23385e38f2621c22dcc33f0b16288c20543d3992a302c20c8cad0cf60276130809d07a61b3444743d3850a25a41e9858f0e12234c37e828511c22f1204ecb5315b6163c37e87090dfe1a8c38e88d30bca26e45478c97130e29342cb8bc1013a0e6c2258aa70a76178a1dbc3b70eb2209442a884110d604642c788df0dfa1c2438386a311a61afc2038c9706062f2c58e8587057a2a4403389db0c7a2ec411643b78b1e1bf438487070d461c7446986bf13722e546508407081615fc1f783b10b7a16e45d68119057e14ec46f849907220eda5cac83b02322f2c64b8303057a2e525a9cadb0b1e1bf4351871d196216f415a87e516a61faa658c57f0b46101c3f5467b88ce118c1d98285083232b4435874d103220ec08c858f0dfa1c2438388e711a61afc18182ad057a16dc13a816109a212dc33d849b08a627aa470c2ad04f10f4e2c786fd0d4626e438386bf0e3a) (ReplayFast.packedGroup 6 0x257a056c4b10e1e1c6c38a88e70c961b1c26789fd015a262a1adca4d138a1914387832f04ae27bc39f85d50a121a34305840c860f0d6c37a40379132216c3b0882d0f4600dc1838597195a1c6c39289870b5a2d242dd839b09e61a3452788c50cd22ad44c486d8860f00dc3d1889910b61d843c4882d0bb2131c4a9830706961f645c8886e857b007c19440378f46210c44c885b0ec220b44428539057a0afc656844f08ae1c6c5cc8ac91692247401b81150c591fee21a804d11b60a144ac890b069918f621a8285009a270c4e989288abf22342728763125a05f45bd8c63008602ac051834918be1bd229cccbb149911b638e8bea87f72c2c3fd8a468787165c1e18a4d0892261c28d8b99129e09542588b490d1a188c1fd8b610d862e221fdc65711ce1c741498bc9175a2eba1e1c2550e1e195c473871d05262f245d68cc286b7010c06242298b2e28342dd83c308e211b429c855f045218f42ef832f0bea00e41ad83fb06c117660aa8ac70b2e32b438d8725130e2d242dd851b17321762567c6650e1e0c0c0728a4c860f165c65686cb0e361c945888b99166a28345d6851b118a294c3348306958f165c571850f0b0a27b44c34abf8962130436485ac8fbb00ac01484d28c4f096447186570e3a1f8c4c085bb03f213ec3ee853f0c4e1b9254ec51b09792a665ef8870951f31741b349b581d62aa42c0826a8fbb09642d189b50fc5031e06380e68cfb19f41a0469d84221f720e7c59d039d03360f780cc8cf72afc34e463d8c7a19ea1e3c3b5078d225e142889690972ee44254a7d850231e2496c4351259028600680a094ef0c9c567437b97720dea52ec00f151d27de0aa89f6868700ac1a14a19809633021d4c28318e908062108bd6830b0ea40c241838402060a50bc047034d02464118763050a05f413d837b014602424f9c02500521cac112819493d715942b3839307a127a611489d7822a0c224e6c25b04d5254611880748f4f216c3b0882d0e361e64442448d891a1e9a48cc2bb0f33234c3258301060608a410b87988a6b14d42878597130e2d5448c8ae50e1e08a410b83af11ce1c7453b85bb005204bc15d89509397004c0058c38938b165c32285ad0b0a1c5436384c0936b0a4c09a8172932f0c8419384bc92a3301c0b8494789d226445d08074925b10ac1a48ad88143242406280bf008e028403a4929869a236a485c4e9009a10d40d681b103fa264448480a9018523c61108b0c91d7045447548ef80f60d7a475c21f0609236e2748928913f0c8c19384ce912f2974633895e90ff258c2d44861840a23c2425cbc31322069a41bc3270642130c410469d8c1229f434e8c46901b07dc26845f98bf21a723eecb59185502b6279868c813b02b404e889a8f8f2bec6118b40813b02b404e87dd10fe227422a8863106a1da4444858d04a6280430d87090dfe192c2f288d50b622e6435bcb4916c1184e57d8b5918562d022e9c03716a10d76180830311ee01fc0f6886082cf234c3258309149e174a056c16710fa200c04e87d1015a0d7443d44cb8b2e0aec471871d09961c2c2008a0c86bb184c35b887711fa094c2cb82bb06ba1e9a35bc751109a23f42cb82bb11c61c74265870b141a2eb42c684010d6d1e9e15d88e30e3a30a42dd816118c1132e12982bb11c61c743798c29099616ea3ccc10f03a11a2e0ad81770355184e15d84190852163c43386fd0e12238c469864b0e1630a404d8301060623540f6807f106d059e0b38b528bf723fc479894e872b10843c94167813a0e5415d868b02cd0e563ed8b2b0fb1059e0b3889883a318042ef8b6d13f9033624d8b79010627f430285ff0c2617ec06680e7072a074402a47538a260f24425468b857619bc467466d844219b44e6463d876a0ecc2df40ad815a200c3ce809d0fa20aec3a8881d109a21f42cb89530c7a2d0c38d8725130e29342dd84f3073610dc3468a4f118a19a455a8acd0d151246248858c8d9b238c38e8bfb0e1502b60568b528c372574585449191d6291a247c8310b2e2a92246c2bb17f90f1e528853f0d161b941e3860886bb238c38e826b143228320b3c11908aa0d72056c0ad013a059c3c687a30f360aec20e8c8682cf02b404e8167057604645a183030e121c9433388b50b1a32e443741678fb21cc43e287cb0f9e32c42c940ad813a02b43c687a30f4a16342cb82bb0e1212444698985194e2e72056c3f70d9a02b40b3861b1131059e15d85970c7a2d0c1d9846308d61c2438d8725130e29342dd84f3091a1144247858f11ca20b43b0888502ce1a2c598892c815b02b442d882d12a62262366c7310f8a1f2c65e87da8d3719bc181467b965a2c6c2dd463d85762d0c3928a0c8b7305ac53a453b82d61f8a056c0ad0b190c1e1118115060d0d764778a4c84df009c014826e830b007419d416980fe2b6a083c1670d1502de30c85b509a102b615d86fd0e3a239c471816b136a1e6445484d312fe009c191846b013e096c305409d813a02dc0838285101a21fc44d811902d205f40568873128e164a0b4c09d101a02dc083887f113622440b483b710e60d342c986ff12620134142876b0182031407e80a30256023c1b68367112e0cdc3df835d0d8105a64488119050a211c1a584211722162c43986fd0e12239c4698303055a09dc2dc8888820f02743d3880d016e)))) (q (q (ReplayFast.packedGroup 6 0x4c44f84a5d858e0b143f189810b7604bc5044a5398da21944eb82b91259275e2838b4910ca247459889d69467115c4614a15866e0cd462242a18ade0a82508cc410e92161460c40a1858a0282507c5a3158928361018500938b152c5de49af979218a40c9498989622efc58848f391e623fa4acc5170b6116a62cc85090b5107261f28578828307240a0455d8f16165c004877b0eea1c9c2c688bf0e121bfc32585e5149a0e6c5a487830bca2cd45cc8c2c8453165c37e87090dfe1c7446985e5141a16ec18089870aba08a24a9c467081506fe2d585ad073606fc36c40f585920a5407a85bc92a32d642d884510d1924b65a483010606043c598492984aa23fa490c2771422289a163c2c7052607d42dd49198aba26a248bc407080a026c1a141d98546076414f490b82ea2972476cbed0cd123961f384af095a11244d740918b1a1bfc2f2870911a6165c1748b49012222fa3fdc02f199518ae31584c48f5316b42d8859d0f511b2636484c48bb3092c53981290bb11f9e0928c770139181e20f860717911e9e1da8be90a810c96191832508111d7e15b8211060114e629c875e8e7b117c0b4424782ba091a388c71112a206a2392c2af13fe23b446746f78132117c20546af82fa314a342c68d0b362d1a328c15711a918f628e8c1c807f00fc0ae80208c5b2bcc180460792261642301c1ff010e06ba2ecca270bb10da612982550f810bd607f82f48097012c1b4455585d609da27fc9730a4a1eea1efc2af0fb5081627f82050aa905160a281650c05091e02b81e481df0f7c12380ee8abf21242af45d98b92171c2408c368adf1114490455f90321d3448e4539942a171a0e3c4ff038d14d629085b08a1b22cc116873d174d12de553859710bd097612e81b7130112362eb873f0296097a239cc171571103627485788787003400286f686b705545b984c086732c4c37e430782ea1bd2173c59713c50a6e0a585e1040d08a64c38a4d073610dc56b42078a42143434941e982ae00da0e1c5ff0d2e0f520dfc4f3096e133a0c2c4730c0e1aba077c5270af5028638e88e30b462fec4bc40918a362cba01bc51d0fcd002600488990b2e02444498037028616cc17e8789013a1d8c42d8761105a22144bd81570f461eec02684e9048206ac3fd81610fb20aec61488e50c9e238c32885e50cca1c8c4c385ad1732265450685bb1552146c03f843703e22472004c0ef031622642cb80910f1216cc17e809d086200243f982b501421f640c288e30e3a189c4bc8a0d0996026422f841510dd061615a8ace814300243f982b5110a03bc0c588431132024444987890b660bf404e843110b61d8441682610a72157c1e1886e801303bc01b888502ae1eec2d982fd0f12027410380a1001222343c480ef0fb222642cb85b305fa0274218848d0cca1c3c18180e50b5900263c485b305fa027401b814301de22140ab87bb0122224c12080a10fb2081c44c81e9001206fc0c2822908922bf452681c30e1e058447188f684531e242d982fd013a10c41fa4185830a0cec1d381e483d316cc17e8789013a22640778207006e22140ab87bb0122224c263859703d2112422c845b149a25cc3878525038228cc28041e98f120d2c2d982fd013a00dc0a180ef110a055c3dd809111260904050820708621d8c1fa818504521bd419d871f06fe0f6c1d381e903ca0a6c0de89d51212245a114c7890b660bf404e843107ea1f640488893006e055c3dd82411132050c3b1885b0ec220b40218339060e0794173822903550c1e0038431038206f4005890901a6267405780bc85cf140c2b78b21021a12ba114c161031223dc47281eb0c9e045408788b503a10286218828510462f443b1890901420c1a103c7890b660bf404e8431055a0aec44b87d881df00dc4bd87a2812302442ac803702861e2442d8761105a226410387a3009a22145fc8535130e223407784e712b21f62103c97b006d024601b888502ae1eec4bd87a3108615643c4885b0ec220b444c8bf90a6a261c446870f0e2a1c7434280ef0fb214e4048886f0fe60ad411440ef92321c6a056c4e9132204ea01bc85b0ec220b444c8597006e1f6415d80ac806f00dc0778789050a013444c85b305fa02742188763110a17641ad88db05ce081c5bd834c85cf13a43c485b305fa0274218876305ce10321adc35b113110363c48285031616cc17e840d013917663c48285031616cc17e809d055a103631e89d3112614d444640ef8f4622642cb885b0ec220b4656871b0e4a261c2d68b49073622145cc8b35118a19a456682e9165e247450680ef06050ba611189d6815b094c46a86450c822314227845711c61c74334871511ee2bc450685bb0606261c0fc80f909e602b2173c28505d20b9c4c8890900ea011c50780c2806f103444c859710b61d844168885006e1f6412988d50c8a1904462844f08ae238c38e86690e2a23dc5788a0d0b760c0c5cc81f901f202b608a891c806f22142068037108622643c485b305fa027442d8761105a098429c886f015a157c1adc89317f21e9c4c340ad8b2e0cfc1ad844f08ae02b45cc8b350c82231438e8669141a2eb4180830300fe294a29ccb910156316c1a5440d90860ab401b878905761f644e1886f050a274c446833f11321d8c42d8761105a22141ad844f08ae02b45cc8b2f00ee) (q (ReplayFast.packedGroup 6 0x1e14056843110ed0256440888f055622341ee8841111e02543f8859d04aa1e1442a8759161a1f542c688bf191a1c2437f850910d6192c46b814f09762a721eec785015a21dc218888f012a1fc42ce83dd009a223458687d517020d3446d888b08bb143c45f43dd911e0aae40887a081a7147422e4095911e20941ee82ad012a1f54175889116c2002204ac09507ba0bf41558785015a21dc3ad888d0862034c445889717121c7c085889112de02b443b8785024a1d6c53483e70d1220cc51f85c308f6295462143dd87ba1f544468855104a1d6444b858d134a1c245f288d316860ba415c8b76912f220445e888f10aa20943ac895d0d6f2e645a488d50d6e053c51943dd8f0a02b443b889707ba1e8244bc88f10232b6c446471f90aa20943ac8cb28db727bc44043dd88621e14056889710ed0a860ab89a4812b02543dc888f11020a7e0ab851d1421034e571888e812b223c3c280ad10ee20943ad80d3012a0ab4218845b111a2db44b7812507ba12ba04ac88f0f0a02b443b875b0862116c5338c310db61c7c14e829f111a06f404a8adb121201d405e80470f41034e4468785015a21dc2188a5911162e7440888e50542034c22c8125095d23963c280ad10ee10c4447875b055a042c5348b73024a12bc22c8c43147e224457888e490232e744468785015a21dc2188a591116223c412875b07ce163406982ad12de08a444840d3815a21dc3ad82a101a6111452480748543310c40881c105412e764468785015a21dc2188a591116223c5c4858d0dfe17945ce84a9089211642d68c4317de2bc25cec785015a21dc3ad8bdb12112e2605688770f0a10c43448b73911e20943ad82ad12de2db64488b6184521632344c1250d112966447888d0f0a02b443b8855104a1d6c3ac858d0e121bfc52988d30c9617943ea850710ca2d244b8868d125a242452782ad0f420a7c52c852d188615bc22c84a894d71c2437f864b126229aa5abc5d7193104c637e87090cae1c74325813111ad2d5602680ab051e24e463b4b538b462972590c41d18152c4e12f8af58b4604c2535c8ff02ae144c5354ae390aa20943ac8a530b19297e1e782270ad127be445850f13dd02b6056888c944b011c33949ef8f422ffc50840ad9102223c056888b13ab143c22a88a1917a16c205acc77016a24e2337c225171518760a889a4890f013414381b0851f10b451240c7863a0c5c12182d6815b220405687a102aa031c3f8825504be22d437f8c00818f031c403828f054a223c3dc88810a3a115405687a102aa11764f785e712010a3e243845d018e201c3ad898d05b208ec1478316890f031c403875b08ba2b143c2445d8f0a220405687a1018e201c14187d50c362232189c287158902b6056888c851f31dc3c240ad815a223a0eec95d125102b605687d504a6031c403824b11021d6c22a878514020a1c3dc88bd13fe1fc41528ac4815b1e1406388070502092c3ad828f05c228c416e82df0fce011c189884109d22f543a280ad03ba0c72189c0c7100e0a3c170889105aa1fc42d182550eb628c403b82ad0ab221543ac888d0842162c37e86570e3a0a4c16380f514be16ea147c0c7100e32244488313051e2232189c75b018e201c140824b009a13a40d8813b0c2e31dc18981dd0e8a11720eec1dd0036057a22ec75b18ee01d4167c0a701750a3e44088410696080406382610ab2215441287590b161bf437f87070d461c7449885e50d7e3234435828f15c6119c5e5896d15ce2fac167811101ee1264450839112a632441a88486871f095414c40c7818e22321c6cb3f071d031e17e848b071a22443c2858d0dfe179406387f1051f27fc44740c78cde2e2c46781ef02321174063858d0e0e1afc384864b104a1d6414787a1149e2de422a888e851f1f5414787590ce6323403b886b1646240c447445d883a21ac06387d50f0a32341ecc7a115b6223a063c3d90cde031a1ecc2fd09160e362d98af4818f031c44840cd916e164a063cafb04a6223c5c58455119e031c5008880818f1d644128855111e2c3408c80cd083a21ac15b82ad0f0a115412982610ab21ee45898b21071a2b6c0a187a11166097c0ae815b00f2192436d85eb018e27521c6c7b90842210420c888f0f0a083c2ac848b10aa1d6456d87a1116613a4026807703560e340f2861d06de0fd41ec845c819b11542c787090dfe1c1c32585ed0bca1afc5a480cc94a71bfc2f2870911a6294a48fc5a3123d2cc62ce85970fe20b6c4484b2f863a0c5c16f8936942f0a140ba8a170ce52c861568c56962714942938c5718852c362c680df8b3a0abc12c80de921b0a5448685aa95fb143c5084af5813a1e12579cb87111522ee4c388bb180111b62cb8a4d08da1c3a578c89115c7165c4474adb91022154412875917fe163438486ff0c96179459a49bb926217944dd4ad9917616c256bc4e30a8a15d2567c1510a2e097c2c088be933b013427381ac8d6f16c428e85ad0b321ada241c411133a120c04e4ac984aa168c3794605842a089c3024ac7814a105a4acc45512b125264a48ae0958b0c7418a812305ad213e2d18295130203244274ab582460c72553c4b103d1252628e8948953b24c454e8618809f013c06247cd8f9a2fda54ec3ef15de2d9c54e48e9979223a44c5409f84da09a407b809e82630b1c4c085bb09f6) (ReplayFast.packedGroup 6 0x1c2437f864b0bca2e32472c1fb0a81237622488a08047147401148db850e281245dc5970b750b7616e88b7823a1d8a458c347158d22b609885c4912f0f0c15a48818786220437640d78146035a427c12314c1097612e884e91232e040188b90911f2dbc32d488d8962163437e870911ce234c325888b03a20ac45ba830091170acc08783029103092c3dc8047050e06bc13988cc85bb215418a82dd102121de3dc831a90d70a0c539485585060c5c18e824f0f711cce15680990e151ca614286ec86bb0a140be8732848f029c03a400d801a0d72102c2050e52091a420c6a311ce2b4a1d6c16b04a609b452380f71352309c0f7807b0759207e063881f023a1fc2124c249144114a60e68528800b00145974833800a2d5205ac0050169031e00280c68627001418947e7800a1f9a417c005142920960028920857b001415e481f800a2b12301c0050c051c460028710903700144a34689800a1a22408c00518ed201e0028c6e8c4f00143134553800a154a3ffc005126d13be00284ee89cb001427247fb800a264206ac00501a91fc600288b0865300141944387800a0e1a3f4c00512850e26002838886fb00141be47d5800a206a3dcc005146107fe00281fe8f4300145134785800a25ba373c0050dcd1dae002895e8ecf00145344763800a26323adc00513410b5e00282d680eb001403a47598e121bfc32585e5091a1c4a3abc5930e9f115456c474b81560a0c05f446b88d62aa424a4741884e1042025c4e907ca012a39dc3c309b9131e2a782e30b9508162638204812b2b5c04a4737938a0252399c99d01291cb661980948e53131c54546af8d5e025238fcb7d01291bb64e980948d171a2c04a46db898e3292344cb930129198641780948c4f319404a461f987e025230acc51012917665af80948aa729f404a455198aa02522a6c81f0129152e5cf80948a8b198404a44ef96f60252276c7e9012913ae5b2809489cf255c04a44e593360252271cacb01291386509809489bf290404a44dd931e025226dca03012906060c0809482f705ec04a417782ee02520bfc17f01290d1e1a3809489b3153404a44178aa202521ecc545012905f60be80948787139404a438d89ce02521a6c4c709dd0d2e27180948313131c0c442d989c2025215ac4dd01290aae26d80948537137c04a428989b202520c3c4c70aa504c62a58094815b131c1a64071898e061a037c4c709d900ce26384ea8063131c1a5402f915a0252002c0050ec5008e12988ff02ae2372007c151173500160188261001e0bf40198729000a163c384864b08621fec144818b0dfe17943a0874b004601c43b3402d86320c5c11e828a801f1cec002802d005e1ca421888fa801b03ac18140058ece00c401982530b1e1c24325825f001e001400686fb00de053c3ab406f806200cc2c787090c96094c12f86ff0bca2d2422a85b1015a16b42cc87410e96008c0378158815b1d043a58023053501be51d8756806700cc0078005005e003420c806f0df6107420b874e80df003c1e1876700621d043a5802300de062c2c687090dfe192c2f280718d6e1d5a037c06f0062106413082890ff501be20c802d005e23ea034c2b50b461bf438488d30cae095460840318ece01a439d806f0e6600c4017807104ea0ab4170876b0e9e00b401780ad0176003c002800d024e1f3437d40718e66003c14183c280d3003c1e187630ece00c4399802f00d201bc3a7859d005a003c002800d00e21bec2c986fd0e12234c32588d7028604c43968285034e1ffc13a413184aa195c07487410e96008c1c6407180d21ccc21880710e5a0a143fd40718b1a1c243258b950ead01be155873280d31ccc038806f00d204c439b42ab8066003c5c883c28263003c1e1802f006231343b5800f001a001413f82d50dda002413d87410e96008c1428cb30e5902b600783c2812b22341ec813111161e140568877012a201c09382d9055626641f3888f0eb6062c143824b06360ab45988a3105ae1b9c3ea87f11122189c47e42d9812a201c05688770262222c44782ab0f0a049c22484590bb21e84143824b05b20c6c05f87d5055a2cc404c85ad13261c2a2ecc0ad10ee1e1404a8807024e04c44458449111e163438486ff0c9617944bb8a4d1296240444887f10f72091452142d9812a201c05688770f0a049c125828706361d6c2ec82df191a28c424486888263223c098881105b21f54129858d0dfa1c2437f88e30c96179412f861517fe1e8230ac14304a60aac05688770f0a025440381270eb6062c143882b034e1c7c05f80470a2e143c04c807504da07ac097861f02e50b6644781311022156405688770f0a02544038127050629cc4488af3110104c60988449111e025440380ad10ee163437f85e5129629343f88615112104c644782ab015a21dc3c28095100e049c4128759106622442cb82d90fe2095436d88410faa0b140988c0090830aac05688770f0a0254403812705061f8236dc88f015a21dc04a88070f0a049c15588331082224216cc0ad10ee02544038785024e0aac41988910ab2223c16c86db0f72210628b88ba8db7223c05688770f0a02544038127054a205c36d4833890212a2408c095100e1d6c49b88b10f420f743dc471f815a21dc3c28095100e049c2d58b3106350f762c688b7159d042608480be8557))) (q (ReplayFast.packedGroup 6 0x4a416b453f8dbe14fa48ec39b09e61772461c58d103a1c2243dc129024221ea33ac3310cea0dd2076c30901da145c37f87050bca1a542b281fb10b522ce22d84590ddd033606688d68d0b175c1b9406180c21a1242cc06110b10ee603083b886270184189400d80c2003212ec06104b92236030888c875b01841d648b180c2294a43fc06116ad1d66030875890c701844a8460580c2181242fc061154106fe03081be8ba301842e8485b80c2275a42bc061125902460308090840f0184103485580c2230a286c0610a19070e03081c28f3301843cc45d380c2174a0e8c06103a11a76030869c90a3018445947c780c21f1a309c0610c25059e03081669093018458d483980c2326a40ec06119591ebe0308a768f2f018464c422b80c208aa390c06117b91c4e0308b668db3018459a46a180c22d1a349c06116a11a360308b408c77018431d461f80c22bba304c06115bd18060308a908bff018455845df80c224722eec0610db10de603083788bb301842ee455f80c21a8225bc0610d250ece030860887630184300406780c2019a1d7c0610bfd0dd6030868c86e701842ef415980c205621b8c0610e250cce1ed84ae84a301cc12842dd85ba2152132c58504ca27920c6c12100e901963ad84a480c70b9424085ca80c3216c428885f00c20ccc42b406186ea0184032806306e20dcc0c683af083a157c2108839103a0d2c2a283b10262218a1d7c84903190cce28783ae831b216c42f88510766063440e83331072215c1f0834b0c3e1e5c2ec84df0af6218c2818597096e305439045d9848217643d7461f831a20e41f0881d10be05541d888630c3e140c50845d990be1fec2408863129e258c25b43b5824e02fa1d9c81d10be0ecc1da877b11620d2c1f084a5013a112422c85d9143e0f640ff85730b96140c431859710fe12da3bdc3db08b612921dac4310ef50ece42b833386660ebe1da83af0766163442d4741868e1d02047c4a9011e12924a1c47f15a124361f0857a9163063441c488186da0dac1cf800a90fb12942578101025221ee03a876309b215e243ac435024e12ba069c15101a5213e2ce890c858f168c16340f58b4603d2426c0ed1369188601486209067144c5cb46fb850e1bea409c28711010b7614182dc8a730bac29c47e789d221323e5c287109d1d1e21688b08493048c1244663850620ca002c281000912b603687e6891710cc61d412b891604aa1f5c48b07d50fb624583ec87d3122c1f444858916121204ec4ad0139129e253809c895712ac04e44a989520272252c4a5013912be257809c824b049404e41298252027208fc11f01390486090809c88f311e404e445988b20272093c12701391096212809c885710ac04e4435886a02721f3c3e70139128e251809c87c70f8c04e43e187c20272250c4a10139127e24f809c8903120404e447b88f6027223fc47f01390f6e1ed809c88b7116c04e43d787ae027224ec49d013910c6218809c885f10bc04e45d9802a004c005866289b7092c18c43b38e02158a14dc3470535063642d818d0b1a1c1434a8abb06672144287885e831b0ccc04e818d0f2e0d3c40e885707860ecc43185d90692136a1d9c85b07632f0425b433386661c1c35f885b084221d2199c9b310b506361a783b1075e1dec43d87cb06b2216c2c886fd0e3a1a8c40983710e8e0ecc1d884b710c6212404e8431031a10142c3887d02aa051c199487d93b6216a424c85b0b221c1c35f88748f97216c3bd834f0832108420f809d0b1a1bf438e818d096e218a0c6c85b0b1a1c1434a87090c961bf4471884908fe105404c80ab0f96094c385826d055a21f442b818d155d21f623f894290f7216c34387070b19207640e885a90f32c2c54985b890eb0ecc1d7849301ca2ab240fc81f10cf288c610481d903a12c4428484d8496236a40ec81d104f239c47e481f883e22ba40ec3b1076a133a3cecaad16f211445a247518782114424d409d8ea22074426887d013a1e7443a887b07721632401c2a5103d1fb64d3835315050ee638486ff0c9617941dc47d18a1e1ed60aa8a108f0308fc11880748df720440bc89c112711ade4ae88d6813b21d443e809d0fda213440e875110f60c4e2ce88bf0b1a146c28487090dfe192c2f288d7169230b204ec09d10061ed4152823d06261e02322c65711c60964134829302c206cc106420584aa16744a586450e1e238c32b871d14b9027617e8781013a21f435b8879128e1ed4426881d0ea221ec2c68a530fa20a14175896b104615545e8896f02fa029c3398bbd0df6209c102483d850a25ba006c2530b1a269437e870911c6234c006826a8d6f1e0443a883d050a1f4443e887b0316213440e87510b1a1c2437f864b0bca1ada371c6e30a8120f643d82fd0f0202743da8241128e26344af883d131e1f441758555138e1ca40b0860710cd263e2c686ff0bca1c24325887d0316213440e87510d6d263617e8781013a251c3da814302b6057437d896f134a1f424b7c0a312d5251e43d858d0dfe17944a3887a92bf13a45d149478fda21d412a894692af26f40f249478fda21f45a4859d0b5a16ac1cd884d103a2e64346881d0ea225745b449438822172c0188130926f011c0d84921824613922a9c38d009a154a357c2850d5e189c02683488f6b1ed443e829f10e924262978a8891f7) (q (ReplayFast.packedGroup 6 0x4f4168810305c21a3a081c0b5050a24ac331834f071200140a1826103160e1c09188110f7207ac49c820d0a5e061c1c58103071e222443487ef0b4610746548ae6871f12c44a286c31262239c37f84cf09a2162c0b8841d0cf90e1e142836085a30a141f4401f815a007c219848b07d21f2c1b383a107d9006e2ab8389006200140cd81a3050a2e4431e801b08fa0b441c386c105c209d405382e1050a172418d8485024d0b461c4803117221974002812d02b600cc2ac8c8b0ed220d43df8889071e0b443fb438f800a066c1428bd285a30e2425880b5083e0cfc002814305fa09840c5825505a21b0c4a2898b065e142c0ce885501321622168c25509620cfc32b88e71792133c0fc81710c46197c36f85410b4a06e4149838f01e60b4232ecc8b10e511f600d863d071200c45c88557000a11f4370815b0f6621a4553887088fb0a141f480b507120a144cd401b8aae0a140ce83e9071200c41008099000a00cc6458b9103360a14344887305ba006c187827680370e246458005111212c419f815d0f7e20d42ac801b03460a140c5831b055a1ee416a807708fa1fdc1df82550b121a0c34885a50372142c1498c1d11b21972348c33f06ea157c2fa86dd00720d7c3408841162a07e42a04683865e147c34145898b4e0fbc2c44689871202d4002815d00622e44142899b10d21ecc5538a9887d3049c1f4463d814606722abc389016a322c4238031172220ec002819b050a2f4c3f283bd0aae1ab434782ad0f721f2c20c86890861155e00283891916211c41f815d0f5a2a9c42240b5816a210c2198556833b0a1449c819c8a7b0134142892a816b0a1405a80ab127206640cec811017502d61c482610316067404c80a3014e1ffc2ab8419016a20b4437833f110a12c4218863d0dea04b4435889b08ce254c58286a70d22133c29e86208c7b18f4645889a8c7b00140ae87bb0aae0e240ce8099083221bc4428431067e254c35289310c7a22622abc713080e048c2ab4713808e155e3dc876a880f0a14062419d9272204414280bb033300141428199008e1ee413a4005850a101c2ab80bb000a101c1428047033a21da37dc04d086a030a344c58b14c62a1a2abc00502f2155a002c407000a0a1438987ff061a09f22abc0a704e6268c03a4407880e1bea2a9c28506362dfc3ff4389850a05f434483890aa6069a1c4c3890aa7011c272438989ca048c1c4815b14460aa400243e9886203121c4c17d050a26dc39482e104f6028c272812300da1a2440985530712006c23e80c50efa155c1c083e908611df60be855087130e242ab85508e270a140d386fb0ba7011c43b459588621f2a1ccc59511290d661cc839306b116fe092811f00e91656414875d110614ce14f84cd8b1a1bfc2f283918b1a1c2432583910db113261dc858c8927049403a42f58b8a17243d0878504160bd21e7c21f04220dca1e3c79702cd0e460a789ef0e250a6e0f6885082ef05dc14d42cd813227d207fc0ff00e90b2e21783e1095d09be21a8a5a84c70aec114423b87c215ca05bc41d0f26094c20e858f0e12192c13782c50576202c3fa80b7099a0a943de88ff110d02de13782bb1016124c1308253083a163c37e88e3157a1c1c35f87090c96123c38e88e70d460b2c1668467021a204424a83910932113412f814304c6225411d83cf016e0f1c3d2828712be211419f89e504ce254a1e7c8950286132411d8287078605ec0d4426388ce0f3c131884915cd133613782bb1016124c129841d0b1e1c2432582ad04be0c5c14384c999261e92249c41d0f261e2a203c237102102de1378467083a02da136c14317350206040849484c714cc5968a5108a6124a05bc16b0b2a1bf437f88e30d46239c1e380b70b0e098c20340b7816e09b21e3c71d0d46119c2c183c7080902de3be80b6878f15f42648ae686c3013421980c484df10746518467083a0fdc47186a30e3a09bc4dc88a512da16fc4bf809b0afe16842cf82690b1e10140fc8707099a1a1c35f83c7092620541d78917109217c41cb83610ba600e240ac467083a1c744b6858f0e0e1afc2d088e304de0fdc35189b90b7e167c452809b12fe09a40fc857f080a13341e38814810302042494a33824e0c6a518c009144f0aec00640619422142445a85e504be1cfc0304537842e14da511c28102fa2f4a2f3c5e7161528561568a469427108446449d78ed2275c5088a05829e1c4e2c688bf0dfe15f42cc859b1262179425e85b1072e1c4c50549d7853e20d43b4850f0a12146c4eb88350ed2280e2c689ff8e121bfc32585e50db127be28d85090a1e275e2c686ff0bca2d2442c49d383f2188227ac4f509e60ce24e3c51d0b61156e1df855b163d271627483e106dd0a3e14780ab095a24ea4e0c3c302fa13aa4dec15716d526d657d8b3f06e6084c15b830093572f941b949a78b8e0f9c3d0433998420cfc19c49a18a8e2b44240898e933b0f841b340ed8b1a1c2446980ed060122b623d88ac926f24dc03a499b883e119c1e9499982d6181a314c1910c522f224c9c0cb10a926461a4828885670acc57c4861826219820f3c86103cd263e3b38576931b0484094807486db0f841b6496387ce02724a8c0a717c122f645e89fe928f2c640d3490d89d22432496c7fb0af1130e46a8647118a236438a89ab0985031e15280c7062a) (ReplayFast.packedGroup 6 0x210c1568419086204343368455113100863d180b51012002444d86730f4600cc08f884300861eec14281a302fa069c442808d010a144c02180b510120a1401e802108620cb40ab89350ea5068e3d18033023e210c3dd81a3016a2024045888483471e8c1428125086200f208fc0b51012002444d867300360fdc1ae80ad00860a1402bc433066e2ccc01e40338f460a140d182730dea010c0ae819d006610cc19b80fd0042015c03a403f8482257a019c8851086010c05a88090012226c142801b006625ac2aa82eb023e02640b0817d160a117c2e44033807e068c05a88090012226c019823f0ce500ce142804302ba06740d3818702fa00cc0e58b3700e9072e02b82a7039509ce3d1803f016a2024004889b050a006c41e83bd0ce61fcc0b0817d024a09cc421888517921b3c429889884e714f43d1403f834602d4404800911360a1401f80a3119619ca0d1c0b51012002444d8285144a09ca01fc6f5007e1bd4021828504fa24fc0b0817d1086006c1fb80b5101209f41a48043023e080400d833f050a010c01e80bb0132068c420868084fb0a14021815d033a0b3c03a403f850a010c0ae819d007e01d42198b7e807f0a1411f8057176a28841b1803e84e700440ba893f0ce509363968131069607761a482d880df2514037832d1339047e14281dd021a049408f8075121606740a1815d049a09cc05186d10c9a0c7c2c689ff0df109ce62582ad0d3509361428075033a05740bc890b0012093462587a1077a1b02126c2850146029c03a890b033a057433986c083bb10c420341a388320a14035890b047e028c37a8057007e024c1968c808343049453040d98abe11d2061c04d086a0db2043c0cb0192177a025c2910b020a5a00dc01b08520edc00d402f805e006c0558285085626dc0bc817d009624ec03a86fb021600c4209404b808e0494061402f9386006e043828510d2012c196801b02ea28942aa87eb005e12c406c81dd10950366434802f050a021c00d81750aaa1fac12687b305a221b2017c01b02ea09343d98087050a2f0c3478869000a2004357886d044209ca00dc04b10d2021c0028801050a006c06c83bd144a0af40d3820f109621b4017827304ed03660be802f805e068a04bc559006500be025802f066e0ca2017c04b010e0a14051896f0ce6256c02381a106fe036404b401b80960cb44348087050a1ecc00d896f077a19cc3f5817d008e08fc25881a1005e07760a189408343001c495833a805f0e041d3805912ad006e3d9804b010e0a1451282bd0652006c0d38a710f021e8413e401b90d21ecc0438a25003621b40be84b102c2012c196802f10e2143c25e86c311ce313c53a402f82fa012c19688690fd621c4258850f0b3a2ba425e401b810e00144008285048221bc017895f0035066621883f48097012c43781a110da0f0c2748198834321a443781a10f66144c60f81dc85a3095460241dd83421ecc4378869010e0a140be855503ba1faa139c2ad0aa214bc31688f0834306840be824d810e0a141de8a250ce62f0c538890b0dc106862ac804b10de00cc02680051002021c142858d0e12234c339806b121606843708057007d022e3a98933179d012e025808b034721bc0ccc087000a006c40040cf93661c043a9408b86921372025c0870ce6012c436804d10d20a14067817d011606bc1b7823f10de106441987b2819f0134056843306d5012e04382850ce6209402580ad02f9021e002880110e6002404384190bc610c2043c005100221cc00488730b1a01a43f582850332028c29680c1010e033a0ccc8730b1a01a43f5870911a60a140cc80a703461b8402180c5095a2f4403a41a38b1a01a43f587090c96234c40c874d10461ecc0d1894d0606087c10882bf03a221a20d1c10d050a03140d1804700e9068e1428bd083330a140cc893d055a2f64181419998b21b8200dc891034616cc00d8a25027a0a142c686fd0e12239c469864b04be050c0cc8b01119e093410782ad0afa069c0b08a6e83332894142843101fa0662126c5b3003604f4339858d0e12192c12f8143049a1fac40c874d00ee2234434424d850a25ac053819908420eec43841a3850a161412a87eb0aaa0584627882709a10666512843103320e640028285018a0434092894d00ea06745d44199850a1fec0cc86e10086069c06281790925041619f841f18421bf435183250d46210458a840903f218842c3812f13b5006e09e82850146006c339858d0dfa1c24473864b0346033c3fb88d7106a1da40518005050a09840c58891012e21cc1188161025e09d4310810503d60bda118c9e5179212e42e741a3803619cc051828503461fdc067c0cf012d068e00d86730b1a1c2432589291111006e0518285008e006c38488d30343028c1428279055a32ba067c0cf12d201d20cec23111c1066650b824d0ce504f641f880f0e86163437f85e5027a0e44422413d8b1a1bfc49887090c9604f20c3c043176504f60ab89bd04be2f144c5401b984a0302002c2850036066400281a10162174a081c7b9003f0f9c257401b8036185c142819d014e1ffc03a81af04e6268a00dc389000a0a1400d866309d202b400f84331256040c1b3813d0f961ee41f6868f06f904f61c48663015a10cc1b3812707c61ee42a94103850a24ac27480050336068c19682bd025a))))) (q (q (q (ReplayFast.packedGroup 6 0x192c06181570169101e39387750a65100651a82b087db11fc2e543e986961512160c597117e00220f9c0690b19012e16088e30cae23dc0f9804a87cb15a40f8856287170f841c542a5848a0a9418c43e387aa110c04e43d587c221d21dbc3d912e5090e12985fa83cf090c049831103cd03c6078869286570054005801306550ed609d8188876711a465f42078602087c5ac83b31692081c42e84b687230cfc20f857d0afe292c4f2438f86060c2415c869c871716fc04e4389883a164c16887090dfe234c2f283878ebe0e0630984510a690df62c1881e851f02ac1418be115820a3c02487b886ef0964162898086db2fac04083b086c7238c47384d509a614bc55988a886bf143c50d4351848a0ac218ec547134e08da15fc20f043a0c64135c2a50561099622a8b0e846f14944d0405580aa17f425b41d388aa046448d40ef81de0ac20e1c2870386204417182370629070e18b831d05ca1ffa0a6c2a50fe900e606184b1043208841088039029a074c61086ff126212f42588c210dfa239c3ee8bc90e0e1a1c35188e3067e107c190832f06c609941af81c306a20f5407d80f9139a1a62132c4b1083e308437e86a311ce0c845e48363067e133c4718025057e0d44135829704ca1022135c5870802175c13582b906e50d4619f841f0816175c04d8372857f00941978321083e187c15f8aed10ce22ba15fc0250bad00e61b682bf0422086419f841f0962308437e86ff0e0e1a8c47389310d0e1f744c5835f0072142c19783210be617d41a88aed07de22ba1b6c4b1098224c437f8c20857f030c110832f07aa1a5c33886990642084419f84b118421bf437f88e70e3a24c43ee84cf1316070c28583510a8211bc2d082bf0b790d762128410805f1e443e2802f0ee90d46285851f0abd030e210858b0e12234c06188ce819f006c5c8879a81872c0410881190842162c38488d3191e0d7419783210e0e1afc37f89310dfa239c06784b101860ddc64b8afb01f612641a88a81099e0db44c5850b0abe1b74472436d829a1882061c4210b161c1c35f86fd11ce12c41b580c306d90dde25884210b161bf447387dd06ba0c845808211043e0dcc19786ff1262177c285898b029a175a1b6c351099d0dae1b6849a826f118c58b40c38842162c38386bf06fa0ddc25886fd11ce1f741c0862306d61e9c2db85b50576125424c843906a21bcc540813701850dae210858b0e0e1afc37e88e7096211941b58495093210ec21c83510de604dc54043818dbe18042a0437d979a0f2c1b6c43709310dae07d82b909320d440614363867e274c267435d896210842c586ff1262055c260435983f62032192c0c3190617dc31240a1884a02820eec48d10c505fe0bf84e303b90c1e00c87d8860b05ec46d42f784b20b142d18295088e247a169c435024e0312168c59b08962322167c58d0a1e1bfc45f893116790ac639787bb0f6e1ef43d584cc854f1d3c2c7429789f213da148c8e711c6229c0b782b7115109f615c826a84e700ec0ca423f8b1a1c24100c64b11a61e644f48c6d057207420e5cb5d128906de1e4856303e20d7c5b1818f007217c41d7809b05a5068e25e8ad50962150a0cdc3590bb90636458858c82ef2d4c46b41758b32166c1ba41718aca158c041822a82bf163438486ff0c9605062f288651692293c28383748273131c4c684aa823f1d8c2bb40c3899e134c0fc8170816b097c5b58bc51675028e4e98338812f0ac40e8408d871a05da042c16b13e900f621883b4806700cc0c6831a806704a418d402185520c5200cc7890f460084449801902fa0f0c046401980661e8c05a88090042224c004889b00360fdc14280ad007a210c02684e9011a05e400c806b0ce5006627487fb103601d400c892e807b1e8c0198085007a006c1fb80ad110a1eec3f98761105a080419f809702c22f24369869f08c22f2436789310daa12c40ab8255183a147c28584b70bc206dc09c40978f460a1405a88090012226c00d83f7015a00cc01080850402224c01e88850f761fcc3b0867304f609dc03b804701320ab44258143012e147444c409784aa0cfc4748c1d0d86195c3518b150812102c0fc857f08d228dc3d3408d816a2024004889b050a23e4339408b89d2030a042c0b51012002444d82850ce610c40d0403d816a2024004889b050a25bc2aa817511360bac2e4856f0a7100661f28018804300cc3dd87a3016a2024004889b00360fdc14282210042050c01e8555010a05840be819b110a02b45e785130d8e23a4375884314fe006201ec033004200f4008800702bd00f63d180b51012002444d8673008e00cc3dd8021050a221401e86f50116031404684310e520ab405a8809012e08843a989110de1022e05a88090012226c33980470442006c1fb8285021a0494045817d0e52180c156838d060a210c33586950ea5022e09280ad0116015c421408d811a025e2198842811b022c218403d816a2024142868f055a1eec44285130fe609540a182211132167442780e11171008601987a3004200f2042c0b51012002444d828512de0c1c2aa403d816a2024004889b0ce6011c142803d034e0ef404686f506c202d4404800911360a145db855500360fdc3398047035a1aa404b8615028100f605a88090012226c33980470f760a140ba86f5014624ac13c80c10176) (q (ReplayFast.packedGroup 6 0xf6c44c8bbd0fe6303c281851d0aee08d422d8064839b073417a80dd12e60f6c3c485650812226401183ff046e01cc2a78534846f116c24541cd85ea03744b98565081208dc126864111c6073447b424d961619443d183ff0a5908de2b281d788120ab427340dd8aca10242a380dd0fb2075c3d18ad109021fec11b83c309be264211bc5650812295c56884810ec21e2443780dd0fb2075c3d184f1105a1564056808b10860c7411b846107ce152403a41d788122c2c32088e314ae0ab447b83fb039b058412640dd8aca10242a38899101200645de81cd14ae05543f9851d04320ab44948a6d0c8e231431b866903ae037417f42f58aca102417a84310f110bd622c847b05e916ee4ec8734891710c4245406587b6019419945498a9228322dcc127147916d61418c348b53190432b83768b4b092c48645a18966142c25f408785260a540da80868b3f107c4ee42f58952023c17a4197832e1e922c4c7db13ee1e922c2c33f1081160e37f85e516922d64498851d138e16ac22b857d0cea12f22b7c763146513b622c86b489bf0f8426f44838cce22d43284347915a1022046c42d009a13a42768347011a120c440456789621cea29fcbeb0a7d0de61bc86328acb0024404455d8cd21c54636886510b60ae442b4557813202fa2aac2ad0dd9041604c81048a332f44123c5bf018a02fc0238246870717541c144098812226a0a0c8b502811026204889c82a308740a8851888fb1254135847d102110264eb888884432e5439a41fb83f615940f681ef11ed03b611080ec81b30364204408d871a013404687470fd1154e2cb852f09b216ec15680328aa3049c24a43d7848224320a3c14704ae276a07cc3d7095d036607c80d88a9b003c48c898a8a7b08f4063453b8a1e27b44f1453992421252015c02b15061d521aacb59091a1e720eec1dd16b212341aa86a088f3109422c847909522634208803109c113ce15c82b704a62144479863a898314bc15a427d813609f2027c007009d101600d87ce876b140c60787f286c714743da416589621f7419f8bc9099e0594279861e86af12bc0ff8576863b0cfc25885b30ca219044738363099e05b40b786e284470cfc0aa84b1179218a447489af0daa1b3c36982230426146c284864b12621a7c12f84c10b0e1cfc1ab8aed080906be1da81ae85631c9c3988739000a1caa152c2a50561079e0f382b0839b0c741584187830e0ac2010c1cd004105360a682b0833b0674158403f807e0ac229ac98f056108de11b82b0818f031c158452d90c20ac2128c1cd04a114ae3c082b08a4f1a2c15845258a9a0ac2290c661056100b601682b08a2b07343d441d983b20ac2283c7110561071e0e681c689f32f1c15844f794ce0ac226ec1cd1509135640b82b0899b1fc415844ad90460ac224ac7d50561124e3b382b088fb25c41584235846a0ac2119c233056101760e6805c8383070415841e183c20ac20edc1db056111a60e6852a847b08f415841c5839a07120f2c1e50561016602c82b08553073415444618a4a0ac21ffc5270561077e0ef82b082bb0574158415b82b60ac2120c24105610f4616a86da87731d642c643af90060ac21aac521091a05d2193c399112509ce1438073023a201a0dec1bd056109160a789f083f707e40fd88f682b31f1439882450fb61f4c2c686ff0bca0a7c22a8a030b5216c45a4814f02b109163ed858d0fa608be3e28731077102d638486ff0c9624c405a42278e8e0d1c026838d011a01143f4421b80361e6c1478794832b1f0c00d878e831f167c561407d86460c9c269403b843a086c3d3400f84a6003c1fb816b04c217bc2c68abd0dfa239c44f8244801f1634007862f02d600ec0ca8215044e064c23485ef0dfa239c44f84d5120a00ac07b89aa807718bc007822f02d600ec2c686fd0e0a239c34a84d500fa159c1aa82730bf227aa01dc03b001e08940c7880b001e0874158803b075e1adc0a643af88c208bc093820f148a11a201dc00f045e05ac2c685ef08d21bf4384870511ce18c434a890f09aa24142c2802b01ee0ffc1e886050c1e00ec19f809e807711a42f7816b0b1a1bf4473890501ee1c1434a807d09aa00ac11787090c620f4410a83af0be200ea1e8c07d0aca159c28a835507a217e4139407d844e01f21ffc16b001e163437e88e709aa00ac3848631032a085423485ef120a03dc11383730326227c5f2400f91fa124c007874d103205ac47188e7048b243c25c825315ed003e129816b048a0ac424a800e848b12b40b5847d048a1d0c1d6883e848b094c0b5826111fa238c47383ff13ea291c55e889f121e16e407b82ad0afa09142c886ff0bca1c2415b85ad01ca059a122c22f08c220144938245054a222429d87ee848b0f8440283d5048a116422d8a3f18d512b60b5847d0eba0eb44414495920219041ffc8e311ce27d41ff84d4892705ac3b2887108fa221c1d6c5b902aa1b5432a86310759122e2df833288fb0cfc5ad8c2088eb05541d6422f8bde05ac47e88e7045e10744878585084213541a0867f08df184404f44698bde209c455422f8b1e1bf4473890f0afa16e41dd888680cf019c117446588b62ae2230c8790f050ad60b082b4888f15743b943838be600ec1d8838313f110ee390821706e5025e4458096886f0f841a5887a8827163437f89310e12) (ReplayFast.packedGroup 6 0x140c02e80890b8e2554443408981a60f842bc820f055610240b081fd093a120403a808906de0cb423085030b8e221c0a983ec80bb170c281844900ba16cc45087a480bb034c1f085790b860d3c056805d01160bc202ec3e10eda103424084df03fe10bc04e40138b86140c224801311421e2a009c0d3069602b42748571001611842e183e1069e0eac281843505e2017420480150942120400942f18f4a1e7c3c885830b1901764aa801d8c3a1f4a00ac2f109cd004e03a8745151e007402e400b8b86034c1d58c6b00160d2c27486b50a0630ba005c0150026002c194832b07c20d940fcc43518e104be221840881b311644e540d38b860eac281845901b2034c4228ab909f2221c27e81530b8a21c420f8be30b220b6437e87090dfe10240b086a30c6224c422f8193151a13141a98a0681a7036409780d3075611a427e85030892102416684dd145e21a2069c12f01b2112406984490b86140c0fc883e825f036422c83ab08c231ac4e585c307561164005801506560d7400986e1083e164437f8503089205544dd40d988b2170c1d58503089204bc23084f918d60cac00580150026272c35a835d063e1b8420f85910dfa1bfc35189310bca16bc2be857f0b32166c25e80d9026216ca097c5c30756140c224846909fa04bc443879f107e16cc018835d10d207e620f85a881b3107c19f832f01b2207a097c3ab08d213f427885c30a0615642e38765106221143d285b3006212c41ae8871083e181c19c89cf025e07e4371435d859a0d722e3c5c30a0623722e2c2cd0811170e44c8459110a31cc2818449171d16e63bb859088571e9400787da8493093416d80bb05520f9c0f0824881770b941718074808713a41f08922800f001c02180c5017610ac05745b387861024273849f021624b22d4cad90b1506a61e1817d03510b7e09382e10f720b7c1f3809d08861d2c244445385c213fa1b7c3e106960dba068c01301a229921cec3150632204414540538a3e114c029832f073907261a581c88abb04c444b4425884a0b3420a423b869608ea2a7c80b100a151e40487f90e721322298c1550bcd14ae17584e68a0f14c42b142d9882e102416c82cd069105ee0a181570a0e14ac0bd893685e70bcc27f440d8ff61032296c4610a69148e26384e68a2f14bc09884b1067103fe2638074811f102404784ff0952131c07f435789261404273820300ea0f9c1ab410187c20b2c27484a5020210e43fd89fb105d0bee2d982fa891316cc24444098b8a102227fc5c90811139e2e3840889bf172c20444818902102220bc41708110bb6176840885df0bbc20442e585ca1022171c2e308110bc6178840885e70bcc20442db85b61022170c2e10811131e2a784088927151c204413182621022235c5c308110bae1758408884f109c20a436d88d60db2048c09100110f4e20f83d2848b055c122403b83e200ea01cc21f00710abe12c82ae848f0a14123438b864219d202bc4350715010602080568917163c004447f93c2244c61041f583ea282223dc5cd081110e623d8408885b293c4da43ed8c5606421f1c71d0cae095458943cf85060a1c3ec8a2b0f450f1e21a83e1024e0f8a1dcc027005227d439842af855e09a21c3c64f11c617943328b4b070d0ed65d883ce874b052c15b887e86f31c2415c82b717ca0f1a0a0c66f0282199a18ec2ad00190c36535858c80ab2d245cc8be700a9061e12083c3030d07b60a7885481d70aec469864b0caa265418188d50e1623dc03f80eb03da04bc34242ff84b609a20e0c1c10a0104ce2ee85230b361b5c46485d7087204ca17ac59d04aa2a92169c5970de623f2166c47f081109fe2ce87ee844f22140e1ca1d0eaa20841dc40b78866089a01ec0050fa6070c442828705fa02dc41f8395124e0934441858d170a1bf428b803d11c61ccc26a424d849616e205bc1c30b6602da0e1c1c30811073645e87ee816f221400287d3009a0a1c169858d0dfe179420480b710d210b406281cd110d08de026842d000a1f4c143824b0fce257c0b0814311aa1904060c0c111c60b3211ac89300d610241f385350af60d3409842238f720c341f3857a839b2d34093417784a605da0ddc59717822a7a0ccc1bd131a00b209cc80900ca224c5fc82530ec220b409c871b0aba0dc44628b6882731d84416820081df0a4c14a81bb01960de206ec5a911ad018e3ec825300ca0d4403184090ec220b4251831b054a1fcc1628789050e1e8c585864111c6195c47b89bf1302058c4f8406380ca018c06e83db07ce01d437384c708f6295c4b940dd80ca018c3b188990aee03bc06e829f07fd037606e84fe81df11ec22c813881bb0a7c44c40658aca102417a878900ca250c215847f12e60f6c04e84a50b7e0eac2a7857703fe0fb2032c78905ea22642b2840901ba25cc0e687d90032019409887370fe616745ca8647118a236438a81990446140c077422382620f6c44c85350a3a03ba0ccc48105e6172a077cb250b5e0cb4224819880cb159420481cd0fb200640c582f501ba25cc1ed886f0f1222644048761105a0194421834d04460584077852f177a0ed42b940ef867e2624281851d0af603bc24987a1014e09fa032c0ad05ea03744b983db0f121594204843500ca153c2df838b066612041d28a8e80cb159420481cd0fb2006417a80dd12e6))) (q (ReplayFast.packedGroup 6 0xe021d2c597111e0a521cdc00d134a0ae41da437b929a00341d289a486d710e4635436585b6139a1a9c43908a50d063b18ab480b7016c25743138956171c2bb43038632128c2bb429b8a5e003c09842638b8a21a212dc1310af20f9c13a4233943a22fa0e3c315062e08cc4c641b382522c1a0b4c2eb04f1037e0e3827680ff1d5438488d30ab22bec06f8301060601fc05740df8eaa208451881b30e121c1c35f88d3055a037c08d8309010605a411484df0a5e1c2432588d50e0e1afc37f85e50dfa239c47184550b5a126c2e7857d084210740b684d704b60d02114c08308be09920b4c13109be117c0b48421083a20fc1f4886883671c2432587551042234c21640df8e12234c37f85e50c762e2a057c70911a61bf44718b4311ee0a6c1804015904200543e9826301be1fbc29284e7068e0bbc1768312802b1e0c41087550e12005411482ad0e5202ba00ac1b308120d1c00a8481062731ac2008074840f1e0c384864b02620c4c12f8a2d06a610c410387d3002a091a103c13106a620843aa85c5040e21a21a9c6ff0bca20843aa87090c962d2c0ee43138262095412987ef0a561f4a0d9c8210dfe179437e865707b213c42ac852508c21fbc280894b04aa23042ce81b307360a6421e85dc840f1bfc2f2870911a61bf447182530ebe09f41038069855a139a02ec3530e120c4c01c80690eaa208402e88210eaa192c46989c110721e7a189c31306a716342b241c18a4a1fba034c6ff0bca261c28183d9129e07040344313900a202c3fc87390dfe1794384864b0aca0c4c5c685250fbd0c7e093809c860b0c6c17fc7ff090213fa12dc6790cfe096c23742f1810219ea16cc9d90ee109d605d820281871e2c25889b30dfa239c1ac87070d0e1c2432586a3069e00c421080c300721e9415688310eca0b645e4833f02c2277c29782750fb60ae446a81e306e627441e588ee84eb0a1413a86f709bd0b664d987070d7e21c43b287a500361f6c15c838508be0464148c421129a2c740b4885084e70b341ae84df067a14bc4ef813080a70f04029426d81d614a2127c2cd09fd088e22c8464842f124c273421187be1fd2107c24f0635080e09884e682230b84273410992ba088206dc2e10635012e42289b30e0e1afc384864b11a60f24210804b0212202c5f981191602233c24c821701f6083a025c84513661c2432588d30dfa1f6c025880b17e60a4457d820e80971f6c42289b30e0a1a5438386bf0e12192c37e818b0f16080c3fa88d7009624a4443404b84a6239c47188310eca088c088811701b6012c0e883730b9e183425c816d0421088e1e4842110621d941b588a3110e053c0f1885510be141a108c9e5013d083e418876503a2221a101c287110e30241d741ff860a20420f9c42910e1071612a82530fea288c3ed41a18f16221c2c687090c961bf401c880b10621d9400282870fb6094c47f825f03420ebc3fa41a18e3a195c1628af4821300143c5403980121d9441888870f1604243fa858d144e1f6c0f287a500360a141fb8039034212c4056804107a616dc19c4041850a1d9442280b5086601340a181571256067425686f901fa010403a40398f1600243b28831144e1f6c0f287a5050a006c2c6870911a61bf447381090fea1a6c180810d00fe07142588b7500720d844224039801200e423f83d308e221420f2c8c30011071638488d30602083c142817d06f6011c38f87990731068615682bb0e521f6a084c1f3001102be40e879e80d301a439a404f817e02bc02740bf8862049c143824b063603ac2d280bf0212013a05fc273000a049c143824b063603ac2d281a1093e0f9c03a820b0aea0f0c0188410815f15bc05781a107ce0b5c3fa80bb024e1f6c05f809912f2193c45a888716161e920d0c56f0ec6049c075809d0aee0b34105807505f6031c0d0813f110d02be0938c7e809f049c3b1831b00b6013c16f87da80b703ac04e857708861224235404f84c2049c1f3805b017e013c057405b8ec603ac093831b07ce01d410183db04c222644228871083e001c0e2805b04da07920e2c8870b3e211209fc78b024e03ac069813f069a10c40c182dd0506088c3f0856e830710c41a688450f4a226407587db0856266429788710ae615d424f899f0ec504fe1a78899027e163208fc4930902047a09fc7a502a61d9405a40d381d6116c22c8ab907b2034c2d9823b09ce0b642808549030604fc29581c481a7116c22c8ab907b203ac0ff880b01a61e941e1892481a703ac22d845915720f640ff880b047622642c687090c9618c4069820f0aee0f9c3c58a2b0fb60a0c3dc8a3281a7054c0c881610f16152c069834883ff2264418876503fe230c3d241ff88b6116455c83d9078627043ed82bb03fa083c241830083fb03ac2ba412f816a1632075c3ab08b2171c55c88870b8613e4005850301d604bc12581570d8a10643c58287049a07e651982a903420b5a097c8310eca202c2c686fd0e121bfc471871d11a624c4097816103f21f6c60e89c083f30aec17f8301060623ac108884d076104be2c686ff126230741e184ea81d7140c2e184590b8e221c27c87a50b1a1c2458486fe81a72c2c11083a90fb5022646286c71675017607587d28027153c3c7400b88b2002c2b684fd0ad6034c1f083ab03f2287a005c5c5025e002c00984610b86) (q (ReplayFast.packedGroup 6 0x20843aa880502321e0c442804500361d5c2c9841d0dfa1c2437f870711da0b4446486bd11be1a8c32585e50d7e233c2bf85990726020c2b0835503de0ecc2864045900a1e0c00a88850eaa20844438069107e10cc00e804d03161f4c053888309d201141c4838710d2029446288d500fe02f2052c6690e2a2e2c467821f0c7501fe129814302961754305809f02c206b40d580b304721d6c20a40458fa601fc02288d480ff00544428805110e029c441807f0b2621a43aa882100d220fc3c1801d0316192446286bf0cd21c544678b8b0c760ab403b8229084e137c05480fe808b20143c18015110a00743aa8821110e01a441f87d3014e220c03f859310d202dc12084e90e4a1fbc219804d0316050c2e78105035604b4036807305da131c09584df033e103c05280450da104160c581430b9e06ac096818881c70bb429140a7910a221c4108755031901a608c845508421c0c2c782d111921af437e87090dfe16042cc83c10c96179412f81dd026616c200ec887002a00745a68715122a1634442401d803a1e7c443801508aa20843aa888502be1e0c44180690fa60b7405388c7055210741d48868814f00744438015110a1e0c03487d305060ebc0e64069814e007441088870f3e22143aa815f11060a6c30e8351015601a424840ab839209d2053c01d1042221c3cf88850eaa057c441801508aa20fc21089b3117a231c16888c9028e1c1c3f783510b32215435f82db04d60c640868750803b208444380150f3e20143aa8141110a00741a780a710d21e0c22a83790156109c2c6845f196e228437f87070c96179435f8a4f0b5a09941c98174814f046422a8757083a32d416888c90d7a16641c985d0803b1d544108887002a221408c8455107e10841dd82d1028e1af42cc83c110a900560718105003a1e0c142804d1702005404580ad02fa189c053827a802b056c00a8885110e165c119415b820a00740ad80e2820b0074071819b01c620fc00e8015110e20843aa80090f06006c142841f0916261437e87090dfe115c227871d0c9617944c3810502ee2d64246837482ef156448e85dd117613d42aa4105803a0414071c78301c61d544108887002a1e7c0f28805003a0a0c493888502be220c16e8431055205763f082d50add038e3c187551042221c00a879f03ca201400e82830aa21fbc442815f0b1a220c37e870906a228cc32582ad07c500763c188870fa6005407280e3038600741258287007a03a621881f8803b0074071c7830fa603a44428887002a039412988210eaa00f413587ef058a081407183a4800f042c003833b07e903a63cf80150fa6039417e88870b2e20843aa8885117e057c2c688830f061bf438486ff124e238c32b871d0c9617940bb8a4d16921fbc48e82a5055a22ea072c8210eaa28c4402401581ca03a400a8805050203b406d87ff0902114a076c2e1050226340bc8276802b005444280e901ca1e0c00d8285009a10d41fb892b02ba03b4441808b138a02b419b813109c61b42076c88710421d54076419d85d609da0aec01501d203940adc783050a0134495843502b60674123415b82b60574368401581d2039400a819b900a00143c14015907e221407480e5110e1e0c00d8285083e163c37e86ff0bca041400a820702d21fbc28a80e3039d005607280e9110a221c3c1801b107e107c2c786ff0bca04142ac8b490dfa239c1428821002a0cfc0b4827f037d04164428887107e1e0c00d841f0b1e1bfc2f2870911a60a14130818b10421d54441886510ae0ab4376810504f103a63e9821701d2201407281c30496066a0e1c8850386221a10bc0e9100a039411e819b900a03943c18287124e10c418d87cb017503a644288210eaa03a41cd837a81d31e0c21880e5110e03a40cd810187ae01342e381011389066e074883f0336221427f84e708be0b34297813110d20df419c419b910a20843aa831c81d3221444388210eaa063444140e5910e20843aa879f01ca03a4170888502be220c0cd878303fb0a0c16e856f0552029c4b0419b9042221c3cf88850eaa057c44180e501d20b841a88783023f0a0c51940e981ca1e7c44388210eaa1f4c44280e9085e057c441829b07c2066c08f878283830f841a5823b0b8e21f208fc3e1085e0f5418f845904da116c08f8c6a8337221c1a885770b8e11841ff836b094903a63e9879f110e2214129883f0f0603a41ee86431106107c14d826281d31f4c3cf8887110a10c407282fd124e20843aa815f0b1a220c37f829b06a2085c2f2844908b229540fe894b18d60d340e040e58f3e221c4028379110a03a451682190b1a253438486ff0c9617940728b8281d32214074858c80af120402b40e9910a066c3aa8821110e057c44187830dfa1c2400a865711a6192c1748a4f06e202b41c087ef04aa16740748aab06e50e061f0843505d614ac27f84c70926120421c882f151d0dc6055842483371d54410888702be220c41f858d0e121bfc383864b0bca1a1c527837116920054018835d10d2107c27a833f03350056443813100290de6402879f10421d543e988850b1a26941bc800c82d30bac0b48277013205842c2401d8f3e0074442425b84960f0c12d4217895e12a419983e7087231ac05d8216817b0e1c129882b017a0264054870b0ff60adc0d5814311aa231433487151696) (ReplayFast.packedGroup 6 0x18c00a87a515d6029421880a713b9021e051878b005e021c44a8431002d021e051802f05b61fd412c80bb00ee003c15680150f4a20c43b2851302a602243a4865b0c6a0a4c0a881b9010d028e007805b853e005200bc2e50ec6016a007c063005e005400b87a50f16049c0518431015e0c64266848109be12a4297845b08b2003c0528ab8815f055417e814d14762c2c320864711c617a446c89bf014e02940b5854d00cd029e05382230951029e166843910e2107c4228ab908b603e2052c41709cd028e0aa88310eca0ab416d80bb044201dc32086471476238c2f488f70e16058c04c842510e2107c04d838280f70d4418c82e500f602ea00bc063005e005400b872b0eda03fc0938431064e0d4402d808f0146137c254849309d9028e047848108721ad402b846106ad023e22d833280b7049c172805b0175005e031802f002a028c0528a3b0832023c26683510242120400b408f802a00bc03180a304c22c2c45a86ff0c8e17a432088e711c6094c0aa82fd014e049c4c6828b0f0e07ac063808f0e6a16e4033816b086d029e052831904d60422033c261077223dc0c881930586019a00bc4df095214bc22d8459001e105c00b40a5855a0b6c05d807704a6088439a86410b3a0bd44718657052a23dc078870a814709842c6850f0e0a1a5408482db04d6071c145812708620afc18c8569099a0efc052405b87ce0494166805a80f70f9c200852d062610e4638406380c601ec44c407f824e0a0c170831b062e07f4154825112c201fc1a980d680f7005428e87b50f4501a622c897280c700bc3c4812700c601a43ec406391321e2421887a312f61d8401782fd002a098458586410c8e238c47385e90146140c287850917f2018c258816b07f602144d48359184e03dc033c07b00cd018e0178351002a04c40e08577046a02ec03184de81471e8c3da8014812f049c034c28301b60504266402f826600bc3c580458e4e1dd401ac533002900be0998035002a01a4017830d064e0a7c3ed801b01be14ac39a8929116a1bfc6108044805f04ac01a8069026610c400a818b005e20c43ed828500360dc404b83270482029c06f8845069203642b3859101a61bf40a1814f11ce06a405189e4812f0a1441887650b1a1c24469864b0f3227a404b85190fe901be0b486ec805f10c409980350316005409c8327015e01bc1fb8371005e02a6398853280df09040c584050692000405e814b0aba0e8c230817d068e1bba000c4b10b1a1bf438388e70d0e1f74299832300020c84407841f064901a6095813304c200d400a8069061a194412983270c82238c473806f027a023c438841f01be01160228844811f109451c827280df098400a86510c82238c1dc88c50e2a19a432388d902ae14743af8b990b6216ac41b84c30b360e5c1c7855f022a051a034c431026604ac01a801500d21d94418823f064e029c037835d0b8a00c4098406f908a1d94418823f064e094c13088710692107c28b859117361bf40a788e30cae1784372806f0fea084415781610aba12c40b783390a82023c53c406f89ce0bb4177807507ce02a2034c133025610c401a801502720c9c057806f059a0d74034877b00620d1c19540af88620402037c327069201bc057813107860a22057c25304c2163437e870711c61a8c4738687077209f429983230642203c552841f0722260c057406f90321d340374139859e300c09c4133806a062c00a8019026504f64ee87da81cb0d2409e80e4808b0f84022414b82620f0c2bc4147821e0ec2092c12512c5050624082f2814f090421a83e1014e243209cc50f114104ce44c81390fb104b639c80fe808b0114206401d859a171400e84fe8257202c4048105802a1ce43fc853281ff143c5028afc81cb05f42ae40bd8262148201ac0350f4a005401a87a301671cac3c8853280df163403289a50dfe17940f18b4917320dd201ac015006a01ba052c4810139023e27d854080df1e2c3c4828d00de1f441cc858d0dfa1c2411788e70c960884175852b04ee14bc54d813080df186c3c4403d86960aaa01ac0150166004c01e8431017a0e640aa808f0fb60dc443880df0a56034c11087350432191c12a85e911b2276c4fc8191083e00d40b0884507c202944e480ad00dd037e24984c70a2e16fc42282230595034e29580d90b75023e00a815508620a6c5858b9b0c8e17a406c8219032e26a40c8803501a605840528845083e21c4166808e81b31714438841f108a0f8402280a8817b1634384863113e6163438486310c9608944188799149e2c9c4a681f70f2d02ce01e889880cb115c28d88a0807b019400a87d1073200542c687090c960884218861b045e0dc429580e3026216fc05683810926005401e845b08b2036428b8c4880cb00543e88065112502a629a80a7801613e421c84a4814b04c41a5836f09d608ec1d3846880ff14ac17580df054501a624985c480af124c240849f0a5901160398056807b12bc25483e7090201fa00ec20b05de01d200ac783008a221c00a803d169a1c5448a801d110a0e540348593107e089c11b8868808b221c00a803d169a1c5448a801d100a039400485930fa6006c3c1403d910a011400e88870f0600f4034822705520b6c4d1890700ff038c03a4069910e007400a8783007a09ac0e64045803a062c443801508aa)))) (q (q (ReplayFast.packedGroup 6 0x10608c88310eca26cc580800d0e0e07bc15682b90d7e11ec14840338f1620c43b2805f0fb60a1400d83f7083a162c38488d300862fcc44680ad006601043fa4043803610742c5870911a62fcc325828510621d940be819d0fea010c46b405f90621d9411f4059805a2262019c3c9096214dc20d87db023220c43b288d30f3200cc5f982ad16461fd424c806f0d7100ce12a88d30c962fcc021825e805b04ac009800b002a00cc01640558b26006c0ac402d805a015420340578e4e14ca02ac02d00aa015c28d8509023232dc4698309119e07bc3258455064e062c2c686ff0bca2d2c4bb825f0286018402f880f00b21f1202fc4b70a6618fc02f822c80c332dc32584550b1a1bfc2f2897704be050c38386bf0dfa239c08c88d30612233c0f78655064e09040c589b115f614cc428880f01060134274849b035610740b0881900fa023202cc285007d015e2c688a1117e1bfc228844b0afa16641c58b4e80ab062c02a85090a3626cc38386bf0e12234c210845502322c044678903179a0b440f780fb0a1901563a789b2805b115402b80550a3614240c583070ec220b402c871b0e32234c32585ed0d7e23540a781191716233c42a84f3010600b202cc51b0a121d844168b4b0b5a21641c5897c80af115402a851b0a12062c1838761105a015c38d871911a6192c2f686bf11aa053c08c8b8b119e215427983cb005b01e401640578a3614241838761105a2d2c02b81ed00c1015e5a585d90d66199c35d8afb0d1a233c31d8bcd0796106c23b826480ab062c1838761105a1e2419382411422050c0a784550b620154387871b0e32210c47188d30d7e013427481ab02c204640e988cf13ea13cc0f185e101062de4355826507fa108a02ac18b060e1d8441685b10e361c6446985ed0d7e2bec08c81d3119e13cc0f18bcd079601e4358841b04ca039c21f84768067002c00a89d5002a002c009812b0a1e11542d887150d8e265c38d870f11c6062c00c803307720802021c2b303c610ea019c18b060d00be09d82bc805b259c073401380261e9400a872b0f2214cc3d18013802600b43c588310eca002c00a81551132163437e87090dfe1c1c05a86a311a6192c49886bf084223d45b585870e7e0cb408c8b8b119e084c5bc816708920ecc0f983f4805b004c0058015003a00543b0882d0016016c22a81551422142428d802d0e1e1c6c469864b167e233c5c588f5149e084c2c0858706e60dd407980fb088100b60aa8a110a36142408c845516961b6432488c50bd619a459f88cf1716084c2ef80f300aa039a00ec58d0dfe1794384864b08aa25dc47a400f80ea3174049400b805e003c005801d005a1e2c0938304805b00bc007800b017600862ca878a803b002c017800f050e1e2a005c00f005e01ec005828101da0bfc06d400b80f6018c007802f002a021c193824b003a002c0198a33063601cc26384df09460084125857709be10e4296802c801700540178063001e021c193825b00f60a1c0058057131a131c02184df059a027202bc01d0552136a005c02f050e092c005898d0622131c26f830308721184016c3ff18e1002e0178015003a1cd42ce806d049e00bc1258287005a137c03f890d07c2002c255402d805e096c00a824b0b221bf4143802d0e6a117c02b84c70086239c351877f0ede1de4322833f1792099c2054057890200bc143824b002a01d41f3805700b210bc03fc0150efe145c3bc40598a6a15e40f081a50125015e1f384390902096c056824b095e286407580570a6a15ec0d281e700b2312428b89ca80db0a1c12d809701d61694018835d0eed0076125825b00fe14f40198a3300da010c00e809d8eee027203fc25b050e01fc011876e813b14740ab89ce810f01ec031800f005e0054043809d053e14f204ec287053e01fe1358199053901ee03d802f017604a403f83e7013a0fcc255407f805e0b6c03180a5002901ee01780bb001e0b6c03d81b30552003c235843900c600bc16d801500fe029619380878e6a167422e407f85ca1ffc05d83e70aee1004296824918e101ee031802f001e0054185828705c211ac05d812905b61dbc3b8859d08ba0c9c12d802300f5018e03f806309fd010e263804280c71204007802f00c601fe017800f017616543c4406380c6049c3c440638ffe0c6c1438788802f167432c85e50f620a52007c02f001e005c031878b00fe1f6a031c017001e018c0178015010e1dbc3b683dd0f0e054c28e8a2f0d8a11240528097883212bc25483e1059a1dda043c017001e00bc043807f0f19021e0178017001e018c00a83dd02a6049c28e807f145e1b14224841909520b343eb87cf07aa107c3e44017801e00bc04380170f16025c3ed40878f1a025c3b64017801e018c0178015002e1c9c3b780ff0f0e021c052c98d0147131c0884087802a00bc39382e102aa03fc3c382a504420b6445a86ff08a6106416684390b720f84257808f00ae31c200bc063005e005400b87d1024e0554218808709be12a422987d7092622ca043c431024e12041668439099a0c6418d826b05060da43eb89db0f9e023c20f86ef0f92015c165401785b60b843e08aff04aa11740aa89db0fae106400b400f80c600bc00a800f01461e943c58087014a225409f829b07aa137c42282cd0b3e21c2052c087001e028c3c5802f024e) (q (ReplayFast.packedGroup 6 0x12c40f48002801b095400185a3002a055c58886c30d96195c0a286390066175c02881b504ba0b241b9400b80921392001c00300160054008801d00221e2400680150006143c0aa800b08aa16c438a86c7097e15f40a48bf51672265c4dd86e90ec2178433b8013069e0cc41e28ae507ca008a009c761002a000c2878155001611542d887150d8e12fc2be8b39132e210c02c83c9042a008c572400d9126003403187d90316004c006889306a2005c3f982db04d613dc101839d00e206f4263820c802f224c0068013002a000c58588c50e2a191c2f486410cae238c005845504a620b40aa82fd0b3a26fc2d785090a36019c0b5816303ae03ba008c003002a004400b84070006004c006800b002a0ebc45e8734802f000c008800d002a101c14380b280231e24006802b0006004c005801500221e8c009800d002e0ebc3f9401784aa005a011c50f152e010c25f4017800616740068013047a002c22a80150a1e16c438c86bf0e2e1a5438a86c70e1e239c32b8761002e210c01d83c907ca158c29780230636137c0868bba80470bf415680bb052a01dc064822a802f08f4026843306c2043409188110176005c1c681fe802f12c45d28143034e058410484d309a2137c19e855b1775004601583270f4620b43b0830700320d4401183af0fe600440918811023a0c3c26384df002e0f0c27488430082140c2bb83eb07420dfc1cf848508520fd2020c4b10b3a11542d787150d8e12fc0a1814f08aa16742d7870f11ce238c129806d0bb605843078bc9013d005e2ba857917e2077c01f83ea80230ebc3f98761105a0d44011831b0176011c02084e907860b8c17282ad0b3a005c284851b0096235c0a1870d00da00440c4404b84a61904471865711ee0a540b68992802f094c00b864f11a22332020c0410362077c05e402b80561e22001c013001a005444c800303161e2c084826b0c361f6c14183d10a71000e006801311320054005878b00be053c0a187a50f1600143ed8253050e08f4418876505fa0ebc3fa804b00c2211421089b30dfa1c1c47186870baa19e4305806b112a000c1e4809f068a05844a3406b850e0f0c0bd806b04e901861c6848680971e943c58287029e050c00287db04a608f4418876500c2012c422832713661bf447188e70baa182c03681610462027a036c287004608f40d3804701760c6c40880b9098e08340ed857707d60e7c52a83f480c3013421981a702c2163406086fc80bf00343d280050fb6094c5b88898802700540308013001a002c0ab805f053e0c3444a813106ca1cd412a8c7b13b6211420e834b0a8a21c202fc06100260034005801502ae0c34193829f0f4a017c0e28c7c80bf04c43d28845049602aa02ac455002a14745c74043896a31a2016c04d071a10cc1b080fd0ffe07fa015c2870f45004e00980550029008e0168315116e0c5a009c02b001a002c00a80611812008c0a98363108a10842c581cb0dfa1c2447386310fda1f6c009889480470c9c01187950f4a108402f4023800a008c21089dd00be1f6a011c8450046010a030c00b002a226428e8455171d00ee421835f113100b61728341017500ae016800d001600540368c09002a002c006802d00da01bc015815300da0d3c009875d025d004e030801305b900ae1a7800b02b20054585803b0c82239c015406f801a00b41938063002a1e3401187a480db01b42898bcf0d8e1c544ac87a3043a1624484811080db0d3c3b087a300761f6444980638146018614182e11022083c4a880748077055c1298b0b075a0fec3208647181a238c2f4850b010a26a407b803a805b0054016832718120054016832700162f3c363871512b22262016c00d009a0a1c002824b09d201040d7800d04960a1c18a801381c60aa2006c00b005a202400987fd08420054006805f101500ce0ea80e10531004e016800d0026002c00a80330ee6018440480b710021074419880880c330244044033805a00cc3b9405f8a3a0a9a019c013009a0c9c0168809001a062c005801502ae202c28e80330f86065420e8433139e13ba02cc84311320f244f3404192ea06ba016c00d0026002c00a802d0082015614f878a805b0034009800b002a062c4168761113200b418340438f9203941fb801a8083055c020876508260a843ed8285003605f4066819d0fe9010602088fb00a901061298455140100ce0ab851d135a1942016c65104a6231450086690e2a11442258b990f8d000e12a841d0b161c1434a87070d7e1a1c37f89310dfa238c5cd814f03c6000c36f8625006607ec016817313ea09a404d860902e2045c0d188a3141500ce28285110976217c30f85a70c3100b61e486a311c607ec2b4856302e606dc2a189f508060a5a006c12b0026062c0058015005a1d943c5805900660c9c00687db050a006c20e858f0082010c42280b5028600fa021c4b1083a163c38488d30eca030c19c869b060207c408d811310a1010600d83f7050a04c40bf817d030e0ef437c400d864e09043c580410b1a1bf447388e309620c9c3c588310eca062c12989a5001a050c0a782b70186175c2ed88450dbe183c02684e9035605844fa809f09a6134420182970a810106098811910621d940c582530082211405b8871083a164c46f86fd0e121c1c47188d30c961afc13e88cf055a0adc0e8873d09bd) (ReplayFast.packedGroup 6 0xd6a008c0150006177c048810f0d35003e01180078022049c21880010012003c44c801b11260d440098283000d004e00780110002226400d88930ec200543ec8b0b0c82191c47185e9003e0d3c23a8012803f005400080090022003c44c8431024e006c3ec8b0b0c82195c47182531126023c0018597105a25ec421800d003e112422c8a2f12e6142401087f3058a03743f189bf026a03ba010c2a5142a149200fc0151616190438e865711c6094c0018597001212a4257845f07ce007c3f982c501ba1f8c4df85c1026a13ec077400d8a36003200fc2d70549006e3e88014801f003c0048011024e000400a84950211003e0078001002a16343848c1b045d003e00d8011024e10c4000818b001222541a8808f003e0f541f0845901d62ae42bb80950a5e10ac141800e803f002400d889506a200440938431003e0a0c3f0811f009e040a00fc01b000200540848009112a00440938431011e00040c58015054a0b5c1f384af08b2060c239401b8022000400a80090fa204242c685510e12306c3ed40118f12000400a878b0b1a1c2437f864b126217940aa835b00ca097c5a48b990642095c39388548003005400087a301661e92000c0010036007c0088003002a1594010850f058204b2010c0030022008200dc00100360054011850f0006159416081048047000c010c0391015006e0008559003e000c00a801b17f220b43b0830710862264129859705ce1c3c38a86570e3a1b1c01087f3058a0ddc551884f031e032c122800d0f5e12fa010c009024e09ac26a859505ad006e00080150036008200fc01f0f1500860d08002803f1e24000801500372e1c001400f85be28ca000c01500021e8c0598020800f28cc3dc82df003d000601083270012000c00a8241000e159401384310002006c1f084e9009a022c4e2833d065a0cd419b8023005a149c194805d0656116427080d10b7e0be4253800f08be11140dd81d90e6900b625889650b1a050c37e8b030355008e218804d138a0cdc19a84e907c2002400182410f86008c47e852700ba195c38e832914f6116427080d105ee16fc17c800f0fbe03540ec401b8002009c00180070aca0c9c010801b000600b41a4802f078600dc15d88fd11c61c7461484c1117500be00180150962163437e88e70fba00dc2658819146100b600184310b2e00dc15d86cd11f9006e00180070aca04140104001804e10c4004832704820a1400084e9009a00fc495802f13890006013801b07ee000c0038565064e00841a4873b003609840008014804f000c003844680471fe400a84b10b1a1bf447387dd0a65001e0048327048200840118431024e0a1c002831b011e0044016882d0ec20c1c4218033004e01a40034033802a002414383af0e6a0964008802d0482049c18d82ad00060014218808f0b2e12c4018803310de0cfc01d870f000e11242d785090a3601042ab8652808309640b7816d01de187c1e640078862001c254403b867e005425882590006002432b88e713022f24267816d03e900ce0088431024e023c143800904820c6c1d7800508f231cc4b98033070a0024001810b093e0bec1058534806700cc001402d800600540048287075e1cd41208005005a0f0c01b88fd11c61c7405087e30aa60d2415a4037802a1f14054402d850e00241d7800506d2000c120812706360ab400a87350b2e12c401b8065170a304c16988fd0a1200a40b6861f005900de00a84b1050e00241d7800506d2000c120812706360ab439a84310b2e1f2401b8405083e308446486fd08921c7455b84a8806f000c156808f0b2e00241fb8479005a1bbc3878461006d009e2308026806f293422480338952042c2a482fa805b195c38e86f301ea0a542de80cb0309008e0118788804f0f642904023808a00861938009000600e440587a506a21e2c2188127050e001405f808f09520c6c1ea80068023049c143826e80130054008830d0011004644c8009002a1f4444c83070006090c00a400d88ae0cbc36485ae8013016c3c5805b001a000c01c880b001200441938127002a04fc21884af07ce00843dc81fc80431e9430e87da80230c9c126824b050e0aa4519802105ad00360048011001900761a183731652254a008cb2b000500363c580090022000c00a81570b1a1bf438486ff0e0e1a8c38e864b12621afc47f88d716d6168459d85810b0e094c12b87350642147c00e87db075200340138b210e9900360068854803b106420e842102b216d43a6812e8023000c01c801502ae00243fc87390b1a04bc37e87090dfe1c1c38284210e3a192c49886bf00a6276c4fe85a10b02095c1ba800d8baa118c226836c80131e2400180091012224c44c801100aa00343b0882d024e008c3ec84310039008e16e81fd05aa0aa200ec0030b2e005428e8157145614c404486410c8e112422784570c6a1c8c47188d90952014456e845f0abe17fc47b81070b81004e2188127011e0f1c1db81c0801b224c0018597002a14743b0882d001220245708949001a1b2c22a87f30c9628ac3c487d9024e10c41e7815c80231e24008889900060c1c12980091012224c3d1824b050e004c001800910120a1c00a859702ae1d844168b4d0e1e1c5c016884300a600dc00bc71d0006005425984b50f5e0fc42eb853f026d00460088898802703a41264011802a))) (q (ReplayFast.packedGroup 4 0x1c3c38e85a30ec2224c0038843001a005c25f8ac90a120fc464883ef10de10a42da4007800a000c2b282830866002c0628007102100460028018801f00143ec80051132094c00a8003000a15940008009169a1c3c38d88e30cae1c743258b0b00561d843c4800f0e6a0b141bb8bab141e247c437845f0852105404c81f5026a09c2007c003000a159400483ae800b002400a8011001e0c843fc80130eea00143c881550212259429c40138022003c00187c504a6163424786fc802300040018b2b0071003e00d80130022003c00e80ad002a001400080030012007c20e858b0dfe17945a687a508fa042200fc015019e21c43a684c8803b00541fb8b91075200c4084834f0435003e0088013000a098400a80090a72042415887a5002a002429c873504aa000c2d18001021200141308455169a284c38787190f2a195c351871d0d7e003c1638a95043610740408003003a000200dc80b0e7200d2009c015002605542c686fd0e121bfc471864b0bca0ee436c87db0026186c00a40138002000c2c686ff0bca2d340d087a48023005402b878a801f0004001845f08ce1d043cd40078302136401e40018006001c2b2800f0002001c00180150a8e16345c280650e121bfc28488d30c6224c42f28acd05d22d240098011004a00a461340138642) (q (ReplayFast.packedGroup 3 0x1c5438c86a311ce1b1c35f8b110a361e24004884300622e44437846702ca28a2004c003000a1594007800900221e241418015000e00045a687150d8e2c4428d85090e321afc387871d11ce055422a8597157e0cb4258853b0ec20d3c147886f015a119c3e6846d055a002c13b849502c21cd42698a9515920fe4178400b800a10cc0018565050600040868497077e0d9c0588278800f001444c80050012000c2b2800f002a1e2429c873504aa168c3b0801102aa00045a6870f0e2e195c38e8695058e2a54003853b0a1e12d452f8684800f001400480030aca003c00a801102aa1e2429c873504aa00045a687150d8e) (ReplayFast.packedGroup 1 0x8005105900060028899000e00540028003001e00440aa80010b2e11545a68abf0e1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h64 h106 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1167 71),Z2183,Z3384⟩,⟨⟨(R u7 Z343 7),(R Z4153 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1425,Z2418,Z3652⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2748 u113 113) u125 125),Z3860⟩,⟨Z961,(R u101 Z1892 101),(R u57 Z2925 57),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4091 u114 114),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1197,Z2240,Z3500⟩,⟨Z520,(R Z1497 u125 125),Z2465,Z3703⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2773,Z3882⟩,⟨Z1008,(R u101 Z1933 101),(R u57 Z3117 57),Z3994⟩⟩,⟨⟨⟨Z180,Z4109,Z180,Z180⟩,Z1221,Z2299,Z3563⟩,⟨(R Z596 u74 74),Z1564,(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨(R (R Z859 u89 89) u113 113),Z1787,Z2830,Z3913⟩,⟨Z1058,Z2022,(R Z3237 u59 59),Z4034⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4129 u126 126),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1341,Z2383,Z3610⟩,⟨(R u14 (R u10 Z657 10) 14),Z1586,(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨Z917,(R Z1844 u52 52),Z2875,(R Z3933 u124 124)⟩,⟨Z1122,Z2054,Z3327,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4076 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),(R Z2194 u59 59),Z3390⟩,⟨⟨(R u71 Z366 71),(R Z4157 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1442 u90 90) u124 124),Z2434,Z3661⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2758,Z3864⟩,⟨Z969,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3957 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,(R u106 Z2253 106),Z3508⟩,⟨Z526,(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z2484 u128 128),Z3722⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R (R Z2801 u114 114) u126 126),(R Z3896 u12 12)⟩,⟨Z1018,(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,Z1225,Z2329,Z3569⟩,⟨(R u14 Z602 14),Z1569,Z2606,Z3780⟩,⟨Z868,Z1813,Z2836,Z3918⟩,⟨(R Z1073 u69 69),Z2028,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4038⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4141 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1363 u28 28) u59 59),Z2389,Z3616⟩,⟨(R u7 Z707 7),Z1591,Z2692,Z3827⟩,⟨Z924,Z1867,(R (R Z2885 u52 52) u64 64),Z3937⟩,⟨Z1128,Z2058,Z3335,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,(R (R Z2217 u105 105) u123 123),Z3430⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1468 u30 30),Z2442,Z3668⟩,⟨(R u14 Z762 14),Z1644,Z2765,Z3874⟩,⟨(R (R Z992 u28 28) u52 52),(R u37 Z1907 37),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4099 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1209,(R u106 Z2262 106),Z3515⟩,⟨Z577,Z1555,(R u57 Z2490 57),Z3753⟩,⟨(R u1 Z817 1),(R (R Z1734 u2 2) u42 42),Z2807,Z3905⟩,⟨Z1022,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4120 u114 114),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1231,Z2343,Z3575⟩,⟨Z638,Z1578,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R u26 Z875 26),Z1819,Z2843,Z3925⟩,⟨Z1088,Z2033,Z3318,Z4043⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4145 u126 126),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1367 u59 59),Z2401,Z3620⟩,⟨(R u7 Z716 7),Z1597,Z2700,Z3832⟩,⟨Z938,(R u37 Z1873 37),Z2898,(R Z3944 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z2086 u9 9) u42 42),Z3351,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1193,Z2223,Z3477⟩,⟨⟨Z493,(R (R Z4165 u124 124) u126 126),Z493,Z493⟩,(R Z1472 u30 30),(R Z2460 u64 64),Z3690⟩,⟨(R u14 Z774 14),(R Z1656 u128 128),Z2769,Z3878⟩,⟨Z999,(R u37 Z1911 37),(R u57 Z3110 57),Z3989⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4103,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1215,(R u37 Z2281 37),Z3534⟩,⟨Z590,Z1559,(R u57 Z2503 57),Z3758⟩,⟨Z833,(R u106 Z1756 106),Z2815,Z3909⟩,⟨Z1032,(R u101 (R u71 Z1997 71) 101),(R (R Z3232 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,(R u57 Z1248 57),(R u106 Z2356 106),Z3591⟩,⟨(R (R Z649 u69 69) u78 78),Z1582,(R (R Z2641 u113 113) u123 123),Z3816⟩,⟨(R Z887 u2 2),(R Z1839 u52 52),Z2859,Z3929⟩,⟨Z1110,Z2049,Z3322,(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4149,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1390 u89 89) u123 123),Z2409,Z3644⟩,⟨(R u7 Z723 7),Z1604,(R u37 Z2714 37),Z3840⟩,⟨Z948,(R u37 (R Z1888 u5 5) 37),(R Z2910 u128 128),(R Z3948 u12 12)⟩,⟨(R u7 Z1148 7),Z2172,Z3359,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4072,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u71 Z1169 71),Z2185,Z3385⟩,⟨⟨(R u7 Z344 7),(R Z4154 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1426,Z2420,Z3653⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2753,Z3861⟩,⟨Z964,(R u101 Z1895 101),(R u57 Z2926 57),(R (R Z3954 u12 12) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4092 u114 114),Z88,Z88⟩,Z1199,(R (R Z2247 u12 12) u42 42),Z3501⟩,⟨Z522,(R (R Z1499 u89 89) u125 125),Z2470,Z3716⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),Z2776,Z3883⟩,⟨Z1009,(R u101 Z1934 101),(R u57 Z3118 57),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z181,(R Z4111 u124 124),Z181,Z181⟩,Z1222,(R u101 Z2304 101),Z3564⟩,⟨Z597,Z1565,(R Z2566 u58 58),Z3775⟩,⟨Z864,Z1788,Z2832,Z3915⟩,⟨Z1067,Z2023,Z3257,Z4035⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1353,Z2385,Z3613⟩,⟨(R u14 (R u10 Z659 10) 14),Z1588,Z2679,Z3824⟩,⟨Z919,Z1856,(R (R Z2880 u52 52) u64 64),(R Z3934 u124 124)⟩,⟨Z1123,Z2055,Z3328,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4077 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1175 71),(R Z2195 u59 59),Z3424⟩,⟨⟨(R u71 Z367 71),Z4158,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1444 u90 90) u124 124),Z2435,Z3663⟩,⟨(R u71 Z751 71),Z1633,Z2760,Z3866⟩,⟨Z970,(R u101 Z1901 101),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R (R Z3958 u12 12) u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1203,Z2256,Z3509⟩,⟨Z529,(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z2485 u128 128),Z3732⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2804 u114 114) u126 126),Z3899⟩,⟨Z1019,(R u101 Z1939 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,Z1226,Z2332,Z3570⟩,⟨(R u14 Z609 14),Z1571,Z2607,Z3783⟩,⟨(R u26 Z869 26),Z1814,Z2837,Z3919⟩,⟨(R Z1075 u69 69),Z2029,(R (R Z3262 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1364 u28 28) u59 59),Z2392,Z3617⟩,⟨(R u7 Z710 7),Z1592,(R (R Z2694 u114 114) u124 124),Z3828⟩,⟨Z926,Z1868,Z2886,Z3938⟩,⟨Z1129,Z2059,Z3337,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R Z2218 u105 105),Z3446⟩,⟨⟨Z386,(R Z4162 u124 124),Z386,Z386⟩,(R Z1469 u30 30),(R Z2456 u64 64),Z3670⟩,⟨Z768,Z1653,Z2766,Z3875⟩,⟨(R (R Z994 u28 28) u52 52),(R u37 Z1908 37),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4100 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,(R u106 Z2264 106),Z3524⟩,⟨Z578,Z1556,(R u57 Z2493 57),Z3754⟩,⟨(R u1 Z821 1),(R (R Z1737 u2 2) u42 42),Z2808,Z3906⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),Z3211,Z4009⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4121 u114 114),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u57 (R u26 Z1239 26) 57),(R u14 Z2344 14),Z3577⟩,⟨Z641,Z1579,(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨Z877,Z1822,Z2853,Z3926⟩,⟨Z1089,Z2034,Z3319,(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,Z2404,Z3632⟩,⟨(R u7 Z719 7),Z1598,(R u37 Z2703 37),Z3833⟩,⟨Z940,(R u37 Z1879 37),(R Z2906 u128 128),(R Z3945 u12 12)⟩,⟨(R u7 Z1141 7),(R u122 (R u106 Z2155 106) 122),Z3352,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,Z2228,Z3486⟩,⟨⟨Z512,(R Z4166 u124 124),Z512,Z512⟩,Z1481,(R Z2461 u64 64),Z3691⟩,⟨Z778,(R Z1657 u128 128),Z2770,Z3879⟩,⟨Z1000,(R u37 Z1913 37),(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4106,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1217,(R u37 Z2284 37),Z3545⟩,⟨(R Z593 u74 74),Z1560,Z2548,Z3759⟩,⟨(R u65 Z840 65),(R Z1761 u114 114),Z2817,Z3910⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R Z3233 u59 59) u64 64),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4126 u124 124),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u57 Z1250 57),(R u106 Z2366 106),Z3593⟩,⟨(R u14 (R u10 Z653 10) 14),Z1583,(R (R Z2642 u113 113) u123 123),Z3818⟩,⟨Z891,(R Z1841 u52 52),Z2862,Z3930⟩,⟨Z1111,Z2051,Z3323,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4150 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1391 u89 89) u123 123),Z2411,Z3645⟩,⟨(R u7 Z725 7),Z1605,(R u37 Z2716 37),Z3854⟩,⟨Z950,(R u101 Z1889 101),(R Z2911 u128 128),(R Z3949 u12 12)⟩,⟨(R u7 Z1149 7),Z2175,Z3372,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4073 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1171 71),(R Z2191 u59 59),Z3386⟩,⟨⟨(R u71 Z363 71),(R (R Z4155 u114 114) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1428,Z2430,Z3654⟩,⟨(R u71 Z745 71),(R (R Z1630 u30 30) u64 64),Z2754,Z3862⟩,⟨Z966,(R u101 Z1896 101),(R u57 Z2927 57),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R u106 Z2250 106),Z3505⟩,⟨Z523,Z1528,(R Z2482 u128 128),Z3718⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),Z2783,Z3886⟩,⟨Z1016,(R u101 Z1936 101),(R u57 Z3123 57),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z182,(R Z4112 u126 126),Z182,Z182⟩,Z1223,(R u101 Z2317 101),Z3566⟩,⟨(R Z598 u74 74),Z1566,(R (R Z2567 u52 52) u58 58),Z3776⟩,⟨Z865,Z1791,Z2833,Z3916⟩,⟨(R Z1070 u69 69),Z2025,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1355,Z2386,Z3614⟩,⟨(R u14 (R u10 Z665 10) 14),Z1589,Z2680,Z3825⟩,⟨Z921,Z1865,(R (R Z2881 u52 52) u64 64),(R Z3935 u126 126)⟩,⟨Z1125,Z2056,Z3331,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1177,(R Z2196 u59 59),Z3425⟩,⟨⟨(R u71 Z368 71),(R Z4159 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1446 u90 90) u124 124),Z2436,Z3665⟩,⟨Z758,Z1634,Z2762,Z3868⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4097 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1205,Z2258,Z3510⟩,⟨Z535,Z1553,(R Z2486 u128 128),Z3733⟩,⟨Z811,Z1712,(R (R Z2805 u114 114) u126 126),Z3900⟩,⟨Z1020,Z1958,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4005⟩⟩,⟨⟨⟨Z187,Z4118,Z187,Z187⟩,Z1227,(R u14 Z2333 14),Z3572⟩,⟨(R (R Z625 u5 5) u9 9),Z1572,Z2613,Z3784⟩,⟨Z871,Z1817,Z2839,Z3923⟩,⟨Z1076,Z2030,(R (R Z3263 u123 123) u125 125),Z4040⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1365 u28 28) u59 59),Z2394,Z3618⟩,⟨(R u7 Z713 7),Z1594,(R (R Z2695 u114 114) u124 124),Z3829⟩,⟨Z932,Z1869,Z2889,(R Z3940 u12 12)⟩,⟨(R u7 Z1135 7),Z2061,Z3339,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1189,(R (R Z2219 u105 105) u123 123),Z3456⟩,⟨⟨(R u65 Z424 65),(R Z4163 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1470 u30 30),(R Z2458 u64 64),Z3675⟩,⟨(R u14 Z772 14),(R Z1654 u128 128),Z2767,Z3876⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 Z1909 37),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z3987⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,Z1212,Z2267,Z3530⟩,⟨Z579,Z1557,(R u57 Z2497 57),Z3756⟩,⟨(R u1 Z823 1),(R u106 Z1749 106),Z2811,Z3907⟩,⟨Z1025,(R u37 (R u7 Z1974 7) 37),Z3226,Z4010⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4122,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u57 (R u26 Z1242 26) 57),(R u14 Z2345 14),Z3579⟩,⟨Z644,Z1580,(R (R Z2619 u52 52) u59 59),Z3792⟩,⟨(R u26 Z879 26),Z1825,Z2855,(R Z3927 u114 114)⟩,⟨(R Z1101 u30 30),Z2035,Z3320,Z4045⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4147 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1388 u89 89),Z2406,Z3635⟩,⟨(R u7 Z720 7),Z1600,(R u37 Z2706 37),Z3835⟩,⟨Z945,(R u37 Z1880 37),(R Z2907 u128 128),(R Z3946 u12 12)⟩,⟨(R u7 Z1145 7),(R u106 (R (R Z2165 u74 74) u105 105) 106),Z3353,(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,Z2229,Z3488⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R Z4167 u126 126),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,(R (R Z1495 u89 89) u125 125),Z2462,Z3696⟩,⟨Z790,(R Z1658 u128 128),Z2771,Z3880⟩,⟨Z1002,Z1931,(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨Z178,Z4107,Z178,Z178⟩,Z1219,(R u37 Z2285 37),Z3550⟩,⟨(R Z594 u74 74),Z1562,(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R u65 Z843 65),Z1765,Z2824,Z3911⟩,⟨Z1051,(R u101 (R u71 Z2000 71) 101),(R (R Z3234 u59 59) u64 64),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4127 u124 124),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1253 57),(R (R Z2379 u78 78) u126 126),Z3594⟩,⟨(R u14 Z654 14),Z1584,(R Z2643 u113 113),Z3820⟩,⟨Z902,(R Z1842 u52 52),Z2863,Z3931⟩,⟨Z1119,Z2052,Z3324,Z4049⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4151 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1392 u123 123),Z2412,Z3649⟩,⟨(R u71 Z736 71),Z1606,(R u101 Z2729 101),Z3858⟩,⟨Z952,(R u101 Z1890 101),(R u57 Z2923 57),(R Z3950 u12 12)⟩,⟨(R u71 Z1161 71),Z2177,Z3380,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1172 71),(R Z2193 u59 59),Z3388⟩,⟨⟨(R u71 Z365 71),(R (R Z4156 u114 114) u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1437,Z2432,Z3658⟩,⟨(R u71 Z746 71),(R (R Z1631 u28 28) u64 64),Z2755,Z3863⟩,⟨Z967,(R u101 Z1898 101),(R u57 Z2928 57),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1201,(R u106 Z2251 106),Z3506⟩,⟨Z525,(R (R (R Z1549 u78 78) u90 90) u126 126),Z2483,Z3721⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),Z2795,(R Z3895 u12 12)⟩,⟨Z1017,(R u101 Z1937 101),(R u57 Z3124 57),Z3998⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,Z1224,(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨Z599,Z1568,Z2594,Z3778⟩,⟨(R u26 Z866 26),Z1799,Z2834,Z3917⟩,⟨(R Z1072 u69 69),Z2026,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4037⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4140,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1358,Z2388,Z3615⟩,⟨(R (R u14 Z676 14) u30 30),Z1590,Z2683,Z3826⟩,⟨Z922,Z1866,(R (R Z2884 u52 52) u64 64),(R Z3936 u126 126)⟩,⟨Z1126,Z2057,Z3333,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2214,Z3427⟩,⟨⟨(R u71 Z369 71),(R Z4160 u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1447,Z2439,Z3666⟩,⟨(R u14 Z761 14),Z1635,Z2764,Z3873⟩,⟨Z982,(R u37 Z1906 37),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4098 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1206,(R u106 Z2260 106),Z3512⟩,⟨Z545,Z1554,(R Z2487 u128 128),Z3752⟩,⟨(R u1 Z814 1),Z1724,Z2806,Z3901⟩,⟨Z1021,(R u37 (R u7 Z1962 7) 37),(R (R Z3183 u30 30) u58 58),Z4006⟩⟩,⟨⟨⟨Z190,Z4119,Z190,Z190⟩,Z1228,(R u14 Z2339 14),Z3574⟩,⟨Z637,Z1574,(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨(R u26 Z873 26),Z1818,Z2841,Z3924⟩,⟨Z1083,Z2031,Z3317,Z4042⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4144 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1366 u28 28) u59 59),Z2395,Z3619⟩,⟨(R u7 Z714 7),Z1595,(R (R Z2697 u114 114) u124 124),Z3830⟩,⟨Z935,Z1870,Z2897,(R Z3943 u12 12)⟩,⟨(R u7 Z1137 7),(R u57 Z2076 57),Z3341,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1191,(R (R Z2220 u105 105) u123 123),Z3458⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4164,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,(R Z1471 u30 30),(R Z2459 u64 64),Z3689⟩,⟨(R u14 Z773 14),(R Z1655 u128 128),Z2768,Z3877⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 Z1910 37),(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨Z160,Z4102,Z160,Z160⟩,Z1213,(R u37 Z2278 37),Z3531⟩,⟨Z581,Z1558,(R u57 Z2499 57),Z3757⟩,⟨(R u1 Z825 1),(R u106 Z1753 106),Z2813,Z3908⟩,⟨Z1028,(R u101 (R u71 Z1988 71) 101),Z3231,(R Z4011 u114 114)⟩⟩,⟨⟨⟨Z285,Z4124,Z285,Z285⟩,(R u57 (R u26 Z1244 26) 57),(R u14 Z2349 14),Z3589⟩,⟨(R (R Z647 u69 69) u78 78),Z1581,(R Z2620 u59 59),Z3813⟩,⟨(R u26 Z882 26),Z1833,Z2856,(R Z3928 u114 114)⟩,⟨(R Z1102 u30 30),Z2048,Z3321,Z4046⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,(R (R Z1389 u89 89) u123 123),Z2408,Z3641⟩,⟨(R u7 Z722 7),Z1603,(R u37 Z2712 37),Z3837⟩,⟨Z947,(R u37 Z1885 37),(R Z2909 u128 128),(R Z3947 u12 12)⟩,⟨(R u7 Z1146 7),Z2170,Z3357,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,Z2231,Z3489⟩,⟨(R (R Z515 u9 9) u12 12),(R (R Z1496 u89 89) u125 125),Z2463,Z3699⟩,⟨Z791,Z1659,Z2772,Z3881⟩,⟨Z1004,(R u101 Z1932 101),(R u57 Z3116 57),(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z179,(R Z4108 u114 114),Z179,Z179⟩,Z1220,(R u37 Z2291 37),Z3551⟩,⟨(R Z595 u74 74),Z1563,(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨(R u65 Z849 65),Z1773,Z2829,Z3912⟩,⟨Z1054,Z2011,(R (R Z3236 u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4128 u126 126),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2382,Z3609⟩,⟨(R u14 Z656 14),Z1585,(R (R Z2644 u113 113) u123 123),Z3821⟩,⟨(R (R Z915 u90 90) u114 114),(R Z1843 u52 52),Z2869,Z3932⟩,⟨Z1120,Z2053,Z3325,Z4050⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1393 u89 89) u123 123),Z2414,Z3651⟩,⟨(R u71 Z739 71),(R (R Z1627 u28 28) u30 30),(R u101 Z2742 101),Z3859⟩,⟨Z958,(R u101 Z1891 101),(R u57 Z2924 57),(R Z3952 u12 12)⟩,⟨(R u71 Z1163 71),Z2179,Z3382,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
