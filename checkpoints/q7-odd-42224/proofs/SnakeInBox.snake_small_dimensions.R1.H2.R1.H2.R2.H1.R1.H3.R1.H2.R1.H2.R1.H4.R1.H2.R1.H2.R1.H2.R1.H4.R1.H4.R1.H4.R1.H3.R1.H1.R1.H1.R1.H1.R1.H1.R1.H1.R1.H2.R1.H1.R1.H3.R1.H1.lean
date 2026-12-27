import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (lf 286725) (lf 486415151055323172) (lf 1810525) (lf 3326211)) (node (lf 1812111379) (lf 12617949362) (lf 6778806307) (lf 3252619)) (node (lf 103914654638235) (lf 55530505183301) (lf 4501501009324950700074) (lf 103914654638235)) (node (lf 11476983971) (lf 53331750395921) (lf 67076786634802) (lf 11476983971))) (node (node (lf 13221601413) (lf 11879702699) (lf 15101304989) (lf 3326229)) (node (lf 30238247673875) (lf 1107989974220062870) (lf 59930162274341) (lf 138548935098396)) (node (lf 10671579287) (lf 179227241136199) (lf 13429720636300764741676) (lf 10671579287)) (node (lf 99517413499043) (lf 1728659) (lf 16577781943) (lf 99517413499043))) (node (node (lf 9887797112474236461060) (lf 11879702701) (lf 12913153249393756520478) (lf 3244351)) (node (lf 118209782145171) (lf 35738356211743) (lf 495453140528414790) (lf 117659958689846)) (node (lf 53328528744465) (lf 119311039013061) (lf 139104127393965) (lf 53328528744465)) (node (lf 1324114368627269666) (lf 47834259308566) (lf 8389607532) (lf 1324114368627269666))) (node (node (lf 5435957257) (lf 3557187603) (lf 53332622835744) (lf 3195229)) (node (lf 118757994471574) (lf 1144019871287591070) (lf 15638257893) (lf 117661166649416)) (node (lf 123708011454621) (lf 7315529805) (lf 16040960209) (lf 123708011454621)) (node (lf 1044931881714614408) (lf 1008925627905540248) (lf 69827176415294) (lf 1044931881714614408)))) (node (node (node (lf 1335443) (lf 8707709976289488486564) (lf 68725987057741) (lf 3227913)) (node (lf 5570224147) (lf 1499191) (lf 15772459235) (lf 98966247473176)) (node (lf 990895282853224588) (lf 13758963909) (lf 15906726059) (lf 990895282853224588)) (node (lf 1351717) (lf 15101206733) (lf 2023603) (lf 1351717))) (node (node (lf 40133852274697) (lf 11745452199) (lf 16980353181) (lf 3326231)) (node (lf 47832447000599) (lf 139101174472885) (lf 486445941139210276) (lf 138550008840236)) (node (lf 14966841503) (lf 15436792007) (lf 139104127639781) (lf 14966841503)) (node (lf 12148056197) (lf 14832787653) (lf 8389615723) (lf 12148056197))) (node (node (lf 253969) (lf 11879686289) (lf 140202833862875) (lf 3178821)) (node (lf 963870386419851410) (lf 69823216672815) (lf 128108608413863) (lf 1572928)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 69826438291503) (lf 87046200935750735069642768)) (node (lf 12282355879) (lf 9076798002144061571222) (lf 139105067180253) (lf 12282355879))) (node (node (lf 2951695242168969035784) (lf 12148170915) (lf 123710025212065) (lf 3244383)) (node (lf 1270064574955216914) (lf 4362584112) (lf 1908967) (lf 125358687682646)) (node (lf 123708011454609) (lf 7315496973) (lf 130857723298000) (lf 123708011454609)) (node (lf 1342130966160039970) (lf 8255152219) (lf 1148555360443678910) (lf 1342130966160039970)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 12839492372788972978204) (lf 3162383)) (node (lf 945853788618670227) (lf 30239925518358) (lf 15772442787) (lf 117657945423896)) (node (lf 4228112411) (lf 125907571875973) (lf 1941613) (lf 4228112411)) (node (lf 29140078338053) (lf 15101206673) (lf 1859795) (lf 29140078338053))) (node (node (lf 10268778629) (lf 16040452263) (lf 53332690034775) (lf 3211559)) (node (lf 10256777031044749778962) (lf 103915996946589) (lf 1062977070778040484) (lf 109963242962996)) (node (lf 53328528793625) (lf 44535120437257) (lf 15906676941) (lf 53328528793625)) (node (lf 125906229502117) (lf 14497235140) (lf 17114833147) (lf 125906229502117))) (node (node (lf 1433759) (lf 11879686289) (lf 140202699612375) (lf 3244363)) (node (lf 144128933447761928) (lf 106115691372719) (lf 9076843046387410583718) (lf 1867876)) (node (lf 106113677910169) (lf 745549) (lf 17114718443) (lf 106113677910169)) (node (lf 1035927981531652258) (lf 15101272279) (lf 139104999932092) (lf 1035927981531652258))) (node (node (lf 11879456905) (lf 819754100241744018) (lf 123709890961569) (lf 3178861)) (node (lf 119857371906203) (lf 106115691421873) (lf 15638241481) (lf 138553766936676)) (node (lf 1335331) (lf 14832738501) (lf 130857454665904) (lf 1335331)) (node (lf 1053937981860438178) (lf 6376087579) (lf 9408965512754617893054) (lf 1053937981860438178)))) (node (node (node (lf 4630683653) (lf 4228243499) (lf 14832853149) (lf 3293455)) (node (lf 29138736029701) (lf 855784546461073558) (lf 59930162520133) (lf 109961632350236)) (node (lf 10805829787) (lf 1026932878649892996) (lf 68726792429645) (lf 10805829787)) (node (lf 10773348923200854310916) (lf 5839151123) (lf 17114783975) (lf 10773348923200854310916))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 53332690001951) (lf 3195179)) (node (lf 100615985504407) (lf 864795044384964764) (lf 1892455) (lf 138550545711156)) (node (lf 35736342732817) (lf 468418346611163144) (lf 15906480301) (lf 35736342732817)) (node (lf 1368103) (lf 47834326425623) (lf 17114816731) (lf 1368103))) (node (node (lf 3288473613) (lf 12953460881) (lf 1843297) (lf 3178833)) (node (lf 88520954929289) (lf 140200686117023) (lf 7047274597) (lf 109964048269376)) (node (lf 106113677893785) (lf 1925325) (lf 17114718383) (lf 106113677893785)) (node (lf 11879620745) (lf 15101272265) (lf 69827243663423) (lf 11879620745))) (node (node (lf 14027202705) (lf 3557179412) (lf 1013431976446263456) (lf 3244399)) (node (lf 144131132739452940) (lf 869299194305052832) (lf 7315742763) (lf 144131132739452940)) (node (lf 3422871587) (lf 15906480269) (lf 1007667) (lf 3422871587)) (node (lf 26941055131685) (lf 14967070875) (lf 3252619) (lf 26941055131685))))) (node (node (node (node (lf 141839281831940) (lf 486415151055323148) (lf 68725987057755) (lf 3350935)) (node (lf 3422724115) (lf 12148162724) (lf 7181492323) (lf 3187075)) (node (lf 103914654638221) (lf 55530236715013) (lf 16040960235) (lf 103914654638221)) (node (lf 12013854883) (lf 53331750363153) (lf 2056439) (lf 12013854883))) (node (node (lf 13221798021) (lf 11879702695) (lf 139103322218701) (lf 3211543)) (node (lf 47830433718291) (lf 9076653868811560468630) (lf 486445941139456068) (lf 1409068)) (node (lf 12819095707) (lf 127008023060679) (lf 15906726117) (lf 12819095707)) (node (lf 12148121765) (lf 14698602707) (lf 16577650871) (lf 12148121765))) (node (node (lf 95118293082253) (lf 12953460911) (lf 12913288357932669026334) (lf 3277119)) (node (lf 118209782210711) (lf 69823350956087) (lf 495453140528414758) (lf 123157516910646)) (node (lf 53330676293657) (lf 128107668906181) (lf 9298226494919463764140) (lf 53330676293657)) (node (lf 11745419427) (lf 51682885550102) (lf 8389607516) (lf 11745419427))) (node (node (lf 3288604689) (lf 3691405347) (lf 53332488618016) (lf 3244381)) (node (lf 118757524684936) (lf 1144019320927797406) (lf 128108608659657) (lf 125357748158536)) (node (lf 106113677861009) (lf 6241755205) (lf 16040960177) (lf 106113677861009)) (node (lf 127554490237064) (lf 1794139) (lf 69826371108926) (lf 127554490237064)))) (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 68725987057693) (lf 3178765)) (node (lf 5570256915) (lf 34638307680279) (lf 15369789603) (lf 100065759117336)) (node (lf 2214846487) (lf 125907840344261) (lf 16846282987) (lf 2214846487)) (node (lf 29140078338083) (lf 14027432081) (lf 2056419) (lf 29140078338083))) (node (node (lf 1188963496839159812) (lf 12819226795) (lf 139103053652125) (lf 3244315)) (node (lf 47832446984211) (lf 106115557073053) (lf 130307497681093) (lf 100067638165556)) (node (lf 1318945) (lf 1646665) (lf 130307900350637) (lf 1318945)) (node (lf 15369412773) (lf 14832836805) (lf 8389615707) (lf 15369412773))) (node (node (lf 148437157003280) (lf 1450157) (lf 123710025195679) (lf 3227973)) (node (lf 1253401) (lf 69823216672799) (lf 9076870068535266394310) (lf 1638472)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 1648378493627318318) (lf 88521357631641)) (node (lf 15503581351) (lf 9076770979996205891734) (lf 139104127525053) (lf 15503581351))) (node (node (lf 10805715085) (lf 12148170899) (lf 123710025179297) (lf 3277151)) (node (lf 87421711769747) (lf 4362584096) (lf 15638257865) (lf 126458199326806)) (node (lf 7084274890716363292816) (lf 14027432133) (lf 130857723297968) (lf 7084274890716363292816)) (node (lf 129204227498147) (lf 6241869851) (lf 1148555360443547838) (lf 129204227498147)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 15101305051) (lf 3211535)) (node (lf 29138736029715) (lf 105015642742935) (lf 1053968771944571042) (lf 138548666662936)) (node (lf 4228112407) (lf 15369609413) (lf 68726792478821) (lf 4228112407)) (node (lf 55528894341157) (lf 1008921229187940496) (lf 1859763) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 16040583343) (lf 69825498701915) (lf 3227943)) (node (lf 10256777044239291965458) (lf 139100905971885) (lf 1044961022799544484) (lf 117659824472116)) (node (lf 53330676293663) (lf 468418346611163204) (lf 15906676909) (lf 53330676293663)) (node (lf 125905692565637) (lf 14765670596) (lf 16980599019) (lf 125905692565637))) (node (node (lf 11678236816) (lf 12953460881) (lf 1008928926708973726) (lf 3260747)) (node (lf 17593863946260) (lf 106115691372703) (lf 9076870068535266164902) (lf 1884262)) (node (lf 123705863954585) (lf 876635) (lf 16040943791) (lf 123705863954585)) (node (lf 11208532105) (lf 14564384969) (lf 1139548160517701820) (lf 11208532105))) (node (node (lf 14026940553) (lf 1482805) (lf 1013431976714764496) (lf 3244397)) (node (lf 119857371898002) (lf 106115691421857) (lf 1908937) (lf 119857371898002)) (node (lf 2617548835) (lf 15906480325) (lf 129757943038128) (lf 2617548835)) (node (lf 128654538801323) (lf 14967087323) (lf 3162371) (lf 128654538801323)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 139103053766813) (lf 3326223)) (node (lf 29139004465157) (lf 1107989974220161190) (lf 59930162520101) (lf 117658213859356)) (node (lf 10805829783) (lf 1630279) (lf 68726792429613) (lf 10805829783)) (node (lf 11611185315) (lf 1522266157846519826) (lf 17114783959) (lf 11611185315))) (node (node (lf 13490069641) (lf 1369121227842879504) (lf 69825498701855) (lf 3178801)) (node (lf 118208171548823) (lf 1135012671898615964) (lf 61029942616135) (lf 1490998)) (node (lf 53328528777233) (lf 468418346611146760) (lf 139104127590605) (lf 53328528777233)) (node (lf 56628540137507) (lf 52232641372183) (lf 2072701) (lf 56628540137507))) (node (node (lf 5435957261) (lf 1466419) (lf 53332690051105) (lf 3227987)) (node (lf 119307280507017) (lf 140200551833775) (lf 57731273498697) (lf 117660629778496)) (node (lf 123705863938201) (lf 1925339) (lf 140203773485231) (lf 123705863938201)) (node (lf 15637815461) (lf 15101272217) (lf 69826438225983) (lf 15637815461))) (node (node (lf 7674638256168252833928) (lf 29140413874196) (lf 1013430876934635680) (lf 3285391)) (node (lf 414348759850500116) (lf 106115624206496) (lf 7449960547) (lf 414348759850500116)) (node (lf 3422904355) (lf 8707854109071898083468) (lf 811091) (lf 3422904355)) (node (lf 26941055082509) (lf 14698569883) (lf 3260675) (lf 26941055082509))))) (node (node (node (node (lf 1204357) (lf 486415151055273996) (lf 53332555816989) (lf 3178761)) (node (lf 5570207763) (lf 103366241173668) (lf 6913024035) (lf 3219847)) (node (lf 121508719763613) (lf 1459208065542299652) (lf 15906726115) (lf 121508719763613)) (node (lf 15235080355) (lf 1513254010118275088) (lf 2023651) (lf 15235080355))) (node (node (lf 1122313) (lf 12819243183) (lf 16980353229) (lf 3227927)) (node (lf 30238650343447) (lf 106115557138605) (lf 486445941139456036) (lf 105564659515436)) (node (lf 12819095703) (lf 14362935495) (lf 16980484331) (lf 12819095703)) (node (lf 11611185285) (lf 14430134419) (lf 2056315) (lf 11611185285))) (node (node (lf 95118293049477) (lf 1450159) (lf 12913288357382577635358) (lf 3326271)) (node (lf 963857191877664914) (lf 69823350956079) (lf 468430992672604198) (lf 125356540198966)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 1957999) (lf 53330676293649)) (node (lf 12282290339) (lf 9076798002144061571270) (lf 68727664902236) (lf 12282290339))) (node (node (lf 5436088337) (lf 3691405331) (lf 123710025212121) (lf 3277149)) (node (lf 972865490711134344) (lf 1581121) (lf 15638257893) (lf 126457259802696)) (node (lf 123705863905425) (lf 7315497029) (lf 15906709713) (lf 123705863905425)) (node (lf 127555161342088) (lf 6376104027) (lf 140203773386943) (lf 127555161342088)))) (node (node (node (lf 1089541) (lf 8707709976289488486540) (lf 68725718491165) (lf 3195149)) (node (lf 10403111059) (lf 34088551858214) (lf 15772475619) (lf 1245208)) (node (lf 4228128799) (lf 15369576645) (lf 16040943787) (lf 4228128799)) (node (lf 55528357404707) (lf 15101206729) (lf 2056403) (lf 55528357404707))) (node (node (lf 1188989885118226436) (lf 16040452267) (lf 9298167940976811278492) (lf 3178785)) (node (lf 47832447049751) (lf 139101174472877) (lf 130307497435301) (lf 1474612)) (node (lf 35736342749213) (lf 44535120453701) (lf 139104127639725) (lf 35736342749213)) (node (lf 15369281669) (lf 120960776290500) (lf 8523833451) (lf 15369281669))) (node (node (lf 1302673) (lf 106114751766673) (lf 140202833862871) (lf 3227975)) (node (lf 18143619768341) (lf 11732417495893667069982) (lf 9076870068535266394278) (lf 1753174)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 1648386740300103726) (lf 106113677910173)) (node (lf 15503646887) (lf 9076798002144061472918) (lf 139105000063196) (lf 15503646887))) (node (node (lf 14026940557) (lf 12282388643) (lf 123710025113761) (lf 3318163)) (node (lf 120407060603027) (lf 35738289045536) (lf 15638241481) (lf 138552827412566)) (node (lf 8264866511433774596240) (lf 14832771277) (lf 1071986469257216176) (lf 8264866511433774596240)) (node (lf 129204361715875) (lf 6376087635) (lf 1148555359906676926) (lf 129204361715875)))) (node (node (node (lf 2483134469) (lf 4228259887) (lf 139103322218715) (lf 3244303)) (node (lf 29139004465171) (lf 135802505322663) (lf 1876069) (lf 98966515908636)) (node (lf 6375596055) (lf 13758931077) (lf 59930565189677) (lf 6375596055)) (node (lf 55528357404677) (lf 1728595) (lf 1728691) (lf 55528357404677))) (node (node (lf 13490004101) (lf 1450033) (lf 53332690034719) (lf 3309863)) (node (lf 100615582834835) (lf 139100905971869) (lf 1062975421309026468) (lf 125356405981236)) (node (lf 35736342732825) (lf 360328107062231048) (lf 16980484301) (lf 35736342732825)) (node (lf 125906229436549) (lf 14765719748) (lf 16980599003) (lf 125906229436549))) (node (node (lf 1187857) (lf 1581233) (lf 1144037465621479582) (lf 3293515)) (node (lf 17593863946248) (lf 140200686117047) (lf 9076870067985174806694) (lf 2064508)) (node (lf 123708011454623) (lf 181426532859980) (lf 17114718439) (lf 123708011454623)) (node (lf 11879637129) (lf 14564384921) (lf 139104060407996) (lf 11879637129))) (node (node (lf 11879587985) (lf 29140480991253) (lf 1013431976714764448) (lf 3309933)) (node (lf 1286173) (lf 106115624304816) (lf 1925227) (lf 1286173)) (node (lf 6644080675) (lf 13758931085) (lf 1007715) (lf 6644080675)) (node (lf 128654538793122) (lf 14832853203) (lf 3195139) (lf 128654538793122)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 15101305037) (lf 3178773)) (node (lf 10182728842672787832836) (lf 1107989974220161174) (lf 55531981545509) (lf 125354795368476)) (node (lf 12819112095) (lf 56630687899719) (lf 59930162339885) (lf 12819112095)) (node (lf 12148056227) (lf 1761491) (lf 17114783927) (lf 12148056227))) (node (node (lf 13490135177) (lf 11879702701) (lf 69825364451415) (lf 3244337)) (node (lf 118209782161559) (lf 1564735) (lf 61029808365639) (lf 105565330604086)) (node (lf 53330676293661) (lf 114912455614661) (lf 139104127590573) (lf 53330676293661)) (node (lf 56628540203047) (lf 51682885648454) (lf 68727732019293) (lf 56628540203047))) (node (node (lf 2214731785) (lf 3691421747) (lf 53332622934096) (lf 3293523)) (node (lf 87971199107208) (lf 140200551833759) (lf 7047274569) (lf 125357211287616)) (node (lf 106113677893777) (lf 15705260236) (lf 1144045712696983726) (lf 106113677893777)) (node (lf 96768164659336) (lf 14564270233) (lf 69827176546398) (lf 96768164659336))) (node (node (lf 1204243) (lf 3557064724) (lf 1859683) (lf 3309935)) (node (lf 414348759850500108) (lf 106115489988768) (lf 8255299691) (lf 414348759850500108)) (node (lf 11208532131) (lf 1712209) (lf 811059) (lf 11208532131)) (node (lf 59926672416805) (lf 16846119067) (lf 3285391) (lf 59926672416805))))) (node (node (node (node (lf 1335429) (lf 6936768500368374268044) (lf 68725718605853) (lf 3211529)) (node (lf 3422740499) (lf 12617949348) (lf 15504023779) (lf 85772107743256)) (node (lf 990879889489084556) (lf 1459221259950268420) (lf 16846266603) (lf 990879889489084556)) (node (lf 8338730055520019054755) (lf 1513262256791060496) (lf 2023635) (lf 8338730055520019054755))) (node (node (lf 40133852209157) (lf 16040468655) (lf 14832738461) (lf 3277079)) (node (lf 47830836387863) (lf 106115557138589) (lf 468429893160960036) (lf 125355869110316)) (node (lf 14966579351) (lf 15436677319) (lf 15906726061) (lf 14966579351)) (node (lf 15369347237) (lf 14564352197) (lf 8523849851) (lf 15369347237))) (node (node (lf 918828892453707908) (lf 12953460909) (lf 123710025195735) (lf 3350935)) (node (lf 963870386419859607) (lf 69823350956063) (lf 495452590436827174) (lf 138550679928886)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 69826438324327) (lf 87045020344130017658339344)) (node (lf 15503515811) (lf 8191327264458147414166) (lf 8389492828) (lf 15503515811))) (node (node (lf 5436219409) (lf 12282405043) (lf 123710025212113) (lf 3211615)) (node (lf 118757994471560) (lf 35738356162593) (lf 15638257865) (lf 138551887888456)) (node (lf 123708011454617) (lf 7315628109) (lf 15906513073) (lf 123708011454617)) (node (lf 127555161325704) (lf 6241869907) (lf 1148555360443678942) (lf 127555161325704)))) (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 12839366271999406604316) (lf 3244301)) (node (lf 12013723795) (lf 34088551858198) (lf 15504007331) (lf 109961363914776)) (node (lf 6375612447) (lf 13490495621) (lf 9224444023324234498218) (lf 6375612447)) (node (lf 55528894275619) (lf 14027399313) (lf 2056371) (lf 55528894275619))) (node (node (lf 9731907717) (lf 12819226791) (lf 1826911) (lf 3178789)) (node (lf 10256632915856673923090) (lf 139101174472861) (lf 1062977070778040516) (lf 105565196386356)) (node (lf 35736342749209) (lf 40136939708425) (lf 16980484325) (lf 35736342749209)) (node (lf 99517413499013) (lf 14765719762) (lf 8523833435) (lf 99517413499013))) (node (node (lf 1433745) (lf 12953460909) (lf 140202833862815) (lf 3195211)) (node (lf 18143619751945) (lf 11732696719070564040734) (lf 8781695141208057757862) (lf 1835104)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 16040943847) (lf 123705863954589)) (node (lf 127005875298467) (lf 9076798001593970114710) (lf 139105000063164) (lf 127005875298467))) (node (node (lf 10805715081) (lf 12282388627) (lf 123709890961617) (lf 3342687)) (node (lf 86871888846994) (lf 4362469408) (lf 1908965) (lf 126459138850916)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 130857723101360) (lf 8265006124671624773776)) (node (lf 95669055742114) (lf 8255168603) (lf 1148553160883421374) (lf 95669055742114)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 16980353243) (lf 3260687)) (node (lf 29139004497941) (lf 135801968320663) (lf 59930430972003) (lf 1277980)) (node (lf 6375858207) (lf 15369543813) (lf 68726792478765) (lf 6375858207)) (node (lf 55528894275589) (lf 6107619411) (lf 1126035161941164210) (lf 55528894275589))) (node (node (lf 10268844169) (lf 35737416622125) (lf 69825498701911) (lf 3326247)) (node (lf 118207768879251) (lf 139100905906333) (lf 1062977070777794724) (lf 126455917625396)) (node (lf 53328528777241) (lf 468414498119122952) (lf 16980484269) (lf 53328528777241)) (node (lf 8412526040113556504708) (lf 1761367) (lf 17114816747) (lf 8412526040113556504708))) (node (node (lf 2214731789) (lf 1450129) (lf 1144036915530088606) (lf 3342667)) (node (lf 17593863929864) (lf 140200686117039) (lf 1908841) (lf 2080894)) (node (lf 88521223381137) (lf 1794253) (lf 16040911023) (lf 88521223381137)) (node (lf 15637815463) (lf 119311441666201) (lf 2089087) (lf 15637815463))) (node (node (lf 14027071633) (lf 3557179428) (lf 1013431976714698912) (lf 3211631)) (node (lf 51129505521685) (lf 106115624304800) (lf 7449976939) (lf 51129505521685)) (node (lf 2886000675) (lf 15906611405) (lf 1007699) (lf 2886000675)) (node (lf 1417261) (lf 14967070931) (lf 3227907) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 7449600047) (lf 16980386013) (lf 3227925)) (node (lf 1237015) (lf 1107986125593821334) (lf 59930430971941) (lf 126454307012636)) (node (lf 14966595743) (lf 179227241021511) (lf 68726792233005) (lf 14966595743)) (node (lf 15369281699) (lf 1794259) (lf 16577781975) (lf 15369281699))) (node (node (lf 900803498022609028) (lf 106114751783085) (lf 69825364418591) (lf 3309873)) (node (lf 100615985488019) (lf 35738356211759) (lf 61029808136231) (lf 109963377180726)) (node (lf 35736342700049) (lf 119311039013063) (lf 130307497500845) (lf 35736342700049)) (node (lf 1324087980348203042) (lf 51682885648406) (lf 68727664902236) (lf 1324087980348203042))) (node (node (lf 3288473609) (lf 3557187619) (lf 53332622934048) (lf 3178845)) (node (lf 972865490711134344) (lf 864796144030826654) (lf 7047258185) (lf 138551351017536)) (node (lf 123705863938193) (lf 6241787981) (lf 16040960233) (lf 123705863938193)) (node (lf 127555161342116) (lf 123709622395033) (lf 69827176546366) (lf 127555161342116))) (node (node (lf 1543675923) (lf 103366241173668) (lf 6913040483) (lf 3342703)) (node (lf 414348759850450956) (lf 1613893) (lf 7449960491) (lf 414348759850450956)) (node (lf 11476967587) (lf 53331750395977) (lf 679987) (lf 11476967587)) (node (lf 216197523944275980) (lf 9224371956933029675162) (lf 3293443) (lf 216197523944275980))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97414644cf899e16142694199905217e431786510a320662323c5b51015191632386448c6f191c31b46218c8e18821cdc66d07350d563368354809719b402540038cda000a2fdc67b0bf5185634086148c671a0431946258d02189230fc6810c3d1936340864c8cab1a143d145f58d0a17d230cc6850cc11836342860c8c231a0c308439b8cba0e6a30ac65b07350d5632a83548097186402546118c22012a2ffc6150095000e2ff80028bf717ec001483189e620c2405c39f10151efe1ee87be8f7713643dd479189de1e4238fc2290e3d07c611681f090ef1b4c26e86ca90eb07340ef487385aa0bea3dcc59f0646132a30bc6170095190e00187b90c450b3632182cc90e302a436645f58bea000a437c02f03b9089603a822490db15f4252486b81820a722f9c003033217cc341862e8483094412080528bef000c2fb862a8c9f0d542a5864f0d0a19da434c5a301860a72433c58f0535003600685f88b8b169c2e248658a6612da0c1c1830b2d218e01b80dc90c313bc2b9485f887e10f43a5462d8c5a012a42ec45d065a0ef20a3c04b028e18b630886830c59216e0c4870c879b14cc0d384b6878f0f1c2c383cc9047027c07046438c86012a30bc67b0c2d1ef62aa87bd1045216636786d710af10dc36648558a7215ba429c1a503cd214627385550ae1213e05b83c88f13069c3c4484d803e12ca425c401106d212614e829b01721e4a423c1c9053521162b8857306ee140c1ae43f587ea0fcc1e2484385a60b4402945ef85b60b74029407b806e01ea2f6c5ef0b0617b2420c4ef107f148c41ec489096120ee2e3851b0da120e63d38276906f169c2e14835890e208a419c25505f514363d3827883e314340f8483184ae20be01d81e4905b0e5c21883bc9057169c2f048298d0617cc001464b8d02192a413c03d03c9209604f83c08c131a0430448238b32155426548218b06207e29a85cc903b0f2c1e683a308a9206e0fb82b89033102c2e146578cae0d5240bc5030ae1205612e82909027161c1d6481188520eba407c09704f120361ce83d3075d202e20b83fe90130e0c19c476b853e0a74117876a900f0af4151480584ce0a0a401c2830b2a0ec2400c58305351ffe24184850e11029605280a10e1d1ff6054828e849b0c74262423f849a08fc02947fb826e118a309c61300951fe623f84c08fef16c436b47f585fe0cda1c2c385009619643418610844306e414641f3844207ca3f9c13d05dd1c0615987008fe3138425846518ca20d523f7c13505d51fb623f84a28fc702343f147eb857a0a6a3f4c1a709611f9e060829e8fcb03640ee46538cca17f61aa85fd0ca50606114818103e91f8e09080f28fc3099c14f472f82a61cba3efc5a704091f7625287db8aea17023ecc4170fa51f5e0b1825305f51f5602582cf0c87185c33d86428c3b000c04e85f30d0618723e9c39f07651f4615485d08f9f121c18684e309651f360d6831709651f2e2a7848d0995111e22383a307891f2609582ea8f8f0e7c1d647c5848a014a3e1c5230f83122425747bf80660c3c1a547bd8b1617a23b2c4f30ae5096612c87648f7711fc25247b98d0a17d23dbc32909d60c923dac5a70b811e6629285350f311ece27b84fb09451ec619b806106651ebe2bc85e08f5b156412285708f57059c17e47a98a8e17723d3c5790b851e9618684ae8f47193c1aa47a184ce0a023cfc52f0db918a62148603873a0eba27cc62906aa180c32b4205886e17820f4c1ff040a13e40f4479d8b220eba3cdc5b30f3316d41ae479788520abc2e8479585ae0b64029417d83ca05f40f347938392014a007c00f04f91e4612581a703cd1e3e0cf81e28f1b121c25741a183420a123c5c53d09611e2624384b28f0f14bc2584785849614dc2b9478380be0bba3c0c1a30eff092c0f3477d86e60dc42e6477b839a078a3bcc5b10b991dde2d3851b0b811dd62c284b08ee70c342594771838a09b414f476f88fe1364253476983921da4168876d8b120a82112c2250ed70474029476985a20a623b3c243039207923b2c24300a506de0f381e502fa06da3b1c19d04fd1d8629b85ce8ebf0e7c1d7475d8b9e17542d982de8eb716441d84759871a15ca3abc24b04aa1a923aac2470346077231cc6850c711d4e1d080908ea3163c140474f84aa15aa3a6c3dd01c51d2e02583550c261a14327474985360a7c09280c48e8f0bfc1d843a78b220e9c2594745885217423a1c2c305d11d061ce83ca8e7f09ac140473d890e1394266473b886e0efa39cc13505dd1cde1ce83c88e6b10a42e94733873a0f12398c5110b811cbe0b280528e5b09540a882fa8e57009406a4729809600b430886830c091c9e28884010b8d186e02586030c351c96205845e8e47062413b4721832609da38fc18103a11c760aa816900a51c6e12a81de8e33083c106817f03e91c5e0a182ea8e2b06ac1414713827a0baa388c4ef04ae079c03985728e1f000c02585f50d0a184a2fcc0030bef17e42fb470d84ba09da385c25d04f10b7e20b842506b90136026804f05bd1c2600183550bee1a0432847078552173a300c0030c061802382c24b0ad51c0e025823b0c221a0c31d4701834609fa37fc5b70b720d7237ec19d0352002a37dc4e9039a079237cc0ad08720b0437bc3bf0afe0a3a37ac4050862117a379c30d0759) (ReplayFast.packedGroup 6 0x62402c86d3000613ac068868d007a1dec35d81930d460f7409c87c901bd034604b827901620164369813505d60bbc11a82bd012e000c275818904b6097435d81cd0b420a8c0f0809f004a034202cc0b103261a8c0cb818f0312000c195848109b204c436785fb02721a3404b813504f20bbc130866d01ee17d4315860700b200b4475811301a117ee2fd82e8827300f41ec81390d761eb40ee823d04821cbc43a47ad83921cbc0734139807a097416082c3057e09e436b80950bf217fc09c82ef046a0e3427981e10f5a1cbc34141318162065c0c78189000604f417582ef02621a3401e813d05de08d427981e68263085409e80970262035c02f88ea90eb02e407243eb81ce046c07140b180060cac240827704fa096c12e825f04c2025c04d86bb10521a3432480b109ae136436981cd007a168414f81e501721f12058c4a7094a0d94182400387d6000c36584df090209dc13e84a7094a097c130809701360bfc2fc868d0a2202c4367813d05d61ef4200840b0daa201e1d9858d0b991ef610a846308be019c08b85fe87d7000c36584df09021fcc367827704fa129c04b82ff0d1a02c61ed83b50802107c3d386d480071b2c26f8481031e065c05884b9064e000c3f986cf05de0ba4096813502721a341ed83eb0d7622d4366831d0982131410f81bf0c6617fa1f5c25d07d609e404a85f887d70bbc174812d02720afc2ff4003832e063c26f848107d6025404b80030d1a18fc3de806700be0cec19c82ff063a1b341ce83d507611ef624084df01ee24821f5c0f7032e09e4130866d0c5618f44908059809204e402c80f901fe0fac07445fb85d604b409c80f70bfe17e4336892681ef085c10984c28163065c0c781890d961b4c07b8235100e025404b8275000617ec2fa86350c4e02c4175812d0272184c10984d309d221d435d40b18da608540e080b10b32168448c86d681630af434682350312222c35d82c305820a4436b80b1076e0c9427487bc91170734150829b03ba02d413680310015201e13c825b04ba19b435d81cd0b42222c346813501a60bac04f88069117097435d85a1039a096c24e82bd053e077417580b9006e04b409c8053042217fa07bc88b0daa03dc1748279057a127207bc193032e063c04a85f905de198407b851311f60662445c4df0fe61b3c24082ef026a1a341ed841f0d0a0ed43c2c2ff1116128a24ec25b04ba1aec24bc1cd0b420a6a240c57d090224a424b86cb09be09e413b8095012e026c24e85f50c0e0cec01581390f05125e23f86d309d615f424b86cf027a0bbc13c8277046a025c0c4868d093300f40f34497871a125c36a857d0f0a1c8435144978aea170424b8499125524a61be8928925715f413b849b11e124a623f86d30aea15f413b819309361a8c27487850b821b52493c09504f1249613b857d094d248e0c785f89243064c11d42b98ba2173429b82b8923f13843c641f5841e081c29381f4923b153c24687b89237153c24684cc92330b0c35d4917871a15c23f4c4870a661fa241ac4e1106923c647885c080c3018402e8460922b0974407491389e615c2488c03b0691243e0b98276921b16a428b85c09217050c177487190e20352484c5470e95241e18e83c2920b199c221490384d22262480c57f078123fe05480d491fb100c47dc5ab0b8523e62e185c106ce100c328465d8cba1bfa47bc2e905de22fc15f81450e9523d60a282ee91e710e4218874a91e315d425148ef88020eba476c27d04ee026433648eb8c2617fc2fa866d012609e2436c86d04ed23a6289865091cf0b14472c2c70e95238e09b872491c301fc057481d8c4a02ba1e3c3c7079620742ca812910d1182e308860b0081236e2d688da91bf0c0c33648dd873a0eb246dc5af0e9523662bd84c091af105c1d748d58b5e1772469c30f0761234605487fd0afe0efa113c5730ad2089c2ae48cf863a1302464c75d0a4a14d416f88c906b9233612982fc9197064c13e452d8eba150429682de919316d42e848c7826e034a462c48709a1230e2ca83ae8f0f13bc3c348c187ba0ec245fc2c1117b04cc175427b832e09ea3e2c2570f8922ee12e82c3051d22e6133829a8cbb19741b88684916f0e5c1cc8708916b168c05e874091670df42b648b184da2156137800a8717098c13285f484a309441c58854915f0c343ad84b2854f0a9c34b48ad85861782455c4370bb913ee27d858091530af42f648a78a8a1772452c10b022a117a451c2170c9d22862bd84c4913f15442db85e6913b008c14346758a420d5433a489b82ea1602329c653081d2266135800a91130bf444482f6912f04fc2ff4369840207fc1b48040912b04bc1754893885e1782448c52f0b99223e29786a68d4b150435241318262223608980d28c87190c059488b8a221732444c2d304b10c2e18584e3095d221e15a85d0910b0bf417b82d3047d220e16282c70bfd220610286c090ff17fc326831e90fb11fc262487b824604a41ff4879855a1502411c43308761d2a405c53506b9068613481a08f4709a400545418ba217542d985b50a820d72220c66b08811a162c683ae8d0706e4411829081bf18bc04f80de8d030f1c1e4859f064d19ee24485968cdb097c13085f886e70ddc1b983b28cc3171c2e08407081a16a4328465d8b1a0ec232dc595076518be12e828e89a7)) (q (ReplayFast.packedGroup 6 0x7342d0803d09d61dec0f28189046a09dc174825b0fd5245e0e685a1017a26e414f82bd05d208d4274899e827704ec48b48e184c2249a45ec2c7117902be47080af010e09e24a9c95304ed2736099845e939707342d084e909a2164c14f80db824a036c4d649c9850606a443a41cf891e073a4e3c03d01c5271619b87b10055268e2c989a31161270e039856c93830bfc2b6837d066526960e689a511620a7a4dfc31707610a860e682a0937b00c401e8874937700c407341b3862e06cc25a49b9839a0a624dbc16302a2014a382c4e90e0926d615e82ea8f17069c3c549b387aa18a24d8c0e101ce02ec4d7c03700a526b63e286fa935710a41da407980f215aa0e7c1cf09a126a62f788488f1f07143c749a7809e05ba33dc67b132100e601c815701cd269601881cd05320a7c4cf822501b9268e27287cc914700c407147b789ee228a26ac4d50f6e13324d0c5290969267e0e6880f1161267627284870f9a22c42cb499b86c60cca4ccc2df10f1265e243830d0f4a1f64294853b06b926564c884b293270e942cb499186260d724c7c3130a7e12da4c6c5251015262e3fb87449313044c06a4987842a23aa4c2c1b9057a0a624c1c14301a916462c883a9096926063378444911f0e74447497f831e06624bec4e5090e10143e6807092f701cc03c81e4911f0f4c37946a9911e14cc3544979861a0ed24bbc45f06be118243cc8790d41180604980990c0125d618e83bc8e1f05cc3874973881a171a4a9c95304f925c61d0800a92df027c1e1496d85861c4a4b5c0670e9523d6441823911e9076e0ed828292d3051430d496783460a1a1dcc3b9098925960c487ba92c701fc148496184721d2a4afc25d05860a324aec4ef03561c6a4adc655046e256611c861292af064c3dd40a184ca0284148488184ba1ff2361c8810d8525562e783770ba1254e04d866c8e3b163c38e4951862e196a1b7c57106de15aa4a7c42f057a20aa4a6c5e1043e17724a5c04b0cf92526292835c909f0e9442749478a3210242e34945824a0a6c0c3822b05c118b6298852306b905263168148928714e4293835c92831d6c257493f861a0f743ad493d8fee21be20b85cc8fd313843f44249849221ba01ac4f100691fc624387f08617121c185449d8b4612721e7c5a3079d2476273891c923f14bc48f488f8a6e223a49dc5830b0a24e611582330a1d24de1f580c8926b02a446344db8606065c25344a588fe136c25248d991b20f02462c1cd0b42231201dc253007521be0d2886e8f830c3427887c0918b139446249338ece07241218933003a077a499c04f007e1d9a434c84310d2014a038c071007e078a215c2af08561752498c595078900be129802f03cd24be24781c7099921f626d887c925b0c641d9492b8b4e177a1e7c3a501820f3a494c383028a118a48bc38308c1093626d847f049923ee07d88f891d306a440248b586020c0c38448a5886e08142bb83bc824b0a7c092829a9143169c2ee488b87421bf42ca828290f3109c20c835c90eb0ec41d783710631217613582829063102c2e3480f83be00740f24807849200bc42947e78b220eca3e4c8a107811eb60e6829e8cbb062c2fc408d811a19723d5c2c50a92177a01ac0350edb06b40f347638a221ed23acc2690ec51cbe15a87238e7e0a04134800b03520a1a38ec2d70ab217a2341c43b0bc11986137884300a602fc14e403b8076079a32ec121018901c60ef807103c517de2d38818893b09bc3f34405835a0fc60cf800a85331db414c4131863a10dc26085750bb903ee2d485130b8103a60c9886c81631014219845e800710c436a80b10802000c36480fb01d209da07dc5f708621b5405884010afa03ec25284a70a220bfc40340fb88621b5420080030d9203a60c980df90f21a8a058c1310d9e02c43468097026e203c13e80d301f6117c12f8261032e22941f880e88163000c36480df0d7602c436981cd0b420a8432e803710861274391888a8cbb000c36480df0d7602c436981cd0b421bec150c2530486210c02980b9054102c600186c908621b5405880d08c9302d43a640b1897204c436780df0d76064c3dd876f04ee09f41b285150afe097c130809b00b217e41958651064e02c436685fb817a168c1ea874081bf000c36484310daa097406f82768bef04c400186c901ea135c26f84d90d961b4c2fb86bb04ba203c2fd868c8bef09540e685a10df620c401e884305f60a8408d816c81d317dc074462b8816025c28645fb84aa00f40f386fb0be30624296c70d0d7504c609886d5086312040c78197086209e404a85f90cc214642898651080f101c47d44318af21e9c3368430890309f413b8095013615e412f87a70bf210c62e08407081a23a2156c1930a3604e613b85790b8104c600186c90262135c26f84d90d961b4c1c68255122e1d642a785570a6a0d7438e841507b211ea098c13902621a3209cc0030d9204e4351819304ee15f4252851107b6107c34285cc82730ab412387aa8263000c364809704fa037e0c980d18d460ab429640b18862217202cc8290c920c12001c003016206240c7819700b21b4c27580d10d1a0f7401e877b0d76097413c80950bf2037c367813d0ef61aec45f82eb05de0af416182bf046a1b5c2ff81e10b3201540e5868300a6047c2aa865d0be1037e058818f032e) (ReplayFast.packedGroup 6 0xe607380e1006200e405b87a28c4f003435d896d0d2e1cbc06dc0db0d59160e21487450f32175206dc0cb0b060b0c12e827912be22ec389870d00fe036a312c13d12320baa2c1c00d0d7503a626f80e88a8313643fc443b8876273227cc06708c513ae0c581910c3913560d38774878f0e9405b80e3007a1a021c2c66d031609da1c0c54b0c9e19fc1c0861a868f105c4c843118b4e0b0c41b87e111590a5e15b854084db1624498423d826625a2010c021063106de03189da834b16042ec84c282af21d401183b0801b003436b40e58326249206dc01702e61872006c0db001a02be133803913d6242201cc03d00620a0c0ce81ab006725c443a400d8d9e1b2406d800d007200cc07286cc80671684188809f036e1b32006c00d01b600cc0ab81a5086e08f401e80ae847b069421b86a1058a0b1c071809f0172197419580e7025605bc230897700aa0e120d2c9df0dd9055e006803301b6055c2c383af0802069401e80af086e215a0d2c587065227ac07183eb013e0a5c42c826d11a6002c4e9892682af003401980db0622027c0ab803d10b1055e18880b9016a027c073815700a6072442c89cf124e274c11e81dd034a002a188c0e301c223d401888b10ed5003600686c88067036c01941b7886e0efc2bb84d482771394202877a81cb10dc06d8039039a13542bb83bf013e06dc070400d81b6003401c81cd0b421b3421b84d50aee0efc04f8771053e228c42a4039839a168405e849d0ee2228c005400d8276039401c85a30652160c06d800d086e0c4435b86950f2611fc26c813d007a118422f837d08021e141a34311886e0ca4188869f027a118445e82ef05d6019c16288830c22254c31d8920862310dc26c84f9063a1bd434c803d138e02d405c84f30f8a1efc34e400d8276039401c85a30b0e036c35986eb0d3604f41778235001a00f4071829709e60792006c69b027a136417582bd05de11fc24a88e511c2176c26181b9053202d4006803110e9003611a800d11de1ef2144c03d04d904ee07280390b460ca406d813b007a0c44136c30d09e20d2a09dc5a302761e4c359413b8b460a24065826d0dd61b9434f8437027604f432e88e1117a189c175426d84da10dc37a86990c4a137427c426d8b461b32072c0390b0e036c408403981b609b401e8039078e0ca407286b30d2a10dc09e846106fa13cc1a640e581ca00e41e384eb00061a7a275c4eb0d991a760be800a89d71bd434b43c78e9a09b20dbc9a7053100e6136803d01ca125406d89eb085226ac4f1803907d6039c1d786850f3a0c3c18480530b2a0e7c00581c910920d744a28225045608cc0c481b70a1e135c28889ab05fe12a2136c0db064e0f1c36684370da61b2c43b89e481cb036c275826d0e9a0ca407283118dde1a7437a86e881cb00f4278878f069a0d2c188800b116202d407280770ed51d3601e80bd0e9909b606d8327078e1b3413686d08f2710dc3c986b684db22942ca826f04da26fc00548a5886e197404f829d057a2294389862489d7036c27586d1139f00f44f584f10f1e002c1f589ce93d702d407149e9886e279e26e89e5863a13e2275c0db13c6036c19383c70512032c35686d30d9a10dc35184eb10b125be244850e89f325bc27c43c7817a0f1a4f1c2b708521a142e849e182260efa4cbc4e3132d00ce2d180bd078e27740718033064d0d1618684ed0689277e2fb869a806700cc45849dd8b4602f407180e100de1daa3d4c36500b11bd609e843705de22f4175846112ee1bd43d449db80ce1182350c82b05d604f435049d986fa118a4ebc6550cee153206dc0db0dad27561cc807f0781274e0cd824103b9269e08e89a705c1036e06d86ce93a30bac1748063046e05224e7c7c50069052e2fa8631037d036e0a580db016a261613389098dfa0a0a06dc3dd01b5215e41b86ec81b7036c369814b07aa099c14181ab139e0af414c86cd0d961b440dc824c89f30ef42bb857b0bc22614262414b8d920f740a580db07aa215c057c2890196242436986ad0daa22f43da8837114202bc1b384030a8e13e20a5c0db0296027c05e83dd10b100364a9818903ba06e40e284c300161214006465d93a21adc37286eb0d3e04f447082ef077e22f4175813b0afe0b14441804b04f209dc31f809b0cba08ea4e8c8e5077e0f0c2bb83970c4a17842ee87ab027a0b1c2a382ef08c225dc4b548e58dc21a6c09e813b117a0bac16288e490b32164484c6d3120f1b2c48386cc82970f740a547a9858a019c46d87a90e95052e0a583d510b1052e06d86d301b6052c1ea86970e2622f409e80b1058a11844bb86cb0d9a21dc1c18909026123964bb869b11b6186c05885dd0a8e195a3c9c6b10d2a1acc18e84dd027a04c42a38549114a20b409d897711c9052e06d83d5085223d40a5826f0ea603ac3c949cf8d962744366414b91ea273c06e814b0f271e4c36586cd057a274618e88a4939f0094018800b0ee2161c1d982ff0d961b3443b89b9863a0cda47ac03702ae03723c9c793053120760dc84c48fc3116c1754627903a220a312c69f063a1a62275c8bd015e189c31288f5117a178c1758549028a185a06dc5a109d6099c0e680db0fc1249e36a86a3122f1ddc36844eb8d921ab448b84eb064a272a3f5c0030da1135621b81cd0b4208142ee82bd0a8a0a6c2c984d489d7))) (q (q (ReplayFast.packedGroup 6 0x9f4385857904be00443418643086e0814030894d05991a0e02086828e3b20dc2018409117a19fa37dc71d0ce91b4e4db81c90fca1da2147c6d30df5091e12382a505e901b60368073041606040f0410b84ba1c3413c810b051d126627984988e3706740e384e90e35268e134819d05050e9e27683a6934310343d1499f87aa18ea375c2670dd5267610f854c932f056417d4289861a0a24194839d076122be245800a874f0c3445783a70765262e15a898a9313054412c49878a5e1fc237ac2670de925f62aa85e692ef13a4267496d85be0eba4b5c5290f8125a627482550a4a153c2b543f187ba0fc24b3c51110d91b4e36980371085258642182fa8dd30b54374495f81720a62124c0b900a5042e085824892b7077c0e58052901300a4404422385ee088c08d807500a5254e1ce859f0b2d252e0e384ce928b0f4c1e248c7812e231a488c0fb088e0ab43d385c30b8e09dc13d85ab12fd0e3e279838f1221134627485a1039a1342497c2a905f9219e2d3886691af156416b85ec8da7235c369453b8a761b4a3e5c7cb0da50a8e15186d2897324bc36944938972124a375c6eb0da5125e24b86d2918b2314369493793961b4a09dc13b0da50a8615086d28e7b1cf4369493593461b4a382c7050da524c64d686d28dcb1b9436946b78d6e1b4a0e7c1cf0da5139627286d2924f265c369492392fa1b4a113c4b9044d1fa63f486d28f731ee4369491d923a1b4a48dc91b0da51fc63f886d2923f247c3694835906a1b4a185c30b0da5214642886d28f9f1f3c36941cb83961b4a0e3c1c70da50c8e19186d28aaf155c369454f8a9e1b4a247c48f0da507360e686d28b331664369459f8b3e1b4a274c4e90da516862d086d289c7138c36944e789ce1b4a38fc4b90e3d074625c81d0899f133c36944cd899a1b4a268c4d10da5132e26586d28aab1554369448d891a1b4a243c4870da50ca625c83288abb12e42ae432789720c9a37dc6fb0da5138627086d290c30954430410b82160baa32ec2c30e2d05060a0865c84f7026413d48738b1a17423d9c07f077d0eae1d580e680bb017419c4735856e1cd2144c3dd05111c763be86508dd30954439859d0fae26dc38e86e88edb00c43b641c5838a1eca480c39d07aa0eba433c78d10cd1e3e04c878e81a709e412f827d0286034c06b82eb05de044c02f8011130d23962d584030b7d238e12182f4912f146c4784783912e1c4a3bfc5c30efe1702313c135012e1fbc13c82ef058e0b1412f827d0c4e035a34fc78301ad0d0e3be88ec86830ebc1d983410685111e049869e87470f9c2c0400d87460f142238451001900be0d6802e91af13a44cf8496911b0e9405b83ca8ddf160426d86ee904b21d41d8800511191bbe1cc8397116e22d4377478b89de1e2a387c30906b90fc638784f10f9a0fc214fc595072a209414f47d385fe1f4a446c01f1119234e2d485130b7d23461c785708f0b169c41585df0f0a0ba21fbc11f07ed22ee48688ad8b8e102432847e78fce12d2452c2670e291a7634e83c291470efc1de80ad10fd219e48688f88d3713bc34d41638b3a219c2f440c9800a03240b148978286102c4858215080e171c2e188e308c60d842d4811712d5225628d87dc911b24dc07146a781f6243435348778a36171a435c0bf001521960d584ef03cd218e18e84dd09890436086898890b30d8c25148579296153242ac2c111291e363c6819111d920f615f823705d120462988572900f14ac41e47f984de21aa3f0c1a310091efe27981a7061a21923bdc9910ef51ede04b89348f67067c0ef47ad8ca216ac47c478d8cda09e40498384894b064c252477d832e248a1fbc3f708ad1d961c787648e53097435d4343868615ca13fc6fd04fd14ee3be853b0f19080602f87288083043444640158406080400a80408f47147c2e347998a32171a3c9c1bf09851e3e0c8827c870b0e142fc41bd89e600f43c040a5851a0a3c0de81bb01491e2621b88d08f0b1ed441b836707ca1eda3bfc4030cb3147c28b8656870f184432c83868ef714c4257476b815224043fe474d872e0efa3a2c3e5072e0ef238cc03d09e61dfa387c4f1115d008e011800a8deb06d414146e389ba136437146ef8a32128a151c5a1039a0a8a375c5a10f59043e17582e900c6043a272c5a109c91ba62ce89a88dcb16844ce44e589ca2692150c5a1054102fe13780be8d870f7446946b789ca1e220b1c16310c5073e2d081ce8d53125435446a185521d621bac2a512cd00861ba80208d3f098413c40c38186014a282c38b051d124e2828492821f043c0a440eb825e225a05fc0bf01d6024234ec5db11b10ace15986a28cff08dc33f469b8a6615ca116c22d0e310cd619a833b09ba0c8234cc2670e011a5610d84c28cff24344b0465d80c2035230ac66d0c2a1602317c1b9004a0782313c05f002223aa264c5af086617821e4c8bf12b623da1e3c8bf121a258447b4249802e18bc03f8248801b003436b424985d20bac12484d28623164c141400d801a1b3a124c21300c61c3a06dc489134102ee1cf88d68073137c3d9400d8d92003431380db007202ec18886d481771b1c2d389190d8500e61ea839d07620ebc01c83710e46041421683f3078e24242c4826904da0f2415d800b0176234c0b7832704921324403463b92120e8414181ab1391) (ReplayFast.packedGroup 6 0x2e6147876701ba02e412c805303ca0a4c3eb428f89e61b2c14c828f0dd21b5a147c28f064e17ec4f486cc8533059c1ed80e681bb1da44db80dc83a707540e9803710860a620eac57b0afe037425f857b006e07544b0457f897e07242bf44bf8af6222425f825905e2257a2bfc0b905261f5c029457b93121b4a27bc31d0f9113961f9845285430c74431857b07810a3e150828e897f0774369813b806e2582061c8c502761cf42728935092e0c9401b8233018512f602087d48977107c2ea44818b86137c20485c10a26237c4e788f888f70f441ce859b13d5059613e890d03221c220a9c16502a6014a02cc481032e063c02c4437847208dc2ff405990d20162165c2130e050a4622b8476834b0f641c6847a828f0d5c1c484770252115a00bc38d0ad1000621b828b04ba0504065872d114217dc00082c305960b240a38409080609dc13c87b5002e13dc32b8621013a02143d94147897a051c22f41418d1a10dc0a088a10bee00041db80a9034a0efc195857f072a0f84477414185160a4400082c9059610dc1db869301521edc0a08815077e0f0c02583950aee19f445581a5097e0cac1f083af10f213d42a5438189ee17020d2c437015205040d283c28517178c35641a5886e0a2c16482cb10fe0e0425d84bf03491cb614886d48def0cb422e45e38bc60a44327c5f70da9178e00082c30e460a9c364457f80020b2416582c3086e171422f84bd08ba13dc0a3837f01521d343a5431f880214442e2429180020b0c3648001057a0b0c18f82910d1a15fc27485e3015a062438686ac8bc7095439687d712b515fe4a686c8897b273422f43bd89ee152a1dcc41108bd0a4621b80a907860c6c000828b052206e418f83bf0aee22ac2a28976863f000421b831f01520a2c1df83c3052215dc25f88aa851715fc14583be834b06941484381886e15ec1c083bc834b0ee40d243818aea12f4455431f80020b0c15e831f086e1a343648255132e0bec34b812b0006117c368840113c50c7e00082c30d5a00ae056873f005502b615486c880b700f41ee80e680571b2437e89aa80031e2421b86f7040a178c3d780ad0aee16bc2d68545051a0ef40dc821d063612fc267838109ae117402d86110096228c46d86050c6a0d8c19d802b0002070202dc437040a16bc2f185ad0dee02b43d7828d043a15dc1de84bf070211740dc85450636133c26b831f00c20cec1b1864e80af015c02d8460939b019422e431f886e08142f185770b5a0ef418f864d1399264e0b382fa92370b0c08544418bfa110246fc1390a2609dc49288df0f5923d6135899280b317042bc85750b5216ac13c84a30b8e02541b188b500b121a628c8513080e238437d484789e21dca3fac31d004a1fd23b6c5a31086211c43446f585521c8a0f1c4f3071a0d3a092c267039a049449840bf89d2073448d40078356001c018876d0dea078c12281d0816b02d447a80bf00a5006e00d801904f927d620f85cc8277139405a813a8bdf17a41c885ee919f1374467489f8aa2227c227824082bf057c02948878836221a4f9c4af06d615a24f7c44912f9029602a80a48b9322242e489ee93e3065418184a6815702ac1e049ef85ea0bdc0aa825893db0b6412c42e18aae155417049eb889a0f124edc5550e0908b6107820900d604744ed420d845a0832120c2410add27960aa816900a5278e1fe889093bf146c3dd434d871a0d324edc22b00a51dee279877a93a71f142b849cf8efa126c1308581010a09e239ec5a10e79273633c854a93970d9c27b867493931054211835c938f08440294995907e2652379c39f08261bca447c30d111e1f0c4d6c41d08260d724bec59912f91f663ec835c8fcb167c1ce87e493570aa414349a9860a192c32848a9846a0904174844f1151269e027855d0add26961c4847a92db23140e6849d06491cf60e6873c8b9305a442143fd8b6616d44c8858d0b1613bc25785c907650fee1fd83fd0b2d253612a82f490bb06ac42e494587a61e742cf8323123a0fd43874911873e231e20983ae915b06ac41f47ff87121074239479587221e52271c4e3090e1e923f2c3231289131e23a807708e5116626384590a4a17323bdc38d0ae50d2e1a6834b06d60d72367c41f0ba118fe1ab877a898f0f644b6445987b2131a1e6c4ef079905b622c816c82df11640b7442d88b210b21f0c45907c10e4e22c839288ab116422a445388b2114a23cc4790d9d11de23b86ce88eb11d4367447388e61b3a23dc47b0d9d05960b286ce82d305a4367414f829e1b3a0a9c1530d9d05560aa86ce882b1054367441388261b3a238c4710d9d059e0b386ce88d711ac36743d187a21b3a1efc3df0d9d11be23786ce87230e44367446d88da1b3a1c6c38d0d9d11a623486ce88cf119c367444f889e1b3a225c44b0d9d112622486ce889b1134367438987121b3a20ec41d0d9d108e21186ce88431084367415b82b61b3a0afc15f0d9d119623286ce87b70f6c367441f883e1b3a0b0c1610d9d0f661ec86ce898f16342d9896c85130f7414443bb82860bbc38b83bb0b8e170c23187bd122216ac1b0878d0ce90eee0a180d30132111c1778717042a102420187ad0bfa0d5438487ff0f1a23b4335863f0cfa05cc11d854d0092017c0db84c701aa0eec222468381f622b2166c447118e025c09b827901ae)) (q (ReplayFast.packedGroup 6 0x27b417e40f9812e232a01cc0290672019406a401988fe006423f84df094e0c7426f87b1049a0c7426f847f098208740c68015063a11fc26f84c109460ccc01c851d116e1a541c340a7863a25d41e18397014e1d2a043c47f010e006412684df05de08e407c818d0de503e626f82ef046a0bac043824d037211fc18e84c1002a1eec4ef8511057a15142b7838901161b1c0b186d70bb6279a045c79b13e9021e366801506560c9c23d808681130f4439940878dae00543bb86d5083e0762042c2c30dad018628a851d0ca9006626f89f0802b00543898089046e005409e84df0d0e0c0c180847f00c2022c45e88bf022e0444230832d10fa130400c87bb0a2a195433b899c803306340fd81bf029603e43188083010a006432a406189be11fc0348061010d022e23f84df0d0e0c0c0448237047217fc3198613002a04f409981e90c3619bc180874b0a2a1eec0c681fb037e17e437c82c3088a118419684c10032021404580f8826711fc26f8089047208dc30d866f002a04f4343887d049a130c19682ed08c2176c22240898fe60052043c32d0981005626f8015046e11fc39640158d0e0c0423f84df002a1304261832d010e18c402b846300d2022420886650bfa14543dd818d037e015c17788bf12b1022628d87dd078e06340df408789be1a1c23f801509820cbc19684c304060c0c180817b070618d43198637011216040bc85f504c2021c0e9865700d204cc0a285fe80d301a423141d388fe14540e98500811311fc0ff839b0caa021404485150a02232c0e9c7bb03f20624486898303a50e0e26f847f0d0e0c04101801509820cb40bd84c3060607a42c081ff0caa145428084a50f7607e40c4890d1216074a0bdc61902f619542d485ad0822118c22e8133047a26020ffc3ed07ce11720f4c179071606fa0bdc3ef07d211720bbc43311a9005634383010772080c181801506a60bb409981450286015c42b860b0c7210cc2d785e105ce05dc0c4819303a505de23f81e903fe05ec0bb858110fa0f9c37b42ed8d0e0bac030c4df05da0d4c23f83830c66018442b85db0bb20b0c22f846107ce0cb42c0887d02f21272030c4df08fe10d4030845f08c20fa41f3832d0b0205e443e43838cf2220c2a642ed92520e0c034c3e508c1018608b82c108c20cb424e40578266051430940158d0e0c041dc82ed0a2a137c23f868706020ee417684ff0a8e080c18187bb031a015c3068619082224a400a8061026610ec22f4061925217d42a3861b0bfe19bc319844508be1174173832d093a0e2c28280890031015e31886670d0611143098057047205141c1806100d11a0e09988bf093a0cb4230843b822e0baa176c6550bfa0bb433b866504721534208843b0e950ee60fb84950a361ddc47286a713ad080e343830108fe137c18e824d098220b410e82030a360f1c3dd8683031a18cc24e420389be093423f831d09820874416868706060c0410182390df205cc3dd85150bfa195c4798665047a0ee237cc31d0982087441686f30df20f2430985f507160e6400c46f3863a130410e849d029618d41cc804b0d2b0f0408a89748407137c126847f063a130410e882d0d0e0c0c18082ed0a2a13fc3dd8203031a1a540a583990032021c1e046958df20bbc0a2860a85db19542fe86570cee199411e854d08220bb449488e68d0f11fc26f84a7094606240c981fd0a36145428e86f3027a050c39f865503a60c7441641d38d2a074c34587430d0d074e0e986d513661cbc359473f828a04cc309872d843e0ba234ac031100a1a22343c6930d12262c343421f843e1a52379c47f09be128c25381fd05dd1ba610d81be82bf22ec2e083850af2064413b414f829e057a369c52f0da6062438681ab0d5d01e603c83928da70ff42e682df09121e1a310c19f07bd05060a0869085171aac14586b28b0718842c1462987a218a2310c2af0d9113f61d984fd0769180e0e581dc8953064c254427f8766196c1d0827e89fb0e741f044fb8396209a1adc40b0ff50c1639f827e85930d6c4c642638b4e1ed4289851904ee20dc4e7849b07461942079c3d90de5006627e84fa80270c1400c801301ad028600280f2804f137c0008823059210cc2ef8651043a152432680a1051a0c8413185f9116a009c19b45bf91a616fc28c86568bf716041f385c28bc716a42d5865084cb09944b1422384460bd22bfc4e90ae107560e684e703a90d961b28361067515ee2d081cd126a0a6a262c8d713ca11da25fc47f098603dc10d82e8842f153410f821705d11276260849d098912ae2fa84c1098a18c424ec21d037d124e223814b04be243a1fcc277124a21b412f826100361ea209dc24d0276233a0c2c3a113090026133859d0b2e107c4fa8009092612ac1d9400984ce00240c2874887bf122c42343a587b20eba057c3dd015d0d3e20b87c6869b0d3c1e9832885a7279417d429981820f443a0412182420ffa149c41f08ed0a3e225847683b30f4430141d585a6210c12c882e816b13cc05a41d38fe61a5a078c449082a11da05ec655120902d601e83df069900c636685a3017a1dc4018800b04de12743fc89dd039207341eb8327016900c605e803107aa038a05ac0bd074a02d404883cf02460fe4078413b843a052a06ec863049a12142f940d98062214a05cc0b903a607540ec80d90275) (ReplayFast.packedGroup 6 0x16340918235028e04ac08d81d3018e01d4177858280eb01d42ea8359020205ac08c83b30ea60c54005824b103607cc0ce81c7030d074e4c689f5083e0f6c342411b8246051c4c6841f0202014411287c502360a8a0a3c009131a27d42d2841f01160e240288477085e051c2748568828f229c36b4123931a022c1c480510245031e08d81d9018d048e2748572820712e44a5859f06490146248800900a20e3420f81a507b21164239839707ed014600486d70dc6048c1ae89c90a6a0e244108101044e074c0ec81db0b0601442ae814f0ade051c11a81d705d20a6c48c405180120a5c29a85d50712014422b829302060dec17f86ad01ca1b420edc0f10012048c1ae89c90a6a17544fa858d03a607641c4881b049615bc2ae804f00a207920e9c0f10012048c1ae853513ea16341c48227139204042ea82b503b615bc2ae804f00a2079448083d103a507960788009075e0f6c0b5829083a70e2429a800913922694239811f0f8a269c0b540f181e2048e29285b313e903c640580f1055212ea078c0f10d5904062c785cc81e30d74211880b08561a5c4f187ea801319dc08080090892202a004c41f001213143ca80f0820316c44fa40098b6227d429a80090cee02ec1ae4009801211244c6800908ca1de2078c5ed0ac21de2004c009071219dc1ae85b108de22441c889f50c8e0e7c2b085670aca17b40918053045e203c18140098cee16c400485eb0bda161c2ac80f100a60a4c238811910420ffc1ae40f1852616c400485eb0bda15642ce897d08e201d403787790abe020a004c3db0cee0794080804f0b6225f433b853507720d74078814f0b62013436781d3073e002440d41018cee16c4367841f13ea0f6c23b8535023a05ac080864706b919de2d8852513e900762c9801d1099072e2ab85890b26072c27484cc8cdf101c486851b10ee22542e0840d032a15d432cc9a9094504b609682c105de101c4d0867e8b5f0e742d743d7871a2142096c83d05d61fbc0968064869727bc36b432387ae00f4279891d0b3e0c8c006834a8c7311f423f84d08c6f0ab436a415b82b61a5a31ac40107690aae15586968c33259c2e643f1861a0fc41d088c08c1b08c40f0460b935a1d7c1ae41b9918a0c941db803103710cce46284e1090e1b943e683328c03108434b424982a6039c0708037049117fe04b869682c3058434b45ef89b215522ecc4f311a116be18683d3076111ee223878f02bd074e23d83d103a60c9a2d6c9cf07f116061b186528a9703ac34f45318f6a169c2ef882b07ca272a1e0c12f0e0502f605e83c089db1d14329835f133505260a484bf8f1a17fa25ac237086e1e340324491883e278a08ac32d0fe1012e2d38347106e0b1c473804b07ca19f42a585dc817b045405e445f87720acc2e7858f08bd057e0af890d070a0e6c47c43a5871220421a2c25509de24cc169430b842a035c02080290e050c06125877a817f168405f40f387b20e34276830d068a03cc44787c306ba0ca4298830a85db111c1a1826191f6251c2f1421781da041a0ffc32d128107ae01886c080db092c0d384a7065a14ac036839283cb175c49e8300810707fc0f24063831e065c23f84d904c219b42fa863d0cf218c404182e905d603dc03189208107267437484c280b3136407d847f055a1c343b7827d04ee006c12f80830cda016433c861d042e12fc24984c2836312440f5850e835f06c41d284b48343068414281af12e107de17686a282c7058c35140d981b21a8a0a5c1f7029515ee38c86a284830904351420d841a1a8a0d9c1b30d45150e45486a28a7f276c351422d845a1a8a29ec7350d4501b603686a2848f091c35145398d6e1a8a29bc7050d4514ce3c586a28a571a6c35141a183421a8a293c7e10d4514163b086a28a03201c35143cd879a1a8a27fc7bf0d450a5e14b86a2837b06f435144d58d321a8a253c98f0d4512963f486a286eb0dd4351449d92861a8a22fc7010d4507d60fa86a288bb2214351423f847e1a8a0f8c1f703e107ce0fb81f288771e4435144358f021a8a219c7550d45010e02186a2808f07dc02341eb83d61a8a208c52b0d450fbe0fb8542808b011435142b7856e1a8a0f7c1f703dd082e10586a287db14fc351420984121a8a107c20f0d450aee0fb82ba87d3149c35143df8a721a8a1dcc5370d450e9629e86a28337066c35141af835e1a8a125c24b0d45068e0d186a285570aac35142b185621a8a152c2a50d450e6e28f83850bc5059612f816483db097413b88fd04f2062c04986010cb2057a0e1c491038607b40c3415180a205444d84207840e1a8a1cbc41f073a11621c5c84305e907560ea857a86030c041ae438789c214c44f9425184a21a8a1c1c4e70f7106c60d886a2847b0d1c2d3871d0efe08f417743478b4e1eac162878486730e7c1d24333873a0e844b88325080a0f7a197c23513b215ca196c5330d450c0e1ec841f12590c06212877885db13bc26a424f923e0d1c4f141a7834e1a8a114c57106de080e1c9897b009e01cc0ffc17d03a107e621c89e080cb0ba411c890d13a2186c203865912e6195a02ec06500b907a620487a283a7107c46e859b089a1ccc19e8472837325b40e6892282f7093c35141638aa217bc0b14179884a207a0b1c527113d04ce09989b705ae238a0a5c1f103de08a4266413385ee)))) (q (q (q (ReplayFast.packedGroup 6 0x26619681f680db168c3fc406384ce125a02cc52912dd012649f83f0805b053c34b401182ea06ca002c005005a1b52002c01105ca001402489e30286100421482ef0d2e025c07f81fb04f9012606583fd02e100b6016844711fa034c04c815f00220cb402c84d70092062425b883f061a01b2024c02d088e050c47e80d30132057c4858717042a004424a88ed0e1a09dc31e86410f7a15e412f823b0b8217d4024805f1396188c16780d501d202ca02cc011005a111c47e80d30132057c2528447005a050c069809900b209dc12f85f50c62004424a88fd02be1c5c48588ed0f7a15e42e089cb0afa1c3410a879280b300b422388fd01a602640af80110312045402c8575090a120c2fc88f880b300b4223814311fa034c04c815f0022062408a890b0e2e125402c8067036e17cc23181730986272c2ed85c10b520eea02cc02d088e23f4069809902be00440c4811512161c5c10a849500b2033c16084930776130c2d48380805b004424a802d00c609e413e870b0af215f40c4811b09ba035c17782e9027e04bc10f80cd0fa9035e016801100c609e42bc827d0312046c26e85c10afa07f407b80d7027e0f0206bc01100c609e42bc85c104fa07f4016830b05d501062fc8436805b00b4365403988921b5a016c02d00220f644bc402d880210842ff850c80231b4401c82e50022001436a401180821b44390825f119602640a1844705d60bbc11c8193002203c4414810d022e1814016846109be0cc4072404180221b4401c86970daa10a414b4011833204d404b82ef0fde085413e80d70616010400882008333189c09a809705de1fbc13c8239046e097425e40cf868e033c163870282eb0fb4208835c82e31a341dc853d0d2e27d404b80d282c7026c04a87088293099c45c8223053905161ac863e81d703ac34b40f184ee097c33685f50c1e10dc17782e9028a015c10c836881d70adc28240dd851a084c02b40d9849613a406c40cf8b4e14c42e140cd8b4e17042e18367019a0b1c441861100b21e3432f867105de066409a840e819b169c2e182eb0a621fbc0978148812719d429085ab0ce6170c2fc83e71135018e04b869701260264079807508420c9406e812b027e04bc06780cd01e2058c0f9827501d617e41e6817102ea0c5c005820700c6085c2d585fa842f17e40b8831712e205cc40a81750d2e108437d84f50b5226442e18615042e103c15080430cca1afc30b886b138d018e1b08062840f03cc04b8697084217042e385ab0b52194c1af806380c61b2a075c12f007219a40758347040e17042e385770b56178c221836306be0efc37084dd0675081e33986690cc6066422182070bc6103c2e1420786ce170c2bb83bf0dc213741b2419986a206620f9c03904ee23b42bc87a70cc619cc2e08367081e06661a9852082c7045441a81890dae23b4441878481e3037409f80f300ea0c940b188350dae03c43da4163825e058c25a82e882c7025c03a80cd025e04fc0b184dd0292086c27b86cc82c703cc36540dd81e601d419282ef05d6085406e80d500be016416381170dae241c41a40dd85d6032c07982ef042a044c02c805504720f3418b803f0875018e19680930132193447685f9031205cc3f880dd066a0bfc3f34059897e1c0a01cc2ed007209e40f985fe807303ec15685790afa097c12e87a70b82144428c806304fa025c32983e307ca00e436b80590b3215542a1856f07121bfc1ae81630e5100e62e0882b0bba0b1c1a3827d0132111c1a188eb0cf203ac1de82ef09b2017c1fc80d50072190a031c5790b821e9c12f80fb055a111c0cb8275068606641f280630dae0d1c415854b1105018e2bc85c10a22097407d82ad0bae018c29f41f381f60ab422380f504ee09ec0f985750b4e16ac36b897f0b8e194c1b184a309be13642f7854307ae1b2a0f9c0fb0b86170428c849b0746194a0f2c44d0dad04ce09986d683b7163c40041d7812e160c34b41d3854a05ec103407980f215a20d0c5950341061e1cf83db118d042608486968303155c11784ce828f210c17883910ae504ee1a683488247105c4f1409181820e741fd809082371cc43f841198dda0004363410188361a5a078c7850a3e145c02540e98b4e22aa056c0510dcd028e20c8696811b10cc0bd8181040d022e35f825b0ed902162a7853680eb025c30081d880730c7412684df02761bcc051803880a3014420a89e30b6a00143e887970d2e00263f586ac800b0214356805100ea002436b808d00a20d5c04583b9000a10544f180ad0d8a031e3948720815b0b0c3f788810d2e18a4366408d80a216d41ab808b077210544f180850dba1abc0c9861909be0ce436c4005818e014420a89e3010a0d5c04583d90a220ee400286dd0d5e03a436c400580a20d5c04583b90a2210544f1808501e2014420a89e3015a031c002810102320a8a002c3db073e0d5c04680050896191a08cc0c700a2105405683d9064a0d5c04582bd05d604ac27481cd099e158414782e0820302b406383d9064a164c268400587b60314002830281e31ab44ab86d0818f02ec02840ad8c52014420a85b5057202160638051082a16d42e888870d2e117c00489e306721b4436b80ad026a0bac04282bd12321b2c1338087092d031e0288075882a1a341cf83db075d01460788051131a107c04589f50b16) (ReplayFast.packedGroup 6 0x1fdc15c42c98b6a21ba163c88b10490ade153872285670a9c0ac82f705fa087c12c428783a611da135c477063e15ba11fc1f30ae20dbc1c88060845710bc15b4149840e04fc0a4421988ba05340ae823f071508160b488cc83eb140c12b822f043e13920f8c2c70cfd072e10c829a836f06a414389bb020a230a080c2c902020d720dac4d305960ba205fc6c9123602fc35d412b8d62014435c84dd063a23642a0892b01521ad415e80f70d550196355868901520f0a02ec1b50d7204ac35884dd063a1f7c49585e10a8a151c2a4842f087e019435a847f035e01741ed82eb0d5e059c425847480cb032c27781b70d5e01941e6824b065a27020dbc7630e9d06d61028050835f10fc21e885f0c36146442c85be82570edc194820501690426103813f045d03be1d48317116219ea030c1b306620b84162405f85de06dc381401f844e0962008c01f0802004402f806110761b52030c05f0022007c08480af0b1e164c2dd8425082e01841ae812b03ee03bc287412b8b1e162428189b5045d017e057826904d6017c0054011815e09a4135800b003e164c0958317002206bc05184130f061b52095c0af003e163c0958425082e0acc16e412b803e0424057840104ce163c2c4812b057a246417782150daa170c2d586bb10aa1b4419f8413083a0d740fb822e8257007c175810982860c2a077c2690b1e16240f781f1045608ba02fc593062e06d427784b2803f03bc36a8315015e09a4135800b0b2a0ebc13389510da2196c18786cb09be1aec0108109003e008c17f812b053e0bbc1758855086a1e0c15f870309d20f4402f89b90d9904ae1258269041e07d428887ed039504260958135053e042218ac0ef015e09a4135800b0cb60c3c17f89510daa1b2c368851b09be23c2077c0cb015e09a4135800b0cb60c541878595075e25442c785bb0b9a17440308293068a16542c780510a4a0f841ae821310f603bc32343458b1e162411d822f0a060d74028821307c10d0e0fb835c867f03ec4a386550e96199c0db805f11fe1112172c6db000a1aca162c1f3045d05be10382fa817713ec4db409f8daa018404f86ad0da2000c0b78193000a1a3414b8901064a0b142e68511131a255c05d89370a590b16002868d0b1a1a141d982ff0a5a1dbc49b416f87721d74001829c813f0144030809f019b1a34057c0050d59027e03086d107ba00f405780310d5a000c14b83af01c60e5404f873a815f1aec0578001101a1b32057c9190e260a5a030c6d500c202bc1498297019a1d442e940cd85260a5c43983b306e6227418c40af8daa02bc058c71300a102be03086d512320af426a8267092e1b2c368801500a1018636a8051019a05bc26a80af0e461a3414981430e260b1416386d105de08e430980b100c22594402416f8daa014448c82eb0e2e04ac02d868c819b014419f82e506861a341ee805b007a1c8c44583af020a0fac2e580cd02dd0d0e48c8716867f01441338497057a1c4c149828080271dbc3dd851d00250cf62b58225867a089218fc31f044b104c11285630abe02ac1c68844861704d43004225861602ac1c68571071a0ac4113822d044a0f6423c430b89e602aa176c13f043208ba0dfc9e504360bb2055c0ab082618b20b9c1e5029e095a055c413093a014428884010156171c37840ab80a20ddc1f784f50a0e140c39380aa817b02f44ba40ab8a220144373830b064e11fc04486ed049a0c7446787bb02e608742a681950cf218cc2fc81bf073202aa044c1e5029e0222176c46905da279219ec51108021714119c0510da9020e1198275010600dc198433982c20a9c17e43359116055c4014331843e086c029430b89d206cc12b822f08ce04a44e9430385c20d2c1ae42f18ae2079c1c8803e839b13a40e681de85db080411642d190860b44178839104ea15c2171c13f040e08ea170c19902ea0d72093c33d067e0d3a090c1270241060e247818285bb25242e742db91920b6c15486ac85b70b6c16e424f80a20ff4127852f09c214ec2a7807885bb25a412786d085b7000c16cc29111910b5e0ac82fc85ab139c468412f873a0f440a781e5025e1a0200bc4e7002d0b3630083ae8583028c3af42bb8c020ed215cc2970ba109ee1e5812704f50ade2a2822c856b0a7c39142b18f8a244a120c3e904810abe1c681a509e611cc08f80390f8a205c38740f581ea206a151c0f5057505b607a816c82df03d40b742a181ea10b20b5c0f502d5011e07a804681df03d40774107820e1a5a14fc2b10d2d0a7615b8696829b053434b404380861a5a082c1050d2d0116022869682bb057434b415982b21a5a14bc4290d2d0a4e15a869685230abc34b428f884e1a5a076c0ed0d2d0a362eb82e284f7175c22a42758bae157212bc5e70dad08ee2f586d6845f17a436b422d8bda1b5a113c44f0dad088e2ad86d6843f0b6436b421b85ae1b5a10cc2db0dad085e16e86d68427114436b420785aa1b5a100c5590dad07de2a886d683e7155436b41d38bca1b5a0d9c5990dad06662dc86d682eb16dc36b414f8b361b5a09fc59d0dad04be1e98736812309bc048411b800a0b32086c587053d03de05c8344819302e406440f1890e0e1a003c4ef000d03960d181d281af095c2ec40d589de22b2069c2250459033e125852a819b095c3b240b3817224ca02cc5b300b1)) (q (ReplayFast.packedGroup 6 0x13a40f980fb01ea144428e851b0a2a1b1c17782350ada0f241be806881f706cc1338125092e072c10b89ae81eb1b4400b805f00c6020401b80cc81bb0054373804d8a3620c201bc7f701ea06cc27481f3008e095c09487c504a20dbc1c9803701ba013207ac0150d95020600b86d100c6017c04080d7819a146c36a40cd90621b52040c4f3027a1fdc040804105de144411a82c90b9a15ac212834281031fdc27981b303e6011c12b80d70252014c08282b10302049c2294041827a11fc26c82ef0082100425185cd05fe14d429287d8808304f417587bb031a06540fd80fd01fe04440408040810f017c36880a100c6017c07a88c880c71b24031808705261fdc0ad89550202173a043c0870199037602382171261021e031808701830a4c391408780c60a5c36887f700be173428885350a4a1f6417f80870d961ab426f84a8810f0f74160870e80c7017c00b86d10d92021c36a851b01ba03ec060832b00c6136428d89df0b82171c0ca85ab0b5210244d4889680c707cc082868d02861c5c17782bd046e08e403186c10b821f542bb81f88183042c34786bf002223a4402863b031206741f089df00160304375410b89be21dc44b840105fe13f207dc8fd128e03ec1e44105873a0f4c1c18945076103ae34580050d55037605782ad0d11027641e83c6810f1b54368805f0142222c04e86d1002e017c36480a11116146c365808709be005419287dd036613a40f984cb03120c42050c6370d59027602d83dd0d860ebc48181050501021e1ea899f036e21d202fc6d100be117c00187f701d5017e36a86c900be005c008878302a5017e36a86c9002e1b4402f868d09b2135c043813d081607cc12580a11061021e15a86ad09be092c04e849f0e1a09dc3d386bb010e1b2a04ec5c10af2037202fc68d00be0274218810b0d5a068c0de88050d7d042e09e82ef0e26085420588bf09f21c0a04ec09d056a1ab408585bd022716b4130410b856a1ab43d380dd84ee06242bd86ca813b02744188112813b04e42e385c1032e102420185750b52196202fc68d013a0ad402f409d881604f43f987130e4a24a410a807f822e1c0a02fc05f0d5a032449485190a26170c3d3857504ee136c0c484a100fe09841258609138a1aec018831d039901fe47e88bf036a0afc3a5405f8d1a20c415a85c70d5a1f6c25182ff0c6a0f5407d85c10af209e42bb8139032e102447286510cae187c322805f013a01fc0f583bf08b610e417782eb042a0b3a02fc8e506aa19f42fe866b0ca218cc30f865502721c2c0c7825d11ee22fc3ed8197013a042c06e8265042a267402f81c1119e111206ec2e701b9044e15a86ac820f0a3c051835c819316f424040a188c614444594045841e01143ac88990509021e1ee803d09e61264324863500f705f4011404783660b12016c1710d11005e0288016803f0b8c00f816e802f005c36a401982f60062014c0c505b9005e01680170da20954165802905a60bec10081bf045a11ac236856f0a221b4423f84a305fe204c1d6858d045d00b60168017066205a410f8259072209ac23b81f71359000e00186ac805b005c1988169043e096410382bd0da207940e9802d010e146c1c8856f008e1a3405085c0808f096403d80c906f2011a050c5790d761ff4366408783a600e400b821f06620e44120402d802e0cc4102821f04b21b4419c82ab0a360b2c4ab86ac8053135c26c823e8033058415582f8802f014436480a1000a004401480170d721b1c3d081cb00320a8c29340198f42061447486d10c020a7c166802d03b20ecc1ec86ed05fe008418c86e70032041c1ab87e30dd5005e08f80a101961b443648029025a048400b851b026a0c941778235046e08e43f785c10faa16942bb811702260b541df80870dc104b605781a3100a1aea08fc6d1025a047c30083d9034a05cc16683b50d0a1e7401681f70b0e0abc49c822e825b1b240b580a080531b5436480a1005204b40e1401786560f6400b84d90cdd005e1c681f3002e0ac4112822708e504b609a812c83871b2400286ad0022180411183d902e60b341da83a10dfa0c3c00581c3005a0692111c6c90da200a408fc11f09be1b2a08fc51b0b8216ac43b890d0b02225a014c0cb00520f6408f816a8053032c0b581350fde215417782bf0d961c0c090802910e105ae0088153800a0a6c35640a18d1a054c0b586ad0da20284363800307b6180412488c30395028636884310141054e1ed888b137a0ebc07389ad02a611a40ba8223045a095c112893a82d71b5435686d102d60282157c3d9063e0aba16ac34b036607cc27487cb06de0d7214dc29f060909460f9857e839704fc0e5411f871a0c0418f811f08e5072e0e481ca82d71c2c0b5870d012a1df420380fb0ca105ce1ec891106ba1c3c20e83b482d710343cc411f834a0e3408f816b007201ac12081f706ba1c3c1ef837a82430794097839d07a21ffc0b9835d0332104c0908475098e05aa0b9c17503ee05ca120c24104a20d720edc22305d9056e14985d081430f6c15d860102b606944d2847500420c6411380390142041a049c13d081623f447085c30a1a118c2bc85a901360dfc13b815f0126171a0aac4e705aa0dbc03040c5840e02e409f815513ca07243b4829b03b609bc17181e501890b76103883285970954274823e8573) (ReplayFast.packedGroup 6 0x12bc001409f8962000a046c4b70005021e2458002810b12240014081865a000a03dc4ef000501ce297800280df06ac001406b861a000a034c4f10005015e388800280ab000c0f9873c8097000c0ea81b8808b1ab4001848709c21f340d580688043000c0d9848709c205143e58302802712940014009892a000e0048003013e00842fb8012804f17dc039400980121fac01040098d9200240688009004e1b7c1ba86b8804f00840468012804301bc0048003008a01ac037802700421b4402b807b000a1a3402a84d90095015636880130006169c41b80c90225012e368849f0b421b4428c851300061e1415e804b04ee015412d884880f701bc36440578042002405d402180de00240018021008b16ec14e8297013e1a92010c06b00de009c368802109b2000c040800300de009c36885190a2600842d380130012011415a86ab058613243d5865500ae0baa022c06f0a2200243578757053e068c0224021804201ae037806b004d0086037802700061444010868d00f60214040c081106d0216368851109be127c01380030026002429b854501d21c3435f83230d8101ee03780270006002429b82b50a8a1abc35582c31255009e001809f0dbd0086288806f0da2144c28c807b00421b4426f80030b4e004c00485370a8a24ac07485dd02ee194432683211012009c47386bc80f7001406340218a22002404281070006004c0048085049614dc2a280e9114210bc043829f034209fc1a08021041901be037800900f5021e35987e50d61020600984090806000c2d386d10a2603242d6865080df01bc36a80a501021aea03dc29701bd01be00482ab043100f602886b8806720dc39c84ec8027002400186d10496021c05883db002613cc01e80b503c60c6c17f830900de00cc0588013001206f4356406f88fe13643b78189103a0782019c0bf0c15004e01980b107b60024125806f00f6068c19a801311160ebc010843503ba0894105871f09d101ee00186ad12361aea037c03301620f6c0438009049608cc03784e901a6068c00981e680df1b4400180870db2137c01986bd01620f6c11985a708fe0c9c03786db063a093426081bb0a8e01ec16386ae80f70974377406f810e00cc35e80b107b608cc037863b12020cd4009826d08d20eaa037c0030da201bc357403381620f6c004824b006613cc01e857b0c9201ec0f14033816200c41db80090a4e0f6c04382330da20c9431c80d70d5a037427480d9039e00ca06ec0310196000c36886cb13ce10c412688cf043a176c08740d78da200c41db83250c720f6c36c82490422072406b84e90aae133a06bc0030da2137c1ed85a7063a279c260810d0a8e06bc3a387b0818f020435e40b18006021c3468009018e02c43648011019b033414d40d380061b44357806f0d79028636c86db0d7a0c7446780a90141033636489190fdd031e04380c6816302c435640c7801202c405dc5270d5902c634680050d91021e11980870012000c125816705f60af41ed85a70b8610044498474810b0fa40424087810e029600483750d5902861e185db0ed5021e119868d0012028404386ba8143000c00489150c0200640b082bd10562204217847507a21b32043c5c90fd60aaa040c0030da201be12e826280db01b44a783ce80b71514495404d87ea09ec1e2401782b2016a004c6d100de00241194013911626f2004c0170012013436840098102002400b80130daa000c06582a90f42095415480a0810300240018017014a1bd434980b101721b1c040888b0002021c37640b184aa000c34980b90d8e222c00086ed12020f541d889bd06e2038c15080b707e61bf44848499064e09b2052c003013e0024015c02b0dbd005e00b8009056e004a050c92f05ea0474146804f02d902362fb800280e7046c349401582361a32004c0090da20054037c51b00d71ed40014015802a000c04f86af05b21ae200ac015002f245c0014015802a004c16d86d4802b1b440c980130f76144436a8291052e1752009c003013e1b22001c01500261b44001801680c308042b540138026068c0bd82a5048e0bf419880d300d601bc07285090119005e00a80170025017e15e80a50661011e155817b05ad005e155817b008d005602f80150026005c0d9871b03e613a412a81550ad60dbc2b883ef00c20b8403987cb091a079c19281a911ea002a043c3d502ae26f40a880e704b2180c4db408189ce016c4db82430175018e0f981b3058a042410f825902aa1a3c37381ed0d7d017e00982db002f1b4402f80150026005c06b806280d3240c1414063854e018c12982590662053417b4063854e011e17a804705f9017e00980150da21fdc38382a9029214443508255125e0bd4198821b00de07444b281dc808f057419840158da202843688013002a011c35680f90d19011e14882b88083075c13e40378d1e245435f401580261b4401b8015002e035c1594037802a004c1548132802b004c36886ad0172031a009c6c90102005c031805f027a1b4401b80130082005427481f3019a144428e85150fe608d411b82390ada1c4c1be846100d2045c3a540418dce1e0c3474013806e020400b86d100c6017c09e87f7008e0054020868f05de0bac28881fd0b9a004c200864b0f79011e3fb8063008e0af405840378102005c368808700c6017c09e803701ba))) (q (q (ReplayFast.packedGroup 6 0x11e03d825513260af43da851100b615aa012c01300a21ae412a85a713260af402e40238046009400c4043812e0112012c0130002014400b807b04aa009402186b90d1a02b436380a909ba0c7412e869d0ff9010e00b85a7008e1ed441b890d0a22147c2b585450bba10f402680430ca501363da851f121a20dc386870b0316058c32940478026005c35886890d560c743b580650bb604aa021c0130d161afc04b88cf0afa09e2011c17b0102000400b807b0216033c0b6856b0722004c0588181007e183413a40198002006403d8255004608ca012c01701ee172400982d101a6051a011c5a70b861ed448683670a2215ac2a285dd0bbe0f9408b84408033004c000808102f600640b3807b02da02e42b5802305f500660098043002e006401286e08033004c00c8001008e009626e810b019e0bfc1be833b004a035a023c0170d1e025c067870b04f20e44045401980020062021c0010d66014435c85a70b8610040ec402781920522011c18101050066067839100f6011c00c884300850006000804d0046000601380b9004e0004009801700f6095402a8229040226da02ac013002e01ec12a82fb045207dc04140278d5a009c02586d4804f020400b807b02da033c02b8169072500060138001009b054c00b807b00e6037412a812302f201542b98003072601dc4bd829505f500be043819b013d009e00080170172009c03d8255016600bc36a88670d1900be009816d0216035c0408181016200fc13a89c2804f004c03d8255023a005c19386b90d6227a4359806d001600bc06c85930ed9000600080238026005c03d807301ba09542b9836d0405000632780270026056400b8327000201ec08c839d07aa240416083b1009a03840c680e9016e032401140018d76169c00085c30802240436640278d5a009c356807b00861ca403081150da9018600b869304ee1ed40c48191031620dc13c85110c3a100404f807d011e024a021c01304aa005c1558081021605b410780b10412010c38f803f03c1005e035801700d201560a9807302f20294164803a803f031400f4053846209d2022c8e102ca09e200bc01701e500d61ee806b00d205ca00bc049002e01bc1888044802f1b54009815b00d601a400b816f0652014c12a838f006a002c13785f7027e072c330405380d6102c029868b0d12097413b85c7031214440464053802601ac09b862b06b61acc355837d01521cac09d404580de053200bc01701e5008603583d90575005e00b802080830964030805280430adc010403b810a0d72010c021007601144cc80a3031a03d201dc05502b601a40bd816d006a077c073803b001607242c28660804301a4010858501c60114051818c80430104031816f008a00844cc80f50a0e07d2031c04100ab1ab4025c1150d1901160ad806b02860ecc0638970808301a40b68169021a0d7405181428043034414581150231004e020804b00260154010804504e601240d98021024a07cc274814509961334170832507aa0e744a98183029609c442783b1042605241ae80b50a1d012e025802080ab00840ae804b81860124010c04b00aa0082025c0210096054c0bb404b8d1a01140108005009605442748127025205dc072850b0ec616840928157014a018c192404b80961b7a047c0b109f9018e04880fe80430084020c0fd031d008602080210d26011400286df05960084022804100c606cc09281f309d203c4170807904ae132c0c682130649018e195815701de1a4c00286df031a0664031404182ba01440ae808f0d1a01bc0c481030d5603ac020410383120004386806f024a054c359895300220b6c35740d182821a2a047c12d02b901c60aa86bc804316ec02285f10206057408f81b3024a13a406c807101a2071c05d897100160084192812f05c2023c2cb4103808a040c3458013022b23f423d4103808a216c08140ed92e2066405182c100160f84076821307fd040e022815d024a047c08a870d032223f40af84e901b201f400581f30205057636a80450be2049e3da8511024d03be035815c800703bc001418f849e000a049c8af000500260048092828b051400141238246000a079c0f30005007600e8002831b18b4001405980b2000a061c0c3000506164308002830321040014115822a000a0bec715000505de199800280930124001417383fe000a0b8c3a5000505be2d7800281ef03dc001416d834e000a0b5c96b0005026604c800281e303c40014169894e000a0aec5390005056e310800282af138c00141558da6000a0a9c3fd0005001e003800282a31cf4001414d908e000a0a4c9950005035606a800282870e9c001413990ba000a099c289000504b64c380028253231400141278fe2000a092c4870005047e3e78002823b0714001411b8a66000a089c8a5000504464328002819f033c001402f805e000a087c67b00050436280800282170f34001410989fe000a083c83f0005036e06d8002820b26fc00141018b22000a07fc991000503f6493800281f71aa400140f992ba000a07ac7c1000503a63ba800281cf1dcc00140e5880a000a01ac0350005038e3d2800281bf00243cf40dd93c6000a06cc7cd0005035e21d800281a7148c00140d18966000a064c19f0005031e0d68002817f002418340bb8626000a05ac4ad000502c618b8002814b) (ReplayFast.packedGroup 5 0xb2403882df027e000c0fb81db01b601640bf81ee80670a5c06e402b816203b407f40158056014436a801501aa01ec03780330d1a00ac01b88370f6a2434288851f011a03fc1f18653026a1fbc0f882ee806f000434680330022005429380cc8067000401580510dbe03cc00a868d00f6004c000806f106e1ed42008511013e11f408981d9014100ae00a868d003200ac01980c102261892019c1130cba1b1a015c001003200ac00a4019802e08f401b401780021b2200ac68d015e00043468017003e014435780dd002a0a5a00bc00100261a3400c80f3003a13742d38017007200fc42587ab121a170428f81d905ca0c74019823910be029a01fc001002603cc00e84dd00721abc3da8837121a147c20081d905ca0c743a2804309d900e6000801300f603cc00e84dd064e0204085809902da092c01782ff0162027c005847d05320b944dc862f10c500663468019006f004c03d8081019e042c0b6824b021202ec0c0856b0726013c13a40178d1a005c00f80af00530004038401f80021ae400286de802f004c000868d002e03cc00e84dd003e0b9418e80250d5a001441b890d0d7a245427640258026008e08587f501ad007e000868d002e1ab400280750e161af200bc68d0032005a00ec0010d62001436c401990ce1ab200bc01300f60424067810b04960dac10140018002044c00f8019003a004c00c8001002e01ec07c8255045208044d181d0803b000400b806f00f60954088802305a6013c01f801d0505008e01182f30071008e39180008033006400086f50da9006600f80190002005c037807b030203e412a811100460bc400e817c8047014c009401f80260004003c13900de001c0058269050500662fb82b70003000400f801902ce01ec01c8832803f0064000802900260954000801900f605c4011801f002e0c9c01b80250112004c26e80410d161b042238097063a09e413e857d04be064425540418026137438689150e1606240c8818b0d22025418e85f50302181c1ae89c508261f4a012c07b02c2009401cc255002e011a012c72900f609540b8827703120584300818106ba00e40cc8024806f000400c80170d1e1afc01b8040808f0cc41c881850ae202ac14340418026058412e825502e20b8438681890322017c300818106ba00e4012c22d047611dc2b080e88047000400c808100f6033c04c816d07220cc402082270476162c04f401f8026000400c80170d621a2426e807b04aa05c4170801f0d56008c359831d01521dac03288d9057a08aa011c013002e0c9c0444019800200640118051004a011c03d82550172264c3638729057a09dc0c4822103bd)) (q (ReplayFast.packedGroup 4 0x1ec00586cb09ba07a400a831d0f5a192c3048009003602fa004c009066e27140c8800e802b001404e81ea8017004c0028049064e053c1ce83d5020a22341608093004e002a008c0170022102c09e871305de118c033821500fe1c92008c01900221b340128005006a1b2a008c013000a00d41938081029e0e741ea8105111a0b041d8800b01fe07dc0ba81b08013032c002c68d002e00140378011050500160048005002a007434488e1080e243400f840d008a194404d8384803f23842e1850d0b8e026c1cd4005803e005c346800500790056009801f0012005c00a8021000a03cc193868f01121374348831d121a13b43d3850d04ee275427540218026002400f801501e6243419386b101121374359831d09da170c2e385770b56147c05e401f8042007c00a807b00e6037421282df03ee05ac03c4021803a00240258688803b02bc00b40098002004c010801d00120054079868f0242137401186908043000400b801d000a002400a80f30d62048401286b28013002400f801702a600b400883b9002a037449e816d02160264080810e8013007400b87830d120024084868e803b1a3400080130056008400e8015064e0224172802580261374012401f803e1a4a015c081002a01ec0b6810b0212041c017802a800700040a9807301ba) (q (ReplayFast.packedGroup 3 0xe0028001030e0f6c03d80030312032406386ad12e20ebc1d8840101fe1c3441c86c7049209142a9833c800701ec0028001030e0f6c0c0814901fe1d6a000c0110002003c03980dd080204f403d832f05dd0006000800500260034004800b0dbe0374099807b09ba000c06f8029084a01e4018854502610036006810b023602ec091803a801b004c0028001006a0c9c00480fb0dce01ec04c810b02da027c05d803b004a1bb41ea800c802300cc007c6d500130024003c013000e0012005c001000a004c09986d88013005c00880090d5a20643f9857904ee07f44184009802e004400c80050026243447e80490d5a) (ReplayFast.packedGroup 0 0x1c001800100a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u120 := (R (R (R Z4061 u29 29) u56 56) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1098 u30 30) u150 150),Z2329,Z3327⟩,⟨(R u1 Z392 1),(R (R (R Z1337 u74 74) u92 92) u122 122),(R u57 Z2497 57),Z3854⟩,⟨Z681,Z1724,(R Z2722 u181 181),Z681⟩,⟨(R u65 Z849 65),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1158 71),(R u106 Z2368 106),Z3420⟩,⟨Z496,(R Z1392 u92 92),Z2560,Z3978⟩,⟨(R u71 Z742 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2776 u56 56),(R u71 Z742 71)⟩,⟨Z895,(R u121 (R u106 Z2100 106) 121),(R u121 Z3040 121),Z895⟩⟩,⟨⟨(R Z269 u5 5),(R u120 Z1212 120),(R Z2404 u39 39),Z3609⟩,⟨Z535,Z1559,(R (R Z2615 u59 59) u179 179),Z4042⟩,⟨Z776,Z1855,Z2799,Z776⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3743⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1603 u93 93),(R u120 Z2674 120),Z4106⟩,⟨Z800,(R u37 Z1908 37),(R u120 Z2888 120),Z800⟩,⟨(R u84 Z1019 84),(R Z2274 u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z1019 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1124,Z2343,Z3353⟩,⟨(R u1 Z402 1),Z1341,(R u121 Z2519 121),Z3942⟩,⟨(R Z704 u74 74),(R u106 Z1749 106),(R u101 Z2736 101),(R Z704 u74 74)⟩,⟨Z864,(R u120 Z2051 120),(R u121 Z2938 121),Z864⟩⟩,⟨⟨Z159,(R u71 Z1167 71),(R u106 Z2374 106),Z3430⟩,⟨Z503,Z1539,(R (R Z2567 u58 58) u178 178),Z4015⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2784,(R u71 Z751 71)⟩,⟨(R u84 Z904 84),(R u106 Z2148 106),(R u57 Z3110 57),(R u84 Z904 84)⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1220 84),Z2411,Z3632⟩,⟨(R Z545 u67 67),Z1571,Z2630,(R (R Z4050 u29 29) u93 93)⟩,⟨Z780,Z1867,Z2824,Z780⟩,⟨(R u84 Z948 84),Z2219,Z3192,(R u84 Z948 84)⟩⟩,⟨⟨(R Z360 u136 136),(R u121 Z1270 121),Z2465,Z3753⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 (R u84 Z2680 84) 120),Z4141⟩,⟨Z804,(R u37 Z1915 37),(R (R u120 Z2906 120) u128 128),Z804⟩,⟨(R (R Z1049 u5 5) u29 29),(R u37 Z2284 37),(R Z3259 u128 128),(R (R Z1049 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R Z2354 u42 42),Z3382⟩,⟨(R Z436 u74 74),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2532 121),Z3952⟩,⟨(R u7 Z719 7),Z1754,Z2753,(R u7 Z719 7)⟩,⟨Z881,(R u120 Z2057 120),(R u121 Z2942 121),Z881⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1174 71),Z2383,Z3500⟩,⟨(R Z515 u3 3),Z1543,(R Z2589 u122 122),Z4022⟩,⟨Z765,Z1831,(R u120 Z2791 120),Z765⟩,⟨Z908,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z3132 121),Z908⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1224 120),Z2420,Z3665⟩,⟨(R (R Z567 u28 28) u140 140),Z1584,Z2644,(R (R Z4059 u29 29) u93 93)⟩,⟨Z790,(R u37 Z1875 37),(R u120 Z2834 120),Z790⟩,⟨(R Z969 u67 67),(R u106 Z2250 106),(R (R Z3207 u122 122) u128 128),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1282 u93 93),Z2474,Z3810⟩,⟨(R (R Z649 u69 69) u93 93),Z1634,(R u84 Z2689 84),Z4156⟩,⟨Z811,(R u101 Z1936 101),(R (R u120 Z2910 120) u128 128),Z811⟩,⟨(R Z1072 u69 69),(R u37 Z2291 37),Z3263,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1143 7),(R u106 Z2362 106),Z3388⟩,⟨Z454,(R Z1388 u92 92),Z2547,Z3968⟩,⟨(R u71 Z733 71),(R Z1761 u97 97),Z2770,(R u71 Z733 71)⟩,⟨(R Z887 u20 20),(R u57 Z2080 57),(R u121 Z3036 121),(R Z887 u20 20)⟩⟩,⟨⟨Z185,Z1196,Z2389,Z3519⟩,⟨Z525,(R Z1547 u93 93),Z2594,Z4032⟩,⟨Z772,(R (R Z1843 u44 44) u164 164),(R u120 Z2795 120),Z772⟩,⟨Z917,Z2185,(R u121 Z3143 121),Z917⟩⟩,⟨⟨(R u7 Z337 7),(R u120 Z1228 120),Z2435,Z3689⟩,⟨Z577,Z1589,(R u60 Z2649 60),Z4067⟩,⟨Z796,(R u101 Z1892 101),(R u120 Z2841 120),Z796⟩,⟨(R u84 Z1008 84),(R u106 Z2260 106),Z3226,(R u84 Z1008 84)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2486 u128 128),Z3821⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1656 u128 128),(R u37 Z2710 37),(R (R Z673 u30 30) u142 142)⟩,⟨(R u1 Z825 1),(R u101 Z1941 101),(R u57 Z2925 57),(R u1 Z825 1)⟩,⟨Z1077,(R u101 Z2317 101),Z3322,Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1100 u30 30) u150 150),Z2332,Z3328⟩,⟨(R u1 Z395 1),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u57 Z2499 57),Z3866⟩,⟨Z692,Z1728,(R u101 Z2729 101),Z692⟩,⟨(R u65 Z851 65),Z2029,(R u121 Z2935 121),(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1161 71),Z2369,Z3424⟩,⟨Z497,Z1393,(R (R Z2562 u58 58) u178 178),(R (R Z4001 u29 29) u93 93)⟩,⟨(R u71 Z745 71),Z1799,(R u120 Z2780 120),(R u71 Z745 71)⟩,⟨(R u84 Z901 84),(R u121 Z2102 121),(R u121 Z3041 121),(R u84 Z901 84)⟩⟩,⟨⟨Z287,(R u84 Z1213 84),(R Z2406 u39 39),Z3610⟩,⟨Z538,Z1560,(R (R Z2616 u59 59) u179 179),Z4043⟩,⟨Z777,Z1858,Z2804,Z777⟩,⟨(R u84 Z944 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1250 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3745⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1605 u93 93),Z2676,Z4108⟩,⟨Z801,(R u37 Z1910 37),(R u120 Z2889 120),Z801⟩,⟨(R (R u84 Z1020 84) u92 92),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u84 Z1020 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,Z2345,Z3372⟩,⟨(R u1 Z405 1),Z1353,(R u121 Z2523 121),Z3943⟩,⟨(R u7 Z710 7),Z1750,(R u101 Z2740 101),(R u7 Z710 7)⟩,⟨Z869,(R u120 Z2053 120),(R u121 Z2939 121),Z869⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u71 Z1169 71),Z2375,Z3445⟩,⟨Z509,Z1540,Z2573,Z4017⟩,⟨Z758,Z1818,Z2786,Z758⟩,⟨(R u84 Z905 84),(R u106 Z2154 106),(R u57 Z3111 57),(R u84 Z905 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 (R u84 Z1221 84) 120),Z2412,Z3635⟩,⟨Z546,Z1572,Z2641,(R (R Z4053 u29 29) u93 93)⟩,⟨Z785,Z1868,(R (R Z2829 u39 39) u56 56),Z785⟩,⟨(R u84 Z950 84),Z2220,Z3204,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1271 121),Z2468,Z3754⟩,⟨Z626,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u84 Z2683 84),Z4142⟩,⟨Z805,(R u101 Z1932 101),(R (R u120 Z2907 120) u128 128),Z805⟩,⟨Z1056,(R u37 Z2285 37),(R Z3260 u128 128),Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1135 7),(R u106 Z2356 106),Z3384⟩,⟨Z443,Z1384,(R Z2537 u97 97),Z3958⟩,⟨(R u7 Z722 7),(R u106 Z1755 106),Z2758,(R u7 Z722 7)⟩,⟨Z882,(R Z2059 u103 103),(R u121 Z2943 121),Z882⟩⟩,⟨⟨Z182,(R u71 Z1175 71),Z2385,Z3501⟩,⟨(R Z519 u3 3),Z1544,(R Z2591 u122 122),Z4026⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),(R u120 Z2792 120),Z768⟩,⟨Z909,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3136 121),Z909⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u84 Z1225 84),(R Z2430 u103 103),Z3666⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1585,Z2645,(R (R Z4060 u29 29) u93 93)⟩,⟨Z791,(R u37 Z1885 37),(R u120 Z2836 120),Z791⟩,⟨(R u84 Z999 84),(R u106 Z2251 106),(R Z3209 u122 122),(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z367 71),Z1288,(R Z2482 u128 128),Z3813⟩,⟨(R (R Z651 u69 69) u93 93),Z1635,(R u120 (R u84 Z2692 84) 120),(R (R Z651 u69 69) u93 93)⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),(R (R u120 Z2911 120) u128 128),(R u1 Z814 1)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u101 Z2304 101),Z3317,(R (R Z1073 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1146 7),Z2365,Z3390⟩,⟨Z457,(R Z1389 u92 92),Z2548,Z3972⟩,⟨(R u71 Z736 71),Z1765,Z2771,(R u71 Z736 71)⟩,⟨(R u84 Z891 84),(R (R Z2086 u33 33) u42 42),(R u121 Z3037 121),(R u84 Z891 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1205 u20 20) u56 56),Z2392,Z3545⟩,⟨Z526,(R Z1550 u93 93),Z2600,(R (R Z4034 u29 29) u93 93)⟩,⟨Z773,(R (R Z1844 u44 44) u164 164),Z2796,Z773⟩,⟨Z932,Z2188,Z3158,Z932⟩⟩,⟨⟨(R u7 Z338 7),Z1235,Z2439,Z3701⟩,⟨Z581,Z1597,Z2650,Z4071⟩,⟨Z797,(R u101 Z1901 101),Z2847,Z797⟩,⟨(R u84 Z1009 84),(R u106 Z2262 106),Z3231,(R u84 Z1009 84)⟩⟩,⟨⟨Z386,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2487 u128 128),Z3823⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1657 u92 92) u128 128),(R u37 Z2712 37),(R (R Z675 u30 30) u142 142)⟩,⟨(R u1 Z828 1),Z1957,(R u57 Z2926 57),(R u1 Z828 1)⟩,⟨Z1088,(R u101 Z2320 101),Z3323,Z1088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1102 u30 30) u150 150),Z2333,Z3351⟩,⟨(R u1 Z396 1),(R (R Z1339 u74 74) u122 122),(R u57 Z2503 57),Z3868⟩,⟨Z694,(R (R Z1734 u33 33) u42 42),(R u101 Z2732 101),Z694⟩,⟨(R u65 Z853 65),(R (R Z2034 u39 39) u56 56),(R u121 Z2936 121),(R u65 Z853 65)⟩⟩,⟨⟨Z141,(R u71 Z1163 71),(R u106 Z2372 106),Z3425⟩,⟨Z499,Z1537,(R (R Z2563 u58 58) u178 178),Z4002⟩,⟨(R u71 Z748 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2781 120),(R u71 Z748 71)⟩,⟨(R u84 Z902 84),(R u121 Z2106 121),Z3105,(R u84 Z902 84)⟩⟩,⟨⟨Z290,(R u120 (R u84 Z1215 84) 120),(R Z2408 u39 39),Z3612⟩,⟨(R Z541 u67 67),Z1562,(R (R Z2618 u59 59) u179 179),Z4044⟩,⟨Z778,Z1865,Z2806,Z778⟩,⟨(R u84 Z945 84),Z2217,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1251 57),Z2462,Z3746⟩,⟨(R Z597 u92 92),Z1606,(R u84 Z2677 84),Z4109⟩,⟨Z802,(R u37 Z1911 37),(R u120 Z2897 120),Z802⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z2278 37),Z3257,(R (R u84 Z1021 84) u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1126,Z2349,Z3373⟩,⟨(R u65 Z424 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2525 121),(R (R Z3944 u29 29) u93 93)⟩,⟨(R u7 Z713 7),(R u106 Z1752 106),(R u101 Z2742 101),(R u7 Z713 7)⟩,⟨Z871,(R u120 Z2054 120),(R u121 Z2940 121),Z871⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u71 Z1171 71),Z2379,Z3469⟩,⟨Z512,Z1541,Z2586,(R (R Z4018 u29 29) u93 93)⟩,⟨Z761,Z1819,Z2788,Z761⟩,⟨(R u84 Z906 84),(R (R u106 Z2164 106) u122 122),(R u57 Z3116 57),(R u84 Z906 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1222,Z2414,Z3645⟩,⟨Z547,(R Z1574 u29 29),Z2642,(R (R Z4057 u29 29) u93 93)⟩,⟨Z787,Z1869,(R (R Z2830 u39 39) u56 56),Z787⟩,⟨(R u84 Z952 84),Z2221,(R (R Z3205 u122 122) u128 128),(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z1276 121),Z2470,Z3756⟩,⟨Z632,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u120 Z2685 120),Z4145⟩,⟨Z806,(R u101 Z1933 101),(R u120 Z2908 120),Z806⟩,⟨Z1062,(R u37 Z2287 37),(R Z3261 u128 128),Z1062⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1137 7),Z2358,Z3385⟩,⟨Z446,Z1385,Z2541,Z3962⟩,⟨(R u7 Z723 7),(R u106 Z1756 106),Z2760,(R u7 Z723 7)⟩,⟨Z883,Z2064,(R u121 Z2944 121),Z883⟩⟩,⟨⟨(R u84 Z183 84),Z1182,Z2386,Z3505⟩,⟨Z522,Z1545,(R Z2592 u122 122),Z4028⟩,⟨Z770,(R (R Z1840 u44 44) u164 164),(R u120 Z2793 120),Z770⟩,⟨Z910,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u121 Z3137 121),Z910⟩⟩,⟨⟨Z334,(R u120 (R u84 Z1226 84) 120),(R Z2432 u103 103),Z3668⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1586,Z2646,(R (R Z4063 u29 29) u93 93)⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2837 120),Z794⟩,⟨(R u84 Z1002 84),(R u106 Z2253 106),(R (R Z3210 u122 122) u128 128),(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1296,(R Z2484 u128 128),Z3816⟩,⟨Z652,(R (R Z1654 u92 92) u128 128),Z2700,Z652⟩,⟨(R u1 Z821 1),(R u101 Z1938 101),(R u57 Z2923 57),(R u1 Z821 1)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u101 Z2307 101),Z3319,(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1148 7),(R u106 Z2366 106),Z3412⟩,⟨(R Z462 u42 42),(R Z1390 u92 92),Z2551,Z3974⟩,⟨(R u71 Z739 71),Z1773,Z2772,(R u71 Z739 71)⟩,⟨(R u84 Z892 84),(R u121 (R u106 Z2093 106) 121),(R u121 Z3038 121),(R u84 Z892 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1209 84),Z2394,Z3547⟩,⟨Z529,Z1553,Z2606,Z4035⟩,⟨Z774,Z1845,Z2797,Z774⟩,⟨Z935,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166,Z935⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1239 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3704⟩,⟨(R (R Z593 u74 74) u92 92),Z1598,(R u60 Z2655 60),Z4073⟩,⟨Z798,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2858 u103 103),Z798⟩,⟨(R (R u84 Z1017 84) u92 92),(R u106 Z2264 106),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z387,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2488,Z3824⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1658 u92 92) u128 128),(R u37 Z2714 37),(R (R Z676 u30 30) u142 142)⟩,⟨(R u65 Z840 65),Z2011,(R u57 Z2927 57),(R u65 Z840 65)⟩,⟨Z1089,(R u101 Z2322 101),Z3324,Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1123,Z2339,Z3352⟩,⟨(R u1 Z401 1),(R (R (R Z1340 u74 74) u92 92) u122 122),(R u121 Z2516 121),Z3939⟩,⟨(R Z700 u74 74),(R (R Z1737 u33 33) u42 42),(R u101 Z2734 101),(R Z700 u74 74)⟩,⟨Z859,(R (R Z2035 u39 39) u56 56),(R u121 Z2937 121),Z859⟩⟩,⟨⟨Z156,(R u71 Z1165 71),(R u106 Z2373 106),Z3427⟩,⟨Z500,Z1538,(R (R Z2565 u58 58) u178 178),Z4011⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2783 120),(R u71 Z749 71)⟩,⟨(R u84 Z903 84),(R u106 Z2145 106),(R u57 Z3106 57),(R u84 Z903 84)⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1219 84),Z2409,Z3613⟩,⟨(R Z544 u67 67),Z1563,(R (R Z2620 u59 59) u179 179),Z4048⟩,⟨Z779,Z1866,Z2817,Z779⟩,⟨(R u84 Z947 84),Z2218,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1265 121),Z2463,Z3752⟩,⟨(R (R Z598 u74 74) u92 92),Z1614,(R u120 Z2679 120),Z4112⟩,⟨Z803,(R u37 Z1913 37),(R u120 Z2901 120),Z803⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z2281 37),(R Z3258 u128 128),(R (R u84 Z1022 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1128,(R Z2351 u42 42),Z3375⟩,⟨(R u65 Z427 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2529 121),Z3948⟩,⟨(R u7 Z714 7),(R u106 Z1753 106),Z2748,(R u7 Z714 7)⟩,⟨Z873,(R u120 Z2056 120),(R u121 Z2941 121),Z873⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1172 71),Z2382,Z3488⟩,⟨(R Z514 u3 3),Z1542,(R Z2588 u122 122),Z4019⟩,⟨Z764,Z1822,(R u120 Z2790 120),Z764⟩,⟨Z907,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u57 Z3117 57),Z907⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1223 120),Z2418,Z3663⟩,⟨Z557,(R Z1579 u29 29),Z2643,(R (R Z4058 u29 29) u93 93)⟩,⟨Z788,Z1870,(R u120 Z2833 120),Z788⟩,⟨Z958,Z2222,(R (R Z3206 u122 122) u128 128),Z958⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1277 121),Z2472,Z3757⟩,⟨(R (R Z646 u69 69) u93 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 (R u84 Z2686 84) 120),Z4153⟩,⟨Z808,(R u101 Z1934 101),(R (R u120 Z2909 120) u128 128),Z808⟩,⟨(R (R Z1070 u69 69) u93 93),(R u37 Z2290 37),(R Z3262 u128 128),(R (R Z1070 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1139 7),(R u106 Z2361 106),Z3386⟩,⟨Z452,Z1387,Z2542,(R (R Z3964 u29 29) u93 93)⟩,⟨(R u7 Z725 7),(R u106 Z1758 106),Z2762,(R u7 Z725 7)⟩,⟨Z884,(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122),Z884⟩⟩,⟨⟨(R u84 Z184 84),Z1184,Z2388,Z3506⟩,⟨Z523,Z1546,(R Z2593 u122 122),Z4029⟩,⟨Z771,(R (R Z1842 u44 44) u164 164),(R u120 Z2794 120),Z771⟩,⟨Z915,Z2170,(R u121 Z3142 121),Z915⟩⟩,⟨⟨(R u7 Z336 7),(R u120 (R u84 Z1227 84) 120),(R Z2434 u103 103),Z3670⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1588,Z2647,(R (R Z4064 u29 29) u93 93)⟩,⟨Z795,(R u101 Z1891 101),(R u120 Z2839 120),Z795⟩,⟨(R u84 Z1003 84),Z2258,Z3211,(R u84 Z1003 84)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2485 u128 128),Z3820⟩,⟨Z665,(R (R Z1655 u92 92) u128 128),(R u37 Z2703 37),Z665⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),(R u57 Z2924 57),(R u1 Z823 1)⟩,⟨Z1076,(R u101 Z2313 101),Z3321,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1149 7),(R u106 Z2367 106),Z3415⟩,⟨Z493,(R Z1391 u92 92),Z2554,Z3975⟩,⟨(R u71 Z740 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2773,(R u71 Z740 71)⟩,⟨(R u84 Z894 84),(R u121 (R u106 Z2096 106) 121),(R u121 Z3039 121),(R u84 Z894 84)⟩⟩,⟨⟨(R Z189 u67 67),Z1210,Z2401,Z3550⟩,⟨Z531,Z1558,Z2613,Z4038⟩,⟨Z775,Z1849,Z2798,Z775⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1244 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨(R Z594 u74 74),(R Z1600 u93 93),(R u60 Z2661 60),Z4077⟩,⟨Z799,(R u37 Z1907 37),(R u120 Z2886 120),Z799⟩,⟨(R (R u84 Z1018 84) u92 92),Z2267,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1336 u92 92) u122 122),(R u57 Z2490 57),Z3825⟩,⟨(R (R Z678 u30 30) u142 142),Z1712,(R u37 Z2716 37),(R (R Z678 u30 30) u142 142)⟩,⟨(R u65 Z843 65),Z2022,(R u57 Z2928 57),(R u65 Z843 65)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2325,Z3325,(R (R Z1097 u30 30) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
