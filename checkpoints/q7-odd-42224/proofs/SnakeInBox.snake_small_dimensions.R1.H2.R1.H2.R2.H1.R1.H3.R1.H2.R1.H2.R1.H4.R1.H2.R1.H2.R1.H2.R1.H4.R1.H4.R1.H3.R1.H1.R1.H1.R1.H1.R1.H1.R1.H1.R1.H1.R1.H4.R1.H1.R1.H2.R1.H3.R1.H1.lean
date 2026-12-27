import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 53328528744465) (lf 140750441922736) (lf 1908905)) (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707747) (lf 15906480325) (lf 974951)) (node (node (lf 46732801122309) (lf 138550679928886) (lf 46732801122309) (lf 46732801122309)) (lf 1062946280693858444) (lf 1777877) (lf 3449251)) (node (lf 10404224882845128286226) (lf 11437512784544503578646) (lf 6510338079) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 1335331) (lf 14295867589) (lf 68726792478765)) (node (node (lf 1433735) (lf 123155772080156) (lf 1433735) (lf 1433735)) (lf 10920940888539839889416) (lf 6510223437) (lf 1007675)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 14832853203) (lf 3490065)) (node (lf 10478164982626875818004) (lf 11585104751532957843482) (lf 141302345490653) (lf 3227975))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 29140078370853) (lf 5973352457) (lf 909415)) (node (node (lf 11879456905) (lf 98967589650476) (lf 11879456905) (lf 11879456905)) (lf 58827831877675) (lf 1728659) (lf 139105067180253)) (node (node (lf 10671562903) (lf 15435874383) (lf 10671562903) (lf 10671562903)) (lf 3691405331) (lf 68725987057741) (lf 3473693)) (node (lf 4228128799) (lf 4362592315) (lf 15906709731) (lf 3391829))) (node (node (node (lf 2751668233) (lf 15033171975) (lf 2751668233) (lf 2751668233)) (lf 11342749829) (lf 1925339) (lf 974931)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 1351139264859291684) (lf 990909030104334484) (lf 1720439936224313406)) (node (lf 10330573011789929414664) (lf 169328347856932) (lf 139103322218709) (lf 3522857)) (node (lf 14966579351) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 87046200935750735069642768) (lf 565315) (lf 7449960491)) (node (node (lf 918820095555379332) (lf 138548666662936) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875314855) (lf 15906480269) (lf 17181769944)) (node (node (lf 99516339626131) (lf 12482895930) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1777817) (lf 3547567)) (node (lf 102815008792731) (lf 105015642841255) (lf 1008928926708908190) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 3422871587) (lf 954875284410613892) (lf 68726792233005)) (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447402149) (lf 6510223377) (lf 16980598971)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766673) (lf 14967070875) (lf 3326231)) (node (lf 121506572230805) (lf 105015911211163) (lf 9445746397716005191840) (lf 3424585))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 10773132750418941878276) (lf 12101532535098593296392) (lf 7449927727)) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (lf 102816082665643) (lf 51132995510293) (lf 140754468946140)) (node (node (lf 12282224791) (lf 123159530176596) (lf 12282224791) (lf 12282224791)) (lf 12550840499) (lf 51132995575837) (lf 3211553)) (node (lf 4228112407) (lf 34638576148527) (lf 15906709669) (lf 3539285))) (node (node (node (lf 684626317392527492) (lf 16912449543) (lf 684626317392527492) (lf 684626317392527492)) (lf 12148056197) (lf 6241787981) (lf 1007667)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292621) (lf 14564253847) (lf 141304224555201)) (node (lf 119307280507029) (lf 169328347742228) (lf 139103322218653) (lf 3309867)) (node (lf 18144022470681) (lf 860289795624386718) (lf 1071984270166999206) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 1614019) (lf 15906726059)) (node (node (lf 385041) (lf 100066027552796) (lf 385041) (lf 385041)) (lf 6715398561535624495238) (lf 647239) (lf 17181769944)) (node (node (lf 99516339658901) (lf 126456320278586) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 1794139) (lf 3162383)) (node (lf 981871590655615122) (lf 104465887019158) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 11074084997) (lf 10200743943) (lf 11074084997) (lf 11074084997)) (lf 12013838499) (lf 5436399685) (lf 16980484301)) (node (node (lf 5435957261) (lf 11274838056) (lf 5435957261) (lf 5435957261)) (lf 792726454291169416) (lf 1728595) (lf 2072701)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 864788446912512144) (lf 53332555817045) (lf 3473689)) (node (lf 720662262378037388) (lf 1126004372998078618) (lf 7181492323) (lf 3195211))) (node (node (node (lf 1630343) (lf 1597447) (lf 1630343) (lf 1630343)) (lf 99517413499043) (lf 1695949) (lf 7449976937)) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (lf 102816082649251) (lf 12544200348022960848916) (lf 7986864223)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 12282388643) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 10805829787) (lf 4228341791) (lf 127558517031076) (lf 3211615))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 5167947789) (lf 13651140118577370775602)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 97318390243469) (lf 122060287819926) (lf 3227907)) (node (lf 972865490711134356) (lf 99517749035156) (lf 139103053652125) (lf 3375413)) (node (lf 53330676293663) (lf 175926223028256) (lf 1908841) (lf 3506535)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 1613893) (lf 9224444023324234498218)) (node (node (lf 1302673) (lf 13087506460) (lf 1302673) (lf 1302673)) (lf 1384489) (lf 1695943) (lf 8389615707)) (node (node (lf 117110136316053) (lf 12885549120) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 6107586587) (lf 3293455)) (node (lf 51129237069845) (lf 1531963) (lf 12986944728738600517664) (lf 3473729))) (node (node (node (lf 13221601413) (lf 11274616839) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 7047094341) (lf 1135037413930401964)) (node (node (lf 10035389081661512712200) (lf 116559507521576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1044931881915941000) (lf 1745107) (lf 1711436586065690716)) (node (node (lf 10256632915856606773254) (lf 14227767375) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3557187619) (lf 68725718605853) (lf 3244315)) (node (lf 990879889489035404) (lf 1564735) (lf 1859747) (lf 3440973))) (node (node (node (lf 2751537157) (lf 1105999) (lf 2751537157) (lf 2751537157)) (lf 95119098552453) (lf 1794255) (lf 202317522370640)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 1053944579064422562) (lf 121510330671253) (lf 1720442135784570974)) (node (lf 48930482233365) (lf 6863008549520194945170) (lf 139103053766869) (lf 3408169)) (node (lf 10671579287) (lf 106115691405487) (lf 61029808365639) (lf 3342687))) (node (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 100344827939109294114897932) (lf 1859795)) (node (node (lf 46730922074117) (lf 13893025846) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693907620) (lf 53332287332377) (lf 3293443)) (node (lf 1269787) (lf 30239992635415) (lf 9298167940976811278492) (lf 3506485)) (node (lf 35736342732817) (lf 141300197744817) (lf 860201) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293657) (lf 140750441922720) (lf 1925227)) (node (node (lf 112710479126669) (lf 116558433779736) (lf 112710479126669) (lf 112710479126669)) (lf 127004935774371) (lf 13758931085) (lf 974903)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 14564368537) (lf 3482023)) (node (lf 10404368998033204142098) (lf 11437512780695877238806) (lf 12913153249393756454942) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 2617548835) (lf 117111747289221) (lf 8389501005)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 1333122667058085896) (lf 663629) (lf 8255266875)) (node (node (lf 6641530511650192507012) (lf 138551351017536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 14832853147) (lf 3490067)) (node (lf 10478164980977407000588) (lf 11585104749883086422042) (lf 141302345490593) (lf 3342663))) (node (node (node (lf 73735) (lf 12080701492) (lf 73735) (lf 73735)) (lf 24741763391493) (lf 12101532535098593296452) (lf 7449927727)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (lf 58827831861283) (lf 14698569875) (lf 141304224653533)) (node (node (lf 12282175639) (lf 15436734566) (lf 12282175639) (lf 12282175639)) (lf 3959840803) (lf 53332555702301) (lf 3522845)) (node (lf 6375612447) (lf 4362592311) (lf 15638225093) (lf 3424597))) (node (node (node (lf 92918464454789) (lf 15033491552) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499013) (lf 1053962173398220994) (lf 974899)) (node (node (lf 12013756563) (lf 12080242740) (lf 12013756563) (lf 12013756563)) (lf 11068532857727317475340) (lf 990910679573102740) (lf 14093861976347205419070)) (node (lf 10330573015638421454856) (lf 169328347856916) (lf 123709890928797) (lf 3195179)) (node (lf 14966841503) (lf 105015911309471) (lf 108203214782563847118569510) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (lf 87046201075363972919820304) (lf 581699) (lf 109412288176133265261609002)) (node (node (lf 918828891648401540) (lf 92369446043676) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 8707854109071898083468) (lf 2097384)) (node (node (lf 117108525670547) (lf 13893058618) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 15101272277) (lf 3178765)) (node (lf 102814874558611) (lf 105015642841239) (lf 1843297) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 3473791) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644129827) (lf 1630279) (lf 16980484331)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 97318121824393) (lf 663569) (lf 16846250171)) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751733905) (lf 14698569883) (lf 3375385)) (node (lf 88521223348365) (lf 138001528610987) (lf 9445746397716005126304) (lf 3457353))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 95119098552483) (lf 12101532535098593280008) (lf 131407411994799)) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 12544200349672429731908) (lf 139105000063196)) (node (node (lf 6715326495144419672198) (lf 126458065109076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170915) (lf 68725718556701) (lf 3277089)) (node (lf 6375596055) (lf 34638576148511) (lf 15637979301) (lf 3359067))) (node (node (node (lf 756683911430455428) (lf 16912539772) (lf 756683911430455428) (lf 756683911430455428)) (lf 6641602578041397330052) (lf 7315529805) (lf 811091)) (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577771) (lf 122060287918278) (lf 17248821441)) (node (lf 88520954929289) (lf 99517816152213) (lf 139103053717709) (lf 3326251)) (node (lf 35736342749213) (lf 1581121) (lf 1044962122311188646) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 1630403) (lf 16040943787)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (lf 8486285992611741450374) (lf 778319) (lf 2056315)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 6376104027) (lf 3211535)) (node (lf 981886983952621714) (lf 100617260679318) (lf 53332689952801) (lf 3375425))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 15235063971) (lf 5973270597) (lf 16980484269)) (node (node (lf 2214731785) (lf 13087604776) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 68725987057755) (lf 3490073)) (node (lf 990879889489084564) (lf 1126004372998013082) (lf 6913024035) (lf 3244363))) (node (node (node (lf 1122313) (lf 1105987) (lf 1122313) (lf 1122313)) (lf 11611185315) (lf 1679555) (lf 7449976913)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (lf 129205167055019) (lf 12544200349672429617172) (lf 7986864191)) (node (node (lf 48929945346069) (lf 138553901154406) (lf 48929945346069) (lf 48929945346069)) (lf 12282388627) (lf 105181121517887267174711324) (lf 3260711)) (node (lf 10805829783) (lf 4228309039) (lf 129757540286628) (lf 3277151))) (node (node (node (lf 42334217707533) (lf 98966247473176) (lf 42334217707533) (lf 42334217707533)) (lf 30239724216359) (lf 7315628109) (lf 2056419)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 130304007577765) (lf 122059885166742) (lf 3252619)) (node (lf 972861642219094152) (lf 99517749035156) (lf 9298167940976811344076) (lf 3391797)) (node (lf 18143888220177) (lf 175926223028256) (lf 860263) (lf 3539303)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 5704884293) (lf 1941613)) (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 1333088032240467976) (lf 1827023) (lf 8389615675)) (node (node (lf 99516339626117) (lf 13893107776) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 8255135771) (lf 3326223)) (node (lf 51129505521685) (lf 11584834533905444192282) (lf 12986944728738600452128) (lf 3506497))) (node (node (node (lf 11074183301) (lf 11275395112) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 5436383241) (lf 1957999)) (node (node (lf 9731940489) (lf 123156577386536) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 14698586323) (lf 208915598770268)) (node (node (lf 100615582834835) (lf 14228774996) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 53332555767885) (lf 3277083)) (node (lf 1302559) (lf 35738356244535) (lf 15772475619) (lf 3490125))) (node (node (node (lf 22541666230281) (lf 1695879) (lf 22541666230281) (lf 22541666230281)) (lf 11611218085) (lf 1925327) (lf 202317522337872)) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 1417261) (lf 990910679573217476) (lf 1720442135784570942)) (node (lf 48930482233353) (lf 1482805) (lf 121510733455517) (lf 3424553)) (node (lf 12819095707) (lf 106115691405471) (lf 61029808136231) (lf 3375457))) (node (node (node (lf 9887797112474236461060) (lf 10201096216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 88858040197222780681601030) (lf 14832771277) (lf 1859763)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 8707655931444491223180) (lf 5973385241) (lf 3326211)) (node (lf 32437673631771) (lf 34638307581975) (lf 9298167940976408625308) (lf 3522869)) (node (lf 53328528777233) (lf 141300197744801) (lf 1908967) (lf 3408241))))) (node (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (lf 53330676293649) (lf 140750441808032) (lf 7449976939)) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 100617059377319) (lf 15906611405) (lf 7986798647)) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 1843417) (lf 3490053)) (node (lf 10404369013426366930962) (lf 11437512784544503480342) (lf 15101321435) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 13758931077) (lf 8389500973)) (node (node (lf 1695903) (lf 138548935098396) (lf 1695903) (lf 1695903)) (lf 1333122667058069512) (lf 6510223437) (lf 16980599019)) (node (node (lf 7822122132367603810436) (lf 1695811) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 14967070931) (lf 3211543)) (node (lf 10478164982626875768844) (lf 94905178124557991190806554) (lf 123709890961569) (lf 3375433))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 29139809902597) (lf 12101460473105837752328) (lf 909359)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 10994736874783114616866) (lf 1744981) (lf 1153060609606910172)) (node (node (lf 100615985488019) (lf 16912449615) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 68725987057693) (lf 3440927)) (node (lf 2080595991) (lf 4362592303) (lf 15638225061) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 15435874311) (lf 92919001325701) (lf 92919001325701)) (lf 12148121765) (lf 1679437) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 13893009460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1351139264859242508) (lf 14564352199) (lf 17249050849)) (node (lf 10330573015638421438472) (lf 1387137825643986964) (lf 139103322218701) (lf 3244331)) (node (lf 8191210140627843104918) (lf 864796144299262110) (lf 128108608413863) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 680003) (lf 16040960235)) (node (node (lf 139271) (lf 94568469331996) (lf 139271) (lf 139271)) (lf 127005875298467) (lf 1695823) (lf 2097368)) (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 14564368537) (lf 3244301)) (node (lf 120409073885339) (lf 100617327796375) (lf 53332690051153) (lf 3440955))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 11208532131) (lf 12027736546106338197510) (lf 15906726061)) (node (node (lf 1140957193) (lf 102265856147496) (lf 1140957193) (lf 1140957193)) (lf 128104984289447) (lf 6510223377) (lf 16846119099)) (node (node (lf 7822230220957885309060) (lf 15033172035) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 797232803100295312) (lf 9224371956933029675162) (lf 3408153)) (node (lf 121506840682645) (lf 855786745484361882) (lf 9445746396616225063072) (lf 3490121))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 745549) (lf 131407344681134)) (node (node (lf 1812111379) (lf 11543371820) (lf 1812111379) (lf 1812111379)) (lf 129204227498147) (lf 12544200349672429731860) (lf 140754468831452)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 68725718491165) (lf 3227941)) (node (lf 6375858207) (lf 4228341815) (lf 129757943185604) (lf 3244381))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (lf 1368103) (lf 6241755205) (lf 811059)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 122060287918230) (lf 141304157438144)) (node (lf 720660063086346376) (lf 12148162724) (lf 121510330736797) (lf 3391789)) (node (lf 35736342749209) (lf 175926223028256) (lf 1071984270166769830) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 1728707) (lf 15772442795)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8486322021408760414342) (lf 909391) (lf 1024123)) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 6241869851) (lf 3244303)) (node (lf 1286173) (lf 104465886920854) (lf 53332555735073) (lf 3408193))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 4765294601) (lf 15906480301)) (node (node (lf 5435957257) (lf 11274936360) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 5704933395) (lf 208915598884972)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 68725718605909) (lf 3522841)) (node (lf 990879889489084556) (lf 1126002723126591642) (lf 1892579) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 1597575) (lf 22541666164741) (lf 22541666164741)) (lf 12148056227) (lf 1794253) (lf 1657385143260479568)) (node (node (lf 82814444134824463330082835) (lf 126455380754476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 129205167022243) (lf 117112149942421) (lf 7986733119)) (node (lf 18143619768329) (lf 12550824099) (lf 123709890978005) (lf 3309863)) (node (lf 12819112095) (lf 4228309023) (lf 129757942939812) (lf 3293535))) (node (node (node (lf 24740957888517) (lf 100065759117336) (lf 24740957888517) (lf 24740957888517)) (lf 56628003282983) (lf 6241755149) (lf 2056403)) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 1777753) (lf 3260675)) (node (lf 972865490711134344) (lf 12148048020) (lf 8265136760400524181660) (lf 3424565)) (node (lf 35736342732825) (lf 175926223028256) (lf 7047274537) (lf 3391851)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 5704818693) (lf 8389501035)) (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 1333122667058085924) (lf 1958095) (lf 1007723)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 104576584825608357357961242) (lf 3408145)) (node (lf 10477894764999764770828) (lf 11585104751532957909034) (lf 12986944728738332016672) (lf 3522881))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (lf 29139809902627) (lf 5973254153) (lf 7449960551)) (node (node (lf 10805715085) (lf 126455112319016) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 14295916691) (lf 141304224768237)) (node (node (lf 10268893331) (lf 15033172047) (lf 10268893331) (lf 10268893331)) (lf 3959873587) (lf 68725987057749) (lf 3326235)) (node (lf 2214846491) (lf 35738356244527) (lf 15504007331) (lf 3277139))) (node (node (node (lf 1677860873) (lf 14227767303) (lf 1677860873) (lf 1677860873)) (lf 99517145063557) (lf 1794243) (lf 202317388120144)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 59926403915789) (lf 990910679573217428) (lf 1720442135784439870)) (node (lf 10330320810210796666888) (lf 29140480991253) (lf 139103053766813) (lf 3457321)) (node (lf 14966579355) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3408225))) (node (node (node (lf 9887797121271134789636) (lf 13087473688) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 88859811084653856798556166) (lf 15906513101) (lf 1728691)) (node (node (lf 29139004465157) (lf 123157516910646) (lf 29139004465157) (lf 29139004465157)) (lf 1062946280693907596) (lf 6510288921) (lf 3350935)) (node (lf 32437539397651) (lf 11437260579116744491030) (lf 1826911) (lf 3359031)) (node (lf 53330676293661) (lf 141300197630113) (lf 15638257833) (lf 3441009))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 87045020344130017658339344) (lf 1597507) (lf 7315742763)) (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 14832738445) (lf 17248887001)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 15101272217) (lf 3514795)) (node (lf 10404369013426501148690) (lf 93696104730988573316399126) (lf 15101321375) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 2886000675) (lf 14295801989) (lf 7315497005)) (node (node (lf 1695919) (lf 94569274638376) (lf 1695919) (lf 1695919)) (lf 92919941079177) (lf 794705) (lf 16980599003)) (node (node (lf 7822230220957885309074) (lf 1695939) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766697) (lf 16846151899) (lf 3277079)) (node (lf 88521223397517) (lf 105015911276715) (lf 8302034753247350751392) (lf 3408201))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 29140078338053) (lf 12101532535097922191368) (lf 7449960551)) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 51132995624981) (lf 140754468946156)) (node (node (lf 12282159251) (lf 16913129596) (lf 12282159251) (lf 12282159251)) (lf 12282405043) (lf 68725718556749) (lf 3178785)) (node (lf 6375596059) (lf 4362592287) (lf 15906660517) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 11611185285) (lf 5436448837) (lf 1007699)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 14564352151) (lf 17249050817)) (node (lf 88520954929301) (lf 1387137825643986964) (lf 123709890863261) (lf 3260715)) (node (lf 1318945) (lf 864796144030826654) (lf 1071984270166999238) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 811075) (lf 16846266603)) (node (node (lf 253969) (lf 98966515908636) (lf 253969) (lf 253969)) (lf 127005875364007) (lf 663631) (lf 1900760)) (node (node (lf 86321931657349) (lf 123157785346106) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 15101272217) (lf 3326221)) (node (lf 120409073868947) (lf 104465887019174) (lf 53332690051105) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 1035941177349128326) (lf 139104127639725)) (node (node (lf 2214731789) (lf 105564391079976) (lf 2214731789) (lf 2214731789)) (lf 128104447402121) (lf 123159329751244) (lf 1135045110511911098)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 1810525) (lf 3424537)) (node (lf 121506572181645) (lf 1126004372998078634) (lf 1859683) (lf 3539273))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 11342749859) (lf 12175328519692063703106) (lf 131407076245678)) (node (node (lf 3422724115) (lf 13892943916) (lf 3422724115) (lf 3422724115)) (lf 129205167038635) (lf 12544182333624451366932) (lf 8255299679)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 4228341807) (lf 129757943185572) (lf 3277149))) (node (node (node (lf 24740152582149) (lf 92369177608216) (lf 24740152582149) (lf 24740152582149)) (lf 30239321546787) (lf 7315497029) (lf 679987)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 118761350283414) (lf 3195139)) (node (lf 7969714099905612644488) (lf 12148162708) (lf 139103053717661) (lf 3457325)) (node (lf 53328528793625) (lf 21475369022) (lf 1071983720075411622) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 1859779) (lf 16846250155)) (node (node (lf 1187975) (lf 10469531676) (lf 1187975) (lf 1187975)) (lf 8486322024707295297670) (lf 1712335) (lf 8389615723)) (node (node (lf 117108257235077) (lf 13087801408) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 6376087579) (lf 3260687)) (node (lf 51129505521691) (lf 855784546461073558) (lf 12986944728738600517712) (lf 3440961))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (lf 8338730055520019054755) (lf 5973352519) (lf 139104127393965)) (node (node (lf 5436088337) (lf 13892911144) (lf 5436088337) (lf 5436088337)) (lf 1044931881915957384) (lf 12470404363979179180050) (lf 208915598884956)) (node (node (lf 10256524826167014998022) (lf 16913031292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959857203) (lf 51133398294557) (lf 3195163)) (node (lf 990878240020267148) (lf 9224227823600260169882) (lf 1925347) (lf 3342667))) (node (node (node (lf 1677795333) (lf 1695751) (lf 1677795333) (lf 1677795333)) (lf 99517413531813) (lf 1925325) (lf 202317522370664)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 1053937981860438178) (lf 121510599237781) (lf 7449862207)) (node (lf 18143619751945) (lf 12550824083) (lf 139103322218715) (lf 3375401)) (node (lf 14966595743) (lf 106115691405495) (lf 1892455) (lf 3318163))) (node (node (node (lf 42334217674757) (lf 102264782405656) (lf 42334217674757) (lf 42334217674757)) (lf 56628540153895) (lf 7315496973) (lf 2056371)) (node (node (lf 29138736029701) (lf 12214460470) (lf 29138736029701) (lf 29138736029701)) (lf 792728653582860428) (lf 6510288981) (lf 3285391)) (node (lf 972865490711117960) (lf 1499191) (lf 9298167940976811344028) (lf 3473717)) (node (lf 53328528777241) (lf 21475368992) (lf 7047274537) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (lf 8264866511433774596240) (lf 46734412128261) (lf 7315742765)) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 10920940888539839889416) (lf 1712209) (lf 1007707)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 14967087323) (lf 3457297)) (node (lf 85837127537679366701088780) (lf 11585104751532957909018) (lf 12986944727638820388896) (lf 3547567))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 7046995977) (lf 909419)) (node (node (lf 10805715081) (lf 138549740404776) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 1794259) (lf 141304224768221)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 53332555767837) (lf 3391773)) (node (lf 2214846487) (lf 35738356244511) (lf 15772442787) (lf 3375445))) (node (node (node (lf 2751602697) (lf 14228185172) (lf 2751602697) (lf 2751602697)) (lf 12148088997) (lf 1925315) (lf 1007735)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 1351104630041640972) (lf 972894631594852500) (lf 1720442135247568958)) (node (lf 10330573015638421454868) (lf 1387137825643986964) (lf 123709890928845) (lf 3506473)) (node (lf 12819095703) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 10201194520) (lf 86321394720901) (lf 86321394720901)) (lf 88859811120685952352403462) (lf 14832738501) (lf 137454121795762)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 1062944631225090188) (lf 15101272277) (lf 3424517)) (node (lf 50031738724379) (lf 11437512784544503578662) (lf 6510338139) (lf 3408183)) (node (lf 35736342700049) (lf 106115624206496) (lf 15638257833) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c864eb865c963f18042e84b1d86520c8c0544b1b83ee167a397c72f101e1f7c58cc4fd15f12c5e2858ae38dd61a32515c4fd15c51cce51587328e6b203c39747098e121cd2389c71301292c563b98164962704641b74b11823e0dba587c7970f022aca586c08705fd1c0e381875c96171f244b7c79d07e511f633b801101ae25bc1c9831b072111ee23e847b0d992c260f38b078772100a582c67706d925b64b682a48eb7203c3ad4b0384be0db2580c0f515c52bfe4f1859e92db25b43ad4afd8cee0dba57dc96d0f512be6253859e95ef051c1c947b38f66113a57ac1f507e12bce1018061054a0594578c75d10021cc24d2c9a50f812b6e35286730bce2b6c2f54aef828613ba576c26d05392bae27c820302bd2ba6284868e95cf14243464ae383ee2b8a572c4fb15c701840b24ae18a1e1a3256fc6e70d992b760a1839095b70c743264ad98bfa173a56bc0fb099d05ae0b582b095ab18c42e74ad385020e3a568c4210ba52b3e12182a48f6b1f3c37bc44f0dee1ed2566c08706012b2e13983c906fd2b2618a823505b12b1e3f28732958b0e4c1c7812f07722b0e0af83ed87da2b064b6872e957f0b3c17f4abd866e264a55cca9704c22ae255dc34707252ae615a85cf0ba212040198428956f17e42538448956b050c1c94ab38d0a09dc1bf4ab192fe0fba557c045008e0e0a556c6690cc6273a555c63b0c82228c2fd85e895530ebc1d686ad03b20642553c2770bee0a824f2c20313ca1ad2552c0fb06d12a8e1a783d707612a862918190953f180413082b4953b075c54dc0c301512a6621084da952f098421385d08b0b161425f84ea952b0f0c1f749a393461e22549c98b1511208e41188250ee12a4608b84de951f0a242f44a8d866e0d82545c8130ddd2a2634a86b4950f203c40d4a858c1a193418f8319075d2a0e34183c30c8217d44ab4a8183ba14a42c446e181f613ec1b1866f099d1b7e370865f0dbd29fe350839c94fb198c33486dc9473084c10a891e8f8f0c7418982b68f87206c383c80f0f851c063ba87790e021c1c40d87c7147129ee34183cd070129e633486b694ef29cc05483e383120f8c1d84a73859229ca53ac6410ca91ec63d8844e94e70f841d74a71868e0dba537c18903c929b6136823694d70b2c1da4a698226299e2b78a658972137237ec6fd0f6d2946320865a945f0f6451741d587620ed40ea8a5094c70cd41b34a6194ba296c4444a5f938a205252ec53d0b3d296e373868a93e314bc2cf47e993e21fa252cc333066a0cdc43a887714af0f5c1c84a55850a02a2529c25b0571294618b80a8949f28441fb4a4d8c82177a525c5b50b9929261288372948f18cc2e74a4584a20db239fc8190e7d290e1fb8a4194220da251fc5b50ba11a462878690876f1ab41db4a3d8a9628ee34d86b69473134451bc6670d6d288e1728a230d6928d61408351072528ce10e850f02e928c617b82f909120222517c3db015128b614283dd072928ae3f2881e945307540544a27864a0a1415b4a258e061dda3a1c7090e85288e40e876f90021dba510c3250151287e126836c943b0d2c1b64a1b89761372504c6790b72282426f46b98a961ae250cc7250e6f204c39b476d90321db250bc59f13b7276c3e04a15869a04141b74a138c661b1a508c9590f291d8e39288130ec5283e1a4836c925724ac00b46918dca1a42506c6e70d21282e42f893b015128260838016920f241c4258016940f097c1ba47678e761fdc3b34a0591ba1b9c47647538fee1d4a4e7c9cf07dd280e2fd868894031b644ffc9c50fb527f62e4836c93f718c42e9847f0d9927e61a6836e93ef19ec2e849f592e21d5a4f9c5010d1927c641287f893df0f3436e477d8efa209439549ed812a113c38988130f6127ae2b184dc93d315bc36449e78bf61a2a4f2c97f07ed25d64ba83ee93c71e6c3f1c7e50fc5278634385cb09bd277e286868e93bb166440bc81713b720643ee49d9897213ba4ebc97d0ff5275632b86d913a727143fc49d1869a04341b749cf93521b6a4e6c3f5135326a441147ed901e1fb23c3c7090f0d272e30085ce939305e41cf49c78be21a3a4e2c8251045270e090837493831fb44078828937f0d1c1c849bd8d5219fa4ddc7e90bbd26e62da85fd0bd126de0fa83f6936b15f436c49b390521e06407878092cb259426949b18a021a3a4d7c4bb0cfd26b613b85de9357080c1fa49a9904a1e4a3bdc7090ef5269e25c84ea8ee71dcc4d2c8190e59268e4128814934326243bc499f820e12f426e499d8a961ada403c8070ce1266e08f837293331a142ef866d0705265e0408300932b1e8c38dc0950dfa1c6a4c9c24106c1264611a8296931f039c1b7498d866e1ae41b1898b92be206a4c4c7070f8d261e19b8362930b0c0417e822f05b126061018980930725fc1f8498187e21adc4bfc79512fb206440b497b8a1a1a32261c4c30cfd25e641287e892ef1a1413b83ed12eb0dfc4b9c79312e320943be496f802e0a4c06b839292db203c3cb496b834a068403a817d02f625a600180950dde204c38946f380061bc637986f092cf0cd41b1479d8e121e724b2c79512c720643e049618006113c378880d0f65257e380877492bb1a6c35a495b831a0ed24acc8190ee5117e22f801692af09dc2ef866d06fd255613c86430bbd150e25285430b3d) (ReplayFast.packedGroup 6 0x25c43c487350eb624dc282894900c228ac0b180f117be2f5459b4bdf80e22f762548710941b227c45c8883141a2f5c48e8bdb8dce1a325ebc33d077607d44bb894b09fa25245e9c6e514052836468889f1172220c5e9834d17ae247450686e717b30db42e486cc97af0eec57a81f50f261e5c3cd89710f121cd43ad893700c224cc5eac26f04760a6a5e9c1250fea0d2c1b74af38d060dfa499c939125201840b28163126603c459b4937867a09cc15e837f0cbe0e72499c07109561c42497c08105ed24ae33a84dc924f24b449e886112d1245e1eb83ff163a04fc59f48f5864e0ffa470c2cb0ed60052465c3571756004a459c3db0b11226619a881306c621f64ac877e90bf1ab429648558b6e19fa428c35706aa117241bc33906761bca406c6ad101a0ec2191c3230652209651780a903120eb2407c5230d5a203c40cc3550769204e19a838090230cd41bf480f8d5a11744068357076920360c7845c9017004c3fa480985920b2c3d680a8811300e4044480192360b3c005891b05960b3c3ffc0130fa91fde27e8af288fb003423e401790c6005a3f7c86b0fdd1f9641987e48faf211c3eb47d5909e1f523e5c8430f951fd642f892a8f7b219c3de47bb906e1eea3dcc83b0f711ec641f87b088c7216c231479180821e42209c0510825101e42984068c9f013c327442f893210ba3d6c85b0f5910b6248840b0859118e42a8462802b0054231400b8016118a009c01308c5005e49780168fdf24dc00b47e590fa005a3ebc8f5002d1f5648b80168f97238400b47bd9266005a3ddc899002d1ee645980168f63232c00b47ad924e005a3c8c851002d117622e80168827104c00b4407880e005a20ac415002d114e22980168823104400b4417882e005a37dc7910df51cf63c8873c8e531e44394470f8f221c3a04ac7d70129000e3eb80028f571f5c3ea46f58fee1bd23a8c80d0ea11d36406874c8f4320343d0479f90261ec2377c8130ddd1c1640887048ec31e7c3b0402b901e00aa3d4c80f0f511c7640c871c8c172064305478b90321e2a38cc7e50e3103563f280d48e231f9438846f98fca1be23a2c7e50f591c5640087148e4720043ff472190021fba38fc8010f551476412851c8ce3202c338471d901219c2305c7f50c1514763e5851c896f1ef425b44798f7211e238cc7bb08f1073e3a281ce81ab1c8c06a40b98e3a02e238ac71f01711c4639080b8812b1c6404a47058e22025237fc715012900ae37f802a8df31c1401540038df2000a37ac6f500051bee37d800295e717e4579447d802611f259bc045166d2ae60058ab894ef0d3c53b4b0189ee2c02542c49d1509282620b8a08967f0d3c1c849558d0a255255fc62f157d29ce1a78a7294930d2c5244a7b867a29ea13fc04704fd09ee023827a84fb011c13e44b7881a12da2c1c4930b0510b6024842c8273011409c4137808a04da54ec04b167d291624d8a9c93230d2c5224429882210a2035c04b00d501a60258068895f125c257414b809a052a327c31513210a4e02782928523013c1484297809e0a5a2c4c49b0b11193624e864c8c2712743274295809e0a52217c413085d0c6618c86129503126c5404bd196761ada1d9c3b301292f3e09b8a8b80062a2c3924b718a962dc25e6c33b067209143794bcb82f206d2377c6ef00052f2615d861b05f12f1e07381b2978b09dc1504bc390420e7c3c7c79f0f1d2f063b88789904a1e225dfc1470721201e41288068747060c1d14bbd81de25a25ddc2cb075d1dae35583ae8dfb0b3411b46f18306000c3788738889f0b1422786fd0ed52ee636c8bb78afa13aa000c18300020b125dac149072104ae004812a97672cbc1b14487890a121c17e4bb193160da2595cb2b0d6d2ebe0a184f0950f242c5434bad869e2eae35582cf075d2ea612d83008e8f1d1c04a4ba78b6a17ba5d2c095040e1d1e38888110e8d2e8e12d85d49743026c04c83e896e303fc5b84b9f8282161c2784b9d84ee2e6e32085e28e2f1a5435b43b38fee1c5a1d6c3b30cee0eb25ccc4850ae52e5e19a8ab2972b02040d849bb904a26ea5c9c36517231d7414e4b8f883217525c6c13d09d92e2e24e84990bd929561c8838f027e29525c4c14302e12e1e142838e8eeb1a543ba421d842608742bb4b8587722e0e31d86da9703148428f84ea96ff04bc1ca4b7d87be0f740544b7b809e01442f64b79866a264a510c32b14412dde33084cc96eb129c32e457b8b6a179a2bbc57b08aa15da5b9c6630cc22d6a5b8c77506c52dbe09784ec950f212c05447758eea2a1c35b4b6d825e2dae2be84ec8c27184c16b4b6984c2173a5b3c33706cd2d9634a86dc96c704cc0b04b6189de13c425f858896bf14142764b5d92f21d5a5adc363134326842664b5981e62d3a3dbc7b7089d2d5e27c80fb169d2d561a4837296a7058c5a8cac107ed2d3e0b2877306c52d3619a8382969712a42244a2987260e4418d8a288f872cf43e186b696931aac5514b478cfa0dca5a2c6790bdd2d0e1b8867d09bd2d063ef859e967f00cc0344b3d8a7a1332592c05316492cee33384cc96730cd41b04b37826a04cc4b447c18f82111c40c87a6966b09b41c94b3380c2129c2254b3186ca2cbe33784cc965b15f42794a25954a1d76512875c96571f0c2664b298dd62c9e282868c964b09b41514b238d6a)) (q (ReplayFast.packedGroup 6 0x25c419e81950d921b34349861b183629ec61480d3038a090c60049c98776313437283ef0f261e5c3cc879b12e21e244e287350f521f8c3e889c911a6080c61c47d1877624dc19e86830d4229ec55786db0dba04cc09a87d0989b0eec3648693189a314e4b8879307dd314600980150f61313634183bb067a29ec557837f026604d41398c4c989f080c6214c4d87de1e4c3cc89c50db61f4436e4c4b84720db2624c8850d061a8453d86dd1836072c2bf80d3188f060c50c8136987f1e5c3cd8203187d311648782030786310e1fa8c418f2e1e6c61fc735187b1ea461dc7e3187313e403085f9094e2b9461bc44b099313242cf47d1892a1a840ca8c1b02f2145c0da818300da1cec39b83b30fa2016c0ff8715095a160a61ac82f18671e741f74c2998360fbc0bc8795036a1db403682e498370fbc1cf878b0f2927261dd833d1292080c35084fd07de2f943c980e70f1227240d9439b86ee0e6a5a0c1f70a7e13e45a08b008ec72acc4fa829c889f0f34341833d14f630241bf40c98ec613d4227888910ee21cc441887b106221fc436833d077630c43728991110a1f9429f81fd0d061a8454a80c9069a1e4c3ca879b06de25c43c4873f12c61f8c073837f073e0694269859f04e609bc0bd80b1004625a2227c4f5089e306c4528c211225306e60d889311b603d461686e51322243c483834d06da1fde11c87f6983713d41dd8c1b0dca309444788a11322080c3dd83f5069a1e5c1b7873501ce2b92612c3bb067a07d457a87930f2a1e5c3cd897112c61cd43f18b7698373084612444f85b624344948939129a227c19e83bb03ea2bd440587930f361b944b88789138a1f8c4a485430d061a8453f837f073e1b6c182860904de05fc227476398360b6c614887710da0cf41dd86830d422a543c989710f12271453d837f073e0e7436d827304de05f40bd8609058a1d8c09b4c318d921b3435286a70c6e30be00a80130fc930a66148893122603d40fa8c2d0dca243c1e183f50f2e1cd45154c2d8d921b3435286a70c6e30ae00a8013120d30a61dd8c21114a309437288a1040613e434186a107ea1e4c3cb8971138a1ea453d86dd025e15f4278842b184f018455b4c258d921b3435286a70c6e308e00a80130f75307e07a81f5183d308607a81f50776307e57a8c1d8f2e1cd45724b7781ea05940af805500b6307429f859f09a6123c2048c0916ee0dfa60ec92d127a30245794c1b921a220c4a6889f07762bd43c9879712e227143d4880b0dca252434186a114f61b74097857d09e230662158a0d80c213f455b480b8d921b3435286a70c6e0f2600a880a873728341cd83c9115a22ac44588bf182e0fa44574c1790de03d427a83bb03ea2bd43ca87970f36258c39a87e302ca141445d853f0b3e10ec26943c9873628341e488d710e22f9c1f488c697cf2f9c44643c9873628341e4890110ea22445f383e911e12f9e07a84f517cd0f261cd8a0d0792222443b886d17be0fa443c4bdf87760fbc3cd87e309ea2f7c60ac50511090f265068c0f079130261398c0888730f34341833d12e21e244e28937073e1b741d9817f0fa6160a1e4c96b09ea0f2460a86e7182610e444a43c992d60f244524c1592d60f24188889492d7240c1f48912879313d44b58c0310d224d44a289230dd625442fc83c8982314144a843c980c203d429f81f714561cac396873112e21e2439f8703034a2fd403883c892d713d42828c11087201840fb853f01ea0594395872d0e621cd44b887890e7e258c38187df034a134c2cc807100ea1024249868b080617c41dc8bf517fe24dc59b443983ee14fc07a884d122a24640308a2b0e561cb4398873512e21e2439f89630e061f7c0d284d30b3e01c421c8bf5079325ac1e4893698230c4448f4c0f89ea2fa44498835112e0eec03083ef0f261e5c3c489c50e6a1414450820317ca058c07580f9026a300619e86830d4229fc1cf86dd057e145c378439b941a0e6c6078c1109f63002609c6e70dca247a608c8af17b622fa607c88917b621e2606c2bd12d1302e02d8055067a25c43c4837f126e30261378b36980f186c3664c05883a134a600cc01112a2f6c4524c0181ea3014491868d0dd630044a84c058d1a300e07a86e70dca247c600c53f03ee28ac5a0c4a70e6a2d025ffc1610e5625c453d4bfd8cba2fee3ad87fc97f301843ab87a517ea1124225840b092210745fbcb3704e60a8a5fac26f04760a824cac491132a10b21cdca0d073622ac43a889117e713ec5f4439b87362fc427d886e97e313ec4448877067a0eec1f7879312e22acc4438bd309ee22125f7c0f50a7e167c269848f08122cda1cdc39b112621b4445833d077601841f787930f2e25c43ad8ab3114617e4152823917db17ec2da8beb8ba2173c240842887372fac45388ad116a20e4458886f067a0eec57a80f503ea1e4c3ca87970f12258c39a815f02ca015c02e839b0a370afc53f439b826603d419e86fb166e0af41cd839d0a36199c35184cd0a921eda5f5cbe917c222225f4c0f517cf07d45f2c06107ee2f8e560816497c321dc19e83bb07de1e4c3cd89710fc62acc4438bd3110a2f7e29f81fd15f1283648688e7110622e44a688fb113e234450680f1123a0fa637383118806101418883e917ab026419640f189ea24e449483bb15ea07d43c987970f36) (ReplayFast.packedGroup 6 0x274c36e49c9918e247427c89c90d421a0c48c8915109a0cf42448bf098430054009800b0fa9306e19e86e71826247442689151232231c27c86830d4212244e48bf198022acc53d837f026609bc03085f9094e2fc460187030e461c5415282dd0cb9300e25384f90fc21cc4415859f15ca1b6c298853b01f218fc4b04c018f061e1438f8ac71875272619e86a109121a0c48c8915109a07bc100871b13922acc53d844f132a055412185f9156e0a945e5c7610f5d272648c89150f061e0439188290dba1b6c2bf85930c7e1edc31387ff8bf2197205cc7ff079a02e23ffc8dd140a239456f86c901e218bc31b86a7002a004c3e540b985b60bcc37380b912390bce36686c90cee1ffc20282f306d91ffe36486a70d9a18dc317891b01e200543ff40b98dce304c27c8c0118060cf4350848912322454426889513922acc03084a717e22f2c57280e7036606e40bc806d073e1e2c05c4bcb8e561cc43c48715073e01b45e54bf180c229ec09a84f9089e265407c8bf097bf03240b249c98d421a0c27c833d0efe1e143c08bdf0f162b1c414873b073e1b740e385171391300619e86a109121a0c48c884d03ee07bc10083b3012a1c6c39d87690f4600045598a7b085a04cc0aa8ab70f4a1e244e2839f0dba145c0c140018d421dfc3c0878b10520e7c53f86dd0db6145c304800097e305940648ab697bf1e143c087e310521b7436d85810afe18fc1d986f7095a14ec2cf44898d0609cc322837f13661b6a048c37710f21b9c04883e8806b1b3436486930d4a1a9c1cf8179036606d401a8489002604a2048c88117bd022e0458091129a222448980fb07762f944c34be78a0a1a22048c3350122243443b893712b21e5454a493392162f9a048c335077602445e38933126e2174494893911a20fbc120879306be25c43c489c501e603dc5f84bc790e21d9e1f7879512b2264a048c33505b62f1c3b38933126e227c079835f048a024249bc0fb06c524ce1dd8be48ecf2f1c16d83bb066a06540c986e5126624dc34186a10f2625c43c489c514f6204453f839f0dba1b6c099813504e609bc304851703061d9c162493387760cd407d83630ee225644b8879512652f1e1dd833511062f1c43680ff06c62f964ac879507dd2f1e1dd83350d422a543c987950f1225641cf836302f22f1a045c08b129a222448988ed17ca235c6008c0f97e62292600c88907760fbc3c989710f121e5c39a89c5128a24d4434894d032a303c27a850512a20184101816302ca04cc6004c0f832a22241dd833d07de1e4c4b88ab312a6303c5014bf194f604cc5f84c0f87760cf41f7879312e227145f086830d4229ec60d86dd026604d428b81830b061cf43ec4c0181f22fc6600808f089d2f965f2894c947f10642fd8265147d2f961dd888917ca307c4524be597ca2fa408489910fdd2fa60d9836f01c60d2c3f74be187d62f5e2c586ec81931c7c398408b811603245eb890b121a21dc5f08be781e230b25f0c6e518892f5e5eb887317c22f96042811b03712f864c88b2f0fc92f7e0788c3097af0eec0c986e517ae006404281b901ce046c46f88e311ce23a410184f907ea1e4c3cb89710e6a113c02d816497af1b945ef820307760fd46208bd697bf23a44c88b2f002d2f5e47389910fea2cbe1a6810906dd27260c180cd0266057a49bc9ab129124ce4d5833d07761a0c1bf827314f604d455786a1156624b449e83f500c213ec2fc81ff029e113c1d98995083a1f4c22387a50f4e27144b186dd09a6144c2c147d1894a27b20c9c6330d99032604581931126242c486887703ea03d406480f10dca243c29f84f907860fd43c987950f2e1e6c4b889630e6a1f8c5978b768327022c19e83bb032621ec41888810192006434186a1152a1e4c4b88789138a29ec1bf839f0dba072c1cdc0d304de2f3a0c9c08b03261b941dd82db0736032400c80911842313c450409187760cf442e89291272227c57a86830d421e4c4b88789138a29ec227837f14fe1b6c099809104de16ae304800380061da4162439b9276308444e419381161a3427a819301e203220c9c49b092e24ec44e85ab184903c636486cd0d4a1a9c31b800a8117022c07881930736236a0c9c193073621ca0c9c19311820e6e08d81b9006e0dd20c9c3bb07de1e4c4e2878912e21f443cc40f181e2224c462890d10ee07d4607893681e3022c00c833d07760e6c37280f110e2220c43d883110fe21b44428bdf07de2fc40fe86830d421e4c3cd8c1b12e21e243f1817d02fe0dfc53f854304de0b044b040f18dca03c444688d1184a2f9c5f840f181e20eec19e86e507de1e4c4b889c50f121a0c53f8a7b155e0afc0998135032624ca1cdc08b00320e6c441886d17be2fc45f0439b8736223446881f517ce24de07a8bf117c903c660780f1113d0e6e1dd83ef0f2627143c48971067a1a0c3508a7f14f62abc36e82bf026604d42be89330736303c078439b8b52064e0fa83bb07de1e4c3c48971126e1e5c39a879b03260e6c27c8be89267225c600439b913e2f5c499419392922fcc450408b87362724228809d014a1164472808b037206d40848192939327244868877078630a43728c4f121d30a636486cd0d4a1a9c3188c2a9393065419e83bb139221c443d883107de1e4c4b889c518521b946244c2987760fbc3c989c50f12))) (q (q (ReplayFast.packedGroup 6 0x1fdc4628c458482290a618c58102712b6e1e283c70dfd1fde31986cb0ce61fdc2e743e995b6261a045c08b00020fa436686c90d4e31021f4cc310f0a0fa2621c7610e1230fa1f4c8d911e20bce17983e8986330c4477878511b530e610183f6986300ac61c8c30988318c43158bf191ca2fc261fc347054a0a8c11c826d06e20e4c073812f02c130f607a8ae49877080c0fa88a098731b3430d83c118720fbc3cc87230bf2313c32e88e9093e16b628285ac98732f1c34582390be20fbc3cb875b00c20a92618c6cd0d921a943538c2d8c62306e47c80150016004c3eb408b800200ac04586e70dca306a615c31b045a0a4a614c4a70cb620143fe88030e1230f260dc903121e25ae1018c3f07ed022e3738001005625ac4788a050116306a612c1490b1213aa60dc6e717fe2f1a3b4c7690cb5302e3f1880297ff0d1c12a82690faa051c5ff4c0382121f52600c4f901ea14fc266408b853e304c27c806101150a7e11c8bc68117304c37384a70bf20d1c427891b0b6a17ec04a868f09d2022c1c987af04da1d8414f4ba7878227364e68bd892d700ac4b58ba697ff0e441c98bf986360a4a5f4c5b50bf6173a5ecc6a1006d25ae3728bd912d608e45e388e897b301842fc82a50e061e645574bc7868e0db25dec26506d92e9e37288fd12d7080c1e08c429017179c2f5831d0c9900ae43b802b101625ac43c868d0a0a221434585f113ce221c25386a10c82196c5bbc7f9138a2c1e583803696bf14c429d87b692d7202c4b54b45951a2b6e4ac8795155f0f041f74aab8c362aaa4b5c96b148e221a555c63b0cad291e35083c1147f0fbc4d4803692d721fc418887b140617ec27a8505110a17e4253806d0f321ddc1f783f7151a261c1de83bf040a08f41228bbc90170cdc37388790d420f041f78bc70f261e544e28959006e2a3444387ff84721e2e2da85fb148d00ae43a8873005621cc3c2c68b068e2f623b4c8030fc6167a015c875005621da188c6450dfd0a3e31f879e812b17ec2da834715b617ac2f3867f051a0a3c32684c1082a183413485ce811710ac27284430cfe106435e85cc80db16d438f87230cba196c30d863b0b9a179c20c842b088500ae373887907820fbc3cb87990eb61c8c1a38c4b005500de34086410db500ae3728885068e17e4253829d0cb609b431d86410726221c5d385fb09d21a3a000c08b00da25344448913005600dc00040918f521ff2037c0fb06ca1ddc3818061154e03ec1b287790eee2b1c3a2870309f201cc03085f915ca0a8455b81ef04e6265201bc03700de254201bc3cd0d421a0c19e85050b5215f436e882f0f0e2acc5018952800323b401b8b2712a2244c491837700020b6c1884001879a0cf44a2893510d2000455989e712a500ae49186eb12a200ac037c945126a21a4048877f00de256455e409189f20f343508683067a2acc1bf895304da01842da85fb0bd217ac31d842b0db62adc3d4882880df03ec19e83cd0d42122427c86830efe1e144b8878112b21e2c4b18ac7101620a41b280730dba1b6c11e82450b0215fc31f8091058a163c4e4402b940a00ac01bc0e701ea0dd44528be9006e06e2015c923067a0f3435084890dd6254427c8683128a24d443480950ed229ec1bf813304de17e425387ff138a1b7436d857f0c7e00ac037862700ed1ffe27c872b00e62fe23b4c945126a21a43c187850f021c8c563882900e61b7436d863f00ee189c25287fe812b248c375895109f20f343508683067a251449a886911ae00045598a7b06fe254c099826f00c228fc2fc84a708961e943d3871f138a258c60186dd0b1e134a000c33d079a1a8424484f90d061e144b88781158e202c41480730dba160404a83b30ed21cec000406d81160ddc03689030dce24cc4b5487d801630aa38ac6a70d9111e643e8364858b02541d987690e760b140c183a480ef15fc2c089ec80e7016c1008164805729ec09984f900de113c121802a80df016c10084ad02ca1cc438a807300de2582015ca7b026a113c38d80550f6e129429d8077083e00ac23c482380c217e4152480b8a7e07dc24484f90d061cac3df87db16ee150c2cc859f0f0215fc41486db0c7e160425689ec81732d14279409182ca057c02d8b3680db022c04880b9079a2ffc036882286bf01c4172406d867a1a0c350806d08722344120835f0efe1e9c4138a7b0dba04bc2be80610d9219d45af84f309da252421584f5156d0d7e49d835b12b21e2c1af803501e6227a21cc93b01e2202a036cc010d421a0c19e89370ee2271436e84930afa25c4408826d14f604d409786db155e1ddc3b787790fc626243a28ac70f121b34364861b0ce619d46058241073e0b940bc806d036a2aac038843916ef13e42c581f716ed302e27984ed16be10ac27a8c2711a5301e0058c50980318cc56f482397fe247407d8919122a1a0c41188c704822af444c87710eee302c381868b0be20a92411c68d0a0a208c48f4bff8dce304c60d88231239272625a84cc90470cf4350848901f61a0c27c806117fe04d44e48ab31022248413686330bf616d42e785e9047218ec1b288230db5272603084f9109a1e0c3c08c010e3e20a41008ab70db619044ca40b9879a02e44e4837707d12fc600a801300161f2a4e4c0b91392247c60d86a10d0614142fc85ad0b52301c24f857d0cba) (ReplayFast.packedGroup 6 0x103420484ca98b3316457a89ec959f01740b24055994e1bcc02a8ace994f08ec137829c994b0dfc6048380994707fc37f4ca18b72174a64fc2a504460a8a640cc810bd1318e63182a287970f2c1c04c9d928e005400580130fdd326e2be86dc9933127c2d343c992760f22617c6a70d4a22040058c2e966b0a840978b34992f016c0f98164992b1a943538bf0992704bc1c841cf99222cdc389858103de073a648c3d507a61c4a647c8370f653236084811b120d322e1228c898de62b6a643c239104530be44086a50d4e30ba640c26d04720a72147c65d051e12b438947cf83fa0fc22a8c5ad099a1f3c2a84c7f8212046c3f24c6d84ca234a60bc3bb067a23ca5f7c5310b312f76022804302c52f0624784950cb511a6234846709a5105e20a84170cfd2c2e24784930b392c1e252853b0b2d1f3e266846d099d154637b87cf0aa12bf62d6858295eb103420484ce877b0ef41f74a8b8c661b2a2d6c4b30a261332183c201060d147625985310afe14722d4c4b50a872a2c09c41c38382070c36e420b8e8e082a23dc49509261b621ddc40d081e201a183c05b17b90bce350858118d90a3e32e8657094a0a3a01ac6a1079e00ae32286da8003000445688b9117e00ac01a88ab0776150c43786830d420bcc04a8c1715ea1e4c3ca8971138a258c53d86dd025e15f42d442f3840622ec36486a50d4e089c23d85ac844f22dc5834057964e22ea01ac8ad117200ac4558543115e0bcc35083cd0d0622e42a1833d10de22a407d803511160d8c44c87710ef204bc4b88789138a26241bf8a7f0dba1b6c18482270afa0c1c02b85a989da16a42588c011175015e07d83630ef21f8c4c484f50a0a2d3c45d805700ba2fba183c1f7060e16a445d403590de22e445480fb116e0d8c5e08034860f07dc183454390de22c441c88b50dce1b9445788bb0406150c04a49cd8c7617a22a1c6a10d06080c27c83bb067a03d429f8af50f261e543cd89710f12271439f87e306fe29fc36e86db034a150c2cf83090c1202c403b478582361d4e1318374812b1a8434183bb067a0fc43c989710f12271453d837f14fe0e7c5bf86dd0db604cc09a8309044e145c0c1827d0ea61cea015c8ad005622a445c886f0f0a22b437388af0dca22ec1018347131e025434783c10bf627324b2cbbd114d025637388af0dca22ec10184f907822c2c25889cd0d0e1b9445d86e7115e0d1c45b883b012a16d4274867f07261af45828afd051a173413484190822042444583f30a7e2592585c6e7115e0f0458589cd939a22f2585c6870dce22bc1a388b7107602542da84e50cfe1af42e684191616133a015c8b9005621ba583c00b002a004c3dc402b80562c1c4574b7f87822f62583c0fb160e1a3463f8306960f1b945bf88ba80571b9c346802b060f141445d402b8dce1a2c25385f100561fe44e289e7117a1a84583402b8cb6279c32088bc80030004015830698ff03ec5bf43079202244c183894d1902222434684f50d1617c44f38c7f12a622943208c110ed307dc29f84a70ed13216605865a9903222464089230782320e1f787970e6a1d6c03084fb0bf230fa640c8890dd6254427c8c7f114a07dc29f85f9094e167c3f087230cb619044a985fb00d931361b7822d0076313263fc347178e0dbc1348255189b04243f74307922625344768c4d111231ec1838c7d964e254263dc337126d3136444894d11da03ec4898c4d07d2248a626c6eb12a2244c47683371112253407d8363060f13e435080fb128a21a43b887790eee271456387450e061c8c03980610bf22b9455b82a3189a0c1c3d1842c98f317e45ba427f8ea209fa63bc57d18eb190434086d898e703640944c71896614c4266430783de1c6c183864518df196c2c986de98db0f4436e4c6b861209fa634c7e30ebd27562fa864113a931961a38bbc987b274c32b443983ea30f206ac6a50c561b2a045c7970eb6208a015c0010056243444188fb0116239c19b80d511ce10e4468824102620d82630ca1106c10f2600583c886bf0f0457a40d58dce1b9448e89490406291c1fb894b0f2e1d6c411823904821e2c468408b921a220c3c286e70dca24744a4820307820fd43cb87350eb601842fc84fd187d00ae000802b011501e61208aa50eee1dbc3bc835f05ca0b8403c807501a91fde202840307be2c72015c02b0fee318434585fb0be203ec15e8241118a230c46a833700c213ec49b87710ef21ddc4e28ac70e060584151812f04da31941ca4c67826224da632c3b917b1318e136812f072d0af655281318eee1c0c41140d581f60cdc15f82bd05821ecc3db86f30e3612d40be813101a9308648d8c2098c31fdc0c94c5f8a0a247a3b9caa50ee62b9262ec98712b21e5462dc3c107e1308e0058c2298b30114021816098af1d74152402395ae008c238807a98ab09044114b7f8782261c1018a1107e11fde37387f711e22dfc4814c25984a13ba5bfc6a1182613e437380fb18aa17c42fd892100c2129c320865b0ff220144e287610e1200dc1518161077209b45bf4c55866e304c27c80fb18aa01845ab4c55866e1a8460986e706c61ddc62689210bf23146253806c989b1ddc3918771138a17d432086810cb6164c36c47f78dca03ec1f487f7121d312e3c989c50dbd1fde10187f70be217ec4888c498c8230a23fbc0fb0406)) (q (ReplayFast.packedGroup 6 0x367632080370dbe1a7403b4d9b9b1623bc6af887d12061a3c487884b0bf6244421786411afe1fe440289c50f3a1b7c4d5857d175e21da6ccc69f13d9362e34785fb1b153656088836e9b1b10b455b4d8b922221f448183c30d1e212c2178d8b0c821a0c3f987ed0f0e20a401b86df0cd215f41c0812f09e1362e6c586410d0617c42ef82771ab9362e1e18665006e20bc41586010f0e1c8454188ac9b07357c43e8903121e13d43478d951b1623bc6cc89110c82363427e84f710ee24343418d5f097227645f1812f028215f42c486df0ab220bc26e87870232360a6ccc4f51b2f17ec3474d938b7619fa6c7c11709be00cc0b94d8b9abe13d4347890f1b26362c27e84f71b1e21dc48685e5028612e41c984ed06a60d440f184130b12045c2ac84dc9b2b243c1dc83c311de362c6c9c84b085e363a6c8c69f0db1363e27a84fd09ee348643b8d2112193636425842e9b1713d427e84f710ee24340a18d210bca0e523e8c4ad0fa11dce07d87729b1303cc5154ca58cde19846524d87807e10a26c2c50910ed04b60968d4f1159360e40988da9b0317fc34549e393c60fd26bfc4a70bf2196a6bec1fd01fe0fdc6bdca1106c535e63cd8d778fc635d62538d6c9ae71c8c63c4933926623126b6c4f70b3d04b60968d698be21a2a096c12d1ad934f64b184cc8bb7129c030865b00da0a8c55b85db122104b66af890f1ae6186c69e812d1ad224326b9cd6d10fa240c6af890f1a8b080c2538d450cb935c63ce83f69adf0ccc4c7487d8dce21f46b6cae710ed21f652d887d1abb1804456412d92161b34363855d0ae23572093c127000e04b26b5c2170656101243ec6e70d1a140448686e71ad6224c43e86c90d9a1a9c69c487d921615742b88d3910fa1a943634d6b9abe2d044874d699682224a6b3c3830efa05826b2c90d0a1a21da6b1c0fb11312bb63818aec9ac31d844114d5f8dca2c9a587c3c3161e2a526aec6a510f9356e285868c9ab313f46ac4d498a7e129c27b81fd1a9134f636386cd0d4a34f26acc20300c2129c2fc81650e621cd439187970fbe196c1fa86d70b392f9e3728be6977312e45dc4d5785660ad406080689a7b242c2ac8d3c9aab0f0c4774d5388fe1752624c5f5040631226a8cbf9137d353e300868a9a9b158437286c89a97097412689069a93167c605865c9a8f1c7c3f04d459a6e0fda6a1c25304ce117a69cc90b0c5618c443e4b4386e22d0c1a6834b1a7135062da85ea92db25b41fb4d3f8cfa137269ec56b10f934ee030844a9a73109c20841c987060dfc37a81c90e4e04da69bc7230f31300e60188c697c714044d3401b81ee290c1fb801b17c534ce18a8d3297770d545dd4d3586ae062c1d84d33846a0b5a698c33507860e025f9cbf31a5b180445f4d2784ae283a370c95912c61b825f9cd271a5a1bac5f989229a5f00ec0924a57869e295a65dc245197534b65938d269a5725e45264d2992e225e45414d2792a214fc0fb84f901ea180445f8af90fce1c245724cfd99fa34960e9814a9a4719a436d4d218286276268fc35106a6104268ec33f06821bba68dc67909bd3466594890e9a2f2ef413283750cf60d341a585d3007a241a688c6d913a6195259ec84b0d0e1bac487869509f214f403084a70bf6244421786410d0228042be84f109d6337c097867d096218944628bbd11b603ec4d28b3c987f24346888c3f121d34565448cbf93ae195a61fcb270be21a1c34a85fb1222018427d86410d02127c3ce87610e121dec54a83ef054623bc61f83b904da236c1c78333126d127e402882f0cb61b6424f8cbe9a271cd43ef4d1192d62432687c6b513ae1952686c6b513160d82685c4f709a631c420d89ec9a1331ec683c98b147534162f585e71a070c7414849a5934a0582680c39f01a60e741cf860703061cf43db4cff896614d466986b699fb13cc2758cfb82961a1c0ef840299f3274c32d4a019402165a4fbc26513ee2ef267bc26504d209546774cf586de0dd41a6834b04ca09a43d84cf39652253a2e2c3470bf62f1c53882690b8a049423e867e99e32ca44694cef911a2cbc3d84cd19146046c6684ced9122046c3eb4cdd8bf22fa430d8cdc99d704241b94cd589f214f466a86b299d30d1c1b847c189f6102c206840911be1f0456b4ce78e3e1f12672ca3d102e3382671c4f9095a080452e4cdd8a7a129c66e41e982f607a40d04ce189f6129c0fb8a5c99bf129c2fc8cdd96421aca66dc6b3089633663d4881a98070d1c5e3836f007609446014cd789f22cf24c0c53d130126ce19e83cd156626cc5ec4cd590361c1c2694cd390361c1c2654cb7927a32da668c8a302121ef2667c1510705265e19489969983330432b4cc5996a3312666c57d16c9332e08d81090fe933260df816095970cf456543cb867a04d41e54cc784da0e3a1d1c66f096a0e8a015c79f192200ac4f64cc5998627b40f683c707e1330e1e283ee998332d435a86bb07ee0fbc34b86990a8e07b418589ec997f15f42d34cbd869a1f9265dc713047a1bba65cc3cd0db532de430892d13d932d60ff83f6996707bc09a81628f6b0ffc5da8b1c8a9f1ed42a7437b86f60e7a0e2c1c5073d0e9645081090236005a115c80704560e92658c547195f188c3594cad868e29c41b6826904ca09543d88109111932ae24784930b2d32a61a687d6994f) (ReplayFast.packedGroup 6 0x127c48186eb121e140434784a70be212e407189130d2a35c443b815b109622b403085fb122210bc3208681134e30942be851f0db2136c41684190e8a112a54ecd3d0fb92a3e300832704b60ae44cb8a9d0ba907be0718913093e240c375890f0a7a1a546b8887702b6212448289090d6e207440f87230fc6338c2ed88ad094e167c2cb81ef0afe1804547861b0c46187431289ed118a191412d865b17d217cc4884a8f964619642f9863b122225ae2da8a8e8bb71bac48780e31226206c3d488210ec2207459e85da893f127c4b58b8f987e243a4b5c49f1ae221dc0ad896b0d1d176e39185f90bb525ae10180e31226140448684a70a7a25ac52e88ad0fba258c4be86bb0d6e186c3128667118a132c12d8b8e9b33205c35d4c3f8a0a1a3a24fc49f077230fc6ae4d8392fa2a2261fc3eb1ae221dc1f787971b321d6c643449f9096360c6b888770d0e038c1f586ed1b42051c24f838f0cfa0d4427589070b4616846ae80e3122630fc6d2c42709b5127e6b888770d0e038c1f586ed1b4204bc0ad826d1aba038c48986950be2018415187590ebe1d842fd897d158e244435b81630c821a0429781e7093d36861f58da09ae335c4375850f1b4935c6284890b10961a3c0a185fb1ae1331e35988170b2d2f86297854509ba044c449415b97c2243c66383eb02b621dc27a8da58d1e050c6d0cda109de13c433e858707220e4c18d83e49b43212c6c1c5fb085d359608c826516852f860718be1198f240c0ad887709ea050c34785fb1b05056e27a80e31226212c0ad8625118a1a3c2f886010bf622b4488842f09f6018427e890d121e27644d384b90dd6051c2d185a11206359426e84db0d2a1a043208d99007a0fbc24f8d1f07722ee63b08cc682b72ee40ad890297731bac6d2415b89ea038c4898da111b60d1c3478a890be2205441089c50f3a1d845dc88ad07ee0fbc0ad83b9198f331c1514da589fa243a6d0c4f501c6244c424890512121a54544881502b22714456868f1773038c489869509ea212c2ff842f122213ec3408641177224320acc815104227143ce877b196a330c6d28245047a05641b18663106e1bfc56d81c307e1056607481590de636826d2c36906c203dc0ac88371b432b6c1f84d9b8a5e1ada6ccc7990e461e544be8793138a240c071891310922414484869515121adc30d84730c3a2fa448885f50d02190401b865b0db20f141e38513095627b26c3c5450e2d36163208d149b071424485884b165235c6217887c9acb094c13389069a7310a4318847f0d9619cc2e74cf989de13ac0f080d7029532166bd89aa92df1b7c4e98d7e90fb13c42778b610cfa078c5da470b84ae0db2382c5b508ae18ac216cbe90453361c2e6407b8e0a1c2c03d40e390fa240c6af890f1b0610b40718229078e16040f887a193c604b6253859c81c7038c0968c850d0e360c6af887d1206243c25285090a0221dc48682030be617e429d8911115a167c2da87e719f225ba216c0e3025a32143438d831abe21f4481890f0a2215fc253842d0fba258c280890d0be614c42598911099616d469c84190b9910b62ce8597040614c46b2422981c604b464286871b06357c43e8903121e129c2f985f9122222b42da82290c7e10b42848cf910ee080c264c3f51a6e1962216c61b0c3e36a2114c9110b6a243c2538849120a24243d9879f0f4208a42848501085a21dc486820319f2132403b86451b4e1e543cc89590e46196430d8be90472097c55288da8993080c253805d07ea1e5c3cd87350f521f8c0b284c9088933e61dc83c311de0a241ca8c4989d217aa114c5b5109224246248713040a16743ed87e712e227143ce822907ea17ac1dc83c311de13a41ca4c49878a191461a86de986f097c46d40e3990a360c6af887d1206243c0718435040636124edc3c50c8a33e436f46718a76106c58389db099510d625384348cab1a746cc44359ae21672114c26d051223bc34183c314fa0dfa071c12d190a1a1c6c18d5f10fa240c4878849120a24242be85090a0221dc4868203094e366c6d28229083210d448885b50b9a174430d8d390d861af432a84bf0a5a30dc33f806101c608c44568261120d10d620d8909120a21246af890f10fa240c1018d9b1b4a129c340865b0ff2201461b89790f3a10d46d385dd0b6201da114c909120a21246af890f025a360c6428501121a21f4481850910ee080c3438d9b1b4a129c2bf85811b5631246d08681094e080c424890512121e643f0882b1b4e167c37f87130a761d443cf8d9d0d3a16c41dc83c311de08a42ef89790ff2196a114c73104da09ec1ca8229025e19c4263815e9b57242448288491b4a129c2c08da10f32369c4ca84430f521ff432d4da9918a096c5f44da7878a0fd26d2c4a70b021904322863f132a01dc29d841b0b3e368e6a384429b37129c101805d186e196c32086d712220fd40368798986f20143fe88030e121ea43f18c3702c932163478c851b1717ec4884d719ae21f9a690c20507ed321643e89031b36362c4778d5f0d1e360c487884b0bae10bc642857d17c613c4486814310ee31246ae4c859096175c21786810c82129c1e283c70be22124482890919f21b6434e869f190a27b430088ad1afe200c3f1859d160e080c6904c85840a32142ce4da18e46196a6cdc68f1b3635726cfc4b909b5)))) (q (q (q (ReplayFast.packedGroup 6 0x904455480796761aca25bc7b3096e1a7440348c5894e165a456c32b064a2df405487f1827e0e523e9c1430a0627622ecc7b30a7314e46e544798cd21ad221fc17703a605ca0adc0ed06c5054610b820f0151038e2ec88ad0c0211e402985d9115a038c489843f02a2240c31288c5064e294a0a8c15b11de0544399c793152905460ad88ef078610fc34180e312261a5423c80530bb222b4482890912e227145b286db0c0a2a543ca895912c625f435b84730a261bdc3e9815104da0ad411c87331672236a399c5d904be22b20a8c15b11de1a0c23c8be101c6244c1c2837f026a0544337858319ae2c1a21fc0e312262e8434a86b510421e7423c8be102b623bc54a89030dd6243c3f88733121a14f44d088db19be335421d843f164130de25c850109b92e6e34b86210d6911e664685d9115a1804071891317c211e4481890f10962c1e4d8890c9097080c1fb8795109325f429e871688f317644568be1029a056c4258ba10dd611e46ae47339096056c5f0814d0bb222b43758cdc88f32e84375890f0fe2038c48985d9115a11e4425890b02b623bc341869506560c9405481bb064e23143128be110922414484853d0d662054410881b103a207c4e287090e0e1c8c3f18ce317362c1c07d8732960f05946388c370db22c1c6d74c378dae164c32c4b9b8bb222b423c8be117421bac48780e31226212c4858695064e2314312853d0d66207c3f18ce310361c1c40a89c50fe2056c477868306560c9405481bb109224144848b9b16ca1b6c2bf86450c7e1f4452e814f1a152e86695868a97372f840ad88ef102a20844b8870910260584399ccdf11b511e6425815b17c205342ec88ad191a3574646890f17362f8407189130a7a1a5423c83ff03ce37245f080e31226337c68b81650e661aca23cc15b11de1a0c0718913121e14f45cd85d9115a2f840a683b91a562e846e1826d1bb20ae411c8c37066a03ec23c88109bb317644568be1029a038c48982a700d200bc1ba8dc99342236a6e1c2b3056e00c40344b9b97c21fc448784fb173624326aeccdd1219352e29e84f9134134ae2ec8d5c9a3314146e64a3792fa258c29e8a3719ad337e2ec88ad01ce0dd41b7834d1a952e6e2858b9a99bb140434785ff085e375a646c505173717646e688ac92d309cc1378968971f07840a545db86c6370c35b45d98bb617644888b8f12062f840ad88ef01c6244c4248b29121e2e6c280890d0a7a1a5466f8d1719ba236c11c806e9737176464647f189fa2f822edcb8f12062f84594890f09fa176448885db121a19ae2808d968bb7056c477833511b62e3c48185d912222ca448789e71a2e19a45f080e3122614f42ed86b28bb3056c4778be104ee17dc03085d90eae0a8a2ecc5d902b623bc13b85f70d0a34aa2ecc7f102b623bc5f082770bee01842eb884b085e1a1433686650bb219ac151875712e227141c1812f136a13c2335c15b11de2f8413b85f700c21404282890d121e19ac3ac82a28cd7038c489853d0cd619945f0896312fa335c35980fb1b911fc60ad88ef04ee17dc3428b9b02b623bc5f082770bee01843f98761054208e43f88333066a0db446d47f18bee2f840ad88ef04ee1fcc3f887450f0e175c425842f0d0a0e0c0978d1909ea13ec4ec890c9a332f840308b8f12063464224490786960d3448349ff8dba27fc2cc4dd7897214045f189d919f2078426e8d558a3e1622694c11f13d52e3e5c7890d1a520fac0718d550a161bb43454d559a521a3a5c7cbe11a5235546278b8e987b30f436d4d8b8a6a27b2048c65d0122112a694cd291b152d1e08f8b4713d5375668e83829a53056c47782770be22f8403082a31a521d5a6e9c0370c8230f2587c335161d37462ff8ae897c321dc5f088ad1b9f14246e6c6010d1d35560ad8d548a6714cc6e5c6990d6d371635b86b508e614cc3d94cc18c362fa25f0c87701c6244c2848cc1121e2f8434785fb1b8a24426e3c6950d66275c53a4dc58c821a546dbc6b7103a35163918d7e97c314f448684b917c13306284815b11de2b9c3758903188632366cb891098870f0c58788938c822ab20adcdc5115a371c43b80611b9636dc46d815b0d1a13d434585f101c6244c42489051212373c11c82551126240c6a28823121e310c3ad850b100a20843cb8cc11219224e6db88db068e37344498c8d06dd373e6db8bc711b537366e5815b0d1617c434680e312263734486850b121e129c2a28b209b9b372c0ad868b0be2038c489854b164234662538d189b9736dc6e4cd1711b5371e0ad8ae69b8b056c6a74b15962a0da26e1c0e70a5e13726e0c36906c203dc41b4dbf8e261bfc3778dbd906e03a41b14db79b6e24340ad89f29b6f038c4898db709ea14242828877121e36ee29e89a096432c8435d49a181f62684410881b0ef61c1c5d949a181f629e435b89370cce2682371c63b0dc536e629787169b6f056c3464db5878a36ce1e389ec8c8717d4321865a9b63187434b86b49b5f191431f89ec979b0da45e683628f8714f43e149dd93ba1ada6d6c5bb0c9936ae1f88ac102c5205e40b86b69b5300bc01d82b49b4f180412d82b29b43129c6b8c5f314e9345e07189130c36189468b88c49a7b17fc2f64b3d863e0f920f7c16502c603ac09c415b82b607bc4864b2399ce112a24fc6411a1d056e280868f0c02) (ReplayFast.packedGroup 6 0x3674215846517c6093c30084290ba10c4e2de83550d5219fc3548355150a192a141c5bd050617fc2f585e906aa1a3c28484e50cfe1aac74583130136370a325c5bd06aa19d436585210ae2005416a88190c32192c1d7818907cd28465088966870b2b040ae437d870a198c1be4e8d8f3a26aa4e7c06109f60a8c5788160895f1a544e740c7895e031a740c8270db52386243857290a3003c00488510596238474045a78a1e169a745c6ab0c993a264b889c51a623a1e5b686dc86270c4c3264e85994e03bc3774a778f2e1ff463783f484ff09fc56d48e1801e0024428808714ee2382741ce83177619cc007800910a22b444704e8394ee003c004885105963a061298b0705fd39fe4e28695006d2b46129863515a12ff641184a717f939f6439882311512c1e3168e7c94ef0b2c007800910a20d540438081002a28bc2df88190d56076c53b83e7160e0c7c17a86188c5f18dc31780149cfb18d400a4e7b806e23aa73cc0f303ea290a73bc6c7090a1b2273ac05f169539ce1e68af294f325644be8a7906c539c61a4836e9cdf15642b58c1a81fb03f441b4e6d8b1202640eb806b02dd29ae31986a70d9521460c686ad10a229aa735c0fb099939a607589c89ccf194c322859f0b2e080403b4c2d8d52035461686ca9ccb0f641d64e61965e39841b78a5319d9398e25884cc9cc306545978e5f04d232a272fc37506da0d2c6764e5d810e0bf272dc53d1a11396612388369caf0b5440c4e558a7a134a729c085060132a61a58ca886171b7418586d89ca3080402d81629c9f1d84152480792c625f44034e4d89ea1a32725c9631661206635588189c930d5c3eb4e4785920bda3b5c6ad031a0ec2308c6110ed52e362608b8c9c8b1bb434641df83be0e3c11b831707c91abe20b845f08ba1aba721c245047a1bca3a3c7470411390631f85509c7f2cbc50f8df90fdd38f653e8ab28efb058c3be83849a631a0c69849cd84da273242fc18d10bd378633c85cc97ff019c0b6402b8d0600aa2a8caf50aa112ce12f8bfe874712cc1d145a9881a16a24b5c5ff12d5063e006818e805711ec0154d0b9bc2342a2a8c4930aa1171630085c4985317e4614406f866a01ba1d1c66707451da627d87689b5f12546d747d1891e1f424b4c04712d132962068ca492af1a144ab467189ee19c24eac68113a901de2498076828b00340a245a9808a16a271dc299000123861aa88e0945336645144cdd8bfa337267fc69919fd11f6003847c831f1ab40c743878d060e1a28ec69f0a39265602489949997047c6654c7f822231fa603c8cf180d37260278dc897431aac5d049078692241a044c483011110be028842e9c7308d41494e378bea0a7271ac16315e20a6a719c75d06c138c63b0829c9c5f045412e83709c5b0b3c1da4e2b894e17cc2214e2993161aea6f2c5550abe0052406c50b0851063e0c783570022001c230880d1bca0ed2713c3d7069e0e3a712c5fd1a81388e5f18e230a3e3092711c9b10a0212e45f18c2509b6149c2e184271c43347c4d74e1f8d6200041eb84029c3b1a9470cc62b0d8d26ee4dd87da871b19f41c684f2944f289c14283251c3200c41594e1b83ee2bda216c5b50bce202c22b860d0859386604d8069144d335620c861b19a9385e5be8bb501510f861a7828507c20e3a591cb23099538562b886cc9c2719f42754e119092209a707c40108060c940a84297801200bc6d4803d0572174418785b5052d3836285868e9c17076c1f24e098982051c27944a9895208142cf4e07831606da0efc39303be0e3a702c03d0851380e34a86d89a2f13f42538d169c032a5c2138e010b6e15b42ad800a9b330134027839299d70d346754d1783ee15146cc859e865f0acc68b832e95a70d445694e01952e047433c84e092b70b5c4ad4dff923a296c4a64df38c3617326f7cdf316552cf627c833716792d263128a88967b03ec29e8dee904b0a242f4838f0726077c59e432b869e0f5c1c8838f050a0a046fa8327065602a441281d916920b5a4ebc9d70d65192634083c50c921b6a6fec63305ad2a760fe853f153932f61ba836f049a097465e4dfb965e37e400b8a1f8696287a6fcc11b1bf1308e3548c229bef22445978df706961f5c6768df984ba0dd26fbc891165e0db41b7824d19d937d60a883fe9be719bc6f74df186a20d4c3ea4def9aba0d9a6f6c91d0dce25326f5c3cd17b137a626e84db021a10426f3cc1312a1379618b82d6953b2a742cc414586a62df40a280a89bc719044a54387867a0f341c34145828a0e426f0c40d08121342351c3b30e7627b40c186a3073d377e1018be09bbb0d4414683929bb701ac0ba4dd98b46372e0b8802f02e937262f2842e9abb1de44af898910362f42695c3510825345e15980c10569337e07f80f311052bde2a289dc80c70a2403187c786a62bda031c5ff0d1e337c6c0828900c60ad415b87c7051236b42f584e907260e541a8834f07f2104c59e825901320cba66fc2890bfe34f42f484e90cf60e4a66ec5b504c2093c20985ea80c717fc347828900c613a41c9867b06a22ae4209406380960a242ff8b8b1a7a17ac339867b0b7a0e4c1c7841703be0c7c03180a898470d241d8489d913a308a646c5ff0d1d2a6e0e88a9a97c3018427e816497431aa43568c9c960f0c5c18d823694a7095450e49059186)) (q (ReplayFast.packedGroup 6 0x186c31285cf119e19ec5de48b7941e242c1e68bc711f1027604e88b6961f09b473949e18c4a3612492c0690561216e1f586b1013a22dc6a78dcd10af141437648098a1213c22ecc6230d75169e1ea802a891b046c04281b688a3188c2a686ba8523189435a40fd81fa0da20a5ce43106e03bc1b140a5810a043c0dc409d8296027447c8291128e1b9c05242919d420a443fc864108a235fc49f4291813a23e413b868508a224fc14888e5066a126424d89711cfe0e0c09784f10a12335c4404451813a23e40a586eb014b2e2c48d409d88a2052c14c885b0932029c052809d09363824246893f0dca1bac4a3891b066215ec4a185f50c82291c68a80e30c3618944678e9b1011123614888e50296169c48d86e7128e1234440849909362f8c6a5893a8b4f1234440849909362f8c49d829111ca03ec6ac4435840610d2246c499093611662848bae88a30a4447289e1128e052c246891b08a2116422d889d0dd624fc2a2871710421dec40a89790d2a126424d857b128617d4320868117c624ec07f8b7112ce261c33688f901c6177c1368e26892f390c3d9448d892e257c14888e51ad609142bd89430bea114422c845b113a27844a3892510ae123458786410d02291c47c84af1a2a038c1a783b90c3a188c56e8881136e03cc3ca836312fa20dc2ec449788a2116422d889d13c2251c24b849b0f2e206c4db83f70b4e22026b5c29111ca114422c845b113a27844a38497093639e44408d6b0f2e206c1fb85a783ce07f449f8db90b4d35ae14888e513c2251c2bd89430eb6257c71b8b3906c209b447c83330cc60e3c32083b9095d2786750845108b2116c44e814b0dca24fc373891b03fa0fdc3cc87230c8235fa2f7c1190a1a277c5a189e104aa09a425e841485230a64053857b05220d1c5e38a5306de09a42f742918af6250c148891b188623e2148c29111f20a641a380a7178e29c401d857b14a617be1498d6a85230ddc14c8499014e127470f867b06920d2c48582910bde26cc4a14e8b822a0dd270fcea102961b9c4a38bb9177a233a5dcc6410bea25563128d148f5b08e44b64209977213aa0a5cb27127e2b9c44089550412239424c8459014a116c24d845117c624ec5a0889d165e052c279867d06da0dbc01d87ac92ab2554228845908b608244728e1f113a2c9c49f849909362d047454e1f965e29c408d87ad94a61eb23a5c11106e908264aa874b0d1a082466b8505127d335e47c83d300c223e4341833509ea249442b8499091a126c5f1893b01f601bc122823d0af6250c32082771ace2cdc1008c2884131a3427a874b0772082448d849909362f8c594893b0d1624fc07d85f1094e01842bd894319ae33fe1c8838f025e09b44e74cd781f6126424d86770cfa0d3c279890b025e396c0b089470e621b1c391861b14e908d611a829097731264052849b1d3d1d2e346849909362f8c49d820912362b9c44080fb053213d4282893f00c215ec4a1874b02c2059409781e709e612c45dc882f104e1e1c4b18b9719ae133447c89470a5e387a5dcc6410dbe163c2668d450f891d2e3208d450e61082675082090c8216544678681095e251c2288a4701c62e845094595955a1d9a104cea10bae2e2c47c8299014e0ee41e080e3069e08244a38e911c720e3a220c627116508265c588f90782038c1a783b91d4219042fa84410412196c5dc8804841312ac75085f50882190468a861d0c461a541e383c50d02249442b848d13da082436c857f1d1d082642b848d07661d2c492882f104e1e743bd876112fa0fdc1528c9f0d6e14e42ca82451b7e0822220c6411a2a187431183c7078a1a044928857091a3a8c4f68ea50cb6126424d843b08822f8c67f893a9d4b1a543fc87fb138a25f436c85130d6d3a8e05980b507ee34de69b865a9d43250c2bdc5fb0af52e2e14c83771886250c2fd8b8a9d3f13c4260814a9d3b09041b44e9b84ce094c3d6480985f20c0404288089d330d246ca4e9784ca2d5274ac27706f9394e12c8e529ce70cf47394e93823e29c2697cbc71a5e29c2748c34f0d520eba5c5c499014e12742f38b8b0b7a0a42747cb27127d3a2e5f1893a9b87032c1c1457b893212742bd4af3866a0f0c5794d6b8726035c3d6495595ce2202459c24105c1139654a897f15110f9e1a0813307050c7e2b8855d00290a0e14184e507ce0c7c48d880d8dce353a18fc00f11661aa418f8ac110190c7e35483550b7e0b541d7831f0c561862459c6e710310f9e272828307ce192e2dc864a87cf35ac4a183e70d86353a1f3c6810d52287c4728459014e029422d845107d61b244598c1b07ce0f0c19a8bbb12a922ce1278499014e126c1aa8009050222cc16582370cf213ac55a86871aad22ce14088b29b3b1b942b486c8863f0c7c3094d6b87d635ac315880c9ad71aa4560c5710c621b2a4bac26d1569203642886a906aa00540c683b5046a0b4445944e58b7220342728922901b0fac4064955916609b44ba480d8012093c3008d4f1b9a173c2e886ed09022032459c24f0c020cba272c94710a20a0c4a9800f065624042f984e4903335ac5178e0e89cb20644a38355001e093c3008d4f0ba2173c37584810c722544230861111660ee451780ab09c9206630d864b849e272a272c6410d0a24d44a288690012195c61e87f90cca25e44e285dd12aa) (ReplayFast.packedGroup 6 0x19fa211c56d0845380606b81229bff013402884ee9beb013402783949be715741e44de58b6a096c2e84db991f61a144a54dad8ad630822edc97d0bb529b653682a29af704bc4ec4d6b82ae11126acc357002d2e3e30d862517d2096c4694617971e13aa18fc617046d027604e831e9033027440c4313813a0c4a510c09d144118be04e862e960f02745834cdd813a3792428c09d10a1331604e8e82998302746fa4a9b813a2a6a456c09d1159321e04e8e0e865702741954145813a0512624c09d1c2d309e04e8e0090fb027443e4151813a05423dac09d0f691fde04e87f6801702740054013813a004a078c09d01e1232e04e88ca963b027458e4323813a0c8a00ac09d0029245e04e891696fb02745be4a55813a2952514c09d14512d8604e8b6083ab02740ea4a2f813a28ba054c09d01512dce04382f7090e00ec0dc4423823a108c2714b59813a2eb4465800b082d2c5e07d8aea8f8717f462441598d062d643e1815912011f0e3418b59162e140447d80fb0a0a23f427a87c282b32d643418b170a0a23f428088fb0d0223fc0ac88ab0bfe198c52d8b7296b32c5c27a8681184e1404282894b129e03ec3e18b5912a51f0e330865f0f852d663408c27162e056445e8b590d0e353a5acc681184e2c5c282894f0a02252c3318a5b16b224825e9c52f17a5309e58b8505184e05346304c27984e2c5c27a81590cc2197c45d88bf0a0222e407d87c2984f05346138c618bfe0a246304c6f851225ac2ff834f07c236b444e4c618f8e31262da8cdd1572355a613c1591176056458b85011172309c45785fb14b5309e3318b5897a71aa45454b7391e22d661018a4f949e24da59ac03d007206da58bc1590d02365c4a14a199a96254a06dc0db06aa1f5a4f8ca9306c5250e6e688bc927f198c368c77506c110b61fd839082b310b40ac86810da219ac49048818e060a82368c42d098a1a0432f86d111022c5c335894f097214044d8842f09fa27645f18c25009a15f4293851f1c3615ec26d88a3023a170c71048818d021a0c216866b11fd1b463358953086b1b9c4f9442d8d061a044a1842d11fe252c07d8cf309f201842fc86d1110214bc4a986e70d921b3433b8633086a090446a442d928624fc2168b29129110b649f84fd02b2198c2fd842d1bfe10ac61387af0f4e1dec4be8361134b2a2411c8cc08da3129c27c80fb0cc239ac3df87c90f8a1c1c4e287090e461f7c57285970daa1b44637488180c214f472d8880928705643408921123a24fe07d85b50bf610b403084fb0bf210ac49f87790eee1d1438184470832321c2e8493f8cc60d8a42fc4bf10bd242e11c8be891032204071812f14ad22766248392886b198c1b287790eee2b1c3818b3502c1064e0698183143204e20acc09d086a1a0c3408663113a131449f88ff129e10bc28284b90b0a2764026814702b2242c2bd8d9f06c600f4210841112be347c2dc80150f2e19fc355894282b31a0421a893f129e21944988941113a01840c9865f0cc614bc2b186b7114605640fa8b58927f17ec44e8e0d127d251e13f82a2927f0fac0c986b1113a239628086ed0d11227644e80610326197c2da85fb085a10ac472893910ba24a42fc88f904722fa42e8861b08322a2440d81590f52111a472c6610cc603ec49b84fb0ef2257c4c4881b099e2a2420c8df2913b1a044a0893110ca252c0c9865f0cc624dc4af879710361c5c6d88cb10a6a33120c9c4350d02064c4a98c111b2d064e47284350d0222744a786e5121624fc120819311a9250e55780e29217039c07d857a913b10d444e890b1b3e250c4a480fb0b6a17ec2e88239127d250e44e843512162f4a49fc66302620d9249dc5fb0859242e2828501129216d42fd85d104720af244ec4350cc2198c20c889d09ea1414280894915ae1f243bd8936913b10d4341889d1abe23f244ec419113a1314330806109f617e456b85b50bf61c143e2880b0e3e10ac223489d886a22745e98949097230dc073803d002e0d442de867f0d520fa4487489d886a2f4c4a48c37113a042c45048e591ca13d429784350cc2198c2828501129203ec5ad48e58d022394485891b9b2e254a485c52f0ac21a043728a03129603ec27d8b7291f3198c71982a491cb14bc21a86610cc6254444e88a10ade252407d84fb16b5227633180f31af626da440c66101f613ec4d28e6a886b13f410184350bf2129c36a86d11a6d15ee61b894a893b198c63083f689372a2c46844998d521b2a22dc56f0ab215ac44e4209869e0e4a053c5ff13bd027604e8dcf1ad615ec4a3809d093a116c104896b1286029c6af893e814f17cc3208881123615ec4a38633014d082622d861b110235ac48d88f907860824282893f0406129c75086410991082624c849b0411116e6ac8d6b12363a8432085f30af6251c372893f094e220424c849b17c624ec27c82030cb634dc40188e50fc627c436540a7894e080c04e80a708b634dc1dc88e507822b4c48582d7069e0eba69bcd3707e935ae2bd89470dce35666a7809c99af1b9c3634b8b8dca1a32472c57b128e1aa41e0890a919f084c47a48b781d203dc37d485b894e17cc29e8dc68af702742bd8dcf110115ee04e885b123615ec4728499093637346a784f50dd624fc5f18dbb127515ee04e86010af6097c4a18695116e00dc413897d0d6a))) (q (q (ReplayFast.packedGroup 6 0x3402067cf2311b215fc48586d711de23dc4798845033e241406788051afd242e74180e31d863b8c461882f0c662dfc5a2890b11fd3a0e47b88f3108a0e64741819f11853a0e1f78a410ece16543ca8101067220dc322863f0eda30b63b287b3058e11024eec4f713b90bb635482cf05da3a0c36549dd9d423b644778c2d1e16240429e8695078a0f1c47b88f3108a1adc4ee881b040a1c1c56d87131a0208f41228e43106e3a145adc4b516b530b64778f2311b21aa41e283c7077223dc4798845033e241406787e7100a23142978531185a0354365818d0c360ec41d6828f0cf60d5469985f10bea0c642f488fe9db33b64480853d16ca209c4be87169db33c8c76c88d89e4704441ba8b2f1d793b6664488c31662067c0714b318d423b6436e419f8c661aa44288cbb0d961f5c7418267010a2afa058c53f01fe2cc426687390dfe12d40fd81870b3e02c40cf4f2184ee39ca691cd2306fd3c7e08281150f71284607f8a1107e12dbe199867d16de0e0278ec25504d21ef278dc0b50b3d32ee0818cba9da70d243548ed306dd3c6612887d49e2f0d24354836f06da0ebc0828115045e1f52598c0ff1662133425a8e429e2b03fc4b3498393061c5a789c045008e0df275ec2551d793c462fd80089e1f12544b74f0d87862e5c3208d459a8a1e0a785ce9911b1033e3ce877b07ee0d841b48205019d32ee1ab813d19753b461ba8a53165e3b42784c42b1cea2e92783c35719753b5613384289a07063476a45eb8bd6179c1168d029e0b09a400b4f038b921b1a780c349137900262da8d050bd600241168bec9dff18cc7644e3d92e2271471e4efd84d209543dc4ebd84d21f5a477c3c3078223ba65dc4c11d790ef61de8cba9df725e44e285df0cca31d277cc04d009e027c0508df504120f9277bc00b08513bd62a5815b10421c5a5aecb5d0bc53bce1a38b129de30fc43c98795138a256453e83609dcf363c7734eef8dda2b9a095c01102553a862848d971d413bb60a1887c9b5b364c26e85591b593bae1a38143017e21f46ee8105022a104a11bc2bb046d3ba6410815b8f3a1dec0ad4a41848229041f74ee3878230ca106c4c51b263b8c26e41eb831208320adc1eb01fb03f419d815a83d7330c0f583f69453151453c4173869e02fe0a1817302e202fc5144ee7828610bc4ec4ee59b0e235a771c45b113d2fbe2bf8bee9dc319f466e8aee9dbf14fc57c8bb30fb93b760878103002d3a06126825d0fe9326e64d84f28c931b6c324864700ed30ae33286cf0bbd2aee4df8c2b15751c762d886470e3a3a025fcc34f04122fe41c84bb392b2258c5d94edb869e0ebc1c78e39862a38e276cc3c11869083610681b09daf07f41fb4b95801a062c5ca80a897071a845c14ed58aba06ca57bc1fd15ed3b4e0828115082d3b4613487ee9d9f043c3e541eb83d607e437f40fd9c8603f41b04ecd83e21662765c9e315f13b2635486c69d8f18fc5af4ec58206043c3f74c8987de1e4c3ca89c512b229f44c940cf819e0ce40808c889d8709045a24d018d2a14f435b88210ef620544e2836106d2033c19c81010dde1bcc3898adb0b022d920e2c1c51a013b06101865f09f214f44c086d513b9364e3528d9294cf047c53346d3840605644548c4f0da630a275fc10d0242105a75ec18b01c9389633d82891d52389275dc56b1d693ae601e85d08107020c0dc4eb58016005475a4eb78c3619725acc46316b12a462138a909d47039c5954b218c4a2c8265fc42704ce174a24ec21b042202a20acc159093a279c5738e9e98a31a0c480449d893a05643758c511d3e3a8c7564c618d02254a628c49d02b21b9c37585fb1b2e13d428489b11d2222244418c6110de22142fc853d18a232fa75ac0130fc932fe330865f103a1f1465f86b29d67156c2104eb18bf21c0c391829d139a35fa757c5fb1a8132fe265861b1c3d2ba665f86b4893b12745748ead8d021a0c47f4eab8d0623c2574c5fb02b22ba4748c68310e91276748849c9d5317f455c4e919d523a44157c50f191a050c347868d085e2bbc278867d0b462ad415781749d533a44284814310fa3a9e3478e9b8bfe10ba748c15918c23a7a0cbc197073d24fe6cf86a50d4e1082331c1fd18b9179655a85e515dd1276748893f0a1e127434085879b2e248224ece911d3624fc287865f0cc61a040a18ea712a622f4432893112821a3c2f8842f0fa62bbc278894b0cfa161c5b8849d156a0e44451824106360a4c46a885107c93a9e748893f1b67143c6cb4d8f8286363c4d8493f82b23a7c47cc5051b2d1276331893f06c2127447c85350a8e257c059879710360fbc6618db11b653a6e6af8e9099a7334c38b4d8f89721f4c6c785e519ba2ad2748c1591d4e365c33585090bf60564437887f10f620c4442887911063a6c7484ea79d3e3a8e2848ea1828610bc43e4e9f8d02221a74dc8850bf2129c27b806c9d23198c3cc877707de34841b1836115b63a3e0778e428aab15c424c44ff8aaa13fa741c55d0ae2306a195c32b009e389a73fc62b0ba539ae67c84de9c4b0a2466e8e249c6f08e45464d2b898219fa66ec3531a5513fe2af84ff19ba002c0098413134d38ce27f84211b3d388625f852c9c3f10645254e1b8026002c00a80169c2f002c1354421884e10842318013002a1042707c013002a002c3de4e0d8b72) (ReplayFast.packedGroup 6 0xa3e42288f714d22244479815b100a07f41f887950f36256407e86d711fe1d042bf85811afe17e4253863f0c8a0a3c3d986ff08ee017c388474199123bc43ff88c28daf175c3c8857d085e2f8a338c355137907ee0fe8c0a8163045478c40099dde00240fd83b91d4223c41e689031e2e23741e983d50a121fb42be86d7171a15fc2be891d120622bc478884d122a246427b85f9094e233449085fb1e2210ac33887e10e821ddc3e280b1112a276c46382411afe298c40287fd020203bc3b087a9053a39d44b448cd866a175c13b842f09e204bc6a283828fdb002448e81fb07723a8447883cd12063c5c46e88af07a60f544268919029a1fb449084f70bf22334297853f0932186c5ba87fd10061ea43f1812d1e123c42466c91d115e13dc2538af315ed1fb613b87ec905b190477d47ed8bea1aa425387ed0a5e12645458eb7118e20141208e308fdb129c27b864114022bdc33289ba83f707ec77743138b2623320fdc009123a213c4578ea111e21424189819503f62374416868f135217c448185870afa09dc32087ed17b20e1c415812f0e4213c421585e2905b14fc0ca884f1352240c35086dd105a1f8c57bc4f7118926a657b80111da507ee004891d062614fc4578ea111e2245448c80ff135216042c9892109ee129c5c181fb0bf63c4421586710f061ddc3e2881114c6033c12289689707248448e88af09ee129c2cf8af38fc217ec788842b0ce126a60048ea113510c4e0048895062623740888375165e36544e4c34b04d21f52189cea10a12002418989a9923a13dc45788f1119a129c49085fb0b6a3c4421586710f0620ac40889cd0dbd0c4e2be8b8d123a13dc2be88af11e2164c25389210bf63c4421586710f0620ac18946718bf21c7c39184431d6e387a189c5b50bf623c4408831304da240c5c185e880133a8400488ab0ce2317445c47a18f9e26a45ec46718a123914004888b1d421424338857d171a1e8445481111dfa0dd23d0c57d171a22ac1e189c918a622ac1e18d3115e604bc13684f109da19e43d08c2b905e29de3ce8a9493930f0c45e842f0c8217cc278812f10261e044148a768cab36bc32a86da8f4322ac2fd83130bd22e0c071467180123a8445588b90f4207c4102867092e71b7c36e869f1b5d19c61e18839116222d461a86df0dba191433386710ca91e8600488b91d4213dc45583c30f41033e07789c8801314240048973019d302e1f8879512fa361a4b9c97318ba30ac6054c5d83fa0f0c625c53f1af20fd2615c3c30b2525ce1e189730f9e1e4c71e8c0b9b2e252a4b9c53f078607f41fa879b0fc613dc2cc40cf8012142475088fb019e15f42bf8581171a391429f884703fa06544b988d915ee038c47786a111e621141f987930f3627143f186db006a18fc3e88d6c95ef1aa41a48ed306da08cc117867f075e0ed425f8ab383b60642541c4f71afe302c57c49dd8c82129c69b49738a7e23cc42281fd01fe31746be8a4307ee0ce419d82450f2a1bd439f873b030e0682067cea10a12033c480869509ee2bda067c0cf11b225cc1dc88ef0d520d241b783af06da041408a89c1845e1f5a4b9c9731b2e23fa4b9c1fd0f23190462583f4819f14fc47b88f3108a07f407f815b0fce20bc2cd84ad1afa290c19c833b191629f2004c509019e00243c883c30b26365c4514753822a1d4a2c9c7ed0b2619a455947918012227c0678897113620d43c8490b8bf616d43198a8b0b9e173423f8ed48013002477745938c8217d401b87ed1382255a261c357098504de1e18c33105e2d92004c0cf0786142409b800901c61a84771882f0dba1b6c2be859313ba239a2c9cd9507de25cc5b74009826e033c7508cbb1d32239c1e18f0d129616d42fd800913b62344120855587de3ac43cc4137819e142409b855501c615f42c989710f262aba2c9c0e314f604bc27885919b2e10ba2aac90b026e033c2848e990afa0f0c2aa878312e21e4c1fa85910b261fb44b7c8eb0bf625ba3f6c78110521e0c39082770bea30ac01b45558d520f0c5b787ed11d616d42fd867f0e0a12fc5f88c410aa91fb61e185d715662a0c33487ed105239ea485c137019e0f0c4858b3181c61a84619882f0db6277635083c3066a1d9c5578b45091218fc3c9823d048a25c43c483bb1e2629ec1cf839d01a6000a485cf0d07860cd43b385091d4232ec2be890b0bf63c44189878312e21e4c1fa85930b2225ba4edc8510766104a4b7c5f900d90c4e2fd85b50d5220445b7826d0bd20c4c54284130b9a00fc5f4490b91aa21441d987bc826f033c09b80e307862cc209bc0cf026e3a6447188df10821e4627b8790920b0f0c32086df105e20ac3c3872115051e461e185f90f42129c4b781f1040a276c320863f132a1c6c2538b5f118a1f6c3ef89c50f521b74221841b0ca9067e1ab818b1c5a004a09bc14d197613dc354819f10a22a2c29783b30f2204da466c8cd172d04de1e18f0f026d0ece3548a8b0aba15c40428267157e002a09bc3c30bf21e8425388c512de07c410289db0fb61f7431f83b312e2258c3938d311a1603bc09b48cd8c821e0441486de833f0f0c64488cd107a232478685f90f4225bc25388d503e20814322863f0bf61c6c0368b5f0fc22312067cea111f6224428489dd1d42033c722414b8d2a14f435b88210f3a330c3bd86ff0296)) (q (ReplayFast.packedGroup 6 0xee41e188fd069e0ec40c688d3075e03ec430892d127a139c3ca83f703fe2b6c28e87791312132c35483af0c22185424c867f0a5e398a28ec9371cb22a92273c0fb176614bc365862b0c62386a206c009003a221420688a1187628441f888fd0f261e544e28959126e2a943348239006e253c03188bb04821e2c469440d89f6065435880fb07de1e4c3ca89c512b2258c49b866f14fa390455643b38766117a03fc4e70f65007603f801d065f1e5461c401d865e0f0c03f820309f203ec004895912c624dc2068c390f2e1e6c39a87e3162e2bac00e816489cf18fc30544cb9a660e3a233c6a9186221441a78bad076206345ac432f80fe0024170c20309f203ec1f88c850f261e543cb86690cde0cd419c833b138a25644b187350dba2b5c552840d162e2bac2c080290a850b5629d84a50b3d07566d781d512e50b462ff8289065d0b1e32086df03ab163426440838b0236ba03fc00900fe0f0c43a83c101c60d3c35483b9076205e40418bad03aa1aa4618818d1d69020e1e080e30d520f0c43a834f07720ec40bc808303ab21b466f81fd033f14fc0d0873f0f2a0fda041c87107720f0c43a83c101c60d3c35483af0d62020c43783e105060e4416b86150cfe139c6e640838d520f0c43a834f07720ec40c68d3507c606540bc83af057620c443d887f06b6067c00c810102521f94622800f05aa0b440f3809d1d6a020c054419f8482067c69087930f2a14743b6895905c211041b0861f191d067e12083c5078e2b6c41b89930eee1dbc16f844100f501fe03f8009033e075443b420599be198a0eac1d5168907c62b8855d1d69075611c8a470c662fa4443419f801220c443d887f033e21b466f81fd0a7e1f3c3c98795138a1cfc4ac8963034a0da41b180210cd219bc19c833b14fa1b6c26886fb0afe18fc23887b6833f00240cf807f801221c4466807f10ee3b0c43786a107de291c3c98887138a1b6c4ed863b12d621d203fc00900fe21b466f853f0f9e1e5427b8bb280ff13dc43883ef0f2a2564418887b10fe01fc5d9836306d20ce419d8aad048e1bec763407f90e21ac407381f1047209044378601050601fc2b8855d14d23ad20dbc5b70b9d01fe35486cb01aa18c475a818d031e340c0db87e5007201fc00285d10cf607520f8c101106221ec43f82c703e20814188c3ef0f2a25641b0883706222ab2163c6a9073220c443d83f11de21e4c3ca879b0afe27143b6895912c61f8c1b086690cde0ce441b86db0eca119c365861b0c7e191416382e088cf21ec43f852f0ae215742cf84cb1d6a119c30187b2986b16040964c318ae218dc365419f8d52214454583b30ae215740cf87e49353256472547d9867626a22a8c6df0cce1a742a847298df61f62392c83706c104e65af872902710076337833906762b5c00e86ef0e4a10ec618859c881b1034204892915ae21ea58bc04510ba2c5c4184c0b8e72061a5f2c115170709a41ba4b758cf60dc2004cdcf00112dbe2db8e7e96d316dc3158b6896db17f42e845db8ef6176a5adc6ed13e52cc60eb858895ef14346e64af383061cf45af4a778a7a1c5c53b882095671804319825b076634e42ea4a698b6e18ac2e749db8d420cd41e189710f122714698839f05e61b740698517188d26ee2c08ecc935303bc5ad4905943e28543fa8e811d1523360fe8c4a8daf125424986de86430c84723467191222cbc72f4593826e30cc410882f15121c5c36d860508e6144c3d9854f06b32f9407e431387860c4a004c009123e22ec75088fd078614246cb894f0627164c482400980123bba0b7c98b12cd036e61b842f17c613bc0f08d548013002406d8ea111e2142425c816f079a240c1898107022e0d643ea4313897230dc2ac856b18421b5c25c8a91119a1f520b7c0db115e3a8428480090b36237425c88f102de039c08381170faa19c448186a108ee1dc41b482390482231c31983128ce312e41acc5b90ce105be06d88af1d421424004859b11ba12e44788c370ab215ac61086a502de2a4442a862b119a0d64118831397d20c4c49048cd827a39b45c6447792e22714743881282df30dc2ac856b18423a842cd88dd097223c40b787710dae0cd44c98477118d1b5e2df867088ef137c18989211b5a0d5c23b87d482df12e426f8ea111e225c436b8813124204bc6d6828f09da0d5c2c487d503ae00cc0b747ed902a1ada211c6250d75036e28480db1c890b3e662867d0cea12ec25e8415075e108c167800a8b7b175c21740db9d42036c45580090a1229a42cd888b0b7a22a23c8c3af15660ed206dc0090a12036c2cdc4b91bfe046426f837513a20dbc01f834b0821036e004850914d212e475080db11b2223c1e181fd0e221e4c3cd8971138a1b5c3f188eb094e166c61b8da5020e1f2c14780e30e831a847438a7a8b3712e429785590ad6166c5f8857d16de364a388c7cf111d1b5e4b88e3d16da3a52106c3c31d11036e75085090012036c19a83c30ece3c342de820d166116f61e184b903fa0fc43c9879512e225646988967025e039c2768c3709be147c2c4809903ae05bc019806a841b29a425c888d11460a3c1068107022e1eea106c4b9051e30dc26f820d08b60d5c3dd8477807200fc55f428f8b7a19c206dc28f11de1aa425c8a9108ee39bc61b810701b638343eb44778d5216dc42a86711c91) (q (ReplayFast.packedGroup 6 0x240c19b86a10c020b44490842f18ea15f42c78b4f02be3824029812f0faa2a7c1c6839085a316d47128824803b002400d8879123a247c0a5853f112a14bc01186b1003a38ec0f38772803b035448f83b9001221e442686a9093218c4610818d07620d3c00e414b8036247c0118009123a21e427c80fb13521f744138aa50ee21de43c48989029622bc1ae83b9032a0b0c1028902858713e473484d3099a213448a8919006a0f44253841d0b3e08043898d0b0e6e1bbc16183a28297002443c80fb123e13e44d487590295081630086b10d5234d414187d516d2098418882048297208c43c40238012006c48f802310f2247427c80fb029614bc29f853b0a6222541f182d1120631ec3b88779138a2b1c16f42d1915e052c29f88950a5e08e435886a90506081616886ca829713e407d884d122a24645d9872d0fba209c16987c90ef624dc4b38669067229f447886db0b02081432288af048a052a206c1330df50f8e11c86b1053209044638a8b0c66035453586a9184238ec5868acd061a030c19842d18d5218043158a8b0c6230840c6818f0faa0b4433d8b350ba10b463158631184206343548a8b076a0b4418b83b086bb22540fb8af8862315c42ae8c208047006c011891c85c31aa43644023804622bc48f800910f203ec55287790fc61dc44e2898905a614fc44a853b0a5e13e46388ac705be240c24c831106ba23c46b1813505c10d763588283069e0f841684311923e002443c80fb154a1de43f18771138a26245e982d28047247c004887901f62a943bc87e30ee227144c482d30a7e14ec29784f918e21ddc3b78ac7109a245448c80730106199c350869d12062d7c24c870f0c36008c31982e5118d0b86354884d122a03543188c21031a12fc296857d12e6080409642df909a245435086dd0106163c56742d389f231c442689151232133433386dd0db61604322863f0fa2167c1008d0a85a31aa406a863112b63082102c6db006e18ec4b5892081071b6c04186dc803b01bc478401b8036007400488831292253434a893912522174376820505a2091461c89e50f2a18744ac897d1b8a36f472142058d2a24e4494885d04090b466a788b8840b30e44f287950c3a25644be8dc11b8901fe4508c3b0043152c4c1401b803a00841e383c5003601fc37689511a9e2184496893d1176054c11e824503422a24410879d0ef632d46df41a181f6188c30e819d0f2a32d46df89ed12be14d440d8716833b256453c83630a6a323a0a9c69501f62a94521895f03fe206c38b8cb11b62362a00dc01d00420f1c1e2807f01f61bb46a584f9126a21a44a2801b1a9e22fa00dc2031872290c00d87950f2e08f44ac8735029701cc6df407f8dda002443f887b10622214444853d0e2e20843ce8d4f10de348468082450295008600e800900420b84004802112a20fbc25787950c8225644be894f134a2a92010c885111214f45588716803b00744a480090042227c03f820501c501fe44f89491106080c354807f07720f0c47d834f076205e40a982db01e626dc3ca873f034214bc24d41538d520d3c1d88179075e03cc10188d1187231143ca88b90e7e06841f08ad30a5e035416b407f913e03cc10187cf0f2a25641b4819d02a61ffc03f894a833b227c3e7879512b203cc10188d1188a054e45c815312ce23ea0a9c89f0f9e1e544ac806306c6224c4a54021803a00840a983b907860f0447d846701c5054e010801d0012220c0a980e31292080c62d8793138a2dfc4a587ff1689054e0a98ab30041054e004801d110625244d587970eb600843548c31117206741a78a7307c6282c04081531045067647d83351106080c45c89771216252a0a9c6a905b608e455f8df3093501fe2fa89dc804300744a480091106080c35888d118721e6c3f1802107720f0c1e083c7078a23ec071834f0d520f8c1d883af031a01fc45c828307c20b5c30884990a5e2c6203fc2bb129230e43ca876d032a080c49c885d04823114459844105be03dc30d807b093202ac2b88a0b05a60f22010c009003a220c468894918721e5c3ad8793138a0654101802101c61a8452386db0c76054c47d807f053202520a9c94b12d63b0c45c40218012007444188d1129230e43ca89590f2625c401088fb1a62259c0a9888318721e4c4b88d310406006c099879b0fc61e544ac892910ba2ce411f86f30f9a1aa40ca86b1025a2be42be857f0a5e154c06a846507920634710407f9106315445c40218d520e64004801d110625241a783e3004222e41f08a0b015613f461c8793138a080c00d807f158a32141448669006e252a03fcc390f2a25643c989c5040624e4494885d01d201fc1ae8a7d0b020c4203fc9c511a224e4494885d06c208e411f82d10de61bd44a58641006e199434f84b70c4e1294264402191a2252461c879512b21db449c892910ba09042ca863f0c8a1d9c6448dc1067215fc616401d80120074442840d07720f0c1e088fd01c60d3c35483b1075e05e415d84cb08ce228461d84fb01f62184496893d00421cb4649815e804303ec39f89591766067449b8aa50a5e14dc2a480210cd219b419c833b0d961bcc30d807e89970ee41e188fd0782038c354834f076205e41e283c701f6234c26588a1187639e452783f7047e091c19d8795124e1cfc038819c899713ec1e080e30d52) (ReplayFast.packedGroup 6 0xee41e183c101c6308c0bc80ad027303d40cf40b594e2036404940ad86921aa41d78c231ce203640498ced045e0db203dc20309f201ec07a853f011f1f3c273808c80f7080c27c80ad01c61a841f887930f2a1e5c3cd8789138a258c39a87e30dae0bcc5f7807b06ee0d1c5388bc701ce057c097819307260e7c1d0822d0cde0d1416084070272133203dc20309f20fc43cd87e317de1e5c39a86a10f26271436d82f30dae1e544b1803505aa18fc03d851d011e02546fb88aa80f713e410183f10f361f8c16a87970e6a2f743ca876d0f2603e40c184b70b3e01ec32982e4815b39c407380ad040613e41fa87970e6a059402e820309f2039c3cb873502be04d43cd87e305aa2fbc3c989c50f2a258c22086a9011a14bc365861b15ea0752056ce7101ce0d2435482db040613e41fa87950f2e1db439a816502be04bc11584b7095a023c056852f0d96186c26482e30c820aec1da80d9016a287c6688ced0512082205ac0b5115508ae10184f901ce1e5c39a815f025e1e4c4e283490d52023429786cb0c3608ac50f8df7058e0e4c1448cd084571aa429786cb025e02d462788aa816b0d243548bc707263be401d822d082e18ac318818f002502363cd87e304060f8a03ec283001201f41dc83c30782038c354834918460ebc04681951ce2036404981251186098c1b6408d86921aa41d78c23011a036404988c3177633b2049cbc71df200ec1178416811b0d2453882ed06e501f600e8283016a1294046807c811f080c1f68072811b1a840478093011a080c27c83f50f261e5c4e287350db618fc56781838f1214c429d853f01ce03e407584c714e2305c5af87b30de61cf41a18183045501f629780e30d520d243658a850a5e1aa4365861b040613e425683f509921e4c3cb87990f36190439a875b0e461f8c32e859d0be21b3c567852f0d521b2c1a4853b0a7e13e407380f901d629c412e8373099601f445e888b114e2dec428826305ea381c20b407d811a016c1838e51053601f41bc826f0e1a0eec37944a5803a0a0c05a85310a7614b425286a109f226ac3c987950f2e27144b187350dae0bcc36d80350a3b18fc62c4407912e042408d8406894b038c1a4853f0a3a313c252451d840613e41fa87970e6a2f743c989c512e21472252c537143e349c252836c8a6f222c45388510212046c3dc452d803a0a0c05a85310a76080c27c80e714e20fd43c9879712e2271439a8bdd0a3a1a8460b80828a3b29c4298853b0a7e14bc10180e30d520d2436583730c36132c2968381026a14740ea452d8cd2020c28ece971191132e461889114920bd41318e070fad02d626580b489cf1e5c3cd87350fc63c6c0b244cb89f2080c25bc4ad15fe0fd2204c409083636ba252c03b19dd02d610180b501c626ac27c87930f2a1e5c3cd89c512c61cd43f18bdd0949097650f837506de097412b834d0f61129635089ff0afe0b546538082893716044dd89ff0fba11a64b18b3a87c713e42cf8bef0f261e543cb89c512c61cd41f14441808a010c023877c816b0d2410184f907ea1e4c3ca87970f3627144b187350fc6167c22080b5131e0592220c4f90b3e2fbc1a4898f07c713e45ee84d3167611a4204808285db230c1768890871b1b2435489328507006c1c688a907c60ee41e183c111b2038c1a786a9075e0e441f08ad30762076406f8a810506064455084611bfa12621f1c01b11d20074220888f092e0f8c3f344978a7e119a220c01b11d2007410189e3003623a400e838d040613e409683b391d215f40ca88a90406180414180e3012a291c46c82d111d50a0e30086b105060ecc2204467840613e457c44418d523104365857117e216dc5b487cb06ae34aa1f1c79d0e210ece2ae885e87472d4421c438d803a0a6400d88e9040600241d1888f0a7e0e321d1c01d003623a41d1852f189e0ee41e183c111b2038c3548499069e0ec40c68c408747002400d88e9003a080c14c838d9cfa31a46ba42c381ae35443e3401d8012221400d887305be0b0c29f886d06ba0074437435d86ba32f200ec009003621cc44282df058614fc436801d14a631fa00ec009003621cc442801d05bf0ee41e18875068e26fc1c7836f06da035c116803b0fc90b0e004888509ee0b0a169c313110d0b0e00d8009110a21cc16982df10de0b0c1aeca1f18fd0b7e1698009003621cc16f8bc710ea0c4c44385fb0b6a174401e8d3885bf0024442825518fe0b0e161886c85a7006c004887305a6281c43742d380360024442801d10e50b0e0fe8eca803b00745e3837310ea19ec18988870bf6155200ec26904aa27e43f2401b8012006c43c891f123a13e400e8dbb1245052e27c80fb18e239a424b40238c4636ba00ec01d0046002400d891f123a21e427c80fb02960b7c1ae88af10f224740ca8903079a23c41dc84f901f631ec3b887790f12271456389890fc60b4c161435d92060cdc48e887909f203ec1ae889503ee01845a7435d84720904463863317d224842fa8879123a13e407d83e30a5e0c445b7841909a61f1438f8b328297247c43c891d09f203ec0a582df912a08160fb8ede82971aa41dc8d3502960814457414b909e09041f188c7062221441d9401d80460ee4004801b123e247443c84f901f6052c29f8895154a1dc43bc89c5158e0074457820512060f3447882d395a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc180830d153502761f58009003a2214041807f032a1a5446984c5003623a404a8239178e23f44968861127a214406f80e2812b0fac262801d010600044a88695013a00741f584c50002254404a80e300122214041807f032a1a5400d88e9125a218449e8139074a29c447e80df867a037c069c81501a625c41378e728273007446983eb098a00044a8809501c60024442808300fe065434a801b11d224b4430893d044209445e388fd067a034c06fc7170d6a151c29a83ef0f2625c43c481c514f5034e19e8695102a20844b88789138a1e7453d8acb079629fc1cf8b650db632d406986090a2e0b1204ac3eb003a020c262800112a21a5404a809d87de1e544be8290812b0fac004801d110a020c262800112a201fc4698851003623a40ca83a51d2d020e1f584c50036007447483c1121e0d241e188fd077201ee5e389bf14e20e3c01d80d7045a005a00ec3eb0012131400d807b10e6080c04188ed003a08e404e80df115226ac3cd87e31aea14bc04a861b0d9619cc4e5409587d60024262801b00f621cc10184f901060074476809d01be26ac3cd87e3012a223c09c84ad0766167209cc3eb0012131400d807b10e6080c27c8083003a23b404e89ab0f261e6c3f18d7505aa2fbc4e288df108230d40ea409589f2080c42080f50a7e125c24d87dd08d2025206fc07b07d6131400d808311da0024439801d189e0276439809d0786236445483c111b60d3c1dc838f051223ac320839115a60f8435483c7078a21cc10188e311be210c42083b1075e076405480ab15b61c6c25385f30e9a037c16d82d70cb6180c4018b5f1aed037e4548ad3069e0e4435483b101be1f2c00c8248813b0f0c46c83c111b60d3c35483b909f2080c1d88179013a223c0c68c41093214bc0c1409d840604e204ac4f9040612dc4ff857f08ce1f6c3ee89c512c61b6c20484d280fb06bc2ae809d0c5e0b3417f407b87d600240f7807b01c60a0c14d807d003a08e45e386710406025214dc86f06ba23344364283850607bc627402f805e2292141c07b01c607bc00e823907d600241418875067a21ec41886a106da0dd41a6834b18fe1f9443680190f9e1e4c4b88789138a0dfc53d839f05e60e6a141c29f003901ee03d801c83df00741e0807b01c5060e6ba84a715061f84320896e807300e4214408387d6131400d80830012212c439408f8dda353a046c6730b6a3b6a041c695003a08e404189810782038c1a4837101ce28dc19740838a7a007411c83eb001220c443d8717102a271453b887519d2039c03d80e307822d9429e8717102a271434a83c10afe13dc40f87e30952206c38384d30836020a03dc239141d00761f584c5000200740048889003601ec0c188bf011a0d341a4834b01c61fbc03e8df9114902361f584c5000200740c188bf0012006c03d888909f2080c4a28935011e038c350807d0782229414188d713561e4c3cb879b12e21e244e287350fc60bcc5f7808d0a7607bc19e8a7b073a0e7c09982c115e507be36d863b0dba13e41018945126a21a4480896b12a6191c32486f700ba1c9c0f7408d87821a844d58793138a1b6c31d820309f21e6c3f18bef0dba0bcc3c4897100fa251449a88690b3e12a4250808d0c9203ac4a9896b12020cf473983090d45023e1f584c5000200740c188bf0012006c03d88891c7e2294047801d07d61314000801b00f60024444820307720f0c4808391071e04bc11788a501ea2d44575428386da0dbc597803b04a21fba0c1c3eb098a000400e80091112006c03d8183189d09f61b6836f165e00ec12886ae845f0d24626836c83070f04489834907720f0c480838f04da0e4409784f90406018471a417f868e36641b8826904aa1abc0a387c70982060c4df401d8a7a1a541f584c50036000403d8009003a0ee41e083c301c60d244258875071e067c35b886d103e07f46bb401d87d6131400e801b000201ec004817f07720f0c43a8347137e0e3c0a38d2f033f29c45e3822d18fd05fe00480011112006c03d81fb10da055c53b887482af0d1c1b68a7104aa31fa03dc00902ae1bb46a788730782038c1e188d9069e0ee41c8812f115223b429e820309f21c5c410870900f5055e476869500122604439407b80c2058a017c11b0fdd007634a89808003002400e828300f600040cf8157005e082447e81f507e21e4c4e2878912e20a64115890f0d420cf473983cb14fe2dfc01a839f0dba0afc0bf827d0b061eac3aa422b86922c0a017c20911fa06544698d270e16095c12e890f06660d343508125005e0d7c3c98971138a0dfc01b826d129e17fc15a420984be2f1a0cfc3b907860f0447e80b581c60d1c3548c23016a0eba0abcc1f1175024e60e83f4800301ec14188a1012637ec000409387720f0c1e088fd01c60d1c53886a91a6a024c1d7400180f60a0c00e8009032613ec47e88bb11422184496893d0d62067c0f381ff03da055c104890f00021a841f7833d0a5e15742b887930f2a386c4b88789138a258c3018acb089e0e7c36e84d30e36145c20f87b6841322ec47e88a10626253c35485b51e022b042fd84bf0e0a386a0cfc08b07e9064e5388bc704aa0e920abc0f901d6055c0a7896906fa27d414d407d8a7e03d41e0807c8307039418d8e0a811f14fc07a807d840613e4047407b803a080c141807d00f6) (ReplayFast.packedGroup 6 0xbe4528109005d07fe5f48aab0bd1061e30d812a803b007447c8000826f04dc47b41838d2a0fbc3c987950f2e27144be875b0db62a2431d815d8c361944095c5fb0b6a32045f4407d869e21cc03e836c82070184151409583fe32d402d87970e6a1d6c631815c812711ec4e98bc080870124021804716ba0a8a00ec01d012622fc4a983131201024e00e8695012622ac45e83c3147d024e00e80950d2a024c47f8865128224c447583c3066a30cc1f784af09ca20843ca863f0c461adc4ac853516720d8c74787b281270c4c2fa8641108a23dc47988d9095e34541e283c702060c4c47b884511e63bd444886410bea1a5400088750a1e085409587930f2a1e644e2897d0e4631d404986b682573454311861d1dea00042c583f7025602dc059865b100a1fec75287610f660a941228e4301de060a04ac695012a23fc0c38887011a090c46a82b58c4a1392121c265046b0dd40d0ca5319a1061e34a8a9509ca1e54312897d11aa2674132874b1145025618985f50c8225544618a4701c601fe1a48bbc803b007404a8839116222d445f88bd0d2a01fc45484fb1342151c29a819d104e2dfc01b80e307720d3c1c8812f030d067627d89a10a8e03ec370841d0305061e2f986410d2a345430e81871b6a28fa0c3c1ff00ba2d4a04ac01d06ee025443289411262254c34a808d02a623ac07d84fb0bf2018415e89a1048a08f42a381830f2a1d6466183ef196a251a0c1c97d1b6206720a9cbc714e20954668402183ea008204ac01d0002162c2fa8641148e038c1a78153030623b407d84fb00c2303c0ca809511ae21445fc812f139e0584136872b0e5a0e3c4e289630772154401b41838b1630443478bf3114a08bc3e38ed114a600ba0a9c34f0c8217d434a808d12aa32b40a9818301f612bc1dc8cfe830717d432089551182214434a834f1a2a28fc30d83b9071e2eb476d82930d5a0b241878e5d17e1054e34a808d111e20d444d8897095e34541e283c70207054c122823d034102364db897f13390076000801d011a21bc45488bf117a143c320868f0be210bc4aa88a7148e038c081888b10a2050c5fc410381fe1a542a58a79104e31dc0d7408d803a0004046888912a6143c2fa8a4701c60d3c08180be8257330c1f783f7078e1d1a081c34f11da039c0818ec510a2025446b4103898a050c0958bf8811b0074000808d110e21944a0893111d6143c77a868f114617c410a8103171105ce5a482411c9e2082081c0e7021e040c3de8351012a235442883e901c50256520824107720da41c78aed0eed023600e80010bea190452380e3011a02542878172812b0d3c418887b10fe21cc77a84af10da34541dc861b0c4a0e3c4388851175a0a4c76d82c9061e1ab417e80871d69023652380e3003a0d3c32085f50d2a131451f8d150772186c1c88143069e0e4406b8129007a00ec04685d2803b007445f88bd00ff0ad42f98d84803b01fc674826904aa0d1c04a801d12a61fbc523813b17f2038a00ec01d046a1ef41dc813b137d007634a801d147d01fe1a3807f03062ad44374183868e0e3c1dc842f012a090c2fb81830c82061a03fc07f10de22fc45e81110582222a03fc26d01ce0d1c04a8111022a04145e38a5304ca1eec3f787bd00fe1ec2160c695133a20544e28037003b0ee400e407f8d2a0004287868f0be226742a588151042206c4e2879d0e861d84383847b07de0fdc151829d03f201fc0d182dd1b09025644488870bea190404a8d14857f36a46ab42b5868e18944b2429f870e236a14dc06702ed0a360818ece85071b945704257868e141c0a180bf1bba3c7a124c50f1b99090e11a800103df0d1c1f5850f0d1e3be45c581ef12a508d634a83470002143c6cb842f017e2ebc088857d11462d9452f899c83df2ad405f85e5051a075608a8105082906be2838bae833f095c3a541878cca061c36f882b0e4225d42ef41878002143c2be8bae83071904000850f006e209c41589630e421c8c32d80bf156a2bbc073826d0962178c2188437099d04e6205840f0bb9037e29a86b6813b3c045078e7101ba00ec20a4095977a189443840938cb615f42978c988107097c77e407f878e0f141e080430e261cdc03f84cd087a134203fc519096a061a03ec349137e29c41c780d70076067c092401d828626fa000c01d00fa22ec1f584c5003623a4004808300fe25440008239110a37ec5e38375141e0db461d88fd01c60d340928a4707e2253c3c985ff12e22c3c6d4407f8106007403e88bb07d6131400d88e9001222146fd807e80fb007404a807d0476090c1f584c5003623a411c8bc711fa020c14c809312a20c4c4a78be90bf616d431586311c36027407186a107de1e4c069c971138a39cc4e686da813b1a9c1a48f01150a14ac2f48c23076a0c6c11a409381060fac004801d110a24b4430893d07de13943c987950c3618843148971138a25f45f48b650e2e253c2898e95081a1eda03ec01d07d6131400d88e9012a08e41ba801d07d6131400d88e9012a08e450780e7003a02744a888d307d6131400d88e9012a08e40418009110a034c0ca83a500fa38ec0f3809281a7307c450409d803a234c1f584c5003623a404a8239178e23f40418009110a2184431893d0d2a01fc0ca8ceb013a0e9400b8b55010a038c06987170d6a14bc30d848d0372)) (q (ReplayFast.packedGroup 6 0x365c160412b82b200744418233110a09f42b585590ade3ad4436862b03fa0fdc3cb87990eb61c8c6bf85f90c761904095888684fb08cc442827d0c82291c43b834f0d5235fc402879d07de0fdc1dc81fd10da035456083448467056400e88830dca158411941f98bf20f1c0ad828b104214e454480230c3607e402f87ad17d10a2e68a861d0c46056c40288210cb614e42558db4830721cc35882df02b2007444183eb03060a2c72241838d620b7c1f5868d0dda21cc34a815907ca060c51f888687cb21cc0ac801d11060b7c34785f10d1a0ee41e088771b2e221c21789e110e20ebe4d385850b422eb471943458ed63ad216fc87302b20074280888284671b243668675185e120426d410584660414157c50d0b350a366d98952820b01f41198105051a241445c428d91f60fac3418009051a36cc4a5428d988623ea119c10500fa220c280823304af373443742338466095a145c50b046609f66cb888684673a442eb82c0820b0d1c03e8233020a2c4c1f588b91ba2252c3408249001108ce082807d1106101c43741058466041403e827d05160a0c779894b0a123baa145c07d020a08cc13e894d07c6254a13ec3471b320fac340800915c20a0c2f7894c846701f40828883111208cc12bc66b110d08ce0cb8885068e366428084b914ce21b40fe8ba710ee283c73889bd0d5208cc75f41978a162e2a082c1970d620fac7778197020a1ac403e83eb068e366457083f30bde252a0cbc10500fa220c44386b107d6065c37689e6832f142c6cb410580fa065c53883eb0d0200242eb83470232045408287f51772234412a85b900fe10bc0ef828b15ba0d141f24197868e01f44418197162221b20cbc6810d2a0fac2fa864113c221c4132807f19d221dc090810d07822f645d387e5105e209c41585b903be1e3c4be872104da177c33681970d6d055e02480470bc102360a1888880fb0a34046800107d60074340868311d623641688001003a095c03e408d800200740ac86810d062364475808d18de3232046c07d003a0564000808d0d52055c4478d9d0da623a2094c18b075204a401d892e82af055c000827d051b056400e427d803a1a0434188d900c623aa0abc00100fa055c3cb8735003a056421c88a882af26dc03e400182ae0004046807d003a19843418ead115617fc6fb8be70d1e07d447e84f504f9055e000808d00fa00743308681016a357c0ab8b2f01062f1a0abcc3b02ae018c45d888b09f609f62538c010a7e285a0abcc3b129e228c27c853f1d9502d61f583b9078202d2056c3b9078623bc61183490d52283c73883af007603644e0400182ae01f413e80010d0623f4627808d02ae09f4000868311fa0a341f583b9015a23ba146c07d09f2198407a8c01153a1f2436a8e8c84fb055c046801d1d5a17ec5f341d59d722faa0abc08d00fa007434081d507d63be41a38299141e39c407381570b6a294c04e41578d523b6c6af83b9129e080c27c8ac3025e2fe41168392811b0fac00e81590d020234475827d02ae22a213ec01d02b2023403e829904af1a0447586d311f223a20abc5ff1b0230fc376408d80fa007432f868302ae240404681ef9cc222420abc3eb02ae279c47c86ec83ab038c1e08c8300f9055e03e801d0d02197c630808d02a501f600e81590d0201f40ab81d511d5055e03e801d02ae3ab40eac5091b2d055e03e83f500fa0074341868102b2197c1f5815711da236447581430a1237740ea867d1dc239143468dd909d9075656e80bf07720a344478ab11339055e03e801d07d6055c1f98eac82af01f400e868107d6095c03e801d0d020fac1f9834707d607bc56e83b903a901f600e868310ea0564439807d1abe221416f82ae80fb01f400e815910e61a0c43a8889068e366474f865f01c60f0423382ed04fa21c203ec01d02b221cc341887511123a7c32f84c50732055c23383b900f90fd614181430a1221f4775842e855f23340ab886c84af0abc03182571ddd0abe45e82af1ddd0fce4f38db30dd907be1a38add156a142418d868d07ca1bb4217834483ab0fac77c83491d3207bc45181430a12377434780bf03aa0fd20f7c34908d20fac1f9850903de39121f9c3eb1df2197c4ce88210f3a0fcc0f381430a1237740b88dcb0d1e041420a83f488d30d2414c8143156a2fe4116836c88cf21b44ce88210f3a0fcc0fe88f911090b7e16f887280fb038c03e8874889f06fc0e18669070111064e289710c8a09cc691440f8d3a103a21ec159095d10de36b8654883f18fc733420d82b208320efc35103bd0b462fe82d0881f1a0438e440d9bea1ed2205c3d309111026340882c880f14046e643f58a12179214bc261052d0fb60ac889880f70d1c03d43e98b6a3aa21f1c5091b1d0ece0ac8d62874316d45b6439b8bfa37921c3c21b17fd0de62dc8ad086bf0564409435d82b220421a2c507173d0a36088828c865f1aa466b4313868e32a2052cd35177602943eb40ef81de0c1e19d836285eb34741c042ed95622d22172c6e51a9d0b8e2e78beb0c6a18b400542bf8c02097c6ab82bf16ea2ae200ec01d0c0230fc00042438786090c4b342dd92a6139447f42d7988623aa169ca4711a90b1635482c4858f18c460342c59e06283a160c2d310e90af62b482e0803b00046af801c848711dc3b84137892604da0f6c1ed1945) (ReplayFast.packedGroup 6 0x1042010c5010041023e3568420811700842858dcd0116008428580a5011e038c6cb83370782056434a815b032a025445e893110ca0fbc5a287930f2a08f41228789138a25641cf8b65130e071c28b80e90de1025619b869516fe20bc41384b90bb5023e010850b011602546cb808f03f2060c47f408f8042142c052808b012a365c095858b078622ac42388ff011e041413f88c2812b142c6cb8094832712e433f86ab0582168427f4095885e0d3c28580950326056e0fc88bd128224c4432815b114507e634a8a3e812b04ac217834f0a16162c05280950327158c0c3c2c102af12e42c288551c6504ae2f985f9117902561dc8377020a22f44a0893110ca228c07989b7012a1e5456d895901f904161e28159098a1a5432081050f261e544bc89c512b225f409c847b18ea2a2438b8db10c46144c3d9854f0ea203cc1b1866d0672177c0ab80fd04f5041608289b71115041632081590d2a26dc65a80430126345444b86230c3a04ac6da8821105e1c5c2898c74811700842858dcd0042029404580e3020a0f0434a81871156291c45e85fb0b6a034c39941878782064c0c340d38d06034a0c9c3ef02bb1e5c3cc875b0e4616d42fd80610bf2057441141878a1610bc52388ff152a1e4c4b88d7b14f5041604580e30782008428580a5029a04144548061148e17e41f788eb0f2e1e642fd85b50eb61c8c73e815d854608e413681fe820b365c071810518ca0b4a082c3c105b6061a045c021014a022c2858105115223646cb82d6820b142c0c985fb0b6a07e408288a7056a22aa082c50b0bf616d40fc810511861a0c0ae41f98692099474b85d109aa13640f6c2c10cfd04162eb862505da0f0c47b884500c217e40f6889103ea26dc4b687970f3208ec3ad872305461974255810483db34a45a384bd1d79064e34a8ead032622f44558641078630ac36d419386921a54047819311aa23fc03085f904ca3a5c54a8121021a1e5c3de875b059616e45364193988628fc46183b91d2e048408687d717760de435586ad1835023e3128bb905b9022e010808b1152142c34a8d5b1b2e10bc4758a3f17720ee41d788c08117142c1a7868f1b2e01fc2f8808b011e09b41c783b9030f1a5451f82ed11a905ce2be8be2811f029403082a30eb61e5c4db82ce811722f44f088a680430fac045802100f7056400d402181160fac047808b014a0fac01080e3078201f447389491172080c1f887970e6a377c073817f078d008603d802111ce252445c806109fa080c1a489ab1b561e5c09787351bbe039c0fd889f1e0e0dcc12a82690fe9008634a801d0d0600844c088fc80431a540108981032623a2062ca531e0901ee1dc83c300f6239c4a488b911f601844df820309fa04bc5a9407b8786007412483b9003a3b0403d88e88117029404580e307820e12045c08b1a32056400e88b902e60f0c06288fa82e7056400e8695087a0fbc2fc8a3f0c761e543cb894b12fa1d6c0c38a8882571e743bd8cb515b6370472180e9179903161e283b9069e056400e88b900c224a449c885d07d617e40f68173047223440fc889f175a21443b583c90c6a159c0438b0d17d22b341648e39066203140618397012e122c0dc80d7025507e62fc8159003a24a449c885d03f2378c145408b81160e121e3c8fb0d06310c0ae894a870b01f434a8a3f11f2252a045c3b90786022c03e88fa81173464045807d1171022e1e381f5011608e403e88e700c226fc67489b7025e039c1c243c780fa239c47c82cf995a2ee40a9408b811626da13ec27d09b909fe1dc83c104fe038a0f6c96d054a07b43ac89591b8109fe167827e8723042c08e801686b327144b8874084ff214413f43459b4a37a2146ca0d15f626aa13fc56313d609f626d8da502161042124cec111f9090e1ba836d0696332a119c82f0f0e0d72106c427022e138a0adc69502b2056c410882f15121adc29c86db08e618141ac87b2807f00fc208412b884a114a082c3c504fd029609585091b9a0834082812b014a090c1f5823302b200240cb82330a1205641f58009051a05641f58009030636cc47f4243846605641f580091b66095a052c10502560834119815907d6002405281378dca25ea052c12b041a029445f827d18862402052c105025608341198509014a09f412440a5820a04ac10682330a1209f40ac81370d2a0fac0048641188617d451f804312aa23cc12183b911de230c160828b1122085405242df89b6170c33f42c18cea1aac356842109b509f62eb825684670fac119800904fa36cc475415d8d2a0f0c54a87930f2e27143ad86db0c760574272427d9152175c62188d904af10bc3e94249830622aa121c84511e6056409b86950a5e158c35b8ee9112108ce340868311d60f8c46c420d87d604ac284820d02b2002400e823311f6090c4a686e51406252c12486010d21092662188b88487056400e83eb0012090c6e688b884871a541e18159003a24a449c885d0b16164a119c159003a24a449c885d07d60024141894d0d2a09246d9868f1172252c2f88a470c8228fc486895505160ee41a788d1113e0e441c78bad042a214409d8e3905261dac3fa830f16e60f22106c10503fb01f4473412b820a0b7c095825683071a5425c8183041a14bc3f641838d2a056425c8c3701ce090a095c87302b20b7c0c188890256))) (q (q (ReplayFast.packedGroup 6 0x1aac707433997ea2fda183cb07194107fe33c84bd03fe105200fc9230c4a1a5435a88210ec21dec1208a2305b6213448a836106d22ce419c833b003e1bbc3a785f915d210f43208c6a815b07dc05640e981d20c1a244c5b515b1120e0ac8585001104f6260813d09dd11de2a28422844b1014200821b145d05f6350839f14fe05ec0be8c0c8447372c6ed40cd860a009453f839f0db6182411280cd0005032e1828025079a29ec7398a7f0db6032c11185aa82cf059c06b8d2488d3118c00a800b0026104420a84da858700946df41af8a122ad433e8aee82af017c1514105820a1584372893f0585041634785fb08d2055c0d7810488d310bc0ad4359879a0d62218c6a11971055e0d7843106ee055a218c501097223c450185b50bf6056c21886ed0cfe33746d284270d861732233c6350c5a308221ec8c70877090414e4431835e10c4501842f0873056c6eb44318dda1afc49f43f78dda27cc03d416380ba08040b143f581f23012081c5f702050fce282850100f50f960ac8008859f2a4c4b342b592ce257c1f2428387c622520d7c0bf059d023e355808e817f02fc491869501622474286884f1aca37346cb88c7115e248431285f50c822ba205fc0b1123a046414180be816302c449183f5035e3aac00441af81620a0c49140b18162143c6d9868f12421a542f88641035e152c44a82b5118e0fc63128ae8856b09943a541af816236cc21789210c82143c6e688af0d1e17c434a86810e2e205440d8979138a1c1c36c857d07e2213c0d78b8d09d6384c47884b1056a0dc413b80e70bc610c426843f1816236cc49086410e2e2074391850f0d1e17c432d40b1923e14f427b85091b2e1a3c21785f1094e0fc405882650e96240c44a869b147a207c3f185970afa13ac70984b11d460dc21f8cb21118d02fe0048eab0a120d1c05f40b186920dbc1b68a1501610f8e1f1870707cb206c6c343e381ea13e42a584d3078e07dc3ee854b0e5a03d427c859f087605921e3c96312fa2f421e2cccb113d0f0e355867e8783090419a827717220d8211bc33d0f1e1e1c1bf839d04da08da1d7c76b1195071e1e8839f038e1b721d1c5591d750e860a882c91cc90e163008ba286e7315446343438dca01ea198c15905d90c161e7839d060a1b6a161c6c90d8e39dc2ac862b184108c636686c90d4e18ba06ac40706860cc411c80e705ca353446e803b06d21dec16180d515161b2c13586310b8e08c44d78c20858715bc161889486870b9446e803b0472248c1a187d504a6231c312869501ce2ec435a434392460b9446e80e7047203741b4895f10361a541a143318662248c349867505ca2374073823917620d0e01d86b70d6a0dcc31288950686231a1b9c52f0a8a247c285868f0b96136a1a1c10b04a61f52198c6730d4a1a9c2108c210ad618c449f85cd06131a1c36642ed85060022172c03b021a09543ea42dd9ac2201216bc5011b3d0b4e4bc89710c8217d413b899885a30cd45b842c385a20b0c43c42d182320b3e004815911b90b0e29787e7123e07dc58c42bd80361b9c46342b584d2095420a428f83960d7a146c4df1d6613720dbc62d036d0a2e1a98bbe84ff28ec4c5898684f7093c15942498a02252211fc56d0ab6386a11dc7b30d323712052c625187227943ca86690d3225644be836301ee2e6c35a86bb0cd215043d9836301d20292117c55d17e108a608d8cee8407107437c41ff960e174a0fec42f09e507ee2a385d881bf1a6406f41f988f61a544a241f58686146a0c9c6a70025061e18486da83071aac716417f83ce2b9201cc4830071057611485ce816b21443de40a58de620dc11f8360812b1e3c1ce402180220b0a00dc095080e008405a809500360084172825f141e038c03e8949014a252c1d08bed007a0dd2052c0a50f42227a052cdf9165e287c3fa4095804202940a6809500fa22e428081970306055a04ac021014a05340bf8501032e055c04a815b01c610bc0ae8aae82af14040ab41838b22056a0bfc0a50042357c00d807d129217e4253828d040634dc21586411276252a056c0f31629006e01080a5029a0f04071801b0c0202b405a8be7097202546eb842f0b6a0a3c54b89bd06ae104a00dc0a500420f04071814d015a006c28080951abe055e6cb8105885e375a04ac4b90a021aa41a789bd0b6a10bc04a856102ad006e00d815903f9006e00e83eb1172239c00d86e5057a3bfc44f88d103ea03cc62240b587d607f40ac8d5f003502b605a80ac81171aac42a402187d60084045817f020a061c1f58b5b05a22534630801c820b0fac0c386010d1e31bc082417f8042022c05283eb117e060c07181870d420f04030895109fa080c1f583f11b561e4c3cb812f138a1cd46ef80e702fe23b40ac801b0dba140425c8b6a830722fc1f58183030f314400e8b5b1299060e4a883eb020a17ec0c188e51299060e2da85fb069e080c00e815911da1a3c44e822f07462292082cc61003a253428080948117008403e894d080e008403e894d0a1622fc04589011886246a045c02100fa253428580a50116038c1a78105085e16d40c98a02820b12e42c281870abe32745d0885481170f0452383ef02ba254a010c08b004204120adc4b91bfe388a082c3eb1c89025625c8dff069e10bc06d89d917c6309406b851f0d5a367c6d2867f0b72) (ReplayFast.packedGroup 6 0x1440268b2916c107ae04f8051009601345198589101105de028804f0be217d42f68866828b17c4028804f0bee3504433412b8956196a05cc051009e013405c40b580c22f12052c12b014a10d409d40a5908e0294419804f00a206ba052c847009a013c05a8843014a003c00680050fea0e541dc83930cfa1a840ac805118f61dc44e28c9a8277003c006800500d504ae435884700a2013c09581af106504ae007800d000a03343fa80a5016a210c0ac884700a2013c0268c7b0ee227141c983950cfa0ee466684f2819b0144026850113b102d6423800506263662052c8470142027c04b804f001e0014026800d150e0d3c1cb83d700d7006c3ea40658f1227143bd8987019a0d82004c5391b6211444ac8008805b1a6c148400981fa1eca000c48b19e600b4297858b000223ac0ac8867014a221c09d817700ca23fc05a89530256129c59088d500d60022032c0a5110e162c00088eb02b200240528887000223ac19a8065005a14bc4a987750276000447588bd014a221c2c5899306c20d8c46a823901ce051428680db8972036a0a2c177014a221c016858b10ce15dc10e8145036207ac2918b1d17320c020bbc13b117a00b4297800111d60564498886512220cdc05a895314761a6c13f8815104225c43c489c50ef6264c1b080cb014a221c47f8257014a221c00088eb016a254c488813b117a00b42978a3b104209fc0738941126221944a58259124208742848b8882df1a84065416987fe2c7409f816d164a0e5209dc0a51b9e221a05ac0a5110e0004475806582b2162c03240a5891613f409d894b005a14bc05280b512a61c5c40f87e3005a14bc21781731189029609d894b014a00b4297800111d61b9c4a98a7904fe1c5c396891110421dec4b388ff07ae295c097815f03ee228c2b6832b06763b6a09dc0a5000205a447540b5800223ac07980fb02dd029605280b5114607dc00088eb01e600b429784f9176604ea05ac0b512a600b42ae857107be3864707416f929615bc451413b8fba2c6205ac00111d6352c052c9f3129500b6052802d110e02d44a98001027623aa0a2c85110ce125a09dcd4b0af502d600d80b5124100b601680a50af500b62c5800111d60564016895300cb05bc573402d80ca00b447f83290a7a07b4433842f0256129c59088d500d62444154881f0fc6165c2be845880d7389c52b83d7069e245c71c813b04262aa2032c02d11fe02940328328805b0004475853d065207b405282cf114621243bf82130a1205c40978177000223ac433835f07720ffc0dc8145018200b40354329800223ac2c583e485e735744b342cf81fe357478a42a98a7a28ea12cc3370f3a1dec1f780ef06c20efc15441ed814a13dc2bd41d984b20c820a2c1b307fe0764510406590ce050c1c38a35145a12740a2816d00ca1ef2052c01b1242029405a8952814b02944a581ed110e00046a588ea850310142018329145d07b657380a5129607b400088eb02b2162c0b7895301ce1a5429e84f7094e0f1c3ee85970afa10bc59584b10a1213aa0f6c001014a252c475888702d3006c49086e714310296052816909fa221a0b7c6e70011029600088eb014a244419b80e702d20d8c3b887790f1227145638745110e140400088eb066e0564350830505e6250c0398995141905a6052891100362484073800111d6044c4bd88a30dce254c2a2827e816b1b9c0b486c8814b0a0447f800111d602d446a81ed12a605bc443894112622194052892114ae035c16783990f790b3e1eb8ad31db614041604281800223ac05a88d503da254c31280e7059d07b61c6848a82df02d446a80e7000223ac08988a303da23fc0b789531b9e22f4120836912be1e5c140838d8d521b9c364416f82de11da0f6c117020e1ef408988a301ce162c00088eb071a07b445e438d800223ac120836912be1e5c40d847712a625ec37382819dae24820f6c1590502389c00440b5816a00041cc838d024614343de835510ce094c0a985b903d90e6601e82d6871b122c05a88a301ae0b6c1cc80e70936254c373838c893700044758d8710421dec4b38a5711fd02d608e810b016909ee140827a892f02040428087145e1ef419d8d34888305441d082c9034e0bf21dec4b90a061372154cd2107790006000848a852b189432e424d87a6110211ac6a113dd05a6366863107bd0006126823502d2252c07a8497129e07dc000823904be22f45728af110450006529837506da19ec1a687bd007a17443008a5302d2125c4a7894b046a09340008295055105a652989d11e3a05a224bc58b19e507561ba836d0cf607521efc6a70d4a383a0f9c1f3034905a60b48374849b221c50a824c8553053415f8b41117908d64518235165e3c72126cf1d14a6125a0ffc53f16350686202840307be28820b4c1210f79054e25d84d503fd0006245849b1296054c00081a1129d054e24d834706da0dbc01d868b0d1a05a40a98195024a035c1c982a9157506861a3836f03420d1c1b684a1142a09340a18aba8943065437389530936252c1a3836d06de00ec443812501ae295c672891089370d1c1b6836f0076274452987bc80031bac00089208933189468b424d9c5e09343de4169868e0db41b78a15007605a43de8a1f1575125e1ba81150f7912361cf89a30d69122e00d8920887b0e840da433b8d5a)) (q (ReplayFast.packedGroup 6 0x13434a84a511fa26cc0718a0f07e231b2252ca5304120a645388bc7094a00ec06b8016841322ec3008b03140e082414b83b081b7131412483870b7a036a1d8c34b069a005a026c04d0036247a026c9510dce2b9c4a886e70d1a2544373804d11d2140434584cf076213641b68bc70cee19f41a68e770aea147c0a285bd19fa07f226cc50112a21b9c34584d90762133c01d812501ae0374373814503fa147c598858903c6100a26cc04d11d22544373836f06ea19dc78144cf809a23a44a886e70d921b3433b89fd14b50ec602688e912a21b9c0ca84c907621b342e48a5a876325442b8855d1c361b9c70e409f822e027a118c1f502f907ae0338174832702841d840f187f21fc4256407986aa3562026c15912a2064c4a4804d003a304a026c1931292056400e819312a2247c4a480f10a5e01e407186a9065e3bfc73b862b11a6386c2ae852311422a8c26788fd01fe24b449e8f150ef21ddc56389890e06353c27d88bb07ea325c2fc804c80f32524573888501e207ac28886a70aba1b1c50988a10c3601e446941eb83d61b1c73b862b1c3507ae48f84fb01f60cdc078852f0ce61a943608d4f1c3622ec2b8847f00c222842e685d3169e08c4154823903ce234c0f583bf11f903c607886c880f32184496893d1a9e01e445d40f1923e1a9c3528e1b01e218c470a88d3114208c611884cf95ce2212118c4cf0289064e00d8de709b103c611880f115be1b2400b86370325136626282490d19133e0798d4f1176090474e80610bee315a265cb85071d13261ba836d06960e92263c8dd165223a225bcb191a8e283225ac05d16950d7628089b11d36276206dc5010972056c06d82af19f10c3e201830f03a6030c04b42b580220b2c4288790834303cc15a4187830e0d72000c001034105a60008168850300041404441800211020a9c00102a510f6000843c874300041d0403f800200fa112c001044909f6000827c868b00041a2409d8002027224ec001093912ce0008ebe895f000440c44ad80022882254c0010d5d118e0008cc088bf0004456445d8002321a229c0011891054600081508853000468f44178002350a20ac001168510460008416877f00043fb433980022c72196c00108210c8e000845c856f000422f4177800210520b8c001101d04ee0008322819b000422940b980022df2054c00114a902960008a4481430004517409f8002282204bc0010151014677081431b95013e0f682a90ba10136030833902c1012e09f850d02e101062c081c30b31003e34383be801b1404002c61709dd0006066860102ee027c028804d095a003c00680050fca04ec066804f00960adc19387b102ee005c0008641014a1a1405c80a1013e025c42988590082296c3f786950c4a129c2f98da1065a374c68887fb1006118c4d883d507a615fc4be87e30c06282c6588ce313d90cb60078005001a05dc00b80010c8202943428051009a129c2f98d11097e2cb2066c0cd000a003c00680b90142027c04b8a0b065a10a4254806a895b14245b044a9801e001400686e70fde1a540bb80170a7a029434184a709ee027c028804d000219045008b610afa1a1c2798de10c36275c6d0432d801e0014006832d15ce1f92196c0970142027c5058005001e00343dc80a5028a09dc2fb832d0f9603ec0528061001e0034002801b0faa05dc00b82a30eae1d7c4b88ac706ba2c245f0432d800a003c00687b900c205142fb80a504ee1a140bb80970142027c505801b0faa005c27c84a9065a0a8c3ab875f12e22b1c202840103ce0ee45728d6f06fd12a60078005001a05dc00b84a7017210a404b80a1013e282c028804d04ca2ef433d86770cfa241c2e98a1309e6186c3f7857d0a7a1a6c66341eb954e26a43ac400183d60002252c5d715751226244800083fb175c0fe40218bae0082069c0d30001036e2eb80da894317ac000449b9276000224bcf110001122e4dc800088fb38940004477971e000222cc5d71b710e6e1cd800087d30fa400040a7814e000222ac5d71c7110be646800087df1f0c00043e58bae39ea1efcbed0001018e0318000877f202c0004399949600021cbcd8100010e1e6cb800086bf3414000433b8bae12ca194cbe9000101b60368000859f175c23e42bf94060002143c28700010a261448000855317ec00042958bae193a149c5d705250a462f4800084b3179c00042578bae184a10ec5bb000107b62da8000828b279c00040b9817214140078005001a01ac57180b98172120424280a1013e025c0a282d7141507ae028804f1d5d05160078005001a005c25384c503d613f40a680b9014a0ddc028804f0c6218d4435883f0a7a268442182bf10763c440a282950002201413b8761020507ae419850908aa027c028804d0b1213c205cc00f000a003403580b91076003c002800d02ee005c22b80a1013e0144027804b009a19345b08d3d000217cc32084a703d61b9c343886b056e0c9c32d883f0ff618946c141eb8172353c41d417780362ca442740b9801e0014006806b08ae1154050864d02ee07ac5948867013e162405c41eb83da07ac41941ed814a028404f809700a201040078005009a003403081ed09ea140428287f5002e162425384f313662d0433c84b1150e0cbc435853d164610642e98239016a01bc3ad88430ffa0a5467b41ed813e) (ReplayFast.packedGroup 6 0x4a41808acd010a01e4044416982d2016c151875705a61024097857d03c905a603e820b166e0b4c3958ae482af0a04107815106720f6420040bd82ae22144a4807d123e013434d8023117604a416d892d10c20314474833716e2228410980c7017a17e44d9882100ca23f43bd87610772261c073816882bf26cc47e40bd925a24f44a4804d018a23a406f802311761a6c6588db110c2056419b87b3017a1dc43c489c5038e00d465b87770e46055c44280c70bf212ac5284157929201f4026869b004622ec49e892d10c213ec03085f9018a23a40ac833716e2342407d819d169e31ec2a385350e5a1d6441381c30ee2257c0b080350f12206c097820b12ba055c0e2815f04da0ee41ca88fc82bf17e463d877112e205641e587770e061de4563878901f60cdc411824500c213ec0b08c9f054604cc378837a817b2a340778e42811304a442880850102005c05083ae80d31274142816b1459008e03488a1009a008c487869b018a23a419b8b7112920224410877b130e03cc57b88848113013403488a10046243c094801b123e0c9c51d895d0a7211446d8861b04b6122405e83d1079e32dc05583850c02369c04481b705e502f619b869b17b220bc3bd878f130e06641cf4065866e056434d881500ca2082011c29b0036247c034817100460f5c1a780bd02be02a410f415f83a62cfa05ec01b123e01a4450821b017a2214079801b123e04a419383d708020d3c0f3842d025e0644410870902be13d46e6419182520134544861b1751008e0b88069114223f40c8888501e6259c4af881b033e02ac026896712be206c3b889c5125a218429c84511b62008c34a85a6833f006c48f812900d20c9c02680a1043e07441d68a891b4e0a5423b4191809a006c48f8129064e0894108849d04360fec16483ad0322257c40d8a890c36096c17c419182520b2400d891f066a01a445083271e2a259c1b0894901ce08e41908a310112001c0c88aa10a5613820b8c01b123e04a403488a1064e0134496886107fe0ee41eb80a10d2a23f405582d11292008c07380f3110a14340b840238d2a05644b383ed0ee2257c4e2881b0dba1b6c29c86b50396008a034c1290036247c193819500d2243c0cf803107fd067e094885102a20e840c581a703b2005a034c01b123e01a422e812904b606ac00d891f025201a40cf832705ee0214040840502a20c6c49241ab8036247c0948069064e0c5c0a8840480d30a6c0cf88850252006c48f8327066e06ac3c6895f126e261c546894901ce08e41258068835704a400d891f064e06ac0d9824b87f605e20d9c337009a067c44281b312ba20843bd8937151a252411c8069833e04a400d891f064e18041ff8c270572085c03441b38252006c48f832707fe04a400d891f064e186c729819f02a2085c12d82f9062a24920d5c04d033e2214094801b123e0c9c073898704fe257c40d895d0c3606cc12581ab1751092e094801b11ea247a0d9c4730c360cdc026869b0252065449e892d07720e741cf82bb0c0e145417e854f038a02041d980b911f9067e094801b123e0654193804d1472067c46788e9077200c4487869b066e05e40738edd130e092c3b8895f0f12206c1ce8bc912b905e619b804d0d360ee409482db125a21841c88081017223f4065852f036605e40ed848d073e025c30d878d062e257c71b82f881970cdc34d8159147609fc368881512e21e244e280ca87230cdc34d81b9036214bc0bc8bc314750bce56482fa825304a414dc0c511d1015602a82a300b61bfa0b8c21b053504a609488d30a120134312868f070e17c46c2412991a604a40268625110a1a3c30088bb0482208c3ac895912fa11e44c9412991a604a42f8804d0c4a3614154412991a604a444288fd02e207b402686250492140407d801b123e2a2424d882109d21dec52b890f16ce08e412083df11760a2455c417191a617cc4f0804c8253234c094804d0c4a0cd40b88a9306c105c6442804d0c4a0cd412088bb0c022a24410877b126e26c44a44129809a234c3128dcf11762a4c5bc40c78a120e1a018c8a10142085c1ed83d910a20204094817103622e541d48017125e121c01880c682e304a429788a110a2013434a80a101560f5c47e83b90d620e941c888e9129205c41d383ab05e6265c30d8b990d66148440a89c5006e0ec60f6867e85e70cd4073804d0d2a1a0c4968861047200ec1b280170ee21de44af80d701ba25c44e2898910360e045b286db0d66072c2be802309da13d42d64171925e238401d817082532284050808110a2085c0dc843d074a3b741c8812881b70e1c6e688bb01ce013406d8949022e041c00b82f311fa2ee446981530b7a2bba179c3870bea013406288e9076209dc4b380e30ee21ddc4af89710e06206c5cb843b0772234c5dd86931b360b0206dcdcd11760e1c2fa80e7009a031447481590b7a0f04450854b1dda23f419a827712ce2dc41798a7901b6199421987eb0bc10f062de88bb1dba0f0477688fc878317d406288e90762038c42883c111a50ec64d9838681b71c0402640c581b62214062836d06ea04541d840c581b6221450a80c484131a542fa86250c8230f206dc3f10552036c0ea80db1292129407a804d0a960fc41c384f5041208e46368625100e1d6441144a594a622842648b2f1e090fc610485f50c82)))) (q (q (q (ReplayFast.packedGroup 6 0x14c49c853d09ee205c6554065803a251402989390d1601e429e84f719561f744be80650cbe1ada032c68b003a251434a8053127200744a28493092a123c03c853d09ee2802029c05311c6074c03284fd055e21fa032c5010972014c47181d30922123c032811913be0ef426f85f10a5e10646d18caa80cb140443f80651b9a22d2032c50103ca01844e3801d128a1244247806508910796340800883a7074c03cc12900f1076628f852509b5074e06d868c803b01e400e81d1818a01ee076868c809b056c366401d80f622d4026801d0922006c48c86e715ce21fc50687a5138a07442498c74809b17dc0e8401d83a2199432f804d0fd6258c333869303a20074471801b0d42246448486e70d9239c44f9868d0a5e039c49c84f50999074600d891903971b9c0a241c7826e1b220b7c68302dd071634d848c83871a840e341c18382113a05ac5f7016906ee341824c83671a0410441ab89fa12d20b1c4fd02c5067e3418430833b1a0c11a419b8b16087a0ccc58b0af1065e2c585748323162c2b941898b1616220bcc58b0aed000e2ab800282e31694001416b8b46000a0b4c55f0005057e2b3800282b7159400141578ac6000a0a8c215000504ee2b48002826f1584001412b8a1e000a094c6eb000503b6282800281b7142c00140d38432000a068c6e5000503163748002817b12146a94065892612540694053803a0aa40ac80c510fe036c0298065128a034402980bd0005036e00e8144818b0074063403194b61a2c3728030817b13e402980030d6214f4049ccab0fb627140fc401d817a00746e788b4803b007434a85f702b2024a05ec0bd000621fc00e8493092a12442478159018a22d427e85f700c21124069c7a5138a380a062c0030c0203442498495091e056427c80c481a326c449c40c58a7a1a5450040bd964e014e3758078803b2514029801d10fe13f404acd5f0005007604a8945026e24e4594801c812b014c4a2800300ca13dc4f9893880f3006c48c4053928a014c49c8079116a01ee00d880d123101e6248848f02b217dc00e86e715ce21fc03084490f4a1ebc4bc877b009a19b449b401d82b2007448c4053928a014c0cb800280a725140ac858b00f21f6c4e2805300f21f6c4bc852f128a162c0328493092a123c0ac8a010cca35a40264079928a162c0328493091e165c297807b00f20cdc17080e280f7124c24785970a5e1dc44e289450b160564029c03108f60e3402940798926123c2cb8b0b0b1601942978493092a123c0ac8079113627a436686930c3617cc688407983360d8a032c6e70061014e3508908809b124424a85dc8063006c01883f680971404082403180f60fcc08240258fc62c62011c3cd046d005e1e680d280070a6c001803100130aa44d840038012221400d891f0006243c00b8023117617d402681590d2a190402585e30fe61fac3b0897d0d6e1ad42978024809700c4262842b049210e2004c01b123e00c4320804d0d2a000c4878017004622ec2fa8159001214bc38b881512f2271463a857d0bc610ac5f14017804622ec13682771c4e23f2004c0310a1a04a44cf82c1041a005c03c8253056a036c50d4003809a056401188bb0d360cdc00187710eee257c3c489c50e061c8c40d8db10d6e1ad431185f90012190401a8c75038e144c0958cb6804b00242de814d0062131412484b9186e056c67c4009804622ec30d803106520aa411c89df10462212001ca8d047200c4001898701ce04a415481b713be221407988a1047e30da001c02311760134546823d130e00940ac893d125a21842fa8003001203b43fd88270c8200d45ec83d10256249a001c8a1004622ec2fa898701ce0cdc0ac801b123e00c40948003060609d40a880bd0672012c3ab810305462214029850d087d012e026869b0f1227141824003809a261c01188bb0d360cdc546823d004a04a416d892d10c20254068804b07a200dc032882f1b621e3c0018a7e812b0254025c0231176057c026898701ce00c401188bb151a228400d891f025224f44968861018a2214109804b067202f2062c6410bea08f4012815901d20b0c2558d850cb6188c30e8ea512c10256026898701ce008c45d869b066e2a34450823d004a056400d891f02520b6c496886103760ce405e8a39110a03a432083d1081e1b6c0018095105d02f600d891f114205e41ff400992fa0022044cbcd1c8604043924031817a243c4a4812900fa247c0b581711142055c0188089018a11041ff40c585ce04ea044c0bd121e252403e891f02e222840b58089065205c44508129017a243c428894900fa247c0ab83fd02760ba419c818903623b7444280e7037600c406288e9009a1a5401188bb127a24b443085f508aa389c47e8335081609dc5c98245047a05a20b8c0c511d205644a4807d123e013434a80bd121e008c45d854b16e203fc168866d0cde05c438b416b818a23a40ac894900fa247c0268695017a243c01188bb0c3605ac450854b16e203fc16886b90cda19bc0b8ca7911fa208440d87eb1c4e1dec383826d06d2134411c8419009e17d4526416b929201f448f80bd121e04a40b582eb027505ae05e890f02d604a403c8085129201f448f819502ae00c423182c904ce0bda0b5c0bd121e252403e891f032a04a40ab803117561dac31a8e1a806304a41fc80308113) (ReplayFast.packedGroup 6 0xacc14a832882570aa40f6829081ff05645a6405b80b60a8a06cc67d069a0012014c0b9170e114a013c029004e0da2052c07914a602944418a1517ca1fd2052c1451a9e22e42fa80ff11f609dc5298459025624341a48a0f06de08e4134829d0fea1d5c06e80d701b225c44bc86410bc6255c21583b90802100c1d684f3061a0292095c0ff11f6353c45c814504ee040c3ab89711e41049e1e681b281ff2b9c07f868b178e29c42e282690982049207fca7114a6332a072c15b0d89030e53a89d317b102c6061819a815b1d4c50a87f4814709dc081409381da1a2203ec69b131901e600d891c80bf05040c440578a520622026c241007d010e0798130807f208c5e58a0c800f1ac40f2801b000e097c30080310411001e00d807d03ca1a9c35286750cee001c134825504ca00fc45782270dce0dbc0a285bd008500fe0f28007003601f411c80ad0ce600fc02680b10bf221e403084fb00ae0aa424d85cd085610642238d610f5d015e00d81e5000e01342fc86a901c608e4105833b11e101360f2800704aa0994134807d015a1a9c35286930cea19dc373836f028a1a3436685bd0086004c026819702560492026c641027606b45bb8d7e8087033402680d709e606240f180a303ae0ffa01fc1e5000e095413486a901c6006c03e80ad0d4e1a9435883c91bda1fd470a8a15028a01e44d988fa800f006c056800711ce07e448e40078036001c46e80ad042a01f436686a50d4e04dc00d831102b62254102833110f1001e03e86a70d4a1b9c56f803f000e089c70a815b11160814573886e800f01f456f80ad0ce6001c2e6847f02b9001e01f86a901c60cdc003807d15be1b9c0f2826704a608e405686a70d4a1a4c33a86770be20aa42de804300be2b9c3f281f1106221ec093886d00ae05ec43a405f8dce056c617812b0d19010e35480e3066e14bc07d83650ee21de43bb8971158e26243818f210085015e0a38e0901ca07740c4404380c213ec5728161054213341fa81bf04e216a201fc07d15be1b9c64a88a91c2a056c4478ae7168221ca003c01b00fa079435386a50d62024c0038a0511ba38544478a5b0be20aa401f8ae710e500fe320801b0ed2131a003c6a50d4e0794049800700fa19cc02f803f0b9a0aa42f880ad042a1aa4071807d03ca08e434986771c2a015c19b804303a603fc1b3819f0ee1074e573886c833f1a3419b89c50c8208b46bf8037033e20141dc877b06ce03fc0e98add10d908b60958c14808703ec19b83650eee1c0c3bc8ac70ee225c403082a104da09c4021823a80bf02b410a86a50d4e0794049807d00be385402b405f83ca08b405682150d52038c19b86a50d4e024c03e82390cee017c70a888d01fe0d9c3b8877912e22b1c11d42a595ce21c211dc88d01fe2b9c438806109f628ac0b0812f0726230c790822181da0afa02fc1e50d4a1a9c049823b00fa02b410a8e1503ca08b411086a901c608e434986770396010e55e87770e060cdc0ac877107761e244b88f2115ce17dc19b81591046190402182a510da21d402f8059071e0ee40be423b80361aa4071833702b2079411c8c6705da21e200ec01d0475015600e805484630074118417d803a05f2160c01d12c1052e00e814a857700745d2429b803a25a2149c01d1949073e00e81ce85030074648426b803a27b2126c01d0a9d092e00e879e849300743db423f803a1c6a11bc01d181108d600e87b2844b007437f421f803a2cda0bdc3cd09ee2a3407f853f0ee21de41f687d912e21e2456389891ce60e7c6c484d304de05ec20e8bce843708b41494007800e0044135421985121f1a109c28909150136062804c84170cf41e682770ec501f635286a703ca172431880130016005405683c900fa296c3ea41e5815a1a9c35286a901c6079419b820b0426085410c86310c66089c603824118ce2b9c6174219815a079410a86a70d4a19cc2e986cd08fe3bda10ac6e70685084e00d80ad0d4e1a9433986b1079237b44fd405791162b9c437820500ad082e406820a840b13ec07f82048417006c35386a50ce630843008ad4841328146a741e580361a9c3528673160a31045f888dd0ba611fc56f41d3912203fc47d40a381462f52056c6a70d4a19dc339842103a6174c318801b184202b41b68c4083a7074c2b5893f03ca172418441d38d4a1a9c21081d303ca172433b8013002a006c3ea80ad17e21b9c366836f09ae1a320f2c6a50d4e108433985cd0d7a1a2a0e9c6a70d4a19d401d800b0ad6138209bc01b1841048e0ca8122815b1a94353842106b604dc05681d2826f1a9435384210ce602b42e686bd1a9d02b635286a70842180415481e5015a089c2b582d6815b04dc35286a7084219cc056845b05ad02b627e80611b1202b439882390e46174c30d8da0826f04dc06d893e83f307e435386a50ce60f2445c86310dce385444f806115be11fc0ad85d309fa08e40564131848204c474e41f983ca220c3738ae683cb1a9c35284210dce25ec1d182d683a71a9c35286730b9a174431886330127005470b407994e20b3c69740658212046c029801b13221f52029c01b118d00760298939003a25140e9806500f214f427b809280cb393403285f100a624e400e89450922123c6a788b500f614f465587df0f521124573806110fd074e0e9807900f5074e32f801d128a)) (q (ReplayFast.packedGroup 6 0x338c6d0864303fd078629e84a709fa1a043208a010afe258c4be8e690d661874160827103c1071e29e86a10f4a1e9c3d489c512fa1f7c01a8cb10d66338c0ff41638a7a13f450687a70f5225f43ef816282ab06cc447801b11da281470e800703c639dc11740f98366223c00d88dd01c603e44768a051d920e342ae8c4081f3038c02b88e7038e23640aa88a90bf213f425388df108214f40f08277055201b43c187e10f8a03e467183f5046d07fe30e8076838f0554454801b11ba015c47388df1082295c1eb8e2704da071c50281e18a7a1a542fc806109fa0a8c3ac875f0eb625f43f181638ffa32c4359841f1afd055600d88dd0366223c2578a050656015c473853d0d2a006c46e84fd094e237c42088d9026e058c3598cc7026a206c40e881f0afe1ea439187e31b42338c52e849b02aa10ac13984448367015c47384fd094e006c29f80f5168207fc45487dd078e082202bc4fd029a129c28084b90366015c46d86a1052623641c385bd0d0219045f189d90afa078450081890a5e149c07880fd04f90a4e3508a7b079a1e0441483e5070d06ce280812f0b22276202bc501003623740d988d907ae295c713834f13620e1c6e681491b9211545f18057076e06220d9c1b30f4a14041c38dcd05a622a20d9c4fd029a0ddc1498a0d11520a642de81b31c550a4e2158293080e22a214cc501085d096630682588527129c27e814d06ee01842fc844b0367106428084b91cd503e61bb801b11ba237c42084c5042203e45028163115206cc395873105a61c7c60c849682c7129c29e869509f613141bb81370d66331c410881b103a207c2c0857f0e121ea438387230fc6058c6d08b19093610ac11f8273883636bc32c423f89f635ac72a40338c020c9c1cd825b057200cc1ef41378c361894098c131004903e607c8d4f115103e642088df042206cc398871f0e06131407c85f9026d061629e86b2826f0a641bb81ab0856028c24b40f99082237c10881b30e5a258c39589c501c613ec07c8137083a0fd472a852f05c223b209bc84111be08440d9872b138a03e4398871f0e5a258c39a806109f61a0c09b83d307aa0a8411f83e70f4609dc6c641378d060e041be8293026e0d0419f8273039e300463886f30e72061207cc68301f203ac150838106fa3a54334826d053604ac2c086e285431a0c1ea8281053637520d9c06109f61a0c0b18161196603e4075829b06fa06cc1c142118036131a04cc0990422078411141b39a3a0a0202ac6410bea09dc34286250366195c1e983d50ff220144b8876107ce0152146c12900f50a1606d89a6846308c42cf423b8afe3642118c5130b39008e3508022845b0f3406142298d42005a0eec5451635015e0ee8056843b16e41aa867e82df05bc54641f98682370a0f1c0070d91076600383b0838f0c3c20041a188de11ac22540fd86a2383205bc0c5038d01d6228853901fa36c411a40418afe1a7c5f7830b016e010415d4053843a0f0a012c025111a068467a8a53045100960ec807503c607dc02988d70a8a009440f41d983c6014c77241a183b2230c02988d703c601d446081f903422232105c5f5173907e646081f9114e082c20388d08417078c02988d71a9601d20fcc8c103b2230c19a807500a6235c34a840b03f223440f184fd00c2140425c820b070e039c2de828d13b22f8c230822583c20622105c33502b214041c382770b7a35ec6b341f983b2230c03a805311ae078c464883d09f203ec253806f047a09140fc821f00e6344c67141f980c217e419a815902c2359c3988277055201b20ecc1f911a2082c0f180090b7a140425c89b113b22f8c0a4818908c2149c0ec8b81051a05b416f420b83f2234402988d703c601d4446854503ee13f42538b191a2e1f6c3ef861b138a1ea4105806305520e6445384190bf234ea105c05311ae1a542de817382e631d20fcc05311ae1a540f1853d0d6e207c3f181f900a6235c0f1807519c232b20fcc05311ae078c03a8d4b118107961388a4c83a70aa41cc405380a6203445386b103a6079444681e300ea27cc5a088d083cb001c36386c90aba07920f5c0071e062f1a0f2c62b058d078e678805282331a5c31e8ae880eb0a9403a82a503a6046446888711b9e229c06386950a7a19046db41d7903a1c8c6d0411990e22b9c43881d30232006c46381d7025214342de89a713b20ef40f08b810311075e286838683a70af446b41198226223408c88c101ce143400d88c70252361c410877b12ce3b9c46140758252014a038c07500e20cf4118419b81b627620ccce690e522bf209fc57d198d03c66d28e0109b902a62df831f0cfd01a6318862b0025019e34a8dee8003050c5168001093a14240ba4051856e0c8c066819908d100a6094868c80030004153806701720e52000c0290002066c0344029827e02a41428051093a050c0f58028815303c4158806701720144054413f827e02e41fc80670d0e0ae209fcadd00a3014409f82b100d20e241ff416d807a10a209fc4ad0422014409f816d08be0ab433d8eb908be0ab433d84290ba1014602882ab08bd0146034850900a106fe25e8176833f390c112419b864a127205bc0b70b31065e0f685ce816f02dc2cb417b83de236202fc48300bd056e12280f714c504de68e82f506fe04cc13786ee82630c9c300825b05f2) (ReplayFast.packedGroup 6 0x2f1c33e834d01b6038c028869b03fa15f47088c748047006c01080231246034c0128005014a33d4032810c804706b4002c005004603f40564023804a001401180fd11f5008e3738023000a00841ad80fd120205ec0ff8a0f01b1008e011800510ea03f61a382a4815b006c4784023800a33d408a8313054900160118005015a006c06940ad8242001467a80250dce079463f80fd015a28543f7841302ee1eec51e8815138a14245db819c81fb079407e87e48243001467a8025007a091c08d811510da220c0ed8889147a20544e283cd17b2013a086c01b0505036667280e2800b33d407e8005048e00f40a68377054a013c33d85d10d0e16f406c40fd869a0a92002c14d06ee0794196841302ee001434382a680d72c646898be0804b00940f2806b0242091c1ba4025886a07fc5078a1d01fa00941b6867d0a020d1207ec0e3143a006c01080bf01a603f444a811f04ba300c4cd88af1d5623c433e850101b213f4030835908561e9455b40fd81a6248c05f854503ee03f41a3850101b2101c21584b7115d03f61b88121021a12a206dc88917e600ba010c02100f5023e4d980e280430084011c07f01c5008600d824d01ce04a406880bf01a6245442689230d2a008c4788c03112a023c2628a3d0a962054410881b12f227143a1870703d203b434785f1070e3734010868118ea22bc09280f909f600640cc408f868e04a403c808f021a04840ef80fd0821008e06881291246093434183cd02560af403c810d02420b943ea834b0b72008c4178bd901b50af651e8065112904ae09483cd067a1a0c06889230d2a20544b889c506fe1b6c5ec826d0c7604aa126c01b06ea091c126812913f21f520efc67d03be0af40df824706e10af633e824d06e1077e25d867d0966135412681f882cf0af42e7408f8252006c48e808f01b7036c1c3408f81b604a400d86751b9a22bc047860f02ce308429385bd17c5059e240848509b5023e2fa801b01a619cc0ff85d3059a023c2de80e3082a04343ea89b311e2077c1368be30afa10243ab810280a3059c67d402580a20092019c03300490b3665f8024815b02b401242b5856a00920a9c15300490b2e1c280248593119c01242c785b60dca11bc23700490b161908024836f06dc012418383060092161c2e3004901fe03f8024857f214401242bd960e009215dcbbb00490ace1bc8024831f0b6c0c742b19b4e0092156c2db1a650aae20b8024854f27dc01242a5977a0092151c40d00490a864008024853f23d4012429b8672009214cc2db06310a4e5d6802481030204012428f85de0092144c2cd004909f616d863884e718b40124085810a0092138c2cb0049099e193802484cb2614012426385fe009212dc2fb0049094e17e8024810f021c01242518c6a0092126c2510049091e13180248487099c01240eb81d62d8a11bc5bf0df908be29e827e835b06b4012421985920092109c1cd051d082617b802483930cd40e4823d06c1072619a836112ce09140e441f9860e00920f8c2bb05a901d64be8074839307e40e441e38d160b14058887510ee0f3404a868b0be2001c363861b094e030c0e540b183b602c40e5820883b71b9c10440b1842621bc2fa85bd0d16001c04a81db03c6387473b86c7110607c475a861b0b8221b4290851f1a9213cc33f887902920e2c20080b10805084e00d880d10f1084605c84008413006c43c42038c3618942e981ff84ca00920f2c99100490786289824c83b7078c70e83a2838f189468641c584a6009200ac0150016004c20941b39a0e2a320d8c2a317f635fa0d6c007142505e612d802481670fac059887302c7131412f860103a902ce2628163016621b20b1c53d0d2a1adc40e872310361c1c2628cdf0c02373427a84a700ce134c11c84190baa013c30d8d708167056434a88830a7a21e441881950c02373427a84a702c6331c42d86b30afa16042bf80330936205440d881d103e00942748789138a1c1c39187e314b206cc0678a6110ea02cc071865903ce065431d864509160aec14380ab014229bc04b40b382b221ec41883cd006a07d40e282bb0de202bc05982470202080a0b8ce9b1361034e05f887880d7274403540519322034c094817104ca27442628375048601420b8c99102f22cbc3c281c681a706c44f980d302f205c434640d39322034c59781ad06ea098c0e341b193e606c2028c12109ae01420d8c403080a0ce40ed899100f605e459781b10236071e0668323032106c61ba82f1036106ce109828908fa132a0aac541195d03e62d981e480af0efc01240178422005c43985091b9a005c43980f90a1216f409e80570d2a006c46e88a902aa239c5f184b90fa627642be8099152223640978c7503121f2c13b882f0a4e1e1c10e829e82ab03e432080570d2a14f46db40f9802e031c43940578036005c4398a0515cd005e253801b11ba06cc44780f902aa22a400b88ed140a0e5c22e85f30772030c30d86c71c2a325200bc155115203e435081b3111e015c473814d0036237429e81630d6625f402b88e70a7a03e4350801b11ba05340d9888f02aa22a40b186b3102a18043fd8da103da005c46c821905120fba0b1c61b0c4a2a3c012415581f21a8402b88e709fa129c46f884100c217e40aa853d02c610ac24d86810c8228040e3844b083610740f087dd0ff6))) (q (q (ReplayFast.packedGroup 6 0x58c30080dc82c700ec46e801f10f2058c6a5892282c7180401d803111b9037662f868e81a7007c43c403b82d6058c069816f00760dac12a838702ce1f5407680dd07c60764491416f82d6058c26282a9032e013c2408e0482d70dd44fc89c906dd059e08d81090fa9058e0b188af02bf057c19d8bc682bf034c32085f30b7a23c413b81030eae1d6c4bc89c505a61ff4089812f1afe19940768c7709e1055e0968241144904960ca812480f706d403d413b827601ea0a8c20f00f50206040807a810b021403d414d835201ea08ec11d00f5046e08d807a8287085c03d410b821601ea084c10900f50446088807a810f021c03d41418ada01ea09fc18d00f504f60d3807a826f062c03d41198c3a0462096c01b058d03f615480fc81f31a0407c411f838a059a089c6851359043e340820a820b1ab426140d186aa0ad2000c001144d000e00180d081ff006c6f640f182f22c7a06fc15901bd02264ac808881b319e426a85d281a3031438a40c7808a011c07f8844818317e406c40bf8ed601ea053c1b900f5024e094809281373a4c03d40998aba01ea047c55b00f5023619a816f130d01d60b48a9880e30904056405f81b6248a016c11f00f5006602f8a53003222fc373802d0d16001c781402d803222fc5e388ab14b602640718005079a1a8403a85f11ba60aa200cc09901c6007c437808d1172001441c88b1005a205441087890e86023c1b68bc706ea0ccc1a688ab01ce1ee41e68019023607d403d854b02fa01c40f9408f84d2023445c80050132038c016881f0fc6007c43787b9165e023c03d4099803e21bc04688b9000a01d47388a0f0076294c3dc8b2f00d201ec45f854b0d76207c3f1808f99c20a32046c9d114a6020c4e187b880eb186c31288bf000e1b1c373805f803622ba014c15904260704096401f8a12007a012c62510b5007e0638075011a16f4358805f003600a405f88dd1b9a22bc00f808f0d1a00940b58bae811f22bc34a808f11e100966e680bf11ba16f42418143035e0b240ba822308aa026c05d80c10049023e16889b300f6240c15f8151090604f416487d5021e090c04282630372057c150408d818e017c03a85bd0c8204f4340853d0d2a13dc42d84a70c361894500857d09d6384c33c84b10cea12fc29e8cd30832174c0288243082101d603a8bdb00ea017c262801b017e237410a868c80eb006c49180f10036248c06386410b7a05346e78177117e04bc046818f1201017e04c850d00ea03445ed80990a1a017c03a80d1014e0e1c2de84b917c6276409e8aef02822a440c485270fde240410e808e81a3006c0828922813301d400d809880bf01d400d805f013337b4573405f80ea006c28680990226248c4578ea701a20d7402f813e81a303444bd4113822614345ed411380ea373c45f4099855e005a03ac5090d62006c04c8137017e247446e807502ae044c4cf84dd09c6286c69f892b041a10846e681bf115e007c16482ab046e008c194831d04ad01d600d807502e337344574075803602fc46e807b109a245434a80750fd6209c1c38c750afa006c05f88dd02b212e414284ed0856050c10588f0826f0264078c12915cd029e094897a81332b9c6e78387013222e43588bd70b7a05dc0978143033223ea04cc6b117ae029c34a83870b7a2f8c2be809918ea06244138b8112fa03c46c3807a81e3044c53240a7800203c409b80a6827f05c45f140a78d2a1acc0eb80a681e314bc2a2807b022630da077c11300f5037e40a882112e21dec0e4408992fa022206dc62518f103662538b2080eb256403a40a3859a06fa044c0ef01be07ec6d88089046901ee03d88a501b61a34345813f01e2190406c888b035a35fc284880510da1d84051889103d6315400b413f80f6229400d81d1112903c60a280db80f6229437380da80f701ec1c380ed01e2005c002862501b2222c34a8009113e06146b9881c80f704fc03d813f0252036a09fc0f1002e001431280d911161a544ea857d0b7a216c5f1889e81e30364445813f01e2006c44a850915ce16f40948177025e06640a18890833319040c7c2d30ff235fa0bbc4ef09e212fc04c818881e3036c1468695027e05dc44f864110da05641ad85bd094e13f428089a7097227642be80f10a5e28020bbcd4b10d904fe063813e82cb2fec14e413f90da036c154813f1362227a09fc1451a9604a2095c23d043d04860948220822b1fa46d040d981b6043406c880d114904360948d4e81b3101c06c889e81fb07b41c38145001e096419440d981b2131429e87171b9e206c40e881f10da129c3d487070e461f8c58c80fd0936013c2158419047d03f625386410be6196a06dc01b1129036612f80170c02036401888a481b3036407186a104be005c19b81790472071a06cc24f04c21eec0bc801b112a01a445280d911220f5c1454069865e063c03440d984be005c19a8179047202b634a81c680ff13f4397816480cb1a544da4051838a07e201ec0f31451009610d825a804716fc144861880430eec3df8ca6800b019401181e5004a00140528cf500420a9433d86770cfa0d341a483470d1a1a2c07184f5015a078c02887e500fe22240a2803d0d36080c253813f03f902b60028ae680ff14bc29e86c901b50196010814d004a0014011868d0d1602940f28cf503fe0a940d6807f028a) (ReplayFast.packedGroup 6 0x2054410881b009e03f45f589710ef61ea420c842b07d2259c222826d199d004e0048017001a00cc24b842b002a00fc444887510f620c443785f90a7a1a5427b84a70196038c0098243009e0ca420c861b01e6110a01fc009001a00cc24b842b002e03ec01f8869126a240445f85f9141a02a43d287af03761c2403a403f801a005c07d8695045e038c0098243009e335419440138552004c0638251010e03340e98085026e11fc03d40158012003401984970856005c15481ed1252253444188b90d2a17e425384fd00c228343d287af12e21e244e2877b011a00541218329058603fc2978050802b00241ef8239007d004e15481ed00260d5c1aa832d082603c2009c1ed002a058c0828012802b0aa40f680570d561ab408f8015065a03c6078835e80af015c20840bf869e0f5c05f40e5800e18c40724107818a001c09d86c8804f07fc01340c7801207b406340ff8ba2173c20c861b19b503ce66c86b281bf036c31289d6818f07145f540898a7a1c5c04480df0ff609b406340bd817a0642077c413094103ae5818a0714a60d3414b832c818f07b4148863b1afd02ae1dc80ab0141023606388fb011a2432028c13f00a2028e0a181510142028a074c52f0365039e1288273193903862fc8bfc817709b4440405b81760822025c26b009609bc02d40d981720204132408b87ae022c14f40978536094a042c15102860a6c05080970432021412940ab815610da06bc005002d008e043802281ab020405c40239742008a069cd3f02da367a068cb8100cb019427540a989fa01741008bdf0355028e04b82190759027e0948c7c812b03fc0524031806222fa047c111005a220a045c3e1006d021609e83ac806f054401b407d8212046c15b4011802231cc0534079812a2222006c01b001901d627c806102d601bc075819e80bf0fac1dc80b9015607c421b405786aa0342028c13f002201ec050828f0759012e13582c10266394201dc05702a2050c14d8210806f050c04b402782220dd2011c081010a028415d87ef06ae04dc0c9401d855a0a641484011810201ea006c14b0096248c0a2803b00f2004400e800d0d2624ac29787170b7a20544e28172803b00440a2804b124600ec03c801d09c6137c68d852f097630840b484850b9a17c42538b210566028a00ec011028a00ec03c84210b7a286c28f8be2801b16f400f8011028a00ec03c84b909de137c42a80e1084e37c40064011803e034c45785f30022144407380230096248c0ab88dd122a213443c801d0ee21ddc4e287030e461a543208c75006e07340b3401d979a046411a4011807601e406a80e70046055c46e804b1246245442680110c0616dc03a80ef0216047443c87d5004e014420c84d500fa17cc253805f003a22ba02fc04b1246192c30d849e803b13f4030844b0f5e1e9c3bd897d179a0072028c87902ae23740258b1f00a222bc02f824105b9009e01d807900ea047408587d5002216dc06a804b1246022c58f802700a1022e2f9803b00f201d408e810b0faa03bc008860301aa039c011815711ba012c491891509aa023c4788df10152022c1368903130e1dc420481e104fd023e2de803b00f20ddc0064075802216dc01d807901aa01d4213801f007601e406a809f036e18042de80e702ae048c04780d70076066c03c409f82ae23740a2801f10f2010c0b840758096248c2e98b1f0592009e5dc88ae802300ec03c80d501ce05146108421004e004416480d90ba60b2c03a809f011f012c4918545115e037443c4011804e00ec03c80d50022023c08b8878811f012c491862502ae23740a2803b00f2010c68b88af00ea19e458f40118096248c3128027028a00ec03c8011037e1f5403a81071a2e21e2008c02702ae004400f8122804f00ec03c80d502ae2374077810b023a050443c87d50b720acc58f88af029a1d740964023828a3734251804b1246188c45785f5004611d46e340238946009c02589230c4603a445785f501e6128c047804b1246188c2328145007601e4297854d09c613744958a1b1a7e109c0df8c210592034401189030c761a6c68740f381a622bc0258bb9124503a638c881f02a5023e069808f115e17d433484a30096248c311849e81a705146e6408f81ce012c491862302ae27c446e407d8096248c349869b043a240a013c0d308e211b402589230c4611340ab88dd122a213404780f300fa009c410815e804f03cc3bd874301d2009c1b181a3034a20dc0de8c0a82bf012c49181538c462a22047c46d0096248c3118e290832023c0a6c15711ba051401d807909c6136c07380d5023a19e458f81531d3a22ba047c41908ca051401d8079011e30840a684b909bd05360ab88dd007601e4073810b023a05344c387d51cae240a068c27101a204fc1da4157828a05c40af814b8b0e051601d850100f1012e01d804b00f103760fb806a80cb0894277403b81ba22bc01d88dd00ca007c0ab8878825f03ec4b1814b13510196262803b11ba019410a81ac80cb0374457803b11ba248c48a884d011205bc00f887901ba22bc03084fb0076237407d872d02c204bc4138923028a16f40ac80ed09e21904032416f924600ec46e853d09ee007c4d0887882d713ec0308cc915c9059e2fa81030232196c13a84ab04d5058e09b8182828b0aa401d88dd0062051442b838681bb)) (q (ReplayFast.packedGroup 6 0xa61f08037005100ae00b8c7b01c500a61eb834f07fe2ed425640238012005c00386e70d8e1b2470e8e770c3602646d088050ec2203462a82268043002425385f3003a2534480803101f60cd44ac8362803b002432086950041000600485f3094e190401e801702b20fac027800110f620c444488830d2a013427b853d10b602cc500861d10de16042bf824b046a35fc3a487f90ff6200c4b1897d0fc6033c6c38a5d007e390c1038059083a040405786f88003013c01e8017005225341028009002e00f40278029129a03ec49a8869003a17cc253864102b200ec00088bf0046038c350802b1b42030c6888805077215f4384817f006500ae004806101f613f42f9802b0a7611bc0d08ce709a500ae004861b02b2190407d86a109fa129c015806b1402079c2be805b0c0600cc1ee83f901b100ce00485bd07fe0a8c14d867d029213ca015c52f1c76079c61440238012013c713834f07ae02fc0118455176a039c04b4029801200f400e84fd002e17cc253804d006600040148061005603ec29e8e5b00d6038c0f3834f07ae0a8a015c009002e00cc34a864102b224a442e802b01c60cdc687861d00a625e44e280f904761b6401a824900aa01da015c34f07ae02fc14982a300ae0f22014c0171a9622e2000c6010116099c0bc800104f606dc01b82d9053e0354104401d8012013c2f98641005225343b48009002e03ec0278901066a24d443484fd0be6129c0ac801d117e01844d9827700de359c122823d026a04cc37786f50e7606044b38b570ee2257c10081bb039d00760048131003a186c11680e28053002427e80170be6129c32081590d2a0134014802b00c2010402587c10a7a216c30e805b008a011c42283351acd016e00484fd0c8204bc3fd8d7e8097002402680410d2a13f42f9892910ba23ec0cc8335081604cc025872b0eae1dc403980b502b604aa020c0090d2a13f42f984a70c8203ec494885d11f6066419a840b026a01042d8861d022a044a015c0090d2a13f4253864102b222ac41c88b1117203ec29e885b140218742c0857f0496016c03b802b050209e4119405b8402017403f4029805204c202bc251010900f600485bd00a200f2029c771102a2a3411e805280ab080445b8b4e80a7261c2998db1116e0922028cbe3097214044d8806501a2149c06982de807b00242de803c809f1b9c0d6404b801209dc320833512f2012c2d88112809b002434a81550c46075a025c159007e09145c9401d801218041338179003a0ac41ff82b9052a016c05040418266056407b814f007e1cac3ab87db0462012a01fc0090c8225e44e280f904760b0201ec4b90a02034467c84dc807322fc62a88ec806700f43ee81dc806300242f987fb003500a630d8d0e80431894687401d82f200dc051813d0589006e0048641094e196a008c0550011003e6f58009801a072c00682a90d1e142415480110d1e13d40768009000a003c009853f0036222407a81f7094e2c643ee87e112c6134c20c804f04be00642fc806c803714fc00286950c4a345c05980df0031004e4a6849911050046154868f0a120aa4008868f09ea03b40318017001e002466f8013003622245a08030803714fc6c38067103608e4383804f08323952009c017001e002466f894d110622e42a280dc8023048400b801f0022004c007801b040a222200dc01f007d004e0078009129a220c02186251172345c09483968023007c004800f055200cc24b842b012600440098889117e28340648b0080270aa400480330126007c00b801310ea21bc43d88310111004e6a580168023003c004894d110622e42a281f7096d003e009800f05521a2c34781ed178e29c4529801504d201f400e400f85521a3c284800d00260aa434581290d1e018c00b800903da004400d8021111200c4120804d01c210ac30d800f08ae0572010c53d1a960304437401b802e00244a688831172189412080e08023003400982a90d1604a434784f500c6005c00d80110072038c19b8021111200c407d85f900c200a411c81c504860d943f7877701761f1a014c4a700c217e402783290832186c048402185521a2c094868f0072038c19b84f502b214f434a8029047207141218a3b167a008440a881f10621f943c489c50fc600d414581c30082017a01cc2a90d1e1a2c0f683d70526295c274800e80530aa43458695025214f434784f500c6013c19484190c361acc40d87071caa03ec43784a70bf200a2008c00d00260aa434581290012018c00b894d1172129c2fc80290472071412187f506a6051c145842d14ae02e4071808101d20042014c2a90d1e13d400481ed009e0ca407e82c30832186c21580bf0886038c3d3897d12b9004e00982a9001207b452981d5002a097c13480ee803b104c0074015869a04241b74013801a007c0908009002e004c00a803f111203ec27c801d092e22fc215804c803b240400682a900120074130829707d2013c19482870072109413e803708c202f4053401d801a24d44348009002e056415481ed07be08e41278a630fde1dc43bc84c112e2271411489890fc600a40718c7106ae04dc33f80530d262e8400e8465075a0ee40c380aa807f003400b82a91a9621d443d88310166022443740158012005c0ac82a903da23ec4a68883066a189425384fd00e202b454488b90472) (q (ReplayFast.packedGroup 4 0x1e00480030b7a014400480070d6200040018347054a00940094007801200040018347054a026c5388a530c4a216c1e2400594a600543f7802f1705000e00f80090c820014000800b03de21d448086e70be6001c3648e1d1cee39bc60d80950ed2000a005c009000a00041ad801104ee003c03c80d702061d5c4b88f2101c60d2404f8007020e031407280b7000601a41b78e1d00160492007c0090bea09dc32086810002005c5298d7f0ff225e44e285df001e16bc04e80e2802f00242fa8277111201840d840118002006408680090002006411580e3001e20ac3918da10c3600440038cd68023002400280010032368430d825f1a5a03ac2ea4005851a002400b85f7000a00240008011002e0d6c0bd802702220dbc1ba8269024e241a008c009002e17dc00880058a8a129c59080048023002400b85f70d2a1a040008641000a189406d885b0ff225e40f78139021e012406f80110a5e220c0478c36802f002400b8545000a108c31281d6800b0014000401780020054529808306ea00b408d81d50c021ee2000c01f051a002400b8641094e17cc000801d0036222440680b110de21d4120827702ca35fa00dc001007a005c00d82050086004c40688b88037002400b84a70be60074011894d004200c44ac802b005200e43ad87fd0035) (ReplayFast.packedGroup 1 0xd051a007c0008003000e002434581eb111200144f98bf30149002600480070002000c2de86e7111219042f98051012a1da4002c0050001)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h24 h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h107 h114 h122 h123 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z776,(R (R Z1654 u92 92) u94 94),(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,Z945,(R u101 Z1937 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,(R Z1128 u94 94),(R u124 (R u107 Z2252 107) 124),Z3333⟩,⟨(R Z620 u5 5),(R Z1364 u28 28),(R u63 Z2392 63),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,Z811,(R u114 Z1755 114),Z2762⟩,⟨⟨(R u71 Z328 71),Z3973,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z994 u28 28),(R u36 Z2022 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,Z1209,(R u101 Z2307 101),Z3397⟩,⟨(R Z675 u30 30),(R Z1471 u30 30),Z2464,Z3645⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z875,(R u36 Z1836 36),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u71 Z366 71),Z3999,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1032,(R u121 (R u107 Z2106 107) 121),Z3192⟩,⟨⟨(R u107 Z526 107),Z4122,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u57 Z1251 57),Z2343,Z3455⟩,⟨(R u7 Z713 7),(R u63 Z1557 63),(R u114 Z2568 114),Z3708⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3925,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u114 Z906 114),(R u101 Z1901 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z427 65),Z4021,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1098 u24 24) u30 30),(R Z2168 u122 122),(R (R u63 Z3236 63) u64 64)⟩,⟨(R Z570 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2367,Z3515⟩,⟨(R u71 Z749 71),Z1590,Z2618,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z780,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨(R Z295 u69 69),Z3958,(R Z295 u69 69),(R Z295 u69 69)⟩,Z952,(R u101 Z1941 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,(R u7 Z1148 7),(R u124 (R u107 Z2259 107) 124),Z3339⟩,⟨Z628,Z1378,(R Z2432 u127 127),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z825 1),(R Z1760 u100 100),Z2773⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3981,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1000,(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,Z1222,(R u101 Z2317 101),Z3430⟩,⟨Z685,Z1487,Z2484,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z890 u50 50),(R u36 Z1843 36),(R u63 Z2824 63)⟩,⟨⟨Z387,Z4003,Z387,Z387⟩,Z1051,Z2135,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u107 Z538 107),Z4133,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u121 Z1268 121),Z2347,Z3470⟩,⟨(R u7 Z722 7),Z1564,(R u114 Z2580 114),Z3715⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3935,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u114 Z910 114),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,Z1105,(R u107 Z2205 107),Z3306⟩,⟨Z576,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2371,Z3524⟩,⟨Z759,(R Z1605 u127 127),(R Z2642 u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z790,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),Z3963,(R u7 Z305 7),(R u7 Z305 7)⟩,Z964,(R u37 (R u7 Z1971 7) 37),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,(R u71 Z1163 71),Z2276,Z3382⟩,⟨(R Z647 u69 69),(R (R Z1390 u92 92) u123 123),Z2442,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z845 65),(R u36 Z1819 36),(R u114 Z2796 114)⟩,⟨⟨(R u7 Z338 7),Z3985,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1017 u92 92),Z2064,Z3158⟩,⟨⟨Z494,Z4093,Z494,Z494⟩,(R Z1233 u120 120),Z2330,Z3436⟩,⟨(R Z699 u94 94),(R Z1496 u94 94),(R u57 Z2499 57),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z895,(R u101 Z1889 101),(R u56 Z2860 56)⟩,⟨⟨(R u1 Z396 1),Z4008,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1060,(R Z2142 u58 58),(R u63 Z3228 63)⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,(R u121 Z1276 121),Z2353,Z3501⟩,⟨(R u71 Z733 71),(R u63 Z1569 63),(R (R u114 Z2591 114) u122 122),Z3752⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,Z921,(R u37 Z1912 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z451,Z4035,Z451,Z451⟩,Z1114,(R (R u107 Z2221 107) u123 123),Z3321⟩,⟨(R Z595 u92 92),(R (R Z1338 u92 92) u122 122),Z2375,Z3563⟩,⟨Z768,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2647,Z3791⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z800,Z1712,Z2748⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,Z970,(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,(R u71 Z1171 71),(R u37 Z2294 37),Z3388⟩,⟨Z659,Z1447,(R Z2458 u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,(R u36 Z1830 36),(R Z2803 u120 120)⟩,⟨⟨(R Z360 u24 24),Z3990,(R Z360 u24 24),(R Z360 u24 24)⟩,(R Z1022 u92 92),(R u121 (R u107 Z2093 107) 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z519 u43 43),Z4114,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u57 Z1244 57),Z2339,Z3445⟩,⟨(R Z704 u94 94),Z1553,(R u121 (R u114 Z2523 114) 121),Z3674⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3919,(R u36 Z157 36),(R u36 Z157 36)⟩,Z902,(R u101 Z1895 101),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4017,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1075 u69 69),Z2161,(R (R u63 Z3232 63) u64 64)⟩,⟨Z559,Z1282,Z2361,Z3509⟩,⟨(R u71 Z742 71),Z1581,Z2606,Z3757⟩⟩,⟨⟨⟨Z267,Z3945,Z267,Z267⟩,Z935,Z1931,(R u121 Z2942 121)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R Z1124 u94 94),Z2236,Z3325⟩,⟨Z599,Z1355,Z2379,Z3569⟩,⟨Z772,Z1641,(R u56 (R u36 Z2666 36) 56),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3831,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z777,(R (R Z1655 u92 92) u94 94),Z2700⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,Z947,(R u101 Z1938 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,Z1129,(R u107 Z2253 107),Z3335⟩,⟨(R Z621 u5 5),(R Z1365 u28 28),(R Z2404 u43 43),Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z814 1),Z1756,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z995 u24 24) u28 28),(R u56 (R u36 Z2023 36) 56),(R u57 Z3123 57)⟩,⟨⟨Z487,Z4077,Z487,Z487⟩,Z1210,(R u101 Z2311 101),Z3408⟩,⟨(R Z677 u30 30),(R Z1472 u30 30),Z2471,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z876,(R u36 Z1839 36),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z368 71),Z4000,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1041,(R u121 Z2109 121),Z3198⟩,⟨⟨(R u107 Z529 107),Z4123,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u57 Z1253 57),Z2344,Z3458⟩,⟨(R u7 Z714 7),(R u63 Z1560 63),(R u114 Z2570 114),Z3710⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z907,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z430 65),Z4023,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1099 u24 24),(R Z2169 u122 122),(R u63 Z3237 63)⟩,⟨(R Z571 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3519⟩,⟨(R u71 Z751 71),Z1591,Z2619,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,Z782,(R u37 (R u1 Z1672 1) 37),Z2722⟩,⟨⟨(R Z296 u69 69),Z3960,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,Z1957,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,(R u7 Z1149 7),(R u124 Z2261 124),Z3372⟩,⟨Z631,Z1379,Z2435,Z3591⟩⟩,⟨⟨⟨Z61,Z3884,Z61,Z61⟩,(R u1 Z830 1),Z1765,(R u114 Z2784 114)⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z1002,(R u56 (R u36 Z2030 36) 56),(R u121 Z3149 121)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1225,(R u101 Z2320 101),Z3432⟩,⟨Z689,Z1488,Z2485,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z891,(R u36 Z1844 36),Z2845⟩,⟨⟨(R u1 Z389 1),Z4004,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R Z2138 u58 58),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z540,Z4135,Z540,Z540⟩,(R u121 Z1270 121),Z2348,Z3472⟩,⟨(R u7 Z723 7),Z1565,(R u114 Z2583 114),Z3733⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3936,(R Z190 u100 100),(R Z190 u100 100)⟩,Z911,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z444,Z4029,Z444,Z444⟩,Z1106,(R (R u107 Z2217 107) u123 123),(R u124 Z3309 124)⟩,⟨Z577,Z1322,Z2372,Z3525⟩,⟨Z761,Z1606,(R Z2644 u123 123),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z306 7),Z3964,(R u7 Z306 7),(R u7 Z306 7)⟩,Z966,(R u37 (R u7 Z1973 7) 37),Z3105⟩,⟨⟨Z479,Z4063,Z479,Z479⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3384⟩,⟨(R Z651 u69 69),(R (R Z1391 u92 92) u123 123),Z2444,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z847 65),(R u36 Z1820 36),(R u114 Z2797 114)⟩,⟨⟨(R u7 Z339 7),Z3986,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,Z1235,Z2332,Z3437⟩,⟨(R Z701 u94 94),(R Z1497 u94 94),(R u57 Z2503 57),Z3665⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,(R u114 Z897 114),(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z398 1),Z4010,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1064,(R Z2143 u58 58),(R u63 Z3229 63)⟩,⟨⟨Z550,Z4160,Z550,Z550⟩,(R u121 Z1277 121),Z2354,Z3503⟩,⟨(R u71 Z736 71),(R u63 Z1571 63),(R (R u114 Z2592 114) u122 122),Z3754⟩⟩,⟨⟨⟨Z263,Z3942,Z263,Z263⟩,Z922,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z452,Z4036,Z452,Z452⟩,Z1115,(R (R u107 Z2222 107) u123 123),Z3322⟩,⟨(R Z596 u92 92),(R (R Z1339 u94 94) u122 122),Z2376,Z3564⟩,⟨Z769,(R (R (R Z1630 u24 24) u30 30) u64 64),(R u56 (R u36 Z2653 36) 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,(R u36 Z1723 36),Z2753⟩,⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z991 u24 24) u28 28),(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z483,Z4069,Z483,Z483⟩,(R u71 Z1172 71),(R u37 Z2296 37),Z3390⟩,⟨Z665,(R Z1468 u30 30),(R Z2459 u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,(R u36 Z1831 36),Z2806⟩,⟨⟨(R u71 Z361 71),Z3992,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,(R u121 Z2096 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R u57 Z1245 57),Z2340,Z3446⟩,⟨Z705,Z1554,(R u121 Z2525 121),Z3677⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,(R u114 Z903 114),(R u101 Z1896 101),(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4018,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1076,(R Z2164 u122 122),(R (R u63 Z3233 63) u64 64)⟩,⟨Z564,Z1288,Z2362,Z3510⟩,⟨(R u71 Z745 71),Z1582,Z2613,Z3758⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3946,(R Z269 u5 5),(R Z269 u5 5)⟩,Z938,(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,Z1125,(R u36 Z2238 36),Z3327⟩,⟨Z602,Z1358,Z2381,Z3570⟩,⟨Z773,Z1642,(R u124 (R u114 Z2675 114) 124),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,Z778,(R (R Z1658 u92 92) u94 94),(R u37 Z2703 37)⟩,⟨⟨Z290,Z3953,Z290,Z290⟩,Z948,(R u101 Z1939 101),(R u57 Z3014 57)⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,(R u7 Z1145 7),(R u124 (R u107 Z2255 107) 124),Z3336⟩,⟨(R Z624 u5 5),(R Z1366 u28 28),(R u107 Z2409 107),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),(R u114 Z1757 114),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z331 71),Z3978,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z996 u24 24) u28 28),(R u56 Z2025 56),(R u121 Z3136 121)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,Z1213,(R u101 Z2313 101),Z3424⟩,⟨(R Z678 u30 30),Z1473,Z2474,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z878,(R u36 Z1840 36),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1046 u5 5),Z2117,(R Z3205 u122 122)⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R u57 Z1254 57),Z2345,Z3463⟩,⟨(R u7 Z716 7),(R u63 Z1562 63),(R u114 Z2571 114),Z3712⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,(R u114 Z908 114),Z1905,(R u57 Z2923 57)⟩,⟨⟨Z436,Z4024,Z436,Z436⟩,(R (R Z1102 u24 24) u30 30),(R u107 Z2198 107),(R u124 Z3302 124)⟩,⟨(R Z572 u28 28),(R (R Z1312 u28 28) u58 58),Z2369,Z3521⟩,⟨Z754,(R Z1603 u127 127),Z2630,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z785,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z303 7),Z3961,(R u7 Z303 7),(R u7 Z303 7)⟩,Z958,Z1958,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z476,Z4056,Z476,Z476⟩,(R u71 Z1158 71),(R u124 Z2265 124),Z3375⟩,⟨Z635,Z1381,Z2437,Z3593⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z840 65),(R Z1791 u43 43),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z335 7),Z3983,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1003,(R u56 Z2031 56),(R u121 Z3150 121)⟩,⟨⟨Z492,Z4089,Z492,Z492⟩,(R Z1231 u120 120),Z2325,Z3433⟩,⟨Z691,(R Z1494 u94 94),Z2487,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,(R u37 Z1875 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u1 Z392 1),Z4006,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1056,(R Z2140 u58 58),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,(R u121 Z1271 121),Z2349,Z3491⟩,⟨(R u7 Z725 7),(R u63 Z1566 63),(R (R u114 Z2588 114) u122 122),Z3745⟩⟩,⟨⟨⟨Z247,Z3939,Z247,Z247⟩,Z917,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z446,Z4032,Z446,Z446⟩,Z1109,(R (R u107 Z2219 107) u123 123),(R (R Z3314 u120 120) u127 127)⟩,⟨(R Z593 u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2373,Z3528⟩,⟨Z764,(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z2645 u123 123),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,(R u101 (R u65 Z1703 65) 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z967,(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z480,Z4065,Z480,Z480⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3385⟩,⟨Z652,(R (R Z1392 u92 92) u123 123),Z2450,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3897,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),(R u36 Z1822 36),(R u114 Z2798 114)⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R u57 Z1239 57),Z2335,Z3439⟩,⟨(R Z702 u94 94),(R Z1498 u94 94),(R u121 (R u114 Z2516 114) 121),Z3666⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,(R u114 Z899 114),(R u101 Z1891 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z410,Z4012,Z410,Z410⟩,Z1067,Z2152,(R u63 Z3230 63)⟩,⟨Z551,(R u121 Z1279 121),Z2356,Z3505⟩,⟨(R u71 Z739 71),(R u63 Z1572 63),(R (R u114 Z2593 114) u122 122),Z3755⟩⟩,⟨⟨⟨Z264,Z3943,Z264,Z264⟩,Z924,(R u37 Z1914 37),(R u121 Z2940 121)⟩,⟨⟨Z453,Z4037,Z453,Z453⟩,Z1121,Z2223,Z3323⟩,⟨(R Z597 u92 92),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2377,Z3566⟩,⟨Z770,(R (R (R Z1631 u24 24) u28 28) u64 64),(R u56 Z2654 56),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,(R u36 Z1727 36),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z992 u24 24) u28 28),(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z484,Z4070,Z484,Z484⟩,(R u71 Z1174 71),Z2299,Z3393⟩,⟨(R Z673 u30 30),(R Z1469 u30 30),(R Z2460 u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z866,(R u36 Z1833 36),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z362 71),Z3994,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R u121 Z2100 121),Z3186⟩,⟨⟨(R u107 Z523 107),Z4118,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u57 Z1248 57),Z2341,Z3449⟩,⟨(R u7 Z707 7),Z1555,(R u121 Z2529 121),Z3703⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3921,(R u36 Z159 36),(R u36 Z159 36)⟩,Z904,(R u101 Z1898 101),(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4019,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1095,(R Z2166 u122 122),(R (R u63 Z3234 63) u64 64)⟩,⟨(R Z567 u28 28),Z1296,Z2365,Z3512⟩,⟨(R u71 Z746 71),Z1584,Z2615,Z3759⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3947,(R Z272 u5 5),(R Z272 u5 5)⟩,Z940,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,(R Z1126 u94 94),(R u36 Z2241 36),Z3328⟩,⟨Z605,(R Z1362 u28 28),Z2382,Z3572⟩,⟨Z774,Z1652,(R u114 Z2677 114),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z779,Z1659,(R u37 Z2710 37)⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,Z950,(R u101 Z1940 101),(R u124 Z3095 124)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R u7 Z1146 7),(R u107 Z2256 107),Z3337⟩,⟨(R Z625 u5 5),Z1367,(R u107 Z2415 107),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z823 1),(R u114 Z1758 114),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z332 71),Z3980,(R u71 Z332 71),(R u71 Z332 71)⟩,Z999,(R u56 (R u36 Z2028 36) 56),(R u121 Z3137 121)⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,Z1219,(R u101 Z2316 101),Z3427⟩,⟨Z680,Z1484,Z2483,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z881,(R u36 Z1842 36),(R u63 Z2817 63)⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,(R Z1049 u5 5),Z2124,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u107 Z535 107),Z4129,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u121 Z1265 121),Z2346,Z3469⟩,⟨(R u7 Z720 7),(R u63 Z1563 63),(R u114 Z2574 114),Z3713⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R u114 Z909 114),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1103,(R u107 Z2200 107),(R u124 Z3303 124)⟩,⟨Z573,(R (R Z1313 u30 30) u58 58),Z2370,Z3522⟩,⟨Z758,(R Z1604 u127 127),(R Z2641 u123 123),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z787,(R u37 (R u1 Z1678 1) 37),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z304 7),Z3962,(R u7 Z304 7),(R u7 Z304 7)⟩,Z961,(R u37 (R u7 Z1962 7) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,(R u71 Z1161 71),(R u124 Z2268 124),Z3380⟩,⟨Z644,(R (R Z1389 u92 92) u123 123),Z2439,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),(R Z1814 u100 100),Z2788⟩,⟨⟨(R u7 Z336 7),Z3984,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1006,(R (R Z2058 u100 100) u120 120),(R Z3155 u127 127)⟩,⟨⟨Z493,Z4090,Z493,Z493⟩,(R Z1232 u120 120),Z2329,Z3434⟩,⟨Z696,(R Z1495 u94 94),Z2488,Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u114 Z894 114),(R u37 (R Z1888 u5 5) 37),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u1 Z395 1),Z4007,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1058,(R Z2141 u58 58),(R u63 Z3225 63)⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,(R u121 Z1274 121),Z2351,Z3500⟩,⟨Z728,(R u63 Z1568 63),(R (R u114 Z2589 114) u122 122),Z3746⟩⟩,⟨⟨⟨Z259,Z3940,Z259,Z259⟩,Z919,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,Z1112,(R (R u107 Z2220 107) u123 123),Z3319⟩,⟨Z594,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2374,Z3531⟩,⟨Z765,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z2646 u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,(R u101 (R u65 Z1704 65) 101),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,Z969,(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57)⟩,⟨⟨Z481,Z4066,Z481,Z481⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3386⟩,⟨Z656,(R Z1393 u123 123),(R Z2456 u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,Z859,(R u36 Z1823 36),Z2799⟩,⟨⟨(R u7 Z343 7),Z3989,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1021 u92 92),(R Z2086 u43 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4100,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 Z1242 57),Z2336,Z3443⟩,⟨(R Z703 u94 94),Z1499,(R u121 (R u114 Z2519 114) 121),Z3670⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3918,(R u36 Z156 36),(R u36 Z156 36)⟩,Z901,(R u101 Z1892 101),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1072 u69 69),Z2156,(R u63 Z3231 63)⟩,⟨Z557,(R u121 Z1280 121),Z2358,Z3508⟩,⟨(R u71 Z740 71),Z1580,Z2594,Z3756⟩⟩,⟨⟨⟨Z266,Z3944,Z266,Z266⟩,Z926,(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨Z454,Z4039,Z454,Z454⟩,(R Z1123 u94 94),(R u36 Z2234 36),Z3324⟩,⟨(R Z598 u92 92),Z1341,Z2378,Z3568⟩,⟨Z771,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R u36 Z2657 36),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,Z806,Z1730,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z993 u24 24),Z2011,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z485,Z4072,Z485,Z485⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3395⟩,⟨Z674,(R Z1470 u30 30),(R Z2461 u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,(R u36 Z1834 36),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z365 71),Z3997,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,(R u121 (R u107 Z2102 107) 121),Z3187⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,(R u57 Z1250 57),Z2342,Z3452⟩,⟨(R u7 Z710 7),Z1556,(R u121 Z2532 121),Z3707⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3922,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u114 Z905 114),(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z424 65),Z4020,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1097 u24 24) u30 30),(R Z2167 u122 122),(R (R u63 Z3235 63) u64 64)⟩,⟨(R Z569 u28 28),(R (R Z1309 u28 28) u30 30),Z2366,Z3514⟩,⟨(R u71 Z748 71),Z1585,Z2616,Z3760⟩⟩,⟨⟨⟨Z284,Z3949,Z284,Z284⟩,Z943,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R Z1127 u94 94),(R u107 Z2250 107),Z3332⟩,⟨Z609,(R Z1363 u28 28),(R u63 Z2385 63),Z3574⟩,⟨Z775,(R (R Z1653 u92 92) u94 94),(R u124 Z2682 124),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
