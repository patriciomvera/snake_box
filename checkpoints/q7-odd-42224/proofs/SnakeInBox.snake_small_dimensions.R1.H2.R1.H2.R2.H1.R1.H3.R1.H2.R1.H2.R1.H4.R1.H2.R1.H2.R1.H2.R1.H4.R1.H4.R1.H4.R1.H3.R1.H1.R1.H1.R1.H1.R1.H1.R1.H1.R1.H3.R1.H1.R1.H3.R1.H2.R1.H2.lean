import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 864779649745617040) (lf 581699) (lf 69826438291503)) (node (node (lf 918828891648401540) (lf 100067101294636) (lf 918828891648401540) (lf 918828891648401540)) (lf 127555161342116) (lf 12470404365078690807826) (lf 1711436586065690716)) (node (node (lf 10268876933) (lf 16913031292) (lf 10268876933) (lf 10268876933)) (lf 11215908654132681342992) (lf 16980353229) (lf 3424537)) (node (lf 1286173) (lf 102816351084699) (lf 13208364209916567142438) (lf 3195211))) (node (node (node (lf 2483134469) (lf 12885426183) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 1630279) (lf 202317522370608)) (node (node (lf 2214731785) (lf 13087703092) (lf 2214731785) (lf 2214731785)) (lf 129205167022243) (lf 120960776290452) (lf 141304358887647)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 1004422578034032798) (lf 3309861)) (node (lf 990878240020267148) (lf 69823350956063) (lf 1908965) (lf 3375457))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 11611185285) (lf 1925327) (lf 137454121795762)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3227907)) (node (lf 18143619768329) (lf 1387137825643986964) (lf 15504023779) (lf 3522869)) (node (lf 12819112095) (lf 140200686117047) (lf 7315742765) (lf 3424615))) (node (node (node (lf 10268844169) (lf 139648178307096) (lf 10268844169) (lf 10268844169)) (lf 15503515811) (lf 15906611405) (lf 8255135803)) (node (node (lf 15944596496389) (lf 13893107776) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 14967070931) (lf 3178765)) (node (lf 972865490711117960) (lf 100617327796375) (lf 130307497681093) (lf 3440961)) (node (lf 2214830097) (lf 175926223028272) (lf 139104127590605) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 1630403) (lf 140203773485231)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127555161325704) (lf 14698602707) (lf 141304224653533)) (node (node (lf 12147990677) (lf 14362992726) (lf 12147990677) (lf 12147990677)) (lf 12953460909) (lf 1135028616763637916) (lf 3195163)) (node (lf 10478164982626875818004) (lf 1126004372998013082) (lf 1071984270166999206) (lf 3457357))) (node (node (node (lf 78582687194285503361908741) (lf 1597575) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 1035941177349128326) (lf 1007699)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 193520355475488) (lf 3260711)) (node (lf 2214846487) (lf 69823216705567) (lf 7449960491) (lf 3490145))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 15369281669) (lf 1053962173398220994) (lf 2097368)) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14564384921) (lf 3293443)) (node (lf 1261025489527668744) (lf 12148162708) (lf 15504007331) (lf 3473719)) (node (lf 14966579355) (lf 105015911309471) (lf 7315693645) (lf 3441003))) (node (node (node (lf 42334217805837) (lf 102265050841116) (lf 42334217805837) (lf 42334217805837)) (lf 127005875298467) (lf 1695823) (lf 16980598971)) (node (node (lf 10182728842672787832836) (lf 138551351017536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452267) (lf 1810525) (lf 3211535)) (node (lf 50031738724379) (lf 100617260679318) (lf 1062977070778040516) (lf 3547567)) (node (lf 4362346521) (lf 175926222913568) (lf 1135037413930598604) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 6778626117) (lf 1144045712696787118)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 14564352197) (lf 139105000063196)) (node (node (lf 30238247673875) (lf 15436734566) (lf 30238247673875) (lf 30238247673875)) (lf 864788446912544912) (lf 8523604055) (lf 3490077)) (node (lf 121506840682651) (lf 35738356244535) (lf 1908841) (lf 3424599))) (node (node (node (lf 13221568645) (lf 14362001415) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 180326886850568) (lf 679987)) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 1540282755446358038) (lf 17249067261)) (node (lf 118209782210711) (lf 12282388643) (lf 1859683) (lf 3326251)) (node (lf 4228112411) (lf 96114251527134608588390430) (lf 15906726059) (lf 3375461))) (node (node (node (lf 1630343) (lf 10201096216) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 7315628109) (lf 8523849851)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 6241869907) (lf 3449251)) (node (lf 119307817394327) (lf 1499191) (lf 55531981545509) (lf 3391803)) (node (lf 1318945) (lf 140200551833775) (lf 7315497005) (lf 3408241))) (node (node (node (lf 95117487743109) (lf 10469629980) (lf 95117487743109) (lf 95117487743109)) (lf 11208532105) (lf 1712335) (lf 16846250171)) (node (node (lf 10268876947) (lf 1695939) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715651750) (lf 8389369933) (lf 3326223)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 1062977070777794724) (lf 3342663)) (node (lf 106113677910169) (lf 106115624206496) (lf 1135037413527748780) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 15235080355) (lf 13758931077) (lf 7315726385)) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 14832836757) (lf 1720444884832075838)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 105785658223678075989245982) (lf 3391779)) (node (lf 720662262378037388) (lf 35738356211759) (lf 860261) (lf 3178845))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 1679555) (lf 2056371)) (node (node (lf 1812111379) (lf 12214460470) (lf 1812111379) (lf 1812111379)) (lf 130304007577765) (lf 119311441649815) (lf 141304291885248)) (node (lf 7896026205551422750854) (lf 6863008549520194945170) (lf 7181492323) (lf 3391797)) (node (lf 6375858207) (lf 106115691405471) (lf 9224444023324234498218) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10846928735012479320070) (lf 15906513101) (lf 8523833451)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14967087323) (lf 3547567)) (node (lf 720660063086346376) (lf 1396146124410372118) (lf 13134550210374361710628) (lf 3326271)) (node (lf 4362346527) (lf 9371810785588483047582) (lf 68726792233005) (lf 3506545))) (node (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (lf 15637733513) (lf 14027440332) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 15302418532) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 12839492372788972978204) (lf 3195157)) (node (lf 120409073868947) (lf 11585104749883086422042) (lf 61029808136231) (lf 3457353)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 8523735143) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 864779649611399312) (lf 680003) (lf 110621361574202983892762670)) (node (node (lf 918828892453707908) (lf 102266124582956) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881714614408) (lf 1761491) (lf 208915598770268)) (node (node (lf 12147957909) (lf 17046683715) (lf 12147957909) (lf 12147957909)) (lf 11879702701) (lf 14832738461) (lf 3473689)) (node (lf 18143888236565) (lf 855786745484361882) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 6912925767) (lf 202317522337840)) (node (node (lf 3288473609) (lf 12080242740) (lf 3288473609) (lf 3288473609)) (lf 1053937981860438178) (lf 118761350267028) (lf 141304358887615)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 1144036915530023070) (lf 3326245)) (node (lf 990879889489035404) (lf 34638576148511) (lf 7315742763) (lf 3408225))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 15369347237) (lf 1794243) (lf 17248887001)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062946280693907596) (lf 999917328870719638) (lf 3252619)) (node (lf 18143619751945) (lf 1387137825643986964) (lf 15772459235) (lf 3359031)) (node (lf 14966595743) (lf 140200686117039) (lf 68726792478821) (lf 3457383))) (node (node (node (lf 684626317392527492) (lf 94568469331996) (lf 684626317392527492) (lf 684626317392527492)) (lf 12282355879) (lf 14832738445) (lf 17114833147)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 16846151899) (lf 3195149)) (node (lf 1269787) (lf 105015642742935) (lf 130307497681061) (lf 3473729)) (node (lf 4362346525) (lf 175926223028256) (lf 139104127590573) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 6644080675) (lf 1728707) (lf 140203773452463)) (node (node (lf 1187975) (lf 11543371820) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 14430134419) (lf 1153060609606910172)) (node (node (lf 12147925125) (lf 15301640271) (lf 12147925125) (lf 12147925125)) (lf 11879686289) (lf 1826911) (lf 3244315)) (node (lf 10478164982626875768844) (lf 1126002723126591642) (lf 1044962122311188646) (lf 3227987))) (node (node (node (lf 9463472261) (lf 1695751) (lf 9463472261) (lf 9463472261)) (lf 55528357404677) (lf 7047012421) (lf 1007667)) (node (node (lf 11879456909) (lf 126455917625396) (lf 11879456909) (lf 11879456909)) (lf 59926672416805) (lf 52232641470535) (lf 1153061709118423230)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 193520355475488) (lf 3326247)) (node (lf 4228128799) (lf 69823216672815) (lf 109412288176133265261609002) (lf 3514795))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 1679437) (lf 1900760)) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 1777817) (lf 3326211)) (node (lf 88520954929301) (lf 99517749035156) (lf 15772442787) (lf 3506487)) (node (lf 12819095703) (lf 140200551866551) (lf 7315693613) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 105563585773596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 647239) (lf 17114816747)) (node (node (lf 10182836931262867980292) (lf 139650862661696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 8389369947) (lf 3244303)) (node (lf 10404368998033204142098) (lf 104465886920854) (lf 1062977070778040484) (lf 3227973)) (node (lf 4362346513) (lf 141300197744817) (lf 1135037413930598572) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (lf 15235063971) (lf 6778560517) (lf 1144045712428351662)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 14832787653) (lf 140754468831452)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 6376054815) (lf 3522845)) (node (lf 121506572230805) (lf 35738356244527) (lf 7047274597) (lf 3473751))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 180326886834184) (lf 1666398938913718322)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 1540278906820018198) (lf 141304359002305)) (node (lf 6715326495144419672198) (lf 12282388627) (lf 6913040483) (lf 3522861)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 16040943843) (lf 3391845))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 12249124504285601103884) (lf 8389615723)) (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 6241869851) (lf 3482023)) (node (lf 88520954912905) (lf 34638307581975) (lf 59930162274341) (lf 3440955)) (node (lf 35736342749213) (lf 140200551833759) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 15637733541) (lf 1695943) (lf 16846119099)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 6241755165) (lf 3457297)) (node (lf 102814874558611) (lf 11585104751532957909034) (lf 1892455) (lf 3375433)) (node (lf 88521223381137) (lf 140750441922736) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 125907840311429) (lf 202317522370664)) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 14564237461) (lf 1720444884831944766)) (node (node (lf 30238650327059) (lf 125358687682646) (lf 30238650327059) (lf 30238650327059)) (lf 3557187603) (lf 140202699612375) (lf 3178789)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 15638257893) (lf 3277149))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 1794253) (lf 1859795)) (node (node (lf 5570207763) (lf 13893025846) (lf 5570207763) (lf 5570207763)) (lf 130303739076749) (lf 999917878962176198) (lf 3162371)) (node (lf 1253401) (lf 1482805) (lf 6913024035) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 1941613) (lf 3539301))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 10847144907794593103878) (lf 14832738501) (lf 8523833435)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 14832853203) (lf 3383707)) (node (lf 972865490711134356) (lf 1396149973036613654) (lf 13134568224772871192612) (lf 3350935)) (node (lf 35736342732825) (lf 1581121) (lf 139104127639781) (lf 3539313))) (node (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 15637717129) (lf 1728595) (lf 208915598884972)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 4362477613) (lf 16980353243) (lf 3227925)) (node (lf 981871590655615122) (lf 105015911276699) (lf 13208364209916567371846) (lf 3490121)) (node (lf 725166411895472272) (lf 140750441808032) (lf 7449927727) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 811075) (lf 140203773485287)) (node (node (lf 139271) (lf 105564659515436) (lf 139271) (lf 139271)) (lf 127554490237064) (lf 1794259) (lf 141304224768237)) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 16980353181) (lf 3490073)) (node (lf 51129237069845) (lf 1126004372998078634) (lf 131407143526599) (lf 3260747))) (node (node (node (lf 4630683653) (lf 1597447) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 98531217821735768159698950) (lf 202317388120112)) (node (node (lf 3288604689) (lf 13893009460) (lf 3288604689) (lf 3288604689)) (lf 1053944578930204834) (lf 120960373522580) (lf 141304358756543)) (node (node (lf 118207768879251) (lf 138553766936676) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 6376103969) (lf 3211559)) (node (lf 1302559) (lf 69823216705591) (lf 7449960547) (lf 3440993))) (node (node (node (lf 188423) (lf 85772107743256) (lf 188423) (lf 188423)) (lf 12148056197) (lf 1925315) (lf 17181769944)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 1062944631225090188) (lf 1777879) (lf 3260675)) (node (lf 1261025489527685140) (lf 169328347742228) (lf 15369789603) (lf 3408183)) (node (lf 10671579287) (lf 140200686117023) (lf 68726792478765) (lf 3506535))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 15503581351) (lf 15906480269) (lf 16980599019)) (node (node (lf 29138736029701) (lf 125357211287616) (lf 29138736029701) (lf 29138736029701)) (lf 11745452199) (lf 14967070875) (lf 3326221)) (node (lf 32437673631771) (lf 104465887019174) (lf 130307766132901) (lf 3506497)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 130307497500845) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 1859779) (lf 1144045712696983758)) (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 14698569875) (lf 140754468946156)) (node (node (lf 6641530511650192507012) (lf 15302516836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 6376087639) (lf 3277083)) (node (lf 88521223397525) (lf 9224227823600260169882) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1105999) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 180326886850628) (lf 811091)) (node (node (lf 10805715081) (lf 138550545711156) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292772) (lf 52232641470487) (lf 1153061708313116862)) (node (node (lf 100615985488019) (lf 139654889193596) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 23623090208) (lf 3195179)) (node (lf 6375612447) (lf 69823216672799) (lf 16040960235) (lf 3539297))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 6241755205) (lf 17181769944)) (node (node (lf 10403111059) (lf 12482895930) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 1794139) (lf 3350935)) (node (lf 84122774184073) (lf 99517749035156) (lf 8634112179769926238370) (lf 3522871)) (node (lf 14966579351) (lf 140200551866543) (lf 8389501005) (lf 3309935))) (node (node (node (lf 9887797121270329483268) (lf 10469531676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 778319) (lf 17114816731)) (node (node (lf 86321931657363) (lf 1695811) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 6241869853) (lf 3260687)) (node (lf 87421711769747) (lf 855784546461073558) (lf 1044961022799544484) (lf 3342661)) (node (lf 88521357631641) (lf 141300197744801) (lf 1067481769849749676) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 11953940561512599404548) (lf 7449976881)) (node (node (lf 1433735) (lf 138550008840236) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 14161584277) (lf 2089087)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 8523603999) (lf 3440927)) (node (lf 88521223348365) (lf 35738356244511) (lf 7047274597) (lf 3490135))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (lf 12148056227) (lf 12175328519692063703106) (lf 2056419)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 1540282755446259734) (lf 17249067201)) (node (lf 7895918115861830975622) (lf 12550824099) (lf 7181475939) (lf 3178801)) (node (lf 4228112407) (lf 106115691405495) (lf 16846282987) (lf 3424613))) (node (node (node (lf 1677795333) (lf 10201194520) (lf 1677795333) (lf 1677795333)) (lf 56628540137507) (lf 14027432133) (lf 8389615707)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 6376087579) (lf 3514795)) (node (lf 119307280490633) (lf 1396149973036711974) (lf 13134568226422340206660) (lf 3522875)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 11879637129) (lf 1827023) (lf 2072701)) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (lf 3288719405) (lf 8389369885) (lf 3522835)) (node (lf 120407060603027) (lf 11585104751532957909018) (lf 57731273252903) (lf 3408201)) (node (lf 106113677893785) (lf 140750441922720) (lf 7449960551) (lf 3473789)))) (node (node (node (node (lf 2483101701) (lf 12482723847) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 15369543813) (lf 1657385143260479536)) (node (node (lf 927837191354318982) (lf 105565196386356) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 14832672917) (lf 1720444884026638398)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 140202699579551) (lf 3195173)) (node (lf 990879889489084564) (lf 69823350956087) (lf 15638257893) (lf 3318163))) (node (node (node (lf 13221798021) (lf 16912449543) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 1925325) (lf 1859763)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 792728653582860428) (lf 999917878962176150) (lf 3187075)) (node (lf 18143619768341) (lf 169328347856932) (lf 7181459491) (lf 3473717)) (node (lf 10805829787) (lf 106115691372719) (lf 7315742821) (lf 3359079))) (node (node (node (lf 9731907717) (lf 126454038577176) (lf 9731907717) (lf 9731907717)) (lf 11745419427) (lf 15906480325) (lf 8523833403)) (node (node (lf 29138736029715) (lf 13087801408) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 16846135515) (lf 3178761)) (node (lf 972861642219094152) (lf 11437260579116744491030) (lf 13134568226422339960868) (lf 3375425)) (node (lf 2214830105) (lf 35738356162593) (lf 130307900350637) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 15637815433) (lf 6107619411) (lf 208915598884956)) (node (node (lf 10537345173) (lf 15436636262) (lf 10537345173) (lf 10537345173)) (lf 3288702993) (lf 14832853149) (lf 3375385)) (node (lf 981886983952629915) (lf 105015911211163) (lf 13208364209916567371814) (lf 3539273)) (node (lf 864779649745649816) (lf 1597507) (lf 8523735087) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 1614019) (lf 131407411994799)) (node (node (lf 385031) (lf 11543273516) (lf 385031) (lf 385031)) (lf 127555161342088) (lf 1728659) (lf 141304224768221)) (node (node (lf 10537312389) (lf 14362001487) (lf 10537312389) (lf 10537312389)) (lf 12953460911) (lf 139103053652125) (lf 3522841)) (node (lf 51129505521685) (lf 1126004372998078618) (lf 1071984270166999238) (lf 3342667))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 963883583311200390) (lf 1007715)) (node (node (lf 10035244966473436856328) (lf 117659824472116) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 1053944579064422562) (lf 120960776175764) (lf 1153061709118554334)) (node (node (lf 100615985504407) (lf 139653278580836) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 23623090268) (lf 3227943)) (node (lf 2214846491) (lf 69823216705583) (lf 8255299691) (lf 3473761))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 15369412773) (lf 1925339) (lf 2097384)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 1062946280693858444) (lf 14564384921) (lf 3285391)) (node (lf 1261025489527685128) (lf 12148162724) (lf 15772475619) (lf 3424567)) (node (lf 12819095707) (lf 105015911309487) (lf 8389501029) (lf 3539303))) (node (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 15503646887) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 29139004465157) (lf 126456722931776) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 9224371956933029675162) (lf 3162383)) (node (lf 32437539397651) (lf 104465887019158) (lf 128108474179749) (lf 3522881)) (node (lf 2214797329) (lf 1441187619047604256) (lf 139104127393965) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 87650737709102135901454371) (lf 1613893) (lf 1076488969238724782)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 14832836819) (lf 140754468946140)) (node (node (lf 1237015) (lf 15435874383) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 8523604059) (lf 3326235)) (node (lf 88521223397517) (lf 1564735) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 11074084997) (lf 1695879) (lf 11074084997) (lf 11074084997)) (lf 10773132750418740527108) (lf 1477237857080344584) (lf 811059)) (node (node (lf 11879456905) (lf 139650057355316) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786243596) (lf 1540282755446358086) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 12550856883) (lf 23623073824) (lf 3309867)) (node (lf 2080595991) (lf 96114251527134608856825886) (lf 15906726115) (lf 3228003))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 125906229436549) (lf 7315497029) (lf 2056315)) (node (node (lf 12013723795) (lf 13893058618) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 6376104027) (lf 3416479)) (node (lf 88520954929289) (lf 12148048020) (lf 1876069) (lf 3359035)) (node (lf 14966841503) (lf 140200551866527) (lf 8389500973) (lf 3375473))) (node (node (node (lf 9887797121271134789636) (lf 13087506460) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879637157) (lf 909391) (lf 17114816699)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 68725718605853) (lf 3293455)) (node (lf 102815008792731) (lf 1531963) (lf 1062975421309026468) (lf 3227975)) (node (lf 106113677910173) (lf 141300197630113) (lf 1135037413930401964) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013854883) (lf 15369609413) (lf 7449944113)) (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 14832836805) (lf 1720444884832075870)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 69825364418591) (lf 3522847)) (node (lf 121506840682637) (lf 69823350956091) (lf 860263) (lf 3539287))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 15369281699) (lf 1695949) (lf 2056403)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 122610110881943) (lf 17249050817)) (node (lf 7896026205551489900678) (lf 12550824083) (lf 6778806307) (lf 3375413)) (node (lf 6375596055) (lf 106115691405487) (lf 16040943787) (lf 3457381))) (node (node (node (lf 1677860873) (lf 13892780056) (lf 1677860873) (lf 1677860873)) (lf 56628540203047) (lf 14832771277) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 6107586587) (lf 3522821)) (node (lf 119307817394313) (lf 1396149973036711958) (lf 13134568226422340206628) (lf 3277119)) (node (lf 2214846489) (lf 9371810785588751483038) (lf 59930162339885) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (lf 15637815463) (lf 1958095) (lf 68727732019293)) (node (node (lf 12147925139) (lf 15301640259) (lf 12147925139) (lf 12147925139)) (lf 4362477615) (lf 68725718491165) (lf 3178773)) (node (lf 120409073885339) (lf 11585104751532957843482) (lf 56631493189671) (lf 3424585)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 8523735147) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 1026932878448541828) (lf 1657385143260479536)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 120960776290500) (lf 141304358985951)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 1144036915530088654) (lf 3227941)) (node (lf 990879889489084556) (lf 69823350956079) (lf 1908967) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 16912539772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 1794255) (lf 1728691)) (node (node (lf 5570224147) (lf 125356540198966) (lf 5570224147) (lf 5570224147)) (lf 1062946280693907620) (lf 972895731106496662) (lf 3195139)) (node (lf 13745439023113) (lf 169328347856916) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 10805829783) (lf 106115691372703) (lf 8389501035) (lf 3408231))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (lf 12282290339) (lf 13758931085) (lf 8255266875)) (node (node (lf 29139004465171) (lf 12885549120) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 14832853147) (lf 3227913)) (node (lf 972865490711134344) (lf 105015642841255) (lf 128108474425541) (lf 3408193)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 918820095555379332) (lf 98967589650476) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768164659336) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 99516071190661) (lf 16912449603) (lf 99516071190661) (lf 99516071190661)) (lf 4362477585) (lf 139103053766813) (lf 3408153)) (node (lf 981886983952621714) (lf 138001528610971) (lf 13208337187768711561254) (lf 3162443)) (node (lf 864779649745649808) (lf 565315) (lf 69826438324327) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p2465584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ec1fa8465033e071c0d180c702fd1d4618b87390ea20cfc19e80e3043e08a457141c9839205fa162c07d05892c0e12383469603043c1c7836695ff274c2974afd843e0d2a3c1c78308692bee0ed83e295d31994331863515d12be609584be95ef193c17982fb112e2bdc1b983e30516078c161807d10f92bde31c838f07222bd61b388c495c7225c571887c95b7033456d493b92761a4a579c1e907c52bc6264864895df043c1b34aed83c60fa2575c6b70d252ba62c5858705da1842573c12f06d12b96518895895c701f40d082c502c60a2c1bc414f829e09fa3c2c25f06c91b1e21a86c70f092b86129857e95bf01f41634add85ca08541534adb838a05fa56cc7ab0e092b5e0a283df12c7258c3804ad585360b12556c5410b3a2ab2569c12b06d12b4617d85cf159d299e32b83a514ce19ea567c657072219ec4bc83e0959b011402383588f671ecc3f78acb8aae189c33d49d7862a275a564c96907c12b1e1c283830ce607140bd4ac583d2276433d4ab789f62ada561c7fd0f192b0619783b5070d2afe063875789be05ea1d9c08907661bb637687cb0ead2af62d0824905092aee0e18ab98162027237bc00301d21aec3f486f6956b18dc55a4ab7890a129255ac49f0cca199c20b84489567092420e856c9563049c04e4aaf873a0f824c9c9930e9d2ab611b856a8ff71fec3fe8736955716d43204aa98202128a553c54904c2162a3bfc0b105c6027235ec6bd0efe10d2552c5f90a221a72551c25704aa2582550c2ff0c492a7e328867a953b0c5c1a18a9b930219ea54cc7e70fe5080e2d6861105de0ba41c241fd83fa02341014a978a6615f254ac65d06e52a4e315869a9523257419e4a8f874a0d5a546c62b0cf91c46388809d02de0f241c34711852a1c42545c5f90c352a2635989dc8f031e0421a4a87863a0e441ba4711878e0e1236ac6d50e212a16193834895070c5c1a14a81879a0f3c04e4a7f85320e2a53ec5050906128253dc6690cde24b253cc29d070928b61db8a2c94ef144434d4a75837a29561c3838b03822952539c303013929c61e5836694df144436d87fb0d3529b631d84a094d703cc1a44a698cca199c2244a678d3629964dc87ec94c70f0c1e2809c94c31adc32349f193e21ef252fc3b506cd2976131809c94b3132c52c4a5b8d62191252cc0fd02b9295e121828894ab0b9c04e4a538a8215a2528c5e30ad5293e11c8346949b281c1a24a4b8a8215b2524c3d306cd291e22e845b0d1529161a289cb93961ce2521c66f0719272e36789ca948319442ea867a947f195c33e4a3d8fae1fd251dc25f06620da251cc315068128de2658a358d6e1922369c6d30f6d28ce1e086a8946325742ac4a2f864e0d1a516c3b9013928ae1318a29877a0daa513c2e1144b070404e4a23860e098c14346d386861b4c39e47138db21c4a510c3070139287e3e88a1d8fe21eca50dc235068d28662ae87b30d9e1f443124a1787760e1a50ac32b068d284e36787a30a5d284624284a08da31b443d24a0f89ea062a384c7eb0e11283619680ef0691282e3d986cf0ebe0f7a504c5e30d19281e4a3875e8e5b1fac3964a05847e2242501c329068d280624380d68f6b1f9c3da48cb9196207c00b49ff848e0d3a4fec89d0d6e22b2394c7cb0e5127ee2d0864693f31a5c4fbc9b90f4127d60e4817a93e7131432449f18ffa1f3a4f7c14513db1d0c3fe86fc93d717d44f4c089086a1ba43f5878093cf111c28449e586ca0da40e5813493c718ec248856c93c30f8c4b4835693bf141434749dd8cc61a324edc59b0c8d27664bc83e893af0e744b5c96b07c1275629489d38eca1ea63d587a88acf190c2b384a293a3132c32549cf8a5227363f787f10f45272e3af83e89393120c25f49c792ee1f424e2c697138726e43e749c1865a03dc1a4499d933a1fea3e0c7e70f811d3636c874c937f16842b549bd83c614a24ddc41d0add26e63fe87fa92830d1c1a480f7128126de3e087e7100126d61938366936719a432049b18a8216742c449a38c6a199433389a2935f141434849ad90021d1e3f3874693570c9c13383650b1616342a382ef0c21268e34289a3089126a625889a7900226963f387909347105c2b449a1890a19024cfc5bb0d1926763fe875c8e831b643a0499b890612ea4ccc7390fe21bfa4cbc5bb0cf52656319867d0fba264e3fe87ec932303c424384a0931f1f74319498d863a0d624c5c4e90d051dc603982c68de31dc4366c0890d9a1bc24c4c4f50a51261e114833c930b08541364983862e1a0419f898192961fca4bfc317067d25f616382c304220a9a4bdc3e312f31d7c4bbc7f10fdd25d6265864892e7091c1a54971891a19024b7c7b112db1ff43de496b86aa25a63ae89678ffa1d0a4b2c2130a99258e3f3876092c3000c04486bf0fd61ba2361c0030d831b0c360495f8aae257639e895b8fae1eda4acc3170679255e18a833c92ab0c5419f495387be1d9e36c876692a313ec2808448929f000c21a86c10fca1e0a4a6c761062a0cf44a5c6d10e751b2e00186cd0d95252632b867a928f1fc439c49458dce1fa439a4943847e0d1a4a0c235048a005a222c445002d24fe3178354927b0464259493b89fe141c224493984ae17ec2be49378242144c1cd8935896218c41ab493389e614ba498c4ed0a1a14a2497c2fb07c1) (ReplayFast.packedGroup 6 0x1c5c0dd46e78e2a06ea061c6f50185029e37980a681131bbc04446d78dce0222364c6eb011100a636b802880071b2400146c58d8a000a59dc6a30b5a1842587c045161d1c46197871096231014588420388ee080a53ac09914e92b562ef8ad4951f0c745474259808e096212dc04704b5120620184808a7f101429f460388de180a28cc46d0a3110561ff841480b3010c02c44258092109258bc3cb17212aee0258b168eff11dc3bf4a4f88ea2aea23cc32b149d018e025806288e311c423c4135809a04d209cc04d027104ce0268132826f013409b498585ca2612307c4770c1d09b6027826c8a4711d4291441f880e107a306c4770c19184623b86108c2711dc3094965881a25922a6c40d0a99148623a85208a3f11d428f44278812109a214c40908512afe1748b3a82a7012c0a9419383262afa5cbc5f9152d2e561338280972717cc3574b918cde1aba525c59d14952e3e08c88d08d7f1afc0014b8d854e0af23fec05d04fd1d563b487548e9f1ff43a74a278162289a539c30b14e52e2e09783668d77000c11886bb0fd21c6a4c7c7fd131d2e2614c8384970f19c41c2470b86160272360c16b00061b043854b8586fa0af25c1c05f02bd2e0628584ba96ff04c41b34b7d8c721aaa26ec4dd09b21aaa5bdc46108c60b0a5bcc98106892dde5a986ab04c618e41b24b75848209fa5b9c12b09812d064678b4096e30cbc54cc67105360e1239dca990e752dbe10c82170c812db60bd838696d7090c2b84b698bf2235238ec5f30c451bb62d882bc875f1fac38e4389875e1bb40444383871218e41c14b678a222cca54cca99147d2d9646c851111a12d8e039819896c3194433e4b5f8486292a5aec47708e6163252ec36706ca049c52e4b5b84c60d9259fc651167d136e26d84d909752d661df83bd01392d5e02780510b192d561878a2096a71ab435584770c7216d41b282670c1d2d461e883d301392d3e06c833e969b01840594b4b8a8615aa5a4c5cf0d052d1e018827e968b0bcc3124b438a82161a5a0c81f01392cfe39d8a990cf92cf6087850b09792cee2db82a2967308cc14c82bc966f0a6410e4b3588fa14342574b338ca21a6a598c07303e6068a595c7e90d76000a3b5c7e50ed52c360e8852e95eb043c25946df8fca1b7a509c5490c811fbe2cb84230f2310b4257878d95861dca368c6d10f211c1625f84c10912148a0abc1571086054c05688eb03e2018c017878d0e091ef650987ee8f1b070447581ef10fa07c40df81d110c2014c59542ab86120fca0a9c0ad005a054c0314157815a210c0ab8063005a00bc1558705869e22ba155c1bf03860aac4908483098a12f2155c0530382055c43083db03fa02b44218063005a00c40df8af5005600bc15588c506ce18f431f832f06d6129446c825304f2099c27485050ada24ac4968927084628fc2ca8b0c8d9f25b43f642ab837a074408c81470e0a1eac0d0873f0fee1d940e884e90a0a24b434183e9067a16ec17982ab0d9d055e0a98157038206fc0e880531662192c2c885a10b3e249c4958533094e1284207863f08f6120c219836712421dcc3bd88c508461ff43d5878d0f7a1d94259857f06a60f8a598c05303a2070c0ab84e91662210c48289190b22167c49584290a5e1e943f387770862108c4cd89209663055c3254b2f8ece0f8a596c6570f0f13d433e44358f0e10d2595caf501c62c92594c32906992c9e0a3896307d11ece3f887b295eb0c4c18a8af4964b0524591c7050f561cfc19f4b21862a0d6258fc505094128961b4836705d6289258ec67115812c6e193834a96330d2c31f84a2962f00c40314b158c5618bc3408b138e72155a588c5390a76253a1efc391063a0f7c4b48af6961f04540888960961b1fbc299857f0fe21efa55ac5a115692c2e33d8b09938e189257bc11906ad2ad62e3892694d3087c1148927147b16842b649a3884615fa4a8c25f13c92516186830501392506180894501111f7633d87390aa91ede0ee852e8e7328f43db47018b8e19ea36dc7e70e0112b63318905108618e44a08663095a22ba367c2c7112d12b633184650d6e23ac33488d9120a246453484ad08be106418b80d90d0a210c19f87370e721b6c367874f0dfe1d7c3ee886101fa03c443e801715da0bcc17d889704660b1a3eec1e9028a0fa40878af6895b198c3a889270cd2236418b80d908ca2464332890512a2210c3278637093e1adc2658643098a23ac4308427124207a4574833f12561cdc39c853309591d4623286631232199448289511346190c55a47078b3e191236cc6d90e0d11963318843120a18e42328941115d119633186470b42249c2cf892b0a6625d44308b0712321994482895114d219a446c864f0c6e2c24232840f0fba12842628921084610b43ba86cf0ea11f7624d864888cb198c48289190c8e1684493859f125614cc332866911b20c5c4ba886108ca25443278637093e129426280d912420cfc39b8739095b1b6c36787dd0dfe1e8c3198145095a14b2374c6e901112c26334866311b20c5c48c8665120a254453486370b76179c22e8897094a08a406c86d30aad2c1e2c8864693c304644f047438e861b6c3ae83e2960b108c571c5330af51196331846512ea218249dc1090691119633186650cce19a4482891914d225440e88919120a07740f4887d11d6)) (q (ReplayFast.packedGroup 6 0x297e1978a5e836306240c581b100da1b8c3744c798b42249263bc6f50e9131d624f8c73894200ec20f40cf819e04e2638c62b0d312ac65ac836506ce09ac5584c6f88fa11fc4a74c6d85420872635c3310666101a634c11702262582633c31f06421afa4ecc9d90d05319634b8c639386186a630c6090d51317e54f89c70c3930961938a2f069208e46124c5d92b61fd433d4c5b8a221a5a62cc67b138e186a62bc67b13020cf205ec375017a31561b983750b4605ac387843498a7270c31149f993f2149a628c86314d61de2627c867020a1f0a079c0f3069916962d2898e989b0e9418e8bdb135a2bda625c6b50c8d31265ac83f4988f123419686408ee30c343b84c4587ea0fec1868a62834f0e541f181a706e9310e29a855487470c7408a83a2988318b42bf45378a6e1b0a613c80d10da27a2604c769184e30244f4472d8e5a1ba2611c347069e0cb41958c22849b09341a34c3f865a1f2261ec3a50d3130ee420890313d130e60d78374986f173433c4c35865a1f0a566cacd103130ce48588f7106a27a2618cac3096530be0f286c8985b15142b743a387460d5a615c915002a002c0098016976b199c332885700162ed2614c6650cce2efa3f0c7e11109309e1d683ab0dd130960798c23820a232a5dac8570cca199c5da41e183c214ba610c1e307c5307e07981050f9130760228043028d306e205840d0c813066236852c982f07541ca83e29827178c34844d589aa304a5ffc65d036e2ffa60ac1ab035a1a6a609c0bd0d813046237846d0d2d303e2018405131d303632e851517fd302e32e83a7181317f434c47298dd62002386c65d07220c741f1875d12ce1d3c4dc8a8f06aa2a541ba8c070d361a64088811505b2083426a816b04b61ca43864c07872e2f5a5eecbdd0c45301638a873c980717e434b4c018b7a14d42ab4bff87521a6a03bc07712f92ff64e1861c97f7014c0a44bf98cca176c3484bf787f60fd41df894497eb0e3c5eb4bbf91c22efa5f9ca0707c12ebe0058bae9397272c4bf4bf1940e0f8a5efcbdf097d2fbe50e877497db1eec2ac4beb8cba0e5c53b4bc1914a2f025f4c5ad0c1d2f9e45d80150016004c3e14be589622f8e56186fc97c3287c30e4bdf8262148c25d4bdd8f521f625edc65d14ed2f662a0859b0ad52f5e32e8bcc97ab29dc45e4bd38b0e162c176861097a31a5c4d384ae979f1ea42974bcd8bf21a625e5c7770fa52f26299857e978f1ddc4004bb180162ec25e2c50f0a2a27a25dbc00b176d2f0e35b86b111d52f0600a801300161eaa5dfc0150026002c3d747e18d1e199c34985e70bbe23845dc80150fc12ece4678bb2977b1bcc3814bb397722eca535c32d14d52eee2d4872f80061cbc1484bb98d1e1a4c33286670bce002a5dbc013002a1de25dac01500261f225d9c68f0d26199433385e71763005400988ca975f0054009878a8de311ac3788424975b0bec3124bab92c605225d4c6050b0d2e9e0e280cd02712e9603982bc974718dc2504ba185ee16fc4f4479f8d9a1e7a5cfc3fd0eb625825cec32f0466097c1b48365024e0f1c04e8061061609fa5cdc30907e12e6620e803d0bd20b1a5c8c299170e005254cc3371532004a59dc3bb0772148a595c31510520cfc4a38744953b19cc2734a758a861902521c32f0796290a50bc337066a110a4c2c31906361b0a482c46108ba1292407c673101e0e1a480c32f079623f6337838491f3017405948f58cde285a182c305061a23ba478c337140123be516809d11bb05bc1c148b78d0619ec27784f70ca61e0a409c4df0ce6204c450c3350715222631b84a290df05840ac84c70271214e31f84a490530c541ab4825862a0d52409c6730886203c19b838a901f05e422147f18c7e0cd43f5c40709491fa614a82990ef602723f3c03700fd1f9659586c30e361e0c2e982308fc7238414d800b11c20a6414d87e180261eba3efc65715391f2e0498a74802f20fc00b47c990161f2a3e1c81b0f911ebe41187c28f57205c3d7479d90661eaa3cac83b0f391e2e40787948f1320dc3c5478190861e223bcc8130f01112641784488eb720b43bc404180821d6a204c05108110ff641383fc8faf0bbc59d47d5809e2612213c473084d10a623984288ef720bc3bd442588d6100421244499052112200ac0150891002e00584488027004c22440179202005a3e5c853002d1f2645b80168f87237400b47af9142005a3d5c8f5002d1e7647e80168f2b21bc00b478b91f2005a3c4c905002d1e0644480168ef723c400b477991de005a3adc825002d110e22180168813102400b43fd87fa005a205c40b002d10e621c8016880f101c00b440d881a005a3acc75b0eb11cc63ad87308e571d6c39547238eb61c8a387c75b0e1d1b963ad86e481131e7404440038f3a000a362c7cb0d8914fe3f2853e89031f9424047278fca1c9a38fc7e50e3d1bee3f286fa8edf1f943b747698fd61e0235fc7eb0d7d1be63f586f88dc71fac37146d78fd21b5a0ddc7690375030e3b480c280531da401447338ed21cca375c7e70dd51dde3f38776841f1fc410747198f561e5238bc7ab0ef5114e3eb8452814f1f5c05347158fae1f5237ac7d70f851bce3eb87788c671f8431946ef8fc618ca375c7df0c6516ae3e485aa8a7f1ebc29f44818f161202229c78908a5083e38c820e8377) (ReplayFast.packedGroup 6 0xdac199833107da2d64465805b02bd28a63258a29197d273633c89cd0a4d28a6468844f11ae28a432786270c5219443298655163134a636884ae9633108c46c864b0b22113c46b88cf103e207446488cd1a522c6427484f109ea10d443480fd094e103c3f78d110a16144c2f985fb0d5e1b3404f8b5096332c643414d298c96349e2278d2711ad28a63258591089e235c5148423118e34b4695867d0fe61fdc3bb87a9085a14bc20781e31a52128a696c4230b22113c46b847b1a5a19f458cc7ed0fe61fdc56187770f5212cc218852f021e014c58c4d2d89d2113c46b84f510d203f4253840f08f618fc2c888cf103e28a4211842d0d721dcc56184b3021e29641b3815b015a2d42695c4e909ea1284694c0fd10d12b8e2c985f915c52e5e2c98b969a4f171c6604b058bf22c12692c5a10c95348e285899a9a431ce43414c2d92ae226a5e3c5110a260eca58cc1d102bd28a635a8a2911b217e4087812b11a22d942118c5b134e12d2587c21f081e2c6406c80f70206042c084884d119621a41028bc703b6113c46b88c9119a13d4587497b953e0e744bd4b0f804e276434182ff05ee1fe458786d902892f1e10f840f0b76154c61688d28e37276434182ff05ee1fe411787670e36324436b4a298ae6347c468844f11ae1644467881f08462f1c0e881f103f207d404e8869145213d4129852f0f421e8c4b689770afe189c33e4bc78ae6347c468859109962f1a5becb7d06cd2f1e211844f11ae19240af86b500a623642fc865108622f1c62d4d1f8992233c40f86490d6a10a43704d1d995212d268dc94507e5345634886350ad527be4f7882899ff12fc25d81cd018a04ca66cccd915e533b612982fb13ad2cbe597880699731d2c3a38719100233b264cc9d30a591b8626084bf0e0a18fc0e78b7e80d71b5c370806a98a7167c3254a978b32150446946178f421eb44dc87670d3a185c1f3444f997233fc3588d1519fe32644638c53089e32e467f86431932231c35888d9103e1e844b389b9098a109c2cc859711a623542a08a970b15346626288d098a7314c2964d1785fe0fa2641c3e719061882689c69d100e330e3b383e0889f32e467f86431932231c35888d91a2e113c629c1e919852f761cf85fd05ee314c34e444f8a5a1e844b389b9089e17cc2fc88d5152e207c2c684c5084d2a5e129826711620e745498354889f14b43d687671a121e9c38a87a50eee1e844dc896d17ba1a74311839d07420bcc17d88b111062a5c029861b103a23244668433081e113c68988d3098a16f446889e90cb6316a54bc2870512094c133824311aa2a5c4694d17997233fc3588d15898a2d92689c6230c360bec2dd8b6b11053446216857b12da1dca685c24317b134261cf82f707cd33fe3258cff197d34162a986249a0317246824cff99721ac446c8c99118e33fc325881f0ae610a4680850b17562d92680c5f9073e0e842c8881d1192233468086970cb2196c5ee89e91a1633025eec1eb05fe2f742964d01900a200c3d487150a5a0f743114cff99721ac464c88c70c96164446c881f103a2324466859f0b42235421488d30bf214cc67f8d0905fe0bdc6858d0d100a200c3d486f50e2a15f430d82530b7a34045e2840f0a4e13a4687c483093d34362fc8bcd0d3a19645e24d0b8a6617242088a8b143e1552684c5f90c461f3c4dc869d1a0f142c5d54d0588221552681c511178a1bc4208842c9a031ffc4028803143a1c5c38a85590866188c10f805305e609fa67fc8d90bf223445b28aa50846201440187190dea33f62578cfb8c5a15ea67cc5470c8133de27d84a099eb196c34b4cf3823233c657b8631096133be579875d158626e4676c4b10c5229da671c421096932e664c88c719c60bec65c888299d714b43d087ad15861d042578631067d33a60718ce796460512671cce312ea2132672c59f0c8d338e64c88c703d2338c1f487650f5214bc2748ce50b761a2c23286470b22167c5b4862299cb326446381e919c62c1c3124ce39932327c4634ce1999e188a66fc3e719bb25a44144cdb8d4e1aa4285838f0a5a274c1f34cd9940e0cfa66bc5cb0c3932de33384fb0d1d2ece5d988829933298465f8c4911a21adc65b85bb14c216442d088d30a66108c66888d908ca1a3c27d8c9919ab16b4669c6a70d520f142904cd18bf22a2c667c9f10af533363dd8ccb8e820d12664c57b0f8a1f0438c8801095e331e3148c5a98931adc4f94a21998a31245ac81ef14420fca662c1f7061e0fea661c4cb109933062d088d2997f167c46a4cbd81ee042c4654cbb8846234265cccb71766177c64c4cb78d1a1a4c3328c98996b12c45f1814499670cac4a84cb1843232be1408285015e018a64cc8cf09f63262656c1dd028932ae2b8849b0c9529be1c78a6f0f4132a638c87c4994f1ac43544ca58c7e121c1a58245046a232a651c6b10c91328637987a6993f320c1f44c9786962c64196832b192d32762a0858a993718fc2504c998a022ec264bc41d080d19fe33f89c70c41325645886571185324e37587f299230e6c647c1d907c5323617d85cf19170f94644c62519071c543b14bab898a266a00ec0e5148a0fa400e8baa85cb0b946414c87845a0d025c4c3351711321619b8173070d320e10a82a2990308fc5014c7f933a301a63ec7630e2a188a63dc32706c9))) (q (q (ReplayFast.packedGroup 6 0x56a6b2c58311620c543af8977143a251c22788d71aca0cfc06c89fb11a6132c32685910b3e235429985c70aaa1a0c6b3c40f09d2129a6b2c58311620c543af844f11ae23244668d65118e1ad446c865112ee251c19e833f153e351c33e8023040e13ac6b34d658b0622c418a875f12ee251c22788d7103a2324466833d067e008c1038d6507320e6c6b48d6d89d635ae32a867c9ad31d7c4bb8d47040e1d8c38a8d670d0613c43c189e90e4e2a842cb825a9acf171c2e785cd04621c8c21a4d658ebe25dc3ae89670b0622c422788d7103a23244668357016e1b0c3658d471ac2195421a8d6389e217343414d618cfa19ec22884eb0f05357e32887450e8e25dc400867d0a4a2cca6adc62516122c2c3ed84eb09e2194c3b38d5a9abb194433c89c7938e2a2a6adc3e107d232441cc81eb13d135662418d2a9aaf166c3254d558d6a25d26a9c78d096934a635a8648997b25dc3c74c8d9a52149a3d3c5130a1a27a22c1c58313f6234c3d3889b0c8e1644193844f11ae25d44f9884d11a2334446c8cbd163609cc11f836511060e3c64683c1118d32360f48c8c997b207c65e80f7196535462f98c5a9a9f036427484a09a930d1419e8ceb81ca26124c4c6e90d921afc4c280dd067d1e9e4c488c7089e235c2c18351103a232446689f30c8e25d44688591109a07a46a482ff0b42339446988d50b8e14cc21187a719d535260f48591089e235c1f487630b421c544698d1b8b8e18924c4c583119e207c68d898917ee220a4c4cd1b0b0627cc4688975109a191c2c8844f11ae262446c83c107f20bcc2e7862516161f3c3ed87d90c56193c3148ac30e821ea4355850b0a5a12c409e833e9a37262446c83c11a3526262c189f311a226243234d1b8b0627cc40f8b7d07e61dfc660ca330d5a19b42904b7d837e070c5be4c2583ee07bc5ac8d1a8de71bcc5144b0996121a0a4e2c423085926262c8844f11ae167c66045838b06262446348cb873e0e844f44583889e235c6a48d4f09d6160c42688cb138a207446488cd184a1d7c3b0876312ee1ddc38a8d471aa2354c2898d5513d2099c46a80571451355613388d50b2e17ec3114d53984a1d943d48583109a07a42964d51984a1d943d4875f12ee113c46b8d4909d6160c42681e91a9e271440e88c9119a0bfc6a68d438a2614b2612c44f11ae352427a88690b0621340f488cb138a0d4440e88cd07d20bec17f88831a86099c61288d51136165c2118cea9a93160c42681e9089e235c6a789c506a2207446488cd1a9219f434186290caa35443d087ad15861d9c1f482ff1742350c08b84b09aa3160c42681e90a5d35262c1884d03d21fe43fb87670f520fa417f8d489a9f27142548583109a113c46b84f10b9a35443fb87a90a4e14bc5b281e91a9d3546227868311ad353e35a88c69a8f16fc6a34d4d85ee2e844f48d478ca619ea6a1c3e31a8e0fa24c4c9c51196099c46a84a90b06213422788d70d6a23645b286510bf21a5c3ff880512ee1ea46a189890b76173c2e3886911061dc44694d4b8d6a23645b28651180535264e28583109a0d4440e88cd03d20f8c1f485291a8f0bdc5e34d358bfa17dc4f449cf939e19f25e5c02d00720a12465cd49138a12a42c1884d089e235c40f8bcb118e1ad446c8b651a8e201440187a90dea262443484270a5a149c0e884e91a6a18f419983310b16232c46a8ab30b2e2c144694d3593ca0da407a80cd03392f2e6a489c50952160c426844f11ae207c1ed86b91a6a226c2138bcb11aa34e42c586a30c7a0d925e5c1e906a2207446488cd0846165c6758d4b0c7a0ccc19888cb1566234c2e3853317961e9a6a5c8cf103e0d941b4838f16a2043c1f18c8d0ec2220c36d830b028e014c1434d49938a160c4268351089e235c40e88c9119a16442cf85a111aa234c29984230b8e334446c86b5118e07a45e587a719d6226c69ac3271a6a0da23d3c5130a1a1e9c29784f11a92189430d89eb85ee27aa6a4c7cf0fb625b43b3857b1a920f8a5e5c05715422f2c51447a78f421eb43d3896d0ece1c542bd83e3154235262fd8bc699d714b467587a10f4a2b0c3bb84b5027e10c26a3c44f11ae19445998c5b071e17cc2fc836511aa18f42cf858899a3113c46b85c70b22167c46a8533084633426a2c5a104860a026a1c44f153e235a6a0c597151534ee1208079058e0af42d882a6931307744c44d358b0621344e284a91a6a0c9c1ed881f13ca0d9409680c5071e2c6c10f823f048e220c4698d371a7234ec46a4d3f8fda34f64dc8bcc9a7714cc22788d70baa0bec2c981e91416155a69cc59f0b1934de35182ef07ad34d640f84269a5f25dc3414abb8bf231624e2c44f11ae234469788c70d6a2364328881f098a192c2c885a10b3e234c46a84290b8e17e44cd8a8b0a1627123b8c5a10612090c1448771157615c2685c44f11ae173c44185bb0b2e342a699c5c70b322c2a697cd2f1a6313143254d2f8b06213432181e91a5b167c46a8591089e235c40f85a10852234c2e385331336120c285852d0f4628744bb85550d06103c274849e998323546608d1f8b8e2c14367c6cf153d160e26585829a17342c46a4cbf8b2e108c2fd8ce09453165c21184308b07192c51485830b3e113c40f86b908522c660958af9098218fc35283668b0704ac467881f0d6a1b8468f858306d2) (ReplayFast.packedGroup 6 0xc7c44d82fb110608fc611828910d216442d08d2709ea234c58a80550e35006e46688c9103a113c46b8583116230245c780a3116e07a429e801b127a0e641cd8ba10dd21fe43fb86e30e821c4c3d4833f11360bec441823f184621a427a818b00aa24cc036493d916e07a42c188b115ee360a29ec74512ce25dc3ae8ba107c5006e5c788b703d230240518583116220744668cdf0fda1fe43fb87670e821ea464883e307321b3437486c90e4e14bc37c88b7171e04fc00d80d90b0622c422788d7103a232446684e909ea13ac27884350ca634b446883590a7a11fc07586bf0aef081c19e453d9586263c49e85770a7a096a696c483098a128266fc8b7171e04fc22788d70146160c458881d119223341ab8ba187362e842758d5c9977194c2e2867a974319f434186551741302622788d7116e07a460487650f521d8436d875f12ee1d745618967171e160c458881d1192233465d84c511a2046449b805700aa051408c81e91a8e14b4297850d09ea13c43c189e90df60e6466f8af7064203aa65dc64b0b0622c422788d7103a23244668cba981322dc5f2c1e907d12e3e60488c717ca22dc2c188b103d20fa43b086db171e302446388b703d234b26a5c8b70276160c40f8d8499e3259c56189b9096212d462d8631084217cc1ac82530af2163446a4b8f971e051a604c8b70276160c458844f11ae233c40f881d119223346788309060e0c3c441809d0b9e06946bc88d90ca236144688b650232352c3e787db0fa22b0c4dc86d912ee12c462d81470cf211f42fb81e709e230226a5c583116222dc40f813b1b1236144688119089e235c67888cf1af22364328830f060e02740d283091106173c5f2881d1192233454b88070ffe25dc33c84eb09e2361c0f38d350c412a5e40f8583116e04ec6c288d1089e235c3288d4b18b623542f98b69084e161c54b86249b13363c678881f119e35e446c8be507ea0e3c6c486469b1f113c46b8cf1103e233c6bc88d90ca20c3c183809d116e04ec2c181d103de21a427a89cf1b0a2d926bcc30f060e1ad453183f5149e1aac356866b19ca183a678cbe5116e04ec2c188b1103e3614468811919e2236435a8c4b07f6164469381d11af133c640f8583116e04ec6c288d1116204642888cf1071e0fc40e881471b1b1b6c3d2852c9b17164c6524d89889e235c32885911a4e2da45fe4d7f8b8e2a7a6bbc8830baa234a39cc739153d2f9640f8583116e04ec6bf88c71b0a22dc46885831162046422788d717ca1ad46258ce51a4e23542118a290ee61df43ba8ac30db225dc25a81470a4a1a0a5f2c2f3116e234440f84270b0622c408c8be50276113c46b881d1192233446c8b6519e20b3c6c488d50b3e35dc6c584b10c620d641298281050e162c69c802f0a8e184404780629b1719443c789a512ee200454f861518b536263288423096a1e5c3c789a50db225dc40081470cfa316c0f384eb0bff13c42ff89e89b0f1b640a34cd19a4a192432588d30d6a334446c4d85898a27cc32586b50b3e10a46954d7f916e07a46bf8d8391a234b62628d2c9aff22dc22788d703d22f942c188b1103a23244668119028e1bfc36d89770ec21e941f1839905fe14b46bf850d17413606599899d15e535fe33d86831a8e195427889e89afb089419e4d1985fe2e862e68ba097cb35f45f28d189afb22dc0eb8be511a234b6696864a97cb160c4588d7d0c6222dc08a81d70a262f940a34d7d8b0622c445b81151af61bf40eb81469af7160c45888b7022a259c5618af707360eb40dc88c711b21ad467288d5084612d26bcc1470c4a1c543814d778ca21d2c3a38ad90e321ea440081470962316c0f3847d1a6a13c42934d75958612d26b9c1cd0265353e19f8d4f0cf9352e2278d4b11ad35c64b3896d06b215fc6b7c10f084212fa63bc119084635bc25986310c5a0d6463b857e9adf1e5c3c9874d0dea0d64317857e99e3113c46b86510d2a160c45888b7023212a45b28a77100e20143a6871919e1359631884b29ab31a6c4fb85289a57120c2628bab139233fc0e684a11a1713642914bfd97fa1a62652cbcd0bf22ff2587c0fd094d22de42685831162113c46b881f103a232446688b7194a2c3c44d89750d6a231c64884cb1a4a192c46985910b3e349c46a84291ab6342c4688d5913922eac341810f0a161fb43fb89670f5220a41ee852a9a170bdc17f86c90dbe14cc2118bef0822104c02c84310ee61dd45618977166a35325f7c55517de10b265ec655166a32f433e4b0f994a2c3c6aa88c6961f113c46b8b0f0b0622c440e88c9119a32446858d2b07d20bfc4e88d270cf61a0c32a8d5d89e23532695c5831162113c46b881d119223341ee89d1197716446938d5a961f1fcc3bb87b512ea32ec4e8858311621644321859f0b42235446985330aaa2c3c2ab4d0b87c20f8c17d81e3110621a411f8c22994b132c32588d90996113c46b85910b3e168446a88d30b8e33444688d591ab922de426875f0ec225dc3bb88b7194a226a5b4c59f16d1329622788d719761a0c2658103194a34aa65dc44f11ae16ec2e388d3048e1684685857117b2192c20788d5099232ec21648b78b0622c418a875f12ee251c3ae8967109a35941ac833d067e02dc011884d089e235c40e88c9119a132c32585a111a608942e386c3116e1bda6b4c1f501fa)) (q (ReplayFast.packedGroup 6 0x384e2e58e03143e2a2a703c3b50cd2381a4f2cdd113c93846047806314452dfe5ac8b7f0139383e1978263078e0d92706c1070f55382e3d4852c9c1314442964e07865e2b0406683669c0b141c3494e038452172c6ca4e018d6e28826ffc3f307ea0c1c40e4dfd8b2e17e45e84dfb801200b45e5803b051215b416f854104d929965328bd693f3142c4fc4df98a9209842c44bc98b2a2f224a8c01112a112e625c864a9bef05cc0d046d18da212d24d1c5950a66268a6faccd11ac137ce122810b163537c62088413129d37be2888a770c5212ba6f6c36903960d926f5c6510d2d375e6eb8b1a841f0c742998255051a088c2bf820f0f7d18ce25987190c6516ae2fa828f0b5537a6084834e9bcf0fec1f983c3103937962e58c8b83d2322a369c5cb04521b4c6ca4de38846046468e857a9bc30ccc09a4ddf84520d0a667cccf0c35377635486a7039e1482050c42316121a0c3f687f30fee25b43bb87a90af6295c218852f0a4e17d405087a69bb7121c6ec863f0695376611a82450815113e27a81e3089d23c60b988f09baf087c62e4dbb956610746dd85431bab140c27e800a9a43128c250840f09d234842aa4dd38946128422d841e9ba3013402783689b9f18f4196832b0ada10743e140f3865a03ca6e6c1dd09ea113a6e5c281015e0c426e4c26307a20d926e3c4230b2e1efc3e289770e2e19ec6a38d61145210b42e6876b0b0532a631386290afe32a42594dc58b8e14cc2bf87bf0f8a25dc38c867b0c5212ca6e1c053145131762e38c5d1b2d3706140802f050d36fe133858d0b16182c6bb4dbd848622124a8c33112a11e1619887849b772acc0838d8f8c761292620cc41096534de2e78a9e819b03346c748ef84ce16241b28369039634da0e2c32f076a0d9c1b2826304be3694184830f013a23bc0e28b1d054536e61b2896d04a60f726c5c6510b8e362a61fc34f069208d41228c3e9b6f1e944994db3846a09143c04c5f8bf2164c62f4a1b8656286a082c1051b69317e2e38c5e975f19a45d74c4f90ce29ac6d9832b0f86313c6dac245069d36ce4338a6b068e0d2411a8c4e9b6313d44224daf91c60bec4474dad9b560bec5e188e89b57225435888969b53239c17d88929b4f239417d88908e73171c39c8d969b4b20741f84da38c560d0a6d0c3a517ad367e250849f01ee101a520c7f31481367617382a29b370ed41f94d938ca214446c94d998d62191a6cbc5c71b2b14cc2c985569b23171c3288d90935b04641d2835d135a29da6c8cd910cf1085e10b832d0f5d364e27a81dd139d36462fc87ed12da0f72663c5110bf20f743e287c10e32200466384b086bb0c741d2835c8d9f171c2fc86cf07bb14cc2c9857c859707ac1ee837304120b2c4b04d8f838a04d26c4c0e500aa05225abc331081102be14080af05091f7e2e787de884f099c2cf8d5d16ae0d941b5863d009a109c2c54b578b3e2d5c13382ef1aee162c6c3c051084d35de67282671aed2d5e133859f1a722d5c2134d858a22360e0f18d7b8ca233be27a89ce8f0f19443c34aab8a2233ba068c33306ca0bbc351836901a235dc555861095cf0ccc5734d778c7a151c1b286a30c2112e6133859f1a72162425c863d06d135ae2a08249046e10242c54d5d8b3e34c25d7c329070d21ce4398bae9a971a4c348864315d13326314869697a3108c2888cc90c4e18b45e84ab9837a2ae2693c6690ce630aa678c2e705d6087266fc0150026002c22483391835334632985c30cf531161898340985b0c3c1838b59013a308e093836a981304ac26389c889df13bc6b54bf18c5619ea5c7c4ed0a1e149a5b4c50d0a4d2d960ef8d16962b05840df815c952f1c9c3644a5785a20b342be493d84ce0d92464c225045a261435f80df067d22de11286c2903b07dc40e481f86660d9240ec1ef0139028e05186248e3707d41fd46e387820fd41f98b7d0efd160e00f84148a7b0284296444f8f7a1a0a0a9c6b519ca0c24622823f068e0d3c1f9832b02a60f0c136827e80db04fc0a08bf1067d006e227801b0d2a01b429e86430d7222dc09d8583103e33446c288d08a7b2e3c029844f11ae14f437188c70b9e171c44188d30612295a371c01b116e160c458839d059e006c2c188b1073a14f45c7805312ce1c6c1798aaf0ebe251c40e8253050a087c616844f0dc6235a40ec583116222dc1ad81191a62234238dc58311622e3c029844f11ae0a241438253104a226c371c247047e35da29ec5831162006c22788d70ca22e3c02988b70cf61fb44b3853d05e60a1c12986e3118e0e744bd814106b51b8e22788d70036194433d87ed116e04ec2c1881f1b0a113c46b801b0ca21a5445b8583116223445b2811919e114f622788d700da006c328867b0fea1c543fc87670fda26e42c188b1155e2a5c46342cf8eba2bca036c44f11ae006c32886470b22349c5b48c588037236400d88c70d6a01b43238ce50b22349c46a858311621ad445b844f11ae27cc468811908462c2c312862918621f3a036c01b118e0b3c46c88c70d6a191c2d088d319ca235429985831162349c2c882f3171e014c45b811918ee108c129827f043e155c3d88ac31aca01b2167cd4b11a101b64b38b8f014622dc2c188b1103a23346bd8af7059e0e2200dcc0905e62e3c02988b70b0622c422788d7103a23340f4801b062a) (ReplayFast.packedGroup 6 0x11ec24183db16762f844878839112622ac6d4891d045214442cc862517ba1f3c3ed87d10fb22b0c3998a1d0f5212c4157855d0a5a06a420981eb00d5086e17d821a97c317e44078be104362fce6fe888e97c30f6c6fe8dae9677119c4914215857619a419a801502ee13fc1c58691042a0a74057c0af0bd915f603a8669066a29e415d857d0cb2249c2a282370b4215ac2f085db1342005253cc47708ea246435886a68afb153c1ed80750cd2286c13083350afa224c4558da9125608a43588e5f0d1a17b41508b8712020e3c4608bf312ad15f603a8a1b0afa29e432c88af112e2b2618a8a919c0608a4548457d84be15f253cc8c50cb31ac4170457d94360cd41b2838f079622bc44b82fb1c06330c3dd421b8b9615f203aca1b115a245415d889504c224a447f883d066a003c03a85310c6a151410d854b124a0e141c58e030b260e3c0bb87b1002a25b44dc844b14f223a447e83b5145a24b4461809f0bf22f3434e89390cb22f1253cce030f761d0411485cb05f6255c46183cb125a17e42be4075943622b448a82bb112a0cd453c8925046e16842b5856d08ba17bc5c38c1f071e094c12f88c300ea23a417d8ac9104929e653c807511d129e61308929143622b448a82bb112a380c3dd874104520cd41ed89571186097c1b283cb14f125ae057825312d529e647482fb17fa24b42fc857d124a187635c89fa8afb380c2c98be0815f08dc2d08dca80eb245415d889517fa0984494800f143622b455286b5125a17e42cb861d05e62cec1c78a2d07da01d46d28a790d321f3c313896d1c2615f44928253046e16840574da590061c5454540759a4e0dfc03a8503033d2cee19a800f1b4a097414e838505e219c43064aa5998a28b46ff461d8bf2286c456889517fa0cd430e87d1143a380c49282370b4215b42b5845d0bde111c5c38b3b071e2a925fec5bb0b9624944dfc237137d2a962fc861d17fa1f3c313896d137215ec55284211756247a53cc915066a003c1798e7114f23692738c3bb151624b2130c54904c2167c2c58e6f9a62361a71ccded1c1e02725d2c6b919c92e063da87d30c352b2e0da8144940f281c4aa4a7f8e7a252c4ad87f3159526664cc814494e71fcc31787b50aad28964b689b915c6300c2108b8091432cf434d42e385c61842385c2611c710aee14c800f001229fc15d8a25070601f40b7800f14e62ce2170c66913bd0aee00782bb174a289c17088a1038e1c2a450c299001e002453f819f1142140c00a4e658bba3992736c31515ed0aee14c800f001229fc19a807d00e600545168a810a96228433881c70e220f6467882ef057616e25d2c299001e002453f833504662ce45d2807d002a152c4508cf1038e0272735cdfd125139a64758dfd11cd399e2f385df002939962f280149cc7038c0ed8a449cc313246c34e5f8d62198c72ec68d08c21a3a72dc3a506a939664a38977151a0cfa72bc3290691279e21e89e69cab13ec2808be69ca7039c4c24a7f82ee19cc50b8a7e91fb0eec47e4e51876e0e0a520c94b1481393e18b8dde9c9b01e41634c35865630d216dc69b05b61a5a541c5d504522a0a450c67111412a0e32b8a8313021a02725c295057939263398e4782ee0e1a5c3c5b1170d3916493839d117d390e2e984f10d0539063288cd1153e19f42e984eb13d133ae4a38977068a0cf46758df49c7f37b41b2821d05ce0f5a71eca6b1436041400b4e3b871e0e44355866f003538e619a854904662cda6eac4a11baa374a4f6c14713da0d6a71bc483133633fc0e68dd3000e04ca718c17703412a760bb8a9c9be318ec2b44dcf88ca13ec34540a18b2e02826e2c3271b9d35ae2c98dc4842700241094b9988322e626a6c0571c6131be0078c6e973b003c5ce44b98b3e12e20bcc00d02f1307e2a58c1e8be319bc335866d176117ae2f5843d0be132c617f8d4c8427084c6584b99806e2e6269dc3ff1be12f1e2368bc69a6b11bc69a47a788da1e9a634c04518d12e7e0208b9e978b11b45e249ad8cba26b2659c0091a7531be0088cb29877100c6374c27922e30ea5c8c871184d289619a8b9082af374451240ad815a055a636c59d1ad525460078950960b164c5824b7d87a62df23f8c3370fe105e633981788ffb0c2c3fe4c1f866a31b2378c0490de11f2e04687ca81f703ec60f4ba98a8e2ea25dbc88d176d2ec64678bb09a4f19c469347e788be1f9a214c051085138d60d1819d00f205cc3c04d9d87c20fa41c981eb0d912af648c800b1b390b7e02f8abd05120b7c1364e3381fe09141a54e3183ce10c45decbbd028d38be58a81389c5b25b45e44e2b85360e2a714cbc30d1d055e0ab81fe96472c8c7124e278bbe1a32712c1191959388e2118e218b2e10b23a1c7431049387e2e78dcc9c3b0234030813902bd1566209822d0ab134be2e78d2e9c37094c6574d9d923200540098780901f37f445344679bfa246a017c071000e00f401782b1056a0e1c0598467032205ea0bcc179066e00440038447101e36741c54cfb958625b467d84b29c33099c64e4e17876a0cbc1b24c6398c61a723fec2410ff9385608380f50f5532762ce8c9c9a07166432885c70cf227343f987f50fee14543bb87150f52186c29785f70bfa079c6814e118ca2171c27884eb1a6a31921b0c63f06c2130a511ca2304c60c1c708802f0501)))) (q (q (q (ReplayFast.packedGroup 6 0x15b23bdc1a912c2243412385a1069618f4195832d15661dea4b0c961119e195c04c843f01360f6c1ea88bb08e611d423b85c70cf61fb44b389b914321abc48c8c07122234e41298da4943306a44b088cf0cae11cc23b86350c720d2c10f8c5d1222167c2c349619cae06a221fc1a9087e258448649eb80c609fa4b0c327160510fe0d4843f08e611d45d5810301ee042c637877a887f28642e3867b0fe61ed40d48961087e24424b0ca191bae06a221fc32708e611dc1338b5d0b1e16442988afd0aad06a621f89110352130445d41a9914a06a4467865713d624342e3867b0ff21d043b387ed0e9e0c5c476882b08d20e44567895512ae069c1ba82ff05ee008c11280b912c127ae21f859b1221152e2ce8b42887f19d422084370a9624342d088a50352233c18b89eb147e1fe43a0833d043e10fc2b585ef055225fc01187ed0e9e195c3b381a7105611a457083e917ca36740f186fb0e3e03a6118800101d12b8633a8441086e152c48685a1114a06a4467831713d628fc3fc8741067a087c21f856b0bde0aa42dd897f00461fb43a786570ece069c415846905fe0bdc3748709075e08c4000820b041226541bc84d7089e05aa21fc8a50352233c18b89eb147e1fe43a0833d12fe008c3f6874f0cae1d9c0d3843f11da20ac234847508ee14c431a89950d5e02ec1c783e305960f824f5c54b03522b8427584f1114a06a446786570cf61fb43a783170ff21d9c0d387f50e2a23b441584690b2e2a8431289eb18b12b8648685a1119e195c476847308d211d42dd85cf111a090c2b8856b0a6234945d584cb083a242465784230b2e371c570497b884612ba2a5c8a50352233c32b85c70cf61fb43a783170ff21d9c0d387f50e2a1d0462e8225045a164c476882b08d22a842a5885717ca0bdc4c4454b8b2622940d488cf0cae171c33d87f50e2a2a8429987f30f6a155420787f90e8225fc06c87ed0e9e0c5c3b381a70fee1ea4476882b08e611a423a84110c4a31645d584cb05ee17d448484a713d213a45b4443f8352233c4528919072e301c21f8b2e835322940d489190a960e3c1ce88bb065e246426089110bf225ec48685c7153e36e43f6497b87b619d430e454b914a06a448c86510a962cbc5e68911098222ec4bd87430b8e094c595890c8a9722940d4843e8983099c2cf8b5c887f10fc45d89190ca2152c2e384c1121a2d843f689b9179a24441338b2b8b3a2d722a5c65108e611dc54f87ed13722f34488852584ce34e2260c91911da20ac23485cd03b207ac29284eb1a3234d4689443f923207a46af885710522094087825308e611d423b8d39122237f4484834d899213020d4c47708ea2c5c45d8e79069a152c1f180111cee23b44158469087e2554595894b03521fcc73f84f109d632c221fc47708ea2c5c45d8e79069a152c1f180111cee0bdc17f843f1cfe1fb43fc89670e8239f44ab4e7f917639e473b82fb111a0bcc34185c71cfe243221fc0d903a210fc220843709d2061c4398173033939fe04d859b04da35122a5c54b11750d3623b8475162e22ec73c8e7705f622341798675069939f601188ed105611a41f18829104a02dc0d48e7b840e25821a6c47708ea2c5c45d84370882152c1f181e910ae0d342f48dcb899634921a6cdcb04820d3273cc8bb0eba1d7c4b3894712ee255c4aa854b0046351c476882b08d220a441280b7040e1b0c6b086551ac61e0a73bc54b07c139d61038358976303644bf44f78b9a13dc34145f1888210fc21b8bb108ea11dc2f883bb0d5d39ce2e7867a9ca7394c1a24e718c52300a64bc6690d21159e08184cb13a2325c2b3823d049e2576243840a842b171c567801b065210fc2208437042a24642a583e10ebe25dc34184f5127621ca07fc0ff069d166e2cd895c9cb7043c25a454b88ea10dc23b854a9c9b048c1b4482f872230823f4c241058d0d36417843f01320244220843707c20f8c17981e3057e0b1c43980790fd1064e194809b013211041c283870546064c108834c9afb35f43614e13848239326e5c82f013202443bd87e904660afa6d2c31d1cb52ff60848a84955f25dc33d49bf88ea11dc4df4a19887e110423a843708ee195c3288bb1162e24624dfc3c10d5925e605b835892d711cc04d84770c7a0c9c195858704d9257623984771685196618a839d06a9184e1c78b668a970e3c1c885f10d5d112e3a08958842b2abc4bc8a9e842707a44bd407592ba2562035c33504c201d4334806b042610dc22088e10d6e1a3434789fb0bda0a64184838b03220fea109c00f0896084c32c88ea8427003c22588e70cd2286c44e82bb110a084c10a85070d221784309421391ce1a5433483350a960a841c282130b72176c309c8e50afb164c709444b8d6e2a92035c07504c215f4334806b135d02be2a289be80d701ac48885050cd2286c452843f0136026422084370d2a0f6c34780af17ce0f641ce8315171222342f682fb12d502be21b8441089611cc04d8475066a002412f80af0532087431d86131bfa2422309c4bb15a6190c65740af84be02ba225c237046617b2109c2ef0c2501ae1ed8213042a176c19a86690a9619042dd82bb09060f6c50d806b16762f8444988ab1b5208a42cc84111431084e15d8669066a112c72e85070d2216ec2f0845d00d6190424f86430996084a035ca1b0302) (ReplayFast.packedGroup 6 0x2422554c41d15513afe1338b5c9d7b099c5ae82869d77017c6e94b13962619ea75cc66d0a361aba33fc2f30cfd3ade133836a9d6b01840af4eb383f207c404e4eb1894600c46e94a5184862942757c0130f913ab645b86c892d70e644b54eab83e60272754c00b002600543c44ea789fa3802653c663194d2c3e2828b0e966319bc5984b9397261882752cdd114c628b258cc4c916321922751ca751c013a861c785f30a161ab24e9c9d307d10b2e0ec82ca9d3f07cc0b04e9d8a421aba74dc59d15653a6602f8b8302ba289c01c827e9d2f04ac3708e958c963a4e2cf842885df162c2c6863d06ca0bbc6bb4b3196621c422c7cd870b1d3a4635986630dc53a3e234833c838b07140278e169d1b18f4133858b1b822d5a745ccff09453a263358a749d0f0a2c15e4e858b3a15045598e810c813a0e1e5832f06d93a061338b571939130623b84c09cff098c04e4e7d8cda38042b64e79881e16ec5f74e77833a06840df80a90401399e2808e6589f62af25abc33316ad38e60058013002a1e7271bc4070ad9380620e84170892004c00a84069bff004c00a800b0f29379e35989de9baf15143204dd5882e17942b8490d8a062432538c32f14e136f653f833c84d309a44f24dbb8cde0cbc3204a33809a014425f46e38dc628ca6dcc04d009e0daa574cae9159d362e23289de9af3094c1c7836a9ae703341c34d5f85f62f926a5c501177d31f606c8c7c9a2707a464c83e299bf120c71b84be997316ec2e78dbd17b131f62748d2c98db35cc25d4c2d866e005a612c5050d22229424f85e7083d2a9625686871745000e0018aa497ef000c71c4bb9800637525aac00316a92e760018e6696ff000c7324b698006379a15dc00305752ae60018ab896bb000c6164b59800637fa5a8c0031c012cfe0018cde838b000c0e24b3d80062dfa597c0031b752cae0018d4a9443000c51041538006054a574c00318492b860018d788dc3000c370481d80062072567c00317ed2ac60018ab08017000c00540138006004a54cc0031771251600189449503000c5ce430580060c1200ac003002929e60018b58944f000c5134a6380062d4252ec003150129560018a62945b000c52e4a1980062ba20abc00302ad1c1600187049427000c52a471180061c424dfc003145926ae00189aa813b000c04e49978fe6265a4afc95f067925ae17b83e092c3177c55e49198cde0cd450949158332068c26f817e922301f415e8b7b0072068a486c1070832129a484c00316e22a640058c1a90e7167443948ed8e7e2b64470c7a9119f051445dcb3d0a59229624f803b094122360018b5507d604c41b548738a8231b45598cae90af3494491482b967e0cf23bdc1d11c15166e696891c898321ec28184fd185511de28284fb0a0221ca239cd2d123d10de1cb83e281370cbc1b44003886e2444001809910ad000e21b8911098222ec04d8119000502662cf89d08007000c470859b086e244426088bb073a11cc23b8d3904a6026c390809906ba233a390c511197110de21b809a88eb0cbc1c2444198fa0f9a001c0030137026c48440038006245435b8ce5122210de6fe859a87b3287470141938d6e27ea04dc47308ea2eaa04cc8bb000610dc693859b0d2a245404d809911c20f6432c88a5190211040c986908be31adc346459b8006245448c866314f111061948441086e32041a382470bd9130e2078e2288d308944c4443f83d6345a126c0e312a908564a185ec835307441fa415583ea2e6a048c24501fd000e00188e108e611d423b824d114a0244488859b098234e42cf8587121a22ec129863b0b8e0c546258919153e1fb43fc87f712ce1d043d4882506b2261c1c7810f111a130c18483f11212074470440bf89923492048c00311c2024448685a1189606a448c40918006238412688a507aa246435a89bf117608541c781550cae0c5c22084370cea153c2f485930b8e024462e867b017e087c3f6888d12ce1d3c184835506e6094c145827f05823554015806287ab164c2e3826d8ca22aea126c24d121a171c00188e108e611dc136821f07aa24442cf8587189614c448c8a9f0fe61ed42cc855687ab087c126890d0006238439c8155051f195c62e426d84da0d1a05fc31d0a66195c2e3882b08d219ec62e87ed0fe6088c4b3874f131e1ed41ab837506e6155405f84d7051e34ea136c26d0b3e244400188e11406233c126890d08ea11dc31c832711760f5448c86b50d4d0f5632b85c7153e0e9469f426d8006238450188cf049a24342398477189624641a3863d12d60c9c2c382811176244417983a51b15093600188e10b42166c1238c4b12222464328826d179a1ffc4bb867b0b76173c2b5888d0c7a0932136ca03119e0e9451788ba842b11d423b86b50d5906a623984751bfa2eac48441558be22462060c2e50709000e21f88bb0006223417d81a902aa08544864003835210fc45d8155121a171c1ed84730136026423a84771902233c1ea86570cf61fb44b38003122234e42cf82530b0e18d43578da51231000e21f88bb0352320446783910cae0c740aa890d0b8e19ec3f6874f06e60dd43f987b505520cec476882b0a66164c6cb8555131e009c10480c100061c8411741558122168421f81a90ef6091c6fd864b04da0a140aa806284db168432582470b36026c13682190936)) (q (ReplayFast.packedGroup 6 0x26e478d87630e2a1d7c4a3804711e6247412b85f90b2e1a74311851505fe3494464891a963f02647828ee88517132c07e8b1f0a0a0a2c2438ba7027207b40ce428b899603f458f850514b2056c31d863f090e012c02f81d11dbe27443f583e304ba09ec10e875d05160a743a78a9500353ba62658099123a21d458f84851a4a3ba477e85e70bbe38e2794c8c11e4f37f445e4f259d2a120c5d589c91a4a0734291843b09f631ce6398d0e99330e742888c9891931ba436488c91ca532660f18c9918410b2e3b387410eaa0b2a5d6c5990b962eb2791cf0510e93c8602f815c9e3f16642aa44378a86176c2b542cb8cba10dc16589588123286c50680910f5d3c76770834e8ff725643fd8bea9e3711bc236869c9e3307442964f178606392a1f2c2fb07c93c564c2822106793c4e4c089549a1734b42148bab097e07346854f11866e1902784c5110a4d22864b389b9114220a2486c2bb0c7e18dc242848708160e14486829b00153c1e47f8651181d05ee1c2817b07153bfe3ae89b917a93bae2a4833513653b4e39088289d2f1a7434d865b1a690f9657f83e482f7071c0bd4e3f84221f0a4b8c33712e1331e19b81731c56004a503ca0707c530c632e801a97ef0114023835a806f00dc20f4be188a215725c7c1771da515962b2868c94170ca44d9478d814a14b20ffc5f304a616320abc173190a18dc06b411d873a0e5c45840ad8996047442188eb01de22bc4ba8d2518a63bfc493892b12421ae433a815710fa078c05680f102021e0412f83310f0a28ec6f6838f029a3bcc44b8dad1416380a056c4cb023a314c4958eff124225d44e886b902ae108c2c88d2503fe014c02f80ad0862374c0ad877308f6043c61841ff823a23ac2658c5312563bfc490897513a21ae40ab887d03c634944938533084616440ae8161162a043c09181ff015202c43c6821f04e626a431f847b06ca12cc1c787970f1e1e4c3b38a1d0dea0f945bacd950c2a15ea4d4cdd3007a128a3c6c27f04a6097c5e487810f8a00fc38b8ef682af210c0ab810f0f19257612087808f1b108c58f8b0f08f6103c259878d1c41254e0da84b4823b132c08e80ef864e1d5c07786e08eaf017c0258103069608d4123895d1ba51b86081815d069638cc02682351bb2101c251427983fe057a077c0ef0246057208ec4cb023a314c783411d8996314c08e84cb1d2e396a08ecf0b0996349408e805f00c210a437089d104f209ec3ab8123024e053404e8dd31c1e18ec31f8e3f08151d5e51d8eeb06d104764d48f0b099634944ba89d11dfe164435c8b750246049c5c78511023a37f443c879503c6097c3c2852d1de60e3c3d68da912a5047669289d10b222cec5ba8123024e2e3c288810f020205840e881ff17c220e447d890f0a5a2f743d087ad0f462b0c4dc8767143a12c45f5811d08f6006c1c784a1065e19a43ab838697c3331c5f082530ff92e3e59d8875120e20c4479891d1dd22e3c3ce825f1de52e3e2fc853303c60404120816103fe027c05487fd007e094c20783dd0f7e1f144b68a1d0f521f3c2aa852d12662e3c31185bd0a2a0bdc4f44b7582ba28ec078810116e926a626589a900c2017c7858d2513a203f40ab8dd304f209ec091863b0c7e102c5fb8e3e9dd70ccc5baceeb0f2926a62658f091dfe3c2c692897501fa055c58a8161021e1ae40f98b1f013a11ec1318e0f16ea006c28889a917d52dd648e8ee91de60c0c5ba879c9e1f1444601415781fa05740ad8edd00be055c31f8c6b09453c363d0852c843717e410d4b1f81fa2c7a785c04d009e024c04a8db901360f5a784c12301da057272dc80f115534765f9889292bf18ac313895e936b0c9c4da8365021e094c68e4d799586396c6bc4f07885239a437088e29a3b268c2118d1c823b1a7434d83e50bee189c314865b0c2a0bfc25885550aae104411289e9023a34ea77ec0fd1df93c166fe88788dc304ac3704d4b89f6352a781c89b17d6229a780c4f51cb13bfe09584290dc13bf62828ba30d213bee0f5852c96af18fc5ab8af89df3349c5094ef7881e388277ac2070afd3bce119827f06063bc6185809c9ddf380c44b4eed9bfa238a775cdfd0f393ba65f0891a9dcf098c13f4edf9dba3b7a772c6bf0e4a09626bcc9b91af13b8e11a82450f5d3b8611a82450f3937be12989a2966726e45618b331bde247a6bccac312da12bc314862d0d3635e42bf4edf83da0272738cac3137239c42584def884637ba3f5c40b0fd53b7603081f302b13aae0f68eaa9cff36e473f836a995332a431944038802100c4798511095d3b6e28984b49d8313fc7604ed98a0e2af276bc42310f13b56022804909692d8e006817316c60272769c4ff033933be48a81c703311cb60f18cee8a6b1d3c4c7837506f214d41c9872d05213b462a088e49d9f0e846474ecd93722b0c2008def11e5394e729833c891f13ec280848f19f21904224800b002a004c20642cb85960f82730c6690d190b8e2c5858d0a8e0b8a177c2671cc2167c1774ecb81da03e400b4c3981da03e43ce499d984226745f54a9d890a2a7220dc41b007d02f661c80bc9d930d2c1228dd29d8f13f42818bc099f3199467c4269802209a2762c0f70216306a761c42918113a6e2f98c589d0318f474d8e809d230f046dc8e909d5f002c00a8eae9d83141c00549098892) (ReplayFast.packedGroup 6 0x32842184baf893e229407a8406961b1fec6ae842884272c341ea83db01f61a542e386b919ca084c4604ba58fda1c02586cb0d16671a541ed86e0961b0f54586842711562ff443c4b0d884e361448e47fb898a337a3c7c4c509062eac5ef843b09b231ca300c5111b0117fe11f8de883ff04644b38baf03fe0d6a2afc037083e117416042db8cd2304a165c03d080d0ade24f855f0c81047e31b86710ce6380424f40fb9eb203ec15b885f023e1a546298f56856f047c5f08b0d023f212416d885f023e216c2ff884b098a361c7a8885d01c232746768846823f20244288855098a21642ff884b073a3b4c08f8599056e21345f587fb100e08b416542b7898a21642ff884b193221146c38f5110ba20947998505073a14441ed8b2b056e16ec4238c6305f617cc4eb82531a7117fe2628d870d2a25447a8885d0b3e33941338d3905c603446e087c885b7212426288590a22361c42a885110121a541ed86750ca2360c4228ba50c023c2c4a8885b1e66168470c8b2f10ba1f2421180b5090e0ccc06b8cbd166621347078173013a280404f810f096a1e5c3c789a50ece25dc4008ecf16c20b6c2ff8696966714441cb8beb0ff62ccc40387370596008c4bf4ba590922154428880910960e747698b670242201c3b387410e9a39ea300c6750d2a0f6c3008ba510b9180626288590a2221544288809084616546bc8bd10eba1e843f686011d9e3bec7204f3381ea041c3e4448d891a3cbe2818d3d89fa04b208ec11d1e5d03ee7ac86951eb6314c7aa885f01f63ccc422884d1d3234f27aacf551eb7131442c80fb108a3ccc4ce884c9e67280c72b80f71e653d6634a83db01593d5e74c8f2510b93d56692885b161b0f545864f53821603dc3e44f51898a3c966fe88589c7f0124023857e8ba7174c2aa4c7182e61e525d7c967137231c457b4a858d2a0f6c1c78397150904761c7839d023a2ebc19486691406395c1c28039018e38fa60dc00b002a306a774cc850f290bbe1778c52952718ac1ab41af9372259c0d981af15260d5a76fcad500663b7a070c59d1dd100be21d802e8053038401442df84920b7a2d5c5c10b55379e3318de6961f165c587402f811a00ba014c413005132f62758cbc9a3f165c68f4d3d872e34f2477c59d11dd3b7e21e8ede9d3313147924e35800a3a6232fc2bb1c6916ae32f85aa9bf709246fd499d872e2672779c00f1de5055e19b815684d30cc413440d78666035a7a7c669070d2d7e2ce8b5e954b2a942324f4d8cd217c201bc45f006d30d61938c349dd315045284e6980c209fa18dc31b067d077e0ef83e898cf319c1ab41d5863207520f2c1e505fe0f9a723c5a1048e32bc7a58ee9156516be2d7854c9adf35bc5714d1784a62e5a0eac9851312075468b4cc78ece1d041f083e305fe0bdc7344bcd8b8e194462c4b058e4e09624dbcbcd136e2c125f3c5e717cd30be1258b2883ab07546174bed87fe10142aa4b278576068c0ce807902e61eaa0b6cd271c8e30aa096ccc70ce2004a033c1e500ae2c9a014c067045601540148bec81af04b40b680d69e972f2c6574f4980c2058266bc2fb19ad38ce31a85491c66306a7a3c24714053d16063838c96db111c3388b6c9e87025c1514f41848a1e2a73bc23f046a09143bc448d82e639dc6fb80d700fa18dc2468cc69e7b1ea460c461d8d2a0f6c30e4f2f873a230a628ca1b18a1269e4d38a92950b006c1938669175e2a141c245078a0e3cba542ca85018e3cf279fc1e90e1a313a79eca2f1e1600e41088c1a9e77286c1a78349048a08fc196877893db0114021804713d92ece347866917653ce619389429e6f10141ff855b11ed3cd62d085e316d534561218d149e6708d412287c881f730fc50d80fa9d03179c5df48ef8a823a044774f318bee1e0a797c5e10d2134562d085e31a293cb61738386886f168421b4f2b8cd21a3a29ec53d028d3bf63f2898501ba3362141c25300a60a0a73dc955014a255a73cc1191da535d62ef829b057d24263348aa705760cbc5b8838702ee24225cac59f17292f86692885a85970c5c1654b8f8a0e13fc7574b0d98a62172553c5071463179c34842b78cd21a442f385df1d5e05dc5c781a100e60adc10081c107051b7e3ae89b915250a2e2268be0815b02b43ab40ff961a0582052c023105202dc05240ad851602b44578a1b141a36cc07f8780815b02b414588c511d6245c48188410276132c04c8f2513a2349449589210b22249c2998423154e21f40f18b0f05ee0bfc518822d1a0a1b2446486df0e7e016438b84309a0b324409085131aea1d72518c95714621cdc39e841112ce2b0c4ad8937166a30044f44b0f87d21d7c3b08763128e1ddc38a89571a0a3882553cb0f1cf23bf2518ca3112ad20962cf8aa6814b0f841f18825014a0b3473d4ee98c7a0d2a16fc00905bd39a60e988c885bf168416f428b85163ba43708e68948329044c34ee985163ba4734c8e3013239a267bc48519ed3ba62638f249dbf177c14d8ad5057e0c2c03f47578d7225d2145c97505161ae2370c6b913e50a2e14584cb01323c9472d81030dc218fc69289a9069d1b8608187570dc2121c58f4d3d8cba30844ce875d1a7a2472764c1c30a452c7e1a582471d910a2e056833b099602647928f29073a0c541458b1f03c630843a187650f5238241ce8c210eba))) (q (q (ReplayFast.packedGroup 6 0x1c36191828d15291b7e12e821c8cb319c471546178342067403e80731df117666fb807d0259149615d888087cf0aec3ca43a19e2a1b0a1cec00d000a1f221cbca8d06ad079608c851103c9086e3ae875f12ce25dc5468af684271e1c0718b78841b25dc38041ff8ec61c545d641e58e422bdc4d38cf2823b084c34a8e99041a047410980fb03ca07fc00d81ff1b0e0e741cb85d9117a086c0f4874304a632721cbc5a11b0e3864325821b07ce347479a84971a29086e48e8c7f15e507fe10d85a103fe0e5c2d08d870d2a0e842a08ab31cf21e321d0c3971cf23ca21cbcd8707b622f41cb83a11b5e327412989d6872f3cd412182db082e10dc27d8e3883ff361c45388991cb607a40ff87a1072d086e2d08d871c32192c10d8d1d07420f9e49787650f5207a470443a187b624746d781e90b2e17e4220421b9e6a125c16d41e5841a047410980fb03ca006c1d0865d073a086c0c081e915e61c3477f43a18cba361c579875d1372301c5f58699123a17cc292439d83d23c0c4fb83968437086c73c88a70b8621d210dc899117a0e8443341e59b0e086c3eb859f0cb207a4288852d1b1a1e843d687a30c2e2b0c4dc81ff1d9a1d9c50e8bdd1e362f5434e8899117e07941f386270c5236241ce46598d2a1f5c2cf8669120e23cc418891b114e22f40f486df10ea141434885bb0cb216b4101863d17a519662cc859f1a72161c12985310cb21d143a4874b12ce287438a87a90eba155430d8aa10a5a342420885f717891f5e334832f04ce3394629893d091e34e43eb869084372cec10d8f29133a39e472d499d8b3219a448388f31062229c48e8ac90bf21b7c4478875154e141434885bb0bbe318c71c850b1539086e09d8951065e176459d8669120e23cc41888a7123a086c36f888f1e46141455386910bbe16bc4d08e38841b084c34a8e990426047407d813b0d2a361c10685a11c8e091c129804f086e280c6f4801b121226742a08bd2933b3ca46d289670eba2bec791490998de29ca3b7ce57084b1264347420d823a03ec484801b135626dc2b98f3f133a246c0f4865d133a2bec48388f3106222f4689875d0eca083428789b90f52109434c89330ede3cc24dbc65d1676281c11f847913820d3c085879d136e1e524d5cd870d2a3ce4503859f1355281e59d8d1d0b32172c17d8c8a9213280c4e085d91dc1083618e85990cba2bec3ae87611a26259c3a789b90eee143c6d28a8f152a1a642168111041a17dc69d46df83d2038c4da8cc71a26336411687ad100e143c315898512663cc434c45d98a22344a1d0c51101c6308436f8cd8873f13ec5e0439d8c2a155c258822518d10e5e70488a6823b084c07d813b0d2a0e3c1cb839d003604742d083a109060e7c69584290a823bac55989b3066e10221d0c3a11b0e168434a8f290a822acc3c643a1827632821cfc483098a0cbc4d98541140d047634a8e990239075617d82291cc504761c7839d023a2a14334839f074219d409d8909190a176445f88b9116a206445e806b03d214443e1852d00321eb43b38741087e07547474909871e0e7408e8a85073e0e844844bdf8a22038c1a28e0b0e7d24260f4866902762f7c5fd88bf117222d440c88bd0a222422650c66917f70cbc6b9836697bf21d443384271e092a1644c832f127a396a08ec675150a0472484c52d0f5a1d9c3a0843f11911766484832f0cd214147a78691070a03345c382e506d917162ec85c508692ebe3388a74970b2e140cc4aab896a18765618f0c842718741094a738b42192c1238b1b0936042c07b840d0ad917f60ed80e3136a0f8c10f85fc949b120c51989c917562f7c09784d909c6343c452840718d6375a503c48314660cbc2148d0b13922eac5ef80c509b219cc68788a50c82151420348cb8ce638023c9c5390af51e364128bd30f8619c42438f108dc304644b38ac3194117f63b082890db62fea109c2130bf918064a68af28bfb1a541ed86e1123e1a5435c8ce51cd5170e0ed80e3140d145e5d784a08807041c0d142138d2a0f6c37080fb0d2a084c48d8aab01f6246c300838f072e006c197893d16750f562438dd28427084c07d83d50f26145c30088f3080617f228bc7930ca20e741d0839f116a206445e81e90a22273c27884eb14e608b411285c287ab084c07d8a73045a08943c983d50a2e100e112822d04521944479883115e636043af850f12ee2a7c6fa8cd11df90f5607d8793071e0e5c00d832f07aa100c3c647938ca2304440281e91e791e361cf83a10ca207a42888a4d139e13c427585c38f2633442e187f90fee2b143a087a90f1a26223c9c78311962614361805701ba2c921eac38f127a0f522fec651106233ac3af8af28807100c3c98365127a1bd412989a311f5145e32885c70b322ccc54f87ed0ff21fcc4dc87410eee1ed478d86990d362fb42fe851713122f8e024804308612cce17f8d3287ab0f5448e4a738b8e166454f8a731b792aae7228600949b30745f18ed4936b076c0718a4d07c5084e5998213115a03ec48f89b51186047408c8aaa936b084c456891f124a26d471e887a936b14442138929084616544da8d79071e1d746104d5d9382042c00b42138d2a0f6c10988a90dc2246c07d85110d2a35747228d809abb246c1938d85127621da676cac312f532866b28af6993322946cf4bd18a5a) (ReplayFast.packedGroup 6 0xa0a5a1c4f50b8a222c443881103d214bc3d687a30ece25dc1418c20967721ec43185cf05f6357c3b18715175a189431088770b22165c2f98e6f168621e2565c119158b0c546744aaf8d5232843554a938c6a39f20bac3e30eba1d7c4b38977152619ea079c0f30cc61ac44fd8ce51b3216440ba8891112614144f985330d16223c2dd8423199e17cc4d8cca70d4e0e3c5de41759b32164435886630a0a1a2c2dd82fb1912357a03ac22900ea380a079c0f3027626c444a81751122171c4d88895027603cc0ba889103d22ff443f8acb1a62223c4a88aaf16760cbc199801b0ef2195c562867b05e61fb47468dc112da37bc4494aaf871e0f2c1f1801b0ebe195c5574b3b86ce24f41b2810f1126094c2118d6a95971664445888710220d442cf88930a662b2c4478423197a333c5f785fb0bea104c20884350f061cac4c28dbd044a253c12c81131ad52b2e2cf88930a663a4c2cc84c5090627cc5d584bf1a421a9409781070f0a1de20bac5a1165e34c44a88779090e0ccc6e48e89090e03d406b800d013a05d428184fd176d26c64d881810b9e357c2e085d1122623fc3b287a913a926c60798acb1362361c4fb859f1b7d26c66af87630e2a0bec4d88d3083ff07fc6af4acb97fa03ca4fbc1e913ee0bec6af87610ec61d9436d87770e2a1ea460e8c19151a08ac564c92f12512a3620083ff1c4223ea4fbc8ab05f6357c2cb8c8882eb121c2528e0102ea306a4eac1e90a5a14bc26786c70f3613e24d8c5910c4924be2cb862492331e0c32a8d608443261411040f381e6198c35889de859f259c16742f983d20be245dc6630d621a2c2dd82fb17ca07a43b1871517b91b2e2dd8c828cef1ac44fd41118452255a079c0f31102044444c88c3110222e440c88b5045707a46af85cf05f61d7c4ec8ac5003a251c27884eb0c56194c3c18221867e03741d04111918631fc2e782fb192a2b12079c1e901e6044444a887f062a08841f18c630ebe043c08c894712ee223c2628483045612f46a7867713a90886088889501e621fc44588871022088444886a18b8e11a43af894712ee25544ab8cd10e021a0c07280dd0c03089432a84f1129d11a61cd8399087e0a0c3fc874112aa255c07284688457251c4bb895518fa1a0a110c3910036044444a80f310fe0c544458887102207a409d854f0b422cbc110888f023208ac3fc82830eba1d7c4b3894706b225544ab80e501ba081c35d428397ca10fc5d042218cde13142418a331232140c27e8bb714ea0cdc19a8444822303cc08888ad04420a0c49282290c010a0e45681e90506247c17cc11918c50a0e2d088ad098a120c322892f0e86043c12984bf097a1a844d88428844304ec1c78391003627dc11089250452255c4a587611abd08862d08b2f044201ac00b848701ea0cdc0b98a01175e0e347a1813684570c543b387410db21d341f48957028e0d64179821f050508862d08b2f107e06042628483123213040358c2d14e904460f482f907c61d743af8967128e25dc110811104560c547368987123508ae45488a70baa2b2a088c75d12ce1d943d484c50906044445d8828822313142418a330ebe25dc65d875d12ce2fdc50e88a3113e22a42ea86830cf613a427884eb180e189c6878517086a0444207820504561b2a110c1e907c61d7c4bb8221098a120c5468a330036195c33d867d0b7613a40578516844307a41f1875d12ce2fdc5648e6d120e23cc17d822095932cec4534a8d83d20f8c3af89770eba259c09d84c5090628cc48c84e9151a0d5c08789d509790be61c8801b15920be408c8391003619bc1c78d5f0eba1d7c3b185cf05f62b0c4bb87150cf618a4258850b17250be648388f3114e20c417c4ac9827613142418a33123213a42e2cac91abd0be617c822081e707a42e28cf3112a31fc1f1801b0eba1d7c18e865712ce25dc3808af701e62242679ce3d0b8a07a41f1875f12ee31fc00d8cdd8cae39ca079c1090b42091c6988b2f01e60d2c195879c8b8b0e4463f801a844307a45f2875f128e25dc4ab89551976088411380dd0d861b2c6b086550b8a253c27889d885f30e6c1cc82f91742260466e49198906128428b8cff123210a2675c2291b2933764ab822112ae089c4c4492f99ba24ba66cc22918b932862858c8b8be6378a63fc32912751f5e3eb895498c733741f148b7845a22da5bfcb7f0add306e0d080a9033927be08c89ee97830aec40b8c85070a39241c387ab052a0a6c5e0816f00f202741858e1308b2117447c818d00b93046244851b0979017602e8241007d301e3ae875f12ce25dc1ab862b0e01258e0ed88c3123e38944b183e293ab142c4ea83e2936f26dc1f14bfb8d562fc6285852c89bb0f2c26e4beb862a0c5c4584bdd8c422f562f98cda977b142c689442f977a10ba5bcc3cb06c92cee17d85cf07c21d743af896712ee2b2e5f88af6959334bc3af4a9d864e3742176c2ed06c9137619784dc8f3f1e8c29445198a5a015c3cf8518950b0e4446144dd8d521a3c26e8e5d0d1a16b450345b7954e281a174c5b705d2183a503c4490026306a48ac201122927de331866f11ad27d652180cd14e1275e0478dc91bc239fa4dbce590ebd26ae3f98cb0934f06ac565499d93f622a24ccc7bd0cf91f5e08c89988ab713944fa422b8456156a3c6c10510c51c8660886511225)) (q (ReplayFast.packedGroup 6 0x1fdc62c86d90f5217cc0a2852d021e142c1b386390d5d086e70a88170276090c4fd85a111de34944f18b2f11561eac657833301ae098c1b3809d021e0c2c0a282890e06014c37941fd953a26ac2ff8a73021603dc00b878b13c21e220a4c13b121104de262848313e634c46928a331d262eac4e4850b0d3e1a940978785119e22b445487ab0b8e229422784e910ca27341c08657003504ce07981490266006c49882cf01b208fc2ff834b062604dc461887b123e06161c88968826f03641a5831303d2195c09b839107c61d743b289670e9e1ea457b837510ea0614297413795f61684169413382920364079813b190222b4099813710ca229c44c84f503fa086c61041fd914e0e64079816909ea076c44f88151b9a14bc2dd85cd0b8e16fc3d688a90ece090c2b58bd907d210fc29888ab0c2a18643d38de282d3168459d4137902e19bc15d8381079e297409b830b00e605a415e824111e21eaa0b4c29b06fa3b1c60d4133990222b409d813303f9052634a80f30b8a0e341c7831f003624c4167823f0bfe07a40b4814907c6190c3b087650db61ea4169814502320e8a18fc38f01e604ec64083cd079e226440a88a3113e205c04e809f0266229c08c81e915ae051437e870312ce2b0c370871515ee24d449b835b063e143416686c91a321c9c12d85750af2186a099cc8111320f3c1c784c509060ecc35284bd021e04cc0628d2d094613a422d8d3d10ca30843ae875f12ce25dc1cb45c5907e230c456823f0bfe171443d89631a2627b6698850b0a333a4c5d5438d8d2a03cc1c6801b12620b3c11f85ff03d205a40a4864305a60e4418e83e30eba1d944b387a915ee0e8e43a835589ea14ba169c86715f637342dd8dc519560d2a0a4c1e90cae34940a4416983d2195c4fd814995f60e4418e89ed07c61d743b0876512ce1d3c36d87a915ee0e8c1aa837506e6052460c887505a605a428c4afb90ce278445f42cf9132229c1c8831d059d24c609d88f9898a34c46928e9319bd0e36079866f1902226440a88a3113e07f4453838110ca076c71284f50dfa1bfc36d8967158625dc3b087a5126e1a0c1f489311a310e0640b82bb190a2bec47c8bc10fd62c9c12080791e2e06841c08ab9057907f61ed8c81098a205c241866f03fa34b4251845b11f221944f385090a363ae426f8bab1d260e3431e8a1715662cea1c6c641071a161414a860e91f3205c15d8c851d8e111414d824100f20e0c15e8f1702de3bc20fecc81098a04ec40b84830cde2bec43281fd17160434452803b13ce23e404b851d0d5e183c5af8b3a91f304340198483114a2ca4099809d18220c2c47c84570a112e2e3378337018e0e1a59dc9e111512ca6241866f06060a54594810d0266090445280331822142423082c096530cdc7a24afb8576321470643b3898a1c1c32284290b421fea1b0c07915920ecc48a851d026229241b5826708520d82564c33317152a363a08e8e935708fc58d496995ee25a457d49658eca13d45e749098cde0cbc1e58d7314e10b3e1678af691770e446314709862e07a44bf8b250e7e1ea429784ed0a310ece047830b19650de617b82ff0765082e18b87ed0ff21d3c3b3874107d20cf417f86e913121c241058209131e0de423e816a8fcb195c4bf89810e011e7e07184f51cb21e7a365c97f0e3a272c4a584f109d626aa2d1c3170cae0f8c3ae875f0e9e251c4bb837306ea25fc4ac8a3f0cf608242d180b909a603943f245c5871e0e4400d866f06522ca45c48ec487bf104c02a842e85071d8414140f381e61b2c0f486b107be109c4b2890916762a3445d854f0b892a3644a887f09ea038c4fbc52f1cb21e8a2e2c2fb07d21d843b286db0eee1ea42e289f7151a3064499891f125222b42e08931084636243c18e210ed61052484c3df027603cc3658965084e1ac454e890916762b2435888ba92cb109c35884c51a4a2cec45d8ac8919f0c9c7628b1e8d9727cc1ef80f30276109c4fd864712a21644467866312ca1b2c431888f1126224443f85330846038c4d885f3199e34442bd855319961f1a4d8c66313611b2e0f482fb1abe1d8c38a86ca92cb198c32389fb0d2a0c9c54e8ec51636376c13986411bda16bc4b28dcf0b66148435348cf81e60f7c4fd84271676233c564c895112227862e38dcc919f27ec45dc2fb1abe1d8c38a85c5124a172c56445c589ea17123b7c3450e7a256c6cb471d947e26044bf46cb8e3a336a1efc8cf177a076c5ee83df0d96220444c82fb1cc6075410f88bf086e395445d46cb97ba076c365888f159621fa365c1db0d62198c17d8d5f0eca1ea4297852d19b613a428585f30d1638ec36543df8d62198c67286470ede27ec2c883df110222f446088bf05f614cc2118bd519c10f7e00d8391063a0f7c4f0888e87bf006c1c882fb07be379448d4bdd8276296a5dec8cf0d6203cc09d886310ce0bec0f48a5b10ea04641ef876f10ca357c63187651c761ea45f8476f8d62198c3b78ca287bf0f7c00d4b23862a2c8a52dc4c514b6168474987fa97270c546734b438232339a467c0f303d22cec5a188951186357c3b087650db61ea45c988ad01c6389448f84c50906233a5c9cd5f0ec61c543b086db0eba259c461813b175a24942d08e47048e34c4129891f023238941ac80d906260d2a5a1c4f50b8a2d0c44042838fe6) (ReplayFast.packedGroup 6 0x2f3c39f41858d62198c34741498d6221dc43c8ed70a6626c42f98ccf1a2215ec2a9844b0f8d01b618b81e91062241c43a80e300da0cfa097c66309b9035e121843680cf009407986950d62362c037813b14b6035c0f48beb0036198c033812f01c60cfc39f894b0f521d84579838f17f504be0f4828310cd019e45e806710e9035e35886631cc2397c34785df03d213ec72a8477159638e2037c0a70d2a1ac46c5806f0036205444f886503b6035c4fd84271b3227cc45488ab0b22229c2998423136217cc6678ce10af617242de82f705fe1f143d38e0a81af1a543588d8b014e219409d8a5b1132229c18e8184814f1ac4331823f194610941a7406f8d62198c6408e611cbe1a3c2ef839e80db272c4a582f70e121d8460b40678722170a021c4911be101063cb87c719f90096079813b004a0104037801b062e029c4a88d870086247c0f48067084e21ec49480e319ce043c06b8925164a04bc1c7806c81af20fc12185a11baa05a461580d706ce0e3c531830b0bf9035e31e83331566110a033c1e9107a20fc47f83170276060406b89250b32019c5798d130eba1d7c3b087650a1a144c3a78947143a1b6c3d4833d12fe3624297822501ba1b14360879b06ea13e43138d0080cf07a441e88ff12260c5c1c78393072a086c494812f01ba052403386c9041603946be420b8846166439b873f19f61c5c3d485f51c4210444ea41498846043c09f836b1452094c7168772825f0c5c4bf8ce70e6e043c4b68def06d5035e2d080d701ea03aa021c13b003603cc154865703d2010c06c80e501ba04bc071842710da2034438887510f2168c76b859707260e540a48cbd0416153c12185a11a4a28fc6e389e309d213c42528b11083a386c2bf412f81e60aa400d813b12a2010c06e80e503d2195c18b8181025e0d84106814915e6168c3b086db1839052632b81e9041a0c5c1b08d87071e0e4c1ca821b02920de417c420d9832242c10687a286f301140248047107235ac41a436191ee303c5d242f983d2195c1058a3f0cf61c046a384f109d634644918c3307d2165c21180570ec21ddc218421b8b3e07f6133893d0c7a162a0a4c831120e23cc48e891b18ba2ccc756404383d2195c18b89cb12fe1c7459287370e7e252c27884eb0086303c3d487610fe6306460b8cb0825f090c2d08b2f195e013c0a480d7848616846ea8b2f1a4a03ac0b48caf13c60ccc06b801315262b74131864109fa0274252830b00e6158416040a7804a01bc00d8317008213144f98d311a4a3a4c4e48bab021e04bc28586a50f0a029c48988ff107a249400b81e91a26019c00c852d07260e5454687ac814f27cc6988e9317561a943c2850b098a27240978483003603cc1ed813b0cae029c0f489cf09d213d4452878a814f27cc6988e9317561a943c284c5090628cc692851709d21c7406c83611ba501be02080f3027619bc19783cb14e235cc1e58785065e24f426284831a4a36ec5b8854c8083009407982a91262010400d8beb043622d440c88b91186325445e81e903fa168c07180e501ba0e4c1ca820b147e351c33d84f109d610d468c89e90dca0fa4037876300ae029a10dc39105f207a410d42f985f2247a141c1191175086e1c88c63008a046448388f30b45010601280410cde0dbc49880f30d2a07a410d837901c6039406e887b10da2034438887510ee219c2e383150232318c234875f128e25dc19e8d470e021804341421b9b0e0e3410d886701c60a0a1c6c5a1048605a45af85410b1638044d0804f083a285a10dc1e90436038c07280dd10da203443888751dae21e408c8d050b2e31dc0338aa2870318fc31d8b3686f3086c40c88b910ce230c45f88bd09ea171c3cf89b713b2144c1bc428383d2086c43388c309ea27da10dc31505062d0c48f40418cde24c401280f307b604ec15d821b06b60e040208005048201e478b831f071a002c14d82bd0616297446e809c871b090403c8f17000a1064281805d10a6068c3e5809c808307a43e1879d07fa1d6c02080170232318c350878887030d6c15d82430b4237540b480eb0116024c224820109fa05dc0ce435b866e1232033c2ff00cd0c7e27e8e3085a701e401f8b9905360af210dc10704350b3e2518ea709410a0e0f483151726255459280450232252c036890711e60a0a10dc1e901b203d43ce87d70f8507f60f4833f0e6e252c4b38761159a0f8c60b8391116a22e436588c282d317745a541498cae168406c80f512fe03ac09bc94b132e02ba099c95510cd03ae1218b2f081a38da012c0f3027604cc09b89511b0e052400d81fd115a229c32b81e901d600942138865115613d40b48dcd084614bc2dd85c70f4a22a43bb82431dee15c2075c81707b60e3c53183e306161d7c3b089770eee1c04454824313f6168447782891b8622aa012c1e90cae0f6c10d80eb07c6344c3af851312ee1c0445489fb11de009445582f70bf6165c22040eb8cae086c70a81e9113e20541c98395004a22a438085c70b322ccc3fb8c590f5217cc297852d09d213c428587a70d5e1ab42fa86351746190c2c388aa804b38540c08817114620541ed813b048627ec2d088ef1a4a278c59788ab0f5632bc2cb8423016a0ccc06b826306ce0274087809f06161ba414486f900a603ac012842e843707a41ed821b11521c042e385990ff2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac43c883b04762d5418781f107ea1adc49486990ff21d046ef83431246087c2a285a1015e15b4220845d0bdd08ee19a83f11d6607c412e829d16da1834178411f89960edc4df8eb3061e387405f8393083e115401b8b4c818f242443c872f1262031c086895f125213d42658795066a036441d86c1124608ec1bc8545023e1902360c72f1156171c34187f90e822554360495f85520dbc3508bb29263242443c82a906de0364080803b10ba24c44948bb3126b1adc473811d0d6224aa498c1dd09ea0e4c48e870311eb1cbc4558e590fae1bfc4608145076a0cbc57740c781e22174381890910f20314063833705520dbc06c88f5125624c449486b7176524c639788ab0f0e1fe43a0895514be2302484c10701ea0f9a217c2bb10763cbc28184fd0f2a37fc03c842e920b0aec0ce840318e123c6039807900fa26fc477c7950d8a321217cc483098e1282036c06d05f1159e2b3897491bb239c467c11d0d3624aa465c65509d619e23c9c6930bc21e4a45dc9fb12451e7e2d089228a33146469847938cce19946ff475b8cae194446a83bb12551cbe4e08a1b0f2a0914158c10b069d0a8e15882dd05450efe1fd83f5077e2d521bcc485092a0de2384c8e7023a24ac1cf869a8e071a7447346f98662097c7348ea48de7048c1998edd1d491b9e1ba89930cf5100e03c84028dcb1ad435546e1884a067a365c66d0cd637fa362c6730ce237fa360ca8111811a8635b818501591a7608e806712551a6e033885c86f318ec2438b7f081504f618a895506f204f473a451b916e3522272c5c71e3d0c6e06e831a8917122425d851b0159072627281c8824b122c09284be8d3313d45a4469187f60fcc0fc89be89bb374c251800709b9185e5b387ff12ee1e1a2e9c47f08fa30ec69d85d28b5305dc0d0861700f2285a16ac2d500462a541ba86990b52082405c872e8c5f0b5401183a5151e369454a8699016e081c5dd44ef865a03dc58f41df9a8e13bc27b89e91962077a313c66b18c118662b188848c03112400a800b0026101c205849e8bff33dc50345fd80ce27cc49045e58a0a0e8e4ef86930c6e199c33284a5120a002c20f437980462622021c695098a238c6fe88e71b0e213c41186430d720de4472854117a6176c0218a5319f2107424b849b18d61fc42a188c686f31a542628d870c86238c6fe88e70d722864427835b0e9a1b643a083790bca16ec348848f074631121bccdfd11ce1a54427882111be087c11285fd11660c540f28119075a0eac1ac814706f117f613382e3050117966fe88e70a2216642fe8c650bca17cc463858d04ce150a2fec5990c56189c31483410aae1ec43dc8ac30f5212c409e852c8bcb166463285f30b1a161c298863d0a8e155c3d887b913721ea434d852d071e07741c2838710d60b940bb85b68bbb36f44af862f1625172631f847b15ea0da22e2c65d1879170e0958a708b4717942ee8bbe8af329346954575871e319a0a3c05703ce051a2b7c0e31c4905962898165096a269437345638bbe3a022b0c11915861b8467d8ea10969154e1a480cb068d152e0ee8d7a8a873134459450d8ce2232a273cc930d011376018820a891b19bc1c282e90d5111a615d88468753144425a41b387520dd40d9869a87c317d43c941d389de0f841f181d31961112e18b8986888326fc5c3442f85360c141614425903a0a5472844198576093c08387ae879f16845b543b38c6a18dc3328c291a96178425280cb0add0e9e282869285430a841c243a381c61414435439f8996328a1bcca9704b50b561d3837305aa1a62128c6930d1e199c5ce40cb86f2227401c821f0196090c11987af01e203d4435884f11ca03641288499098a238c0ee89e111d22f7c130c4ad1c510946472859918a6239c10888e90b8e317453f8da28423328c4758e991dd9032e01c888504c221ac10882370f5e032c06380f10192213c4fd839f07461684692849b04a10e8e31a8543054a3cb4151439f843e03641bc889d0072084411b87af019603c442785a113f60324063888504c221ac692849b0932094431a856307161a4446387df11d1094632085690b761a146e688e8842322141308379113a00e410f82510022084408680d911ca02644738e030f761d041a18315062e22cc4638901015909861bc889d0072036410f80f50f5e08dc472839f118e0c5c1a1873d12b6380c13088e6873f0e7c47485cb074629fc1a243a38b22164c737882511cd0e7e33a806a872f10ec22385ec87271314687438d8ce205ea1bcc0f71dc50d6e28884a90f5a1e5c6c38f091bfa14b447381d703ce0de41ad84b086f3201c3dd882111b618a431684d10d2e17cc69a844d08a20de42aa854b11c90de62c885991da2161a1adc5110f5a14b46fe88e703ce075c78484a91b0e201c3be882111b604640a088b304360e3c74b835b089a1504219859911c90d8608380f50f5d0d6e403877d0d3a3a5c2f9844d0b0e164421942f999763582127c0f506b508f612f8ef2844f047435b8884844319a4333817e841b132c6e9420b9c5e05720dbc24f047a102a097c48509fa04ba0a4c1bf026904be33684e681e70f2c1da892d023a23a2037c1b7105101b611082271a91019e01286b10d2a03cc6c5806f00ce27ec2138d9913e607a42c8812f00360c5c036814901c60614274833f03b7) (ReplayFast.packedGroup 6 0x8ee05284e91aaa24ac2148bab1e1224720d4c8e71b522bb209bc1a90e5e22ac063885d026e02b433788e7014a13a448788fb107620e41db805f00c2230452e8dcb1246171c2cc868316121fe411d82ff05ee1d9c3a088791922232211dc2bb1dd106a6063885d1b9604dc0d4872f1156031c42e80ad0cde239c05284e91246171c34187f90fea1fdc3b387410e2a1ea421f823b045a1664584861b05e60bdc2f98289056a0cfc06c842f8a5e149c0e8850b02c2190c35342b58cde1cbc455890f11f620e418a898511821b241e585c3162e069426c8e9c84771cbc11d88aa83531cbc15a88aa826f1cbc4558675018e21740d48137056b087c12189230477171c34e41378612029441d82c7026e0afc2318509052a1b1426f8eb315822e6c3ea8e69137d06a618480c710ba19d4052883b08c21b140d481370a12279c26f85e915820b7c6a287d5102504de18481f502aa04dc2a58b8483530294230883b056a090c12082330bd2204c3ca812d13cd031e38180c7014a13a411d81a912521ad44958b610fee1ea405284e90852149c784850b1756247211dc0c7014a13a439788ab0d6e1ad4494892b1cb21c745b086ff11aa1fe43a089551182297c087814503ba071443c422b876a11d20d4c72f1156038c11540c78e0627cc48e80c7125208ec43c81dd0e5e22ac071813b0fae230470388d5062e06a211dc0c712521414052422b8a0a21e2063c7030e5e22ac05284e9018e21e409ec0e303ba27da063c9f3123a029427488fb1072140c27e80c71126173c34187f90bfe1d044958c4b0d9611542c88ddd0c563a6a063c72f11560294274890f11f620ec41c8ae911820c5408c80c70fda1fe43fb89670e821b643d48e6d06b20cf40a3852f0a4e06e416b813c818f13a451f868311aa16ec21740a5845624a424688d50cae1a6c49187010b6e239c06380a510ba166c11d88fb107620e44f08d3310f20bcc2ff8b6912551a6e11d89fa8b6f0294467448d814a217438180c7014a217411589290e5e22ac2cd848d10f213d407181dd11e912363ad822b125208ec06385b71126173c34d848d0e121b0422f88ee8eb7031c052885d0e5e22ac2cd838f076a0eec4608e7912551c2619a848d1c92117c36282a11bfd1a6e1158929018e029411d885d0b6e224c2e7859b11f620ec41c81a1034605cc0fb881d137e123436087f10f2a0a7447e869a8d83173c39788ab083a248c114869d8b321772246c0a510ba08ac49480c70b3608ec47d883910a6123434dc92b0bfe2a7a2dbc83b120a07bc0fb8945137e0fca2a5c2bb107623c211dc22b1252029442e823b0d6a24ac063859b0a22152c43c865111f620e42db867b0bff19443f689b918b61fdc3d485111e1214b427884eb03ce075c69a45b78b76171c2e789230ee2224a11dc0a511b908ae49a872f1156029442e80c70d3a239c115887901c60d0c46a83170476166a29fc09713ad08ae11585e4814b031c69684cb094e2e8c250863f090a14fc05680a51252047c523868b1bba16b42ff40a58e5e22ac29f88e70b6e230408e80c70996129c20789911a5a166c48788fb10722744105859100a610cc3b9877d0eea1ddc4b38ac30ece1d044bb87d3126e10fc4b5895712aa351c04480a50f9a180c5d086228b6f132c42b80c7099614fc47384a112ea047c49480ad0c7e171c2278ea5076e3a7c43c453f818e132c250847b0c7e166c4ba8d5513a2047c49589290a7e16dc3f68d7f0f3d16de2888ac3137212c45808b668a7f031c39788ab099612844ba811f12523554495865113a2164423d84a7081e2644696890f11f62304105831500a600c43ca820508661dcc3ba898f12ee351c6bf853f1ac1115639788ab130e22ea220c9d30a5d0ede03083b706663a921f3c5b70bbe26ba1bcc6c906f227a21aac1e306a90546759815114550ede41d805f00c21e54531878486f322dc600430d831a109212ec3fb07ea0c344df413781da03e41f3411f8d6e1ac405640c7823e2474262872f1156031c46a831701b204dc473833f12961fcc694891d098a24ac32e88571d321c044944137923a036408e892b0d3603f443c872f115625fc4a5876118423b0c1c888c0823f031c46a80d90e5e22ac08f8923026e1f9449441378e5e22ac06388d5062e036409b88790e1208ee35b81a912ea21720d4c72f115607743eb833f11821cfc56c87a9028a14b4087850b0a2228ac49583c116a504de39788ab018e235418b80d901fa217419f87370e7e26e43d4869d11ce1adc130851117b614b41c781a8823f031c46a80d91b96217408f8879020e03d43ca813712521c0c115c6b70f261a3a09bc72f11560c5c32b8137067d047e42e81dd0e06064c49484f50f7a2cb2063c23b11821cbc45580c711260974494811f10ba243c47d88390456239c52f80c51c2e0ed419783790f2a041c01d8ac707260b940668b1c86f30ed43c2423b8e5e22ac063889304ba24a42e7811f10ba036448788fb10722554115823b1296239c43c87f3020e03d454f867b0f2a24ac3ad83350d6a123212ec11f10ba0d0c381411f818e224c06c872f115603f4078810110f20974460823b023e24a21a1c6690d6e1a3a11dcf130d31047e39788ab11820c543ca883b073e02b408f823a84bb04040788795066a097c5bc8e17015908ee19a88930e5e)) (q (ReplayFast.packedGroup 6 0x1412e4567800a159a370c0050dc106de00281b68b5300142d44425800a1092421c0051d550b2e00282ca8d23001434840eb800a03aa41fc00514e5145e00285169077001464c4793800a1e4a41cc00512191fae00287ea8d8300143604837800a2cc2419c0051d651b8e00286e28c1f0014307482d800a3b12001c0050005209e002888c904b00145b44823800a2ae240ec00516b9206e0028b58902f00145a84813800a3762405c005167920160028a2082a700140a947f1800a2b823f2c00510391f560028c6a8f3f0014567458d800a16323bfc005142d1c4600289448e0b00143f84407800a101a206c0050819110e0028442888b0014222440b800a102a182c005060910e600284388ae7001453c4561800a289a292c00514c511260028a5c873b001452a42d5800a28b213cc0050efd05960028a4e813b00145094095800a1c42049c005137d022e002809c80db00145aa405196ae04ac5c1404f91621494433404d8a2a3054294404b8c86170a012c0e31959003e2628c6d097d0036328806c800b0034002800f00961f241ce87af004a01346948780804b003c00680050096013c012835100a2022c34a8dfd1a561e72045c0950c86003c006800500961f241ce87af009e16843c485330b2200943c0808b05aa1e7408c8c77084609e45578d4d04ae09542b08017071e0eec37e87731bce006c514878b00aa0774712816501b62e7a045c08b0cd619b4224404b8996003c002800d009a1e04694804a809b003c002800d009e024c028804d0d2a37f4382879c812b003c0068005012a312c3c0804f1bfa34c43ce4095801e00140068572809f003c002800d012a014402785410b3e12742d98611189615ce3d789d1073a1f22174c57305d107f62b98be8814b07f4052421b84360292383c70701491e566fc80a485df0bbc05245af8ae616ba3c9ce3301491d6e49e80a48eab386405240e181c20292397cb9501491c2e52580a48e133bac0524703904a0292365c5731e450b7e2b982de85c70b8c052448f891e0292362ccf901491b0675f80a484d309a4052469d9972029234dce8d014919f675b80a48c2f3a14052460f9d7a02922c7c58f0149026604c80a48c1b314c052460b90e60292303c70b014918166bb80a4897312e405245ff993a0292068c0d10149179659580a4884f109c05245c397a602922dbca530149167e69c80a48b3b3394052459b9aae02922c6cab10149162e5ec80a48b132ea40524587955a0292135c26b0149099613280a48b0b182c05245518c0a02922a6c5850149152e30380a48a931524052426784ce02922a3c59d014915062cf80a48a7b15cc3ea451f8ae6183a26fc58d014912ae2c480a4893b162c05244938b0e0292246c5730c1911d62b9854c88ab151c052442f8a820292214c57308510ad64ed80a484f309e441b8599001e00140068dfd08461e0435a842e84f3003c002800d04f202946fe87810b42312a13cc051009e3272045c00f000a003415a87af073a202c025c0930116012c02684cb14b209e21cec00f000a00341a6c11d00ce1e0215ac43b01260d342908833001e10f404a82b5073a115435a89fb19ca20dc052860f08461a9c331883f0b3210be4fd88370b8e33940528025009e012c2b087b10f9e10bc6cb4455812a014402788430c2237f422a42b5887a10ec04a8051009e355430882b508ab34e441d434d869a0ede35a89f2869b10ec04980510a462eaa188c3bb0cde1aa215ac8430126014402685231bfa0d34419428786120fda0c1c1e70a79026e0728c86804b206c0078005001a0a1c0128781078236e2012c0250136197414382b5102e0c5c40d804f001e0014026800d0d6e27cc1b58833071e144453b8807100a1d043aa87a906ea37f429683111076060c06c89db0bca1e2a188c33f102d0a1e40d82870d2a3c2a143c00f000a00343c08025000a003c00687af0d62019c4ba880a804b20fc01282b5102e0b54419882310360134027836b0782210c1c7809b062e195c0258827105a003c002800d0c2e29dc288878b100e1ffc4028a590eaa25dc38c87a9073a0dd433d867d09a6114405e84b108fe31540eb852c804b003c002800d023a1e04143802507390a1e41f809b07b6195c40d80950116013c02583b70fea1c5417780a508aa20dc2d08287050a090c1884455809e012c2c98c5d0b8e10be10f8b4504fd0ede025800f000a01340068b2d14b21e2a16ac051009a13144e442b59036001461a8dd08137206c04a80930116013c026809b168108ee34883f5061e26fa0d4c66f0d521aac0d48abf070a0e0c19b855a8353004419a855b070d04de32e862e818f197416a40a5818e21740528929023f047c4ba40ff892e12740b040a5814a031c6e5885c814b031c42e84cb014a031c42e872f115613a409b88d50e3a036451f87f90e82256418b89230fe61fd438a85c70b32186c2f987f70f521ddc32b81a909263aec07f41a9818e21744e88599014a13a444484a30906247478481a91256014c21741a98a4e10c421984ab0aa2265209bc1370352029427488930b9e1a0c3fb87a90fea1c54063885d0476239c5d68dcb124508ee26580a509fa355411d8d69039a148a0d4c0a509d2224c2e786830fee1ea43fc8767018e217443c81a91aaa132c11d842909b2148c0e689c90a3d) (ReplayFast.packedGroup 6 0x21840f480cb069a121c25284a10c86361c0a2817b07ce3a8c44b81ff124d05ee08e83370666006c14188c4828b10ec223841f085e170a065c92d0a0a34b406540d7954a1a146c385e48197361c38140a1823a24b40f480d9095a041c07a87810a92017431f8485092a0f9c44b8dad14d2291202ec11d03d21c2446e801b118a0a0c1c8892107c613143b087650db6238200ec05d008602b408e886103d2240c48b84290142165c06582fb1abe110400e875f0ec21d8c3b28a1d0eee1c543d48e030c4a14b42e885c10a16133c3c18bab0ed6248420a89c481970474496859710c207a448189171b56032c22083e909d21d8c3b287150f521894311852d0b7611442fa84cf192e1b1c00d879b1396038c27c40cb8852047443081e905fe0bdc06589270b421d442f18a5101ae3cd44d78531081e380443e84cd09f60b6c00d8317028a24842628578828b038c2cb842319ce388468881170eee17d46db8c2681970bdc17f8597085221840f489031082245c2a785330196089411680d51242108c634817b028a1e843d687a3158633ec3a08a1d166a185418d885682f714cc2de85f5199d03563c78d2a8197165c06585bd180217d45c040cb8a660bdc17f859703d2240c42080cb10fa141406a80d91a5a248421181450f421e8c4b68a1d16e90516296852f0f4e11342288bee81ab0bdc17f81e9068a1cfc39e894b15b21ea44ad8761028a14b42978af3036a133c1458c2681970bdc17f81e901c626d41a2873f15b21ea44d3852f126613b461340a180ba19d435c407f89e214ba02ec043023a01744fd892680bb010c08e80ad10c2017408e84650bfa01fc00d82e110fa075444b8e611cba1a3c2ef8e6480ff108c2ca81e91206210448b83171b1621f4071897f1396339c39b873f0e7a0bfc17b811702262b0c3d4895b166a24cc1bc405d8086047405688610bfa108c299859503d2240c48b892d197a278443e805d0036195c1418647156a31743808bef044a1fb4208896d12450176021811d125a108c2998595015a21844818841122e171c2ee8229112e0aec127834d020e01e45f7840f0822017405084e90401010e03f88eb0d7202b402180ab93e63bb203fc8eb015a01fc334801b0156032c472844b0e7a256c70180438c1a010c2ce40cb8cce199470083b2815702b403f86690036035433380aa80ff23ac056884f00fe006c18b865d01aa14140bd8483098a29f428b8d2501b2239419f87370196289446e417b8a0a213c47181c71a4a23940e480d9094233dc31f83e7110a05ec22541c991c6213c18b817b067d071e47180431bfa167206ac8eb109e21ac07181c7098a076c06a88e2838f213c071831711d63494472833f0e6e07244718483038d07260718317067e1cfc3d481dd1c11071e475865d144a1832065c65d1166150c1d288e30906228203fc0ad11d6213c065863f066e0cd419787af1166072443580e303b6071c45288851a96177c03f41db898a238c1ad86d91c49072628282e10086145a065c675015a23ac06581c90a0a0b84021806b0a2d07260e480cb06de23ac056886b03b6221430c85e30bce13ec5d9804318e9076e056884f01c623ac0e384c511c637f41ad874113660d14217893c839323ac056807f110a26bc43581c7098a010c471868b1bfa123a0e3c0ad109e23ac69288e50452071c74c88e2838f038c1a2817b8e820d6a03fc9af00fd032e47580ad109e11ec24188e3019621ac071851103ba32d408c80d5916637f421340cb91d6120c4718511015a11ec31d86750a0a0b8464b8043040601ac1b084a7081e361c3f78541092502ae05688850156006c28288eb109e18644d786930c7218dc3328c29008601f425080cb01ea2b7c16282dd15ba03540ed819f15b607240e3817a83b723ac7648561037e05ee25e836d0a86238a06ac221011602c40cf40ab8a0a19d420c8c970b52158a03fc8eb015a325c730850109f6352c02187e31a4a01fc6ba82c3019600d40558337066a1eba055c659071a03546e9407f815a23ac7308043192e13ec28087e31a9613a4427886b03ba038c03f81db0cd20d0451c831311660e141e4892880ff1f8c334821f15aa02ac3f3807f1dbe001c251863f02f524f611488e484030aec127865f069a080403c816f034124de0858c2e860b0c1415e493583de1f943888e4a92631ad41e083f892571a6c7378d3101a32794068859e92530c2c181808a829f20cc131814f1455248e299859707c22f242bd878305b22c12415c5bb12910bae1fd87e505d627aa317c3170cae28fc38e882b0fda259c3a789b90c5d027660d809d033924760918a70921f040c1a5490d86663932484c1f91e9124161978b7891fb165c2e7826c91f70c1438882b302de1b821a4ca0d0206132c1a4834f0c7e0cac47ac2cb094506de24381b713c523c63348d9b076a2b041fa8823860e208a477c2cb168d239e2b982d4877b18fc41981f9077a0b5246ec5490662190246ac4291811233e049838691830fac611806c9177049c04543d987b21efa455c0570861224e2628d311d26272236fcac312da310214ec335053a1b7a446c01105320aec0bd487981c63c4c3c345eb855217aa439c06d07e12176241864090af34ec2aa43bf8126022c3e583f0800b00141df423b800a08ea0a8c00502a10c36002830c84bb))) (q (q (ReplayFast.packedGroup 6 0x962ea85428003153c35b8bc30a6a22bc182830d112e0b1c43e81e3019610a422c88c50002248446a89c913362184087850b1b1a0092000c8c503c6166421180010e6e1cfc561896d0e2e1ea44d1842d0a5e1136129840f09d2172424f40018a6a22bc48188410a66156421181e300020f9c289852d0f421eb4561895308050006211853303c6166417f8b65088233843ae84f309da17d44b681d5089a394c00088b68ab30bdc65f4459885214d445781e30a9e240c420835108b224842118559161e341417f82f707cd156629985990e6e1cfc39e894b12da2b6438b895b0ec224e42ac8c91087e088436e856f00b228a222cc7fb084b27244cd848b0959032e29a88af178621f40f183050132109c43088c501c6032c4aa848311d90c3629a88af175a172c3e88a1d19d61832182c64300850b1e5528145090a3092140c2671c2d04b618485a104860afc140853d0b1502ce15d80b3087a111c14d812d0f0201e412083048167158447d8425061a02cc55e867302ee1b8403980790efe233a059c2bb00fa067c0b9816f0f0200e4488802d058e0a5422c80b3011510962b082bb0cbe10940c7817312ba24d22b0c50309fa2af22a6cbc30a9311947138e670d1d150e11485dc89ff13fc76c453f8ae62d6c40545359382286c6d982b10f01145e28b88e681db03e407687808a2f0cc4199878089f313ac16d44e19516270c5eb42a38b262aea0dec32907e60fd403687cb037a19c41c18a0314360a8a26ec3c500d90e561ca8c8e82a73ce40a944cf8876111c2f444bd89f20b143cc44b99aa2124a257c657130502563378094813b19cc0bb809c895b04a42914495864e1902247c76b03a911be2ef8be685f30be44c8820a88db019c44b446b88461c5c38c8a29096612d402a847f0a261b0c0e3401d803a2462226c01d1245003600e800c886b00742e941df803a077a0e9c01d03a5106600e894e8807007466343e7803a23221f2c01d0a690ece00e8940874f00746ce438d803a37d21c4c01d1a050de600e8e1086db00746584369803a356a1adc01d1a190d1600e8d60863f00744c442e1803a2e8205ec01d01790b7600e8388836300740d842db803a27a2162c01d0d790a2e00e87688507007421a424f803a1b32118c01d0dd1022600e80888443007436b41d5803a1e0a0e3c01d0d9106d63aa826715ce361a086c1810219062e33286671c0218d42d085690d0a27ea0c3ca1b0f5d035e1238a04808317ec17a8622803b061c11081b50c8e035c483885508da11ac00e81c7096a046445c80411146244c0ea8c6f107e165448540d788da11ac0c38907003a088442a81b50c8e071c25a8913031610c40a08c1903aa035c3d041b5803a06d44894221830e241c02088a308da11ac265810313a2159c2c8822108f61e446b38c8c8443040c26584dd13522c6a0c3c4c5003a244c0da864a814f1364270849e8143120c639401d8142237c624801c8143007408e89170d62019c5788854803b241c1108231030e242c29980a112da1f3c00e88a308da11bc6fe89170cc61ac4053839f111621545d68de311be1b8c45c41878b42366448b811d030d08c62cb822081af11b423580d68443088448b86b10b39088608e859d0d6e237a101c6570dcd012e35a804a836719740d94201808e3b920dac1b50a8107fe1e8853e808719d402141db8486162a0c5c46d08de1dcc3bb89b90f4a37ac0c58c18808300742a080411226010e6cc8a610085010600e804110aa16740eac6750a8211b42358e6f1a62241c0e384b5021e046445c826706d2072631e849c838f2b0c4d287a110023064390818b83d2245c35a88de8083026400ec01d0082372c4854041808211bc23585330b8e164c667401d90aa062c46f80670039062e020818b036b11bc23585910b42242c062c5c70189062e6988c4b120e37f448b418794c2237a06bcac312da12bc31680a0818b14cc667404180821e844b68ac312260314236846b030e131448384af0c5a035a0c3c6450b22028429985a11215035e58380a08083244c062846d0a4e13a402080d7062e3cac00d404188da149c274846f08d61cfc3a087170b2e01044838ef70725035e23685271832031406b80d51215035e27480d710e2061c19f40d788da11bc79588cd1b160e9c32e85bb0b26319206ac9fb018b1adc358801c8163255419e802304610286235846f0af5007600e80430cea1ae42ce405d898a1832021c01d008604740568861125a0174050892103d2362c05840a1823a12a42fe405d80860474496801d015a21840f480a110fa038c0658483098a2a9402e80d7124e07546d5818b069a06d432080d51ba6153406284bd0a1614b43d684b90e82255446241b5890603246e9418b81c607a445284e90a0213ec3448abd0d8a0c4c19f873f12961b543b0818b17ca019417987e881af04742628aa50906151c217885d01ae1e04452841d0d1216da06bc11d10c207a419983370192231400d8d2d14a20e4427483e5112d032e08e886103d22484058c87d01c61f5c21388c48143010c08e892d003a02b44308505014234b406b80cb000e00240da892703fe36ac4d785df00f20514201831f03422adc0b882cb122a023c0588b8c836b151c217841d1b0e05ee24985c30b5a16da0a2c9af154e2582065c11d125a141469680d71242) (ReplayFast.packedGroup 6 0xcc45fe887f044e1ad444b8651026222442e385991a66177462c82f3043e17e43974131844e1ad420f8333085213142418d3113922eac0988523088e138c05384db059e07c415b441f8a8e39bc3aa4331800622540d8886309ea077429787a11372109c0018895044e1ad444b8651066610a46838c02844f089c4428003112a06c44fd88910b8e27cc2ce8bf3112e1fc44128dcd10c50c2e2a385b6844f0c2c0d8400383620ef4001887f14363cec4e0810b0ef1000e33a8227000622042ce83311d22225a001c675044e107c431859d0006206c6628883071e0e7444b8a610b2213842dd868d1c0a19943338bb6883f19d4113841f13e6223a20fc1b101c62c8a1f1c18b0aca28ba1eec1b1077b0c2c442437787821b9435686390cd60bb428f41b18362211a113c895044e36aa0d8c09913a216442d0889106ee225c4ba8d551b56190c44285c7036218a432983dd0b8e14cc6908483111e108c5f7840f08220ef21eec88501fa113c43143bd910e204425184a7090613a44478b090846156417f87a7191906c62e38533110e20443808c5916661fe43f987f70bf617d43b387130f6a1ea4272840f082610440d884a3094e120c274888f0f4e149a0d8c81101b203f443181e309ea06c41f14377813227442d088911d26164408e88850bf22fcc2648a35112a171c3288d2318c90dc63418b090fda0bfc4b682f707c20b6a1afc5970846156466785f50f4d0cce35a8bf3112d0cc64f98bf2861704742364269895237f4134430386060dd426984d709cd0c0e3a9874f0dd61fb4268868085df13d43de42d5878233020a4c63f090e120c0a48366839f111c28f41c194ca33720bec5c105b5057e2f085db002504ae12c872b050503be31f82d481db205444f803b0132132c6e589d1023a22a42c888af0a66108c1cf8559115a171c5f7844f199e103c20888650bea03f425384a309d218fc23d8c8d1d4a027c3d3407786e218ac1bb4071807202b201dc03b098e00ec0778ad304ce01dc03880ed007607040958af909122c64291412b807603bc569842904cd03be038803b02560d7c71a8b5681db01c401d812b02be2e0c0308b5715a6098c133808b039e01de2148b7280e300ec09588d50cf900ee6e582ef0a2e01c401d825f06622de4468840f1236150c1cf891e807701c42078dcb1236145c01c88e300ee05f448683dd059609fc14282f30b2200ec0768b7906ca234407785310f26229c1148ae4807705f448680710596101c01d830282fb01c40be840700760b2c133830380ee372c01c891b11c62c6c04688a682fb01c46e585170666048c48e853f14920ef421d817d01e2280203bc0711b96145c4478303066624747528dc906160ef421e845d00ed0ef6003841e8607223c038851707ba0b2c203830304fe1ff4494852518450c0e447851707ba01c401d8303077a21d442184cb02c10ef628b8267030211c433783cb065e0e141c3855b077911c61338071081e372c48d88d10a8611c448f45438b2614cc2e386570fb911c61cf851681df0e3c2c785f319ae330c3ed40ed84ce18f4193832f0b1e229c46885f30896301466b407193a2372c48d85170072238c2a080711d4a0c9c1998331114e0f743ce808d111e0904181808b024e132c238408d975a287c701407193a215046e5891b0072238c038888f0b9602343da87d31759023667588a7099603ba038c061011a08f42a1824100e203b401f45438f3a132c07683d48a7f145c61c86f28a2f00e4471811d124111c63ce80ed1e410f7602f806107ba1e72181c3031dcd0ef617483bc87bb0cc475243bd8d5e2c5c3358adc83f33bbc4574151862e1b4a0a5c4110bae2fba041c66108fa18ca01cc54311aa132c01c40519bfa249a01cc083007207e42b9815102960ef409180510f0a23d2041c05104f6192a01cc151024e01b401c857307e100e602881610c9609cc70b80fd02a2049c036893100a200e409183dd047e08d421c808287bb006c6928051007203640a88123043e150c4ba86b704e208cc2b083dd051e24b21eecdfd0e72247a041c47101062d32138c445088610e4284860082a328ac41981510996057a0a8c05104e201842b9836a829f1b2c43e40ed81e204043ce405180a20014183814e80a31ad40a883dd04a6097c131851700a220cc29f85630a860f6c2b38bc301da3494496887d124e13d42e386830fda25b44d1456782a20f74129825f04c6145c02888330a7e158c6fe85428ac7150c61c86b50d6e349443a8921123e246c27a8d908a7f04ac75a853e8a2f20cc48488bb02b50f76460827f00c215cc02882d482a305442b983eb00c2190c144415182a20f74093887287bb01441b3415989b21482028c05102b209fc0a7835f07e10f66080801682b3207413b8c4b02b107c601d87d482b301b40f88051024e0564080881d04ee094c187830906620ccc193863d0a861f543d587790a2e15b42fc878907b20f72028c05104ea2072028c14f06660cc402f805112621e02028c3330662017c2a18dfd0f3a132402845438d821cbc360854300c209ec34d858c8ac322a449288d30fbe22422a1c5410c1d13b63fa87150b8e186a205c487081511a6426884508d23cca183c30710651166087815c861b094c1a98ce309bd0b1e23c89c10f16092c15840cb989e2262000c0011259)) (q (ReplayFast.packedGroup 6 0xd63e78483144900ce454811d115e227c40a85990b8e192432586a50c1a3a4c2998bab114e108c2278cbd17de2194207841101fa128c253847b09d232342898370805b25ac0dd875c805713d40f189d8804f1acc1dd82ab035100662e386570b261c043fa87151516195c00c8c5d0a661c043f6854f087a22bc18b8225131e21042e385930e021fcc3da85330aaa3174013842908f6103c6e6886118b2132c2fa849f086a24844498bab09b612b200cc5930a66171c32b818100320c5c4a4828f0fda1fcc3fa8225045a25b44c787b50e2a38fc2aa840f1a8210a462c85f5086a24844498bab098a0734053852280330684054800306120a3c10f854f0032171c32b88af00561f3c6a0402b915e17e44b689b915c62e5c1788c0b18b630341d18253007227aa00cc43d020a19d41b78007001200b40bf854100ca00ac00c803904ce20146e08bcb07d60fbc4138199019a0daa00cc43d020a0024003817f06de19d4016800300ca00ac00c82150b8e25243fc87410406094c13287e500660c5c6ef80d919de068c1f884e9006900ce4a487ed13721d3c4b3889f115e032c1ae83a517fe1c3401942038a8208546e081719cde0b8a01ac43d00da07bc0d282f30b8e04144a487f30f6a1fe439987ed12ce006410a825304de09d401a8f37055a0a340198a8301b206640d1803f02e2116c0054033902a00ca01ac5c712921fb44b382290446205444f8033915e032c1ae831d074a299c26a820280571504019802b00f600d4005828900da07bc0b884fd033901960018541042a0bac15285f30a961034032802b006a0a2414282f304ce337400185c70fda1fe44dc8733055e08a4178440d8fca150410a85c70cae0dbc4a487ed0ff226e43a0840d19de068c1f884e90cfd103606c8bcb1c9e099c178c8af0b8a032a152c4550a8207067378492805b0c2403c8241038200b20bfc21505d605fc0d08003061201e412081c18dda384a0d0c5930b8e195c55d8657034105fe10a82eb0cae19d41b7848d005a000c152817f03433364457417f8382317c367838f05e6094c1f882f10fc900b618480790482384c65982bd099e17a404b8add08c205fc13f802d03410bae2e3840d081211143c08d7f0fea1c541ce82a38b262a2a10ac6b50fe22092082c43d020a29ac50d840d0f1210242228215002e0bac35a853505460e762a085c28547195c2e382a285d7195c2e38a6b020a331440d859d071e0e742c98535194a07041798e770e360baa10ac105143629ac21c84450d6e141434786930c72085221ec43d0897286c236443d90ee02a443d86b7089621f423289f30d6e2a24347843d072e335423b444b815221ec35b859d0d2a27cc0a740a98152219209bc94b0fe62522054c5990b8e25243fa87150ff21d043f689b90e9e259c32b831710da20340128959067e000c10f80a910fa04dc30d88670bf2109a054c3090d6a112c1f9838f073a0dcc0548e8688db27047a082b10f15112e1fa84dd07f510f63478e2708ed089e7488227102e21f2113c0391d22218429a88af083e23641ed80e30d6e27ec493854d02a2089a20fc6b711e107e60fc8926882b0ffc247841487cf108c4bd84b508fa045c16d41eb8a1e33d20ecc1d903d608c21eec2fd0c490ef651a889c8747027c0fb830f0de22fd41f84261801223ba12fc541008501ae1298b2080a301ac02885050d6e097c34989df1b16098433281090bda11741c9880f06c1014603580510d6e0982183c3a509c10986282825f074501460358de70a0a000c13083430d6e006c12f869313be16ec3328667060e005422e839306c20e6439e844b00a2246a1ccc7151a810d8635b859c860f03d408384390bd901ae0018307113a0e641b083bd11ca1664282867504c2172c2be854100d61e5446385f30896301430d43bd8a0a097c1828d2487330c1c44e850507ba0e6425083bd1852117418286928733103c2828675000618dc2418485135e277c1cc88e30b76239401b8599045215740d187b90f6a07443d487d30a5a18942888dac87bb141425284a70c6e0ef618289de8733141c5fc8bbe860f24ec084832d1dc60d3a150c671066a0a8211dc307047506be0eb83ad035d0cce27a87b68443169c2d241bb92da259c49c8257073224fa0d7c115035e14540dd41218e821d9c2018b6512d60e6c1f340a38a8a0cd432040598c360b4421880a300b21b7411081211db50cc62aa8c430a66180a190c13712b10bbe329865503a90a76190897884bf062c3474201837e022a0d8c75b1a2e0d92098c31b04020c642bb40d78022151411b825f183e36ec14e8e830906361c09a8755039a147c58b40c18c6e120c243832710260d2c08189511059000e0d8822700061ad41de40038182000c62880c10f1a000e06b81b103ba000c177889481af000c44a84f50182225c3288b2d0cf2006c2e380d7140503060988881044e000c44a81b110fe0f7435a80c1112e21e443142cf80ce1ae2060c1310362089c09d82cf01820ccc21487fa8183089c098888103620b3c4488599000622542e386b5112e19443068541098a39bc447851103ca3134632838f003617cc24984df0c6a18f422a80c0859f089c35a8897026222040d885a1165e39bc698888f17e60794626842f0e06124c2e1838f00361de42da8c84826306c41de8003112a) (ReplayFast.packedGroup 6 0xf3c00144218b46000a11ec23d000509461288002883b3c5c001440d9e5e000a1c0c381000503ae075800282d305a400144098abe000a070c0e100050fe6553800287ef3bcc00143eb96c6000a1f4cdd500050f4e41b800285770aec00143bd9712000a017c02f000505e6154817885570aac00143a99286000a1d3c2a91b4d0b9615482e487471e7c00143779532000a1b9cb9b00050dc6388800286bb2ce4001432596e2000a039c07300050a5e14b800285270a4c00142b38566000a14dc29b00050c2615485ee85730ae400142eb8bbe000a173c2a90bd901e603c800285330a6400142c38612000a040c2a901010b061608002857f0b0c001407d80fa000a15ec5e70005092e15f80028483090400142338466000a11cc239000508fe125800282cf08fc00140db8c0a1272061c32502ce036c23f80c30f2e12ca14acc810005090e121800283ff131c0ff423b852a000a0ffc4831a1e26444528406837308ec348406f837201ba0fdc2bd0005025e0c5885b012e000c0ac884b0cd221343318861074a172c0fe859d0b26138204bcbb50bce0c245758bb50bce19a43328687171e118c5bd897d011e025c17381fb07ed07f635886b705d505661ae88610cc61ac42ce81ff07a205640fe86a682b30d7443081ff07a60dc40ac818486e3218435889f283ff0d7443086b10b3a328c6538b7706e2023c04b81ff096e39fa1b8c8610d62198c0fec1fd0d190d7608e884f0d6e28d47a8859c86ab10fc1ca8303874e0bdc0e342f18ae60fca175c861023a213a171c47900050b66609800285ab120c6c342d38b8e113a168c4f503c61cb4294862919da1e82167c84f05a20bec00184f503c60b3c262852f089e21643d285bb0eee0f3c26181da85a3078c4b283e8859f213c16787f70f520d52167c4f50d06171c5f042af8c4a0b4430d42ad8862160c21642a59cae006a147c94b0fe61cdc3a78967062a19441d28a3f12922a3c27880bc851b173c62b42858cde0eec3724275802a002c009840884e31cec4ac41cf839e000a137c6b51bfa24b2134c5330e52300a121c18b141108be12180028447085442f88450cae078c4cc42158122213a104c34913821f241a687ae839f0aa423c89c11cee27041a78de9039d080e21c84430a11073e085849904e106d629c85aa8357144c0bdc1ab0a5901962788c368067029c457817b1092019440784c9006501960bd8849036a132c03241b582f625d442441af836a099c30541a18b76173c0bfc771000505ee05388af0342203c0bf889902f616720bfc1a1114e029c4578119189a05fc00d417b814e22bc08e89fd0ca206844538511101e361c09d889d04d20194321817b035e22a42cc85c718ca17cc13384de835f1244321842f083a012c24987d50b6a29d2032c59b00c9068626281a113e505fe0bf80a7115e203c2ce417f814e22bc08e889f102a27f4328817f0ee61df43bb89b9035e1b643d28147039e229c0f28c5b1e120eac2fb84f109f1073e26281a19a4a01920bfc0a7115e194409d8351113e20540d0817f0c1a131445381e50a220ea41d68aab158626940f387a110023c2462d84f109d634d20bfc0a7115e203c2148e21081e05fa0d0c13b06a2029c45784210342203c2628d250ff5068605388af0842227c40a860d0e06150426288a703ca14441d681cf02f6124424d8497034222a42178ab30a1a1c1432041a18b320e24219805706f105ee053817b115216640d041cf8842029c207842b034222a40bdc42f02f506ee2d684928343029c4578651113e20542e3838918ca13a427a85f310ca124c70a8d8e82ff13142418e8a825b16ec2e780a9825a000a053c0a71092132c019cd250065029e0548d29014d02a605386b5133a029c35a859d0b3202a41798533098a229c211817f0e961f142bd8a570be6229c05386b5113e20540d08899023206ec0e883f9071e0eec1ab831d113506ee2cc81191a9a0f7c555850b0a261ab42ba82308353070c1fc41a18d6a24c45be82d482ff229c05386b50276227c40a80ed113207fc1bb893116fa0b540e7852081db108c38b88ab18ee046412a825708d5032e21183e114ae032a054c0a70d6a27ec2ce88a90b2603b468d80a9115903b605386b513f622a42ce85330b26227c40a87cf0fa62b0c4b6877713e6229c51484231346015c71083e10af60b6420880cb8f4e0f9a054c4c50d6a198c4cf861f0be6334c27d8184814f019c44e40659152032c2e380331092029c44e86b500c9029e065867507b60b3a019c033014e03b444e40a7807200ce45486490196171c2cc80331132227c05486b5113a05fc285860d0a66029c44d86570a860c741c88c591a6619ec62e841308220c0c2fa82fb0fda0a0c3a7872306e6082411740a79152183429985c70b3219d405387a30fa218945d682f30006068443280fd1072083475d89a905a5068627a89bc814f171c50e897709ca103c34184e909ea029c253417f8c9202a435a889d1152032c2e385990066192c3068e930a662eac4538423199e113c5f785f310ca103c35780fd111102a645486490152032a032c8af0ca20192082c523087613640504033806622b40828ca3115d041608e83bc819722b435889fd023a0002019c8a90066227432486b5015322bc32885c700cb019430640a781fa2192032cd41101e)))) (q (q (q (ReplayFast.packedGroup 6 0x394361831f08320d1403784f10c52323200cc4cb10c201c429a88af060a11944fd81f902a2093401340018166218400c8535115e01c418a81c5125a05140008d5f0ebe251c4aa833d0222036410f892719ee1c2c21b8e0080031c1c49680e10002249a0a2c1a100e202cc43081c5125a14d445783150a662a440a280b310c214d4457801900e225544a5876115e61cdc0f483150fae2e4c490848306a635c20a2caa50a6a22bc06c80e319ee051401341c58166218400c81e907b601c429a88af1206210433a86b90c8a17f438385a10232108c0768c771a0a00b449383df1a9a1cfc12a831e803302cc4308535115e23ac3248bc3125a192c3068d25156a249c6e6802500320ae2059cd25124e14d44578071062a240c4208975013214cc00086750b8e1ae454885dd00322364059802709ea1a0c3f687f90fe61d043da89550aaa036406f84111a4222dc23d82ef131d06e63b087f312d613dc0ef839b03a506c617581ce83433494493417983160b620b8cc91038d01c6038892d02e223ac29a88af120621040bc86b90c8e25d44fd859d13e616444308927124207a418d82950846146c3df87a3197a0f8403f81d482f305e4430807102e21d5a0bcc071125a05c4475894b0fe635b43b0873f0f52240c42081e90d722bcc5f2807f0bfa06ac1b6417180e224b4462803910c205c439f894b0f521fcc0bc8333004d05c6462803910c201c44968535115e05fc01381c502f223643f987f512b21ddc38a821f02e2165c00c8927034216843128d3105e624846e1828882e32314133854102e21cba0bfc33304461e8a0bcc17900e224b44628039038a236432b89490e0216ec0bf892682f301c449688c519ba1a6446c81c5004d0546347868d05d613fa038c8c502a201c443041518a6a22bc0dc802701c607fc0d889270cea231429a80010b3a22bc046815102f107fe0d889270cea000422141b98362249c33a80011b1506c629a80d5115d06963aa82d50c2d05e6475841f11b1057e318862915360cfa0aec6511e1d053e1958dd6826716ec1254103840e1062053c10301ee042c1a68f52806b20b457e4027804e21ac08e887d00ce211404c802710d6047443e80350896029a01ac02710d604740a7887710fa019c422839f10f6171c4e884cb0b2614cc0468133006a150c2aa88690f6a19bc3f987d311961a0c6688e430c4a2a8430d82af172213a417985f3034a26440af81790012040402f826103fe28440ae82f906c63a720bcc40905321e2a099c02710d6047443e8067108a053c11982410f16102c078820c806b1044207808d10f6171c2c98533006a057c3418b090ff21fdc17f87410f5205e424f8d2101b203c408082030df204ca0bcc86d101a120c43a835f0a4d057e436880d09d213ac68784a7093e21d4080840b0846156437c8ccf10ce17d414583691a0a0bfc118403585e610c413b827d16122c2c58a84e90cae03c4080849f10d20e043c54027829e10f4434803510f61adc0dc841f0b3a057c013887c82bf10a43fd86ca806b053c21e886910ee171c01a88670072109c1da832f02be21f40d889f11a81057e35a83b706220ba44fa4035829e21dc2cc843d10d200d443e86b5050a35542ce89f30622142c4228533191621d201ac14f10ee171c328815f108a132c04c86cb006a35020afc351029e10f443b844b10d221b4406813b058e0b0c0af8b0d10e9057e32885c70b3212a46fe851103ca361c2a0838918ca0eb42f983790b3e124c04f82650c6a18f41df414f82f21684625815f1a6239bc0a781bb885e166c15a804b0376162a0bcc5a102f1057e2d0815f02f321ac08e887d00ce2744422415f848e00cc2d0815f008621ea0afc5a1189621f40af801b0cba091c0198317045e087c146415f846e09243c5822f023a21ac0af887b0ca2173c1a38a9f10ce1fb421383b5159226e4787887482bf3d340bc815e868f091c0198315045e087c171c65105190b1e019831514810ae646c80b310f90a564a3831b128e25dc28d8238847f0e5c72a4239871a390c177422381c63c02104c6350cda15b42b5845d1d5d073e00a847e830f217c167884482cf0bac6a541539e7603dc0858223030e054c0b382e3047208220b3c1670d6e073c32484991e75073e0b3822308e21adc17189c113e60d24575868f06ee1fac31c864f012e1e7408483470a220b1c15c81dd07e629bc296416782ce0a5400d8a15039e0d1c6f489c106920d3c163863f02163d4c0ee883b0f02005c61a84c50cba13d41d28d590a221e72111c11d0a6a088c195832d069210e411cc23f0561088e23c81cf0446040c265890f132208e4253422388f224ec23b847d086a006c1ed8067044636c442f44358cde190431b84350866102a23fc013001610e223ec66d134111e633186b113ba061472f84fb05d6281a23bcf3b0c6a0b8c4164439869a1f22215c70b0a8e05a47008a9313410e5e332842a813b027421c423984720b2a0aac45d08c2127a001c15500050aa6154839680a30aa402841f9855207e2059c0b3000511c62a6800288df11bc001415382a6000a236ca3100050b1e16380028887152400144398bb2000a04ac095000510d649b8002886722340014145828a000a218c9290005076e0ed8002885b181c001442b9c4e000a143c2870005097612e8002879f) (ReplayFast.packedGroup 6 0xca42a940ab80a202ac2ce40519786014432340c1846e1a3a028cbc3023e27cc07485410b4223940b3895100a200cc0608327105a19041a585af08ea09cc6e785b31bda14840ff41678a82168447285330b22047c4278bc313e6238c07488db104222cc0b380ed071e1d2c7368af7049300cc189855282cf07e465081e880a32f0c32484c511c637f408f884f00a208a40b34051898a238c6fe805102cf03a45e187e102ce1a32028ce0300a233320e6cdfd11c6146444981cd040610ec27d80a0848339c437e4199897e07341014059827601620c0c1810a11009e0cc8026833f067c013419b8336009a0cec19d004d07b60f6802683df07bc013407380e6009a0cbc197004d01e603c8026820f041c013418d831a009a0cac195004d07de0fb802683e707cc01341f583ea009a11bc505004d03d607a802680fb01f401342338a06009a0bbc177004d06460c8802682df05bc013418f831e009a0b9c173004d083634a86b884131a541eb42038d2a148a100c6950c210006357800083ff1a9c00041f98d5600020f4c6a90001077e2a8800083a70f3400041c5878a00020e0c3c3000106ee1e880008363147400041af8b0a00020d2c3bb0001068e1e0800083431a9400041878d4600020c2c3cb000105c634f800082db1acc000412f8d6a0002096c66d000103ee335800081d719bc00040e98cc6000206bced507cd02c618a80b08187044c06140d38a8e06ea05ec5991a3502d624384ee815f19cc4b840a3866a10ca04ec039144502564ab894b0fe61cdc3a78967062a0e4432b8271150e25241ab84d30b9a02f200ecdcb00ce025442f801d05f6173c04e801b12922b443fa884b0e2a24bc0d7409d8b42019c07d80010cde025442f801d0b9e0bec1ed818710a22024597809d01ae15140518335046e212c51e847d090638046c385890b2e0da204ec06701f60004337809510be00742e782fb07b6061c42888090872102c19b8173175e1904217859706d204b4425401d80ce025442f83db059e061c00e836f057611a404e85a101d50076033809510be006c32b831707b603ec00082cf030e2144404854f0b4208bc0b483e91d5e133406984f100461df43fc89491a8e16ec00e81db015e0f3c2b580eb081e14c405a8e2309021bba011c31700ce1d9c3a08355067e0cf437d871f004603a2069c22f0b4205a41f48eaf09fa1214104801b06761c7451f80d90fe61fdc2528d2d0eee1ea420788591b0e149c711850b034a10bc2158703025e034c19c412392d605c204ac06701f619dc000403f807e13ec08e8185000100fe01f81cf057a140404a868a807f048c01f801b004e0bac08e800103c6019c35881590d16212c2748aff105d048e02d81cf05d6398404ac11d00f71ac4000405b8a0211b201fc9af07f206c2017c027023a0aec7658123002e01e403d800114f602541e989010796016c0b68457005e116c01f415783a221ba04ec33701390116022804716422062091c12302ae0f1c1e4884307d5057629e82c082a3172c5d685990f661f42033c11d00ce00020a2c657062e303a09ccc930cf5000e00181379aaa0002028c0e300a2009a096c90505ca290a094c1a3004d044609b897e821313f40134105862a0c844bf40ff81ee042c3ce40fd8a763bd207cc36506ce09ac100407b866e0cd403d863f080e03f426584a280f703e403d863f0996326c55484a31d6203fa056c431048207ea03dc843020a01ec05680f90c7e132c5dc407b8212017c05680f90c7a092403d8309137501ee03d841a821302b476086a11e5502b6421863d015a042413285410955042642181f30006000422486270d62210c14f80ad0c7218f42dc832f05be17ac082c07901cb090420e40038d2a000a056c84303ea182405640e18212009a04ec40d0139033e21186de816737f448f4081974e0e2c1c181cb019d000e000811d0996000c04c8e951bfa10944714003946e25d404c84cb000609bc48f80bf1126146409481048007132c0408001023a0264001864d0166168447240818cea1ae4001c0010ca200e404c85f90166000c0408b610fda26e40ae86970a161464096891a8103194433c809900e30e643fa4003807213a427a80711322009c07e81f51ad234b4484820b02722e9c02f81cb0336000c22f8080816714cc2e386511a821f4450e897709ca19e4207807080b3108c5f7840f082601c43418b090fda1fcc3fa8ac30eee1c5402c407189d213d4253801981fa009a000c535115e006449680010b2201c418a89031082165c04c88610166087c19e8d3101c22482059c0010b32249c2c88597085e162c05985ad038102ce00085970b32249c2c8842f1cde170a00cc0010b2214d402188ae800314d445780010996131443089211b0e0064059892d060a01c408c8535115e362c01381dd158902ce03881190a6a22bc481884101c2255418d80e50165038608c83150e6e1cfc4a5896715b21ea43f98b2115ee051c6a38d6d1ac60b5c0d582da816714d4457854100e20c544818841067a087c0598b210e8a25dc6a38d63003a0e8445b8927085e05a41ce40b3920621041298207093a137c35f84550e4a1844164825a803301c400084cb10c2131449081190a6a22bc4818841084603b463b8d4d0e961f143fb873f0f72095412b83e1003224b465e89550636)) (q (ReplayFast.packedGroup 6 0x4e447186530caa108c02c8ccf17de213c2fd841100ba04646a682da80c722cc02888e90b8e14cc2c980551042018c690848311c6278402c884e80c7014403788e88023014447485c70a9e015400887af0816023c6e980f100c500460358065113a002445983150852014447485c70a66164c2a780551042004405880b50cf6317409c87f30fea087c114847b0f6a1c546e98555125e043420782f300b2127c471848b139206040a6815508c6057413f40b5801201ac05888b30852014447485c70a66164c2a780551042193c27a89e10d062c2442787f305e601643da88e31b2e120c4e4821f0c82374c0a6821904fd02c6032889d11660c5402888e90b8e14cc2c9854f00aa02c409c864f0cae231c01280ae816311ec6e980d902bd02be14c80a302ee0e2a047c0550f5e102c07a8dd280d718fc02888e90b8e14cc2c980551a4203240478657118e0cd403587ae811f019444e805111d214cc2e3863f00aa164c69080d9001222cc18a815f027101be08080639b9a213a004c05500a223a42e385330b26019444e88db10420024690847b0906238c2118d1f17de333c65e840f0822104c2f985f5094e07542748985132a323432b850b018a231a004c42900ca227402888e901b21dbc114806f001203c403180f480130154324806500121eba037c05111d201ae080810700c727844274009801228ec3c281cb086208f40a6810d12a2018c5d5808f00e606841ae820880cb0154306805111d2054c2e78d250c9602d447285910a66154c31f832b0f5e042c690405580a213142658d8711c6213c02a8065023201fc459406580aa014447484cb109e13144718d87104201bc057806511ca171c2a0807f116602c444e802500d602f43a4874b0e2a2b643d48625028e0ecc0eb8d42817b15045908e6d04a6167c2f9861b0f9e1f6c3ec80910db21ea40a381ab05b901ae32b894918b21fb42f9896700d6137a058c15300ee1fb43fa87f712ce1c543d4861b066617cc07084df054a094c4c6407799ba1a6407082a480cb13146c380550a8e10bc24e8253092617cc057805111d2132c427870300ca01fc559861b11661ebc3e787d912ce1ea45908333006603d403b40af80aa13146c380510b221664472842f0e0601fc2ff8ab31166094c3d780af0e8e2c8401980f700ed02be02a84c51b0e1c0c2cc88e5085e164455987af0816019402888e90fe625244638a9f01d63c4203bc21712e501be0378051098a361c02a807f116602bc1298b2104920d62037c05500ca15042628d870e8a1d244bb8715055e1664472842f00de01dc24940af899601442628d8700aa01942a088e90bfe127447285310c76166415787d1143a25dc2aa8557081e087c7a5898b094901fe2ce8267043608340c3859e80ef17cc17a862080df01542628d870e0615042178ab30f5e019402888e903b610844a480af118d019602888e90b8e1a74472405d822e019202ac06f098a238c211859700a223a4265884f11b6208402e8117022602c405e88e500ee22ac514824f038e01540a0813f0eda1b0c156820500fe20fc3d087ad113a25b43a0831901fa0d0203bc0b1098a238c03783510846165c02888e911b61dcc3bb8ac312da1f4c59a83e100ee17cc2bd861b0b0214ec2e6812a80ef132c427805111d21ddc3d283330b2e131447184230ee625b41f08ac3166a1dd44bb874f0162044c08b806f06a237f446d882101960b6c141805703ce1c3c398875917a205ac1d8850b018a231c32b807706ea0c8c66e829081971dd44bb8d62818b03ac0c28000817b044c21185970a66171c5f78ccf0822104c2fa80bd0ee61dd4561896d143a2cd42bf81031b2d02f62118597115628a43d381410c3a035a058c4c511c6108c2cb805111d217ec05e80c5016102f62fd87730eee25b43e98581059a188a058c8e5098a238c211859700a223a4265884f1c4628a4207801f028202c43e787d9158625b43d48b3507c201fc20a40b180820abc2dd83ce80bb131447184230b2e014447484cb109e019402e85fb19f61dcc3e78e2300820abc20785bb0b8e0f3c472406583ae144c555405d8996213c2cb84c511c6108c6a6805111d2236c410824f0eda017438b87190f5211ac7118a29096612d4318862901621efc4b689770f9e019415687a70b8e17d430d40b1840a01bc26288e30846165c02888e90996213c46d882107c203f43d3841100fe019447281430ff220fc3a0834111390176410824f0eda131447184230b2e014447484cb109e236c3e287f70fb21ee41f0805d1ac60ab43d38d5280df13144718dfd0846165c02888e90996213c46d88211166046463b80ed1a9a094c12a82570e961f143fb87d90e7e1ee41f0805d11ca391c44e882900de0b741188cdd075e02c2037c82900de1b440d5405d8b2e14cc2e380bd09ca232c20880cb0f4e0b6c56181d71e190146028805d036e131477641b7842201720b3c5f90b8a201c401874d0dea35bc547405d80ba097c44e409193722b0c08c8511012212c42f98cc88157120c0aa80a081232b0c4b381190a2207941868b2080bb014410a805d1a4a062c26288e31b0e37f42a3842f036e1274505849504a6231c4d688b280bb014402e8dfd11c613140e6405d81560854048805100ba238c6c380d102ce22ca068c32704ce03420b3cc4d118e) (ReplayFast.packedGroup 6 0x2cfa018c1031185008e197805d0eb5008609680fb039d001607580c880030004021892501ae22a401187870ff21c4c3a088f7106a001442d821303ba038c18d8a0f067e008418c8e1f0d7500160018004804700140218925000213d406b88a9004622fc01c813d10b5008e0028043124a035c4548001025e000c42d82230dfe15bc4f9891a800b2394033885b0002078c021892509ea23dc41a8005117e00ec2548d87089e110403f85cd0b7e0bfc17b87a705a1001606b88a900ce216c0218925000223dc41a81b912961d1c4aa89570996036406f80e7000e001407e86ba800b035c4548315040a081c3c4835900be1162000c0050062010c49280010b9e01843f687f513721c546a085411a6239bc05286131235001601180310072068c09789f3000a07dc0f78e7f011604d4131881e800b0014018405d865e06140788365021e094c067402391ca019c42d80190062010c4928001099627442e783a70b22008c31281d1193d00c6021892500ba194445f80010062216c03087ed1372018c2fc8c0318b6142c0a1406381ae22a43068541098a024448d4061808634dc492405d917e010c49288f7106a00c442d806711ca04bc4f9859d1236165c08c80ed18ee108c3e287f704ae32f402e83e11a9a358c16d4031917e000c4728043124a000447b88350b9e0bec4e8859106d1008e003815b02c2049c758806100be09ec045863b0c7e03bc6788788802303ac19781850022032c290400180c60474031806710b601cc0e881f303da022c04088d30032132c02c80231746326c6968521006206ec17680008063035c454806300ce216c00c8c9b094e29b44c88043124a23dc45f82f9072202540188743043e1e24129829304390206031806710b601cc0f981ed011603ac0e9823b016a03241c183370f12063c056407380c6019c42d801909960164039815b15b6008c25380370335008e021892511a6035c4548063106a13a451f80230ff101ce031806710b6132c00c805901d60434754829b02b605840398081013f0614192407389063ac2031c11711ca04ac03188d300e607d40fb81ef0116027c06388e507da02ba063c8e500e607dc0f7808b02560fbc03188d30086249406b88a901b203d4083819512fe1e244a582930fe620ac15f40af90b634b448d8c4d117e052425086431cde37f407c826b0391027e472807303ee07bc045812b07de018c0a388d280e7010c49280d71152018c4698317022e239447b883500e603644bf871d0e6e252c27884eb0e9e26e43f9828f0366302c6a388bf05b6027c2b9837280e72394001885b00c6234c08b80af02520674696807300f2246c0668c4d117e15cc1b387d510a502be4728043124a035c454806311a60c5c08b88f7106a13a451f871d04e21fb43a789b9018e0e3c1b940638256239403183ed07de07dc0f781410115018e4728063021604241198ea90ce20a6c11588bf027e0552031c8e5066a02bc33986711d5201f4119819f00c605720aac8e5021a05540858063033a0a840bb8ea882ab239408681091d520a6c0aa838302bb05bc1b883f082ab2394001885b022e0e3c1dc81e50406050e28c891a825705540a188d311ca04ac0fa885b022e010c49280d7115223dc41a8103117e18bc62684eb12360a3c5d88d2c82ab050c46988e5025607dc0f7808b06e2051e021892501ae22a427481090466065c1388ea9043e0a5c0fd414391ca04ac0fb81ef01160dc4049814184760e0c0b9818f01ca0d743c4412b8256234c0a0885b0086249406b88a9062e045c47288f7106a0e8c45f862f189a13a4275891b051e2d3c696411791ca04bc472811703ee07bc035837107e5045e4728287022e23920a0c00311c9042e085813f81ea041c3c44063812604fc1bf806280ab05bc02a410b833a04a40b9810a827f01cc031812902ee05cc08380a30f1104ae12e88e4822f07141b883fa8227047403d80e90181010e02188e5023a019c42d807b12e9010e35b804281930cd40574069834603a40648069000a089c0d7816507e5010e4f9891b0b3a010c45f8dfd044d010e4f9891b022e216c09f88d300863134074404381ae22a418a811710b6044c09582a90d1e397411b80431d5104fe08b885b13e6246c089812b05520f6c06b88a900a219a4060846101c6077475489ef0b620e3c1fa83f310460e0a09bc1a503d104ae08982eb057a32dc75441178b3a2bc448d8dfd026d044e08986650d19010e0ee80d71152038c33284470b3a27cc48d8dfd0086339c48d810f023222fc0d1806906d6148413b81a88227044c75485010d1603a42ce89f308cd044e333868c821b08cc03e8128821701e43c44103874607bc0fb837105e104060fb808a81af286c4e080d705621e2207ec1e3124a13d43de869881e306141b340d7848a08d43c440b581d6074c05a40cb82de0e1a064c1a303d1031654288d6817b124c2d6804a816b08ec1c240b194363572047c07300f2024c1de8017066e05cc467406f82e6005a003c00707a901ae0e281c1011501a60d181f880cb175c27980690822114a028c34300a1018e039819e80ab067c15983828013002402a860c80b3042450840098012239402a8d248023061406282e907090026032889d001222cc18a805111d2171c299859300aa236c410801100c6041c690847b0906))) (q (q (ReplayFast.packedGroup 6 0x19e43f68967008a0e22032c0e50fd5011e00c8043000a011c08680270982349c0b7845506e20fc41c7837b03ca217448f405b80320674094817300f200dc3f5805b0949018e03280630006217c0028651000200642e38593138e19e44a484e908d234b4792406b84ce150404e8e6f00d3127426f84550401018e0318065800607f404b80c080c70014000805d0ca2000c2a085c71a6239bc42c87030b32144463285f3092614c431d8061020e03d43e440618002171c0028651139a13a4252840f006e1394094877b0f71017e001884a80bb000c42f405580aa0dc2021c07d0085016e31b8485014501665758cb708dd014e08e800880930004002824d130235fa023c129021a010e693808e802f03d40838016807f326c0f88d0e807703d408387c2806b136c016c199097500ae7078a5f06e606fc08040258002171c002859304d9006600280190002009408e80090b96000c03b87f50fee1c543d4802b1a8216743068541098a39bc068884b0666313a015c00100320014012811d001201dc3fa87150fe61ed400185cb06a223e46c385991a82186c2a087030be6124c29886350c7a00d42ab4019804a001408e80090002172c0018599005a00642ce860d0a821adc2628e6f01a2230a00cc005023a002401280010b96350401587cf13e6120c26286b7144a0064618402d823a0024001835111f2361c015859d0d6e006442f891f0036144432e89ad18ca094c2f9859e805737f450d89c101fe3c72012c001005600cc2cc8024805700cc002811d00120004016802b118615f4017c54104ce39bc04e80db0b3d00b6002811d0012000c0198029000208a42e58315005620f447f885f0afa18342a084c5123e1444048811903ca1bf439b87a10f62060c1d583ad0682026c2ab81c701ba14da015c005023a002435b8033000215f42ce40298b32000200cc0b11cad00461fd83f303ee024a002c01102a600cc00c802b000a000401480e303ba13d42e386830ff21d04389818902c612bc19f801b062603ac0d28386803300ac01484f50002004400283db0032202409785c70d06191c3fa87f70b221c543d481e10a4e0abc584852f035a0eca015c01102a600b44568011000a000c42f812f0056077407182c313e6247c3eb88c303460fca016c011000a05b40748cb700b603a40b6806905560694021402b825e0b0c016402980760012008c011000a008e097859c802300ac0118019000a0004097802f007600fc32380290022278446181a31be61e1463d801704e603dc58d402993c223fa008c9f313c20c742c98533107a247c08c8423041e011c061802902960042023c1b50f820f8201fc5930b962144404885f0d3213d43fa87f70e2a1ea403283dd0c360abc29385f50f4e27cc42c403b825e00b4187806d00d607bc1fa402f803606940de402d87e60fec0fb806a805703a4002802302da3974347868d14360b9c4e08649088a12646da402380020014019812f004601d400d402381d6069409b81f907ea0fcc0e182788033000c002401181061062002c0050011001e1958406800b001c00c8005000200442e582fb069200ac17d885f175a1f6c3b38be48023001c08f8a1b014e00b2003c019000a000401980670452001c17d802302b20042011c023129a2bb2003c033000a001c00040198012044c00c402380ce212a00cc0190012008c070802d80ce30fa011c3490033002400280010066019c11480070023054442f4007811a0262002c009000a03a401f811f000b00240338153002200cc004885f00020264265800503c60064461803b0846001c3be87970f5a1f1c711852f089a268a003c5330ab2108c46181e30b2623fc41e87670806001c21f838f178e235c29680230f4100660f180010132164c47f883d06a200b409087ad0f8e0064211852d12662c3c1f082ff0f4d00664e88e9312ea132c48f80490a32120c092889302e206c41ec814d16de0fda002c001013214cc26588ff107a006400288c3007600bc21185590036001c3be87970f8e388c4d1840f04a617242514007862e164c29987670e8210fc1ca833f067a071c11280730e4e02ec05b8259195100164e884cb0032011c003809900020d44002877d0f5a01242548a2900a6082a024c4cb000e247c2398519090613a428581b11d62055c2954047886209f458a4005862a0d4447f883d0ece1d043a6843f024625544ab821f116e02dc14e835704a6031413f800500be005a008c0010b32000400482d30002054c01980090b8e011c428880900c2006c23480110092212a008c0eb030a027c19780630eb6281c00882331a5901262e385dd044a0c541b482f705fe025404087ed0ff21fd44b387670e821c546488123067e186c11880890e4e22dc14e87cd0176096c19882210a66104409c86550515011e004800102a600cc2e385dd044a08b402c801b12921fb44b6814500ba01240238bc90131016600c80010b8e001404c84cb00fe235402c8010812b0bfc17b85c71196358c11c8cd105c20a2c1b688b703b2046c0ba40818f761ed43b387f31922232c6b1836c80ff000404c84cb0a66001c69084830816017c1054073872a22dc1814063830a05dc1c340618bba08b4112805d862e195c4a487ed0ff21d3c3b38741034e10fc19f86f7017602e41f2402f81e60c940174043872e) (ReplayFast.packedGroup 6 0x138c01f802a8027001c019842900523c9c009803d1bfa21644798831004500f60038013085200a40198dfd10b223cc4188025128e25dc00680b300a21adc0604013800e10a40148033002637f442c817f016600ee35b80608027001c2148029002602cc017c0070b2e19442fc8c590b76017a014c483098a00d467f84a0804b001c2cb87750f461f443ff80070bf207ac6a08be30c4601042e885c105fa0d6c16d8bc502f5008e00385970bf20c540ee80e312aa2e4c59287370e7e1cf408a805713721ea438a81eb12662a2c020817c804304bc01040199b42001a00bc07b0041005600b801914360cb40128406800f02640034013846e016a003c007002a004c00e401586c2001e003801d0046001c00e802f0052217c3288541009a00542e78a9f0fda34c473789b909722162014c007003a008c003801d00521504026859d1cde02f43254029802a011c02e803d043e1504003801d006601342ce80491a6239bc325840b0596124c02584470b6a00ec189833705c6006c4618c4d123d0056003801d0a82018c7378068802701440268541002a002c0238045002600a42428c4700c900760048001800200ca003c54113a2054c00e800900a6001a032c065080d00762a08e6f001601a2000c01d000101ae06a800080d3034c0004065829e0002031c22f000100160028c7880c3090c000405f8152000202ec30b0001016e0bc800080b30f8c0004055800a1052028c18b0001013e0c98000809b10bc00040498b0e0002023c58b000101163858000808702fc000403b9d46000201bc169000100c67a3800080570adc00040299c020002012cdfb000100864fd8000803327fc00040179606000200acab30001004e2ed8000802315c4000400f8b420002005c2470001001e000842f0a8e2acc123800b0ada0cb4003400b800210bc2a38247001e15b46c384170015003e000842f0a8e091c2c5856d0926105c0ef83088017008442e40058a9e0006002801900a6003c00086b7008632dc1cb8015001600a2000c00f0002005a007c00f000300140088001002617e42c9802b004a13b43c3402b800a014c00c86b7008632dc1cb89f31bfa38e2012c005085202cc2628483006a00b421d80a0802700140358052801f0014029802b006600c4007805f004a004c4614025800a014c00c86b7047e0092009c001002200143c3804f0425003e018802b006600140298003003200ec35b8cb7072e010c00a8eaf001609d400980370816003c3ce4043800a014c00c82bd0a022baa01dc0010b2600140298011007601743c385c7138d00ee0028053000600440248037161a247a01bc005002214442b78119048100c6015803300620014029805f0022150412f8d311186364c45e4031805600cc002803100a6000c12f885f000a00442a08d31123e15bc04886fc8063001400884f50f0e1fe43fb87410f5209340028053000615047848d3110b100ae00c8152802300140298019000a00040088401006223fc00b85c70056164c571896f17d900ae000840507fe10040158bee806308dc35b8aeb196e09441bb8397057a00a600983fc802f00640a98033116a0c540008005080a0ffc47f8f070f621392008c0190022005c35b8102804b1adc02c401780220064012801708de1adc65b40178022006400b8029004a16ec0a9803304be0c1c0024025802208dc5754017846e0f6c028801a8023005c0128031000a0044035801b016617e432e89f90a3100c600b802500620014008801b0052197403585f9016627b463240318002006400b802502a600cc031800506a200c409d84510b7a12f432d850f09a2000400280190586004400d831704d21504133892a804b00143288001002e171c01286790fea1c5415180010b8e001432886790fee1ea43fa87150fe61ddc3f689b900c60f6c015804d003214bc157862503ce2f8c1d94025804a005c002802b006e17dc0028bcd000100de0318017005613c427582c5006e1cd400085c7000a19441ed8019010a021c1808b0a806f13ac27881d5000200640a98033006e037445b803a806f00640a980010b8e00cc0888036807700ac00c81530002171c2ee8032806f0a0400d402b800a1644737809d04ce01a2013c3b50055005e0318005000200dc461803b0022006c626891f098a120c0b3401180320b0c021801106ba005c01381ef03ee0fb4045823b01ca01bc1c1402780320b0c1ae805b07e2009c26083b902e60df405684448077001400c8153006618342a084c51cde247c3818511189a024400b801b0f423c6402340378002006403181530066001401b85c7008a00ec45889490e72013e3678c5f0ff208b41668741026100ee00c82c306de0044027803b00aa07bc0fb83ed011608ec1c1818f02e603943e140558002171c002865100b60fc4274838f1a7e19e2022c0010b8e0014328860d0a8213147378599117a1c0c288803b18ca17cc24985310c76018201bc0250032054c01980050002171c01b801b12921fb43fc89670e9e26e43a08045020900de00c803703de07dc049808b04760e0c0c6818f032205cc2168064806f018c00c806d020e03d40398055006e10b43ce4037803213141c980370156101c0cf829902de0dc415f4055803200140f2838f00aa0fc2039c4990c1901b600085c700c60014328805b09d2)) (q (ReplayFast.packedGroup 3 0x10a40118f25001e003400283271c3e0ea2002c021004a001402788c2800b001c00680310036006440187151a8216ec00280510be100160038025001a35042dd800b000a00540084025800e003c27a80251692173c038402582a60032007c00d001603841a7400d8042003c0068027009e0092013c8fd000d009602180138166001a007c00f00720032007c007001a00ec01780430165003600380330852004c011800f1bfa21644798831004a251c4bb800d00d602ca007c0070852004c0118033007617e405986511bfa165c42c817f001e009c161806312a2027401b82a702663162011cbab09061314698802d006a) (q (ReplayFast.packedGroup 2 0x1c00585970012003417d80010b9e189422787cf0fa21f4c070896d12ee1ddc6b1868309d213ac6968859084628a471183e1003e0152006c1530001002e033800880030004004c0030011001602980038042000c00680050016003c323805913e6004a007c0070016001421486b70046004a005c007000a) (ReplayFast.packedGroup 0 0x600041a4801c8003002c002800110bd001600280168003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465584 : (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h106 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z809 u112 112),(R u37 (R u1 Z1672 1) 37),Z2824⟩,⟨⟨(R Z296 u69 69),Z4000,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1018 84) u92 92),(R Z2086 u42 42),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u106 Z481 106),Z4100,(R u106 Z481 106),(R u106 Z481 106)⟩,(R Z1203 u20 20),(R u106 Z2372 106),Z3434⟩,⟨Z652,Z1490,(R Z2619 u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3909,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1765,(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4021,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1067,(R (R u106 Z2166 106) u122 122),Z3245⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,(R u57 Z1251 57),(R Z2430 u112 112),Z3495⟩,⟨(R Z703 u94 94),Z1563,(R u124 (R u84 Z2688 84) 124),Z3758⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u84 Z902 84),(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z405 1),Z4045,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1125,(R Z2221 u123 123),Z3321⟩,⟨Z551,(R (R Z1312 u28 28) u58 58),(R u121 Z2516 121),Z3570⟩,⟨(R u71 Z739 71),Z1586,(R u56 Z2757 56),Z3787⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3959,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z947 84),(R u101 Z1939 101),(R u57 Z3124 57)⟩,⟨⟨Z451,Z4069,Z451,Z451⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3372⟩,⟨(R Z598 u92 92),Z1381,Z2573,Z3616⟩,⟨(R u48 Z773 48),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2796,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),Z2847⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u84 Z1022 84) u92 92),(R u121 Z2102 121),Z3198⟩,⟨⟨(R u106 Z485 106),Z4117,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u84 Z1219 84),(R Z2379 u112 112),Z3443⟩,⟨(R Z675 u30 30),(R Z1497 u94 94),(R Z2642 u123 123),Z3675⟩⟩,⟨⟨⟨Z61,Z3914,Z61,Z61⟩,Z882,(R Z1814 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4028,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,Z2170,(R Z3259 u123 123)⟩,⟨⟨Z526,Z4160,Z526,Z526⟩,(R u121 Z1268 121),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3503⟩,⟨(R u7 Z710 7),Z1569,(R u37 Z2716 37),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z906 84),(R u101 (R Z1904 u69 69) 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z421 65),Z4051,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1129,(R u124 Z2259 124),Z3325⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2529 121),Z3577⟩,⟨(R u71 Z746 71),Z1591,(R u56 Z2765 56),Z3805⟩⟩,⟨⟨⟨Z267,Z3964,Z267,Z267⟩,Z958,Z1958,(R u121 Z3138 121)⟩,⟨⟨(R Z462 u42 42),Z4077,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1171 71),Z2329,Z3384⟩,⟨Z609,(R (R Z1391 u92 92) u123 123),(R Z2588 u122 122),Z3620⟩,⟨(R u48 Z777 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2800 u120 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),(R u36 Z1724 36),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z322 71),Z4011,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),(R u106 Z2145 106),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,(R Z1232 u120 120),(R u48 Z2388 48),Z3456⟩,⟨Z682,Z1554,Z2647,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),(R (R (R u36 Z1843 36) u40 40) u44 44),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4034,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R (R Z2193 u44 44) u59 59),(R u124 Z3291 124)⟩,⟨Z538,(R u121 Z1276 121),Z2488,Z3525⟩,⟨(R u7 Z719 7),Z1578,(R u101 Z2736 101),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z428 65),Z4057,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),(R u37 Z2281 37),Z3333⟩,⟨Z579,Z1341,Z2551,Z3591⟩,⟨Z758,Z1597,(R u56 Z2769 56),Z3827⟩⟩,⟨⟨⟨Z285,Z3969,Z285,Z285⟩,(R u84 Z999 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z3149 121)⟩,⟨⟨(R u106 Z470 106),Z4084,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1177,(R u48 Z2343 48),Z3390⟩,⟨Z629,(R Z1468 u30 30),(R Z2593 u122 122),Z3651⟩,⟨Z790,(R (R Z1653 u92 92) u94 94),(R Z2805 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R u65 Z853 65),(R u106 Z1756 106),(R u56 Z2872 56)⟩,⟨⟨(R u71 Z331 71),Z4017,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,(R u106 Z2156 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u57 Z1244 57),Z2408,Z3479⟩,⟨(R Z699 u94 94),Z1558,(R u56 (R u36 Z2659 36) 56),Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),Z4039,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1115,Z2205,(R (R Z3314 u112 112) u120 120)⟩,⟨Z545,Z1282,(R u57 Z2499 57),Z3564⟩,⟨(R u7 Z725 7),Z1582,Z2748,Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3952,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z938 u20 20),(R u101 Z1934 101),(R u57 Z3116 57)⟩,⟨⟨Z440,Z4064,Z440,Z440⟩,(R u7 Z1148 7),(R u101 Z2304 101),Z3339⟩,⟨(R Z593 u92 92),(R (R Z1365 u28 28) u59 59),(R Z2565 u58 58),Z3612⟩,⟨(R u48 Z768 48),Z1604,Z2773,Z3831⟩⟩,⟨⟨⟨Z290,Z3975,Z290,Z290⟩,(R u84 Z1006 84),(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z477,Z4092,Z477,Z477⟩,Z1196,(R Z2354 u42 42),Z3413⟩,⟨Z644,(R Z1472 u30 30),Z2613,Z3656⟩,⟨Z801,(R Z1657 u92 92),(R u56 Z2811 56),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z810 u112 112),(R u37 (R u1 Z1677 1) 37),Z2832⟩,⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1019 84),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u106 Z482 106),Z4101,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u84 Z1209 84),(R u106 Z2373 106),Z3436⟩,⟨Z653,(R Z1494 u94 94),Z2630,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R u36 Z1773 36),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4023,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1072 u69 69),(R (R u106 Z2167 106) u122 122),Z3246⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u57 Z1253 57),(R Z2432 u112 112),Z3496⟩,⟨(R Z704 u94 94),Z1565,(R u37 Z2710 37),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z903 84),(R u101 Z1898 101),(R u124 Z3095 124)⟩,⟨⟨Z410,Z4048,Z410,Z410⟩,(R Z1126 u94 94),(R Z2222 u123 123),Z3322⟩,⟨Z557,(R (R Z1313 u30 30) u58 58),(R u121 Z2519 121),Z3572⟩,⟨(R u71 Z740 71),Z1588,Z2758,Z3789⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3961,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z948 84),(R u101 Z1940 101),(R u121 Z3132 121)⟩,⟨⟨Z452,Z4071,Z452,Z452⟩,(R u71 Z1165 71),(R u101 Z2316 101),Z3373⟩,⟨Z599,Z1384,Z2574,Z3617⟩,⟨(R u48 Z774 48),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2797,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z821 1),(R u101 (R u65 Z1703 65) 101),Z2850⟩,⟨⟨(R u71 Z319 71),Z4006,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z486 106),Z4120,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u84 Z1220 84),Z2382,Z3445⟩,⟨(R Z678 u30 30),(R Z1498 u94 94),(R Z2644 u123 123),Z3701⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R u36 Z1821 36),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4029,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1089,Z2181,(R Z3260 u123 123)⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,(R u121 Z1270 121),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3506⟩,⟨(R u7 Z713 7),Z1571,Z2722,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,Z1905,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z422 65),Z4052,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1132 7),(R u124 (R u106 Z2265 106) 124),Z3327⟩,⟨Z573,(R (R Z1338 u92 92) u122 122),(R u121 Z2532 121),Z3578⟩,⟨(R u71 Z748 71),Z1592,(R u56 Z2766 56),Z3823⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3965,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R u121 Z3142 121)⟩,⟨⟨(R Z465 u42 42),Z4078,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1172 71),(R u48 Z2332 48),Z3385⟩,⟨(R Z621 u5 5),(R (R Z1392 u92 92) u123 123),(R Z2589 u122 122),Z3635⟩,⟨(R u48 Z778 48),Z1641,(R Z2801 u120 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z847 65),(R u36 Z1728 36),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1050,(R u106 Z2148 106),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,Z1235,(R u48 Z2389 48),Z3458⟩,⟨Z685,Z1555,(R u56 Z2648 56),Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z386,Z4035,Z386,Z386⟩,Z1105,(R (R Z2194 u44 44) u59 59),Z3294⟩,⟨Z540,(R u121 Z1277 121),(R u57 Z2490 57),Z3534⟩,⟨(R u7 Z720 7),Z1579,(R u101 Z2738 101),Z3776⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,Z917,(R Z1931 u40 40),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z430 65),Z4059,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1141 7),(R u37 Z2285 37),Z3335⟩,⟨Z583,Z1358,Z2560,Z3593⟩,⟨Z761,Z1598,Z2770,Z3828⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u84 Z1000 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z3150 121)⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,Z1182,(R u48 Z2344 48),Z3395⟩,⟨Z631,(R Z1469 u30 30),Z2594,Z3652⟩,⟨Z795,(R (R Z1654 u92 92) u94 94),Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),Z1757,(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4018,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1058,(R u106 Z2158 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z505,Z4141,Z505,Z505⟩,(R u57 Z1245 57),Z2420,Z3488⟩,⟨Z700,Z1559,(R u124 Z2675 124),Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z396 1),Z4040,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1121,(R Z2217 u123 123),Z3317⟩,⟨Z546,Z1288,(R u57 Z2503 57),Z3566⟩,⟨Z728,Z1583,Z2753,Z3783⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,(R Z940 u20 20),(R u101 Z1936 101),(R u57 Z3117 57)⟩,⟨⟨Z441,Z4065,Z441,Z441⟩,(R u7 Z1149 7),(R u101 Z2307 101),Z3341⟩,⟨(R Z595 u92 92),(R (R Z1366 u28 28) u59 59),(R Z2566 u58 58),Z3613⟩,⟨Z770,Z1606,Z2784,Z3832⟩⟩,⟨⟨⟨Z291,Z3978,Z291,Z291⟩,(R u84 Z1012 84),Z2064,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,(R u56 Z1197 56),(R u106 Z2361 106),Z3415⟩,⟨(R Z647 u69 69),Z1485,(R Z2615 u59 59),Z3658⟩,⟨(R Z806 u112 112),(R (R Z1658 u92 92) u94 94),(R u56 Z2813 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u37 (R u1 Z1678 1) 37),Z2843⟩,⟨⟨(R u7 Z303 7),Z4002,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u84 Z1020 84) u92 92),(R u121 (R u106 Z2096 106) 121),Z3186⟩,⟨⟨Z483,Z4102,Z483,Z483⟩,Z1210,(R u106 Z2374 106),Z3437⟩,⟨Z659,(R Z1495 u94 94),Z2632,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3912,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1791,(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4024,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1074 u69 69),(R (R u106 Z2168 106) u122 122),Z3247⟩,⟨⟨Z523,Z4156,Z523,Z523⟩,(R u57 Z1254 57),(R u48 Z2439 48),Z3500⟩,⟨Z705,Z1566,(R u37 Z2712 37),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z904 84),(R u101 Z1899 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z415 65),Z4049,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u94 94),(R u124 (R u106 Z2252 106) 124),Z3323⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2523 121),Z3574⟩,⟨(R u71 Z742 71),Z1589,Z2762,Z3791⟩⟩,⟨⟨⟨Z247,Z3962,Z247,Z247⟩,(R u84 Z950 84),(R u101 Z1941 101),(R u121 Z3136 121)⟩,⟨⟨Z454,Z4073,Z454,Z454⟩,(R u71 Z1167 71),(R u101 Z2317 101),Z3380⟩,⟨Z602,(R (R Z1389 u92 92) u123 123),Z2580,Z3618⟩,⟨Z775,(R (R Z1630 u30 30) u64 64),Z2798,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u121 Z2109 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z487,Z4121,Z487,Z487⟩,Z1222,(R u48 Z2383 48),Z3446⟩,⟨Z679,Z1499,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,(R (R (R u36 Z1839 36) u40 40) u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4032,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1098 u30 30),Z2183,(R Z3262 u123 123)⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,(R u121 Z1271 121),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3519⟩,⟨(R u7 Z714 7),Z1572,(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,(R u37 Z1910 37),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R u65 Z424 65),Z4054,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2276,Z3328⟩,⟨Z574,(R (R Z1339 u94 94) u122 122),Z2537,Z3579⟩,⟨(R u71 Z749 71),Z1594,(R u56 Z2767 56),Z3824⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3966,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R u121 Z3143 121)⟩,⟨⟨Z467,Z4082,Z467,Z467⟩,(R u71 Z1174 71),(R u48 Z2333 48),Z3386⟩,⟨Z626,(R Z1393 u123 123),(R Z2591 u122 122),Z3641⟩,⟨Z785,Z1642,(R Z2802 u120 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),(R Z1737 u42 42),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z328 71),Z4015,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u106 Z2152 106),Z3211⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,(R u57 Z1239 57),(R u48 Z2392 48),Z3463⟩,⟨Z689,Z1556,(R u36 Z2650 36),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z892 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨⟨Z387,Z4036,Z387,Z387⟩,Z1109,(R (R Z2195 u44 44) u59 59),(R u124 Z3297 124)⟩,⟨Z541,(R u121 Z1279 121),(R u57 Z2493 57),Z3545⟩,⟨(R u7 Z722 7),Z1580,(R u101 Z2740 101),Z3778⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3949,(R u36 Z156 36),(R u36 Z156 36)⟩,Z932,(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z431 65),Z4060,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1145 7),(R u37 Z2291 37),Z3337⟩,⟨Z587,(R (R Z1363 u28 28) u59 59),(R Z2562 u58 58),Z3596⟩,⟨Z764,Z1600,Z2771,Z3829⟩⟩,⟨⟨⟨Z288,Z3972,Z288,Z288⟩,(R u84 Z1002 84),(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨⟨(R u106 Z473 106),Z4088,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u56 Z1186 56),(R u48 Z2345 48),Z3410⟩,⟨Z632,(R Z1470 u30 30),Z2604,Z3653⟩,⟨Z796,(R (R Z1655 u92 92) u94 94),(R u56 Z2807 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,(R u106 Z1758 106),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4019,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,(R u106 Z2161 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z506,Z4142,Z506,Z506⟩,(R u57 Z1248 57),Z2427,Z3489⟩,⟨(R Z701 u94 94),Z1560,(R u84 Z2677 84),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1123 u94 94),(R Z2219 u123 123),Z3318⟩,⟨Z547,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2506 57),Z3568⟩,⟨(R u71 Z733 71),Z1584,(R u56 Z2754 56),Z3784⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z944 84),(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨⟨Z443,Z4066,Z443,Z443⟩,(R u71 Z1158 71),(R u101 Z2310 101),Z3351⟩,⟨(R Z596 u92 92),(R Z1367 u59 59),(R Z2567 u58 58),Z3614⟩,⟨(R u48 Z771 48),Z1614,Z2786,Z3833⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,(R u84 Z1015 84),(R u57 Z2076 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u106 Z479 106),Z4094,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u56 Z1198 56),(R u106 Z2362 106),Z3432⟩,⟨(R Z649 u69 69),Z1487,(R Z2616 u59 59),Z3660⟩,⟨(R Z807 u112 112),Z1659,(R u56 Z2815 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2845⟩,⟨⟨(R u7 Z312 7),Z4003,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R u84 Z1021 84) u92 92),(R u121 (R u106 Z2100 106) 121),Z3187⟩,⟨⟨(R u106 Z484 106),Z4116,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u84 Z1213 84),Z2375,Z3439⟩,⟨Z665,(R Z1496 u94 94),(R Z2641 u123 123),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,(R Z1813 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R Z360 u40 40),Z4026,(R Z360 u40 40),(R Z360 u40 40)⟩,(R Z1075 u69 69),(R (R u106 Z2169 106) u122 122),(R Z3258 u123 123)⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,(R u121 Z1265 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3501⟩,⟨(R u7 Z707 7),Z1568,(R u37 Z2714 37),Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z905 84),(R u101 Z1901 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z418 65),Z4050,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u94 94),(R u106 Z2253 106),Z3324⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2525 121),Z3575⟩,⟨(R u71 Z745 71),Z1590,(R u56 Z2764 56),Z3792⟩⟩,⟨⟨⟨Z264,Z3963,Z264,Z264⟩,(R u84 Z952 84),Z1957,(R u121 Z3137 121)⟩,⟨⟨Z457,Z4074,Z457,Z457⟩,(R u71 Z1169 71),Z2325,Z3382⟩,⟨Z605,(R (R Z1390 u92 92) u123 123),Z2583,Z3619⟩,⟨(R u48 Z776 48),(R (R Z1631 u28 28) u64 64),Z2799,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z833,Z1712,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u106 Z2144 106),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z493,Z4122,Z493,Z493⟩,(R u84 Z1225 84),(R u48 Z2385 48),Z3449⟩,⟨Z680,Z1553,(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u20 20),(R (R u36 Z1842 36) u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),Z4033,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1102 u30 30),(R (R Z2191 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨Z535,(R u121 Z1274 121),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3524⟩,⟨(R u7 Z716 7),Z1577,(R u101 Z2732 101),Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z910,(R u37 Z1911 37),Z3105⟩,⟨⟨(R u65 Z427 65),Z4055,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1137 7),(R u37 Z2278 37),Z3331⟩,⟨Z577,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2541,Z3589⟩,⟨(R u71 Z751 71),Z1595,(R u56 Z2768 56),Z3826⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3967,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z997 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z3144 121)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R u71 Z1175 71),Z2339,Z3388⟩,⟨Z628,Z1447,(R Z2592 u122 122),Z3645⟩,⟨Z787,Z1652,(R Z2803 u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z851 65),(R u106 Z1755 106),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z330 71),Z4016,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,(R u106 Z2154 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R u57 Z1242 57),Z2401,Z3467⟩,⟨Z693,Z1557,(R u56 (R u36 Z2653 36) 56),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z894 84),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z389 1),Z4037,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,Z2203,(R u124 Z3303 124)⟩,⟨Z544,(R u121 Z1280 121),(R u57 Z2497 57),Z3563⟩,⟨(R u7 Z723 7),Z1581,(R u101 Z2742 101),Z3780⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3950,(R u36 Z159 36),(R u36 Z159 36)⟩,Z935,(R u101 Z1933 101),(R u57 Z3112 57)⟩,⟨⟨Z436,Z4063,Z436,Z436⟩,(R u7 Z1146 7),(R u37 Z2294 37),Z3338⟩,⟨Z590,(R (R Z1364 u28 28) u59 59),(R Z2563 u58 58),Z3610⟩,⟨(R u48 Z765 48),Z1603,Z2772,Z3830⟩⟩,⟨⟨⟨Z289,Z3974,Z289,Z289⟩,(R u84 Z1003 84),(R u101 (R u71 Z2000 71) 101),Z3166⟩,⟨⟨(R u106 Z476 106),Z4091,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u56 Z1191 56),Z2349,Z3412⟩,⟨Z635,(R Z1471 u30 30),Z2610,Z3654⟩,⟨Z798,(R Z1656 u94 94),(R u56 Z2808 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,(R Z1761 u100 100),(R u56 (R Z2882 u40 40) 56)⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,Z1064,(R (R u106 Z2164 106) u122 122),Z3240⟩,⟨⟨Z509,Z4145,Z509,Z509⟩,(R u57 Z1250 57),(R Z2429 u112 112),Z3491⟩,⟨(R Z702 u94 94),Z1562,(R u124 (R u84 Z2682 84) 124),Z3757⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,(R u84 Z901 84),(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z402 1),Z4044,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1124 u94 94),(R Z2220 u123 123),Z3319⟩,⟨Z548,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2511,Z3569⟩,⟨(R u71 Z736 71),Z1585,(R u56 Z2755 56),Z3786⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3958,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z945 84),(R u101 Z1938 101),(R u57 Z3123 57)⟩,⟨⟨Z446,Z4068,Z446,Z446⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3353⟩,⟨(R Z597 u92 92),Z1378,Z2570,Z3615⟩,⟨Z772,(R (R Z1627 u28 28) u30 30),Z2788,Z3837⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3999,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2080 57),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z480,Z4099,Z480,Z480⟩,(R u56 Z1202 56),Z2365,Z3433⟩,⟨(R Z651 u69 69),Z1489,(R Z2618 u59 59),Z3661⟩,⟨(R Z808 u112 112),(R u37 (R u1 Z1666 1) 37),Z2817,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465584 ok2465584)
