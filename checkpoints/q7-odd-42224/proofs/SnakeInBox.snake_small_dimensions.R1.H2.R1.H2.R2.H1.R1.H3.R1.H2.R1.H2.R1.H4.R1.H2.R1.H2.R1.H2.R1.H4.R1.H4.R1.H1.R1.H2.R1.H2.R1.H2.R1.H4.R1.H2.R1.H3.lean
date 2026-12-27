import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (lf 286739) (lf 56628003282983) (lf 5839151123) (lf 3539297)) (node (lf 927837191354318982) (lf 16174686383) (lf 123709890863261) (lf 16644472884)) (node (lf 47832446984211) (lf 136901614182553) (lf 811059) (lf 47832446984211)) (node (lf 6375612447) (lf 4899512325) (lf 3408169) (lf 6375612447))) (node (node (lf 11074084997) (lf 57727112241189) (lf 103367511405016791359471638) (lf 3391859)) (node (lf 1812111379) (lf 3691405347) (lf 12986944728738600517664) (lf 117661166649416)) (node (lf 13745439023113) (lf 4094124085) (lf 1720444884563640414) (lf 13745439023113)) (node (lf 1318945) (lf 1646665) (lf 3473719) (lf 1318945))) (node (node (lf 1122313) (lf 163830319898658) (lf 53332287234073) (lf 3383707)) (node (lf 46732801122323) (lf 93696104730989123407855638) (lf 108203214782563847118798918) (lf 16107962464)) (node (lf 7969822190145161576596) (lf 69823216705591) (lf 3285391) (lf 7969822190145161576596)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 3457353) (lf 15100813465))) (node (node (lf 7379382255801213173892) (lf 4228259887) (lf 1794139) (lf 16107372568)) (node (lf 99516339658901) (lf 31339638497305) (lf 132506789159081) (lf 99516339658901)) (node (lf 981886983952621714) (lf 9371806279240076607646) (lf 3358995) (lf 981886983952621714)) (node (lf 3557105701) (lf 778319) (lf 3473749) (lf 3557105701)))) (node (node (node (lf 1335429) (lf 127004935774371) (lf 12544200349672429731908) (lf 3457381)) (node (lf 5435957257) (lf 11879686289) (lf 53332690034775) (lf 16644489270)) (node (lf 100615582834835) (lf 11584834534455804051498) (lf 2039989) (lf 100615582834835)) (node (lf 6375596055) (lf 117111747289221) (lf 3309867) (lf 6375596055))) (node (node (lf 11074183301) (lf 89464347826474012186542088) (lf 118761685827734) (lf 3252619)) (node (lf 5570256915) (lf 11363464596172608782356) (lf 15101321425) (lf 1966159)) (node (lf 84626873552489231146975240) (lf 12685107381) (lf 2089209) (lf 84626873552489231146975240)) (node (lf 53328528777241) (lf 99135164195684672269221896) (lf 3522875) (lf 53328528777241))) (node (node (lf 40134926082057) (lf 129205167038635) (lf 123709622509769) (lf 3539327)) (node (lf 46730922074117) (lf 101717107859607) (lf 130857454854310) (lf 139653412798566)) (node (lf 1269787) (lf 69823216672799) (lf 3449251) (lf 1269787)) (node (lf 2886000675) (lf 1925325) (lf 3244363) (lf 2886000675))) (node (node (lf 95117487743109) (lf 7449468967) (lf 14967070875) (lf 117658213859356)) (node (lf 117110136316053) (lf 12416639145) (lf 1957999) (lf 117110136316053)) (node (lf 85837127663781805736230924) (lf 1564849) (lf 3424537) (lf 85837127663781805736230924)) (node (lf 99517145063587) (lf 1827023) (lf 3408215) (lf 99517145063587)))) (node (node (node (lf 1335443) (lf 100617059360931) (lf 12544200349672429617172) (lf 3408231)) (node (lf 9731940489) (lf 16174686377) (lf 69825498701855) (lf 16644522042)) (node (lf 118209782161559) (lf 105015911211163) (lf 8523800631) (lf 118209782161559)) (node (lf 12819112095) (lf 56630687899719) (lf 3391797) (lf 12819112095))) (node (node (lf 73735) (lf 97318121824393) (lf 53332287348821) (lf 3375485)) (node (lf 10403111059) (lf 103915996881045) (lf 811077) (lf 117661971955796)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 2040049) (lf 84628054252200188107210760)) (node (lf 88521357631641) (lf 114912455614661) (lf 3326269) (lf 88521357631641))) (node (node (lf 110510650499205) (lf 97318390292621) (lf 136903762043033) (lf 1966087)) (node (lf 46732801187861) (lf 104465954168982) (lf 7047274537) (lf 46732801187861)) (node (lf 10404368998033204142098) (lf 12819325087) (lf 3227913) (lf 10404368998033204142098)) (node (lf 11208532131) (lf 14027432133) (lf 3178833) (lf 11208532131))) (node (node (lf 112711552835717) (lf 16040452267) (lf 53332555816989) (lf 16107503656)) (node (lf 7822122132367603810436) (lf 136901614297257) (lf 140203907735783) (lf 7822122132367603810436)) (node (lf 121506572230797) (lf 855787295642878112) (lf 3244315) (lf 121506572230797)) (node (lf 99517145063557) (lf 1513254010252492816) (lf 3359067) (lf 99517145063557)))) (node (node (node (lf 1089541) (lf 8486285992611741450374) (lf 48934106587207) (lf 3244399)) (node (lf 14027071633) (lf 3959857203) (lf 1843297) (lf 1966147)) (node (lf 6715326495144419672198) (lf 855787295844155546) (lf 16712016089) (lf 6715326495144419672198)) (node (lf 14966579355) (lf 127008023060679) (lf 3522869) (lf 14966579355))) (node (node (lf 1122439) (lf 8560118009301034123400) (lf 53332287348761) (lf 3473789)) (node (lf 29138736029715) (lf 30239992635415) (lf 565285) (lf 126458199326806)) (node (lf 119307817394327) (lf 12684992669) (lf 3187075) (lf 119307817394327)) (node (lf 10805813401) (lf 7969930299079227113608) (lf 3211591) (lf 10805813401))) (node (node (lf 92919001391241) (lf 846773498580123788) (lf 136904298930329) (lf 92369177608216)) (node (lf 117108257235091) (lf 1515577) (lf 132506789404841) (lf 117108257235091)) (node (lf 120407060603027) (lf 105015911309487) (lf 3244303) (lf 120407060603027)) (node (lf 1351717) (lf 14832738445) (lf 3277139) (lf 1351717))) (node (node (lf 1302673) (lf 167129056133136) (lf 6510321693) (lf 2031788)) (node (lf 1237015) (lf 101716973658265) (lf 974947) (lf 1237015)) (node (lf 8117414157133615890572) (lf 1614019) (lf 3522847) (lf 8117414157133615890572)) (node (lf 1368103) (lf 5839167571) (lf 3408225) (lf 1368103))))) (node (node (node (node (lf 9518817198302440767492) (lf 56628540153895) (lf 102157552558725185994768402) (lf 3375461)) (node (lf 1187857) (lf 11879686313) (lf 121510330736797) (lf 116560447045686)) (node (lf 47832447049751) (lf 9150418326558640242840) (lf 679987) (lf 47832447049751)) (node (lf 2080595991) (lf 5704818693) (lf 3457321) (lf 2080595991))) (node (node (lf 10000375941) (lf 57728185999399) (lf 103367511432038939215052822) (lf 3424627)) (node (lf 5570207763) (lf 3691405331) (lf 12986944728738600452128) (lf 16107765832)) (node (lf 31337759301653) (lf 4094124061) (lf 1720444884563640382) (lf 31337759301653)) (node (lf 18144022470681) (lf 44535120453701) (lf 3522871) (lf 18144022470681))) (node (node (lf 22541666164741) (lf 163831125229611) (lf 123709622509781) (lf 3408255)) (node (lf 29139004497941) (lf 93696104703966975552176150) (lf 108203214782563847118798886) (lf 16644833376)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 3293443) (lf 7969822186296669536392)) (node (lf 1335331) (lf 181425459019842) (lf 3490121) (lf 1335331))) (node (node (lf 1155085) (lf 7449485359) (lf 12765570287955625000986) (lf 16644243480)) (node (lf 117108525703317) (lf 12416639157) (lf 136904835670185) (lf 117108525703317)) (node (lf 1286173) (lf 1564861) (lf 3211543) (lf 1286173)) (node (lf 2751766533) (lf 909391) (lf 3490133) (lf 2751766533)))) (node (node (node (lf 1597573) (lf 100617059377319) (lf 12544200349672429731860) (lf 3506533)) (node (lf 3288604689) (lf 16174686381) (lf 69825498701915) (lf 139650191573046)) (node (lf 118207768879251) (lf 11584834534455804051482) (lf 1745077) (lf 118207768879251)) (node (lf 86441664369572614550798358) (lf 918844288368394372) (lf 3326251) (lf 86441664369572614550798358))) (node (node (lf 13221666949) (lf 89464347826477860678582280) (lf 999917878962077846) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 11363446580124630417428) (lf 843875) (lf 1966287)) (node (lf 84628054144109948558278664) (lf 12685107373) (lf 2089201) (lf 84628054144109948558278664)) (node (lf 53328528777233) (lf 99135754527523827993837576) (lf 3195197) (lf 53328528777233))) (node (node (lf 79791760533807327459983364) (lf 1053937981860438178) (lf 123709622509721) (lf 1695879)) (node (lf 46732801155093) (lf 105015642742935) (lf 127558852591782) (lf 2031856)) (node (lf 32437673631771) (lf 11732412989545260630046) (lf 3482023) (lf 32437673631771)) (node (lf 6644097059) (lf 1794243) (lf 3260747) (lf 6644097059))) (node (node (lf 95118293082253) (lf 7449600047) (lf 1810525) (lf 16107405340)) (node (lf 99516339626117) (lf 12416639129) (lf 69826438291503) (lf 99516339626117)) (node (lf 88521223397517) (lf 1564833) (lf 3490073) (lf 88521223397517)) (node (lf 99517413499043) (lf 1958095) (lf 3424599) (lf 99517413499043)))) (node (node (node (lf 1597587) (lf 127005875298467) (lf 14564368533) (lf 3457383)) (node (lf 10805715085) (lf 132503030800529) (lf 123710025162911) (lf 1695939)) (node (lf 100615985488019) (lf 855787295844155546) (lf 7986798679) (lf 100615985488019)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 3424565) (lf 14966595743))) (node (node (lf 188423) (lf 6789194545579406164104) (lf 48934106603593) (lf 3391869)) (node (lf 84672462880915) (lf 846777897163456660) (lf 811045) (lf 16107864148)) (node (lf 84628054252200188107194376) (lf 103916399599773) (lf 2040033) (lf 84628054252200188107194376)) (node (lf 10805829789) (lf 119311039013063) (lf 3277119) (lf 10805829789))) (node (node (lf 92919001325701) (lf 103915460059301) (lf 119311307448473) (lf 1966215)) (node (lf 46732801122309) (lf 101167352037526) (lf 57731273269289) (lf 46732801122309)) (node (lf 10404369013426501156891) (lf 12819292335) (lf 3326221) (lf 10404369013426501156891)) (node (lf 11476967587) (lf 14832771277) (lf 3244369) (lf 11476967587))) (node (node (lf 112711552966797) (lf 12819226791) (lf 6241869909) (lf 16644374568)) (node (lf 7822230220957885309074) (lf 136901614297241) (lf 132507192058031) (lf 7822230220957885309074)) (node (lf 6936696433977169445004) (lf 581699) (lf 3277083) (lf 6936696433977169445004)) (node (lf 99517413499013) (lf 132505178579145) (lf 3391835) (lf 99517413499013)))) (node (node (node (lf 2483200005) (lf 8486322024707362447494) (lf 48934106587159) (lf 3285391)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 53332690051161) (lf 1966275)) (node (lf 7895918115861830975622) (lf 103366643761306) (lf 761917) (lf 7895918115861830975622)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 3359031) (lf 12819095703))) (node (node (lf 1237127) (lf 8560118009301034107016) (lf 53332287332425) (lf 3506557)) (node (lf 46730922074131) (lf 34638307581975) (lf 1603338648525766692) (lf 16107880534)) (node (lf 119307280507017) (lf 103915996946589) (lf 3195139) (lf 119307280507017)) (node (lf 10805813393) (lf 8560226109437932765320) (lf 3227975) (lf 10805813393))) (node (node (lf 110511187435657) (lf 846773498580074636) (lf 136903761928345) (lf 100065759117336)) (node (lf 99516339626131) (lf 31339772813353) (lf 136904835915977) (lf 99516339626131)) (node (lf 120409073885339) (lf 105015911309471) (lf 3260687) (lf 120409073885339)) (node (lf 2751766563) (lf 990906280989720716) (lf 3375445) (lf 2751766563))) (node (node (lf 1433745) (lf 11879702701) (lf 6241820701) (lf 100067638165556)) (node (lf 30238247673875) (lf 12416524441) (lf 974931) (lf 30238247673875)) (node (lf 1302559) (lf 1630403) (lf 3178785) (lf 1302559)) (node (lf 30239321546787) (lf 6107603027) (lf 3440993) (lf 30239321546787))))) (node (node (node (node (lf 1106053) (lf 56628540137507) (lf 1744981) (lf 3391845)) (node (lf 5435957261) (lf 97318390276241) (lf 1008927827197329612) (lf 126456051843126)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 1666396739890462770) (lf 84023517438318590189256710)) (node (lf 6375596059) (lf 117111747322053) (lf 3522857) (lf 6375596059))) (node (node (lf 11074117765) (lf 57727112241161) (lf 122060287959238) (lf 3506547)) (node (lf 1812127763) (lf 1482805) (lf 12986944728738332016672) (lf 16644636744)) (node (lf 31338296188951) (lf 4094074909) (lf 1720444884563509310) (lf 31338296188951)) (node (lf 53328528793625) (lf 40136939708425) (lf 3359035) (lf 53328528793625))) (node (node (lf 22541666230281) (lf 102816082665643) (lf 119311441764553) (lf 3441023)) (node (lf 46731190542357) (lf 93696104730989123407757334) (lf 108203214755541699262988326) (lf 16108011622)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 3326211) (lf 7969822190145161576584)) (node (lf 2617548835) (lf 1679555) (lf 3162443) (lf 2617548835))) (node (node (lf 147335631970308) (lf 4228243499) (lf 14967087323) (lf 139648178307096)) (node (lf 99516071190661) (lf 101717107974313) (lf 1117024664621465800) (lf 99516071190661)) (node (lf 33537319477269) (lf 12819308705) (lf 3277079) (lf 33537319477269)) (node (lf 3557072901) (lf 1712335) (lf 3539285) (lf 3557072901)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 12544182333624451366932) (lf 3539301)) (node (lf 5436088337) (lf 132503030833297) (lf 69825498701911) (lf 117660227125306)) (node (lf 100615985504407) (lf 11584825526706189451290) (lf 8523800679) (lf 100615985504407)) (node (lf 10805829787) (lf 954875284410613892) (lf 3309873) (lf 10805829787))) (node (node (lf 13221798021) (lf 89464347826477860678565896) (lf 122060220711062) (lf 3187075)) (node (lf 10134659219) (lf 11363464594523139899412) (lf 811043) (lf 2031695)) (node (lf 84628054252200188107210772) (lf 12685107357) (lf 2089185) (lf 84628054252200188107210772)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 3244349) (lf 53328528744465))) (node (node (lf 84122371432581) (lf 1053944579064422562) (lf 136903762043081) (lf 14227767303)) (node (lf 29139004465157) (lf 855785096552431766) (lf 1908841) (lf 17047617662)) (node (lf 32437539397651) (lf 12819325111) (lf 3514795) (lf 32437539397651)) (node (lf 3422904355) (lf 1925339) (lf 3293515) (lf 3422904355))) (node (node (lf 112711552868493) (lf 11745452199) (lf 53332555817045) (lf 16644276252)) (node (lf 117108525670533) (lf 16711622839) (lf 1648378493358686254) (lf 117108525670533)) (node (lf 121506840682651) (lf 1548449) (lf 3522841) (lf 121506840682651)) (node (lf 99517413531813) (lf 1712209) (lf 3490135) (lf 99517413531813)))) (node (node (node (lf 1597603) (lf 127005875364007) (lf 990910679573102740) (lf 3506535)) (node (lf 10805715081) (lf 16174686353) (lf 122610245099679) (lf 14227767363)) (node (lf 118209782145171) (lf 104466222637226) (lf 7986798647) (lf 118209782145171)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 3473717) (lf 10671579287))) (node (node (lf 319495) (lf 8560118009301034123428) (lf 48934106603545) (lf 3416479)) (node (lf 1220629) (lf 1499191) (lf 860229) (lf 16644735060)) (node (lf 88520954929301) (lf 12685058221) (lf 1974497) (lf 88520954929301)) (node (lf 10805829785) (lf 119310502125705) (lf 3350935) (lf 10805829785))) (node (node (lf 110511187370117) (lf 6936768500368374268044) (lf 136903762026649) (lf 2031623)) (node (lf 86321931657363) (lf 855785096552431766) (lf 7047028777) (lf 86321931657363)) (node (lf 102815008792731) (lf 12819292319) (lf 3162383) (lf 102815008792731)) (node (lf 11476983971) (lf 14832738501) (lf 3342673) (lf 11476983971))) (node (node (lf 918828892453707908) (lf 16040452263) (lf 6510321749) (lf 12081004596)) (node (lf 7822230220957683957892) (lf 12416622761) (lf 9372026984762365821102) (lf 7822230220957683957892)) (node (lf 8117414157133615939732) (lf 680003) (lf 3326235) (lf 8117414157133615939732)) (node (lf 810740302977712260) (lf 132505178546321) (lf 3318163) (lf 810740302977712260)))) (node (node (node (lf 4630683653) (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 3482023)) (node (lf 1204243) (lf 3557187603) (lf 53332690051153) (lf 2031683)) (node (lf 1253401) (lf 1548349) (lf 25502122044) (lf 1253401)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 3408183) (lf 14966579351))) (node (node (lf 1368199) (lf 1400875) (lf 53332287332377) (lf 3539325)) (node (lf 29139004465171) (lf 93694038668630720082395158) (lf 1892455) (lf 16644751446)) (node (lf 88520954912905) (lf 1564735) (lf 3227907) (lf 88520954912905)) (node (lf 15100813469) (lf 8560262138234951729288) (lf 3342663) (lf 15100813469))) (node (node (lf 110512261177481) (lf 1433647) (lf 9150593986187843240136) (lf 116558433779736)) (node (lf 117108525670547) (lf 31339772813337) (lf 136904835915945) (lf 117108525670547)) (node (lf 120409073901723) (lf 140200551833775) (lf 3293455) (lf 120409073901723)) (node (lf 3557072931) (lf 663631) (lf 3391829) (lf 3557072931))) (node (node (lf 1302663) (lf 11879702697) (lf 123709890977949) (lf 117659824472116)) (node (lf 30238650343447) (lf 16711622825) (lf 974899) (lf 30238650343447)) (node (lf 2214846487) (lf 1613893) (lf 3391779) (lf 2214846487)) (node (lf 56627600613411) (lf 5704933395) (lf 3490145) (lf 56627600613411))))) (node (node (node (node (lf 1204357) (lf 100616656707747) (lf 46734814781461) (lf 3424613)) (node (lf 3288473609) (lf 132503030833321) (lf 1826911) (lf 16107618358)) (node (lf 87421443301523) (lf 34638710399019) (lf 2040021) (lf 87421443301523)) (node (lf 4228112407) (lf 117111478853765) (lf 3195179) (lf 4228112407))) (node (node (lf 13221601413) (lf 89464347826477860678582308) (lf 122060287959190) (lf 3539315)) (node (lf 5570224147) (lf 11363464596172608782372) (lf 12986944727638820388896) (lf 14362992726)) (node (lf 31338296188949) (lf 1423171021246464028) (lf 14093884494345342271550) (lf 31338296188949)) (node (lf 18143888220177) (lf 44535120453641) (lf 3391803) (lf 18143888220177))) (node (node (lf 40134926016521) (lf 102815948431523) (lf 119311441764505) (lf 3506559)) (node (lf 29138736029701) (lf 93696104730988573316399126) (lf 130857454854342) (lf 16644882534)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 3350935) (lf 7969822190145161560200)) (node (lf 2885984291) (lf 1794253) (lf 3195211) (lf 2885984291))) (node (node (lf 86321394720901) (lf 7449468971) (lf 14832853147) (lf 116558702215196)) (node (lf 117108257235077) (lf 101717107974297) (lf 15973834922) (lf 117108257235077)) (node (lf 51131384602653) (lf 1564857) (lf 3408153) (lf 51131384602653)) (node (lf 95119098552483) (lf 1695943) (lf 3359063) (lf 95119098552483)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 12544200348022960848916) (lf 3359079)) (node (lf 5436219409) (lf 11879653521) (lf 53332690001951) (lf 16107651130)) (node (lf 118208171548823) (lf 11584834533905444192282) (lf 8523800663) (lf 118208171548823)) (node (lf 10805829783) (lf 1630279) (lf 3375413) (lf 10805829783))) (node (node (lf 7231862348606289805445) (lf 92919941079177) (lf 1777753) (lf 3219847)) (node (lf 10403094675) (lf 11363464596172608667668) (lf 860259) (lf 2031823)) (node (lf 84628054252196339615170568) (lf 103916399665325) (lf 16712081633) (lf 84628054252196339615170568)) (node (lf 10625473221738958618640) (lf 99135754527527676485861384) (lf 3277117) (lf 10625473221738958618640))) (node (node (lf 92918464454789) (lf 97318390292645) (lf 119311441666201) (lf 14362402902)) (node (lf 46731190509573) (lf 104465954168998) (lf 7047274569) (lf 17047683198)) (node (lf 50031738724379) (lf 12819325103) (lf 3547567) (lf 50031738724379)) (node (lf 87650737709102135901454371) (lf 1053962173398220994) (lf 3342667) (lf 87650737709102135901454371))) (node (node (lf 95118293049477) (lf 12819226795) (lf 6510321755) (lf 116559507521576)) (node (lf 117110136348821) (lf 101717107875993) (lf 132507192090855) (lf 117110136348821)) (node (lf 86322065875085) (lf 1515681) (lf 3195163) (lf 86322065875085)) (node (lf 95119098552453) (lf 53331750363153) (lf 3539287) (lf 95119098552453)))) (node (node (node (lf 873787397950718084) (lf 6715398561535624495238) (lf 1761367) (lf 3211631)) (node (lf 11879456905) (lf 3691421747) (lf 9371954918371161129118) (lf 14362894422)) (node (lf 118209782210711) (lf 104466222637210) (lf 7986667575) (lf 118209782210711)) (node (lf 12819095707) (lf 98531217821735768159698950) (lf 3506485) (lf 12819095707))) (node (node (lf 581639) (lf 8560118005452542083208) (lf 53332287348809) (lf 3441021)) (node (lf 15944596496403) (lf 34638441930775) (lf 860197) (lf 139652204838996)) (node (lf 88520954929289) (lf 12685058205) (lf 139654621692128) (lf 88520954929289)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 3547567) (lf 88521223381137))) (node (node (lf 110512261111941) (lf 846773498580123812) (lf 123709622395033) (lf 2031751)) (node (lf 99516071190675) (lf 104465886920854) (lf 132506789404873) (lf 99516071190675)) (node (lf 102814874558611) (lf 17114325175) (lf 3211535) (lf 102814874558611)) (node (lf 93469629776035) (lf 13758931085) (lf 3227987) (lf 93469629776035))) (node (node (lf 9961593105864873607174) (lf 16040583343) (lf 53332555767837) (lf 1966252)) (node (lf 7822230220957885309060) (lf 12416622745) (lf 1085498367650955440) (lf 7822230220957885309060)) (node (lf 8117414157133615939724) (lf 811075) (lf 3522845) (lf 8117414157133615939724)) (node (lf 810742502000967812) (lf 8855446076609906966728) (lf 3375457) (lf 810742502000967812)))) (node (node (node (lf 10000343173) (lf 1384489) (lf 103367511432038939215151126) (lf 3359091)) (node (lf 1543675923) (lf 3959873587) (lf 12986944728738600517712) (lf 2031811)) (node (lf 18143619768341) (lf 33539064504349) (lf 2089087) (lf 18143619768341)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 3424567) (lf 14966841503))) (node (node (lf 1630343) (lf 32438747488291) (lf 48933972287513) (lf 3359103)) (node (lf 46731190509587) (lf 93696104730989123407855654) (lf 61029808365639) (lf 139652339056726)) (node (lf 6789122479188201341064) (lf 34638576148527) (lf 3252619) (lf 6789122479188201341064)) (node (lf 10805780625) (lf 8560262142083443769480) (lf 3408201) (lf 10805780625))) (node (node (lf 110512261243017) (lf 3288719399) (lf 9150593986187708924056) (lf 126454038577176)) (node (lf 86321931657349) (lf 31339772715033) (lf 128108608430249) (lf 86321931657349)) (node (lf 981871590655615122) (lf 140200551833759) (lf 3326223) (lf 981871590655615122)) (node (lf 29139809902597) (lf 647239) (lf 3424597) (lf 29139809902597))) (node (node (lf 1695903) (lf 132503030849705) (lf 121510733455517) (lf 16107601972)) (node (lf 47832447000599) (lf 16711622809) (lf 811091) (lf 47832447000599)) (node (lf 4228128799) (lf 5704851525) (lf 3375401) (lf 4228128799)) (node (lf 30239724216359) (lf 6107619411) (lf 3514795) (lf 30239724216359))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x118a055c6410155141631285048afb189c28245798c4614122b0c6210a09118e2f884628abb17cc23144038bae100a2acc5d908050f0e2e683c2839f15f40e7418b8af2062a055c561015501de2ae80768aab155403b45438ab201da001c543000515162a28002874710dc1d1473185de1d0a2e3c0330f2115961f185c6831b10ec3b8407f80fe06321e8c73107a106c621a8564820f06c40834729869a1eb2373c4e10f4113d614f875289db0ba4394440386ea100a1f8c3dd07e1012e1f184ec806300c40254397806e0e5a1cac03707290e4e01b8392820b00cc08243f789b21e8a030c03900c10f961f283f6823700ec08d41198076046224bc26d0dcd086e01e821a843300f410c4217807a085a10ec03d04390fa61f4849687170de41c5439f87d613d21bdc37b073d0e6e1bd839a873b0dec1ce413d807204f23adc3e90eb5186e1cc84c68acb0fe407f841e8ab715942ad80768b6711ec30d434b8b660d2a29dc53b00051f8e02782328fc3169c31a86428fbf0dfc1d547dd8c7a0c2c2d4c5b70b51169632085a48fb7045416846f18c821bc23ecc24706291ba602d86e88ae3034c29ec151000614f42b845c7878613b42e3862f0c2d1f5e08b82d08e4f1c9c15443d987b209623c5c78b0a391f5604087d3807600f416647d186661f3e12483148f53057c18b457b8f8a10221d1c49f074610720d7c077035e1554316857a86c301ec03c83608c370c9406887a888570e6421545b38b6601da2adc61b0ab51f360ec825a8f970a2c0dd86e88f930a5c3b3446788ce0c5a374c3f50dd11f1e0358172871b0de41c6410781aa041c0a045838556160c11347c589fe101c25d47c38216109a3e0c3f908151ebe3d7830a8e870b44167810d0e851efe084813e8f7b1ed416747bb84160b3a3dcc4e90a450f561ea83d3076d1bfe27486fe8f6f037c0a347b586aa0d4c0404723851e1c8a1afc10d05a10d761ae835f01011ece08881448f63016404d47af829205ca3d6c32d062d1eae1fc84208f53152415447a783ce082412381d68f4b055c0ba47a3841a13cc26447a18526017411c479f85320c84156448987fe122420e479d80be08e2390c0fb025d154631485508bd7128439085ea8e570ba4395468b8d921454345413d812a007c09e80608f3711e428e46f785ea0aca2e7c5cf0785164621e80cb08ea04cc37b85908f330fbc1d6472d85a60b44139872c876b109c1da842c8bbf1e4c2ef851c8f2f0c8428e4795866e0aca3c9c47508151e4607e80fb0dc51e3e0f085dd852e0aaa126c321049916462c885dd0f1b0aac393c5030815160e39385828f17177c205478981fe145c160431382aa0c4a3c3c391098918e6144827b010118260d484a68adb18e430445698c5615a22a7c54f0ad9155e2ab80768a97152c2c14785841e0b3a3b8c0c50ee11e0e07c833d05a11e0608a82d28b9317241e1477f8c0a16023bec11108511dee068877988ee1dd23bbc4bb09fe10323bac43b0ee91c761bf871c8eeb0dfc208477382220b423b8c1a9009204ca3b7c07302f11db6065840c8b97081c1674541878615042e5476b80e6096a19fc1ff067e0afa2b5c5ff0ad51da608882d28ecf145410182be8ecb134410182268ec7080c26982288bcf19042f34761869a0c5a2d9c55b0c3616ca3afc4ef098d1d7608680808c7f18fc320858e84ff09fc04045c5841e132a140c2950502020229cc5390b8a0f0a3adc19908d2125a3acc3f9083d1d5e27e85248eab078434045df8c6e164e31585de8a93164c2a486370a391d4e288834105810d6e0aa835b062d0d6612283588ea309cc11c473785ea1cda3a7c5c707851d36197831686b30d6418a474b83ce075a397c34f0e5d09be2468524831b06340c8c3170636064413747498472074411d474788ea129a3a2c34d05a11d0e10580808e831bd4206473f848e095a137c26f01011cf60f6828704751cee1af82d08e730e6421446398c3a18e239bc28303da08ea39ac20705a51cce00b873186f20dec1de46e18dc212ea397c35101011cae105872a8e5b0644040472b86a60b32394c27d041608e2393c54b0b291c961f283e7077d15de2a785768e4709f404046058c6a18121e8c3bf077a0f441c647218a9217ea38fc32508f205a238ec3f90819158e2b1856f8c5e15ba38dc2fd0cc51c6614182910ced1c5e17f86728e2b114c06c81428b0f18bc2c3471388b6114c35a46078c56181a388c6710a6219ca387c45b089e1af2386c7030bed1c2e1a085248e1301dc1e185570c5e171a383c2cf05a6066c08d45fd8bfe17f2319c4a10c6618d42fc45a38a9e168a382c14906151c0e320863e8e03123425046ff890e148237ec6450b3f18ac2cf46fb8c8a1be631585ea8b33153c2cc46f78c6a159a30fc5050a3a187c32086308deb15342cb46f388f61472378c61f0a091bbe0aa83168ddb01ac12d455f8b7a151e03b85470abd1bae23c84a08dd301ac04d46e783aa087236bc1e1054d1a8622886a08bc71b5c31b454d8a9a178a126c2990551074e12d825903a60932372c6350c65183e320860e8b3719042cd46e3800601dc29d862f0aad14fe001853d8a7e14f2370c5950dbf187430446dd852e0aa236dc6350bb91b6600183c30a7a18a42e446d78a92164a36ac6350b211b4e199831104b11b4626c820f0471) (q (ReplayFast.packedGroup 6 0x14c443348798a62005a43bc039007a08e243ac5990f3d21ce2488524856f143c24685e70e061d6415b826e90e314c4330486f8a5214c4366486d807a0b6429886ab0cfe0b7434382070416044c00b486b8a621b02434c5310d65044e3da81130101219e34382dd0cfd18ce23c81a90c65219614f8341058d044e08982d090c7138c430c05f047512a6271849380ba08ea08dc19502350fae10982d2871b050400f814484eb0e6439c861b084a132c325803b07d609d424984a9079202041df83b700a20e3242fc5030f1520e621f84d5107108de003801103e9025e11a8097046d217623c863290b71b943cd4471841e137426442d588e2122c250427d85f60a3c13e87b50102043416a485982121c5242bc111088e10a242ac147031e050a261c26304be130a429c1dd0a7d21360dd884c90a313bc30d484f85220bd411a484d83660202348c8350d211c9e23a843d0e4d1b8e0ff81fb0dc515a62b481308233067408c484b81f20e3c214482985be20a2386c5250e1a1282424c1db0db114ee05d80c90a75211e40f82c2908b1c0c40e484388de1472420c51d08de172241fc6db081120f628a82030ec60e94262483b867a06841b845e18b9a178214dc0c705351c9e065851d0c7a18dc2cc85930e4d20e61bf84c08bbf0fe423a85de8c6718cc28e483783521baa2e0c5c1075d20d6298868e906715f437885990bb60ab425c840e906310a4212819d015a0462417c59f0c8a09ba416c3f9083920ae07f84390f12140c20f48298a0613ec3f7464188da190207bc2970dad03ce079800701ed209e1fc840b083a1d0e36d85e88983032c260474189f60fe41fe84c50a7616e41c9455f87e60f6a280c1e505550a4e0ab831684ff0a4c13f44c185c20784260850109fe1d0415544c183c21d0a100c4c3098208042af8392904b17342d0475d85d61ed416782d1042a1d72411c2e705a520861ff84010db1207e15082a30a7517ae21e85eb036115a62b485fa903b143c24685208e53143c2f38703083a1ca4290480f85be203a3d0c43b08ea147431b86070b2618c41bf84d50eea204c204850309f60ff43e285cf0f42078c2a2481b85da0b42405c0c508f6202c37947e786421f9c40cc5e30f2d205e13a8216814b0c2c0528815861605442ba85ce90270fec239880990121472408c1150e7117062e085e0886b10d43e0474783521d1a1cfc399098e132c3498275079a0e7a08fc47507f2143c2468793083e047c250480f86820a7c13786fd0f111f9e17087e6901b10f43c9480b8c6e164c20848098c6e164c20446ed85121bb2403c06b02f1185e0c18150831305f40c484a08b0f161c30b804a8fff097c3ff480584d2098c11346f386461bca19fc29f067d1fc62e484ad0a7d1fae10984c88eef1fc41b8458d8c0a1b6c1c181e30eed09e62ab80770a76163413c87ea90070d04291480186820c3a3ffc0770ffb163413c47fb87f610223fcc1a501fa04c23fbc3710fae18e23fac35705a11fce0c1830a875b01241d643dd87ba0f8424f47f18dda1ed23f7c2bf0bea0b023f6c04303c608b23f5c22d038a08aa3f4c4870a49069e02281a702651f9e14c861c8fcb0d241a385568fbf11b4250416782ce102a3d6c3fb0de1118e1fd846d0916118a0c0c17f030214923d1c37506ee1bc23a9c4910ea51e860ed84ad0f231f14378402f82d21044031837d005d1dc60f982b28edb0fec236840a8ea70d14292474f8a1e1af23a1c4bb0c1a182c2cc854d0556140c3b646938d2610a2394c38f09d2131a34fc5bb05360e4c15584c10d3717342ca453987e214e42e8418d818a11dc0c685670db61dd234bc2cf05a6066c056811a8d27045c1f484248ca710f406284770815193e13982188c97131c2658275073d190606080d30db118d629086fb083918be1bf84ba84df143c137462d8a2a080c268862b89561312314c4d506fe1dda00ac00b002917b62f682aa8c4f1d541554625891612443844623808a06b409940ab87fa03ec055462187fa102a075c0eb01b60f9a30ec0cb0551184e26a87de8007000c2c482408ac702940a88563020917fe1a08511053e0b7c27a82bf0beb07fc2fa4015802a004c1f345f583f6171a2f9c511057d0d7e1a6832b05d60dc41af86388be30a0c17d83708bdb1b542ce431186560c441b482588bb3016c1fa809a8b6b056c394429b85360a7429f4313809e026a13dc32b04f60a241894497891612342e785410ab2151425686f086271cbc189808088cf0a5c15f407f8666119a03ec07d00fd06c628b81b0802f194c00b43e78cae17b21efc64f0bb10f3e01e849686f70f9c1bd439b87ce0e6a1cec3e707390e5e32585b486e70f7c1b9439587be0e521c9c3df07250dce1b98396872b0dcc1ca439386e60e4a00ac015079d002e00583ce8027004c1e740178d36005a2f6c69f002d176634b80168b6b1a4c00b43cb8796005a1e2c3c5002d0de61bc80168a8b16d42a245b18b6a16c22c5c5b50b1515d62da85748aa716d42a943c38bea0f0a03bc5f500ed000e2fa8002880718a420145bb8c5216ea2dbc62f0e9d14ee317853a8b5718bc2d545558c5a15520c5c5b7031516162db85848af318ac2bc45618c6a15822aec6350ab9073e31a81ce8b4f18d42d345d78bfe17b22e1c5ff0b85173630e86128b8318742e044638c82) (ReplayFast.packedGroup 6 0x12426a83ab085e110c20986c302fa031c06180b90cda1aac32a869d0d5a0b8427e8679067204c415383210d220d343ec876106b20a4c1f38155000a019c040413185c213f42c785970b2a16942b5854b045a08a40fc825f026203e416982d7067a0d341b2869102ea0c8438241318f1a04c40d282788757189c36585350c4e02bc28686c70a1e1af428886890d960b2435284d500920a943aa86550d5a0b8428f84f909fa1b0c220817d016a030c20a866d06fa12ec306860b0b32170c15383ab06420e3c34885b50d2505f626a804905c213f415585970b2a15ac2a58623025e04cc116822902fa1ffa164c6ab088a135c40883990e7200ec30d84cb059213cc10985c107ce0fd41c383b68c4f141c057461d89fa0e7e2a482a686df0dbc1b582d0859310a416484ca84eb136c1cf40af815e1434442850f015e0b8410f851f054a13ec27e861d0d761acc065889910720aac351859704ea153440686c08c3b14c405744818dea0aaa057c6b50196144434482e1054a13ec27e861d063a0c8419286910cda19e41a685b50fa200543e680af0d8620342f285990c4d02be35580730fb206f4240817902ee02bc0aa83e7000a18e23e6c5110d120d343e885b5002a01cc06584fb09fa2294361880d0bca16643e682aa914b1aac1a687d10b6a005403987d9037a12040bc8177015e0f9c014825a8c3b13ec06584fd05c218742cb854d101a14be36185350d9509d629784db0a0e09d23bfc77f0975228e0dc85f091430e4420e416785d606e41b8416582ca059a2a8c0b50f1d150e070879483ab075410b4031806215442a147a383de1e8a44fc1ed0ded17ce14f85f290771234137883b09411f260f082db04511abe16d87c88d571aac29886ae913b0bc411a42c5830e04b215ec2c509fa0af244dc2db0d111da6176887a85e70bcc3b448958196198a3ecc2470fb20ccc44d82588fb30ccc44a87d89137003c123827a913319c40f0867e87b7120c1ed489784de1b3244ac00f00d61cba449c67111231344362488f89aa1a8a3ccc0470f3117ce1a085f28b1b03242c6462181761882446c34f063121963a086828fcf11d43f3483d88ea10423d1c06f04b509ae292826b0a411e360d6804502611d0628386888d371b6c3c645d18a621a222e6c15b062d019e0dd806702f1155617582d089cf0b6c0f084ab052e145410182c30b3a1684302854b0b9a20f425d449789a212ac28a82030f1e1a6c2624449849213bc27343e385f6016409f43e18f460f821bac3750e8103de16d80f6815702ec055403388ea14743188703103a10c42f383f90a1e123431b8593081218ec2fe83a304de09ac3ac818707c600cc250849f011a15542e883f087c30f8424b4275889209d23a0c4ff0e811fbe16f87ee907b134c41e411f8862047a210c51308410ade21882b68dc700d4371482986ea20a2415c517105518d628786348c4b0f8431245ed85ba17b20cac2e90329177e21885de90430dd4410472d8c661cb23f1c3230f351e3e16d878e81570a8c0554285850a1f8a431c51110c90c0618088628ddb0ce4376407d80f201f243bc8770ce5214626b8850802b1abc00a437b807e0dea1cec03f073922260ea82188bdb0a5c06585ed058515f62d1857c8bc3091418a440d89560fe41c8843306fe13142f0840c884310cc1c883f90956133c1bf84bb0c06182c2f385c30a9a10841d5840d01f2010405a814284a7092418d424f8702079425d400780d2001c016802104a6093c18b809b07b605b40af477786721dda141c2830cf1220e1478492910303b41f3487b869a0b3a3f1c1ef0fc512a6254823503ce0f9a43bc2e10d011c1e3198706873700fc1cd45c18f6a1f5c040444d8b8210221cfc44d073d21b634082dd0d111f5610484c88c57133c31547bd890e1c323c3c11508591d6e26784ab0f0d1c96169819b059d1a9e2eb860a8ceb1b9428e4633807600f416944a9846a008411c439783de08ea089c11310dd048e21c81228227044c43d412591121e2a089c86b10e2142427182d90a620494118843d0e3221dc33a81230c6612a40f383970416044a1cbc7bd05a61a9c08a83968227079c118843d0a62141c24c851f09c608bc441844d0e4a1ccc08a811305a2109c03c836b06c61d6c1f480b308ca03cc035817689530b6427184a88c6718cc16c84e30a6219d443e866703b212a611a84a910d919d616c84e300ae08ec0ec81ef0c6619fc333c299110118ce19086748463141c43441258a0e21ac4388125087a21a2092c83505b20d34167853109c6141c43588710a1218cc22687d704620494434423184160a3c11887250fa904961a682cf041600f433f86ab032a020433584a9064a04940ec8503110118ce283886b10e2223418e832d0c66048c43f46338d62199c2468632911b0b6408dc34d05a21d84058811a910719fc19080cb0bbe1aea440c0cb08ea220a3dec8770f7921ae299886a832b0d3419682d1059e082c445828f010206543b046ff8732186c37f84248247143c2468122824f0d041374125818a11ec3c5412387f2048c093812511021e4a091c43908ea12842fb85f90bce1b6c3ac81230869222e196884d06e122262818882910f20643cf47bd847201743de48858a621b12441c549055922063a1875890ff14c435d487d8a6219fa43dc8710a12))) (q (ReplayFast.packedGroup 6 0x17c39e470188721c022c8c48d0b211bce3cd80c30e95164641787890b2220aa015c02b056511960768178804f009c20a437981b21bca073c0e708c900b601683788e9f1c0c135472f81ce005a009c48308fe004a2b6c4d1095612ec2b6851c806f00dc01a84c48e3b0b9416846ab8d0a1c721e3c7030b3606140c187570581001e1e380068cb710ec32d46938a221a4a273c4310d550f7621884e682670f74099469f807e1a7a003c079000d18a626a86288dfb00fc41946c189f61b0235cc32510b909d6174827485af1f4c16b469386821bf227ec32509f90dde1bb87f08d1b0ccc35c46678642199a273c50f0d250e2e28b838a89a7134c273440d8a2610322f6c03f0bd9119e289872e87a3144c3ad432f865e0f42009c33300250f8e175868c87af06fc1f142a9807e119a14ec335113d09b617b8542804f0f5c01341d584da075208bc29d055100ee01d811701011c760bc806f07cd10ce219871c8e97178c157405580aa1eda39fc4e104fe124c10582348927138413f849301011cee2e586268e6301640a341f383e607ac1f3472f87f210cc450440d899e10321e6c3cd0f5111c623886728e5b03ac33647238cf2110c33645918df61d5a021c0c90085110e1db80ea84e309c40e94089819610f423a869b0bf206b404485908267151c31285d50885010e02181328e0f0ff437846d589ba083c44e469b8daa1a6a37ac48b0a49103e067840e8a03034c1c181970dea10420cbc0d30a01057e18a831b032e057a072c0e50ee11bf62f986fd0a4918a621d86288027055c129801284c7098c29143d183d61cfa1dec3d1005a0ef2364c1e30e0d022604484a68717080c3ad4027804e0e2a263c4cb098e074440b408b81161b22383c38309751c1621886b48de7039c1f346e987ea0efa1f5c2e70222050c1f586388287044404ac1430282025412f46c9811e12921efc48b0fbd07c60f481f107bd1b063f4842c8c9f193c41144fd88f613f2358c6bd08aa1ac2332c315059e09b444440398072199235cc00d02ae1f1c04046ab88ee03443e04693891a20b232fc1db0a7d19061f4842c8c530dfc30286db03c212ec32d8629095a190232dc37f0c0a1b6c2bd87748c73035c07283e68a6709ac2b285208a2b055c0b944fd81a2217c2d9447183d207c41f340a58fe60292010c021005a0eea1b7c01108e10bce3a786ce8383055c059414f821a1cea033c20f04f900fe033803f0cc6053c2e886c70a1a145436781c10d11053e01f84f1029d09d6107827d0471077e192866c83830d5c0888554836b0f9c10982ce829f019c01f86630cae195434e86ad09fa1b3c288850f0d121af417581110d1a1a440da844b038215540a08145071a0cf414080b506420164169867304260f9c06c80d50d6a19b437986310c7a16942cc83090f3e071c0ef814e836b019c01f86630d9e144434482eb0a1e1af434686910222195c27d84fd0d8606d421784470d6a11d4190851d0f1618c405a80d10b4a19b40dc813f05e21554048833d06c61eba0dac03f0d86019c33186cf0a221a24175850f0d7a1a3434881110cae0a9427d84fd08520e64352855505020dac0a08145071a02d402c867305a6084c1f380d901aa1ad4336843b08ee0c7c20585e50b321d5415640c7837e06d4040403f80ce14a432d80c70c720f6432f8451022210a401f839d0aaa0dbc140805b0289031e03385290cb614c429980c710de198436086510d521a64288868705e6141c13a868d0e2221a4351883506421e82346c1110e89031e063886e8cb70bfc176865a8d1705040a3810f00b202020dbc1b7027e1a1606f80d507cd053e27e830b029a053c36c427985de09e2146c28d036e1ba2319c213099509e6319827904ed013606f804d028d199602d80808cbf1a2c28685110d09196e33285110cb50bce10782f287b30f64286850f0d7118e6332850d0cbd189e3ed83e68c3b0374440419586421a3201ec2e9032a00f443d45d18d7a144c36345c185d20b3a221c3f1093d019e03384430ad71b3c278c52b0d9511c6109870688cb0e1c20a444380ce21ba1ecc6c90a261afa1eac4f10991046608c8424876f1aac3ec43ab8d561c8a1b2c6ab0eed0d7e355888a84fb1aac13e41958d5606521aec6ab0b810d66355884c85e31aac3ae427f8d5609fa16bc6ab0fed002e355800a80271aac00942c98d5618e213dc6ab04f50a16355835e85031aac3da42798d560d7213bc6ab0e61097e355872c84ab1aac14041918d560642098c6ab0e5d02063558080812f01cc12a83d9005205e2033c6ab0a1a144403380970ce61b1c344820f026218cc39287230cf2143436385110d12083c28786bd0f0212a426c86ca82fb0a143a583e68263144404b868900ce0ba433940c78a1e21fa04bc511012e02be2e88686812f143444285330d56141c05782f108e213741078633059e1c9413b8081012e076429886b30d82032c23a8769110e1a42057c71100cf143c05786270d7a019c22184450d8604c4352406780ce189c365850f0d7a143436380c70d4a04c429a86c28263019c2358627054a1d5428886890caa1ab405782e1088205f430e80c3064219b4348867908fe120c1a687d10029031e42884d7073210941ea84650029019e31386cb054a1d5428780af0a221a2435e850d0d8e195435682c90d4a) (q (ReplayFast.packedGroup 6 0x171a2f6c8950d6908660e8821885cb0b940f482070b961c9413b83ab00ba08ca2dec2e30fe916861cc86dc8363048c0d84547871218a21e3c511078d003617d800c8847143c211427f80f209fa148c4e10521113e17d8546838f113c0e345838a22200a2bfc5110e15001617580048a6f01ec06340e788a6039a24cc50d0d9d121624c853688bb126422e445f8932117a23ec49909090f9624c83e487d312641f4425188fa0942225c44b04a1115e22b82508a6b14d4128445988b20942296c52d04a106f60de82508a7b0e6426543898d5a14c43544291852209ea162c38903e90716162887281cb0bdc072400d838a00321a2c32b0689004e0ab8012840b081429e409f85320c8401f87970bc60e7c318859b0b4a1c0c04f457d85320c840bc817308d605243ee87968ab71384430420983d2082426c884e8a8f06fc39844d3837e0bc2261c2e707ae09dc1684497841e0ba437382770f0909ee17d879c84a321ac361415584f60b2412881550e7d071e1cc81c687171114279431780b20512130c131062d07163c2805904ed061e086808081a70c7c15640a1864a1e6a043c3210eae1a3a023c79310d500c615288990ce21aa432887af006220e424b40318ce21ebc25582db054a22643548651008e17740e2858f0b2a166c2a586df0d9200c2023c6710f5e0a9444c86a90ca20304043820309560b6c14b803f09a60dfc37084bb008e180c306859b0c1e1614357838b0eca061c130855b0141021e06986710f5e12ac14b82a5113200fc3548651010e152c36f80310f8a15f2043c0d30ce21ebc2558297054a226401f86a90ca21684018857f0b0218143c8403184060b6c14b803f05861abc0c387650f9209840438030892f080c25582db052e00fc06585ed0bba125c2c180ff01fa163c2ca83930c1e152c2de84c30f9201142a3415f8022091c1db815e8eaf0c9433583b70ced1d2e2468768854f1d2c154407d8262020403e8370800b00141534139800a04e2316c0050c591d3e002877084970014125473f800a1d3a399c0050ecd1bbe0028760805b001401646d3800a1bba13fc00504fd1a2e00287568927001424943db800a1cfa033c00500cd031e00280c6879700143454275800a09d21d5c00507550d96002836486bf00141af427d800a09f21aec00506b90d66002835885e3001417842c9800a0b221e2c00507950cce002873284f7001413d4285800a0f12140c005050909de002828084ab001413b4191800a09520b6c005032104c600281308103001404040978a0e1b2a003c00506660f4c037815502da0b2404b825b0da60914003808087130e241ed477d8922060425046dd888a1092320c77d0222112c320464f81860c9436e4119823210a22f5c3290d2112f625e864e87ab0f542f5475f8ebe17aa3d9c7d50bd51b5636a85ea8ccb12f433244c7898e17aa1f5c3eb0bd5019e03385ea86df0dbc2f545d1897a17423c2c7850bd50f6625e83d8836b06d42f546338c6617aa13ac2750bd510ae21585ea8f5f12f444847a9897a224a224c4490bd51e9e3d385ea8dff1bfc2f5461b8c3617aa325c64b0bd51ce642885ea8e531ca42f542f185e217aa368c8110bd5195e3f585ea87ef0fdc2f545c58b8a17aa279c7390bd5085610a85ea841b08342f54209841217aa109c2130bd50e661cc85ea89df13cc2f544e589de17aa107c20f0bd5136626c85ea89bb13742f544df89be17aa26dc4db0bd5135e26b85ea879f12f41e7421b897a086a10cc4bd0431087625e821c899313242f544cb899617aa1bdc4bd06f50e7625e84e4801f12f41ce400d8da217aa002c00d0cae003c00288788b5b14fc2d68326854f017c08886c50e56031a00dc01b054d1e8e24685e70e06107c13780f9067a15522a4c5490db91e2623a851c8273031c09c872a8eff1c742e446c5889e1eca2f5c5eb0d891bce14c8321054d18b619c8131068a18b2157c3250de5004e009817485370a6c1574777865a0d340b3477186b21d84122816b04b10c3614c830c8d8f122c2b241a381fa068c09645eb8a621b1a1e6c5930bd5092e3eb83ab0b961f6c18a83cd04b6092a3b1c0d70f7d193e17380110212193c16845878b0e0902232c06f08c91d3e199876102ed045e28e874f0c61023e0d68045094e023c11640b98172045a1d2c03f05321bc20e3c10b0851071616d83a4820b09bc192885b0c85028616182bf030e041200dc34300360c2418581c70142000a04fc34300360d0427a85f30612027c0e280028dc312ac1bf84d50efe1d8a2f7c1d90e3208ea2f5c5fb0e010e963c785950dbe152c26a81e10956125c3b183a50975164637082ac83971c643d141b188ea144424683f90b2203fc2f581b106920d1c0d685ef0bd2155c2d186db101a03240e5476983521ae22f0c86b006621ba2d5c5ab064d108e2468422868b0d3c2f04185868a0c2c0c285248ecf092413d82588ec30ccc1ac824511190d0e1a1830904ce148a3aec2970b651d6e19d88068e870b8c16745e38f2e178c126471d83ca214a377c1d300d60202316c6ef0101119e3b388250c590b160bf82c4886710cc3a18466839714ec40f81cb0ac109fe13f875a89f3045438e41cb89f2072c161475b80ba026a3abc2e50e7d1d2e134852288e711cc1bb884909751cf617c84e10e7911ce23987fa8e7b) (ReplayFast.packedGroup 6 0x32c17486cf0a6a10f423a80f3067a0d54165834d0d220c8433380330f1619d40ec86bd0c860f6c00786c081e71a0410582e901e60c74192837106b219b2079c53508ea198c21e86cf0d02032c10582e90066147409286bd0c7a18dc0ec873b0aee164c079866d06b204e41b840f388ea10f4065840505d2058c0d480f3005e013c39840f5832a19e2030c13b01a6025433980610d02052c35a85ed0b821a041a6869105320ba419080f50d4a12ac267837f0b2207640be823481eb09dc17480f482fb0e740be84750a69065619c866c82fb0c8435284cd0caa1a74255837f0dfa16441fd83fd0711052e03086810ce604ec2e0833d04ee0d5c1a6817d0a5e19e4174814b08f219b419c81bb00d605e430e81e706c9052e367869106420a640a5867882fb0d34348832105320d5c36782e90cf209dc19e846b0a5e052e3cb86310b4a1c0c184826f047a1af43c0817c81d710e43a540618ce60184048c1ed0cf1018633982e902760254119806101220a7433c40918a160ba4075801f01e21e0434b40618ce604ec04a800905d208cc1728061012219e419a825a82770a0c33940d38ce6083c36584d90cf20a1c174849709521e041cd85c4812b0014339405985ce112c0a1405385ce0252023c053072d00960128312800b034c0028059001b14c43514005808e003402f800509c6141c22d837b077904e619c867881eb1b9c36540d3808e034c09c80f507cd04e602380590d4a074414886ca81a7016435280050d7a017c02381d905de130c42c81090d021ad439580c7027204fc05a80d50cda139c2f28599036e01d614c80d280b3011c0ec800d05de0e84007807502220f8c39580590e6a1a440638145027e114405a80290d3a195431c868507ce1cec340866d0fea1cc43c3833d06aa00fc14c831f0d9e020c3208487055a11842c785a50e060c2c293814b09d6180a03ac047045e042403a827900ea011c07ac1ef0cf101d611780750a62003429483d908aa10bc07c804703b203d435983910f561a9c086c4ab099e18ba07ac075045e04341d584590212011c0ec800d0d6207c41bf84ab099e19f425d860b0c0e153431b877b0cd21ddc0ca878880eb08ec03a81bf027501d6117810d07560e84023800d05de051c014807504ee02041b884ed056209f41ce85cb04aa03d203ac04705de051c014822f021a0eac08483a1001a09f403a83e7073a1d2203ac42304fa011c1778147016a0764006852900ea038c0f486bf08421ada0f4c275091a1aea03ac22f021a0eac023802902120e8407a81ed03d20a1403a40f5808e00a411781090a0e03d203ac3e500ea1ec213ec2ef028e14c40238029045e042413cc3e703ce19e213ac6bb08661aca117c2ef0e56031c02c8145045e14bc11782ef0e56031c02c813f0742104c22e422f885e016422a827508b1016602382ef045e016413b82cc84eb1cac06382ef027e14c439282ef05a607e435980b505de1cd40068275081a1afa13ac00d008e00a412a866b08ee0f6405a86bb07221234413425581aa005a0c3c70f0d421a9209cc05f08ae0512023c2ef027209541058207018e061c05a827d062e011c13c83570a5a14a4147837104ea0c742ef4047808e128643786ce808f011c211c535080321ac3654047801a04e412a82070416061c063827d062e144c02380d98c7209d4342868103be00ca023c0b50a620364434843107f2011c3d185da862f21fc35e427d85de044418b8730830f031c177844f030e050212ac2ef04fa08cc11dc059027709dc12a413985de04ec02f813904fa08ca09cc13b0e261c3c006845b000a174422b805f027210bc177820b0476043424986ca8477081c1fc800d05de1fd409f86cf0c721a14340866d09ce176c25f83a5036f1d14348413b885e0034177800f094204ec19e827706ae0d341b480590d2208cc11d8207059614640db83d70d9e19b405a863906f209d423b868108ba0c7c033878b0c861b0209dc4a1001a0bbc3b9840103f2137407c810d02760eac11d85190d4a10bc1d5823b0a321af41c884ff0c2a175c211856a89ff0eac11d851907a21af226ec2ef05a1128622c852e88030bbc13e82cd027608ca13ac3790d69019e23d8674801b003402c82f0801b09d426e8067001a1b2a06cc0d90e5d0556335867702aa1a3a080c4010202107a0d7c08d035e1282046c08d094112fe38185e7091a13fc20e84bf10390cc623583308e1b017c2298146857f1c34046c08d093d09a619e81310a4a148c15f808304d21892132c3470a4507361e185c90db216243ab81cd03f6090c13282be8eaf14fc1bb81db054207ec0e7473f80d60982398c2770f760d7212fc6c5022214dc12f44c381ae0424261433186621e92138c27104b10b5616a85388e4b0d5c40d470b864a11e41cf461990d21ad2025c61900951c260dd875a8dc7016c13b87728dc311a41f4438987121dfa0d8c389036114e61c4853888e70e2423946d987121b621bbc38906ed0d2e1c4834a835f0e240d746df8712210236ec3890dc51b0e1c48828814b0e2405246af87122082356c389102908061c482008d530e243d0462987121fba306c3890fc9180e1c4870887870e241e14541871215022dbc3890b6d173e1c485ce8aaf0e242ab4077871201da2fac3890be917261c485c88bff0e242ff45c78712)))) (q (q (ReplayFast.packedGroup 6 0xa043c087002d05160a280ad028d01de03b87fc82bb0e6432541298f72186a07ac4d70c35036e1fa805b0781033e1fc803f04aa1d6205bc34506b1029e3818491069206241e381810315028e374808080e30a5427b406d819621a2034c86f0d3200d60de82748033006428380690032133410181f900da1acc435888f0996132429e838f09d200d435d406d80d208ec36640698a62006201ac3f9091a10c431a40198d9608ec367805d051613543528511044a088411184cd040607e401a821f0a6a03d4224832b014600a433681bd0d0201a400c8461091601c400a802f06e2142c29281310d6a190c03683fb0db61764329866280d314d4145836b0a161ad4367869d014e01a433140198446088411d86cf0d9614d410f81f90406133428884d50d4a017407a80290cda06f434080a306560a2c34e822503fe00d403883710262006404186250a6501c636782f70cc606a429e86bd087203fc2b4870080d306c41284023865e0cac0f9825b04ae008c1f38245056601c40348367002a02040ae874c804707cc197825b00460f9a014c32b08920a2c1db80b7005a00540ad80cf07ce01bc12d802902e5033e195829304c20d441a786ed0d1a110c11b402d86560a2c039876b005a08dc06d8514805b0a2c195876b00e60edc1f3802d0052157c0038172816f0cac145874e81470cac29a828b08d611e423a866d0d6a1d3c009c3b70c3a119400983e68033190c372805d04761b3c07a832b060a1b2c29a828b0a221a740fd8035095e12d42e785b10146158415182970db21a0400c832f07ce02dc33683270e461d3c198851c816f190c36d84790a16103c35a40a786560bdc0678370814708ec36784d501ea12bc25a86cb014e080c34e85c90b760e542db86490b4601742248535051614441108223006a140c160833d0c1a028c3858681016e198c17b802f019f0d1406340b78356172432385d70c92153c1128223047a1e34094843d016e100a051c69d0b9e16c432186e50c92166402e832b060a19b43a7837101460a9439183270b9a147400a846b0edd028e1db85030d3a07ec01a82b5043e1a04181878f0d0a028c36c8019032e0f9c00986b4814f19242cc864300ba144434e820303f607fc01a80f905760ae42b080a70db20064067866d076e0f9c0e081570d02154405940cf814e03e434e85c90c8e17f432186db0d9614d4352847904f21af420184f3019e10bc20842798a22123420d8103057e04ca0e0c66d0e46070207ac23b0d9e1b2c29a84d50d4a144434e8223040607ec0ff8691053e0d0407a84af04f215942e785830aea162c32486430482168c2d48561061e13d4053861684f30a7c288848b0afe192432185a30ac213d41ff83fb01f21af41c586b484eb1bcc04f846f014903d61a085110fc60c8c31885a50e0603d2128c53d0d7906f614b870a82ef0cac0de825102b61cfc0bb40a58b1e16942cd829706820c8405284f484d30f7437d812684ab20fc2f4424b90321bca11ec0ff0a2e089411181ff006a10e43fc84890f1a180a11dc529040607e426683d50d9508d6284887c843b1d2410e416582ca1baa119c431107508be14283c508f905fe247817f0949083e08882eb0aaa097c02d8276841721f43404207853e0d0418441f784d602342ab41f18a220d2430686dd108d07a626a843f06fe1b6c302858d03d107be02484d5087e0dfc22683af0b7e1b6c302858d01a507a6069840883cf0a2c02e41d5865601720dbc5cf038615120d2c48b0a4106662368408832b0a9443b8662831f21b4331417d804a1a2209dc48701f210aa09cc1d5062904ae106827a81fb06941a480fc823711e430440fd81fa0f1c248818a81eb0a7c2c18343061207242c340f383321b82069c3fd08e5030e134829281330a842d6409385461c1a048c0390d8901f60c7808080c3111403040638426135c29e4061873213cc212819d07d1017633b85310cf1013e1fc8431091a1ca2017c33d068217ac1b840258a5e13c436780250ce6018410382e9012a00bc35e80910a161ad4019831d00ba046c348402f89e21b3c0318691004a19cc069849900c2081c04a866301220ba439880790a16017435a84750a3a18c4381802f07ce1cec19e85250d96121c345800f0f0d00be02e84750a3a18ec2fe86310e06169421e80830caa1a74027802f016a1cb43c588370a060d0c3124063804a19cc174873100c2082c09d834d06520d7c27c837108e2024c125405d863a0c8c39686f6805f18dc2c9863d0aee10f43ca866d018a06a4017402589e2009202bc0750d210096339809501a604ec03080f30cc61b2c34080570d9e07e40128535025603d2012c53506c604e433686cf01d61af427082e900ba220c1fa873b06da009202ec2e901d61cc435e40578d021b3c35a8207041607e4174853502fa138402e866d01860c9407581a90f361af431e84450b3215dc38f8063032a0dc439d8057070e17bc1e0879f013201f4348419584ee0dac1fa827e80bb0ba41ac837106aa09dc1ed805d07ea00943e581f682fb1ad433c812b0cda0d6430e8371067a09dc1a6806b0afa1a42095c6a50882003c01f80c3064a03ac23c81a90d721e6c35e84870c6218f431d842d0c1e153c2fe80f90c5604ac1d384a681e703cc365414b863a0c841b8834d0d2103ce29586630d02) (q (ReplayFast.packedGroup 6 0x13bc04083f5077e014407f80110da2085a07fc3990232018c1f340eb81de1184283821f0942198c34e82f30d7a1234285820b10ee1d5407582530a6611fc324813900b903be2838663012e04a425084cd043e018417986bd03ce03bc2fb85f90e061b94246869d01fe0ffc29940ef8872123441b825301de005427282850ebe13dc34883b307620fb4407849f0d1211ac32b861d082903be1c280ee81ff079c0a58439091a1a741d0841f083a03fc1c783950d121d7c31985bb002a1b7c1f9831d09ee13a442285f7106e094c2858073058a08920a5c439091a195434e85e70df217dc322852504d6207427484f707da129424f817f035a11bc30141438a16082a02ec2530d12195434e820b0eaa226c13a801300ba1a4209cc5b50b320a8a009c1bd04a6195434e8275030a004c3484129911e14c426a86a4821f06140f3816704b609da038c3f500e1041e094853d067a04e2077c48300e6157a06ac47f04a5024629882e1012101f616782d1042a01f2067c2eb0285024614e886c810f00fc288867a80f714c414a407981de094a034c29f0682200437a81510aea173a02bc13106310136285866e809702d4070877904a500c6135804a802f12842988231002e142443e88990062013202ac1870e061bfa026c86b0a62015c12981b905fe194414a8185009a02041248371069e09dc348868705b601a2026c53100ae21ac23a803f0ca21a6414a811d02f60134217845b08a21a8c35d8547091a17e432181ae809b14c402b825310d611d40dc82ff020e013407c810f0d7600cc2468431019e021c1bf80550d45013629881b905fe05041c680b5010e21e428e82590c7a21d434840318a6208c4284887d00ae094c0dc82ff030a0b34118850910fa01e403d886b0a62015c12981b905fe194400b8699052a0cf411a804d029603542f086a910fe1a8c26d80910061035629880d4846b21ac11885310a1221f43288699052a116c22886a30d76151c3218896829708c4284887d00f201ec298805704a606e417f804d02960356043823501aa09e4348414b90d614c411886510d320a542f086a910fe1a8c29882ff0462142443e805704a6052c03c807b0372083c02a8039066609641b041af84d606ba12fc6e304bd0a4e0dc825281c7038c12941e3830a094a0cdc25904a5034e30286db08ea037c20481e301a505b60ab829302da0c6c0598189033609e2129c2530cd90906120830c85a71c7436f42cd83160dc2165c2e70ec50b262d885ce84f70d3433242538a6219aa0efc53103bd002e190831d000f14c433186910372096413d868500fe0f9c037817302b6001c141800a80ff055c129817300d601cc098807f002909ee12c86850f4a09ea160c4d304890afe37a848b04d60d2a15ec5ab0c190aee0a8856f0aad0ac614b80ae84730c943934235864208d20fec4ab09a200dc1e881fd0d5d087610e823885471bcc348429d8a62009214ac0170ce102fe1fe80bf08150a3e1e68434816f0e3c309405d816e0172011c02300b900a6014805c805b00b402e4013802601720bbc17700b9011e023805c84e309c402e428d8e120172072c0e500b9057e0af805c85171e9c02e42898c5a0172143c74f00b90a16224805c800f001c02e42838e660172140c34500b909fe369805c84a7094c02e427d8e7a017213dc6ab00b907ce0f9805c84f31a3402e425b851a017212cc3b700b9095e14e805c84ab0b5c02e42518be20172124c2c900b9091e188805c848b0a0402e407f80fe017211ec7cf00b908ee3e5805c844b1dac02e42238e6e0172035c06b00b90886124805c80df01bc02e41ed848e01720e9c1d300b907ae12c805c80e701cc02e41e584ae01720e5c25b00b907060f5805c83570a1c02e419783da01720c5c28900b9061619c805c824b0cec02e4113866a017206fc4750db618142bd883c818707c415e40c181761c8201ec32f00b9005e3658231007a198400b866b00ae065a01ec197046204740c5866b10d608c4065811d007a1a4406081130d4611d419087890c6e164c3ba40c1807a1a4411880cb08ea178a01ec23101960a9419680c308ea00f434388670a9206ac04340178462005c19686910cc2001434385090cfe058c43780c110d5005e43585290d9a142433f823101861984002868702c6030434882fd00ba1c641db88a3002e04c406f80470a32113a060c475052e198401f86990ca20d041908789006618c431e86370b36169438185990b260c2c10381850dea158c43181c901820ab43ba871903b20c0435140c1818215c2061c86b0a521b3417e8719018600cc35d81250cc2052e0dc80d508a2042c0a0412588ea147431b85930c621c0c01986bb054a0bf408e80cb087a1c9c406812510ce044c0ec86d50fb60454007833d0d81030e38c805d0a521b344358475007e0a9417e86990ca20c8434881570dde0dc40a5813106a20d3c343868d052e02d406a8661087a219c37681d90d36167432180c28357072c02e418b8d96062c0cbc5090cfd062e33080c50d9621ac21e80a109fa18dc08985930ef21a8a02bc0d10d96100402b8687052e0284192863d0c6e1d742cc859305b60ab433881d90ef61a8c38c830080af0014338840101a21b2c0f0886f064a1e6c019863d0d7616641f18056806300c43434189848a01720c0c1dd03ca) (ReplayFast.packedGroup 6 0x56c12940e582de094a06fc17104a5036e0b5825281b3056412940d782ae094a05bc51f0909029e28f83e8814714ac250409d8efa07da04bc511014d00de01b8200812b13ec0fe40238a12008a048c34704c501fe16e864e807b11dc01e407d87f60662036c1e702a9018621e874680b7145c0804059854a024202ac50903e5005e2948016800f1424003400384ce000a006c00d0d49014e32a85310ca101464388662809f1a74298869880970bec063844706f20f2a00dc7030b4a0a64190803f0036093201ec0c5035205a201cc1ab09b2011a016c1830ac500761a182bb0615001e17b800680231b74113400983da0c6a003c6cb00121a2400881c10a86094c00e80b501d21ad429a852b03ce12842888007041219cc016803d0d2100b632a869d06461f8c01986a90c621af40c386a50e06135c37f40078a56128429a80090d1214440f3847b0382070c32a84ab005a1a9413e8673000e080c01c8691053e0c8c3f1861f0c6218dc30786070d920dd201cc1ed0502086c0eb402d88f61dd42c986370059007600881c102260aca008c03904fa19cc1d0863900121a2432a869d022614d429581e701ca0acc250800707ce0764288850b013a1ad423a80110d7a1c1424683f900761d6407c80b30292012c2fb85f90b361c0c15b84630db6037c09381cd003a102a025c3f9091a08cc24f808d0c86157429c403b8bce1be42fb86450465004620b8010807318e400486890caa1a7435281130a6a14ac0f3825701ca0acc250867307ce076428881290a161ad423a843b0cb616fc2fc86430efa08cc35e810b016603cc216838f0c261e64020813f0342031c1ef825d0c050026297800901c200ec01c80e90d6a0b9c02584a10066097c35e404b82260b9c0a785bd06ae092409a83708077094c04a821f05ce0c74191869104f60b0201cc00901d21ad4352804b0b2618dc070879b04a500b601e87e30d2100860bc82528013142c35a800905ce02541788113031606fc159837103b207cc1ab810901660b2c00380530082016c21786a500421af402c84750cb603cc2df80b70859008620b845d0a5d002604a821f05ce044c15984bd03e5001e26684a1001204a401c86b509a21b2c0108663000e094c016820b0a6a11dc01d86910582014402a86bd07f21234382804f0bb617dc0b24055850a079c0e3802280a31a2428883a10a3a00cc31880550d7900ee01c86cb0a6a00b4105800704a6008433184d100121ad409483a109420c8c3f180330c621af40c3859b0e060fac34480190afe04ec431402d800e094c01c80210cc61b2c26880090d6a04a41d0803f01a200b4344889b00320a5c3c7858f0b2e166c2a682c301f214d427386bd030e13ca016c2530942083c35e8325006614d2003c0070d22058c01c80210cc6087c36584d100121ad432a869d025212842668535021e1a24016820b0eaa226c13a402d8d1209b40f984c7038e0e3c13486bc800f00e401086cb060a0cb40034021843e00e436584d102520024030820b00da0ca40108285005a05dc0ad803b04c100b60f38015050e00b201dc1630e46096419481bb051a08ec03f8051045d008601c86cb0a6a128401c86cb00c201b4266800902521344010868905be1ad412980c50d3a0e8421e81a9005712d441e85e50b26153c2fd81a705aa046a010c20b06521ad41718535069a1d1443d8475042a084c03e82530352031414786bd073200ec31383f500a2008401583ba80fb0d34171832906be0d6c0c8406d80c2082c01c86cb09a2002435a812909421a4403680970d120b8c0518253066e01f406b833d06aa0d4c1b480d90d7a09bc32186470db6175c2fe811e81b30cdc39c827e81af0b8c0f3837080fb0d640dd835300f9028e21e84b51015025e01c80090d6a01b423a843d0d221344250801905be17cc2ce859f0db619140348071896a1042034c5a70682144434e80c5017614943a9858300d2099c363406d807214ba030c0390d9614d401c86cb0252002435a84d10053047410f81950fce08e4348802904a500e6004853110d2005c3308129043e1ea4284820b10d610f403682e1094213343f382390e4e1a44129831d096a0a2441e806b0bb60a0c027815d0d7500460c380d702161f0c07980b28017047400581de8013134400485070a5d00260a18507012e04a400484a100c21af424680eb099a004412981df00e20282008c11d0a0e04a4250810f030a1a2444d800700321a4a004c0eb012e12842838129099a00e435e848d0146142c105875500120b64175868900321a4c0de819b0d2100260948507012e03ac26684a10072028c28587550416002400886bd01b20c740c281d504a61a4423c810505320e7c19e81b5113503660948507012e03ac26684a10072142c3aa820b0d7a123408e80d905e21a2444d80190d2606f4003825281b3079c250825b0a6e094c1b8833d0209028e2858507099a04a404b80eb00721af425080d9091a114c105875501460f9c06d825b0a6e016c129814705b20bac0de868881b7128417886891136006434981bd0d22094c0ea816c8147114c1c380e701b611fc17882530d12226c0de40718c6218f43818599103a03dc274868900e20bc201cc4530732168430d849509de00e405140eb812e141c09484cd043e03bc0758399088a168430d853d092a))) (q (q (ReplayFast.packedGroup 6 0x198c21e800b043e11d405182b300aa01c435e850f091a00ec13787830eb101c60f381e30f021f6c1398219069a09dc07a873900d609c2024c423014602dc15a806904160b8c0f381e3000e198c21e800b08ea101430885670b0216fc2fc82330d7a010405a872d0c4600dc1d080490c26117c425812e806f1af432a869d0846028c3528063095614343be803709d604ca020c2e303c6108c15981d900aa1e043ed811503f209dc1b580b3045201ac06c80410042026c1e9847c80d3108c0038663087a195434e800b08ea028c202803f0fce07842f688390982022434d86a5070612c42b385810c8604340e282bf04d620142e4848d0d3e00a201cc4230146001c331843d0caa1a7400584750d12144416f803909aa01e402481ef07de159c2c086430ff2030403b87ed021100e621180a3016e00e432a869d000e198c34481b10d7a002c16f843d043e11d4352808f0032134403e80690122167436d807080d31a7421180070cc610f4344800b05be00e432a808f00d201f600580190846028c32486430b461b6c2f9807c80d3002c34e8655000e198c21180a3016e1a2401c808f09a2006435281b10d7a0b7c21e821f0122167436d806900fb0c9c25a85af00fa1502048c0a30a22078c2f980e10d21023e00582df084610f4051808f015602642fb86010bf2166c2a780908157002c16f8423087a028c32486430a9e168c048c6db0b1a024204cc08f00160b7c05184230362144421e84750efa026436d858d0c4220343b685cf0a0616dc2e486d90b6216e43ab832707260c1c11f858308ce159204cc2df01461444211859d0ace188c099833f068e0c9c37a82c8811f002c16f80a30a22108c21e80c90176023c2fb86010bf217f42cd87030a9e161407e86db01a6030c25884b9080e01143c68505057208a2047c0bb0192002c16f80a30a22108c21e8475013a192432186450b46161406984b10972101c04785790bfe026204ec0bb0192028c2888423087a002c23a877d013a12b40ed82a10022158430287c4813b02ec0648423087a11d4051853b0db2122c04e40118b020b7c05185110846023c03b80108073002c00386630d120b7c211843d0caa1a7420281e1056217b441c803902161302003c0070017101400e8422800f108c0518007041602ac00580b68157001c10587550caa1a742118475014600cc354851d0d7a061c31e859901ee1a2417583e302221a443cf80b501a20a4c0a040a7804203fc03780d701ce057c1f34093864a03da03ac075029a060202cc0dd01d900be2838024803f029c212401d8e2201ec32a80a30d3a1ad400e866302fa06c435e843d0a2211d438c82950126136402c820b0226095c0cb82f50412213c111872d041a007c0d480f1015a02ac22f813d084e00bc3de40ab89260ed40c9819f06e1016614a801d0cc605f435a86550d3a17b402c80ab06fe0472055c6b508ea0074331843d02fa0a5c28080a30caa1a7404f85b30bda0a942888025107a176c2f2859901fa046c0ee84b30f5a02aa08ec4b9021710f4051851108ea1a6c2ce8643023a0d1c15340938caa028c34e86b5003a198c0be81b10d7a0094255810b0742003c22f8093041620c412b40938d6a028c0be851108ea007401286550d3a0a942f682970eea176c2f280930de216641fd83890235042e14a80250e321a94270810b0416044c0cb884f079e0792085c4ab052a1ad400e8663087a028c0be85110caa1a742f68059052e042c275811d107a176c08686f101260fec1c4411d8146144425c810d887a11d4044869b0ace17e432181c50265042e0518297007212ac21e81b10a22043441e85db02161c0c04981a5071104360518297007206c425c810b88ea10f428084ab05561a7c2cb85c90a9a1db201cc43d096a20f425b8480803b049400b80a3000e082c01f811d0caa1ad40be8475052e043409c843b06fe0a54005803909b200cc28e86751026202435e86310c6e16fc2fc864307fa16942c9877d0ef61dd40f18293016a094419e85250a46121c27487b307ce042c09f83d7085a0104098838f0d220ea41f7801c821b001c105817d052e11d432a869d007e12ac14a8139001610ec1bf851d0c3e204c31b83fd0c0e0e2408641398d4a017c003820b02fa0a5c23a87190146047414a8291001613842ad81d10066147402385ef07ce061c31e81450b3204e4149413b905e0b1a09cc0d1055904d605b80a2823319cc090866305260462083c76d036d02ae2a086d90ae6054c05540e1856a041a018c703014612b41bb83e10a7e00c40d2407986fe034a026c04d0cb2197403c8256809b038402640db81b60c62076c0ed07cd04ae2838662824b005c3394121823a1c6c32c40c780be137c389870d10aa0eac063411d85f61c5a08dc20b02fa063c2f685dc8147028c43786ca8233038c386410f8ea20872079c509000e198a070c19705f203cc07040c38122042436e81210185042636e80770455024631187930bfe0af43614077812201da039c0e900e60082083c4d7020d0236046813281c3038415940c78256031a013c0270041029e214819d014d03c60b180f0820305cc12940ff82ea094a079c12504a503be0d9825280d701ac129406f80de094a076c0ed04a503ae0dd825281bb037412940e181c2094a039c07304a503a6241825281cf) (ReplayFast.packedGroup 6 0xa5c0518001000e108c23c8325014218c431e863b0b36169438185990bfa024c03f8121002e141c3318673000a1a441a08343040e049c2c1857f06161af4243814d00ea111c21380cd01f2000c0e482c6800b028c38c80070846075414580b706f2031c352800500171af421b883a800b0fdc0254001809e00440028019001a004c285800104160b840f0824b0d22004c10f834d03c6005417686648003014c008850b0416108c237846b0032003426880a30a1a12ac00281e30a360004348806d069a002c00a82ed06e100062e480210b2a152c2cb85fd0b1e1c0c2d283c30b1215040f082e1000e108c051875305320d0c1d2860300021564022848d045a10e4045401583c60d3411e8014801b001c30c800d00320044002850b04160b840f0824b0d22078c1a6823d0a0e005600581e30d9600540f3805903da0c6407281ea801b006421180050026003424d850b0416014c011400d8032142c1058005004a014c211846f0146146c01185c90042123424e801b0b76165c00683730b860eb2012c019000a001c094861900a6142c105801b004700fc211846f0146146c2e485330c7e00860f082e105361b5a00dc0070c32108c0518487091a168418b4019802201ec012401180261d0421180a3000a004c008850b04160b7403d829500a600640cd80590016079c0f180a7002a08840f5806b01be015a00cc69106820c8401a809f08de029400d80b90c620b4a00ac0a700e6035400a40118026050c05781e1000a0b8415284230146014c01a86910a0e087c0f184230146017436580e901aa079c008400b83c603bc0758249026202040c480db03d500160028050800300040548240800b002c0f1842301460a4c1758005048a004c28380e30031002e009812b0016004c07185070526078c0038423014603cc432801704160a5c01081190ce61a94128833d00461a44190802908d603fc0138149088e1ac418587e1024d00a619084cf052e108c051850d09561e5c30f86310c6e166c2d287030c0e0c2c3a981270dea093c01680a9040a0b1a011c0e30526078c098806b048e0402010c4230146082c14981e301c601cc283821f05b61d5402e86cb006a03540f3869100230054110815f03ca07ac03781f48017002c008812b03c6108c051829305d6001407182c10a0e006628580b703ce0dc413b835500d6008408080d502c208dc0e54011800e004432e400b8146001c005804d010e108c00e88650256001c026820b0242108c00e80a30526141c07181190ce602dc00c86bd088e0fdc1e5401981c6078c1498251067a141c35282970846028c20b848d086e09bc1cd86490c86191c2d486e50bae016c00c81f9027603e408183d702621a4419088430d59006626c84ca8017001c00580178caa141c326400b81e6082c003886500160142009c0070c31002e21180a305b6078401a869103c6001c14986190a0e038c00986cb00e603540054011802e1ad2005c2850029001e051842308ea002c00385310a1221f401f81e100221f9c21e80cb05c220e404486910d36013c02981d50b3a17e4321810d04d6123424586bb0b6e14e425381a1003202bc176834d04a9006630681ff055100460288017000f001c005842308ea1a7432a8663087a006406280110d521474033863d0c6e17e42bb859300c200f4208808507e217542a9838300c9004602a81e70022001c331842301460064062847503520a3c35e831d064a0c8c105869105c60d343ed823d0045004600386630032195434e800b0d120b7c019802b00220c8c014402b8016108c0c680c5035210f401580a28067002c211818d018a10f432486430c8e153c36d85fd034e1db429c80608053028c28880c5084610f4005847500521b6c2c680d3017e194c3b685cf06ee12e428186d90b1607ec0e7824304ce0992014c00b08460b7c0c680a30a2203140d4843d0ace16042fc81a7034604b4021806100ee03ec2fa83f1044e197c2e940198846001c331843d0caa1a74005821f08ea028c202803900661aa428e86bd0c6218ec30787030bfa006402a802900820b6443b803b0e5a012404180368083006402a80290081015609a84228033108c23a80a30072147431887030b361a7400586550d521a9401986bd000e198c10f868905be1b2c008801909a20242008c42308ea028c28e863d0c6210f431d85fd00160b7c04b85110c6e164c310854f0e06166c37280550f16188c2088503070618a4008834703e2076c2e34055884611d428e86310c7617f4381809c8073078c21180070cc6002c10f80a3080a02dc0f380390052010416c812310ee1af401d872d0382012403581ca809309dc1ae82110e8500ee0f381e308460acc02a87810fb60454139834d04ee0dac059806b0042036423e83c903a500a60f180070cc6002c10f8423014604a4268802904160b8c024872d056600ec02a86430c8e1b6c2eb85fd023e01c435e404980c60dba01dc0290416002c01d81288053002c2688129000e198c014842280830ad421180a3016e079c0038663087a195434e800b08ea1014034820b0092192432186470b0a1b6c2c685d70bfa188408f86bd00f20102024c423014602dc15a80690416001c331843d0caa1a74005847500921b6c0f4858d0c421a9401d8079816a041c396403b85c6079c0f18423000e)) (q (ReplayFast.packedGroup 4 0x179c30785fd000a198c00586a5001e0e0442b86bd091a02541d1400b8146000c285820b005e001433182eb0012108c00080a10c7617f431887030c1e078423c83250ada0df4255865509a200fc1d0820f0d7a0dec2468105022e0cf400582cf048a07e434884c50ea60e9420c808c8017001c38982eb0846068425183ed077204dc16840098a0e028c001850b0416000401781e10012198c1608691063e0a6421180a10c7a166415680bd019a02d431887030caa00fc0038031074a0f8429983ff0d7a111c06740098006142c105802f000b0784000842305c20aba001c0070006000435a850910fa1a0c21180050039000e00388650a0e142c10580010846000c002c2db03c206f2001c6730caa142c1058297000612ac05180870002001c2118325014218c431e86370c76169438185990c0e17f403f81210cc60014352800f099e093c0048691068215fc185814d07c100263528001084611e4051871903aa002c05181d50846111c1408425003e012c2348008800b142c10580010846028c050863d0b3201fc33181210c621c0c2d2829708f2021c00184ab064a187c3398007000a1a441a0826f06161bd40a685410ab1001602f80a30e32108c0ea80b709c20a44023810f0e920f3c1f3831901621c52001c00710ca028c28580870416) (ReplayFast.packedGroup 1 0xe000434a85070d39000600386190a0e002405180030a16082c01781e1007e00042118479064a02842b686310c76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h50 h54 h60 h61 h62 h96 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z924,(R u57 Z2080 57),Z3764⟩,⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1217 96),Z2370,(R Z4031 u60 60)⟩,⟨Z509,Z1440,(R u57 Z2927 57),Z509⟩,⟨(R u7 Z714 7),(R u50 Z1728 50),Z3509,(R u7 Z714 7)⟩⟩,⟨⟨(R u65 Z64 65),Z974,Z2194,Z3835⟩,⟨(R u1 Z392 1),(R u57 Z1250 57),(R Z2458 u64 64),Z4106⟩,⟨Z548,(R u62 Z1507 62),(R (R Z3232 u61 61) u64 64),Z548⟩,⟨Z758,Z1818,Z3577,Z758⟩⟩,⟨⟨Z141,(R (R (R Z1046 u5 5) u22 22) u53 53),Z2241,Z3881⟩,⟨Z450,Z1364,Z2615,(R Z4149 u56 56)⟩,⟨Z595,Z1566,Z3324,Z595⟩,⟨(R u96 Z803 96),Z1870,Z3656,(R u96 Z803 96)⟩⟩,⟨⟨Z189,(R u7 Z1137 7),Z2276,(R Z3956 u56 56)⟩,⟨Z478,Z1408,Z2692,Z478⟩,⟨(R Z651 u69 69),Z1605,Z3401,(R Z651 u69 69)⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1973 7) 37),Z3712,(R u50 Z879 50)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z947,(R Z2138 u58 58),Z3780⟩,⟨(R u7 Z341 7),(R u96 Z1222 96),Z2383,(R Z4047 u60 60)⟩,⟨Z522,(R Z1469 u61 61),(R u122 (R u121 Z2976 121) 122),Z522⟩,⟨(R u7 Z723 7),Z1756,Z3524,(R u7 Z723 7)⟩⟩,⟨⟨(R u65 Z69 65),Z994,(R (R Z2220 u105 105) u123 123),Z3854⟩,⟨(R u1 Z405 1),(R Z1311 u58 58),(R u128 Z2469 128),(R Z4124 u56 56)⟩,⟨Z567,(R u96 Z1527 96),(R u128 (R u96 Z3297 96) 128),Z567⟩,⟨Z771,Z1840,Z3596,Z771⟩⟩,⟨⟨Z161,Z1058,Z2254,Z3886⟩,⟨Z455,Z1375,(R (R Z2642 u113 113) u123 123),Z4161⟩,⟨Z599,Z1572,Z3333,Z599⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z3665,(R u1 Z823 1)⟩⟩,⟨⟨Z285,(R u7 Z1148 7),(R u101 Z2317 101),Z3972⟩,⟨Z482,(R u96 Z1425 96),Z2806,Z482⟩,⟨Z678,(R u128 (R u96 Z1641 96) 128),Z3434,Z678⟩,⟨Z892,(R u101 (R u71 Z1999 71) 101),Z3718,Z892⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z954,(R Z2143 u58 58),Z3786⟩,⟨(R u71 Z361 71),(R u96 Z1226 96),Z2392,(R Z4062 u60 60)⟩,⟨Z529,Z1487,(R u57 Z3012 57),Z529⟩,⟨(R u71 Z739 71),Z1773,Z3564,(R u71 Z739 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1002,Z2224,Z3873⟩,⟨(R u65 Z424 65),Z1331,(R u54 (R u50 Z2547 50) 54),Z4132⟩,⟨Z571,Z1532,(R u128 (R u96 Z3308 96) 128),Z571⟩,⟨Z785,Z1845,Z3604,Z785⟩⟩,⟨⟨Z180,Z1105,Z2259,(R Z3931 u56 56)⟩,⟨Z459,(R (R Z1390 u89 89) u123 123),(R u50 Z2651 50),Z459⟩,⟨(R Z621 u5 5),(R u96 Z1582 96),Z3353,(R Z621 u5 5)⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),Z3689,(R u65 Z840 65)⟩⟩,⟨⟨Z292,(R u71 Z1171 71),Z2333,(R Z3995 u56 56)⟩,⟨Z488,Z1429,Z2837,Z488⟩,⟨Z687,(R u96 Z1653 96),Z3445,Z687⟩,⟨Z904,(R (R Z2034 u38 38) u56 56),Z3733,Z904⟩⟩⟩,⟨⟨⟨Z35,Z966,Z2172,Z3821⟩,⟨(R u71 Z369 71),(R u57 Z1242 57),Z2435,(R Z4095 u56 56)⟩,⟨Z540,(R Z1497 u125 125),(R u128 Z3095 128),Z540⟩,⟨(R u71 Z746 71),Z1799,Z3570,(R u71 Z746 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1021,Z2230,Z3877⟩,⟨Z443,Z1355,(R u54 (R u50 Z2560 50) 54),Z4142⟩,⟨Z579,(R u96 Z1540 96),Z3318,Z579⟩,⟨(R u96 Z796 96),Z1866,Z3644,(R u96 Z796 96)⟩⟩,⟨⟨Z184,(R Z1126 u118 118),Z2268,Z3940⟩,⟨Z470,Z1394,Z2680,Z470⟩,⟨Z632,Z1590,Z3385,Z632⟩,⟨Z864,(R u101 Z1940 101),Z3703,Z864⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1206 u22 22) u32 32) u56 56),(R u62 Z2345 62),(R (R Z4014 u22 22) u60 60)⟩,⟨Z493,Z1434,(R u57 Z2920 57),Z493⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),Z3467,Z704⟩,⟨Z917,(R u57 Z2067 57),Z3759,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z926,Z2086,Z3775⟩,⟨Z334,(R u96 Z1219 96),Z2373,Z4041⟩,⟨Z512,Z1444,(R u57 Z2928 57),Z512⟩,⟨(R u7 Z716 7),(R u50 Z1732 50),Z3512,(R u7 Z716 7)⟩⟩,⟨⟨(R u65 Z66 65),Z979,Z2195,Z3837⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),(R Z2459 u64 64),(R Z4110 u56 56)⟩,⟨Z549,(R u62 Z1510 62),(R (R Z3233 u61 61) u64 64),Z549⟩,⟨Z759,Z1819,Z3579,Z759⟩⟩,⟨⟨Z155,(R (R (R Z1047 u5 5) u22 22) u53 53),Z2250,Z3882⟩,⟨Z452,Z1365,Z2616,(R Z4150 u60 60)⟩,⟨Z596,Z1568,Z3325,Z596⟩,⟨Z811,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3658,Z811⟩⟩,⟨⟨Z247,(R u7 Z1139 7),(R Z2299 u61 61),(R Z3957 u60 60)⟩,⟨Z479,(R u96 Z1421 96),Z2693,Z479⟩,⟨Z652,(R u128 (R u96 Z1636 96) 128),Z3424,Z652⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1974 7) 37),Z3713,(R u50 Z880 50)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z948,(R Z2140 u58 58),Z3782⟩,⟨(R u7 Z342 7),(R u96 Z1223 96),Z2385,Z4049⟩,⟨Z523,(R Z1470 u61 61),(R u122 (R u121 Z2982 121) 122),Z523⟩,⟨Z728,(R Z1761 u114 114),Z3525,Z728⟩⟩,⟨⟨(R u65 Z70 65),Z995,(R Z2221 u123 123),Z3861⟩,⟨Z410,(R Z1312 u58 58),(R u57 (R u50 Z2490 50) 57),(R Z4125 u56 56)⟩,⟨Z568,(R u96 Z1528 96),(R u128 (R u96 Z3299 96) 128),Z568⟩,⟨Z773,Z1842,Z3599,Z773⟩⟩,⟨⟨Z163,(R Z1072 u69 69),Z2256,Z3920⟩,⟨Z456,Z1384,(R (R Z2644 u113 113) u123 123),(R (R Z4162 u56 56) u60 60)⟩,⟨Z602,(R Z1574 u32 32),Z3335,Z602⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),Z3666,(R u1 Z827 1)⟩⟩,⟨⟨Z287,(R u7 Z1149 7),Z2329,(R Z3976 u56 56)⟩,⟨Z483,(R u96 Z1426 96),Z2824,Z483⟩,⟨Z680,(R u128 (R u96 Z1642 96) 128),Z3437,Z680⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),Z3719,Z895⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z958,(R u122 Z2159 122),Z3789⟩,⟨(R u71 Z362 71),Z1227,Z2415,Z4084⟩,⟨Z531,(R Z1494 u89 89),(R u57 Z3013 57),Z531⟩,⟨(R u71 Z740 71),Z1787,Z3566,(R u71 Z740 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1017,Z2225,Z3874⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1335 u89 89),(R u54 (R u50 Z2548 50) 54),(R Z4136 u56 56)⟩,⟨Z572,Z1534,(R u128 (R u96 Z3309 96) 128),Z572⟩,⟨(R u96 Z787 96),Z1849,Z3610,(R u96 Z787 96)⟩⟩,⟨⟨Z181,Z1107,Z2264,(R Z3932 u56 56)⟩,⟨Z460,(R (R Z1391 u89 89) u123 123),Z2657,Z460⟩,⟨(R Z623 u5 5),(R u96 Z1584 96),Z3380,(R Z623 u5 5)⟩,⟨(R u65 Z843 65),(R u101 Z1933 101),Z3691,(R u65 Z843 65)⟩⟩,⟨⟨Z293,(R u71 Z1172 71),(R u62 Z2335 62),(R Z3996 u60 60)⟩,⟨Z489,Z1430,Z2839,Z489⟩,⟨Z699,(R u37 (R u1 Z1672 1) 37),Z3446,Z699⟩,⟨Z907,Z2049,Z3735,Z907⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z968,Z2174,Z3823⟩,⟨Z386,(R u57 Z1244 57),Z2436,(R Z4096 u56 56)⟩,⟨Z541,(R (R Z1498 u89 89) u125 125),(R u62 (R u54 Z3178 54) 62),Z541⟩,⟨(R u71 Z748 71),Z1813,Z3572,(R u71 Z748 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1022,Z2234,Z3878⟩,⟨Z444,Z1358,(R (R u50 Z2565 50) u58 58),(R Z4143 u56 56)⟩,⟨Z581,Z1543,Z3319,Z581⟩,⟨(R u96 Z798 96),Z1867,Z3645,(R u96 Z798 96)⟩⟩,⟨⟨Z185,(R Z1128 u118 118),Z2269,Z3943⟩,⟨Z472,Z1396,Z2681,Z472⟩,⟨Z635,Z1591,Z3386,Z635⟩,⟨(R u50 Z868 50),(R Z1957 u118 118),Z3707,(R u50 Z868 50)⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1210 96),(R u62 Z2348 62),Z4017⟩,⟨Z496,(R u96 Z1437 96),(R u57 Z2921 57),Z496⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),Z3469,Z705⟩,⟨Z919,(R u57 Z2070 57),Z3760,Z919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z932,Z2117,Z3776⟩,⟨(R u7 Z338 7),Z1220,(R Z2376 u126 126),Z4045⟩,⟨Z515,Z1447,(R (R (R u57 Z2929 57) u58 58) u61 61),Z515⟩,⟨(R u7 Z720 7),Z1749,Z3515,(R u7 Z720 7)⟩⟩,⟨⟨(R u65 Z67 65),Z980,(R (R Z2217 u105 105) u123 123),Z3840⟩,⟨(R u1 Z398 1),Z1288,(R Z2460 u64 64),(R Z4111 u60 60)⟩,⟨Z552,(R u62 Z1519 62),(R (R Z3234 u61 61) u64 64),Z552⟩,⟨Z765,Z1822,Z3589,Z765⟩⟩,⟨⟨Z158,Z1051,Z2251,Z3883⟩,⟨Z453,Z1366,Z2618,(R Z4158 u56 56)⟩,⟨Z597,Z1569,Z3327,Z597⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),Z3661,(R u1 Z814 1)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R u7 Z1143 7),(R u101 Z2304 101),Z3959⟩,⟨Z480,Z1422,(R Z2694 u114 114),Z480⟩,⟨Z664,(R u96 Z1638 96),Z3427,Z664⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z1988 71) 101),Z3715,(R u50 Z884 50)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z950,(R Z2141 u58 58),Z3783⟩,⟨(R u7 Z343 7),Z1224,Z2388,Z4057⟩,⟨Z525,(R Z1472 u61 61),(R u57 Z3010 57),Z525⟩,⟨(R u71 Z733 71),(R Z1763 u114 114),Z3550,(R u71 Z733 71)⟩⟩,⟨⟨(R u65 Z71 65),Z996,(R (R Z2222 u105 105) u123 123),Z3866⟩,⟨(R u65 Z415 65),(R Z1313 u58 58),(R u57 (R u50 Z2497 50) 57),(R Z4126 u60 60)⟩,⟨Z569,(R u96 Z1529 96),(R u128 (R u96 Z3300 96) 128),Z569⟩,⟨Z776,Z1843,Z3601,Z776⟩⟩,⟨⟨Z178,(R Z1075 u69 69),Z2257,Z3921⟩,⟨Z457,(R Z1388 u89 89),Z2647,(R Z4164 u56 56)⟩,⟨Z605,(R u96 Z1580 96),Z3337,Z605⟩,⟨(R u1 Z828 1),(R u101 Z1901 101),Z3668,(R u1 Z828 1)⟩⟩,⟨⟨Z289,(R u71 Z1167 71),Z2330,(R Z3977 u60 60)⟩,⟨Z484,(R u96 Z1427 96),(R (R Z2829 u53 53) u56 56),Z484⟩,⟨Z682,(R u128 (R u96 Z1648 96) 128),Z3439,Z682⟩,⟨Z901,Z2011,Z3722,Z901⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z961,(R Z2165 u105 105),Z3791⟩,⟨(R u71 Z365 71),(R u96 Z1228 96),Z2421,Z4085⟩,⟨Z535,(R (R Z1495 u89 89) u125 125),(R u57 Z3014 57),Z535⟩,⟨(R u71 Z742 71),Z1788,Z3568,(R u71 Z742 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1018,Z2227,Z3875⟩,⟨Z440,Z1341,(R u54 (R u50 Z2553 50) 54),(R Z4137 u60 60)⟩,⟨Z573,(R u96 Z1537 96),(R u128 (R u96 Z3310 96) 128),Z573⟩,⟨(R u96 Z790 96),Z1853,Z3613,(R u96 Z790 96)⟩⟩,⟨⟨Z182,Z1123,Z2265,(R Z3933 u60 60)⟩,⟨Z467,(R Z1392 u123 123),(R u50 Z2663 50),Z467⟩,⟨Z628,(R u96 Z1585 96),Z3382,Z628⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z3696,(R u65 Z849 65)⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1174 71),(R u62 Z2341 62),(R Z3999 u22 22)⟩,⟨Z491,(R u96 Z1431 96),Z2856,Z491⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),Z3449,Z701⟩,⟨(R Z914 u114 114),Z2056,Z3756,(R Z914 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z969,Z2191,Z3830⟩,⟨Z387,(R u57 Z1245 57),Z2437,(R Z4097 u60 60)⟩,⟨Z546,Z1500,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z546⟩,⟨(R u71 Z749 71),Z1814,Z3574,(R u71 Z749 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1023,Z2236,Z3879⟩,⟨Z446,Z1362,Z2594,(R Z4144 u60 60)⟩,⟨Z583,Z1553,Z3321,Z583⟩,⟨(R u96 Z800 96),Z1868,Z3651,(R u96 Z800 96)⟩⟩,⟨⟨Z186,Z1129,Z2270,Z3951⟩,⟨Z473,Z1397,Z2682,Z473⟩,⟨Z641,Z1597,Z3388,Z641⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1962 7) 37),Z3708,(R u50 Z873 50)⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1213 96),Z2359,Z4026⟩,⟨Z499,(R u96 Z1438 96),(R u57 Z2922 57),Z499⟩,⟨(R u7 Z710 7),Z1712,Z3479,(R u7 Z710 7)⟩,⟨Z921,(R u57 Z2074 57),Z3762,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z945,Z2126,Z3778⟩,⟨(R u7 Z340 7),Z1221,Z2382,(R Z4046 u56 56)⟩,⟨Z520,Z1449,(R u122 (R u121 Z2975 121) 122),Z520⟩,⟨(R u7 Z722 7),Z1753,Z3519,(R u7 Z722 7)⟩⟩,⟨⟨(R u65 Z68 65),Z992,(R (R Z2219 u105 105) u123 123),Z3841⟩,⟨(R u1 Z402 1),(R Z1310 u58 58),(R Z2461 u64 64),Z4117⟩,⟨Z558,(R (R Z1521 u22 22) u32 32),(R Z3237 u61 61),Z558⟩,⟨Z769,Z1825,Z3591,Z769⟩⟩,⟨⟨Z160,Z1054,Z2253,Z3885⟩,⟨Z454,Z1367,(R (R Z2641 u113 113) u123 123),(R Z4159 u60 60)⟩,⟨Z598,Z1571,Z3328,Z598⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),Z3663,(R u1 Z817 1)⟩⟩,⟨⟨Z284,(R u7 Z1145 7),(R u101 Z2311 101),Z3971⟩,⟨Z481,Z1423,(R (R (R Z2748 u113 113) u118 118) u125 125),Z481⟩,⟨Z668,(R u128 (R u96 Z1639 96) 128),Z3433,Z668⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),Z3716,Z891⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,(R Z2142 u58 58),Z3784⟩,⟨(R u7 Z344 7),(R u96 Z1225 96),Z2389,(R Z4061 u56 56)⟩,⟨Z526,(R Z1473 u61 61),(R u57 Z3011 57),Z526⟩,⟨(R u71 Z736 71),Z1765,Z3563,(R u71 Z736 71)⟩⟩,⟨⟨Z87,Z999,Z2223,Z3868⟩,⟨(R u65 Z418 65),(R Z1314 u58 58),(R u54 (R u50 Z2542 50) 54),(R Z4127 u60 60)⟩,⟨Z570,Z1531,(R u128 Z3307 128),Z570⟩,⟨(R Z779 u32 32),Z1844,Z3602,(R Z779 u32 32)⟩⟩,⟨⟨Z179,Z1103,Z2258,Z3924⟩,⟨Z458,(R (R Z1389 u89 89) u123 123),(R u50 Z2650 50),(R Z4166 u60 60)⟩,⟨Z609,(R u96 Z1581 96),Z3339,Z609⟩,⟨Z833,(R u101 (R Z1904 u69 69) 101),Z3670,Z833⟩⟩,⟨⟨Z290,(R u71 Z1169 71),(R u62 Z2332 62),Z3990⟩,⟨Z485,Z1428,Z2833,Z485⟩,⟨Z683,(R u128 (R u96 Z1651 96) 128),Z3443,Z683⟩,⟨Z902,Z2029,Z3724,Z902⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z964,Z2170,Z3820⟩,⟨(R u71 Z366 71),(R u57 Z1239 57),Z2432,Z4088⟩,⟨Z538,(R (R Z1496 u89 89) u125 125),(R u57 Z3015 57),Z538⟩,⟨(R u71 Z745 71),Z1791,Z3569,(R u71 Z745 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1020,Z2228,Z3876⟩,⟨Z441,Z1347,(R u54 (R u50 Z2554 50) 54),Z4139⟩,⟨Z577,(R u96 Z1538 96),(R u128 (R Z3311 u126 126) 128),Z577⟩,⟨Z795,Z1865,Z3620,Z795⟩⟩,⟨⟨Z183,(R Z1124 u118 118),Z2267,(R Z3934 u60 60)⟩,⟨Z469,(R (R Z1393 u89 89) u123 123),Z2679,Z469⟩,⟨Z631,(R u96 Z1586 96),Z3384,Z631⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1938 101),Z3701,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1175 71),Z2342,(R (R Z4013 u22 22) u56 56)⟩,⟨Z492,(R u96 Z1432 96),(R Z2908 u118 118),Z492⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z3458,Z702⟩,⟨(R Z915 u114 114),Z2058,Z3758,(R Z915 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z970,Z2193,Z3833⟩,⟨(R u1 Z389 1),(R u57 Z1248 57),(R Z2456 u64 64),(R Z4098 u60 60)⟩,⟨Z547,Z1506,Z3211,Z547⟩,⟨(R u71 Z751 71),Z1817,Z3575,(R u71 Z751 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1034,Z2238,Z3880⟩,⟨Z447,Z1363,Z2606,Z4146⟩,⟨Z593,Z1564,Z3322,Z593⟩,⟨(R u96 Z801 96),Z1869,Z3653,(R u96 Z801 96)⟩⟩,⟨⟨Z187,(R u7 Z1135 7),Z2275,Z3955⟩,⟨Z477,Z1402,Z2683,Z477⟩,⟨(R Z647 u69 69),Z1598,Z3390,(R Z647 u69 69)⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),Z3710,Z878⟩⟩,⟨⟨(R u71 Z331 71),Z1215,Z2362,(R Z4030 u56 56)⟩,⟨Z503,(R u96 Z1439 96),(R u57 Z2926 57),Z503⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),Z3508,(R u7 Z713 7)⟩,⟨Z922,(R u57 Z2076 57),Z3763,Z922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
