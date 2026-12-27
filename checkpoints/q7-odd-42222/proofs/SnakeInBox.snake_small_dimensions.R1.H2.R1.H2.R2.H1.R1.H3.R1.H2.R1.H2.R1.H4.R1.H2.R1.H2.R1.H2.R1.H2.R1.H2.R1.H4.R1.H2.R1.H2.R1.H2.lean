import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455112319016) (lf 286725) (lf 286725)) (lf 103915996995733) (lf 123709622509769) (lf 141304358969585)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 103916399599773) (lf 53332690051153) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 125358687682646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 954875284611965122) (lf 68727060930605) (lf 3391845)) (node (lf 57727112241189) (lf 62128917192777) (lf 17114783975) (lf 14362402902))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 12282405017) (lf 6376104027) (lf 3162371)) (node (node (lf 30238650343447) (lf 1695939) (lf 30238650343447) (lf 30238650343447)) (lf 35738356211759) (lf 1933541) (lf 3359035)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 57729796874249) (lf 62129856929839) (lf 3457393)) (node (lf 32438747488291) (lf 14698602707) (lf 17114816731) (lf 98966247473176))) (node (node (node (lf 756688309946753158) (lf 126455917625396) (lf 756688309946753158) (lf 756688309946753158)) (lf 864791196094234776) (lf 53332555702301) (lf 3178761)) (node (node (lf 10330573015638421454868) (lf 16913031292) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 140200551866527) (lf 1108016365720617126) (lf 3408201)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 62129856716849) (lf 3539325)) (node (lf 91277957943850287122169894) (lf 1540282755513507862) (lf 70927023595583) (lf 139648178307096))) (node (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3473689)) (node (node (lf 102265185861787) (lf 15033172047) (lf 102265185861787) (lf 102265185861787)) (lf 1597507) (lf 66528037642313) (lf 3473751)) (node (lf 1368103) (lf 13758931085) (lf 1728691) (lf 12080701492)) (node (lf 62125695639569) (lf 53332287348761) (lf 70927023808609) (lf 131951865233436)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649252048936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 170428463505446) (lf 119311441666201) (lf 141304358772929)) (node (node (lf 46732801155093) (lf 109964048269376) (lf 46732801155093) (lf 46732801155093)) (lf 139101174472877) (lf 106390194929471083827036192) (lf 3391789)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 56630687899719) (lf 139104127639725) (lf 3457383)) (node (lf 57727112224777) (lf 101553901283135817486237712) (lf 16577781943) (lf 15301927012))) (node (node (node (lf 1368199) (lf 139649520484396) (lf 1368199) (lf 1368199)) (lf 16711606441) (lf 16846135515) (lf 3252619)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956063) (lf 15839568068) (lf 3350935)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 99135754527527676485861384) (lf 69826438324327) (lf 3375481)) (node (lf 129205167038635) (lf 12544200349672429617172) (lf 2072701) (lf 10201096216))) (node (node (node (lf 9887797112474236461060) (lf 139650057355316) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1531963) (lf 139103322218715) (lf 3211535)) (node (node (lf 10268893333) (lf 116561655005256) (lf 10268893333) (lf 10268893333)) (lf 9371810785588751483038) (lf 57731273498697) (lf 3162443)) (node (lf 2885984291) (lf 1794243) (lf 111225898279995991730552880) (lf 3441023)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 1720445434923302974) (lf 100066027552796))) (node (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 35738221977645) (lf 69825498701911) (lf 3244315)) (node (node (lf 51129237069845) (lf 16643981391) (lf 51129237069845) (lf 51129237069845)) (lf 1630403) (lf 108807751488355205487820872) (lf 3211615)) (node (lf 56628540153895) (lf 647239) (lf 991317) (lf 12885426183)) (node (lf 132503030833321) (lf 53332287332425) (lf 70927023611969) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 12282388647) (lf 123709622493337) (lf 141304224686305)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 139100905971869) (lf 9445746397716005191840) (lf 3391797)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 127008023060679) (lf 139104396091565) (lf 3391851)) (node (lf 10920940892388331929608) (lf 132506252353737) (lf 141303956299993) (lf 16643981319))) (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 16711688373) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 819742003801809030) (lf 15302418532) (lf 819742003801809030) (lf 819742003801809030)) (lf 69823216705583) (lf 1612349146718330950) (lf 3473729)) (node (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 972891882211819716) (lf 132507192090855) (lf 3506553)) (node (lf 90673421238059478307602444) (lf 121510330671253) (lf 141304224522429) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 13087719478) (lf 1302673) (lf 1302673)) (lf 105016045559963) (lf 139103322218709) (lf 3326223)) (node (node (lf 10805780617) (lf 126457259802696) (lf 10805780617) (lf 10805780617)) (lf 70922862583841) (lf 62129454243881) (lf 3178833)) (node (lf 55528088969251) (lf 5436448837) (lf 1153054011731837104) (lf 10201653272)) (node (lf 62125695688745) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 13087506460))) (node (node (node (lf 14027202705) (lf 12482895930) (lf 14027202705) (lf 14027202705)) (lf 68723839311917) (lf 105785658223678075989245982) (lf 3522847)) (node (node (lf 51131384569877) (lf 123159530176596) (lf 51131384569877) (lf 51131384569877)) (lf 55530505183301) (lf 16040960235) (lf 3342687)) (node (lf 88859811084653856798556166) (lf 1695943) (lf 1024053) (lf 1597575)) (node (lf 12282405043) (lf 66526963769417) (lf 70926621089889) (lf 11274838056)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116559775957036) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12282290327) (lf 136904298930377) (lf 141303956250817)) (node (node (lf 116560313385109) (lf 138551351017536) (lf 116560313385109) (lf 116560313385109)) (lf 9298023808193998979228) (lf 1876069) (lf 3424567)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 8855504637150434525356) (lf 3309935)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 16980599019) (lf 17046757502))) (node (node (node (lf 40134926016521) (lf 116560312827956) (lf 40134926016521) (lf 40134926016521)) (lf 12953395353) (lf 53332555816989) (lf 3482023)) (node (node (lf 13745439023113) (lf 16107724912) (lf 13745439023113) (lf 13745439023113)) (lf 106115691405495) (lf 135255904018630) (lf 3178821)) (node (lf 123705863954585) (lf 972891882211803272) (lf 8855513644349823500462) (lf 3375485)) (node (lf 3288719399) (lf 990909030104334484) (lf 1139548160517701820) (lf 126454038577176))) (node (node (node (lf 927837191354318982) (lf 117659958689846) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224227823600260169882) (lf 139103053717709) (lf 3211543)) (node (node (lf 32437673631771) (lf 139651399532616) (lf 32437673631771) (lf 32437673631771)) (lf 96718788228421268288176160) (lf 62129454227529) (lf 3391829)) (node (lf 29139809902597) (lf 14832771277) (lf 2023635) (lf 11275395112)) (node (lf 35737416605713) (lf 48934106603593) (lf 70927023841393) (lf 117658213859356))) (node (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 139101174472891) (lf 140202699612375) (lf 3326247)) (node (node (lf 121506572230805) (lf 136353669906516) (lf 121506572230805) (lf 121506572230805)) (lf 97926681079912863791333380) (lf 1941613) (lf 3473761)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 17114800375) (lf 1695879)) (node (lf 1482805) (lf 123709622509781) (lf 141304359002361) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 131952670539816) (lf 548869) (lf 548869)) (lf 12685058197) (lf 136904298930391) (lf 141304358969569)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021037) (lf 53332689952801) (lf 3506473)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1026932878649893058) (lf 139104396091627) (lf 3457381)) (node (lf 26940786663433) (lf 53331750363153) (lf 17114783959) (lf 15033171975))) (node (node (node (lf 581639) (lf 131952938975276) (lf 581639) (lf 581639)) (lf 16711606453) (lf 6376087579) (lf 3187075)) (node (node (lf 47830836387863) (lf 14227767363) (lf 47830836387863) (lf 47830836387863)) (lf 35738356211743) (lf 15839568068) (lf 3391803)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 99135754527527676485877828) (lf 69826572574823) (lf 3482023)) (node (lf 58827831861283) (lf 1744981) (lf 17114816699) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (lf 1116998272919437480) (lf 68725987057693) (lf 3227913)) (node (node (lf 10330573011789929414664) (lf 17046683715) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 140200551833775) (lf 1108016365720617126) (lf 3424585)) (node (lf 8265006124671624741008) (lf 1679555) (lf 62129722499121) (lf 3359103)) (node (lf 11879702699) (lf 1540279456911376406) (lf 69826438225983) (lf 92369446043676))) (node (node (node (lf 5436219409) (lf 136351656640566) (lf 5436219409) (lf 5436219409)) (lf 68723839311931) (lf 1826911) (lf 3490073)) (node (node (lf 119857371906203) (lf 15301640271) (lf 119857371906203) (lf 119857371906203)) (lf 565315) (lf 66528037642281) (lf 3490135)) (node (lf 30239321546787) (lf 15906611405) (lf 137455463973042) (lf 12214255623)) (node (lf 62126769446929) (lf 66526426882121) (lf 70927023808577) (lf 136349911810076)))) (node (node (node (node (lf 1589382) (lf 98967589650476) (lf 1589382) (lf 1589382)) (lf 170428463505430) (lf 136903762043033) (lf 141304224751857)) (node (node (lf 46731190509573) (lf 12885549120) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472861) (lf 106390194929469984315408416) (lf 3457327)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 98530627489893313900199942) (lf 139104396091621) (lf 3506535)) (node (lf 10920688686960707141640) (lf 101553901350691461298487312) (lf 16577650871) (lf 15436144742))) (node (node (node (lf 1630343) (lf 100067638165556) (lf 1630343) (lf 1630343)) (lf 16711606425) (lf 14832853147) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638576148527) (lf 1892455) (lf 3375425)) (node (node (lf 35736342732817) (lf 136355548954736) (lf 35736342732817) (lf 35736342732817)) (lf 114912455614661) (lf 69826438324271) (lf 3424633)) (node (lf 102266259734699) (lf 119311307530437) (lf 14020102025498287898684) (lf 13087473688))) (node (node (node (lf 139271) (lf 102266795671606) (lf 139271) (lf 139271)) (lf 1414164371881812010) (lf 139103053766869) (lf 3244303)) (node (node (lf 88520954912905) (lf 117661166649416) (lf 88520954912905) (lf 88520954912905)) (lf 1581121) (lf 57731273498665) (lf 3195211)) (node (lf 2886000675) (lf 1925315) (lf 111225898279994892218925104) (lf 3506559)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 14093889002892771967038) (lf 102265050841116))) (node (node (node (lf 14026940553) (lf 12482797626) (lf 14026940553) (lf 14026940553)) (lf 35738221977629) (lf 53332690001951) (lf 3277083)) (node (node (lf 33537319477269) (lf 16912449615) (lf 33537319477269) (lf 33537319477269)) (lf 1728707) (lf 7449976939) (lf 3244383)) (node (lf 30239724199971) (lf 778319) (lf 991285) (lf 12886007872)) (node (lf 132503030800529) (lf 53332287332377) (lf 70926889525345) (lf 100066832859176)))) (node (node (node (node (lf 1409392645) (lf 11543273516) (lf 1409392645) (lf 1409392645)) (lf 12819292327) (lf 136903762026697) (lf 141304224686273)) (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3473717)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (lf 7896134315035445444742) (lf 139104127590605) (lf 3211631)) (node (lf 10920940892388331913224) (lf 123709085524113) (lf 17249018073) (lf 16644104312))) (node (node (node (lf 40134925950981) (lf 13087703092) (lf 40134925950981) (lf 40134925950981)) (lf 12148088985) (lf 1810525) (lf 3350935)) (node (node (lf 963857191877664902) (lf 15435874371) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705567) (lf 1612349146718330918) (lf 3506497)) (node (node (lf 53330676293657) (lf 139654620758136) (lf 53330676293657) (lf 53330676293657)) (lf 936859236700815496) (lf 140203907735787) (lf 3539321)) (node (lf 1062952877965025450) (lf 990910679573217476) (lf 1153060609606910172) (lf 117657945423896))) (node (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 9224227824150620029098) (lf 123709890928797) (lf 3457297)) (node (node (lf 14563942553) (lf 131954818023496) (lf 14563942553) (lf 14563942553)) (lf 11806208975238779502624) (lf 66527500754985) (lf 3211601)) (node (lf 29140078370853) (lf 6241787981) (lf 1153054011731607728) (lf 10469212167)) (node (lf 62126769446959) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 109961632350236))) (node (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 68723839311901) (lf 140202833862875) (lf 3178785)) (node (node (lf 85837127663781805736280084) (lf 125358553464916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042054213) (lf 15906726059) (lf 3375457)) (node (lf 88859811120685952352403462) (lf 1827023) (lf 827477) (lf 13422362631)) (node (lf 12550840499) (lf 53332287234073) (lf 70926621089857) (lf 13087604776)))) (node (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (lf 9076653868811560468630) (lf 136904298930329) (lf 141303956119745)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 59930162274341) (lf 3473719)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 44535120453641) (lf 9298240007368015970476) (lf 3342703)) (node (lf 32438613270563) (lf 8855446076609906966672) (lf 16980599003) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 16711688361) (lf 53332555767885) (lf 3522821)) (node (node (lf 18143619751945) (lf 16643981379) (lf 18143619751945) (lf 18143619751945)) (lf 140200686117047) (lf 135255904018598) (lf 3227975)) (node (lf 123708011454617) (lf 630851) (lf 9372026984762365821102) (lf 3391869)) (node (lf 7449485359) (lf 990910679573102740) (lf 1153060608667254972) (lf 131951596797976))) (node (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 1548349) (lf 139103053717661) (lf 3375385)) (node (node (lf 32437539397651) (lf 14227767375) (lf 32437539397651) (lf 32437539397651)) (lf 11806492703664705503264) (lf 62129454227497) (lf 3539285)) (node (lf 55528894308389) (lf 15906513101) (lf 2023603) (lf 11543085063)) (node (lf 62126769446957) (lf 48934106603545) (lf 70927023841377) (lf 123155772080156))) (node (node (node (lf 29138736029715) (lf 126456320278586) (lf 29138736029715) (lf 29138736029715)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3375401)) (node (node (lf 103914654638229) (lf 138552693194836) (lf 103914654638229) (lf 103914654638229)) (lf 117111747322053) (lf 62129722712165) (lf 3490145)) (node (lf 1384489) (lf 62127843418185) (lf 16712130791) (lf 14227767303)) (node (lf 33538661720085) (lf 119311441764553) (lf 141304359002353) (lf 117659019165736))))) (node (node (node (node (node (lf 548883) (lf 136350717116456) (lf 548883) (lf 548883)) (lf 103366241173652) (lf 123709622509721) (lf 141304358969537)) (node (node (lf 29138736029701) (lf 12885450816) (lf 29138736029701) (lf 29138736029701)) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3309867)) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (lf 1026937276964839618) (lf 132507057873069) (lf 3359079)) (node (lf 57727649128487) (lf 62127843385361) (lf 17114783927) (lf 15033491552))) (node (node (node (lf 1122439) (lf 136350985551916) (lf 1122439) (lf 1122439)) (lf 12953510041) (lf 14967087323) (lf 3195139)) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956087) (lf 1876164) (lf 3522875)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 99135754527523827993837576) (lf 62129856897071) (lf 3506545)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 16846250171) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 136351522422836) (lf 24740957921293) (lf 24740957921293)) (lf 1116998272919437464) (lf 105181121517887267174711324) (lf 3178765)) (node (node (lf 10330573015638421454856) (lf 17047249022) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 140200551833759) (lf 62129454243941) (lf 3457353)) (node (lf 8265006124671490523280) (lf 1794253) (lf 111225898279995991999184944) (lf 3383707)) (node (lf 12819243183) (lf 12617996333166656798742) (lf 1720445434923434078) (lf 94568469331996))) (node (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33539064504349) (lf 53332690034775) (lf 3522841)) (node (node (lf 1286173) (lf 15435874383) (lf 1286173) (lf 1286173)) (lf 581699) (lf 62129453998121) (lf 3539287)) (node (lf 30239724216359) (lf 15906480269) (lf 1024121) (lf 12214919222)) (node (lf 91882494582086001678942224) (lf 48934106505241) (lf 70927023743073) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (lf 170427993604118) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 83418980732527781374738436) (lf 116561118134336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996946589) (lf 141302345490653) (lf 3178801)) (node (node (lf 86441664369572614550798358) (lf 125359358771296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 98531217785703672605851654) (lf 132507057823917) (lf 3539303)) (node (lf 10920940892388331929636) (lf 123709085556937) (lf 2039929) (lf 16107044871))) (node (node (node (lf 1122313) (lf 102266661453876) (lf 1122313) (lf 1122313)) (lf 12953493673) (lf 14967070931) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638576148511) (lf 61029942616103) (lf 3408193)) (node (node (lf 53330676293661) (lf 138554572243056) (lf 53330676293661) (lf 53330676293661)) (lf 119311039013063) (lf 69826438291503) (lf 3449251)) (node (lf 128654538801323) (lf 117112149942421) (lf 141304224653533) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 105565330604086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1414164371881811994) (lf 139103053766813) (lf 3260687)) (node (node (lf 10805780629) (lf 123158724870216) (lf 10805780629) (lf 10805780629)) (lf 70922862583869) (lf 66528037642343) (lf 3260747)) (node (lf 24741763391523) (lf 1925339) (lf 141303419363565) (lf 3539327)) (node (lf 1450033) (lf 9076798002144061571222) (lf 141304358887647) (lf 105563585773596))) (node (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 68723839311925) (lf 69825498701855) (lf 3326235)) (node (node (lf 51129505521677) (lf 17046683727) (lf 51129505521677) (lf 51129505521677)) (lf 1613893) (lf 7449960491) (lf 3277151)) (node (lf 56628540137507) (lf 909391) (lf 1024101) (lf 1597447)) (node (lf 7084346957107568115856) (lf 48933972287513) (lf 70926889525313) (lf 102265856147496)))) (node (node (node (node (lf 2483200005) (lf 13087637548) (lf 2483200005) (lf 2483200005)) (lf 12819292311) (lf 119311307448473) (lf 141304224555201)) (node (node (lf 98966516727957) (lf 131954281152576) (lf 98966516727957) (lf 98966516727957)) (lf 7084401006900703232156) (lf 9445746397715736690848) (lf 3359031)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 8486430125394151096454) (lf 139104127590573) (lf 3260783)) (node (lf 96768366002312) (lf 132505178546321) (lf 140754200477912) (lf 16912449543))) (node (node (node (lf 22541666230281) (lf 109963242962996) (lf 22541666230281) (lf 22541666230281)) (lf 16711590057) (lf 53332555817045) (lf 3391749)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 69823216672815) (lf 1612345848116068390) (lf 3522881)) (node (node (lf 53330676293649) (lf 139654889193596) (lf 53330676293649) (lf 53330676293649)) (lf 972888033719779464) (lf 140203907735783) (lf 3187075)) (node (lf 1062952877763674252) (lf 990910679573217428) (lf 1153060609606910140) (lf 123155503644696))) (node (node (node (lf 1433735) (lf 12214460470) (lf 1433735) (lf 1433735)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3490065)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11806492703664705601584) (lf 57731273269289) (lf 3342673)) (node (lf 24741763391493) (lf 5436448781) (lf 1153054011597390000) (lf 10470088732)) (node (lf 35737416605737) (lf 1777753) (lf 9408965512754617893054) (lf 10469629980))) (node (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 68723570810909) (lf 140202833862871) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 126458065109076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734143692805) (lf 16040943787) (lf 3408225)) (node (lf 127005875314855) (lf 1958095) (lf 827445) (lf 13422878792)) (node (lf 12550856883) (lf 66526963769369) (lf 70926620958785) (lf 109962437656616)))) (node (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 12953510069) (lf 136903761928345) (lf 9482770506746634698944)) (node (node (lf 30238247673875) (lf 13422362691) (lf 30238247673875) (lf 30238247673875)) (lf 35738356244535) (lf 13134568226422339960868) (lf 3506487)) (node (node (lf 14966841503) (lf 136354743648356) (lf 14966841503) (lf 14966841503)) (lf 57729796874309) (lf 1957999) (lf 3375473)) (node (lf 58826892337187) (lf 14430150867) (lf 16980598971) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 123157382692916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16711688345) (lf 53332555767837) (lf 3547567)) (node (node (lf 48930482233353) (lf 16644595832) (lf 48930482233353) (lf 48930482233353)) (lf 140200551866551) (lf 130857387475110) (lf 3342663)) (node (lf 7084274890716363292816) (lf 745549) (lf 1974385) (lf 3416479)) (node (lf 7449468971) (lf 1761367) (lf 2089087) (lf 136349643374616))) (node (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 35738222026805) (lf 139103053652125) (lf 3408153)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11806492703664571285536) (lf 66527500738601) (lf 3359063)) (node (lf 55528088969221) (lf 14832738501) (lf 2056403) (lf 11543830572)) (node (lf 35737416572945) (lf 53332287348809) (lf 70927023841345) (lf 125354795368476))) (node (node (node (lf 46730922074131) (lf 131953878499386) (lf 46730922074131) (lf 46730922074131)) (lf 103916399665309) (lf 9371954918371161129118) (lf 3408169)) (node (node (lf 121508719730837) (lf 139652204838996) (lf 121508719730837) (lf 121508719730837)) (lf 125908377215173) (lf 68727060930661) (lf 3514795)) (node (lf 26940786663461) (lf 62128917192781) (lf 16712130775) (lf 14228185172)) (node (lf 1387141674136010772) (lf 136903762043093) (lf 141304359002337) (lf 123156577386536))))) (node (node (node (node (node (lf 548899) (lf 138549740404776) (lf 548899) (lf 548899)) (lf 1499191) (lf 136903762043081) (lf 141304358904033)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 139101174472885) (lf 106390194929471084095537184) (lf 3375405)) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (lf 1630279) (lf 139104127639781) (lf 3424615)) (node (lf 26940786647049) (lf 62128917192721) (lf 16577781975) (lf 15301640199))) (node (node (node (lf 1237127) (lf 138550008840236) (lf 1237127) (lf 1237127)) (lf 16711688375) (lf 14832853203) (lf 3227907)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956079) (lf 15839568068) (lf 3277117)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 99135754527527676485877768) (lf 69826572574767) (lf 3252619)) (node (lf 102816082665643) (lf 6241820693) (lf 16846119099) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 138550545711156) (lf 24740957888517) (lf 24740957888517)) (lf 1116998272785121432) (lf 123709890978005) (lf 3162383)) (node (node (lf 10330573015638421438472) (lf 13422420040) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 7084410014100092207262) (lf 66527500755045) (lf 3490121)) (node (lf 2617548835) (lf 1925325) (lf 111225898279995991998988336) (lf 3408255)) (node (lf 11745452199) (lf 122610110881991) (lf 1720445434923434046) (lf 98966515908636))) (node (node (node (lf 10805715081) (lf 139650191573046) (lf 10805715081) (lf 10805715081)) (lf 33539064438813) (lf 69825498701915) (lf 3195163)) (node (node (lf 51129505521691) (lf 16107044943) (lf 51129505521691) (lf 51129505521691)) (lf 1614019) (lf 66527500509225) (lf 3277149)) (node (lf 56628003282983) (lf 663631) (lf 991333) (lf 12483354682)) (node (lf 132503030849705) (lf 66526426882073) (lf 70927023743041) (lf 94569274638376)))) (node (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 1396149973036613654) (lf 136904298930389) (lf 141304224751809)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 139100905971885) (lf 9445746397716005191888) (lf 3309873)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (lf 98531217821735768159698950) (lf 139104396091597) (lf 3211625)) (node (lf 10920940888539839889416) (lf 132506252353741) (lf 1693423836756508760) (lf 16107233392))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 12953493657) (lf 14967070875) (lf 3293443)) (node (node (lf 118209782210711) (lf 15301640259) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705591) (lf 61029808136231) (lf 3440961)) (node (node (lf 35736342700049) (lf 139654083887216) (lf 35736342700049) (lf 35736342700049)) (lf 119311039013061) (lf 110620845065368920025317422) (lf 3473785)) (node (lf 1417261) (lf 121510599237829) (lf 141304224653501) (lf 10201194520))) (node (node (node (lf 1187975) (lf 12214362166) (lf 1187975) (lf 1187975)) (lf 1414164371814563866) (lf 123709890928845) (lf 3293455)) (node (node (lf 14563877013) (lf 125357748158536) (lf 14563877013) (lf 14563877013)) (lf 70922862583857) (lf 62129454243913) (lf 3342667)) (node (lf 29139809902627) (lf 1053962173398220994) (lf 1153054011731837136) (lf 10200743943)) (node (lf 35737416622121) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 10469531676))) (node (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 35738221912093) (lf 105784551419033653416149022) (lf 3391773)) (node (node (lf 51129237020685) (lf 117661971955796) (lf 51129237020685) (lf 51129237020685)) (lf 46734412161093) (lf 1630363545496281130) (lf 3318163)) (node (lf 56628540203047) (lf 1712335) (lf 1024085) (lf 1105987)) (node (lf 8855301943827497287824) (lf 66526426865689) (lf 70926889394241) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 16577454263) (lf 136903762026649) (lf 141303956250849)) (node (node (lf 116558702772373) (lf 136352327729216) (lf 116558702772373) (lf 116558702772373)) (lf 9298023808194401632412) (lf 9445746396616225063072) (lf 3408183)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 8486466157489704943750) (lf 139104127393965) (lf 3285391)) (node (lf 1400875) (lf 8265082710607389065360) (lf 17114833147) (lf 16912539772))) (node (node (node (lf 40133852274697) (lf 12080242740) (lf 40133852274697) (lf 40133852274697)) (lf 16711590041) (lf 68725987057755) (lf 3449251)) (node (node (lf 18143619768341) (lf 16107044931) (lf 18143619768341) (lf 18143619768341)) (lf 69823216672799) (lf 13208364209916567142438) (lf 3547567)) (node (lf 87045020344130017658339344) (lf 972891882211819656) (lf 140203773485287) (lf 3219847)) (node (lf 1062952877965025420) (lf 972894631594852500) (lf 1153060609606779068) (lf 125354526933016))) (node (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 9224218816401005428890) (lf 139103322218653) (lf 3178773)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 11806492703664705601568) (lf 66528037642341) (lf 3375445)) (node (lf 55528357437477) (lf 14027432133) (lf 2056439) (lf 11274616839)) (node (lf 62125695672361) (lf 53332287348821) (lf 2105473) (lf 116558702215196))) (node (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 95509714816837451367415836) (lf 140202833862815) (lf 3260711)) (node (node (lf 103914386186389) (lf 131955623329876) (lf 103914386186389) (lf 103914386186389)) (lf 97926090784102505085681668) (lf 1126030764565946538) (lf 3440993)) (node (lf 819750800968704134) (lf 1712209) (lf 696373) (lf 1105999)) (node (lf 102266796671155) (lf 66526426767385) (lf 70926084087873) (lf 11274936360)))) (node (node (node (node (lf 188423) (lf 125355869110316) (lf 188423) (lf 188423)) (lf 12282405033) (lf 8265118743802991411352) (lf 9482770504547611443392)) (node (node (lf 47830433718291) (lf 13423370312) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956091) (lf 15839568068) (lf 3522871)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 69826572574827) (lf 3441009)) (node (lf 58827831877675) (lf 14698586323) (lf 17114816747) (lf 94568200896536))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 16711491737) (lf 68725987057741) (lf 3383707)) (node (node (lf 10330320810210796666888) (lf 16912449603) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 140200551866543) (lf 135255433986214) (lf 3375433)) (node (lf 8265006124671624773784) (lf 876611) (lf 62129856946257) (lf 3506557)) (node (lf 7449468967) (lf 1540282755513507910) (lf 70927023726655) (lf 138548666662936))) (node (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 35738222026797) (lf 8265136760400524181660) (lf 3424537)) (node (node (lf 120409073885339) (lf 14362001487) (lf 120409073885339) (lf 120409073885339)) (lf 12953575613) (lf 57731139051561) (lf 3424599)) (node (lf 55528894341157) (lf 15906480325) (lf 2056371) (lf 12080021511)) (node (lf 62126769446953) (lf 66526963769431) (lf 70927023808625) (lf 126454307012636))) (node (node (node (lf 15944596496389) (lf 136351925076026) (lf 15944596496389) (lf 15944596496389)) (lf 139100906021045) (lf 1843297) (lf 3424553)) (node (node (lf 8117414157133615939732) (lf 123159664394326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377247941) (lf 62129722662957) (lf 3539297)) (node (lf 22542605918217) (lf 53331750395921) (lf 16712130743) (lf 14362001415)) (node (lf 12148170901) (lf 119311441764505) (lf 141304359002305) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248a49bc1db05a9 0x246a263c4d7098e 0x131e2638919099a 0x133642c83df10b5) (w 0x121a26bc2fd0765 0x122a49cc43908ca 0xf02220c37d0882 0x12ca49dc0a908d6)) (q (w 0x1cd4346493d82d2 0x1a3602681e50c8e 0x82a49fc73d0d21 0x18cc31849418d2a) (w 0x11442d946318012 0x251603b82049287 0x1b624a3c50b0941 0xaf414a46d98e7a))) (q (q (w 0x26c10542bb8576 0x1ad631e86b49293 0x189a381c7230e05 0x18a600486278c52) (w 0x13431287370c91 0x36c06c894b8012 0x36607a80f3008e 0x1cac079c72d0d5d)) (q (w 0x1dd444f800a929b 0x253e3a28694913f 0x254e10489518d56 0x25560ea816905a6) (w 0x1cea382c7450e09 0x255e356873b8e7a 0x15524acc73d0d59 0x12824adc2d3039a)))) (q (q (q (w 0x110c243495d8a1a 0x134319865092bf 0x812328c6bd0c67 0x1cd432049618126) (w 0x1906026803d0c8e 0x1a46348873d0cb9 0x1aaa4b1c39d0791 0xe7c2b149658e8a)) (q (w 0x1d2439686de92cf 0x5d60ba84be92d3 0x1d2434cc72d0d31 0x25b622d85b892d7) (w 0xb724b7c4bb11a1 0x11a42434971824e 0x77c291854492e7 0x18fc36e83c092eb))) (q (q (w 0x25e608980b092ef 0x158a4bdc72d0e55 0x1cb43a4497d8b3a 0x1d143a147078e0e) (w 0x260606b824c92ff 0x1a7a4c1c12d090d 0x25943a1469f8c7a 0x1c724b2c5c70e87)) (q (w 0x13c425c498592fe 0x26261ce83ce930f 0x1acc37dc6fd0df5 0xb524c6c4871317) (w 0xed24a9c2a512a6 0x165c2da498f88a2 0x264e22d85b69323 0x16ea4cac40f131d))))) (q (q (q (q (w 0x114c1da499786be 0x266e2ac85949333 0xeda1d5c3ab0949 0x15ec2ca499d85da) (w 0x26862078594933f 0x1b2a4d1c34d08c1 0x1341a086490e6e 0x1a543a2865a934b)) (q (w 0x205a4d3c0c10d2b 0x45c07149a983aa 0x26b64bf86f29357 0xb524d7c29d12a9) (w 0x1c5c33b496592ca 0x223c143883a8cef 0x183c42249b18b6e 0x127a417c82f108e))) (q (q (w 0x1d9c00549b385fa 0xe4424b486d90da 0x1df446e8058936b 0x1fcc3ac800a91bb) (w 0x26de28a84a08fe7 0x1ab24dcc2fd0949 0x16d24ddc1fd127e 0x256438049bd8a2a)) (q (w 0x1e4c45e800a92b3 0x1e3c45c800a917b 0x1a2639e86889173 0x1964333c7370ccd) (w 0x26fe18884be8cb3 0x221e3b588870015 0xf324e0c94d05b5 0xd5c1cd49c38b06)))) (q (q (q (w 0x1bda4e2c337066a 0x271e24586378c6e 0xcdc19a83570609 0x272e28885b49393) (w 0x1c024e6c5671089 0x205400547018e7a 0xdc419b48158eba 0xba419a49cf86de)) (q (w 0x1eac00549d185ce 0x15f418b47ab8ea2 0x253416e49d38af6 0x20ce419800a929b) (w 0x27561888587079d 0x275e2ba857711e5 0x17424ecc5970b65 0xd742d949db8a6a))) (q (q (w 0x44409e49dd86be 0x16ea088c48f092e 0x278614789df8a22 0x16524f1c50b0951) (w 0x19ba4f2c5790c02 0x15cc41f466f8e7a 0x27a64eb883913cf 0x209a4f5c5751239)) (q (w 0x23ea4f6c26904da 0x211a4f7c5770ae2 0x2a4f8c8390ade 0x17e42ca477d8efa) (w 0x203a4fac57913e7 0x2a4fbc26904ba 0x115c2db49f98eaa 0x20ce3b0883293f7)))))) (q (q (q (q (q (w 0x1f444fc49fd8ad6 0x1df6452877c8fa3 0xa2e22d828b0b6d 0x1664452c59b069d) (w 0x27fe1c6849693f3 0x2a500c5690ef9 0xeea456c785115a 0x23c06a4a0385fa)) (q (w 0x281e14285b6940b 0xed2504c4690b91 0x23c505c45b073a 0x2146428800a941b) (w 0x283e23a85830ba5 0x22840054a118bfa 0xafc16080589143 0x284e4dd82dc857f))) (q (q (w 0x95250ac5f90b6d 0x1b2c1a04a1784f6 0x286e04b82049433 0x272a4c8c5ff1321) (w 0xabc1054a1d8c22 0x45c217847c943f 0x17c02e82da822f 0x4fc02881449443)) (q (w 0x148c268893c827f 0x140c28788a4828b 0x382452c5bb0b6e 0xe1c2a5493d822a) (w 0x11a42e54a2383c6 0x1b241a04a258a46 0x165c4ed46238c46 0x276e18884b88d93)))) (q (q (q (w 0x162256c4ad0b8d 0xa9416a41e783ce 0x28a629884b8944f 0x16da515c5070941) (w 0xe7c1dc4a2d850e 0x188439a8656945f 0x38a046c009011a 0x1d1436e442b8856)) (q (w 0x114420783ba8caf 0x28be2258a2e8dbb 0x28c615285e705a9 0x22942da835d13f1) (w 0x5a426a818e914b 0x254e134895293f3 0x28ce26581690319 0x28d600f80210419))) (q (q (w 0x26fa51bc1690411 0x161c4df4a398af6 0x13941c08326937f 0x28f61f8858e9477) (w 0x128a51fc0f30cbd 0x1bf433144a38a1a 0x23143cc800a8cc7 0x5941558208918b)) (q (w 0xd0431686cc9483 0x1b3612f82d48c5b 0x16ea521c1550325 0x165c4624a458a2e) (w 0x292601d80c6948f 0x10642ca4a4b87da 0xea2527c557149b 0x4a45244a5185da))))) (q (q (q (q (w 0x294e17983a89493 0x294a52ac4070b29 0x4cc0604a5387d2 0x49c16b4a5787d6) (w 0xe042454a5984c2 0x297607986c294b7 0xe04099832905b6 0x3ce079867e94bf)) (q (w 0x245a530c19305b6 0x262c2454a638c1a 0x299e0418a4894cb 0x64a33fc72d0cfd) (w 0x25342c74a6981e6 0x26bc494494d8be6 0x29b6306859494d7 0x219a31cc6390d01))) (q (q (w 0x1a6451b468194d6 0x2944a04a6b8d5e 0xd5c1d9463f8c7e 0x33c1dc4941892e) (w 0x2502067c55d0766 0xc2425849418aba 0x7f434880c694df 0x132538c15b0d23)) (q (w 0x76c4a646498c92 0x18f631e8664929b 0x197a332c0fb0129 0xfcc524465f8e5a) (w 0x29ce18484b49493 0x2941054a7589aa 0x29e60b0819094ef 0x29ee050809d1295)))) (q (q (q (w 0xcdc260802d14f1 0x29fe4a88a7694fb 0x122a540c29d05a6 0x271c3954a838dee) (w 0x1cae2f883810b1e 0xc9a4e3c5610409 0x10341dd4a858706 0x112c2184a8788a6)) (q (w 0x2a2e22d83b49513 0x24a2546c57d0b29 0x15fc3404a8f8af6 0x28fc16e46818af6) (w 0x9ec1024a91818a 0x254416b4a9383e6 0xd0254bca77152b 0x1a5406246cf8d9e))) (q (q (w 0x121c31b86de9533 0x29409483c10c6f 0x160429a84b88dbf 0x190e39386429537) (w 0x188639a86210011 0xefa54ec5db0b91 0x118c1e64a9f88ca 0x1d9c02c4aa18136)) (q (w 0x2a9629a85ce9547 0x2a553c2ed093d 0xdbc2a948a99152 0xb1402c4aa986ea) (w 0x139c3ba40598586 0xba419842c38eb2 0x54c3ff42c585ce 0x161c4ed4aab82be))))))) (q (q (q (q (q (q (w 0xd741ac833093b7 0xd8c278834e86b3 0x2a1aec5530aaa 0x1d944284555916a) (w 0x22d617684a490a3 0x2a556c5350aa5 0xb9c18243498692 0xb16162835c860b)) (q (w 0x13021aec15b103d 0x1c5c32644c18a3a 0x188e31186b88c9b 0x2abe2c3831107a1) (w 0xf42558c1610411 0x15221e5c3cb0ab2 0x14dc2e843d18a3a 0x191c39a86729567))) (q (q (w 0x95209bc04d026e 0x56c48d467381c6 0x16940d48252956b 0x2a8a140c1f50502) (w 0x10942e9487390e6 0x25fc39444298852 0x1b2c39b87129547 0x19a21a0c3410a5e)) (q (w 0x189e06e80090c4e 0x1a82365c5a504a5 0x1adc35246a18e8a 0x1c4e23185d48d4b) (w 0x3fa179c2f30649 0x1894004474580ee 0x175628e85d48c4b 0xf02326c64d0099)))) (q (q (q (w 0x22c40054ab7814a 0x25e601389789163 0xc5208bc373022d 0xba4189431585d2) (w 0xc5e17483168627 0x14ea23dc37308f5 0xb9c181453b86ea 0xdce1b9847c8607)) (q (w 0x14e20bbc02902ed 0xa40bc437586ea 0x2c601380b082f3 0xe6a059c0270165) (w 0xdbc1cb439b86de 0xdbe1b78398872f 0xc02020c0250081 0xba44e9430185ce))) (q (q (w 0x2ae00f80aa8733 0xe2a056c01f0159 0x8c185438b86ce 0xc36011830c8617) (w 0xf2187c023061d 0xb8c17b403d803a 0x11be1b5846e85ef 0x14ba238c36b08e1)) (q (w 0xb8c17c447d86da 0xe261b3838885f3 0x5ca0b8c02102e1 0xe7c54441738042) (w 0x14e62f28a248a5f 0x25024e9c5f71445 0xf6c55b4941889e 0x190600e86409447))))) (q (q (q (q (w 0x26ba4e4c9d11391 0xb9c45249af84be 0x1cae270872a914b 0xd024e8c3e914cd) (w 0x7c53d434186da 0x1a062bc8680944b 0x362162caa90589 0x18ac00440d984ce)) (q (w 0x2631780088c57 0x62317c6350031 0x192c02640198c76 0x18ee323804c8c6b) (w 0x192026c64f0099 0x194c03246478caa 0x436338810c80cb 0x13ba0e0c68b0381))) (q (q (w 0x1c8c36244ef8e22 0x193e39187088c97 0x192329c7230e41 0x1c8c0e040658e46) (w 0x195637e86c68383 0x191a338c6fd0dc5 0x1cf435146478dfa 0x18be39e862e8d17)) (q (w 0x1b0a277c73d09dd 0x1adc00c46a38e5a 0x43635b810c8033 0x189231dc7350c75) (w 0x1cdc50c46258e6e 0x1aee39386ba8d6f 0x1c5233ac7270ce9 0x1c5c31546c38e2e)))) (q (q (q (w 0x2637780088c57 0x19b2026c6ef0099 0x1aa433c466d8d52 0xb9e173800a8cf3) (w 0x2a1a1c3430015 0xd2c00542eb85d6 0xb86170800a8697 0x2a174c2e90015)) (q (w 0x230400546a98eda 0xd3e3b8834e8017 0xc32185c2e50615 0xb94187430d85ca) (w 0xc2e1b4830a861f 0xc3a186c3690619 0x1de4450430f86d2 0xc561b883148d8b))) (q (q (w 0xc5a189c3710625 0xdc41cc431786e2 0xb863b782e086e3 0x1aa2174c02b05d1) (w 0x1de41a743998036 0x14be2cd852e869f 0x1552354c7891161 0x1e0445445558f16)) (q (w 0x2e3cb800a8d8f 0x1a02371c3f10e55 0x16240ba468184be 0x1bf617383b88ddf) (w 0x1c263e1815b0fb9 0xf2c1e685870629 0x22b41fa87aa8e23 0x1eac1f386c687eb)))))) (q (q (q (q (q (w 0x1bc631986f08e2b 0x22ac47087831295 0x1c862ae83b48e2f 0x1c8e3fb87f11295) (w 0x14de2c085370971 0x62a393c1650411 0x64a395c163029a 0x58451c472d82ae)) (q (w 0x29b239bc2090e6b 0x182c2ca473d8af6 0x1eea3b8c57b0edb 0x1dc4096848b0702) (w 0x1ee439e87b5087a 0x1acc4a786fb146e 0x75414e82d50d56 0x1de63cf87a50f5a))) (q (q (w 0x2894450c1630411 0x227446388a98e4e 0x31c017803b006a 0x1abc4a7865f0182) (w 0x31a458c2d70d56 0xec16e88c1947e 0xa74407886f03aa 0x20c09388b19162)) (q (w 0x1efc3bc87bc9433 0x66412547799432 0x1de43f94a67944a 0x984137880e8ef3) (w 0xc023bcc77914f7 0x2a2625284a106be 0x13940c981570fba 0x28dc3ef87710fc2)))) (q (q (q (w 0x1aac357894f0cfe 0x97c14e803b05aa 0x1f0c3e987e503aa 0x1f143e587e30f36) (w 0xb8c51247798ef2 0x10f424583a906ce 0x15f44814aa98106 0x29b438b4ab78af6)) (q (w 0x2adc050809d1552 0x26bc39388a1014a 0x1ab436c86ab129e 0xbc06086b30df6) (w 0x1abc32f80c7006a 0x49c04181d505ba 0x21ac3938a248e2f 0x253c38b88a110e2))) (q (q (w 0x31c01a802f0d56 0xb74357865f0182 0x21ae041812703aa 0x23ac44088a114cd) (w 0x1a844a7886b117e 0xd401780c10d56 0xb74357865f018e 0x21ae093808303aa)) (q (w 0x21dc441857d13e5 0x21ac14e82a51102 0x1abc32f80c1014a 0x20c09381d505ba) (w 0xbac4ea486b917a 0x30440d88210136 0x253c32f8a77146e 0xa7452c86ab0d5e))))) (q (q (q (q (w 0x20c093886b101e 0xe1c27689a490d7 0x92c23684670b8e 0x11043e0848b090e) (w 0x1eec2fc843d025a 0x1cf43b885950f6a 0x28dc39387b90af6 0x253c350897f0df6)) (q (w 0xa7416a86ab0d66 0x1d3c3d787bd03aa 0x1e7c3df87a50f52 0x29b43fe486b90d6) (w 0x114438c0f5087a 0x21c602388709143 0x299c320816b0411 0x2842be88a110e2))) (q (q (w 0x29dc06080c70ff6 0x253c350866f0cbe 0x49c35586ad0d5e 0x201414e8a590106) (w 0x1fdc3f8879d100e 0xc6443587e70fda 0x1f6439b87de8fef 0x1aac4a78a77146e)) (q (w 0x1f0c0ea829d05aa 0x1f143e587e30f36 0x1f2a3bcc7790fee 0x1fde53d87c504be) (w 0x235c4668ab714d9 0x2ac44df486b91aa 0x165430688ff121e 0x21c61ed83eb156e)))) (q (q (q (w 0x21c44848737124d 0x1724499487187b6 0x24ca450c46308ea 0xf2c2fe809b143e) (w 0x249418888a10922 0x21c449889071226 0xfb414e89af10d6 0x25fc4a783eb07b6)) (q (w 0x75409382dd0d56 0x21c62be8a6c90d7 0x21fc440887710f2 0x22861ed83eb10d6) (w 0xf5c3d687370f65 0x1ee439e87b507d2 0xb54355894f146e 0x1efc3d287bd053a))) (q (q (w 0x2072450c1d51142 0xf6c1f5881b10e2 0x228441288270f3e 0x1fec43887fc9143) (w 0x201c40283db07d6 0x1f6a450c8a10f3a 0xf6c1f587d910e2 0x22843f1879b0fca)) (q (w 0xf323bcc7f70ef2 0x121c23188a185d6 0x1654306885b087a 0x27ce04d88590afa) (w 0x118c234849110b5 0x299e2ca86810b92 0x216c433843d12e5 0x1a02536c60d0bf2)))))))) (q (q (q (q (q (q (q (w 0x29b42ca8a67053e 0x25fc04180c113e6 0x1bec357865f0d56 0x75409382dd0d66) (w 0x2164438885a93e7 0x1f244f983db07d6 0x21943f587a31096 0x1fdc3bc880d10c6)) (q (w 0x194418747798efa 0x15f44d8487186d2 0x8c441a49b18aae 0x8c444849f39112) (w 0x5340c74a67907a 0x8c4421418f82c6 0x26c42ca4a7b912a 0x2a0e32f8a829553))) (q (q (w 0x10f40948a490702 0x222444888951563 0x20c307860d0c16 0x2124118889a912b) (w 0x15e45474ab98ba6 0x291c0b484631572 0x287c1068a230536 0x2944a7865714ee)) (q (w 0x2ae62ab85b6951f 0x30c4f9c03b13e5 0x2aa40528a8f0cb6 0xf0a55dc083112a) (w 0x211a55ec69d0ce2 0x2aec55fc8990462 0x21a4118882c9577 0x1f1c11887cc90d3)))) (q (q (q (w 0x2aee4348abb1583 0x49451282f50751 0x934063816301ce 0x18f436c82090e4e) (w 0x1d343a3869f0d4a 0x26c38884630b92 0x39e15780830076 0x4960618695143d)) (q (w 0x49405280e7120d 0x22ec2db855d148e 0x20c46a803b11d2 0x244c558892a81cf) (w 0xa1c07386150c26 0x21fc3f188450106 0x2aec44b88d51262 0x152c0c481b081cf))) (q (q (w 0x29ec1d481d701da 0xcdc28582ed06ee 0xb427c89c9066a 0x1b5c38e80c30182) (w 0x294547865b0d0e 0x155c1b889b10b66 0x3b655f80830b2a 0x2b020c4cab90b29)) (q (w 0x1cd444940ed81da 0x196c4a78a370412 0x28920ebc2af018e 0x253c454461382c6) (w 0xce2343c035005e 0xea424582ed06ee 0x287a352c6d70de6 0xb4352894f0d0e))))) (q (q (q (q (w 0x29444746a5855e 0x4a4352812503ae 0x226c4488083087a 0x17e4442888b0f9a) (w 0x22620ebc60f0c1a 0x3b441781d70462 0x25ac51b40ed90d2 0x275423189250b92)) (q (w 0x26c0528907079a 0x66c0cc894a83af 0x92c060810501b6 0x1a743458663049a) (w 0x287c01780350d2e 0x291c15781d7024a 0x22ec2db855d0aae 0x36206dc8e90f22))) (q (q (w 0x41607a8163008a 0x253c33782090e4e 0x31a0ccc65b0cba 0x10f409481990d4a) (w 0x18544998913055e 0xa1c04180db0bfe 0x23a443f87e3108a 0x225c45d89310f22)) (q (w 0x2b0206dc0e701da 0x3b643480e784ce 0x3b443f82670fc5 0x1e9c11887bc81db) (w 0x3b406d41d78f42 0x3b6118881081b7 0x201230ac8251016 0x1a963f487ef0462)))) (q (q (q (w 0x22423c8caa9157d 0x2452408c60f0c1a 0x1e4440888990c36 0x36c1ed83eb117a) (w 0x1e46118884c81b7 0x1a9406d882b10c6 0x1df43bc81d70c2a 0x75e33480dc81b7)) (q (w 0x17240cd84230c4d 0x11c20cdc24b049a 0x1bac2458489086a 0x28451286290706) (w 0x21c050819b0e56 0x4cc45880c500fa 0x1c9c3ec84030fb6 0x197c33f86fb14ee))) (q (q (w 0x1acc4a786a112fe 0xec16a86ab0d5e 0x1f543e787d3053a 0xf5450c87cb0ea6) (w 0x1a1a30ac1d50fee 0x21dc45388df053a 0x197c06380c1014a 0x49c16e86ab0d5e)) (q (w 0x2a02352c1d50106 0x1f2c3ed87d90266 0x185420c84070d4a 0x18560ea87f707aa) (w 0x197c06386870181 0x49c16a86ab0d5e 0x21fc3f1829d0106 0x75430a88bb11d2)))))) (q (q (q (q (q (w 0x20ea30ac3d50fee 0x362343c88f0462 0xc740c786a59482 0xea42458045063b) (w 0x1b6431c86f701ea 0x198432f894f0cde 0xec524865b0cba 0x1da4442888b1112)) (q (w 0x1cae094843d0106 0x8c441a875f0639 0x122c02282e306d6 0x1bdc07a83a9090e) (w 0x253c33786d90c72 0x196c32e86610cbe 0x4a421e8083018e 0x100c533872b13e6))) (q (q (w 0x174a18ec3d50d0e 0x288c3bcc29b08c6 0x15e44a7865714ee 0x30c523889b0cb6) (w 0x294444803b024a 0x288c3bc8848905f 0x253c32b828714ee 0x30c523865b0b6e)) (q (w 0x20bc4f980a5024a 0x212401d81248ef3 0x15e42db8287106a 0x29441787790aae) (w 0x49604183d5063a 0x3d40c780450d49 0x19844a7866f0c72 0x4a4524865b0cba)))) (q (q (q (w 0x63e01d8083087a 0x63a092c125157d 0x186448a892d09ca 0x22fc47588990c36) (w 0x49444a88d70f2a 0x15e42e9412587aa 0x664523889b0536 0x1b7c060846308d2)) (q (w 0x222c448843d0252 0x2940418769110a 0xa6c2e98848831f 0x253c2db8a77050e) (w 0x118c234865b148e 0x10f409486df0182 0xc76052808314ce 0x10f4352c4690dbd))) (q (q (w 0x16dc143883d1092 0x63c18e85570af2 0x49420c84070d0e 0x63e43483d51582) (w 0x19bc15581050419 0x196c32e8199129e 0x10f409480a50182 0x106420389151212)) (q (w 0x22fc4758083024a 0x21a41ea87e50f2a 0x101c352888e820b 0x1f3421e872b1136) (w 0x63c30788110bf2 0x39c43483d5020a 0x118c24340e790d2 0x4960b28612820b))))) (q (q (q (q (w 0x1df430a80e71179 0x119c0cf834081cf 0x2a920c7c24b0b8e 0x1eec0c787c1148e) (w 0x121c1bc838108c6 0x1ea421e812d0916 0x63e3dc829d04ce 0x6664bf84c10b8d)) (q (w 0x55c3dd850b0f6d 0x11432381b1070a 0x18ba022c4f90072 0x11c17a803302aa) (w 0x4ac02240478116 0x16cc02386290c6a 0x5840b18199148e 0x82c10480a9014e))) (q (q (w 0x1ed420187b30626 0x1ea41ea87ad031e 0x1a244bf87af0e9e 0x1c9c35986fb0d5a) (w 0x28dc3dc857b0d42 0x75416a86ab129e 0x18a2022c29d04ce 0xe1c31a80d90116)) (q (w 0x291c2e785350f76 0x11a405381630f82 0x121c105820908c6 0x10f4096893b0916) (w 0x106420387b50f66 0x1d3c3d483d5008a 0x1ab433786570f5e 0x15ec39386b30df6)))) (q (q (q (w 0x1aac4a78a370f72 0xa7413381d505aa 0x42c23389a4808b 0x122c243819f070e) (w 0x4b450f824b0882 0x1ed43e087bb087a 0x11430685f90c16 0x253c35086fb0e4e)) (q (w 0xa7416a86ab0d66 0x1d3c3d483d503aa 0x1e9a022c2670f5e 0x1e6c3de80450462) (w 0x39c3df87a50f42 0x92a022c0db0efa 0xa6c31d86210342 0x219c17c85d30d72))) (q (q (w 0xd542b98681148e 0x3d41d4846308d2 0x27c051848b090e 0x216c42c843d14da) (w 0xd44298419080e 0x31c060802f0076 0x19bc36c865f0df6 0x1ab435786b30d42)) (q (w 0x75409382dd0d56 0x21543b1884f07aa 0x1f243c882670106 0x218c43287a31096) (w 0x36c3be80451056 0x197c0528a56808b 0x101c357881d1036 0xa7450c8a590832))))))) (q (q (q (q (q (q (w 0x20c40783d50fee 0x1e7c40680ed0f8a 0x1df402288251016 0xc7c1d4404581b6) (w 0x1fd43fe843d0916 0x31c3fd84070806 0x1b6432f86fb14ee 0x1ab435786b3129e)) (q (w 0xa740938a590d56 0x11e3ce808307aa 0x201402382310fdd 0x1fa43f687eb0f86) (w 0x1163be80db008a 0x11e01d83f31475 0x22a2045cab70b29 0x22a206cc8ab11c2))) (q (q (w 0x122c1d4836705c6 0xbc01a80d9087a 0x36604180c70182 0xfac47f8737121d) (w 0x1b64306889f01b2 0x28dc35986fb0d5a 0x292c355894f14ee 0xa7452c86af0cbe)) (q (w 0x22a206dc083024e 0x31c060802f006a 0x249c39b88d681cf 0x292c04580db1212) (w 0x253c32f8a77146e 0x49c52c86ab0d5e 0x21b43e8829d0106 0x22e3be88bd0f56)))) (q (q (q (w 0xf5406c8419113d 0x197c37d80831496 0x1abc359894f0db2 0x49c52c86ab0d5a) (w 0x1df443687d1053a 0x22e04588bd0f56 0x36615788a9143d 0xa7430a886b0e2d)) (q (w 0x1d743b387550ea2 0x81c3be80450fee 0x36e0ea86cc808b 0x28da076c2910311) (w 0x3b412040f5929e 0x3fa076c2cb040e 0x1aac03b86a11302 0x4cc1f982d51162))) (q (q (w 0x23c446481d504be 0x1ab20c4c29d1032 0x97c16a824d0d16 0xba41e7418f83aa) (w 0x1a2402181b08333 0xb5406b86ad0202 0x6860ea825f031e 0x22c20ccc2eb0331)) (q (w 0x63c09980d70e8a 0x206c47f83ed04be 0x26c55b81991196 0xa4450f8a77146e) (w 0x77c16d4199853a 0x207441182678266 0x13e42a542ab81b6 0x16e40ea838109ca))))) (q (q (q (q (w 0x20a448b88d9125e 0xa440c48199148e 0x1ac432986ab129e 0x11ba0ccc29d0556) (w 0xd40978065070e 0x1b0c32686e908fa 0x374021866b0cce 0x35c211819f0202)) (q (w 0x75412f818f0496 0x2082032c36d01ca 0x594032881b1472 0x172404e80a102c2) (w 0x287c51a82090b8e 0x35e14e8a3714ee 0x3fc4bc81170795 0xfac18880e700ee))) (q (q (w 0x23b449488c30266 0x35c47e890b122e 0x197c53b8a370332 0x1ac44a786a112fe) (w 0xa7415586ab0d5e 0x122a073c291040e 0xe045258329074a 0x3fe1f5803b09ca)) (q (w 0x29dc104873510ed 0x51443d80ff10de 0x1c1432f86a30df6 0x1aac35786b3129e) (w 0x75409982a505b6 0x21d443c888310fa 0x28e441a4101901e 0x3fc41d884102c2)))) (q (q (q (w 0x1bec54089550412 0x4cc4a7865f0d46 0x1abc35981d504be 0x20e441e88430d56) (w 0xa7407382ab1016 0x18342fc860b0202 0x196405540e781da 0x11a4233807501ba)) (q (w 0x287c2e4818f0216 0x267c2fc80ab8f82 0x28dc3dc873d0f6a 0xb54355894f12fe) (w 0x1e940ea825f053a 0x1e2a076c0e50f3e 0x29dc51b8ab7097e 0xa7416a86ab129e))) (q (q (w 0x1d743b381d504be 0x3b407380290056 0x171c03285c881cf 0x1aac35886a112fe) (w 0x147425d40ed81b6 0x12fa0a2c5c70203 0x594076882105d2 0x82404e80a102c2)) (q (w 0x29dc51b8a1f146a 0x36c40a40ed853a 0x291c076894f0d56 0x3b614e85b70aae) (w 0x172404e80a100c9 0x29dc50f8a350b8e 0x19614e8727146e 0x101c09980ff11b1)))))) (q (q (q (q (q (w 0x23f44858917125e 0xc7609980fe8333 0x205c0c4881d1046 0x29dc0cc80d700ca) (w 0x25fc32f86a30df6 0x1ac4359894f0d42 0x182c15586ab0d5e 0xa74076860d0bf2)) (q (w 0x194148824080cb 0x19607382cb040e 0x1d408481550335 0x13e40c78a1f0342) (w 0x3942db85bb148e 0x25fc350894f04be 0x35e14e80db0d56 0x18342fc80ab0f69))) (q (q (w 0x1aac4a7897f01ae 0x1ea43a780db0522 0xa74032879f0f42 0x116022886d01ca) (w 0x2600486850349 0x4cc23184931159 0x152c16d85c906ee 0x1a6432986ab0e92)) (q (w 0x14ea032c69b129e 0xf4c261837300ae 0x1b1c2aa81610806 0x29dc51b82090136) (w 0x136c03282e9143e 0xa7445c86a903be 0x13e428885150b2a 0x165c2cc859b148e)))) (q (q (q (w 0x16dc2dd855d0aae 0x118c18383ca80cb 0x25fc35185c91476 0x1aac357803b07e6) (w 0x77c51c82db1192 0x23dc47788f50266 0x228447f40ab91e2 0x35e55b860d0f0a)) (q (w 0xc1c01d84df05e5 0x246c51c83cb11a6 0xbaa073c9051246 0x3b61e583cd0056) (w 0x274c0aac37d1349 0x229c48084db0a96 0x39c0ef851f01da 0xdb455b84f90a2a))) (q (q (w 0x12ec48140e787d6 0x16e42ae83cd01db 0x118c06b846701ce 0x194c2e385c90a3a) (w 0x1abc358897f0d46 0x35e55b860b0d56 0x17241d4842108dd 0x1afc360897f0db2)) (q (w 0x21c417a86ed064a 0x4bc05b80d90c9a 0xb6c01d83ed09ca 0x244451c81df119a) (w 0x22ac47088ff121e 0x28451a8a3714ee 0x8240b28161143e 0x192c19240b7853a))))) (q (q (q (q (w 0x234c06382f50cc2 0x248c0928a39010e 0x21c447388b7120a 0x7740ef81850306) (w 0x2dc09983eb05b6 0x5840b280ab01ae 0x82451a809b0142 0x29dc305860d143e)) (q (w 0x29f2055c29d146e 0x147446c83770622 0x136c2a280ff0a96 0x19fc35186530df6) (w 0x1ac435989210cbe 0xb6c27c85150d5e 0x291c09981df0b72 0x242c48b8929125e))) (q (q (w 0x28dc55b80ab11fa 0x17e4306829d14ee 0x99c47b40ab8c16 0xbe41d440b791e2) (w 0xec05e80bb09b6 0x58c0a4818b031a 0x108c12781a50002 0xca2000c33d0842)) (q (w 0xec27282ef06f6 0xf6c05283c3061a 0x1af4000846f0d9e 0x18cc35c86850dda) (w 0x4bc31d804d0c9a 0x148c28f82db0242 0x22ac48881df0a4e 0x61b6829d0f06)))) (q (q (q (w 0x4cc16d81df1171 0xa742e385c90002 0x245c133892e8003 0x1aac3a480b70002) (w 0x1b6431c864b0ce2 0x1a744a786990d16 0x614e86970d36 0x2aa05bc09b143d)) (q (w 0x183414981af0002 0x248a000c60b0bf2 0x101c07640ab8976 0x147405580ff12de) (w 0x197c35186fb0b8e 0x1aac35786b312fe 0x28dc0cc820902c2 0x1a8c32f877d14ee))) (q (q (w 0xb6c35986fb0d5e 0x4cc14e88b903be 0xb6c355894f115a 0x22b409988b903be) (w 0x183414e80010b22 0xa4c032860b0bf2 0x114045886d0f56 0x13438c847c8003)) (q (w 0x171c12781bd09da 0x77c2728a5e808b 0x173425c40658076 0x4005408b8796) (w 0xb2c0fc82408003 0x100c2ca40ab840e 0x22f405580008177 0x8244b585c68003))))))))) (q (q (q (q (q (q (q (q (w 0x812055c1650a4e 0x100c4cf40bd8abe 0x39e118883281af 0x15dc3be40ed910e) (w 0x600080ed01ff 0x3b601d84e50325 0x52601a8131018d 0x626233846d1349)) (q (w 0x6940c7c0dd049d 0x13432686850cd6 0x600088bc8333 0x1c7a05dc57d0175) (w 0x1aec186419b8d46 0x148c2e341a18c6a 0x6f61758562834b 0x99e1c183790311))) (q (q (w 0xb54155c7430349 0x14742a242f3853e 0x10ec36742f589f2 0x7240bb42f9886a) (w 0xc444df81778972 0xca60b084be861b 0x12e425f81c90a75 0xcf650488588393)) (q (w 0xc721bdc1331159 0x1bec35786a30cbe 0x88c41e431d8d66 0x24040ab881a874b) (w 0x11be37d87248843 0x2be05783730791 0x196a249c6d90751 0x295c1e084c18cae)))) (q (q (q (w 0x15f452a44c387d6 0x4cc18e82da8a77 0x49c3ed459183be 0xa7c50446138266) (w 0x188611188328c2b 0x294a000c00110a2 0x10f44e8865d0db2 0xaa431a462f8106)) (q (w 0x54c5094639854e 0x1aac4bf85ca8ccf 0x2be05783ce8cdf 0x22e21aec15306b9) (w 0x26c10d46818a22 0x15dc000468582c2 0xbde31182f68003 0x2962311c2910b6d))) (q (q (w 0x43be4687853e 0x166428385b88003 0x1ae64c285448d4b 0x14602b805103dd) (w 0x1722360c3a10ac5 0x13ec2a242b38566 0x445e44fb8a3e 0x5ce33a81728003)) (q (w 0xb72237c46f0a91 0xc760ef8133063a 0x19aa33ac29f0349 0x108c06e81710cee) (w 0x27405081bf0296 0x93433a85c90b8e 0x25fc50f82090496 0xb5c355894f0d42))))) (q (q (q (q (w 0x11a42614677853a 0x1ac02044c3814a 0x295a361c3350662 0x1fca366ca1f0d2a) (w 0x149c2e340018002 0x11b415942b18562 0x7841c386468567 0xdac2e246df806a)) (q (w 0x4c436f45c586da 0x48408580c08dbf 0x1bb628a85b88243 0x1222186c5870619) (w 0x163a38bc36706d6 0x1c6627181df1382 0x1f12393c5151235 0xea2395c28f0522))) (q (q (w 0x152239ac35306a2 0x31239bc36706da 0x121a39ec01f003a 0x6ec2e34745886a) (w 0x1d5614f80da8e9f 0xb5a000c5690001 0x1de61308767825a 0x1e0e01a812f018d)) (q (w 0x192615b82b50c91 0x1f723c8ca470b6d 0x207a3cdc7e10a16 0x20ca3cfc8230a16) (w 0x144439347a18aee 0x210c285883e8e4f 0x1e9e28588b88f4b 0x142c2d947a98d52)))) (q (q (q (w 0x77c12e82d48f5b 0x4cc16b47af853e 0x1efe28e89da8f7b 0x1df23e0c4630b91) (w 0xab410540018002 0x1a163428190855b 0x51e0c981470321 0x64a408c95d104d)) (q (w 0x3120aec02f02ba 0x49410548298d0a 0x58c0c6482f8412 0x3741264867829a) (w 0x18a40178a4290d3 0x49c4a6486790ce 0x21be0ed87e690d7 0x238c45787871349))) (q (q (w 0x21e652884a690ef 0xb7243dca350ec5 0x171a43ec1dd025e 0x1e843be487f8a56) (w 0x14cc2cf85ce9107 0xab605082ac9123 0x121a0c7c4ed031d 0x153a083c1070216)) (q (w 0xba454d410b8a6a 0x28dc4b581a4912b 0x28244b58a769137 0x77c4b848a1855e) (w 0x1cdc0cd83269153 0x293239bc36706d2 0x1a72458c5790c06 0x49c52548bb8ce2)))))) (q (q (q (q (q (w 0x106424b48c38106 0x12fa46cc6170722 0xc920bbc57b02ee 0x23a626a8309154e) (w 0x258a475c65f0ded 0x1a7c51b48ed88ea 0x5a4386c4b50e1a 0x3d433d48fd89aa)) (q (w 0x252a485c1571466 0x31a04fc0a3013e 0x1242494c02f00fe 0xeca223c44708e6) (w 0x193c34d49338606 0x114c04783b4929b 0x59c328830a92ab 0x12420b3c4b30962))) (q (q (w 0x1ac2328c463023e 0xa9416d84b30c9e 0xa94105496f82d2 0x1ef62f487bc92e3) (w 0x79a4bcc6170b29 0x22ec51141e783d6 0x71c0d641eb94ee 0xb7400788c09303)) (q (w 0x258a007c0851426 0x1ac2460c57d07fa 0xb642a589858ca6 0x26fe131886c9363) (w 0xb724e0ca470f59 0x118c38849c994d2 0x3cc0c849d18136 0x261e4c384a081e7)))) (q (q (q (w 0x3b24f9c9dd0605 0x192c37c40ed83be 0x1961f980648df3 0x2866228860d0b6d) (w 0x1742511c6af05a5 0x19c43854a338bf2 0x77c291896e946b 0x254416d496f89a2)) (q (w 0x229424f4951946e 0xc2447e48a58a16 0x28ee4bf8a0891fb 0x158a521c1290181) (w 0x2ea525c5790b2e 0x179c4b74a518c1a 0xf0426080c092df 0xb6c2e1848894a7))) (q (q (w 0x194c35786f70a92 0x139406386610cbe 0x4cc0ef803b0702 0x21ae3fb886a94ab) (w 0x77c1528a6b1461 0x297e0ef8a3094af 0x30e10686950185 0xefa533c3fd0b29)) (q (w 0x1c2e258870b0ce2 0x1652534c13305b5 0x29ee2bd8a6d8826 0x152253ec4ff0a89) (w 0xb6a547c38109ca 0xa6c2448aa59316 0x2a9e2e785d108c6 0x1aaa554c74314d1))))) (q (q (q (q (w 0x2ac61f087bd12ee 0xb4a55cc0811491 0xe1c0aa4abb83aa 0x2afe22583b482ab) (w 0xeca560c13505b5 0x11bc2444ac3873a 0x11be1c3813503c6 0x2b1616d89850a8d)) (q (w 0x12631d86450091 0xc52322ca2b0391 0x1222563c317080e 0x7ec0c94ac99316) (w 0x2b2e33f865f018e 0x2b3634e86710781 0x171a567c8bb0789 0x46c0584ad18a82))) (q (q (w 0xe741e788c115a7 0x1ad456582dc95ab 0xf2256bc6ff0dee 0x82a569c3cf15a6) (w 0xe0424449a7934e 0x2b6e51a83c495b3 0xf1256ec27105a9 0x28924b4c5c912d2)) (q (w 0x27e40618159029e 0x29ba061c03b02d2 0xc2419341598a46 0x1c1c25b49f9899e) (w 0x66c2a44707834a 0x66e01c838513f2 0x257a4fcc39d09ad 0x28fc06241298252)))) (q (q (q (w 0x25fc54e4a6f85ae 0x149c28f89a4953b 0x1344292854895bf 0x136c0ad818c8a4b) (w 0x2a0e54180c695c3 0x2692571c3090785 0x1c1a232c46b08ca 0x25fc0d247078a46)) (q (w 0x2b9e04783ba95cb 0x1ae60d285230d71 0x271e04989c71331 0x21c3124ae9851a) (w 0x180c2ca462580fa 0x2bb630180ba95d7 0x2662577c57b097d 0x26c38849998126))) (q (q (w 0x2ee30b80ba95e3 0xdca579c0a515c5 0x15f45694af5884a 0x121a57bc39d07fa) (w 0x1d3257cc5c9135a 0x4cc50480c50c7a 0x125421282c495f7 0x104033806911b2)) (q (w 0x106430b8391066e 0x1a620c89788083 0x174a045c3110115 0xf2c2ae80b10232) (w 0x832162c4750792 0xc241e186e50d3e 0x2b4a106c0a507ca 0x58c4a54afd873a))))))) (q (q (q (q (q (q (w 0x1a5453b494b82ca 0x2c063a187bc95ff 0x2baa581c5291349 0x131435c4b058af2) (w 0x180c2bc89a0960f 0x289e2ee8a269613 0x2c2e09985ef05b9 0x2c361ce83fd0769)) (q (w 0x1222587c6ab0f79 0x174202ec06100ba 0x14d42c085cf023a 0x11d430385ce9623) (w 0x2c5628882949627 0x1b262fd85810d91 0x3ae07580f10915 0x26d2078c28d12c1))) (q (q (w 0x7dc0de49b5881a 0x10140584b17869e 0x11d42c183d30792 0xd3c17582e90d8e) (w 0x16842c186c08163 0xec1f980c6880b 0xbce2f382f28d83 0xe741fc84511265)) (q (w 0xf74234870a9633 0x261c0e4470b8612 0x285a4c3c57b0393 0xba40ba4a1783e6) (w 0x9d4135889882eb 0x17bc2fb892c84eb 0x11cc2d085d29133 0x263e1fc898e9637)))) (q (q (q (w 0x2160428031018d 0x1b02059c1130165 0x17a450441138266 0x1ed41eb87b28d83) (w 0xf6c47f43d78f62 0xf8447743db87d6 0xf5e1eb83db11e2 0x1ec6432856f10ad)) (q (w 0x22e23d9c56f10c9 0x15bc00547b58c16 0x221c30c88b8963b 0x2c7e17383b28c33) (w 0x20fa590c43315f1 0x2082591c5710ada 0x2062592c89303b6 0x23da593c88d03b6))) (q (q (w 0x24ba594c8fb0c16 0x952497c92d0bf2 0x2cae2ce81f304fe 0xb62596c22310b5) (w 0x13f458342d98556 0xe6e1ad839a89fb 0x171a583c5150359 0x1aa2296c2a70a5a)) (q (w 0x47423d4b2f8ada 0x2cce2e885cf1663 0xc240528adb0961 0x4cc1c089b095b7) (w 0xa4422f49b18bee 0xd3427885b30b6a 0x173c0e58375068e 0xe5a1bac5970ba6))))) (q (q (q (q (w 0x15442a9835b00de 0xe5e2648a7286b7 0x29ce1c181350915 0xefa59ac4a50d51) (w 0x1cec2d54b378cae 0x2cee0f9886c9673 0x2cf626785230e15 0x249a59fc46915b1)) (q (w 0xac1894b418ade 0x2d0e2b888068627 0x1aa25a2c5751201 0x2d264198b478aea) (w 0x16e25a5c7050965 0x10ac2dc4b07960e 0x2d3613c859d04aa 0x7aa1e1c6570785))) (q (q (w 0x10b41b941eb88d2 0x1abc16d411d823a 0x233c59e8900885b 0x25562ac8954969f) (w 0x196a5a8c5791189 0xc241f280c10786 0x2ce62808b388787 0x16da5a9c1690419)) (q (w 0x28fc0604b5584fe 0x2a5654a820896af 0x290e05283e11485 0x16d25acc5eb0b55) (w 0x6a412b4b5b8a12 0x267603b899c96bb 0x3024e5c60b1395 0x21e257fc29d15fe)))) (q (q (q (w 0xc5243cc50b0866 0xac18b43158056 0xdc60158370862f 0x1e7a563c02b158d) (w 0x24c3be47278e4e 0x104620889548f3f 0x21c24aac6811029 0x179c33a48718046)) (q (w 0x18562f486148ceb 0x2bca589c5831625 0x13140ac43d987b2 0x14960e8852482b3) (w 0x1c8a27ec5d909f9 0x162c05745d98eae 0x1c8e0bd8000815f 0xc723d7c5e70f5d))) (q (q (w 0x17dc2c8431d8bee 0x22e2c0808a8b23 0x2712237c5f708dd 0xdac0c449c5939e) (w 0x1962fb80648313 0x295204fc01f013d 0x844a549cf8bee 0x11961b584649297)) (q (w 0x2b7a0aac36702a9 0xdac133436786da 0x29561f28ada84cf 0x2ac2435c0e510d5) (w 0x15f456a4ab188d2 0x66e272819a95ab 0x2b4233bc5e70ced 0xac25e45e58bca)))))) (q (q (q (q (q (w 0x168c43644bd8052 0x5d62c4817495a3 0x25e24c7c39d131d 0x17cc38c4adb86e2) (w 0x273e1f989ce8e33 0x66a435c1af10d5 0x7c4428419b83c2 0x291c22585b295bf)) (q (w 0x2d7e5a8859495e7 0x9662d284f304b1 0x6a4282853109ed 0x31434a820e8353) (w 0x1cb626f872c8a0b 0x1c360b484cb0e19 0xa6c14e8ad10ba5 0x288e33f8a2296c3))) (q (q (w 0x2be25b1c6950415 0x110c096846907ba 0x2ca6594859496cb 0x1aaa5b3c5a712cd) (w 0x217254ec7bd153a 0x21425b4c921054a 0x7cc4b04b6b854a 0x1b2a5b7c27d16db)) (q (w 0x37c12a46cb89e6 0x15f45334b718b4e 0x2dce11e804094cf 0x8125bac1f30409) (w 0xd40624b779676 0xe7449941318262 0x1e4622b87909267 0x268a5bcc41309ad)))) (q (q (q (w 0xabc1044347868e 0x200c59e88089347 0x2a1601c8a849013 0x2dee2da83630b6d) (w 0x3025bec5f90b2e 0x10741894b7f813e 0x49c5094b818816 0x137c4694b838102)) (q (w 0x13944674b859236 0x20025c2cb8509b6 0x2e1e3ff8803098a 0x2e2626584db1245) (w 0x2e2448c84d11235 0xcf442d4b87970e 0x210c0d28840867b 0x1fec40488009713))) (q (q (w 0x25a2404c7fd0fea 0x11a418485db014a 0x201c3f588010f3a 0x176e3fe87f50ff6) (w 0x14f45c284d90ffd 0x1ff40ef891089b3 0x210c0ef87e88f3b 0x2e2e2ce899292d3)) (q (w 0x2ad64018ab51085 0x17220b9c1730c71 0x253c4bf89711542 0x2e3e20c8338971b) (w 0x210a5c8c94f041d 0x15b44794b938aee 0x100c1894b958ade 0x103c5af4b978832))))) (q (q (q (q (w 0x24645a7890c9733 0x27ee30689fa969f 0x2a023c1c78316fd 0xa941044b7f824e) (w 0xb162c182c49737 0x1d9a5cec169041d 0xc04254476784d6 0x2e7e1528a9c8603)) (q (w 0xf125d0c16101e5 0x1d0c3604ba38136 0x2e9e4c28548974b 0x2b625d4ca7f14d1) (w 0x77c272803b15ae 0xc241df4ad78266 0x2eb60aa84889757 0x24da318c6310d79))) (q (q (w 0xa7416a46bd84d2 0x2ebe0088640926f 0x17cc0ed825f126d 0x2e9e5d382da926f) (w 0xb5a566c4691599 0x1f425d8c29f04ba 0xd4c2444bb388b6 0xc444604353890e)) (q (w 0x242449388fb11ae 0x1f8c22d8930976b 0x116c3e448f991f2 0x1f825dbc86510ae) (w 0x1c9c22d85b50c16 0x2eee33580dc9773 0x1c9c413850d1259 0x2ef60fa897c8a1b)))) (q (q (q (w 0x109458f4bbf90da 0x182c2d94bc1815e 0x2f162d684a09787 0x23da5e3c9b71039) (w 0x175c5464bc98ae6 0x2a3630b8a8c9797 0x24c448a84031211 0x20942ce86ec979b)) (q (w 0x96c12e826910da 0x25407d85ba979f 0x2c641af89dd1282 0xb9c5614941931e) (w 0x37432c80ac97a3 0x2f2448d40ad80ea 0x22d645a83248cb3 0x12fa5e4c1531041))) (q (q (w 0x12825e9c9890432 0xfec26b4bd58a9a 0x2f66183898897af 0x250622889410765) (w 0x23325e9c31117a5 0xeca5edc3eb07da 0x2a8456c49f393e6 0xa145c54bdd8182)) (q (w 0x1f34132886c9717 0x2f7e4fd87d084cb 0x1f325f0c34f0379 0x9d613a87e504da) (w 0xc3a3e6c1770aa9 0x1b1415f430f8c62 0x1663628058857f 0x22920f3c6c503cd)))))))) (q (q (q (q (q (q (q (w 0xe745eb46318d8a 0x12a2452c4530d8b 0x118c56c4bd7875e 0x2aac1ae87e697c7) (w 0x165c149899297cb 0x4cc56482d697cf 0xf2623a83c89593 0x2fa626f84cb11a1)) (q (w 0x2fa43fa84c91001 0x23441f289028993 0x2fae22889f297d3 0xb724dec2931379) (w 0x76c5f6c1330bee 0x17e4301891497df 0x2fc4531893497e3 0x296e2fb8a5a926b))) (q (q (w 0xf3a531ca471325 0xf225f8c0270056 0x116c04a43c98806 0x9ac47c8bce97e7) (w 0x17ec3d648f98b52 0x1fb612e87ec979f 0x2fd62d181f50ac5 0xeda5fbc7270941)) (q (w 0x27e2452c8a5012a 0x12424fcc40108a2 0x11444c785b70cca 0x17f42cb847507f2) (w 0x2c4e29a8b128ccb 0x2762145c5ff0515 0x2fee22c8bf98a26 0xbfc5fec34f05cd)))) (q (q (q (w 0x2fe25ffc4a505ff 0x100424a4bf988aa 0x113c20689fe8803 0xfe41748962889f) (w 0x30061428254892b 0x86a601cbb30015 0x16da602c2bd03ea 0x4240564c078bf6)) (q (w 0x223412e8874815b 0x21d612e886c8213 0x1f2a604c5170359 0x996132826b04ba) (w 0x1f2e2cb85fd0b9d 0x21b2452c2fd1149 0x166c17f4c0b853e 0x77c5474c0d8b32))) (q (q (w 0x303e4c582dc951f 0x151a608c2e7076d 0xcac08545d58baa 0x2a6c28589e30626) (w 0xcae22d8ae68217 0x16d2519c5971465 0x180c4884ae78506 0x167c5594c138c02)) (q (w 0x2ace1ca8aac8b3f 0x42a51ec4e71479 0x9ac3e8410b8bf6 0x14de1748536982b) (w 0x14d42e783c71535 0x305e0498a0a878f 0x1852333c1d50ccd 0x306e3bc8c198e86))))) (q (q (q (q (w 0x201a60ec59d0379 0x15dc4784c1f8ade 0x308e2b789149843 0x1aa2612c22b1179) (w 0x2d9447d4c278ae6 0x2e565ca88fa9853 0x1fa2615c59d0b69 0x48c24347ed8fda)) (q (w 0x21d643a88328247 0x27b442382711015 0x30b6288861e93db 0x15ac6124c2f8b72) (w 0xd841814c259066 0x166c06782ff06c3 0x116c04781030b32 0x30c64bf8614819f))) (q (q (w 0x203e40d8615101d 0x30ce2b58565108d 0xb6a617cc2f0b6d 0x30d631a8639039e) (w 0x30de4bf86c1114d 0xefa0d0c3690341 0x10d435b436988d2 0x1bb261cc48706a6)) (q (w 0xa4c5314c3b8506 0x28ee51d8728987b 0x1f12612c2211849 0xb5416b81d5025a) (w 0x15942b488fa987f 0x310e0ea82dc9883 0x1594273841511ad 0x17d41ea858f1882)))) (q (q (q (w 0x31162b288069883 0x86c12981c702f1 0x9a40ea82d482f3 0x311e13587c4838f) (w 0x9bc3e34c49838e 0x30fe61f8c491016 0x20b2624c56b0f8d 0x4b43bc82d704ca)) (q (w 0x313636086c69897 0x16da627c56b1075 0x15a44774c51985a 0x7c01183c498a7) (w 0x1ca44bf86c098ab 0x16dc285861e98af 0xda44534c598b72 0x7d40bc4c5b85ca))) (q (q (w 0x1f8c20b87d682f3 0x317e3a18bb098bb 0x235a573c59d15cd 0x75440c4c618ade) (w 0x31962b2890898c7 0x171c29685290311 0xbac37e41898bd2 0x1bf618483248a5b)) (q (w 0x319e2b28567123d 0x246a634c56f0fc9 0x9ac3ec4b4f969e 0x9a46214c6b9076) (w 0x1d16233874498db 0x4b4621c26f1885 0x16e4616880a98df 0x30b612d826f0b6e)))))) (q (q (q (q (q (w 0xf7c30a8aa30b1d 0x1c842dc4aa38bd2 0x2692638c45b0526 0x9524d2c3531272) (w 0xe744be411d823a 0x1e944d94c7383ea 0x9ec41347a589c6 0x20b430a883a98eb)) (q (w 0x312435a8c4a905b 0x172a624c5e90e66 0x11a44814c778a3a 0x54c4dd81c698f3) (w 0x1c846284c7b84d2 0x23c149845b18e2 0x205c59e88228e43 0x15dc47a4c519036))) (q (q (w 0x77c1794c7d9082 0xe561ca833698ff 0x1f7c3f08b3d0fa5 0x31c60478c709903) (w 0x320e4818c7f1209 0x31c2642c2831015 0x31444104c718d02 0x321e2b588bc98a3)) (q (w 0x2012545c08f1515 0x1ca2644c7f90ad2 0x159c42e4c8b81ea 0x225c2b4888c991b) (w 0xa9414f884a991f 0x324e14782049923 0x3256431856510c9 0x21b264bc2a51915)))) (q (q (q (w 0x51264cc81504be 0x326e104814582c2 0x20ea64eca011179 0x15dc4154c9f8aee) (w 0x328e28a8ae69943 0x23f4652c5771069 0x31f664f8ca118fa 0x5dc63e82a51941)) (q (w 0xda263ec7f30efa 0x22ee1848a371176 0x22ec653c1771125 0x22ee44487ef109a) (w 0x19242df85291871 0x1bcc54284b7026e 0x1b8432b864b0c9e 0x5a418484d506d2))) (q (q (w 0x329c15a82b708d2 0x223444788891176 0x22143b4884d0fde 0x2e0411b8c7d1116) (w 0x2d464e840b083a 0x4de07283d5184a 0x268a15bc1f312f9 0x75456e4145828a)) (q (w 0x4de09b88ac896f 0x17222dfc59d10d9 0xc8c0c182db0906 0x29cc0838871064a) (w 0x120e2b488bc820f 0x19262f485e1112d 0xbaa370c9ef1071 0xc0c51783b9069e))))) (q (q (q (q (w 0x31641b2861f0a06 0x33c2dc81031326 0x105c06982430522 0x33e22d808f082a) (w 0xee2069cc4f120d 0x1a942ae859b05fe 0x15ac4f5424398b2 0x187e4e6883e86cb)) (q (w 0x33e09b8c25019d 0x1da661985711261 0x30cc4224871882e 0x212a438c41710e2) (w 0x214c2738aa316de 0xffc20b886310b2 0x31944834885882a 0x225e1ff84171117))) (q (q (w 0x22ee1528a3b1881 0x21b4495826314bd 0x24724beca9312ba 0x209448ec97d0ada) (w 0x28243a686b5096e 0xa9444b88bb1262 0x19240478871110a 0x31144024871882e)) (q (w 0x30940678871110b 0x21c64438137082e 0x244c06785651229 0x33e09b841710e2) (w 0x318a09bcc2510a1 0x1ad447b82db12ba 0x28f409687330e32 0x159c46487d711e6)))) (q (q (q (w 0x17a41ea84090ad2 0x33c6298137054a 0x8240c2858e8813 0x1ad434f897b05b6) (w 0x4b4360874d0e92 0xf5420485690fae 0x33c09b82a50bd2 0x5dc3ef4409917a)) (q (w 0x1f643e982a511fa 0x2e0420e840b0f92 0x225e2348af890e3 0x167440c89cb11ed) (w 0x21b40ea81df04b6 0x4b43bc82db05ae 0x11a411b883a92fb 0x17a421e857715f2))) (q (q (w 0x2e944be4993825a 0x25f62f4899311de 0x20aa4c9c57310b9 0x215c2bb89cd846e) (w 0xf54438897d054a 0x31a462e48718816 0x15bc44b890892fb 0x27ae09685e9087a)) (q (w 0x27ac4778c291191 0x25f43d882a50bd2 0x1634205841d10e2 0x33c1ea8c250812) (w 0x102c44b87fa8813 0xa9421e812d1912 0x10243f587f90f86 0x33c1ea8c250bd2))))))) (q (q (q (q (q (q (w 0xda451a84b48813 0x224c0b4830909aa 0x2e04447888902ee 0x1fbc647840b083a) (w 0xf546128409109a 0x75413782d486d3 0x77409582da8813 0x23c42b489128257)) (q (w 0x7cc60e440b86d2 0x308411b883c8f63 0x28f21b4c3690816 0x1f4c152840b98ae) (w 0x1f2462e87c30fb2 0x9fc1218c8c8fdf 0x20ac21988650122 0x1bec2b5848712be))) (q (q (w 0x28f455187311096 0x2164429846909ce 0x2136096864910c6 0x312c135859d1859) (w 0x1d3421986b505ae 0x34c23486c115f2 0x34e152812d0c92 0x21c60ef8aa515b1)) (q (w 0x1924363840b1179 0x96c16b440b854a 0x1d3421986b50486 0x1b0457c88cf1113) (w 0x235446584690ace 0x4b406980910816 0x19243f7884d054a 0xffc20a80cf0746)))) (q (q (q (w 0x30941ea8369082e 0x23545b2893081a7 0xa94069888b1176 0x19243f783d5109a) (w 0xe8c1ff8415082e 0x34e61280cf06d2 0x1b0457c88890ffd 0x15ac3f480910ace)) (q (w 0x1fec44282a508d2 0x4b406987eb100a 0x33c1ea8c250fde 0x192420a83ff0746) (w 0x22b44438369082e 0x34e030848a819f 0x275408b85610239 0x2524557411d955e))) (q (q (w 0x1a3c0f24369929e 0x136031804d0bca 0x5da0f2c60b0c61 0x8dc419440b8626) (w 0x179664e8577082b 0x18c614882931015 0x192648d89cb103d 0x2102004c0750011)) (q (w 0x17943be468f846e 0x1a3e4cf868e8bcb 0x17223f7c99f1081 0xb6a426c9a312d6) (w 0x19be0ef85230cde 0xe041c3870502cd 0x17a416d8ba70d56 0x148c0ef846908da))))) (q (q (q (q (w 0x38e08a80e282cf 0x171a08ac3e914b5 0xaac3bc43e986ce 0x2b3410542ab8bd2) (w 0x222e2918b4a9113 0x218a322c57b0c89 0x161c550488f8ad6 0x25fc49289710b92)) (q (w 0x2a543558169129e 0x1f8c47c812d05ae 0xe742f483a30ad6 0x33c506888f054a) (w 0x1f42449cc250bca 0x224c1b24897941a 0x22ee2b588049127 0x59408348939126))) (q (q (w 0x1da60fc8768820f 0x1c843f148939126 0x71c16b8825025a 0x241c504874d0d6a) (w 0x223c152856b11f2 0xd942f483a3184a 0x22ec44985e5019e 0x112c17f43658ed2)) (q (w 0x167437689e30352 0x21046248c3f12d2 0x6a639986b50bd2 0x96c0d4809116ed) (w 0x1ad43bc82d705b6 0x4b450685e90e66 0x210418688348353 0x11b435d8c348e43)))) (q (q (q (w 0x17142e480230616 0x1aac3a484b50256 0x253c34c812d0c9e 0x28dc51e87d10d36) (w 0x17a40b484d3192e 0x2fc41a54023854a 0xbfc17e88d10b0e 0x2441da83b70896)) (q (w 0x17a40d48a3d0e42 0x8c44b86a9073a 0x22f42b38851054a 0x28341de8365184a) (w 0x8e3f985e5019e 0xf32095c94913a9 0x41c10440b7816e 0x1ad432a86fb0416))) (q (q (w 0x1ccc398894f12fe 0x139c51e8c8b0e52 0xbb417e88d707e2 0x2441da83b70866) (w 0x17a46198c670aca 0x27442e44107854a 0x325408388bc8353 0xe741de80cf184a)) (q (w 0x8e3f980230bca 0x31644068c6f176d 0x9fc2ce85a91526 0x1d5439389b2820f) (w 0x163c425885309c6 0x1ad44bd8107147a 0x17a41d1874d0e92 0xfc642e809110c6)))))) (q (q (q (q (q (w 0x10cc5db86fb1305 0x9fc0838c590d66 0xfc430a884b0b3a 0x11a4048856710ba) (w 0x1fac42c882b099a 0x17941d18c2510c6 0x16a401183650bd2 0xa4422d8242820f)) (q (w 0x163c3d288348487 0x28243a4897b147a 0xa942f4883b07be 0x11a41ef8af887e3) (w 0x9fc62c84330d8e 0x90c3e8812d0b3a 0x25fc62644cd8bd2 0x133443687790d56))) (q (q (w 0xfc404882430fa2 0x90e2b382a50bd2 0x5940d081851581 0x24ec1df8a3d0b1e) (w 0x19c44bd8209146e 0x1d2c3a486b50d3e 0x11a41ef8a090e9a 0x90c4808787030b)) (q (w 0xd942f485e50ace 0x41e08382a50046 0xd0438d837f0c65 0x306a0aac15508fa) (w 0x41c45e41a18bd2 0x61448441078fe6 0x325415285650f2a 0x24448e41858bd2)))) (q (q (q (w 0xa942f484b7104a 0x4b413982d68487 0x1d3435a82428683 0x241c42282a51412) (w 0x17a40c288631262 0xd940118107110a 0x2e32011c5e5184a 0x1d9c44b4107854a)) (q (w 0x214415281070d56 0x15f41ce85e9184a 0x20cc2f280cf0046 0x2a2a0c2c023046e) (w 0x25fc19e424385d6 0x272c43043658d56 0x90c284834e86ff 0x16e41af8a8b073e))) (q (q (w 0xcac2ce828508b6 0x229c009808c8487 0x25c436081b100e6 0x58c4a7897f0d12) (w 0x254c35586ad0042 0x54c0e3826918f6 0x13e4121881503aa 0x39422d82850b72)) (q (w 0xa942f483a3016a 0x38c12b40138b3a 0x2adc080407384a6 0x28242e381611206) (w 0x253c4bf8b9b146e 0x1f42046c2a50bd2 0x4c04686ab0ece 0x2f0a009c2a50bd2))))) (q (q (q (q (w 0x1ebc63888230e4e 0x15d404686ab038e 0x17a4545845b0aba 0x1f7a071c86d054a) (w 0x11a43b8884d02d2 0x1d9c3d787d90fc2 0x21b4071808d0d56 0x33c09b82a50026)) (q (w 0x61401185e90bca 0x4e3f98023082a 0x4c046c5710015 0x1fa2009c023082a) (w 0xf745d540238ae2 0x4e0098886819f 0x23041e7811b15e9 0x2c341db82fd062a))) (q (q (w 0x19c406740e38afa 0x4c45640cf8e96 0x46e152889a8027 0x4de096826f05ad) (w 0x6161b6836b0b95 0x4d416d80630915 0x122c0dd804c838f 0x11b4091424385b6)) (q (w 0x21b459382f28247 0x96c44682850526 0xd7e11a88328657 0x218442c8b3d10a5) (w 0x3204363436d90be 0x4c11f8c86877f 0x253c10543f19066 0x4a266c2d70d56)))) (q (q (q (w 0x2afa009c3f10466 0xa0c6174233873e 0x25fc2568b9a87e3 0x2312256c2a5129e) (w 0xe44a540138026 0x179623385c88b0f 0x1932390c0130f55 0x17242e3846d0a56)) (q (w 0x179422286e70c5a 0x90e12185c6888b 0x14ae22e85170b71 0xfa22f2c46d06cd) (w 0xdf4245462d8bd2 0x37c5f0437d8876 0x15fc0fa82811802 0x2144140c59d0a56))) (q (q (w 0x1114243452b902a 0x1bec355897f06a6 0x13440b344458d66 0x1b9e052888882cf) (w 0x31a0b3c1670cdd 0x17942e44767805e 0x167450345e58b8e 0x6601780188ed3)) (q (w 0xb5a0b3c5e902cd 0x15a441247879316 0x1e960ea872c8f2b 0x1b4435b887f0c75) (w 0x90a369c3890da6 0x1a32121c5e90246 0x3e4102474f8e9e 0xc7c2f286d281f3)))))))))) (q (q (q (w 0x21162df85b68da7 0x83a425cc931025 0x2e60b2818b0172 0x200a0b2c37f1019) (w 0x20bc1bfc7e71396 0x7cc4a2486382ca 0x1cd417186d290ff 0x1cf40c280c70752)) (q (w 0xfa443146d387d6 0x251436943e9830a 0xfac245874503e6 0x1c3c2b984e8910b) (w 0x62c0b481630c4a 0x8d41bf84e98326 0x1dc111884b02ca 0x29cc1c38061018e))) (q (w 0x1cf4091848b110a 0x1b6432f867f0df6 0x1ab435786b312fe 0xfac2f482db0d56) (w 0x7cc2ce858d0266 0xc3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357348476),(4,17613609697087759711067297850243203076),(5,2064508),(7,2596366326361586457937370323034117),(9,139653010686105),(12,1072076627272867924134617776133),(17,98967321813032),(30,9740205152083120300036),(32,75264524615074624495222936),(34,34896852982517152109782214274942659366641993908230),(35,99136086609449551411879961),(36,1582216129874555527191914881269764),(38,4259615212480277373980148615350871353953861638),(40,1080969475564830879),(44,1148522920622030982),(46,106390194929471083826520073),(48,1551071828451749171509592157819167901864719591103143378969),(50,279803768023152512159233417241),(52,1121531563320549577),(57,75565907353110007013261468),(66,84628054328772927114387461),(69,77682892790167791954632854),(70,2064437),(79,1764762774112797123438590556241924),(85,38690312209603702261407785),(86,3320801272524366372887),(87,628941247846624910751009652919),(88,631420150498008126055739801686),(89,117658147291287),(91,6288156110734699188960037119156279),(92,51513588583429360341973990011895488533),(93,136905372737751),(94,138001327235220),(97,27038928898791782923768526340054144094597372084240),(103,14130669884555758592073),(105,871548476862218111508604395529),(107,1153058409308496087),(108,51510160895823749418672850371321397252),(109,96718788228421268221042729),(113,42208039755684025570193541756507275412),(115,16711688244),(117,871548476862200092713994657813),(118,89464679944441726964629529),(120,959366238379024541),(121,11843278096073809510408),(122,1860043275114045481),(124,8154307656827316445339),(127,1736757),(128,135255433724015),(130,106393699950458326626271264),(131,8377244298097395597153434706911287),(132,7822284280641524047925),(133,9408979020804251230422),(134,130869688240410236721250326),(136,5192853998051396058752934149816464),(137,84628386370172851560062996),(138,871543943390394555002683662368),(139,139653010940059),(141,38690312209626242920931369),(142,42208060040567997848007791489848926358),(144,84628312650750550461325332),(146,1582191373794258791633498526580740),(148,871548477895258300936769216537),(149,767592647792980344496917561399),(152,84628386437713650757320721),(155,96718788372538105765666845),(159,1008911880453062808),(162,7748648065776755916310610958573623),(163,10920940892388331905032),(164,84628386437713650757304337),(170,151102985252886795056965713345359145844742),(172,108203546837467422882717769),(174,89464348029139843910148101),(178,626473226929453658922753114156),(179,21103786600415719543004678070133325830),(184,10847144907794660253730),(185,172880391634971897449285331096375063085062),(186,15503646889),(187,1121523314097307816),(188,5071211536932491250450796930990230),(194,1720445434923180094),(196,519972560238955435970054583752681536487430),(199,52177918748921208590256281481117925394),(204,234972378682401629920674220171352545369729375154601990),(205,2596428236965552775253462702432273),(208,38386973832963681820303389),(210,14093889002892973367358),(212,63475018331581814569512828184115527703),(222,137455463710854),(224,128452426897000134244384806),(227,7140200500799735943003349728083985),(228,9372054006909684719814),(235,14610226646838981910546),(242,1139547611097505980),(243,1085464828318040198),(245,38386973832974676936548377),(262,3800421132487614578713),(281,1139531116745236628),(289,285878492840040707544201163250119852970185875458883590),(300,8744815141316914987162),(306,864793393506000949),(307,2576128492272047016320048250077190),(314,1135012669683114037),(320,626472922521282957321277120669),(325,9408979025750845300893),(341,314470925933356867184874709021),(342,1396148323769114649),(344,14093889002892973006895),(345,14093889002891899265055),(347,1139545959749345461),(349,77076068507949713904205980),(351,1148522920890466438),(353,900812293511520361),(354,633902377437122862257838407832),(364,2596462900193347027015595561713696),(368,67),(371,1613958),(372,199),(373,1728646),(377,38387564200831634429665328),(378,111229994015636605253779504),(379,2150158272584468679683760567369732),(380,123314344747336099095494722),(383,1053968221517553861),(384,1062975420369567944),(385,125358017413317),(386,125358554316997),(389,179226167279687),(390,1040449724912943272),(391,252565762539074205341745987588),(393,14362935495),(394,15436677319),(395,15436792007),(398,279803768465896887926265290777),(404,135255433986087),(405,5131974574335942536392242470117460),(414,945853897755955138313851486262),(416,96718788498656487719551005),(417,1679494),(419,1135036313747824796),(420,1794182),(421,1925254),(423,128657491853447),(425,106390194929471083827011616),(428,995414278663643334),(429,77380144857959665224777889),(430,1026915276597567525),(431,16711491636),(432,125357748953229),(434,794825212963138744776158330934),(435,2576145827663652890332513010057222),(436,1022608296107134116359058210871),(438,594280739987717656666369171510),(439,1080978823225868432),(440,16712130759),(441,1144037465621479582),(442,42540468506038256780661757726332453045),(445,123149664657433),(446,871548477452536439869004161056),(447,626473226929453651226171637800),(452,12396716465226405969936),(453,12396716473473078755344),(458,8892303531561723240584),(459,13208332683068834390054),(460,7),(461,1080994217730908304),(466,1121519464799273012),(469,125908645748947),(479,594280739987717642372718010396),(481,31133049917325893372657684),(483,633902378359595188228003143895),(484,77078208586990535065616582),(485,999917878962077846),(488,111229993524735998929010736),(491,1008923978503487577),(492,103366957998189880329822233),(493,1008923970248548377),(500,86400313097585070367012122318489002600148468696783479901321567264999613710340),(504,5152358512554417010003859836723373),(506,123155503849561),(512,77379554490086765215948960),(514,140202431144114),(516,96718788228421267281485853),(517,9187518997882446725288),(520,1112512817314111641),(522,16711360564),(528,8412679162495584509989),(532,9445881518899032973502),(533,121506639347867),(534,15495841518406615826464),(544,871548477452536439868466921501),(546,1967820067045157436747294370761356670040478424806272925702),(547,77380661308244186231382176),(551,9445746392767196111008),(562,2150175607069896720337866078683142),(567,279807698175895012607900786705),(568,12913288357382577635358),(573,1008928926708973726),(574,13503521126143666995246),(577,2031701),(585,15384998937023700566036),(586,1108009218291196117),(593,132506520682669),(598,124826313813708215882883127),(603,96718788498638895332040745),(606,15973802119),(608,2810137),(609,314466089639728555113471746068),(611,1080990369707925609),(612,1035937876733141093),(614,38688024583653881769361430),(619,8449599696438547857609),(620,8412616109903590531145),(628,221504458652010419918350123693638077356985579955355654),(631,1878061525001658410),(637,911162559226249510770317238320),(638,38388006967746293205024816),(642,217896187293743957622208512008),(646,8744788083430233243692),(658,111225898279992141828972585),(661,626472922521282957319531315244),(662,120960574455942),(663,1139532766214004890),(667,17114685671),(668,115457101755155197662519358),(669,140754200223945),(682,1884262),(707,12961453738228705761251635348446978052),(712,279803768465896887926399508505),(719,9445881518899972595902),(735,16980598842),(738,210015311880271),(746,500938018321198596926175571954483218481200),(748,415961757322706005379592093700),(749,2810206992015150592083740743505054497895858216),(754,519972726879272354258415382750019358687238),(777,1008892082800304153),(778,14093884482798926438459),(780,141303955193920),(783,136354744139828),(784,16711606324),(785,9445872513898734067869),(787,1825580282690812405835944039596036),(788,14647012050793696116740),(789,14794586003383372529668),(790,4259615215139057913818431598377923224203821062),(791,30528955996465789566951449),(792,1139514620110077996),(793,15089787958356128956422),(794,14610172612439680614406),(795,103670111835338168452448288),(796,119688341966159519812812806),(797,14351918195407746891782),(798,3547417),(799,1860034479021023257),(800,193140408490553001469529890820),(801,3252489),(802,76776124719558513741570246),(803,129660245848911147956273160),(804,626473226929633806206383194156),(805,3481929),(806,14794640053176776130566),(807,3481959),(808,9445746396616224137249),(809,3481969),(810,3514697),(811,3383639),(812,131956697890928),(815,3449113),(817,3514649),(818,77078356066362034874646680),(819,316932297315474092465424957460),(822,3350811),(823,2596462900193347157621634157060128),(824,3514711),(825,619035913110468662295442735260),(826,14093884491596093202491),(827,21103786506321093292463018965465268249),(828,3350823),(831,3449129),(832,139104127131760),(834,49186425787276915460566316993476747272),(835,96718788507646094385324057),(836,3416365),(837,3416379),(838,2271823009066154195719340926566406),(839,9445854480804029972532),(840,217895582757038166813528195080),(842,2547993),(844,3449143),(847,3547447),(848,3383611),(849,3449161),(850,1139539913710731452),(852,1867876),(858,3547457),(859,14499618272979467206722),(860,316951037621280721450104766512),(861,3252551),(862,96718788444595699803660333),(864,14093884482798926438462),(865,7969898772232433631384),(866,1031445275377049801),(867,1753174),(868,1148557009375518910),(869,8744815141316982169778),(870,2576106205723455516897699810164756),(871,15053020595190753755202),(873,19184907306809842180215794359312912561459385980550719578734608),(876,3416405),(878,9335174021313602289812),(879,129661463554701342867070988),(880,138552693653588),(881,4464621025928092917792),(883,38386973837479376075546649),(886,9335178527112722612397),(887,127006882062505),(888,12949965645805820968966),(892,2892105),(893,3514721),(894,812120101642945084477399400456),(896,3416421),(897,3481957),(898,3383655),(899,316951037621262706499624878118),(900,8412471988114417819676),(901,38387453524891685003911241),(902,3800484181233600225321),(904,67103352950441143751065734),(905,9408965512754617630815),(906,117657945710681),(907,12987084341976047935520),(908,36574175403855696391118880),(912,139653010685976),(913,544757697216916351233681227817),(915,1139541005369638956),(917,1139514621720625180),(918,89464237222574612355031048),(922,12544182333624384331796),(923,316946806048780591182765228040),(925,3416445),(926,1261056276323049479),(929,3137857),(930,871548477969045275582340440096),(935,4259616578594978796625150194012710522918666246),(938,96718788507646094385455145),(947,84628054184646193696636933),(948,1153060607593242781),(950,1139547611433148632),(952,1139547611097522392),(956,96718788372538105765781533),(958,1736788),(961,25577260004510761416228180309431184015494511493124),(963,13023977812529536008224),(968,9445872500152691040382),(970,136350985265196),(973,9335119940178143903772),(974,8855446054062535483441),(975,99516339626068),(976,1474645),(978,89464237222583958203867144),(979,139104127590512),(980,139104126632036),(981,1245208),(982,9445872513900143747292),(983,96718751551107552183230505),(984,1139545958205792390),(985,138550679609398),(986,141304224751728),(990,96718751479049958346686489),(991,127008023060591),(992,1720497661793001534),(997,9408979023553500029150),(998,1121505171081592934),(1000,1277980),(1014,6862999535716219199528),(1015,9445854480805841911860),(1017,1376296),(1019,837764099160416317),(1028,628946083992661255283329531944),(1031,945850874408343397065137070124),(1032,1135039612617457708),(1034,1409068),(1044,27040902729818920201233019763310921857653914411016),(1046,945850874408379425862156034100),(1047,6287740115727710018373574700695556),(1049,1474612),(1058,1153060607593250874),(1061,9334867750696054710316),(1062,38690312124035309609869350),(1064,1490998),(1073,1900483810588535262199921174870537751576892319910085132292),(1075,540417582215828345356596821566431277760518),(1076,6369374840931900075437191673905170),(1077,3772827801924709484113824456089625),(1078,1523770),(1079,6346436628220253446184),(1080,21269940085032647230299291603884646432),(1081,837765198806908986),(1082,102266661511229),(1083,564532698138107373520033136656),(1084,841875700164511301571317506068),(1085,20805238791),(1086,96718788228420167501291537),(1087,103366643851285),(1089,1736884),(1091,1572928),(1092,38386973837479376075546646),(1093,15237582624166152822822),(1096,9445881518900375281886),(1098,17114734823),(1100,1135039056150536257),(1103,1638472),(1104,38690312137559852387328025),(1106,4645228937543838266731478532915352),(1108,792320314938127971691268382745),(1110,1835104),(1112,140204444491977),(1114,99140366285608095958220808),(1116,1966192),(1118,2031736),(1120,1121518367436087494),(1121,84627943648315082530856985),(1122,2080894),(1132,9187564039927376715936),(1134,954858789118541908),(1140,6653214726911094197125756091703304),(1141,2892057),(1142,77078097811945552831226054),(1150,3800421132488084480041),(1157,31133566376633007266439209),(1172,84628054184646193965113349),(1175,9482747982143776850032),(1177,68916889258322026468835528),(1178,1157562001888608352),(1179,96718530190178667668627501),(1180,871548476862213607912668135453),(1182,105015843979419),(1183,3416373),(1184,348491185187354212491162777215943228948632),(1185,9445872513899808170197),(1187,16980517093),(1189,1582191373794258791636246970105860),(1190,2941239),(1191,3383607),(1192,316943782295268410074354491424),(1194,139104126631980),(1195,3121473),(1196,2924865),(1197,6491004971315137082132528229744672),(1198,16175112365),(1200,959370086871089309),(1201,9076798002144061595846),(1202,38690312196094553116606512),(1203,1126035161471426738),(1204,8855247895676850700337),(1205,3137847),(1206,9335178530960543547549),(1207,38387564200831634093973536),(1209,871548477969045276132096270368),(1210,7464243685181435996734038578044969),(1211,1860038329056813078),(1212,1121531563320549592),(1215,3383679),(1216,128654404575399),(1218,3023169),(1219,9372067517708566831302),(1220,9076770979996407218326),(1222,97021019827457707991564320),(1223,1139534415213011092),(1224,1148557009039663292),(1225,125356540076086),(1226,9335174021313602404500),(1227,9445872497405053149372),(1228,8302007727800892956829),(1229,140754200232147),(1230,972894631593811989),(1231,140754200355032),(1232,1153058410315129045),(1233,1396185707433091110),(1234,2157849512194005692042353814227879173568668012131656007686),(1235,26598655675502555197259796),(1236,7379472288206509449257),(1237,122610177507483),(1238,3137889),(1239,31132238197548901095252000),(1240,18777536198219978401174215792364224537),(1241,129757741752521),(1242,77380144799410671918325920),(1243,16980418733),(1244,15369674953),(1245,1445688469291827220),(1246,9445872513899337982109),(1247,102262970523709),(1248,9445872508951536042110),(1249,9408839395470833500310),(1250,72543814291110806080848008),(1251,8302007727799416561821),(1252,2596405940442843567584320935952392),(1253,9335178538109248176301),(1254,1121496373041479732),(1255,314470925711887851907893633044),(1256,65289927305007552445276183),(1257,111225344855152483302383633),(1259,15302557749),(1260,1153061709319864540),(1261,130857387614409),(1262,1153060609606656197),(1263,9445872508950931800237),(1264,9445872508950931742893),(1265,139104396026052),(1266,140204444623064),(1267,125356405858356),(1268,15302557876),(1270,1135006073687121981),(1271,16913170485),(1272,138552693653556),(1273,5192923331760982463072209833967816),(1274,140204713124056),(1275,837764093053476917),(1276,9335083949321189236937),(1277,9335178538108174434461),(1278,1474681),(1279,77379554481080115515695264),(1280,1736825),(1281,8449599696438547783828),(1282,65289853292827638014066824),(1284,14093889002891899494462),(1285,9335025397028340605076),(1287,9445881521098324631742),(1288,9408979025751650787518),(1289,316932297315474094114356854804),(1290,9408979025753261441212),(1291,9224227823600461521050),(1292,9335178538108174639292),(1293,7822266263500544508056),(1294,9335178533710127923373),(1295,1396185707433091094),(1296,11806492703664705249289),(1297,10957658747848140128288),(1298,1582191373794443236556237485244420),(1299,96718751605150747778801712),(1300,1108018015256764614),(1301,16980467941),(1302,9445872513898734166197),(1303,1139531116543770772),(1304,96718751551107552250355760),(1305,9408979025203304448190),(1307,1396172513494884393),(1308,1121523315238314150),(1311,2629913),(1312,1396148323769245737),(1313,84628386433217747979804692),(1314,9445872497405053075629),(1315,16980598910),(1316,84628386370159656615223316),(1317,1148557009912217778),(1318,1153058410315129033),(1319,1153059510028083401),(1320,139104932864215),(1321,28413003779731519931858964),(1322,272378244514546306219145355289),(1323,38387564200831634429632553),(1324,96718788228421268220911641),(1325,871543943390394556651951104032),(1326,2695489),(1328,2596405940442917354560615774158856),(1329,9445872493555621273726),(1330,97021019827456608211435552),(1331,140754200223957),(1332,96718788372538105765691417),(1333,1445712109395959849),(1334,1153058410315030729),(1335,2596366326361660276430065990025224),(1336,2048741265551575773503484044935176),(1337,871548476862218111511356252177),(1338,13208332675371313209382),(1339,1396163717401862169),(1340,10921224649951651635208),(1341,1153058409308397769),(1342,911162558709727164258098479149),(1343,1445703313302937625),(1344,215421214094099937019488895001),(1345,2596388617443576016437586547605512),(1347,8301994210404001357972),(1348,15369666760),(1350,1121528813467664599),(1351,911162558709727160407928873001),(1352,2596366326361586435410575623372808),(1353,102816485318804),(1354,38688024583653881769410592),(1355,316938946591989954306904424473),(1356,11474271148208413655048),(1357,140203907670214),(1358,314474552489441271389002104857),(1359,12618009845614873600070),(1363,2854842514969544049688571825300222371181232160),(1364,115759370031468515267313689),(1365,1026913077574344741),(1366,9445881516150924902576),(1368,314466089639638481471992438806),(1369,77380661380308376332140689),(1370,8855464075062946955301),(1371,136905774383190),(1372,84628386370166254490329113),(1373,96716463925156081484242976),(1374,1400667868462891030),(1377,990910679707459780),(1378,2596428236965737206653307412938784),(1379,136904634474695),(1380,2596388618048038926263045560172569),(1381,69952732866675862573834055676009324552),(1382,11474446824332237398038),(1383,11474298200596664598550),(1384,17114816570),(1385,74356907868128918665347224),(1386,75263602232841539813818520),(1387,21269940085032647230299291603280666649),(1388,871548477452536443167740338208),(1389,1121528813467664583),(1391,12148170806),(1392,89464680070535919931039782),(1393,12618036865563303157782),(1394,15237587135462965567550),(1395,1153060608666984621),(1396,8302007727798946734237),(1397,1148554810687758552),(1398,140204444491991),(1399,136904701427878),(1400,67103352950441143750934551),(1401,9445872506202085826686),(1403,9187446939738518765720),(1404,316951037030921854098539528224),(1405,21270224038765284928026286325451898888),(1406,74356907868130567932788888),(1407,1785067466335404185729185746173972),(1408,115759333137980367848308761),(1409,172881887523589297107181947861687311925254),(1410,140204444491992),(1411,626473226376236005192010940587),(1412,140204444491989),(1413,96718677692073663374163993),(1414,1121517267924459668),(1415,124524045330186429364928537),(1416,9445881521099398504607),(1417,9408965510005369086167),(1418,626470506403655686489848053916),(1419,619044377214654560521313239220),(1420,76472970819351034809909448),(1421,9445881518899301408958),(1422,2064469),(1423,990910679573217414),(1424,547208187676275645208037146656),(1425,15302295677),(1426,8486367059600433004593),(1427,7822284272946888998961),(1428,75264709041989007291842644),(1429,1139515171880214682),(1430,1121519464665055286),(1431,1867901),(1432,1008928926708973759),(1433,633902378359595186578265948374),(1434,1605732),(1435,1860038329056813126),(1436,126035239624320043111120941),(1437,12148170810),(1438,4685981958111478079561),(1439,7139725131523009220402489489694752),(1440,138553900974165),(1441,138549739823144),(1442,125358687567925),(1443,1867829),(1444,1867956),(1446,626468993623058681417635709084),(1447,594280740504334594718378745956),(1448,16712130686),(1449,3800421132487614603289),(1450,9445872513898734117045),(1451,11843206029682604687380),(1452,114852565058374337016070204),(1453,9445872513899740758189),(1454,75566534542408513138040986),(1455,140754200232062),(1456,77380661402821417538936887),(1457,154485544902678),(1459,1108005919152103602),(1460,9371972910221762240575),(1461,100064081485887),(1462,959370087273767069),(1463,117110539198621),(1464,8080529691580627828893),(1465,75264524615074624495427752),(1466,103366643851412),(1468,9187509993982599512265),(1469,1153060609606656188),(1470,1148557009912176828),(1471,215421214094099937019488870425),(1473,316932297315474094114356830233),(1474,1080989268317118505),(1475,1080990369708310633),(1476,945858734049520399990001221684),(1477,1153060607123480733),(1479,9187491972986214842504),(1480,1860020734655774742),(1481,131953475846229),(1482,138553767657556),(1483,136904298930375),(1484,1153058408905744510),(1485,1396185707835744294),(1486,11437445230550092947478),(1487,314474552489441271388867846169),(1488,11843561853637129216008),(1489,12618253041644019048518),(1490,11843381705806361141310),(1491,2596428236965589632700717736525856),(1492,316941969718209242021455331353),(1494,32154463422797814247196951712164522093834888527878),(1495,193140409339130255956431208457),(1496,96718788507646094385520672),(1497,139103053717532),(1498,623997043623015540376983994440),(1499,8154280603887161753628),(1500,42041906585659817973001683965430824988),(1501,14757800599428658323474),(1502,1139545959749345463),(1503,1139545959749312570),(1504,42207532678108844387468964806379626630),(1506,141304224587997),(1507,1139536614839287852),(1508,8486276949120951590949),(1509,136903694934145),(1510,9298136362446528184406),(1511,9408979025752724644060),(1512,990910679707459718),(1513,74357461274957479365124279),(1514,141303419363557),(1515,1062975420973654229),(1516,9076770979996406825031),(1517,1008916273667153945),(1518,263423250108263637442957806700544354688898795764391956),(1519,9335178538108174434332),(1520,9224480051020600803506),(1521,871577189994226672065231527968),(1522,1026915284315185189),(1523,9445881522746786422941),(1524,8486466154184659640345),(1525,5192923331760982485590207970820296),(1526,96718234970215894344925209),(1527,96718234970215894344900633),(1528,1108004270019068039),(1529,9335047913924751196309),(1530,1148553159004086455),(1531,1139536607323127852),(1532,9445881522747860590797),(1533,9445881522747860492493),(1534,128657491853509),(1535,128658230165717),(1536,76473782318448895560229018),(1537,121510330073116),(1538,9408947465916823945366),(1539,9408979025752724570300),(1540,9335119983065339117739),(1541,102263104741439),(1542,1139548709803696325),(1543,13023977812529401692192),(1544,972894631594459270),(1545,1157565308677783648),(1546,85766269542453),(1547,9335025397028340801693),(1548,11843381705806361141307),(1551,138549740085288),(1553,138553498271829),(1555,1867861),(1557,1153060608666992827),(1560,15237582615368918638651),(1562,539060440919060812374745575189434673004550),(1563,124829486653684493463330878),(1565,9335178527112722604205),(1566,9445872493554614640766),(1569,96718788228411921164140573),(1571,6346382558636177530924),(1576,594280739987717651168811032620),(1578,1540282755513507847),(1581,12618536786563089236035),(1583,115759370166576503887142944),(1584,138551887568968),(1589,7896017197248293642301),(1590,96718788228416319479160864),(1593,9335160505017161965751),(1594,9298010296295671955500),(1595,14094388903002306756670),(1596,8486466114052485292127),(1597,38688024583650032807649300),(1599,38387564200831634429665321),(1601,4868347821976689386396483087458345),(1602,9334903784443023360044),(1603,2031669),(1608,837769594772398143),(1612,102266124640317),(1613,945879890841889149940260126775),(1615,117659824472149),(1616,100067638419510),(1617,1153060608197222573),(1618,109963243069512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e3f581df02c9 0x18962f4846d15f1 0x84282470f8266 0x1b4a00ec01f003a) (w 0x1abc4bf86d90cbe 0x122c3a286ab0d5a 0x20bc01e401f87d6 0xfa431a82ef0c86)) (q (w 0x2be42e384670376 0x2fdc32443e98022 0x18cc36a83890c5e 0x1b4e4a7882e8713) (w 0xd5436b86db0032 0xe2419d873506a2 0x77c32686a704ee 0x48c1f585a9039e))) (q (q (w 0x31c5d783a88033 0x1d343a3863d0db2 0x200c0e98115009a 0x1ef400c87e71396) (w 0x17a438b848b003e 0xfa200cc13307d6 0x61406383a905c6 0x253c4bf863d0db2)) (q (w 0x6437986ff0dea 0x4cc1f585e90246 0x16741248223046a 0x1e3200cc06110fe) (w 0x8d44e5875703be 0x31a026c59d0eb6 0x17c541427791d6 0x1894026801900c6)))) (q (q (q (w 0xfac2f4806110fe 0x1c0cc40198266 0xdf428f85e5009b 0x11b4233836b0a4e) (w 0x66202fc5c715f2 0x6fc4318007067e 0x1fca003c1651346 0x157c425885101b2)) (q (w 0x8d4003c223000e 0x20c043807d00be 0x171c39e801f00ee 0x1a844bf865f0df6) (w 0x1aac35786b3129e 0x2be4236846706d6 0x68c277405f87d6 0x1fc412186cf0e8e))) (q (q (w 0x15042a186330bb2 0xdac0e981df06fa 0xb6c57c846d08ce 0x208a030c5e90916) (w 0x192439381e50366 0xde418584b50996 0x1141278189032e 0x1a64345864f0e92)) (q (w 0x218c4a586970d36 0x11a4236836b0bd2 0x272c45b40638d76 0x37403141659026) (w 0x73c61a864d0cd6 0x1a1c236846706d6 0x4cc16d8123039a 0x18e1bf81650bd2))))) (q (q (q (q (w 0x17c57c8061017a 0x88c03e808710da 0x4cc2f4848b00ee 0x52c127412387d6) (w 0x1fac2ec80dd1346 0x1c32681df0cd6 0x1a844bf85c70376 0x8d409186f3129e)) (q (w 0x1dc043807d0446 0x2be4236846706d6 0x17c34382db07d6 0x1e43685e90266) (w 0x18406380110751 0x1d1c04e863d0db2 0x1fac12186cd0e9a 0xfac57c836b03be))) (q (q (w 0x1862f4813305b6 0x48e4aa84a1184d 0x6e42e3896b1345 0x48a0cbc68d0376) (w 0x21b402f822300c2 0x4cc2f48019000e 0x1b1c20383ca80c3 0x65a091c2e9113e)) (q (w 0x1b3404d81230702 0x1840bd822310a2 0x11b41b584630916 0xb6c1f58af908d2) (w 0x21b42f4813300be 0xf2030c019000e 0x440ef836705de 0x364428403d85c6)))) (q (q (q (w 0x190c111803d0d1a 0x6ec00882e30c6a 0x1b642e380c70752 0x1bd44a7897f0c7a) (w 0x1c03086f30dfe 0x2be4236846706d6 0x4cc02f82db07d6 0xe6400c886d0bd2)) (q (w 0xe1c53282da800f 0x157c425401183c6 0x29cc42884e902ca 0x1abc359867f0df6) (w 0x1fcc01a81dd05b6 0x163403b8223046a 0xfac09980110096 0x34c06340198bd2))) (q (q (w 0x1abc359865f0df6 0x288413b81c6807b 0x17a40038019007a 0x22ca003c13307d6) (w 0x26c453889d023a 0x6653b820b105e 0x220c24183a7000d 0x1fca025c0ff0e42)) (q (w 0x1860ef805f846a 0x59c0518ab70379 0x4cc42787650c5a 0x28e2f4818503e6) (w 0x2274069c4070239 0x46c31688b3114e 0x164405184c30142 0x26c2f484350876)))))) (q (q (q (q (q (w 0x197c39e80c100be 0xb6c35586af12fe 0xfac2f4822300c2 0x22e4436859d0266) (w 0x28e21988450c16 0x4cc2f4806105b5 0xd9c002804c823b 0x171c158873d0a3e)) (q (w 0x25fc32f81850566 0x47435586af0d42 0x13609983eb0bd2 0x16dc30586811045) (w 0xd6a05ec0bd0b72 0x208c407860b0a76 0x4762f485c70a3a 0x47434087b50b75))) (q (q (w 0x31c0c189a2823b 0x4743a6863d0d3e 0xb6c0e6822310a2 0x1fcc12481330bd2) (w 0x7b430589de82cf 0x1b40a1805700a2 0x59c355897f023a 0x17a42d480130002)) (q (w 0x6143a740518492 0x1c5c0dc868c80af 0x1d2c34f86fb1346 0x17a416d80570e9a) (w 0x11202bc133003a 0x6fc0c4864d1776 0x268c0c285c70b92 0x1aac4a786a112fe)))) (q (q (q (w 0x74050809d00ae 0x88c17088510d9a 0x28c026805102f6 0x4cc1f585e90096) (w 0x10d421d843d0866 0x1c844418483000e 0x26c091404581fe 0xe9c06380c1006e)) (q (w 0x197c50485c908c6 0xb6c35586af12fe 0x4cc1f585e903c6 0x13632f842c8097) (w 0x146099814903ba 0x15e21987b50b6d 0x2f403b805100bd 0x1c21980450096))) (q (q (w 0xfac2f4888301fe 0x2142003c4830e42 0x25c5ba40458446 0x17e15280448097) (w 0x1e2418883000e 0x22dc0f2857310ed 0x1d14417833b067e 0x19fc37d81850172)) (q (w 0x1abc359894f12fe 0x17a40ea82db0d56 0xfac3878133010e 0x227451c88b280db) (w 0x5840b484e9114e 0x4c40c58a73014a 0x742c6806d006a 0x1bec357867f0cbe))))) (q (q (q (q (w 0xfac0ea82db0d66 0x20ba036c1330bd2 0x25bc00c40a3830a 0xb9400187f1008e) (w 0x10cc2db85930c5a 0x253c00e859d003e 0x1aac4bf81850d46 0x1acc37d837d0e8a)) (q (w 0x197c06080a10bd2 0xe09983eb0d5e 0xfac2f48625003d 0x6635986fb0266) (w 0x25fc00e82e10c59 0x1bec1be87450d56 0x30405085e90d66 0xfac03b86af0cbe))) (q (q (w 0x34c400401f8266 0x148c11a87fb0fea 0x10cc2dc84f9158a 0x441c38051006e) (w 0x31c060809b003e 0x76c16d86af0cbe 0x167409983eb0bd2 0x2dd403b80450986)) (q (w 0x182c45b882e803f 0x61406385b7005e 0x253c4bf865f0866 0xb6c35586af0032) (w 0x4cc2ce85e903aa 0x8d43f9805107d6 0x2dd403b8045003e 0x6c200fc3eb0bd2)))) (q (q (q (w 0x4424580490a7e 0x1ab43448087074e 0x76c357865f0e7a 0xb5c35986fb06fa) (w 0x1261f5813304be 0x1934002866b10d1 0x19dc428400586ce 0xdf4024800500a2)) (q (w 0xacc0c286a10562 0x1cf4355897f0b8e 0x1bec3a286af0cbe 0xfac12f82d70d66) (w 0x1fc2002c1330bd2 0x1b43148049846a 0x1f406e83a70cd2 0x197c39e82b3010e))) (q (q (w 0x1acc37d87450d5e 0x52c4bf824d07d6 0x2144125894f1346 0xb5c35586a1000a) (w 0x1609985e904be 0xf4028804905f1 0x374335866d0c9a 0x6fc0cf8005013a)) (q (w 0x287c4d1824b049a 0x614350894f10a2 0x1aac4bf85c70566 0x1d14357865f0e7a) (w 0x97c16b86b30df6 0x88c09985e907d6 0x62002c01f10da 0x12609b801f807a))))))) (q (q (q (q (q (q (w 0x17a40028083087a 0x1c02f813307d6 0x1624187211106 0x122003c5690fc5) (w 0x20c09983eb0bd2 0x1e546058049887a 0xa4413f8007051e 0x1e44180050e42)) (q (w 0x193417c80870079 0x19a4335866d0c52 0x6fc0a5819f01ba 0x268c04e824b049a) (w 0x1d1411187c9143e 0x25fc37d82b30b8e 0x1aac359894f0d42 0x4cc1f585e905ae))) (q (q (w 0x9fc436829f04b6 0x1d4c3e787d50e56 0x7c52c403d8522 0xa7c09983eb0bd2) (w 0xf400fc43d0106 0x1413f800710da 0x1645688830e42 0x2cb2003cb5705b5)) (q (w 0x21c3b3406d854a 0x17a40ee80a280fb 0x1b4c32f807c810f 0xfac050c6ab0d5e) (w 0xab44b582b28173 0x29a403e8086817b 0x253c4bf86b50c7a 0xfac2f486f30dfe)))) (q (q (q (w 0x1458e40d38266 0x162de82cb0746 0x1440c3801914d1 0x1c5a06ec3eb0bd2) (w 0x17c241411d8df6 0xb2c2de87208247 0x60443381d68263 0x268c413824d013a)) (q (w 0x2194043828d143e 0x1a844a788bf0fca 0x25fc15986af0cfe 0x17a412d87bd0d56) (w 0x26b456c403d807a 0x21c00b83a8826f 0x19744a7897f0db2 0x640638a690cb6))) (q (q (w 0xfac028813301ba 0x1a544d140198bd2 0x29a40c3817d018e 0x17a41f580510172) (w 0x124c32e40878266 0x37400c80c705c6 0x15a00cc3eb0266 0x16742f48a6900c2)) (q (w 0x184001805680c3 0x1dc02880450032 0x16f40f9859d040a 0x8d409180050bd2) (w 0xe58e813107d6 0x29a406d81df02cd 0x5fc06340458bd2 0x1abc4a7865f1346))))) (q (q (q (q (w 0x10cc39180450d56 0xe8c03b88510032 0x17a416585bd0026 0x8d4091856f000a) (w 0x2c741f581330446 0x66098800310da 0x1f41d380630915 0xdac04e8663010e)) (q (w 0x213428280d30d3a 0x7740ef81651346 0x29a406d818702fa 0x157c428801d0bd2) (w 0x21b40028019040a 0x8d41118b1d0006 0x4c41f581330246 0x554335818e8033))) (q (q (w 0x276c44f40458c56 0xb8c45388b3064a 0xe9c245405185ca 0x14740638051008a) (w 0x2740b1818102fe 0x17142e3807d0e8a 0x287c52089a3146e 0x25fc32f86a30df6)) (q (w 0x1abc359894f0d42 0x7ac05e80190d56 0x21b400f8851003a 0x48c00285e90006) (w 0x4c41f581330446 0x209c02487e48007 0x6613f827b04fa 0x64436801f0079)))) (q (q (q (w 0x1bec39e807d0e8a 0x1ef435786b30cbe 0x142f4800304b6 0x4cc11181230ade) (w 0x8d43f9813107d6 0x27431340038906 0x6637d8114800b 0x14ea001c0030f41)) (q (w 0xc456401d8c16 0x253c4bf81448007 0xf613f8c74803f 0x1161a685a50ce5) (w 0x16ca024c1db14f9 0x15bc496405188aa 0x17742f3892c80af 0xa7c13082d880c3))) (q (q (w 0x277418240638bce 0x230c51f88a880fb 0x2e62b6891a810f 0x6dc0da81a703dd) (w 0x19fc34280be817b 0x21f401a86af0cbe 0xec0c840bf825e 0x36e53c84ba81a7)) (q (w 0x5c206ecb97130d 0x12ea091c24b0296 0x2032098c4a105ea 0x2b6c020414392ba) (w 0xd6446c40418832 0xcc419b80d1060a 0x34656d83910832 0x24220a2c57b0651)))))) (q (q (q (q (q (w 0x163423f8bcd151a 0x52e0a988108293 0x46a0aacb53124d 0x115c3b441658bce) (w 0x5c620a87aa82cf 0x1ee20bec0d70815 0x5fe3dd87a302ca 0x8dc34781651085)) (q (w 0x9bc40a41818836 0x6044e641878fa2 0x9ac5ef41818c1a 0x62612e85bf04b6) (w 0x267a0c5c575119d 0x15dc0b840dd81ba 0x65e0ea890a831f 0x6664618a3f0d0d))) (q (q (w 0x286a0cfc4551489 0x68e13f81f302ce 0x179c3578abb1045 0x49c46181990cbe) (w 0x31fc3ef4199853e 0x21b40cc81a78fc2 0x6c6148827f051e 0x1e9c3e885e7010d)) (q (w 0x21e2ce81670b6a 0x67e28a819f0601 0x1e9c0ef82f30aa9 0x6640d384570b76) (w 0x6c4043886d033e 0xe8c2de860d01ba 0x61e0b38186810f 0x183412d819f1932)))) (q (q (q (w 0x67e11188528333 0x21c46888d314ae 0xe8c0cc894701ba 0x20cc043c60d0b7a) (w 0x63c0018b1d184e 0x9fc4f4418f8aee 0x13cc0f980728363 0x8dc3d540738a32)) (q (w 0x210c63f87ee8367 0x208c63f88208373 0x8ac52b885c8377 0x15d43db891b1232) (w 0x10644cf81710312 0x2c74001860d031e 0x5c4068804082e3 0xc0c784190746))) (q (q (w 0x5fc2bb818081a3 0x29344a3857f0006 0x63c20c899f01a2 0x34658e80030c1a) (w 0x59c0d8804b1065 0x31fc48d404b8c1a 0x267c2b981719232 0x5fe001860d0832)) (q (w 0x179c0ef86b90aa9 0x115c2dd84f912aa 0x96c130825f0fa2 0x12c436829f02fe) (w 0x2d40208b870746 0x63c20c899f01a2 0x15dc58e80030c1a 0x214452b85548097))))) (q (q (q (q (w 0x217a0bfc5b50f4e 0x754540886118fe 0x69c64181bb024e 0x5fc13f829110da) (w 0x27ec3fb417f8c1a 0x26dc0bf825b030e 0x14ec527857f0482 0x2d4020804b149a)) (q (w 0x63c20c899f01a2 0xc58e860d0596 0x15b43ee40038fe6 0x2e4496404b8fca) (w 0x34614889fa8173 0x1a4198855700f9 0x1a03ec4190722 0x267a003c1270106))) (q (q (w 0x183403e417f8832 0xe1af800280fb 0xa0c0c5e70d79 0x46c42c40038aee) (w 0x98c63f411b8ff6 0x6c600188bc831f 0x6ee09380830181 0x32120e3c5690361)) (q (w 0x2e5c56d41cf84fe 0x75e18c84d883a7 0x167a0f1c4990a19 0x161460241eb8b02) (w 0x90e2bc8a3283db 0x22b2127c5fd17f1 0x8ec5b9427788a2 0xac62c28bf4855b)))) (q (q (q (w 0x301a16cc59d1801 0xfc1ca42e18b2e 0xb8e1308b7e807f 0x682172c5f7151d) (w 0x2e2c3be41a1853e 0xbd62f7834085df 0x2e0a140c2850501 0x9a433342f984d6)) (q (w 0xc16157884c8603 0x61a185c2850a55 0xad405541879946 0xad62fb8ad68157) (w 0x42036c06d122d 0xfec5e940118bee 0xcc61f08afa8653 0xa2a19bc7171349))) (q (q (w 0xfcc15a428b8b2e 0x4609a8010856b 0xcc209ac5890651 0xa0c3e243298bd2) (w 0x48c4d14331850a 0xcee09387d08247 0x172a19fcb630375 0xd061b484630f7e)) (q (w 0x49c454886f05b9 0xd56535875486a3 0x48c23e86790e35 0x92c2e381bf09da) (w 0x253c350897f1346 0x6fe14789ca8247 0xd6618484cf0e0d 0x1df21adc28f1439)))))))) (q (q (q (q (q (q (q (w 0x13f442e41b18362 0x152a1b5ca5703be 0x194c24e8193063e 0x1abc35887010cfe) (w 0xc7e27f81570d5a 0x13fc20489590939 0x22f21bec4db02ae 0x106c00941b38366)) (q (w 0xe1e30b899e86ff 0x15f44c780c91311 0xe262b888328193 0x15d441943958366) (w 0x161a1d3c1b30733 0xe9c35440338066 0x25e42ab87ac874f 0x253c4bf8c9a87d3))) (q (q (w 0x15ec1fdca270d56 0xbfc1d94409854a 0x15742d285a70817 0x10b60b28850882b) (w 0xedc17e8a7511ad 0x52c13a81fd00ee 0x25e40a485590822 0x1a6c496893f0c9e)) (q (w 0x5a451b81650d2e 0x201c1158865054a 0xb2c009837f072a 0x6c41d388330b7a) (w 0x2de20a5c1b30f56 0x11443068a4d0ab2 0x241415288fc872b 0xfa2208c86111a6)))) (q (q (q (w 0x10b420843e98c1a 0xc5406483e90fe6 0x52c228822b072a 0xb2c009837f0956) (w 0x1eac0d883a70b7a 0x240c20488588297 0x2f44484441183be 0xc4c0e444358f2e)) (q (w 0x249c2bd8435077a 0x1c4221ac5bd0ae2 0x26c25f8313073a 0x253c104820b02c2) (w 0xa94518848d0d56 0x249c432857b133e 0x114c13a85710f2e 0x16f41658013086a))) (q (q (w 0x16f41bf89b903be 0x24b213ac2cb1066 0x9d641982750ae2 0x14544a18c0d094d) (w 0xcc0c981531042 0x82410580a70152 0x1abc481894f0cfe 0x28c406484e50d56)) (q (w 0xc5446882a503be 0x2394459885f1246 0x6243068395133e 0x16f4009837f04ea) (w 0xfa2019c2cb1066 0x15c449380a788a2 0xdfc0198617133e 0xb2c41985bd0026))))) (q (q (q (q (w 0x267c3068b428067 0x52c11580331002 0x1eac1bf88330026 0x6c416585bd0366) (w 0x22f43d5823f074e 0x2a615381728067 0x2e52064c59d1875 0x1e7c549414b8006)) (q (w 0x29419441738fae 0xc3be41b1854a 0xfcc1f288fe8367 0xca62348a9c84eb) (w 0x2bc1a284251265 0x2be1fe839d1182 0x22aa1bfc40f070d 0xe1e453884f0362))) (q (q (w 0xe9e42189990fc1 0xfa654e89d114dd 0x10d615280a51561 0x10ee41d882b107a) (w 0x2e7a22bcae90f85 0x1ff43fd87eb08d2 0x122437c832688fb 0x2a7c21b86368927)) (q (w 0x206c07887d8886f 0x3c43e944b583e6 0x6c2078c1f3102e 0x1f4c3ed84c38076) (w 0x96c5b644cb8f92 0x2ea40c1820e89b3 0x29a20c1c1b1159a 0x11e0ef804714ba)))) (q (q (q (w 0xfa2274cacd14ed 0x27221f4c1330bba 0x13406244ed83aa 0xd861b083ba809b) (w 0x287a277cb2f0015 0x6a64bf894f0352 0x1a8c089899d0649 0x13f61f9803b0cbe)) (q (w 0x49c04089bb05ad 0x1cf42608c548a0b 0xa9c04f83c28a1b 0x1d2c099811c8a3f) (w 0x4762ee85c511c2 0xfa2293c2ed1585 0x1aac16b452b87e6 0x150600188388a7f))) (q (q (w 0x177452b840911e9 0x5cc40c454383be 0x150c138827302e7 0xc41c885711ee) (w 0x161e54484ee8b03 0x15522cfc4631181 0x49c29f442d885a 0xe741d3853f81ea)) (q (w 0x5a4152820d120a 0x10b4469892310c2 0x10b63f9840f0bba 0x2a22dfc27d138d) (w 0x194c0c8854b070a 0x1abc358814d0cfe 0x1f2409388a91392 0x1d8c01d84e50b7e)))))) (q (q (q (q (q (w 0x77c152885310aa 0x139428e80da8153 0x227c4b2867f0076 0x140405482d50d5e) (w 0x2a60ef84ab0bba 0xeb41d884150ac5 0x36e0f98a93094a 0x77c05484091019)) (q (w 0x103c2bd80db0bba 0xe74578820e8153 0x12ec25e831302c2 0x171c231851d0972) (w 0x1aac4a7897f0b92 0x208c15281d505aa 0x36c2ee80a910c2 0xfea054c40f0af6))) (q (q (w 0x200c3f581db054a 0x15ec06d80a90fce 0x2a620785dd085a 0xb7435786a31169) (w 0x13541f28309024e 0x217c42c87c90076 0x29ac513414d90a6 0x2a42107c2a503aa)) (q (w 0x1f7c052803b024e 0x83c55b88d117d2 0x5362ee81d5029a 0x203440b8b531035) (w 0x2a5a0a6c14d1042 0x1fec3e182a5024e 0x25744cc814d0fd6 0xdfc05d89790ab2)))) (q (q (q (w 0x90420785dd0152 0xe9a054c0b50596 0x2d4c25a839d0176 0x1f12107c40f02ca) (w 0x103c2bd80db138e 0x155410787f281b7 0x96c42880f101b6 0x2a413882730482)) (q (w 0xcc05a82cb0c42 0x4c2054c58709de 0x194c06dc19102c2 0x210435786b10cfe) (w 0xec63f84e505aa 0x20d43f4884312d2 0xcc2bf89790446 0x161c20785dd09de))) (q (q (w 0x2a44368263053e 0xc142cf8c8281e3 0x2184469816916a6 0x26640a64131862a) (w 0x2ec4bc855912ba 0x63c098414d881e 0x2622098c2630bba 0x29dc04d8411156e)) (q (w 0x289c355894f143e 0x4c442f892303be 0x103c2ee8315029a 0x36a098c263053e) (w 0x77c2bd803b09ca 0x36c204885281b7 0x1abc358867f0ca6 0x5362ee81df05aa))))) (q (q (q (q (w 0x1a1c4118ae90fc1 0x218400f86ab096e 0x4c42bd837f029a 0x98c14f840f0bba) (w 0x1f9c34384568263 0xbcc3a681db0d6a 0x29620a6c29f034a 0x26644a787c30d56)) (q (w 0x25e43fd855914ee 0x1f9a0c7c40f0176 0x1a1c0ed87c315d2 0x15ec00f86ab144e) (w 0x63c401814d1002 0x103c2ee81310fd6 0x3c41208263053e 0x2d416580a910da))) (q (q (w 0x2a62c384ef0066 0x2a2078c57d1311 0x13443fa40a986be 0x13944684131899e) (w 0x1252098c1311002 0x15c4054414d891a 0x63e2078ad48153 0x20ea107cb370cb5)) (q (w 0x15c431043ad8446 0xde41c18b028763 0x135421b84930e16 0xbfa1bcc4690612) (w 0x129427885630b4e 0x15ec25c84a10756 0xec099837910be 0x1d8c42c885b03e6)))) (q (q (q (w 0x1fac4158853109e 0x177415282a9054e 0xf541fe811d0626 0x216c5a9890e8757) (w 0x1ef21fdc8cd11fe 0x1056481841194d6 0x105413882730969 0xeac20ac8591076)) (q (w 0x10b61fe83b107f6 0x132c53b8b6d1055 0x1d3412d82730d3e 0x10b423486c1153a) (w 0xec41d583fd07f6 0xf5405a83ab0bb6 0xff418983b102ee 0x15c41d243ab8ae2))) (q (q (w 0x2a7423483ac8763 0x98c14f85710762 0x216451b89028763 0x2a743558469129e) (w 0x98c14f83fb0f7a 0xec423e8177085b 0xc4c1d5886d04c6 0x161c277803307fa)) (q (w 0xec1bc43ab8152 0x88c41888351082 0x4741d684690a1a 0xaa41d281330bba) (w 0xf844654437854e 0x33c420445784ea 0x88c23486c1106a 0xe9422b8437075a))))))) (q (q (q (q (q (q (w 0x9d422b88cc819f 0x33e2b880ce84eb 0x14c424f8b6705fd 0x267c25c861d0a9a) (w 0x8a1d2c1f50afe 0xc4c1d280cf0446 0x2ffa011c5bd0596 0x33e2b185a50b4e)) (q (w 0x15fc0fa8023073a 0xec09983788047 0x1d8c42c885b10be 0xa9c3f58853109e) (w 0x4742ee82a50552 0x10541fd411d84ea 0x9d405a811d0bb6 0x29dc0a1836c86f3))) (q (q (w 0x2a743a682710d3e 0xfec1bc84690d82 0x9d405a811d0bb6 0x2f5430e411d8ae2) (w 0x50e2bd899f0972 0x16f41658313023a 0x7cc067411d8046 0x4741ce857d0482)) (q (w 0x8e05a82cb0046 0xe745f88bc11181 0xec1f440cf8afe 0xa7c3f48835107a) (w 0x4761ce857104c6 0xde641a83f31079 0x2fc4111811d0ae2 0x4762bf83b1073a)))) (q (q (q (w 0xc4c23e81430859 0x50e13185bd0596 0x207400f86ab0ea9 0xe9614f885b0ffa) (w 0x1fac429803b0a55 0xe943de86ab003e 0xc544cf861d12ba 0xe742be8af717e2)) (q (w 0xa7c131811d0286 0xb2c1d5802310da 0x13bc01980b50b7a 0x8e05485870bba) (w 0x4762b882351079 0x20ac41d82a50dcd 0x9d408e8571046a 0x15c441e411d8452))) (q (q (w 0xeae1748af68287 0x8c05a8229023a 0x8e01985870152 0x1ac433f865301b5) (w 0x8c00540a98d5e 0x15ec1bf81c88047 0x170c5d1821a823b 0x1c141cb84b102c2)) (q (w 0x72614d83090cae 0xe2e31d86d10715 0xe2c0ee812f1051 0x1afc192832705e2) (w 0x137c0e4865b0cf6 0xa6c18483e50076 0x22f2097c2a70552 0x55c27640238046))))) (q (q (q (q (w 0x59c09387c68393 0x137c01d860d0392 0x7763f4883f107a 0x86a192c60d1341) (w 0x94c05986cb1302 0x116c14282d90b72 0x72216cc1f50b3a 0x1fa441f84df0076)) (q (w 0x1f740ea82f88717 0xe5e2ba8aab0ffe 0xe5c0ee81330715 0xa6c05a89e905b2) (w 0x7762bf81af00be 0xb641cbc2f90fa5 0x20d446481d506ba 0x2d42bf81dd0fea))) (q (q (w 0x6bc02f80030536 0x21742ba882a83bb 0x17c15281dd075b 0x22a45d0821a83bb) (w 0x1f1c42189690166 0x137c14089cb04aa 0x73c2bf81f50076 0x20ac3f4883f1016)) (q (w 0x21121d8c59d016a 0xfa6141860d08a2 0xb6220ac81b11fe 0x207a140c57f0502) (w 0xb662ba890d07d2 0x11a414182b50c91 0x15d43ff8901103e 0xec44f4859d05b2)))) (q (q (q (w 0x234c0ef82f8856b 0xa0414189cb0fa6 0x233c429881702b6 0xad43fa88351192) (w 0x2d402f800303ba 0x1674152829f0536 0x20e414087c683bb 0xad6134826f1056)) (q (w 0xad4419830b1829 0xa6c02f80b50006 0xdfc42042b5854a 0x210c2bf81f5025e) (w 0x1d7c41d8839107a 0x20ac3f4883f106e 0x1f7a16cc003054a 0x1f6c3f0812f06fe))) (q (q (w 0x1a4404087dd0faa 0xec5a283e50a1a 0x2043e481f50afe 0xec5a283e50d22) (w 0x2aac4f48b8b0fe6 0xb6416885c1054a 0x17a42f385d700be 0x1922097c2b503ba)) (q (w 0x1a440ad835d0506 0x10543e883e50102 0x1fcc185803b13d2 0xa7c14d82d9025e) (w 0x179c2f4859d054a 0xad40ee805f05a2 0x23342bf89a0825f 0xc09788c910a6)))))) (q (q (q (q (q (w 0xad40ee85d70bd2 0x71c41c412f854a 0x2ef441541dd81fe 0xb4622d8b1e856b) (w 0x197c48680810225 0x2724357815b0e12 0xb6601d861305ba 0xb62185c60d17d5)) (q (w 0x1faa16cc1d703be 0xec61ce857d177a 0x182c1f4c5751235 0xc2c1d882d9085b) (w 0x299c2ce83fd073a 0xe745f882d08763 0xe741d882b485a3 0x15f40ee83fd05a2))) (q (q (w 0x3ac27e86f6856b 0x2e141c089cf060e 0xde442187c7015e 0x16f441587e9107a) (w 0xad460a839d07fa 0xc2c533860b05a2 0xa940ee83fd073a 0x4bc02f857d0b3a)) (q (w 0x20449f81fc81d7 0x59c0c987d70cfa 0x23c40ad84df0076 0xc41c88f30ff2) (w 0x17a416682cf14ce 0x4bc02f80eb0bae 0xb440ef839681d7 0x299c2eb860b11a6)))) (q (q (q (w 0x56c00188c907fa 0x3ac3fa8835119e 0x3ae097857d00be 0xc07fc0ff1071) (w 0x20aa0c9c235025f 0x314440e41dd8452 0xb362ba885c856b 0x3ac11a81dd0452)) (q (w 0x266c18540eb854a 0x57c17c41dd881e 0x204180415f83b6 0x3c0a7851e859f) (w 0x20417c85230336 0x22ac3ed890f04d6 0x77c2f3861311fe 0xefc04089ce8337))) (q (q (w 0x9d401d87370336 0x3020cdc1df0bce 0x53c357809f0cbe 0xbe4454800f017e) (w 0x232c3e9826b0102 0x4c40cd88c7113a 0xa9c14d85e703be 0x16f4404861304ea)) (q (w 0x20410780c6817f 0x244401d84690612 0x234c48289230fc2 0x16f44c38809017e) (w 0x9d40fa857f0626 0x2f5c3d640bf8c26 0x2fc305876d0a16 0x2d42bf8281064a))))) (q (q (q (q (w 0x17c09788330b3a 0x17c120829b01d6 0xa7c43680b50596 0x2ef205fc0330046) (w 0x2bda075c39d0afa 0x3ac120419b862a 0xb2c05f805f025e 0x8c14f886d016a)) (q (w 0x8a4428405f8066 0x68a02fc2a500be 0x23da05fc0b50c1a 0x4cc2f4846910e2) (w 0x2fc20f88f10ee2 0x23245a983e511ea 0xc3fc88ef10ae 0x2fe09780b50446))) (q (q (w 0x5940998c7910e1 0x9d42de880907f6 0x1dc5498420841f 0x21c44e78a6108d2) (w 0xc06099803b03be 0x75c18086e70ff5 0x200c26189048603 0x164c1b043258602)) (q (w 0x184c22d80930206 0xec052804d023e 0xc943fe879d11fe 0x88c42882750bae) (w 0x167413f80bf1432 0x9dc2f383008207 0x16dc22580730d02 0x40c5c58b7b0b6a)))) (q (q (q (w 0x2864111885104ea 0x1ce2ce827f017e 0x23340ef85e71751 0x1cc3fa88cb11a6) (w 0x2fc50c822310a2 0x132039c59d04fe 0x227c01d80a503aa 0x1fcc36389550bd2)) (q (w 0x16d42db861304ee 0x1cc29e860b05de 0x286413a822310a2 0x2fc1d1859d04fe) (w 0x167430681dc80e7 0x96c1c581ce8207 0xb642ba87fe83bb 0x96c142861303ba))) (q (q (w 0x20ec59f883c83bb 0xc040fd82d88603 0x1acc32f86fb018e 0x184c16d8a610d5e) (w 0x7ee01d81df03ae 0xc96234813310e1 0x24321b0c83b107a 0x1abc0ad8acb1362)) (q (w 0xec0ef82db14c2 0xe2e2ba890c86f3 0x13e41b083790266 0x75c0fd845b0b72) (w 0x1ffc2ba87e883f7 0x16740ee81fb06f3 0x7ee1f4884283bb 0x11121cbc5d703ba))))))))) (q (q (q (q (q (q (q (q (w 0x29a417c8a61006a 0x77c0ad84690266 0x232c46988cd170a 0x231c44e8773119e) (w 0x175c1cb87f5106a 0x40c13a83a30b52 0x14121cbc0bf00e6 0x210c3f083b184d6)) (q (w 0x24420eec1dd156a 0xec21dfc5e90bce 0x20d446787d302b6 0xefc0ee87f50843) (w 0x40c13a83971716 0xcc20eec0bf00e6 0x141433f87dd0f4a 0xa0c16b835d0d5e))) (q (q (w 0x2eca198c03b04b6 0x16dc4e5835d0762 0xe8c177859d0662 0x184c41987f30c16) (w 0x77430583a305de 0xcc605f80730206 0x22b21aec0810d21 0x40c19883978bd2)) (q (w 0x17a41d84331817e 0x233c46687d302b6 0xbbc19887f5106a 0x1cc08181dd0c16) (w 0x23da039c0bf0746 0x288c39640bf8006 0xc464410383aa 0x23bc19288f083bb)))) (q (q (q (w 0xc9605f80030ff2 0xdba198c00311e1 0x123c36e835700de 0x31c23180770922) (w 0x1abc4bf865f0b92 0x103c30682db0d56 0x77c19d806f88a2 0x984537433b8076)) (q (w 0x21843f080a5024e 0xcee01d833b120a 0xcec1abc3e50d8d 0x15744cc433b8446) (w 0x287a068c40f01a2 0x1a1c05286ab129e 0x10de3fd87c30fd6 0x123c36e838f0605))) (q (q (w 0x1724063846300ee 0x1aac357897f0cbe 0xe3e228840f0c1a 0xe3e1c78a590fa1) (w 0x1f643e48b530fbd 0x253c51b885888af 0xe3c35583e517d2 0xdfc22b81270d0e)) (q (w 0x88c21b803b0676 0x287a19dc1b301a2 0xf9405281271532 0x241443087e10076) (w 0x40c40d438f9006 0x40c406447d9202 0x754410448d90ba 0x11f42468b531502))))) (q (q (q (q (w 0xec22b812704c2 0xe3c1bf89e10fe6 0x1144068833b0bce 0xcee0d9860d0446) (w 0x1e7448281a10fc1 0x3bc24541a183be 0xe1432388ff0fb2 0xe3c19e8125014a)) (q (w 0x88c0c88015070e 0x19fc37d8185018e 0x1abc359897f0cbe 0x298416d804d0d56) (w 0xec1df86130342 0x16dc2c983b4802b 0x116c102855f0ac2 0x54077c0930522))) (q (q (w 0xcec13a81b3170a 0x18540998136802b 0x1fec40187fd08d2 0xcec13a83bf002a) (w 0x22b40d886c6802b 0x49601d822310a2 0x27843f3825f05ad 0x2be43a684330d6a)) (q (w 0x4cc2f484690c2a 0x182c09287fb0ffa 0x5619d8275002a 0x34442982e30fa5) (w 0x2aa430a41258446 0x179c0ef8125119a 0x4944f089a8826f 0x67a092c60b08a2)))) (q (q (q (w 0x49446685e91142 0x1fd4465813711a6 0x20ea00ac1b3002a 0x2b22092c9010aea) (w 0x1f720c2c38108d2 0x545a4419f8aea 0x6865808614802b 0x21b20c5c18b1069)) (q (w 0x8c0198073002a 0x21c3be401580be 0x2d4c49140739432 0xfec1b6820f120a) (w 0xc4c2de82230c8a 0x6c60f28073077e 0x88c0ef8ba910a5 0x6c446588d3119a))) (q (q (w 0x9fc0f28073077e 0x2f2442040738b3a 0x194c07685450a46 0xb5435786b10cfe) (w 0x1412076c4e503be 0x1e6c0f181b182a6 0x12642d480ed1086 0x54c348420589f2)) (q (w 0x49c1bfc0810677 0x24143cd81e307ca 0xec10285e71086 0x6c2102c4990b52) (w 0x234c3e988170bce 0x267c3d68205106a 0x11444a181871946 0x16743068167081e)))))) (q (q (q (q (q (w 0x53c291830e830f 0x29845d3801700f6 0xe040238065139e 0x229c3bf88ff0266) (w 0x5e0ef84e50076 0x32203dc36d10b5 0x20415a82059766 0x19fc32980c701b6)) (q (w 0x54c35786b10cbe 0xec13a8a6105b6 0xdec1df81df09ca 0x61c1df827506c2) (w 0x14141c18444861f 0x4cc1348c6d1592 0xa0c1d88bb886db 0x16a41b688230192))) (q (q (w 0x22dc1d1859d0932 0x3221b6c8e70f1a 0xdb40a988231642 0x2414488813308d2) (w 0x9d41df830f1086 0x25cc41e40c9830e 0x25cc3ed430f9076 0x31c18780810fb2)) (q (w 0x1abc359865f0df6 0x2072187c61305ae 0x17a441e87db06fe 0x96c2198613061e) (w 0x7943d682ef1946 0x167401d80c90c16 0x3260c382750746 0x12e4187c97f18ed)))) (q (q (q (w 0x19bc53488d10d56 0xdb62f4813303be 0x96c3e981b1102d 0x182c0f282ef1946) (w 0x214c2bf836d11a6 0x23342f486e708d2 0x9d406488351196 0x1cc09783a3030e)) (q (w 0xc3c37940738626 0x200c4048ad90972 0x11a43fa83130b7a 0x1fca064c7fb0ffa) (w 0x31fc47a407380e6 0x2fc4c38199030f 0x1ba0ccc3130b7a 0x77c093806317d2))) (q (q (w 0xec1c784570bce 0x23440b288d280c7 0x344322806310a6 0xc4c2de81990446) (w 0x103c0534063810e 0x18e4a3806280df 0xefc13a832503b9 0x1914107807a814f)) (q (w 0xefc18985bd0446 0x88c430419980c6 0xefc48289111142 0x66409b88ca8363) (w 0x29e03180a70362 0x1f641bb80e90915 0x2942a7824d11fe 0x171c19e80c70a3a))))) (q (q (q (q (w 0x1a844bf865f0df6 0x29bc35586af0d66 0xb8a09bc61305ae 0x1f6c40e885b03aa) (w 0x364429419991fe 0xbc4a78c37118e 0x4dc355803b006a 0xa440cc85e90f7a)) (q (w 0x794111825b051e 0x9d4053860b0a16 0x4240c3402f80c6 0xb2c41c80bf130e) (w 0x18e2de80030626 0x15742cc859b0815 0x29c3d38942814f 0x366306840f08a2))) (q (q (w 0x179c63f80ed11a1 0x96c27c851501b2 0x267c0538a191286 0x1834031840f08a2) (w 0x18e0178073128e 0x194c36080db121d 0x1abc358897f0cfe 0x1ebc00b8c7f0d56)) (q (w 0x68200bc36104ba 0x210c482891104ba 0x233460c87ae81b3 0x36400b88351196) (w 0x2a5200bc275077e 0x20431380ad02c6 0x44c042842300ea 0x197c12685c90566)))) (q (q (q (w 0x1aac35786a112fe 0x23fc09987bd14de 0xec453877f1076 0x2b60d088ac80eb) (w 0x1d60f2825b00ea 0xebc17f859b0f59 0x15ec3b889e31452 0x30c446540ed8c16)) (q (w 0x17a43de80750d56 0x5c0f2825b115a 0x5e017806304ea 0x1fe411180d1086d) (w 0x15ec064402f8006 0x16f43fe88090266 0x179c3fd87f507ca 0x145443740639006))) (q (q (w 0x1fb4400894305e6 0x1144017899f014e 0x179c031860d081e 0xc3fc80731006) (w 0x6843fe402f802e 0xbc0f2825b00de 0x5c3fd80030ff2 0xcc00a807310da)) (q (w 0x20ca00ac05f0046 0x71c46440178312 0x51c27d8008805f 0x287c125824d02ba) (w 0x253c350867f0ca6 0x1aac35786b1063e 0x2ac0ef803b1462 0xecc10189968013))))))) (q (q (q (q (q (q (w 0xe744c78b1908a2 0x1ce1ce894080c7 0x1d600a8a510045 0x11b423389d306cd) (w 0x2e9c178849b0ca6 0x1943588a6110e2 0x29a409983f30702 0x23cc3bd88a311e2)) (q (w 0x19601d81c703be 0xefc5c2802f017e 0xe745f887b08157 0xada064c3fd0afa) (w 0x4262be80ab073a 0x2e1401780650cb1 0x9ac16c4065877e 0x167a089c83d0fb6))) (q (q (w 0xfcc0238ad9060e 0xb6c35986fb0226 0x210a089c61303be 0xb442108113085a) (w 0x42403283fd14ce 0x2cb2084c3bf0afa 0x22ac3ed82610012 0x19fc0c88021121a)) (q (w 0xec30982db0d5e 0xc1c57b400983be 0x2d400480470446 0x13f2004c3fd182e) (w 0x29bc357809b17b2 0x1f841f982610ef2 0x15f401d80091222 0x305c309839d077e)))) (q (q (q (w 0x6a4429400987fa 0x1f4c3bc86ab0446 0x305c5f88009119a 0x15f405583fd073a) (w 0x20f2004c3bf170a 0x1dc4e780218716 0x62c1fe81131416 0x21b400481fb00ca)) (q (w 0x8c03a83bf0212 0x26019801500be 0xff43b882230335 0x5401980b50366) (w 0x220c032c0230012 0x90418a80ae8157 0x19405583fd0ee2 0x16f4165800900ea))) (q (q (w 0x540118033016a 0x19600187f88013 0x18e201860d00c6 0x18c00180730ff1) (w 0x18e05a860d0806 0xc1c21985270645 0x1a8c37d896314b6 0x2b2435786b308c6)) (q (w 0x200c0eb838114b2 0x1ff41f981330afa 0x305c3e182610fea 0x88c57e407387fa) (w 0x21b40398771062a 0xc3fc83fd0192 0x1ff42f4857d016a 0x8c02f801500c6))))) (q (q (q (q (w 0x241bc80090066 0x23dc0b288568013 0x21c111806391ea 0x16f430680bb01ba) (w 0x148c4c388f480e7 0x11c0998ba7060e 0x23c40ef84e50702 0xefc01781c711ee)) (q (w 0x24039805f0b7a 0x251c0198023002a 0xbe09780090046 0x114410180a70b6d) (w 0x1ce1fe860d131e 0x194c42980db10c1 0x1abc358801f0cfe 0xe943fb87bd0d56))) (q (q (w 0x88c57b8315136e 0x1cc1df80c910da 0xcc02f80b5182e 0x8c01783fd0eda) (w 0x1ce00a857d0012 0x11c41e80a90f5d 0x25fc3e08710808f 0x2ec453786ab0136)) (q (w 0x210c09983f304ba 0x2fc401d80471222 0x227c2be876d077e 0x33c4368307062a) (w 0x1cc528824101d6 0xb2c01783fd073a 0x8c01980b50b7a 0x26004801500be)))) (q (q (q (w 0x1fac52c81a90d55 0x32411187c310da 0x1d6402f8033182e 0x1db452883bf073a) (w 0x2400187f907fa 0xbe00a857d0046 0xf342e382190201 0x2b24355846312fe)) (q (w 0x21b43f683151762 0x1fa412080eb019e 0x4cc1f98381005e 0x1db43fe83bf1006) (w 0x1fe41fe839d14a2 0x15f400487f50006 0x2d42de82cb002a 0x2602f80230066))) (q (q (w 0x2200ac4f304ad 0x2044d3402f846a 0xbc0974047824e 0x10540af87d880e7) (w 0x1d612489011076 0x2ec2043c0a5008d 0x1d245c485c90ca2 0x2a64a786990d56)) (q (w 0x18340548a770249 0x15642ab830a8153 0x8c306840f0b2a 0x25340ac40ab80e6) (w 0x294373890f0416 0x2332057c2750d8e 0x32613a88cb0dce 0x2bc48286e71221)))))) (q (q (q (q (q (w 0x2d3c114807b0192 0x18fc19e40af84ea 0x11a456c86f312fe 0xefc09280210266) (w 0x32442940db82ea 0x244437388608193 0x32406d890501bb 0x2be13a80af02ea)) (q (w 0x9bc12d89cb1015 0x1f6a06dc7c70876 0x49405286e7008e 0x21c3ed40eb875a) (w 0x21e2f488ff10b6 0x8a417780eb01b5 0xe8c2ce80af0c16 0x26b418040af84ea))) (q (q (w 0x20d441e8133105a 0x19dc1b2410184ea 0x3941c581330f7a 0x364080825d01d6) (w 0x42613a817b077e 0x20ec41e88a11055 0x287c0b680048227 0x2142118a950246)) (q (w 0x93419e82b30b92 0x25fc61b865f10f6 0x1aac357894f0d42 0x39445681330f7a) (w 0x324089825d01d6 0x4241cb853d04ea 0x2ac057886d0452 0x5ec02f80230066)))) (q (q (q (w 0x1601780730012 0x265405a81670129 0x103c30685950ab2 0x21841ac885e8157) (w 0x2be182885310b2 0x2945cd8309159d 0x2414430892307ca 0x58405785e711a6)) (q (w 0xdbc0358071032a 0x3ec248849708c6 0x144c055886d052a 0x156450c8943132a) (w 0x26dc1148595014e 0x103c0378451023a 0x8c01982cb0c1a 0xbc189807300be))) (q (q (w 0x1ae00480050b7a 0x2342037cae5121d 0x4cc234853915b2 0x1acc4bf86fb00de) (w 0xc02037c1810d56 0x20ac099863f0de6 0x9d441d8843107a 0x812038c3bf0192)) (q (w 0x1b9c052881d008e 0xefc13a807b00de 0xc4c2de86450d8e 0x9d403886c701ba) (w 0x18fc42d40718452 0x1acc37d86c712e6 0x184c13a82d70d56 0x96c21980db010e))))) (q (q (q (q (w 0x182c0f287ad05de 0xe8c2ce822900e2 0x1d0c33a407184ea 0x1ee47f89030f7a) (w 0x1ec03789b70569 0xefc13a83130dde 0x51454a406f84ba 0x23fc42c807b0266)) (q (w 0x6045e3407b84ba 0x216c53b894f0d56 0x1bc064807b030a 0xefc06c810104ba) (w 0x1be03882750626 0x99c5128037064d 0x17240428529095e 0x197c3518a1f0b8e))) (q (q (w 0x5bc4a7897f095a 0x2a5435586af02da 0x216448181330f7a 0x237c453877f11fe) (w 0x79412d80ac80f7 0x23fc2f4807a810b 0x96c21d80851196 0x1bc0f280ed0452)) (q (w 0x1ac13a807110da 0x8c0198313000a 0xbc039800900be 0x1411483aa800b) (w 0xcc05a800900e6 0x55c5304005917a 0x179c0af400983aa 0xbe14f81a08047)))) (q (q (q (w 0x17e2bf800310ad 0x150413e80030fad 0x1be11a87f880d7 0x8d402040718b02) (w 0xc47d807100e7 0xb2c07282990446 0x6bc0028033016a 0xc40c406b80d6)) (q (w 0x1ae03589f104f6 0x1ae035827f0a81 0x88c42b854300dd 0x96c00188fb11ee) (w 0x2d4002854100e6 0xbcc47a40718066 0x20644cf88f703b6 0x1c4147860d0006))) (q (q (w 0x1ac436854100e6 0x106412d8033016a 0xda4480406b800a 0x172453b891908c6) (w 0x88c5b4885d034a 0x1420c85bd0ada 0x1c64bf894f0066 0xb41bb82ed171d)) (q (w 0x55c0e4854b093a 0x247c40384ff09b6 0x1ab438086ab00e2 0x76c16e86b10ca6) (w 0x2d4002807300c2 0x69448c402d8066 0x219431f890880f7 0x2e411a802c810b)))))))) (q (q (q (q (q (w 0xcc05a800500e6 0xf42b6881e805b 0x96c0198127005a 0xb613e804b04f6) (w 0x13fc26d81570939 0x1c04038891f100e 0x76c16a86ab0d5a 0x2d4002807300c2)) (q (w 0xbb411a80b90066 0x6bc14b8093150e 0x2d400280730596 0x21b414f825b0066) (w 0x28e4480403d805a 0x21744d182e302c2 0x1ffc48c81df0446 0x253c4bf86750ada))) (q (q (w 0x1401986870d56 0x207c14687dc8097 0x2462025c04b0ada 0x8d402540718ada) (w 0xb8c2318bb48097 0x201c43281df0b92 0x25fc33a82350446 0xa343f286870d56)) (q (w 0xe8c18c804b104e 0x2d4002807300c2 0xb4436829f0066 0x1403980b9007a) (w 0x144dc8033016a 0xf65918846805b 0xf4025c9b90009 0xbca016c06b005a)))) (q (q (q (w 0x240a01ecc7f10de 0x1f7c171837d0a4e 0x2464400885f164a 0xb2c2f3803d1042) (w 0x208c09389ae810f 0x248c40188610fc2 0x1cc4368c91010e 0x88c068827f051e)) (q (w 0x96c01980b5046a 0x29ec22883950832 0x1ac002802d0c1a 0x1244c28350810f) (w 0xa0c14281cf0f8e 0xcc3f481b910da 0x29e2f3853d04b6 0x21b438e8049039d))) (q (q (w 0x20ac15280a90c7e 0x29c52882291076 0x14f42f38523098a 0x20fc22884190066) (w 0x29ec0438841072a 0x1ac002802d0c1a 0x44407d89948093 0x1a44da803f0ab2)) (q (w 0x210c1c8804103a6 0x183422880870092 0x2d4165806b005a 0xb600284190066) (w 0x15b43ff404993de 0x21e2ba891e80d7 0x1244dc802d0ae2 0x275c0164049800a))))) (q (q (q (w 0x77c17c819e814f 0xa143f98be50157 0x2462056c5e70506 0xf601e80af8aea) (w 0x5c40ad82f9034d 0x1fcc2f3853d03be 0x2b4436803d0526 0x267c019802d04b6)) (q (w 0x1420c80490c1a 0x1d242ba807a807b 0x1d41528a770d32 0x7e423f828510a2) (w 0x2a416640758bce 0x8a403a886d1922 0x29c228803d14a2 0x267c019802d03f2))) (q (q (w 0x1420c80490c1a 0xb6a01ec5e70a7a 0x26dc09386ab164e 0xcac15287d70c7e) (w 0x14ec47a805f11de 0x179c01e8395149a 0x267c00180330596 0x1420c80490c1a)) (w 0x7b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757697216952384430357348476),(1,136897721180225),(2,109959686586433),(3,2596366332406400063983649737089046),(4,2596405951323360474609314745810952),(5,2064508),(7,2596366326361586457937370323034117),(8,34155733486843122430754833),(9,139653010686105),(10,75566608541054540822495386),(11,9335174021311386624061),(12,1062186709440343117337148792864),(14,1139547611097391305),(15,1022612829910602699390186905655),(16,125359359426656),(17,314470925859425769103749783577),(22,75263934157093992038670388),(23,38386973832963681686085657),(25,69827041959960),(30,75263934157093992039063617),(31,8892303531561723437201),(32,9187564039926101377176),(34,71031402511887019873124508),(35,217897094246439658364829114390),(36,76171514127684173894189121),(37,1031441421180010561),(38,2596366326361660222386870461579272),(40,9445872513899808170189),(43,138554572144725),(44,1148522920622030982),(46,106390194929471083826520073),(47,9187591054372073119798),(48,1135039056150782017),(49,594280739913849585338782588969),(50,9187433404195859341352),(52,1121531563320549577),(53,125355600879656),(54,76775977032983488726835263),(55,1121512867595190312),(56,126459139039334),(57,9187564039926101483672),(62,626472924403031017717413519558),(66,124830888998093996039847961),(67,138553766936629),(69,77682892790167791954632854),(70,2064437),(79,1764762774112797123438590556241924),(80,436937182358636576067659110805497098477584),(81,520002966836493523649067391161442771271684),(85,4624775665614633379897649358209049),(87,126459138850869),(88,631420150498008126055739801686),(89,117658147291287),(91,6288156110734699188960037119156279),(93,136905372737751),(94,4868362670610319760779257222135948),(95,9187559529174681911361),(97,27038928898791782923768526340054144094597372084240),(103,628948803854358431068067512503),(105,89464347903039054343880729),(107,1153058409308496087),(113,42208039755684025570193541756507275412),(115,16711688244),(119,1139547609218064541),(120,9187451444438664528022),(121,11843278096073809510408),(122,1860043275114045481),(124,8154307656827316445339),(127,14228553812),(129,2048704128861886613582391130980360),(130,106393699950458326626271264),(131,8377244298097395597153434706911287),(133,9408979020804251230422),(134,130869688240410236721250326),(136,5192853998051396058752934149816464),(138,871543943390394555002683662368),(139,139653010940059),(141,4340886316135364711461352035237953),(144,84628312650750550461325332),(146,125358688338006),(148,871548477895258300936769216537),(149,767592647792980344496917561399),(151,1121512867528433729),(152,1035937876733206633),(154,1040449725718405303),(159,1008911880453062808),(161,123157382930528),(164,9298280541963080925270),(165,9298280534815382954049),(166,9482734463104933617877),(170,623991297609643883310119985177),(174,89464348029139843910148101),(175,316946805937996529653548032025),(178,4685981958109330333737),(185,7822261759894607986716),(187,1121523314097307816),(188,5071211536932491250450796930990230),(190,77380439974340196941873320),(191,1153058409308496073),(193,174245675325565214130391337594595905314838),(199,75263934274234866585747608),(201,1121512866790236225),(203,31133566390147654909009961),(204,37222724768294989764715703817113772057),(205,75264118741675603815481496),(207,125354794983452),(209,77380587521264041156059288),(210,14093889002892973367358),(217,136903425777729),(221,84628054382822719511273494),(222,137455463710854),(223,9335178538109248118957),(224,128452426897000134244384806),(227,8523522113),(231,1139514622123343916),(233,136905372737735),(241,1067479014090604588),(243,1085464828318040198),(245,1153061708111863998),(246,1148520721598955670),(253,131956697628784),(262,3800421132487614578713),(281,1139531116745236628),(289,1148557009912447166),(295,1148557008570163405),(300,8744815141316914987162),(306,864793393506000949),(314,1008923977697665049),(315,139103053717600),(320,5132066188548827254780361274794136),(325,1148557007496159389),(341,314470925933356867184874709021),(342,9187564039926101622977),(344,140201826934967),(347,1139545959749345461),(349,77076068507949713904205980),(351,1148522920890466438),(353,900812293511520361),(354,633902377437122862257838407832),(358,125356539822133),(359,316932297057183644436845010969),(368,1148557009375428796),(369,26296534919090384597655577),(370,111225344864155832655814697),(371,1613958),(372,199),(373,1728646),(378,11806479210458210877469),(379,2150158272584468679683760567369732),(380,38688024543114886778167321),(385,125358017413317),(389,5132068675007560307133059528540360),(390,1040449724912943272),(393,14362935495),(394,15436677319),(395,15436792007),(398,279803768465896887926265290777),(404,314474552489409746191610511385),(408,9187487471580643852353),(411,263409364281494835454388893334736641538110714181451782),(413,1785000613945988744465995018698760),(415,217903138986249722249863176214),(416,68629143734858464953871109913269747767),(417,1679494),(419,1135036313747824796),(420,1794182),(421,1925254),(423,128657491853447),(424,6490796975321656005717476740669465),(425,106390194929471083827011616),(426,2596462897169630511916972213903401),(427,117653717458969),(429,9335178533710127866029),(430,217895582757038166813796671496),(431,16711491636),(436,1022608296107134116359058210871),(437,37886689592892520061553273762077966377),(440,16712130759),(441,1144037465621479582),(442,42540468506038256780661757726332453045),(452,1474685),(453,125359358738485),(458,9335174023513430991049),(460,1474661),(461,1080994217730908304),(467,594279228904288676862050598940),(469,1121514519010918552),(479,1080987064529313857),(481,31133049917325893372657684),(483,633902378359595188228003143895),(484,77078208586990535065616582),(485,999917878962077846),(488,111229993524735998929010736),(491,1008923978503487577),(492,103366957998189880329822233),(493,1008923970248548377),(500,131956697071669),(504,5152358512554417010003859836723373),(506,123155503849561),(512,77379554490086765215948960),(514,140202431144114),(516,5050891958297728044898416358514736),(520,2576121064630704413818435798376473),(532,9445881518899032973502),(533,121506639347867),(538,38386973832963681686052889),(539,35560540701789370233985215926561472537),(541,4543789644567554510046894831861785),(544,871548477452536439868466921501),(547,77380661308244186231382176),(551,9445746392767196111008),(562,2150175607069896720337866078683142),(567,279807698175895012607900786705),(568,12913288357382577635358),(573,1008928926708973726),(577,2031701),(593,132506520682669),(602,64685390504630703008088092),(606,15973802119),(608,2810137),(611,1080990369707925609),(612,1035937876733141093),(614,38688024583653881769361430),(619,8449599696438547857609),(620,959369537115103293),(628,314466089676631048810878148630),(637,911162559226249510770317238320),(646,3468384250455507804167),(658,111225898279992141828972585),(662,120960574455942),(663,1139532766214004890),(667,17114685671),(668,115457101755155197662519358),(669,140754200223945),(671,2596403464562838837850958421270553),(672,9187433410792929108020),(682,1884262),(704,41377089672053483599287831269472632873),(712,279803768465896887926399508505),(746,500938018321198596926175571954483218481200),(748,415961757322706005379592093700),(777,1008892082800304153),(780,141303955193920),(783,136354744139828),(784,16711606324),(785,9445872513898734067869),(788,14647012050793696116740),(791,30528955996465789566951449),(792,1139514620110077996),(796,119688341966159519812812806),(798,3547417),(799,1860034479021023257),(800,193140408490553001469529890820),(805,3481929),(809,3481969),(810,3514697),(811,3383639),(815,3449113),(817,3514649),(818,77078356066362034874646680),(823,2596462900193347157621634157060128),(824,3514711),(826,14093884491596093202491),(831,3449129),(832,139104127131760),(842,2547993),(850,1139539913710731452),(852,1867876),(858,3547457),(859,14499618272979467206722),(864,14093884482798926438462),(865,7969898772232433631384),(866,1031445275377049801),(867,1753174),(868,1148557009375518910),(869,8744815141316982169778),(876,3416405),(879,129661463554701342867070988),(880,138552693653588),(881,4464621025928092917792),(883,38386973837479376075546649),(886,9335178527112722612397),(888,12949965645805820968966),(893,3514721),(894,812120101642945084477399400456),(896,3416421),(897,3481957),(898,3383655),(902,3800484181233600225321),(905,9408965512754617630815),(906,117657945710681),(907,12987084341976047935520),(908,36574175403855696391118880),(913,544757697216916351233681227817),(925,3416445),(938,96718788507646094385455145),(952,1139547611097522392),(956,96718788372538105765781533),(958,1736788),(961,25577260004510761416228180309431184015494511493124),(963,13023977812529536008224),(968,9445872500152691040382),(974,8855446054062535483441),(975,99516339626068),(976,1474645),(979,139104127590512),(980,139104126632036),(981,1245208),(985,138550679609398),(990,96718751479049958346686489),(997,9408979023553500029150),(998,1121505171081592934),(1000,1277980),(1017,1376296),(1019,837764099160416317),(1034,1409068),(1049,1474612),(1064,1490998),(1077,3772827801924709484113824456089625),(1078,1523770),(1081,837765198806908986),(1082,102266661511229),(1084,841875700164511301571317506068),(1091,1572928),(1092,38386973837479376075546646),(1093,15237582624166152822822),(1096,9445881518900375281886),(1098,17114734823),(1100,1135039056150536257),(1103,1638472),(1104,38690312137559852387328025),(1106,4645228937543838266731478532915352),(1108,792320314938127971691268382745),(1110,1835104),(1112,140204444491977),(1116,1966192),(1118,2031736),(1120,1121518367436087494),(1121,84627943648315082530856985),(1122,2080894),(1132,9187564039927376715936),(1134,954858789118541908),(1140,6653214726911094197125756091703304),(1142,77078097811945552831226054),(1172,84628054184646193965113349),(1175,9482747982143776850032),(1178,1157562001888608352),(1179,96718530190178667668627501),(1180,871548476862213607912668135453),(1182,105015843979419),(1185,9445872513899808170197),(1187,16980517093),(1191,3383607),(1192,316943782295268410074354491424),(1194,139104126631980),(1195,3121473),(1197,6491004971315137082132528229744672),(1200,959370086871089309),(1201,9076798002144061595846),(1203,1126035161471426738),(1206,9335178530960543547549),(1209,871548477969045276132096270368),(1210,7464243685181435996734038578044969),(1211,1860038329056813078),(1215,3383679),(1218,3023169),(1220,9076770979996407218326),(1222,97021019827457707991564320),(1224,1148557009039663292),(1225,125356540076086),(1226,9335174021313602404500),(1228,8302007727800892956829),(1231,140754200355032),(1232,1153058410315129045),(1235,26598655675502555197259796),(1237,122610177507483),(1241,129757741752521),(1243,16980418733),(1244,15369674953),(1246,9445872513899337982109),(1247,102262970523709),(1248,9445872508951536042110),(1249,9408839395470833500310),(1250,72543814291110806080848008),(1251,8302007727799416561821),(1253,9335178538109248176301),(1257,111225344855152483302383633),(1260,1153061709319864540),(1261,130857387614409),(1262,1153060609606656197),(1265,139104396026052),(1266,140204444623064),(1267,125356405858356),(1268,15302557876),(1270,1135006073687121981),(1271,16913170485),(1273,5192923331760982463072209833967816),(1274,140204713124056),(1275,837764093053476917),(1276,9335083949321189236937),(1277,9335178538108174434461),(1278,1474681),(1279,77379554481080115515695264),(1280,1736825),(1281,8449599696438547783828),(1282,65289853292827638014066824),(1287,9445881521098324631742),(1288,9408979025751650787518),(1289,316932297315474094114356854804),(1290,9408979025753261441212),(1291,9224227823600461521050),(1292,9335178538108174639292),(1294,9335178533710127923373),(1295,1396185707433091094),(1301,16980467941),(1302,9445872513898734166197),(1303,1139531116543770772),(1307,1396172513494884393),(1311,2629913),(1313,84628386433217747979804692),(1315,16980598910),(1316,84628386370159656615223316),(1317,1148557009912217778),(1320,139104932864215),(1321,28413003779731519931858964),(1322,272378244514546306219145355289),(1323,38387564200831634429632553),(1324,96718788228421268220911641),(1325,871543943390394556651951104032),(1329,9445872493555621273726),(1332,96718788372538105765691417),(1334,1153058410315030729),(1336,2048741265551575773503484044935176),(1339,1396163717401862169),(1341,1153058409308397769),(1343,1445703313302937625),(1344,215421214094099937019488895001),(1352,2596366326361586435410575623372808),(1355,316938946591989954306904424473),(1357,140203907670214),(1358,314474552489441271389002104857),(1363,2854842514969544049688571825300222371181232160),(1366,9445881516150924902576),(1369,77380661380308376332140689),(1371,136905774383190),(1372,84628386370166254490329113),(1374,1400667868462891030),(1378,2596428236965737206653307412938784),(1379,136904634474695),(1382,11474446824332237398038),(1384,17114816570),(1385,74356907868128918665347224),(1388,871548477452536443167740338208),(1391,12148170806),(1392,89464680070535919931039782),(1393,12618036865563303157782),(1394,15237587135462965567550),(1395,1153060608666984621),(1397,1148554810687758552),(1398,140204444491991),(1399,136904701427878),(1401,9445872506202085826686),(1403,9187446939738518765720),(1407,1785067466335404185729185746173972),(1410,140204444491992),(1411,626473226376236005192010940587),(1412,140204444491989),(1413,96718677692073663374163993),(1414,1121517267924459668),(1415,124524045330186429364928537),(1416,9445881521099398504607),(1417,9408965510005369086167),(1418,626470506403655686489848053916),(1419,619044377214654560521313239220),(1421,9445881518899301408958),(1422,2064469),(1423,990910679573217414),(1425,15302295677),(1428,75264709041989007291842644),(1429,1139515171880214682),(1431,1867901),(1432,1008928926708973759),(1433,633902378359595186578265948374),(1434,1605732),(1436,126035239624320043111120941),(1437,12148170810),(1438,4685981958111478079561),(1440,138553900974165),(1442,125358687567925),(1443,1867829),(1444,1867956),(1446,626468993623058681417635709084),(1448,16712130686),(1449,3800421132487614603289),(1450,9445872513898734117045),(1452,114852565058374337016070204),(1453,9445872513899740758189),(1454,75566534542408513138040986),(1455,140754200232062),(1456,77380661402821417538936887),(1460,9371972910221762240575),(1461,100064081485887),(1463,117110539198621),(1464,8080529691580627828893),(1469,1153060609606656188),(1470,1148557009912176828),(1475,1080990369708310633),(1476,945858734049520399990001221684),(1477,1153060607123480733),(1480,1860020734655774742),(1481,131953475846229),(1484,1153058408905744510),(1486,11437445230550092947478),(1490,11843381705806361141310),(1491,2596428236965589632700717736525856),(1492,316941969718209242021455331353),(1494,32154463422797814247196951712164522093834888527878),(1496,96718788507646094385520672),(1497,139103053717532),(1499,8154280603887161753628),(1503,1139545959749312570),(1506,141304224587997),(1509,136903694934145),(1511,9408979025752724644060),(1512,990910679707459718),(1515,1062975420973654229),(1517,1008916273667153945),(1518,263423250108263637442957806700544354688898795764391956),(1520,9224480051020600803506),(1521,871577189994226672065231527968),(1522,1026915284315185189),(1523,9445881522746786422941),(1526,96718234970215894344925209),(1527,96718234970215894344900633),(1528,1108004270019068039),(1529,9335047913924751196309),(1533,9445881522747860492493),(1534,128657491853509),(1537,121510330073116),(1540,9335119983065339117739),(1543,13023977812529401692192),(1544,972894631594459270),(1545,1157565308677783648),(1547,9335025397028340801693),(1551,138549740085288),(1553,138553498271829),(1557,1153060608666992827),(1566,9445872493554614640766),(1569,96718788228411921164140573),(1571,6346382558636177530924),(1581,12618536786563089236035),(1583,115759370166576503887142944),(1584,138551887568968),(1589,7896017197248293642301),(1593,9335160505017161965751),(1597,38688024583650032807649300),(1603,2031669),(1608,837769594772398143),(1615,117659824472149),(1616,100067638419510),(1618,109963243069512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc05a804107d1 0x1d601e8005005a 0x294418b807d11ed 0x1ee20c860d133e) (w 0xfa41c8803f0221 0x1401980b50596 0x3ec46c83e8807f 0x1ec2288995007e)) (q (w 0x29442ca83170ab2 0x267c016800300ea 0x1420c80490c1a 0x251c47b402d807a) (w 0x12401e802d072a 0x2192016c0050006 0x16f41528b690ada 0xfe00188fa807b))) (q (q (w 0x2402024c56d1219 0x15b42de8b690652 0x1ee019804900eb 0x104442e407d84b6) (w 0x16f42b68b691232 0xc44024806b04b6 0xb40a580b515ee 0x88c03e8033000a)) (q (w 0x249a03ecb23005a 0x24241ce80f50256 0x1ef4355894f086a 0x201c1118865054a) (w 0x96c03e8847122a 0x14016814b0826 0x10d443240a78066 0x1f404340a99212)))) (q (q (q (w 0x88c42b407d814e 0x23c407f8435010f 0x96c019800311de 0x10d448240a7805a) (w 0x12c03e40ad90c2 0x128c14c404b8366 0x64c025407d81fa 0x1d401680488173)) (q (w 0x12c114803304b6 0x12600280b91372 0x38a03ac2351645 0x1d417e86c500fa) (w 0x2bdc11a861d0622 0x8a4024839d0a76 0x16f416580b90826 0x12c0168033016a))) (q (q (w 0xe740834049800a 0x1ef448486ab0afa 0x8a443282a5086a 0x245401f85e90826) (w 0x14019804b0092 0x82024c02d04b6 0xbdc24e404b805a 0x210c26d84ff09f6)) (q (w 0x24e41a985950c16 0x197c32986fb1252 0x1abc35886b30e02 0x55c0ea82dd0d5a) (w 0x21b414281cf0f8e 0x20c401783e108d2 0x1fa441d883f106e 0xe8c024825b0632))))) (q (q (q (q (w 0x12c2f480330266 0x29c209857f0446 0xb3c3ec4075800a 0xb3c3f0407d9036) (w 0xa145f280ab1046 0xbc09240ab8506 0x4cc12d80ab10da 0x1f0a055c5e90066)) (q (w 0xa0c14287e70046 0x1ffc401802f10da 0x165430580ab0ff6 0x15fc111804b00ea) (w 0x104c024825b0066 0x1ff2011c005014e 0x2adc00f40758332 0x216435583551206))) (q (q (w 0xbc3de84371036 0x21b464880750bd2 0xcc13f828f0522 0x7e024802d04b6) (w 0x10d440682cf0f91 0x96c141828500fa 0x2d1203ac5e90266 0x96c03a886d005e)) (q (w 0x10d43f5402f8066 0x10ec025802f0ff6 0x96c0198023003e 0x26ca00fc049005a) (w 0x26e400f40238b5e 0x8a400fc005014e 0x7e11a801e805f 0xe2c5a284350599)))) (q (q (q (w 0x7c097843b1372 0x96c0028033005e 0x2c34391401f805a 0x14ec2eb85b10406) (w 0x1400f85a90ffa 0x124148813f04fe 0xb2c0168033016a 0x18e0018062805f)) (q (w 0x1400085b10a75 0x4fc13f801f0b52 0xcc05a80490522 0xbc2f482cb005a) (w 0x1d63058a6c8003 0x287c42f852310c2 0x171c23183cd0136 0xe7457b83110b92))) (q (q (w 0x1aac4a7897f0002 0xbc2f482230f7a 0x2d413f886d053e 0x15f4024825b0066) (w 0x6002801f080e 0x23c4011c0230a75 0x4001802d0096 0xbe002801f0092)) (q (w 0x2ba025c1351081 0x172423189630622 0x1aac4bf86750096 0x21b414f81fb0f7a) (w 0x17a4019825b18e6 0xc07f8075005e 0x7c2be8001080e 0x8c12080050092)))))) (q (q (q (q (q (w 0xb2c000800301fe 0x7c0248033016a 0x2b945874001800a 0x20ac4208843054a) (w 0xbe14280948047 0x1aac2ba810710b9 0x8c017886d1762 0x2bdc18880210266)) (q (w 0x3fc4d98b0d073a 0x175c30585af0b62 0x8a411a853b0006 0x7c2be84070002) (w 0x2d412d802d0092 0x26fa000c0050066 0x59447a84090b02 0x2d403980bf03be))) (q (q (w 0xcc2ee81f9000a 0x7e00188570ff2 0x7c1eb81830661 0x1fe442b82a5014a) (w 0x1774111800311de 0x7e01980b5007e 0x8e01e836b00e1 0x1b0a016c39f163d)) (q (w 0x271c3f2402f85fa 0xa9453f82db024e 0x2424496886503be 0x18400f8413165e) (w 0x2d4000822300e6 0x26e43f980050066 0x2c7a01ec005003e 0x2a448a403f85d6)))) (q (q (q (w 0x1f22024c03300f6 0x13643ed404b96de 0x1841f084e880c3 0x12d402582a5014a) (w 0x98c138827310da 0xa94444404b8066 0x2194030c0a507c2 0x12402589151212)) (q (w 0x7c01e82231372 0x150200fc0050066 0x12600f803d93de 0x1244dc801f1645) (w 0x21a00fc00b000a 0x88c186404994ae 0x1fe447b804911ea 0x2d40028073003e))) (q (q (w 0x14fa024c0030066 0x248c43083a7054a 0x8e035839d0046 0x15f429d814d0d89) (w 0x2f2c11180228097 0x12402581f9080e 0x2d40028073003e 0x88c0c740238066)) (q (w 0x2d402480230622 0x8e002801f0066 0x7e43fc82230b01 0x8c0e3826310da) (w 0xcc05a800500e6 0x1554188818e8093 0x1f0c111885102ca 0x22e4024839d1332))))) (q (q (q (q (w 0x2d4039802304e6 0x1400f84070066 0x2c8a01ec03d0047 0x101c45240498046) (w 0x8c01e8049073a 0x1400f8033016a 0xda451b88f48047 0x2a743558463129e)) (q (w 0x215c09982a505ae 0x2f2c00187f911e2 0x7c20380230446 0x5ca01ec033000a) (w 0x21b413982710006 0x88c1d5803d04c6 0xf600f8033016a 0x90420382e9019d))) (q (q (w 0x7c01185bd025e 0xcc05a803d000a 0x165200fc00b0596 0x2fc47a816500be) (w 0xcc05a804100ca 0x1064306899f0006 0x2ff2011c01f000a 0x16642cd83b305f6)) (q (w 0x10642288a190aba 0x40028023007b 0x272c40c4023803e 0x77c0ea859d017e) (w 0xa944508ba910da 0x88c00188ef10ae 0x4198812f0bd2 0xcc00f80650046)))) (q (q (q (w 0x1aac4bf83408083 0x2ca415281df14d2 0xc03188f110ae 0x15f401980650b52) (w 0x10400e83bf080e 0xe0118005003e 0xe0018223025d 0x106487816510b5)) (q (w 0x217a024c5390235 0x2b40248903086a 0x23fc53f885a8093 0xb5c355897f0092) (w 0x1bec27d83368093 0x11bc35886b30ca6 0x11a40ef85231152 0x218442f87c907c2))) (q (q (w 0x1b442c8763109e 0xa9415482a716d2 0x184c2de8b870092 0x214421a86c68093) (w 0x1d42ab85b704ee 0x7c00080050c16 0xba025c0330006 0x3bc024405f8826)) (q (w 0x88c011801f0096 0x14001831700be 0xb6a024c033016a 0x1b43ce885b14fe) (w 0x19ba025c5bd11fe 0x2164430885f08d2 0x29a453f890280c7 0x2e72032c1df02ca))))))) (q (q (q (q (q (q (w 0x248c1f080a5159a 0x2dac0318065120a 0x88c01186130096 0xc00f80ef0066) (w 0x2ecc13789548097 0x1d42ab85b70b6a 0x124025853d0c16 0xc00f8001000a)) (q (w 0x272c0cb881c8093 0x243c42d80750aae 0x17a41df806d121a 0x8c00f85bd0092) (w 0xc5c02f80010446 0xcc05a80050006 0x1fec03087ea8093 0x24e45d6404b8ffa))) (q (q (w 0x194c37d806189f6 0x18e23486b10d66 0x29fc16d80ef0c25 0xefc47f879d10b6) (w 0x1245b5801f0ee2 0x104c11180230096 0x19601980050006 0x21840ef8ba514d1)) (q (w 0x7ba035c03310b2 0x206c0da81b70386 0x274c004804309f2 0x28c02d80350dbe) (w 0x4cc16584db02ba 0x1acc48088a703be 0x19fc355897f129e 0x29a435886530d5e)))) (q (q (q (w 0x1b60ef8ba903be 0x1b2038c3e10dcd 0x1ac03889051372 0x1dc41df8b6b00ca) (w 0xcc111804b0092 0x104c011801f0002 0x5e2024c0050006 0x16740fa82550166)) (q (w 0x2d414d829f10da 0x694481404b8066 0x29a4355897f0d82 0x8445c803303be) (w 0x17c02587f3077e 0x12400080b5062e 0xc2bf80750066 0x12e0118005003e))) (q (q (w 0xbe40ad89b91219 0x1963ce883d0fb6 0x1f640ad80811425 0x1ae41d890118d6) (w 0x316c57080630f8d 0x1aac35786570cfe 0x1c7c030406389b6 0x11a4341867f0df6)) (q (w 0x18a403c8a5280c3 0xd40a88639013e 0x1840ae8191031a 0xaa413588371062) (w 0x11a428681df054e 0x2fb43e884db07c2 0x77c15382a900c6 0x1861f084690a1a))))) (q (q (q (q (w 0x53c357865f0f05 0x20417c88a9001e 0x238c41f87dd04d6 0x1ac1f08061115e) (w 0x184c0fd82a703be 0x954059821b02c2 0x1940fa80010b3a 0xa6c14f886d0502)) (q (w 0x15fc03a83bf016a 0x8c0018049003e 0xc4dc8033000a 0x1240104061800a) (w 0x12409240638046 0x29a4355897f0d82 0xefc031803303be 0x7c001857f00ea))) (q (q (w 0x22e40308023000a 0x7c001857f00ea 0x31ec40a4063800a 0x14541dd80771066) (w 0x18c17e849f0b5a 0xefc024841300c2 0x8c00f857f00ea 0xc002804b14f6)) (q (w 0xb2c02482410fe6 0x2efa024c033016a 0x2bc5c4404b853e 0x29a4355897f0cea) (w 0x31cc43681fb03be 0x15f402582230042 0x741df8003073a 0x8c002801f0092)))) (q (q (q (w 0x88c5f940218066 0x16f401086c501c6 0x8c00f8033016a 0x1241ce80050826) (w 0x317c0d240218006 0xe740258c7310da 0x4cc11187e9077e 0x843fe88011006)) (q (w 0x15f40118033026a 0x124002801f003a 0x10448840218006 0x13e405e88208083) (w 0x1b7c4e980090086 0x574051805b006a 0x194c459885f1232 0x253c4bf8ae50cfe))) (q (q (w 0x1aac35786b10d66 0x2e1c16581df14d2 0x218438689228013 0x118c05b40359236) (w 0x25fc57285c910be 0x29a443686ab129e 0x2dac01a81df0012 0xefc1ce857d0002)) (q (w 0x2bdc1888041060e 0x184c00e8021016a 0x142098049182e 0xcc011801f0006) (w 0x14ec5e286c48013 0x124001801f0012 0x841658241000a 0x21b2004c033016a)))))) (q (q (q (q (q (w 0x305c3e182ab056e 0x200c1528241073a 0x243fe87eb1002 0x740108af70622) (w 0xc20980490afa 0x2d4165801f0046 0x8a4001c0050066 0x7611a80028013)) (q (w 0x20fa00fc56d0015 0x7400f891f0ae2 0x7e2b8882a803b 0x140d989b90039) (w 0x860a18914803b 0x14000803d1159 0x2142000c1b3003a 0x1c436340058012))) (q (q (w 0x1415280010066 0x160c980028003 0x8a401980b50755 0x22f40018001000a) (w 0x167413f85b88003 0x161f089728007 0x7c4004c29112c1 0x8e2b28000803b)) (q (w 0x52019c5a516b9 0x180c50740158b4a 0x241c11a87fa806b 0x1065a881bc807b) (w 0x2142021c42f1355 0x71c4624049853a 0x126024886c8097 0xb1202dc2350fd5)))) (q (q (q (w 0x168c44040618806 0xa443c840638b2e 0x1ae2bc88bc80cb 0x10bc5bd84f517c1) (w 0x7cc595827f04a6 0xa6c2e985d10092 0x12603581c7148e 0x124035c5f91179)) (q (w 0x1b611188bc8093 0x2f82024c5690092 0x1c65bd85b509e2 0x1ee2e885b70852) (w 0x12658e80491065 0x1f6287845d13b1 0x1f42043c6f108e1 0x17e403d409f84c2))) (q (q (w 0x122428e87128147 0xdc04340a78a92 0xf544fa408795b2 0x4f403383388153) (w 0x115428b89d880cf 0x12c2bb80488157 0xfbc1f589128093 0x2be10f8758815b)) (q (w 0xf43fe81d300c1 0x2ce2c68601046a 0x2de30083c7133d 0x1cc54d815511ad) (w 0x219405a814903a6 0x3cc1694073900e 0x21041ec883a8173 0x1aac32b8577106a))))) (q (q (q (q (w 0x2fe2bb883c817b 0x1002064c1d31535 0x33e303839108ea 0xf2c2ae82150069) (w 0x161420184750792 0x34654d8554806b 0x1f4206cc3d51609 0x71c58e85fd00ca)) (q (w 0x65c44a855481b7 0x8d43f987a912aa 0x17ec45e88510b6a 0x1b1a06ec2910a7a) (w 0xc74540889f0a76 0x1fcc59d813303b6 0x21445f088ad102a 0x16d44de87a70a0e))) (q (q (w 0x188c226829116f6 0x1aa40e38b51148e 0x40c41140e3846a 0x200c34081330076) (w 0xc7445640eb9222 0x3ae02480eb0fe6 0x90c2e789db1661 0x14640cb84f11246)) (q (w 0x200c34088d31046 0x412076c49910c2 0x151428e85cf07d6 0x1ac435986530df6) (w 0x22b409985f717da 0x3b43f981df09b6 0x2d44071823501d6 0x10cc22684f9117a)))) (q (q (q (w 0xa4431185b516f6 0x2c740e38a4701ba 0x43c16340dd8092 0x3740358b1c81c7) (w 0x26345f740dd81b6 0x24ac41281330bee 0x118c11180ad1226 0x1c428185090b9e)) (q (w 0x2dec219844d17c2 0x71c52386230b6a 0x1ac0f885850522 0x15a458e80db01ba) (w 0x2a9a035c8330fa2 0xb5a056c5470a3a 0x1ea06dc1330bee 0x161414282bd03ea))) (q (q (w 0x1ae2bb806a80f7 0x230a06ec09b067d 0x142075c2d3147e 0x9442db40518a1e) (w 0x2c422483a10862 0x224450883bd0582 0x2c6028858308ea 0xf4c2b083a117c1)) (q (w 0xb1c0678119062a 0x2c4c02880b101c6 0x160c3e581cb1122 0xcfa058ca1108ea) (w 0xa3c41140cf814a 0x3b643c89c081c7 0x230c077c695146d 0x12442c89031196)))))))) (q (q (q (q (q (q (q (w 0x8d42b7807281e7 0x77c07588d680e7 0x307c2b7892d1162 0x49c0248073046a) (w 0x211a039c48300d6 0x1cc07ac56f0aee 0x2d407980b280e7 0x3ce02480ce8167)) (q (w 0x1a423f80b310a2 0x71c52380b116a2 0x2ce16580c90c06 0x251c07ec57713cd) (w 0x1cc241806b0166 0x3fe11a84828167 0x5a40ef803b0171 0x232c48187fb0262))) (q (q (w 0x3aa080c859120a 0x1fac43080eb83be 0x3fc08080f310a6 0x2bb403581270092) (w 0x120c45884830166 0x8d40bf817c8203 0x40624186030202 0x210c4db81db1015)) (q (w 0x2f42bb80fd05a6 0x18465081270092 0x1cc301806b062a 0x120c08088b10166) (w 0x5845c84061816a 0x2940dd84bf0cb6 0x71c5a88ca10092 0x18406b8313193e)))) (q (q (q (w 0x180c03581011162 0x12407540618906 0x88c2414073824e 0xd464f40b380c2) (w 0x2cc030848303a6 0x1841148482817b 0x1fec039890481af 0x1ac18a80351196)) (q (w 0x2f406b88b10906 0x1fa201ac48300c2 0x78c47440bd8aee 0xb4c0ea856f124e) (w 0x198432f864b0d5e 0x49c02488c30076 0x1ac05e8c610a7a 0x1844a384830452))) (q (q (w 0x2d4403480350166 0x2cc07e81c70906 0x31840398056806b 0x1cc5c94057983e) (w 0x1ac45887f3194a 0x35c01a80b30906 0x267c2018c9e806b 0x120c01a80b30c06)) (q (w 0x84458d8be080d3 0x28ac12784bf0426 0xc4c52380fd0c06 0x32403483bd00ae) (w 0x2cc01a822902fe 0x71c5a8806b00c2 0x120c06c84830c06 0x142c4ee84a8806b))))) (q (q (q (q (w 0xe8406e83d280af 0x117a030c04908f2 0x279c02bc9c100ae 0x3941d1882b00c2) (w 0xd45ed8b5100d6 0x8d407a8a47062a 0x71c24186010a76 0x3bc52440618aee)) (q (w 0x20c024856f100e 0xd461187b300d6 0x14ec5a08c6100c2 0x2e2034c4830c02) (w 0xec26a816903aa 0x15cc42e87ff103e 0x243a059c1270092 0x2cc40089190c5e))) (q (q (w 0x1fd40cb88168167 0x2cc4688853119e 0x1a45238947037e 0xd40358049038e) (w 0x18424186010a76 0xb2c05a80610482 0x2d420f859480c3 0x18040e38b510746)) (q (w 0x1a6241803500c2 0x29452186951739 0x308c2b78909100e 0x2ce3d980830092) (w 0x1b6c19786b512b5 0x2f628580ed0952 0x2402059c0b31681 0x3cc01e881b032e)))) (q (q (q (w 0x291c0df858d0092 0xf6c0358993038e 0x217a01ec483006a 0x2f401e890301e6) (w 0x8d403485950166 0x1ac04181270092 0x120c30081c716a2 0xf601a806107b6)) (q (w 0xf6c02480cf193d 0xd403580699942 0x6201ec061007a 0x2454359892f087a) (w 0x17e416b856f18c2 0x49c02481c70bae 0x6601a848300d6 0x24b2030c98d05ad))) (q (q (w 0x307c63089150b22 0x2442059c0490ade 0x1ce46687fd00e6 0x1ea40ea80e30b69) (w 0x13540b4862f0172 0x218446988030076 0x1cc21e80610bee 0x2cc523837508c6)) (q (w 0x1241d18bdb0032 0x120c5a8806b024e 0x3fc01e8035038e 0x77c44c89508033) (w 0x307c4328915125a 0x1ce02481270ade 0x1ac03985f90a75 0x3fc01e80350906)))))) (q (q (q (q (q (w 0x118c03040198032 0xfac21e85f906ea 0x248c4878b410bee 0x49c02483a30032) (w 0x71c2418b5100d6 0x45200cc03d006a 0x2e4c039c5f70f0e 0x329421e81270092)) (q (w 0x3d42fc853b017e 0xf401a848300d6 0x3cc47f40198032 0xb5a05cc3db10b6) (w 0x242444c8a43147e 0x241205ec12710ca 0x1842fb886101e6 0x2f42fc837508c6))) (q (q (w 0x2d441d180b9087a 0xf6c2b781c70906 0x20c01a803d0032 0x1a4024806b024e) (w 0x6601a806b0032 0x2c7201ec0351159 0x120c5a880b70b2e 0x208a034c019038e)) (q (w 0x1abc16989b703aa 0x2924317865f1236 0x20c09380491006 0x10f4093804900e6) (w 0x1a039c0b3113e 0x22c60f809b03be 0x14ec2eb85f9125e 0x15bc07f8073080e)))) (q (q (q (w 0x71c01e83eb00d2 0xd4241806b0092 0x296c41a40078032 0xb5c35985770df6) (w 0x2fc21e8b930bee 0x17e4054853b016e 0x12400380f5148e 0x120c5a8806b024e)) (q (w 0x1e00c8035038e 0x11ec163842516a9 0x1b2458885cf038a 0x1aac2b78085148e) (w 0xcb455681cd05a6 0x267c29a841f1536 0xe8c16580b50c02 0x2d4403581270092))) (q (q (w 0x1c00c81c70906 0x28416b403d806a 0x24143fd85f70022 0x12407988df114e) (w 0x2172008c43d024e 0xea41768573094a 0x17dc16b86ad0db2 0x10f411a801110c2)) (q (w 0x49c024803d0172 0xf6c241806b0106 0x2c52008c035000e 0x2acc2a885b7057e) (w 0x90423d81e7084a 0x2c4420f84bd0b9e 0x17e44cf85350d92 0x20ec521882a807b))))) (q (q (q (q (w 0xb5c35785770cbe 0x291c01e8b930bee 0x1c00880f5017e 0xe8c16580b50032) (w 0x20c09380e50092 0x71c2418b5100d6 0x15dc2418621006a 0x2944d340078096)) (q (w 0x661af88bc8023 0x21b201ac40508bd 0x15dc00c403d813e 0x2f8407c801480d3) (w 0x16d45be8b5103e6 0x1c12d85b7089a 0x22f42fc81c7148e 0x1aa200ac833163a))) (q (q (w 0x151440a84db136e 0x121c23185cf0a3a 0x1ac435986530df6 0x25542fb81df05b6) (w 0x1fcc456813307d6 0x12400a886d04be 0x13e42198b5100d2 0x17e42db89fb0b6a)) (q (w 0x71c523800704b6 0x90200acb1d117a 0x7e412e886d00f6 0x1a416580b5002a) (w 0x71c52380070bf2 0xd200acb1d117a 0x17e42db8b7d15da 0x17e40d1403583e6)))) (q (q (q (w 0x2d41d18b1d117a 0x12420f89f48093 0x541d180b5006a 0x71c58e8a47117a) (w 0xada01ac00704b6 0xd4458845f084e 0x16dc5be8b510746 0x1c12d88bd0bf2)) (q (w 0x540e38b1d148e 0x10a415e8240806b 0x2d401a801708be 0x2d4403483a30596) (w 0x22f42fc85b716fa 0x2c74523800704b6 0x1a00bc015038e 0x15a400b8015007a))) (q (q (w 0x9bc13487c6800f 0x54623880a802b 0x1e003804a802b 0x5e41c8b091079) (w 0x1b8201ac0070ef9 0x147452a403d800e 0xa6c5b085d108c6 0x12e3018b988093)) (q (w 0x8d401e8b090041 0x1a602587fc8043 0x5a035c3f911d9 0x103c57540738ae2) (w 0x2d4401087f90ffa 0x1ee2de8007117a 0x9f40f989610ff1 0x20e14e886d046a))))))) (q (q (q (q (q (q (w 0x1fec1fe839d1821 0x29dc04982350eb2 0xb5c355894f00de 0x20c09985ef04e2) (w 0x1f9a037c00b000e 0x1ab2037c06f046a 0x15c44218bef1672 0x2fc43008bd10866)) (q (w 0x2d441fe839d16be 0x20ea041c5ef0b7a 0xc6c32040858ae2 0x1c5c24481d9001a) (w 0xf1458580c1018a 0x195c35a863d0df6 0x4cc39c87410e7e 0x1752006c3e10bde))) (q (q (w 0x22e1e084630902 0x2fbc5b086011085 0x1d0400686b508c6 0xa8c15085bd16a2) (w 0xc84244400d814a 0x295431e86f3018a 0xf0442086e50cae 0x20d4231851d0a6a)) (q (w 0x18045368b610ba2 0xa6c2de8b510266 0x29414e886d0b46 0x194c045409f87c2) (w 0x1aac35885ab0cae 0x210c5f7850103b6 0xf842b8800d013e 0x2d440418085014a)))) (q (q (q (w 0x168c14d85ef0b7a 0x3601e829d10da 0x1b12041c63f1075 0x140418a85ab0866) (w 0x270c2e688430976 0xe745af89e5079e 0x58404d883b07fa 0x15c4104820b14ee)) (q (w 0x1aac4a785bd16a2 0x4cc16b86ad0e76 0x3401e8b230bde 0xf141848926801b) (w 0x174446b84630a6a 0x2d443008a6d16c2 0xa74031829b0b7a 0x27b4006800a80c7))) (q (q (w 0x205403d88bd00de 0x165c5e7400d90a2 0x188c22d877c80df 0x22e27c8ac480f7) (w 0x141c58b81f712cd 0x165c2de8b510b66 0x2af2050c5f917f6 0x29453b83e50612)) (q (w 0x267c41a883b1082 0x2d420788b10cca 0x14ec4f940b38bf2 0x28ba05cc3fd073a) (w 0x1dc58b80bd8606 0x304536807d0a06 0x1a740ed86631086 0x2941f08a771502))))) (q (q (q (q (w 0x20f409980b91076 0x16cc2de8b510166 0x116c5c580a1053a 0x1c2cb85f900f6) (w 0x24641f28ae28167 0x103c458899f119e 0x1a743388575121a 0x2e45a280a514ee)) (q (w 0x2fe2cb85f908b6 0x2d1400880770179 0x1f42818275162e 0x2e2c2de8b5114da) (w 0x17e422d80b90b66 0x2fc099847f0b2e 0x76c1f4407d853a 0x4cc03e81251502))) (q (q (w 0x17e42cb80b9017e 0x284059829d08b6 0xd422d8b8b10da 0x165c45e85f900f6) (w 0x20e203ec007001a 0x28612d826914c6 0x1ac41c086530159 0x2fb442981330bee)) (q (w 0x76c1ea841310b6 0x1bc43089f51732 0x1c42b85bd16a2 0x165c2fc85b309f2) (w 0x1f45db882b059a 0x16f42d480e50142 0x165c45e85f900f6 0x2a5a03ec007001a)))) (q (q (q (w 0x207440d81330bee 0x78c4fa8b9907fa 0x20642fc85a90b7a 0x36c4aa40a1800e) (w 0x253c3558b99103a 0x28405c881b14ee 0x27dc2d9886d053a 0x2034405845b1716)) (q (w 0x17e403d807d1032 0x1c0068597117a 0x8a43f9400d8b7a 0x23fa006c00d117a) (w 0x1ca03dc8f107fa 0x2452039c007046a 0x304c03988fb1732 0x1f1a039c5bd000e))) (q (q (w 0x3403ec2350ae2 0xb5c04186aa8143 0xff40428571013e 0x180411a8b5f007a) (w 0x9cc2f781330b7a 0x16c00f403d9172 0x22f403980a1007a 0xf62b8880a803f)) (q (w 0x29452184c100c5 0xff404089090022 0x8d44f2884707aa 0x23ec43287e5125a) (w 0x1c0398133003e 0x1f6a00fc8bd001a 0x12e2de87d70096 0x2d6202dc07d0fc9)))))) (q (q (q (q (q (w 0x18e2808bef12ae 0x110c03182350079 0xfcc5ee403d84e6 0x12a41b1851a80c7) (w 0x235c36282fd068e 0x24241fe839d00c6 0x57c040891f1486 0x197c37d8235108e)) (q (w 0x9bc5f786af0d66 0xf447d882710ca 0x11fc09985f700b6 0x2d4400f853d0042) (w 0x342de8007117a 0x67429081c0803f 0x1ba431486b702d6 0x27423882a10dd6))) (q (q (w 0x30409080870062 0xfcc56c81db018e 0x296c22084390bee 0x1ac42fb812707e6) (w 0x197c52186b30df6 0x861378bef0d5e 0x1f1c0cf8bb300dd 0x1c3eb87e1046a)) (q (w 0x23dc05888f08063 0x2794488403d8b2e 0x17e401e83fd14a2 0xa6c04d8046807b) (w 0x109c214842507a6 0x165c2de806f00ae 0x2dc1f98ac713d2 0x23dc464883913ca)))) (q (q (q (w 0x14ec2de8b510b2e 0x1c01e847f0bf2 0xff44fa403d8596 0x25da01ec03d008f) (w 0x3045b0865b08c6 0x2941ea80118022 0x20e447789e50102 0x16f45a8800711ee)) (q (w 0xf0c4874057824e 0x1ec466810b014a 0x27d45cc84131222 0xe2a02dc5f90b7a) (w 0x5c040805b1732 0x15c09385bd000e 0x2f5c03740178bf2 0x49c008405b8a16))) (q (q (w 0x210c031c081014a 0x27d41ea86c700b6 0x1ce2fc85bd16a2 0x2d4409280631065) (w 0x27d41ea80730b7a 0x17e401e80570bf2 0x279402d82cc807b 0xf442b88611056)) (q (w 0x340188235000e 0x2a02018c01f117a 0x190201ec86d0fee 0x1bec2318ad900ba) (w 0x1acc15082a316c2 0x2fbc54884cd001e 0xf8411a80150f8e 0x17dc02387d9014a))))) (q (q (q (q (w 0x1f2402581db0266 0x1c3eb87d50f8a 0x17e42de8b51001a 0x3e018801f117a) (w 0x2040108a5111e1 0x206442b82351072 0x232446d877b1146 0x16f4003853b008e)) (q (w 0x294008404b8bf2 0xf5c45888c88023 0x20e4040801107ca 0x2d442b88ef046a) (w 0x17e42de8b51000e 0x23fa02bc04b024e 0x29b4465405d9732 0x229c040805d0042))) (q (q (w 0x2d4441d877f11be 0x20f404080108043 0x16f45a883d5081e 0x2d84045405d824e) (w 0x10cc231851d0b66 0xe0452d8ad9154e 0x18c35988350df6 0x104c02e85f717de)) (q (w 0x76c01089f507aa 0x17e42de8b510b2e 0x2a40084021824e 0x8440d880b0102) (w 0x49c2fc85bd16a2 0x8d400a88510096 0x22f4018800f00ae 0x66a007c00d003e)))) (q (q (q (w 0x2d4453683fd133e 0x7e2318b60802b 0x29432b863f078a 0xbd400f81288043) (w 0x2d7c20787fd0bde 0xc2401086ab0de6 0xc4c1f28a9b1002 0x29b43fa80150ff6)) (q (w 0x1fe405a88030c02 0x20145a887eb000e 0x110c03440158b7a 0xd44356873b0b56) (w 0x1fe400a85ed0a02 0x9bc2de8805000e 0x3400787c30fce 0xfcc1e88aa6802b))) (q (q (w 0x1fe200fc5f70702 0x1212018c007008e 0x154c086837701d2 0x29541e2851d0dca) (w 0xb4c2ec81cd08d6 0x834024816f02da 0x1ff402d87ff0992 0x1e401b89f5081e)) (q (w 0x1bcc06080c500fe 0xc24010865b0d56 0xc4c1f28a9b1002 0x1fe440180750fea) (w 0x49c2de8b51000e 0x29440285f90b2e 0x173a010c7eb0ff6 0x112c160847b00e2))))))))) (q (q (q (q (q (q (q (q (w 0x7cc50c85b70146 0x165c2de8b5104fe 0x76c01e82410bf2 0x201c01887fb0042) (w 0x1f9c093826f002a 0x1fe440287eb0f86 0x1c16580b5001e 0x1fcc45e8229001a)) (q (w 0x3e14e84cc801b 0x6200ac5711269 0x545af4021811a 0x17403d40318b7a) (w 0x16f400387db002a 0x1fca00ac40f03f2 0x1a0457340218042 0x11642998b16806f))) (q (q (w 0x7a44ec8af30aa2 0x165c2de8b510a22 0xf84008403d8bf2 0x5c09380118102) (w 0xf443087e1120a 0xdc0fc8b51008e 0x16f42fc8035187a 0x3445e80190452)) (q (w 0x4436340178042 0x184c4288bb304ee 0x2d441418a190b6e 0x16f42fc8c3d0b2e) (w 0xc2c1cf8b168023 0x250c45885150a12 0x16f45a8840f0156 0x3a00cc5f90b2e)))) (q (q (q (w 0x1f6c3e485f7014a 0x54018400f8c26 0x18c166401590b6 0x3e5a2800f07c2) (w 0x544368b510a2a 0x4413282350032 0x30f41af80470596 0x3401a85bd0bf2)) (q (w 0xc600b88bd0042 0x116458b8a2b001d 0x5401889d915e6 0x4443682650032) (w 0x165c5a882cb008e 0x8d42de85f9187a 0x8400b835f006a 0x22f4114800d117a))) (q (q (w 0x1684218400d8fe6 0x462b28796801f 0xeca00ac03b0df9 0x16da00bc55908a2) (w 0xdc42ca40198b3a 0xb72018c41300be 0x30aa01ac12d04de 0x89c0be403784f2)) (q (w 0x16741f8403d8c36 0x12635a8778808f 0xf541da839d0e29 0x7e099801e8097) (w 0x2d7a02bc4d501a5 0x64202ec5bd00b6 0x2f8201cc03903c2 0x18e11983b50ab2))))) (q (q (q (q (w 0x123c23987990059 0x103430884510722 0xfe1a7803e805b 0x250c0288503005a) (w 0x11442068a470c22 0x24842ba8848805b 0x25409c80e080d3 0x1a423984470a5e)) (q (w 0x14641478283187a 0xb452389430b6e 0xe7c26b834d068a 0x2c7a034c451081a) (w 0xe7c03485fd0f32 0x16da034c451081a 0x291c46285fd0406 0x15ac3b0407188a2))) (q (q (w 0x13c42e8805900e7 0x125c2278393007e 0x1662c2840d01f6 0x27744ff838d00cd) (w 0x174423b84f1007e 0x250c228840d0ba6 0x142401f40678bfa 0x1d62fe84510156)) (q (w 0x161402c82bb00cd 0x11442db858d048a 0x10342fe894300ea 0x22f420689f480b3) (w 0xa2c04a405980b2 0x159c41f405980b2 0x1c0c24e86a880cf 0x187c5f281fd0d26)))) (q (q (q (w 0x17445c3801705da 0x13c416f823903d6 0x4ec227803f0a0e 0x16dc12d84f9047a) (w 0x10342fe894300ea 0x156c12c401788a2 0x1d8203cc4f10ba2 0xafc03dc7890aea)) (q (w 0x12441c9804300f2 0x17f428380cd092e 0xe3406583388087 0x10c01f89dd13fe) (w 0x1640478017052a 0x17f44a185b700ea 0x231403b8451081a 0x291c016806900e2))) (q (q (w 0x10e29b84c6802f 0xeec17e856b00cd 0x1eaa02cc40d08a2 0x205444387d110d6) (w 0x12e110804b1172 0x19e16380550a59 0x28b413f82910096 0x1d417e804300b2)) (q (w 0x173c23b85b70466 0x18c4a184f10ba2 0x17f41dd82fb0ac2 0x114420683b50ab2) (w 0x9fc22880668087 0x17442db8a2d00da 0x250c27885cf08ee 0xeec17d856100c6)))))) (q (q (q (q (q (w 0x114420683b50ab2 0x1e22021c0430bfa 0xbf45a4404b8aea 0x10c20684510776) (w 0x291c0168017118a 0x1d841368796802f 0x15e4536402d8ed6 0x1662cb8a148087)) (q (w 0x18e1f9803b06b9 0x19e1ce83ff0769 0x1a630785f90025 0x1c62fb8c0f14b5) (w 0x1ca03ac28916b5 0x1e62bf8793043a 0x1b2c0d6407d8eca 0x1421985b9008e))) (q (q (w 0x134c2c787310df6 0x87c13f875904a6 0x15542ab81f500aa 0x7b43cc85e10b12) (w 0x1e4c1ef80270052 0x4cc2c587810afe 0x4403988ad110e 0x13c02a887300fa)) (q (w 0x1d942bf879300a6 0x1d441128012800b 0x15443981ed000a 0x9c0148053009e) (w 0x88403940058eca 0x15fc3c987510027 0x1b2c604834e80fb 0xa144b6825316e2)))) (q (q (q (w 0x1cc3c9407f80aa 0x1e3c50e80108107 0x49c62188151152 0x25d43c740858bc6) (w 0x1e5c2dc835b09f2 0x285c215808504e6 0x49c621881504f6 0x1ccc35a80530fa2)) (q (w 0x134c2c7872f0ca6 0xbb400a40858bc6 0x1e7c20683b90eea 0x195404284531332) (w 0x1d64269858f0e62 0x178c46e8083043e 0x14c0278887000e 0xa40f6879900aa))) (q (q (w 0x15542ab8559004e 0x1e4c03e83e70b12 0x1e42c587810afe 0x15443980050eca) (w 0x182002c053009e 0x1200ac75d04de 0x221a002c765042e 0x7d410d82b90046)) (q (w 0x9c01481ed0f32 0x221c00980008047 0x1e640fa821b0572 0x186013802903da) (w 0x42b580090ec1 0x1c46e81ed0f32 0x8c3cb80610f56 0xa410d82b9110e))))) (q (q (q (q (w 0x15402981f5004e 0x159c3c44009809e 0xe001850b00fb 0x2f8423480330029) (w 0x10ac2258459115a 0x1e3c001843308a2 0x1d84057827f0e32 0x243e8856b024e)) (q (w 0x1eac38a800711ba 0x8c3cb859d00c2 0x154029804f0f02 0x221c00085e30536) (w 0x1e640fa821b0572 0xe013802903da 0x6b412b827f00e5 0xdcc1a68425008e))) (q (q (w 0xe741fc83d3022e 0x1eac00388dd1312 0x13c015859d00c2 0x42c6805500a6) (w 0x7d410d82b9110e 0x9c01481ed0f32 0x221c00080110006 0x1e64002821b0572)) (q (w 0x9c43981f503da 0x154029804f0052 0x15943c940038eca 0x1d82002c7650446) (w 0x163cb80050ae2 0x1cc004c21d0ec9 0x3c07b893c802b 0x28bc2398b1b073e)))) (q (q (q (w 0x1442818303069e 0x1e3c4ec85b71382 0x17cc4628a47002e 0x114400a88870bc6) (w 0x142eb80030492 0x17d400a876a801f 0x1e4a007c00f115a 0x563b2800f044e)) (q (w 0x231402e806d00f5 0x221c2fb85e90f1e 0x3c3c98005002a 0x1e1200ac5d70eca) (w 0x3c3c980151342 0x89c3b5400f8bae 0x5611587ab000e 0x1d9400a85690f25))) (q (q (w 0x1d82007c00f0efa 0x17e45cc40158aee 0x14c00388dd118a 0x2fb2011c04f00aa) (w 0x77c272801f130a 0x174018878f0eea 0x23743ac85f90b2e 0x15402987ab000e)) (q (w 0x11641a7401f809e 0x22b400f804a8063 0x8ac11487ab0046 0x1e4c036876110ea) (w 0x221c00182490eca 0x12200fc005118a 0x86c3e887330536 0xfd456f801d0b1e))))))) (q (q (q (q (q (q (w 0x1d940148027048e 0x221c00780050006 0x8e23f801f0b1a 0x7c3b284dd0026) (w 0x4c3b2403382f6 0xbc02d878e808f 0x11c01184e30586 0xac0bd80330f12)) (q (w 0x8e002801f118a 0x8c017c0af00e5 0x7c500801f0eca 0xbe01787648047) (w 0x86c3e8829b14b1 0x1eac1238adf003a 0xc3b28029004e 0x1ccc35a817b0b1a))) (q (q (w 0x221c01784e70b1e 0x1400b877507c6 0x8c3c2806b0f02 0x3c00f802b118a) (w 0x280400f87650026 0x15ac0004005803e 0xb2410d81f10ec2 0x9c44380050b7a)) (q (w 0x1d9402a80530052 0x1d92002c0030492 0x240418005044e 0x1d9403c8005800a) (w 0x162c38a858e8013 0x15542bf879309a6 0x3e3b280050b12 0x78c3e8863112d9)))) (q (q (q (w 0x1ad433a8a590eaa 0x3c394873312fe 0x88410f87ab0eb2 0x1d843c4879711ba) (w 0x15ac2b385650ad2 0x2444385e3053e 0x16142aa87930f32 0x142ab85890afe)) (q (w 0x14c02787650006 0x251c3c7400380aa 0x159c3c481a5000b 0x264bf85650f2e) (w 0x147400484bd0f15 0x25fc00182a50b8e 0x142c5a640098e52 0x148c2ce807f0f1e))) (q (q (w 0xabc25988731676 0x28dc0b484d30536 0x1d84001822d0eb2 0x1e5c2b387890ad6) (w 0x14c2b488dd0aca 0x1c144a7804f00aa 0x94c2158b06801f 0x1674595807f008a)) (q (w 0xa6c15788731676 0xc02a8053009e 0x171c28e84bc8027 0xa1c007878b0026) (w 0x15ac3b080090ed6 0x15943cb85670f12 0x154029856911ba 0x26394897f009e))))) (q (q (q (q (w 0x2dec283844b069d 0xa1c2ff89910b6e 0x1dd2007ca47118a 0x17ec3c786e31366) (w 0xd3c09685070b6a 0x114422587d1115a 0x1e24219845b08b2 0x23742b287970ace)) (q (w 0x13c02a80530ad2 0x95c06f87d08027 0x22b44398b3b006a 0x17f449b81db069e) (w 0x1e3c3ae81ad0a26 0x1bb435285b90b6e 0x1ad4001801305c2 0x221c52388c50e66))) (q (q (w 0x15a446e8009001e 0x1e5c027805500a6 0x1d842b387890aca 0x24dc00240138ad6) (w 0x9fc147886d0eba 0x2400788870026 0x1d8400187330d6a 0x1e5c2b387890ad6)) (q (w 0x14c2b488dd0aca 0x1dd2004c04f00aa 0x19c501878107c6 0x1e242b587610122) (w 0x14c2b488dd0ace 0x3e1ea804f00aa 0x1c541fb89f90ee9 0x1e5c2b3878907ea)))) (q (q (q (w 0x14c2b488dd0aca 0x4e3d5804f00aa 0x1e243ba84e10009 0x162b287970ace) (w 0x10344f1839b0941 0x1417e8333066a 0x159c3c4802b004a 0x15a446e85650f2e)) (q (w 0x16027805500a6 0x116c228822f0281 0x4c048800f01aa 0x24002858f07aa) (w 0x15a43b0879711ba 0x94013856b0aca 0x1602a8053009e 0xd3a004c5ff1459))) (q (q (w 0x1bc03e400f8a1e 0x1dac51680728027 0x165c009878f0be6 0x16ea009c0050bae) (w 0x28b4143859b001e 0x178c3c7876b00e6 0x175c00987990bbe 0x112c018400f800a)) (q (w 0x13da007c00f1402 0x14cc03a80370356 0x1dac3c788c50a06 0x1542fa85f10bc2) (w 0x3c2cc80050bae 0x1e142288a008027 0x140c2d940138026 0x142eb85f30f1e)))))) (q (q (q (q (q (w 0x5e009800f0b32 0x166400285d70b65 0x12a00ec013001e 0x28b43b0801d0a0e) (w 0x166400980170ed6 0x4400285d7001e 0x2bdc5a98780800b 0xc103802b0f56)) (q (w 0x1eaa007c0050f26 0x463be841d000e 0x2bba009caef0f15 0x143c9802b0052) (w 0xa426a8012802f 0x4e00287930056 0x15c01c81d10185 0x1d84044888b0cf6))) (q (q (w 0x26243be83ed0462 0xac3b78777004e 0x1e042be879902d2 0x143c9800316a6) (w 0x21cc2d180a6803b 0xa6c14e86530dee 0x31402686610cbe 0x13c2fb83810266)) (q (w 0x2d44462805500a6 0x29400287930002 0x1e4a00fc3e50006 0x1e4a011c005046a) (w 0x1d64014c0050476 0x27142098010805f 0x1e4c027802b004a 0x344624011800a)))) (q (q (q (w 0x1e4a018c0050002 0xc43a88005047e 0x8dc00a4033910e 0xd600287510f26) (w 0x5ec5a981770f15 0x1e4c00182070056 0x2d4c0174037800a 0xbe00180170aaa)) (q (w 0x77c01d8013003d 0xbc00fc8870062 0xdc3ac40458f1e 0x560118014806f) (w 0x1552011c03d0aa9 0x143c94017802e 0xf43018b5e807b 0x144438001118a))) (q (q (w 0xf42ba80e6808f 0x12e11887a08093 0x13c015805f11ba 0x11c11e805500a6) (w 0x124354404d807a 0x72024c047009a 0x8c5a986c7058a 0xac024889f0026)) (q (w 0x186c3f98003040e 0xf4023823d0f56 0x8c5a986c6803b 0x1eac3f980030176) (w 0xf4156889f047a 0x11c00e88b90056 0x1eaa011c029003b 0x8c4438031047e))))) (q (q (q (q (w 0x7601e801d02f6 0x14c207801511b9 0xf400e804f00aa 0x1b1c44f87ab006e) (w 0x7420184190836 0x12c01e4015807a 0x14c46e8007110e 0x237401a804f00aa)) (q (w 0x76027805500a6 0x1b1a011cb3d002d 0x8dc3d58af7003e 0x81c01e802b005a) (w 0x16a400a88ad0006 0x105c502402d8596 0x4b409987d10f56 0xf40128027023e))) (q (q (w 0x1b1a012c015115a 0x2b6423188c108ca 0x1dbc00d8071087e 0x54456803d0056) (w 0xb416e86b30df6 0x2624363401b804a 0x1eac00d841707ba 0x5a402b85250072)) (q (w 0xb942a584eb002e 0x1abc358867f0ca6 0x2d44016802505ba 0xac013800103be) (w 0x7401e80050006 0x22b41c087f30026 0x3c43634017802a 0xac01383d507ba)))) (q (q (q (w 0x6e00a88ad007a 0xac01383fd01e1 0x8c4624027807a 0x22b400b88870c0a) (w 0x9c363803d002a 0x2312011c5d7003a 0x22e430c86010002 0x1eaa016c03d000a)) (q (w 0x2c3078069003e 0x22b401e802d0046 0x7401386c7002a 0x2d8437d8be2803f) (w 0x14741728ba70e4a 0x23145a88a47154e 0x40ef80250bee 0x4c01e80050006))) (q (q (w 0x7c00e801b0fe6 0x4e00a88ad0702 0xf411e802f0f55 0x221c00e80270d8e) (w 0x1143d540138026 0x17ac00b8887047a 0x22b429e80130016 0x9c363803d002a)) (q (w 0x105c5af4013803a 0x23140688b530f56 0x1fcc001803d0056 0x7c00e80270d8e) (w 0xe22001c0131172 0xc00088870462 0x1b1a001c03d000a 0x5e00e8027006e)))))))) (q (q (q (w 0x221c00b823d0f55 0x5e01e80050002 0x1aa400782370731 0x5c462805d01a2) (w 0x4c45c80030016 0x1fcc01e802b003e 0x444434003803a 0x5446286050c02)) (q (w 0x10c01e8003113e 0x227c00e803d118a 0x17c5a3400f8006 0xf4001889f0056) (w 0x221c01e823d003a 0x39c002800f0002 0x3c0008887007a 0x5ec0194003800a))) (q (q (w 0xe00180290006 0xc17385671669 0x204601852c800b 0x2052007c00300ee) (w 0x2f9c01d81330676 0x103c04a889f115a 0xfc296841307aa 0x1c006877d001e)) (q (w 0x7dc12d8227110e 0x22f452580590bf2 0xd241a5883313fa 0x2d42d482eb0686) (w 0x118006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,135),(2,121),(3,5704785945),(4,9408979025751315062965),(5,2064508),(6,1148483880039546905),(7,959334893907812373),(8,9408979009256358838297),(12,1153060607593251003),(16,16912416808),(32,1126036807986757758),(44,1148557009912299708),(47,75264081839173659937538200),(49,1967574488935790530401647559155737),(50,9445872500152221278334),(54,12282404984),(223,9335178538109248118957),(315,139103053717600),(344,140201826934967),(347,1139545959749345461),(369,26296534919090384597655577),(370,111225344864155832655814697),(371,1613958),(372,199),(373,1728646),(417,1679494),(420,1794182),(427,117653717458969),(662,120960574455942),(809,3481969),(852,1867876),(867,1753174),(958,1736788),(975,99516339626068),(981,1245208),(998,1121505171081592934),(1000,1277980),(1034,1409068),(1049,1474612),(1064,1490998),(1078,1523770),(1082,102266661511229),(1091,1572928),(1103,1638472),(1116,1966192),(1118,2031736),(1122,2080894),(1194,139104126631980),(1278,1474681),(1317,1148557009912217778),(1336,2048741265551575773503484044935176),(1372,84628386370166254490329113),(1384,17114816570),(1385,74356907868128918665347224),(1391,12148170806),(1407,1785067466335404185729185746173972),(1422,2064469),(1423,990910679573217414),(1433,633902378359595186578265948374),(1437,12148170810),(1444,1867956),(1448,16712130686),(1449,3800421132487614603289),(1497,139103053717532),(1603,2031669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4e525820100b1 0x4c002c0051179 0x221c003877d0a5a 0x165c17580110012) (w 0x19458e40098006 0x18243be8099012e 0x103c6434011918a 0x114c0498b1f1066)) (q (w 0x5600182eb0027 0x5400bc1ff0129 0x4c00b40118022 0x221c003877d05d6) (w 0x4600880030f56 0x1c3be809313f9 0xc02040138f56 0x9dc13f8018802b))) (q (q (w 0x2542b2800b0bfa 0x2b4400a88bd0026 0x4423f88c510da 0x463d580070efa) (w 0x42009c3fd15a5 0x1f44230812715fe 0x2c7c1db80770f3e 0x16a41a182e70692)) (q (w 0x1b1c05285711066 0x22f40008b510026 0x2d4003877d0aca 0xc42882e905d6) (w 0x227c5a987cc8023 0x840bd80110826 0x2d4400986c70b52 0x1df42b288bd0002)))) (q (q (q (w 0xba417580b5000e 0x4c1ab800310a2 0x17c44f8b5105d6 0x840bd856d0d52) (w 0x159445e85a90002 0xba4003877d016a 0x15c4419806d0006 0x6fc45c40118aca)) (q (w 0xb8c0ea81df102a 0x240098bb30d8e 0xadc0368b3b15be 0x1c3be80b505d2) (w 0x2c525859716a2 0x231400682eb0022 0x4e001858d0002 0x2d416582070481))) (q (q (w 0x4462800d02f6 0x255200ac0130b1a 0x1aa432984a705ca 0x1474538866102a6) (w 0x2ccc01d8ab900c6 0xf5420983fd113e 0x116c0998095076e 0x2413b84511766)) (q (w 0x5442882b110ea 0x17e40098833001e 0x23145a88597001a 0xb9c1a4858d0002) (w 0x4400580b505d6 0x1400180070efa 0xe00182e68003 0x8dc3d58001110d))))) (w 0x159c5a488bd0462 0x184a50d52 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h66 h73 h81 h82 h92 h113 h116 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3994,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1320,Z2254,Z3295⟩,⟨⟨Z452,Z4063,Z452,Z452⟩,Z1534,Z2437,Z3512⟩,⟨⟨Z702,Z4141,Z702,Z702⟩,(R Z1760 u66 66),Z2768,Z3776⟩,⟨Z974,Z2028,(R u121 Z3036 121),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1423 92),(R u37 Z2278 37),Z3317⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,Z1558,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3589⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1837,Z2810,Z3829⟩,⟨Z1034,(R u121 Z2102 121),(R u121 Z3143 121),Z3942⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4029,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u92 Z1441 92),Z2344,Z3351⟩,⟨⟨(R Z569 u28 28),Z4100,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1595,(R Z2645 u116 116),Z3653⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),Z2869,Z3879⟩,⟨Z1151,(R (R Z2193 u41 41) u59 59),Z3221,Z3959⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4046,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1503,Z2379,Z3436⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4118,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1659,Z2664,Z3721⟩,⟨Z917,(R u101 Z1938 101),(R u121 Z2944 121),Z3904⟩,⟨Z1201,Z2230,Z3270,Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2258,Z3300⟩,⟨⟨Z456,Z4067,Z456,Z456⟩,Z1541,Z2460,Z3528⟩,⟨⟨(R u7 Z716 7),Z4145,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1773,Z2788,Z3789⟩,⟨Z986,Z2034,(R u121 Z3040 121),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1429 92),(R u101 Z2310 101),Z3322⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,Z1563,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3613⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1844,Z2817,Z3858⟩,⟨Z1058,(R Z2139 u41 41),Z3158,Z3946⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4033,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1447,Z2358,Z3384⟩,⟨⟨(R u92 Z575 92),Z4105,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1603,Z2650,Z3661⟩,⟨(R u1 Z817 1),(R u101 Z1898 101),Z2884,Z3883⟩,⟨(R u71 Z1174 71),Z2217,(R (R Z3234 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1511,Z2388,Z3445⟩,⟨⟨Z659,Z4126,Z659,Z659⟩,(R u101 (R u65 Z1698 65) 101),Z2668,Z3752⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),(R u58 (R u57 Z2949 57) 58),Z3909⟩,⟨Z1221,Z2234,Z3274,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1369 92),Z2262,Z3304⟩,⟨⟨Z482,Z4072,Z482,Z482⟩,Z1545,Z2484,Z3564⟩,⟨⟨(R u71 Z740 71),Z4149,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1799,Z2794,Z3803⟩,⟨(R Z995 u28 28),Z2054,Z3084,Z3933⟩⟩,⟨⟨⟨Z156,Z4020,Z156,Z156⟩,(R u92 Z1433 92),Z2325,Z3327⟩,⟨⟨(R Z540 u73 73),Z4092,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1568,(R (R Z2615 u49 49) u59 59),Z3617⟩,⟨⟨Z776,Z4165,Z776,Z776⟩,(R Z1865 u116 116),Z2833,Z3863⟩,⟨Z1102,Z2161,Z3200,Z3951⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4037,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1476,Z2367,Z3390⟩,⟨⟨(R u92 Z589 92),Z4109,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1616,Z2654,Z3689⟩,⟨Z868,(R u37 Z1906 37),(R Z2907 u116 116),Z3896⟩,⟨Z1189,Z2221,Z3259,Z3967⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1515,Z2408,Z3467⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,Z1724,(R u101 Z2729 101),Z3757⟩,⟨Z940,(R u101 (R u71 Z1997 71) 101),(R u58 (R u57 Z2953 57) 58),Z3914⟩,⟨(R u121 Z1265 121),Z2240,Z3281,Z3985⟩⟩⟩,⟨⟨⟨⟨Z61,Z4008,Z61,Z61⟩,(R u92 Z1375 92),Z2266,Z3308⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4077,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1552,Z2541,Z3575⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1818,Z2802,Z3824⟩,⟨Z1025,Z2060,(R u121 Z3136 121),Z3938⟩⟩,⟨⟨⟨Z160,Z4025,Z160,Z160⟩,(R u92 Z1437 92),Z2333,Z3335⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,Z1580,(R (R Z2641 u113 113) u116 116),Z3632⟩,⟨Z791,(R Z1870 u116 116),Z2855,Z3873⟩,⟨(R u7 Z1135 7),(R Z2168 u122 122),(R Z3209 u122 122),Z3955⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4042,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1499,Z2372,Z3424⟩,⟨⟨Z602,Z4113,Z602,Z602⟩,Z1630,Z2659,Z3708⟩,⟨Z878,(R u101 Z1933 101),(R u121 Z2937 121),Z3900⟩,⟨Z1196,Z2225,Z3266,Z3972⟩⟩,⟨⟨⟨Z441,Z4058,Z441,Z441⟩,Z1530,Z2420,Z3506⟩,⟨⟨Z685,Z4137,Z685,Z685⟩,Z1735,Z2753,Z3761⟩,⟨(R Z966 u81 81),Z2022,(R u121 Z3026 121),Z3920⟩,⟨Z1288,Z2250,Z3291,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3995,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1326 92),Z2255,Z3296⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,Z1535,Z2444,Z3514⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,(R Z1761 u66 66),Z2781,Z3780⟩,⟨Z976,Z2029,(R u121 Z3037 121),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1424 92),(R u37 Z2291 37),Z3318⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,Z1559,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3591⟩,⟨⟨Z768,Z4158,Z768,Z768⟩,Z1839,Z2811,Z3830⟩,⟨Z1041,Z2117,(R u121 Z3144 121),Z3943⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,(R u92 Z1442 92),Z2345,Z3353⟩,⟨⟨(R Z570 u28 28),Z4101,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1597,(R Z2646 u113 113),Z3654⟩,⟨Z809,(R u101 Z1890 101),Z2875,Z3880⟩,⟨(R u71 Z1158 71),(R (R Z2194 u41 41) u59 59),Z3231,Z3960⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4047,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1504,Z2382,Z3437⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4120,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u37 (R u1 Z1666 1) 37),Z2665,Z3722⟩,⟨Z919,(R u101 Z1939 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3905⟩,⟨Z1202,Z2231,Z3271,Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3999,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2259,Z3301⟩,⟨⟨Z458,Z4068,Z458,Z458⟩,Z1542,Z2461,Z3540⟩,⟨⟨(R u7 Z723 7),Z4146,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1787,Z2790,Z3791⟩,⟨(R Z991 u28 28),Z2035,(R u121 Z3041 121),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1430 92),(R u101 Z2311 101),Z3323⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1564,Z2594,Z3614⟩,⟨⟨Z772,Z4162,Z772,Z772⟩,Z1845,Z2821,Z3860⟩,⟨(R (R Z1070 u69 69) u81 81),Z2145,(R Z3182 u61 61),Z3947⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4034,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1469 u25 25) u61 61),Z2361,Z3385⟩,⟨⟨Z583,Z4106,Z583,Z583⟩,Z1606,Z2651,Z3663⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),Z2885,Z3885⟩,⟨(R u71 Z1175 71),Z2218,(R Z3236 u59 59),Z3964⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4051,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1512,Z2389,Z3446⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3753⟩,⟨Z928,(R u37 (R u7 Z1973 7) 37),(R u58 (R u57 Z2950 57) 58),Z3910⟩,⟨Z1227,Z2236,Z3278,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4003,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1372 92),Z2263,Z3305⟩,⟨⟨Z485,Z4074,Z485,Z485⟩,Z1546,Z2485,Z3568⟩,⟨⟨(R u71 Z742 71),Z4150,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1813,Z2796,Z3820⟩,⟨(R Z996 u28 28),Z2055,(R u92 Z3097 92),Z3934⟩⟩,⟨⟨⟨Z157,Z4021,Z157,Z157⟩,(R u92 Z1434 92),Z2329,Z3328⟩,⟨⟨(R Z541 u73 73),Z4093,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1569,(R (R Z2616 u49 49) u59 59),Z3618⟩,⟨⟨Z777,Z4166,Z777,Z777⟩,(R Z1867 u116 116),Z2834,Z3864⟩,⟨(R Z1124 u82 82),(R Z2164 u122 122),(R Z3205 u122 122),Z3952⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1495,Z2368,Z3395⟩,⟨⟨(R u92 Z591 92),Z4110,(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1627 u28 28),Z2656,Z3690⟩,⟨Z875,(R u37 Z1907 37),(R Z2910 u116 116),Z3897⟩,⟨Z1191,Z2222,Z3260,Z3968⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1516,Z2411,Z3469⟩,⟨⟨Z675,Z4134,Z675,Z675⟩,Z1726,(R u101 Z2736 101),Z3758⟩,⟨Z943,(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2954 57) 58),Z3915⟩,⟨(R u121 Z1268 121),Z2241,Z3282,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z1393,Z2268,Z3309⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,Z1553,Z2560,Z3577⟩,⟨⟨(R u71 Z749 71),Z4154,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1825,Z2803,Z3825⟩,⟨Z1028,Z2061,(R u121 Z3137 121),Z3939⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,(R u92 Z1438 92),Z2340,Z3338⟩,⟨⟨Z557,Z4097,Z557,Z557⟩,Z1586,(R (R Z2642 u113 113) u116 116),Z3645⟩,⟨Z803,(R u37 Z1874 37),Z2856,Z3874⟩,⟨(R u7 Z1139 7),(R Z2169 u122 122),(R Z3210 u122 122),Z3956⟩⟩,⟨⟨⟨Z334,Z4043,Z334,Z334⟩,Z1500,Z2374,Z3432⟩,⟨⟨Z605,Z4114,Z605,Z605⟩,(R Z1631 u28 28),Z2660,Z3715⟩,⟨Z879,(R u101 Z1934 101),(R u121 Z2938 121),Z3901⟩,⟨Z1197,Z2227,Z3267,Z3973⟩⟩,⟨⟨⟨Z443,Z4060,Z443,Z443⟩,Z1531,Z2430,Z3508⟩,⟨⟨Z690,Z4138,Z690,Z690⟩,Z1749,Z2754,Z3762⟩,⟨Z970,Z2023,(R u121 Z3027 121),Z3921⟩,⟨Z1305,Z2251,Z3292,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1339 u82 82) u122 122),Z2256,Z3297⟩,⟨⟨Z454,Z4065,Z454,Z454⟩,Z1536,Z2457,Z3524⟩,⟨⟨(R u7 Z707 7),Z4143,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1763 u66 66),Z2783,Z3784⟩,⟨Z977,Z2030,(R u121 Z3038 121),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1426 92),(R u101 Z2304 101),Z3319⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1560,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3596⟩,⟨⟨Z769,Z4159,Z769,Z769⟩,Z1842,Z2813,Z3831⟩,⟨(R Z1046 u5 5),Z2135,(R u121 Z3149 121),Z3944⟩⟩,⟨⟨⟨Z261,Z4031,Z261,Z261⟩,(R u92 Z1443 92),Z2354,Z3372⟩,⟨⟨(R Z571 u28 28),Z4102,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1598,Z2648,Z3656⟩,⟨Z810,(R u101 Z1891 101),Z2881,Z3881⟩,⟨(R u71 Z1163 71),(R Z2195 u59 59),(R (R Z3232 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z360,Z4048,Z360,Z360⟩,Z1506,Z2383,Z3439⟩,⟨⟨Z652,Z4122,Z652,Z652⟩,(R u37 (R u1 Z1672 1) 37),Z2666,Z3724⟩,⟨Z922,(R u101 Z1941 101),(R u58 (R u57 Z2947 57) 58),Z3906⟩,⟨Z1205,Z2232,Z3272,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2260,Z3302⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,Z1543,Z2464,Z3545⟩,⟨⟨Z728,Z4147,Z728,Z728⟩,Z1788,Z2792,Z3792⟩,⟨(R Z992 u28 28),Z2048,Z3052,Z3931⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R u92 Z1431 92),(R u101 Z2313 101),Z3324⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,Z1565,Z2601,Z3615⟩,⟨⟨Z774,Z4163,Z774,Z774⟩,Z1849,Z2824,Z3861⟩,⟨(R (R Z1072 u69 69) u81 81),Z2152,Z3198,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4035,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1470 u25 25) u61 61),Z2365,Z3386⟩,⟨⟨(R u92 Z584 92),Z4107,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1610,Z2652,Z3666⟩,⟨Z865,(R u101 Z1901 101),Z2887,Z3886⟩,⟨Z1182,Z2219,Z3245,Z3965⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1513,Z2392,Z3449⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,Z1712,(R u37 Z2716 37),Z3754⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),(R u58 (R u57 Z2951 57) 58),Z3912⟩,⟨Z1229,Z2238,Z3279,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1373 92),Z2264,Z3306⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4075,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1547,Z2486,Z3572⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1814,Z2797,Z3822⟩,⟨(R (R Z1019 u82 82) u116 116),Z2056,(R (R Z3099 u116 116) u122 122),Z3935⟩⟩,⟨⟨⟨Z158,Z4022,Z158,Z158⟩,(R u92 Z1435 92),Z2330,Z3330⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,Z1571,(R (R Z2618 u49 49) u59 59),Z3619⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,(R Z1868 u116 116),Z2837,Z3866⟩,⟨(R Z1127 u82 82),(R Z2166 u122 122),(R Z3206 u122 122),Z3953⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4039,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1496,Z2369,Z3397⟩,⟨⟨Z594,Z4111,Z594,Z594⟩,(R Z1628 u28 28),Z2657,Z3696⟩,⟨Z876,(R u37 Z1909 37),(R Z2911 u116 116),Z3898⟩,⟨Z1193,Z2223,Z3263,Z3969⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1519,Z2414,Z3501⟩,⟨⟨Z678,Z4135,Z678,Z678⟩,Z1727,(R u101 Z2742 101),Z3759⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2955 57) 58),Z3916⟩,⟨(R u121 Z1274 121),Z2242,Z3283,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1421 92),Z2269,Z3314⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,Z1554,(R Z2564 u49 49),Z3578⟩,⟨⟨(R u71 Z751 71),Z4155,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1830,Z2806,Z3826⟩,⟨Z1030,(R u121 Z2093 121),(R u121 Z3138 121),Z3940⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,(R u92 Z1439 92),Z2342,Z3339⟩,⟨⟨Z564,Z4098,Z564,Z564⟩,Z1592,(R (R Z2643 u113 113) u116 116),Z3651⟩,⟨Z805,(R u37 Z1875 37),Z2859,Z3875⟩,⟨(R u7 Z1145 7),Z2170,Z3211,Z3957⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1501,Z2375,Z3433⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1632 u28 28),Z2662,Z3716⟩,⟨Z880,(R u101 Z1936 101),(R u121 Z2940 121),Z3902⟩,⟨Z1199,Z2228,Z3268,Z3974⟩⟩,⟨⟨⟨Z444,Z4061,Z444,Z444⟩,Z1532,Z2432,Z3509⟩,⟨⟨Z697,Z4139,Z697,Z697⟩,Z1752,Z2764,Z3763⟩,⟨Z971,Z2025,(R u121 Z3028 121),Z3922⟩,⟨(R (R Z1309 u25 25) u28 28),Z2252,Z3293,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1341,Z2257,Z3298⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,Z1539,Z2458,Z3527⟩,⟨⟨(R u7 Z710 7),Z4144,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1765,Z2784,Z3787⟩,⟨Z982,Z2031,(R u121 Z3039 121),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1427 92),(R u101 Z2307 101),Z3321⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,Z1562,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3602⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,Z1843,Z2815,Z3854⟩,⟨Z1051,(R u58 Z2136 58),(R u121 Z3150 121),Z3945⟩⟩,⟨⟨⟨Z264,Z4032,Z264,Z264⟩,(R u92 Z1446 92),Z2356,Z3382⟩,⟨⟨(R Z572 u28 28),Z4103,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1600,Z2649,Z3658⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),Z2883,Z3882⟩,⟨(R u71 Z1167 71),Z2201,(R (R Z3233 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4049,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1508,Z2385,Z3443⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,(R u101 (R u65 Z1692 65) 101),Z2667,Z3746⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),(R u58 (R u57 Z2948 57) 58),Z3908⟩,⟨Z1215,Z2233,Z3273,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1366 u28 28) u59 59),Z2261,Z3303⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,Z1544,Z2482,Z3550⟩,⟨⟨(R u71 Z739 71),Z4148,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1791,Z2793,Z3794⟩,⟨(R Z994 u28 28),Z2051,(R (R Z3077 u28 28) u59 59),Z3932⟩⟩,⟨⟨⟨Z155,Z4019,Z155,Z155⟩,(R u92 Z1432 92),(R u101 Z2317 101),Z3325⟩,⟨⟨Z538,Z4091,Z538,Z538⟩,Z1566,Z2613,Z3616⟩,⟨⟨Z775,Z4164,Z775,Z775⟩,Z1855,Z2829,Z3862⟩,⟨Z1076,Z2154,Z3199,Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4036,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1473 u25 25) u61 61),Z2366,Z3388⟩,⟨⟨(R u92 Z588 92),Z4108,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1615,Z2653,Z3670⟩,⟨Z866,(R u101 (R Z1904 u69 69) 101),(R Z2906 u116 116),Z3895⟩,⟨Z1187,Z2220,Z3258,Z3966⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1514,Z2404,Z3452⟩,⟨⟨Z670,Z4132,Z670,Z670⟩,Z1723,(R (R Z2722 u49 49) u61 61),Z3756⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),(R u58 (R u57 Z2952 57) 58),Z3913⟩,⟨Z1233,Z2239,Z3280,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1374 92),Z2265,Z3307⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4076,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1550,Z2487,Z3574⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1817,Z2799,Z3823⟩,⟨Z1023,Z2059,(R u121 Z3132 121),Z3936⟩⟩,⟨⟨⟨Z159,Z4023,Z159,Z159⟩,(R u92 Z1436 92),Z2332,Z3333⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1572,(R Z2619 u59 59),Z3620⟩,⟨Z779,(R Z1869 u116 116),Z2843,Z3868⟩,⟨(R Z1128 u82 82),(R Z2167 u122 122),(R Z3207 u122 122),Z3954⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1498,Z2371,Z3412⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,(R Z1629 u28 28),Z2658,Z3707⟩,⟨Z877,(R u101 Z1932 101),(R u121 Z2935 121),Z3899⟩,⟨Z1195,Z2224,Z3264,Z3971⟩⟩,⟨⟨⟨Z440,Z4057,Z440,Z440⟩,Z1525,Z2418,Z3503⟩,⟨⟨Z684,Z4136,Z684,Z684⟩,Z1734,(R Z2748 u113 113),Z3760⟩,⟨(R Z964 u81 81),Z2011,(R u58 (R u57 Z2956 57) 58),Z3919⟩,⟨(R (R Z1282 u73 73) u81 81),Z2243,Z3284,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1422 92),Z2271,Z3315⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,Z1557,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3579⟩,⟨⟨Z758,Z4156,Z758,Z758⟩,Z1831,Z2808,Z3828⟩,⟨Z1032,(R u121 Z2096 121),(R u121 Z3142 121),Z3941⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,(R u92 Z1440 92),Z2343,Z3341⟩,⟨⟨(R Z567 u28 28),Z4099,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1594,(R (R Z2644 u113 113) u116 116),Z3652⟩,⟨Z807,(R u37 Z1883 37),Z2862,Z3878⟩,⟨(R u7 Z1148 7),(R (R Z2191 u41 41) u59 59),Z3220,Z3958⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1502,Z2377,Z3434⟩,⟨⟨Z635,Z4116,Z635,Z635⟩,(R u92 Z1633 92),Z2663,Z3719⟩,⟨Z882,(R u101 Z1937 101),(R u121 Z2941 121),Z3903⟩,⟨Z1200,Z2229,Z3269,Z3975⟩⟩,⟨⟨⟨Z451,Z4062,Z451,Z451⟩,Z1533,Z2435,Z3510⟩,⟨⟨Z701,Z4140,Z701,Z701⟩,Z1755,Z2766,Z3764⟩,⟨Z973,Z2026,(R u121 Z3029 121),Z3923⟩,⟨(R u92 Z1317 92),Z2253,Z3294,Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
