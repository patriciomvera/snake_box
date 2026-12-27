import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2021784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138551887888456) (lf 286739) (lf 286739)) (lf 10994736881380318601250) (lf 48933972287513) (lf 3326245)) (node (lf 1695903) (lf 450601) (lf 9445746397716005191888) (lf 3408231)) (node (lf 88520954929301) (lf 1613893) (lf 7449960491) (lf 15436144742)) (node (lf 1335331) (lf 14832738501) (lf 974951) (lf 126455380754476))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 8707709974640019669132) (lf 136904298930329) (lf 3350935)) (node (lf 1812127763) (lf 104466222637210) (lf 13134568226422339960868) (lf 3252619)) (node (lf 10404369013426501148690) (lf 1630279) (lf 139104127639725) (lf 116558433779736)) (node (lf 55528894341157) (lf 6510223433) (lf 1007707) (lf 138550545711156))) (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 53332555702301) (lf 3244363)) (node (lf 99516071190675) (lf 139100906021045) (lf 1908841) (lf 3383707)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 7449747505) (lf 117658213859356)) (node (lf 125905424130181) (lf 12544200349672429731908) (lf 17249042680) (lf 13893058618))) (node (node (lf 24740957921293) (lf 3959873587) (lf 6510338079) (lf 3277149)) (node (lf 100615582834835) (lf 105015911309471) (lf 8121032777) (lf 12483354682)) (node (lf 2214846493) (lf 1925325) (lf 679987) (lf 117659019165736)) (node (lf 8486322024707362447494) (lf 122060287959190) (lf 3227913) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 14362992726) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 123709622509769) (lf 3522857)) (node (lf 5436088337) (lf 434201) (lf 9445746397715736690848) (lf 3539303)) (node (lf 119307280507017) (lf 46734143692805) (lf 130857723322538) (lf 16912539772)) (node (lf 6644129827) (lf 663631) (lf 2039929) (lf 102266661453876))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 6107586587) (lf 3522881)) (node (lf 10403111059) (lf 1548349) (lf 108203214782563847118798918) (lf 3449251)) (node (lf 120409073885339) (lf 127008023060679) (lf 1957999) (lf 126454038577176)) (node (lf 88255274378863047984037892) (lf 101553310987325458780586000) (lf 1711436586065690684) (lf 109963377180726))) (node (node (lf 84122371432581) (lf 3288702993) (lf 105181121531399715726917660) (lf 3375445)) (node (lf 99516339658901) (lf 139100905971885) (lf 8121032807) (lf 3506559)) (node (lf 2214846487) (lf 128106595147913) (lf 1657385143260282928) (lf 136349911810076)) (node (lf 8412526040113556504708) (lf 12544200349672429617172) (lf 3227907) (lf 125356808634426))) (node (node (lf 9887797121270329483268) (lf 103915996881045) (lf 123710025162911) (lf 3408225)) (node (lf 118209782161559) (lf 4228358177) (lf 136904835915977) (lf 13422878792)) (node (lf 6509830173) (lf 1925339) (lf 2040021) (lf 136350717116456)) (node (lf 89464347790445215167578120) (lf 53332287348821) (lf 3260687) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 15435874383) (lf 1335443) (lf 1335443)) (lf 59926403964965) (lf 119311441666201) (lf 3522863)) (node (lf 14026940553) (lf 335897) (lf 7181492323) (lf 3441009)) (node (lf 972865490711134356) (lf 97926090784102505085681668) (lf 59930565189677) (lf 98966247473176)) (node (lf 93469629776035) (lf 1712335) (lf 17249018073) (lf 12080242740))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 53332555817045) (lf 3227975)) (node (lf 46731190509587) (lf 4094074925) (lf 108203214782563297027211302) (lf 3375485)) (node (lf 1286173) (lf 1646665) (lf 909359) (lf 94568469331996)) (node (lf 99517413499043) (lf 5839167571) (lf 1153060608667254972) (lf 117659958689846))) (node (node (lf 110511187370117) (lf 401425) (lf 139103322218709) (lf 3490133)) (node (lf 117110136316053) (lf 516155) (lf 66527500754985) (lf 10470088732)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 974947) (lf 100066832859176)) (node (lf 127004935774371) (lf 103367511432038939215151174) (lf 3293443) (lf 13423370312))) (node (node (lf 95118293049477) (lf 1499191) (lf 53332690018385) (lf 3514795)) (node (lf 7895918115861830975622) (lf 499745) (lf 136904835899561) (lf 14228185172)) (node (lf 88521357631641) (lf 5436448781) (lf 2072757) (lf 102266124582956)) (node (lf 1044928033423917192) (lf 53332287348809) (lf 3277079) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 16913129596) (lf 1089541) (lf 1089541)) (lf 130303739076749) (lf 119311307448473) (lf 3277113)) (node (lf 7674638256168252833928) (lf 1531963) (lf 13134568226422340206660) (lf 3359091)) (node (lf 1269787) (lf 125907571875973) (lf 8389500973) (lf 13087473688)) (node (lf 55528894275619) (lf 1712209) (lf 8389615723) (lf 123157382692916))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (lf 12819226795) (lf 53332555767885) (lf 3424585)) (node (lf 46732801187861) (lf 8389107757) (lf 1071984270166769830) (lf 3473789)) (node (lf 103914386186389) (lf 57729796874309) (lf 131407344681134) (lf 13087506460)) (node (lf 95119098552453) (lf 5839151123) (lf 1720442135784570942) (lf 136351656640566))) (node (node (lf 110512261177481) (lf 97318457376912) (lf 1826911) (lf 3424599)) (node (lf 7822230220957885309060) (lf 4228341815) (lf 7047258153) (lf 12080021511)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 1007699) (lf 109962437656616)) (node (lf 100617059360931) (lf 119311441649815) (lf 3449251) (lf 14228676692))) (node (node (lf 1302673) (lf 12752183462) (lf 12986944728738332016672) (lf 3424613)) (node (lf 1677910037) (lf 581699) (lf 1049465172316979368) (lf 15033491552)) (node (lf 123705863938201) (lf 7315628109) (lf 1135043460841767092) (lf 116559775957036)) (node (lf 32438747504683) (lf 53332287332425) (lf 3522845) (lf 123158724870216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218878664867) (lf 66526426865689) (lf 3211559)) (node (lf 927837191354318982) (lf 450585) (lf 8302034753247350751392) (lf 3424615)) (node (lf 84122774184073) (lf 46734412161093) (lf 7181459499) (lf 16643981319)) (node (lf 2617548835) (lf 13758931085) (lf 974935) (lf 136350985551916))) (node (node (node (lf 11074084997) (lf 136353669906516) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 136903761928345) (lf 3375425)) (node (lf 3422773267) (lf 855787295844155546) (lf 1062977070777794724) (lf 3375481)) (node (lf 87421711769747) (lf 56630687899719) (lf 130307497500845) (lf 117657945423896)) (node (lf 55528357404677) (lf 53331750363153) (lf 1007675) (lf 102266795671606))) (node (node (node (lf 1630343) (lf 138555109113976) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 68725987057693) (lf 3260747)) (node (lf 117108257235091) (lf 103916399599773) (lf 7047274597) (lf 3408255)) (node (lf 8117414157133615890572) (lf 110514274869385) (lf 7315529777) (lf 123155772080156)) (node (lf 99517413499013) (lf 12544200349672429731860) (lf 17249042656) (lf 116560715481146))) (node (node (lf 24740957888517) (lf 1482805) (lf 6376087639) (lf 3318163)) (node (lf 118207768879251) (lf 105015844126878) (lf 7047028777) (lf 1597447)) (node (lf 6509830175) (lf 1925327) (lf 13651140118577370775602) (lf 123156577386536)) (node (lf 8486322024707295297670) (lf 118761685827734) (lf 3195149) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 136904298930391) (lf 3195179)) (node (lf 9731940489) (lf 991285) (lf 6913040483) (lf 3285391)) (node (lf 88520954912905) (lf 55530236715013) (lf 1941613) (lf 85772107743256)) (node (lf 87650737709102135901454371) (lf 647239) (lf 8121032793) (lf 12080144436))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 14832853147) (lf 3547567)) (node (lf 84672462880915) (lf 4094124085) (lf 108203214782563847118798886) (lf 3473785)) (node (lf 102815008776339) (lf 7896134315035445444742) (lf 7449960551) (lf 136349643374616)) (node (lf 95119098552483) (lf 123709085556881) (lf 1711436586065559612) (lf 12214460470))) (node (node (lf 92918464454789) (lf 401453) (lf 123709890978005) (lf 3391829)) (node (lf 117108525703317) (lf 1135011022429847708) (lf 7047274569) (lf 3539327)) (node (lf 4228112411) (lf 128107668971721) (lf 1657385142991847472) (lf 138548935098396)) (node (lf 1368103) (lf 990910679573102740) (lf 3252619) (lf 126456320278586))) (node (node (lf 86321394720901) (lf 12685058213) (lf 1008928926708908190) (lf 3440993)) (node (lf 100615985488019) (lf 516145) (lf 136904835915945) (lf 1105999)) (node (lf 6509830169) (lf 1053962173398220994) (lf 2039989) (lf 138549740404776)) (node (lf 92919941079177) (lf 48934106603593) (lf 3326223) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 136903762043033) (lf 3375413)) (node (lf 11879587985) (lf 991273) (lf 6913024035) (lf 3457393)) (node (lf 972861642219094152) (lf 97926681079912863791333380) (lf 8389501029) (lf 100065759117336)) (node (lf 1351717) (lf 1695943) (lf 16712016089) (lf 13893009460))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 68725987057755) (lf 3342663)) (node (lf 46732801122323) (lf 4094074909) (lf 128108608413863) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 44535120453701) (lf 7449960551) (lf 98966515908636)) (node (lf 125905692565667) (lf 6107603027) (lf 8255299679) (lf 123157516910646))) (node (node (lf 110512261111941) (lf 97318524526761) (lf 123709890928797) (lf 3539285)) (node (lf 99516339626117) (lf 516151) (lf 57731273269289) (lf 11274616839)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 974931) (lf 102265856147496)) (node (lf 100617059377319) (lf 103367511432038939215151126) (lf 3326211) (lf 1597519))) (node (node (lf 112711552966797) (lf 93696104730988573316399126) (lf 53332690018337) (lf 3539297)) (node (lf 7896026205551422750854) (lf 1441185969645944864) (lf 128108474212521) (lf 14362001415)) (node (lf 123705863954589) (lf 6241755205) (lf 1876181) (lf 13087637548)) (node (lf 1044931881915957384) (lf 66526963769431) (lf 3326231) (lf 13422420040)))) (node (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (lf 6936768500368374268044) (lf 136903762026649) (lf 3359035)) (node (lf 1204243) (lf 94905178124558541550665770) (lf 13134568226422340206628) (lf 3391859)) (node (lf 32437673631771) (lf 8412634141899923931268) (lf 68726792429645) (lf 109961363914776)) (node (lf 55528357437477) (lf 53331750395977) (lf 8389615707) (lf 125356405981236))) (node (node (node (lf 581639) (lf 136354743648356) (lf 581639) (lf 581639)) (lf 16040452267) (lf 68725987057749) (lf 3457353)) (node (lf 46732801122309) (lf 8389107741) (lf 127558852591782) (lf 3506557)) (node (lf 121506572230805) (lf 99135754527527676485877828) (lf 131407076245678) (lf 109961632350236)) (node (lf 125905692598437) (lf 1744981) (lf 1720442135784439870) (lf 138550679928886))) (node (node (lf 110512261243017) (lf 3959857203) (lf 53332690034775) (lf 3473751)) (node (lf 1237015) (lf 4228309039) (lf 66527500738633) (lf 12080701492)) (node (lf 12819095703) (lf 1695949) (lf 1007667) (lf 11274936360)) (node (lf 127005875298467) (lf 122609976533143) (lf 3514795) (lf 14362001475))) (node (node (lf 1433745) (lf 12752183446) (lf 12986944727638820388896) (lf 3457381)) (node (lf 2214797335) (lf 680003) (lf 1117020815994978472) (lf 15301640199)) (node (lf 123705863938193) (lf 7315496973) (lf 991351) (lf 117659287601196)) (node (lf 58826892337187) (lf 66526963769429) (lf 3211553) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 14228774996) (lf 1106053) (lf 1106053)) (lf 102816082665643) (lf 53332287234073) (lf 3227943)) (node (lf 1187857) (lf 991287) (lf 9445746397716005191840) (lf 3457383)) (node (lf 119307280507029) (lf 55530505183301) (lf 16040960235) (lf 16644104312)) (node (lf 2886000675) (lf 15906611405) (lf 974903) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 9150593986187843240136) (lf 3408193)) (node (lf 10134659219) (lf 103366643761306) (lf 1892455) (lf 3408249)) (node (lf 102815008792731) (lf 98530627489893313900199942) (lf 139104127393965) (lf 123155503644696)) (node (lf 55528894275589) (lf 5436416017) (lf 2072701) (lf 12214362166))) (node (node (lf 1122313) (lf 401455) (lf 68725718556749) (lf 3342667)) (node (lf 99516339626131) (lf 139100906021021) (lf 66527500755045) (lf 3441023)) (node (lf 1302559) (lf 128107668906183) (lf 1657385143260479568) (lf 125354795368476)) (node (lf 125905692565637) (lf 12544182333624451366932) (lf 17249009888) (lf 117660227125306))) (node (node (lf 42333143932933) (lf 3557072917) (lf 6376054815) (lf 3342687)) (node (lf 100615985504407) (lf 105015575691422) (lf 66527500509225) (lf 1105987)) (node (lf 2214830097) (lf 1794243) (lf 2072825) (lf 125355600674856)) (node (lf 1384489) (lf 122060220711062) (lf 3211535) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 123709622509721) (lf 3457325)) (node (lf 10805715081) (lf 3557105689) (lf 7181475939) (lf 3375473)) (node (lf 119307280490633) (lf 55531042086981) (lf 8389501035) (lf 92369177608216)) (node (lf 11208532131) (lf 778319) (lf 1693419988264484952) (lf 13087703092))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122169894) (lf 14967070875) (lf 3227973)) (node (lf 1220629) (lf 4094124077) (lf 108203214755541699262988326) (lf 3506553)) (node (lf 981871590655615122) (lf 8486430125394151096454) (lf 909419) (lf 138548666662936)) (node (lf 99517145063587) (lf 123709085524113) (lf 14020088513050138345532) (lf 13893025846))) (node (node (lf 110510650499205) (lf 3288670225) (lf 139103053766813) (lf 3424597)) (node (lf 99516071190661) (lf 1135011022027194524) (lf 7047274537) (lf 10200743943)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 1657384043480219696) (lf 94569274638376)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3260675) (lf 136351925076026))) (node (node (lf 95117487743109) (lf 12148056213) (lf 1004422578034032798) (lf 3473761)) (node (lf 118209782145171) (lf 516129) (lf 128108608430249) (lf 1695879)) (node (lf 6509830161) (lf 5436448837) (lf 2072805) (lf 98967589650476)) (node (lf 792726454291169416) (lf 66526426882133) (lf 3277077) (lf 16644595832)))) (node (node (node (node (lf 1597603) (lf 16643981391) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 123709622493337) (lf 3522869)) (node (lf 14027071633) (lf 991257) (lf 1876069) (lf 3482023)) (node (lf 972865490711134344) (lf 125908377215173) (lf 7315693613) (lf 102264782405656)) (node (lf 55528088969251) (lf 1827023) (lf 140754200363224) (lf 116560312827956))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 16040468655) (lf 53332555816989) (lf 3375433)) (node (lf 46732801155093) (lf 8389107765) (lf 130857454854342) (lf 3416479)) (node (lf 85837127663781805736230924) (lf 57729796874311) (lf 7449927727) (lf 100066027552796)) (node (lf 125906229436579) (lf 5704933395) (lf 7449862207) (lf 125356540198966))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 139103053652125) (lf 3359063)) (node (lf 7822230220957885309074) (lf 516143) (lf 8121032805) (lf 11275395112)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 974899) (lf 11274838056)) (node (lf 127005338443943) (lf 103367511405016791359471638) (lf 3350935) (lf 1695939))) (node (node (lf 918828892453732493) (lf 105015642742935) (lf 12986944728738600517712) (lf 3375461)) (node (lf 1253401) (lf 1597507) (lf 136904835670185) (lf 14362402902)) (node (lf 123705863954585) (lf 7315497029) (lf 1876149) (lf 109962706092076)) (node (lf 1044931881915941000) (lf 53332287348761) (lf 3195163) (lf 116561655005256)))) (node (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 8707655931444491223180) (lf 136904298930377) (lf 3440955)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3424627)) (node (lf 50029725442067) (lf 8412670170696942895236) (lf 68726792429613) (lf 10201194520)) (node (lf 55528894308389) (lf 5436448841) (lf 8389615675) (lf 126455917625396))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 53332555767837) (lf 3490121)) (node (lf 83417800140907063963435012) (lf 103916399665325) (lf 1071984270166769830) (lf 3539325)) (node (lf 6936696433977169445004) (lf 99135754491495030974873608) (lf 7449976913) (lf 13892812828)) (node (lf 99517145063557) (lf 46734814781461) (lf 1720442135247568958) (lf 13087752250))) (node (node (lf 7379454313395251101828) (lf 3557187619) (lf 6510338139) (lf 3490135)) (node (lf 84022336846697872777953286) (lf 4228309023) (lf 66527500738601) (lf 12214255623)) (node (lf 14966841503) (lf 1679555) (lf 811091) (lf 13892911144)) (node (lf 127005875364007) (lf 122060287959238) (lf 3547567) (lf 14362894422))) (node (node (lf 1695889) (lf 12282282134) (lf 141302345490641) (lf 3506533)) (node (lf 2214797333) (lf 1614019) (lf 7315742763) (lf 15301927012)) (node (lf 123705863905425) (lf 14027432133) (lf 8121147495) (lf 123156845821996)) (node (lf 58827831877675) (lf 53332287332377) (lf 3359011) (lf 126457259802696))))) (node (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 119311441764505) (lf 3326247)) (node (lf 3288473613) (lf 434217) (lf 9445746397716005126304) (lf 3506535)) (node (lf 119307817394327) (lf 55531042054213) (lf 16040943787) (lf 16912449543)) (node (lf 3422904355) (lf 8707854109071898083468) (lf 7986798679) (lf 100067638165556))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 6376104027) (lf 3506497)) (node (lf 10403094675) (lf 104466155389082) (lf 61029942616135) (lf 3424633)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 1135037413930598604) (lf 125354526933016)) (node (lf 88253503491431971867082756) (lf 6510223377) (lf 1711436586065690716) (lf 13087719478))) (node (node (lf 79790579942186610048679940) (lf 3288703017) (lf 68725718556701) (lf 3244369)) (node (lf 86321931657349) (lf 103915996946589) (lf 57731273498697) (lf 3473791)) (node (lf 2214846491) (lf 119310502125705) (lf 1657385143260479536) (lf 126454307012636)) (node (lf 125906229436549) (lf 12544200348022960848916) (lf 3195139) (lf 123157785346106))) (node (node (lf 42334217805837) (lf 11363464594523139899412) (lf 105784551419033653416149022) (lf 3375457)) (node (lf 118208171548823) (lf 516157) (lf 128108608659625) (lf 13422362631)) (node (lf 53328528777233) (lf 1925315) (lf 2040037) (lf 126455112319016)) (node (lf 7046832169) (lf 1777753) (lf 3244303) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 15302516836) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 136903762043081) (lf 3522861)) (node (lf 11879456905) (lf 8120606761) (lf 6778806307) (lf 3408241)) (node (lf 720660063086346376) (lf 55531042021381) (lf 68726792478821) (lf 94568200896536)) (node (lf 11476983971) (lf 909391) (lf 17249018089) (lf 109963242962996))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 11879702699) (lf 1810525) (lf 3211591)) (node (lf 46730922074131) (lf 8389107771) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 909415) (lf 92369446043676)) (node (lf 125905424130211) (lf 1008921229322190992) (lf 1711436585126035516) (lf 116560447045686))) (node (node (lf 92919001325701) (lf 401449) (lf 123709890928845) (lf 3473749)) (node (lf 117108257235077) (lf 1564735) (lf 66527500755017) (lf 10201653272)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 1007735) (lf 98967321215016)) (node (lf 100616656707747) (lf 52232775721031) (lf 3285391) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 1843297) (lf 3490145)) (node (lf 118209782210711) (lf 499761) (lf 136904835899593) (lf 14227767303)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 2072789) (lf 100067101294636)) (node (lf 1044931881915957412) (lf 48934106603545) (lf 3211543) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 16644694136) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915728511147) (lf 136903762026697) (lf 3359031)) (node (lf 14027202705) (lf 11511308763640348606488) (lf 57731139018789) (lf 3506545)) (node (lf 972865490711117960) (lf 117111478853765) (lf 8389501005) (lf 10201096216)) (node (lf 55528357404707) (lf 1958095) (lf 1024123) (lf 117659824472116))) (node (node (node (lf 188423) (lf 138553498501216) (lf 188423) (lf 188423)) (lf 11745452199) (lf 68725718605909) (lf 3408201)) (node (lf 46731190509573) (lf 4094009373) (lf 130857454854310) (lf 3441021)) (node (lf 86322065875085) (lf 48933703852101) (lf 131407411994799) (lf 102265050841116)) (node (lf 99517413531813) (lf 6107619411) (lf 1720442135784570974) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 97318457409680) (lf 9298167940976811344076) (lf 3408215)) (node (lf 7822230220957683957892) (lf 516127) (lf 7047258185) (lf 11543830572)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 1007715) (lf 13087604776)) (node (lf 127005875314855) (lf 103367511432038939215052822) (lf 3416479) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 12986944728738600517664) (lf 3391845)) (node (lf 13745439023113) (lf 565315) (lf 1117020816129425608) (lf 15033171975)) (node (lf 88521223381137) (lf 5167947789) (lf 1745077) (lf 13892943916)) (node (lf 1400875) (lf 66526426882121) (lf 3326235) (lf 117661166649416)))) (node (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488486540) (lf 123709622395033) (lf 3522875)) (node (lf 1812111379) (lf 104466222637226) (lf 13134568224772871192612) (lf 3506547)) (node (lf 10404368998033204142098) (lf 8412670172895966150788) (lf 130307900350637) (lf 13892780056)) (node (lf 55528088969221) (lf 6510223437) (lf 1007723) (lf 136351522422836))) (node (node (node (lf 1237127) (lf 136354877866086) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 68725987057741) (lf 3195211)) (node (lf 86321931657363) (lf 103916399665309) (lf 130857387475110) (lf 3359103)) (node (lf 8117288054694580748428) (lf 99135754527523827993837576) (lf 7449976881) (lf 116558702215196)) (node (lf 125906229469349) (lf 48933972254741) (lf 1720439936224313406) (lf 109963645616186))) (node (node (lf 1155085) (lf 3557187603) (lf 6510338135) (lf 3539287)) (node (lf 87421443301523) (lf 105015911309487) (lf 57731139051561) (lf 12214919222)) (node (lf 1318945) (lf 1794253) (lf 811059) (lf 116559507521576)) (node (lf 8486285992611741450374) (lf 999917878962077846) (lf 3383707) (lf 15033172035))) (node (node (lf 1433759) (lf 450613) (lf 141302345375905) (lf 3359079)) (node (lf 1677893641) (lf 1630403) (lf 7449960547) (lf 15435874311)) (node (lf 1008894837821505680) (lf 15906513101) (lf 8121147479) (lf 125355869110316)) (node (lf 10994736874783114616866) (lf 66526426865737) (lf 3309861) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p2021784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c11d437d916a0df248ac419122d243e262890e8a0b0bfc282447f812a11fa44dc05b1135215e26d8856839b00e40e640dd806e0372189c2f70625119e1c6846686230bdc1884047806a011a193c03b064d0c9601d832487530e241d443af872e245202ec03d00b90e461c883ae81e300fc07840f3807e03ca328c2370ca1078602081e083bf01040ef41e38082078a429c97510a511ae1ca846a86370bf418d431d85fa0c7229cc3970a7114ee1cb853a88db0e54236432f85fe0cba195c2ff06550cb617f832c82b30e540ac49998a5e122c2554997865212d22f4c5e900ed2436001890d0bdd171e2e38002932b012c0f6461f8c56187a30dc6c10c3522be04988ae932703b413d49918c9616324c7c2550105219e3608866931b081c14f498b91021a8a353c241010510b635385970859100e1f684030e4503be077827a931306e40f64943928616aa1efc0e907bd261e0418985807e010413b498382f6169a4c0c57d099216324bfc12d054125f62328463112925ee23a833307a125e62cb85aa8bd31a2c2f4497787f6100c392497587f60fb441349738f8e117c3e2431f85fa0c7a4b2c965063e0d5a4b8c0df02210ef62ae83bd093925be07183e092db0ec41e148c5872e0e4c25e46b3918a1aca46cc27b04f2039446c496b81c2043a4b4c2cf0a5216e24b3c05b022921de06d83d289cb14a443b44d189a21394267876692cb0bf417f834c89a31d6426887fc92c70eb4244496181d204524afc6550d45026602a80988c971a9c35286a90d6a1adc325895d8b5615641e0495b87620f52216c42d0b5525660d582070435255e0d581d1040e064222dc3b708b60f424aac5970b75254e0378952920b23f4482895382ee050a316c6a10c5925462bf84d50b19178635085e0929f108c27a865980b60d5a2ecc4770bb21962322c40b07c10d6632283588bf309f413d823d0bf10d1e1f0834707c925364a388ff0b55252e1d883eb060e0f1445984989293108c27a805b06a5251e21d83c2928b15641e1492d860e24b24a1c8ff078525062d4888b0a9924fe19184ac927b19ec24c48bb8b4e19ee45d867a9277144c2d445e58bca01da49cc323126f122c25449358c520bca499c1d704f124c61d0847a925f03b413e46418c820d62496c48b093124ae07483e292530c1c26b84a0825f02a409749278172249621e892387f2248a454c3071151248e18383c892430b3c13c491f81d209ea321c1cf04f1173e1ac85cf0c8504be0aa812e90d305d4434491d81d209f246fc59d05b2161446f85a88cab1b0432a491b89aa144c2c6817b0b51246627881c103e11afe35f86c10c25245e028831706a5245604982350105244e07488c2922314bc22f85bc921f122c24d490d8d5e171a282c32f09da0caa216c6a90d6d08ee2828539048208ec14f415982b210b4235490b87620f4a2dfc1cb03ae20fc2458581095516f62df854f0b7924262d1829a920f15542ad85ba920b01bc47e49038f3e067441d4901847e08d40f948ff8d6e1936354864c88ff054423f48fd91e2020c47dc12505c20a82478c20511e123e61d98437078d23de297854491eb049c055463f8c7e0d62479c5970b5123c616f829e8baf175c32583c491df0a2c3c748ed835607b22efc5df0c360a722f9c207054917562f983590baa1912475c45f0b7523a6145873291cf094c04148e583a6238e16f827691a713d446948e185620aac3b848df8b76237644086b091b707cc0c681f4912f10ec23d467f912e19fa46cc1d30105235e15a872c91ab0ac415a878491a7108c2ca48d1835e07c2467c5710ed52336145874e9197075c0f848c984fe1ee2463c27f0f5d23162eb86a50b19230e19483e29183165c28e85a890c3218425648bf8b2a22f62b285c288ff11fc0bf4215842a18342d448bb8d2a1ae245cc1cf04f922de00b88b585fa0bfc1a948b38cf61a5432748b1839e09da457c2330bf3054c04145dd8bba17e2306c6b90d2a1832456c68f0cef1ad433b41c983ea07cc0c681c886fb0d541a9837d063d17662ec866a91570fb4454c3b10789229e21e83fb0791229620c81148beb1abc2fa488d911a192a451c4190186044a305c6af0c151f663ec80169143108c20c88228cf31aa433c47bd8f7a1b8400b489f8ae215dc412489d88461044416489b89e606fc0f848999102199a44bc6c10d19225603b83590bca1abc31f489384f209f40ad80f08cdf19c4337489188ee223e359888d8d6a19a2445c8630d1d2226440868c8d071aa43414887850e1d62442c73b110710f40b4847691031b0435f487f8d521a9a43ec4e7096d21ee42f86a290f314bc2a3487788b216da43ac27f0f1d21ce0eb84ba90e30f4c437c6c510db1aa432c46158bba185234cc5630b561a6436086b090d7111c2d5486982fa020a433c6990ac517ae03b85d50bd519460c781e28bb7176c32848658c4a218e35a86b290c319d442fc6c10cfd185e36086168b97000c03b85c70d5e17922e4c0030b96172242ec6950cf518a62ee862890b71ad4325485980060d642e486a10c8105ee35986b50d4905ce0bd81730105215e26284dd0ffa075c3ac48558f7e1f243e1830707810d9e1b3801690a7206c1f9881c90a313542648838909f13543da484d84fe212e142879e90931b7c423c2850e09211613f82830e21) (ReplayFast.packedGroup 6 0x16a2509c5310a5a22524a6c3b108762532508c3b1016a251a507c597112322442d54a0d804200ac0f84a0b8986126a504c6b1140f22043ea448784820b8a07fc513060e135c4e380ff090d277e4ef8668940b144c26b8940912f144c1d0892d112e19bc33e4a0390c623ca46ec8dd11e52806479867b125927fe04e80dc93fb19bc48283c0911f169c447847493f712dc13e82790482039417149378986160429789369343144c47986b11102217c2cb892b0f8a160c4d082cf04f2072c4fd87cb1333130c4cc49fb8a2621cc25a87530a52136412789a893431f542dc89a10f9524e62c1852f127127e62a884989307260c2c649f7888625e24fac24f098227c44f9c52f135127c62b589ce93df1f542ab84a88dfb150437e859f0b7121c613c827d059e036c43885bc93db075c13e43d987b212ea4f5c88d078127962cf89e493d30ec41e849e78a5e1f542de859f0ead27962d088948dfb0e9c37e49e38aba127a4f0c5150a8d277e42d83c293bb12a434386830cba1b141e880d98ab2146a06ac0d5000e0362240c85b0cad03de263848b07620fac07b8307085e126445983c081ef0fac19185870762122c183894b093219d433e86550c7a0f541e8833b067e11641cc80f70902108438a49db87620eec3df83eb10a9276619187ec93af1974343497584fa25d413d49d5837a06b43de49d3837a0d9a4e8c2870ea5273e15a82af0f11270608a8113126b05dc06b48658d7a057c49a471982be045a317c24b0a320bcc43285a88bc7154c1d883b5095a171c317832480271c641438012841b08dc0c7820c82970a243724069826604d40a580690bc617924d7c1cb1241222622c84888a2314444e045458b6e22242a249a991e6222c2a345f78bee14744bdc85d0d7216a228dc58308be16da287c5a91116151227ec3f9079226a41818894877b0fe421d85ab0d6e19e432686b1060e137c49184fd139a0f0428d850f0ac2154c1da83bd06b226bc0cf85d28bef14744bd44fd860e137c24c855d0781047e14d829d09fa047c2fb8358939b0ecc21b89cb938a16aa4e3c3fd0876271c2d3496d87de25b2243c43b0742169c1a086390d6d12163c784e90f390d2e243834b0909272643185aa938f1adc32683c8938b1adc32683c093870ed41e249c1891a25ea0a4c149029e11da320c641091e1722305c60b0bc926fe0ed84b6937b17d408f49bb85f60bdc1e04195891e0652295c52b095126e62ba883c936f151c2948508936711642dd42dd8afe242a16dc2dd05b617920cac195093519864d983c306e611222e7c0c501a61a821cfc39f087211d21b9c3c306e60f12224c5cf0cc2112227fc4ff0b6d26d617d82f7078926ce1d98427078526c61c7838d0b6d26be0ca848f077a219a009c75d002526b6144870c8027002c00a80130cc523f616888fc8d2f1a5c2a549ab8a5e16042db49a9876610c41e149a78b0620b203fc07f00f209624d2c8890a8d268e1ec827c934314a425a499f85aa0b5c03b499d8f2e266e2d182d10fc11c663c9871892f7066c24d40f184f209f40ad80a501e122b645685468d2f19bc34b4975847a077a48bc5a30fc123f62d187d491d712d425d823f0a711fc629485830b711fb62db886f07a11fa633b868f10f11f961d1839b0ead1f862c188ea8fbb103c3ecc4e9117d1f562c0852f0b711f4e03b863105f11f4631c86908f4f122c256478d8c721b12013c02702851dce27484b68dd7002c375475788ba118444a4739876a0f0a38cc0150026002c34d470181a6031434f46fd873e225237ac8810b711bc622c83e08dd70054009869e8dd30f2423d830107320d5a372c5650dc715ac3d046d78496153236ac28105061c32310c155015203ca2e5c2450a1a225217ac2f50c42172a368c25504a6261a12fc2070356073c0c840df8186038406f810f11ca0154041425d84ba097c2e446c1824a0b84151412b8a261d9206fc0df025602aa35ac205040e0c9c04146af858623f200bc6f9002d1aa638486b48d431b3c357469f8e0a1aa234ec6df0d411a6e36d869e8d2b1bc43ec46938dea1a72345c7010d351a1636886948ce31bf434946638daa1a2a328c6d70d0918fe37486708a0b0e4c28246218dd618fa019c0330c410bfe02182fe85eb1b9417a436b80821942197c393065d0cae1c9832a865b0e4c19643278dda198a17cc38b05f10c961c5832485f30be4193432585f20c9200ac01506d5002e005836a8027004c1b540178fc2005a35ac7f1002d1abe38c80168d531fb400b46a18f4e005a34fc78d002d1a763ee80168d371fa400b46958e72005a349c7e5002d1a2e3ab80168d0b1dcc00b46718fa2005a331c7d5002d18fe3e980168c431b8c00b436586ca005a17fc2ff002d0bd617a801686bb0d7400b42fd85fa005a2e9c6210ba5181e31086068c03188430045f78c4217da001c6630005173634585cc8c0b1a8430246318d4218c2315c6af0c7d171e35785c68bc71abc2f1422d8c5608b2304c62b0c11183e315860e8bcf1aa42f346398d5218e22e8c6b50ba11976338865c8c7b19c431e463b8d2a1a4a308c6950d0917f634a863a83171b040c545638d3e158a2f3c69d0ac5174634d8562845b1844116418b8bfa062a03bc5e700ed000e2e880028b9b173400145d38ba6000a482c3f112f522d616189048477)) (q (ReplayFast.packedGroup 6 0x1e72505c1d7096e28a413c4969941611a206ac4690ad603542b3814b0c3a21162c0852f0a26130c44c8547059e1a3413c885f03961a8230ec2890f3511a62b584f50e221874392841d0aca16543968845056a1c4c2cb85690ace1c9c28988f30d6222044b484690e5125a602681d70e4609e425b858312d1187606a8567146618742cb85428c3b15a4390872708de13d451d872903ae21cc25b83290a521c8c30e858308be0ec44384a3b8ad21c84261852f0a86222e289843b0a8e222c2d344e58652265c27283dc946715ac29f43918b020b5429a85b886ff0dfc1c849ad82d210f44d648998b2e144c44c453d87d210ec22f85970d6e19ac36285a708ea14f428d460d8c1a084a4d4c58301f3117c07c496d8a2626a2240c5a50b8503ee223894281f30ec407c80fd01f612044a3441785da22421a3c2b9118103e61fa843b08ee199c334865510b6242c07c896c81ab15ac06a414584961dea06cc3b10b0e117c06c852f039621c206ac0d5082e051414483468d4f144c2c886a681b314bc2c186a101b21a0c06d86c504f61fc616789108903120448543478dca15a42d284f50b2e0bac17785c3083a159c3cd851311e61ac444087d50f3a075c02684b70fe21e5a06ac1450bce03540db814505060d1a505c56b0bcd277e01e804103e51c7e33386551215105e27a8595082e15ac38f840f083a0f9c0a282eb051228e43ca8a330f311c7e0a581448d4f144c367414581aa1a9c0a2871285b7161416d85e508c216ea367c48b141505160a288448d4f1b3c3538726828b06dc0a246cf81aa06ec0a246a78a861c7c367824309ea165c28982eb05de23cc35888810faa1ca40eb827d04f207cc25b815b00b21a9a4d6c9df08ed150e2b2872c8a7f211438940eb8b2e117c075851b0a8214fc44740eb8d861b24431866f0b4e150c23a40d581d615ac38884f5048607d40f789ad05d60bbc06a4a318a26165c5184a338b06165c22f843b0fc2217436180fd10b625b2075c4f5048607d40f789ad0296014c020856b0bce28d40e781d303ae020c51980eb0ace0b8407b82af05121e6c3ce851308d128e614487969463169c2c08a30946f0b1c1374a3585121e4a2f3c2890bcd28ce144869a946314bc358885f0d41036622f852f0d421a1c341865d0d8a03641e942d984c20b6413946a18916130c255461d8c3a1a8440e83f510351a861fe83ef104d1876390872507d21c8a075c0eb04f5179e4228786888b15a42b58794868f092c3b7414584961c3a08fc56b0e210356029804104c60a2413f871d0e3e1c5c38981cf03a6075c2b386a101061ca439385690aca026c0a280eb091609ec390872d02ba055c1708347015603dc2d185810e46035412d83b102621a6443385e7088a10dc358861d023e23ca4fcc4f500b607d217bc2fb05ee0f1a4d6c4f500b207d2475c2c105a21f322dbc6b90c761ac444084c30a5e23dc23885b68deb076c13e447d847e0d3414580e90ed211f437a88869187044401081148deb0f9c2b385650ad21d9413d83e10ed61d7c18382cf08b20ad42cb812b09ae23cc35886b7110219e44fc85ba88fb0f9c11f834d05161da42b2876b056a159c3b2812b12261d9c234c4c3072f165c2c0852f11e626a435882eb0de90d3614389ac847f0a1c13f8750809b0ca4461899707ba12ec475803f072e08fc234847d06c2020c1aa834d009a0c7a517c75f0ec60fa43b04a2d875a0d5a515c1ef011e07c205ac4eb03ae15ac4398279096e0904462804304fa056c0418565145602d4516825512ae07bc0f9802300b20bfc076832a945b0b3429c83690a0e0a94054812c94570a640eb827909d612dc514c27d02b6121a4c7c233131d289e2cb8a2588862242511c1d709d612da510c1c1035e0bfc25d4a1f85121e6250ec2890f2927ae4f584749437165c2c1851309ae1f4429685310b522814358839d074a22044be85ba94331a0c36286870cba160c1e885590b6d2776191858307e2117c4ee85570aba1fb225ec4ed065212f250bc239047a0642508c9450b4d28061e289fb8aba1262320c0e907c11236246864093eb03a420383e293230ffc183844713212766072811482a3045c0a8811293a303dc14587cc938f21ec25749a5848607ca4d0c36b04352266261858e90bb16ec44c84768fa326942dc46e1886e2252327c54d0b5f1f441a0458f8faa14bc4d240f7816a1e8c13f80f6892b144c250428d8c22193a05ac0b501ef15ac3c440b5816a15a43e140b5816a159c3e440b593420f9c2b287cf0a2602d43df840f084610743e287150f8e284421d864d0d6e27c42d740b58aca1f3c28989a107ce0c1c07b841308161c543e380b5092a15644e340f7866215943e7851313420f9c2c786e10f8a0cac1d884950f8e108438a828d0ea603dc42ac4eb10e5125618384d70662144c24a83bb08762154327864d10ba1adc24c85570b4d26862c78595134213ac4e849a18f96163c2b387c90b2a15943e78513134227d43a949a18aca1f3c2c785670f92144c3e589f10b2a130427a8a010f7d164633c8590926f02b408b40f781ee1f2a2c8c6b711e5163e2b287cf0ace1f2428989f10ad61e242c7859111e61ac442f8289050e1c543a989a1064224dc3e581d713f50ede1db84630b0614bc4ec4a1585aa172e16b88948b3309142e588950b32) (q (ReplayFast.packedGroup 6 0x29bc195821909f608ec4df421983b6255c10c891d069929be10380730586087c0ed8a6e94ef1d943af8759056a16462c88928919b0b0c094820703b606440d88073043e0e142d28523036623342bc4a6f847612fa10cc2070586087c0ed81910362064c4ab879b04321d3a528c1db04f113763af881f09ba208a4dbc3e707b90c762918193036206ac18e85210433142c16188cd050e13643ca8a5f0f1e24a433c86910522151c3888529123a0862466c4e9047612da18ec523058604a41038073036606c40d58193070a087c12188cd0a261364143859704f20b3c1198259012e0c7427484b7097614a419487d11177160c3cb431d8f2a144c004878f063a24a400a86790d2226da1c3c20700e60b0c10f8a5113190c763ca8513063a1e3c1c38929085e22ea466c1b10a430a1c5374385858604a4103807314fa23342908843150229da0a0c38502812a0614386e491272a043b5408f811e025c10382c3053e148c004812900e606cc0088a5114fe0d8418f83570846224a53eca7d058601cc103822103561dac0d88a81850e1e8253fc2350a7129f646682c3040e01cc11081ab0362159453dc79f14f30a1c3b448cd85262332486c90d13fd233653c81b10356233253cc2c30252081c03982210a420a4c53bc76b11ce04941524a75852629c6143879e94df0a043c345238a46255c53785690aee29c4539c2930f3d29c62918957050e29ba039c2c300e62632537c5690aee29a646687688a470b0c291898c931f14bc4b648e7801e256412a88e68a4701cc161800f0a46055c534898f12b129a62bb8073058615bc0948207036615a453481930436090c53789030ed129be466828f859e0a3c3cd87a111321e72534c57700e60b0c2b78129040e06cc2b48a69058604a41038073036615dc537879b050e1d92537c569058604a41038073036629ac2898a6d85261daa535c83b0a26210a534c56f14cd299653282870f39299e1678a5514ce0a4c4214a6794aa293c532883f051e1e72532c597049e163a531c88114a529863b288990ecd147e1ab834f09d20cba0d9c1b30a3e088252fc24f0e9d29761d08a0494a7165c3f04a3b94761c42291c20705860a9228fc51f0a45086619584be80e7081c0078129058601cc0378015054a055c35782e5142e090410c85088a4b20bc3cb882914a620aa290c5250a420052291c5230029296e289882894b31d8c3ac8761143e1d9a52bc7d50f3929563a787650ed61d9c529c2b50d4d294611982e4949f293c26c84cd1071293e3b284c30ecd288650b82e489c7136427187fa94271d8c14387988e73104c211832a8be70014007863e82530b0c09485f2815f02bc39c4a118d22151a0bdc17b118126d6262858c930710ec1fd8982920b14740cd82148bbf04642ef46fd90b6218c508466185a61ed2317c44707620fac4a1423992ba09e40c8823905c5178e1c486fc81b30fa406c45b7936a19822ccc2fb0bc513f62c085b684570ae431740df801a037a0a6c43b0b2e16ac35888810a360fa432a83b10b06117c1e886b70c9a0f0435d866f120a1f84115890b029a0e3c01b847708ea022403b86310a5e0be2204c2510b310136204804c85ef0bdc27e48718b0621c2330c38d0cc1178e2ae85e2912f132c44b45db8b0e176a3f2c38d0fc925a62c1896892fb0e3c50947ed871a25f217ac5830fd900ce01982f48eaf0e343ab40538382014a4a6c3e912990ede2d083b68bf3095c2fc49138822244a4e6c4e7144124e626189388b37166c4e6499584aa2652496c4c712590b662c282d8946703d451942dd87da0b722e7c0c90b9d1bae40b86ea8a0b010c282432f80860cba196c04306591f3607b87cc94970ecc1da85d3149529360c781de949718cc1ac83250a55292605281148cfb122c1d8832307d60c1c256828d851a0f122edc3eb06460ec424584c7060e127433a867d0caa18f42ed83d5067e0f1406d8045015a044a0f1c04f123207d411881e2948f099424e4a4580b6045c1aa847f02250c2e18581a50939290e3c78a1f0f2d29063fd8a1f1051126e24584c709350dfe1448a3a80a713cc18c805306fe128a51fc83f147b075c21f4995837226521a2c3e5068a0f8251dc0ff0a8b0a543cf443f89ce12ea219c5970a2610fc2198a130a8903fe14480fe9127095c449432b80860caa207c5670f3503fe20785670f361b9407f84449473074c16f8278881f103c51c82910e9d28e607a834c881f03d4003840e946b068428a86ce880b144c2b387b481ff10142cb80fe946715ac29f4a1f899614bc4ee49a9898e1e9a1d1c0ed07c905b61d1816d08f5268e1d18478927f131c245893e92d3117c3f0855907a1257613e815b04f119fe0ae83e48bcf21540eb804313460caa29fc5e70a7d158e1ea865d0ac5120626b83070c9a19e45008265125111a642d886312b9095e01f804104f907be0f78a2b04ad103e144878e87eb07bc01181f28097095402581b903e90d46052827a81f319fc2a3405987ea26a2003c469000e03e402c405380a60c641a840f988de12040a540d58a3223ca02cc569000e11a42b584f50b2a0f9c207814b1472160c07c8a1c800f25a42b484690ad613d406a8a1f083a16542b38a35145201340eb8855141612dc13c827d00860b7c29c815b11260d840418007063e01645164a298512) (ReplayFast.packedGroup 6 0x206614485511026212c2b485650ace1c8439688d70bee1c9c38d86338a2618ca23ec3071279102e144840b08fa104c07483e30c0b22fc2f3c4eb09ea0cb223ec2891026102c2f382890282204a205c81709d6075c42581410e7212ea1a2ca790b0221842b28345069a18142c188190ace102c2b48887050e1d7c3b2847d0ed604ac3bb886989021ada319c30709ae24f43bb4605884218cc30288d5056a160c0bc8073105e03a408888c3017e1aa2425c5830e450d1613188bd069a212c2b48817082603a42ca83e300860cb448e827b068a0d2411e81df02ba004400489c10105212e42584b3882603a448e859509660f8a430c2870ecd212e2c18819850e1d8240bc5810b0620aa409c5810e51203e4c9869e901312fc28284b68fd30ad43f442ab85660aac39b4805801a001434547e985561f3a375c2b51049115615587bc889b113422a86ea8f83138426a87fa8f5b0c5c1e54793809a170a3bbc54f127508660e582cf04ed01f603e821880e701f4039401580fa0052047c07d011d002e03e800a81bf01f406f46d180fa1b423aec07d115d1cf603e88d88ddb01f44c345f980fa17e236ac07d11691b3e03e88688d5f01f4357408380fa020a0b9c07d02e51b0615a88408d6b154c2a7843b064d192e15a87ba8c67162415587cc8c0b0acc15a874a8bff265434f45f783ae13b419484ba8bcf075c27583d88ba7098c50e40918122025c0f945c58ace20e2274c4eb09d21d621ecc3d904f9102e274840b0b2a13a42b48567009916c6016834e8a770c6417e45098b6215942e244fb808622da23cc47706de11e21cac5e70b290e4e15a83638ade210a147c3ff0b1901f6147881700fa159440c435b86060f02147c28b0f2601f42b8881884b318144cf42218ba618ca0d3c4c3131d000e00185ff034d01f612c828f06c60d6c2d2852704420aa415782b505720aec3e087930eee1cf40db807d04dd0a3e12c82b50aea1e4a110c2210eb9096612c859707260e542b585750aee205c40788050af6246c1f6828e84b31e4c12c82d30f5a13ec409828b05d614ec40b42598f26165c28487d51026096427dc4fb0516205a284c5970f261b0c43185a90516144c28488168a772114284c567101d13ee110875d03ae13ac462441d827a007c02e422184420a4c40b43878762117c4d64327860e144c1e088ff0b4d0886143856b0f25062e247818a826f036c1eb40d3857217da062c2f105ce2172040c0e104f901f6376808100fa031406986b5064e06c409b8220870b10ec183864a863b122c191886112590a8e15a88f2849b09341794137826e0a92147c9b7101101ee2b2807a84b309fc3d641ef8f3609fc3da41458a5e05143cc877d049607ba0a2c52f148605140f78235846a1dea0a2c24b028a08d650f8774843f20e4520883080f715ac03d8819108201cc3d08785049614bc0f78567107907be28a8a35098622b20f0c1af09e207ba0a5ca350cf21a4426180ff8a2a092c43c407b8ad215940e884eb096e12ec00480ff03c2159c372821f00f614e413f83610f760c7c13e823502961cb211ac1d109d612ec02a80e911b60cac04b851e843f0744462800f0432086e13f87ba8433257451c808283c31074205832a81ff074427584bb106e050439c872d0ad603fa0a0c4eb117d01ce161801512ae023c10c8073028206ce2b5852082831d443a781b10da901fe3a882850ed101ce00a808f12ae01cc10382c3028206c410d807f144226320a0c0150432023c094c84b0f0d00561618015059e2632092c7e90d9d00561618073040e005436088e7070a04a40d98a4f024a06c410d82210ad6090c12c850b0b2e163c149883e824b16940a08a55024a144c143879a82830b0c0c9821b04860a3c12c4125949e16945328a54802b00541c282c3001e04a410380730366078410f8235115e0a8c0d588e7044204940a042a3843e0b0c0398129040e06cc1c281e105860c7211ac9590639087e0f083850b4a0b0c094820700e606cc151812511ce1d44169825909f6086a0f0c1e50586081c03985210362086c0c8823103c100561618129040e01cc00a898d046a087c28482330a7608d410382c3054a04940478386846b04a41618073040e0a9409288e7131a06cc1c28235063a023c10c874f0362288236ac6d50af30324137431d8b4a0c7427dc1930362295218ec2cf040e086c12cc24314c108d61c281290a160b0c0398207054a0494473898d059e06cc11a8a4f04b215ac532428f851e0a1c44c879a851f20e40ce879c84b308d412781290a160b0c0398207054a0494473898d070a16940d98259049e081c0d88191142e0784149883b108a20fa12cca67051e240a0cfc4d9033e0c3c24a423592ae01cc10382c3046a09640d8808f0a41096610d81910462096211ac2c3011e01ec03c82e5131908660478957047d023e4ab82c3040e1b040ed821909f60c742bc828b0ed21dcc274823509760964194808e8af30a1c18e4523856a053218ec2c3040e04a403981b303b606440d889570f361d3c18e8a7289f70b0c10381db032206c44ab812900e606cc27d85230f360c743a745238586081c0ed81910a4604a403981b30326255c1c28287025629da27dc2c3040e076c0c88523025201cc0d981b1070a16942bc4219840e0b0c4ab8523025201cc0d9821f119a)))) (q (q (ReplayFast.packedGroup 6 0x1d243a3841308461d0442bca1f14391f86416841b10351abe14f8279046e293223aca1f0fe9058e1d8845f04ae0f9c00a88f10d5e077c042827904fa21c416780db020a14d448589530cae1954436842f10b6199c362847508ee0f043f0836d02c62792174c95505d211da1cdc6ad0cde05b4351888108ee11d42dd85bd02c60e6c29a89e48e3f0a2c3cb463385be09dc26ec237053d115e01e863280670acc398401f8066162443b8257003e075c13e827901d2038440482410a72115c0d689d288af075c13e810901d21c7a045c2411011007e0198a830066022c00f887707ce15c4149876b0ec21cbc1c2c59708be0bee0b482bb14490be622f82dc811721dc2088407003e00cc1f38a8301160a4c3ac818b89c21632045c5710aea0a4c3b5875f0eb21cbc3b282bb0709007e0198a83150200cc43b857107ce007c22b83310832022c33386a3031508864c7876a831716242ba858d052613743b58761131e10ec22f82f108ed022e2b886551102022c531818b059e0b4413d89730f8a1f0c06d82dc8317294c110408b83b6072c06484a507ce0afc137893b0aea064c04580db04ea0a7c0fb818b04430a4c3b0418b8caa117c1e982dd07ae158417d83b90dde1a5440f82f9031600641104457803e00cc43b8589074d03ae35186a51102218c53188e1068e20a44cd87c8803f2a040ed81dd006621dc2b8895901920f9c0748407082209ec0878575011603ac17182a900f2055c02e801f027e10bc22b858d0526215c3b244578d4a218c4bc8a6c81172564064810f0ae2095c15f88e31276022c024814306ba0d9422b4a8180662a04541c2930ec52a0643b8279059e09f407480db006615c4149876b0ec2117c52986c90cba0b7453ec5770ebd21de019887714e70a2c3cc49e98cde24c24d1c6a30b1921de01989e903ae0f9c4d188790f2e117c43b88790f2e075c2c483e7084a1e5402d84ed14de232c3518a730b1929de063869a94e7075c13e80e1139a29ca43bc4190f1e0cac21f879b09b616343518655110224842ac887704f929ce26a879a94df117c32a82dd01b609f2533c75d03d924860eb89210fc1268e145803282cf059c4d149e991aa00ca3e9c16102ca01da1c5c45f13d100ee1c587d2806f00dc01d895b0de5298e417899b0f9d23863bd899b0ee1235614582930e9d03ae13e827b021e0774075488f85161a6a445c8d50f420ae43b647e98e9e0ad43b542ad91c21e24156876c88ab115434d473982c611da20ec9cf0fd21e82075c2e300f2055c20e403381d600cc0eb873904fa03a4070810911fe1c7e46584ed074f15dc212403381d60f9c2b5883500661d240b483a7113a228422f843d0c9f11dc33386551102242c06d827b059e294c2d3c57110850e9e075856b00661d240a487ff106a1da438187eb102a15c42ba88431076165c15d83bc833f0304066869e806703ac2b580330ed101be2b8884301920aa415c82af04de1e0c3e681c300dd00ce01981498aee208a019c24f0ae2210c2cb8959019220d41f38575087620ec3278a6b09b2222c44e85a70a62117c1d8814d0a7a1aec44782a905720abc326886d0cf219bc1d3826f0f061f341e1890b033e06540e181b1127602740a480328c9f20ec26c83bb019220d41f387ff084a0e8418380e9021e01142b88a6b0c9d10ce22f891710de242a1c9c67b09410d8e22f899b0d861b24431865d121620943bc8347103d03ae1f3871f03ae1ce43cf8a67080e1064416832b0ffe10fc41d883508be1c0c3f588150742135c1c983630b2e2814289825101d60a8c21986b105ae298a493c9270c9a19ac4984a6783ae247439c8823106a1ce441683b108be075c1f38a6590e223ee29488088e73075c39c84eb09751c7e47d871f14f529862cb862e948305a45134a21905e20944db874a943b1fdc4db873a93fb20a43a289b788be24f24c7c761029a1d7a38fca130836108c1f3898f0f2e1e3c3ca845f0dca053421d899314a60b3c174827b08ee036c38f499387621b0c364885b0cba27f24c7c41b050e1d843af85650a461daa4c3c2570d5d256608383a292af02fc063869292971e7c411893d87622362037c70500e61abc34f817700de049e093813c9277038447a48fb882629ea471c8e311f6020a471c1dd11c50e8e0bb85f881db03b40558159074523fe0d681bd0d3d23b60eb81ad047122ee1a288ba91cf013c0f648d9817226b21a2c57b068923460eb827687030e0422b48cd856a15b442148c581c6044a461c111022e039c02a8082917b043c06380bf0d3d22ce2a98551093222cc1e348b5815a14544a548af932a0954476869e9033076c25d4793839e23423bbc1c100d600c223ec47d0eed1ad61fc86b48817102c1f483f90fed102e40d83f10fe9015e02b840a8c67015c041440b82ee045a1a2c345081616143dc440b915e2064144840b082608fc27585670ad216542b287930b0a15443da87af0c961eec31987a8915f16042c287b6903316142c187b088171614389434585120d14205872b0b02160c41f88791059205e02788c302261d7401581ec8817102c40c8421102e03a443c8257123a24ac456c1d3065a1b3c4b3487983ae247240bc4210ace205c27581d7016a21542b4817900860cac404827912ba016c12080831196045c29c80910056212e1b0831f129d) (ReplayFast.packedGroup 6 0x5a1d3c2bb0ae220da10cc05b041103b641a8833065a1fe426783a7080e086445c881d0e8603b406080cd002d03b60768017037a09bc2b88575055220dc4c888308be7009c2e5ca731069014e18c877700a5089606382248b8f171c30181cc82e322040b84225817e005a013c02702b2007c11280db01d2038408285cb105a23fc13785710aee0aa4421814d1045172e1f383a708320d8c2f8845f0be6172c39f826f02d2227c1548a268be7117c16e865510da199c35186c5110616343a384c5088615c44dc45f19056206c174874104de10f42b88575055220bc41485970b56131435943638ae203ac22085cb04de15d415f82c706c61f0a2e5c1ad037a1a52220c45f05ba195443686a30d8a16342218841098a26e2075c82b05d209bc2ba82bf058e20a407589b485d306b40de8692844b009c0ac801f044a0ba221ac8eb10850ba617488a1113a0f943a485710416210a1f2c57100de053442142e9865a0e9c1f38407043222e44118749033e05a421e80ed11fe09bc154857107ca210c22c8a0e844b009c0ac801f044a10d420c805b05d2110441544798cde220a220c821088215c43a3820b10810ba60ac822505d2117c20c881b00b60f9c2208741087a15c44178597057616ac35b887f0b1a13142ba882885d3016c20c83e705d2260222dc59705f5110e4aa82e702990ba6356866f0d4a218c1f38441088615c422d88250e7e0ba44fb445b8d5a19bc3518881110623c43a544439036220c3a044418192082221ac027044a0e9a1cdc1cb127d08960ac801f080e104413d832d0432290416783e7044a20843fa873f099e16343eb86ef10060f9c1cd84430ae22092112c3e7044a1d1c0b4843d10ba165c1adc571108108961f382250d921b14337887f0b1a133c442422587ce15c42de838f12aa1fbc38388010e96133c21e839b0b190866064867e82e3195442f83d10ab215742dd82190959059e02780c708ee043c0b88082804f009c1ad8823080e1f8400f883f1142287c3ff411b856605a422f83230b460b444cd825b10ba1b2c36486c7088210d4314861f0cba19bc30882f3053a0f5c1e88167023602842ae80dd0bde17c431585e90a660894258435b804e007c1f385cb06b6036c07488bd05161e743c78797099e0c8c2c6895f07ad109644089aa86b723bc0138159003e0f9c1ad842508f223a422d80cb08ee239449d827b059e0b84041800f0e1217cc4aa880502c7133c0b1496994861e7222dc45b14d923a647488e091df009c47785cb88320be223cc45f06b61c7a22dc28b0db21e2c3c8878f0e661e5c19184cf02d2058c2c689dd0d461ab429985350caa19bc4b4845b02ce11e42e548ef804e0d6c2b7842491d30a2c3c787890f2e133c0b1899a88ef01540bb810e86b7101c17cc28b0f29009e00f83e7004e0be43cf87eb0e0620fc42182b50b2e10ec0a68979105a227435886b70d7603a419687ff11021934337816d089a25544d9835b15011136167891e84170aec0a642098746043a013c3bb02b2007c1f388ef00b611dc06d803f01c20394082810705f220fc44e845f1296242c3a4865510da199c362899b0f9a0b14474808303a60b7c14f8209045e082c34f81ed089a009a474c45f0e061fac40a8085122226ac1cf88e885f311dc06d88ef0822007c1f38a6d13021a8c32a82f90e3d23a62cf85a1142922f622f871e88ef0564477805b07760f9c23b889d08be252c3a4827d12b2073c45e447782b2007c208805b07ce09f40e789730e3e29b422f83b108ee043c05689ad11d111de13d82cf08be0ec4253815f14c611da253c6670cd61954440887f07a216f4253858c92e7256408780bf111f031c44748ef8776007c0ac897314b202b421280e9065a0f9c13d82cf15060cb453688ef099e163435186a51102216c4d98a63078526ce2ac89b307c9296600f815912e60eec21280e9065a0f9c13d82cf14b22a0e3cf8749148229f2540c5b9072214cc3ab4a7d887a05a442e855911b129660ac83bb084a03a413e81cf003e0cb4076897307ce223c027810f02be29b452c88ee94db0a2c3ce4a59899e1634356866f14b2298e21e88e894b311dc520c45907c925ce1dd842501d225cc05f80c704fa073c512c88f0d3d25ce1dd8425065a19fa470c79d051620fa3b1c7cb0d16013c2d182d1021e057c42e467f81d2095c13d827d12b208f408780550cfe020a36ac0db12e905660ac856b11c105660ac83bd8ec60a4c41a415991c20ef40ac84d18ad61da20acc3bd11c2056453e442d82d228920b1c6c510fe16320acc3bd0da61d543ad801f0ece0eec4b9876b087605643b0898f05520abc15d82b90ea61cbc0b1874c82b3007c1f3841102b21344154842d0b190ef6470856b077917661918169087a17641c543bd91c20ef4149814885d315dc351888113361ab4337845f104a1f0c52982e905760ae4167842f0e7e1de44c280c90da90ef64708973077a0a4c4218a1d829a0aec0378748877b25cc470801f052620543f58703108620b444e85970ffe056415483bd13a715d441d415981d2104413e827b065a08f452683e502b2057415282e292e715c4470ca1311aa007c470879f0f3a104c2118a4291e3053421d82e891c70ad452042218fd20882360c8410d820532470c8d5003e0a1c3b484130846296243bc3e70566)) (q (ReplayFast.packedGroup 6 0x25e2086c1e10246003407488d5019209ec167822502d20a4c397406582b202b40068105051a208c4218065021a20b43cf845f07d20ec4064820880cb10ec2cb87050ed21c0c3f584a501d20f8c13e827b12ea0cb40e581d9059e0b840c083310106115c042811502be05dc3a482bb13ee1ac435e86b710be220431485dd0c9a255417981351502079c03283770b320f1a146c10502b20034146812311aa032414987610ed6082c397428d894a03a41f1827d04f625d419681d9059e0b8422b811502be048c112c3fb05261dac2cb843b0de22172104c9ad0e910566006810502b1078609182930ea61d843b582af0299056607c810d02b21e7c4118843143a20b20acc0f910a6048c07c84a511aa0a4c3b0876b029a0aa415c826f0e9a11040d886d4821b0a2c41188430a4620b2082c105021905162b8879e82470a4c3af410d8ae21e7c2b888d4820b041453c408d82260444319808d0105041613188d481f303a40898111011a17e2050c9f7084a1ac2013c94b0e91007e0d581ed04a60954041400d804e15ac0ac8027001a007c41981051172104c413841b103a0ec421187f906461f7c40583e704e203d43cc80a1015a043411280ed099614bc1db8107106203e409180d681f32834015802d039607d425184af0486142c07c40a1804e106c006881d02b2007c41981050826209c21187f907ce02843a180b9020e159c4184123813609f413d81cb059e12bc34086870d06286442d865d0d8a11941b9895b0b7203742cf85d4820f0ec4183828d127103b61d884f101da20c434083070bad0416209882708461fe4191841b103a1bdc3ef83e701b60384084895b0cb621b4308863b0d8a03b40828243099614bc254854b0aae12441d2839d07221fb44d5410591b607cc0fa80170396070449f883081db13c449c88308143003437c815908ee028413e81d3024502860ac88b9001a005c0278208801b009c2b5800c80d715c4417400d804e056400f800d020a22e420d841307ce01ac3ce882110560ec422f88d90e8e031c05f868a80d7106c211841307ce01ac04385030bb1021e06380bf0be501ae056841b0846104c2c483e70fc2201c3cb86f30fb61fdc4ab83710e8205a421e84cb074214bc49886670ce619b444085dd0c7604d447b854b010e0dec175824513cd00fe21e81690b2e238c4bc89430d621adc35d855d10be2204326866f07220f2423d87e506720ccc295400d801a009c20d841302b2007c1f3803f0872106c211841307ce1764281810901ca038421184130b120f9c3f087f70e8205a421e806b0142190c349814503ea090c26583a10a5e1a5c498406b88261d040b4841b07ce13c43298188807f009c20d8413003e00fc3ce882110561594360403f801a009c20d842302b203b423a845f020e0394070803f01b6108c2c483e70762242c32b865510da216c33386c513361f3451c8083010a07843218911055a287c37387f30c7e20044cf801900d60b143168143085e03641cf831307810ab622f88f083c30f9c06d845f121621b436287f081db042407280e1007e108c20983e70b26028432180ed0d2505160dc814481db00643fb86f3100e079407a82790e7a072c042804b00d605140fa8031048603b4180899f09960e8429785e10a96011c2d7414583821152076c24309960e84297854b0d1a217c44084ab0aae1f52050c03f04ea07cc119808304aa11540f089190d250036013841b0826056400f83e7014209ec1678145001a1e74410882b055a1d1a006c14504f60b3c13e800d0836108c20983e70bb219fc08d810f02be03b208dc1d304e203d402a808310ae0b843fa88030dde1f5c39f811b01ed19fe1f384130846106c0a285d904f60b3c006874102d219fc08780ed8bf21d7404280ec8cff09ec13e81d3001a01540418157015517663cb878f0f2a1ccc22f85d881db106c211841307ce03b40fa84f10312194c335c0d908e9194e21184130b120f9c3f087f70e82187e21e892681db106c21184130b120f9c0c980ed0a07215c23a4371856621dc39f40ed87ce1f8437987db0fee1d040768a7d017210f41b883c907860c0c2b0855904ce1afc54043718c92194c32688810c2a17743358267026a11ec2ad83711501051613e81d3001a11dc091c083024602aa050c159004e22e420d8413003e0f9c0508431009e051421cc79d104220ac4db874688631a6c3498695136e1a120a2c159021e028401388b90836104c1f3825704f60b3c3ae81450d361a4c34a8685055b117c53e4145828a164c0fa41458836108c20983e7038206e40a281898f3627f440f40ed8f2e0acc3a040a182b2009c45c841b0826007c1f380ed01ee168c16882ad0cfe1e7437f87e710222084415868b04b60ec4219845f133600643b186cb0d8610e4218861f0ba20a7414d85030312028442c467f804e056407680f71172106c211841307ce19fc02786930d2a18fc1c5c99b06461b2432e838a8cff256408745f3943e18fa22ac14510510ab622a82ad000a013c0b3825303720e9e0e981ec81db11dc472827b05c2095c041402782b20f9c01388350be603b407081050c0609bc2b88575055219fa076c5f3004e056407680c10433033445c801681db009c00f81590be603b441a83e704321d0c1d385710aea19fe41b88310b2e246a301c1ad037a) (q (ReplayFast.packedGroup 6 0x1960068043047a005412b856700ca036c0728083147203dc16888bf043e130409d882b10361fdc18383a111fa1e341a040659172019403dc5f90221019605f8957010e1a2a013c00d008608f400a80270ad2014c2054027802a15a40068043002a009c029c4f5117d009e0068043002a095c11e802701ca036c11a85670246020c0bb8117018e014c032868b1042190c291807b05c5019622f80ad010e02840e78643003e197c43682cf00ca1854362821f05620684162412383a628e407b82d1024604ee22f899b08661b24410865d0141048e4158455003e094c4c486928143242c1bd405381ca20ac4ab81cf003e1152013c235065e044c45c80c712ae1a2c17e8949010d005600a85ca802f03a407c88b90186033c00b4015804e010c00680150e0a1e7c4218597056a014c0eb816704fa20b407285231242208c3618863054625e44fb842f0e92032c1e5880901421414195834303e60ebc08b40a1887e29aa029c843056a165c41f8053065e20b422f80a11086148c41185970246038409d83f10ffe016c18a839f14d613f4151413b9086048c06d85231046032c22f87050276045c02a805b0ffe1cf419182cf07ae21bc529413b9086048c072852310461c140bb808314721f344cd86c310c60a8c2b98a6a8247148c110882280a720fc2cb823d089a1d2450489f6802b009c021800d002a095c0b381230276088406d80530e3e117c15986a30b1a0a2c26087a10b2e2484364865d07ae0c84439413b90a61c7c22f89ed01b60a2c3ca87a1121621bc2214015804e04ec00a812380a61c7c22f828b0e66116c3d04015804e04ec00a805387e61c7a00ac0270276010c0068257002a0884072805300aa016c0418a3911d1014e11080e50196045c0bb8083147223a402988510b1a1a8c440828b02450886065811108ee17e200ac71f08be0a2c3ce87950f4202340a6878f139e222c02d8a39002a08d4110888f01ca015c0414221917208d444781128277010c00680e901f224ac11e88b9065a016c104813b07f60be2104c8a3019e0bfa09dc28b0e661e8415d85970de210b2046c4cf06460822013c043001a023412b8167027615bc146822108be009a162c90704cd0ace22f865511020f4c2ac89208477075c27389cd11950886006804304ae059c0eb828d08be0a2c3ca873314de199c0b8413b801a010c046825702ce075c404895d04f2090404182e300aa05dc1628117047614e4284850702760a920b3c1d701d224ac49788d11172205c17f408d808600342b7856d011a1e7c41d81670e920dd441180b9087a0acc0b4883f1076122c12b80e901f224ac1f0844d04f609f4190832d08b205742358a7d0396074c02d808306be0454042809501260dcc0fa835700560c7a0b3c56f104615b441d883f047a0364416408d8ada15bc006808d04420dd453684c5091603a449583e104fa0c8422c81cb051612b43ca87330d0e0fec23c408d8ade010c006823d10a61c7c1f1808d0b1a0a2c262879c811b117c2b786a30caa2204046805b02ce036c16e83d30ab226ac410416787460452046c6a31102266c1f1845f11c2195412b856f098a0e1c09b80db064609ec3df82e105be0b140418167011a015405f89c087c715b4110423d81f202fc11e414b82961e0a1dec05b062b0c542798352811b023401e8112873f1c1441d84f306a61e4c29d438b907213cc1a9879306321a2a1c3c2dd06f70f5c19187f486eb0a3422f802714da214c14584c50b1a1e5439984790d59009e41183e9004d0dce38187eb098212b4344868110be1a0c297862910b61a3436285b90b7a0bcc2ac859f08e209141e3875706ea23da1b8c24b05e50826104858c855b016c279879306aa0d4c18c88b701c2045404a85f8851b1c7c416423d81d203e449588b9044b031c17f405380b608d42798793116e0894063832f00a508d607080bf0225089607c892b018e02fc27d422185161e6a104c1370d45077e3ff882307161f32032c2350f01010e032856b142601942b5804282e30fa444141378caa04dc0b8404380ca15a4021419d8a5e217c44086a1135e2442021c209033a08840068065008608240ef8795104a1bac3ec85970ace207c3fa824f14b9077e0ce800d00ca010c10487d90ace102c143879b0f1e1e843cb83070876117c1d8899307822234156419d80ca010c10485c30965010e104800d008608840068065117e003403282090086077c2778225033a1e743cd80d90f2d0896410881f104a093c422419d844a067429280d90d81089641e85231051077e032856709f1010e07480f91256010c196891d04f60f8411e815d08ae077c04181150022002449a42098aca019603283bc83cf03a407c83e30dea034606080c5819a0bfa032c065001a031441f80d10aee05660f0882d08be208c0ac874902d210f41f4864e83c303a407c86f5033d056606483e501f220b2068ca7b018b019400680c5015a0a4c3b388d50182032406680d102b21cbc3af8761145e0e1a0acc0e907c61bd417f40c5801a0a4c46a80f90ec20fcc2b8876b0aee165c3b0845f0ebe263c21d80c4824726743c4410d857a1e12082c131105e0aec0824065877a0194086857714f502860508748821b01942bb88d4820b20bc4fb874080cb05640328105021a208c3e688430b460b44157843b1412) (ReplayFast.packedGroup 6 0x6d61698169087a0a143f587031086165c15d82fb13ee117423081898d621af435d88810c5219bc2dc818905e503b616982b912f21ac435e88810c522554239837081c702540718285108620b410c85230469038e04a80ed03be038a076c285012b1eec3dc859708760a2c1fd878701da1cd40b482bb05f602544fb84590d6e1aec4b7864d10fe19bc0a1858d08f609bc2608399015a0f2418083390cb21ea2076c7b90f760a2c3c383fb0876032413781b702861dbc15c814d0f6203b4075414f836a079c1f3814f08220a14421820b1059053e0a78285108621343ff82bb036e15d44fb826f10761adc056864d1249053e1698169087a0a1442187ff0f060aec0a741e7887a0f9c3dd87b902d2025414582bb08221e1c4fb87a90d6e1aec326887f0cde163423d84db06721ed445381bf038302b413741b5836a07040f3821f050a08d63a481c70f3d08860db826e843f0a1410cc8430f0620b415c814c83cf038c14281df909a1d240e3c1b70af1038e07182850e91038e42682d3019209bc0df828510861e0c47f883b0b2e0ae403c80e3068e1f3405586b104c2177a0e0c263109906d63dd87b90e6a165c1458787019209bc0db81bf0ede1ed415c851d029a260c3d884db08221ea20acc56502b106ce26b851507421b5a0acc57102b106be47f82691189067625e87d5107d056642681588333118439c418988f6089c2f140b38166270a0bbc38f071a16f20b8c5e308f505662b281588277070409d4167837206ac34e413d801a04f20acc00d027a15c43c3414f84960bcc4f48626828706b40de869c827b0a2c3dc413b835e1a72076c45912dd021e00680ed010e08fc2b5874e824725f44f285b882370144018410587f21e3a076c087001a06ca075c59701d60b9c20b40eb8b2e255442e86c305e2272206cc56b0f0d031606080cd0cc502f606080cd0d3902861be802f06a502760da81c70d3d01e605f8078812b1eec1c287b0805300a418d408b86f2109c2464087801a01fe03f807b85020a4c3dc407981c623d2038c5cd0bda02f2032c30d0fd9010e0c9849c8083117c21d899314a500f60388143027a00c42158380804f071c0da8662802b0b4c16887a2801b00542b5801500860034013803d00aa15dc02081e703ae1cf44ae808b01050106021802700aa005400680410182038403d4041801a010c013805b065a24ac02280150aea010441a8833103a1fe4413883110a6131419183070b1a0cfc2fe86aa8083016c02a804f007a102c0208065107e077c34f81cf00f9019622f840b00ca208404687f480cb102c39e82cf00ca1a2c0e788b900fa036c21987ca80cb0ec422f840b094e02340b8863f00ca1cec45c80db06c5010602d840b009e20b434988b901b6040c1b185f0804f0054021800d00a615dc0138257008213b443988cb035a06f417f404183ae09e4029823b03ce15dc0208835103a1fe441386031062214c0f689510eba1a9408b885b015a22a2020c1d703ce0cac43984c104fa036c13c8053047615dc0ac840b00820acc4d140418816206c3fb82e9105207b42c6875d0d4a045c42d80ad019224943a0403f80a60d4c1be889b0f260c6402082fc804f00fc0068043002a014c12b8087065e0ab40138831106a20cc30184c90a5e214c2c686a30d56217c440863b0d4223f40e587c703da01f412182550a8e14543be4027865e014c013809d012a20fc1c5882100f2254204ec3f307d2208a04ac45f012a03644118981033a1a8a04ac83b103e21441d8852f130221c435181cb10be220425585571355009e1988053105a201c37987db1056206c41488530916131401385f10b1a1d0405680cd0d461a943568169087a1a4c42f885b0cde0f240c083c308f60db41878a4a810f03a407c892b1172031203cc87f0a7a0d6a032c0ad019226b439d403f865a0034021801500a624ac01f8835106620743fc882710a6133c191858d0d4619544ad80db0432044a01fc00d00860cb44958015081615d410f803f08be19ac41087fd07620c1c1d089eb08760d6a01fc82d1056131401f405381820384089403f881620b42c686a510c6009c3a085710209009e0648571046a03aa00bc323098e03d41d883eb060e176c19f8199034a18d431b865510b6256c1e883c5029e02744864015801a010c00a8141004e1e642b4881d002e014c3fc40178282005c4138567106220cc1f585db117e099407640179256005c03c805b0659009e00a8043001a009c3ce85690f2a00fc022804f00aa016c196878f12560fe403285d8807f009c0218015001a01e40298968804f00542b4800d002a010c043805b065a24ac02a804f004e095c2b3840b031200fc06d80e101ca10c4041864314720b3c07b80950a0610cc410403f80b6102c02a827d0bf209ec0e98111010602b4170856501ee0aac51085a3007e253408d8820810f009c0218015001a021c2b4856700f20cbc050840a810f00542b4802700860054006856700f20cbc04380a191a613d44a48a45005a0df2043c043002a00342b3802700f2062404380958e82206c3fb81690c3d00fe3a086f30fb620ac40d803f0fed021e22f8503104224f43a340798ace03a449581150bce0cb42fc83e100f2024c04a846b03ea253c1af802f063d009e00a8043001a08f40138045009e015402d85690816))))) (q (q (q (ReplayFast.packedGroup 6 0x19841a88670815f003451d4059820a03b4006816d01d60b3c16982d105da0b9c0a683fd052a0a4440a87eb0e06210c3dc87cd0ed2165c21d8059112225e441685b50d621adc35d80ef04f2190c51c885f0c9a19bc37681cb03ae203c057847b010a20fc00c899f0b9218c424984b109560cd4192414d8e5a1cac389843b12ee0a4c4bc870d0d6e21fc13c858d03ae132439440eb81d605340b582951086165c115414d81d60034396872b08760ae44bb8293050a05344bc870d0e261c8c35b887f0b1a15d40c5872681d703ac1fe816b052a0a443f587031086165c21d885d08ba11840b481890f9905a61fe8843087605ac2cb885d08c211743c18769036e1c0c3f582bd04de15d405681690c4a1b0c2dc80730e920aec17982270cd205c2039c0730e0105a6421843b07fa29ac37e40eb801a1cb4395870f087625dc149828501d61c34389845d08c2117c0db872302fe05a438582c704de173c03981cf047105fe386843b0b2e1c3c366871702fe1c540c4c2af031225e20bfc1b7057a09bc2ba80ad0e4e062c0bf858c8317131426d87290bee1c6a0bfc43b0d4a144c37e4177857e09ba0b6c5450e21056614a8834820b15c4082414f82ee048a082c0ed0f320dfc076800d0ae21c42076c14f020a03b40ac82cf05a60a242e1800d0e4a1cb4389852308761c8c1a6856702da1c9c13c8729039628c20acc00d01da0414144815882db1f74275839482b3098c392872d11ae165c21d89790d6222042dc87d5050e14a4394870d144614fa0a7c00d0ba61c8209ec5670e4d04a63ea85b90e5214a451141058aca03b6006828b05121caa06cc5590b3e16da043c5e5048a25f42a3401d819228da006c01d001a1ecc1428835010e027e2b58798812714bc42f888113dd021e006801d04fe1eca02bc4f103c5007600e857700ad01e60de86a880af00742b4800d00ae04a201ec03d0251015e13f813c803b007400687af050a208c222801d001a231a00ec08700ae05640f38057003a0aa40ac807905a6024c04f86e3029a053a04fc0870826159c3728597087625e435886b70c2e220432689550b72116429480d9013e15ac08240d989d615ac52b409f8ad60f841ee878f0f36036c1968307096e0f040e5856104e5024e0ac801d0552015c13f8079801a1eec3d4814d07f21ec420981de80af00740ac8087001a0aa401e805707ce0fa41fd83f90f72210c416879f0ffe0b4c21d805b12f206bc35886bd110218a44aa847305e6090c0fa84c109da13cc41f8a6b072d015e01e82a9008203b403c8057055210ec4bc86b111020b4c4aa845d0b2e16e435d866f03321adc32689bb0d7a18a406c82d300b60aa421d89790d7a18a404f8285109a1e0c3a4824b01921c64179405780b610ec4bc86bb0cde1adc43f864d029a1b7c3dc87b10f0e163407584c108b225bc0a181f503e208c402b873502d21ba4056811702a2024c0bf40578192015c0a8808281db0aa4020814d00f2104444e8095850a1ec203cc04108760aa44bc86bb0cde066435b864d1376165c35888810d7a18a404a82d312aa16e422e8079013e03660b482f308f60a1411387030bc5027e142884d058e1d2203cc2a9087625e416986bd0c52213403c8169050a0bcc125878280f30aa421d89790d622204169895508ba1aec33781990b2e26c435b864d0c360a1438187ff0f061d240b682bf0f9a0984484829d03f207f403c409580820aa421d89790d6e21fc3dc818b0f5101c642687b88083210c14287ba807b0a2c464401d810e02540ac800d01da0364169801d07d20fe413f86e5029e165c21d803d026205a415d89f70d621af4440862912aa0bcc22c824312de01040ce805b09ea27e446d89df037222da020c5670082234c02d84f50ad627e40e4802b005e0f8408b847f129d01061158774807b021c038803d038e079c3c7403d8dca165c169821f043225e4358888112aa11cc115401d82b2025400680ed01b20b4c10586e50b2e10ec00e8169057627dc35886bd0d762204314866f0b720bcc2a0847a803b021c0ac809504161b9421d8597001a03b406c82d3003a053c22f83b10082294c42e86c302be15ac42d878f128e016c49b401d810e02540ac81e7041600340438159012a03b42b38071003a071c3cd87910dca10ec2cb80d905a600f43c780f713e20c1c130897908d2166c35886b701d619a4361861b0c9a11842dc8909053a08a428086d90f1e05b403cc2f705b6027c4de403d8ace1b942b5807900e61e3c3cd869b009e031c0dc803d02be050444b879c803b021c0f3801c80e315ac399401d843e159c372843b01ea08644bc86b70ad610ec32689bb0db21e3c3cd8307124614741e081b5076a00740cb8070843f15ac3b642198ad6222a105c159012a0034076827f01b3003404380d907f2079c3d440d9801a03640ef87ba83cf170c46941df810e10ec0ef845901d5077e30283dc836b19e432689e3078103b6211841307ce036416980ed04fe053c020819d8ad61e3a0a7c56b0f2d03b613f86e481b31eec3d8852301b102560ac8087001a0252071c207131a0a9450b815705c902560a7809505a6038c21e8169036a0fa41fd83f9105a210c42687ff0b2e0aec02d80ed13ee1e0c35886bd036e220431485dd04de16e417980ad033e14a4121813511b6067402f84ed1341) (ReplayFast.packedGroup 6 0x27439e856703ae1b4402589f9013213041cc809f0146171450287fc8147165c05188450ff5028e317867d0e89027e52d812c813b1cbc3a78761088e18bc2d588870d7a147c2ee83ad0266020c08c8205054d01462cb82870f2e1ccc317878f0a3e0eb40418231040a077410e879d0a1613344f94017859e09ec07280e101d2036c13c8059084226142d282d3041e0b340bc80630076045c022809b0e9e1b4c3aa87610092198c0ed81d90ece115c00b888680931d543698045084201440248887010607743b38017802e159c3b2409b83960a1c3cb809d0d36076c0ec879d08ae026c3c7409d83960144024878f010607743ce809b89a614bc01b406385a203dc167827b01c209e417580c70272018c03cc6430ace075c0758067908a1a2a031c067050e018c33140678d36018e0c782a6804f005417582cf0e220a2c1a6872b04f2075c394884502790056169801501c600541678027020a15ac0768571108609e4149818d00f21daa013c015013e083c16882cf004e15ac031816900cd018e16782d100b210d4149806300cf15c43e7406385821dac48f882f07da01842ba8279007620f40e581d7083e062c42088010b1a21ec49f4061819a030432186a8806f0fac191895b13ae12ba013c7150e5a0b0405e4015813e0b9c17582d300b2165c0908027002a1b743d587a5006a1d4401b8193037e050c3da809b0182230428e86bd042a183c02f821300c21cd415f8179024d01862cb82d705aa111c031806700c2267c2e4848f03f6061c44a83b30d3100de16980350ea2005417382ed0ad61ee401b826f0aea0afc3da87351182147435886b7110221fc04e87b7109e165c2c6899107ce0fb43d487b109da139204ec2e7098a0e5a01bc2d30f4a1eac36e859705ae0b5402c846f015a032406680c10e6a1a7422381810b561ac435e86b7110217743268135026605c4031806700c2267c2f585c90cca0ed408e80a3112a119c27f8698806b15ac03d40278242027c17382eb05a20b3c4c2803501da027401b8279004e0a7c0b64027831a009c0c9820f03ee08341b381bd0eca230428e860c806f0b3c1688121006a15ac04f809d04de05a401b80c9029a1d4a04ec2cf01da0b9c17582d105261f340b481930ad6027441d88c10a3a1af4307821303ee0a7a01ac26b006905b64ea8752804f06fc0134155902a05b201ac2cf0242169404f820f05a2016401a87cd05960a4c06487530aea09ec13c803b0f9203a40e581d7083e062c28e87c50f960c743df4035859e048404f8059057e15ac01a80370e921cbc48f8741029a15d413c803b0e8a072c0eb841f031614743a3831d0e75053616780cd01821a140e788b1020607c4260814c806f0b3c0908597013e098c17382eb05da0b5c16a82d300b2111c2d586b10d6e1954440864d10fe26c40aa857504f6036c074816d031216340c5803b0ec21d9401b83b10a3a01841e08497042900ee4c2817e806f00dc3b0876512b6131426d803a8317107c3e0418984f603a44c283e707da1d840bfc73d00aa05f408b416d930a1c0c3b482970e7a186404285e882ab165c22385ab0d6e193416780ad019a03040aa817104f603a40b6417187620fb41e1416d8ec2190c3494035859e165c17382eb05ae0b541688293102a1d2422385ab0d7a1adc30786090cf215d413c883b0396241428e806109b200d20aac597088e16ac35e85dd102a1c0c3f582d705aa0b3c056819f026a04cc0c08a5100c6019c030883f133e17ac2e483b5023a028c1ac84910d31053617382cf0d0a294428c83970e8d04b61cb882a806b066c288819503d2084c10080350c150486173859705a21c5404f812d057e1c2c22385ab0d6e21fc33c864d0d7a1774358885f05a61c4c167856b015e1cac38681210aea09e439381d70a3a1ca4262848b0b1a0efc24c4121815e1c3439582d30e261c7436682e705da0b5c16a82d1059e04d4099806300ce01844cf85e50c5a18c42fa812107860f1c2c583ed07fe0c4c19282790396075c3d38728824310a41da8120825b0b4438a82d30e26083c17382cf017a064c2b580af0e561c340df87271182147435b8679121e24cc39440bd84de15ac057827b04f20a8414f870d014a05540e7820d0b9e0da4096409f85a20b3c04f8105029a02f408687cf05921dc2086c2c10219053616980e38ae21eea05ec56b0299027e16982d1013e02f40718015057a1dba071c59705ce0b44167805901c61f343b88293058e1d4c39b84470b561adc3268171018205b20b8c9850aea09ec39e80e900aa05f43e28117083e276a0b6c985019a1ef40e788b101ca040c00f40e38b2e0b9c16782bd057e1cc422385ab0d6e21fc2b58783123e1dec1f6858d0aea13543bf40bd8e2a0af4387409f85a60b44167856b013e053403d80150ede1d440db80e3017a09ba0a6c0ed029a09bc0b480cd0f9a1ef413c8293039e1d4a0a6c0ed029a0a4c0b5c16b036e06b40de865082d71d340e181b10cc505a6076898504de0324066827b04f20a8414f80e5031e0d94096414d8f06070c0d8869f01db038413d409f859e0b4c2b582eb0e2602bc386857504f21c9c0eb88450e51016602c800d0e4a05641dd80ed00b2027a082c5710e5903be3968295108502be14882930e5501ce3c180730e9101661dd805901da15ac05740eb859e)) (q (ReplayFast.packedGroup 6 0xe6c41e40bd84920bca057c293119d02a61918092814f015c051c56b0b4d015e2b5801b0026015a04fc1650499010e1838293051e1d3439786a5003a19dc021409d8e921e0c0bc80c9003a0b1c0e181b112a61a7c02e896a81371d94149883a813316a435b867910fe24b4147883a80af165c3ea86c310c6017c031805700f215d403640798986144c028406d8e8a1dfc033c1b70039015e2ba805680c70ae406a405f857621aa02bc4a5149e00ec028c597072e0bbc2c7403b8b4a29ac149812a806f211428982ef072d006e00d872b05161c44082801b0e560a2c38880af0e1a004c01b872903ae09f406d859700761c6c276887306420ca4391840312b6195443686a30d8a25442dc87270a5221f201dc59707fe13842c686a30d4a220442d86770b7214a443e87270a26246c18384a114020aa40c981c0806f165c00d872b05161c4400987d50d86218c2ba87271132144c17788f28037004c2b587110a860d342cb82b50ace1c9c28988dd025100562cb84cb0faa0e5c36185170a1a218c31584370b55004e16980150026006c3c387bb051615943dc402787d6176c13281068037004c00a82cf0036009c13c402384ee0384012806904be008c0dc8a24804f0b3c0138025123e0a344c280590396073c0eb81d3065e012401d828b107e1ffc13d80db0a5e132c01b403b8f3e1e743c783ed007501263678025083e016c4ec8117022a020c05283ad0b62289201dc08d099e0c8c2da89c70b19009e02c842104f609e42b280db01d203840e587a1105e0a1c3b586430076159c0eb86a9107a2104197802d0a5e130c4a480371001006e388872d05161594395401385a2005403482e705d60bb416982cf00b21694009853f0f0e1b7c145823f0f72108400d80270092064c028805700b61ea42b384050b221ed202bc1f3022e1b3c0bc822f04a60b3414f40518092064c01387870b4a02b402887b50a26069c47987b70d7a1adc35c86150cf218ec13389290abe1ea425b849f0a520c042a483990cb1014609d81bb014e02fc16682a08093009c0f8805b0f52159c3da81a709ae25b43db8529096d009e278804880370b4c21086df0b4a0b3c00d81eb004e045c08986cf02f208dc153829f0152059c166402783d6063401580210d3a0dac05382a680370b4c00d802680931ed427581a70f6d009e21086df0092009c02a85670f6a069c3db81d503a21b3c04189710d39009e21086df022e1b3c11881d503ea1edc27880268093108436f8009009e045c36781d50f6e015c013c1a70f69006e16987a50dba165c16b82cf015a006c013805b0f52159c3da8513140a135c18388f3074a0e744b686b712fa193447c402785a6108401087b7034e159c33040218dbe07540e886cf14921a7200dc0ad0b4a031c0108735088e16ac35e86b70bba19e40998119003213d427884eb0f521ed43db8513125900660fa82a1054e085c166401780320a2c41f87ff0f06005c41d40198f3a1db43c7879b002f230428e867b0935004e00a802700260b441678025123e0a341d88a75130a165c17382ed05ae0b541698059002e09e40e581cf03ae074c36780ed144a0064027810f022e036c1f3841f0e7a006c042828b0fd61c0c40a883f0ffe267c191825d12b6158c32b849110c60a8c2d583790dc1008e13b80e501c20094034825f0da2239c512401b859e05543ce878f011a133c2da8036802f01a40248279015a00940e78017017e031c5124017930a00940e986cf123e0a341d8859700c60a2c3a4844714c216ac4a187ff0d7a0f9c02d85dd022a276409a80e1053e020c00d805f041a09541d6809880270b4403482cf130a169417580590842005c13d82790326036c07480e101ca0634009802b004600ec08b86cf02f201440ee82cd038a027452a401386ce0d741b280130ace075c033867080d327443c44049930a247c1468279076202b4012859703a61b3c02480e1017e018c1458749088e29844a187ff07ce259a031c3b10f3e1ccc1f680fa809300940e986cf039e0ec40568597144a031c0108063010627641f3841f12860124223828b0e91018e05680250b4a0eec16680d704aa01b404c83ad00920a2c3a48a610ffd01263998a610f1d009653a8a68802f0b3c4c282d305a2016407b842104f609e406d80e901c2039400b80250076014408b809b0e9e012433181db0d5d012613d80e9084200ec3b0898504f2014408b80e50091014626e86ce804b0b4407b82cf04f6039407080e904f2261417382eb00a2009403c827b01c2018c33140258206040405684210b4a031c012802d053e08dc04180690ace006c1068255044602641d5852680d308dc3a787610e5e293453084e9145a221a028c27b01c2079414380510d36018e52886ae80a309ec08180ad01ca03840748279084226140638025005a0a7c028820d00370da44bf401785a203dc167827b01ca038407480db04f2016421089850b2e0b9c17582ed05aa005c031803b013a1d343a786d30eb61d8416183b10e5e111c05c85ab14c21af435b88870bba193409a83c700be0c0400d837700d2021404181d90236198a04ec05908420a1c04d81170d9e07743ce8845081d018e16782d101ee09e40e5827b01ca03840748059084226142cb85a505ce0bac17683bb015a04040818063059a035c012802d00a2) (q (ReplayFast.packedGroup 6 0x52a028c4c30a5e122c38287d50d861b1c33b85d10c2228d412d85bf0f061f34457807c805b016c20f883f01d203841978079073d009e382827d022a074c36740158ace159412b8015065e009c3fd880100f21ff2013c567084213d402d894901420df44fc81f1005a08c40624015884203a403288ad04f9000601d801b06620cb4013879f107e0054421809b000224ac14683eb0646021c04f86490cea01442b6883a810f004c1f5808e800300ec02c801b081a0a3419183b107ce20543f5879f007e004c23780930ab6155c2cf85a1013e184c31186350c9219d4346805110762334000833b078a0f0405c836f0891000619183b1102a1c0c3f581e504e201642378309060618ac1ac85ef0c0214bc25486890d0e286432e846512b627fc06d80dd04ce16dc13e8001035202f40e5824b0bca021c108822c813f155c42f80e3026d026e265883e812700ec02c801b081a0a341f38013011f0c8c29787d50d921b1c32e861112b612bc06d81cb04f901462458307148e22a200ac03b004e20fc40a87030fd61e7c198832d00360ad4028892b051a0fac00a40518076009c3cf82b5107e205438187eb003601641f3840d051a005619183b10b2e004c02c846f0029009e198832d0076006c02c84210ace159403280510f4220f44208027105d0196210892a80a300ec028879d0b8a20ac28983eb00a721a415140518b2e00ec02c8567002611bc03c879b0df61f8c4068829056a0ec41f58323002b14bc2658051076e005404982f50a2e17ec311868d0d62119402f840905e6152c044816e807f00ec00d801300b200942b282571126165c01f856700a601943ac86d30eaa1fa43b2812b09d223cc35886bd0d6e244c44086290c9a1d842dc89550a5214b42988773137e12d40ee80c5015a01bc39780bf044901be1d88447078e0c343f6816504a20bca032c05300b200942b384a50aca224c2cb8257050e1b643c5879b0f1e297c24284d90a261f44294852d0a62265c3b989bf0f2e07741d880c5015a010c032873280a7016401284210ace159444980530e9e1fa43b2812b11e61ac435b8881090225541f584590c821d82029c33100b2009421085670aca224c2cb828709c61e6c52f83070a2603343e8876d0a62014c3cb80e90dea03e402ec3070f221e2c36c8597015a010c399805f05761ac435e86b7140a2204314864d073a0e9417988f902c2048a029c3eb060e165c1d880a70e661e443c586d914be0c9c50d842f0552273c047804312a6261a021c0bf14ed00fe01d803f10c21e7201fc03b004a159444980130ace00fc14380790ec900fe03c879a8077006c0098059007e010c01d80d100ba162402981d704ae09e413e895d01c2202429482410d9e020c02a823b0a720da423685710b8201bc40087fb0fee1f042cb851307da1f44177891a80df107c4b1405380b2017406881e50ffa0cbc415841f00b60fb4029838b09aa1634352886306b6165c02f80630e8e1e040b5801c80bb034403781d704ae09e413e895d01c2202412080830ad61ffc47f84ed145500ee2ba803b015e028a01dc013003600fc02180590b2e00ec2c4829301361d643b3805d04ae1d841d883ed013e03140ee827905be1d4c157891a813f02b4064872f057603ea01dc5970026006c01f804300b201bc12b84d1013e15ac3ff841f018a077413c82df04821f3425b84bf055e0d2401d8117049e21942d440c5883e1b3c088811701ca115a04fc0c90b2e15ac136809b033e1d240ed81910576017c11c81f70d7a081c30787830a3a091c0cd8212813b15ac416406f8ad620fa032c2bb088e017c35886bd0d6e2204314864d12aa027c03283c6808715d4037833100b2010c068832b013a0d6c0eb827912ba202425d852904821304171828f0d461a94440885b0cee16e42ab8571107a20bc183849d093222ac0c98515015a0434137409d86620164068832b00de165c04e81d7101212ec29484c10b72262c147409d8b2e0ffc41c882b060e136c1d8828f014e1a943a38863068e019c3c0404385261d9402188ce80bb103407480f90dea0312021c4db051e1a94431885b060e0ffc149833100b2165c02f83470e5e010c3a681790192157400e82c7078205ac0e1842f01c2254c02e810e80df0cc402c806f01a20cac04e8567147d0276068856b107e20ec0eb830704f209f44ae80e10b4e23fc41683eb0762165c05380570e9209bc15f8487101101be05185750b2e01642b5883f0ed220ec18384df019a01bc416840d03c101be19883b107d6029c3a4806f013a10bc4e540cd868e14740cd839280af02b406480570e91029e22389c500bd01ae183851312f6125202bc2bb0c5d00fe00d80130ad6015c0358575007d01863ea898b130100fe02c85a701d6034405385710b461294068832f0e1220f441788010f9e13141f6841f00b6163435186a510be220442d852f133216f40e58459007e045c0be807c807f107c02d85c100a61c241dd80ad019a251401f86a9085e06b41a58a6700c1034620680e901f2035445c80d0814f15c405340bd856e059405e40a7907a20bc26280a681d702bc2d340a787da163450386a280d7015c252801b00b20cc419680a701aa15d403540d5881a24aa035c4cf051e1a8c42f865507fe01ac1d8832307aa036c06a40e38b6612a206ac57104fa) (ReplayFast.packedGroup 6 0x7a014c587127d009e064804280430e0c014401d84be1c140eb827d00fa03842ff401982be0e64244401183ae20aa001c4c30a5e144c2cb88f30d4e069c28786b104a209141c4885f110226642dc803903060b4c00140078a2627c42d4400384b20732000c001000e000c14a82890289000e0008007052a0a243cf8575000e000414a80030ffe03d407782830f720a243cf82910ed220ec5358011107e075c27685f704fa21cc41680f101b60c841f7895b0cae218c1a388f30f060aa41104011898601e417383968007000414a800705121e7c2ba800105060a5400387b9003220fc144879f05221da40eb8279059e100407a80ef0b2e205438187eb107629ac01584d7007e14c40018749003609bc15482c700221e0c07e822a80371d2426b80ad0e02004447682b900e500660008007052a0a243cf85750996000407a800701de165c14a883b14d601e41738098800f000414486e50ad6000407a829105121d3c003878f1466006427581d70ace12dc13c861d0a520b3c28984d7007d0066000856b14520a24519840f098600da008c513060e16a435b864d0cf22802000c0130002006c01d8011007a15d40208019050a01fc42480590b2e0074045841f09da016c010874900be0aec35e8629004e045c060819f11fe07440f8402782be1b3c17981d51349007600c85970b4a0a1441d88150e061fac131807f00f6016428984d70b8200fc298802b004e000c3a4817901920074137878305520afc12587cd140a237c1cc88888007135c289830700be111c15d86b700d6193433c84990aba123c1e380b70162000c2e487d30455009e03f859700560c1c206808f00da1d2402b80268057135c0c981b700d60ae43c14027902a1c0c3f5801d04de1e0c154824b143500860bc80c9022d00662ba80410f72213c3da807f0042022c27680190a261adc01f887f0a5216341f6899700d900863dc807f09c20a3c3528863008200662cb806300be1dbc0338734802301640098001003600ec1dd84210ace159400884eb0b2a15ac0f780530a26165c013806100b60134028802104fe1b6c00c81f3096e090c29489010a7216e436783610d8e045c31d8a0d0a920c7c1cc894e80331084275856b0db6165c2b281cb03aa07443678117022a010c06d8621014a1ccc34d80f300be00ac0ad86b10032185c16c87888043165c28980590dba1e9436f87870c960a8c35886bd0d6e2204314864d12aa16e4294852d0a6212dc0ea86cf022e02b4010806f018e1cd2013c05908421594275856b00a6159c0f7851306620c1c26b802704fe1b6c01f85290a6212d425b832b03aa074436788c3015a017402182ef0e6623cc22386b70c9a19e44fd83c6807f165c2dc87d10d860bbc501402780b2159c21084eb0ad607bc26b856500a6165c28986df0f0e192c01382a300d60fac35881a100a222043b789550b721164294864512de12dc07381d503a2020c025869c802300042b5801080771c4c29f82850ad61caa00dc0010026006c01d8069012600fc01e40938f6e0a1441f408f87ce103405383b100d9022e3d482850ffd00fe2ba803f008315c4020406d812a20b2034c0010ad601a43ce827f0f6d01a600980010ad6159c0f780790aca014a030c8750f51014e10d87a080a31e5c13f87b0807f165c3ea86c310c601e402f806300d900ee00080130e261ca4142872b0aca159c39680790e4d006e00080110ad601fa008c23f0a421d3a000c01300b20eec00d803b007e000414586db0022075c028808b0f1d01460eb828b0db6014c02880e9125e234437a88170d35014602983ff0662075c14586db0b120164146832b147a1e6c26d828f0d461a9442d88a9015a01442d18069147201f43678055022d014e19881d705161b6c02c840d065628f43cd87c1060e0a3c35186a50cee01442ab85a3093201a428a827d00fa1db4070899504be1a6a024c24b13c1004601d8001051600fc00d801300b2014c3c7841f00b60044074811502fa17e2008c059083e0a2c3ce86db0b1211bc1dd828d065e0fb415688510f361634297806100f21a8c35285a31102216c03485bd147201240628011001202b406b813101b1014e000828b00761e742c4801b00260cc41ff84cf065a16343518053015224ac14640538002133c1ff858d0d46162401d801b0026016420680a90519000601f803b0036004c02c83bb0002075c12b801500a61ffc045c41f09da016c2fb827d1196038407289cd010e240429c80c501060d8450683ad12c9021e0eb880880cb075c2cb85130546014435840538776016400a879f04ae075c198806504fa03a4070828d06560fac51e883b09ae014c02885570b461f3451c807d0d9e01544578117116a1e0a032c3310776016400a879f04ae075c1f3840d051a0cac51e883b09ae014c32a80510b461f3413e807d01b60384084890b115e16cc3c1824b0a2a1204508405386620cac51e883b09ae0c1c1d888150e061fac0eb86490cea22a41e080b304ca02ec494849d01162992028c88111f616e2013c51300a5005612b81d70842159c43c8855016a13ac195817900b61dcc08b8a0b03e629fc506807d012e212a000c03f0076006c00980590776000400a87ff00b6016420f883f0e0a1e7c01380e901c20394146832f073e0ec402885a30f9a28e402481cf003e)))) (q (q (ReplayFast.packedGroup 6 0x7c41a857b0019010e0bd8024805f010c017407180861d72037c043075d00ee0218082802b00ec00a406d92660052035ca3d002901a625d801480cf08ec00a40658dea0052031c819002901864f6801480bf202400a405d816a005202cc5370029015e0eb801480a713b400a4051897e0052026c4a5065d012e25284f6808f129419640438002162442382570dbd005600a80270f39010620c83bc807f10444b040158aee005201ec301094100ee02d84ed03e100de02d840701d227d445c8209022500ce3168646805b117c1eb40278516000200fc5890001007628a8036801f073c007401982fa003200bc01700661db200bc2b705621cca009c00100220074008801f0ebe009c39f8721104a004c37582b90f2a019c3bc40138022007c3af80270e7e000439080130ef2019c17c40138022207c0098019002d009e00887210026005c00f8027003a0002013c81f104a0aec000828b0f2a1d7c14287af01a215ec001851309aa208401f8529010d009626d83f70b19006641280010af62304358888112aa116435c863b0a3a165c2c485c109aa246c115824b0a9a0f9c00c401f85260002009c0010026004400ec57105f1005e000857b001a0164390401380020b4c167857b0526004c173875f103e1ebc412893300062082000c001002e007c144879e802f15a400082890ad600e200ac0111041000601e856f002a005c0c980010e56007c3cf803d10860ad400e876900b615cc41d8003107e213427688cb0f71005601e85730029007600f800114e1005601e856f0002007c3cf8017107606843c189030ed21ffc26b872b007a205438187eb108629ac15a8003054620fc35886b7110218e433c884d0f72010c00e882d0f9a0b4400a4017807a15bc00b4023819e1eb200bc01f000201c401e85730002009400b801f0f3e210c41d8027004600ec01380010e56016c00f879f068a003401e84150e0a0b7c367811501d2019401640238002210c0128023107500ee3e6825b008200043958025002e016c4218597003e1e7c15a8345001a00f420a86b10d7a220430a85b904ce14a4056811301d2021c01640238002079400f879f056a008a013c00103ca007c3cf82b5059e008e4998003107d005e00b85730079005e000801f00e2000400f879f1086008c02080010e5600f400f879f068a0094021832b105a09c441d802703ca1ffc4218597056a205438187eb0d621adc44086390cf216e429480170f9a00ec41f81d70972130400a401780021cac01e801f0f3e0d140068415004a010c42182b50e0a0b8416f86cf0106037c02a811504ea22bc4048016808727d407489ed0659008e0008843003e1e7c011804194d60a8a011c0010e560094138883b004e07943ff88430b2e007c3cf82b5068a003401e84150e061fac358888112aa116402080230f9a00ec499883e8077131c01d4023803e0004395803d0f3e0d1400684151086009c440895508b2010442f802510761ffc15a8299126620fc00b80290396008a020c6410519009e01280010e560b4c3dc82d10f9a0b3c00f879f068a003401e84150e0a190c13c81d30d9e037c013869e804b000400f8024805f00bc17e403d8002004441140018ad2000201dc25b09160d1435886b70c36217c44088670cf20a6c014839107720c2c0c285c6804f013c0678116802b165c15a834512aa16e450d846508c614c42a08251029e01dc18285e1092a0694023833d079e0d02000c02700760d1400088c7068a000400a8567103d00561a28001001a010400a803c80830d1400085650dd62094410804103ca000a020c345000200f6143875e8077007c01cc0110f2900d6209842111760032013c01f0e220d1400085690e41000e2c08002803f00440a482630889004600382950036004400382890aca1e7a00dc5710023001c000854f0aa60d142c085850af6006c3d0879f0f0e1e7445d80110e9e13ac50581d7125e02d427586db147209f400f8a2b012227341ec84bb0f36050419483db02e61e3c2418401085e0c9a00dc007003600042c2857b14661ee200dc0010af616042a985510a9e001c2b58843134e20fc008876903ae24bc13c895d11fe006c3e688ed05c60abc34f8241046621f425e83f5107629ac3ff84c108f9006e0eb801f1456139c276883b0ffe100419384470e92006c0bb40118522001e000857b068a001c2b28144800f00042bd85850b0200e40038011068a1e1c3a7879d10f222ea008c56b134e20fc3dc88790ed1001e01c8011000215ec2c285830b020d142a8854f0aaa093c01387cd006a1e8453a87910db210742b3879b0a26136400380d312da250435886bd0d6e14b4298861b0c5219e414e890905e606540a381ff0112182a013c24f068a154c2a780350f4229d43c3879d1176247c074841305c20b7c37a856701f21e6c05680270a26136439982bb088e250c4a088b307320c0419b878f0652115c1a74035806a15ac42189a7107e0784206889d106a1ffc35a89d2807300042bd8038802300042bd82cf0b0a160c2c08345007600f400887870ad61ee2008c91f04f200443b0403d8e26204c499870c807700042bd82cf0b0a160c1a2803900761e1c48f88ba8077027448f803480730d1408f872a80570fdc015403789860492015c58702c500160028816803f095c03e400f801e) (q (ReplayFast.packedGroup 5 0xf3445d805b0f1e001c3cd80170ade010c3d04009800a01e4003879b004e0f340898151022e038403d800d0076002434d800f0eda005c45d8003803a000c2b787a0800700040f280430f1e000c0294009800a01e40a88117001a00ec0e9807b02260384003879b004e0f340048019032600bc0dc83cb0eda005c51c842f00ee01fc04387890f42002c2b4859d0a3a1e7c2d686b70cf2243c02c805e8033001403c8151022e003401d81d300f6001c3cd8027079a023c0f881ed0eda005c282806f003201dc03f87a100ea15a401888bb0f3e0c5c021878e8033008c02885690095001e07a80070ae61e52002c039000a00dc01383cd0656290c0354005804e007c3cf83f3000a039406d879b005200ec01f801900ae01a44a88321005900fe013845f003e1e7c1f9857f000a036c260858d0d46195444083d30ab2146c2dd82cf007d00a6013845f0f36007c3cf83f30afe001407280e101b600a4260858d0d46195444083d3133615643c4851b05be00fe297806c8053009c1e6801d00b6013c195878f0d360214031401d83a6009c1e6890103e207cc0c9824300e61db400e805e80331e6c00f879f004e0fcc2bf8039000a03841e6804d098a163435186ab10be18ec015878f0052072c00c81b30ed900ae02a8419122a0d5434d81cf0121006607280e100aa2654007869a800b09ec013800500ae161c0e9803900320004013800500ae161c0e781d30d3600ac02780cf05c2019c0874005800a22e401ac0810d35006606180ab02ae00ec171801901bd00ae013878905c6266c0a9802b00c2016c4524005800a013c1678027079a22ec01a80390f3e033c087807102a600640f9803b09820b7c0208788804f009c000803f080e0044046403f804e24ac013891d00ae024c07c810b008e00042be803e8127024c01380e9022a016c02a891d03a6015c01d815d008e0f7a04ac055001a0452049c91f004f03d401387970aea15dc009408f84a60e9a030c0110fea0a2c2bb878e80830f9c03c858d1316245a01bc05b006e01040268060805b1a8c32a802c807f00fc07480190bf1019e00c803a80c301840708066811b023417c408587ee117c0454033891615f404284d50b12145435186a50d56217c33b863b121e12642a68193034600cc19983311352012c0e58a2a811b15d400082950025006e1ac801b004e1e4200dc01b0aee200a045c581011900b62c1802c80471064011400d82fa0032044c1750019021e225800c81070eb4006407f889e003203ec453001901ee0bc800c80f31054006407788a20032039c25504a600ea019c36d062200cc1d4400d801a1c9400f8158801b) (ReplayFast.packedGroup 3 0x17402f879f0a5215fc26a851500921a3c348867710fe00943c7808300a600541ab81930079000e01380070f36002c00480cf01861a6c00680e5001e1db40658017079a22ec001803a801b002c0028079012a17e408a400b8012033c061869b0302001c3cd878b004e0f3413881e5008a016c081878f00ca22ec24584c7064600041fb802501161a8c356846310be18f44d484a9067e14d42998305039a181c00d4009800a01e40048055001600ec07280890221002e004804f000a001c0e9800d001600d40e981ab04060642006c04f00b601e403d807d02220f2c010831b027e28e41af812e80171db40048001004e))) (q (ReplayFast.packedGroup 2 0x643cd84c5091601343b68079009614541a78301093219e434880fe8033020c0254017800e009c1e68015009a000c0058009019e030c34d800d01ca003c3b681cf07761e6c00281f30056090c3c783f70066260200ac0030016002406780c30d360034072800f0eda073c065800500f2001c3cd8027079a) (q (ReplayFast.packedGroup 1 0x2340004003803e1e7c14a8711003e1e7c14288d50f0e001c07a8013000e001401383cd0012033c061869b00160034072800f0006005400080170b12) (ReplayFast.packedGroup 0 0x2000c2bb80110009000e1458002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2021784 : (runProg 6 (evenMask 217) (s2021784,get4 s2021784 0) p2021784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2021784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1049 u5 5),Z2238,Z3496⟩,⟨(R u71 Z331 71),(R u32 (R u28 Z1399 28) 32),Z2482,Z3786⟩,⟨Z573,Z1712,(R u37 Z2716 37),Z3930⟩,⟨Z811,(R u101 Z1936 101),(R u63 (R u57 Z3010 57) 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1127,Z2268,Z3613⟩,⟨(R u1 Z398 1),(R (R Z1496 u89 89) u125 125),(R Z2567 u58 58),Z3854⟩,⟨(R Z625 u5 5),Z1765,Z2788,Z3951⟩,⟨Z882,(R u56 Z2028 56),(R u63 (R u57 Z3117 57) 63),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2344,Z3665⟩,⟨Z469,Z1533,Z2647,Z3881⟩,⟨Z702,Z1844,(R u56 Z2869 56),Z3972⟩,⟨Z906,(R Z2138 u58 58),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4055⟩⟩,⟨⟨Z261,(R u57 Z1248 57),(R u63 Z2392 63),Z3746⟩,⟨Z522,Z1591,(R u56 Z2664 56),Z3908⟩,⟨(R u32 Z761 32),(R u101 Z1892 101),(R u57 Z2928 57),Z3991⟩,⟨Z968,(R (R Z2219 u105 105) u123 123),Z3353,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4117,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1060,Z2254,Z3515⟩,⟨(R u7 Z343 7),(R u32 (R u28 Z1406 28) 32),Z2486,Z3792⟩,⟨Z581,Z1727,(R (R Z2748 u113 113) u125 125),Z3936⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1962 7) 37),Z3052,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1145 7),(R u37 Z2294 37),Z3619⟩,⟨(R u65 Z424 65),Z1500,Z2615,Z3861⟩,⟨Z635,Z1799,Z2806,Z3955⟩,⟨Z887,Z2033,(R (R Z3180 u58 58) u64 64),Z4038⟩⟩,⟨⟨Z178,(R u32 Z1196 32),Z2353,Z3707⟩,⟨Z478,Z1544,(R u56 Z2652 56),Z3885⟩,⟨(R u7 Z710 7),Z1854,(R (R u56 Z2883 56) u64 64),Z3977⟩,⟨Z915,(R Z2143 u58 58),Z3321,Z4059⟩⟩,⟨⟨(R Z270 u5 5),Z1331,Z2415,Z3759⟩,⟨Z529,(R u32 Z1609 32),Z2681,Z3916⟩,⟨(R u32 Z774 32),(R u101 Z1901 101),(R u122 (R u121 Z2975 121) 122),Z3996⟩,⟨Z993,Z2224,Z3386,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1083,Z2258,Z3543⟩,⟨(R u71 Z367 71),(R u32 (R u28 Z1411 28) 32),(R u57 Z2499 57),Z3828⟩,⟨(R Z595 u92 92),Z1734,Z2760,Z3942⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1988 71) 101),(R u122 Z3090 122),Z4023⟩⟩,⟨⟨⟨Z87,Z4147,Z87,Z87⟩,(R u71 Z1161 71),Z2330,Z3645⟩,⟨Z447,(R u32 Z1511 32),Z2620,Z3873⟩,⟨Z652,Z1818,(R u63 (R u56 Z2815 56) 63),Z3961⟩,⟨Z895,(R u57 Z2067 57),(R Z3208 u125 125),Z4042⟩⟩,⟨⟨Z182,(R u56 (R u32 Z1202 32) 56),Z2367,Z3713⟩,⟨Z482,(R u63 (R u32 Z1557 32) 63),Z2656,Z3898⟩,⟨(R u71 Z736 71),Z1867,(R u57 Z2920 57),Z3982⟩,⟨Z947,Z2191,Z3325,Z4080⟩⟩,⟨⟨Z290,Z1341,Z2440,Z3763⟩,⟨Z541,(R u32 (R u28 Z1618 28) 32),Z2688,Z3922⟩,⟨Z785,(R u37 Z1909 37),(R u122 (R u121 Z2979 121) 122),Z4001⟩,⟨(R Z1020 u92 92),Z2228,Z3427,Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4129,Z35,Z35⟩,Z1121,Z2264,Z3585⟩,⟨Z386,Z1447,(R Z2562 u58 58),Z3833⟩,⟨Z599,Z1754,(R u56 Z2768 56),Z3947⟩,⟨Z873,Z2011,(R u57 Z3110 57),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),Z2340,Z3654⟩,⟨Z459,(R u32 Z1515 32),(R Z2643 u113 113),Z3877⟩,⟨Z684,Z1830,(R (R Z2856 u120 120) u127 127),Z3967⟩,⟨Z902,(R u57 Z2080 57),(R (R u63 Z3233 63) u64 64),Z4047⟩⟩,⟨⟨Z186,(R (R Z1233 u96 96) u120 120),Z2382,Z3719⟩,⟨Z492,(R u63 Z1566 63),(R u56 Z2660 56),Z3903⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3987⟩,⟨Z954,Z2205,Z3333,Z4086⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2460 u64 64),Z3778⟩,⟨(R u28 Z549 28),(R u37 (R u1 Z1672 1) 37),(R Z2696 u120 120),Z3926⟩,⟨Z797,(R u37 Z1913 37),(R u122 Z2998 122),Z4008⟩,⟨Z1025,Z2234,Z3458,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1050,Z2239,Z3500⟩,⟨(R u71 (R Z333 u69 69) 71),(R u32 (R u28 Z1400 28) 32),Z2483,Z3787⟩,⟨Z574,Z1723,(R u37 Z2719 37),Z3933⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),(R u63 (R u57 Z3011 57) 63),Z4014⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4137,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2269,Z3614⟩,⟨(R u1 Z404 1),(R Z1497 u125 125),(R Z2590 u113 113),Z3858⟩,⟨Z626,Z1773,Z2798,Z3952⟩,⟨Z883,Z2029,(R u63 (R u57 Z3118 57) 63),Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4165,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2345,Z3666⟩,⟨Z470,Z1534,(R u56 Z2648 56),Z3882⟩,⟨Z704,Z1848,(R u56 Z2875 56),Z3973⟩,⟨Z907,(R Z2140 u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4056⟩⟩,⟨⟨Z264,Z1288,(R u63 Z2394 63),Z3756⟩,⟨Z523,(R (R Z1603 u96 96) u127 127),(R u56 Z2666 56),Z3912⟩,⟨(R u32 Z768 32),(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58),Z3992⟩,⟨Z969,(R (R Z2220 u105 105) u123 123),Z3373,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1064,Z2255,Z3519⟩,⟨(R u71 Z361 71),(R u32 (R u28 Z1407 28) 32),(R u57 Z2490 57),Z3823⟩,⟨Z583,Z1728,Z2753,Z3939⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),(R u28 Z3072 28),Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3620⟩,⟨(R (R Z436 u89 89) u105 105),(R u32 Z1501 32),Z2616,Z3862⟩,⟨Z637,Z1813,(R u56 Z2807 56),Z3957⟩,⟨Z891,Z2052,(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨Z179,(R u56 (R u32 Z1197 32) 56),Z2356,Z3708⟩,⟨Z479,(R Z1550 u96 96),(R u56 Z2653 56),Z3886⟩,⟨(R u7 Z719 7),Z1861,(R (R u56 Z2884 56) u64 64),Z3978⟩,⟨Z917,(R Z2165 u105 105),Z3322,Z4060⟩⟩,⟨⟨Z284,(R u122 Z1332 122),(R Z2432 u127 127),Z3760⟩,⟨Z531,(R u32 (R u28 Z1611 28) 32),Z2682,Z3919⟩,⟨(R u32 Z777 32),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2976 121) 122),Z3997⟩,⟨Z999,Z2225,Z3390,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1098,Z2259,Z3563⟩,⟨(R u71 Z368 71),(R u32 (R u28 Z1412 28) 32),(R u57 Z2503 57),Z3829⟩,⟨(R Z596 u92 92),Z1735,(R u56 Z2764 56),Z3943⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),(R u122 Z3092 122),Z4024⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u71 Z1163 71),Z2332,Z3651⟩,⟨Z450,(R u32 Z1512 32),Z2630,Z3874⟩,⟨Z675,Z1819,(R u63 Z2817 63),Z3962⟩,⟨Z897,(R u57 Z2070 57),(R u63 Z3225 63),Z4043⟩⟩,⟨⟨Z183,Z1209,Z2368,Z3715⟩,⟨Z483,(R u63 (R u32 Z1560 32) 63),Z2657,Z3899⟩,⟨(R u71 Z739 71),Z1868,(R u57 Z2921 57),Z3983⟩,⟨Z948,Z2193,Z3327,Z4083⟩⟩,⟨⟨Z293,Z1367,Z2442,Z3764⟩,⟨Z545,(R (R u32 Z1630 32) u64 64),Z2689,Z3923⟩,⟨Z788,(R u37 Z1910 37),(R u122 (R u121 Z2980 121) 122),Z4004⟩,⟨(R Z1021 u92 92),Z2229,Z3430,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1123,Z2265,Z3589⟩,⟨Z387,Z1469,(R Z2563 u58 58),Z3835⟩,⟨Z602,Z1761,Z2770,Z3948⟩,⟨Z877,Z2022,(R u57 Z3111 57),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4155,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2341,Z3656⟩,⟨Z460,(R u32 Z1516 32),(R (R Z2644 u113 113) u123 123),Z3878⟩,⟨Z685,Z1839,(R (R Z2857 u120 120) u127 127),Z3968⟩,⟨Z903,Z2117,(R (R u63 Z3234 63) u64 64),Z4048⟩⟩,⟨⟨Z187,(R u57 Z1242 57),Z2383,Z3721⟩,⟨Z493,(R u63 Z1571 63),Z2661,Z3904⟩,⟨(R u71 Z748 71),(R u101 Z1889 101),(R u57 Z2925 57),Z3988⟩,⟨Z958,Z2214,Z3337,Z4087⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2461 u64 64),Z3780⟩,⟨(R u28 Z552 28),(R u37 (R u1 Z1677 1) 37),(R Z2699 u120 120),Z3927⟩,⟨Z799,(R u37 Z1915 37),(R u63 (R u57 Z3000 57) 63),Z4009⟩,⟨Z1030,Z2235,Z3470,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1051,Z2241,Z3501⟩,⟨Z334,(R u32 (R u28 Z1401 28) 32),Z2484,Z3789⟩,⟨Z576,Z1724,(R u101 Z2729 101),Z3934⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),(R u63 (R u57 Z3012 57) 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),Z2270,Z3615⟩,⟨(R u65 Z415 65),(R (R Z1498 u89 89) u125 125),Z2594,Z3859⟩,⟨Z628,Z1787,Z2799,Z3953⟩,⟨Z884,(R u56 Z2030 56),Z3158,Z4036⟩⟩,⟨⟨Z141,(R u56 (R u32 Z1191 32) 56),Z2346,Z3670⟩,⟨Z472,Z1536,Z2649,Z3883⟩,⟨Z705,Z1852,(R (R u56 Z2880 56) u64 64),Z3974⟩,⟨Z909,(R Z2141 u58 58),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4057⟩⟩,⟨⟨Z265,(R u28 Z1302 28),(R u63 Z2401 63),Z3757⟩,⟨Z525,(R (R Z1604 u96 96) u127 127),Z2667,Z3913⟩,⟨(R u32 Z772 32),(R u101 Z1898 101),(R u122 (R u121 Z2973 121) 122),Z3993⟩,⟨Z970,(R (R Z2222 u105 105) u123 123),Z3384,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u69 69),Z2256,Z3531⟩,⟨(R u71 Z365 71),(R u28 Z1408 28),(R u57 Z2493 57),Z3826⟩,⟨Z587,Z1729,(R u56 Z2755 56),Z3940⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1973 7) 37),(R (R Z3073 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4144,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1151,(R u101 Z2317 101),Z3635⟩,⟨Z440,(R u32 Z1502 32),Z2618,Z3863⟩,⟨(R Z647 u69 69),Z1814,(R u63 (R u56 Z2808 56) 63),Z3958⟩,⟨Z892,Z2055,(R Z3183 u58 58),Z4040⟩⟩,⟨⟨Z180,(R u32 Z1199 32),Z2365,Z3710⟩,⟨Z480,(R Z1552 u96 96),(R u56 Z2654 56),Z3895⟩,⟨(R u7 Z722 7),Z1865,(R (R u56 Z2885 56) u64 64),Z3980⟩,⟨Z938,Z2170,Z3323,Z4062⟩⟩,⟨⟨Z285,(R u122 Z1334 122),(R Z2434 u127 127),Z3761⟩,⟨Z535,(R u32 (R u28 Z1612 28) 32),Z2683,Z3920⟩,⟨(R u32 Z778 32),(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122),Z3999⟩,⟨(R Z1017 u92 92),Z2226,Z3417,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4126,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,Z2262,Z3570⟩,⟨(R u71 Z369 71),(R u32 (R u28 Z1413 28) 32),Z2541,Z3830⟩,⟨(R Z597 u92 92),Z1752,(R u56 Z2766 56),Z3944⟩,⟨Z868,(R u101 (R u71 Z1999 71) 101),(R (R Z3103 u92 92) u123 123),Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),Z2333,Z3652⟩,⟨Z456,(R u32 Z1513 32),(R (R Z2641 u113 113) u123 123),Z3875⟩,⟨Z678,Z1824,(R u63 Z2824 63),Z3963⟩,⟨Z899,(R u57 Z2074 57),(R u63 Z3231 63),Z4044⟩⟩,⟨⟨Z184,Z1220,Z2375,Z3716⟩,⟨Z489,(R u63 (R u32 Z1562 32) 63),(R u56 Z2658 56),Z3900⟩,⟨(R u71 Z742 71),Z1869,(R u57 Z2922 57),Z3985⟩,⟨Z950,Z2194,Z3328,Z4084⟩⟩,⟨⟨(R Z297 u69 69),Z1384,(R Z2456 u64 64),Z3775⟩,⟨Z546,Z1659,Z2693,Z3924⟩,⟨Z791,(R u37 Z1911 37),(R u122 (R u121 Z2981 121) 122),Z4005⟩,⟨(R Z1022 u92 92),Z2230,Z3443,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1125,Z2266,Z3593⟩,⟨(R u1 Z389 1),Z1470,(R Z2565 u58 58),Z3837⟩,⟨Z606,Z1762,Z2771,Z3949⟩,⟨Z879,(R u56 Z2023 56),(R u57 Z3112 57),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4156,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2342,Z3658⟩,⟨Z461,Z1531,(R Z2645 u123 123),Z3879⟩,⟨Z699,Z1841,(R u56 Z2862 56),Z3970⟩,⟨Z904,Z2126,(R (R u63 Z3235 63) u64 64),Z4052⟩⟩,⟨⟨Z190,(R u57 Z1244 57),(R u63 Z2385 63),Z3722⟩,⟨Z514,(R u63 Z1572 63),Z2662,Z3905⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),(R u57 Z2926 57),Z3989⟩,⟨Z961,(R (R Z2217 u105 105) u123 123),Z3339,Z4088⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2469,Z3782⟩,⟨(R u28 Z558 28),(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3928⟩,⟨Z802,(R u101 Z1932 101),(R u57 Z3001 57),Z4010⟩,⟨Z1032,Z2236,Z3477,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,Z2253,Z3506⟩,⟨(R u7 Z337 7),(R u32 (R u28 Z1405 28) 32),Z2485,Z3791⟩,⟨Z579,Z1726,(R u101 Z2742 101),Z3935⟩,⟨(R u1 Z828 1),Z1957,(R u57 Z3013 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),(R u37 Z2278 37),Z3618⟩,⟨(R u65 Z418 65),(R (R Z1499 u89 89) u125 125),Z2600,Z3860⟩,⟨Z631,Z1788,(R Z2800 u120 120),Z3954⟩,⟨Z885,(R u56 Z2031 56),(R (R Z3179 u58 58) u64 64),Z4037⟩⟩,⟨⟨Z162,(R u32 Z1193 32),Z2348,Z3691⟩,⟨Z477,Z1543,Z2650,Z3884⟩,⟨(R u7 Z707 7),Z1853,(R (R u56 Z2881 56) u64 64),Z3975⟩,⟨Z910,(R Z2142 u58 58),Z3319,Z4058⟩⟩,⟨⟨Z267,(R Z1313 u58 58),Z2404,Z3758⟩,⟨Z526,(R u32 (R u28 Z1607 28) 32),Z2677,Z3915⟩,⟨Z773,(R u101 Z1899 101),(R u122 (R u121 Z2974 121) 122),Z3994⟩,⟨(R u28 Z988 28),Z2223,Z3385,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2257,Z3534⟩,⟨(R u71 Z366 71),(R u28 Z1409 28),(R u57 Z2497 57),Z3827⟩,⟨(R Z593 u92 92),Z1732,Z2758,Z3941⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),(R u122 Z3089 122),Z4022⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1158 71),Z2329,Z3644⟩,⟨Z444,(R u32 Z1504 32),Z2619,Z3868⟩,⟨(R Z651 u69 69),Z1817,(R u63 (R u56 Z2811 56) 63),Z3960⟩,⟨Z894,(R Z2061 u120 120),(R (R Z3184 u58 58) u64 64),Z4041⟩⟩,⟨⟨Z181,(R u56 (R u32 Z1200 32) 56),Z2366,Z3712⟩,⟨Z481,Z1553,Z2655,Z3896⟩,⟨(R u7 Z723 7),Z1866,(R u57 Z2919 57),Z3981⟩,⟨Z945,Z2175,Z3324,Z4063⟩⟩,⟨⟨Z287,(R (R Z1335 u89 89) u92 92),Z2435,Z3762⟩,⟨Z538,(R u32 (R u28 Z1617 28) 32),Z2687,Z3921⟩,⟨Z780,(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122),Z4000⟩,⟨(R Z1018 u92 92),Z2227,Z3424,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1104,Z2263,Z3572⟩,⟨(R u71 Z370 71),(R u28 Z1418 28),Z2557,Z3831⟩,⟨(R Z598 u92 92),Z1753,(R u56 Z2767 56),Z3946⟩,⟨Z871,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3106 57) 63),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),Z2335,Z3653⟩,⟨Z458,(R u32 Z1514 32),(R (R Z2642 u113 113) u123 123),Z3876⟩,⟨Z683,Z1829,Z2845,Z3964⟩,⟨Z901,(R u57 Z2076 57),(R (R u63 Z3232 63) u64 64),Z4045⟩⟩,⟨⟨Z185,(R (R Z1232 u96 96) u120 120),Z2376,Z3718⟩,⟨Z491,(R u63 (R u32 Z1563 32) 63),(R u56 Z2659 56),Z3902⟩,⟨(R u71 Z745 71),Z1870,(R u57 Z2923 57),Z3986⟩,⟨Z952,Z2195,Z3331,Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1388 u89 89) u92 92),(R Z2458 u64 64),Z3776⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),(R Z2694 u120 120),Z3925⟩,⟨Z795,(R u37 Z1912 37),(R u122 (R u121 Z2982 121) 122),Z4007⟩,⟨Z1023,Z2231,Z3449,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1126,Z2267,Z3596⟩,⟨(R u1 Z392 1),(R (R Z1495 u89 89) u125 125),(R Z2566 u58 58),Z3840⟩,⟨(R Z621 u5 5),Z1763,Z2786,Z3950⟩,⟨Z880,(R u56 Z2025 56),(R u63 (R u57 Z3116 57) 63),Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4159,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2343,Z3663⟩,⟨Z467,Z1532,(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨Z700,Z1842,(R u56 Z2863 56),Z3971⟩,⟨Z905,Z2132,(R (R u63 Z3236 63) u64 64),Z4053⟩⟩,⟨⟨Z247,(R u57 Z1245 57),(R u63 Z2388 63),Z3724⟩,⟨Z520,Z1590,Z2663,Z3906⟩,⟨Z758,(R u101 Z1891 101),(R u57 Z2927 57),Z3990⟩,⟨Z966,(R Z2218 u105 105),Z3341,Z4089⟩⟩,⟨⟨(R u71 Z330 71),(R u32 (R u28 Z1395 28) 32),Z2481,Z3784⟩,⟨(R u28 Z560 28),(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3929⟩,⟨(R Z808 u96 96),(R u101 Z1934 101),(R u57 Z3002 57),Z4011⟩,⟨(R Z1046 u5 5),Z2237,Z3495,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2021784 ok2021784)
