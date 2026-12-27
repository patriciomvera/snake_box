import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (lf 1204357) (lf 15101305051) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 1941613) (lf 53330676293661) (lf 53330676293661)) (node (lf 103366442500260) (lf 17248952545) (lf 103366442500260) (lf 103366442500260)) (node (lf 1679557) (lf 92369446043676) (lf 1679557) (lf 1679557))) (node (node (lf 918828892453707908) (lf 141302345490653) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351813) (lf 13577312605488242360368) (lf 1351813) (lf 1351813)) (node (lf 3825541145) (lf 3522857) (lf 3825541145) (lf 3825541145)) (node (lf 1513262256791027728) (lf 109963377180726) (lf 1513262256791027728) (lf 1513262256791027728))) (node (node (lf 1220755) (lf 129757942939812) (lf 1220755) (lf 1220755)) (node (lf 8560118009301034107016) (lf 16577781975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738221912093) (lf 3424599) (lf 35738221912093) (lf 35738221912093)) (node (lf 188022797303895) (lf 1966192) (lf 188022797303895) (lf 188022797303895))) (node (node (lf 101715094446217) (lf 7047274537) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695639569) (lf 17248919741) (lf 62125695639569) (lf 62125695639569)) (node (lf 69823350956087) (lf 3424633) (lf 69823350956087) (lf 69823350956087)) (lf 5973286937))) (node (node (node (lf 10000343173) (lf 15101305037) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 1974509) (lf 12013887651) (lf 12013887651)) (node (lf 103366442385556) (lf 3416479) (lf 103366442385556) (lf 103366442385556)) (node (lf 15436677319) (lf 123155772080156) (lf 15436677319) (lf 15436677319))) (node (node (lf 5435957257) (lf 1859747) (lf 5435957257) (lf 5435957257)) (node (lf 127005875314855) (lf 2023651) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953526441) (lf 3522871) (lf 12953526441) (lf 12953526441)) (node (lf 1794259) (lf 1523770) (lf 1794259) (lf 1794259))) (node (node (lf 1286293) (lf 1612349146718330918) (lf 1286293) (lf 1286293)) (node (lf 1053937981860438178) (lf 2089211) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12685107373) (lf 3440993) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 126457259802696) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7969822190145161560200) (lf 7047028777) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466531) (lf 140754267504828) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 3383707) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 14564384921))) (node (node (node (lf 13221798021) (lf 1826911) (lf 13221798021) (lf 13221798021)) (node (lf 11342749859) (lf 1941677) (lf 11342749859) (lf 11342749859)) (node (lf 1396146674501730326) (lf 3383707) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 12101532535098593320968) (lf 105564391079976) (lf 12101532535098593320968) (lf 12101532535098593320968))) (node (node (lf 10134659219) (lf 15235326117) (lf 10134659219) (lf 10134659219)) (node (lf 1384489) (lf 2056403) (lf 1384489) (lf 1384489)) (node (lf 1414164371881812010) (lf 3375425) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14832787653) (lf 109964048269376) (lf 14832787653) (lf 14832787653))) (node (node (lf 100615582834835) (lf 8781695141208057757862) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 17114816747) (lf 11745452199) (lf 11745452199)) (node (lf 1548461) (lf 3457383) (lf 1548461) (lf 1548461)) (node (lf 9076798001593970114710) (lf 131955757547606) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 120409073901723) (lf 132506789404841) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 2089087) (lf 12550824083) (lf 12550824083)) (node (lf 141300197728441) (lf 92369177608216) (lf 141300197728441) (lf 141300197728441)) (lf 14564270233))) (node (node (node (lf 92919001325701) (lf 140202833862871) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384613) (lf 140203773485287) (lf 1384613) (lf 1384613)) (node (lf 3825655849) (lf 3260687) (lf 3825655849) (lf 3825655849)) (node (lf 14832738501) (lf 109962706092076) (lf 14832738501) (lf 14832738501))) (node (node (lf 7748434236364146507923) (lf 129757943185604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6789194545579406164104) (lf 1126035161941164210) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9224218816401005428890) (lf 3547567) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118761350267028) (lf 1638472) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 963870386419851410) (lf 1908841) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737416605737) (lf 17249034477) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738356244535) (lf 3441009) (lf 35738356244535) (lf 35738356244535)) (lf 5973401673)) (node (node (lf 10671579287) (lf 1080992019110232232) (lf 10671579287) (lf 10671579287)) (node (lf 12013838485) (lf 9445881521099733975230) (lf 12013838485) (lf 12013838485)) (node (lf 9445602264933327044768) (lf 109961363914776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 14698569883)))) (node (node (node (node (lf 1335429) (lf 1810651) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 16175177963) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366442500244) (lf 17248952513) (lf 103366442500244) (lf 103366442500244)) (node (lf 1613957) (lf 1277980) (lf 1613957) (lf 1613957))) (node (node (lf 148437157003280) (lf 9445746397716005191840) (lf 148437157003280) (lf 148437157003280)) (node (lf 1368103) (lf 141303419314353) (lf 1368103) (lf 1368103)) (node (lf 12953526455) (lf 3359031) (lf 12953526455) (lf 12953526455)) (node (lf 1080987069898653896) (lf 117659958689846) (lf 1080987069898653896) (lf 1080987069898653896))) (node (node (lf 10268876933) (lf 1892455) (lf 10268876933) (lf 10268876933)) (node (lf 1400875) (lf 16577781943) (lf 1400875) (lf 1400875)) (node (lf 12953559227) (lf 3539287) (lf 12953559227) (lf 12953559227)) (node (lf 1540282755513507862) (lf 2080894) (lf 1540282755513507862) (lf 1540282755513507862))) (node (node (lf 7969822190145161576596) (lf 57731273269289) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 17248788669) (lf 132503030849705) (lf 132503030849705)) (node (lf 69823216705591) (lf 3449251) (lf 69823216705591) (lf 69823216705591)) (lf 12691792317210438467608))) (node (node (node (lf 10000375941) (lf 1810637) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 16175177933) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1499191) (lf 3449251) (lf 1499191) (lf 1499191)) (node (lf 15436792007) (lf 126454307012636) (lf 15436792007) (lf 15436792007))) (node (node (lf 10805715081) (lf 15504007331) (lf 10805715081) (lf 10805715081)) (node (lf 127005875298467) (lf 2023635) (lf 127005875298467) (lf 127005875298467)) (node (lf 12953526425) (lf 3359035) (lf 12953526425) (lf 12953526425)) (node (lf 1728659) (lf 109963645616186) (lf 1728659) (lf 1728659))) (node (node (lf 1220741) (lf 196819561537574) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 2056427) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12685107357) (lf 3490145) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571222) (lf 131954818023496) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1269787) (lf 16175145191) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 140754267373756) (lf 1466515) (lf 1466515)) (node (lf 11806208975238779568160) (lf 3408255) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 123709622509721))) (node (node (node (lf 1122313) (lf 69825498701911) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 1957999) (lf 11611185315) (lf 11611185315)) (node (lf 9076653869361651925142) (lf 3227913) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8560262138234951729288) (lf 1376296) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 10403094675) (lf 15906709701) (lf 10403094675) (lf 10403094675)) (node (lf 89464347826477860678582308) (lf 1859795) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1414164371881811994) (lf 3440961) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832672917) (lf 117660629778496) (lf 14832672917) (lf 14832672917))) (node (node (lf 118209782161559) (lf 9076843046387410583718) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 17114816731) (lf 12819226795) (lf 12819226795)) (node (lf 1548445) (lf 3539303) (lf 1548445) (lf 1548445)) (node (lf 1777753) (lf 139652339056726) (lf 1777753) (lf 1777753))) (node (node (lf 120409073868947) (lf 16175145161) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090995) (lf 210015244632158) (lf 12685090995) (lf 12685090995)) (node (lf 141300197695665) (lf 100065759117336) (lf 141300197695665) (lf 141300197695665)) (lf 1008925627905540248))) (node (node (node (lf 110512261243017) (lf 140202699612375) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342749829) (lf 1144046262788374702) (lf 11342749829) (lf 11342749829)) (node (lf 3825655833) (lf 3424537) (lf 3825655833) (lf 3825655833)) (node (lf 15906480325) (lf 117659287601196) (lf 15906480325) (lf 15906480325))) (node (node (lf 1220629) (lf 129757943185572) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034123428) (lf 17114783975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1548349) (lf 3457353) (lf 1548349) (lf 1548349)) (node (lf 120960373522580) (lf 1753174) (lf 120960373522580) (lf 120960373522580))) (node (node (lf 1253401) (lf 7584161895) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 17249034461) (lf 62125695672361) (lf 62125695672361)) (node (lf 69823350956091) (lf 3482023) (lf 69823350956091) (lf 69823350956091)) (lf 5973401625)) (node (node (lf 14966579351) (lf 15906726059) (lf 14966579351) (lf 14966579351)) (node (lf 12685090981) (lf 17249067249) (lf 12685090981) (lf 12685090981)) (node (lf 13758963909) (lf 117657945423896) (lf 13758963909) (lf 13758963909)) (lf 16846119067)))) (node (node (node (node (lf 1335443) (lf 14832853149) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 16175177963) (lf 123708011454617) (lf 123708011454617)) (node (lf 101167016476820) (lf 17248821441) (lf 101167016476820) (lf 101167016476820)) (node (lf 127008023060679) (lf 109961632350236) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1302673) (lf 1892579) (lf 1302673) (lf 1302673)) (node (lf 56628540153895) (lf 9445818464107210014928) (lf 56628540153895) (lf 56628540153895)) (node (lf 12416639145) (lf 3424567) (lf 12416639145) (lf 12416639145)) (node (lf 1008921229187940496) (lf 131953610063926) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 10268876933) (lf 61029942616103) (lf 10268876933) (lf 10268876933)) (node (lf 102816082649251) (lf 16577650871) (lf 102816082649251) (lf 102816082649251)) (node (lf 12685107357) (lf 3277145) (lf 12685107357) (lf 12685107357)) (node (lf 135804250415255) (lf 117661166649416) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 7969822186296669536392) (lf 7584161865) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499315) (lf 15906611389) (lf 1499315) (lf 1499315)) (node (lf 1581121) (lf 3473785) (lf 1581121) (lf 1581121)) (lf 15101272279))) (node (node (node (lf 11074183301) (lf 1810589) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 16175177901) (lf 1351717) (lf 1351717)) (node (lf 1396149973103861798) (lf 3514795) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1646665) (lf 131951865233436) (lf 1646665) (lf 1646665))) (node (node (lf 14027202705) (lf 15638225093) (lf 14027202705) (lf 14027202705)) (node (lf 819750800968704162) (lf 2023603) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12416524441) (lf 3391803) (lf 12416524441) (lf 12416524441)) (node (lf 14430134419) (lf 117660227125306) (lf 14430134419) (lf 14430134419))) (node (node (lf 1237015) (lf 1612349146718330918) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488437388) (lf 2056411) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1581245) (lf 3359079) (lf 1581245) (lf 1581245)) (node (lf 9076770979996205891734) (lf 139651399532616) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 102814874558611) (lf 15638257865) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388643) (lf 137454792966332) (lf 12282388643) (lf 12282388643)) (node (lf 11806208975238511067168) (lf 3441023) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 15101272265))) (node (node (node (lf 40134926082057) (lf 123710025195735) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351843) (lf 69826572574823) (lf 1351843) (lf 1351843)) (node (lf 1515577) (lf 3326217) (lf 1515577) (lf 1515577)) (node (lf 1925339) (lf 109962437656616) (lf 1925339) (lf 1925339))) (node (node (lf 10403111059) (lf 15637979301) (lf 10403111059) (lf 10403111059)) (node (lf 89464347826474012186542088) (lf 1859763) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9224227824150620029098) (lf 3506497) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120960776290500) (lf 131954281152576) (lf 120960776290500) (lf 120960776290500))) (node (node (lf 819742003801809042) (lf 9076870068535266164902) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1450033) (lf 16846250171) (lf 1450033) (lf 1450033)) (node (lf 12684992669) (lf 3285391) (lf 12684992669) (lf 12684992669)) (lf 53332287348809)) (node (node (lf 4228112407) (lf 16175145129) (lf 4228112407) (lf 4228112407)) (node (lf 12416606373) (lf 210015244632126) (lf 12416606373) (lf 12416606373)) (node (lf 141300197695649) (lf 105563317338136) (lf 141300197695649) (lf 141300197695649)) (lf 16846135515))) (node (node (node (lf 900812294115631236) (lf 1843297) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417381) (lf 1974385) (lf 1417381) (lf 1417381)) (node (lf 4362543145) (lf 3375401) (lf 4362543145) (lf 4362543145)) (node (lf 62128917192777) (lf 102266795671606) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 10268876947) (lf 127558517031076) (lf 10268876947) (lf 10268876947)) (node (lf 8560081976655523119240) (lf 17114783959) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738222026797) (lf 3342673) (lf 35738222026797) (lf 35738222026797)) (node (lf 120960776175764) (lf 1835104) (lf 120960776175764) (lf 120960776175764))) (node (node (lf 84628054252200188107210772) (lf 62129454243881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446957) (lf 17249034429) (lf 62126769446957) (lf 62126769446957)) (node (lf 35738356211759) (lf 3252619) (lf 35738356211759) (lf 35738356211759)) (lf 6510288969)) (node (node (lf 35736342732825) (lf 16040943787) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685090965) (lf 17249067233) (lf 12685090965) (lf 12685090965)) (node (lf 13758963909) (lf 131951596797976) (lf 13758963909) (lf 13758963909)) (lf 9224371956933029675162)))) (node (node (node (node (lf 10872832132) (lf 1843421) (lf 10872832132) (lf 10872832132)) (node (lf 11476983971) (lf 1941739) (lf 11476983971) (lf 11476983971)) (node (lf 103366039732372) (lf 1157564758318907584) (lf 103366039732372) (lf 103366039732372)) (node (lf 14362935495) (lf 117658213859356) (lf 14362935495) (lf 14362935495))) (node (node (lf 11678236816) (lf 1925347) (lf 11678236816) (lf 11678236816)) (node (lf 127004935774371) (lf 9445818464107210014896) (lf 127004935774371) (lf 127004935774371)) (node (lf 12416639129) (lf 3473719) (lf 12416639129) (lf 12416639129)) (node (lf 1761491) (lf 105565599039546) (lf 1761491) (lf 1761491))) (node (node (lf 1253525) (lf 196819964199015) (lf 1253525) (lf 1253525)) (node (lf 129205167022243) (lf 206715166064696) (lf 129205167022243) (lf 129205167022243)) (node (lf 1548475) (lf 3375457) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061571270) (lf 123158724870216) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7969822190145161576584) (lf 7584161833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1532083) (lf 140754267504860) (lf 1532083) (lf 1532083)) (node (lf 96716463925156082222497824) (lf 3359103) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 14564384969))) (node (node (node (lf 13221666949) (lf 14832738461) (lf 13221666949) (lf 13221666949)) (node (lf 11342749859) (lf 1941709) (lf 11342749859) (lf 11342749859)) (node (lf 1396149973103861782) (lf 3547567) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 48933703852041) (lf 100066832859176) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 7674638256168252833928) (lf 15906660517) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1035927981531652258) (lf 2056419) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 864792845495894168) (lf 3350935) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14698569875) (lf 1572928) (lf 14698569875) (lf 14698569875))) (node (node (lf 47832447000599) (lf 9076870068535266394278) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 2056379) (lf 16040468655) (lf 16040468655)) (node (lf 12953559213) (lf 3424615) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 120409073885339) (lf 15638257833) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388627) (lf 140753327849660) (lf 12282388627) (lf 12282388627)) (node (lf 11806208974138999439392) (lf 85772107743256) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15101272217))) (node (node (node (lf 1188989885655154697) (lf 140202833862875) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11342749829) (lf 132507192090855) (lf 11342749829) (lf 11342749829)) (node (lf 35737953558569) (lf 3244303) (lf 35737953558569) (lf 35737953558569)) (node (lf 15705260236) (lf 1409068) (lf 15705260236) (lf 15705260236))) (node (node (lf 12013756563) (lf 15906414757) (lf 12013756563) (lf 12013756563)) (node (lf 89464347826477860678582280) (lf 1728691) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9224227824150620029082) (lf 3522881) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120960776290452) (lf 139650862661696) (lf 120960776290452) (lf 120960776290452))) (node (node (lf 963870386419859607) (lf 9076870067985174806694) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62125695688745) (lf 16846119099) (lf 62125695688745) (lf 62125695688745)) (node (lf 1564735) (lf 3375473) (lf 1564735) (lf 1564735)) (lf 6510288983)) (node (node (lf 10805829783) (lf 15638012073) (lf 10805829783) (lf 10805829783)) (node (lf 12416606357) (lf 210015244501054) (lf 12416606357) (lf 12416606357)) (node (lf 9445602264933595480224) (lf 1245208) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 14832853147))) (node (node (node (lf 900812294652502148) (lf 12986944728738600517664) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611185285) (lf 13577312605488510992432) (lf 11611185285) (lf 11611185285)) (node (lf 4362543129) (lf 3424553) (lf 4362543129) (lf 4362543129)) (node (lf 62128917192721) (lf 1490998) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 10268876947) (lf 129757540286628) (lf 10268876947) (lf 10268876947)) (node (lf 8560118005452542083208) (lf 17114783927) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738222026781) (lf 3359063) (lf 35738222026781) (lf 35738222026781)) (node (lf 1761367) (lf 1884262) (lf 1761367) (lf 1761367))) (node (node (lf 88520954929301) (lf 7047274569) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 17248919773) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738356211743) (lf 3375481) (lf 35738356211743) (lf 35738356211743)) (lf 6510288921)) (node (node (lf 53328528777241) (lf 9224444023324234498218) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416491669) (lf 17249067201) (lf 12416491669) (lf 12416491669)) (node (lf 1646789) (lf 139648178307096) (lf 1646789) (lf 1646789)) (lf 1810525)))))
set_option maxRecDepth 524288 in
private def p2471845 : Prog := (q (q (ReplayFast.packedGroup 6 0xd9c1b6831106160cc41a7816d02d6092406a813b014602e4080810900120a7a035c16505e20a74183820704b201441bc811f007600cc1ca827901be08940b6833106660c441858361058e074c0ed83c5034e0b0403781b5074208d411980e508160b740804033825e055c0ad83ab059e051c0818101026e00cc204405180d603dc1d8803b008e04bc0ab8103020a051c20483ab02b605641e683a1057e0144089412f81ca039c1f383a080d703dc1d8812f078e00ec03583cd05f60f2c0238131020a042415b80eb01d20b8c10d413180760264204839501d606ac08e826701be040c09d82e302d206dc19981d307e103de01d8047029a03da097c03b008e081c0f781b7056e06ac07e406b807601ac02381a703d204ba07fc30f065101ae1e280ff04260bdc1b6830b06820dac184832d043a0594178806a825f06dc17180f782060424075840880d70f1401d8307079e0a240e18047009a00e415a80eb01d2102407b40398206041409d814708120eac01c806b026503fe01d82b70356011c07ec409020903ee1b4836681670d3c1b1836c80df0d9c1918161021e0bdc026804f0422072c1e2403b807603fc03782a905560ab4059812d013204a41bc823f04760ec412c8275079603ec17181b3020d03ee08a82ed027605440a980fd07320e140db80dd00fa074c07ac0f502dd02ce03782ab055203fc01d822d074204541ca80b305da04ec0a8814d028e03f407d839907620eac0db823b01b205640e9825902d203d61ef82c681e70d8c1b040b3872a01bc156822d074204540ff82e3040e08341e3838501e60ec40978047020e023404e80b3073103ce1ca806f045a0e8408a830305fe04ac1e583cd06f20a0413381df078a0b1c160835f07920c44052829501870d3412440b3878e020406c814102de0ccc19a830b061a0c7c1a580c30792029413080b281870f1c16082bb078a0f3c11783cc80df03fc01d822d074201bc095812d07620e5406182ed07ba074411380f5081206ac15c40c3822a04ec0a8814701e603ec1cc83ab01b205640b4833106220c8c195810d0262028c05280c30792089411f82b90116060c0b3c1ab000d01be07f803b045a0e8408a837900de0f2c18082fb06060f1c1e683b1025e077c041816104ea026411d81d1044a0bb41e4813b02d60cc4199831106160c8c1b38361021a0bd412282c680df0de407f803b045a0e8408a8171076204bc037809905fa0f1c0ef808303a20bb409d8151028e0e641d580dd02b2059c199830b06c20b1c12c825b047608941e441d187ba089c11f818303620a7c15c417181fe00ec116817102520bb414083dd078a089c0d382b901ea03ac07480f783a208fa037c3cd053a0de407f803b045a0e8408a83b1025e0c1c0b0820705da04ec0a8815307320e1406e807d02ce0cc4188832306ce043417a80a305260a541e4822504de093a01dc28f050e065c17082df035203dc01d8041037608dc083403b85be0a3c1438197035203dc16c829107320a241e582e1045a0e8408a8409020e012c023800706f200ec114806f05720bfc182812905820f341e383950792077c1338325814a0a54163831b84920f941af40f781ee03ac074821b837607460c1800680df0de40d483a1022a04bc04c806f079a0af410d81fd006a07440c4822504de08f415c82db83060a7e075807981d2001a01ac079006a0152037c3cb076203740d482f100de013418381e5042a01760e581c90582062201dc37907420f1402781a9022a076c14081290762037403783cd05fa0f1c0f98083036e00ec024805d070a0c6c0a0830b066605ba037c161021e0c8c192831106160cc41b6816d02d20bdc03e813d04220e141d5806f03f90a061bc81db0742013c08a8395025e099c17f8305058e0f341e3835f04260c4419f81c2845b04540938123024a0de41d8839501fe08b415f82c3058a0f341e483c504c2076c163836106160d6416d828105120f2c06f8295053d0b6e093837902460ec407f822d057e0f3416283c503b60454092839505860f2413082c706c20c2c1a482db05560bb420280fd04f206dc18081f285b707fc10383c7010608be109821e81ff0abc15882cb059a0b6416d8197030208fc07f81ba845b101c12c8125072a048c1d8812706f2039408a822f08160acc113822d07ba06ec07e82ec88170ae40d381ab078a076c163836106160ccc204823f03620bb409d815102a60e641c280d900fa05ba204c0950142001a203c0e507ea08bc20283dd044e08e40d882b8880b04941ca81230762049c1bc811505da04ec0a8815301fa03ec1cc83850476036403e82b3044a05bc0db83c90666074c13083f186160d84163422f81ca0a1c1f882e1045208bc083840380821006025800681df03bc00343f5855e0b2c16683f487ff069c0e543fd841a0bb21f5c23d04760b84080810901d603a41f543fb86da0d8c19243f585b20fd40cb43f986da0fde1b1834087eb060411c43f3851e065a1f8c28f01ca065c0d482b887df076c1e243ed807e06ac0db43eb801e001a1f4c049020d0f9e0ac83aa87cb0da41a643e386620f861b4832287bf0d841b18332866f0c3c19b43dd8406082c0cb4097811e025c00343db814a09221ecc03d000d0f3e1e781d703ba0f121e7c3cf03b20f1a1ebc1d703be0dea1eac17f0369) (q (ReplayFast.packedGroup 6 0xc241b2401b803605fc13b819286b3028404a8167037104060a3810086ab09cc127433982820ce20a4c2cf02910d060a080d90545092e109824b058d0ce608e80d902dd0a9e16782e88397060c0e5409f8306027c11f414982920ba2016c02d054d0cbe143823e81db09bc112821101da0ae20d6c1ad05710c46105828f01ed0be611482b885df09a413383ca83630acc0d8823e836b069c177400f836a003c0db42ef83ce0f5216bc17f037902b6148839a805300a41504087810e02b20b6c099068104fe0ac813e8047005c1778022821b058c086415582aa0a4416682ec827b04f40b642558306095216ac095020d0ab6090838e85070a0c11d427b84f60b52107c2e9041e0814197424f838a05fc0f8833882fb0ab409cc20305cd000616b800081e3089412740c9844a05f2039c28905f101a60348058805700ac00e400582fe06e2000c07301e2001400081950622032409c42a9855208ea054c0a90586094e1378252858b0a1c17440c181360302047c0e9011d04de16780e7028e04da097c099025d034e00581b68193034c06440b9812a02e2029c2b1037500e602982c503d200e2034c06900ee019217cc26b0517089411c420f841e0a2c176424b85f20d7a0e6c0a5049501ee0e7835e80ab07340e3807b006201521a8c203036d04ce166820305d5020e041828505160f74099434f808a0f6216ec03b047d0a060a6828085b7041416d82dc84a70894129434d856e06da1a5c1dd05450d260cb818304350b8e04c82e2868309d4097406d81e201b409b433f80ee015219dc17f047a0ce615981b885e7084c179433582c608b41fd80bc865f0a0c0cb41af835e03ac15c432d85120b9a195c2eb02a7054c1c1413f827e02040b54305860a0ef2194c30307810bfe17f83c282070394091810286470a44176432185220e5a18fc229000d05f60be826d04710c66165828705d904ce09982ea827b0fe40e040bd852a0bd205dc0d90279018605e806101750c5e1bf81e107990c5618a83ef06f10c560ec81e106f50c4e0ef81dd06f10c4616b8311026d095615b81ba84a309441548254862301cc00342e1859a0b82187c32f06290c3619c832086170d6c1a8430986b60cea011c31700450b660a082d885c306a4170413181d204c20fbc1f7004502d605280b4811708a404542d585aa04d20e7c369069a091a0e4c1c90556073a0fbc355063107d60fa81f7026d030e1b480c285f30da419f81c085ef09841ed42ef86ba0c4a171c12902110b8610181fc85bf06e415b810685bb041415b81b8821f013c08740f581ba047c07a42d983be047c06e82a2857f05340238102855b0b241e142a3810203d2140c0990252040212cc09d020d093e135823a846b09bc11d417b82760b2c158817a827b04f40b441f3844a09bc0f9423383c20b1a116c0a50219086e101822c83a30da419f40cb81960e2c0e8809908120e040d5804104c208cc1038389058e074c0ee821b037108ce0e88409008206ac11981ba83a3074411980cb071607440bf838504be081c1c481dd058d08ce065838b02fe0e1412f82c703b208cc0d383868467074c0f081b7008e0dba0e8c233047e0aa415782b30452074420181ba8467032c1c58289050e0a3c1c6819707ba096c0d481b503a60b1a065c2250196060c050804b047e0a1c1478231832e0f74116c1a90375032e11280cb081206ac020822d037206ec0e983dd050e08e412c82c6845b102402081ab01320e040bf838504d20b1c0e981dd036e081c1c440cb844a08b406582c6845f08940bf826d0479032e11280cb040e0f741c4828703ba086c11f422d84b208f411d817f05120e14132838c843705fc1c240cb853e074c10d838703b607641b7838504da032a10dc2250582069c15c81b505960b340c0c181032d084604d8183047907ce048823a839701140dc417b87ba05ec0da41c582fe08e20cdc0990209066614483b482e3086415e82f881df058c1db40ed81da03ba0b6c21305ed059615981b682770b2c099c2cd032d04c60a880938126041a097c2890475044e0cd819905cd03de16482e6819b05fc11e40cb82fe01bc11e408f811e040205cc0e9020102260d481b681070ba417782cb07b901be159822907b206e2035c0eb007a040a028c12b025a0e4201dc28707e500e60d381cc801300ec00483b1029a00cc204810100d60422019c0eb0082040a004c05106f200ec00483cd05fa0bec1e383cb0106077c08f8039013210241ca80eb0082099c08182c707be00ca01cc009079a01441bc811f05fa0f1c0ef808305f60f2c01d803904b20b1c1b0830b066600cc080810901d601ae0748400806704ec0a8816f01ba0e62004c03b001200cc01cc3eb00d60ad41708100806700e41e5803b006610240208130807300241fa805106f2047c01d803306020a241e3808300d6026404e8409072a0e64075804103560364081816d05c60cc40dd81b7062208c40f9832b0572071401c406b87d6090415a822903060414005c041000d00260288379023e00ec019825900120f2c180828904ea0a8c1e383950106077c163836106160ccc0b6816b01b204ec1cc809d019a032c0808109001602240758006801300ec019805106f2002403e838502a601240988108801309640288379023e00ec019806b013209bc1e4829505ea) (ReplayFast.packedGroup 6 0x3fc0278110818f03a416a40a386be0f9417b406f87c203ec08682f5014601ba061c151072d02ae0808206813b02741cb409783720cb2038c1a70356059c0c3809700e101ae0a6806a80e701cc061824280cb050c07340638076045a016c02d034900ae031802b00c9022e07282b30556069c0d581a9081208ec11f818102fe060c003818704f202ac063808a825f0244038412780020f42081c00106f5040616582c480b306ac0d3805881cf0c140bd40e3834e07940db40cd830a089a00bc0170519031e13e8256818b062c18840bf829a040a05ec00b04d101fe182820c80e308a4021400f83ca003a036c12703f901460f7802103da00440de402783ca069c15e81c6804307bc0f683ec803f089413782110646001a000c0bf02c60ea4178815702c20144066829d0202050c16780e7026a000411583dd018e100c1718213017e058c1d482cf03ae055c0b08051019a0bc414e810101ce00040a5822b03fe007c15f80e304ce0464125401f83ae046c02781c303a20d1c1af821f00fe032a000c0bf02c60ea4178815702c20144066829d0202050c05e823d01ce0afc0a1827b059e04d409b828105220a3c097800100da10240a24001832e00040388007004202e404a80c502e605d411780270346007a097c04b046902f60a180e701790406167821d0182039c11e80bd05d1033616781bf021603341da8199044a09ac19f822b0182039c0c383dd026a0a5c128812f010d03360738329028608f414180bd83ea00ea028c0510236013c10981d703860d0c0e883f701fe0d7c1b68111058e09141794051817e058c0b0821303ae014408c80a504c20b1c1af81d1017a07041d480cd06ea0ed41d88199049d0336066810080a302fc0b1816100a104060a1837d06060a0c111823c81c70dc415f839080a30ea4028837107220336095836080a30334094805106e9033604c810081070c0c04140c1828e05341d340bf8426075c09e40af85120bb2047c0eb0359010e13b80cc8033053400c40338132081200cc033011e025c19d4003813204b400180190182010c05f80e3015d00f6096803c822f07b4173406b825602e403540bb822e056401783e3017501ae035835c84c70a24005814705d1071e10c81c68487002c1964083829a020a103c201040e065a113c1a904020f52111c28507b9082e072826d057107ee12d82d88127011c049400f844e003a0fcc31103da03de07b8196827709941ca400d82320cd2005c2cd05960abc0c082dd05960b340c082b1001a04ec10581bb012a002a006c2cd05960ac40068197041606ea093c1f903f60ae201ec099007904860908126838b090c11281c482f705ec106c1ed05d502d613180b4803707c400d4053841a014a0bdc18502f5087610e8306834b08740d241a3843a068a110c2230779085610a83bc840308041de4085810a0ef20f2c1e5077907ae0f583bc842f085c1de421984320ef2104c2210779081e10483bc83df07bc1de41ed840e0ef20dcc3010779062e17e83bc830b07b41de40c9851e032204dc2c1030a0152037c29304ad00fe0f882c2803705fc037801b0122026c0c58007034e00fc0dc4269844a0ae2093c269046503c614480f08087049c072804281eb050407a416d845205b20a5c14b07f903de14380f684e7011c13942bf82560afa1a8c1a705820ae2191c0a704a10c660a3823c83ef07dc1df400f801e0efa089c113077d089e11383be815302a41df42c386b20efa0aac155077d04be09783be81db03b41df425384a60efa078c0f1077d01ce03983be819303241df41f383e60efa117c22f077d029e05383be815702ac1df4185830a0efa14cc299077d0a5e14b83be85770aec1df42c185820efa137c26f077d09b616183be848709b41df40af848602ba12bc257077d094612883be844b08941df418b8486062a0c4c243031109ae13583be84f3090c13c40b5802a02d200dc1f1003503460a7832280a70c6406883230302014a1a4c1430479030600c80c084e7069c0f481b6849f09cc127433f84e60712127c047049d00d601a81c886771004084423586320d220fbc2250469035e06b80e103ed0a9e0c180a106a208fa02fc14f05d100c602f8031067d0a2e1318362812703a4049400f8582069c15c80e9001d0a0e0a182a6833702040a0816e824b0394092819a847b0b3c175406980d20192017c1590459007e00f802e82e305c41de411382260a3c145422b859e051c1764227856608ac007414581ce05141f4400f801e034a102c227050501be0bf8277019a01bc19d4045830601140de404380860284082410f87c2043a076c2c301d90556112823c81a308140aa408781a2021a133c26706e10a3613380b682930a340a44363802a02da1b0c147020201ac204433d823a0e4a123c30b048d04060738100861f0c3c19e420f859e052c107435d800e010c050810886b305fc1ac822e85bf05fc1ac82de80df01140374351856a041201ec0eb007a0412197c227065d09c60d48350847b09bc11e41d5840600ea097c271044a04ba0b5c081028205aa059c161016507060ea81c084bb08341c140118022001a061c203030102f614a80c281670a5412e80bd01660f6a107c20f05d505a606c814102d10c26130830882b705840ad839c86b71024083430986be07361f281cc8327))) (q (q (ReplayFast.packedGroup 6 0x1e0078047001608940d48203035e02f40298255000d0076112828700bd004600080a90016003c11281e9034e072c04780ac800300a404e800f000207b40f78021006a0304022802d030e004405a8047010a01940db801d018e023408a83af028e054c1c9815b02d20cc419980f3058e00241d481d900b20e8a00ec045036e01a400e802a8023003c0f681ef008a00d4010822504de007c01d81f703e6004411c401f84de003c0f781950112001c00f80a701220092016c00f03da09ca014c06b001d009605980cf00c1003e0078015844a016c01d800b004a025c0d5808b081203c2007c377001e00540f68075018200c40c38028801f0ddc1cf811b001600040f680350182003c02883c10772015c1dd83af04ca058403382c680030e7c005822500020eec02783508053002c03a81170642030402b803503da00a405a807f00a20cac04983ae8053002c03a811701520894137821104a600ec053807700da001c01b82e0802b0ddc016809d013602a4014806f002a02540508167009e02f200ac29d016a03140178391002a0ec2037c00b044a09bc108809903ee05541438181035206bc056402d815200a41e080ab005900be00582ff029a01ba014c17f038a08bc01d81a9043603e405e4023864200a4011802e80a3002c02840c5809e024c0248153020d03060e280cd01920a1c0cb40bb82060dca04ec09d044a0c84014823f00470c8400580c3009a0bb400381b3004502de13a83c08137074c1eb8313034e026c02a40b587820bbc09d40ad80a6001a052c225047e017c0c0403f808e00fa038c047044a09bc108812d013200f403c810480db029403b8201035201b200cc1290031017609383a480630794038805d00620882037c13300dd028e1668138809f013c07480eb000e0ad40c180a103aa08fa027c0e901d6001c2018254802b005402781930241017e05480ad0146017c12b409f823e0dda04bc225041501ce03982ad06e501ce08c811b06e100b601a800b00e60a241358113052e00b202ec1a703ca027c038809700b90226100808881670bc414d40ad85320f0a055c2fb078502a615d83c2814b0b4c1e140a385a20f0a04fc2bd0785025e0f383fe812701f407a408d8016018a027c265009d021e15b835a800709d4001403384ea00ca025c04b054d02160b380d280ff00d41e04077842e0f0a03ac18b078501c610c83c280df00ec1744067821e0d7a016c02d054901960d481ef040206da02fc08704fd016e0d482cd0415016615582b300dd015e0f083b8806301dc01880e300ad0126024838280ab069c0f38004804b02a4137822501da0844038401d803a009402c405381d20be2028c14d00fd013e0ce81dd0321009e0258029056a009a026c0eb0082009a017c09d064208fa014c09f072d009e12c8396804704c41cb401781320b6a009c29500250036006801704c2046418482c703a6008c0f68047069a009c1cb80bb075d009e0238151026201440834023802e0ebc006804702320c2401780bb07c20e5c1988151027e014c065400d86ee098408c83090019005e184806b06ee0464130800d858e077c09081db001a0402009c0a50232013c02a8013021a0f0a009c0130046005c1048029004e011c0714017802604d4046804f004e008c01481eb037e016c052826102320bdc1f2835f058e0ea4088804d00ea07240c4818d03c606e41a2806501ae005a02ac0130046062a009c0230052004c164817102ae0232009c023002601541e1808d02c20e9c06080ab06310156009811900aa013c116405582b203ba009c26100aa009c0958023010a00a40f580a504c20464046813502ae05e406a80b70026019c0268110802f005c05b4055848e0c9a014c0550046009c0528261023204d401480b701be036c02f8397012e028c1d8815101260d3c0f782de805301540528261015a0c6c00bc1350046009c02d80a504c2046416383db07ca0d5c01482a1031e005a056c05501be0ebc02a80db072e028e0a780270046021406a808d02ae0c140bb405f872e0ecc056800b060a017a04bc26102320764072401783420c3c00b402981c200a202ac3c1004600d60dc81ed0485008e0278023006a075c0ee81d3004e029408c8111009a025c1d983c5029a015204bc0b1034e072c0238005076204ac015408d809e046411640238232013c116803503ba074c013805b014a098408c815902be0574126835307ca0cdc186835706be0ea4011808d00c9008e06f82a1016e067c011408d812e03641cb808d0291025e0468149041e0e5c0cd80ca811b0a24127800880cb0f2c0a38055808e0b7a027c261064e0c2c1ed4035814603ea013c26102320ddc01a80e7004d00d605282610232013c124402786ee01540f08035001b07b4006831500ca03341e9818b018a03da006c1ed036a06240138317016600341d883ab00120d2202ac03506ee04d40f68055011a03340da806507a6062c0fc4065816600341d9806507590236130811903120f1401383250799015600580a502320a2c06d80df072e03441d7403586ee0464058810b026a03fc0c680b5031202340f6800b012e0f4413c81a703ca038c02a82a90076085401a82e0826b098418e83e507b504060f080ff83da002c04b83d1036a0f2a07dc26102320b1a073c1df01cb028c163404f86a6) (ReplayFast.packedGroup 4 0xe02383930002002c1e0803d000604b403c80fc8017002c04f800e80170ddc00c80130036015c066800b00ea018a00dc00f000e004400d801900fd006e000825b012500661bb8007001e004c0ef80110032006c1e08393013202dc01980ab051205f400e401b83f6000200cc01b0001004e00083770026001c008800f023e01f40a083c1052a096c06e816f039e0cc2003c04f02a6002c024825d020e0bb400382370375004e01a800106ee077c007811f003200440098393003709841a040198002047c02781df053a026405b803300220a24009816d0482100c0bf8181024a041c051814702b605ac004833304be0fc2009c00b02a6097405740118186006a007c3af001e02fc091814d0021003e017806b073e000400f8013001e000412d829506ee046c03d8232801f003c00c8394803f020c1e0401d83020902007c06b00a200bc041814d001e00740918011017d0076039801f003a02ec000825b052a077c03d82c6803b05fc00e401f82fe017400ec1b500aa0f740208409065d006e1908023009a009c18f40158002006c1c9400f8252003a008c0b90805003e04c812f001e0ad42018104801f026402140078356021a000c0150002003c008803f00e2061c00e83dd001e01c400e80a9000e060402381bb046206ac204828f0149)) (q (ReplayFast.packedGroup 3 0x14023806503de000c0588035000f00840f6803b0812004c0b282790475001600580010022001c004825b001e02040a080dd001a047419c834106960cc40e981d7000a06241e28039039a0e82002c00b008e004c00282df05ca06ac20481b0801b002c0078047001a045419e803d013203f4084829f00960b9412a400d8002002c00680090022003c06e80070282096c023834b05460e540e98015825a005a006c0150015002600580010022001c023800f0282000c130811d01b20d041a581d303ae09c401d801903120f2c00483c504c600e41d5800d07410066005835500aa0f42001c0030015004e00581f105ad) (ReplayFast.packedGroup 1 0x16000400281ef008e0194001829d000e002c023800503de0052001c00b0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471845 : (runProg 5 (evenMask 217) (s2471845,get4 s2471845 0) p2471845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  intro h33 h58 h64 h124
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u90 := (R u33 (R Z4020 u26 26) 33)
  have u106 := (R (R u33 Z4085 33) u42 42)
  have u114 := (R (R u33 Z4091 33) u50 50)
  have u126 := (R (R u33 Z4099 33) u62 62)
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u106 Z2356 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z2753,Z774,Z774⟩,⟨(R (R u90 Z1336 90) u122 122),(R u126 Z3304 126),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z3960,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩⟩,⟨⟨(R Z298 u69 69),Z2464,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u114 (R u90 Z910 90) 114),(R Z2884 u64 64),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R u60 Z1414 60),Z3515,(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R (R Z2033 u38 38) u39 39),Z4038,(R (R Z2033 u38 38) u39 39),(R (R Z2033 u38 38) u39 39)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R u114 Z2593 114) u122 122),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1022,(R u121 Z3039 121),Z1022,Z1022⟩,⟨Z1514,Z3719,Z1514,Z1514⟩,⟨(R (R (R Z2191 u35 35) u41 41) u59 59),(R u33 Z4095 33),(R (R (R Z2191 u35 35) u41 41) u59 59),(R (R (R Z2191 u35 35) u41 41) u59 59)⟩⟩,⟨⟨Z586,(R u60 Z2656 60),Z586,Z586⟩,⟨Z1201,(R u126 Z3199 126),Z1201,Z1201⟩,⟨Z1560,Z3860,Z1560,Z1560⟩,(R u60 Z2243 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z2369 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R u126 (R u114 Z2790 114) 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3331,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3973,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u114 Z2523 114) 121),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z952,(R u121 Z2936 121),Z952,Z952⟩,⟨(R u90 Z1431 90),Z3579,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u121 (R u106 Z2096 106) 121),(R u33 Z4051 33),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R (R Z2616 u49 49) u59 59),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R Z1072 u69 69),(R u126 (R u121 Z3132 121) 126),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u126 Z1535 126),Z3760,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2218,Z4109,Z2218,Z2218⟩⟩,⟨⟨Z598,(R u60 Z2667 60),Z598,Z598⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u126 (R Z3206 u122 122) 126),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z1628 u64 64),Z3881,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u106 Z2253 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z894 114),(R u126 (R u114 Z2797 114) 126),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R (R Z1365 u25 25) u59 59),Z3341,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R Z1844 u34 34),Z3984,(R Z1844 u34 34),(R Z1844 u34 34)⟩⟩,⟨⟨(R u65 Z415 65),(R u114 Z2577 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z970,(R u121 Z2940 121),Z970,Z970⟩,⟨(R (R Z1469 u25 25) u61 61),Z3614,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u106 Z2148 106),Z4067,(R u106 Z2148 106),(R u106 Z2148 106)⟩⟩,⟨⟨Z522,Z2643,Z522,Z522⟩,⟨(R u71 Z1167 71),(R u121 Z3142 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3789,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨Z2222,Z4143,Z2222,Z2222⟩⟩,⟨⟨Z641,Z2680,Z641,Z641⟩,⟨(R u121 Z1280 121),Z3211,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1645,Z3940,Z1645,Z1645⟩,(R u106 Z2264 106)⟩⟩,⟨⟨⟨Z181,Z2414,Z181,Z181⟩,⟨(R u114 (R u90 Z905 90) 114),Z2843,(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨(R u60 Z1403 60),Z3386,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u101 Z1936 101),Z4005,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z436,(R (R u114 Z2588 114) u122 122),Z436,Z436⟩,⟨Z1017,(R (R u121 Z2945 121) u122 122),Z1017,Z1017⟩,⟨Z1498,Z3620,Z1498,Z1498⟩,⟨(R (R u106 Z2167 106) u122 122),(R u33 Z4079 33),(R (R u106 Z2167 106) u122 122),(R (R u106 Z2167 106) u122 122)⟩⟩,⟨⟨(R Z545 u67 67),Z2647,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1193,(R u126 Z3186 126),Z1193,Z1193⟩,⟨Z1554,Z3828,Z1554,Z1554⟩,(R u60 Z2231 60)⟩,⟨⟨(R u71 Z742 71),(R Z2698 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u90 Z1322 90),Z3260,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z1657,Z3948,Z1657,Z1657⟩,(R u101 Z2320 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u106 Z2361 106) 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,(R u114 Z2780 114),Z777,Z777⟩,⟨(R (R u90 Z1337 90) u122 122),(R u126 Z3305 126),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u114 (R u106 Z1758 106) 114),(R u33 Z3966 33),(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2484,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z917,Z2903,Z917,Z917⟩,⟨(R u90 Z1421 90),Z3572,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2058 u103 103),Z4042,(R Z2058 u103 103),(R Z2058 u103 103)⟩⟩,⟨⟨(R u90 Z480 90),Z2594,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1023,(R u121 Z3040 121),Z1023,Z1023⟩,⟨(R u126 Z1530 126),Z3724,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2193 u41 41) u59 59),(R u33 Z4101 33),(R (R Z2193 u41 41) u59 59),(R (R Z2193 u41 41) u59 59)⟩⟩,⟨⟨Z595,Z2657,Z595,Z595⟩,⟨Z1215,(R u126 Z3200 126),Z1215,Z1215⟩,⟨Z1566,Z3861,Z1566,Z1566⟩,(R Z2245 u42 42)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u106 Z2372 106) 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R u126 Z2793 126),Z859,Z859⟩,⟨Z1341,Z3333,Z1341,Z1341⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3975,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2529 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z958,(R u121 Z2937 121),Z958,Z958⟩,⟨(R u90 Z1432 90),Z3589,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z4053,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R (R (R Z2618 u35 35) u49 49) u59 59),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1124,(R u126 (R u121 Z3136 121) 126),Z1124,Z1124⟩,⟨(R u126 Z1536 126),Z3762,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2219,Z4110,Z2219,Z2219⟩⟩,⟨⟨Z599,(R u114 Z2674 114),Z599,Z599⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u126 (R Z3207 u122 122) 126),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z1629 u64 64),Z3882,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2256⟩⟩,⟨⟨⟨Z141,Z2388,Z141,Z141⟩,⟨(R u90 Z895 90),Z2806,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1390,Z3353,Z1390,Z1390⟩,⟨Z1868,(R u33 Z3985 33),Z1868,Z1868⟩⟩,⟨⟨(R u65 Z418 65),(R u114 Z2579 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z992,(R u121 Z2942 121),Z992,Z992⟩,⟨(R (R Z1470 u25 25) u61 61),Z3616,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u106 Z2161 106),Z4071,(R u106 Z2161 106),(R u106 Z2161 106)⟩⟩,⟨⟨Z529,Z2644,Z529,Z529⟩,⟨(R u71 Z1169 71),(R u121 Z3143 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3792,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨Z2223,Z4146,Z2223,Z2223⟩⟩,⟨⟨Z644,(R u114 Z2685 114),Z644,Z644⟩,⟨(R u90 Z1315 90),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z1650,Z3943,Z1650,Z1650⟩,(R Z2274 u124 124)⟩⟩,⟨⟨⟨Z187,Z2420,Z187,Z187⟩,⟨(R u114 Z906 114),(R Z2856 u103 103),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u60 Z1404 60),Z3434,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u101 Z1937 101),Z4009,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z440,(R (R u114 Z2589 114) u122 122),Z440,Z440⟩,⟨Z1018,(R u121 Z3036 121),Z1018,Z1018⟩,⟨Z1500,Z3656,Z1500,Z1500⟩,⟨(R (R u106 Z2168 106) u122 122),(R u33 Z4087 33),(R (R u106 Z2168 106) u122 122),(R (R u106 Z2168 106) u122 122)⟩⟩,⟨⟨Z546,(R u60 Z2652 60),Z546,Z546⟩,⟨Z1195,(R u126 Z3187 126),Z1195,Z1195⟩,⟨Z1557,Z3830,Z1557,Z1557⟩,(R u60 Z2233 60)⟩,⟨⟨(R u71 Z749 71),(R u101 Z2736 101),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u90 Z1325 90),(R u126 Z3292 126),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u106 Z1749 106),Z3952,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u101 Z2322 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z2365 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,(R u126 Z2781 126),Z803,Z803⟩,⟨(R (R u90 Z1338 90) u122 122),(R u126 Z3306 126),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z1799,Z3968,Z1799,Z1799⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u114 Z2516 114) 121),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z926,Z2906,Z926,Z926⟩,⟨(R u90 Z1422 90),Z3575,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2059 u103 103),Z4046,(R Z2059 u103 103),(R Z2059 u103 103)⟩⟩,⟨⟨(R u106 Z481 106),Z2601,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1060,(R u121 Z3041 121),Z1060,Z1060⟩,⟨(R u90 Z1532 90),Z3729,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2206,Z4106,Z2206,Z2206⟩⟩,⟨⟨Z596,(R u60 Z2664 60),Z596,Z596⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u126 Z3204 126),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1606,Z3862,Z1606,Z1606⟩,(R u106 Z2250 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R u106 Z2374 106) 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R u126 Z2794 126),Z864,Z864⟩,⟨(R (R Z1363 u25 25) u59 59),Z3337,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z1818,Z3976,Z1818,Z1818⟩⟩,⟨⟨(R u71 Z370 71),(R u114 Z2570 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z964 u67 67),(R u121 Z2938 121),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u90 Z1434 90),Z3591,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u121 Z2106 121),Z4057,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z493,(R (R Z2619 u35 35) u59 59),Z493,Z493⟩,⟨Z1128,(R u126 (R u121 Z3137 121) 126),Z1128,Z1128⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3784,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,⟨Z2220,Z4113,Z2220,Z2220⟩⟩,⟨⟨Z631,(R u114 Z2676 114),Z631,Z631⟩,⟨(R u121 Z1276 121),(R u126 (R Z3209 u122 122) 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1631 u64 64),Z3883,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u106 Z2260 106)⟩⟩,⟨⟨⟨Z161,Z2409,Z161,Z161⟩,⟨(R u114 (R u90 Z899 90) 114),Z2811,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1394,Z3359,Z1394,Z1394⟩,⟨(R u101 Z1901 101),Z3987,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u65 Z424 65),(R u114 Z2583 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z994,(R u121 Z2943 121),Z994,Z994⟩,⟨Z1495,Z3618,Z1495,Z1495⟩,⟨(R (R u106 Z2164 106) u122 122),Z4075,(R (R u106 Z2164 106) u122 122),(R (R u106 Z2164 106) u122 122)⟩⟩,⟨⟨(R Z540 u67 67),Z2645,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1182,(R u121 Z3149 121),Z1182,Z1182⟩,⟨(R u126 Z1546 126),Z3823,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2228⟩,⟨⟨(R u7 Z722 7),(R u114 Z2686 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z1651,Z3945,Z1651,Z1651⟩,(R u101 Z2310 101)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z2435,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u114 (R u90 Z908 90) 114),Z2859,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R u60 Z1412 60),Z3508,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨Z2028,Z4034,Z2028,Z2028⟩⟩,⟨⟨(R u90 Z469 90),(R (R u114 Z2591 114) u122 122),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1019,(R u121 Z3037 121),Z1019,Z1019⟩,⟨Z1502,Z3696,Z1502,Z1502⟩,⟨(R (R u106 Z2169 106) u122 122),(R u33 Z4089 33),(R (R u106 Z2169 106) u122 122),(R (R u106 Z2169 106) u122 122)⟩⟩,⟨⟨Z569,Z2654,Z569,Z569⟩,⟨Z1197,(R u126 Z3188 126),Z1197,Z1197⟩,⟨Z1558,Z3854,Z1558,Z1558⟩,(R u60 Z2240 60)⟩,⟨⟨Z770,(R u101 Z2742 101),Z770,Z770⟩,⟨(R u90 Z1326 90),(R u126 Z3293 126),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u114 Z1750 114),Z3956,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2325⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u126 (R u106 Z2367 106) 126),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z849 65),(R u126 (R u114 Z2784 114) 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z3315 u124 124),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3972,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 (R u114 Z2519 114) 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z947,Z2907,Z947,Z947⟩,⟨(R u90 Z1423 90),Z3577,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z4050,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R (R Z2615 u35 35) u49 49) u59 59),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1067,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z1067,Z1067⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3758,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨Z2217,Z4107,Z2217,Z2217⟩⟩,⟨⟨Z597,(R u60 Z2665 60),Z597,Z597⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u126 (R Z3205 u122 122) 126),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1627,Z3880,Z1627,Z1627⟩,(R u106 Z2251 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2375 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z892 90),(R u126 (R u114 Z2796 114) 126),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R (R Z1364 u25 25) u59 59),Z3339,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1836,Z3982,Z1836,Z1836⟩⟩,⟨⟨Z386,(R u114 Z2574 114),Z386,Z386⟩,⟨(R Z969 u67 67),(R u121 Z2939 121),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1445 u124 124),Z3613,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u121 Z2109 121),(R u33 Z4065 33),(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨Z503,Z2642,Z503,Z503⟩,⟨(R u71 Z1165 71),(R u126 (R u121 Z3138 121) 126),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z1541 126),Z3787,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2221,Z4140,Z2221,Z2221⟩⟩,⟨⟨Z635,(R u114 Z2677 114),Z635,Z635⟩,⟨(R u121 Z1277 121),(R u126 (R Z3210 u122 122) 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1632 u64 64),Z3939,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u106 Z2262 106)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z2411,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u90 Z904 90),Z2833,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1399,Z3385,Z1399,Z1399⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u33 Z4003 33),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R u65 Z430 65),(R u114 Z2586 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z995,(R u121 Z2944 121),Z995,Z995⟩,⟨Z1496,Z3619,Z1496,Z1496⟩,⟨(R (R u106 Z2166 106) u122 122),Z4078,(R (R u106 Z2166 106) u122 122),(R (R u106 Z2166 106) u122 122)⟩⟩,⟨⟨(R Z544 u67 67),Z2646,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1189,(R u121 Z3150 121),Z1189,Z1189⟩,⟨Z1553,Z3826,Z1553,Z1553⟩,(R u60 Z2229 60)⟩,⟨⟨(R u71 Z736 71),(R u114 Z2689 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z1656,(R u33 Z3946 33),Z1656,Z1656⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z2458 u64 64),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u114 Z909 114),(R Z2881 u64 64),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u60 Z1413 60),Z3510,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z2031,(R u33 Z4036 33),Z2031,Z2031⟩⟩,⟨⟨(R u106 Z470 106),(R (R u114 Z2592 114) u122 122),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1020,(R u121 Z3038 121),Z1020,Z1020⟩,⟨Z1503,Z3716,Z1503,Z1503⟩,⟨Z2170,(R u33 Z4093 33),Z2170,Z2170⟩⟩,⟨⟨Z573,(R u60 Z2655 60),Z573,Z573⟩,⟨Z1200,(R u126 Z3198 126),Z1200,Z1200⟩,⟨Z1559,Z3858,Z1559,Z1559⟩,(R u60 Z2242 60)⟩,⟨⟨Z771,Z2748,Z771,Z771⟩,⟨(R u90 Z1328 90),(R u126 Z3294 126),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z3959,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,Z2329⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471845 ok2471845)
