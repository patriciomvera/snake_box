import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 128106595147913) (lf 140203907735783)) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 8855446076609906966672) (lf 141304224686273)) (node (node (lf 1237015) (lf 16913072200) (lf 1237015) (lf 1237015)) (lf 1396149973103861782) (lf 139103322218653) (lf 3522875)) (node (lf 990879889489084556) (lf 140200686117047) (lf 62129454243913) (lf 3473785))) (node (node (node (lf 78582687194285503361908741) (lf 12080971816) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 1794253) (lf 141303419314353)) (node (node (lf 1695903) (lf 12482895930) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 122060287959238) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 17046683727) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825541145) (lf 123710025162911) (lf 3375433)) (node (lf 1318945) (lf 96718788228421268019740704) (lf 132506789388489) (lf 11543830572))) (node (node (node (lf 1237127) (lf 12081004588) (lf 1237127) (lf 1237127)) (lf 26940786663433) (lf 15906513101) (lf 2089147)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 12691792317210438467608) (lf 3227927)) (node (node (lf 119307280507017) (lf 131956428636256) (lf 119307280507017) (lf 119307280507017)) (lf 1414164371881812010) (lf 141302345490593) (lf 3473751)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 62129722466349) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 12483723322) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1712209) (lf 8658083953)) (node (node (lf 117108257235091) (lf 15435874371) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 14967087323) (lf 3457321)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 1062977070777794724) (lf 3178857)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 139104127393965) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 8560262138234951729288) (lf 9372026984762365821102)) (node (node (lf 918828892453707908) (lf 13893025846) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307651620) (lf 121510330671253) (lf 1157564759124213952)) (node (node (lf 47830836387863) (lf 14362001487) (lf 47830836387863) (lf 47830836387863)) (lf 104465954168982) (lf 139103053652125) (lf 3408193)) (node (lf 4228128799) (lf 140200551866551) (lf 57731273269289) (lf 3219847))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 2214731789) (lf 123157785346106) (lf 2214731789) (lf 2214731789)) (lf 11879702695) (lf 122060220711062) (lf 3383707)) (node (node (lf 1253401) (lf 1867988) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 9371950412022486253726) (lf 3490121)) (node (lf 53328528793625) (lf 141300197695649) (lf 1049465172316979368) (lf 12214919222))) (node (node (node (lf 22541129293829) (lf 11543273516) (lf 22541129293829) (lf 22541129293829)) (lf 31339370061861) (lf 13758931085) (lf 17249050861)) (node (node (lf 1543675923) (lf 16913006656) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 123709622509769) (lf 3490073)) (node (node (lf 119309428007061) (lf 16107995248) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026797) (lf 8302034753247350751392) (lf 3178845)) (node (lf 106113677893785) (lf 125907840344261) (lf 139104396091627) (lf 15435874311))) (node (node (node (lf 7379382255801213173892) (lf 13423247432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438613270563) (lf 53331750363153) (lf 70927023743041)) (node (node (lf 86321931657349) (lf 2064451) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 1810525) (lf 3309867)) (node (lf 981886983952621714) (lf 34638576148527) (lf 1612349146718330950) (lf 3211631)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 62129856929895) (lf 14228324376)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 745549) (lf 62129856716849)) (node (node (lf 9961593105864873607174) (lf 15302311990) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 120960574849172) (lf 3195139)) (node (node (lf 84023517546408279781031942) (lf 1867855) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558569) (lf 69825498701915) (lf 3547567)) (node (lf 10805829783) (lf 9371806279240076607646) (lf 7047028777) (lf 3441023))) (node (node (node (lf 13221798021) (lf 14228455464) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 1679437) (lf 860217)) (node (node (lf 5436088337) (lf 16912957498) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 53332287348761) (lf 3211535)) (node (node (lf 31338296188937) (lf 17047388286) (lf 31338296188937) (lf 31338296188937)) (lf 106115288703129) (lf 53332689952801) (lf 3244363)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 7315742763) (lf 1597447))) (node (node (node (lf 22541666230281) (lf 14228488236) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582280) (lf 663631) (lf 2089087)) (node (node (lf 84672462880915) (lf 1695939) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 123709622493337) (lf 3391773)) (node (node (lf 7969822190145161576596) (lf 16913317990) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1423172670715281436) (lf 9445746396616225063072) (lf 3375457)) (node (lf 123708011454617) (lf 125908377247941) (lf 139104396091621) (lf 2064519))) (node (node (node (lf 15944059559941) (lf 14362771542) (lf 15944059559941) (lf 15944059559941)) (lf 10994736881380318601250) (lf 101553901350691461298487312) (lf 8657838145)) (node (node (lf 117108257235077) (lf 13422420040) (lf 117108257235077) (lf 117108257235077)) (lf 12349513876) (lf 123709890978005) (lf 3408183)) (node (lf 51129237069837) (lf 69823216705567) (lf 131407143297191) (lf 3375473)) (node (lf 24741763391523) (lf 48933166964745) (lf 62129856897071) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 876635) (lf 111225898279995991730552880)) (node (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (lf 1062946280693858444) (lf 1540282755513507910) (lf 3293443)) (node (node (lf 118209782161559) (lf 16107044943) (lf 118209782161559) (lf 118209782161559)) (lf 3825655833) (lf 69825498701855) (lf 3162439)) (node (lf 14966579355) (lf 96716463925156082222497824) (lf 128108608659625) (lf 10201653272))) (node (node (node (lf 188423) (lf 126455112319016) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 6241755205) (lf 2072795)) (node (node (lf 14026940557) (lf 12885549120) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 6510288969) (lf 3326223)) (node (node (lf 84628054252200188107194376) (lf 131955757547606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 833265998702641304) (lf 106390194929471083827036192) (lf 3244369)) (node (lf 35736342700049) (lf 565315) (lf 1941739) (lf 1105999))) (node (node (node (lf 79791760533807327459983364) (lf 126455380754476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 1712335) (lf 14093889002892771967038)) (node (node (lf 1243008891927830546) (lf 14362894422) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 132503030833321) (lf 1008925627905540248) (lf 3178789)) (node (node (lf 1269787) (lf 17047715966) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 129757943210180) (lf 3359079)) (node (lf 8265006124671624773784) (lf 1630279) (lf 139104396091565) (lf 12080840728))) (node (node (node (lf 9887797112474236461060) (lf 16107602032) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 132505178546321) (lf 141304359002305)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 123709890928845) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 106115691405487) (lf 127558852591782) (lf 3252619)) (node (lf 125905424130211) (lf 99135754527527676485877768) (lf 110620845065368920025317422) (lf 92369446043676))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 128107668906121) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 121510599237829) (lf 141304224555201)) (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501730326) (lf 139103053717709) (lf 3195197)) (node (lf 990878240020267148) (lf 140200686117039) (lf 62129454243881) (lf 3506553))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1925325) (lf 9445818464107210014928)) (node (node (lf 1695919) (lf 13893058618) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 999917878962077846) (lf 3457285)) (node (node (lf 7895918115861830975622) (lf 17047347326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719541) (lf 140202833862815) (lf 3408201)) (node (lf 18144022470681) (lf 96718788228420168508112928) (lf 132506789388457) (lf 1474567))) (node (node (node (lf 1368199) (lf 100067101294636) (lf 1368199) (lf 1368199)) (lf 57727649128487) (lf 14027432077) (lf 1925307)) (node (node (lf 14027071633) (lf 15302393920) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 123709622509781) (lf 3277079)) (node (node (lf 119309428007063) (lf 16913268832) (lf 119309428007063) (lf 119309428007063)) (lf 1414164371881811994) (lf 141302345474257) (lf 3490135)) (node (lf 106113677910169) (lf 1459208065542299714) (lf 1639371844329750572) (lf 15033491552))) (node (node (node (lf 110511187435657) (lf 12886376512) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 62128917192781) (lf 8658083937)) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 1810651) (lf 3506473)) (node (lf 87421711769747) (lf 69823350956087) (lf 1892455) (lf 3441003)) (node (lf 2617548835) (lf 127008023060679) (lf 8855504637150434525356) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 8560262142083443769480) (lf 9372022478413690945710)) (node (node (lf 647185) (lf 14228570166) (lf 647185) (lf 647185)) (lf 90673421238059478307651596) (lf 120960776315076) (lf 1157564758318907584)) (node (node (lf 47832447000599) (lf 14362992726) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 9298167940976811278492) (lf 3440961)) (node (lf 4228112407) (lf 140200551833775) (lf 7584161865) (lf 3416479))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 1925315) (lf 9445818464106941382832)) (node (node (lf 5435957261) (lf 15302344762) (lf 5435957261) (lf 5435957261)) (lf 12819243183) (lf 1777753) (lf 3326217)) (node (node (lf 13745439023113) (lf 15436775526) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719513) (lf 1843297) (lf 3539273)) (node (lf 53330676293663) (lf 869299194036617376) (lf 1080992019110232232) (lf 12482723847))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 15906611405) (lf 17249050845)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 123709622509721) (lf 3522841)) (node (node (lf 119309428072601) (lf 2064612) (lf 119309428072601) (lf 119309428072601)) (lf 35738222026781) (lf 9445746397716005191840) (lf 3195229)) (node (lf 123705863938201) (lf 125908377215173) (lf 139104127639781) (lf 15436144742))) (node (node (node (lf 7379454313395251101828) (lf 1474639) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831877675) (lf 62128917192721) (lf 70927023611969)) (node (node (lf 99516339658901) (lf 2064579) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497287824) (lf 53332555816989) (lf 3522861)) (node (lf 1286173) (lf 34638576148511) (lf 1612349146718330918) (lf 3285391)) (node (lf 11476967587) (lf 1646665) (lf 69826572574827) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 125906229436549) (lf 876621) (lf 62129722695761)) (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 990910679573102740) (lf 3227907)) (node (node (lf 100615582834835) (lf 1867983) (lf 100615582834835) (lf 100615582834835)) (lf 4362543159) (lf 53332690034719) (lf 3195205)) (node (lf 12819112095) (lf 1581121) (lf 13282160193960348811304) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 5436448837) (lf 1693423835615526968)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 5973401673) (lf 3244303)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101716973658265) (lf 53332555735073) (lf 3260747)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 7449960491) (lf 1105987))) (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678565896) (lf 647239) (lf 1720445434923434078)) (node (node (lf 1220629) (lf 1736771) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 119311307448473) (lf 3522845)) (node (node (lf 7969822186296669536392) (lf 139653412798566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1423172670715166748) (lf 130307766132901) (lf 3440993)) (node (lf 123708011454609) (lf 125908377182341) (lf 132507057823949) (lf 17046757502))) (node (node (node (lf 42332338626565) (lf 15033860192) (lf 42332338626565) (lf 42332338626565)) (lf 96218878664867) (lf 132505178579145) (lf 70926084087873)) (node (node (lf 117110136316053) (lf 13893173320) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 139103322218715) (lf 3424567)) (node (lf 33537319477269) (lf 69823216672815) (lf 130857454854342) (lf 3441009)) (node (lf 24741763391493) (lf 48933703852041) (lf 69826572574767) (lf 131951596797976)))) (node (node (node (node (lf 2483200005) (lf 16912711708) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 12175328519692063703106) (lf 111225898279994892218925104)) (node (node (lf 1302663) (lf 12482797626) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 1540282755513507862) (lf 3350935)) (node (node (lf 100615985488019) (lf 16107823216) (lf 100615985488019) (lf 100615985488019)) (lf 35737953443865) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 12819095703) (lf 96718788228421268288241712) (lf 132506789404873) (lf 10469212167))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 7315628109) (lf 2072763)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 35737416622121) (lf 53332287234073) (lf 3490065)) (node (node (lf 88520954929301) (lf 16913186902) (lf 88520954929301) (lf 88520954929301)) (lf 864792845495894168) (lf 106390194929469984315408416) (lf 3342673)) (node (lf 53328528744465) (lf 581699) (lf 15906726059) (lf 1695879))) (node (node (node (lf 92919001325701) (lf 131952938975276) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 1695943) (lf 1720444884026638398)) (node (node (lf 1243006692703223812) (lf 15033983072) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 106114751766673) (lf 1794139) (lf 3227943)) (node (lf 32437673631771) (lf 35738356244511) (lf 129757943210148) (lf 3457383)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 139104127590605) (lf 100065759117336))) (node (node (node (lf 86321394720901) (lf 2064564) (lf 86321394720901) (lf 86321394720901)) (lf 129205167038635) (lf 132506252353681) (lf 141304358904001)) (node (node (lf 117110136283269) (lf 15302459464) (lf 117110136283269) (lf 117110136283269)) (lf 31339772698647) (lf 139103322218709) (lf 3359035)) (node (lf 85837127663781805736230924) (lf 106115691405471) (lf 130857387475110) (lf 3375481)) (node (lf 99517413499043) (lf 99135754527527676485861384) (lf 110621361578709332567638062) (lf 94568469331996))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 8560262142083443769540) (lf 140203907735727)) (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 33538393350181) (lf 121510599237781) (lf 141303419248833)) (node (node (lf 47830433718291) (lf 1736783) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 121510330736797) (lf 3350935)) (node (lf 990879889489035404) (lf 140200686117023) (lf 7047274569) (lf 3539321))) (node (node (node (lf 11074084997) (lf 102265856147496) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 927837191354318982) (lf 14228602938) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 122060287959190) (lf 3482023)) (node (node (lf 7896026205551489900678) (lf 14363033686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107974313) (lf 140202699579551) (lf 3424585)) (node (lf 35736342749213) (lf 106115288670369) (lf 128108474212521) (lf 1474695))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 57728185999399) (lf 14832738501) (lf 1794235)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672361) (lf 119311441764553) (lf 3375385)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 1414163272302936090) (lf 141302345441441) (lf 3539287)) (node (lf 123708011454623) (lf 1459208065340948484) (lf 1639371844329504812) (lf 1867783))) (node (node (node (lf 110512261243017) (lf 1474627) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 53331750395921) (lf 8658083905)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607889) (lf 14967070875) (lf 3522857)) (node (lf 102814874558611) (lf 69823350956079) (lf 61029942616103) (lf 3457387)) (node (lf 2885984291) (lf 7896134315035445444742) (lf 9298240007368015970476) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 8560262142083443753096) (lf 1974385)) (node (node (lf 647199) (lf 117659958689846) (lf 647199) (lf 647199)) (lf 90673421238057828838834188) (lf 120960776315028) (lf 3162371)) (node (node (lf 47832446984211) (lf 15033172047) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 1826911) (lf 3473729)) (node (lf 6375596055) (lf 140200551833759) (lf 7584161833) (lf 3359103))) (node (node (node (lf 11074183301) (lf 11274936360) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 1925339) (lf 9445818463007429755056)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 53332287348809) (lf 3195149)) (node (node (lf 18143619768329) (lf 16107864176) (lf 18143619768329) (lf 18143619768329)) (lf 101717107875993) (lf 53332690051153) (lf 3162443)) (node (lf 18143888220177) (lf 1153027620231119024) (lf 1080992018976014504) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 11543371820) (lf 40133852209157) (lf 40133852209157)) (lf 89464347826477860678582308) (lf 15906480269) (lf 16980484317)) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 119311441666201) (lf 3195163)) (node (node (lf 6789122479188201341064) (lf 17047519358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064438813) (lf 9445746397716005126304) (lf 3277151)) (node (lf 123708011454621) (lf 117111478853765) (lf 130307900350637) (lf 16107233392))) (node (node (node (lf 7379454317793297612932) (lf 1695924) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994520702001000833058) (lf 101553310987325458780586000) (lf 8657969249)) (node (node (lf 117108525703317) (lf 17046683715) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 53332555702301) (lf 3309873)) (node (lf 18143888236565) (lf 69823216705591) (lf 1612345848116068390) (lf 3309935)) (node (lf 93469629776035) (lf 57729796874311) (lf 62129856929839) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 15302098972) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 745551) (lf 111225898279995991999184976)) (node (node (lf 1302673) (lf 16912924726) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 1761367) (lf 3252619)) (node (node (lf 118207768879251) (lf 15435874383) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 69825498701911) (lf 3227973)) (node (lf 14966595743) (lf 70922862583857) (lf 132506789404901) (lf 3506559))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 6241787981) (lf 2089213)) (node (node (lf 82209907429036952849055752) (lf 13087801408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 48934106505241) (lf 3260687)) (node (node (lf 84628054252196339615170568) (lf 15302574166) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288604825) (lf 106390194929471084095537232) (lf 3342667)) (node (lf 53328528777233) (lf 1153027619828400288) (lf 1630363545496281130) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 123156845821996) (lf 40134926016521) (lf 40134926016521)) (lf 92919941079177) (lf 778319) (lf 1720445434923434046)) (node (node (lf 15944596496403) (lf 1736899) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 123709622395033) (lf 3178785)) (node (node (lf 7969822190145161576584) (lf 16913399920) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564735) (lf 128108474179749) (lf 3490145)) (node (lf 7084274890716363292816) (lf 7822338331541218279556) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 1867956) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 132506252353741) (lf 141304359002353)) (node (node (lf 99516339626117) (lf 14228717640) (lf 99516339626117) (lf 99516339626117)) (lf 12148048020) (lf 139103053766869) (lf 3473719)) (node (lf 51131384569877) (lf 69823216672799) (lf 130857454854310) (lf 3457393)) (node (lf 1315075282931302404) (lf 99135754527527676485877828) (lf 69826438324327) (lf 16912678936)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 1695949) (lf 132507192107185)) (node (node (lf 1433735) (lf 13087752250) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 1540279456911376406) (lf 3375365)) (node (node (lf 118209782145171) (lf 2064463) (lf 118209782145171) (lf 118209782145171)) (lf 4362543145) (lf 123710025195735) (lf 3227975)) (node (lf 14966579351) (lf 96718788228421268288241696) (lf 132506789404841) (lf 10470088732))) (node (node (node (lf 581639) (lf 16912810024) (lf 581639) (lf 581639)) (lf 1384489) (lf 14027432133) (lf 2089195)) (node (node (lf 11879456905) (lf 14228652096) (lf 11879456905) (lf 11879456905)) (lf 62125695688745) (lf 6510288921) (lf 3178773)) (node (node (lf 101715094462613) (lf 15302656096) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 141302345490653) (lf 3359063)) (node (lf 53330676293657) (lf 1614019) (lf 1941613) (lf 1736711))) (node (node (node (lf 110511187370117) (lf 16912842796) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 1827023) (lf 1153061708313116862)) (node (node (lf 86321931657363) (lf 1867843) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 6376104027) (lf 3375401)) (node (lf 32437539397651) (lf 69823350956091) (lf 127558718357668) (lf 3506535)) (node (lf 8265006124671624741008) (lf 98530627489893313900199942) (lf 139104127590573) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 17047126142) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430763) (lf 8265082710607389065360) (lf 141304358772929)) (node (node (lf 7822122132367603810436) (lf 126457259802696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307581975) (lf 123709890928797) (lf 3391803)) (node (lf 121506572181645) (lf 106115691372719) (lf 1908841) (lf 3424633)) (node (lf 125905692565667) (lf 114912455614661) (lf 110621361574202983892762670) (lf 12080873500))))) (node (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 8560226109437932765320) (lf 140203773452463)) (node (node (lf 918828891648401540) (lf 12214460470) (lf 918828891648401540) (lf 918828891648401540)) (lf 90671650296583557193433100) (lf 119311307415701) (lf 1157564759124345024)) (node (node (lf 30238650343447) (lf 1736911) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168998) (lf 139103053717661) (lf 3375425)) (node (lf 2214846487) (lf 105015911309471) (lf 7047274537) (lf 3187075))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 118761685827734) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 15034122336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 9371954918371161129118) (lf 3457353)) (node (lf 35736342749209) (lf 141300197695665) (lf 132506789159081) (lf 12214255623))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (lf 57727112241161) (lf 15906480325) (lf 1144052859522465978)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 119311441764505) (lf 3424537)) (node (node (lf 119307280490633) (lf 15436906598) (lf 119307280490633) (lf 119307280490633)) (lf 1414164371814563866) (lf 9445746397716005191888) (lf 3277145)) (node (lf 88521223381137) (lf 117111747322053) (lf 132507057873125) (lf 1867911))) (node (node (node (lf 6198790635083801870468) (lf 1597620) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438747504683) (lf 62128917192777) (lf 70927023743073)) (node (node (lf 117110136283283) (lf 16107724912) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 1794203) (lf 3195179)) (node (lf 981886983952629915) (lf 69823350956063) (lf 57731273252903) (lf 3195245)) (node (lf 1306066984232058915) (lf 8486430125394151096454) (lf 1957999) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 14228357148) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 647245) (lf 62129856946257)) (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 90673421238059478307602444) (lf 118761551593620) (lf 3187075)) (node (node (lf 47832447049751) (lf 15034081376) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 53332690034775) (lf 3522881)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 62129453998121) (lf 3383707))) (node (node (node (lf 13221666949) (lf 13892911144) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 1053962173398220994) (lf 1056857)) (node (node (lf 3288604689) (lf 131953878499386) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 6510288983) (lf 3162383)) (node (node (lf 48929945346057) (lf 2064596) (lf 48929945346057) (lf 48929945346057)) (lf 106115288703145) (lf 53332690018337) (lf 3195211)) (node (lf 35736342732825) (lf 1153027620231119008) (lf 7449976939) (lf 12886007872))) (node (node (node (lf 40134925950981) (lf 13892943916) (lf 40134925950981) (lf 40134925950981)) (lf 89464347826474012186542088) (lf 8707854109071898083468) (lf 140754468831452)) (node (node (lf 10403094675) (lf 1597519) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 123709622493385) (lf 3277083)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221912093) (lf 9445746397715736690848) (lf 3318163)) (node (lf 106113677861009) (lf 125907571875973) (lf 139104127639725) (lf 2064391))) (node (node (node (lf 1155085) (lf 1736884) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 8657969217)) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (lf 12349513892) (lf 1567303803656044572) (lf 3359031)) (node (lf 51129237069845) (lf 69823216705583) (lf 13208364209916567142438) (lf 3342703)) (node (lf 1351717) (lf 44535120453641) (lf 69826572574823) (lf 15302066200)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 876623) (lf 111225898279995991999184944)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 52232775720983) (lf 3285391)) (node (node (lf 100615985504407) (lf 15436734566) (lf 100615985504407) (lf 100615985504407)) (lf 3825655849) (lf 53332690001951) (lf 3293509)) (node (lf 12819095707) (lf 70922862583841) (lf 128108608659657) (lf 3539327))) (node (node (node (lf 73735) (lf 15302197288) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 7315529805) (lf 2072811)) (node (node (lf 10805715085) (lf 109964048269376) (lf 10805715085) (lf 10805715085)) (lf 26941189365801) (lf 5973401625) (lf 3293455)) (node (node (lf 84628054252200188107210760) (lf 126458199326806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 864792845495992488) (lf 106390194929471084095537184) (lf 3178833)) (node (lf 53330676293661) (lf 1597507) (lf 16040960235) (lf 13422878792))) (node (node (node (lf 40134926082057) (lf 15302230060) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402149) (lf 909391) (lf 1720445434923302974)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 1008925627905638600) (lf 3359011)) (node (node (lf 7969822190145161560200) (lf 139654083887216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356244535) (lf 130307497435301) (lf 3514795)) (node (lf 8264866511433774596240) (lf 8412634141899923931268) (lf 139104396091597) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 15436513382) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 132506252353737) (lf 141304359002337)) (node (node (lf 117108525670533) (lf 117661166649416) (lf 117108525670533) (lf 117108525670533)) (lf 101167217803412) (lf 121510733455517) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 106115691405495) (lf 1071984270166769830) (lf 3482023)) (node (lf 99517145063587) (lf 99135754527523827993837576) (lf 69826438291503) (lf 139648178307096)))) (node (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1679555) (lf 132507192074417)) (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 12617996333166656798742) (lf 3391749)) (node (node (lf 118209782210711) (lf 2064591) (lf 118209782210711) (lf 118209782210711)) (lf 4362543129) (lf 140202833862871) (lf 3342663)) (node (lf 14966841503) (lf 96718788228421268288176160) (lf 128108608430249) (lf 11275395112))) (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 57727112241189) (lf 14832771277) (lf 2089179)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 5973286937) (lf 3195157)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 11584834534455803985946) (lf 123710025212065) (lf 3424599)) (node (lf 53330676293649) (lf 1630403) (lf 62129722712109) (lf 1736839))) (node (node (node (lf 110512261111941) (lf 12215287862) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 1958095) (lf 2105473)) (node (node (lf 99516071190675) (lf 1867971) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 6376087579) (lf 3424553)) (node (lf 50031738724379) (lf 35738356211759) (lf 129757741613220) (lf 3539303)) (node (lf 8265006124671490523280) (lf 98531217785703672605851654) (lf 130307497500845) (lf 105563317338136))) (node (node (node (lf 95118293049477) (lf 102266795671606) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 8855378520966094717072) (lf 141304224686305)) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973103861798) (lf 139103322218701) (lf 3506491)) (node (lf 990879889489084564) (lf 106115691372703) (lf 7584161895) (lf 3449251)) (node (lf 125906229436579) (lf 110514274869385) (lf 132507192090855) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de438a4a91821604d23bec77d0efe1dca547c0bb004605140344a8d8a0e1242545c32f05ed1cd639a841a9513131424649d786160c2415789d68d4319b423386330d421df2543c10702061a52542c05708ce0fea541c22b13592a06085830094af0b6c16880a493ef12ec52b46c78efe1b1a4c6c63512e72534365c9cb0c9218d4491863711de24c44b989f70fa60f442af849110fa039c4c646a78d4e1b2a53bc2c7063e29da358c6b10121272e31a89cb129929fe25e831f058e29ca4e5c635124623bc49889f70bb6272a53ec0f305e129ee07c82f094f3122c0a48490833306640b449e181060a5a370c9e10dc11a9635286e094ef19bc4ce4a7584620c1a539c671036e26724bdc00f019a25ec18582af061129c6220843f0c9d1b7e3bf86de94df082419782ee94db083c17a4a6b8892157a534c5950ab5299e1ab8223146229964d9825082f705ec36f4a6388ce14ea530c11d0615297e1a58a5c8e631cc420d4a5d835e0e7252dc119094d296608c830894af06c452ac0570271294e2cc855a94a308ac1834a4f87a2157a526c1f304a51cce1a4839a8d2f106c34b8732949708642b64a4981060a621b4c21f06d20bfa523c3c7098a122a522c6330266290e3c186c98eae1b22520c3cf0ab928fe0bd86c6943b166450e4a3d9446082c12f855b0aba111c01383d4947712e43194a398b1e119c1fc4a3782320c2a51ac4bf0c6528ce1f185970af128c611182fe945f166412e4a2d807200ec1814a2b8446162412741df83be11144fb4a2786c619a41cd4a2589ea124239ec78f0e7927d6105825e93930f442454819901a201c3ce87fd103620544078819102e2894104898d0ff2039c2c389c909f625cc40985cb13ea18cc25584b91456123a4e4c80f0ffa1e7440a8807144a263407389c9092128964078815103620344038a25145d2726403880d1036203c512881490332054407881b0ffa2034403879d103226340738a2713921242513c80f0ffa1e7440a8807131a039c10487f910360f2c2ab88090b22289c31984ab0972123427d8812944f203c40d89f5901a201c32f89ca90332054407881b101a201c5168a270c6628bc1e888190ab6172c4fa4819902a206c2ca88190cc218d440e4a2f902a206c40688070abe172c2ed89f4944f2054407881b101a201c51384fb12e6204c2e584b91456157a516c80f102a206c2be855d0ab60f2c2e888090b162062515c3cb1011289e403880f102a206c40684ab144d28a62cb89d2944f122c512c6370c720f442174a2384160f4c2ae4a218b92188a50fc117014928760fc855a85ab0b540524a1b8b8e156250cc0f1091d285e02e83cd08111cb617282d701491a3e347872d0835285608c89de94270fa42cf83e483bf193c2e485d713e907660ec809503bd28460cc84e50a4d283e496867f124d28361b6830094170f2c2ac4a098bde1852503c72f0835281610482f494070d244584a0184120bca4ffc36d119527f61b1837a93f703b44fcc50709190dee31d864112b10de61bc837a8f1b145432b46a987120c222d8c6a90f1a195a143c287051e16c413849f78c6e27d631c842e93e70e0c1c280a484c309840f4826293e30ddc18449ef83f2097a4f6c1fb05e927ae10789e98bba156a4f3c1fb05dd1b463c586d093cb17442ad49e38462097a4f0c6a50f01277e1f184a693bb08ac18549db802a0ef41df840886f70dec05249d984560c12155c2ab13af064c05249d585a608bc13046d38d4e1b4a4e9c3cb0ab9274616980a4939f07dc17749cd869a22c2350c53b0d421d4a4e5c64f139318dc4b949c792ee0e82366c7890d99271607380d09387037c17849c189a603840a946e78f121b9a4dfc20110ad235646a8014937b21a410488fa93771efc48380a4913b22743d68014937319dc46049b781e6134c0a9498b93160e6a4dac9a30ea126ce4be86dc93630db432b46ef8dde1e3c36249af8122106c35887890e5d26b6183830b0336048a4d5c4fb091926464c889008eab1d5c3aa49a98c2e194c4d3c9a30ee1264643488fb13221edc46688f5134e21a44c882ee934f26344d2c0e705e1262e32a8987930e1e32387c70f1316195a37cc6a70df1268e3c7878c93430c6c1d0499191f621a447988cd132223d24cec99d0745267e1cd899d92ee18ca4cdc77f0ef91596383870b0d521a84377878d0efa0bfc32a85650c65266611185ef0c66265e2b589958eb21dea4c9c5150a6d264631b86390c92192c21783d10abe0bb4248498f835e0e8a4c6c1ff042600524c5c6a70f2d26263c886f38efe1bca39fc7910efe1cfa4c3c78f0e0d261625b88f68c3f0384246461d856a187c30e824d03de156a4c1c1a1008e04da4c0c0f905e91ae638f869b81221a6c35c42958baa083c2ad41eb85320a540f5827e8eb31e3c3ac497f8e0e25f63c786ee92f7005411d80cd061525e6002800f042d25de3be817b8efe1c2a0bbc17b02ee01dc0ae815b0d2b000404886910f121ac2349c0010d2a1a4a4bac6a70e1d25ce27a8503085d25c6000841b0d261de4398496f8b3a08c4130442b885600524b6c2230ad525ae0878517093525a623184ed0a75259e275850f0a6d25964b284af097223da4b2c933096623e24b1c4af097a1faa4b0c925095e249a4afc3cb0915257644684af111d256e3d483130f5d) (q (ReplayFast.packedGroup 6 0xaec1ac839a96132c244658675118d2c2633c868112ad02d60dd80b4960f115c22a8652816b0144166846b01690dc628c837095a7186c30b846315a52c161b78b038be6195257dc82f15f52c062f3857495ff083417b4afd86ba195a57dc009002600443b14af986ba2b3a57bc37f0e592bd62f7865286e30dc432b4a9787922a5a579c3c90b2e15624d4c5830bde26a2578c09f012a0baa577c9a70c2d1ed600487b495db0d7452f4aeb843204041864abf91762afa574c57b122d239e00488e695cf0d941b3869e95c31b943538ae095cb176c2e58ac095c70d743c64ac190da2b02570c25304a207bc10c82f30616034c080813495bf06f40d7881295bb2224009800900221e2256dc2af04752b662b985790562182256bc3e3146615cc1588609047216dc0f4855a8e7f1cfc24c4ad586ba0e6c4c38ace95a717ac3a14ad18d661aec30d86190b7a179c2ac857307820f641fa4acf8bde1952566c69f0e3a0f7a475c219049d1ba600488ea8d9f1764327434781221ad437486cf04de05841a34acb80a206ec09c4ac980ae163c1294ac7862a04e40998051150d079e13481e6930b00244c24ac580221d9a561c86d0c9e17242eb86391583004c00880090efd2afe009801100121e1a477c8a3140e23ba55ec86f13ce1e7451cc0e305e1284e23189ae940f193c31b86390bc200224c2c01100261d6a399c2c10e6525ee1b68315141a1d3417f4933802600443c548ef8c9e18dc31c85e111d7004c008889c91cf004c008877491c7015c25d8a388f6b004c3da474d843e238a28dc74d0a35099e133869491c7086c54348df826a1bbc50648db8dee1c9c24e48d9950e087c15b825091ab086c0f8824e87c3114c35c83e0919f233c3fd8349100123462db8608919f0d2c1a7884485d3025417448cd80ea11a405a48b58c86004a441c90f097a1f9a3f5c7eb121d219e47984b9121d212e3c584b70ef120a63d084bd0f15201e4b18933096e1fb23f5c4af12151f863f089850fc51f8625984bf0fd51f0e3df87ed097e23e23dfc4bd09721f8a3ddc44909211ee6225844709211ed6008879c8f670ef424847b1801625ea350c4b90d4100563e680148f431f0c3d8478f8fa21e3a3c5c7990f151e263d487888f0f1ebc3c3477f8f4a1dfa3cec7bf11a91de63e087788eef1f2c3bb47758f3a1dd23b3c7c70ecd1d963e987648ec71e7c3b1475b8f421d6a3abc7b70ead1d2e22d8a12885f1eec21747058f721d2a01ac0350e090efe02283be876f1ecc1db43e988b60fa21f2c45b07c90f9e22d83e68e9f1eec3a743e188a60f821efc45307bd0f7622983dc87c30eec1f043df87760f7a1eec3bb07b910be3da842e8027004c2174009801210ba008c011085d005647380148f63236c00a478f91d600523c5c7e100291e2644180148f0f22d400a477f90ce00523bcc8d900291dde47180148eeb201c00a476791be00523b2c8ef00291d8e41480148eb7212c00a4757919a00523a7c8d100291d2e46780148e0b1ec400a4429885200521dfc3bf00290ede1db8014883f107c00a43bd877a0052355c7050d5502463a7809080031d3c00047178e9e1c5a36dc7790db51b063bc86c08e3b1de438e47438f12281a348c7890d211ca63c487668e331e243a547138f121c4a381c7890e051afe3c486be8d5b1e2435646a38f0e1a8a388c7870e311b9638886e48dd71c4437547258efe1c9234ec78b0d391bf63c586fc816b1d5c05a47278eae1d0a36bc7570e511abe3bb86ae80431ddc01046bb8eee1dd235bc7770eb51ace3bb872683cf1e3c0f345b58ec616d2357c7650b69079e36b81e6816b1aec05a40918d6e0242351c6af01211a7e359809080431a8c010469d8d3e008234cc69d0041000634c800082ef0d340bb497b802225ea543c039150d28f60048a3c8837115c20d4a678622299a350c58b0d4129fe1a78a7e83bf0ef40ef4a1789a6285a509c3bf1425275619489d4845300ec11445fb88ae17ea237c45108dd0f0e1dc83c28bf3115c2fc45fd88ae17f228dc4550a350f161dc83c480b300dc02c43e1807a0f821efc03d07bd0f7601e83dc88db1144236447188a211c2088c03902210f561de83d480d700fc0354067807e019a034c03f00d111fe22c847e88fb116423e448188b21202091c0410245049e02081268243010409041258082049211dc043047508e602182388a4f117429343d7877a0f5a304c45f0c1114a622e852887d30efc1f443e5877e0f92305c45f0c150f9e1df83e680db00fc0364a8f807e2a3a508c45d14212aee1f185729573042c24d46b58d6a0242348c69100012ade111824e956b16344a44ab38c2a186c2f582cd135d2ac613c82928e031c4438046fb8f1e1bea155c0c105551da608e83088b6314342d8472f84f207b220dc41b0bf21cbc3c48768955f268c3bd4aad8232128a3d6c8a30f592aae2ea85608dab024435787870da91dae2ea82050ac11ad63b586b486730ce41d54aa9915222cc28a88a6954f04041814aa5822a1292551c57f0b1623f2550c4e109410df61bf837d01492a7e54f85910b0a20e254fc82b0b0e23f254ec79f0b221eda4e8c2df13a12a6e22f84590c552a66233861a952f16842ac49f580be27d23d6c7ad01492a56080850d0949143e2878498952701f40e381848d1b1e1c34680008e2b) (ReplayFast.packedGroup 6 0x9542034ba994662d7455d44d589aa133c55e4695843e086c34a4121833a04823d5c10b096a1eaa5d3c1bd0f1a04dc3538796936b195c4da8536974b034c09c4aef95de195217ec3150d4e1b9417e81368b770f042484291804600b412f4203840601fc14c82910b7609fa157c4a506160abc0cf838e974703cc10782f2974308d41864b9f83de0bd25cec4670a712e6e25384a1033a03340904b998cb2269c5c54b9786ca0afc1d04b95837e0e825c9c0eb05e12e4602382b504b52e3e27a848c971b0f3450c4a1388d6284a5c5c4670b1e18624d0c1bd13412e162b48ab98eba1c9c24c4a098cce2822377c3030dde04d21bacab906ea229443080e701f6227255cc8b11156229443081ff170923be5c588ef0b9e2ae25c5c64f0c6e2ae25c4c7850d4e27da5c3c1ff13a52e1645186390c6e2c9c52786e895070c945414ab991462ae25c1c1b102650dd61ba88a49703268c3c641df8ba2077c2ac4b7f946225fc1d04b7d8e4e1d725bdc20708552d6618d82cb15912cb60fe821108552c9e45185cb0bb61ba2467c2230f570f6c5ac4375914622c445583750a0e2c9a1bac861115622c440083750f551f7625c8a728f57226440088a305e20c3c17a8209041e209442288cf0f560b043ee848f091a0f4427a86370dd11f7625584d309a2227c454859114e51eae3ee82f1061e226440088a314da211446782c10f5622a427d8b278c6e124431c83d10dd11eae33884bd14e62cb42be8591115e227c2e88a0a86eb218445588b111462c6c43f86350f562aa441282f106621f741ba88af0d0217443278637157318e428186e89553082454547ab91461a0c27d864f0c6e176c59343758b1a22a43368319097a18cc3c187550dae1dec4d1873d036222ac3d5889b114222cc554837515721a8444f8b03879613142474ab989d214b42468491098a0f0444f805707f50dd64b485390ca6195c29b846b0bd60dd42758b029553229c5548ab896f3168c4f240ff82aa054c0e380fe88e725f417f444f88e6113a16ac2e305a9136e33584da96ef08041774b75805a03f235cc56b0ad2088435c83dc96e706440904b71844628c42b78b6f8d6e1bd25b6c48b091a00bc1eb40d7891e1114246404b8096035c09c4a1f86560df41838309046e287a5b5c32706152da608481050d292d9e37b872709352d7e18a8b5e96cb194c4d3861496c7088c1284b618a2a194a5afc0570b12088c51588d5060609440f982c3150d2d76158823896b7083c5554b5991b60c0a5abc11d13bd2d5607182f4931f0b2c4c74b5386da28c44c48ace93e7034c58d42db875e0ed416d89f2830f061c0c6853696a303d4071879c85430a9c150824c9493041c524480584a607d634681f48f371e6c40289ae85fb0bf41284b038e862cac58189ae969f1b9c3584b4d846a15d25a5c20f05dd2d261b68654968f1bb41674b45859206e41d14b438352041c09b4b4180ae0fda59fc4bf11e928b622884550a691e9e51687a695ef114422b861495a7244446e87c5135d2af641883a7874e24ba542c323076a2bdc1d74a4d8096293236cc1f1043609320fac6d903e90a2e0dc869e8513094c0f1825080f30a2414581f300f129261b5830091a7247c009800900221e3a1d3c7e9074e193c31b86390f6a176c49443a7874e16442c3858d125223d4495892d0ba22bcc398c6370c721ed21d3c3a710dd136e0de839c874f229431a89310642136c31b86390f6a0e9c4968a0f0d0212f445e863306ba06f43c28975163e2bb41d08851101e0ad40418a49030a08341768abc874f18dc31c87b512620c8448288d30f7a22941d38851058a1cc445e8683124e12f431989290ef61e143c189a30dca1b5c5828371150a157c2ac81ef042607fc126825315921e74025805111ea031c34f85970d2608744954a8587820f2454288f48e630b144988321163e0d243858ad5133624ac4948a3515a50e9e31b86390f6a1cc445e8929041e157c1778449074e0a62398c60d0f6a0c84452839306ba0b2c398880f069606bc56a89c7125612fc4948ad395e623d2398c7b5120e020c0c2818101c603d40b4879d013e0254175873089b718d44988321120a234c3de85bd125218dc2ee85d10bb6214449687b5058a136c59f88bd0d06249c25e86330ef61e044d186bb160a0dc45694b3f858a0e4c1ae8b1f0d161c1c385870d1346266c35d86570c66186c28684ab08c215223dac9070f6924ce31c86370fce00244994b3d8c6e18e455f4b3b8c6e18e4562cb3515892ce61618252966f01440d68138966b17442ed8b339236004c004801100292b164a489130bae004c0048ac4966321e42e88874962b176458a485b90b6174442b4b2f8c6e18e45604b2d8b1a0c8416581bd13392cae1ba83730d612ca619182ee964f18e437449338fce18dc31c8932964b06d429d4ad38c362b4c23586b096470d2c0db839c8e6307ec52480128033093400c82508bdb1a4434986b10bda1cc2590c855041e24f258fc35d0e652c7602b824e806f00e401b813696370c8c17845138a2614da58cc6790d0625124dcc9b91195255e58c89570cfe251258cc6770cea250258bc45108ae186258ac5dd1291271e2c682cb138e18ca589c45108aa14e2588c6830d02250256bc59715ad2c3e15a824c961b069c1ad839c921b243433f89189617))) (q (ReplayFast.packedGroup 6 0x15f42d0859511e6245c311867f121e2ffc3bd878512fa268c4ba8a31163e22240be884e8c47244c48d85a111e615f423988bb123e241c6138425084e116420e845f0c52193c15a84fb0a0e243c473834b0fb911ce4368913123e241c613891b08b2117c34086350c462a6c32789230afa168431d882f09f6219c451890f0cc6312c18783230c6622243bd836d15d211ca625c9a5177e0bbc109874e98930c9c17947eb88b6117425584a10fd52f1e20e8bc6988f0c9c1784c3984420942619c357164505f648f86351246243c22d845d0c7605f44518ae306ba242c5f78c3905de0c3c19384db0fcd05f648f890f0ce20e4c613845b084a028c0508099084e117420e863b11462b8c1a5835d1216239c5f78c3905de0bd44c08327064a1f9c0ee882f13422af415a817d03d5220e6198882988b06fc34d4ae988b6117c10c822315d1310e22d845f0af5310622d845d098e128261fc45b08ba0c0461ec101095130ee07c8b1a987307ec106874e985f116c22e84ab096e30ba5bacb2916ea2c6a619c45b08ba12ac6194c378a8e13ec4834c0189f6116422e85470a9a130c26884ab0342242c60087e6986b13ec2a34c33955a1faa618c02d0e9d30be250890a985b03241814c2b81e60bca5e3c357178d30a61e58404984f10942138ac5123d2a6e2d182e1153530960818302984719e432e4c21865e273a4c7c947131e24f230ac4670c29307e1898822983b2ad441d4ba1846a2e8409e8306916b307460f8c1d0c8a09dc45a82970b9e24ba60fc1fb10dd307631d8c1b10f5293e0fe85df149d30662e68c189803042c60048b58c8a020c45a45cf8bc2173c0094c1b83f6260260cc5df0025305e2c4822307b612cc319877b0eb215b2043c17f030602dc0434c1586da0bfa56ec4f50a062b72609c65f182319844e54ac98cbe0ea455e46e18b1a28d43708ac8981f2abc3c64c0d83fe0bd2605c1bb00a204da604c0910ed9301e2e3855a980b03e424846c38d6a1b0c0884c03929a0d8c4484c0180ae04da5ffc31d1475191e21584290c8d1b562e985c711a5070636a81c097fb07ec106878e960308645804bd3866a01840a64a3d801a28f24e3c66f138d2f1e320863d0c7e1ba257bc45b08be15da559caf715652ebe3338ace8bdb115c2f64a1388a2284a34ac03b0d292e663338b9896d300e45b44b7f86222dfa02fc20b00bd2a0e0058bd28407001c1014a3d801e2a0a4e3c31d138d1e6e405879a874f08f41d348cd836a23324ebcbe513ad27564ea8a3c942b133450a4b978b322f1a334c669172d2ea62cb8ba8968b0c6c5a247b1800a1ec2558c5cd156112062d28480952f174c54b4ae38cd62b8a57cc66915f10f8601e83e096a30c844104b358ba22eba58cc0f916a12c562e58b3493732c644dc485b962a216a4c2c84f13091ba645186e89783190c5e0474b808a1d2a1f4c04507d10f9e02283e6956307f45584bfb81de2e0e10382f296cb02ec0354a8d817e019a51fc3cb091d282608584b1170527d651f8132931f23ec2c0893488ff0c6c4c7443d887a11fa02fc5a5079e017c220856091a308c416943e586ee0c1a098c321104204c4434887510de23441f249d58b4a27d2468cbfb10f50f9643a83cb05bf16942ac425f81ee03943bf4131863e218c25e832110422fcc094830f10de0b7c0d881310ffa097c1f285bd10f621d459783d1151a157c07b80e503f21dfa1f2c58110e21e941f5856307ce17bc2c584670cce28245b287710ee614344d1872517de2b3c1fd83550782294443d877f01ee2a3212fc3eb0c1a194443b823110ea16641f2825f11a215d216fc4bd13aa0b7a1f2c2310f4a16641698a1d147a0f94530877e85bf21dc11883eb0f4a04a45fe88750b3228f416f8a6107c90b7e2cc8bc705be1dfa5fec87704622fe6169887493ab162c23383eb0f4a199c2b185ef0b020f9c438887510f62754567865306aa14345288bef0efe082c5fc8bfb8c722b925fcc3d30abd275633387950f261d5435d8539141214342de8bef165e0f442af81f904161dfa169c5990af1097e4ea822f05a6097c012825c935b2f944d64bf7808a0f9212fc09700d2275205ec0bd00d2097a5fac5090c9d2fce18c885e8b0316042f78b8497e31cf424c4bef823a12a2234c469037e14ea5f6c4690a712fae23483fa97d30c2c0cd830697b300bc1ea45b5902a03d45ec426b8bd209ac2da4be7891e123422283d697cb0104021830a97c707bc1794b7d96fa12725f0c0cd0921017e02f83cf080d2f7e118830a97bb0d942fb86548903017c1058262888311042404bdb83ee081c3b24bd98ece038c40a49e5841227925ebc48d0916039c1de4b2b96561ac428c865697ab26243c64bd386fa029408d830897a319ac3c64bcf837a0c6c5e14bcd81da134c24949ab898626aa5e5c23506152f260a8802302a902f612e80bd04bd2f1e10581f9077e15e2473c80d11cd2e161ed84ad0a2a2e125e2c66d0cc2251256ac66915a92f0e02b84bb02712f0631d864511a529ae2268a6a977f07fc1774bbd8662270a517c32104461eaa16fc599145208b4517825f05be01a25ddc4eb0a2214da5dcc4670a692ede08c8bb5898e129a477c8ef1089278e19689e297670cb408b81549763055c0c881528db71b6c34f4baf8b2a15625d6c59505292eae2ff857484ab) (q (ReplayFast.packedGroup 6 0x140c55f412182421282011c02313a1173e01185ce8b8b008c60c45c3804622d22a4c02315050b6e01182da83bf008c0ef45058046287a16ac02305a913de0118a848013008c00440118046004222fc023140d11760118a568027008c009437d80460df2155c0230555116e01189d688b3008c396437980460de2052c023014910d62ea8a0a885b284425244258b321092213c48b005e1232212cb9713aa02f220ec63715b1104e262895e866b10b427a817c8657216c42e85d512a90ca602289da84ab0f2c24942038a6e10d429c417d925e206c28284f711a5028e28384f50a06239a050c5c308261712011c9070142008c47984cf0651008e48f80a109f605f422c845d0b16008c25584bf096615243f3890b08b604ec4d54023923e028410186831176197c011832b0c660c3c18f891310da188c3f340a182fa243c33682550fce028405188f281430284194c82f1225095612a8c4112150956050817d121e19b4011832b095e244c41788f30b160952050c17d121e19b4011832b095602843f384d311e6162c48982558c660c3c311886c814305f4487866d0046028448584c511e6162c51a831f063222ec436845f1111028609484ab02fa243c33680230656125426c891304aa18cc18f80a08407247c0be845908ba13ec2a384d1099e1f9c4798c11014705f42c58023065628d418f8913014321b453788ba813314545b340238f0a25d43bd897d065605f422c845d065222ec337886d01320cd4444831315d2228c1ab82ff04321074427820101420ad4051880d0696297c591839d0fce243c0d083330a92008c17b40a3865608040518b5504061d3c60d8906814321b4195817d0f0a25d419488bb01320cd44448ae911461074427820106ae0c4c3378425014209fc1d0834b034220345aa816902fe03e4483441d8cde0b1c1cfc34904fd0cd620e833506560c9448f877b13460cf41cf8922813321b4194878512ea0264483439f914622ec0be80a30142194457c838f1536245a13fc31306ae0e6a04cc91f1176107428384fb101a243c0db8c0117822034195817d01460264213841d11460d2c1cf82b5058e213c10081eb05260214003827e873f05f4337891f164a0e7a600c64d123d09560be857f122e09544894b59837a29da22dc45b08ba12a2056c0ad0c312c961ae89228653247c19489238c6a248a201c46b1649051e18c8a8080d300c41eb40238656026412d825d0046100c0a3806888bf0cac610845b08ba2fbc58d8c3116510ca60be866106520d543bd89a3159e245c22f89128653107419483359782228a194c32911121dec4be891f08b6117460083350fce0c645408301187a242a19ac86d06560cd46108bbd17f61d3a57bc10b06052ba620e8bc0865305f448f863512460cac1948a9b122e17bc2bf877b0eb22ba41958329060d2a6e53a832a88bf0cac22d845f0b3215ca417c32b08b611642d28c2884ab0cac2cc8af708b611641e5825514510cae195882e8fd70f6c24c44d58d2a0c0a195c425084e107448f8bc7123e135445d87eb0656222418b817d0b1a2d64487866d0c661dec4be8a9b1803117422f835506da308c4914b59920e247c26a88bb0d061fac1958889062e05f42c6845908ba13ec2a38c13099e18cc47987850d4e30023f5c45908ba12ac3f5890f0d0630da3f5c52b0fd505d61988a7c82e705d40b985368657135445d832b09aa22ec5ac832310d92d6626a88bb16b2245c621823510da2ca458d802d0e9e26944834b5982fa247c31a89230cc21f9c190858d185e18cc3bd89a30eb217bc5678355060e2ba610c856a86570cac489886d1896241a441c1c90755135648f8c2709a91b6e0798c4689ab247c31d84d484531b6c11444d5923e2ba44448883063a05f4165845b084a109c22c845d083a228c26a84ab185e1f9c5ac890b096623cc48384fb0a92151c0e5867711ce248c489834b15aa0f2c48b859708092d6622d845d15591356451891f15d22224441831d02fa19bc165858d047a1094213845908ba107431989c70f0a06844ba86e507360d2c43688e70a02152426a88f3189e1f9c1d38b5903de2602441c31d02fa19bc165858d084a109c20e890f110618cc3c28975189a309c1d081b711ce21b4627c0eb188d309e2128427083a18d46134c4d8c6a05f433782cb11060c742c6890f0fce18cc3c2897513421094213841d184f248c1ae8bc78c761ba2574c31d02fa19bc165891f0b1a21b45e3892306c62ba44878c2712fa1bcc383877b0f220e84319852f0cad309e1b18c26987f0f2c61ac0f3091d2ba61b182f9063a05f433782cb072608f422c845d186a1e144ba86e50742068448384fb0a92134419d82ef063a05f4165858d03de2ba41264c3586c60c740be866f0596163422c845d0c6612ac48384fb0a9206841d0870712fa268c1808c3f0cae125c4854bc7863a05f4337891f0b1a116422e8bc712fa1dec31984ab120e1fac33b8c34978f2f1c613c31d1537116c22f8a3105fe245c10c857a923703bc17b486781d60bda239cb810e0d05f6483891310da11cc45d817d061e0c7c18e87e7105e188e0798a0082fb21b4489891f123605f4173c20916f105f6239886d1226247c613891b0146026422c845f105e05f431389eb05cd05f6489891f0d9611cc45d863b11460d74332886d1236) (ReplayFast.packedGroup 6 0x3062628c66b095e2b8c614caaf0c65306625383e7094a123424784e107fe149c0ca814e931f0c9c26bc63b10f502ce1a78c3080d702cc29c405f80be01ac4c7832d10fa30a426b80f305e608244a64a1f819212720f1c1e30ad9263e26389308b03064c50f838e8903160400a4141931e252202fc05f028201ac60c8480988707dc10387a089030cb462184d701e60bcc104893c80bf05044394033879e00cc02f82d50901313610382090ecd312e0fb82070f3931060fb82070ef130be3aa87829833134c53ec065065a24a42d2820900f60bcc06f80ef0f3905066178863028221ea39fc3db0e7d214e429851510e1214e4298876828330640a0851510de131c4384141828212ac43b886f098e18ec429c86910c221c41ed873f15c5071e03081c7029901ae429806b064e29f449848538282214c46288c1104e01ac19384ab117a131c26980f3117e22dc1798a4b8b0e198c28a83db0e7e0c9c3c683551186084c0ff84990f0e1d0408986b714960c1256dcadb16d5214e6208835028224fc03584ab0cca0c742c386330f0a25d41938c4f188e204c06f80ef027e1e844f38855069e0b041cd835510a60c12621c4c7124d3106620806b0db620c2620c14100d60c9c6278c23095630dc6238a1181be03bc079879d13ce284261bcc4f0db6203a508c31d125621442c38a10985f0c9c17882ef01be03bc079813f0f3a07a45b54c2385e2037c07780f30f3a203c4f3834f10a1235e160885090a707a4177473586162b6c184406b80d621ea287c3bb11ae145424c406b90c621cc43e88210ce201ac08c81010d7a0504255887710e2161c28a86330ef61cf424f83db10de134c434406b90e621f40358c230ce21af40a084ab10de134c54f86330ef61e0c39e875510e214544298c1306ce0d94432886b10ee21a43fe8b8507b62fb40db85f50a1e1a6c101873498271dec4d18bd095270d3c508c2c114e5214e01c803d093d01ae61186710d7a0504255886f09a62a7c319806b10421e144ba877b134618ec429406b8a0e03b42698a931422061403f806b01020532429c67110a62c7c43049d7807e275a5fcc6330b0e24aa5bdc5d10b42156a2bac5dd0abd142660982b3964621820a0cbf9064e2f94284823116d60c1c5f48119022605044b785750566182461781f716f530be1188b6b027e31225ffc2b30ae914265fc850911860c9c5ff8113027e0bcc613c1ff04261e1a5ffc3271796311c44ec0df01de1e1a284c50917f22ffc6234509984e2fe425586710a1220fc18e889d0c6616444818c2989a624c244ec78512ea256418e8671186e0c9c1848bcb06aa18ec44e45098a12309c5fc8c2f185220f461ec67109560c74319892f0b22134c4804c29986e19c41938b6b06122f2c11b83550c7630f4419882515c61e5c4ba883109a630a261ec67109560c743198591113a1c1c4d18bd111ee134c4924c2f8a12309c5fc8327185e30f4089813f182130f65fc8c270a1230bc5fc83271796311c06f80ef0f1d30be6178c37827e311a618c31d05820e8a617c78512ea1dec4d18671064e0c245e583550c76227418e883315c6209244ec89d188d1426263893117f204645b58237064e2f2c26684c7184e249c33281190a1230bc4978327061218ec600838e985f037c077875715b21d8a284c665064e04641848be50f0a25d46148509071e300406f80ef0c8d1426193811906122f941c38c4701be03bc1df84290a1130a6193830906aa18ec1c78c0101be03bc44e831d0ec5300660082f2913b037c077877516462272613cc4f17f13046179894b03fe084c3c74bf9982208c45fc8c23898e21ba5fcc86f09a62d3e5fb8bf884df2d3c1374c119822218a5f6c1b517d930464398c111833134c4374acd88a62b32609c35d10c12b9e34f8ae705760e82608cc1110f5214e4298ae31089304643e86710d7a12ac31d882110d221844378591098e18cc438877b13462b8a040c50701da061431b8639010229e4485844907ad1af618e88208a13149c25440818c7218dc004850901020612346c68d0d79300604a8193029a00940354bff81be03bc09f87a1046a2daa5dcc66717712f26591898715c52d9e3838b229423052c0e3845a823b04740688a1117dd10b608e842d01a11d2e31b874a93f303e44fc48a3801e228a592c16501a1295e28180090026295a574c66f12a908a601d82288b9b17342af4ad98b222ffa54dc32d04620c1250cc3d3143108461e982110abd070e0e781c301492a16247802717cd2a0e10289e894c7131c4fd4a5780221e2a4f7c0090022004c3b3400180021db24b7c2d512dd01ee11589ee8067082c03d8032943f025c0ed4a07924a12b447a49d780c602924eac2cb17150aae02d8bc902a60aac016825a8e9718e448545758af61d2c2ba49d18a06244a4d6c9491357162c47d4923814605f248bc3cb141628942e585db122d247e485855c922f002400880130ef1244e008800900261e82487c59111f50856004821492170f4c1e88907885e23ce00880130779239e008801300121dda45dc3cb0b2e2cd45058939162a13d420948b587c618042cd85728993132427d895e914708d44d6486d859621b2444c5910b1a23fa436c58d133914064938501101d213e3398a62905f062c09b480d87820fea3f3c1e904711d3e30085748e5b)))) (q (q (ReplayFast.packedGroup 6 0x2b6442882410f09016600c8058890707fc1098776854f0a9c17f42b387c6165c56b814916f502be00380af0e5a134c159888f106a204c47c859110e603cc4a188c10622199425586330f0a25d4439836310a62154241893c8fff13d44e844838a12177410784830abd0ace39684c709a612ac00386630566220441388bf116e0b542c886330ef62e041b68763913218ec46442b38e5a198c26984c7015e12ac00387ff036e0acc4118833107a0d8c28a882101e626d44b088368567001c057872d098e134c33187ff09562024159876312750ace00384ab0e5a131c26980af0cc61ffc404836305aa06dc15980f311ae23dc28a89b511f62586274850891af0d8c33188d706c6198c56c878512ea2c8c31d88a685670d8c331887117a21e5c4ba863b056520260db8663111a221428a8ad90f061d5429b885f09d22254079850911211ffe3ff87f9102220241b188d798262b62396c72d124d06ce16481b3074121962cb89ea90a70b041a7839a8e5b22f439688308f4706ac622472d815e1acc1b1800705aa19ac255872d101e06dc5e887970f2225d437c899b07420bfc12186328e5b02bc492886f0d660d8c00382d50cd612ac26688f5101e24a456c81b703821e144e38975125a0e845d688d68d67001c44540af815e1acc4a140af8e5a2324057872d010229ec431472d815e001c359883d0cc62254396876386c6303c61e440b83fe102a396c4c712751ace057808114f602bc298c0ed0a0e21d4284c63708d318e41ffc90b09210206269814b01010cde01583d685ab0c7418b8880815f02bc5c9886e848325d4399418788d2061c1f083f707ea09041d085310cad070616a892a815f02bc49341498af215cc0f48b5c828702c40e040af828622f2035c0af00d5050e41883ff000e0cdc0a18149061e12544948a6d0a120bd410981ff164a1e721ffc00707fe001c19b89290d66052453689250cd60c3c266872d15b223d2396c66b0f0a25d446b839a8d67052453682f5042607fc0a1814910a21e741a48b25114917de1b182608b030bd422dc21303fe1d8a205c2130f110ffe1b1888a879f309c17a42d597f209863bd897d146105063bd863280bf07fc3ce405b97ce00c4247400780b61b6c003887c80b7001c4984033865a016c1718260800f00cc003832d00be050416a805b80ca016c07982f304122f9a16ac00700660b5449443298d661e020a0c033000e0cb402f82e304c2050419682e3065224a4130c0f302a60bcc5fd804103ee0ef42474141800e00cc53e805f000e0cb41f38a5b17ca00cc130814105ab0cb410482ee84c30cb417183cf05aa098c1308c4c85c7037c089815285ab0cb416a82e3022e116c5d943cf8b4624a2019c873006621ea155c9c101e20efa019c863055600ca194c2310b322e5c4f142ab80be001c1968be5055608c41968be9060e0ca40308bff01490ca619682310616044c5a7859f13c62e5c43a42ab84620cb408c8a5b14c22a6c4ee82ab077d03a603283cb0b4a102203dc03f02a500ce003832d17ca017c01980e906520fa443a8065065a169403d840b08120f3c4ed811302aa030c22d432980be0cb4032811902aa03fc31d858081ff0cb452c40e980be0f9c52d88710a2a19ac3d1886510d621dc43487fd12ca16141ed873f036e2e145f885f50bee1d4432b8bed06ce03fa019c007065a2f9402f83ff10ea0cb4032872d0b4a01ec4ed832901d20fa45d880328e5b044c06e8152865302ec52d80e901ba0ca21ffc05f07ce296c31d89fb140e214a003c00707fe1b6c49343ff90e6001e02f800707fe232445e870f81e618dc24684f50e590ffe431800787fe001c387891781e620c2387c821000f0ffc00380df01de03cc193879d177e24a2003c87b063a0ffc33580070c7621bc07683750ffa25841ae8916800f0c741ff866b000e017c08c886f01da03c407084a7077e1294286863b130e263c40c870f0565263e33587850ffa25d4159498786aa0d745d088ac87ff311c1ff4917930e2c8a1ffc821188e0ffa39ac597122d142633588a5124a21445718987163d0ffe1ff800710f621bc3358ad910ee21a443a83cb0b2e2894572855887ff311c3c2897507fe0c7433585090e6a1ff24b0c86115c621c239ac87b00be27ec43743ff988e135a09ec58d1662282a003c007027a21cc0798926827b311c4394007827a001c43180f3117904f60038827027a017c05d88bf095e22f443182f314960e1e45b82af947e230a07fc20312ce26ba003c0ff000e04f402f83ff01e61af4157838688030d2c43042af82320abc18443ff81fe001c09e856300be306417886bd070f21c443088210b0e314207fc00701fe03cc26b42338796168420240ff827a18ec178887a800f001c4c7813d18a6158c02f8119094e0f9c4378c4f01be03bc5b583090f3a07a42c0815508020ffc2ae8928800f017c2b1813d000e263c4b0883110de313c61b8c231421001e08c84a717ca1cd4185830907ce003c003823303d20e1c05289d705de03fa629c831124a22942c3831d18a1263e09e82f110dd02ee08c815302a202ec22d413d864e04f443145b18b42282a09ec66b064e0c3c02f898f18a604f4410886f10c2161c076835d18a21ff443882b30e0e16c42524c53931e0c9c187856300be208443788610b0e31444388c198232) (q (ReplayFast.packedGroup 6 0x269407d878e959b109c5eb40e58916109c07283bc959316944e94aa580620ef254dc6430c8a2a56485848a84df0b04164826e950703ec073878a94fb161447d403d807a00ec2b64a7b927604643fa4a4b864a2f7a51dc20105e928964be8a808287050c30d4a1392fa087c17f4a078b322a0a335c66b140d1cfe259873e90db0c74436426b8b7e09aa508c68103bd15d60fe8574940f12c45d345f988ae17e20cdc19b180127ee11e8ac893eb0c5c60b414388a2050a396c36d0e59279618782ee90db19bc43646e186421b82379c35d0de5278e608887a93ab19cc4ea49d7864e270a4e8c03d159927062698b8c85c70c9c17149a78ce22b6221ac5950869073e0e78bd28fff13ec3ff48678662219a36ac5d10da90cde2248336931f163412849898c2e186421b846c930f2bac09b496b8dae0fda4b2c20d05e90a2e0d3828a81eb206c07180f492c3031c349495d80ae094246bcb07134e2c5a08dc11b02c6034212ec22b04b90a4614880bc85ab0e4c16a48cb8626225216ac2d5183d00560ff8213002922661dd8568912f1fe4103877488b7082422d485b92fa268c60a8b010ca91b0e0ff855a81eb03d440d43d5912a0c9441e402b80560f5201cc0390d8520fe2ea862c81eb03d43c7481d80ae1644129481193ea0e823c8c32505e11cee1928b768c97192c1d3470f8bae193a355c6ab0e75196609c8b91074114c6288865685bf12f43f4400785be001c4ac43ff8c8a190c1ff408181de084c17b400785be21f40038333139e270c5ed891b0ec9001e16f88cb128a21f40038897107e14c43878081103a06dc18986710f221e144ba839d06ae19623c8c0f30ce22b6448184d3147e2532387c8cb010220741a586598c7622ca040c0f30a0e29ec040848c8a6324c416fc2df015e10064398333080112b63bd89a315f111ce06f82f28803273c4e18bfb0f410b7e057840105be0ccc387440190c60b7e3c880af05be1004079833305ee26944e782070f1d100643d82df85be1e440798811015d0b7e00380af0f2212b4200866b10be0c4c1b185310ffa06dc239839d10e21c2c4cd865910d221d41e5841305be13d457246598cd612e4319858b0b0a21d443c8877166a0f4459745318f2212b44fd4401907627ec20087fc895b1e4433580af000e131c26984ad06c6196429881b710b611ce189847290b714c40b580af08020ccc61144018c761002298c0af0f2214c43fe883b81e62042298c0af0f2214c4076881186660bc2298c5310f2111ce1b1866b08e60e7232cc4ab10e223dc18983330cb220440db8c23073a1c2c4cd86330afa162c49a89e5127112b6256885e906716744f24791815e21bc39ac333139e270c3ce8c4b12351c3e4e789c317f61e1a32cc33301d628e462082f68bef115c22a8658895b0ccc4e782f117f6037c3c4413d836e0d3c1ce40af827a250c256813d10e603cc057848d0c6e1ffa256c13d124d070628a84ad177104f609e88c9038204f4057870f10c5098654a8656830f18dc4c2413d800e061c09e883d05aa19ac44a83630f9e17dc49d413d830e0704057826106c604f4419831313f61fe4379863b10491bce3358bc88bf3284c2fc841b0ede119434d413d800e0b541308363030e19ac0e0813d126a1f142fbc515095e1e343cb87950f2225d437c872713360bfc518896b09322b64319821f159a090c5ca413d800e0b541b1866b027a03cc29786f30bee18ec1ba8b230e0e1c2c4d1899b17a22b6449b873511ed17de1b1866b14622f542fb46f39032303c408413d86c619ac43884af0f1a1e444cd8ad90c6621a42be813c8a5f141c2844261830e07040038823111a25741308ae30c7621fa130c891063a19ac3cb879112ea266c31d8ad90c6621fc442857d0b1a2c7c42d8a0a830f14bc41e852f03821254057800705aa22541b1866b10f6252c079848d091e13a41e083cb120212e42c88ad904c21dec3c2878312fa268c4ba86d70eaa0c040c382fe8a5f070433580af000e27ec379882310421fe41b1831301e606dc246848f09d213d42818afb106e0f2c2e5882b09721a844da883b0a1a14bc41c8a69154a116a297c56307ce14ba379c1c1015e27ec24a800705aa22641b185f70de621d4079848d09ea220628188098c6e27ba3dec8fb133628ea379c66b0f7a2b6440488808bef0d8c33582230b0e17dc5188ad910321bd44be86f3036e1adc38387910ada06cc5838657007a0f7428c871d15cd226642f80f3091a18dc56e488190ee0acc43447bd93f61ef4404c0f3091a123c27a863712151ef631d898e830f087c0c347a381de2bfa396cc151312195a359c5bf142507060e088bc8b03088c2c3856a8483088c60a41c1906224bc43782410d66001c16a86630b0207044944581920a1ef41b1858083830d8c0db849503820acc47a84b915b2271c3c2892d12ea2eb405988508483203c418800705aa090435983630cc61ef44828581924a1e34257851506c61e5c3ca879112ea1be4393899b17f22b64319856309320bfc1ef821f04861c7c3d183a084830904418452f894604542c0424190de1acc4978663092a001c16a81c106c6090449441c1920a1ef41b1892b0446161c2fb81c115b20bfc37a897d0de61adc38387910ada195c1ee85190a5e1c741d082c915cd090616a80eb056618ec47a8a6d114a) (ReplayFast.packedGroup 6 0x8242b0406f915a01e449f892b00de231408e889312a20c4c4a380f706a21fc460881590c662f6c2678a9f15460b9c4a7435189f613441a3c0f3091905663c289750ef625f403788c5023a224c4a8831306ae051c52f8937102e130c4fc40f78cbe02d633289ca80f301bc4628671023a224c456831306ae01e41a58b230e0e24ac4be86fb06020bfc080821906820d0c4a3826502b2271421680b505ea03ec0f68776816b0bb4068848280f324ac40b89510a0e03dc284406f91ce01bc4a7868112a101be32c88e7066223f449f811d11260cbc41c895100de18ec187865f0fe212f42c686330ef6254433c895306e61e0c3aa87850dca1a9c4d186fb12fa245447087c9115a29241b68a0d182a26c432a8103043614442d7860f14e614ec21d89710d1e012c3a484ee80df04744498659061e0cbc41c88e70cbe0cc43f888fd127e12f42c686330ef6254433c895306e61e0c3aa87850dca268c37d897d122a23843e4806f04e222b4524836d1362195428885eb14e617e429d406f89d204744498659061e0cbc41c88e70cbe0cc43f888fd127e12f42c686330ef6254433c895306e61e0435d87830eaa1e1437286eb134625f41c9891511c21f2403c806f036225a42758c19149226c42968ab280df04744498659061e0cbc41c88e70cbe0cc43f888fd127e12f42c686330ef6254433c895306e6268c37d897d0f060ea448a87c9102e09c445689fb14920db45068c1513622fe432a81030436144403785eb016a0d1a138c63b12a101e616286d9149a186c30b846b08c614cc2f5897b16561ab437387030e8609c45dd835100f129ce60a821b141a040c1b681b1037625ec1a38a13858a29321b9c3731425239e4a888e714e6193c281892a94e7176c4a348fd928e254434188fd0c9e176c47348fd89fe239a0d1c107034604ca216cbbf134a120c216429d853a0f82473c6390c6e239a216c42d05ed056e0ad83428cb324ac32c89a50eee03ec60f82f690b303ec17b464b8cbe192a08ec11d125510b607d8776823b10b407d80e70eee04741918659977e251a216cb1b023b2b6c4a888c50cb224ac21680e7128e2f5c41c831f12a6199408e893f09f629b42468859099e0b0447e8a9f146a1e143728b9f10391966216811d127e1fc432c892909a2187c27d89508cb310b43f880df17ae003a216c92b118a254c332842d01a603ec07b80f30eee205c3f881af14e60c940fb822b0cb202fc4a346598fe20c7c47e80bd097e15f45228a3502021e1418289750d4e0d5432c4a73918a10b407987f1063e03dc40b80fb0eee254c3328839183e251c539870b13362aac3198c1112a12aae2be89d3153d29ce18f81af0cca2bb405988ad10b2293c60b442d983e0bd208ec951118a308c328852b000e1fc418f892b14e6039c5bd8817023a24dc3798c18823b0474555842c96f724ac53980e70a0e1426284894694e7309c4628c230ca214ac00387f1037a0c7c4958bb1128e120c17a848301f603dc3bb881714e621642ba8489090e2a52539c839069e0b044368a73129e2dec54f4c2792560c9461380fb01ce273c3bb4c2797ae251a611cadb12a5307e2418946983318ec4564adb8c6a2542007c327001e044c56d830881ef03e4495407f80fe03da5d8c93f000e2ec260bc6450c86239a5e6c3cb0a0e2f32609c0ed0309236646a88d88b8b17142af4c11897a12dc25f893f126e132447e4c0f83ee2602604c22317290aae03284c7065a04645db89dd0556054a0f8c1f103e625c20ccc4e503311ad615e82cd0d69300608a84a696e70f4c109855e84cf0d0c1a0815b02ba099a09dc13b019a2dca479c3cd078e23ca5ffc42f0026002400883bd09152ff631c863709221ee400483d68be317c4110856e97f70b34128426186da098226aca4909a925762c4895c95d7190c5754bdb89f62a5252bc7f514ae1fa43ec8bfb0fde142431b863905da242c5ed4bfb8fb21fa43f782f1177e2a0a52bc7e90fea18dc52b4bf981f206125efc4ab152a1fa25edc55f0bb624ca52bc4f514ad2f5e1928a0086df2f5c43142a586de0d0415286548b9f193c31c85ce97af00b4073878703fe230a5eac4fb0915274624d8499021e27425e9c0e705e920fe2d1883e80f7010403d4bd186ae28c25e4c185031e05a24c9c99311912ee62c3845a97670c945c14bb1897a1fc25d3ca2903fe084c1df4ba19742209c19087de97430c7c18e87d684c708242d18262972f07a41834b9587b616142b6482f86460c1a0c4c189105d2e4e22b8c090bf52e46511878e971b0d5c0a34b01821624ea555c4c507cd169e2d3820507962aaa422c90b16012096422873b10492da6144825104422da25c2cb15158a17244a4499f859616344cf48658afe16342c58839105620dc432881e84030bd410082f096bb0d5c44a4b4f83e208740f34b258c6a19044584b1784260bd252cc2690681264e501885c8057112401549078016000c3c544b1864e2962213c4b113250806100833a817f0f2c2d282090ab9026608584b10131019e213848b078e241a012c3cb0812101405f8067004a274a04cc09915012a5631b863915292c1e19b849088e31a8c39b84709603174c2ac4aff81f6039c3d04aeb8c8a242a573c10b035e2042072c0e5091903de07b818484c3268c4be826114192b765fe885c95b3))) (q (ReplayFast.packedGroup 6 0xf1e4a186370c72244c3ff864f0bb624f206bc94116221c3a057c401106a001c4608873128605d43f683210c7622a431b87ff0c72244c31a89450c1a2f1423f80af163611a406b8491111e12ac1e3836d0c6616b4347877a815f21cc57f82ed015d11fe4a18635178a100441a8007118221cc0ba87ed064218ec454894516a6223c1918b1b15fe02be5df893c800f100441a894310e60c7405787cd11f2001c3f687c300ae249c2e780d301f22b7c09c86c70e1611fc31d88a88b9f21cc05785ce800f250c1c98635000d173e59082f488ff21cc4a1885501f22bfc409847f0b9e20ce31b87fe88ff0d2c32f8aed08fe255a403c3e318011fc61a5827e8f9b249c4a18873015e215449e8b210bba0f2c2af40af880220d418e8393128624f43f889450cca02bc3f68927106622a41a4835d163e1c2c4cd86370ffe20a447c8413100e18cc4cf87cd128120ce31d89429053164451a47f18c6a250a3e8c0ef162d1e862e8859681030c9c04044d9898e02ea200c401127a1f4430687a111821fb449388731286082426c87f10ffe104c47c87c30b1620a442a898110262b7c40b48298bba193c31a868a902f0d3c53b47f18c6e250a15fc2bf06be0e8226cc87304121e8446087d112861fc42d284d90c6e249c4a187ff15291fc63f68927100e19bc18f894310e615744e989eb0ab60f4447c84d910aa172c489858b058e2e3c07c881315be0d3c4ce47d3898a13223e8c94310e62504173893c8f4321cc1978c21124e26943d08c4310b1019e3ff80668f9b20d42c3893d07961652216c42d0d020b842e4842f0c4906b609c8135035a2a1a155c2ab007e2eda3e5cbf702b106961ad81a50739029e05380a48f9303cc07b4285875e0aa40c880c101490476127828504a1000e001811c8f8f000c47947c180062a92072c00301c91ede0018acc8f67000c3d941c38006070a2fcc0030bf1008e00180228c8f000c32347b180062cb216dc00305b51416001850489ef000c27b445d800611721dec003077910a600184288f5f000c4ed442b800610aa20fc003083d0df6001837c88b3000c22c437980060de2052c003014908e6154823884cf0d3413347ad87ba15b23d4c6e50d4e2cdc02b88d902691e9611681da8f3f141c59d864e8f331314250477580060e4c3b2878b0ca2001c20f842908561e643ce476582521e3c18f86050eca1dd43cf4025898a00923bac0030f1e1e743bf86650f0a25d420f842908561dd43d987a501451dd60018975083e10a42158b190eea1e965768bc68ecb18d43b2479f8cca1d3a3ccc52b09a21ffc5ff474f8e9e18ca3bbc2c50c2d048609084a68e9f000c2be83bd08521e3c3b3877f0aba156458a858d08b5196e1b683bf12fa268c60a8a0d14622a0410c8101053a1de425485e70a1a196a302c003077a12ac4148bd50f39158e30283830cb9003e2b1800e80df294c0374749974e01ba356c74f00dd1a3e42d806e8cb3292c037460f94ea01ba305c8d100dd181e503806e8293052403742b3856601ba301cbcb00dd1806451806e8bff22ec03745f992de01ba2d5c8b500dd107620e806e886b10d40374425884a01ba2d4ca1500dd0b4e169806e8b3f2eb4037459d957601ba2cdcba900dd16665d5806e8b2f29a40374595966a01ba282c50500dd15ee5ab806e8af32bcc0374577969a01ba2b9cad100dd15c656b806e8ac3158c54f45338ac61ec2296ca1d00dd1426514806e89f728cc03744c993be01ba11bc23700dd120e2b8806e845b08b40374235846a01ba1f1c3e300dd1106301806e8877181c037442f8bfe01ba118c23100dd10b62ce806e87d3166403743e78b3e01ba1d4c5630b510e3e2cb806e86a3166c037423b8ac608ea14ec57b00dd076e2bb806e82b315e4037414f8ae601ba04ec60100dd026e2b183e88127158c305403f8ac60f9a006c59500dd002e2b185aa80071f4431b800d0016000c01f879d09ea0d4201fc03f0cbe18d43e986610f9a18e432785d7085d01ee02b8ab6808b015c18c881d14560a741274043841e1732020c319020e06a4522403f813a026c049803f00821e943e889bb02b2010c022863309560ea4079838f00f6053c28384fb0662076a022c093013a026c4dd87d10f8e1e94022803f001615f421683cb080e1024267843b0f9a11042c6845b0ab510ee2be85d1166a15845dc806e885b1f443e387a50f6e2a742c585850f9a20cc3e543a9801a241c049809d013626ec3e887c70006002c414884b097e13243db438f8956024c04e809b13761f1c3d280f301ee09543e084b30f6d010e3e387d102b2010c36541598126027404d89bb0f8e1e940ac82f90632256c18b87990f3e03cc55440438ef6268c3e8838f0f5e10b43e583a90caa179c02143a982b2027404d8093075110b64be8093013a026c3e887c70f4a0564537879f14620ea61b6863b0f590e3e1c7877a80870114021857a871f268c0ac83630caa179c0228043071e15ec3e5438f934605644be87d10f8e1e940058a31159e1e7c22d8b790f9909c6190863282b309c40ac833d0f52027404d804300820ea4328838f06190ea6006800300161d9431a87d086a3140c21742718f4a1ea41918be482b3027404d80930f5a18ec3e8406f80de21da074c4d301d104761d783b505ca0de207bc4c7091901be138806e80f3) (q (ReplayFast.packedGroup 6 0x19c26286630ef214544d4420b8c6e18e448586cb0416095c2d289bd10d2157c53785db04b32afc008801300121dd212bc6370c72242c12b420b8c6e18e4485820b04af15642ae820915c9082e31b863912161b2c105855f0bb6004400980090eea1e1c5378ae48417168c1f4820b03f2095c12c820905d60dfc14b42eb85d60dfe2818b2e85d715f431b863912161b2c31d849110c221e43bf87d90bde1984066830b10be2fcc5a48aaf14690a5e31b863912161b2c54a849109a2131c07084810ef109e631c86370ab215742ed85dd042b004c10a42738d9618e431b857d158221bc2818a950c9e12ac32f86830d0221e400585ef0826134c43887d916c22d44614416996360bb42998b7481830ebc1da837f08b901f62e18af102d201f40098a6b13c203040c0407d8e5e09e4154829700fa0baa0b4c4e702d1030657880c104e50a562d1829484e709cc05241d5841226fa014c02912390506104847281af0c8441440c389c2122a047c32114a902361c784cf078e0f2c2848a3f08121014104821301e62a32045c38f141501e61f18798805300a43f68905028222e401480790116147c49086650a42023406b886b0916163c43b83c10fca1a2c478858508a6114451a84bf07e9022e014808b121a2464046814100f2035c435854b0a8e030c23b803f0946064448289f9091a03cc0ea408d805201e426189048117212c06b857f028222e4337802900f221ac20b8415081e023c046808b120a20cc26189f9091a1edc2c7879b01e61f9446b82cb105a273c19288870bee0d8c3cb897514be18ec450414181ae1c1448c84570cc2213422a814115e91c1601486830c6e1c3a303c4ff0c9d115e01480b58d06272a014c86b016a00a445c832f1842115c38289a51209115e4358029117202d41038a8b01f62412014c671016a01e406b802906260c7c44387e505562412014c457016a21ac30387530f061d5458987ff034206dc3f2880b066603ac51c8185139e0bdc01487048ea7181c22b80d700f2105c20a840f011e023404586330b0a2414569841311e1181e22b80d7082e1054207808f011a022c2748a2d0ea624144cd850309ea18cc42a857d0b0a2b4c42d88f088af02d443584bd120a20ec3f240b5911e20b405a84570283035c3038792816b161c06b407981ae21ac20b8415081e023c046808b120a02d42be85870b0a15fc41688f112322b4c1e585d100f102d605a8813117219c448484af10d620e40a0875106260c7c58988870fca06dc4224813921202d425780d708aa114c409884d81ae15fc4268918911f197c33189ca909b105c20a840f011e0234045888e816b242405a88b9109a2412447c57d14222b4a426c6831066213432786370c72272c42a86610bae24623f6c833120902d648287ed016a21323f6c83301ae197c486857f0fda12ac2688141063e1f923f6c86b0b1e050425984b711e21fb43f24141907205022c7c31d06260c7c2c7484d81ae115434588f10e7e115a41cc45508a62fc23f6c0f304aa2442303c6b70fd9172e33782cb0dc1035e06b884a8b1f221c41680330fc9035e31c84170116023c2078415011a2b4c43580d7105a0fa4104855d00de111c2e5885481af20e420b808b011e103c20a808d15a623c4435845308a2181c45c80d7109a246418783310b1e1f9433088928c0f20e420b808b011e103c20a808d15a623c42c886071232165431b888e8c0f1994303484d907223c443580d71232163c330884c9127015c25f8a3506520fe2426cb4b109a0b1446b460791ae0b2c163882d0c0e2132447c90b120921665c78859091921de07980f7171e21662938832908b313c405470f8c72215427f870e907318dc31c885510b224420cac5470aa206540e98807814a1164220862a89ab0c5426a426f857609ba03dc58900f51086210884480cf133c03341a5869606920e4c1c9182517c62c185f08ed71334403468b899e20e2344c5a30ed5140641985008a5714ac34441d78a56075a0eec52b03b9142e295850a8a9f14ac345447d8a5611f20ecc52b03b1149e2958526800f153c003454d8a9a001a2a5c54b000d151e2a380068aa3154400341d383a6001a0e2c1c5000d147628e800689e713cc00344f189e2001a0e8c1d1000d130e26180068a8b151400344cb8996001a2a1c543000d11ee23d800688ef11dc003453f8a7e001a290c521000d15062a080068a47148c003451f8a3e001a29ec53d000d11d623a800689f313e400344ff89fe001a27ec4fd000d072e0e580068d0b1a1400344d189a2001a33fc67f000d19de33b80068cfb19f400341cd839a001a341c683000d133e267800690e710bc510485b8b96282a22bc45508ae18d4329892090b3176c2bc4855802600440048704909718d449048398c6e18e4033415987c605621fac32907e920d62b78b6f0605204e55c87ec8fff12f40de8671162517de33283630bed1fae25987ea8fdb114c22b85688d1f0db434744d9864e13623e6c0fb12c91f0e19887a28e930f644b5464987c62e6a30ec32505e5173e19182f28ac7158c32e81c30c3a0eca2d6c2a90fcd11fe3e0848e88d30c541204401890e0bca1e3c74901ce28fa06bc00d1421001e0038926815f0cc44fd40079286001c4608401106a18e431b89130ffe035c2c680af078e192449e890b0abd) (ReplayFast.packedGroup 6 0xa720afc7170ed905760ae815f080914461a48b58855b147c25040b785320a4c05b81930559139e007892889c32a3c1da44d5838a074c05242b78446015c03d895d11aa07cc15b82c3041512b6198848193861f445df879c88e3025c23e445d88f618a222bc223062a01ec4d982fe855b0ab405244558b820dba229c4f309fe0962228c929086b003c49742158796077c284808d086a2a5c50d8214888b03cc1988150883b139429344178d0a074c0e2880684af301c48f41df89e2257a043c1d305ca0ec2022c0870f76060a00ec4bb04120bb453681ef061e162c33686330f061d5400e84170b9606f4427883109d212443a5883c803b162c25d830f0cda18cc3c186d70f0a1b9435384670412084c0ff82ed14da07bc19181df04ae1d6c424881f018e015c37088e31686093c1fd82cd008a0f24085801d0269095e33681ef04ae0824007883c882f211c12b882683bf210c12b8822835b15fc53f413181e627b2066c1af016501f63398a98806b1a4c12f400f80fa00d4066800f03fe21ba066c07d006a084c437400f8262003c01a88bc801f18dc31c86cb0262096420f807d03de00d431d866503be08f418e80cd0b0e06b410788a510a20b041a48b1f15aa1c1c385892d12fa1b7c54b80af04a623d44458057001e1fa20efc86f041220c2066c6370c721b2c0988259035a01f410780cd0af207bc01a86cb0c761074006841703bd107618e8665114a23d4428892d06ba172c1a48b1f133e1fa438384ab0966037c4928c4704c2222a20bc07d041e1b2c18e80cd0af2199401a863b0cfe229447a8851134e25dc58f41ad806a21ba014c0290359105601487a8845300a4114440f80521ad2205c02909a9099e014826683e300a40f8440980522da2202c02912e10fd6014847084df00a4137428b80520a2a01cc02900710f260148694878f00a435c43b780522d7a1bfc029135d0df6014869686df00a43a142eb80521a6a174c0290d610246014809084f300a4351427380521d3212fc0290d3d09060148ac6841700a45434177805205da098c035026221ba0ecc60b046229845fb41878d06181a0b4cae10f0904fe0e9837c826304c403e81ff0426082401a86cb0c762294418879d177a1fa4190813f11ea0e3c2d0892d0cc22d4c44583230a662c6a09fc07d041200d4418821303fe1e745de87e90642083c428863b114a18dc31c87b5019a07bc3658067125a1a040068bf502d2222c05789b300f5019e1628066826301f410781ff041203340f780350c7218dc2ac8a110f8200445de84450792193c32f8831125a21443f4825711e9033601a86390c6e176c3da407d806a01f443740af862e0902051c09f05d101f617a80a30bb6157c22282ef0c9e197c187807d0ab615f41e480350d9618ec45288310e6a23d45bc8a6f00de1fa449688bd095a28d203ec0a30bb6156c2af8445079200d44f2807d01c6037c06682ef01a615f431d864f0cbe02bc32581a103b215042a284a50fc218cc3c286a711ea023c3f4407d8146176c2af84450d9600d41e4855b0afa00bc4f283bd05de18ec32780af0cbe08f45358639114a22f41ae81310c661e144ba873310a20a6415a862100fa0e6c1a5880e826318ec01a80af117a23d4452865f0d9612ac59f84b917be12cc507832701d62494165888b101e1fc4130870681471cc401ac6cb0c7218dc31d890b0416061c2be80350abe176c5628b270c9a0044009800915f62a54248877509562afc57282ef02ea2a0c594830f0f121984319865b0ef500d610586370c72242c1bf80a30a06124414b8821030e154c05185030c9e197c31b863912160dfc248829701a600d436582790d061a0443c813f083e097c07087fd0fb204c45c480d6827f18dc31c890b06fe028c2818491052e082c13c81870aa6193c340887904e618ec43086830cbe2a540f7803507d61b2c2ba81e910820b1437087d914f2131c09f8bf710e2180c14e851510be179c1b68b98852f07fc073841e84f3028c2818a950956061c2be85530c9e197c31b8639121612441b7831d0c661e144ba81870aa6028c281864f0cbe18dc31c890b09220dfc365863b10c22c7c4208575083e097c07087fd15da1f62051c6370c72242c1bf81870aa607bc01a820b0d9618ec00880130dd22bec3ba87871582083c0ba8985126609e432780a31066198c19080d70ef61e1432d86a7081627cc4fb42798c7218dc32f86811666095e16286e0830f00d410586370c72242c36585590aba09e42ed8ac50bba19340f78afb030e0b1424880f31266019e33086e0806b082c31b8639121618d412b85590aba09e42ed85d1158a0dfc0ff801115f60efc3ab841d00ce160c01a42578c6e18e448582570abe0dfc14b82eb0eae0044281849101ce21a2175c257052e18dc31c890b0abe07fc43442978c6e18e4485855f06fe082c31a838f0b42019c17581ff0026140c14b437f8c7218dc01680090a061242175c6390c6e019c2d0838f1216157c2be820b0c6a00d4281841f0922039c14bc64f04e6153a01ac6cb041618e431b863b00221ba457d8b33006a0edc3ba85ef0cce1e1c5608175041e24cc302898506420b143a7877b0f02268c35d8af5160a0dc430b86190a221aca12bc20b0d9618e431b85bd0bb62b142ee864d0022004c0048afb130a2a543ab82c5071e))))) (q (q (q (ReplayFast.packedGroup 6 0x218c28380f9092203e41e189810062141c31d8b3d001e18e4022844912f22f221e1c9810412230a1b7c00f11850d8619782f086bf0f241814351863206c4350432d92fa0c0a189c5ab0c920f8c0a28aa115110bee025824083872e3c0a24063866203cc03181c285c70f3407d848e85a7130c24641df899e077a153c35f054d0b3e1b0830080b301644c742ad8d16003c58342ab898e12920d4c1a90a250a8e07c8c0f065e2a2c51c87c0809b0134029820a80d312443dc806905e90a760cf84c316da111c327428581a6124200dc0170036093a133c59106422c720e2c685075e07141d6422f850a0eb20e2c1c508b107063b4847e828b13140a2419f8986122a0cbc19710b9066e0f788ea832f003c42b4193846a0d440ac416787ce070204dc477099e023404d8232828b0f8c26484a1033a149a08cc4f50915045e03b807504cd03be33e80ee81ff1034262809a81df13541d940dd97ee0a72068c4d1036a20cc3e0849281770c9c26580ba80bf0c74337899e80bb045c1938309064e0174079855280bb064c0688117064e0bcc0cd814d02a20174269805f12510346193811701be0c240cb80d080c30ab408c8061099a131c06e803f04622dac43740dd855a018426380ff065a03bc530822f01ba037c43740ef855a046403084c7065a27743ce82ad00c2131c151886e80c30ab452d80ef055a0cb451b82310556018408c80bb028a27741df82e310dd03be19682ad017603bc1678a3680c303fc1568119065a05540328061146e08bc11880a5033e00fc55640ff81fe0ab206ec32d0176132c08c80dd01a22fbc0cb84e5083a1aa40b342cf84620aac43740c588f60312156c871126a2f5c0798924854703bc5d9426d843209b214dc1d109a2055a143c42b0852107c2858bfe84cf2964133426d87b612cc5be8b94848f1344497423f8cc225620edc6611299073e26182ac838308b40ac416f899e11dc2a840ab903602ac3ea810b063220643bd897d141a073a055c0210ffa206c0b7880301561fe419989cf0382082444b81b512510706239891b0ee902ae0b78803062620643c289750cca1ff440d802101560bd40e087fb163e073e31d8800838327b4107820d12521dd40dac4d11066187a0b7c7fd06620bc4055c0f3101d01ce419848c804301cc010836d06c61454257866301560dd44a588c9125e29bc41e831701d21fd4085849b0e7a1dec31980d70afa16344808a0b12aa191436a40e982ea24ba06cc331110502ae039887a8143092c16781f311aa1a4204cc87502ea24a2039c02106da00ee31d8374804314542578663092a00841878313062e0c6401d809b0c621e343ca87930e7e1c9c35b80990936040417d856b0bde028405880ab00e502c60078836815702ac3ef87ef0fc61fcc2d28a10815702ac47d8065136d02ae079820901d22a2c45b40a1929624bc41e87f501d2240204cc86f0fb2208443480e910e900ee0108313062e0c6401d40738e6a1fa201dc30f0a2a12bc33186310f1a1e543c986d70e4e1d5435d849b093204041ec803b107a1fd4497894b10f601cc1f48141045a2e4201dc03b10ea21bc3ec882110c60fa40748a2310d202643bf80e110d221d41f481cf014221e4598842d08421a04170847d0c59028628a8b9d0382119c0d084e9029a1244023880c813321d41f4852d0f4a16f459885e70c2900ee01d88c3104e1f7c31188bc807700ec3eb8831106e270c079807188b60bda01dca6f139e1fbc49489c301e61d9c1038a8a804314542578663013200ec3a8877b0c661e343cb87950df21c9c17f8499043200841ec856700e602c405084e900e2206405580a880e306d45f6853907be11ac3888070815702ac03940b18cc6026401d877b095e1e343cb86f905fe086431980210a2a1e54393849907b2159c03980b101b213a42758819015202ae00788370fde24a419980eb134a303c05582f681b302c4208866300761dec257878d0f2e1be417f82190c66008428a87950e4e12641ec856700e615f40ed87510ca214d41f689d107be0a6c38e873908de183431b86088163198c257803b0ef61e343cb86f905fe0864319857d0a2a1e5439384990ace0f640ed85e70042125428787930ea202c429a83ed13a20f7c151871b0e221d842c9861308c61abc1b740b18cc6026401d877b095e1e343cb86f905fe086431980210a2a1e54393849907b2159c03984e90152003c41b87ef12520ccc07989a505ee273c055c2070f6502a6007887480e720f4169894a80e31d842c9403b8cc62e02010c21b043e088c10c803b0cc60c5c04c8515095e12542be858d0b22090c11f82470f1a1e5c3ca879313461c0437587270eaa143c24d810d13a212641ec83df03b61c6c2f387130d7e1a4403983c3014201c427580d9004202a4055853880e31c64373872900e20dba050c9b5016214d2038c4ef00e21a640b9816f06860a1c13680a10d5d01ce232820300e614d40da843901b21a6208ec251023a0b3a2bac0e701f6107a28dc2c916c50df61be851a8ab3042c083825f0e3a1eb20e1c1c302ad09a60288bfa838f0dec459411b92e6256206ec11301ba071c08d80a482830ccc0a04049859a0124129415d86820d0c134815c8aa7120449444ad895a22f22a0c31106ae2f444bf873282f705ec4ae4533869e2972290c21907b2) (q (ReplayFast.packedGroup 6 0x55c0238a6506050b6e03d80af048e026c02c866f119221ec19881d102a203cc49740ef813e0e1405180ee815b01ec057809b00b219bc46481d10cc2256432f887b06620b6a02cc09b015e01ec1118587062e107402c825105960b1424c819708da0eac43188bd116e230c098889d09a228fa02cc41d013602bc03d81290446161c18b83b105361dec3c087590d7615bc056861907de0164355898885371074057807b0252088c2c383170c6625b43ac8771015a185c30c843707e60a6a1d8c09b05960eac1b7c36f11910eae03d80af03a20ad4289835507620eac341833110f5126649d800f126911b62c38317096625b44ca8632853711b43558058815b0b34056409b8932255443d80af0136232403d83310446161c18b845101e60bcc14d81ef008e1074127409b925e24ec0578587062e13d44a5809b12020f6c5b844f586c60d5c277cb2512b11266057807b093221e449684d109cb20cc1a34499893213361118587062e25b43af86f9001e30541434499815e19fc4e540af847e18bc057428782de22aa057c4cd015d036e2e28196815f144c1aa84f309ca08fc25784b9095601ec1118587062e1b743b8896d06061d740808727015e030c14380db124a23dc61f8870850f026446140db847a036c437887910d20a1c20983cb147e13d4281855f01c22b040f787b10932093206dc4ad143203cc51f88b706620112061c94b10f6240461f892e815f088c18b83030202183428c8375015e036c58480c309dd146631d887b01d22322289c4f3062e28c2272c31709e6139451840db9276252c43d892f01e6036a287c94910f223fc61f892c89e7161c37a86b712d913961ab8363094f0dec1ba43b992762404209892e853b24a449a894b14c62052143c5bd0bba126430b423f89ca08fa06cc86701b207bc587423f883a01ec1118587062e18cc4b6865f0ce219b4331875f0eba1be43938a3106060d5408080c3025f13bc4a540c384460c5c007858712aa2324497887b12b20cc407980db1276158c28687eb1202134c1e585b101861b5206dc4c7094e28fc01f407b8446161c18b82f914ae0a7406d812f097a107427284510c6625b4338866d0ebe1d7437c86d70f4e28c4181807b001e24ec4aa887b1202104c26285a1147e138c07380f90daa1b0c1434107801e23a203dc1070446015c4ae807b053e07bc11f82b707760ee41fb423f80ae0cac11f8beb0782157a06dc2230b0e0c5c06d856a847f02445a3412f853a003c52b823f097e13cc14e82230b0e0c5c49d8901125e0f2c0ef841309f2234c097875f12d904be37c86e5060604bc128824f058a07bc2e68196847f13cc1118587062e143c49d84e50c66114411f896d0986147c3af84a50df22a9a287ca57083a0a7422888330a1e11ac2c38317007e23dc0e789030cc22662287c60d04460c5c11e83eb12ba01ec00582c503de27a40cb44f3853a003c14e845109e60fac01f858704460c5c49d84c312da1d7c37c83030202129a20ec587083a1b7227fc4bf08a213ce0078901127625542d083cb03be104c50d84f911a50a7652b84f3099a1dec14e84bf09f7252c49483fd8d1623ea14ec2230b0e0c5c319865f129625b4494875f01b620cc37c89350c7628c4261837506da0a741fe894c89e7161c18b84bd09ca18cc4a5866309df18d44a644e58446161c4cb40db8ebe1be457b401b803630b434680da899b1d642c044c98cda1dda24cc2c5032d083e1078196890b269c3be89d488ff084c1c78a4088f717242eb825888d7133c4af442d93ce065a20bc6cf032d010e0218196878f17540cb40cf819e1242122c0a910f5090e31a887a842b17bc33387591346194c2c185ef08ce11ac28a8519078d05be31d894a8157088c2be842d042a2ad4487847b129a008423b80ab11861a1420b816f129613fc43984f313dd05be010868502de24a2055c42d042a11ec4a6892901560084419894a815710b410a847b129a00844878929099e0be46018243048a123443a80d30cca03cc07c87ef015612dc573447b842a2ad42be822304321ab216ec2dd076108562c884390b1a0854232c00f12a9085611182190afa1ab4216823d08ca2564010821508a11196111859507961142216c58d0b22088c10c84650afa10b2232c46508e713ec21c446591ee118e49d84498bfe114221cc00f120110b6487815912690856267821483fb07f40cb442b8026002400883be840b08140cb428781f61214143442586da0d0220fc4bd096e12fc438886f10d221ec419841310e90ff6419848b0a3e19dc25083fd0a8d07660ec8231084910763ac896c82f70aec110817b1615104616e8196881b0cc40e88683075d0fb646189491252252c40a86810f3d0f7e349810f04bd0f3631b863904b2272a1e4c4c309410f0e29d84dd0a7106fe0d581bf05d10726261826082bb0d340ae415396fa15a2022c15116ca054a018c451006207244c8804501f221a20e4c4510d16072405442a38c6e18e43e3849083f307e456441c988a2141c07c800f15120dbc31a81c9129a008449a41c998762242018c4e700620a8c00783eb01da141c58381c8854700c40cb800f0c6a0f0c151894d10ea03e43f782f5106e07bc03342a38a0e0a8c43a43c387d60f0c4a442a3854630121e1c5070d022b0c07c80458a0e003c5fe864e8063) (ReplayFast.packedGroup 6 0x1f340cb4295852a065a060c0c1032d0a662cf819685270a044bc428d907e065a13ec28113250806100819684f71a240cb42798b4e065a13bc73b032d09d6536819684df2ac40cb4247949e065a121cba3032d085e5bb8196841b2d6c0cb42039696065a0fdc45f032d07ae4f6819683cf0b440cb4089850202220f2c27b032d074614085e4839f0a042f141c784ee065a0ddc281042d0696140827c831707ac0cb40838106065a0bbc5df032d05c62f0819682cf0a4c0cb41558532065a0a6c5d9032d04c60fd8196825b08340cb412785b2065a08ec37707ca08bc4f840ef80a22ce206fc133144a1b1206cc955001e2522068c275032d01963b583e300ca0f9c0b38a170f5d02b61de848e815317bc02c40998e0e214a00dc0590446161c18b801b0c6612ac04c80ad0152232443d894b0f9e24bc5e883570de21bd44be86fd0d4a1adc383856d07b202bc61f890109660fc449d8a67049e062c0e784fd12b220642fa834b034a0d040f2826e815f12ac25c80c2815311440568099015e06d405480f3016a065c2a083cf118502d607989ed01a20bd2057c0ad01320c5c2c3801b0c6612e4057886310ea21a45e88357179a25f45b38818815f161c18b801b0c6612e40568099095603cc1c380ad01e6161c18b801b0c6612bc5e8897d0e0e30cc40c852f053902b652b8587062e006c3198099097a035c25b84fb09fe003c464892f07720d5c16584fd16fe06bc40c4099862e161c00d8633013202b43f7894b125212f406b83fc815b295c18b85870c66016425e80d7096e13fc2f7800f125e24041dc895903be13e431e88d28143107c3ec409989560264050807b01dd028643a894b09ca24a204cc4ab0972030c007809880ff0b8c3b3407b866212045de806b977e30d41e983bc803701fc31a806b003601ec2c382230ef60c5c4be8a3106aa1e14372881b01b221ea00dc07f00d61dec3c286e50dd61b4c31a801a80f701ac111877b0eb20c5c4be830302022f4443188bd01e601ec26982ae80f722f401f88b718122ed445f401b862e161c4be8bd100b221ec464892f066203cc04d819717c60d3409482230eb205544be8303020228c41b582f90f4e30541b486fb049a093c0f3807b0586011c00d85b30b5e05341a2828d034205c40bb409b86621e8c0988bbd0f1d01fe035877b062e088c4be8c15126228c4093817510f901ae11183170ef625f460a811b00d618d43fa406b815a161c111877b0eb2055404d831712fa28c41b5835505f21e9c1818c1506d22f443c187550f0a1b9437d833d00b2179c61284bd016a1974286806b037604b404882e904a2093c37680a10c1a18d403f406b84460dac3728539040601ac057809104f20ba45c986ed0e6e1b3420c85b308de058402b811d068902d611183170ef625f4181810b0b0e1d640808bd1016a143406f84a907b215b206fc8bf0cf224ea05ac09b097a0c5c111877b12fa309405685870eb228c41b5835505f21e9c1818c1506d22f443c187550f0a1b9419e80b5119219ec03f80de82ab0eec2b640df8b0e1e143c18755062e1dec4be809b097a088c18182f90f4e0da43728759015e2552035c05100d60bf203fc8c9097a01641118587062e0be40d081bb025a02441748251049e1bb40f7807f11ca028203fc2b5047a0b1430881970a6a13a41d3881b067201fc07c8c1b16aa1eca05ac223047a0be433c8b09067602bc096824f03de0bbc43140af844609a45ce8558815b0c5c3bd897d14622f4405683170b0e026c3bd897d14620dac1aa82f90f4e088c18183690f061d543c286e50eb201642f3823d016a037c3fa88e9021612f40d8893b0c7e02bc4aa867b0cba1434292863d0a6e14e422c88d309d2118431584510c52291c2e983a881bf18d405ac3170b0e026c3bd897d14620dac17c87a704460c0c60a836917a21e0c3aa87850dca1d6402c87f711da256425e80af1612272a057c1b1044617a413489690ab20dfc23383c281370c5c3bd897d14620d541118c1517a201642f3809b015a02bc05a8958815f0c5c1818c15015e197428f863501bd02b6056812681bf2c043fa409b862e1dec4be8a3106aa088c60a809b024e2564206887c80f70b1403d409b862e1dec4be8bd104460c0c080809a815f26e433e88c88137026c056c6351191026e0e8845109a21114121407b85862e4a02cc0ad015e037c29e805902aa144c04d807b031624c449483630959062e07982d281bf02b432f841d0a2613cc03d80af00b2132c24a81290446161c18b82f90b021d643bd863306061e9c080818b094600fc1f580c3098219fc3a3850f081e037a0aac07b015e016426582230b0e0c5c28f8154815b02bc02c80ad0a3e01ec26582230b0e0c5c0aac4a5094204041ec8834815b02b40aa81c70a260d8c3b141c7838e05560568513024f0d5c4ff40ad89e601ec04d8331015e074402c84cb0446161c18b8513083a0d541d982b504a2011c55381548137026c056886281df003c43d40ad815a01ec05781d100b2132c077887d0a3e152c003863d0c7e10fc56040ef899a21ea06fc29b04a102b6057868310f5026e18b84f30a262f441b188610c8221f202cc0590cbe026c33089cb0762026c02c86610cde1834057807b0446161c18b823d05f223244ac81d1015a21ec19880ef048e0b6c080812701be))) (q (ReplayFast.packedGroup 6 0x199452f84db07de0d240f54439918e10d60c888c881ef130c08b84a481db03b407b443187b612d41fb442981da0f0c249441981a612d4548419d8fa601e4324819d171e10620ebc19d083105ae0b581d6874f05ac28540fd82d603f2044c16b011102160b58084830306041d3418383060e9a0bfc17f074d108e28383a681c7038c1d340eb81d60e9a0b1c163074d05960b283a6884319442a7441f8ca214aa1c8c6510721107632886868833194429340938ca2024a20bc6510c11105632885288237197408d440f8a46046a206c67d02350e161c2811a87070e0c08d438b8716046a1c6c38d0235101e21d811a87030e0408d409d813a046a1c4c3890235100633d811a87c719d408d431b8cf2046a188c63f02350ade31e811a807312ec01c4249862a1052064c249019105ee2c482b6808b0c6c0bd4005800a011213fc31104fd07662c684c880c301840ec43a98cca2f721adc4bd0a210d660d78816808312f40204357863a267a1a3c6651315056e1a5815a865b162c1d4408f897e023a189c32110390c063328aec85ff199458f42dd8cc22c1208ec32302390a36093828c852312fc14842d5863a0b520a1c5750f71037604680dc81c3042c196407d80fa050a030c0610c1612545fb404581c20112147c61908ce240213fc0550a35056e1ad815a84b30aec1ac8398849710cc1fa423389e2234a117c323105e08bc18441db88461082064c1ef04962e9417a403980ae2f0c09b80c90071065e347870682e310c431b863904b105760ef84cf079611dc2d082331436108421541178a3e046a032c4d300c900c64198928804b02ac461863500620e9c012892881570c5c160894b022e02ac0c889490cde21d40b788ab04fe0d5c383805f12fa24a4419815d126a07244c6415d89562e341a387ee822f0b744a540ab92960b0401d8671062e006c13f83570e0e1c2c4be899b06020bfc4d38101015623ec4948633095e03e63e9893480631a0c0c88ab512920c5c3e288dd0c6a272c31b86390076076c4f7836d0862061c2de8171058a2bbc2f580310c6624a4255819680630db43bd87850df61bac08b815d03e60a3a012c3170236009417c803103220b04601866512920c4c383870b12fa268c4cd863310ea195c18080f9092e24d2189c031144e00c416ec3490075021e342808682c30a940b0834283fb13440e2c4f1091906160c283a683870c8c34284f7027e071207fc0ff080d018e61d83a6804b15f42c885870b1a009403184391416064c23283cb0c8a0acc1e585950a1221ec0ff82dc83272e1436a8954828b24ec010889480c710d4012c58d129200bc01288c30b1a25242c888fb0b0e08f443a894b12521a041bf81450646018c03f8b1b165218040c94145823622440a2802109a603cc0e18934832703ec0dd407f832613142bd807e828b22440108935098a0c4a031c4d300c500962c8858d004a051447d811b1296020e4a486390c6e0e4c23d81911252199418e82590f8e140c227863b11562b8c3798797074e25d458f8082828b163423284510b0e05140fe808b0796142436a81ff070e0ace271849083fb164421c414588a2161c2c888690116174443d411f8b220464444402f8322252a012c11b0b0e1644332831d004a0acc055802f023e24a447d80790a1a1cb4143411f804a00bc2c685870b2208f408f857111fd047e2c38025005e16442be823d08a2047c1f181490a11047e11e8119120211cc2ca85d10f420f440a485ad0fce120c0fe411983222402017c58d0b0e164447b846312690096012893b0b0e009449a858d0b22112447b40258b0e16342c88025001e24a447d8949032213143e98079032605142bd811f10b204640178428804b252c2c3857d047a114420083e30b520092200c59112010ace2c38591047a22144468891056622521fec58d047a119460e429187fa2402115c22b05210ff625e8b3f09560ff4419800f16d90ff659f84bd09560fc447d40f981f20b4a1f8c4f913910f362208624832318e41e6413b9066193a092c19102760b4c09243cd87e218d408d83cd04b2175c33f84530c9d0f3633f842307990fce2c3883687e318dc1f88187001e27ba1f8c60d15890fbe07c83a680c7018c282404582260112058c0b110790f9e1e581df01b50b5635e83931742245c35e839317420b544eb830f00e220da0e5c1cb074d03b607683a681cb03941d343cf82e2061a1e1c4fd074d0eee100833b085a0e1a0e6c1cd074d0ee63fa8a8112750996132842480071a1400181c4876b0f2c2698c3480c7025c03143b1947a0e1a1d5c4d300650ea623384b907f50a5e1098296874f206c0078814870f03cc07380fb0eca2a0a078c2bb1871016e0788a191382123c02d833702a90dfe00789290c6e18e400784170a0627ba0fec4710c4d036e0fe80da86ef039c13a4105820a0dae06a8132868b03440b3416182c21b3417442cf85b220f205bc3b5016e0eb20e9c4010ab9000e1bc81d30005043e08782ce85b7004c16d43398b46301a17ec20f03aa20da16ec0fb01ce191a16dc01100120b6a16cc89505b21fd216dc7650f150b6649d8a2f12010b4618a810b11bd065e223844b091502d605a81968137026c0cb428185ba065a018c28100610abe51d8196842308440cb40b7816e065a051c28101450a763e181968537) (q (ReplayFast.packedGroup 6 0xb140f784bd03620c84189824d043201e44488b1b01a600b409987670202075203cc3210cda06c425e8115058a237436c821f00f20354120419980821e0435d87830eaa1e1437286a70ef61d644a4801111860c3c1988323065e1fbc4488837097a06c41a88ab5058a012c36c807902060daa03cc4bd0cda06c429b850d11f625a420188dd0f8a1a4c348871b033206a44b3825f126a0f742f880788333143446e87c5080a16fc0ec85ed0bd2145c0cc40418f0a1b9435389490022230c27484ed09d624a40d9830f06620c8c19787ef112220dc55a82c50db2077402080d305e9010625e81b1009619b446e87c5011e2b2c0998a09008223ec0808103126a17b411f87d283bb0044461832f106e0cc43f7894b03de0bb418982a311f506ce49487850dca1a9c3bd89a3129219b400888c311ba269417781ef02ba20dc55a82c502ea1fbc25e81b10642045412680ef043206cc17880d302660404139889103ab0c143018355175e0e020d9c1bb005a0bc20cec7d311f5066603c8934831f01441af418b84d20b3410d880483072ad441b418187de0bc20b9c381045d05c61d683af03ce13520b7c1cd01c615340cc818082bb081c0fb87668023252c008898c82af0fbc494414f8cc612bc19081b1052618ca04ec09d029d05361aa892f10f605340a8c89513fa02d20a6c32514a20e1c5eb894a829707541bd80b5064a187452883868223044434983db043a078c12741498b420f2c10641158096290c31940b596ba22c2055c0570cda0cb419480d681070f042c88057097e08f40f78555062605243a486e280d307341e183ef181a05fc169878f17ee0b3c06782f50aaa0522032c381081a0eca02fc66f05aa18ca02dc7f5127629ec15540398b1624042bf858d107a252c4978509041221ea019c9cf15b1004643a894b00221144187808305a900464a5845100220194019842307de00e4255848c807318ec228805b007223ea02dc3ef084601a4211864f091a0ab42a28184807311441f784231156016c01c8a57091a0bc4248814b0229016e33287070e16266c31989a70afa29f441b87910d1e224201cc1bd025211441f784230cca0e4c26d83a106920ad42488337030a060c0c781dd012e00e43dc814d07ae10840fd40398c6e062a019c0650022252c228866502de00cc48780ab016a18cc3c2878312ea1a9c37287550366017c03f8151036e2c8c4e3839d0742226c45782b50576053401c8a57188e21fc01088a7098e016c5f34039836e1994025805717860bd409b817303de063428a826704e600e20a8c191106612342688a57035e0c044e388ae80bf227c591834b0322017c47f40b588a212ac1488a5701e612340ae88328157243c22886650726214c38586c7133618cc47d80ab052201fc2598a5709b224d2019c4510cca02d40a8870b133600cc0c88833135a18cc14888fb14ae12cc3e489348067199405a81510e16266c38389a30df611440ab84ab052212e42578a57113e20ac47b803304c222120abc6650a620d3c1c9863306ea26ac53e865511ba0d0415285b302e2106a05ac4510cca02d40c8814d106e22ac17e8083064a049c591834b1122059c0ab8706816b11443328393135a02d421088ef16461ef4385415d897223ea05ac0d9135a11443328393016a295c14881af0c661e144ba86a7060219a444f889b104a21fc026820082a30d3c09e839b03220b1c06c407f81e6054452b406592960d7431d88aa8023252c228801100ca0c94041406592960044032815d08a222440108935098a01fc199808280ff22442288a57097a09741b186650ac901960ae845100fe22440108935098a01940ce4083939e26941c38b830ee901fe192860f06aa196408084510756295c1188be902ba020c4a485f900fe011c3358934810706f425e82770cca0b1c40880d30f2100464a5801114ae1144041878512ea05741218935098a097601d835d060210ec21187b68487020c3bd89a302ba2b8c01d408388a21a2c41b801114ae114433284bd0c6616341f983fd010624d4262807f0339057634584508023004422880f3188e2242008c4510d160d8c008845109a603cc5c78665004224d43e481d7084604f4383897d146220da008c45109a603cc5c781eb05c612343ba85030c6e00420abc6fb04c9054606983ef035e023a08ac337030901360698387027204cc0f0804c818707dc12e402783221144268894b02ba30ac01381ff0f6d01ae1c9838500660b52013c19108a203cc48084d1078619940568a0118562dcc121883d05aa07fc3c78027023e00142598633112a1e141b1897510a5009e0c8893b00d614fc061892f10f603cc0ab8151091e2a1408a8027077a07fc61540c38322030a035c19100d5030e1f580c280d7114449d84a5022a21ec035894a885712245ec43cd815a18942a186268157224405588c28467045c1e4402f82ba00ba090c4b3127502b622883cd0465004e2618120801313c426880f30012004c00880ac846706442258232884f20f402c8894879b171c0174385919623221c1c385070602921c8c2db157d021e04b80950722021a0a7c311056e10ac0a742d785ae0f32149cc2f084d03f617782f1052600b407e41d78fa6075c03c42c38c7218345c2868109ce003c440864e80ab015416188cc817302e423e443b88a2) (ReplayFast.packedGroup 6 0xadc073802911a501de008889506f604a4034883d011a240402b8291081a0c6418882f501a603ec073878f056e234c060893b02161bbc10c80da80cf00442c68319097a19b431987850f061e0437286d70d7602941c78b87019e13ba00ec011025201a441e801d112a007c046890100ee07bc0338955001a076c05e893b178222c44e68156817b004400681db0d0a084c0ff878f01ce130c16981c5015a234c16b87e70b3101de008812900d2007c0468901052220f408f801d112a0c6417a80d300ee255433080670c6607cc124878480ef00440698057001a1a142cb855d015a0f04243819508c20fec3958723049207cc03b869c806700440068c06803f004441e88950632198c010893b003e24042c880d70ef61e143c187810dca1b5c35d80a50065007e00f801080d300441f48a2304120cbc2ae8509017a0f4417981d3045a10ac3db401d8022225409483ef02c2303441e801d013a0dec4aa88b1019e023458b8068819f00442c68319097a19b4319877b0f0a1e0c3c0897d0d4e1b9436b86bb1426029423f812b0f1e302c063840a814b0b14480828f00ae238c2f3852104a100760088161107a0fbc6068895003a0f0c0e6808d02fe240417a81ef0426019c3c7895502ca058c067800d0d0a021c052855705ad007600883ef0632198c010893b02ba240406b877b05ea0bc400e803392aa00340ed868f178222c2009c01110f600cc1bb883d002602ac07d878f048e03f2055c2750021004e008887b041e14244808057053225542c68377112a0c640948661146a1dec3c2878306e61a9c37286d702f202ac098833d04ea106400940ab863202ac1a889f7078213a4142417982de21ea0b8ca05002103761f782f481b703740f68407034900a627c8490803f0e3c5c3859a80270044094813f011a0a4406981a3166e083c07d80130522068c59b88a711ee1de41f081c700ae07840f6802907ee086400f82668027004409484950986004c1f083f1077e05c4278842b01b505c60cf816d07822d0444f416f80220fbc13a409d802200340ed809c82db00442618a9a82c300441f78aa882bb00440eb83350825026e04d887a8173110c05c40c992ba0324133415986f20a020abc36d062a015c25a810b05a22a0437886f70dfa1b241a1816d026d04fe19083170fb5043608683de80932c6c1918b2901ce01243418adc8233046447f4131825a2252097c3870f0d00ce1b0832f006504b6458897d0fea0c641b681c9077100962ce802502b20ac420b412b8202042c3e9893a80eb01d40bc412588f20e0a091c31f14ad047602b898704cd045e46483bb125d030626184f90181040e1f78b9e81fb0c4407bc2b711a503ae26181c081bf03cc26882b700121232060c11701ee04942a5408f8762187203cc3c307de1232028c4b5021627f415780d301bd01065f0812280770c4415b82da8063015c25a898712b900b62d985fa801313e40044011802221d2012c5b70b39004600888c3129600b431c8025030e2022012c94b0c7220240188025106e00444618c21028624a2018c94b0022230c01686390c6e0f3c4f74025808222444a58011118600b434181910062009431d864f0c6e00ec0e7834d14e211340e6816f030900c64a5802d0061010600888c300820044461894b005a1a0c1918049032225240b98661165207bc08e823d0252019c47d868b01fa14040e68abc8093030409f8170805b0044461802d011e25243368103106e2ad4024889116360c8c59480d301d60fbc2da842d03de07a43f782df03c20b1419086330ef61e143c089a30d4e1b9435d8acb049a06a41f28b9711560e0416e8371045101260168157011e00b4081883700f21e143728949009207ac17882f5058a24a4016812b12950126047802d020620dc03c87850dca1dec4d186fb12fa0c5c55a89490cda004446188dd0f8a0bc419887ef025a1d9c06382f503de06ec143836914920124174870306a604bc1b6853102c101260288049031504b617a808f005a040c41b80790f0a1b944a4894b025a0b14494812b88460772081c01111860cbc61085b505e1023e01680110c1a0fb2016c94b0022230c016808f01f31a041bf408f805a004446180f9026204b43b3808f1122060c58d408f811e0a1a07cc02d129625240ae8865106e19b40d987ef036212f400888c311ba1f14594889100f21e1435386e51252040c14d8bd30ecd023e3e288dd129219b4016894b02ba21940d987ef125220dc03c87850d4e12f418b81b100961e0c36b86e50ef625f400d8a4906d2023c06a80f9026e062c080810b07c224d4471819c81f304ac0c7408f92520c5c0d884bd011e291450488fb020203e2081c317009607840f580d305f6291415e821f020607d412641b38022230c1988bbd053a10b43b3415d8022230c197821680f325243368011118601e40ae41a992920b1455a894b131a19b43e285ef0333085430c402d9296004446182c30059060e073892882bb2ad418b8632805b0044461802d00f312f4020c079125100b601689490cda0044461892902ea1fbc02089a505de057441b8ab504e1010600888c3061e0cbc0c18632805b24a402087810d761e0c3aa87850dca1a9c3bd89a30eb2252400888c303322694177815d106e2ad4016807982ea1fba016c01111862694177815d106e)))) (q (q (ReplayFast.packedGroup 6 0xc8c0cb804707020c1c184821900ee04041bd8955116219b41628633148a1e143c1899b01aa1b943aa826b049a259c4b481f0808f00041908587125e00740d88663029e18cc274877b0f0a1e0c353875500ca011c14281388113000441e832112760104497801d0362225421381450446042c2f380890cbe19b44aa809b06061bdc3648727026e126c023850d01fe049408d40898002088c19085870c6603843bd406380c621ea03bc001013610040df823b012e027c154816b07650196000801d0f9e145429c8461042a03fc04d895480c3010443d8061125d018e05f892e80c3007409481ab09c60e9c225817f00dd0106020887b125e013e26783c307de0592020c92f10f600741f784910356018c0a282b7124500e607182f0805702f417b400d866202f448d400180021142004c02b02a9000600788e90001000e02780d88003000443d80030db62324006809d06220024030806512aa20f416a890100722ba43fa829101ae0d643c287830f021b9436b86bb014a0102032c1a300ee068c032400d919200344aa800900c220f4036807d0db6295a03ec2cb120200e433282910dc20d64081406d834601b403bc0f3189101b60d1883d1202232433287f500b7035c3c286a700fe0bd2006c665001a05e40e280fd1202018441e82d50b222f0445882ff0e0e1c2c4d1899b15fa035c319850d0966016a030c32500c1019615b8032802703ec009404186220fbc1e18491056e04aa019c12b07220254037401381ce04ba004c08b02da05dc0df81a3028601da001c00110f60c8c0018381105e0c2411a80090102044c3c740098646065c0018381105e08d40a48901046e031c004809d12aa0b1401c83090fea009433682b706221354469812b00ca15d427c80a30b9e03ac02040038012018c19181970006255401c82c50cc2004c480802502ea1fd2012c3210522015c0b480d68027255401c8029003a022c0bb808d037e06543fa80250f1e24ec073849109d2053a001c00900c600340e280fd00fa05d4480800d0646065c06387f50522066c001806d015a08d42bb81ed0066004a03ec07d017a0302036c00d0f1e01b404481c7046e13542a482e50189071e53087ca8337015c19085910646198c0d880d70f0a1a9c372813713ee0404069830b0336173a07ec00d003a022c0df819501fa1e3c07382b2829302740458143056e0742008c149002107160ed801083830fc40084193832600420dfcb87002106ee19c801083673034008407180e200420d5cb03002106a61f38010834b08140084107820e00420d1c20f0021067e10880108087010c008419d88d600420cbc203002101860308010832b11fc008418f83f20042045c08b0021062e0ef8010828305040084187852a00420c2ca1b00210236046801081030204008418385ce00420bfc2970021005600a801082f30a640084177871e00420b6c5090021059612a8010801b0034008416387fe00420b0c26300210576146801082af09ec008413184f2004205fc0bf002104b651f80108257242c00841298826004208fc32b002103f636a801081b709bc00840cf977e0042007c00f0021031e53780108183157400840bd84260042056c1ff0021026e2d08010812b05dc008408387a2004203ec3d3002101ee2ad801080df157c0084067878e0042027c5a3002100861048010803b0f2c008401388820692004c323165200444d2845a8003004c44a887b0fea20ec014883d120200044648009003a037c464895505962ba44d3878512ea007c1cf84ee803f00440798274803b00444648ae912aa1fd441d883d062e00a448080f3083a0d8c01084d1003e02ac429834f0e0e0d5c259893b03920072010c2cb0b221f3c4d384b9090a1dec3c089c70be617ac4d186bb036e06ac03e81bf0a6211540b74009802220ec41e80291202225418b80f30012027433189a700421dec49d84c704c200762478aeb11610006008887b0052240441d883d01e6225404d8331003a2554162806700de00441628591062e1f3c25c84670cda18cc3c287810dca1aec36c8b8b0c3616f42df8b7305e607bc0ff825305421e3c02785fd018e0002033c0110662019c037c4d100f5019e0088661107620f401489010b220c5c07984b908ce0084319893b0f02131c615848f0aaa15ca00ec895013a0024010801c80530ed4008401f81e607f426883c3039610a43e485510a9610f404a84148013004407981fd09a220ec006825703fe1edc0048599085e08e41e6401d80220cc407989c300f6303417b84c704261de2009c0110252225443d80131192007400f8029067620f4160809d15d2255401c8067011a0a4448083590dc20fbc5f1402980220fa4104855d07a200ea00fc011003a232444a8319025219941b18029067620f400f808d023e0a44319878512ea214c0c0402980220fa4104806f0aba0f4401480778b720742014c011112a00a4104806f11920d8c3328319025202b403481af069e0e74383897d025a05b40a3893a80d30fbc0b84029802208241f4855d07a223241b1866506322f0413e88b1032e136a00ec0111192225418c8299041e05bc57489550a1206bc01c8291120218cc3c289750d4e0afc02682f48027004443d88950252004c034883d003a02744aa82c500ce02344808077042607fc041878f0622) (q (ReplayFast.packedGroup 6 0x28d43c28975036e0e743ee829f0dca1a9c3bd875911d21f3c25e8245107a045c02b8bcf168a045417c8189026e035412f86c102210046122800f003a008c25e81b7001a00444aa8033006f0d2c27740338002008c338857f0c661e144ba886d073a053441e401d94ae0004012824507de008c33884bd037a003c0158901003a006c4aa857f06b622c4248864302f900ae0008009004609140068585146a1e144ba86a70dca00ac50182f505e207bc010833b107a0e2408e402b848a008c1ce8c31107a1e440a8401b87de007404d818512461242009c009034600740c580430065001e0d08006801b000452b801b001a004c011831f0cca06bc1a780d90bde15fc1638a7714fe0e8c25f84b7068e1c1c384870d06ca0d9c3ac89a30da21aec44c803d0ad22bd430c861707ba10dc2df871f06fa0bac26e84df00e9004e0048001001a006c52b802308a20c7c0098245001e03642f7883d084e01b4165801d006e010c0c584cf0382234a009c001001a295c01181af0cca0c7c228801b01b215fc12280130c6602fc1484013801200ac228800f11d20c7c3c289750d4e19a413b82af112a004c0d48291009a2402015c0090002114400788e90afe199418f84bd02e218cc0098785031e25d435389010cd2013413b8894801b295c0208055001a008c228800f00b600ac41e804f00f9016e00d80d880ab00340348450801b000400d80d90afe198452b800d063e0284319877b13462be426b886080831144012c16f0489006e2288001048a183452b801b005e0a44020831f0cca00942b086330f0a25d435386e5023202c402b807f01560b0412981ef019a0372024c3ef02c5009600080090082199452b831f003600bc1488191048a1834010800302321614319878512ea012402a8325004901563328a57063e22541b1853301b901260c382448083002400d8434804b1e4411580128037091452b802300360094007802a8073161c549402b8002295c18f84bd0cc61f3c474883d0b0e2a4c160863307de1dec3c289a312ea1b9417a81b30752268452681ef017a0d9c12680ef0eca097c10e8960804b295c12280230036198c0d18011001e240402d883c80371834001801b03060024000823d063e06f425e866311d205c4069801307de06fc1a789010b0a18cc52287dd0f0a040415c89750d4e04f40268355112a0f544ec401b8012003c20f801a804700241b7401b80021834001806702ba055c0d281270262020c0dd862508fa025c049400d90c60026030800914ae003c00d895500ee1984020802512010026122800d081a05cc004401b801a09140e18008801b0004015800900360e0412284b1001a008c1918309020209b4417402b8036002412281730036010432f831b010a1fd44808077004b00042bf824500120c8c0cb8041058a009200dc0610035008e004824501020c8c0208bbd019e1d5a00dc0410f7e006c00787f5011a091400780090336022200dc24500120c8c007801a801b0914198800d177a033c3bc401b819e00e43c780f500550026007800901d20912004c049001e000402080230012006c01f808b05b1008e00780010012006c03c805514ae0104031803f107a008c045c23308a1008e000857f063224ec1ed810b0f56086404383550046179c0a940878216236c0a34023848a0cbc010840d02361434207849f00461d1412d83b30d4e260a03cc041131a240202ac0d900f202c200dc0010012022c09f80550cda006c253405581b2003c3fa8001011a021408380590bce088c02087bf001e0dec458808708a202540d8809d06d20c0c1db86dd0dc62d3c36480550096082a04ec00100ae1bd437b86a50d9205ec09b4095848a0fbc18882b702fa04ac2484087848a01040d1811f0822055405c8628810b0c6c200895480f310041708245065e0584122832f008213841b040098092000400480a9011501de044824480130024030c245001e03a2004c0090093003c44a400980020234045813f0012012452b8a2f00ca295c09f8245001e1144261807903822f0400082231162273403b40498002022c04685850082198c3df86330f0a1a9c372800100821efc1118245001e1fd404a826702061142004c001011601642f3813f047a091402081a3023e00240078955059e1044342815500c218a4043847508a201240cf80848013022c3318008811b010400789008013000402087bf0b0e18cc3c286e50d4e09141118009011a003c04ac0010fea06c4064408d8082240407c88fe811709140078089818e20f2030c001048a019c0d1841102ce02dc03080d103ca0564049845c80ef11a41b686f10dea115c37e86a5084a0a0c4ae4009848a068c020816f125a019c208800900dd019649d81911271018e000803f0fc208cc14887e88093000401f84c30786070407280db17fe14741e44047878603b201bc0010afe17bc33181b1097a18cc3bd87850f021a9c35d8037033101060078047125e0104024818b033a13e407b4049925e000443d87f50082007401784cf017e255441e85ef0afe198419084270092123c16280fb01ce1e3c056806f0b7a185c3b8877313521d644cd850d0c6612dc2b4893b07b21282030c4d5074a0d12020c041008f21ec014892e80830004020806110f61f3c47487f51276258c0d88063107a0c842c3892f0112) (ReplayFast.packedGroup 5 0x22541118103049900760018001134e1dec3ac858501da24ec1ed8017112a088c2b6401780061b6c1224013801a20f2008c00309a60592006c00302820ccc03840038006048c011400388a2295c00180110956008c00681c1007500460008023005600441a781af0006003400b80130162161c160899d003a00fc08c823300ae01941ed802100621cac3a2875f08620fe43f5849d007a2e54219818d02020864110830d07ea0e2c1c680a68043000416c819101b1007632f802f03162ba40c9813a80270004011802b0022005c0d78003048a003401080bf007e08cc04780d9023201940c883db0f9e23a444a810b0f56127411282270e8a1a9c37c8105026e04cc08780530025005e000857f06b1004e00b803480230004011802b035e000c122800d001e004c01f80630466240449d858507b6004441e8057006622c41a5886d006e0074383870b0d8e1b7c392804b01e210c41fc8433078a057c01640378002008c001802b035e0034122801300c6003c48087cf007e08cc49d8011107a0b3c01988b1069600dc436811f00ae16140d1839500621cac21883c100dd00760008023005606bc122800f002220f40018013001a00fc119803311620d2c12c806310da240402b858512761f3c1cc82c9003a04240ad81370d921bfa00ec00100ae0f6c12f80910e2a1db401686c50e42012c00e402d80021bec3ac802d068100de000886d00ae0f6c2c28a35133a01143c28783059225d436b8b0d0862092c1fc401180020914007800300262404006803f046624ec1ed80630346008c01581af011e22540288010806700341bd402b8002008c0018245001a0fbc1e18025009e012400782d300c6280c48088b10f9e23a449d858507b600443c8883d0582015c015866f00661a9c38086e50062293407882890372069c1cb828b05d61024349876f026a287c0658741067e1adc016c02d0ad100ce0008023048a003c1f78003001a013c03183c300922404169893b0b0a0f6c0088791107a015c39585bb086100c600089750d4e1b941cc8355006100ae000805700460b041ed85850f9e00ac51a80450f0a1e0c14586e50dae1c54526801d88620fe421983c48023225405a80868007295c00e8023001a004401c80d900060f8c4e540038002008c00e84bd002200dc01c82450162000c019834f036e19c447489010b0a28d43ee8785056a0ae43538041070e013444a83d5018501060b88244807306b4000403780720002019c023048a00840c7838705e9004600e8023001a003c01b8001004619c4122800f003a00444808585146a1e144ba81b7001a0e741aa814b0012000401186710b0a))) (q (q (ReplayFast.packedGroup 3 0x3cc00784d108721f3c474806b12aa00bc01f8119002608cc49d801b002e2254193800513c5005e00082c10966161c02c8223119e2e543af86f90dca0a9c13f86d900320432009c0090002000c0078955005e0464122843909a201ac00680f30cca009c193889506c627d4518806512fa02ac04c8046801b000c12280f3001a02c2007c00f0006091407980130012000400180171192161c18e801b015e2a4a00dc003003e091200bc0030012000400788c9048a03cc00b80130036240400e848502fa17bc15b401b800600a41224017800600040118025048a03cc4aa801b12021614009831d134e0b043c286e5002e) (ReplayFast.packedGroup 2 0x400187810d761e144ba801300160034165866f00360914008857f0c1a003c07981fd09a202a42f7841d112a1864193805d017611840c08415000e02ca009c0091191004641d80028017000c000800f048a03cc0fe800d047a004c0c881b510662e1400a8011001601ea009c0090002000c006823d048a)) (q (ReplayFast.packedGroup 1 0x340098007000a2254054857f048a004402f800f007e24041198120800b000c122801101e6003c268832713c604b400240078006091400780df0012) (ReplayFast.packedGroup 0 0x2288003001e134412280f300e6000c12280f3001e134409680010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h94 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1854,Z2837⟩,⟨⟨Z291,Z4035,Z291,Z291⟩,Z1076,Z2061,Z3305⟩,⟨⟨Z493,(R Z4112 u62 62),Z493,Z493⟩,(R (R Z1364 u25 25) u59 59),Z2371,Z3596⟩,⟨(R Z702 u94 94),Z1586,Z2653,Z3862⟩⟩,⟨⟨⟨Z61,(R Z3981 u26 26),Z61,Z61⟩,Z924,(R u101 Z1891 101),Z2903⟩,⟨⟨(R u71 Z331 71),Z4054,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3333⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,(R u60 Z1414 60),Z2415,Z3652⟩,⟨Z758,Z1631,Z2685,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z976,(R u101 Z1934 101),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,(R Z2245 u42 42),Z3425⟩,⟨⟨Z581,Z4149,Z581,Z581⟩,(R (R Z1469 u25 25) u61 61),Z2471,Z3721⟩,⟨Z780,Z1712,Z2769,Z3924⟩⟩,⟨⟨⟨Z184,(R Z4018 u26 26),Z184,Z184⟩,Z1021,Z2011,(R u60 Z3269 60)⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,Z1226,(R u101 Z2304 101),Z3512⟩,⟨(R Z621 u5 5),Z1559,(R Z2593 u122 122),Z3793⟩,⟨Z811,Z1791,Z2799,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,Z1868,Z2856⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1098,Z2161,(R Z3313 u124 124)⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,(R (R Z1390 u89 89) u123 123),Z2375,Z3615⟩,⟨(R u7 Z713 7),Z1592,Z2657,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R u101 Z1898 101),Z2909⟩,⟨⟨(R u7 Z336 7),Z4058,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3341⟩,⟨⟨Z546,(R (R Z4134 u42 42) u50 50),Z546,Z546⟩,Z1425,Z2434,Z3658⟩,⟨Z765,Z1651,(R Z2697 u124 124),Z3906⟩⟩,⟨⟨⟨Z153,Z4003,Z153,Z153⟩,Z981,(R u101 Z1938 101),(R u125 Z3186 125)⟩,⟨⟨(R u1 Z389 1),(R Z4077 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,Z2254,Z3437⟩,⟨⟨Z588,(R Z4154 u50 50),Z588,Z588⟩,Z1502,Z2483,Z3742⟩,⟨Z796,Z1750,Z2781,Z3929⟩⟩,⟨⟨⟨Z189,(R Z4022 u26 26),Z189,Z189⟩,Z1028,Z2029,Z3273⟩,⟨⟨Z477,(R Z4099 u62 62),Z477,Z477⟩,Z1231,Z2329,Z3524⟩,⟨(R Z651 u69 69),Z1564,(R (R Z2615 u49 49) u59 59),Z3820⟩,⟨(R u65 Z840 65),Z1817,Z2807,(R Z3951 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u37 Z1875 37),Z2869⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4044 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨⟨Z519,(R Z4120 u50 50),Z519,Z519⟩,Z1399,Z2385,Z3620⟩,⟨(R u71 Z736 71),Z1605,(R u60 Z2667 60),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,Z1905,(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨(R u7 Z343 7),(R Z4063 u62 62),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),Z2230,Z3384⟩,⟨⟨Z563,(R Z4139 u42 42),Z563,Z563⟩,Z1432,Z2444,Z3665⟩,⟨Z771,(R Z1656 u94 94),(R u37 Z2710 37),Z3912⟩⟩,⟨⟨⟨Z158,(R Z4008 u42 42),Z158,Z158⟩,Z995,(R u37 (R u7 Z1962 7) 37),Z3211⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4084,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1210,Z2262,Z3452⟩,⟨⟨Z595,(R Z4160 u62 62),Z595,Z595⟩,(R (R Z1523 u26 26) u62 62),Z2487,Z3758⟩,⟨Z803,Z1755,Z2790,(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z258,(R Z4026 u26 26),Z258,Z258⟩,(R Z1049 u5 5),Z2035,(R u60 Z3283 60)⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2356,Z3574⟩,⟨Z661,Z1569,Z2639,Z3826⟩,⟨Z865,Z1827,Z2813,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u37 Z1885 37),Z2884⟩,⟨⟨(R u71 Z322 71),Z4050,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1128 u94 94),(R (R Z2191 u41 41) u59 59),Z3325⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,(R u60 Z1404 60),Z2392,Z3642⟩,⟨(R u71 Z746 71),Z1627,Z2677,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R u37 Z1910 37),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,(R u60 Z2240 60),Z3390⟩,⟨⟨Z572,Z4143,Z572,Z572⟩,(R Z1444 u124 124),Z2460,Z3691⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R u125 (R u101 Z2734 101) 125),Z3919⟩⟩,⟨⟨⟨Z163,Z4012,Z163,Z163⟩,Z1011,(R u101 (R u71 Z1988 71) 101),(R Z3236 u59 59)⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z4088,(R (R Z463 u26 26) u42 42),(R (R Z463 u26 26) u42 42)⟩,Z1221,(R Z2274 u124 124),Z3488⟩,⟨⟨Z599,(R Z4167 u62 62),Z599,Z599⟩,Z1555,(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨Z807,Z1765,Z2794,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4030 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,Z2056,Z3294⟩,⟨⟨Z485,Z4107,Z485,Z485⟩,Z1341,Z2366,Z3579⟩,⟨Z676,Z1581,(R (R Z2644 u113 113) u123 123),Z3854⟩,⟨Z894,Z1843,Z2829,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1864,Z2839⟩,⟨⟨Z293,Z4037,Z293,Z293⟩,Z1077,Z2154,Z3306⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,(R (R Z1365 u25 25) u59 59),Z2372,Z3599⟩,⟨(R Z703 u94 94),Z1588,Z2654,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u101 Z1892 101),Z2906⟩,⟨⟨(R u71 Z332 71),Z4055,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1141 7),(R Z2218 u105 105),Z3334⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,Z1421,Z2418,Z3653⟩,⟨Z759,Z1632,Z2686,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z977,(R u101 Z1935 101),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z369 71),(R Z4073 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,Z2250,Z3427⟩,⟨⟨Z582,(R Z4151 u62 62),Z582,Z582⟩,(R (R Z1470 u25 25) u61 61),Z2475,Z3722⟩,⟨Z790,(R (R Z1733 u42 42) u50 50),(R (R Z2775 u50 50) u62 62),Z3926⟩⟩,⟨⟨⟨Z185,(R Z4019 u26 26),Z185,Z185⟩,Z1022,Z2025,(R u60 Z3270 60)⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,Z1227,(R u125 (R u101 Z2310 101) 125),Z3514⟩,⟨Z626,Z1560,Z2594,Z3805⟩,⟨(R u1 Z814 1),Z1799,Z2802,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,Z1869,Z2858⟩,⟨⟨(R u7 Z306 7),(R Z4041 u42 42),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1100,(R (R Z2164 u105 105) u122 122),(R Z3315 u124 124)⟩,⟨⟨Z503,Z4117,Z503,Z503⟩,(R (R Z1391 u89 89) u123 123),Z2379,Z3616⟩,⟨(R u7 Z722 7),Z1597,(R u60 Z2664 60),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u101 Z1899 101),Z2910⟩,⟨⟨(R u7 Z338 7),(R Z4059 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1163 71),Z2223,Z3359⟩,⟨⟨Z548,(R Z4135 u42 42),Z548,Z548⟩,Z1426,Z2435,Z3660⟩,⟨Z768,(R Z1653 u94 94),(R Z2698 u124 124),Z3907⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,Z982,(R u101 Z1939 101),(R u125 Z3187 125)⟩,⟨⟨(R u1 Z392 1),Z4078,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1200,Z2256,Z3439⟩,⟨⟨Z591,(R (R Z4156 u50 50) u62 62),Z591,Z591⟩,Z1503,Z2484,Z3743⟩,⟨Z797,Z1752,Z2784,Z3930⟩⟩,⟨⟨⟨Z190,(R Z4023 u26 26),Z190,Z190⟩,Z1032,Z2031,Z3274⟩,⟨⟨Z478,(R Z4100 u62 62),Z478,Z478⟩,Z1233,Z2333,Z3534⟩,⟨Z652,Z1565,(R (R Z2616 u49 49) u59 59),Z3823⟩,⟨(R u65 Z843 65),Z1818,Z2808,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,Z910,(R u37 Z1876 37),Z2871⟩,⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),(R Z2169 u122 122),Z3321⟩,⟨⟨Z522,(R Z4121 u50 50),Z522,Z522⟩,(R u60 Z1401 60),Z2386,Z3633⟩,⟨(R u71 Z739 71),Z1606,(R Z2670 u50 50),Z3884⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,Z954,(R u37 Z1906 37),(R u60 (R Z3077 u59 59) 60)⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u60 Z2231 60),Z3385⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,Z1434,Z2450,Z3666⟩,⟨Z772,Z1657,(R u37 Z2716 37),Z3913⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z996,(R u37 (R u7 Z1971 7) 37),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z440,(R Z4085 u42 42),Z440,Z440⟩,Z1213,Z2264,Z3458⟩,⟨⟨Z596,Z4161,Z596,Z596⟩,(R (R Z1526 u26 26) u62 62),Z2580,Z3760⟩,⟨Z804,Z1758,Z2791,Z3938⟩⟩,⟨⟨⟨Z260,(R Z4027 u26 26),Z260,Z260⟩,Z1050,Z2049,Z3284⟩,⟨⟨Z482,Z4104,Z482,Z482⟩,(R (R Z1338 u89 89) u122 122),Z2358,Z3575⟩,⟨Z664,Z1571,(R (R Z2641 u113 113) u123 123),Z3828⟩,⟨Z876,Z1836,Z2815,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3978 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u37 (R Z1888 u5 5) 37),Z2885⟩,⟨⟨(R u71 Z327 71),Z4051,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R (R Z2193 u41 41) u59 59),Z3328⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1411,Z2404,Z3644⟩,⟨(R u71 Z748 71),Z1628,Z2679,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R u37 Z1913 37),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1187,Z2241,Z3397⟩,⟨⟨Z573,(R Z4145 u62 62),Z573,Z573⟩,(R Z1445 u124 124),Z2461,Z3696⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3920⟩⟩,⟨⟨⟨Z181,Z4013,Z181,Z181⟩,Z1017,(R u101 (R u71 Z1997 71) 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4090,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1222,Z2276,Z3501⟩,⟨Z602,Z1556,(R (R Z2589 u113 113) u122 122),Z3789⟩,⟨Z808,Z1773,Z2796,Z3943⟩⟩,⟨⟨⟨Z284,(R (R Z4032 u26 26) u62 62),Z284,Z284⟩,Z1058,Z2057,Z3299⟩,⟨⟨Z486,(R Z4108 u50 50),Z486,Z486⟩,Z1349,Z2367,Z3589⟩,⟨Z678,Z1582,(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨Z895,Z1844,Z2830,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1865,Z2841⟩,⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1087,Z2156,Z3310⟩,⟨⟨Z497,(R Z4114 u42 42),Z497,Z497⟩,(R Z1388 u89 89),Z2373,Z3613⟩,⟨(R Z704 u94 94),Z1589,(R u60 Z2655 60),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u101 Z1895 101),Z2907⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4056 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3335⟩,⟨⟨Z544,(R Z4132 u42 42),Z544,Z544⟩,Z1422,Z2427,Z3654⟩,⟨Z761,Z1649,Z2689,(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z979,(R u101 Z1936 101),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,Z1195,Z2251,Z3432⟩,⟨⟨Z583,Z4152,Z583,Z583⟩,(R (R Z1472 u25 25) u61 61),Z2480,Z3724⟩,⟨Z794,(R (R Z1737 u42 42) u50 50),(R (R Z2779 u50 50) u62 62),(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z187,(R Z4020 u26 26),Z187,Z187⟩,Z1023,Z2026,(R u60 Z3271 60)⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,Z1228,(R u101 Z2317 101),Z3515⟩,⟨Z631,Z1562,Z2601,Z3806⟩,⟨(R u1 Z817 1),Z1813,Z2803,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z907,Z1870,Z2859⟩,⟨⟨(R u7 Z315 7),Z4042,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1101,(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,(R (R Z1393 u89 89) u123 123),Z2382,Z3617⟩,⟨(R u7 Z723 7),Z1598,(R u60 Z2665 60),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R u101 Z1901 101),Z2911⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),Z2228,Z3373⟩,⟨⟨Z551,(R Z4136 u42 42),Z551,Z551⟩,Z1428,Z2437,Z3661⟩,⟨Z769,(R Z1654 u94 94),(R Z2699 u124 124),Z3908⟩⟩,⟨⟨⟨Z156,Z4006,Z156,Z156⟩,Z992,(R u101 Z1941 101),(R u125 Z3192 125)⟩,⟨⟨(R u65 Z415 65),Z4080,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1201,Z2258,Z3443⟩,⟨⟨Z593,(R Z4157 u50 50),Z593,Z593⟩,Z1508,Z2485,Z3754⟩,⟨Z800,Z1753,Z2786,Z3932⟩⟩,⟨⟨⟨Z191,(R Z4024 u26 26),Z191,Z191⟩,(R Z1044 u5 5),Z2033,(R u60 Z3281 60)⟩,⟨⟨Z479,Z4101,Z479,Z479⟩,Z1328,Z2344,Z3550⟩,⟨Z653,Z1566,(R (R Z2618 u49 49) u59 59),Z3824⟩,⟨(R (R Z859 u89 89) u113 113),Z1824,Z2810,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z911,(R u37 Z1879 37),Z2880⟩,⟨⟨(R u71 Z320 71),(R Z4048 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),Z2170,Z3322⟩,⟨⟨Z523,Z4122,Z523,Z523⟩,Z1402,Z2388,Z3635⟩,⟨(R u71 Z740 71),Z1615,Z2674,Z3885⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,Z958,(R u37 Z1907 37),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,Z1182,Z2232,Z3386⟩,⟨⟨Z570,(R Z4141 u50 50),Z570,Z570⟩,Z1437,Z2456,Z3670⟩,⟨Z773,(R Z1658 u94 94),(R (R Z2722 u49 49) u61 61),Z3914⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z441,(R Z4086 u42 42),Z441,Z441⟩,Z1215,Z2267,Z3469⟩,⟨⟨Z597,(R Z4163 u62 62),Z597,Z597⟩,Z1553,Z2583,Z3762⟩,⟨Z805,Z1760,Z2792,Z3939⟩⟩,⟨⟨⟨Z261,(R (R Z4028 u26 26) u50 50),Z261,Z261⟩,Z1051,Z2051,Z3292⟩,⟨⟨Z483,(R Z4105 u42 42),Z483,Z483⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2361,Z3577⟩,⟨Z671,Z1572,(R (R Z2642 u113 113) u123 123),Z3829⟩,⟨(R (R Z889 u26 26) u50 50),Z1839,Z2817,(R Z3958 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u101 Z1889 101),Z2889⟩,⟨⟨(R u71 Z328 71),Z4052,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R (R Z2194 u41 41) u59 59),Z3329⟩,⟨⟨Z535,(R Z4128 u62 62),Z535,Z535⟩,(R u60 Z1412 60),Z2409,Z3645⟩,⟨(R u71 Z749 71),Z1629,Z2680,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3997 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u101 Z1932 101),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 Z366 71),(R Z4070 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1189,(R u60 Z2242 60),Z3412⟩,⟨⟨Z575,(R Z4147 u50 50),Z575,Z575⟩,Z1447,Z2464,Z3716⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2753,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z182,(R Z4015 u62 62),Z182,Z182⟩,Z1018,(R u101 (R u71 Z1999 71) 101),(R Z3262 u123 123)⟩,⟨⟨Z467,(R Z4091 u50 50),Z467,Z467⟩,Z1223,(R u37 Z2278 37),Z3508⟩,⟨Z605,Z1557,(R (R Z2591 u113 113) u122 122),Z3791⟩,⟨Z809,Z1787,Z2797,Z3944⟩⟩,⟨⟨⟨Z287,(R Z4033 u26 26),Z287,Z287⟩,(R Z1073 u69 69),Z2059,Z3300⟩,⟨⟨Z488,Z4109,Z488,Z488⟩,Z1358,Z2368,Z3591⟩,⟨Z696,Z1584,Z2647,Z3860⟩,⟨Z897,Z1845,Z2832,(R Z3962 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1867,Z2850⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1097,Z2158,(R Z3312 u124 124)⟩,⟨⟨Z499,(R Z4115 u42 42),Z499,Z499⟩,(R (R Z1389 u89 89) u123 123),Z2374,Z3614⟩,⟨(R u7 Z710 7),Z1591,(R u60 Z2656 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u101 Z1896 101),Z2908⟩,⟨⟨Z334,Z4057,Z334,Z334⟩,(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨⟨Z545,(R Z4133 u42 42),Z545,Z545⟩,Z1423,Z2432,Z3656⟩,⟨Z764,Z1650,Z2692,Z3905⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z980,(R u101 Z1937 101),(R u125 Z3155 125)⟩,⟨⟨Z387,Z4075,Z387,Z387⟩,Z1197,Z2253,Z3434⟩,⟨⟨Z587,(R Z4153 u50 50),Z587,Z587⟩,(R (R Z1473 u25 25) u61 61),Z2482,Z3729⟩,⟨Z795,Z1749,Z2780,(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z188,(R Z4021 u26 26),Z188,Z188⟩,Z1025,Z2028,Z3272⟩,⟨⟨Z476,Z4096,Z476,Z476⟩,Z1229,(R u125 (R u101 Z2322 101) 125),Z3519⟩,⟨(R Z649 u69 69),Z1563,Z2604,Z3811⟩,⟨(R (R Z833 u25 25) u49 49),Z1814,Z2806,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3971 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,(R u37 Z1873 37),Z2862⟩,⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1102,(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨⟨Z512,Z4119,Z512,Z512⟩,Z1394,Z2383,Z3619⟩,⟨(R u71 Z733 71),Z1603,Z2666,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R u60 (R u58 Z3064 58) 60)⟩,⟨⟨(R u7 Z342 7),Z4061,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R u60 Z2229 60),Z3382⟩,⟨⟨Z555,(R (R Z4138 u42 42) u62 62),Z555,Z555⟩,Z1431,Z2442,Z3663⟩,⟨Z770,(R Z1655 u94 94),(R u37 Z2703 37),Z3910⟩⟩,⟨⟨⟨Z157,Z4007,Z157,Z157⟩,Z994,Z1957,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u65 Z418 65),Z4083,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1206,Z2260,Z3446⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,Z1514,Z2486,Z3756⟩,⟨Z801,Z1754,Z2788,(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z247,(R (R Z4025 u26 26) u42 42),Z247,Z247⟩,(R Z1046 u5 5),Z2034,(R u60 Z3282 60)⟩,⟨⟨Z480,Z4102,Z480,Z480⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2354 u42 42) u62 62),Z3572⟩,⟨Z659,Z1568,(R Z2619 u59 59),Z3825⟩,⟨Z864,Z1825,Z2811,(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,Z913,(R u37 Z1880 37),Z2881⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),Z2177,Z3324⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R u60 Z1403 60),Z2389,Z3639⟩,⟨(R u71 Z745 71),Z1616,Z2676,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3993 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u37 Z1908 37),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z362 71),Z4067,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1183,(R u60 Z2233 60),Z3388⟩,⟨⟨Z571,Z4142,Z571,Z571⟩,(R Z1442 u124 124),Z2458,Z3689⟩,⟨Z774,Z1659,(R u101 Z2729 101),Z3916⟩⟩,⟨⟨⟨Z161,(R Z4011 u50 50),Z161,Z161⟩,Z1000,(R u37 (R u7 Z1974 7) 37),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,Z1217,(R Z2270 u124 124),Z3477⟩,⟨⟨Z598,Z4164,Z598,Z598⟩,Z1554,Z2586,Z3763⟩,⟨Z806,Z1761,Z2793,Z3940⟩⟩,⟨⟨⟨Z264,(R Z4029 u26 26),Z264,Z264⟩,Z1054,Z2054,Z3293⟩,⟨⟨Z484,Z4106,Z484,Z484⟩,(R (R Z1340 u94 94) u122 122),Z2362,Z3578⟩,⟨Z675,Z1580,(R Z2643 u113 113),Z3830⟩,⟨Z892,Z1842,Z2824,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 Z1890 101),Z2892⟩,⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R Z2195 u59 59),Z3330⟩,⟨⟨Z538,(R Z4129 u62 62),Z538,Z538⟩,(R u60 Z1413 60),Z2414,Z3651⟩,⟨(R u71 Z751 71),Z1630,Z2683,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z974,(R u101 Z1933 101),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,(R u60 Z2243 60),Z3413⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,(R Z1468 u25 25),Z2465,Z3719⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2757,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z183,(R Z4017 u26 26),Z183,Z183⟩,Z1020,(R u101 (R u71 Z2000 71) 101),Z3264⟩,⟨⟨Z469,(R Z4092 u50 50),Z469,Z469⟩,Z1225,(R u37 Z2291 37),Z3510⟩,⟨Z609,Z1558,(R (R Z2592 u113 113) u122 122),Z3792⟩,⟨Z810,Z1788,Z2798,Z3945⟩⟩,⟨⟨⟨Z290,Z4034,Z290,Z290⟩,(R Z1075 u69 69),Z2060,Z3304⟩,⟨⟨Z491,Z4110,Z491,Z491⟩,(R (R Z1363 u25 25) u59 59),Z2369,Z3595⟩,⟨(R Z701 u94 94),Z1585,(R u60 Z2652 60),Z3861⟩,⟨Z899,Z1848,Z2833,Z3963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
