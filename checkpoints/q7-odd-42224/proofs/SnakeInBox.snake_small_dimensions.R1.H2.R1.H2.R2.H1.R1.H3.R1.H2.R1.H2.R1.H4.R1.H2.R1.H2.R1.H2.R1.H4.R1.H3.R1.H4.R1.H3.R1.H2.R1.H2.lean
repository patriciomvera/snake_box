import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 15435874404) (lf 94569074278532) (lf 94569074278532)) (lf 97926681079912863791333380) (lf 62129454227529)) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486540) (lf 778319) (lf 111225898279995991999184976)) (node (node (lf 84022336846697872777953286) (lf 94569274638376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 303125) (lf 66526426865689) (lf 115457138711704186634747998)) (node (node (lf 8117414157133615890572) (lf 12885590080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 53332690018385) (lf 3277079))) (node (node (node (lf 78582687194285503361908741) (lf 3342687) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707295297670) (lf 99135754527523827993837576) (lf 7449976939)) (node (node (lf 1187857) (lf 1597447) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 84628054144109948558278664) (lf 139649252048936) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8120705079) (lf 6376087579) (lf 70927023808609)) (node (node (lf 14966841503) (lf 16107044931) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 141302345441489) (lf 3457321))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 1044931881915941000) (lf 745549) (lf 16175177963)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91880723694654925561987088) (lf 51132995510293) (lf 13651140118577370775602)) (node (node (lf 50031738724379) (lf 12214362166) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 14832853149) (lf 17248952513)) (node (node (lf 106113677893785) (lf 688207) (lf 106113677893785) (lf 106113677893785)) (lf 9371806279240076607646) (lf 13134568226422340206660) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3359091) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438178) (lf 5167947789) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 10201530392) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 122060287959190) (lf 8255266875)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 33539064438813) (lf 123710025195735) (lf 3514795)) (node (node (lf 1351717) (lf 819284) (lf 1351717) (lf 1351717)) (lf 1153027620096835744) (lf 130857454854342) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 1827023) (lf 111225898279995991730552880)) (node (node (lf 100615985504407) (lf 11274838056) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730988573316399126) (lf 103972048137830297584074776) (lf 115457138711701987074490430)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 69823350956087) (lf 70925010280529) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 114912455614601) (lf 16040960235)) (node (node (lf 5436088337) (lf 1106004) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (node (lf 119307817394327) (lf 13087637548) (lf 119307817394327) (lf 119307817394327)) (lf 532521) (lf 14967070875) (lf 70927023611969)) (node (node (lf 53328528777241) (lf 17046683715) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 9445746397716005191840) (lf 3457325))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 1794253) (lf 15906480301)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 12544200348022960848916) (lf 8121147447)) (node (node (lf 87421711769747) (lf 13893025846) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 14832738461) (lf 3162371)) (node (node (lf 106113677861009) (lf 819279) (lf 106113677861009) (lf 106113677861009)) (lf 106115691421873) (lf 13134568224772871192612) (lf 3473723))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 14027432133) (lf 140203773485287)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 483379) (lf 53332287348821) (lf 17248919773)) (node (node (lf 18143888187405) (lf 117660227125306) (lf 18143888187405) (lf 18143888187405)) (lf 11658630518499585654812) (lf 123710025162911) (lf 3211529)) (node (node (lf 6778298403) (lf 17046683732) (lf 6778298403) (lf 6778298403)) (lf 680003) (lf 130857387475110) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 139654083887216) (lf 100616656707747) (lf 100616656707747)) (lf 98531217821735768159698950) (lf 66527500509225)) (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 62128917192777) (lf 141303419363561)) (node (node (lf 118209782145171) (lf 13892911144) (lf 118209782145171) (lf 118209782145171)) (lf 12752183446) (lf 123709622395033) (lf 140203773386943)) (node (node (lf 10805829783) (lf 13423370312) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 106390194929471084095537184) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 128107668906181) (lf 62129722712165)) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (lf 62125695688749) (lf 5839167571) (lf 974931)) (node (node (lf 7969714099905612644488) (lf 117659287601196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 991273) (lf 53332555816989) (lf 70926084087873)) (node (node (lf 87045020344130017658339344) (lf 13422461000) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 6913040483) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 1794243) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 10201194520) (lf 84672462880915) (lf 84672462880915)) (lf 97318390276241) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 102815008776339) (lf 12214632502) (lf 102815008776339) (lf 102815008776339)) (lf 103366643761306) (lf 69825498701915) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 16107044943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744801) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (lf 90673421238059478307651620) (lf 14832738501) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 10469670940) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 66526963769431) (lf 15906611389)) (node (node (lf 121506572230805) (lf 131953878499386) (lf 121506572230805) (lf 121506572230805)) (lf 103916399599773) (lf 140202699579551) (lf 3244301)) (node (node (lf 3020201989) (lf 131955757547606) (lf 3020201989) (lf 3020201989)) (lf 1613893) (lf 57731273498697) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 123709085556937) (lf 141303419347177)) (node (node (lf 7896026205551422750854) (lf 11275108392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 532535) (lf 123159866572952) (lf 1153061708313116862)) (node (node (lf 12819095707) (lf 819267) (lf 12819095707) (lf 12819095707)) (lf 96111964126363120197550110) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 14026940553) (lf 1106040) (lf 14026940553) (lf 14026940553)) (lf 62125695672361) (lf 5839151123) (lf 1007667)) (node (node (lf 972865490711117960) (lf 11543707692) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120508441) (lf 53332555702301) (lf 141304358904033)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 6913024035) (lf 3473717))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 1679437) (lf 69826438291503)) (node (node (lf 46731190509587) (lf 123155503644696) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833297) (lf 122610110881991) (lf 13872528070710259417176)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026797) (lf 69825364451415) (lf 3350935)) (node (node (lf 11208532131) (lf 17046683727) (lf 11208532131) (lf 11208532131)) (lf 1153027620231151792) (lf 108203214755541699262988326) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 130303739076749) (lf 14832738445) (lf 62129856913489)) (node (node (lf 85772108734596) (lf 126454307012636) (lf 85772108734596) (lf 85772108734596)) (lf 417813) (lf 66526963769429) (lf 70927023824991)) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953559213) (lf 9371950412022486253726) (lf 3260687)) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715013) (lf 62129454243881) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 94569275629700) (lf 16107044964) (lf 94569275629700) (lf 94569275629700)) (lf 112713432342661) (lf 62129454227497)) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (lf 8707709974640019669132) (lf 909391) (lf 111225898279995991999184944)) (node (node (lf 87421443301523) (lf 100066832859176) (lf 87421443301523) (lf 87421443301523)) (lf 4093943829) (lf 66526963769417) (lf 115457138711704186634747966)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (lf 35738356244527) (lf 53332689952801) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 99135754527527676485877768) (lf 7449960547)) (node (node (lf 2214731785) (lf 1105987) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 123709085524113) (lf 9445818464107210014928)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (lf 3691323417) (lf 104576584825608357357961242) (lf 70927023808577)) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 123709622460577) (lf 3195179))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 12544200349672429731908) (lf 8523817079)) (node (node (lf 10404224882845128286226) (lf 13087719478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550600218) (lf 15101305037) (lf 17248821441)) (node (node (lf 123705863938201) (lf 1695828) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 13134568226422340206628) (lf 3506487))) (node (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 7315628109) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 139648178307096) (lf 46730922074117) (lf 46730922074117)) (lf 7084346957107568115856) (lf 118761685827734) (lf 8255135803)) (node (node (lf 18143888236565) (lf 12482895930) (lf 18143888236565) (lf 18143888236565)) (lf 4362575917) (lf 140202833862875) (lf 3522821)) (node (node (lf 24741763391523) (lf 15435874388) (lf 24741763391523) (lf 24741763391523)) (lf 1597507) (lf 130857454854310) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 15436021862) (lf 56628003266595) (lf 56628003266595)) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 918828892453732493) (lf 10200743943) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228259887) (lf 1958095) (lf 111225898279994892218925104)) (node (node (lf 118208171548823) (lf 13087604776) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 123709622509769) (lf 115457101795695841518534718)) (node (node (lf 6375596059) (lf 131954281152576) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 53332287299617) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 128107668906183) (lf 16040943787)) (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 8265082710607389065360) (lf 9445818463007429755056)) (node (node (lf 119307280507017) (lf 11543371820) (lf 119307280507017) (lf 119307280507017)) (lf 532505) (lf 122060556427418) (lf 70926621089889)) (node (node (lf 53328528777233) (lf 17047249022) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117023) (lf 9445746397716005126304) (lf 3522861))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (lf 32438747488291) (lf 1925325) (lf 1957999)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 12544200349672429617172) (lf 8523800679)) (node (node (lf 102815008792731) (lf 12214501430) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 1008927827197264028) (lf 3187075)) (node (node (lf 123705863905425) (lf 1695844) (lf 123705863905425) (lf 123705863905425)) (lf 106115691421857) (lf 13134568226422339960868) (lf 3522875))) (node (node (node (lf 7379454317793767399558) (lf 3375481) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 59926672416811) (lf 14832771277) (lf 140203773485231)) (node (node (lf 5704491029) (lf 102265050841116) (lf 5704491029) (lf 5704491029)) (lf 417827) (lf 48934106603593) (lf 1941725)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187757) (lf 140202833862815) (lf 3293449)) (node (node (lf 3020234789) (lf 123159664394326) (lf 3020234789) (lf 3020234789)) (lf 811075) (lf 1908841) (lf 3457353)))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 17046683768) (lf 127004935774371) (lf 127004935774371)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 53331750363153) (lf 132507192074449)) (node (node (lf 118209782210711) (lf 11274977320) (lf 118209782210711) (lf 118209782210711)) (lf 12282282134) (lf 123159866687688) (lf 140754603065566)) (node (node (lf 12819112095) (lf 688195) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 106390194929471083827036192) (lf 3178785))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 128107668971721) (lf 62129722712109)) (node (node (lf 14026940557) (lf 16107044871) (lf 14026940557) (lf 14026940557)) (lf 62125695688745) (lf 6107603027) (lf 974899)) (node (node (lf 972865490711134356) (lf 123156845821996) (lf 972865490711134356) (lf 972865490711134356)) (lf 991257) (lf 51133398294557) (lf 17249067249)) (node (node (lf 87046201075363972919787536) (lf 117661166649416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 140200551866543) (lf 7181475939) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 1925315) (lf 62129856897071)) (node (node (lf 1220629) (lf 13892780056) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 103367511432038939215151126) (lf 7986798647)) (node (node (lf 120407194820755) (lf 126456051843126) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 69825498701911) (lf 3285391)) (node (node (lf 1335331) (lf 16107823216) (lf 1335331) (lf 1335331)) (lf 106115557105825) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307602444) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 85772108734610) (lf 117658213859356) (lf 85772108734610) (lf 85772108734610)) (lf 3959840803) (lf 53332287348761) (lf 140753327849660)) (node (node (lf 103914386137229) (lf 12483231802) (lf 103914386137229) (lf 103914386137229)) (lf 12685107373) (lf 8265145767599913156766) (lf 3162383)) (node (node (lf 6778363941) (lf 14362280022) (lf 6778363941) (lf 6778363941)) (lf 46734412161093) (lf 57731273498665) (lf 3195211)))) (node (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (lf 127005875298467) (lf 1646665) (lf 131957033582792)) (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 132505178579145) (lf 132507057856689)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 450601) (lf 1794139) (lf 140203706269886)) (node (node (lf 14966579355) (lf 1597540) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 141302345490653) (lf 3260711))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 62129722466349)) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 51132995575837) (lf 141304358904001)) (node (node (lf 123705863954585) (lf 131954818023496) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 57731139264581) (lf 3506485))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (lf 102816082649251) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 5704425491) (lf 10201366552) (lf 5704425491) (lf 5704425491)) (lf 106114751733905) (lf 122609976533143) (lf 8523833451)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026781) (lf 69825364418591) (lf 3449251)) (node (node (lf 11476967587) (lf 17047347326) (lf 11476967587) (lf 11476967587)) (lf 1153027620231151776) (lf 108203214782563847118569510) (lf 3178821))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 62129856716849)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 3422855189) (lf 53332287332377) (lf 70927023726687)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559197) (lf 1843297) (lf 3293455)) (node (node (lf 95119098552483) (lf 131956428636256) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 66527500755017) (lf 3342673))))) (node (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 983140) (lf 1368103) (lf 1368103)) (lf 112163609419970) (lf 66527500738633)) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 1712335) (lf 111225344864161882050265136)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 1387141673934684180) (lf 53332287234073) (lf 115457138711704186634616894)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 35738356244511) (lf 70925010329633) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 99135754527527676485861384) (lf 7449960491)) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 132505178546321) (lf 9445818464107210014896)) (node (node (lf 119307280507029) (lf 102266124582956) (lf 119307280507029) (lf 119307280507029)) (lf 8120623145) (lf 14967087323) (lf 70927023743073)) (node (node (lf 53328528793629) (lf 983107) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372703) (lf 9445746397716005191888) (lf 3309867))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 1695949) (lf 16175177933)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 12544200349672429731860) (lf 8121147495)) (node (node (lf 10404368998033204142098) (lf 109963377180726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178115550791936065562) (lf 123709890863261) (lf 141303419248833)) (node (node (lf 106113677893777) (lf 14362992726) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 107598382910851810972958756) (lf 3359035))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944578930204834) (lf 6241755149) (lf 132507192058031)) (node (node (lf 5704458261) (lf 92369446043676) (lf 5704458261) (lf 5704458261)) (lf 8855234388183685070992) (lf 122060220711062) (lf 2105581)) (node (node (lf 51129237069845) (lf 13893058618) (lf 51129237069845) (lf 51129237069845)) (lf 4362575901) (lf 123710025195679) (lf 3547567)) (node (node (lf 3020202019) (lf 16107044948) (lf 3020202019) (lf 3020202019)) (lf 565315) (lf 1071984270166769830) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 139653412798566) (lf 56628540137507) (lf 56628540137507)) (lf 98530627489893313900199942) (lf 66528037642281)) (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 1712209) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 123709622509721) (lf 141304358887615)) (node (node (lf 6375596055) (lf 12885884992) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 106390194929471084095537232) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 119310502125705) (lf 130857723322538)) (node (node (lf 9731940489) (lf 1106020) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 1007735)) (node (node (lf 88520954912905) (lf 13892943916) (lf 88520954912905) (lf 88520954912905)) (lf 991297) (lf 1810525) (lf 70926621089857)) (node (node (lf 53330676293661) (lf 13422420040) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 9445746397715736690848) (lf 3440943))) (node (node (node (lf 22541129293829) (lf 3244399) (lf 22541129293829) (lf 22541129293829)) (lf 58827831894059) (lf 1794255) (lf 62129856929895)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 1761367) (lf 8523800663)) (node (node (lf 102814874558611) (lf 117659958689846) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 1826911) (lf 3195139)) (node (node (lf 123708011454617) (lf 15435874383) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744829) (lf 1892455) (lf 3326269))) (node (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (lf 24741897609229) (lf 15906513101) (lf 140203773452463)) (node (node (lf 5704425477) (lf 105563585773596) (lf 5704425477) (lf 5704425477)) (lf 417811) (lf 66526426882133) (lf 1941693)) (node (node (lf 85837127663780156267462668) (lf 12483067962) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115557187741) (lf 140202699612375) (lf 3326217)) (node (node (lf 55528357437477) (lf 14362116182) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 62129454243941) (lf 3490121)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 62128917192721) (lf 132507192074417)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 123159866687640) (lf 140754603065534)) (node (node (lf 14966595743) (lf 1597524) (lf 14966595743) (lf 14966595743)) (lf 69823216672815) (lf 106390194929469984315408416) (lf 3359011))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 8560262142083443769540) (lf 59930565189677)) (node (node (lf 10805715081) (lf 16107233392) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 5704933395) (lf 1007715)) (node (node (lf 972861642219094152) (lf 126455380754476) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120705065) (lf 53332555767885) (lf 17249067233)) (node (node (lf 88521357631641) (lf 123158724870216) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 6778806307) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3375473) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 1925339) (lf 69826572574767)) (node (node (lf 1677893651) (lf 10201235480) (lf 1677893651) (lf 1677893651)) (lf 106114751766673) (lf 103367511405016791359471638) (lf 7986667575)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 53332690001951) (lf 3293443)) (node (node (lf 2885984291) (lf 983119) (lf 2885984291) (lf 2885984291)) (lf 141300197728433) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 9887797112474236461060) (lf 3506553) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304812884139) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 83572884127876) (lf 123155772080156) (lf 83572884127876) (lf 83572884127876)) (lf 3959840787) (lf 66526426882121) (lf 2089087)) (node (node (lf 121508719730837) (lf 139650460008506) (lf 121508719730837) (lf 121508719730837)) (lf 12685107357) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 55528357404677) (lf 139652339056726) (lf 55528357404677) (lf 55528357404677)) (lf 55530505183301) (lf 66528037642343) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 99135754527527676485877828) (lf 128108541313192)) (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 2214797333) (lf 131952670539816) (lf 2214797333) (lf 2214797333)) (lf 450585) (lf 6376104027) (lf 2105473)) (node (node (lf 12819095703) (lf 15435874371) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 1044928033423917192) (lf 8560262142083443769480) (lf 59930162339885)) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (lf 62125695672337) (lf 48933972369477) (lf 811059)) (node (node (lf 32437673631771) (lf 102266795671606) (lf 32437673631771) (lf 32437673631771)) (lf 94902964506261946789871642) (lf 12839366271999406604316) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 13422755912) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 55531981545509) (lf 3522869))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 6241755205) (lf 132507192090855)) (node (node (lf 15944596496389) (lf 126454038577176) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 122060287959238) (lf 8523833435)) (node (node (lf 981886983952629915) (lf 12482797626) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124077) (lf 105784551419033653416149022) (lf 3457285)) (node (node (lf 11476983971) (lf 14362001492) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595480224) (lf 131407277777095) (lf 3195205))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 663631) (lf 62129722499121)) (node (node (lf 47830836371475) (lf 10469965852) (lf 47830836371475) (lf 47830836371475)) (lf 499749) (lf 66526426865737) (lf 69827243663455)) (node (node (lf 8117414157133615939724) (lf 12885549120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12684992669) (lf 53332690051153) (lf 3326223)) (node (node (lf 95119098552453) (lf 15033368672) (lf 95119098552453) (lf 95119098552453)) (lf 55531042021381) (lf 66527500754985) (lf 3227987))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 17046683748) (lf 56627600613411) (lf 56627600613411)) (lf 112163408068740) (lf 66527500738601)) (node (node (lf 918820095555379332) (lf 3473791) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433647) (lf 1695943) (lf 111225898279995991998988336)) (node (node (lf 118207768879251) (lf 105564391079976) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 66526963769369) (lf 115457138711704186097745982)) (node (node (lf 4228128799) (lf 12885721152) (lf 4228128799) (lf 4228128799)) (lf 69823350956091) (lf 53332555735073) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (lf 3288670217) (lf 119311039013063) (lf 109412288176133265261609002)) (node (node (lf 3288604689) (lf 688135) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 88520954929289) (lf 105564659515436) (lf 88520954929289) (lf 88520954929289)) (lf 8120623129) (lf 14832853147) (lf 70927023743041)) (node (node (lf 53330676293663) (lf 1597560) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 8302034753247350751392) (lf 3440941))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 1679555) (lf 16175177901)) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 12544182333624451366932) (lf 8121147479)) (node (node (lf 10404369013426501148690) (lf 12214460470) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178124557991190806554) (lf 15101304989) (lf 1157564758318907584)) (node (node (lf 123708011454621) (lf 15034081376) (lf 123708011454621) (lf 123708011454621)) (lf 96718788228421268288176160) (lf 13134550210374361710628) (lf 3440955))) (node (node (node (lf 7379382255801213173892) (lf 3473779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 7315496973) (lf 140203907735727)) (node (node (lf 1946329093) (lf 94568469331996) (lf 1946329093) (lf 1946329093)) (lf 450611) (lf 1777753) (lf 2105533)) (node (node (lf 51129237069837) (lf 12482936890) (lf 51129237069837) (lf 51129237069837)) (lf 4094009373) (lf 140202833862871) (lf 3178761)) (node (node (lf 55528357404707) (lf 983124) (lf 55528357404707) (lf 55528357404707)) (lf 581699) (lf 127558852591782) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 16107110512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217785703672605851654) (lf 62129453998121)) (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 7449468971) (lf 62128917192781) (lf 132507192107185)) (node (node (lf 100615985488019) (lf 11274936360) (lf 100615985488019) (lf 100615985488019)) (lf 12752183462) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (lf 128104447402149) (lf 128107132035269) (lf 1941613)) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 8855446076609906966672) (lf 974947)) (node (node (lf 720660063086346376) (lf 11543412780) (lf 720660063086346376) (lf 720660063086346376)) (lf 335897) (lf 53332555817045) (lf 70926620958785)) (node (node (lf 53328528744465) (lf 13893173320) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (lf 58827831861283) (lf 1925327) (lf 69826572574827)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 52232775721031) (lf 8523800631)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 53332690034775) (lf 3227907)) (node (node (lf 123708011454609) (lf 15436734566) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744817) (lf 61029942616163) (lf 3277119))) (node (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416805) (lf 14027432077) (lf 9372026984762366017742)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 53332287348809) (lf 1810621)) (node (node (lf 85837127663781805736230924) (lf 126456320278586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953559227) (lf 122610245099679) (lf 3178765)) (node (node (lf 6778331173) (lf 126458199326806) (lf 6778331173) (lf 6778331173)) (lf 1630403) (lf 66527500755045) (lf 3539273)))) (node (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 91277957943850287122169894) (lf 101553901350691461298487312) (lf 132507191877809)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 119311374549144) (lf 140754602934462)) (node (node (lf 10671579287) (lf 14362894422) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 123710025212121) (lf 3522851))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 62129722662989)) (node (node (lf 11879456905) (lf 983047) (lf 11879456905) (lf 11879456905)) (lf 26941055115281) (lf 6107619411) (lf 1007699)) (node (node (lf 972865490711134344) (lf 131952938975276) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120705049) (lf 53332555767837) (lf 17249067201)) (node (node (lf 106113677910173) (lf 13422592072) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 7181492323) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (lf 129204227498147) (lf 1053962173398220994) (lf 69826438324327)) (node (node (lf 1946329107) (lf 117657945423896) (lf 1946329107) (lf 1946329107)) (lf 132504104607917) (lf 103367511432038939215052822) (lf 8658034793)) (node (node (lf 120409073868947) (lf 12214796342) (lf 120409073868947) (lf 120409073868947)) (lf 4362575931) (lf 69825498701855) (lf 3326211)) (node (node (lf 87650737709102135901454371) (lf 1695864) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305052832) (lf 108202919607636519910162470) (lf 3522881))) (node (node (node (lf 9887797121270329483268) (lf 3539321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915460010125) (lf 15906611405) (lf 1974385)) (node (node (lf 85771907383428) (lf 10469802012) (lf 85771907383428) (lf 85771907383428)) (lf 417829) (lf 53332287332425) (lf 70927023825007)) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 9371954918370892693662) (lf 3244303)) (node (node (lf 6778298373) (lf 15033204832) (lf 6778298373) (lf 6778298373)) (lf 55531042054213) (lf 62129454243913) (lf 3260747)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 99135164195684672269221896) (lf 1925227)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 132505178579089) (lf 141303419314385)) (node (node (lf 2214797321) (lf 11275272232) (lf 2214797321) (lf 2214797321)) (lf 991287) (lf 8255168603) (lf 70927023808625)) (node (node (lf 14966579351) (lf 15436636262) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 123709890961617) (lf 3408169))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 1044931881915957384) (lf 8560262142083443753096) (lf 13429734148749316948012)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 62125695639569) (lf 46734814781461) (lf 679987)) (node (node (lf 32437539397651) (lf 105565330604086) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665770) (lf 15101305051) (lf 17248952545)) (node (node (lf 88521223381137) (lf 139651399532616) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588483047582) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (lf 837765199746654370) (lf 7315497029) (lf 140203907735787)) (node (node (lf 1946361877) (lf 131951596797976) (lf 1946361877) (lf 1946361877)) (lf 132503030800529) (lf 999917878962077846) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 13087752250) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124061) (lf 105785658223678075989245982) (lf 3482023)) (node (node (lf 93469629776035) (lf 15033172052) (lf 93469629776035) (lf 93469629776035)) (lf 1153027620231053472) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 647239) (lf 62129454063665)) (node (node (lf 47832447049751) (lf 139648446742556) (lf 47832447049751) (lf 47832447049751)) (lf 499733) (lf 48933972287513) (lf 69827243663423)) (node (node (lf 8117414155484147122316) (lf 13893107776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864795044787617948) (lf 53332690051105) (lf 3211543)) (node (node (lf 94569275629730) (lf 139653010145376) (lf 94569275629730) (lf 94569275629730)) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6c1f0819d15312f0e1d283a3013d2f0618f833112052efe0f981eb12312ef61f683ef08692eee2ce856b07be2ee616d8a98976f0c2c11b4bb5876e0ee404f4bb3821a04da5d8c05d01812ebe24584850d512eb635785c2975712c426a4ba98c5609825d3c1fb04aa09ea5d2c1fb042609540ef4ba3842e19942f14ba185be2e7e030823e973b12dc2a784d0973701f40df8180973321e43a48002972f0c7c49f4b958d8e17fc36c4b9380c608fa5c8c0fb09a92e3e16783d88ff3292426244438ff2110a54ec31306220a9c54e442d89c210b42724b8d896213ac1fb84c7106a17025c5c06308752e2635b84c4970f08141894a7b87ee29ea5c2c49108492e0e2a684e48697052c1a54b81881617625bfc2d5058a027a3d7c2c10f5e02423bac77501212df616e8a1a96f7102c5bcc5b10ba51e8651483048337066c0af475f8ebe1e825a9c64916a52dde10c830e96eb1b644188b3096e712442ca4b7182220c4a5b7c6c912b11fd63fa844294f716c42e048618b6212c436884c714f61ffc440886096db04342714b6b87ee18042e54b51819e2d425b4c0eb16cf14dc5b14b658b8e1aec2634b6389ee2d8a545c3f715152d8e1fb84ca96c30e041874b5f8d8a28325aec10d06212d6e07284c696b30b743554b57824e08da5aac6190d55126628884988fef0844187475388861d4c3fb4b53810a0a12133c2a103ba099a5a8c19702bd1e0e4158782948b06ec522484f821a0c4a405c8811015080e1cd834e83ff07fc00482028f9f072416d83de8ef31de442787ce969f06545a6c0bb013d2d2e32f8b498c821a8a5a3c65d0bc12d162b084dc9687042404f487f90fe22043d942cb8596027a5a0c2190bcd2cfe20985e0826300ac017813109b610da59ec2e1059a027a59dc4a5013d2ce625385ac966f0e9c38b4b35821a13823f8c0bb053e027a3a5c74b0fe2110a561c10d15852cce32885530e0d2cc62d885c2965f21ec3a64b2d892a1a2a595c4190c2e1052594c6290ce60aac152834c964f188431185c0964b12c42694b238842029420e4b21840a086450587098b621b2c2ea47078e121ab43834b1f8dbe0cfa58ec6b30d721c1258dc1ef14090aa6154829f047d200e438880296330b3c57e4ab7839a2ada58bc78f013e2c560a583af069d1e3e129878e96270b241eb8b11854e08fa587c6510d012c3620984e496172a5434547f38fe6110a3c7c3ad06991d863b0878e961324f41ae8922960f0c7c4a643b387660ed404f4b058f7a0c12581c7351603159c38b4aff930e17fc4c54afd83f608da57dc25506a12be627c896695ef0ebc1884af58e820f82551c39d15452bce129839d06992bc62a9870495df063c566c34f06a2064c5664aed8586027a575c38106212ba6333871495cf0ecc1a64ae5842a0eb41864499893216ba571c4a10a2216ba570c36306ae249256fc73707b62b761d483ab013d299611f81d9048120ee532883a95b70e6c1884ad9842a027a56bca49098d2b561ba834e95a70ec41884ad1859608fa567ca4906092b36151809e950f0b4c5434acb87720c42564c667013d2b1e3318714958b065438b4ac38826138a560c807098d2afe51785d8957b28bc2e34abb900621c43c54ab9874e0c4255bc74307c12ad61f0819307b12ace5578986956308441894aaf8b6217bc2e34aad8e6e2aae1d3871495530054553c3ed07de10ea552ca290b8d2a8e1cf809e906b20d442e88049537085454d4aa184220c3254fc29d153b064c04f4a9b87460c3250fc2c9042a08fa3c8c485090e10f23b2c7650f211ea642e87a89063287c4184a998592027a54bc68b0b962a5642b8a9390fa20c2548c241047e07641004a8f887a10ec2348406951b13b4545c4b1098d2a2629686f2950f191c3554a859312260c541c4130bcd2a0629b84f909951e1643d878494bb1654400ca5d100129fe53f82cf05a6262a53fc92705ba24da3d1c87b0f4529f6510886c932b265400a4a7b89621b0253cc4a1087929de13985c90f4e20ce438883292bf257c44d801494eb1cd44c24a738e8616ba538c2dd0d4929be28789f294db0b74354479b909e1e6a535c70114d3296c4114a678336056a532c88110a9298e1c7870494c3194c3268a5f8122110c3ba887b0fe520a6415882894bb21f4412483f90e220fa52dc88110fd2966438888494af21c44374a558baa294e516886a94a3065c06781148f8321c43e04a4f89a62936442880f90e2203a525c1990a551ef63b287bc9493201c3dd4a4783c20902522c1cb013d290e43086c094830b740dc83de947f052c1a74a3d80fa0a123bec7e30eb302443ac877c947701f40604a3983ba088251bc1bd039e027a51ac3f1098d28ce16f805d047d201e3b0880694630a1414081db04cd289638b8a251379082636985b103da08242e185d5145f20bc516c88110751efe44087be945705bc0b58071027e04f43b8c00301221d3443d877480ef05bc0b58077027e1dc43a8c0030e9f1d443a74a298f72289e42e8834944b0cb418f897b074e25123ebc7650fad288e1d383b106fd288643e88008f6f000c221874f10d21fd23adc75b0f6d287e43e886c943b21b43dac87d0f691ebe3b988790f5d286e30a8219047d114e22980149433123c29c8594942f277427889de942b285450085f5140528562ff85ef1411) (q (ReplayFast.packedGroup 6 0x1c0261bc6310b66170a61ac4b30a5e1312619c64f0c621a0a618c3930e0930be139827100ea09243a5876e985b0f841ed83a516fd242e4bf890a9857102432585e098532a4c3f34c27900a289c2e34c259072171a1c3c6df070e2a9a611c1ed0b8530864a480130016004442d4c1f952a1a0a27dc4fb01c214dc2624c1d8dbe2a9a5dec6df14712eee06d80ed0f6d2ebe3808a4d09a12a5e15c863909222a5a5d0c3f70b8d2c5e297853508852bc632787dc954f1b345784a398d96194438149ab8eba1f8420749a78b6217624d1c609133f0fdc5b2499b805a06024cbc199034214aa4cac3791323191c37948b5801622d24bcc5510aae297a15bc2470b721dca037c2b700de09ca3f9c92d126e191400587f29287004440f4929896a1312485c0130022002c42448cd8c9e1eda428c02d10b9189631c8b6a8123189404888510abd1e962478a5e8007000c3d282508fe7004400987f2917b14840a248b58026004442e48ad848a1dc2104c639041122ae23f877d082122a615d868a85cb024c17248a58cd21782451c197019e0462450c3711479224e12a81fb0422077a448c39b06d60f5c5bf888d82120c42440c2cf07ad21f64d78503138d0d4e1d8835290f7017c25280c090f30bac176875090e30154060434b86d60b1416a834a90d316cc16c48678b6a0b621a5caa30696027a0abc15708a1166e2cd8ba08263143c098486586e22c5a04bc097154d005645a801490c72234431485d9172217242dc89710b5212644f8848908f22a44ca48419156211a415c8b11081207e456882a903722f440f48199122206a3f9c89310311f4645287f28cb7121c32d403980721f421f7c04907dd0f8e45183e288af011c51c4419890e106220ac4870829105e2438416882311fc208440f88fe103a206c47f081910461f38410881f0f9c207440d87ce1032009c01308ad002e00584568023004422b401593460052431c8cd002921764d3801490b7250c00a484992f20052423c997002921064cf80149057266c00a481f9356005240dc90b0029206649480148fe7264400a47d191420052228c45100290fbe1f7801487c70f8c00a4447888e00521f6c3ed00291d5e3e887568f9b1f443e647b18fa21ec23b6c7d10ed9024640f80908007207c001476b903e1daa25dc86909751f8643487e08fbb21ec3f9474d90f61d323ecc87b0fb91d8e43c876283af1f640eb40218fb200823d5c7d90f551e5e43887968fd321c43f4479590fa1e52409c82b10251fb641587ec8eab21743aa47fd90ba216a3f5c85d10811eb642e87ea8ef722043bd45239102148a3b9c8810ee51b0643386c08f2f2194360479590c61b02313c8490c4d1dee42386268a47206429147779036148a25dc7fd09750a5e3d6829683af1e5c0eb47738f2a075a048c77b01211d8e3b980908ebb1ddc04840218ec600823aac75d0041000e3aa80028eaf1d5c0014a2b86c228aa5d0c48917752a660228a9896532ebc5de4131804604c2577c48b16512a9e04d8aee951f2a9c54742098be60822599c72516652d2e30c8ba08ef307343bc4b318e662d2a595c5ef1661196e1f78b2a841f00fc1074101807a040225dc3e9097510061f284008abf120c32d455d8902157a1ffc4810ab9014e1f283fe807700ec029441180821042207c041081d1036020840c892f11f424b4ba38c2a2e8a5f0c3b10e351fc624587f0969f12245a74069808601a2032c04300c9019e021806680d7010c03544ad890a12b2255c485095512be24284ae895312142544117808a045a08cc04502310456022811494730a8451c4671891619c210fc047043d08860238220942f2f8450b4575891215d2202c3ed080919be245866e8ce7122c3394579891215e22b9c4890ae515de244857688330fbc20c441587de105233ac48b0ce9105e1f7841697530a945d44a51808a294260dc4a3013d30661d3873b07bd305e3288b8b8b621752597c73d0ace16a2571c41317151dfe0018b2f0efd1de63a28ae287331de41cc474d8e9a000a52cc055046d21be4378a590e051836303860d140530564398a270b951f2e3ec87ca8f8b22043e24a9f81762a7a609c6bd0b851e6608883108e93158c38b41f9800607e43a488790f31290e2fd86d885b3220452142c785b20b1c04f4c1184aa0d32081c10301a128ee02f8a3a8f0f03b40a2c1450e9f000c3a78786981f296c4354c0d80ba2ec409c847900560232605c11306213026292871688ef11dc23c8280980f14342704c058cce1a9a601c1fd046d3006199833111812ffe08684de97fb0114023830c97f7018c09c4bf984b20d325fbc3a706292fd623584770d4d2fce36285f50db12fc60ad834e97df156c2ac8a5e97db12fc2614beb89fa13e44da41b1812206c43b988790f252fa604a809307812f9e328896e97cb122424285ac8ef31de40484b6f8d862dba5f1c4f90a0223625f0c4f909da27aa5efc40908712f7636386c912992f3e4b589750aa625a251dc4a514752ef65de8bce97b70c7c19988c4880f0fb42034bd9977a101c21f4bd78c26198c35444bf8d7612fc2e34bd5820e13825e9c4b109892b66188830f02122b625e8c215061d2f3e35486ab08ee18a422b4bcd806203da5e5c19d013d2f2629284dc96bf1b0c5af4bc7821a143c0318136978b11c423584349533) (ReplayFast.packedGroup 6 0x20a40648b5d12e6342c4ad8cfd12d62b1c36c886b1016296c43b87bd0eca21b45108875105203240a381a30b2215345e7816d8e6e1c5a0a3c9731a16256c59d8cfd12d60c7c49e8333118e2b1c36c886b1016296c43b87bd0eca21b451088751052032443987fd1526259444d814702da0abc16e82cf059225c4492809f0c721a2c24881f3021225842e180630d7a04bc069830482db25a44b98d0b12b62cec67e896b0666231c56386d910ea20a44368a9310d6202c1eb83df06f21cdc3a08925179e25c40f9858d0c7212442e18b2b0b9612344b086bb12de0fc403184d10c2e2f7a0a3c96912e6342c4ad8b3b19fa25ac19988c7158e1b64435880b14b621dc3de876510da288443a882901922a4c3d582db0f9e0f5c39b874106f225d45e78971124a163431c81f3091a170c5d886b500da322c33d82728193342c4ad8b3b19fa25ac4b9831f127a0ccc4638ac712ca226c44c895d07022f0c1d382db039201744ba8d1712d22f3c5538591163a163435b86dd034a12342698bb101f601b409780d3060a05b40f481f701921d3c0a34d17821a04bc09b80d30a1e25845b18966959329045644cfd9a16256c4b98333118e073418f893d167605844b2889b0e8630b44928d170a2233f430289609a2f1d0c0e689651136345c1ef8d1b178533f60f9836712e60ccc463850d0a2225a44b0896707ee03ac67b8809100a1ef45138cfd0609346e02e81391a3304dc18580cb179a08da68bc96511360b6c1648bc3013e04246848d1584620c32689c379059e2ada59dc97306622412298c5310aa2163257cc65f15552b1e57c89728fb733ac5638b3d07522cea029cb990fb6014a688c8310b85343e31c89249a1b19b41d487149a170cb44b94d09821204da683c139032204d2682c219047e04e409a819105950a2614682890ba9340e10c884e9a031ccc5634cff8e7e2a1a67ec6bd0b8d33ee0f4875099f314dc4b34cf781d60fdc5464ced8cc633b25ebc1c517ad33d632e8b3e99e719742f14bd7836e027a59dcbd719d62cea678c1c107c133be44d835519bf2aac1d383db07b2337c3f84ced8ace1ce43894ceb8cc61c4c0d08714814b0294051859299d30b4c3524ce7840a08f2534c70514d21642672c80b175530a6614841c99c71fac4024ce181f60c4a646c54d1919337e0c88310871b0e2c1c68a5e99bb19543278a5e99b70094018823c99b312442fb80f8990b32142124cd78fda109266accb11049334e062810099a317b4365865116f1305e2f68c1696f71b343288b7a996b03ec0d181369937326c26b4a4f8922164a3e1c471080d1f063e187c11026221465a4801900216423b7c30f06260e0407d8a4f0e0d01d63b1876f00e9333e09c8ccd81960462660c6db1981332e32a8706999312c42684709847e081410c896f0e1225b2663c41d0ba628b43f24c3d8c6230f2662c0fb026d330e3288a390e0e1b6c4bc4cc18dba297a65fc55312f222ac1fa841c997b1b743804cbb907e221438047a5892a1e92523ca470b8d32e651685d2996f1aac351829f0ce932d626986b7154d2eee2978535177508962f885b1044920ee41d8688996712443078688996328842624caf8aa6163241dc83b0ba50896406881115261eb43f585c7084208942ec4cad8ba6210c41f8813110a1344587c6b7191503e63928b0e81e703cc00380f899570714654c2db07c1329e2c184d6994b14dc651c4b1098a1344650ca211019327e1558670993b20d42614c9b9026210a646cc8d0e253266194881888f7126c23d4c9787ee18245b188350b95325615081dd04c10b2e16f82ca992708145b04c91881a1f843fa4c8f8c621eda3bec77d0819306e250843e968716a42d7856b183508765e1830f062208745a1418d8c6a063225bc4b709721eda335c66b0e29323632585d299171b342a9870098571b344058a5b09a230ac3804c8989ee132c61a83f314bd321e2e086bb098529ae535858c990b1eb44024a618d161a0c24a848f14c1320e0a08c48990328840698a8c947b0b5451e4c7f896a131a0c6c5b3184506160c2818d0b2131f617985b50f290bd617a84b50f2931ee2d985c098f31aec2ec4c778cbe1c4a63ac7f50b6a1d42639c6130436178a638c38f0e0531be45989a114bd31b6157868298d7193c3814c6987d20f942614a3581a628d261dcc011875319e32685d298cb1adc37086e308ba110a620cc37188218dc3ee4c63921619144c54c618c8e192462fc9d30026002c00880149287280c4e586450026002c4a14c5d8d8e2c9262dc0b107c131661cb83950ee9311e0d5859495e31a2c57884950ee9250662382ef1281315e297859098ab1cdc3a189fe94eb29d44c748678e6a1ccc4fd481d88fa120c344474b88861d2c3ab87db05e6219c2004753891e14d42c6445d898a1174263453d8ea6207429e4c538e861d044fd4523896605042998c4b0a4531461f483e5098d313e626898f0e66262a626c7370e822842625c4b30a3a1312624c4b30a5e15442914187830e06243824c4787d20fac16c4c458c9e1c02618c6df0aae30c2578c68b0d06123c5784c438dbe0e4432a8702988330dc2e583fb0fb930ee61d891e987f05bc265806d07e200da40cc91110311e5e3cb8884987b18dc3fa48198016004c0088818985b0de46164c3b865e238261cc6510d96))) (q (q (ReplayFast.packedGroup 6 0x141430088890fda12444148a4f023e10941fb89e689e707cc49c411d89e610ac30084910a0a106c19989d711720cac4c687250cee047449c82cf019e25cc36f82e91872282c10c8a5907022f0c3838c1d0c9627cc5b8842d10ba07ec58c85e903be012c05680b50812090c21187e50fd21f144138b1f068e16341bc835f027614b40be88fc94b31c9433b841b019e25cc36f8c3916ee282a3bec3f7098d033e16789d711720e6c1b583d70322080c1a6878f019e095404f885d1a820c3c10c861a823b10ac300849106660cac4c68d671416086408e897303530e6c187411d8c7207cc30084910a0a1c9436f82e906ba1df4527811d03520c141c087b90e0a289c5d6477d8c720ccc4138d4913cd06a61748333065626340d181a9023a23f418287b906f61ff41eb82af0d1513ce199832b131a1c9456d89730dbe0c4c102821914161b2c3288cbb1a5110b60fe8a5888570ccc195898d0e4a26f4215842d141619442f6877d105e357449c8c0313e613cc189811b0e4a10b450586510bda1b2c3be882f1aba24e46018d1d13e60de42d8820312e61b7c1748c8b11061e5425889e689e713cc39286cb0ca217b41028b21161e20fc07d88850e021b7c692cadb12e5300e50586cb13ae22e46018211164220fc44287010e0e1b7c1c0897306f22e3c1018adb019e21743728d748efb28b452d8b2116c21c1a216c9d71172086430b830f1786018416d823e885726f44ea88b70aa6155c4f98d250856300c49c842d1506282a216c7250ca217b46ae8d67105e20cc24a8a2d10b233446b8877c8857154c4f9854d13ae22e439282050432084450586cb0ca217b4694883d145a2a4c42a8d2d1aba1a0c0f08939055e0de4215885d00b635d4120842d06161b941ec442d9a7a1392215c1111aaa10b4270842b048134962a989f30aae15444de89d7117227544d287250c5e18e431b86311272324422183791506282c668883f180608541088d75110a217436589d71172275445b81111a4a2b6c050897318861d626bac215059e07f4142807b1ac534f621584e098070b3c4eb88b916e234f442e805b180534f63fb8d3d163135ce6a1823903f62172541c2190c2e2a0a648c5530aa232426b8c63905621a0a6b7cd5719562f0a6b6c333123d35ae1c08c1c9ad335046b14d65943e08541648d65004e08e26b3c6391aba2a5407c4415809210526b2c09500ce287a6b1cbc31816027a6b0c215075a0c3a6afc37b0a921bca6aec1f30c7234b25c7c379171d356e16d80550481356618e833312ad355e1ec83db05922f5a5f3c5f70ca21c945f340e1835214dc52e80e116cd269e2f889a69aab044427244938926164a5c0c5f10b622e026a9c3f507f21eda6a8c313033a0c3a6a7c1a109c9339607d8ce48c9b0ec438a46278c9a09243134c8587ee12446428b629a77112c69d4d4d902620da6a5c63903e61e846964d498c020fdc401883312c20c045b54d47808a011c1894d45842a0edc1874d438472009c11f4d4185a2015469fc1fd048131e663c84d49a3b033c68e4d3d80c22f0a69bc39b06da0c4418782151a6e0b6c04f819704050e2e365838b0cb21c0a66ac1ad0a6e335269dc4550a9534e623984069a6b12c436885531a6a1944102876e9a6f0db45eb83d69a6b19443668d29161e20fc07d888506220e045994d33871e2ef2698c82310162c92697c39b07b113ee56784fa95d30ea45744d2d8b6217b42e14cd599aa164260bc6cb182d34965e18d25013d2b1604f8add158a0f7a695c6290ce92c3e2a986511a52210c41f8813110a2c3c26942ef85de0e3c1844d298b6217b42ea4d27888a121424380290869349608783109a47018c1204d2187d20f942644d1f80c2090233dc7a50cf61dea041c0f1010605e268ec197022d346e2f1842b0bd109363fa824d0eb9345e32e85e89a17086c189406980d204da67ec133004a04da609cc13060933e6194831b127d00a6014840699df08e405b823c995b03ac06f88d497ef281c4df8b6913d12f9e20586cd09de154c65686b50d762eba536c74114d92f7e395871f13fd2d360c78b4c979f275c322864111692cee15182a703bd2b261b08340958f122c244871292c3131c44dc6bb0b810326685895b1676032438e897319fa25ac390872b12e225d416e897312ca226c18f8333127a231c1d38c191556072456440c992e6032419988c68e1308641894147840a08da064cb3b1a16256c0648367124a0b3c1aa8cfd12d625cc4b2889b179e051c563896100c62f7c36c886b145a2fdc67c89710e12185c4b785b119dd1c2611f870904322f9a67cc2cf0e82191c30c86ab094a2f0c1ec4cef828e0b3c32885d5040a08dc58c81fd12be31d6082831297ef25d439b8cee97bf25cc2f585ef047e08644b749619a16256c59d8cfd12d62f3c563814712e6258430286d910da28845b48966979f24f418f897296fb12442c64b1d824a0c4a4aec5b318e9032667e896b19f2032244cc6510ba91d3e16d82c91786027c18ac1090629074616e821914362d2c0318bc307be0c540c881d081932cec685895b12e60c7c199893d118e051c06486050bde17fc4b0896f12e2018c5be414792e61b1436386c312de25a44ba8219021a2fda064ccfd12d625cc18f893d0666231c56386d910d621dc43688751016296c3de87651442) (ReplayFast.packedGroup 6 0x24b44e7865110d628b418782051a52272a496cb771221122636386c9138a12244a44911925a2442644c92d122208646444c99881613425f2cab713892b1e6c089da8913121c244844e957f07041eb4ab7890e12245ff49d38912122c38d487d8d6e30e226bc1dd043d121607d84d684c3275c196826113a61214245897f125a244416e887c94db07f46904a5983fa00ac142492d8662275a43ec7410d4d1fce1cd83da8f231b0c34d44458912122c222426193ae0cc41304699839a2f92226c5b108162afc53d4261889a29641304445874e1c62130c91113a6275c1308741148509864eb8261040a24b431789d3090e1214244848b088a25fc16e86a9139617ac30a8619139e26bc2d886c503e62cac4178a2d0bb2102c18f8333138a2524469844f821a1392130c92d13a60984226844f12861a643c887f312920c644bf47f38f22027404d87f3077a0c3a3f9c733158d1e466c389cf0c5e1214245874114da0b742f5861913ae1bb436285b1091607cc2e18a9310da0c7c199894911a62aac55b89db138e1c8443e46998dda11144bf89d71afe0d32222c32d13ad09864e9844d013a113c52c87f31286098c1308c95088a1c74244848b13ae1a641b7834912fe1c6439189da8d33275c38e869912fe1c8c34dcac713b51a66007844d01361214244848b1b06276c39089c71b0a056c1018d7c888b18bc244848b193224440f684451912273c34c8a9310da1a6c6c189db0d96275c2f987910db11a6e488897f066a275a34ccb2b13ad111634d869913ae244419a844506de25fa64ccc99139e361e30a8c88993318bc64c869b0c32275c36281f316562a4c436887d065a0ccc4bf88d306de2ada64cc9d7090a122c5368a43865a25fa43ec9af10fa290a222c911088a252419289d6888b113422784451a5e32644bf47919386139c27e8791135d095e34182570d0136163a181c70a8e16aa6c1c3a10e6e1c626c0c737158d35fe1cd8d7d863e2522585c60109222c2a6abc2bb183f18e46ae85ed183d32ae1b68cab1546355a6bdcd511ac2027a6bccb6b0c0220cc42c84910d0135d648389030642247a306c91d0c1a283a5cccd751a592bee0f78a0095db086c187434b97820a0e18d895684f30fdc4a2425595f635e412a800d04f20dc4140834b15da26341b8825504f20a0c0fd83298652247a3b3cb990ecd334e07288e0974f143c451477f81da036c3bf8cd295db0cb45d3837104aa09e41a6835103322bb4608c331120d2e9e1b8800d15f6095413c834b1af20a0259dc2e712ad09e61b8827918212bb60068ba705a22bb21dfc91f063e240a13cc255001a2bec1b8808500fa004c55183b306a2066443283bf16760aac13c862c9af3192432180129aef284c4fe8739141d2bee1b8814f15f535d63288c1e9ae32164341460f87ee183a6b4c6a908da1a926a9c6051a7b0fdc27e89609a6b091c3a84d278c821bca690c0810509341638282950e0133d61ce825d0699338e1f083db05c22b7266ec9570e822f6c0e08bc105ba0f82661c64118412f2e02183e107b60a7405b8bca997f159c28685a8997707cc49d4c9180ba04ba641c4e919052c3e3928b0e8c1f07b43074c6f89ee31ba3edc3e70fb53226243848b0bc91d2e1f2874a84af11f412b4c859a423222578c72515e1320e3928d3494c31c94661476f8d9a1dba40ec81d14c12c3e3688b0e958b2b1c5624a978c2a3412307c60f152d1ba636886e898df18046424c67890633723d2c47d0f492fbe2408bee96872f945a145238dc6148a5d7c6cd175d25e624089788fb7120464840e189fe0382029c3e500a512de39987da87d30fa425b4c6193a231ba54ecd4715392b0e2878ac296f717b45bd4c5d8dc6320a15bc2f3056d10b6168842c94f717c453d47919a4e1e42177c6cf05dd2ba639d8ae898931b746244a3d86ee28f21c3c729070d300e2768c5c9157010445547f394b21fca04bc093012d2eb61978d6c94eb184c67a4a598c8631824cacc5514e922d63a089948cb7275c45a40498092196a20cc0490831105e02484168ff312cc25a87570fc6110c2068c668fdf14942bc47e98b6212c420584eb07ee17643bdcce3098d1ba6275840b096216c42f883f70b8e20bc41b880b0fda201c26a8421098e03ec02580d3026919f607585370ff20c1233dc3010b8d171612c83508857102c4df442387f207dc2e342578cfa19ea08fc5b10be2170a08ec4f713cd033e6ac832f1ada0ccc0678a0481ab0b6c68f40cf8666275445b89a50656263408d842b08361244300811d0a9a154c4f9811f0b9a08640d4897301aa24e416780ce81ab18e40f985570aa2180424885050e4a0ba41ae842301aa1a043458655057a32fc4bc87e704ae0fd454985b50b89035642f88570f7a2a4c18285c30b9603542da8d5288471b7c31c864f0b6630dc124877b105d095e31c81f30c021fbc3f387bd15260c1461b85cb01aa354a067c55313e6046c20d84910c02153408f821916e214144eb88b90cee1bd418980cf12e61b7c17487e910ba1fdc0fd8b1907022f0c1d181df009602b405a824304ae19cc2f4840908461f943e28347163e04ec1aa835f050a0f8447e86e902f91fa610c89d7117210b45e1830e823f275c45c86771416105c30d8d671aaa359449c82cf1ae608446b4885c823b10ac392811d0666)) (q (ReplayFast.packedGroup 6 0x26944ea86b10d5e1ab435983050f661eec3dc87c5145a1d844038a27070621746b180c30702279c1a0833f0a6e050409e84c902de118400d824d0ea2092c1278a5e8707034c03188b7134a2754018803313ce090421b8a050a6e17ac30c840902d6283c2eb8141027a194c620877486c71dc44fe826111c22f943d4821913e622e43578363158204240828d89014201740e58afd19c624e450782bb19de144409289e7137a10546558a050c0218e41fb8b8d14ee03ac036838311f933be45c826111c22f9456081091b1201746718a0f0432041457e8939039602543d486b30272034c18287b9144e33bc4de8a050c4a279a677c7350c2e2d0c66d854701ed1f26069863917191dc613088e117ca1dc43d4c219062608640828d8900ba2bf449c81f314091dc613088e117ca0d8c10c88b90f522b0408481050256362457e89390ee21f245078ce38596286a3b8c26111c20864082812b15fa24e40508129024a139c1b186b10d66185c4f38cef169608fc50782af0ee12b063848be48f931cc46c847a997ca086413088e10d5e1acc6c487a900ba26f420a8a0519c6279c1fb85c7107220dc3de8807060a2da40698d7b11f91ea613088e117ca08646c489f30d621acc30b8063047e1d1c05d843f02720fc4069830513ce1eec2748ac08ee302c45028639070619f447e4383916e26944ea86ad0d66058454e8179030204ec1ba897316a2146c6c9830501da036c3d48341068a0e0c1c282470ee11ea635787c70f9220cc3d485c907f630ba6c9c6af0d5a1acc3d987b90f8a1ea4513834104e617241c1838508c2006c03a4d91937a124450286010c72364257ec42d05a22bf442e4d9197ca1abc2e1883310b21a046c7c64b009128ee0df8a3a980f159c6034d8d8d4613ee05f86a486c70d9447e835506c60d5c27d893912e62a741d88bf889f70d8c1ab84fb127225cc07880ef04aa217227dc8b906aa0d8c1ab893909f625ca6c5c21b0bcd36266a389cb1385361e20b8b6c9b0b361427484f7136536164ee84ef136135fe02f8d7a9afb017c04f4d7b837e04e269bcd3714261b3c4ab4d3784c22c0450988e10d961b345058d0313e5311e02b8cfd026a273c018823696030ca44c6486581de212227dcb9b10c90986130833306563564509898d074e34dc5f28b010666279c0728a051af627f46ac8bad04c2284c195898d188e0e9c45c86b10d66308c5c7837b127223f40f984fa988f22e46234d7b86660cac4c682611adf1cdc5094d638f32217269bc2610666284c195898d1ab20e9c5bb8bac9a371cd438940498bd201242f14d018c2a198c2f24cef8cd2346a671c5eb0c0217943318a0e995719a42f44c8996be284a616cc2d18c70d941ab88ea988f0d546114c2d92b60d7c4764a9786f62a5a611c73719bd2b5604f814b15a92a762a085490cb5011e54e804703512f965f286c50d8e27ba5f2c9f30da2282a5ebcbd7140618144dd4bd78c1617fc4db4bcb842a027a580c73d16012f0e005801100262102308c6110c0e26da5dcc6c717ba27c45dac3a71a012dfe0088013001620aa5b9c37b11f92d6e2a1853f0cb52d3600987d0967b262c3208c62960b191424d86a295bf1cc45b94add840a0e041864ad98cc6178a04dc09b19552b3604d8d7a958f026c5e54ab781362ee2551c09b19c5095604d8254953f026c5a6474f81361d3a54ec09b1a6d2a6604d8d62952f026c6b741d181360742522c09b152d290e04d8bd6896f026c25b421d81360872165c09b059528de04d8c2c8017026c0054011813600424edc09b16fd004e04d80129123026c44849d781362f0a4e7c09b153d272e04d8bb48767026c1d949c781362b724e2c09b1531270e04d8ad8858f026c16349af81362a724bfc09b1679259604d8a449293026c51b492d81362b32488c09b15bd219604d886491a7026c551409f8136027a282c1770302149c0af426181361b0c195898d0a0a1b3c4ab8d470d96282c197891f04320c3c1d18a371aa22ee436689f3150626f435886b30e86279c50283e1185a039427f826106aa24e440481f31609141636189fd01361b0c197891f0d96282c36689f30d9e255c54189bd0a0a08646a8830f1a8e2dc435886b313ce2814072826110121ef4195898d03522f0c5dc8973019e283c30a8d7319de24e40f0835d06091e461bd83e08c6318c452f4747817202fc11f46998d5e1a6234dc6030b851a6631c86031845122605a8064888b00cc21b43278e8e1bca190c31112ad09861fb8b5a8137275c04d87910d8612244ed88d30e6e0cdc4bf409b84c2026c4eb89c30642271c39584f90db22fcc30589cf135e24446be432193ae09844e589d71386026c130832111a6140436c871d0e3e1cb419389db12fe11144a4432193ae270c04d8261064226bc27e86d90e3a1c7c34d432193ae270c04d82610a2224b434c897f0e5a0c8436c894909da2f92496c9d71386026c38e87430db225fc2768321138a2adc4a447c18aa61f0204dc09b13ad244648886171911026e04d8a428917139c26144878dbe0d0204dc09b158d027624a8c46813724b41c0886b14b624441308487013a026c24586f50e3e35fc4b283c1177a273c10c85e89aff35fc49649cb8bfe272a6c1c0eb098936060e08880925b24b46be4d2186de0d324e9ca5109c924b613089d313b6) (ReplayFast.packedGroup 6 0x2b5e401882715bd29de10c884f13ce27f44f984b11426154c394821909ce1dbe6c7876e914b1c945be4791825205923a7c0ef01e22102359c0ef01e2211a34cc8fd04c3279c2588ac082cb06fc4d74027804e00d421c401b803605945f286c50d92254c13088dd021a2d7c55c801b0d8a0594282c32d1311059600d86c904c2141434c81650d662f7446289030ace14343a78ced0f221cf40e68b2f0b5a11ac25682db0dde0f823c8c01b0d921acc3c6c32d127d1ace35982190f22213c28281650f22159c3c6873d166d1e36130878d11911e4635981650a0a006c363826111ae29dc1d3873d0dab1f3c6c446b382ca1a64282801b0d8e098446089150d5f0434603442188422c8c01d41658d32141400d86c90daa2f74481894f0f222554395801b0d921b542828bdd04c2231434c89030e9e25144a7879112aa12443058503112e1abc35686b30f1a24fc39b8d0d103e22941c083ab07422adc49e83e106aa0de41bd892311d2254431c81f30b8620bc41c88370f8a1ef44148341060a05940b18594914b1f3c3afc75f0e2d1e4644b86630c2a1ccc67582cb1ad21dc466186a48e9f143c20980630c2e2b8c452843d08d230842b684dc8dab141434c801b0d9209843c886d515ae1d3c1d38bb5021a09ac48e872b122d2b5e00d86990d8e2b5c0868709120e1cbc48b4ad793061cbc4f546d591b21b5439788c88f23141434c801b0d8e1e4456b8737074e34345fe881f07be13cc5ae891495af1e4453b810d0e122b5a5b7c1f312652b5e34c878d120d2b060758cd494ef006c363832d13051e46282869900361b1c13088d711b223043c688c90e6e0e9c5da8aab11be192c5c78a831186236c467863903e635e446a478d865a006a3a7c6c717721cac4f546d5918a23645da872b11bd1b4e1d38bfd1845175e00580130bad141600d86c304c2238c36389f516de043428286998662006a2b8c743146d1416384892084d70864186401b84c2006c470826b17ca282c36586d314262e344ab44f384321d3a135ca7704c2238445c801b04d6343440f8a050d32255c36a89f313ce1e342738a6f137a0fdc2b883ab0742271c27980d301d61e4447e810706f6316c28244f394ee22e400d86b10d66131c40487bd0636247c55b83e106aa0de427983048f1b006c13088e114ee09ac45c8d0d103e1a644ab86d513ce27cc3c689fd140a1acc2b883ab138e2b040838ad7123e2adc23383e101a60d541bc837b127223f407b81f300620c146ad87bb0c2e201c5b489bc95af1a641a5c22306952b0613088e1026e017454ac34b123d15c634c89570daa27cc00d88b904c223841358a771a1a207c1ef87170ae22adc18d891e94532a543424699803622e413088e104d629dc686881f140a28dc49c81f319be0dec47e8355176a283c1d383df0d660c4408489e7156e03ac48f830514521a623afc571013d01ce31d807304e509ae53b826111c222e400d86b10d66284c36786cd12ae27cc08687a912e633bc51b8939140a0d740f9826b09ce143c4f389bd07ee2b044eb879115ae0c12135c1f30036098447086cf12ae1b344f987a912e60d740868cef11721abc3598311026e04cc1c089d700960174069805f123e0c4c18289bd040a1ecc3dc86090f8a1d7c51385c3163e09ac1144cef917207244eb831099d30b84355479181a603ac09788fd016e1e4253bc01b14ee282c3658d6e94ef006c39b8a76997f08643a7823e971b0e9c5ae4b5b95da217253bc01b0e8609844708a130d9a27cc53b850f137a279c27389fd00361d04507849104c2238436789570d9a27cc08686af140a0fdc3008ac107a22d6c41b85c716361c2448f4b5b8d621fb44038425098e012c069812e9583098447086cf12ae1b3455dcb5d13e529de4fe801b04c2238450986cf12ae1b344f987a912e6043445c86b10d66138c20989bd0622275c1e88133026e33f4069805d123e0c4c10d885d01de279c47e84f70a6e0d7c26288090f7a2c6c182481f839206e404f47a9821a2b6a3c6c5671172346c334866d12ca2d6c65f47898c2a33a23b8c56d0e25006e00d89570ec30c644c645d78022218a233c1330272042c02e809e878b06fc04f436380160044009881e803734dc13088e1131a2c041b1810d0626006c108826111c20d8c6818a0b021a2b4c4b984e70a1e14344f389bd13fa36241ab826111c222dc4d286b10d66028402e838511fa06b40758537098a201c40487bb106e1d94182816f0032281453d81f303d2119c03b4385837e0e0e097824f81e203bc42e401b84c223841b1810d1b12017409b801b039627f200dc26111c20d8c6c48d030036361a126cbcf0d4d006e13088e106c604340318137034604d40698211040a340c5058ad312e60d5c45b89a513aa028405e80bb037e23f400d81e1048217ac30c8a05141e07dc0f981e90706358c1c089e716da14dc204824f0c6e01dc12687c50f110e0e0f481f303ee034c1ab88b7134a2754358803313ce10dc29b8409049e18dc2df807715761322127c5370e621ac435786ad049e0fec03b87890f1a1d943e28a2d0ffa175c325824d07020f141c2871b103a15340a08776849b1ab43598341067e04fc0a0813d0ea20932127c6b10d5e170441a84c880370984470810d00c604dc0df88fd017602f405081a3026a034c1088205116e)))) (q (q (ReplayFast.packedGroup 6 0x12d416c4d4f8c86096413e4cf987f6132a677c535091e165265ac165065a0cac4704c7f8dba15443824be38a0e2f8c46a423b83f6084c11d42ef840a0bba5eec13501f60bba454c6010c7212444544b798bde2de25ddc0db18fd2e0e24184810e0d05960b2831916c30c7c4c6469986ea1a62585c651183d2bfe31c82bb161618920b2c1650f1a255a277c55309de22921a8c65106a12bbe6338cc10e052b0638387050dba319a494c0db12511d9e3b3803a95431ffc261499186fa26424d1c4f7134517160a685c50021228654780350875227e196895690fb118c28e895c90cb33e46ba47298e521c844c64699829e2f722c0c0a719dd12161fb8aae877b1ba4503416582ca33221c3c4f109d2279a1a8ca2d14b6175435a8c38856b0b2c16f8109135e3422130c1ad154105960b2886484bb21f426941718db2303c61c4165960209740b2898d113e1c840b882b51306154c2788b6110d61b645dc806304c223b41de898084c3227c130810919c62bfa0b8c721160209744c4817113060d441c388ec877b13c429b8b8d0ffe200c4058827180632d42c843878e4213c44c385ef0db221b45108bba86a31c842a984f1064e25ec0318261130e03ec2f786d910d6202c6018980864f17ec205848484c3353c558813501e221220b8c98904ba04345b68d57082e23b40318137034613844c089870a9a13e429b85ef0b22098436c41659602097439481651a8e0ad42c0825d160205946a382b5043201246a8830f0556027c1de805d037e0dd4671813915de19cc193862b02e20d4215ac219021a2db45b8826b1562311c1f7416596020974196816511fa1a644f380eb0a6e0d940d68a0b140a16c46a3810d1a062db4270838d06220c4c20484170a9a06842ba8ac1040a0854031809f089204dc05080bd01760ad4120843f0062101a0b2c9e7140a282c6a38d57083227cc6418a0f070e018c30c816517062a3a1c3c9e71906283c2748d47137a0e1c3748d6106ea22820b2c165026d355e68180ef1ab534de3288d56962b186469b46998e5216066bd8553065a279c2748698856b22dc4d287290bd618642ec8a0f108a20f4516883f0ca21f5c5108855110a1c0c38383c70d6e1b6c2c082b5099225e422f80f894a7294c2ec4485890a1b62450c1e103e62c541658939013e191c4504d7b865a27ca6adc10d1a062db455880f107dd353e08280ef026912161e2886a870f26f44f3838712e50f1640584850789326e5c084ef0816326a69bc4a508793436608898c86530cb41944d03821a04d409980b5135d33be055859298af154462b44d58d52283a25cc5f31409031625c80c509a9097612e8cc9931e0cb45094ca583f608dc16182d1013d316e5088d5d12752e0e0848063059608fc120830b004e12944e1477b89620fdc3bd8b7a95bb03bc4154ad781d63292550c53715ae2da21c3c3870816222440989aa94ef001402b8791058607f451dc215046d266e36f870284bb0974432c98510a30cb44fe43c594b6266a130c82910e9097653b825d04c215342a98983021a143c20b84e484c309744c6872114ee262413080fb021a26044c1898d09ce300c405886b10c9098612e898d14ee26241e288ed04c221444c0499b901628b426886b70d761c1456e85d890a3260c4c6872109ce14dc07584b1098a2884436886484c309844c043c584ba260412e898d0e4229dc4c48b0109ce09844c1851300c621944358a5b10a20e04550830d042a0f12432c6d90bde261a1e2c89f0f22212407783c490a3018c44f8c1d1666256c4c58ae50c321e4457b82cb013e28ec54842618e4229dc4c484e70a1e25ec2fd86d910d621b452d8a2115d609823c8c05701e20f161d6812f036a027a130ca770a1e105c58084e70e0a308c36f895b04c223b429b8d8284c3351c5728b5d075e027c55883ad04c2219212ec25d065a279a1d6c05d037e04ba1c6c38116b90e0e0da83c484c303c462d425d8e522c0453b84e71706018c1c180fb008a0414084812502520cb45058a6f0aa6098459288fd1016203c4118885070e25cc1ba838d013e08541d6834d04b60a6412e885d046e2a744cd438d8aa622dc4d289d50e5202843c88a0f166630e43a9838c8f23018c30c82cb10f629944288240871b1b6c36e838c87072c045c180630e52139c1968a6f0aa6098447e83130f2208441c14bcb97fa2f2c1864c238d6e308a5c1ca7716023324289810d082e139c1888381065a23f45c18ac18a6e06b43948a690d6e2b02664c513021a332407780f106260844676c32d10b93326289841718b532761968a0a98b704346a3831106261e44153812f00ba353c04f4c078b620fdc64e85c69603301c580422587ee0892611cb830e09301e1968c1097db0eb418682a10699010e0218d7c97bb15040bd4bd38aa6300a5ddc981171b14dc0758bd296c3260c2a982191016296c5b086b716fb33842694a7796fa26144c78a77171a1c8468189830aa6086427383131a8e354407d812b19c6262c4c08c031016261c4358b94977325ec3028986976b21ac36c4b6184322d8455344938356124a5c6ca7718222df61968a769357154c66442ed88fe26aa080c2ed02012d7e2ba84e493470fdc5498a2103de171c59b89a30b6616d45dd4b3787ee2a4c5108bed16c529de5808a7713192cbe10c86150bcd) (q (ReplayFast.packedGroup 6 0x1c1c1458cc0801b084400641178322045a661c337120e0ce44644337866e0cd619a88c099732abc4b64b818396207c0b243538d8e102c2fd85d883f32e041a941d583aa07e2652c2191a01326e0f9811e992307dc67d4c47842a0edc18b492d8a6a14bc260892c880331f42004a3f947e027a612c05503fa00da611c3fd0f6d2d562528b549837273c05a823e980f07cc5b54be38a6a33e25f0c2e705d224f25ecc9430c82280a5ccc19307752e460308438856f0ec418741e383c6081c15b416b8a6e05aa5c6c55b19421c9a5c3c6290c5609fa533c52914cd2e0e3258be097032ea438a492d92ba171a179c2f3048e2c7a0bfc17f02f601f44964b4d84aa20aa59bc60509ea1b62590c6190d512c56196802495ff084442e4371926a09541b8882a95df1394528852a804b0cac0124ae3803632d256bc61905962992566c1bb1a112a8e01a83ec804b279c00d80249333191466140418bf617bc4db403f808200fc2ec43e587ca0fac4cc85ff0b8d297629b8a5c85530fec31b82a891cf0dd41b988e68d63357450242f989621ac206ec22f05f1008606e802087130ae41c44a8b89ee2cda44fc5f1180d18ce00d889e889b1b4422646278c66189a3fcc4e917191fa627487e88f93185c3e4446d88d611b437946b18d621fe24d1cb8315dd0fe630489a285f3086417c402187f20082541c5ed173129e66a38d8293571ac4611477b89d61dea4d3c71f1b250d46365835092cb1cc457f495d87d6257244fc4e915ad226e3688c9a800b0014623487d9a8e2b32226c5f10899189e3708626902317b46b34791800a1e423f4c6cd135500360068ca48f93143c571479b8da21fa23c0c73b15451dbe1b98d4e8e4f1b4440842ed80820bb2391c061162917163688b8086e30dc42e246fd8a06047237cc1c919211bde2bd8be289af0a8426b46c18bfe236a022c0450226027a33dc0fb175517e62588a8b0ffe102c4058b91170d156e2758a8a888b00440058b4c878b0f941f585c08717131435d85d4871317e460d42f9842a08ac027c6a90d56190433a402180e207d402780211849052630c82cb05d6085411c410f821e052406842eb8c320b2c68f809e82031fdc6b1402582021c8c01282b58632255a012c1010e4e1c8c50788b911c228c41948025056a0bac288806314890bae194821911720c4c0868105021210541e242b5843222e41898d510246338a012ca3102021c8c3938329141e238401282eb137a0ad450242eb8a22018c53c8135021a106215ac1010e46282c2d88a3111c2106c6cf83f705d6105c18082f90b8e20bc513880b056a35ec2868b6c856b12c440886f90d8100960698a3102021c8c3938329141e22e44708a0505d626f428880630c3212840128cff056a2a42175c1010e46282c2d888e10836367c20b82eb16da35ec205855b09d62a2c37b8cb90ffd0bae2d881010e46238451884e70a1a35ec2058a8b0ffe202c51688110df6174a154c89b099104060808319113d042e085813682030cb4080426b84d6273c09b412b80ba04e2080c3291b0e0e2451886f5020208646a3812b137a144430b806315060c4c11f810905960bac15486731b2a027c2258cdb09462f62175c219009104ae5188d470432106c0958313021a04140848d7b082a13ac50283c5141e18041c582eb0d6a1b7c4b98d61159a259402e8afd02721f2449c43c58c2a338c6c5805719d904ae20d8a311a8e0864273850d1af610545978a05141e18041c5880b05d61b7c4b98313159a03ec082812b164a2bf437e8939057618e46a48d708717281430083f70962275445b89a504321ffc4178a8b09862eec18080ed16d6171c43e876e85d7296c6c7870282030ca46c38389020226f40318a310a22282c45c82eb021a04140848d7b083228142588a79141e0e2c36f89731ac211141088ca51a6e24e21c5c5ed0ca216c445c8a391106221c54987950fd635741748b21127225cc57e8acc85d722e41898137042a2592080cd870836105c5058d9f1b322db46bd84eb08160f142758a050652088c08087ff105e19ea080c5b1081612c41838a2d14b60b6408089a707160bac3c0879b041d0f166cd86b5145a36441e24d9f941636762f88a049b3328c46c3850d1af6139c6cc8d9b8ffe20bc502867b8b620fdc33d8a8a9b33102c4058bab01f628145c3ca2d170e269a2adc4eb07ee3662080c4b1060e202c1e282d91756156c0804d998dd20c0417b88609b2f123421b4d958a22259409981390212010a6c9ca39181e2fca6c8c6fd0ba529e630c8a78992b14345ff4bfd89fa1b621f3c3e707d6174a408c4b109d632621c4c389113e0e046c3830f07020ca45ae8d7b17fa28c410282110432085420c8445065a282c4de881101a61fa450248118432282c20584eb17fa08544b28211040a325442e8057025e03ec5d588110fd6269c50247e98be21fa2222c965065214440318d09027204dc04f80cb094611146764d87865a238264ac10506212fc664a845517e1306e0f6863917312fd625884ed098900960128033183528c637a83c31969044608884e088ef090c13842a588ee11e45fa82a51461360e6a882cb046d038624880e09afb1f2c404441f883e10942fd841085230a442ea47fb8c92242a3b6c76d0ff532d665a81651aeb23246adc333131912ee25d82d89aaf) (ReplayFast.packedGroup 6 0x6c0488a090e561b6443a882908bf16442a6831f166a254a053c4910a6213bc2a985390b26124c0d28c6719f21a22047c81f02522a6a023c0911412282c6c18047141a282c047832d13120de404dc6d31a6d011e4f18a0b09f2034c00d809114121cac36c8875105215ec37a8cb5008e154c4f780a70136165429b88f9140206bc57d891b06660c7c46e8953021a03bc0788d8e835f006c36c886d1526288418f8b6512a60fdc19889b912360ccc46e81c1178d026e00d857b0dea32d4505809114121cac4f184f90db2026c023855313de034c4368a21186a2a4c4358a5b139a267445784950afa24a40d7896f18861e943ae8a0103a7324461b41af863e254c3d48d9e814f282c19989e3141613e400d809114121cac36c886d1442034c023857f099624a42c1809b0af628c461a88730ffa21ac52d808f139a267445788dd035e23e45a680f101de25bc4158c4303a606c40538af10d122804310845f184506be4f18a0b09f2034c00d809114121cac36c886d1442011c2bf84cb1712068c04d857b0dea32d461a88730ffa21ac52d808f03560cc400d857b146209a40488a090e5627344ce88af12360de444083810e06195463387af08be2bc2023c09b003615ec37a8cb513c6282c27c80d30122282439586d910da288461a88730ffa21d4414886b14b6023c4e6899d115e1d4c02381a30b0e06bc46e833112362b040d588f89583006c1bb8b4d12de1b7c38283811101161e633870119f22e242c38688808f02445048a0b0e56278c27c801b0db221d44148753013615ec37a8cb501a621b45108c3510d6296c4e6899d115e16442c98537092a23e45608c670e021b7c660896f072a254c19880471235026e00d89e3141613e40488a090e561b6443a882910d6296c0478c310aae25bc04d88f9169a367a04dc5371b29023e4f18a0b09f20244504872b01a6006c4e6899d126a026c6d886d910d621b443a880b14b628844148c351b5225bc2828737141a36d4642833311ba023c2ab87531b561f7436d8c449b571f7c20787e91b5d023e457899d139a0244504833311ba13e400d872b0db221b45108c3510e61ff443a882910d6296c0478dab0aa636ba6d5c7531b6d023e0478daa9b6f319c67c86829b6b18e45004c8581222824248836f09f2006c39586d910da288461a88730ffa21d441489cd133a22bc3458681055e0ac415e8c850aae293c0d183d7073634da642c64f190a14d46334da993c6282c27c80d3012228243958da9126936c650580911b06282204dca0b012228246c189351416141404d8dad8662246a04dc01b14160244504872b13c613e436c8dad12de22c46d8809b01e536ce0f98a009b6321b451088b1013623e43fc8daf93de0c7c3d489529b5b278c50584f90122282439580d31b5136ae15e8af09767143c5d94da986ba0ba400d8a01142a07cc36c8a1d0609369e1f083db05aa234a5a6c0ef01e22d326d2c39b0fed28fe1bb88d315e628fa048c0911b47246c1988a0a9b430f6c6d083e095ab234c56a4da185c2234a6cfc33311b9361e69b8a0a8123282c0488d37863e254a3afc9c70ebd33c61bd8cf09a57361c4b7409181222bd646e833314152b7625280950c321aa46958b54812332744c482dd003622c46d083a713ae0e8c1d28b8100ba02444dc861901aa21ec56b8da315e9024664e89891b420e9c506839b12de1b7c56e88f906be0ba445889d701420e0433b801b139a22bc69b85eb14161c8428186d910d61f1452d833f051e327c04887029a6f2b7447c8c9d131236841cd896f06be0ba445889d700ba006c1d383a317020b7450086771a6e08fc185812f01a60c143dd88071b3d368664e89890daa28346d28da1141536964588c9d13120b740318619143e207c3a083de9b4709dc01682008dab1cec36a4da1940226e430286fd15ba23e400d87210db221b45108d9f96d2278a6c3c36f1a5d2b7664e898905ba006c0e0836d183225bc50686df15ba17ac50586190e42105c4dc86fd0db221ac52d8abf00360e041d18aa70e0a27bc2a6810d1aaa2ac46c34add993a262416e88b11b3e287c532823f1b42275c18586f90f222b726d0cc9d13120b7455f4d9f993a262416e88b100ba275c55fc37b157d0db61b6839b157d366e17483449b3313e44f14a638dbe298a67dccfb0c4936560d285909b270f841ed8d91874a2ada6c7cab11055361e3c8882a86e3053c1b84d838cee28525a2c6130cba1a9211ec0630c2e08f223ac6051319059600d84dd168a15b40b2419b8a52066a017c02f08ea101a6b8c01b05d21b7c16c44e3820e138a5a1c3e107b2072446948ad8dbe0d0458f813d027e22b2034ccfd00d128be4eb83de823f1714517811e82ff053c0bf494992922d0a6b3c1ff03b201223fdc7fb124d118631e827308c2172a12ec6cd1016296c12e4c718dbe31c26b1c715054618b2536c62f14d91fee32187fa9a9f136420a4d3783c207cc53f8240984f309c2ad4aa5954a0c1215fc0cd069d0ace15f82b314bd347e25286a89a03098c0ef4c9f87260d040c587048e93340464f874884df09bc3444d1b854e08da680c5631a3533fe1a482a304bd133e549886d105e296c516871f19a230e426786d8851f0e4419f828f0e051a6e18288330d7a1a6a67dc8350ab5324e5168a5b182e324c51c4cf98e02))) (q (q (ReplayFast.packedGroup 6 0x11a2f1c669008d178632e80468433086402345dd8bba011a2dec615008d166e30b80468b27173430e45878c26011a22bc5cd08ad15fe2e686708443173411045718bd2011a29cc5e5008d14162f18046895b179c02344998bc2011a249c5cd0cdd11be2e68a1488bf198c02344198b9a106220bc5cd0ce90e7e2e6861a86e3173420b42f59436011a145c46f0959033618f8d47112d0246066819a808f32744c48af5008e27e404889351a26368a048c09113c603ac47c83710e3a011c4fc8af5193a26240e688b106f6282c18f833107c20f6c4a98d911235024650582f513de278c50081f306e21c7464e898915ea011c4fc828b08be1de44dc855b1b5a20241cf82dd0f7a0244182445f808e27e450082f5051627bc4f181f306e21c7464e89890a5a151c5fa88f910120cc41b387bd12360c1416e809085170bd44f789e3140207cc13483710e3a011c4fc8af5193a26240e688b114121c7c5068cfb13720a2c2a3831f0662254c48d8d9302da288c2cd428b808e27e457a851106e2282438f8a0d0e3a32744c481cd116212644a4828b075219ac5bf42f595ea011c4fc850d06e21c7464e8989039a117c17a84930b5a128420b8c951a6d124e1b8871d008e27e457a8c9d13120734458856912fe0f7a17ac45f09261bd457a804713f2143413483710e3a32744c481cd11620bd42b4897f0a0a02542538a73009e150c2a38539181a187229cc87b02620232282cc9d131222c428242f586e21c7402389f915ea32744c488b105ea14164eb8d3689272bd402389f90a1a0dc438e8c9d131222c4506856716060bd44e3445f95ea011c4fc837114121c7c50686af1a6d0dc61b88a0a889f07cc67d4371889e011c4fc8c9d13121d0c1b88af5039a22c418f833112a6246c6c98a9708be2adc1e481091a2a2b3222fc3df13ae017468c444f9416011c4fc844f0a7e32744c4874306e22bd40e6813302720c7c198845f12a6246c2d6810d0212026c2bc444f889e282a22fc04713f232744c4874306e22bd40e688b1063e0cc4099813912a6246c08480b913ae2adc1ef444f808e27e464e898915ea113c22f89351a2636b222fca1513c6124c18f83311526254c48d886d08bd113e1b8804713f232744c48af5039a29cc3a188b1094e113c18f8a2f12a5124e50081f313c60dc402389f915ea32744c481cd1412189419889b90272018c48d4487833e01a222fcaf5193a262400d88b10db22ff427689b9050e27ba227ca0b193a262416e8dac86e3282c1b88dad193a262402389f90e860e7e57a8c9d13120d5402389f9039a22c41f083db156e0b3c1cf893506ba25ba1b8c04713f22bd4505833112360c7c4a989e30a1a27bc28889b9193a26240e688b10e860bec4b782e9152e23e40758371060a1eec4038cf714010dc602389f915ea282c18f8953116232744c481cd0ae236cc49a42fb86de2d0c1ed82db11a50bd60e58b38851711543a44257855619d2048c2e705d234ac4a9404795ea361c4588a0b065a2624198891b04ae26e41438047012215ec1458a0d074e1b4c39b816d0e2a30241bd8573013234ec338428b941622c419689890662246c12b89b9050e27bc2a9828b01f6278c278809114121cac00d8c03101621ac50a86d8851722c4505832d13120cc448d828713de154c27880630122282439580470a5a006c56d8a9b12de207c36f812f01a6278c5fa87ff1006288452d882710da1c042c686790db10a1e031810d17662a6c40f425794160cb44c4809114121cac023852d0036106c24885030c16105c36c8875105216342a6816d141a154c22789ee82db0e9c0b641af86f222443c7881e82ff0e6c1a64047808e282a04dc05d1b11011e6cc89e300360244504872b142a1b644368a931442280414580470a6a0aa2023ca010122285414388f91412026c14581af03d207dc00d872b0db221b45108c35152627344ce88af008e25845dd8c8e808f0a1c47c801b0af61bd465a837b03c228040f9893515f6246c1678b5303d207dc435804711620fdc2df85bd1372095c3218b7f02fe25bc6b883330962237417d89ee84af0a1c47c801b0af61bd465a837b10e61ff44358a5b10da024450a8a090e5627344ce88b1115e28f413e8a3f048625bc36f8c4318620bd4466825685f70704031850f027106be00d809114121cac36c886d144230d42bd86f5196a2a4c435880b139a26745b28c4107ee1f7c20781af0fd227ba145c0911412280450a828711f2026c00d857b0dea32d41bd872b0db221b45498a2110d61f1402389cd116222bc07280db01da23740e0817b030204ec624828b097e24b426183fb12ba170c6b8863912de24d45cd8a3e851704ec500830303e62bec17d8935123602040428d8106e20e04243896e8137283414388f90a0a0dec04d4287812228545008a090e56011c00d89e309f214dc19680eb0db226244368a21152624a45fa8b69186a0aa44f789b9051628346cf8091142a1cdc00d8a090e561b6443a882910da2a4c287845f0a1e28040488a09139a267445888af034606940d581d3050e1d7c02f813883a71d740e98a5e851713e4075853700360244504872b0db221b45108b6913722fd44f78a93055230d45c488730ffa21ac52d89cd133a22bc19988dd0a1e124c0d281ab0b0e319c2c186890e061a0414586308927) (ReplayFast.packedGroup 6 0xccc18f832d11a2251c4be84f315991cb6241890f13aa120400d857b0e5e1bd4571872d13a20b7419988d1063e2b344a3472d8e42140c23f847d0c161b6443a87ed0e591cbe4ec89c113aa140c241890f08fe11f400d89c90c0a0fdc20e87ed10ea1b6418f872b0e5e0ccc4a389d112fa1b54468472d883a27041fb89c889070cc44ea448193aa12042d889c889031204241801b139217bc57d883f110a1cb44e8896306620ccc18f832d121e23444a3897d05ba1b544ec87010e822b74597496392c62cd6196897c92c71c7439689d1003627242f78afb107e2214240848306620ccc18f890f11a2251c16e86d513b21c8456e812712c6073436f83df07021c2a396c01b139217bc57d883d15263574199892b11a22cd438f872d0e5627644be812706f2344c3698bc0966b006c4e485ef15f60ccc468883d15263574495883f110a120418f832d128e25f40d7837912c61b4c4ec86df18712cbe36f8962961b1cac2818bf296070b745c94afb88fe120c2e94af586662bb619688c8947f0dac51f4ae985a20b0c04f4ad5903e08545ab8a9a959b2b6c17a475f95d21d7a554c10515a5285e30c8d2284cf099c13f46ad8d5a1ad468886d8825707240954a0997e205fa4ffc59b13fb018c33a49fb84322d2c4fbc9cf116127ae238846b087d277e574809e936b07b4312498595da25ae0dc897e929f104c271493388be1c4a29cc5bd0a71245e2f0862c91eb16f43a082dd0c82178435246fb8df61b6246cc2f3115922f602e813690cf207c09b48518cee219c1a6412793fa049c1968984869b117c2de87150e261a946c681a107660a744e583ba824f27f41998126822b04541a3c19d03220f7214cc8d3069d07461b7839b069a080c0668d2f05322822093c34713fa236445e891703a227ec0938a0b11ea253c27983a502120c3456589ff17be214247ac31f13f9049e4fe893315ba25ac1748cf111ea2b544ef80eb13fa07444fd83c3142e049c1ef8381074e27fc5ef8acd132b1b7c4d341278036207c54d821501f60434093823f046e27ac2f581e109620c143d987b5101621b426986d90a9a05b45ef41d193be0b746788995063e253c0e88aa90f9e29041ef88b11796027c047810d024e08544f58a1f046e18640f089f70dd226d2554c2dd15da2b744b582e919e223d407589cf00ba0bd449a89b513ee16c41fb8aa895db0e341ec83a3103d2b761b78a2283a317ac0e889b50bf619d456dc8b100ba273a0e8c2dd00c6074450f8935103e2b5e4e783de942f285c1438bea95ab0d541af8a2312d5265649986d5874e1b5245ec33113f90e361ed83e105c2273a1a3c9fd06620e32001c2e901da03ac06d8003117a0d1a1c6c9fd122e0e3419988d8871b27f41c68933863e253a428cad715a90e364fe871d10a226144ca8c53159a2b544368a9310d6296c4ef838d13d612c44fb85b11aba35c449981af12d52b661e7831514152b5e4358a2d040a305c4fb438d8f5225ac1c68bbc95ab277c5f98a1717d60c7c143894e959b26144ef89fd00360c7c4a7821d0432072402e83130cea04342cd89eb0a2627dc4da8b3702720fdc640886c958b0f5c1a7814b14152b0e10c823c95831e4455bc109013d2aa61aa837916de2a92551c35f06092a7e5dd80ed12b92a6620586d11756353453d4a97901628b463c429b87b60a6c0c880bb013d29d618d891c947f28fc51181b913b529ce16d8bb0948b207c5d888d3110103360668d929487033454b42fb819a0bea143c0cd050d06be06681ae811f03340474a3f819a369a51ec0cd1b4128de0668ad48ebf03343af4a31819a2e021c1c0cd070528be0668aa2944703345a14a1b819a306a135c0cd04d528560668ad685d703341754149819a0522279c0cd09e5207e066881e88cf033423347c9819a1f22506c0cd19bd19d606686749417033455b4781819a1e02504c0cd153d28060668a9893f3033456241d1819a0742318c0cd0c6127be0668a42896f033425b421d819a0872165c0cd0595278e0668a3682af03340ab49db819a276a1f6c0cd07d91146066845093af03345544453819a114a223c0cd088d22460668890939f03344eb49cd819a273a4e5c0cd13950ece06683b2938f03344e349c3819a270a163c0cd058d1fc606687f092ff03344bf49b9819a2d3a488c0cd1221234e06688d2813f033404f499d8536087a456c36111592626109853892df24fc4748cdd12a9254e2ab81870b2125265b6810d0a1a2d7a45cc619094a2e422e6c66707521c62066c0cd1171095e2e68256926b173456e4047968a011a48dcd67008d08f611e804691f32b6402348dd994a011a466cb47008d09ae1358046809f173402748b196ee011a11dc23b008d22be5978046912f342c02344f389e6011a415c5cd17c91e263c480468f93338c023478f8b9a32223bccb5b008d1d2665580468e13362c02346af8f92011a33cc709008d19d665f804680930124023467195da011a337cb0d008d19b65d280468cd32b0c02346659a2e011a0e8c1d1008d198e2e68cb68cbb2cfc0234631948a011a310ca75008d187667980468c3733ac02344b7896e011a30bcc2b008d087610e80468c2b31cc02346139746011a2f4cb41008d085e10b80468bbf177c02342138426011a10dc21b008d104e20980468bcf199402345e58cda)) (q (ReplayFast.packedGroup 6 0xb40fe8871027212342738c850c9619cc225845509522d442cf81791342325464786d910d621cc52d87fd0d022494503899b12d9249600d8c890c721c0c36f8924991f26f46478a04992b31e4644871f137a323e4f989e71272321c47e4c8991fe26fc4fa89e91276321e0758cfa934322cc4d089bb12e2280c50789f11422279449b88fb05d233dc6be847e990b08640244c79940a1c7c5034bf788a619cc0244a6b89e62b344ff89bb141e27c427a8c78814f361400d8a6b0db221ac436887510e6202c52d8a21152620a43fe83e5014e2fdc47f40a79b0a321445388f11362029c4ee4c8597a623cc4d98b6913d929ae6c28a1311fa26f44b989e713e61b7c2a98537092229aa640cc810e561c945094c81941e1c845084c7b846e2b5402e8ad698f32f5c63c86d910d6296c10c8c1b12e227444588381074e284436f87030c96012263cc6c50d8e086442789f098e7140c27889bb050e27c25ccc1cb0376027a1bfc26906fd27564ea85a907671c4c38b89cb07660aac5cc4c718396128c0934c65894616ba62cc2130905314e28684e0988b16ac2d484a10a2d3106224849d0b5606842bc4bfb8a222fea37fc0a903621642311ca5b0c46103c64587df0db61f72311c6ff05b21744311840f0fc21fd2164c2c9103d30f60bd802b02f902a605485908ba3296c40585530d76134435a85d1191530be48288c712b625c447582dd0e8233c2054c0a90b1930ae3a281cd07bd2dde3a180cd16ee06f450583d898530b74614874507b130a63a28b769847140c36c426189ee09824b2c1f312c9306e10c81a882a30a640a8809e980f0fec3db4bf18942070c28885ae97df0cc45094beb8c26027a5f2c063137d2f7e4e78bd11401168e3a285a2978f1864250843e974b2ecc086872d135d2b4610b8ad0973718f431a8b9a974713f430283f70b8234f42e58c7b0d7616d400e80d909861d5c299853b08852e6e0f387b6875b28845498c86821f041407783ad021e027a5c8c0f101de206a5c0c109025d28c64bf83c914612dfe0de8569024d2ca616f89348cd70a743354a2b8c320b74594432789ea1c842a9832687d30fa426941b3836628aa5bbc9cf039e03325b7c7c508fd2d7e09f81410f6d2d6e142827d015e2d260c98b488a17142c2d242c7858e1a9a5abc1bd039e027a380cc0f0e0128de1b78d270a9633d451b4b53894210f25a7c4a7024d168e25385a315ad2d3625386a696930a8c04f49ad8c3226b2426c84d0abd27f608681cd026e25f602f89cf16b915d62948574805312842c3850b082618fc4fe85af087a2f14014463f8e8a073c0de897c88b7116c31f4b478ea21d7246cc725196511fe23f88d8953f11fc54f40a788fe029a0e9c47f03a52d1623f8c3c856711fc1594b4388fe33e2456c47f115914f623f853c925b11fc49647b788fe1eda5a0c47f1981257623f895c873311fc1cc41b188fe06c217cc47f05f11ebe23f87ae962f11fc58b4a6188fe298203ac47f00e90fa623f83e8967f11fc6324af188fe2bc259cc47f18b1297e23f8a5e8e9711fc3a54b3788fe310259ac47f185d1f7623f87dc888711fc221475988fe1d623bac47f0ee91d8e23f87628feb11fc3fa475d88fe1d72515c47f14552cbe66989e696072d741d2894895f712742d749c18e86270222ecc51096211745f74ae3839e273a539c8e9130b03ac4a542e581320b922c1cb15121515764c2838c8a43128c21b451f87b60f841d289da81d311fc0d581a50b0629cc3ac875d1042157428f8c350a420d1407480d91a6929ce32982b10d11298e0de809e946315ac38c49fd8826142c21a49d9894e271a4eac5a9017a16924e4c56718ed27062a186f2935b12843554469887a10ec234800a92fb027c4bf85e70d51258e28881cd0b5d23661b088d88bf31b442fc43278d960c9a267c5ed099d0a3e36f828e88fb1b7c64f43f988fa0fe23e0c6cd0f81253e3688c98928f18e460341f9876207e2454c731115124ae30c8b02921f143c4a748d1839229ca367c6cf18e11e3e3678a628b9b1cec2e6472d812a28c22d6c7410e5915ee365878e8a2715ec28945198af6146228ac57b0a29152e2bd854a895715ec25544af8af612ba254c57b095115d62bd85748ae715ec2b945778af615da093c5ad024d169e2d381268b5716ac09345a98b52049a2d2c5a5024d16be2d781268397072c09341cf839e049a0ddc1bb024d06f60de81268ac31584093453f8a7e049a0e6c1cd024d143628681268a17142c09345118a22049a2cfc59f024d168e2d18126894f129c09345a18b42049a251c4a3024d128625081268b3b167409345998b32049a2b4c569024d15ae2b581268acb159409345638ac6049a2b3c567024d127624e81268a8b151409345438a86049a39cc739024d070e0e181268a8f151c09345978b2e049a3a2c745024d1cfe39f81268e6b1cd4093473d8e7a049a0e3c1c7024d1d0e3a1812688ff275423f8331121d1cbe2f08b488e5b1ccc39f8ae289030dbc3a082dd144511fe4ea8b3513aa11fc240847d135a166c4ea89fd063e251a241c413095911fe19988d088fb275423f847d0906243c39681270e5e182c4b1897d138213f44ec88d11a2624ac57d89c9180e0fdc6144afb8c7227224ecc33313a9274610c884e92c70cb44ea472f93a2120c48789d50902) (ReplayFast.packedGroup 6 0xfae1ea825d117a03344ff8211133608c409b812f01aa0b741ef89cf0a1a168c3a78bb100560faa128c57b06e2034c27387210a2609444f08bfd06f621ac43688f70bb7296c510853713561312128c5b10db221ac4368a5b144226ac3be8d7112cd06ce069835513ce26f44b98a050b620fdc1748aa503e60de449c40d5917a266c118812f01a627fc10283d508aa035434f86b304a206cc4de83538f362812128c9bf0f36281a0d9c25114aa22f44cd80d50d3e0c441cd835312e206cc4dd43eb915a0de40464353959a094652a825d117a03344ff899b046204bc09b80d506220f244e78211042a1e440b980ef11a2168c00a41b393fe08143598455117a266c118812f01a61e6c47b86df08aa27fc102899b117a08c409b84e704ba033409780d506220f2412085eb0d6612c42ed878b0f8e034c52a89cf01420e041aa83c302360d4c35e83eb0b7216dc5668b1f0682050409e81b3048a0de449b41b391661dd43b18c610f461e4c29d81b304a1176e20586d1101e20fc52b894f0df6176a566c23104ba22f406683d5133604bc09b80d506220f244e784cd0b462ec401589e313270234456c47918810d4e25886d106a620f417487948d6708c412e88bd019a11541ea89ff133604bc06a869f06220f2412085eb139e02841cd8381042208141aa89b113d2264c45386b312ce23c44f082e90b621714422883d13c61f2c549892f08460bcc4564a55917a266c06a869f04620974066845506220f241208677073d2686328871f134e24d636c86b514a908c64ff88bd04ba01741188ad68d3f018c288813681ab1154368899b04ba22f406683d50d3e2b34031813709ce03541ef82dd142232044f284b106f60bec47d897113421fe206ac6d10702273c1cd83c9126a03545088a0f190225c42f58ad58db2303c60e4acd899a266c45e8acd139e01742898136959b0c444cdc9ff042a09744cd49ff84ba22f40668c7b14160f2418a499b82120c2c3e7809e8d3f22f41ea825d08aa266c63d83df040a08444e7830b0d3e1be427883509337097445e80cd05b60f244e143518bea19dc64086d10db221ac4368a2113fe154c1a848bd85922b52391c72307bd1a7e22a83d51426281464189e687ab09746c483a70f9d097639b869f14261d0c1ea899b0422085455b881f117a1a7c4f9871d08aa154c3a089e7049e283c1c388fd17ce1fe44de87ff00c6331412e47239a12282a34fc3d51336085440f88bd0d3e1c8c39b89f4917b043445e8bde8e471a7c3918acd0e6e26fa566c3d51336085455b881f0d3e1c8c56681230212282c12085eb06160f5c04f810508aa08441028a170e6e133420c881b006627a421b84ed15b6128a566cab917ca04da391c45507aa266c10a881f040a1c7439180fb15991c8e27a840b0bf61b14587469f88aa1b141ea899b042a2adc102871d0d3e1c8c07d81090246282c12085eb15b2102c27a8b0f952e2ed256cc3d51336085455b87230246042450582410bd6207c18583d7013e041422a869f099a106437a8211040a2b644d88847142e00cc21b84a309e22b6a56cc0fb0d8a1c7427686d910d6202c5e987428e470f544cd8215103e2b3234fc6f50d3e0f544cd8215156e207c108820508aa2b6409b8d09020a04341858a0b013e10644d9884107ae348c39180330bd6277421b84a309f22b6a56cc06300ba2f7c4d9469f87aa266c10a881f0d3e2b3648d81368d3f115420d83d51336085455b881f04220414084810d0246282c04f8841048200ac438869f073d2ade40f812b156e04ca4cdcad9046e246e02e85d1939e270a1eac91b00c60f5456c823687ab0f5448d89e714de1154143882b0a22018c04784e7040a08542e880fb02120bac5078a05161e35ba2e8c21109621c7422a8ab9025e284c12788fd0ff21ffc2e88d711a49246e22a891b139e0f3c02e899a87ab0f543a1492593e227d45de896887ab2b343a08455124a0f5404783d7139e01741cf8240924b249416e8a16924b2494566c2db079e270a4d0c6df05d21ffc2e882d8924b0a1c03183d508aa1b1404784e70e3a0f0c08d822307ae348c11b8381139e0e9c1cd830b0bd6081410886f90db221ac4368a2d14b6288449289ff13422ccc60e8161185d27fe4f48b91159924964f889ff13e90f5622a84e707aa0f345ae892500c614446918a17046e17ac102873715b71b1438e837b0db221ac4368a2114d627d44f48acd8ff223fa535ca2d134227c44ffcc1713d926862a9835113ca1fe447d499b84821d041cf4925879a246e5ae85130e8513ce27988f691d730ac288839e90df0324475467586ba352a279c2870a221fe44f64455843213cc22a8adb046d115656d821d0392024c04a80a10cea17ac0f084f3159a0864458884f07020e9c49281fb1236192c33984550af213cc5668c1b13fe266c43789bb12e2280c50789f114d6279449b82e90e3a0d7467889a111f603b45678cf6933736144cd86ef16ed21be642801b10de31e450989bf13d224ec36c88310c49321638e8cf1192931e65fb89bd13ce24e4647863919e235e43a14bf78db221ac52d87030d5a1b7c687499b89ce36143a185a890df28144f08a0712da26dc63c8bfd0dbe21ba492c219109e22c41d3801b062604141c0821d0392025405086750bd607842798acd183627fc5fb80170062))))) (q (q (q (ReplayFast.packedGroup 6 0x139c1a843eb8d8a0faa1a8c71d01aa081407481e108aa1d040ec871d08aa03a436287410e8611bc4d085da851f0c441e68215103e278c1f980d5006208ac1178a9083b3284447f897509ea2fca09ec74307bd00be0178a1f103e07642d08847018604141f981371572034c07788f1027a0d44186413d93d2139c453845501d21b1406a81e10702273c1cd80a112ce0ba408086df06be1ecc3da89a70f8a296c43689e50682050409e85d10e423074381828f0db2173c25d875c8ba314340b9435181aa08ac10284e7157203a422a8b5d07be27743a183510e8227922d0c02f143e207c07480d508aa00d4018802d07e62adc084810d1416027c20c823f10e20c2c3e785a10a2622e42e841d981aa07645328a0b062b0e9418a45f788a203a438e872107aa206a2edc45501d21b1406a81e118e625c447d86d909eb287408044cf8d8a18e4328893109e22fda217ca0713da280c4b684f11329097664086c5105e2a4c52d886d04ba2492143c2e90ce908ce43b886d0f7a2a4c5578cb9020223da017c45501aa03a411982870c32174411789dd13ca278427a81cd0d3e14442678109085e00bc20388d1089211c46c485a78af2169a27ac0e901aa078422a872b09ea21ac4368a5b15262cac31c892f035e07ec1bc8967108e1b4c08289e91ad60c32267c45501aa03a411982870c32174420c85eb03c2073434f8511020a10dc42384a303f6362426789e88ba300c40fe89dd13ca27844978d5d152621b427a81cd17f513d61c3872b1729133e20c86c513ba27944f0892f0e3e194431c8d5d1066133c42c86ad0d02139c6cb423381aa08bc11980e908aa26c427a85d1006200b41cf83f30daa04344f489dd064e07346158139139e168c5d845d181aa03a4117823308aa211c0fd884f073e277436a89e9064e07346158745139e290c253899311a113d60748455020a2dc454d830d1572277440f8381073627a427a813712ce0c9c36f8173134e27921eac3a70e2e0f7c2b981cc871707346158745169e273a12ec4f10db108c654d886683671ffc3fc40e98366035450284550b6203a44de828713e6279c2588231049e07640fd892b1272283c6ae882f04ba0e9c1cd8a131ae225ca12ec1b313ce08c43fb824e846306cc0e08455140a03a44de828713e6018c1f98bfb0462273c1d3830b1696284c6418a0e846306cc07489bd00c60fcc0848a0b157d06ce06a8a0508aa16c407489bd050e27cc03181e111fa06cc4b989e7096203ac08087b30f7635c44038a130ff20e9c11841b381aa06cc12e885d03fa24e41cd88fd140a03a44de828713e6018c22a89e7179a0fcc1c583d50ff2284c40286d5144e357450743f39536207c09743d581d226f414389f313ce12c422a882b01f60e2c1c385530ff23284269438b80c608c60e68511046109761cd80d503b634820d9c0e9137a0a1c4f9806301aa078408289e71536207c34f812f01a603bc47e87f910121ef4692810185d22a8a074c0d503c2115420d8371036604343d48a9b01d22ac44b9881f026e04bc273850d01a600c44d288b713ce093c42e810111fa2ae45ef8d5507020e9400d82e906be14dc50980a11292153418286df0a361ecc3dd87c514b6201c1a0870b099604f432b865907e6297a0d9c0d503c211540d980fb04ba139c4f9882b140a0d4e4f3840b1756353413bc5b10be22e8212ec91b04ba07242e8425d8366042420d845504ba273c04f8231143e09dc1cf425d81aa04e401881b30212282c082841b08aa097413b885d073e299213bc139036604245058c1908aa034c4f98a130aa628145c689e684bb04e40d9810914160414118830b047e09746148745094e2bf42d781751819097620d839f08a908c63a1872283672a6c40f80e9026e2a6c40f80e9025e034c22a89f313ce06cc186820506a506ce4f981b313ce2a6c40f80e9025e2ae450980d308aa05cc507877b140905ce4e782db01aa2a6c40f80e9025e00c461487450b462ec413b8173132506ce20d851281d30354116805d139e0c3206ac0d501d227cc4cd88bd046204dc06a80e904a206cc09780d309ce27fc108820507aa11543d48bdf0a1a2d744b9857b1426279c507838519020e045de86510bee23f444188870a6e28843f5838a84a329bc4de40e98366266c45e8231026e139c4ff820508aa1b14074825104ba0a1c5ae89bb07020fae2fa89a084bb03a422a86c50366035445e899b046204dc27389ff040a27c42fa825c84a303a422a86c5036603544cd88bd046204dc27389ff040a17ec12889f104bb2bac4d0425188aa17ec07481b3117a266c118812f01a604dc27389ff040a0974066850d16ba0e041f5837b04a10fae36289a113c90946390841b06e217ec3628bfd134221ac43685db11f503a622a81b301aa22f44cd8231025e04dc27389ff04220974066835507aa27d445d89a914222e4447f82870f5214342fa89bf13d225d4248872b161a14dc174886b10da21d443987c5144220a43fe89e30b1a1654074893a836722f44cd8231025e034c12e80cd06aa0f5422a82dd07be285c120839b0bd606cc4df8975140e0ba42d889e907ee2a944f18cba836711541ea825d117a03344cd8231026e04bc16e8a1707be0e6c12085eb036615ec1b8838101a6139c1f5872104a2144c4d886d906f621ac43685db11dd) (q (ReplayFast.packedGroup 6 0x20f43de876514422a4c18281e103e607a40fb814900ee0aa4507402b84662db401d80c3139a08cc681812d006209042f58017109e086408689af037e028406982050326068c0ae800504ce10241b88149162a0cb450289a5116e279c50988fd141e16c400d8ad30a6e17644b98845107a0ba4143802a818700ec119810d026e018c02e884f042a0864061809e82bb00ec119810d0a1a213c10a821900fe26bc04f869f018706841b88bfe80ff01740e5813680772d74119402b8f7a1d945108a93060a0aa414740058466043433c8b5d02ba005411980050a1a01fc133810d1562030c42489810036263415680410702139c4bd80f111da00c4015805712ee227408d822307ee2da43ff880514421f14513886d14f62abc5868c230c5e07cc17b8721124e29fc4c7828504fe0dcc11b89cb0486256c10280a100760cf2002c0150466043455880c310920ab45ae800504320dc45b6403b827e00ea156c015130e015c5d9807f00661abc2878015130200c400d810d0b622d7402b8015000a27340c98205042a090450b809f0bd626344c581cb017a13e439584370db2102452940c3846601fc0698015003625dc44e8267021a2dc40778205043223b44c080c300c62ecc2878ba5034626bc2718ad30142072c204895b0a6e263427c89870bde16c42ec8845107a1ef43b28a2102022f8c0f981f7051f07a403b40c3802a08cc03f898101de23b45b88219042a08143cc80c312ee2274086811b044625ec1b88b6d09ca139c28681a1131a027c02080a10076261a0aec015130d00ee00d83f716d216c43ff8805144228b43d68a2710da175455785c108462c3459381f303d232443ab874d10961f8c3b4845b0076107a03fc10d1562005403f884916e21e6468182150432143c1b8810e80ff043402b812f00fe02544d7407f802a04343c888ed002a043402b8135130203ac287898d025e006c133884f16ba26bc10c89cd0e5a02bc0208ad312b60ba44c0897b130e16c41fb8aa503c207cc01b892700fe1012087cd030a1a043408780d11aaa0664294857515a60572133c267021a005400d828f12b62d745698d6106260ebc1c0898f0432027c02e872d13022e94097813706e225ec06984e70a1a2634394804117fa21ac4368a5b144226ac3be8986851f099c0868ab1002a0cec1ae8c2d124e08ac53b884884cf0d5c0868ab104ce2b84631822b14ee257a133c365021a2d741d78d61013e0174569801b0e5a04bc1338b1511fd099e0868ab1162a2e42132c269040101fe225847300fe099a12ec4150bd108ce00a82319af6260a115c84f042a043a0edc2c3147505d62d785471819035600a808f865a25ea017c0571a7d005648d822b109e08ac18a8a0b047e17ac074802f08aa1b1406a8015046203ec082808f09f205d40ed80310bee114442086d910d6202c5e9825d1035076e00a8139038203a4017808f046203ec1158315141608fc2f584550d8a03540f081db12561b5414789f511e627b44d9872101d60fdc61184810465076e00a812b0272070455b80d5046204140ba8a2f011e115420c822b062a282c11f839f086e12bc224844b088e056c0fe81db04bb1cdc1ea41db8746124c156826506de0a620bac08f002a115420c822b062a282c11f80d50012076c0ba861904ba2adc09583a31a8a0ab4249844b080e12bc21b425d84560c54505823f02ea186406a81fb01d200bc04784f9002a08c408280fb0bd6115436281e1179a1fdc1b68381074e09742178c811656316c36c84cf10d627c44058bd282eb03540ed80e9005e023c27c8015046203ec1158315141608fc2f584550d8a07841cf86d502ea1c7434886d910d621b44058a2115260c9c09c80d306a22eac5e9842a86a327b44cf89b2864f207c1e882ac82eb08ac18a8a0b047e035422a80e9073e1b54017808f002a08c408280fb0bd61b140f081750272070414789f511e627b44d9872101d60fdc61181d104650a3e147832707790a3e4df88ef17a6076665087f882eb33c45e6408f802a08ac18a8a0b047e11540e6808f073e1b541c58c2b0e8a15e429289cf094e16ba047c0d5002a073409c8231020a2f343a181cd02721c8c06689cf02ea319200ac22b011e31d400a408f811e08ac18a8a0b047e035422a800903f6076449586d50a2623ac2d18745139e2ec44568cf10119076606a81fb09ce08ac18a8a0b047e17ac07484550d8a0e7c28887f707020e9c1cd842f04ba320436c886b14b6249462d8c1d166625c200ac08f09ce08ac18a8a0b047e17ac074802f08aa1b1406a81e1002a00c40fe83f301f60a3c4e788eb07be0f5c289871d0c321b64435886d10162884549835106f607642798bd31aba24c20ecc71d0e6e0dbc1bd88ff01d607621a8c9f117a63132147c3510866144c0b9c4a7073d005604780d5002a1c744f18200802b210404784e704560c54505823f0bd603a401784550d8a035436c886b1016296c00a80fb024a2eac20587d117f608045e9881b0e6e278a00ac84108aa0c341c083a70736206c4af8c1d177a05cc00a422b851e0c2c06a822b042a207c1eb86e707bd0d460168870851f085440f8211040a03a406a845507e604dc069803109ce0c441c089cf074e0a3c066835101de2e4451783ef08a6114422383eb1606317c2e888b90a250d461cd83a70702) (ReplayFast.packedGroup 6 0x2841ac81e10576269405d8161153a16ac0a3830501a605e44f3838702762d4407681750a36205440687cb0f562a4c01d8b3507f617220a3c7310f661ee43ad880b0ffa1f4c34383c70b16329a05dc97305d224e44c6835903c223f44f38bcd01d62fec1828a490ff1026e49c8a05131a26f404d896513cd026e0f08c8f140a26f430089390c72263415d81cb0a8e16ac4f3848d14522daa041c07b123e03a44c680251426006426680831a8a04d404d8219047a31d420a80bb10b9026e5028019099a20ac49c80e9131a04d44b9835913ce12c40128a131b12017415d8125013504d6074898d004a284c5548aff056d049631c81f31aba20e43d58273106e201c41785b101422694174828705b2034c07680eb0dc62cd447e83fb08ca122c6bf40bb8e923402041c91f01d226340128a130106362204dc9bd0cee28141cf863919ce1132041c91f003201ec09a89bd00ae24e404d8219046e281405880830892279c202803701a6113a041c9e7000e024c48f80e9131a0094509809b04320adc0af8019099a01ec09a84150e92002c49c8a0500ae08dc05d89bd024a07cc64785450105049603d8939123e03a44b2898c8137247c00c84cd00f604d44de882b0816049437e89e70a26051c04d8a04828f015c0048019027204dc12780fb11fa07645d541258396247c03d8135137a006420584cd1056015c49c8125027204bc27380fb13ce2eac4068a930d61049600c893901d226340128a1301a6279c0a3812515a625cc0aec2871409051e27584b108161334415807f01f62eac4068a210efa281209ac05701d226340128a13003213345618419026a14446c481cb0a4200cc09c413581d226340128a131b1203a44c6873100321334561882b00ae002449c82bb140a18e42d885ed13ce0e1c04d8135028e093c47e8d5d106a1fe20a3c0a100ae03a44c68019006e01e405888fd046e06b40ae413589620fc401985c1025e20bc41b883301f6202c403885909a6130c2be868a81370284074898d00ae00640d181bf017623f40ae823680f7247c04d807b026a217402b81fd03b6051c5cc81b302d6283a0d9c2d3142d05ae4f38a050032026c42e81fd028e2b0c03d805703b60e0c47e81a301d226340128a13070e36240508afd02bb081439885ed096216c4266882b004a284c45b89a50ff203ac0ae87ff19aa25cc516854d170634a20a3ca05137a07f402b807b03b60e0c47e801913ce051c11b8205043203ac3cd414780f603a44c682d315d2283c13081ba826b247c0b58019099a03a44c68025142631d410c807b1b12072c4de810505a201744f38513026a034c0a38a0482d7247c03d810501d226340128a13188e0e0c47e8d8903962aa44b9801913ce05ac0f087f901d62924080416b923e03a44c6802514262aa46c4807b020a311c1c188fd039601744f38019070e25cc2668c75043220ac16880a1040a2b2c0d188b7134a090417585eb141e28142d8815d8e6212c417487f901d61ffc4018cd5145a0b6441385550a9e17543708cef0ca6297a03dc09b01d226340128a130032133403d8105155236244b9805d05a20e14097813711fa034c4f3835b02d6144c3fc81ad0a6e20243de8765020205bc0f0806d048210cc5d8409b81d226340128a130136093203dc85d00ae07f40ed815d00f623f41278081158204e461284311a81057642e805701d226340128a131b122bf41028219137a006420584cd105603a44c68025142636246a085eb00ae05ac37e89e70a2604dc09c80fb049e2a5c0d988fc80f703a44c680251426362400c81fd1586015c0ed80e9131a024c168807b05d62ec40ae8a0f091a1cc40d689e7070e29743fc424d801e084457e8d888467158c29f85aa845723e422f858703ab10542b84175881233845d54043813e010c0e58521026e102433d40fd8aaa03f4601416b82d6072c0dd832d004a05d45e589cb142505ae0b5832d004a36245094175820a042404f800d03b607f442e416b82d60cb40ba821918ea2bf20bac511137a279c049800d00320574502885d020a31d4097820501a61e6a0b5c07f020a024c006816b043210b46764173865a196a0b5c07f020a024c0068ced02bb0b440ae41478dd21e6c0f0814682bb350403d810f018104b60e58174821f128c0b940c380c614445a94077917200d4175403b8d7a1ad41a0402b867a1ae41a14019846600ac287801906e2274200cc2330056143c273815d00760e040028267021a088c272854d034204b45b8822b042a043c069816b004a26f44f38a1311fa2b4c38787110ada06b429b897300ee20b441287bd0eca2884080816f0032030a096c233021a00145588ced000a08cc08684e5065a04b20b5c32d000904b602b8017007606842a682330056143c273815d07020014133810d1562088c01289bd13ce284c56989cb0e1e1c442b68973070a23f40d68077104a288441680c393ce14dc45b89a501d62da45c480eb05d214dc3de87cb0eca04040b7816b027e0cfc13681d480ef14dc0d68adf0b1e283c24682cb049900ae1198b6d000a0cb4119802b021a2ac41f78bd50186340c4278219135e02f40df80a101a6081401d8193139a068c0ae800504ce00944f38a1311fa2b4c38787110a6e25cc50280770bd617b426a40778b620ba400d88b7134a0dc420485d9108a))) (q (q (ReplayFast.packedGroup 6 0x154436e8c571a0a02a44a981b081bb32443fa40ad92720cc419980ad1201030625884e90aa6185a056c0151185013e3a0804e80f71cf40564061820225ca010c9cf079a2ca200bc91f002e018403d80c1023e279c10a88e1024216b406e8939026a04941d38020826b03942d681d112e6037449c8135148623f41af82e9042a04f460c816d13f202f405a86ab04822f3c0f0856d028f01d44f9413d81ca16b40e8897301ba24e409a8a4311fa0854010804f07be02f404f8191032a281429b835f05d207cc08080750f7627cc4038b6309ca138421389bc826b0ba42f58619137a28142d883f7022d008650985ad03a225cc52188fd06be22dc4d28381139e028459489bd0042281206ec379171e191c4f186d3139e2d6c05e80dc8243238410a8a0f024225cc1cd81d1024a1cdc0678a12825b1b941424121941e23840728121074e1cdc5c7815d1271048647080e5024104963a180ad815a298c1ef411f818201ec030801711c2247c4f38b2f061e0e9c1cd8973023e04865028a0f14260a1c49c8379019e2dda08fc39b12e60ba44e785ad1696281452189bd0b6217c41fb88fd022e0d7c49c8aa513c60de432381e116b5045e1ae80c583e62a92056c1cf0279008606f82e90b6207cc2f8830500422dbc3d94067861a0f7c08b81cf0322001c0078201046e0524033407b802e238405682af00c2005c470891f05ba0b3c5078939018a0814502801b00f63574509882f0e6e28b4555864b1a5103a60cb852a818b247c00b806114160e94167893905ba283c15788e1061a067c0b68a13140a01ee3288c1f1aba07cc38e883903a21ef403d8972818715942d540c1802e02b44704061802e238403080ad86562632030c91f015a01844de40ad8432166c45880a7874a273c5058b9e80c30184502407b86ba0ba418280cf01be2dcc5bb4061802e247c01d80611272306c03d897281371eec3dc8807144e258203dc9e705d207cc1ae8b2f0f42251a030c9f7059e0864216831300c22dc442e8afd03f602d405681df00f609d43728ac680f70de414240619836086418783a7062603ec04a867700c2166c2f582cf00f608dc0f080490c9619cc3158629059e19dc1bc828116ee01f464080a680f702541678235015a01245c3867280c30b3c10c8d73047e2dc418789cf00c21054256403b923e086400b88e1141e16f401d82d3065626344fd8d7316e2097201dc939123e005c00d8a0f0b7a086447088b713ce2cbc195898d183627ec16e8973137a08fc11c8d4311620d7417484ff0626012c0f0806707020e9c07d83050142284c3d987bb0dbe1f1452d8783100e0d0419f81210306091412487591042214c2af87030e161174625858507fd005e48f8017141e00ec10c85bd013500ee03d891f01d2263400b8a0f004a284c00c84cd083200ec4de80630c32026c10a80270126362203ac7f901d62b3a013c61905960bac04f8027152100ee48f807b002e01d401d8019099a2814415893901d226344b98359116e269437e840b018208142e2884310262e742e28843102620f454988450f7a17c420585b103e60ba464d8423060a18f431a80c508861d5c12381d68183247c074898d004a284c00c84cd00f6005c03a86fd141e28144158d890626017407d8a7903c20d4a03aca0f0032133420c8a05105603a44c68025142635dc04189bd00ea3624189805d05be129c07d8a79025a07842738352813703a44c68025142628cc6c440838c32030a03ac205140a0064266882b127203a44c68025142622dc4d2840b0b8a20f44218a211526204c6c482df094e04b427389e7096211341fb855b04ee1c9c31e86350986031400e81e70a3a1eda01dca0f01d226340128a13003213345698d6115520adc1d881351b1203ec08482050422086402b82df083201dc4de80750076281203aca130762283c6bb84a703961c5c0fc80c100f2299a01dc0251426226c2a687330e2d009e2528026802f01ec49c891f01d226340128a130032133415d808303c2005c15b8135040a0864116822f006a281420c85ed1aba18e4419811f10b226f421d80270a221234398868a802f01ec0418017001e001c1004017923e03a44c680251426362402e807b127225cc1ac808303c20aec00c84cd134a281400d863900762174517801700620494097813901f6139c04d807517f626f44f38c8f09622dac1fb8161105e20e441b880b0f56201c592827104e6130c28e824908ca14f203ac8b107020864273863905d2006c074898d004a284c6c4805d01420d6415d8019116e26943988075137a166c4f38747087205d440a87d70f7a1eac1e3830504e2069c06d8245048e2d1a03ac7310c720d6415d86011152217c42b87d70f562a4c1e3846104e209cc0d681a7048a01d2092c0e9131a00945098d8906b20aec0d181cb0e62049410c88b114360e042cd83c7137a1f543fe88a8824b06fc47e8287017703ac4f3403b9272281431c80e9131a00945098d8900ba25cc1ac81e1057600643fb8ab1070203ec01d8d2d050e20e406987d7013604e40d181cb0e620f1a04dc01b06b20aec04d89bd13ce12c4092409b89ce18e454c89e6807703a44c680251426084400c84cd1b12012432587f70e1a178c388809b0b3612b4204805d047e02c450d8747156203ec1c08939140a18e44b982e90036) (ReplayFast.packedGroup 6 0x22fc0d180230a6e03ac1af8c3e83cb17d4395836d0f4a09bc1c1416d80aa1cac37b88d5019a2fcc43a882910da288452b80af118e222c46588e3025a05b41bc837b0a9a02b445f8753060207c40f2836d0a6e30d449487b6819b0154360821903c21cac00d86d910ea1fb446d81f3015a0b3c11c82370b36012c46783f7170902d660088db065a23243a088d500aa1bdc00d80af05ba290c46388bf0a6e0cdc06686d307b2068c4718381139e1c8436f82bb016a29a4467851905ea15342a981ad06e2235c0f08bb709bd0cde19688c90e82290c45f80af118e0b7446d88d500aa1bdc00d835506f202b417480eb03e601d408088d70f761ee43da8807144e21b45b488cf13f617bc59586d90c5e1c845aa875f11c505c62fa872b0aa61b7c0b842bb8e822ca44fd40af86de02ba02ac2bb00a90cd64e783d885c717fc312883117f90aee39a874311c6074658a88c880ab015412e40a78ac216a202ac8e115ea015447183a7187635141a4405591c2015446f871f1876238402a88df11b617fc46a801b16ee290c0e8835506f222fc46380ad195a18e40f98287055222c45fe80a7119d04462b081110a5616a40de81588547159c0b640dd8d7612f425a84b301ba2a9214ec5b10545015602a8c3a840312842c3863e80ab05744718b1511920b7439f88e1053a2f6c10083df00aa008601080a6840305744718b1511920a7439f82bb116a0b8a02ac8cf02ba238c58a88c9057622d439f88e117b60cd416e80ad11b607cc14e836f118e0dec45f83551116232c2d585af07be0e044e780a1066e0f246a782f5043216f43848055040208e21e4c15d11c62c5446482bb116a02b446d81f311c2121446a433785d220bc41c87c50f7a11fc073830485c70b740e783cb05c62d5a19ac2dd0e7e129c4e7812505c708545ef8066853b05744718b1511920a7461d42bb987605744718b1511921bbc14ecc2904b9057639f815d053a0cd4598859918ed0a7639f829d0c8a19042eb856311c21c4c34682e2854729ec1a8882e853b1cfc470829d09420aea14ec73f02ba1aac61d82cb0ad60ffa0aec73f02ba190432f862d18ee1c54151856b1876027c1658b4c82bb1cfc0ae88e1053a1c4c34982e382be2bd214ec73f02ba23842b385630ad6175c32286f3053a1a5461d89ad0577233c15d825c853b127438a86a7058e0f244e6829d059616bc1718517086202c423d415d91c20cdc467873f02ba0aec462415d8e7e0cdc467815d063223220aec15d04b90cde19a865f0c821cfc25086190d4e2384335833711922d5c518878087ff16ac4e68716866b14fc19a42bb95da057615d85fb074e05b40ae8aad0c9610ac2eb856d1812235c45a840b11b602b41ff88d50b620fdc0f98abc88570aec2fd86451abe22fc46a8cad085622d437988db015a0dbc2d883f7118e045e174811688571bbc50640c58b620fdc06242bb88be106c55688c90576105446e8cc2866b150c2eb42bb88be1dc415d864108550aee15d8334885719142eb44278b0e1972210c6410c8a160a20fcb0713e50a36345828d0d010ffe3628b7887e71c0436c4361937a0d844f943eb8a861cbc29f836287ab154c2588bae879b12844b143c7949a1c2a1dec53f0a86196a1d7c013001600441f743a590021fe21c5c5b10f2e30e2110ca6504410e1623889eb0bba10da1c1c72b0f4a1a021b6c5b70c4d0d2639e807b06921c5a1b5c6c512690d963058c2286c304341888ab9174a017c4e7435b8aa6296c4058c8b05921c1c35c86b70c4613421accd0501521dd21abc5b9040e22621a9c9e301590d46368840b101628b46468726869b0b5c05643498ad6282a1a1c0930372121a19ec29d0e290cee1b58af2864f1d3459c42fb89d2130a17cc72519150bde5b0893e85e72ea412f82a10a090bc61bc80ac85b316c41fb83fb05f1080e18f88e882b70f0c11180ad01560b3c53641358666005a096c6d305b102be0e88741002a0e6c18782050da6306c2bd8223002e11bc38e8b770dee1b6443580af10da288409a8a6b05b102be1cd8203061e08540e881351b4a280460582db0f320f5c0ad8a09015e055c0fe812c85b3088c00b80150666238a168c4970eda1082164c55119790b0e29784c2852b130c25a84b30f6d0a4614a8290827b04f4210876b0f390aee30d845f0b7a0d3450586a4807700ec4ab42b786c21b7c56482f316bd0ab627d84aa83ab086c30a81d4855321dc436829b8f7a2a4c6094293863e0cc4467828f928a0054486427f857a2cb213ac5ff047909b63a089e7063e0ccc4a5855d11a904d609a839b1589099e19988d484c30c7c4a5425d9ab22f6c470424f88ea18e411e424d802e255a11ec1f30b9508d616482fa815b02b4491831f127108be10b8b92841f19dc53f86190d4907e639c89c883cf17d440e41d98c9631b20ebc65f0c5a0d2438a41b38a222f1a0d6c60518462a2c43640ab8d0602ac34041a785e2355a0bac74507b605d41ec41978962144404a805f008628d409c4191839a14444fe83db07c20e9c1d289cf017e31c43f785ae83070a6c1ec4175837a25fa09ac17f13de0a840d440ad815a04d2053c2190b36029a0b5c745135902ae05587ae82bf1cec2e68b570b55057639d8af8829308145c58218827b174c2ec8293041d04d6493832d127104862cd8c58823f)) (q (ReplayFast.packedGroup 6 0x243400a831f1289059627c81cd09da139c1e684a1024e1494515891513fa2f02090c1f309be2c544c5816501d60d9c11e829509ce13e427684a113060cc448380a90c32018c09082e7087e17bc2d883f115490a561988b1501d60d9c11e81f3120e058444e801b063e24fc05484cd052a1c843fc855300ea08d43ff86b905d206940d58a5b07322a9a14ac0630a22020c20c8219158618c463a8bcc847b07cc4bd8605063e24fc19889070152133406684150529059626f84e1162a262c101816509f213f44bd854717e1059626f8b1509c21214390823d12f60594608898b0b62161c35d86b509be04844c182f70aa60a5410c84090a0a192c5d7416589be2c5427084850e4208f44bd81f306620c7c28341218a1e018c30c8621082604840b284688a0f2c5449f898b120e02a403184cd0a0e106410c8d510f91141e08d85070bde22ba283c4b10e42080c58a801b0db221ac436880b1ae22a4c5e98c2f0b8e03ec1ba83f117da2bdc45c809e890b080c58a898b03e6046c0e1854717e225ec30283f70662241c18f893f015213342588415052a171c066882f01a635c461783750d322cf437942958b6222ba11ec3f70c0a2c5444e897703e6006c36c886b10da296c5108a931776121411e8b650b8e18d431e80ed153e1ad42da82950a3a1d441f98d05109913862d68a0f066211ca10bc063172608ec10b84e113ad0be60e18202812b154c27486510e4a1fe411a81ab0ffe200c0d28a5b104e0be45998753072a2d02034c1cd00d204dc04a80b7024a0f841b78be889f70b3c27ac2f107c113ce2d787ef024d0aee15d820289bf284c18f84de814f14fc053425584aa080a275c50f0241138640f80ca89bf2fbc490895909be005466444df97de256409a88e2832f14440318d09032d024604885aa89ab13e40758c3480e70ae40f5807289a3071c10144638c32347a0bac74508c605d2267c605184504862cd80630242243c4eb44bb8dc221a2257c6b50dc6301c2e3449785a626b2101c20311da0cb447e419790da2884435880b032e027a101c8fd092e080c19988be8407239447e80150405125e19888fc89270bc41a9881f07460b141ec448b8e4a183a155c2ab1731121e1cd8670873334141cc447b8b5e16ac2b0851688c7234c0e78a3c86a30d4451182e111a50d0e0e6897f0d420d0c093435187b625ac51142d18032253214ec5f107ee16c4275840b05e60d4414e84630fca2c8c168841c8443088411f407781262d5445c80771a7111d64458895113a0054447447384de2472237c0330f85036625a80d909890b661fe82d888cf30dc2e58b650b8e18dc49685b50529038e1fe80e316c90bce25885b107ee0d4455040cd87ee309a056c0cd015900be01780ac84d309a4179402784d2009a0edc1db0159019e1348066854b0a9405642c7858e02b2172c26905c9119651f80ac88c32914056445d8a3e02b211dc23b0159116e33680ac835f06bc05644558f1202b219dc33b0159113e1348cfe801b0034056444d932202b2220c76f0159095612a80ac88632964056442d885a02b2217cb8f015910ae44080ac8803276c05643ff916a02b21e4c89301590e9644880ac87072fe4056437d963202b21bcc26916110dde54380ac86e709a4548407d80fa02b2162c2c501590236134808c84b3096405643598c8602b2040c08101590d261be80ac859f0b3c056408b84d2022a044c2690111097e134825e84c709a41314281850202b2042c08501590cde32480ac83ff09a40ff427d84fa02b2142c28501590b5e32380ac85ab0dcc05641fd83fa02b20fdc1fb01590b4e16980ac857b0b5405642bb86ee02b213dc2ab0afd09be13788df0666283a137c26f1316283c00a831f12a909be1968a0e84a7036c3c34239813206e4233423784a602b211ac5370aa60e920f8c23515b9058e11b823900c60e7a0a1c27b0159001618f84f10a0e13e400280b511890016198832d063e244c002894a818f006448a87a9120902a649f8019120d007e25985510dba1104361872507e61b6432a886b10da21d452d8c49144220a44a98359186a0b0c0f880a90b221d743ec8785003e058c06387510802050a0f8c5031149079636d8c6a80f7024c03d83791221032e09b80cb027101ee04c83ab05ca01ea0b6c1b119dd056e05a825c819b19241bc874105ae0a9445a40b591c2008e02a888b1196006c19688c911aa1bdc05a88df0e56300405788c70046056c36086d910d621b452d8a93019a238c6218c3111b622c41c089cf18fe028459b8774819b006c02a86f711aa02d446f872b065a232460086c10db221dc3de8023015e231c39b8a430199056e011832d1192300405788c700aa02d446f872b11aa1bdc5f988770f7a056c096837b0199056e05a88df00aa1cac37b88d517e621cc3fe88770f7a21ac52d8a570bea008c19688c9180202bc463801b1116232c36f8c43186219440b88bbd18720b2446b83810f321fdc431815b06da1e941c186890c760af44bc415b815e231c44580ad06f2056c066c8bf01d60402011c32d1192300405788c70446015405a88df0e56235437b801b1116232c0f080cd0bea2fcc435887710da21cc52b8a5b0eca28843fe816d188630c43288171177a0b2446b83810f321fdc43181e5015a02ac1bc82cf0c5e056c1eb8a59050a) (ReplayFast.packedGroup 6 0x136c0344131824e129c071841511ea08740b3412791ea0504178873f0c82038c2f0891706de1cbc35382cd0686097c28681d51781038e39f80e2811b073405b80c5040601340a082f106de1904225801d09be1cfc0af850d026612845bf812712fe1a9c330809f10f604c4046413384060dc40998261063e29cc5f08331128a13f40ba4133821a138c0998cfd01ed057e05b80c5040601340af814106de0bc400a8331003a137c06282030e7e244c482891501d60ba427681b31231057e0a082f106de0314101873f003a137c0af831f129625340758be109da05d60d9895082cf190448b84d70cc905060a0873f1782157460041418e7e0b745bb80dd027f356402a40dd839a0f82062c73f0a8e0dec693404d8e7e02dc32089e701d603740268017123e255c16e88f501be0b9c4de84ff00aa0734240897307c20d7c17880c514090136502864113ce03ac00d88b7134a187c00e84df03de05cc4b986df05d20d7c08087b30f761ee43e28807144e05d435d85b10b6a245c121833f068a0e441c98141027e075c264853b02ce2d7c52f804d0ea9075e1fb83fb07fa1d2a0bacd71097a171a06ec0dd12e605ce1b7817481c712842c3872e81bb02dc32089e706be037450280e303de05ae00b825c81c70d7c17480eb0e7e08f44de8c3b01bf0b744d640dd940a02dc0e6861f0e7e0374178834d07c1037617489e701d622dc4d281f3060a08f43d987bb0f7226f44038a27094214441e6852316ca14b451583fb07fa0364262891f0fea1d444ae84b1048e1dcc4f98207005102de39f80b7179e196c2a189c11abe0ffc1aa836f040628144b981f305d203740e683cd15f626f427389e701d608f206ec73f0a8628144e0836f12e60ba41ff81f31abe080c1aa8459116e269400e84df00aa037c18287b30f761ee43e28807144e05ac4f380dd01c60adc1c78957065e005a06ec54307fe1cfc50281f305d20c143dc8a2702d61ecc22c88b7134a007426f84e709fe037457d89bd1ae216c41004135826a35620b5c5b30c6a170a0afc223178102de198873f02be150c05b8d5f040627041b783ff093a05ac48c8905177e0ba40b984e7178230ec1e6891301d60a520b9c73f0a862bec0e6815c82d71cfc00e82dd0d561a9c2de8257082e0264199848500a9057e40c8333063e015400a8c20816f02dc0aec33300a902de322831f0662266400a8818803b007405b815d0ad6158c4bf8bcf066601540e68c19063e26620aec15d003a1cfc0af89d90e2d057637580b7844a00740ae81cd016e1cfc119816b0a86196c0b98331103105ce32d8015043505ae39f801d02e605740af83cd0ad625fc04f86a70d56117c38887cf0b25057600e873f02ba075c112817316ae08c40af81f90ad625fc0b58d6c84630574112873f003a05cc5ab8233016e150c199865a844b007425389c70e7e1c5c2b589de83f3057c2d785670a2d075e197815c82e70b34602401d8e7e00740eb81730a86127457d81f9173208920b9c0b702e60b1a0fcc667067a1a9a0b9c01d0e7e05ca0ebc01d016e1cfc32281f9065a075c485856313a907e600e873f179e05ce2b1853f13a9007605b867703f2158c00e864502e62cf200ec01d044b05741958d74803b00744288d0d003a2144194401d83f2159c118801d011f28141968986803b1cfc0cd81f90ace20ac288811b0a9a139c33b801d011e26f200ecb8d08161c9c406822515260a7400e827683f302dc39f81f9093a129c2cf87170e26199c04f81990a560b1e0b9890a83f31cfc38b873f016e07e416381d70b56072c6ad815c858f07e439f893309ce02dc0cd832b00aa144428681cb144a16ac119852d0a86138432d85fb05e60d8a0fcc9cb016e07e429f85430457196c10dc31f184107e639f83b30b55075e29f8543121502de39f865f016e1c4a0cdc9e701eb0cb44c040b78c82197c316856b0e7e197c32085070d4e0b2c33582c703f202dc11584d70436193412f40b781ea165c39f865f0c82141c353856b0cd6027c05b82cb12fe2cc416381f90832164c21b87c30012097c326886481eb1cfc32f86410a0e1a9c2b5866b013e02c44dc82cb12fe0b1c59881f91a4e18b438a81d7089e0eec1bf800f001207540cd859302f22fc407a45078ad6190439f84a71ac6027a270c53f0a862f0a263c7ab1029028e05181b0896f00944c6448592fe30aa234c4ed0bf10a8e2788ad480f71aec2dd84c68087010c1948906808730041b380eb03e6006c23484730bfe0aa45e086d90e3a1c7c39584df039a1b4c03d83a7155a0a8c1ef836f053e24544828cfb020224343d9809b0a22202c1f8804288d3223c484836701d605840f985ad083e0c140d987bb0f72137c4038a2717462cac25b890c883f16b417482e710de240c1b7855c83670d9c0f9801b060a03343dd87b5100e21b40d98015083e1c843fc86d9122a17bc334441f802a14441e689fd0a5a2fd448a41b3860a1eec40381b30bde11a41e680290a5a2fd420f44698ff22a041f8831f17820e66357894c83670c143da886d0f72289c3dd880700362f045b286d900c60fc439081b2852b00542ae890d06aa181411e40cd83e60d9c14a890d0c0a0c7c11e89030d7a0ba406680c6852b0d9c0f98015063e2514302823d09022f8211ec3f7060a2a943dd86bb100e1df20b2c4fd02ca)))) (q (q (q (ReplayFast.packedGroup 6 0x31c209ac5bd15a104ce3208916826309bc30640678c22019a059c0b30515049e198831f015104962b184de82431cd426f41198d761af41aa82f106f607cc33e820282271c7439b8d3309bd0446075801703d625cc08087b9144e007450789471409042e266841b00c609446918a0b0372042a06fc0df09bd03d6109857081bf08dc57340cd88d612a2062c2590c59030e2b384de803f14bc00f40b78e6a169a026c04d015f02bc18f89510662005448c40af8106236a04dc2ad0d45022e0c082028113154c651407b894a33a2035c0930946017c21e81370196104c08c4067937a182450240618a82080a027c18d0f6d010639082a280530c7c198828e8043026c3dd87b9100e289c03d85c8803b0074014806100aa01045d68c291ab100760108061009e145c020801d0e7e024c25381cf09e500a6027802900c201540208067139e3562014c061008200a429f873f12fe0f4c2b28c4480cf013c030805500521cfc29f804107fe01ac5ab808900ce2eb2044c061027d01ae39f83df0081013e03080551ab2022401484490a7e01041ff804f094e022c2b0852b0042101403080f3016e0dbc0aa817f015e027c12d81ff00d600dc0ab40b7809e010405b869d005214fc044873f0b46044205bc06100aa2eb40108061011200a42b0853f0a561cfc02086f306de02dc1b8804f094e0b74309809f018a049205bc4e502262942027c04f004200a429f80610ac214ac0448055175a16f41b88d59016e044a027c0410e7e0084014853f00c211ec5ab85610a56015431f8371175a35944e94021805214fc39f84a100421584285402180c201545d68d5909420184014873f0a7e01041ff801d05ba186461489fb0042013c033c21500cd0226020837b038e030a030c041039a01841bd80c280c30224286873f005214fc02083cd07fe080c0668a0513e626f44f381f301d6156c40480b70f7a0182066c2030112139c014853f00820ffc39f801d09be02dc18f8331019a00545f08951014e252a066c2031232244c20f80a6818b159452540c3808200a429f873f0de60f844bf869d018502de0b98040814f03ac0d940898e7e00a429f804107fe07341e680a70b5215944bf84490b5e129c29480890406023404f8c2b0746080c18f83311296254453981650199023650289f3137a279c0f980eb0ab620241f087bd06de0182044c37b02fa30f40444083865e04d2020c041003a137c25b8b15172d010600e84df162a007426f873f005214fc026808309ce037c25b89811306010416b80b70de603d410182d5082a25ec075886f07ee1b7c1748861024d010600e84df009a12dc4c0867702420102041c01d09be023400e84df096e1cfc014853f0cee0154062808308990316062854d00aa037c00e84df096e19dc101813101ea0b5c041c08309bd04c626f84b7082a013458a8981130625ec0758b8d024f0cc409340c580aa037c00e84df096e1cfc014853f0cee16a42d281c30942080c20a804d162a26044bd812105ae1bcc19880c5024f22bc48340df8052158406f8055021a314a089c4e51aaa044c0ac40e39a3a14aa06fc01d09be023619984b68107013458a81211301010600e84df15ea12da014c01d09be00a42108029033600a400e84df162a1cfc0418583093a12dc02680410cee037c48385bd0119037e014801d09be0cc425b4083803a137c01484b70e7e01040cd8b150bc219dc0418455182101a60fa8b9a8083007426f8029096e19dc06f80e30c821cfc0148069008103d639f80f500d3125c03440f5803a137c25b867701bd038e02084a1003a137c014873f0b061914331861900d1037e07a808389be020c0264069803a137c25b8b1518210106014819b0e7e00a400e84df00d2160c322849d0cc6164c11184b700822c5402680df12f501a600e84df096e0104320804d03362c54034897b0b26088c06fc01d09be12dc27e83f70b621b0c39f8677010602dc10180eb018a1bcc29684cb0ffe201451687ad144e09dc2118af503d2046c18f813d081602a2062c0eb09fa0fdc16a831f12b61b7c19982e900aa218405440b78e7e151c2264069803a137c02684b700820dc458a897b1822007426f84b70e7e19dc034808d81060dda034c01d09be12dc320873f0cee01a435282d30107048457a4069894e123400e84df096e13f41fb85b10d86192c3308cc7013e102c4c1856909ba143457a404d962a261a014c73f009a17ac0348bcf00520b7406f86ab137a127432d8d9d11e900a60348bcf009a17ac00e873f123e12e45028609137a128410080e300521aac32d897f0a860f342d58c4100aa067c18e832080d30134034808300d201340468543016e181c302881901c6243205bc5eb0e7e0fac48c84a10c210236034804d003a1cfc04689190c22128410080e300520f342d58363188201542bc819f063a0c444a8408d80d2013400e873f0c0e181448684a10402038c01483cd0b56206462080550af2067c188831d1205020e2f785fd123101a6026867700d223d404686451286004c005801107de18143e888af01062f6a046c06911ea0b7402685eb0e7e037c355849d06c618142224069809a1cfc33b85fb0bde2f6406f89b6809b02dc0628203009a057405b80c5040601340a0801d0e7e073404688f501c6049c25381310a1a08740b386ef0b52) (ReplayFast.packedGroup 6 0x1d042ae88af00cd011e1858182808b0114337403b85ba01dc1a3809e800f00e42c38741012e00ec0038047119a004424d8645160a01ec379837b0bce11c421c80650aba087c2564047812e00e42c3874100b2177c58283af0c8204cc03d804703de09a41a64059812e00ec01c85870c3a00443a080390936161c32286a30d560b341bd807b02a2097c02c86df178225ca04bc0390e82161c04d81190c3a004c24d864500f60dec355834d059a25fc0ff81df04c6234c04b83da8233161c0ee85df02662c14009409b8072161c24c80390b0e1c243a085e10026126c322837b01132f0454a40598c9600e400e84090826022201dc0390b0e00ec04d81190c3a0164005408984be0224130872109f20f544a68325122902264f389f312e6255c36685530fd20e3c1e340598072126c2c387410c8a1aac1a686f308f214b4351837b080600740ff84ad0812097c00d829300b205d401b84e701a62f044f3808914dd0a4e5e0891f11c20c8c4ab425f8e82157403341198b0e1d0408c84a50936002c2f08641026607bc35282a104be0d3208cc587003a1d04397800b0c8a100c1bd86ab0d4626742ef855d0a2a10d204dc0390e82161c31084130016126c32284030d4610e41bd85e700b2120c10f8067975a02d201dc0390e82161c22983ef07da2174223803b084e120c2f38067043e22e416e84eb013e045427281a1032a0f72033c7410aba22bc2eb8339103100ee01c8587003a1d0418f8c210aba22bc28a8435087612940324039803a00e4149806700761c8416a862f05ae0b7c00e801b0e82026c17983030c0a133c0f981188607246416e80690666236a04dc01b01d6026a16ac01d052600e4033803b0e42006c3a080e505aa0b7c04dc09b12320ccc18f88db002a254216ac74101ca03ac6568913050b005413040bd817a0f8201dc4490e82007433b8a0513ce247c01d82dd05ce00841bd80e5095606b405e84f480430b9c16e801d13ce13dc1fb874105ae06b4179802100d22cba010c2d703e618bc01081d585ce0c141ae8350835b07cc0758b6706ce2b3a04dcb6714fa133a033c2930072019c04d411987ee305204dc01d0e82026c07281ad09ee0cc45028b1b065e2da41fb811911c106b619889e681cb0bcc03086f28137026c19880c58e82279c0628b2e8137088c16b8bbf0c5e00743a08331140a279c1978c9711c20c6c29b895705e61572034c1c107c100e601c88f500d20ddc4de40698e8200e4320801d0896178404d85eb11ea01a450289e7123e0cbc1fb837509ee2c6c47080e516c604664028a270636171c4ab81190ab903963a080c581d60bcc056c55d069501a601c88f505aa00e447a80ad0e821b0c00e85030072190422585e1013617ac39086d910da28841ba8c6910ea20a4549886b14b604cc12188f50cee0f0c1fb81ad16c6059426181e10d6e1aec25a89530b8201a40f683ff05e20d3414281610d4e01f4255406990da288443587c5111e01a45b481e90606075407280c51b3630ba1bdc5bd16b100e601c8293937a0ccc14943778662243201cc03905bf279c18f83331296008c00a82d58662244a01cc039009a2812056c331123100e600d801d0cee0f0c05683af0cb6004c008800b0e4200e41f184cf10da28841fc8b6910320bcc457831f12dd02b63a0864505be02b416a834d08da1aac2de846518750b7e00e87410c8a0b7c5b48805144e20243de80eb06ea0fdc00d81f306ce040418286bd0b8e0d4436b81ac86a31d044b9836f06a2020e04188e085bf0bcc16f86f286eb14b429b82f30de50dc62c38d1e86cb00744c541238212048c0064363844a14e21afc50f08310d5e03e817c8693192c2a682b6829b0534424417985be05e217dc4b105f50d160fd81fd10910216042828484f70adc13d82ac82f30184485410f8a9a030c3938982805717ac00c80a109ce088c08d8977113a1234253859f1316022c0bc8355064204ec4ad8987021e0fdc0f986391162251c67d8d49070220dc06d87c70fda00ac21282470ecd0d0e07880ef10910cfe4e1833d84b6027a101c2cb164105860b0854a81ef058407b408782c2021a079c16101e505de0bb820282fb05f4101417982f2080a0bdc17b04050cae1a482028653151c10141b5836a080a0dbc1b7040501f603e820281030204101407980f2080a078c0f1040507160e28202837f06fc10141c18382080a190c37504050bce1bd820281df03bc1014085810a080a16fc5490405053e0a782028297052c101414d829a080a169c6f507810b1e37a857685871c6c26f42b78e26137a156c71709bd0a9638a84de85471c6426f429d8ad6137a14ac5e309bd0a2e1da84de84eb0eac26f426d8752137a12dc3b709bd09661dc84de84af15b426f42538bca137a11bc3a109bd08d61d384de8467199c26f42318cbe137a112c45f09bd086e1d884de84031cec26f41f98e66137a0fac73709bd079e39581e683df28dc00e407785be01da0f5c6cb071502de05b85ae83ab03ac12941c78d860fca0b8c6cb02e1070e22582a483670b3c230403d807a1dfa020c6c700810636274823480e70d9c03941818d960d5a0bac46b070905ce395836482cb12cc161415f8c7209d20acc26f14e9055e1e78d1a824f0cb4093415585be118a056c44b01590506136819a827f14444fe413d8a22)) (q (ReplayFast.packedGroup 6 0x56c0f980b306ce03ac0878011026a0ab4143821b0191004600c85110a9a0a7426980fb0d3e004412d8b98821f205414d880c81672c0417b802b00c61444090832905f216bc68484a3067d00ae0478b01003a09bc05b819b12f60bdc00c802b00af07cc643402b803226340cd897b07ee007413785ff0242088c0ad832905f207cc1278cfb105e034c076880b145a015c15b82ad0b5216ac325825904b602cc0a4809f00561d1a02bc0190962263427e822302b6153408784d3043203ec63a8ab1025e015c4244125833a1a7a05bc19b024226340098af5010e2c04047816712f602dc156813d04b20cf205bc98d15ea023c5808013010e059c4bd851102c203ac27684cd00360a74092816d067e072c25180b682db153403185110a5a16742cc8ca317f61024237843682cf04840b080eb131a33dc23487ff0432202c63a8167056e0ab41298259013e0174216800d1091059e4c684ed0962006c2a68b7c82c30074090832b06520be437987fb06b20494295827b056e0ab42d485ab029e0664129851101660eec0458219163902e610a80b882b7263436386c90151054e10c836282a3089422a414b8a22094c14a8b99013e0ef46324135856e0ab409e825304b2027a022c121018601142d482ab055904ce27e83f70c0a354c54f85c08253026c06f80970115046611a8bd116ad02be10d8382811f02bc047411587860e044e780a102da268a042c3370109040e11b82a481e71a143258082815f02bc50240d188ba2b8c06840e98382022c097817700c22d42072c2990296027a071c45d036e0714200833481a30f641ed82c516ad03160e78ca8817b0b6c01c40b984b60c3a04dc28b11ce052c1a7409780fa027a043c12715e900b6140827d005a021a046c72109e232ba041c235054901fe09481bf135d01ee09c8d07037e0cfa03bc29d1415019e06182ac80cb2f5c0988a050c0226f202dc22505490166170820107bd013611a8c5507bd011e117881e808b030c15b403984ea09b404f4013865a2e5a008c07f1795003e11a82ac80131d040038225054a09d44bf826d013e0dc411a8237056e0074004852504ae0ffc20a8d85093217ac2de800f178228144de89e7123e2cec0f980c50479003e5e0800a80131d040038225054a09d44bf826d013e003c11a8009075e004c24c85710b7a087a004c0070e820894152827512fe09b404f80090c8202f4353400b86ba25ca004c741000e0894152827512fe09b404f8235056e00741e580090b7a002c2b9800f008e19040b386a709b2136c05c81370525003e322849f0d4d002e00485bd000e1d0411282a507960bcc178827512fe09b404f8371056e08d412b897f0e822f040464009800e1d0411282a504ea003a003c7410072161c003836f05e2002c582800900221bb453880888023161c30a8011075e1262008c2690265002600580070072161c3a08009001f25fc37686a4801300240088009132e016c01c874113f6290412e400b801200e42c385e10bce0134252849b0d2e027c00583af0852177c4cb8011062e08fc044400b80121d0402685e70072129404f869709361784007800b132e01140ca83de808b00242f38039009a129404f849b0bc2003c0058741132e1a5c295818f07bd00460cf80e8801f002402685e70072129404f86970936178400382f305e2161c00780450022054c295819f01a1011600e80390b0e001c17980090bc20134252849b0bce027c1788697001e01640338451008a12b4547821300c9019e023865b002627ec18f885a80b3087402c822b043a114425682130111016600881530205003e07980f7043a003c1328d230111013600386ed0099011604f85150ade0114577404d8072161c3a0807b06f630ec10e8088808f2064198865a8013001c17980390b0e0074004841300b2143c0418039001200742c3800705e6104c02c850f04ce001c02682f305e20dbc06482e9008d01665e48bc502c1011e00e84f90e820cc419980a702b5002600382f305e20dbc01c801d0e8200244f989dd12d22c1c27c82e913f60cc401d8c3a8013001c17982f106de0d5400e8009140a279c4b982e903e601d2004c01d070e001c01c85870e821bc403d82f305e20dbc18f800913f60874033403b814e2462004c7410112252c4a8893d04460ba4053825c800f00e400385870e82002403d86f30a4e0a6401d82dd12fe02241c689af008e354201dc6a507c20f642f38193139e0b4a004c00900721d0402c82dd007501663758039000e161c3a080590a0a01dc1f083d906e2064c15389cf11a60b4a03bc74112fe265c0c1805b8622022202cc6eb007200242098007003a1d042f385df0d1e0f841ec881f03260b1c0718313011100ee1f083d90326161c02c86a9085204d401d40598bce177c5a5809e8077129434e8ab5013d002601c85870932179c004881f00b21d041f082dd0111002602c80390b0e12642f384ad000e1d0400482dd007608b455a82ea807700e42c38007093200ec34684ad00b2002416e84391a7200d4120403b8072161c256800709320164004821305ba179c3a0801d01ca1bcc07985270a4a00ec06884e508a2145402d88a1048100262f384490e82161c00e821f001e0024203807700f61bcc0328525087610e428a8697022a19ba03bc68f0d1a0f84244843880b3) (ReplayFast.packedGroup 6 0x1360f98537035a1afc02640ad85e607d40568a0e8107009c02d891e806b023c0078027002226f448f824d05ce016c015c1ad13cd003e01580270022023c01a800f0222023c0088027005600d40418331001d020e0478011004e00ac01a800f08e6080402c8bc0801f16c400d81f306ce02cc31c85ed1aba20bc41c8833101628b43d58859007e247c15c831b00e609cc0388957046a07d4041800f0c96153460f8d290d0a0814103858903520c3406480fb021a0db41f489f28167247c18d8957141e080402cc0590466020a02cc235103e0164446809e806b00ac0138011011e00d408881c101762a5201ac027038200d405980bb846a02e60fa82f307b502ce0ac8954806b009c0158035038208045e08235016500d65078035123d02ce1ef888d12fd00d610082f30aba0a0a015c08f0022088c01584730222023c111802b08e6009c00a895700b607cc1b38d5d05ce20e43de80bb060900ae0478011004e016c03180150b620b741008619125600ac50b80d5044208140d181b903c208cc10186a505461234317854d016617bc3628b2b105e20dc51688290bb210240318373006a10ec273858f0a6e0982059c027002a255c100823305460b7430c86a507b2285c0f0801105ce0d545e78257028e279a02dc1c103ea0bcc1ed80bd00d100ae16e82010c3203541ef40278022023c580802b016602e44c6802712f6016c39580df119203840cd40df931a18e44bb889d0446056c0b9886d14422a4c5d1819a80b702e46ba8b0104de004405c898d004e07e4091805b0b7a089415b81a10596037c6b484ab00ba0bd45cb4123833602e4013897b0166023c4c6812701d611a40094027817202cc0158b010022023c013898d15ea048c4c685ff0e5618e40cd822302b6263429b84f90db221b451083ad07e21abc3fc898282472634088c72b0c7207cc049c0050231009e05c898d15ea2c0413781f9004e089402d8155056e06845f54027960209bc0fc80b900c6263401580870026133420c8111054a08cc0138093138504662f786c516e903f621f835f087103565888220816702cc57a808f005602e40f98b010446056c0598011033613e406a898b026218e439582e30db225ec436887300c62a4c3fe8d5d0b360c7c49f8219047e076428240d58336023c01580b903e602cc580822300220c7c49f80a9099a03544bd84150a261ba40a940d5960207e405c802b00c603541a180fd08320444152823301862e04013411180562c0412c825b004d03f602d82590f9103561088d51142902e619680b39602088c3b0824c80ff03544a2402b80fe00ac5808223065a093204bca2109f20fdc0b28a93075a14d4099407f863200aa022c0f101de2172015cb010022023c4c6802b15ea09bc16b8c4f14fe088c5b0893f01521334022819b131a05442f7801b0ff203ac3ff8469145a25ec0318619041e02cc11f404585ae0cac379817900c20112015c02b0335014e50c80528057356c015407b91561f845a2828c805700444c684f9011e17fc3958977113a2c0411188c902b61b64435887710da21d452b880b145a1ef45108a9310522d8449f80a909621fe4057897b00c602dc2d8802b12b60ba425d87950dc6031403d80b9022201fc0f480fd16562acc1828637098202ac04b411187fa07dc55740fd8522194c105824b05120a5a055c1850aaa2c9204bca5f0f4a02842ca809f03462e0203fc4b109f21cac2ff86d910da16c417487950dc621ac25d88730ffa21d44148a93144221dc3de8a2d1016088c03f81e10602076c5f18a8d167e1edc2df87b101fa079c14482c1015602842c0864b013e153412c82c280ff0ba418280db095d01ee19582ff17ea14b403d80b900fe04bc0458109012d03161a181231561030e0df81b5013d02de10c8c75068a2b0a057c4f90bfe0fdc2ad8bbb05f603b4180892c81370fec1d640778922293c1a4868080cf020442e404d89ee227a022c231054a0adc12c857280570cac12a80af068605e409481bf005500460088067008a013408c8d58809b0044033804d1ab20112026cc55001e01dc02640458022019c02a8c55039a011409e83de81130c7c4c28286808b023c008806704ea026c62a805501120bcc0e684fb003a09bc02281cd002a02dc09a831f1296015c4a2409b98aa01540f8808905e603240e684fb002a279c0f9801d04de03ac08082870f72289c4a389bd01361a7c5fd829d01863332044cc55018a00e409240678112004462a816100ce059c17982f1003a023c19884731226245431c84ed008502260088089011e059c1b782f305e230ec62a800f053a020c0e6804d053e027c05f801d141e315404180c913ce0444075814b12c505b612982a4808b1434377804482cf00440b0812598aa04941524161802208d404440918652022c048817c827b04f4505414b877a0a1c14a4149863a255a087c10f164904464f38111137904f614e82ac8263023c2ff8130826b235c18f82d0824b0f6c1ec81bd0fe1048625189628137048404d82b7029606ec092409b82420ab4152829d029500465808011065a026c15a40df844a16f435440b780c61444667869e8167192c0a440199732065c00c409b8446005a015c8e70136037c04f40119aea26340cd8b0105ee006427684b10056023c00e826f0bfe02dc31c81210446))) (q (q (ReplayFast.packedGroup 6 0x9c4121803b0636255c02f841b0022269445b80eb011e001431c81ed06ce0ae402687a704e601c4138806f00e61f1c00786df05d204041228249048e11fc3d987bb0f7a2d7c1c9880714be1d6425985330a461ddc40b832f0ab2142202fc97306de05fa01dc005006e0ae404781ed0c7200441b380eb009a1e9c13882430c0622dc4d2800f004a263401d897306360dbc0bf8956809b1d6c34d403b8e4a03ac00d82e902021ecc3dc87c514b631743fe847d18862bc201bc9e7002e093448f8011001e00944c68005011e07cc1b382e701d60c143d987b90f7e289c6ae859b006e1d0c12e81cd0a22018c0f88bfb0d3e032c4b980f701f60bbc66d4037923e0014047801106ce093417381f313ce03ac18287b9144e35742cd800f00ea27cc067801c8023004401b8223001e00944c682f31876003c012898d0e86064454a4037801e00944c680110e860ca417984d1123e005c12e898d0242271434f4011802200c600280cf001d00464708005001e00944c680110836023c018803b123e0ae40ff81f3003618e40e089e7009a27cc2a983870636255c034805f025e03ec0828b25101a2a4c04d85cb00160fc41cd8779043a01e401b409b838204bc07d8b25102a1eac179809b08ee05fa04dc2f3038204bc07480fb00da2c94263827280d307cc00d80d3008a121c44b800b01f6043a026c00f004a263400d841b099a0d841a5403b801e0014392808f071201a2018c603123d0046470841b0446003c012898d007601a42cd801d011e07cc00d8005002a070403188b713ce09344f9838705e612c4173855300620044182804d001500460078553011e07cc00d80050e4a18e406980db01da04bc07d88a3164a05ec406880b101e14b4549808d1046221408f801080d3023c0f9801b001e00143928639102219442d88d2d16161254247882f056228b452d8cd1007e0f9c1648a6100b210342a98b43072e093202cc7250fbe1f8c3ee87590db6155c61c403b800a023c2f585ed003a238404780050bda17ac11181f30036003c392841b004a263431c80150382018c4f3824d13e60bcc173855309d212c4018803b00160bfc026c04d025e03ec4518b2502f620342968cb0809b003c012898d03822c4c078837305b6039201dc4e900360c14069812f01f6228c592817b02ee2054405852d00da1eac411858d0cfe09ca018c4e90aa62694012898d03821c943d987bb101620a43f48b250ea6102407d835b025e192c4c48044803b104c47084cd001e00944c68a6f0216018c4504005800a00c4198801d08e50016026803106620ccc2398059001e023c0028069063e0cc404d80150e8215741b780c905d200ec02d409b811e003c002806906620c7c5e0874109022f84053805a80d3001400787210d86049c03486d910da28843fc819a80d3023c2f7860700d1023629a863d013501360188331006201340078b1515ea0c7c0278083866602d2026c473003a00c40268473001e001c034c00f162a241c2de831f127e02a410c8a3310fa256c0348bb911620e04020406980c61f240848678809b11cc0078b15009a014c18f804e80a7070417987410719013e179896e809b003c58a819b001e007439085ad120e023c2f785b103e61b0c27c81190db218bc435886d10ea2a4c4148ab304ee0fc44bd861900c603f4246831f015212c40468d710a5a256c19086f28063279c03488b7134a003c012898d141e0074004803106a2023c2f985b101d607cc0078101022e1ecc3dc83fb07fa078c6b88c5d144e12d40274031811e283c00e8069001e00944c68009009a26f4075836703e6247c126801705ce075403a87b313e61efc029861905ba1d0400781f104a2018c495810b12e60dcc102803117b9017e02f821c80d3020c4ab800f004a263417980690446097c5074083863601a60078025131a11cc48f82dd002e1d04179806904b900e603e88d0804f166c691400f8072003c01382f104ba02d40968bac80a705244704039801e009c02981f5092600e45e04053804e003c02981f500ef124c1414053801e009c48f803983ea13ec21781c9007100d615d80e280570aec1678068802325742e1400f805601fc01a802b001e009c00481f502360cc41b38131011e07cc00d80270786004423986390e56001418f86d908ea21dc436887510e60aa43d58a9310521ff407580e701ae0f940af85c304fe16d43a68053034a05a43ba82b104e5014e03b805280b702cc4894035805601fc013802b00b6070405d8bc0805700d41118c3b001e009c0fa8083006a023c008834b046a05b440f83db06de032417480ad005626f2056c02706ce023c0f9801b0022106c1b0807513cd020e0138035044630ec0e080b9046a0d2a01ac16b001e009c00481f5006a25cc11b81f106de288c08183db05ca1fc201ac083123e0ba44f38367011e07cc0078027002206b403a89bd13e60944031859b08262284085400f806a003c03fc33300b302d418f88c4806b00d40078223187500d60b5800f806a023c0088111006a0cc401a802708e607d418f800f00b2240a007c08f0022009c0078035015a01fc0268284816700544a5407f921a0c7c03f40ad88e607d4179805b0aba2f0201ac08f006a17cc0078027002207d405689bd0c72357415c831b092220cc4ab885901e502b64de80ad13ce) (ReplayFast.packedGroup 6 0x25143a08007085e018c30c80d48023003c390808f000a25ec49f80a905ae16b403186190aa6083c17a823f0c9617bc102836b038d002e18f80008013023c3028096800305ac48f89e7011e002c1fb8017083600440078b15131a2694126800908e601943928491000214dc5b4880510061eb43fe8827083a027427785310b2a1634208818900f50006248800f0e4a106c58a898d0012019400282f1011e0fdc16781c107ae0e0400e897300021b7c4f98513154e0084444804b19ad00760e0845b11a60e74022807d036603340454001800a0b3c17881c107ae0e04248800f0e4a106c0048065116e269404783f7003625cc00e804b084a1f943f387c514b628845498c310f1e31fc0f28c431776000c00081e908cd000e5dd800f0dbe0014047800317c62d940fb87b6803b0704178801d008a04bc074810700cd00860e08139008a0076109837c802f279c047800b07ee17c42d8800f162a263400282cf08360044126801708e60e7c248801d01d614dc5b48c6f100a012c5138a46803b0bc400a82cf038200ac1eb80d50096017421288d30fca25cc52d8112802f00140078b15131a0bc4167808f00420ffc3a08481038600ac21784fb03922d24016400b923e26f400289e7002e003c58a898d059e002c39280110036046c031859b005e2e4c00e823b008e093410289f310ba0b9c178855307ae0e0401280fb01fe04bc077818d0ff218cc0d587ff05da296c66540258f820c2200bc9bd001e2c544c68015000a0b3c0058725011e018c00b8a6f134a22dc12684b10aa6025417382f103d6070436f83d712e6035446984330071005e0078b15131a005c29b800501d60b3c00587250cee004404789a5116e093404a89f3004a07840fb81e902c6081460b883d108620fc5108829110a2e2406c809d064e28e2008c11d13ce26f408d84e9123e00442cd801d13e50046274800f162a26f4273801701d614dc0078b15131a139c00b8011000a002c019802513e500ce00a8005059e19dc007808f03c2058c102845705e2305c13e8143108a28b4317806d0eca215407c82fd0b1605ba012c063001e2c544c68017000a002c32880110e4a006c012862f049a0bc40198973006e08e4095833b013d00de23282cf086203dc15f83d1019500ce080887f0d9d009604785b1001e19443928d2d150620bc4198a2d14b6216466883e7007e0a2416480f9081a123c24a8058802f263400a8005001e0aec0e0802b085626f40318139026e067402281fb02ae09541694011800a002c04785eb0bda247c167802f042e26f2005c473123e26f400b834d0c320bc43a0800900c603541ec4005804a002c198800b00660574008808f000a003c005871f0d8607cc171805b033500ce0478005001e002c38f86c303e62c5433b81310c72140c26784910d5a21ac436887510e6296c54988290ffa0f140af8c3704fe0a341fa80110666124423a8979149e061c0d8853114bd00960058331004a0044019800b0336016c0ae4033804a00440078b1500160ccc02a8033051e25ea019c08f000a18e4005800f0666015458a8033006e00ec09f8015122a1d0c276819100860bca01dc00b15ea241c2cd8219000a003c005871f0cee04c436180a91586144403184ed114208fc36c840904d633944354037811e07cc002800f00161c7c31c81190a0213b402a8087027e005448a4033811e0014007800b0e3e19dc09886c30c721e34481803717b6166c3a181f30a22073403181f100d61a7c5fd80cb06f2271406982f3055203dc36c803309da0e6201bc743011e0014007800b0e3e2c2c1578bdb01ba07c4179808912790096012833100150096012800b002200dc4868945002a020a01bc011004a002c01b805b0106252a01bc00b001e2c5403f808f000a19dc005813103e618e400786c30e3e13e436c886d1526170c2da815f07fa0fc461b83c5011a21ac4058093023611d400f8b370f6e1f7c06d840f05521fa41ae80c700630e644814025801e2c544bd8d0d011e002c0028639001e1c7c0f98093162a166c008893f0432066c002800f00161c7c33b81310d86023c31c84f90db21ab443580c11509004618f800b802226f4002808f13ce002c4da88390f7a003c24581ed004a26341978055006203ac02b8101069627cc3d489728063023c00889bd000a003c2458025131a07343a182f30636255c3f983db07c2273c05f80b10121002e018800f004a26343a18017049a247c4f38011137a001404781f3128e0b9c41788390f8a1ef412e81cd03e225cc00586df071e0c141a080d301d604ec179832902f500c64f38011137a13dc0028491001e1c941268037011e0fdc33b8065134a00944c68639006207cc4a382e711c235e441b8833035a070432586550c9e1fb4403882910b21074212816504fe1024025803b0a26133420888ab0fbe155c3a987dc8077247c09c80f5008900de01b8011137a023c4f380050c7229ec007882f145a1944104895704462dec4f98c17040a213c61d4037800a023c00789e70c7200444de8a7b105e28b460b824d041a005c48f8025131a20cc42c8cd90e86296c3e286cb0b62194445b89a505ce09740f8897300161b7c143838f1ae20d040d380eb01da1c2c259818b028900460088367000a00dc15c808f03da003c012898d0c72279c075804d0f4e)) (q (ReplayFast.packedGroup 6 0x982002c9e700030024000800b000d0006000800f0007033c0044001801e0004361808f001213e439085ff0db221d441480030a6e02744368a2118d20364549886b14b628b458a84d501d61fe45f184c517121aec4a9800b000a0c1c23a8c6703a61c0c62182910192003405481d0801b031c60d88c0800b000404785ff0006002c004800f0e421b0c27c86d910d6296c29b8875105221b451080eb1712254c26583f1098a1aec5f187f916d2135404e8c6901b22a4c5168b15002e319c0e9870305220e5446280311289000e0018307001e0004361808f001213e439085ff0db221b45498a2110d6202c58a8005001611d4006890703a202a40578bd312f603ec031801112b605c405b401186560f245f68343018604ba006c0030002008c00282bb00060c1c0078b15001611d400086c3011e002427c87210bfe1b6443a882910d6296c51681c1002a0e944848905003e310c618811507ae0af42008315040a305c10e40038002004c0078b1500021b0c047800909f21c842ff86d910d6002c00b8005065621b45498a2114b61f1400686df188630c44a0801f003207840f4801b118a240c0e0842b07022ef40f28705002209e40014019801e2c5400086c3011e002427c87210bfe1b64435800b002e003436f894100320014195886d1526288452d83bf063e2d9446283f107ee0704215802907022ef402083988033002400084f9011e17fc007801f0dbe1b0c39086d910da2a4c510886b01b603b41808c37097e075c233400d801e2c54000800b002e0014195800d0032078400d893d12060b3c2208085184201840a788c5038210ac1ab88d280370c7c0004019811e002400084f9001e1b0c39085ff0db221b45108c3517c6314454988770f7a2c540028c3716ca1fd422183fd10f21f341b48304801b003c58a80010016005c002832b060200040068bda802f0c7c23a400d8382000400786c3011e002427c87210bfe1b644368a9307ca03b406d80d3144200142338bc1063e0fdc2158945127a234c03e812b0df22e9c0bb400b86620006004800b065e0002005c0090002003c58a898d000a2384005871d00ed002e002800b01d6002429b8001163623844d2800f162a2634047800d035e124c4b985ad0dbe040450787b30f761ee4301880b18ba201c5138b3716c61f7c6498020801b00241a58000801700140048001001e2c544c6800b0e3a00d41a5400b91c2003c58a898d000a006c0048001163622dc4d2808f069606bc0298973141e1b7c174860300162a4c1fc8c37137a005c006852f0a6a2c5c59b87df003a222444388130fd600842d880190b8d008600d88e1001e2c544c6800906c2103c3f4401d811e180c00786df11c2006c45b89a50012310c618875905661e94050821d0b62194461c87db1075005e0e0838713e625f45d9400d800a002400088b7011e269400583f911c2003c58a898d069606bc4b9831b00360034444881310520d8405580168033023c301800f0b62060416c8794802f288400786df0036023c00484b10aa62c9463e803d098900360028009000222dc04789a500160fe400788e1162a26341a581af12e6014c507831b0036310c61883611442003c36f801b162a023c00484b10aa631f426286ff007a34c2005c0090002023c470800f162a2634002834b00a6283c30181af12e6006c45b89a50fce215c4418c31001614bc29a800d09ee0fdc2488425044e014463388d8801b003c4708b15131a0024000834b00360034004800b0a6a14bc4708005001e2c544c68001069606bc4b9801b110630c40298a0f1886215c412879f011e180c0e08b1b05e222dc4d2811507ae0abc2008c33062a297c102822906c2154c052400b91c200140078b15131a0024000834b035e25cc00d88831862014c5078c43104a1f9c0478603116e002c27b83f7092216540518424801723840078b15131a006c004800b001b0e1c1b0400b91c200140078b15131a06bc4b9801b0012220c6188053141e310c41288b7134a047c37f81150aa62aea004c00f162a00244c680050032003c58a8009131a00140e6874306a6002c54a4009866200240cd8005002d0026198800f162a0074483800d0d86023c00283650e3e0ca41958af50026021c17c8009099a12c42768b9512b621ac36f8a5b1ae216c410c80c50092022c325807d0e060e044e14009865609541a18008803b00342688005057600743a180d0803b002c5e0401792260b3c178874316ee03745ed400d800a003400b801980aa35645d682f116ed005e00b8223001a001400c8bc0802f00340028019063e005a00cc1cd0e860d4a00bc1cd0016240a008c2cf004d0036198800f162a241c1b2800f0e3e2bd40cd86c3011e2c540028013024e03ac2768b9510ee21b43de8a210ab625ec03180190132076c00681e103fa0404424895b020a2b92005c74309f50026045817b01020532003c473000a001c0cd82f10281001e239800f00022c540028007120e1d0460084931781001e0008473001e1c84361808f162a00140058007099e21b45108b69001200446ba4009811e003c3618721099e21b45108b6907ee11cc002811b08ea00243178017002a013a00bc0a90b5a0cac54482fa800f002c002800f162a29fc00084f908e6001c03f40118576013c2d680e2800f00140078011002a) (ReplayFast.packedGroup 1 0x819b000a002c19c8007001e000c0054007800e0022005c001001602d400a891306620012005c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4153 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z1735,Z2659⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,Z1126,(R u37 (R u7 Z1973 7) 37),Z2880⟩,⟨⟨Z514,Z3980,Z514,Z514⟩,(R u28 (R u26 Z1302 26) 28),Z2239,Z3232⟩,⟨⟨Z704,(R Z4070 u106 106),Z704,Z704⟩,Z1553,Z2440,Z3427⟩⟩,⟨⟨⟨Z61,Z3757,Z61,Z61⟩,Z969,Z1842,(R u37 Z2703 37)⟩,⟨⟨Z334,Z3912,Z334,Z334⟩,(R u71 Z1167 71),Z2054,Z2904⟩,⟨⟨Z568,Z3998,Z568,Z568⟩,(R u28 Z1401 28),(R u37 Z2291 37),Z3270⟩,⟨⟨(R u71 Z751 71),Z4095,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1583,Z2478,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1022 u92 92),(R u37 Z1875 37),(R u126 Z2781 126)⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,Z1203,Z2135,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z609,Z4036,Z609,Z609⟩,Z1470,(R u126 Z2365 126),(R u126 Z3305 126)⟩,⟨⟨Z796,(R Z4114 u106 106),Z796,Z796⟩,Z1605,(R Z2562 u58 58),Z3575⟩⟩,⟨⟨⟨Z186,Z3833,Z186,Z186⟩,(R Z1072 u69 69),(R u37 Z1912 37),Z2836⟩,⟨⟨Z453,(R Z3957 u124 124),Z453,Z453⟩,Z1228,(R (R Z2219 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z652,Z4053,Z652,Z652⟩,Z1508,Z2409,Z3337⟩,⟨⟨Z864,(R (R Z4134 u106 106) u114 114),Z864,Z864⟩,(R Z1658 u92 92),(R (R Z2641 u113 113) u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4158,Z926,Z926⟩,Z1765,Z2663⟩,⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2884⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,Z1367,Z2248,Z3236⟩,⟨⟨(R u7 Z714 7),Z4074,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1560,Z2452,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,Z1851,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),(R Z3922 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),Z2058,Z2910⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,(R u28 (R u26 Z1405 26) 28),(R u101 Z2317 101),Z3274⟩,⟨⟨Z771,Z4101,Z771,Z771⟩,Z1588,Z2484,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u101 Z1891 101),(R u126 Z2799 126)⟩,⟨⟨(R u1 Z398 1),Z3945,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1213,(R Z2142 u58 58),(R u57 Z3003 57)⟩,⟨⟨Z626,Z4040,Z626,Z626⟩,Z1475,(R u126 Z2375 126),Z3317⟩,⟨⟨Z801,(R Z4120 u114 114),Z801,Z801⟩,Z1634,(R Z2566 u58 58),Z3594⟩⟩,⟨⟨⟨Z190,Z3854,Z190,Z190⟩,Z1076,(R u101 Z1932 101),Z2843⟩,⟨⟨Z458,Z3963,Z458,Z458⟩,(R u57 (R u26 Z1242 26) 57),Z2224,(R u126 Z3198 126)⟩,⟨⟨Z663,Z4057,Z663,Z663⟩,(R Z1524 u62 62),Z2415,Z3352⟩,⟨⟨(R u26 Z873 26),(R Z4139 u106 106),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2646 u113 113) u123 123),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z4164,Z945,Z945⟩,Z1791,Z2667⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3900,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),Z2028,Z2890⟩,⟨⟨Z535,Z3989,Z535,Z535⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2267,Z3257⟩,⟨⟨(R u71 Z736 71),Z4080,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1568,Z2458,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1002,Z1858,Z2754⟩,⟨⟨(R u71 Z363 71),Z3930,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1186,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u28 (R u26 Z1409 26) 28),Z2333,Z3284⟩,⟨⟨Z779,(R Z4105 u106 106),Z779,Z779⟩,Z1592,(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,(R Z1046 u5 5),(R u101 Z1898 101),Z2811⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3949,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1220,Z2191,(R u57 Z3013 57)⟩,⟨⟨Z637,(R Z4044 u114 114),Z637,Z637⟩,(R (R Z1498 u89 89) u125 125),Z2385,Z3322⟩,⟨⟨Z806,Z4124,Z806,Z806⟩,Z1642,Z2606,Z3613⟩⟩,⟨⟨⟨Z264,Z3861,Z264,Z264⟩,Z1098,(R u101 Z1936 101),Z2855⟩,⟨⟨Z477,(R Z3971 u106 106),Z477,Z477⟩,(R u57 Z1251 57),Z2229,(R u126 Z3204 126)⟩,⟨⟨Z685,Z4061,Z685,Z685⟩,Z1534,Z2427,Z3375⟩,⟨⟨(R u26 Z881 26),Z4143,(R u26 Z881 26),(R u26 Z881 26)⟩,Z1712,Z2650,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,Z1817,Z2692⟩,⟨⟨(R u71 Z330 71),Z3907,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),Z2048,Z2896⟩,⟨⟨Z545,(R Z3993 u114 114),Z545,Z545⟩,(R u28 (R u26 Z1395 26) 28),(R (R Z2275 u106 106) u124 124),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z745 71),(R Z4091 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1574,Z2463,Z3488⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,(R Z1018 u92 92),Z1867,Z2766⟩,⟨⟨(R u71 Z367 71),(R Z3934 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1195,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R Z598 u92 92),(R Z4014 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1414 28),Z2344,Z3298⟩,⟨⟨Z790,Z4109,Z790,Z790⟩,Z1598,(R u57 Z2503 57),Z3568⟩⟩,⟨⟨⟨Z182,Z3828,Z182,Z182⟩,Z1058,Z1905,Z2824⟩,⟨⟨Z447,Z3953,Z447,Z447⟩,Z1224,Z2201,(R Z3073 u58 58)⟩,⟨⟨(R Z646 u69 69),Z4049,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1502,Z2394,Z3328⟩,⟨⟨(R u65 Z840 65),Z4130,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1654 u92 92),Z2618,Z3620⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,Z1121,(R u101 Z1940 101),Z2865⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3975,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u28 (R u26 Z1291 26) 28),Z2235,Z3214⟩,⟨⟨Z700,Z4066,Z700,Z700⟩,(R u126 Z1541 126),Z2434,Z3386⟩,⟨⟨Z887,Z4148,Z887,Z887⟩,Z1728,Z2654,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4154 u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z1751,Z2660⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,Z1127,(R u37 (R u7 Z1974 7) 37),Z2881⟩,⟨⟨Z520,Z3982,Z520,Z520⟩,(R u26 Z1305 26),Z2240,Z3233⟩,⟨⟨(R u7 Z707 7),Z4071,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1555,Z2444,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,Z970,Z1843,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z339 7),Z3913,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),Z2055,Z2906⟩,⟨⟨Z574,Z4000,Z574,Z574⟩,(R u28 Z1402 28),Z2299,Z3271⟩,⟨⟨Z758,Z4096,Z758,Z758⟩,Z1584,Z2479,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u126 Z2788 126)⟩,⟨⟨Z387,Z3941,Z387,Z387⟩,Z1209,(R Z2138 u58 58),(R u57 Z3000 57)⟩,⟨⟨(R Z620 u5 5),Z4037,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1471,(R u126 Z2369 126),(R u126 Z3306 126)⟩,⟨⟨Z797,(R Z4115 u106 106),Z797,Z797⟩,Z1606,(R Z2563 u58 58),Z3578⟩⟩,⟨⟨⟨Z187,Z3835,Z187,Z187⟩,(R Z1073 u69 69),(R u37 Z1913 37),Z2837⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,Z1229,(R (R Z2220 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z653,Z4054,Z653,Z653⟩,(R u26 Z1511 26),Z2411,Z3338⟩,⟨⟨Z865,(R Z4135 u106 106),Z865,Z865⟩,Z1659,(R (R Z2642 u113 113) u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R Z4159 u124 124),Z930,Z930⟩,Z1773,Z2664⟩,⟨⟨(R Z297 u69 69),Z3895,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),Z2885⟩,⟨⟨Z526,Z3986,Z526,Z526⟩,Z1384,Z2254,Z3237⟩,⟨⟨(R u7 Z720 7),Z4075,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1562,Z2453,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,Z997,Z1852,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),Z3924,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),Z2059,Z2911⟩,⟨⟨Z581,Z4006,Z581,Z581⟩,(R u28 (R u26 Z1406 26) 28),(R (R Z2325 u105 105) u125 125),Z3281⟩,⟨⟨Z773,Z4102,Z773,Z773⟩,Z1589,Z2485,Z3534⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,Z1034,(R u101 Z1892 101),Z2806⟩,⟨⟨(R u65 Z415 65),Z3946,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1215,(R Z2143 u58 58),(R u57 Z3010 57)⟩,⟨⟨Z628,(R Z4041 u106 106),Z628,Z628⟩,(R Z1494 u89 89),(R Z2377 u106 106),Z3318⟩,⟨⟨Z802,(R Z4121 u114 114),Z802,Z802⟩,Z1635,(R Z2567 u58 58),Z3596⟩⟩,⟨⟨⟨Z192,Z3858,Z192,Z192⟩,Z1080,(R u101 Z1933 101),Z2847⟩,⟨⟨(R u26 Z459 26),Z3964,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2225,(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,Z1528,Z2418,Z3357⟩,⟨⟨(R u26 Z875 26),Z4140,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u37 (R u1 Z1678 1) 37),Z2647,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,(R Z4166 u124 124),Z947,Z947⟩,Z1799,Z2679⟩,⟨⟨(R u71 Z320 71),Z3902,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2029,Z2891⟩,⟨⟨Z538,(R Z3990 u106 106),Z538,Z538⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2270 u106 106) u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z739 71),(R Z4085 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1569,Z2460,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1009,Z1861,Z2757⟩,⟨⟨(R u71 Z364 71),Z3931,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1189,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R Z595 u92 92),Z4010,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 (R u26 Z1410 26) 28),Z2336,(R u126 Z3292 126)⟩,⟨⟨Z783,Z4106,Z783,Z783⟩,Z1594,(R u57 Z2493 57),Z3563⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,Z1051,(R u101 Z1899 101),Z2813⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,Z1221,Z2193,(R u57 Z3014 57)⟩,⟨⟨Z638,Z4045,Z638,Z638⟩,(R (R Z1499 u89 89) u125 125),Z2388,Z3324⟩,⟨⟨Z811,Z4125,Z811,Z811⟩,Z1646,Z2615,Z3616⟩⟩,⟨⟨⟨Z267,Z3862,Z267,Z267⟩,Z1102,(R u101 Z1937 101),Z2856⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3972,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u57 Z1253 57),Z2230,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z695,(R Z4062 u124 124),Z695,Z695⟩,(R u126 Z1535 126),Z2430,Z3382⟩,⟨⟨(R u26 Z882 26),(R Z4144 u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,Z1723,Z2651,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,Z958,Z1818,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z331 71),Z3908,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),Z2049,Z2898⟩,⟨⟨Z546,Z3994,Z546,Z546⟩,(R u28 (R u26 Z1396 26) 28),Z2276,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z746 71),(R Z4092 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1580,Z2464,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1868,Z2769⟩,⟨⟨(R u71 Z368 71),Z3937,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1197,Z2086,(R u57 Z2926 57)⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,Z1447,Z2347,Z3299⟩,⟨⟨Z791,Z4110,Z791,Z791⟩,Z1600,Z2544,Z3569⟩⟩,⟨⟨⟨Z183,Z3829,Z183,Z183⟩,Z1060,(R u37 Z1908 37),Z2829⟩,⟨⟨(R u26 Z450 26),(R Z3954 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1225,Z2214,(R u57 Z3116 57)⟩,⟨⟨(R Z647 u69 69),Z4050,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1503,Z2401,Z3333⟩,⟨⟨(R u65 Z843 65),Z4131,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1655 u92 92),Z2619,Z3632⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,Z1123,Z1957,Z2869⟩,⟨⟨Z493,Z3976,Z493,Z493⟩,(R u26 Z1296 26),Z2236,Z3219⟩,⟨⟨Z701,Z4067,Z701,Z701⟩,(R u126 Z1542 126),Z2435,Z3388⟩,⟨⟨Z891,Z4149,Z891,Z891⟩,Z1729,Z2655,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z4155 u114 114) u124 124),Z917,Z917⟩,(R (R Z1759 u106 106) u114 114),Z2661⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,Z1128,(R u101 (R u71 Z1988 71) 101),Z2882⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R (R u26 Z1313 26) u58 58),Z2241,Z3234⟩,⟨⟨(R u7 Z710 7),Z4072,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1556,Z2445,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,Z1844,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z341 7),Z3916,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),Z2056,Z2907⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,(R u28 Z1403 28),(R u101 Z2304 101),Z3272⟩,⟨⟨Z762,(R Z4097 u124 124),Z762,Z762⟩,Z1585,Z2482,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R u101 Z1889 101),(R u126 Z2793 126)⟩,⟨⟨(R u1 Z389 1),Z3943,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,(R Z2140 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R Z621 u5 5),Z4038,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1472,Z2370,Z3310⟩,⟨⟨Z798,Z4117,Z798,Z798⟩,(R u28 Z1611 28),Z2564,Z3589⟩⟩,⟨⟨⟨Z188,Z3837,Z188,Z188⟩,(R Z1074 u69 69),(R u37 Z1914 37),Z2839⟩,⟨⟨(R u26 Z456 26),Z3960,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1231,(R (R Z2222 u105 105) u123 123),(R u126 (R u122 Z3195 122) 126)⟩,⟨⟨Z659,Z4055,Z659,Z659⟩,(R u26 Z1512 26),Z2412,Z3339⟩,⟨⟨(R u26 Z869 26),(R Z4136 u106 106),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z4161,Z932,Z932⟩,Z1787,Z2665⟩,⟨⟨(R Z298 u69 69),Z3896,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),Z2011,Z2888⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,(R (R Z1388 u89 89) u92 92),Z2256,Z3246⟩,⟨⟨(R u7 Z723 7),(R Z4076 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1563,Z2456,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z361 71),(R Z3928 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,Z2060,(R u57 Z2919 57)⟩,⟨⟨Z583,Z4007,Z583,Z583⟩,(R u28 (R u26 Z1407 26) 28),Z2329,Z3282⟩,⟨⟨Z774,Z4103,Z774,Z774⟩,Z1590,Z2486,Z3539⟩⟩,⟨⟨⟨Z153,Z3821,Z153,Z153⟩,Z1038,(R u101 Z1895 101),Z2807⟩,⟨⟨(R u65 Z418 65),Z3947,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1217,Z2170,(R u57 Z3011 57)⟩,⟨⟨Z631,Z4042,Z631,Z631⟩,(R (R Z1495 u89 89) u125 125),Z2382,Z3319⟩,⟨⟨Z803,Z4122,Z803,Z803⟩,Z1636,Z2594,Z3604⟩⟩,⟨⟨⟨Z247,Z3859,Z247,Z247⟩,Z1082,(R u101 Z1934 101),Z2850⟩,⟨⟨(R u26 Z460 26),Z3965,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1245 26) 57),Z2226,(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨Z677,(R Z4059 u114 114),Z677,Z677⟩,Z1529,Z2420,Z3359⟩,⟨⟨Z877,(R Z4141 u114 114),Z877,Z877⟩,(R u101 (R u65 Z1692 65) 101),Z2648,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1813,Z2680⟩,⟨⟨(R u71 Z321 71),Z3905,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2031,Z2892⟩,⟨⟨Z540,Z3991,Z540,Z540⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2272 u106 106) u124 124),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z740 71),(R Z4086 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1571,Z2461,Z3477⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,Z1865,Z2760⟩,⟨⟨(R u71 Z365 71),Z3932,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R Z596 u92 92),Z4012,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1412 28),Z2340,(R u126 Z3293 126)⟩,⟨⟨Z785,Z4107,Z785,Z785⟩,Z1595,(R u57 Z2497 57),Z3564⟩⟩,⟨⟨⟨Z179,Z3826,Z179,Z179⟩,Z1054,(R u101 Z1901 101),Z2815⟩,⟨⟨(R u26 Z443 26),(R Z3951 u106 106),(R u26 Z443 26),(R u26 Z443 26)⟩,Z1222,Z2194,(R u57 Z3015 57)⟩,⟨⟨Z641,Z4046,Z641,Z641⟩,Z1500,Z2389,Z3325⟩,⟨⟨(R u1 Z817 1),(R Z4126 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1647,Z2616,Z3617⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3863,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1111,(R u101 Z1938 101),Z2858⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3973,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u57 Z1254 57),Z2231,Z3211⟩,⟨⟨Z697,Z4064,Z697,Z697⟩,(R u126 Z1536 126),Z2432,Z3384⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,Z1724,Z2652,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,Z1839,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z332 71),Z3909,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1163 71),Z2051,Z2901⟩,⟨⟨(R u28 Z558 28),Z3995,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 (R u26 Z1397 26) 28),(R u37 Z2278 37),Z3264⟩,⟨⟨(R u71 Z748 71),Z4093,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1581,Z2465,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1020 u92 92),Z1869,Z2772⟩,⟨⟨(R u71 Z369 71),Z3938,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1198,Z2119,(R u57 Z2927 57)⟩,⟨⟨Z602,Z4034,Z602,Z602⟩,Z1468,(R Z2353 u62 62),Z3300⟩,⟨⟨Z794,(R Z4111 u124 124),Z794,Z794⟩,Z1603,Z2551,Z3570⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,Z1064,(R u37 Z1910 37),Z2833⟩,⟨⟨Z451,Z3955,Z451,Z451⟩,Z1226,(R (R Z2217 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R Z649 u69 69),Z4051,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u26 Z1505 26),Z2404,Z3334⟩,⟨⟨(R u65 Z849 65),(R Z4132 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1656,Z2626,Z3633⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,Z1124,(R u37 (R u7 Z1962 7) 37),Z2875⟩,⟨⟨Z506,(R Z3977 u124 124),Z506,Z506⟩,(R u28 (R u26 Z1299 26) 28),Z2237,Z3225⟩,⟨⟨Z702,Z4068,Z702,Z702⟩,(R u126 Z1546 126),Z2437,Z3390⟩,⟨⟨Z902,(R Z4150 u124 124),Z902,Z902⟩,Z1732,Z2656,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4157 u114 114),Z921,Z921⟩,(R (R Z1763 u106 106) u114 114),Z2662⟩,⟨⟨(R Z295 u69 69),Z3884,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),Z2883⟩,⟨⟨Z523,Z3984,Z523,Z523⟩,Z1341,Z2242,Z3235⟩,⟨⟨(R u7 Z713 7),(R Z4073 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1557,Z2450,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z987 28),Z1849,Z2722⟩,⟨⟨(R u7 Z342 7),(R Z3921 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),Z2057,Z2909⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,(R u28 Z1404 28),(R u101 Z2311 101),Z3273⟩,⟨⟨Z768,(R Z4098 u124 124),Z768,Z768⟩,Z1586,Z2483,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,(R u101 Z1890 101),(R u126 Z2794 126)⟩,⟨⟨(R u1 Z392 1),Z3944,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1212,(R Z2141 u58 58),(R u57 Z3002 57)⟩,⟨⟨(R Z625 u5 5),Z4039,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1473,(R u126 Z2371 126),(R Z3315 u124 124)⟩,⟨⟨Z800,Z4119,Z800,Z800⟩,Z1630,(R Z2565 u58 58),Z3593⟩⟩,⟨⟨⟨Z189,Z3839,Z189,Z189⟩,(R Z1075 u69 69),(R u37 Z1915 37),Z2841⟩,⟨⟨(R u26 Z457 26),Z3961,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2223,(R u126 (R u122 Z3197 122) 126)⟩,⟨⟨Z661,(R Z4056 u106 106),Z661,Z661⟩,(R u26 Z1517 26),Z2414,Z3351⟩,⟨⟨Z871,(R (R Z4137 u106 106) u124 124),Z871,Z871⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R Z4162 u124 124),Z938,Z938⟩,Z1788,Z2666⟩,⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),Z2025,Z2889⟩,⟨⟨Z531,Z3988,Z531,Z531⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2258,Z3247⟩,⟨⟨(R u71 Z733 71),Z4078,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1566,Z2457,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1000,Z1856,Z2753⟩,⟨⟨(R u71 Z362 71),Z3929,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2061,(R u57 Z2920 57)⟩,⟨⟨(R Z593 u92 92),(R Z4008 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 (R u26 Z1408 26) 28),Z2330,Z3283⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,Z1591,Z2487,Z3545⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,Z1041,(R u101 Z1896 101),Z2808⟩,⟨⟨(R u65 Z424 65),Z3948,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1219,Z2175,(R u57 Z3012 57)⟩,⟨⟨Z635,Z4043,Z635,Z635⟩,(R (R Z1496 u89 89) u125 125),Z2383,Z3321⟩,⟨⟨Z804,Z4123,Z804,Z804⟩,Z1641,Z2595,Z3610⟩⟩,⟨⟨⟨Z261,Z3860,Z261,Z261⟩,Z1089,(R u101 Z1935 101),Z2853⟩,⟨⟨Z467,Z3968,Z467,Z467⟩,(R u57 Z1248 57),Z2228,(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨Z678,Z4060,Z678,Z678⟩,(R u126 Z1530 126),Z2421,Z3372⟩,⟨⟨(R u26 Z879 26),Z4142,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u101 (R u65 Z1698 65) 101),Z2649,Z3660⟩⟩⟩,⟨⟨⟨⟨Z35,Z3732,Z35,Z35⟩,Z950,Z1814,Z2683⟩,⟨⟨(R u71 Z327 71),Z3906,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1151,Z2035,Z2895⟩,⟨⟨Z541,Z3992,Z541,Z541⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2273 u106 106) u124 124),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z742 71),Z4088,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1572,Z2462,Z3486⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,(R Z1017 u92 92),Z1866,Z2765⟩,⟨⟨(R u71 Z366 71),(R Z3933 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1194,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R Z597 u92 92),Z4013,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1413 28),Z2342,(R u126 Z3294 126)⟩,⟨⟨Z787,(R Z4108 u114 114),Z787,Z787⟩,Z1597,(R u57 Z2499 57),Z3566⟩⟩,⟨⟨⟨Z181,Z3827,Z181,Z181⟩,Z1056,(R u101 (R Z1904 u69 69) 101),Z2817⟩,⟨⟨(R u26 Z446 26),Z3952,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1223,Z2195,(R u28 Z3070 28)⟩,⟨⟨Z644,(R Z4047 u124 124),Z644,Z644⟩,(R u26 Z1501 26),Z2392,Z3327⟩,⟨⟨Z833,(R Z4127 u124 124),Z833,Z833⟩,(R Z1653 u92 92),Z2617,Z3619⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3864,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1119,(R u101 Z1939 101),Z2859⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z3974 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u28 (R u26 Z1290 26) 28),Z2234,Z3213⟩,⟨⟨Z699,Z4065,Z699,Z699⟩,Z1540,Z2433,Z3385⟩,⟨⟨(R u26 Z884 26),(R Z4147 u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,Z1726,Z2653,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,Z1840,Z2700⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),Z2053,Z2902⟩,⟨⟨(R u28 Z563 28),(R Z3996 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 (R u26 Z1398 26) 28),(R u37 Z2290 37),Z3269⟩,⟨⟨(R u71 Z749 71),Z4094,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1582,Z2472,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u92 92),Z1870,(R Z2777 u62 62)⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1201,Z2126,(R u57 Z2928 57)⟩,⟨⟨Z605,Z4035,Z605,Z605⟩,Z1469,(R u126 Z2358 126),(R u126 Z3304 126)⟩,⟨⟨Z795,Z4113,Z795,Z795⟩,Z1604,Z2560,Z3572⟩⟩,⟨⟨⟨Z185,Z3832,Z185,Z185⟩,(R Z1070 u69 69),(R u37 Z1911 37),Z2834⟩,⟨⟨(R u26 Z452 26),Z3956,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1227,(R Z2218 u105 105),(R u57 Z3118 57)⟩,⟨⟨(R Z651 u69 69),Z4052,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u26 Z1506 26),Z2408,Z3335⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4133 u106 106),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R Z1657 u92 92),Z2639,Z3644⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,Z1125,(R u37 (R u7 Z1971 7) 37),Z2878⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,(R u28 (R u26 Z1300 26) 28),Z2238,Z3226⟩,⟨⟨Z703,Z4069,Z703,Z703⟩,(R Z1547 u90 90),Z2439,Z3424⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z4152,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,Z1734,Z2658,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
