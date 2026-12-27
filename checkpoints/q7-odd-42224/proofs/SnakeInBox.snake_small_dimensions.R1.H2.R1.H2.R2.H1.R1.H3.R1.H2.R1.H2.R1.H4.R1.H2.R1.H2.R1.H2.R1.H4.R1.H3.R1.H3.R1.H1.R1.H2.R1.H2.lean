import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2460461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107044931) (lf 286725) (lf 286725)) (lf 68723570745373) (lf 123709890961617) (lf 3227907)) (node (lf 1243039678521843716) (lf 99135754527523827993837576) (lf 15638257865) (lf 3440955)) (node (lf 35736342732817) (lf 1761491) (lf 140203773452463) (lf 3424627)) (node (lf 3288719399) (lf 6107586587) (lf 17114783959) (lf 125354795368476))) (node (node (node (lf 13745036271621) (lf 14362001487) (lf 13745036271621) (lf 13745036271621)) (lf 69823350956087) (lf 15772475619) (lf 3227913)) (node (lf 32437673631771) (lf 1925325) (lf 16040943843) (lf 3162443)) (node (lf 1315075282931302404) (lf 9002984002601856041108) (lf 1007733) (lf 3539325)) (node (lf 35737416605713) (lf 68725718556749) (lf 17114816731) (lf 131952938975276))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 811075) (lf 9003074083391570215076) (lf 3195163)) (node (lf 85837127663781805736280076) (lf 8707854109071898083468) (lf 139104396091627) (lf 3490135)) (node (lf 1908901) (lf 1777753) (lf 2007267) (lf 983047)) (node (lf 12684927125) (lf 139103053717709) (lf 2089087) (lf 17046683702))) (node (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 125358017413317) (lf 9076870067985174806694) (lf 3309863)) (node (lf 10805829787) (lf 132505178579089) (lf 8855504637150434525356) (lf 3457381)) (node (lf 26941055131661) (lf 53332287234073) (lf 16980549861) (lf 15435874328)) (node (lf 105016045559963) (lf 105785658223678075989245982) (lf 8523751489) (lf 647232)))) (node (node (node (node (lf 1409359877) (lf 13422420040) (lf 1409359877) (lf 1409359877)) (lf 103916399599773) (lf 1013431976714764448) (lf 3293443)) (node (lf 1237015) (lf 119311039013063) (lf 16175145161) (lf 3375425)) (node (lf 123705863954589) (lf 46734814781461) (lf 62129856946257) (lf 3408249)) (node (lf 7449600047) (lf 16846135515) (lf 2056315) (lf 138548935098396))) (node (node (node (lf 9739988966106397196292) (lf 16107044943) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 69823216705583) (lf 107598678076773038304280644) (lf 3260687)) (node (lf 102815008792731) (lf 128657491869900) (lf 1941613) (lf 3342667)) (node (lf 15369347237) (lf 52232641470487) (lf 974947) (lf 3539327)) (node (lf 11216124826914795126800) (lf 105181121531399715726917660) (lf 2072701) (lf 524342))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 55531042054213) (lf 57731273252903) (lf 3440925)) (node (lf 103914654638229) (lf 909391) (lf 139104127639725) (lf 3178845)) (node (lf 1400875) (lf 66526963769431) (lf 2023635) (lf 11543085080)) (node (lf 11437512784544503578662) (lf 8265136760400524181660) (lf 140204310388927) (lf 13893058618))) (node (node (node (lf 14027202705) (lf 138553766936676) (lf 14027202705) (lf 14027202705)) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3522861)) (node (lf 10671579287) (lf 132506252353681) (lf 1957999) (lf 3408231)) (node (lf 59926672416805) (lf 119311441764553) (lf 2007269) (lf 17046683672)) (node (lf 1126003273486385306) (lf 140202833862871) (lf 8389599297) (lf 15033172032)))) (node (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (lf 16980091053) (lf 1859683) (lf 3424517)) (node (lf 47832447049751) (lf 8560226109437932765320) (lf 8255299691) (lf 3547567)) (node (lf 123156108116112) (lf 102762974708232082422267924) (lf 132507192107185) (lf 3506553)) (node (lf 12819226795) (lf 9224371956933029675162) (lf 8523833403) (lf 11543248940))) (node (node (node (lf 24740957921293) (lf 16912449615) (lf 24740957921293) (lf 24740957921293)) (lf 105015844126878) (lf 107598678076771388835266596) (lf 3277077)) (node (lf 120409073901723) (lf 14832771277) (lf 68726792478765) (lf 3375445)) (node (lf 10846928735012479320070) (lf 103367511432038939215052822) (lf 1007699) (lf 10469212167)) (node (lf 16174686381) (lf 139103053766869) (lf 114852565098911132447113276) (lf 14227767350))) (node (node (node (lf 1187857) (lf 14362280022) (lf 1187857) (lf 1187857)) (lf 55531042021381) (lf 108203214755541699262988326) (lf 3490079)) (node (lf 8117414155484147122316) (lf 1958095) (lf 139104396091597) (lf 3318163)) (node (lf 10994736874783114616866) (lf 66526426882073) (lf 1126035163149254866) (lf 548888)) (node (lf 1531963) (lf 69825498701915) (lf 1148555360443547838) (lf 125356808634426))) (node (node (node (lf 1269911) (lf 138553901154406) (lf 1269911) (lf 1269911)) (lf 126457663258823) (lf 66528037642341) (lf 3359031)) (node (lf 14966841503) (lf 5839167571) (lf 132507192090855) (lf 3441003)) (node (lf 90673421238059478307651596) (lf 123159866687688) (lf 8121147495) (lf 10469507100)) (node (lf 35738222026781) (lf 140202699579551) (lf 8121098305) (lf 983104)))) (node (node (node (node (lf 188423) (lf 138551887888456) (lf 188423) (lf 188423)) (lf 35738356244535) (lf 7181492323) (lf 3547567)) (node (lf 10330573011789929414664) (lf 745551) (lf 16040960235) (lf 3375433)) (node (lf 87650737709102135901454371) (lf 119311307415701) (lf 8892402629997261095088) (lf 3375485)) (node (lf 16040583343) (lf 68725718605909) (lf 16980599019) (lf 116559775957036))) (node (node (node (lf 94568470151309) (lf 117661971955796) (lf 94568470151309) (lf 94568470151309)) (lf 11806208975238779502624) (lf 9003074085041039229124) (lf 3424537)) (node (lf 18143888236557) (lf 13758931085) (lf 68726792429613) (lf 3539285)) (node (lf 1368229) (lf 9076798002144061571222) (lf 679987) (lf 13422362631)) (node (lf 3691405347) (lf 123709890928797) (lf 1139548161054703804) (lf 15435874358))) (node (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 125907840344261) (lf 9076870068535266394278) (lf 3178789)) (node (lf 6375596059) (lf 101553901350691461298487312) (lf 139104127590573) (lf 3514795)) (node (lf 128654538801323) (lf 66526426865737) (lf 8121131093) (lf 14227767320)) (node (lf 94905178124558541550665754) (lf 69825364451415) (lf 8523849793) (lf 138550948364346))) (node (node (node (lf 15944596496389) (lf 139654083887216) (lf 15944596496389) (lf 15944596496389)) (lf 40136939708425) (lf 128108608659657) (lf 3506487)) (node (lf 35736342749209) (lf 14430150867) (lf 132507192058031) (lf 3309935)) (node (lf 6936768500368374268044) (lf 6241869907) (lf 7986798679) (lf 13892812828)) (node (lf 68723570860061) (lf 106389051217826615441096736) (lf 14167666970339222224960) (lf 14227767363))))) (node (node (node (node (node (lf 286727) (lf 983107) (lf 286727) (lf 286727)) (lf 12685107373) (lf 123709890961569) (lf 3252619)) (node (lf 1286293) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3506491)) (node (lf 35736342700049) (lf 1794259) (lf 8855513644349823500462) (lf 3539315)) (node (lf 3154468903) (lf 104576584825608357357961242) (lf 16577781975) (lf 126454307012636))) (node (node (node (lf 40133315338245) (lf 15033172047) (lf 40133315338245) (lf 40133315338245)) (lf 34638576148527) (lf 128658297356515) (lf 3162383)) (node (lf 50031738724379) (lf 1794255) (lf 16040943787) (lf 3195211)) (node (lf 1417381) (lf 9003002017000365523092) (lf 958563) (lf 3359103)) (node (lf 62126769446957) (lf 51132995575837) (lf 17114816699) (lf 11543707692))) (node (node (node (lf 9961593105864873607174) (lf 14228062292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1613893) (lf 9003074085041038983332) (lf 3277083)) (node (lf 85837127663780156267462668) (lf 663631) (lf 132507057873069) (lf 3539287)) (node (lf 1450121) (lf 48934106603593) (lf 2007251) (lf 16912449543)) (node (lf 134153036398740) (lf 139103053717661) (lf 115457101795695841518534718) (lf 12482773050))) (node (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 125358554316997) (lf 1908841) (lf 3309867)) (node (lf 10805829783) (lf 132506252353737) (lf 9298240007368015970476) (lf 3506533)) (node (lf 59926672416811) (lf 66526963769369) (lf 16980549845) (lf 16107044888)) (node (lf 105015911211163) (lf 123710025195735) (lf 8523620417) (lf 1695808)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 139100906021037) (lf 1013431976714698912) (lf 3326211)) (node (lf 30238650343447) (lf 128107132035271) (lf 1925227) (lf 3408193)) (node (lf 123705863938193) (lf 102762974726248130400632900) (lf 7584211025) (lf 3424633)) (node (lf 11879702699) (lf 14832853147) (lf 8389615723) (lf 139648446742556))) (node (node (node (lf 9740205138888510980100) (lf 16107823216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96114251527134608856825886) (lf 107598678076773038304280612) (lf 3293455)) (node (lf 12550643867) (lf 1679437) (lf 62129722712109) (lf 3178833)) (node (lf 1368103) (lf 103367511432038939215151174) (lf 974931) (lf 3244417)) (node (lf 132503030849709) (lf 123709890978005) (lf 8389501021) (lf 13422362678))) (node (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 46734143692805) (lf 56631493189671) (lf 3473693)) (node (lf 6936696433977169445004) (lf 1712335) (lf 139104396091621) (lf 3277149)) (node (lf 32438747504683) (lf 53332287348761) (lf 2056419) (lf 442392)) (node (lf 11437512784544503578646) (lf 9298154428528259072156) (lf 140203773386943) (lf 116560715481146))) (node (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3178801)) (node (lf 12819095707) (lf 8265082710607389065360) (lf 62129856929895) (lf 3457383)) (node (lf 59927477723173) (lf 123709622509769) (lf 2007253) (lf 94568469331996)) (node (lf 1126004372998013082) (lf 123710025162911) (lf 8389533761) (lf 15301640256)))) (node (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 16980091037) (lf 6913040483) (lf 3449251)) (node (lf 10256777044239291965446) (lf 8560262142083443769480) (lf 7449960491) (lf 3178821)) (node (lf 2617548835) (lf 102762974726246480931749908) (lf 132507192074417) (lf 3539321)) (node (lf 16040452267) (lf 1810525) (lf 8255266875) (lf 11543273516))) (node (node (node (lf 24740957888517) (lf 16913129596) (lf 24740957888517) (lf 24740957888517)) (lf 4362592317) (lf 107598678076773038304034852) (lf 3211543)) (node (lf 14698373275) (lf 15906513101) (lf 62129722662989) (lf 3391829)) (node (lf 10847144907794593103878) (lf 122610110881991) (lf 1007667) (lf 11543085063)) (node (lf 132503030833297) (lf 139103053766813) (lf 139105067180221) (lf 14362001462))) (node (node (node (lf 1140957193) (lf 138552827412566) (lf 1140957193) (lf 1140957193)) (lf 97926090784102505085681668) (lf 108203214782563297027211302) (lf 3522847)) (node (lf 8117414157133615890572) (lf 1712209) (lf 139104396091565) (lf 3342687)) (node (lf 102816082665643) (lf 53332287332425) (lf 2007157) (lf 13422362648)) (node (lf 34638576050203) (lf 53332690034719) (lf 1148555359906676926) (lf 126456320278586))) (node (node (node (lf 1728667) (lf 139653412798566) (lf 1728667) (lf 1728667)) (lf 126458200178887) (lf 66527500738633) (lf 3408183)) (node (lf 1318945) (lf 6107603027) (lf 140203907735787) (lf 3162479)) (node (lf 90673421238059478307602444) (lf 123159866671304) (lf 8121147479) (lf 10469531676)) (node (lf 68723839311931) (lf 8265145767599913156766) (lf 8120967233) (lf 16912449600)))) (node (node (node (node (lf 319495) (lf 139651399532616) (lf 319495) (lf 319495)) (lf 69823350956091) (lf 6913024035) (lf 3383707)) (node (lf 10330573015638421454856) (lf 876623) (lf 15906726115) (lf 3408201)) (node (lf 1351717) (lf 9003002018649834406084) (lf 1085498367919390896) (lf 3391869)) (node (lf 1450033) (lf 51133398294557) (lf 16980599003) (lf 117659287601196))) (node (node (node (lf 112161729937549) (lf 123159530176596) (lf 112161729937549) (lf 112161729937549)) (lf 565315) (lf 9003074085041039229092) (lf 3473689)) (node (lf 51129237069845) (lf 15906611405) (lf 59930162339885) (lf 3359063)) (node (lf 1450151) (lf 9076770979996205891734) (lf 111830139851395718072385586) (lf 14362001415)) (node (lf 3959840803) (lf 139103322218701) (lf 1139548161054572732) (lf 16107044918))) (node (node (node (lf 5436088337) (lf 131956428636256) (lf 5436088337) (lf 5436088337)) (lf 125908377215173) (lf 8781695141208057757862) (lf 3309861)) (node (lf 6375596055) (lf 123709085556937) (lf 130307497500845) (lf 3375461)) (node (lf 128655344124075) (lf 48933972287513) (lf 8389566565) (lf 14362001432)) (node (lf 94905178124558541550600218) (lf 52232909938719) (lf 8523817073) (lf 139650460008506))) (node (node (node (lf 46731190542357) (lf 16912449656) (lf 46731190542357) (lf 46731190542357)) (lf 57729259986953) (lf 15638257893) (lf 3522871)) (node (lf 18143888220177) (lf 14698586323) (lf 140203907735727) (lf 3482023)) (node (lf 8707709976289488486564) (lf 6241869851) (lf 7986798647) (lf 116558702215196)) (node (lf 35738221912093) (lf 123710025212121) (lf 3162371) (lf 14362001475))))) (node (node (node (node (node (lf 1161964990027055108) (lf 16912449603) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12685107357) (lf 123709622460577) (lf 3260675)) (node (lf 1745045) (lf 114912455614661) (lf 16175145189) (lf 3522875)) (node (lf 53328528744465) (lf 1744981) (lf 9372022478413690945710) (lf 3252619)) (node (lf 4228243495) (lf 14967087323) (lf 139654554501334) (lf 131951865233436))) (node (node (node (lf 40133852209157) (lf 15301640271) (lf 40133852209157) (lf 40133852209157)) (lf 34638576148511) (lf 1876069) (lf 3211535)) (node (lf 1270046982769180699) (lf 1925327) (lf 15772442795) (lf 3244363)) (node (lf 15369347237) (lf 9003002018649834291348) (lf 958547) (lf 3383707)) (node (lf 62125695672337) (lf 68725718556701) (lf 16846250171) (lf 138550008840236))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 46734412161093) (lf 1892455) (lf 3375389)) (node (lf 85837127663781805736230924) (lf 647239) (lf 139104127639781) (lf 3359067)) (node (lf 1908913) (lf 66526426882133) (lf 2056439) (lf 17046683655)) (node (lf 30239992635415) (lf 139103053652125) (lf 140204578824383) (lf 109963645616186))) (node (node (node (lf 11879587985) (lf 131956697071716) (lf 11879587985) (lf 11879587985)) (lf 1630279) (lf 62129454243941) (lf 3440941)) (node (lf 12819112095) (lf 123709085524113) (lf 9298226494919463764140) (lf 3539301)) (node (lf 59926403964965) (lf 66526426767385) (lf 2072821) (lf 983064)) (node (lf 1126004373065261226) (lf 140202833862875) (lf 8389599345) (lf 14227767360)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 139100906021021) (lf 1013431976446263456) (lf 3350935)) (node (lf 47830836387863) (lf 128107668906183) (lf 7449976939) (lf 3440961)) (node (lf 88521290514576) (lf 102762089264516544363790356) (lf 132507192107241) (lf 3449251)) (node (lf 12819243183) (lf 14967070931) (lf 8389615707) (lf 11543167020))) (node (node (node (lf 13490069641) (lf 983119) (lf 13490069641) (lf 13490069641)) (lf 140200551866543) (lf 107598382910851810972958756) (lf 3326223)) (node (lf 120409073885339) (lf 6241755205) (lf 68726792478821) (lf 3211601)) (node (lf 56628540137507) (lf 103367511432038939215151126) (lf 974899) (lf 3277185)) (node (lf 16174686383) (lf 139103322218715) (lf 8389500989) (lf 647222))) (node (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3490077)) (node (lf 8117288054694580748428) (lf 1695943) (lf 132507057823949) (lf 3211615)) (node (lf 32438613270563) (lf 66526426882121) (lf 2056403) (lf 12482723864)) (node (lf 11437512780695877238806) (lf 1826911) (lf 1148555360443678942) (lf 117660227125306))) (node (node (node (lf 1237141) (lf 131956831289446) (lf 1237141) (lf 1237141)) (lf 127008023060679) (lf 62129454243913) (lf 3211569)) (node (lf 12819095703) (lf 8855378520966094717072) (lf 62129856897071) (lf 3506535)) (node (lf 59926403915789) (lf 123709622493385) (lf 2023543) (lf 10469425180)) (node (lf 1548349) (lf 140202833862815) (lf 8389402689) (lf 15435874368)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131954818023496) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1135011022429847708) (lf 7181475939) (lf 3514795)) (node (lf 14362591383) (lf 8560262142083443753096) (lf 7181459499) (lf 3211591)) (node (lf 2886000675) (lf 102762974726248130400518164) (lf 1085498367919587536) (lf 3187075)) (node (lf 12819226791) (lf 53332555817045) (lf 8255135803) (lf 109962706092076))) (node (node (node (lf 42334217805837) (lf 17046683727) (lf 42334217805837) (lf 42334217805837)) (lf 4362592289) (lf 130307497681093) (lf 3375385)) (node (lf 981886983952629915) (lf 14832738501) (lf 62129722662957) (lf 3424597)) (node (lf 15503581351) (lf 9076798002144061571270) (lf 811091) (lf 12482723847)) (node (lf 16174686353) (lf 123709890928845) (lf 139104127525053) (lf 15033172022))) (node (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3391779)) (node (lf 1302559) (lf 53331750395977) (lf 132507057627309) (lf 3375457)) (node (lf 129205167038635) (lf 66526963769429) (lf 8389599349) (lf 647192)) (node (lf 94902964506261946789871642) (lf 53332690001951) (lf 1148553160883421374) (lf 131953878499386))) (node (node (node (lf 115459056910484) (lf 16107110512) (lf 115459056910484) (lf 115459056910484)) (lf 1646665) (lf 66528037642313) (lf 3424567)) (node (lf 18144022470681) (lf 6107619411) (lf 132507192090799) (lf 3211631)) (node (lf 103915728511147) (lf 1794139) (lf 8121147447) (lf 109961632350236)) (node (lf 33539064438813) (lf 9371950412022486253726) (lf 7584096321) (lf 17046683712)))) (node (node (node (node (lf 581639) (lf 14227767375) (lf 581639) (lf 581639)) (lf 35738356211759) (lf 15504023779) (lf 3178761)) (node (lf 10330573015638421438472) (lf 12175328519692063703106) (lf 16846266603) (lf 3457353)) (node (lf 55528357404707) (lf 8117540287063797563540) (lf 1085498367650955440) (lf 3416479)) (node (lf 35737416622125) (lf 53332555767837) (lf 16980598971) (lf 123156845821996))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 581699) (lf 8707908163813707907236) (lf 3490073)) (node (lf 85835946946058649289785356) (lf 14832738445) (lf 68726792233005) (lf 3408215)) (node (lf 11879637129) (lf 9076798002144061472918) (lf 2023669) (lf 15033171975)) (node (lf 1548437) (lf 123709890863261) (lf 1139548160517701820) (lf 983094))) (node (node (node (lf 82209907429036952849055752) (lf 15033368672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 125908377247941) (lf 9076843046387410583718) (lf 3211559)) (node (lf 6375858207) (lf 132505178579145) (lf 139104127393965) (lf 3391845)) (node (lf 1417261) (lf 66526426865689) (lf 8389566549) (lf 15033171992)) (node (lf 94905178115550791936065562) (lf 105784551419033653416149022) (lf 8523817057) (lf 548928))) (node (node (node (lf 46730922074117) (lf 17046683768) (lf 46730922074117) (lf 46730922074117)) (lf 57729259970569) (lf 132506789404873) (lf 3359035)) (node (lf 35736342732825) (lf 1745107) (lf 140203773485287) (lf 3359091)) (node (lf 8707709976289488486540) (lf 6376087635) (lf 7986667575) (lf 117658213859356)) (node (lf 68723839311917) (lf 123710025212113) (lf 3187075) (lf 15033172035))))) (node (node (node (node (node (lf 872488965) (lf 17046683715) (lf 872488965) (lf 872488965)) (lf 16980091067) (lf 1013431976714764496) (lf 3285391)) (node (lf 14295474325) (lf 119310502125765) (lf 15638241481) (lf 3277119)) (node (lf 53330676293657) (lf 51132995625029) (lf 1974385) (lf 3375481)) (node (lf 7449468967) (lf 14832853203) (lf 13872496543863466164312) (lf 10469965852))) (node (node (node (lf 40133852274697) (lf 15302516836) (lf 40133852274697) (lf 40133852274697)) (lf 69823216705591) (lf 55531981545509) (lf 3244303)) (node (lf 1270064574955225115) (lf 1925339) (lf 9224444023324234498218) (lf 3260747)) (node (lf 1876133) (lf 1761367) (lf 958515) (lf 3408255)) (node (lf 62126769446929) (lf 105180088500219139439820828) (lf 16846119099) (lf 139649520484396))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 55530505183301) (lf 57731273482311) (lf 3391773)) (node (lf 103914654638235) (lf 778319) (lf 130307900350637) (lf 3490139)) (node (lf 1044931881714614408) (lf 48934106603545) (lf 2023651) (lf 10469212184)) (node (lf 11437260579116744491030) (lf 9298167940976811344076) (lf 140204578693311) (lf 12482895930))) (node (node (node (lf 14027071633) (lf 15301804132) (lf 14027071633) (lf 14027071633)) (lf 56630687899719) (lf 66527500755045) (lf 3457325)) (node (lf 14966595743) (lf 132505178546321) (lf 9298240007367613317292) (lf 3359079)) (node (lf 26941055082509) (lf 123709622509781) (lf 16443547861) (lf 16912449560)) (node (lf 1126004373065261210) (lf 123710025195679) (lf 8389599329) (lf 14362001472)))) (node (node (node (node (lf 4630618117) (lf 123158724870216) (lf 4630618117) (lf 4630618117)) (lf 12684992669) (lf 1013430876934635680) (lf 3416479)) (node (lf 47832447000599) (lf 8560262142083443769540) (lf 7449960547) (lf 3522881)) (node (lf 123156108132508) (lf 102762974726248130400632852) (lf 132507192107217) (lf 3473785)) (node (lf 16040468655) (lf 14967070875) (lf 8389615675) (lf 102266124582956))) (node (node (node (lf 13422952585) (lf 1695864) (lf 13422952585) (lf 13422952585)) (lf 140200551866527) (lf 107598678058756990325784612) (lf 3440913)) (node (lf 14698143899) (lf 14027432133) (lf 59930565189677) (lf 3227987)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 1007715) (lf 196615)) (node (lf 11879686289) (lf 123709890977949) (lf 8389369917) (lf 1695798))) (node (node (node (lf 113261375897744) (lf 131955757547606) (lf 113261375897744) (lf 113261375897744)) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3522845)) (node (lf 8117414157133615939732) (lf 1827023) (lf 132507057823917) (lf 3277151)) (node (lf 58827831877675) (lf 48934106505241) (lf 1859795) (lf 524312)) (node (lf 11437512784544503480342) (lf 53332690034775) (lf 1148555360443678910) (lf 123157785346106))) (node (node (node (lf 1269909) (lf 15436021862) (lf 1269909) (lf 1269909)) (lf 117661570236615) (lf 66527500755017) (lf 3244337)) (node (lf 14966579351) (lf 1728595) (lf 110621361578709332567638062) (lf 3539303)) (node (lf 90671650296583557193433100) (lf 119311374647496) (lf 8523817079) (lf 102265050841116)) (node (lf 35738222026797) (lf 140202699612375) (lf 8121098337) (lf 16107044928)))) (node (node (node (node (lf 73735) (lf 13422755912) (lf 73735) (lf 73735)) (lf 1564735) (lf 6778806307) (lf 3522821)) (node (lf 10330573015638421454868) (lf 647245) (lf 109412288176133265261609002) (lf 3227975)) (node (lf 6644129827) (lf 121510330785989) (lf 1085498367919587504) (lf 3219847)) (node (lf 16040452263) (lf 53332555816989) (lf 17114833147) (lf 13892943916))) (node (node (node (lf 95118293082253) (lf 17047347326) (lf 95118293082253) (lf 95118293082253)) (lf 4362575905) (lf 134706081079493) (lf 3408153)) (node (lf 1286173) (lf 15906480325) (lf 68726792429645) (lf 3473749)) (node (lf 15436464295) (lf 8191327264458147414166) (lf 811059) (lf 524295)) (node (lf 3959873587) (lf 139103322218709) (lf 1139548161054703836) (lf 15301640246))) (node (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 117111747322053) (lf 9076870068535266394310) (lf 3457315)) (node (lf 2080595991) (lf 53331750363153) (lf 139104127590605) (lf 3490145)) (node (lf 102266259734699) (lf 53332287332377) (lf 8121131109) (lf 1695768)) (node (lf 94905178124558541550665770) (lf 69825498701855) (lf 8523849849) (lf 12483231802))) (node (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 44535120453701) (lf 132506789404901) (lf 3473719)) (node (lf 35736342749213) (lf 12470404365078758056002) (lf 140203907735783) (lf 3285391)) (node (lf 103915728511117) (lf 6376104027) (lf 8523800631) (lf 10469629980)) (node (lf 68723570860077) (lf 1843297) (lf 14167666970339759226976) (lf 13422362691)))) (node (node (node (node (lf 1122313) (lf 14228774996) (lf 1122313) (lf 1122313)) (lf 35738356211743) (lf 15772459235) (lf 3211529)) (node (lf 1269787) (lf 1794253) (lf 15906726059) (lf 3490121)) (node (lf 55528357404677) (lf 9003002018649834406036) (lf 1085497268139327664) (lf 3441021)) (node (lf 62126769446959) (lf 53332555702301) (lf 17114816747) (lf 125355869110316))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 680003) (lf 9003056068993060733092) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 15906480269) (lf 132507057873125) (lf 3473751)) (node (lf 1450149) (lf 9076798001593970114710) (lf 2056437) (lf 15301640199)) (node (lf 2007229) (lf 139103322218653) (lf 1139544861982818492) (lf 16912449590))) (node (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 116561924391109) (lf 9076870068535266164902) (lf 3227943)) (node (lf 86441664369572614550798358) (lf 132506252353741) (lf 9298240007368016167084) (lf 3424613)) (node (lf 26941055131685) (lf 66526963769417) (lf 7852564565) (lf 15301640216)) (node (lf 105016045559979) (lf 105785658228184424664121374) (lf 8523817025) (lf 13422362688))) (node (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 99135754527527676485877828) (lf 16175145191) (lf 3391803)) (node (lf 53328528777241) (lf 14698602707) (lf 140203773485231) (lf 3391859)) (node (lf 8707709976289488437388) (lf 6376087579) (lf 17114783975) (lf 123155772080156)) (node (lf 68723839311901) (lf 123710025179345) (lf 3195139) (lf 15301640259))))))
set_option maxRecDepth 524288 in
private def p2460461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e242ac877b0aae1e0412e86470aa616da18bc2870ab21dec2ab87810aaa1e242a98779111611042a3854b0a9e0c5c447c0850645222e14385570f0215544a2878888f3107412d8479087d0a1e3bc888f08c625243bf82870eea11d43c2846f0f0611cc3c0841d12d20b7c4aa84f70afe222c22b85cd07d209ba4b4c88f050e1dd4237878308e61e0420e84750f0a25243bf84630ef21dc42ef878b09ee15fc28a8457099a09bc445896787d217324abc3e3080d0a1e4ab888f12921dfc4b6836b08c61de44b8896705120a1c139842112d225ac3c284710f021584262843892e325243bf8779113e255444789490efe118c3bc859712e21e0423884670f0a1e0c171893f09ee15fc44985cf0b9a03c402749718b2e15842db8945899625124b6c945111e25243bf84630ef20b8c4b687710bd2177c3c4878b12de227c203840f07da0f9435082a909a214524b7c4f312d525b6231851d0a3e25b43c184670f02132c4ab496d89ee25524b3c88f12921dfc231896d05c61e14238846b0f021e0c20e896908ae15fc4b3496d911e118c4b6878308d6119c3c28781097e1454279895492db223c231842112d2115c2bf878b0bb6175c3c2878912d7130428a496989e213f43c289678bb61e2a4b2c4f10842115a180c3010669258e1f285cc92c30bec18d495f835a013a4aec4bf12b7107c21c49598a96173a447c88f0aea1db248ac5971229255e3c485e90ee1223e44789558f16177c3b849538912147a447c587111e1df41a8874692a317c43c2494f84ae0c6a4a6c4c1128d223e447894b8efe25262f98770928f1344154488f8b020fa444789458f0a17c43b8488f86821de43b885e90f12165c2e685d109f613cc44f8409080e039444746a180ca063c02745fd8bfa1a8414e43078a760c1c21444558aae104c21541118e2e17fa087c5bd0b7613042688454808b043c0228110891b1234247842892870a0402c827e928316440eb493f89f606b428e493d8e3e1ad638686b48b7b16f429f85be92770bbc19c493984b610e249bc06f038524d626e82a88d471a8c14e4933824e070a498c123125f020c0e1464d8406079a30ac6150c9924b60f787d8925717cc42f4929845a08bc02749278fd6132c3f7492587d216042e84923844e1fd2490c54d0671247e1e1856305f20c7a48ec59d0b4621fa488c5df0f1505be0f381e901ca05ba477c56510f5008610685ba8017002c01087470eca1d3c2f985e90bbe1d743b387690aca0efc10988e78b2e16ea470c91904c519962f6887a8c8f166422ac59b055105be0c8804e80471c74323400b80460084470875311de0084011875311c201443b2800b0be21d8c0b785f30eb905be05b836d05c617a448d83b70ecd0156265843a801700843b280230ea6238402b80550016002400680070eb217cc2ac875d02de0d041b5875b05e20c4435a86130c9219942f885e90bbe1d8c3b3876905c615942cb84550e9207ec0b980c50eaf12a41c985b688ab06c4269851e82df0084004805511c21d942f9875d0eae008c3a980b700ae01440058007003e239c3b182e3052a11543a481fb0bd2177c48d87670ed20e4c15a889f111605bc13184c5083e13cc0a484a688ab048c0d8814708aa244248dc407081e039c0864919856e0ad42db48e78042239c47049178b2e16da48ac4f70b9d244e10c823892230b8c14a8263121f0adc28f433b84da160c19d4455899e0b8c28c8293032e115409b490d8be617c442d490b8bea2172484c41308ce10ba370c6e10df61ada483c18d01ca013a327c6190c9d199e37d8666911b223436e49058e3a1b72481c35511e60c52480c4d30b7123fe17d831e91fb16e42df8599114d23ee1a2864b85e20c420b7c16f018a199c37d864a91df122447748f987d223de2c08338862b0e741aa83148c831c5c32048f5810a238a479c8eb0b0d23c63c881b10fdd0f9e1f3839091df239c3b148ed862223ae451870891d30b8c14948e78be21d92472c2e3081d238e17e807491c300843a746df8e1a1b7a46fc5650ad6211246ec1cb012e19c633887250c69236e021829d0c4a236638b86a291af0f0c2dd48d58b2e16e2391c3b7063d1b5e36c86d68cf7186433d44a58e4a1c8a211c4a50845234e386870a862f229c20f8441062e1542468c6e70e0d233e17c83388ceb1c3433a48cd86a22032465c1fd0fbd232617c8334918f1c7431b48c585fa0c7a461c6fd0a751876021802b0c461c5430e462d810e070a306c0430c1a18b2460c4cf025210ea45fc19b0a3d22f60ad817c8e371c7438d48bb85d2102a45cc8b30e0d0c0e1818550916f0e44038833e8dcf1c9437348b58d1222ce392867091631c2c386868c915f031405f8033014222b600280430bfe1c5c31248ab800a180c30048a98df61b82347c6190d1d229e1d883c10551229604481ca91471c7435948a184be10e244fc3ad07760aa244ec045008e08c244dc07703852266130831a912f06440ef8156912b0edc2db489385d206d428e4891853a1aa4305c0050c1a182a031c063028d223e174804e911b1c74384466b808606a431187150cd5222e2cf85a1055122260858109009d0c3618685250629221e1d983c5055113b609784ed089d2216196853903950d261a483630eb5220e12d831a91032204431846b10c92206238846710d9) (ReplayFast.packedGroup 6 0x90420d4601868a180230ec0170c3918ce1a386328613149418443158ab20c52276c57b09d914062bf8500914f0bec453445588ce1152484c55912d123ee2ac88fa9183155c4844131803604c2099c01b02650bde11f82f689df0b242774255847609521f0c2c707c10f7616383dc87bf0b1c1ef42538476094a015c017005500a600b802884d700741354269803a09a216cc2c305b1024e00c8092911715a446046a185a21a8223cc56708f10bb6167888a85970b2c17642eb85960baa281c2d10a050fd616783f487e70b3c1f9450585a214124bfc19312fd0b96172804e935f0fa420448d98b0609b422b463385e2023c19646298c52010a088c005022218ca14ec3dd053a236436645ff8bfe00124d6c70f115210ca342c6910d0919f6392867c920f019448349ab8a9611624d4c3e9134f0b8c1b5840691871c9446141ab836606ac02749a5868a0d743ad49a387120e142e8417d85760af40be49a185620aec28d499f899e10f24cec5a5093e07924cdc4730b0d2666267812508791a1e27e85ce867b0b3c165840c866f0cdc2a4833c845708ac34380428c531bdc314499789ee25644bb49738ade25ca1aac35506ba1d724cac11b028d264e1c4838b03cd26462b985750f65263e26a851a931b11f427b851c879702dc1e5498b89e6130c28d49218b020fa41b589210ba10c2629a8309085d2626178830e930f147428f82bb09320aa22eac6bb0e0d174e2ea85450ba5261629e85cc88870b44165851c887b110c2a0843c93070bc419743c7854e0f1a280c1350a0211624c0c41d12ed25fe251815892fb02ac067497b8a7a150427b847d08b117ee38a85fb00091886382862091d723ac18549778afe13dc22b49718a8a14f426885b68d531aa414e49458932147249ec203038523f6463830e916b0be41b4831e914f0ec41c8432585ae0a0a18ec31d0a860c9220dc419083622423a2c219036e08e445a861a8e1714c418746dd811622b2359c127087d191e124897a8c7315742d8893d061d186e047857d0395183e1338450860f1c3431c41c18b2e20dc2cc815b108e229c323854d0a9614fc18381c110d50c1e2cb88370b32056c42388a70c8e16743ed854d0a7e183c0f688fd09ba0adc3d3832303ea0c1a307c597106e16640ad8847114e153429f860f0c27021418f460f8b2e056c423861b10c214fc41b864712e221e4268894510fa155c3fa82110f4e084c3c582df0d661664453859d0fb615341a0836d06ce206c42a87450ae6161c384870b0c1e184c36e868d010a0c8c12185571302147c3e0819b122518fe389809d0c33186431f49718b2e1fd42f8887c8c37165c30d887c8c4b1894021489f8b2e20dc2cc815b108e229c323854d0a9614fc0e0c4d704ba23f419181c10881201e209844c8e8b165c0ad8847106e191c239874504ba21aa359c59702b6211c41b86470a7e201c15b88fd04261fd4359878a900f165c41b859902b6211c453854d0a7e0c8c3b480870f1603f43fa47458b2e20dc323854b0a7e118c23a847310f221ac2688438860f021c3c5415b8b2e21f42cb88370c8e0c1c40d874510d6056c1ae87688e8b135c09389708dfb22e42c346038e0e161a0adc5970fea0c1c40d88370c8e16743ed85990a7e180c231847110f2134416e815b0f4e07bc3a2861b10c2227c4a2851f0426066c0da878b0d6608e434686130c721da448d807b06d6025c42a808f0f81186e2cb85f30fe9180e2cb87f5106e191c29f860310f2134437e861a8e8b08643e046fd8ab2165c183881b091225cc2c3870b0c261a343fa859d0fb6056c3d381ef106e191c16e84d104261e2c28f819b0d66244c3e046b381fa1da230dc9450a3317cc430415b8b2e0c1c40d8489106e191c16e84d10b3a16641088123036205ec28c819302b5180e2cb85f10fe918062b982f10b0e23ac18741298252070a183c597106e191c183886b09ae21f43fa854b0a7e049c21d848512fd0c1e2cb830708e621f2183c597060e21f22dfc55f12ee183c38485870a5214ac21786e106210c1e1ac82490abe165c41b86470556201c3a288350b320c1c08d85bf0e12183c36e860108661e2c2548887042616f22dfc35912e6161a183c3590492157c2cb88370c8e0aac2ce87db100e1d1441a85890a7e1f043b481b70aea161c38387090c36183c37e83070386084c108878b0f4e01ec30143078dba1acc2af85890a7e01dc0de8311061a14d41c98307095216fa301c55f0e0e1c2430d860f0dfa1acc36e860106220c3408f811d0a5614d429c82f312fa0c1a300c6dd0d66157c4bb842f00fe14d420a8417000a0c2c300839b0c061a96352829c9303118c23f87c10ed221cc07e84131212244c0b4842892ff17c443c497d895e22424bbc55f0d661b744bb48c7918e1aca4bdc41308510d4e1ce835292ef10bc29a831086a70d4c4bb49798492192a4bbc249061925d6121830c92e715d43e049718a9614fc243843a92db11ec21d49698ae20d644a5c46f0b0d1a9e3658607853a181c353463d8db218f24a4c5610a96107c44f85b68a5f16c4297842a928b16fc2dc8599113d1aee39286ba8d0f18a437b86869117039c032804e862f097418d4287850e155c3c08127050e155c3c085550f120c5c4a489451115252614385590ef615543c483b71295222e3bc82870aaa)) (q (ReplayFast.packedGroup 6 0x104c3074a89848e093444846278492157c21744eb836e104c2bd812d029a047422886270dd1125e275814f092d28e62bd8267011e28e42264a8792ee13dc13783330b99285e1d783908c8f157c3234321942e0c82542c6ed065d2a0e2ce820703cd0156093805495030e4c2dd4a7f8522098e15b826294fb094430e4a7b8322056253cc4fb0b9d29de16882cf0b9929d61a387e694e7081c3eb821b0fe11c8e1b3872294e30f942d085d094df0e944c449bb8bda17d443b47798ef20aa244cc2f906ce158c1db8898929b15944dd4481905e253222fc583090209b422f49e58b4216044f24a6d83ea0762472c36d11c918b62b5862c94d70c444f7c5350851105620a89ee94d317ec3498252912b158c44a4a6787d2160419a49158afe2452532c5ff0cd9298e23b841d0ac210e2445c47711152986278842111b1297e278842108b1221e3e48886930311dc4c049398ace24e252ec4f70afe173407885ce94b71f5c2f487c294b3122428e4a5788aa2956446858694a700b41484a518e0e2422527c71b11460c2c29885b0949b186404d4a4b84ce0cc2524c6cd07bd291e2bd808f069e099c523832f0a7214d40e68a0708a1291e2bd86c30d7e19ec32a81cd0a6e1142522c539065d290e2bd808f04ce260a520c07d0bfd18b6107862c936f10a44db827e947f228c1854a3d87aa0f3c46d4a3b8caa1ada4acc57f09ee25642304a398dda0cc251bc2b504c528d613f844d0dce1a62519c2f9063528c629a844c945f10842a84a2d87620c7a515c535086128a6373844c831f147c28a818f0a09289e2cd83b10b75194e329878e944b16642dc46e188521b841854a2381fa0c3c510c8c7012d287e19689b3012d287617c8550943703fc04b4a19856a10f2376c69d0dd9285e18f82b504c1246648c8260942b17cc3e74a138382274a508c48500a9283e328871e832f06540cb85ce941b02ac0f349fb8c3627ec319495f836a257a505c02511590c061f4830094130b8c14a4a078caa19da172c409081e0fb41724a0585ea2242501c33111561a9635283db0c21263e0dc85fe85c3023c1a881cf0cf222cc34e8707065a14942c341b383660b844c749ff8ace096c4ff843e94030fa446449ff8a82153c19044ff89fe173a4fec4290a6a0c2a4fdc69d0cf1192e1a3864a93f3083c4974989868e2622247c48f118527de05080f5017d089611282230c2127d62a184389117107444549f3882a10a24ebc1b70116275a4f8c4f30b3e17324f7c6a5082e22aa4f3c3e913cd27b6179830a8d4f0d9440543a78d4e0e9a4f5c9b906ee236a4f4c8250ffe1cfc46d49e786d610224f2c2ff0aa1278e013809c93c313dc43849df820618424eec40b13b70b8c40c49d98ad221a24ebc2250395275641982a8903f207c15449d38ac2132c2db49d18b32166c44148279392209a4e7c88309a21fba4e6c2df0815272e26984dd128d272626584d7128f20ac154482790ca209c4a344d989a613624e3c2e3081527163d084cb0f3d2336466879087531b241d449c384261dc2351c21104261daa26cc4d910c9095635485fd0c161a4c0dd86a304a91b2e34f86c9861e0ab418843a98c0e1b2c1d443dd8ab2044430b86290d921b3c1ee82f111f60c3c15683a8938317fc32e4377847e08ec188411185e60ddc187409385e2044404949bf862209442ff49bd81061e221cac2f3072a0c3a087c82f021d26ee10985ba9373006400b8098936f241434d46e58dca10ba4dac10701fa1dfa3d7c7af055126ce35d86349363228c186469786ae01ec1ce830e84d7184434b826a930f104c228472589a616f21ebc82f0e490f461e883d711b524d63cb89470f4123362dd859b0b7a229e26e84c911071f8c1544663829a075a329c7c90e4918ee329863a82a3001433181508e4b16ec2de85990b3624d238ec6790e2f1a741974715895210aa386c70d0ed607bc3b7470d83e207ec3c747058aee0722381c57f09fa115a0bcc209006e05e2380c53f0a9a0c7a37fc7fd10461cf445646fb85d2103a37bc2e90a3d1bce27e8421094d1bc617d83e50dd50d261a4884906a21d72375c5a707211b6636c88cd0ea51b661a683650eb51b46368875d06ca203a368c36306be1d4a363c3370672160c13846c58ace107c2a846c18ace220a357c2bb056e0c8a1f3c5a70166079a058c2fb0b4e02c41d583e68d47105c461445b88b6151c22f46018ab21802319c57d0c650b362cd88a684e70b34139426f859a09ba138c2cd04e109ae162826a84d30b14134426b847a09aa134c23d04d1010e3688042800b1b4400246058dee181217bc70505ed197e382865e8d2f1c1434b469f8e2e1a8a2ffc7170bfd185e38a86168d231c5437940df8d22037a00ac691002919a634886688ca31c3432846098e1a1822317c71d0c5d189e38e86268cff1c7433f462b8db218aa311c6d90c451a7636c86c08caf1b6434f41198df6046232ac6fb0dd5194e37d869c87071c941c1453b8e0614ea328c7010a7518be37f853a892f1bc424b43838d8a0e0a315c6c707050bde35782f68233195c08c46278caa046206fc65301bd188e32880de80bb18bc02e40438c56010a30bc623008518463138042802b185c00a46098c220052002c609000918163028004915f07d445749698886261a36ec0190db9240e2ac89028837) (q (ReplayFast.packedGroup 6 0x28962408a9713df0eec2db4729821e0eec1d68a9709022892393c1d9013e0e42189c9ef062510be12484130e521c9c3428905128205963238165085d2d162b285890b221f5c103810f0b720eb42404b438a8e129a474c48911d12d061788343054525262658949142114b62968428967f0bc41a2830e967b040c3124b3b81061e1a59cc4890a2922f6242886682fb05f415e89a1032622f2588c5e316210ea61d4870a966f048c0e146538b761674329470b8a421c2a0c2c185089d0f161e283b3110500862ce8020964704ac4e5c01f028d08362ce820d16450ad64e982b513952cce2dd8ab316652cd6011803101792abe2a88393155d2cce4c983c89663107c21d4b2f89820aa258fc61f00550d561b183550eb1169e2a685a70b4a2c7a589cb1310c12bbe20f8aee945b158c17d8a2c965b11cc2464b1588f62c5202ac47f00a92cae1308a3294571b7c35a8a2b0615015620e8054900f119c403499584e20cda219c19b132910b6216852308652ca646087ec80d301a428b4b278f4a07cc3c74b25840e1f5a591c5bb156616e41d98b218982207a0aac0ab02aa0aa2574c3b115d12c7e56f8322963b1e7c1248794957324241248ab8963709244604b0d961a210a4bcc55f12f1067e0cf88da963312241738292958b0ec45624b1784b6120c1474b158ac210fa589c5f310f92c462ef885c826317fc32e8130961f15542ab8868961b157c4334b0b8b7216ec559885b09820ecc154420b8b3a082a00cc019003a0cc207bc0f702021842135c2c504d51cee00c801d13061cea15ac2b504be272a48fc087123d24ae2f4892a961317a42f888768d0f167c3434b078b462832582c7a309aa130c54b4b03899a12fc54b46f98b420fbc2e6406980d20baa09ac135009d136e26d84c7152d082e10585b8800b001437c4b018a2a01a428b4aff876a2a5a57ec5a115bd2bee10b8af989d20f342e94af78eb615e43b04ac38b762acc2dc878b15861e9a57ac5970b9926ae27b89aa8d4f0d7435349ab88fe26aa571c3ab15c52bce27b845a95e317ac43a49ab9356259a4b9c97310f92bbe262844095db133454b4aeb8b3e1b12574c3c105512b9e573886508e62052573c47508e22042572c5a115be10fa571c3b505512b861b5840c95b715841dd8ada95bf09741544add8ace0f0456dc4d7122d2b6612e84db08792b5e2b185bb15660ec454b4ad589ee259a569c2e315a313dc23e8514939f1fbc26089ce959f13ec02742e591120b9246bc1c111ad2b3641d83bf0ef52b2e42c857b0f69116627b8458959321c42bd87be958f167c4ea4ac58782220a4afc57b0af21eca025c04b12bd0aa602582a8920f012c4834929809624a20d5c04b03552526025894882df012c0b7404f8096013a444c04b11112b0e1d984c915212b063df857d10a52ade025899305510f5e1eb87a294ef083455b49f987620f0454b491992320c6a41bc5990b362a5a375c3af05fe1baa419c0f3012d0f5e1eb83bb075a2a5c2cc8a92905f0d6c40b47e390861e1c1e1887a8cb70f0c1d883c10ef118c61ae8586809720bc02585f10fc514b6121829085a3001432d8120859f048c4fc42a384ce0caa040c6050c620202094c569025101360938a10809720bc3f1852d1066177c151804d00960b3c1688837038229dc2e9853d04622afe10385b8935b048c49e4937824618b2382c1b70e0920ae1ac8249135a161a180c089067d0a962c0830085472afc41582a3054a24da53bc59714ed24de41787e3009a012c16782d10462174c2ef8836888703f43a242a5840e16740f482a5027e050422142a58aca24da151c2a3009a0a9455f89c902b12afe419852d8fc617a441741cf8cfe19ca0e3c1cf0a5a071a55ec2f1011e0cba55dc5370a52072255cc88d11812ade2ce856311ad2ad61378460956716e415d85ba8e0b089c38243c785420f1a558c3bf02b616ea557c2ef061d2ab628e82b30a2d2aae138833e955311cc553c24906b228f2552c4f30ba52a8e02186f8954312fc21d4a9f8b4e02b40f34a9d898216e254dc4cd097e2752338c67103952a6610b82190ba22a262d187d6950f135426189d48dd702b437549f58a9e27d2511c1c10ac60ec42db472380f6288a16bc02705ad024e11f809289cf0be439144df89be0a842734255847609521eec2c707b9288e2ae8a2294d715fc54342d786c20b5a534c23b151128e61a78a38947b157c5354885858e28f2352c57d11090b862be82e0867b0b1c35242e5867a0b921e8c2c707a128c62bc8a308c2715ac3094a4f8aba293a531c23b14d1281611f8a04812700640494a438686290a4cbc57f132d0f9e2d383e692b7159c4ad464788d2191a391c5630e45259e2c089669423158450846f187561bc249ac9c91269298623e8a609397132c53149c98992272a4e2c4c51391136626c89c48de7167c379470388421c0a3cbc79705511f263e482a8952f20bc1544a958a8a151c0c88199094d14ee30d867b0a75288e1d28a2285af0b5c08282830c7718ec04d415582aa07a2549c4c90b71286e047834b14352a4641b82a8951f210c17c885094f7104c234842a87cf02cc15383e714f607a2236c46d04ce28c635d86e714620cba546c5470a7a10ea146c33f051a0ce24adc25b090e256a545c4c50b710d4e03d8352930f11a44c3460f88d2) (ReplayFast.packedGroup 6 0x15941038ab30b7216ec0f2849f169d2a860f285cf15662ada514c217127228a45508aaa956f16ec2518ab69557243443a4aa1842e24e45508aaa959f255c3c44aab9416214c3e68565040e239c55985b913262cba550c217127228a45058aa10f9e17cc3eb4aa19272085c539c5810b9e13cc2e883ef14e617cc43d8aa1152d26c64d887089543159453ec207156529ce2c0885f0aca081c2e885cf15660fbc522c4f3055128a6505892510a6213c3e68565040e2acc2dc8b5111cd282e2cb85a30fb126e62cf85a110ea21443c389f7152d26ce1a383270e7626cc4dc426988a6113c13d82688557200c3a0882d152e0aac46d49ff85e2023c50f41ab8356146a4fbc3e913db0b7c1de85d3081613ec44449bd91120ef445d492187d215142a68921155524e62f4893892f317442e783ed159d24e649c87d704321ef2408c04b1021255e1028b06927315dc2f489390bd215dc43e85ed0bd2085c4ab878710ba253c178834716b61c8a4abc217168d24b605b892c929f2494428492d925a08143c349398b4621f2039c0730aa112ce2c68399096524de049892d90fa226658387868f071e2c3bf87850f062b543be4837837605344a045e180ae170c53e40218b3a16e42dd8ab300421782415c5990b360aa2408c02d00d516962d288988dbb26f40e146b5964e07f449646838b360eb44e94675897e0aa212cc2591541198e1cc89ec8bc313045a545c38c8e05a458d45778bbe002a252ca290e0d08860e481cb025e04b436e40bf85f6184a005c811105602fc00583b706da08842f08875112a120417d8613017d08861b683b70ac615344a78836817f204441586751086178443a882b161a2c4405f87870aca084c39440bf8f7a1d9407e85e110ea002c2bb8b1105c620ac1108565168a1ca40f6820704221f5c3d181b70c2a02fc4fd88510cc60a7411c8689094a170c2748b388cc712042da89568c2b0d041b5862b011e214205fc1ed05c603f41e680bf080e1a2c2da8239053b066c4a940bf9146008c1fb807b105a200c1e6840707260eec1d6898913ee02fc0628a97014600d4245829c8b6724dc3c344e78b660db4241893909ce12fc08045b386da153c20f81010d81139e17e86c0890f121c093808513fd10be17e8612862317b442e42578636086e12b82a884070b8c58c891a81270814101876a801720444158565165a20ac2f08875129220ac2b2821b00160d9c273400b8eca205c4158a73040e1f5c10887a304261e1c07e88670bc221d42c881ed043620b43a0880310862c341ad824900f6002c0ce81a1012610bc1c9830d0d621ae433e864f115e06ec33140938aee1ef2005c07b04920d6c07e859104721a24345868d0cfa228c183831116ae027429c802503b205940eb80a100160534049442f90ce210c1248b0d040e1f5c2c882130f0e08443d18a7303da15940cd842f0b6e12a424082ff07c60e4404f87bd036e076434086830d6a1b7c30a8311017a14d40b38430885f081c3eb859104221e8c1098a7303da17042cc859b0b662a5c16f851f0a36118c23f84e910de14140238049021a102c1e685c3085e06dc3de46e585f2291210dc8111056086c33ac5e1129221d210dc8111056159440b876510a20d3c416874110062cec3eb821b0b2225e41db86e50e521c940f682130f461e1c07e87bd036e023c3a2861b033a068433a86790d0218f44a081d9013605340508a0a92f320ac2b28867102e1d9442888430bc221d439482130f0e25e45adc08f0f792cee4158565040e2cb639486e492fb021c4be4899893e07a2273c2f909ce22641db831b037a0adc2de4aff836e186a392c2110e492a86266843c948b0d9c30948118bc621720aacb3b02a9185e30b86ab05b1199e292832e8cbf133421c46099126013a0b9c08f11661aec522861a822b107c550410187562bfa07bc2fb090102e623784671021007600e801b08a1002e0db894103b2052c0a6814f0142028c0058239020203dc05c88db0cbe22ac25d8115023e05cc3338676801706dc4a0814d02961a2434688b3022a197433085ff008601fc019811f04a2002c3044a2b875e2a5a415c5d910f519c63d18b3b135918ae3388b568a430dac1384115836e164408a870489670bcc3154313849e12cc18941658abe059200ac079002912ae239882a841312ac10443a98a420ea20b2c46902c914ee2be853a802b093400a482b8aae20aa48cc5631231125e2af8a2a882b090420a446d8af211b2104c593092d0556104815494ef155c596420d94ee08324d5c5811355110e0f88442962b107458a4b3f8ab22cfa5a0c579168101562b0805484d700741354b19805a2c62307c5790c1d235e2b188d686ab0fdc1aa4aef8ac22bba37cc5810df11a1e2bf8686950f134c5434a9b89962a6a15cc2b904c12d664c781ca96af03f403d8096875314c41d44a2189a6082a4bcc35b01fa01ec5108978967b03e459e4b4d83da1c345aa8b570b762d342dc4b578b32166c3bc4b55877613742de4b53840e16e42dd8ab316a313045a7c3ad05512d362648b4b875a1de2010c3bf0041236646c881893bf03e44ef411583ae04540994b498476090421441558156033c1d783bd02aa169415446e58bc221d200ac033023e009400a86e4968f08145064949824e25220b2c249082619fc482816503ad)))) (q (q (ReplayFast.packedGroup 6 0x53c0a6837f01b2064a0aac0ad0fae163c2f6885d0f7a17ac43a81b70f0e21442c083e902aa296c2a685a10b3e171454b83bd139a2b3c4d38889099a205c0ca8867135621bc138857b02ca0cfc33988a482ab17b442e89b911e5034e53f83af117500ee0568577125e0c9c178834702aa20c4402878910f61efc5608559011e24ac2f98b09092a1f640db89fb0c360f3433986791166228c31e869d0e0e260c2c3826508c622644e3853b0b12164c2ca83a900ee00ec0798889120e026c0cc827b13b6147201dc89d139a21ec0e18123024e00ec43480d308ce0ebc438857f14fd271e23182650822111c4bb8870913327b42e9899709e613ec43889d51112290c1d789dc892b21ec2ac832715821e241788305123a1254116892911120ba436588bb139a10341d789d506de13cc4dd46cb879a172c19686bb0e0e161c2318892892b28343c44155925e0d1c17880ad0aee15742f485ed105a200c3a087bd02aa1f5c2c781b713f6186c29d86730cfe228c0ec81d7022f0dfc06c8495022e064e1ef86cd14821b2a0aac5e90bd621d42f6885d0f7a1e1c19380ad060a168c0c98899045e08b4494888905d2055454f853313f60f344e388ba953f15741938305153e0ba445d840d07260ebc1b785b114fe12a425c85c90a2a120c4334a9f85d21ef4047857d068e0bc41e685cb065a1af4482804b112626ec28d848508fe205c25488670c8e21ba44cc5e91131064e2d187bd064e0c1438c86bb0c660f340c9822d1252222445d82e9138f0ebc2068a7f06de17244ddc4891125128e4e3836f0811064e2d181e703ca2a7c05485d10ba615fc2518193152e140c4de804e925f26ec0e880ad125e1e2443d87bf10a60d742ac8575036e24ac58483e913ee285c2c485a10b3e17144ea83bd139a0b7c56789a71112241c28e84d5099a20640ca84630f4a21a4555c5870e1205944d58870942f27dc1f485810b9a06642798231111203ac4e68a1713a927de2c0892514e227dc563492f8bda24bc2f4885c925f2aac2d0859f156e17142e385e90bd61e1c54b8875139a0b7c483851d028224ba567c9cd05be2b0e483851a956f2aac2f485eb13712aae4dd81d1154b23cc550c5e90bd61e1c428887514b70fa44b384f3033208c444480eb139a2a5c50bc2ff142d26ee4dd85a314b6282a4ddc9bb14511b7609186dc95070aec205435786ba0d5c42e4a2994b61f624ddc9bb045a28a42f4892b16121e24429896712520fa450a4a7f8b9a13cc15489cd877a2732514c22d10f61e1c42889290bda17ac42e887507d228544b341558f0e05543d14a15911222ec1d789bd148926ee506899d8f1224e62f4878691e723cc42985e910a123ce49288d9111b0c4443d47c783da07bc0f88ac2871f12a42ac84cb10d6269c40d847311e615642398587111a2a9a056c38f0aee24e443f85650aee0e3c3e082190fb624e443f815b042e0c144dd8a83040e1f1c0568ab3133a16e24ddc577071e1f0410c87db127221fc0ad8217040e16ec55985b9075a26764ce8a909327015c30e497f89a21de246cc9251255221e03d839d0c011cd63e782190f690f5e0f6878710ba07ec1eb472990ba1ca443a410f821e16e41d98480871f08cc1c746d388c6119c23988d910e1183610c87be871f26ec30686d30aee056c1938217071e2a8410c88870be21cd2443c57702b60c1450a87c78aca081c59947358aca084c4a685b90766272439a87d50982221a39ac94d0766084c54181e501520fcc4bf85d2871f1b4c2f8838f0a9215dc35983f70da615642b2815b068e085c4c98219043a087c0478a7f06ea0eb41f283910b76027c103821114521dbc3e387350f1e0f7c07e807b16ae1b3c31b8b350c5129fe10c85650aee056c10b8a7f0faa081c0f28ab30b72127c55b4a7f811e08642bb86b3068e0bc410b8aab11fa28a43e483cd154923f62b282070042239c03d8b57072623f24c9c3270afe09cc2a48565060a1db43dd807b1556264c1d6868307ca0e442db85d30a1e143427d840b080e03841b7804f005a29fa4c9c7bb1326174c3d784c1122e0e4c1fe860108c625ba555c3bb12e10e3e2bb86b30da615940ad82170ba2173c53883cd071e28a42f8899294530d1c10c808f0c661dbc361861916ad264e3dd84f315561eba4abcab30b72126454b46d38aca15dc0ad82170f7a08643eb820703ca2acc2dd85b91326127c54b438f95060e3c2b2820703ca2acc25182a88d6715941098ab08c1b26ec3598ace87bb228c2ac86250c1a0f7452086d303760f7c2ca837f0c5e045c0ee46b38be224e4359856910d214f43df82191416085c43b86038ae615641a385d10b9e0f3427b863310e21aec23386028d6724e43df808f0ae615641a38a290a8e15fc43889570f1201ec5ab86370c7a228c388864b0b0e090c23184670d6621a24abc9390f7e08643ec821712ad2b3e49c887a945324e410c87d91416023c1a382170ba20f3431986c30c322d5c56749bb9376086451487b2955713441dd8916945328a455589ba96230bcc1874aab842e086455587bc956f27144e484e0955715dc0ad8925154317cc3da4a299376086449c87be937728a44dd85f10fad26ee5148aab137617d442449bb945226ec10b8939141616042b28207154126ee5558507127226ec42f4aab9272282c10b892510a6) (q (ReplayFast.packedGroup 6 0x15fc27b8a5d15ea08c40c888110ee7130437944498ab20d7401d80ad0ee606dc3e987cd011e2d5c31a863d1166190438881c70892161a3b9c57702b622f42ac835d007601ec07e80ad0c56022c04788210ff621343b9880d05c622c415483ad0d06245c42584a909a6119c3cd85870e0e1c4c38488b30d1e18644518905039208e404e8a3d03021782458c4f3098225bc28d84630336161c4588238910300ec400857702b62d4a408c3e5055120062f489910ab20d74056885316121efc0478b570c6a18f445986410e22071c13285870256118c2248af310e11c8e30a803b0aee16041f4881102b6249457a819911fa1eec49087d50c7608c40db80ed0e4613f416583bb075a251a165c2cb122d1c8e2bb815b11fa1eec2ba8829100224941f4858115ea06642ac835d00f603f4056886d0a061c8c3b98499102a16dc1b58393054a103447b830f05160a1445189f50e1222042c34921924a0fa42c08af5124223cc53e82a89243126455f48fd924a0fa42c08af5033227c456a88bd11fa18ec118858901da09c419f82ff055123f645e858107d227c449282a911e70eb417f839103c216ea45ec4d113dd204630a8811114b0f7443b48118076204445288b78b020fa44f8835d00f603f405685750bd21f640db862b011222dc2a685a1067e0ce44ea836b113209c245bc7d9036e2014418892512ce2b5427d88710c761dcc2c4881890232044452c5e90f7d204601d85e90d2b168c492892905d22b54438896709d208bc182804b0ef2204440c89a906d612240168694902314dc2ba835d121211bc38387130f071b9c30c844f038a2d5a3bcc805106215d41f4835d00f603f4056862b01121dcc40c89a906d6122447b82ff12d11dce2ba835d12121c1c38988b30c322042391c2ef0ee6148629083388c2b0fdc01d80ad0aee1ef443a861502b61ca43918851040e0d1c047857d0fae06dc31547238b020fa456a89f1144a0eb44d4827105a11a8650384528c2b21ec43a87bd07ee00ec05685770f061f5c08b88510b020fa430a834106b60a9440b826d05c616244d48489127e18ec4798a711242174c4b480e30d411856428858110ea0fa44f887bd0fae06dc05688270a9a168454b889910de1de42bd872301120cfc47b861504e1226616f84f708fe2ab42e98515120e2a0a413c8510f7a1f5c0db83a50aba21d4401882d00f603f4056894f12ce2b5427d886f0ef208c42bd830f01ca1ac435c85891166186440b8811850202723c1c8750f7a00ec18285a304d20d041ad8347102e21444a782e30b1226a42448929120e018434ac9690a3e0a544f2843504c509a613488510cd70bc4047872284d3168c1d2855d10ea200c416874100f603f40568327124a259c56a822f125213a4437804b00a215ec3bc8723061e022c35886b911661b9c34786190c9e08e404e80c50f0619ac003812f04422aec134898f0d291e0e1d2807b0aba0c3c35888b30af60144401882d0eee18e4299803304411de6437857b07d2160405682ef0a721dcc31582710112185447b4777895212e445e86f68ee702b41778539067e022431542bf89460f941f6804f00960ba437d836f1376122440884f30dee0afc54b42cb8b0224941f482cb01ca2bd43abc19904610b2e2c0892507d2279c44e8af50816143c16545c585d6146a168c2ff07de22da165c2b3059500ee168803b0efe17cc3c3403b85a2171401d82130aee056c4a683b30be215dc0ad8ab30b7217cc398c2a90982216a375c4c505511b4e4e28827098221922e2c2d10b8919062be81728c77039411845c5807615dc0ad810f821e21742e1c5f510e9043e109810e85a315dc01d86b30f0e15dc01d86b312a215dc01d86b30eda15d41438709120a228c389868f0e0e1b9c1ae87770e621dcc1fb815b015a141c2e2877d0f0616041f4896713e213a432087810826119c31d844d089e01f4132812f025a0a94520836b167a1dd411c8b1b0b860b42320cadb0d061de231dc76d0aea124c20984670eea11341b58265054917162bb86b3050e1c1c459855906ba02b4178808f0c3623f40db876e892711cc1248aa70eae0c3208cc41b089e124c08c458985c60fa4570449594ba08c21eec5e915e10ea61f485a30dd629144b34281804e0094110424180a200aa08bc57d0aba045a069c5a30b9a174427d89291112034a0aac63b0501045e2c7834705e20c9c04781b7039627ec29d86730cf20b1c120867f11461a740eb81d90e76045a01dc155007509ee52089be8327118c23389e11125059626684830a2905560aa878910f6081410787a510621d0c3df88050fb22c242f9892b036e15d42ac835d0f1202b42bb816510a60bc4047861b13f619cc33c88b30cfe1a74383832f0b0e271c29d8595032603e408183df07ba1b340a58641014e07520c9c0ad0f120d7441887430f7e20143ec892b1612059442981b713f60f3430d86790d3a023c1788575065e09942ac88b30e0e161c23188990c7a19cc33f85f30aee1d1404d81a1033a09ec1ee881901aa0b8c49f823082cb1efc3ec81b70aea156450b89f707d2152c2c485a10b3e17144ea8acf077a273454d89a7111221a440c81950da62aaa0aac5e90aba02b42bb882d10061d043c387bd040a083c3eb87a30b1e06dc2f6815505e20d1c4fd861b0ce619fc45181d703b2) (ReplayFast.packedGroup 6 0x45c3de40459476011208bc06b000e21441a383f70a7e14f42a080ad0aee19ac08b808f0f0e1f5c13183cd0c661b0c33d81c7025609ec43784f712f62ad213dc0070e8201ac42880ad0a7a14fc1a3866b0f0e15dc1fb81170fae098c1e689fb037215a4433855305e218cc35e88a3100609ec336808f0d8619ec0e3871b0d1e0fb4140810b008e0144299882d0a0e0c14145807d115604bc4ef804b057e08e41c981a90eee16c2131c9f10b9a174427d826312510a2e2be808f068e0bc4056863313f6287c36186bd037219ec451827b038e04bc59e4281809e24a453c42698a8614f41454263911226f451588ba80d701ac003856504c62c2443d426380d60f720cfc8d10b0d01ae00385650502067c00385690aca150c29f853d0aa62b544b3892500d613a4131887b0f7e2b24434887106ba22dc20984671252161c17481b50e0e1c4c3c1877884c7001c29f896709f614f42a185650ad22b54035892507d2141c19383050bd209a41a0835b11ee205c07682e30912012c027851f005a098c50442698bd21ef4003853f04d2209a140c5ed034f17cc43d419f92562172035c3e912ce249427d806b0f12285c1d489bd125101ae27d806b0b12222449c406b89f60fa4138833f01da013c50a893880a71efc3208852808b01ec2ae8a6e807702b40db808f0c55003e1738952800f001c2f8819f06ae00ec007868d060e2d5c00385f311a624342bb892b02b6156402287b509ee29742ba808f0b0e212423186f90096145c5568730801f001c056803b01fa17cc11c819b033e0d5c48685771256056c03d80b7060a003c3da89150afe13dc2ba85cd079a069c48b84d10e621be44ff8848808b00ec0cf8007125615641ab807b0aee003c345868d1146234c2f98acb10b2161c231846710ae049c42d8a13099610f41c98974801f15dc01d819f000e24ac0ad835700f603f40568239033617cc4868acb10b21ed402985b90b6e01141c9806b060a02dc0d38acb0aee056c1ab807b0b02173427d8281001e03b4103823085030e4c2ac830505de0bfc18783c911460ac4384851f08c6161a0d3c5cb070a26841e440539046156403d80fd0952134c265879d10ae067423385870e261c2430c88a3120a2d5c04e8a3d01161782022c57702b6156405b804500f603f418285b70726014c035c849011e2cfc4638b5680a716042e785d1134613ec1f883c9009e0ac415e851f00d6118c00f863f0b0d003e47b833f05020dcc144851e800f067c42e85c30076067c44681a70aee056c05b8305015e001c27b8a5d0df20f2402589a0800f1ef401d819f10ba0e74401882d06ae01ec07e80ad10de15ec00782390d121a2c34688b30046228c18380c5013a001c02982210a4e14e434b400f8076067c44681a70b0221bc00789f1053a2a5c17f857702b6173427d84e90ba21ef42bd885d073a200c416874106ae01ec07e80ad03360a943eb823101da0cfc140833904ca09c4144851f0952134c26587a310ce06740d0841307ce19cc33b80230caa22bc096845287cf06dc2bd807b03920884096811f04a222bc24b8648854b00ec0cf888d034e1604437800f13e20a7454b857702b602bc15284d30b6a0f9a152c19f111a15dc0ad8abe853b21bc00787bd0af600ec0cf888d0aee056c0d380af10ba0e74401882d06ae01ec07e80ad15661344158829d04721a24345868d1166008c18380c5013a001c029820705490a762c08577111a056c2e684fb0ba20c14103823101da0a741b98994801f00ec05b819f111a15dc0ad81a7015e0c141f783f109020f2415882bd001e172c189c04b0a35003e3de857b0b0215dc446815b0b5221741ce8803105a0d5c03d80fd015a173c27d804f00a2003c344868b0d1a22cc0118307018a02740038a730549003e028857b0aee22340ad85a910ba0e74401882d016e01141ab807b01fa02b411c819b00d6007c04e86350c6e22cc01188a3018a0c34539800f054b1f5c0db8220815f16042dd891709021be417f83ef09f60e442e881e1015e08c2146c17502ad0a2e290833e85030cfc1468270833f00ec2248615033e17c40d3c57702b601ec05687bd10a20d1c047857d0c562d5c29381b70c6e1f5c4518207150226220cfc4490be215dc01d84490c2a056c492858107d22bd40cc87bd0c961f5c165863b04620e4c1dd83ad01aa03b454b89570916126427e886f0af621bc3de81b7100620b43a0858107d2185457a84e900f603f4056830505020d041ad82a5081a23dc40b826505160a1417789f5161a219c2328413089a1bbc374868f114624143178239062616540d3819e850321bc0db8803105a01ec07e80ad04221e8c0d182390d121a2c34688b30046228c18381c9018a0c3404e812f00a6003c140861c8c9715dc0ad88f3040e255a30ac5f10bd621ea224c03b00f602b42bb861506ba1c8c4c8880102b611243dd884f011e18ac5ab81b70c6e1f54451820715022cfa224c57700762644400815b117a220422487b30c961ee448a857f09ee29742e6823107ca06443b987ae8c971eb42bb815b117a15641ae803b00f603f405687cd0f5e0eb434189170f6e134c233878d0b0e1c4c384868f0c32228c482823916ae0274325819d011a17823e6c559098222c42db82e307261eac2378600889300ec4c888010aee056c45e8449122a))) (q (ReplayFast.packedGroup 6 0x14d435081cc81a715ec36186bf0cf619540e6853708a5032e003884309ce040c4378127090a032c10b80d28207260456a826e81a7205c00387bd0042210c222827102f221441a782670c8218d4344809b0472007c06940cd86e22462006c0cd001903e62cb89d2819b001c05b85a90fc6165c4a6402f96460732006c665001a1e8c42e887b046a0f7401787d70b1e1ef40db800710860ee407988e5102e00840fe882d0e8202dc2b5808701f2219c0a5810310de0564339867f03b2027c06682b906460c742a7854d14d5056630d81c710a204ac4d541038ab612e42c781b70af611a4081414b8ab612e42c781b7105a1d04231847f10de15ec081c413039619cc33f89050e3618bc0eb84290b620de40a7814d14d103e600388430ad621ec3eb858f0f7a06dc07983dd11ca205c11a802103fa040c07c8485024e04540ac8aa5064e15f430d834f04de19cc33c89810cfe1a7443781d703b2099c0a7814b013e0cc41bf81ae805f001c42183b9005d06be2b58127090a04540ac82ab05f60f941c8402f81e600ba0bcc3671401056e197833106fa0f7a017c20512f900363d1800d0f7a21ec1ee800710ba00843eb80d110860ee40fe80b70ad6021c017886702b6153438085a10b3e0c8c1b38a9710a20b7c15b88bf0e89056e43d855b09721ef41ee800710ba00843eb80d10b1e06dc10c81fd100620b455287450c3619cc33f89050e36075c0ec85b1029e057c1bd83a7055a10c4208841310de13dc52e85010c1100be0038843010e15ac3eb858f0f7a06dc10c83b900420f7409384e7022a056401785470a9215b421f81cb15be19cc1f2867f0e4d05662a5854d0b4210ec3578a96805f1ef43eb83dd016e032c44e8a5b154200bc13787451302034e0cd8147032e04da068c58f036e08640fe846308fe121443788670af6104c25c855b039619cc459867f120a1a240eb842b02be08e2006c0070019032e2e78a7112f213cc0da8aed0ded02b610b8a990b9e01d61e684e9147101ce49f82e48043210c044808f10a22a3c1b388f8801b210c2e0885d07720814043892d125202ac03940078aee003400380210fb607cc43f815b0aca1f1a010c0210aee00345894021801a15dc00380210f1607ec3d381ff10fe07b448e85650482082a010c00d0aee008428c800d0aee01d4359887e80eb17a4010c57710fa0036003802100ea1c342bb800d02b6032c0f685651202243438681ed16aa2d342dd85b903e20eb426487c880430084006856500ea15dc0ad80cb000e07b40568901121902b606580070be61dfc0fd879c804300342b280750aee056c065800703da16ec2dc83ad0be207b408781fb00421e1203ac577001a056c065800703da159455885f30be22c2a006c007001a14fc2d186b500ea1f6400381f103da1b7203ac007001a168c35a853f000e02b40f68930801b001c0068075015a1f640f88788815b07fc0f9876e80eb032c49580cb0be2032c00680750f7e15d43c4807b0ab20d74056887701a22d5c31586370c7a14e44518711061e0e4c40089a915aa2064484887081a3003403a88770f12032c044808f10a60fa456a82690d290036065800d125501ae2c388b90c35003603580070d6a01d43ec87bf036e032c1ae81ed015a048c2f88b09046e03440068853011e186c33c863d1136025a068ca1710ed01d62f480ca80d7032c495806b019617a4584800d02f22362035c06b059e001c0f68305010602ac50681e9045a24a403983c702b101ce068805f019d01ae00381ed00d615242c0808300e901ae0658b09000e0c140d7807303c60dbc0f68b07125201ac069407383da0ef41d782a913e213cc1f683fd0626126c03985a483c7001c0f68b07045a222437d8928835f0fa4069410f939224d426087a08197032c2d488ef0aee056c00381ed021e1e1c1eb81fb0f4624042e1410f819616a4477857702b6001c0f68ab1021d05e6494822d07d226f41d440758156283403a822f0129032e131800711de07fc3c381f30fae07f43d1808303da15dc0918937045a24a401b81af02f2078c06588890621098e43d8007007707fc0fe81f30ce21f5a003c03b0aca098c2bb800704f717a443f403b800e15dc13d887f04c617cc43086b30f1601ec07e85f110f22524435815b117a15641ae87c112e609f440d82e3091200ec28a85b90b6e147c10383ad03361f6c548891309e21a3443988d308ce161a01dc57712e61f042f988610d661e2c03d85f110f2056c45e835d09822a441d685bb040e1f6c01d885507c60e3a13ec55908e6161c38488a3120a124a13dc5e904c715dc003887c848316ec5aa84c9075a2a4208bc38d07e901f62b2887080d7172c4dd4007822e001c0358565125501ae08b806b000e098c00685651611003613e827b0a7e14f42a9856505e226441ae80ad0f7e023c301800d00fa090443884f714ba17341e686cb13f60a040db87d88483023c40288310e860d7405684670b0e1c1c38988b30d76186430d81c716b2290c0db812f0c3e1f6459e89290482026a006c08f06ba0c1400683cd0b9a13dc43884670c02161c1c9871309461864419427d8aca2762006c9b3011e0bc41ae80ad065a287c4fd86c30d7a1aec08181b90c32228c383809911f60ddc2c3800d0bfe09f458f427b8aca214a131c5e9022f001c47783dd0622) (q (ReplayFast.packedGroup 6 0x22cc30c81fb046e08cc04d80970c3600240dc8080819715ac00685e910a60d440478575161214942938b0f024e121408a80d101962064081887104ce0cbc36186190cf6186c11a809b01a6025a029c00d0bd22c24039885306a21efc047870711661aec02980f301fa08d43c4861b0d4a0ee40db83cd0fb222ec1028929160d014e38986190d1e1c1c459800d10a60d443df808f0aea1d0c402809b012e002406980530c36071c11c8b59037206040d0861f0cba04cc133802a81a7002400f800d0aea20c410b8219043a087c50580d304ea0db430e88e900a209cc2bf897881a7214c0478743100a20c440c826f004e184431288ab131e0734095812d12b221c201dc07308c6034c1b682e3007624fc06888690326119c48d804f10e20ed41d583ed0afe27c44ea40d1824e0342069c81904de11bc2398871130221a2068c36d05c611e41398b16819b08f411f832e817b06dc10c861a80e70d9c1f482f911ee16040bc89f115c601cc4d4840701c609c41748135135502c600680070bd22112057c4cd0a3d02b62638b3080e70d9c4d7402186962172006c0071086003401085970422158c5498ad6804300841ee887a80c715ac056403b89120b8c1b683b900e5008e244812504b6267a010c00d0a0e1ef4011885110f6001c421856b024600ec0318867004215142bf862d10de09cc3c380af102e0c440d882e306da080c4c58100815f03f404788030e8200340ae834f04ce11a4523812f025a02bc05885ed029502c61a780fd011e15f40b986350d12026c11c802714ca06a2057c24d004a0552010c87b001a018c4338023062200340038843036216cc05b802105c60db44c5898d020209cc1014021801a001c42181b10b6603f409188510f7a205c13780af004221bc27b889301bd00861a7808f0afa099c2348021148e18d409589cb013502be1a7800d000e210c2d980fd024615ac283808f0afa200c3a0815d08c611fc4378a4704ce04bc09680210c6a025c04d807700f2009c49e88ab0fae19bc0d4844280c7001c421856b0076048c03180af016203f42d940af8ace152c2d0859f09b62b7c220402390f6001c1ee8023062102b6042893c80c706c4091888b099e121421e851715b2147c12d84fb026e018c175407595be197a011c3271086056406880d904e1008604786bb0c820cc41e68a98801b01d400687a30f0e008448581a3000e210c2b18597076e16ec103800710860edc2b187bd0b2e1f5c165844310a100862cb8007108621d4069878700420fdc3de882d0046081c05680af0fae214405e82750199034e2b18a9d15ad03361a5808f0afa03f42218219036e06740e586790c7a286c04d807913260f540508622817b165c05e83c1076227e4240896f09e601a205ec5630b6e03dc06640af8ac6049c07c811513f102b62b185970b0202bc1d889f9090213cc4f8851707e2012a011c3f70f0e03f400388430ac61ef440187410b2e118c242847f0912219c437881708260d84011885106e2023c5238267025e0b5c0568549019a0e4c1d889f90902122c27985b9040e1f5c22182190336190428d86990daa0b4c1fc827f048e2212056c851011e099c16b8a47025a04bc1b083f7000e210c2b18803105a1d042cb80ad0c8218d450d807700f228b445584810c22245c06a89f907e627c2011c5630b2e160405783c1076227e424084f313e216e42e783f1040e227402585c4804321d400388430ac61ef440187410b2e16a42e0885d0e52008444a83b711fa120442882fb07ca0e4404f8b250afa03f40fd8443043206dc0e58673004619fc0ea814d02c217dc05e872b00f222aa03ac87b0bd621ec06988670f4600342f6807481770474455407590ea1e1c3de80071086217403a80bb10de13dc44980d901be09bc171836d127e246c02781010b3e297206fc4f70afe265c4bb845b1252152c0cb849481b313dc2bf83e90df227c444c8a9681771e1c03a885d10ea001c42184450176205c171836d01a209cc10188e90756050c4b440d18b020fa44d489f1020102ee2098445000e2174010855b097207ec07e827508d209c400a815901760864544814a817711a4523812b04ce0d3c2bd81730c6a1a2436d809b047229ec00f843280eb001c42e802110ea03f4068847f09121f5c437881704e205641a78463148e04b409782670ab6168c2098015029615ec003885d0042170443a88430ad612e40fd80fd100620b43a081730c6a191434486db0e32025c04d823914f610a403b80270236059c12181c30bfe1bd431280d501760f3406c80c100ea0e4c2a4832280eb168c231828105d201d40f086f113e217340808a970a1a22ec02f82c08177099c2bd833114721b0c27780df0b1602ec2d840758b9e01d42e8415990862144547836714cd052e2bd800710ba008407e8803105a1d0410b821d043e253c1a78267148e04b44568027013618d435d8a3115f20cc2069c00d0f0e21ec2f587a303f603f42f680071086049c43a84850ace045406580b110b9032e2b3854b15c902c6003884309ce205c09384850ace045408087bd0042040c43780cb0a8e15242c08a8d087e214456f834f04ce0f941c8809f01621f5c10c81b70b1e07640e7861a81630f9405880d3112624a42e940d3809615ec27484fb0a1e013c2058061028e04ac069832f0a72) (ReplayFast.packedGroup 6 0x184a03ec7e100fa20b222cc5bb1566115e1d682a887ab0fa42e643c7876e16ea110c57b044105e61a7817886c315e41e34131803604c210ec55b043901d614f807484af0db412b432586c20c92151c57905450b762bc83d480e711a4039410586c204120b2c2dd02c911061b68440881b12144cc43f7876e2b321b8c3f706e10bae1fb82ea80031034000440b88160002204c4090001101e2038000881f103c0004109821200021f1c3e300010ebe1d78000875b0eb400043ab87560002201c40300010d9e1b3800086d70dac00043ff87fe0002200c40100011016202800085d30ba400042e385c600021fec3fd00010fae1f5800087db0fb400043e587ca00021f4c3e900010b7e16f8000876b0ed400043bd877a00021ddc3bb00010b6e16d800087730ee4000410b821600021dfc3bf00010fee1fd8000876f0edc000436d86da00021bec2bb143101f622180010bbe17c441a882906fa01f4229c4c1089313441544445859e25aa221c5f30fc111062a685990b36095a1f9c3f30ea90b2616482c50586104c2348249146910ce2098469060d0cae35d86e7065610c629a830688470c1c376832a87e7001c40e43c7869217541ea435786ca252a1a4c34d05450c1e16282c9089906a616585d082c71c6c4518201074a0f120adc1b70351000642e80010b5224ac3f4413393ca2b7a07ccaad05510286165828b0b9d0006000885c80d31564476858680430a2c2e640018fd217c43f4875d000e20ec42f856510b600040108857024e01342658485022a153c21e8ae904b60dc430940218eba1ed40008849011e00842ba885b0fd2001c41d885f0e7a208c2ab85df10c2165c21882070422084c3e787350f3a1dfc4da80bd08860d2433c81a1033a119c239869d05160b2c0ad85cd01420f343114043857e0aaa000c7e910be00042cb842280031fa42ef87b510be10cc10387cf036e08443ce87e90e6a07b43ae83c7136a001c41d808505f215d442d85650e7a208c43080690b0203e442b85510aae10441838239034206741ab87070e1222cc48289d70392010c095866108820fcc000811f02c604ca1f9c7fd10461bfc110811d0e2a0fca220c46708e60a2c1b9880e86af155c17c81430b0e203c233836906ae28b412b43078aae0be42ba86890d1a22cc46981cb0286161c044880f08ce0da418344338eba1fa4003883b10be177c0e0843190be159443088e70b722acc1d88730878f1fa43ae80071076217c10983c6869315d43ae884900421bf405e41638aae06dc2ba84670b0e1c1c3898709116619f43478905039608e422a808902c623d404f81d481f31fa43ae80071076217c1a086d10692184c244858115d216d407c44238bbe218212bc56315d2095a210c59905020b3c253441d8e0a270409940f989e60f7a034c8610996121407c8add15d225bc279895b00d10fce2cb83f185960f9e14582bf07bf173c2e68517160203c4494818d04610f762b08a8a864b009c19243d782ba137a1eac34d12950f262ac8630878f177c46b40f7840e03da173c48905ce294a1e2c70b0b61053629985390c7101f60a6807c875311142114203840601f20aac15500f90346068807c8297052c03e4137826e01f2069c44501a504d609a807c874f259403e4399962a01f215ac2b500f9015602a807c871f111457b438d95a201f21becad300f90dce22f807c86b7222c03e418f888a063a1abca6100f90d2e52f807c8677245403e433994ba01f2199c70300f90c4623c807c860f0cec03e426d84da01f2172c4f900f90b5e27e807c859f13c403e42cb8afe01f215fc47f00f90af623d807c857311f403e42b1888a140a156c46100f90aae22d807c854b117403e429d88ae01f2145c4f700f90a06210807c84e7107403e4271888a09ca135c4450a0909a6222827084c711dc03e4241888a161211fc4bf0a2908f61ae817914a105362bf84f7029908d61cc8b1083c71604168407d8fda08f40f1823f10e2081c03e80f703c608fc438859d040e01f41d883c1055216e411f887110de1fb42608234847f21bc2f487ec83c7078c4374233883e01320f1c7ed0fa608cc42c81e3047b20fc003876083c71fb42f48871076e078c43185df0be2284c43641e38fda1ee42f48871076e08640db876103c61c1c459861b0dca21320f1c55710e21ee42ba814303c6204a0adc62904d61b3c0ad408b811603d404b42378aae050a11ac5f110d908ce2f987ec82f315c4237826702f10876482871b0a5d03462bf80d08417159c2d34203883a25b20ffc4730fe107ce2cf84fe83c70db42b183b7010a23120e7c8a70f2106e651682a8835f003443e41a98b1e230a0cfc3cd1495041601381050135065e199826e83271dc426083c482f3023c35d864114622bec1984173840a1dc20b3ca0f0b610586173851c82b315ac46241558b06287208bc0e7022d05362d0896282971bcc44b868682870d944cd413788fe04d62bf84588207175c3f94101853e0a9c27040f78b3a16ea06fc29f054e139206cc32315d62bf42a840d396521faa010c34910a200843b240d18b3e28ba065c5a1072102062b9826708de1142039c34d0ae2155c0cf860e80a70b2455184ee8077003449580b1001a17a43d2800d0bd22c24039885306a21efc04785750e862014003803b0196161c383871300a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6a62ef81c1035221e2252c40b08120b8c1b743f587ea102a24bc36d05c6103a246c5630b7510e6171851482e705cc3e1443385760aa219cc2070f8509ee17d82618ad60214309832306da09820dcc9730866211c2b587c10fea09ec0dc87db01ee21fc19c887c83731da443e88470ad617a443f81c10b6e16ec0de85f3038217c443c89d309a2130443581b906da0d9c40d855710aa050c45c80bc84f71fd443e8433108e09ec2f983b688671da400387f48747099c20982490abe1c1c38487110d761b9c48286571682260c307844d0c8e250c13f80db030e1234284805287371224171829486ab12ec257835486fb0d6423982490abe10a4553842d13e614d420b80110616182c1cd83a308650d5608e847c8677228c48289fc867317a43fa42af8ac60edc2db420d88de0b7413384a4801b003426e41f38216013a08ac3b3129902c621c82af0a2900363ac87e50a02211c00687e50a02211c058856906aa07cc42284f7024e121408a837d0be6125a0f9c5a90075041e1f28020816313fc08384dd0162211429082bf0b2e0cec010833907ca131c02584e6820f07cc42140b18fca210c2f985210b821d6442180b10382159408384dd0a32202c41e84670ae2155c28382e3056a13c427a85b5040e0f9420384fd0f960dac2c388390e0e22cc05e87b0820f14842e087590a32202c421883d08ce15c42ab84dd0a0e0d543cc819b00961f9405885650382083408385f305c60fb427882070f9614dc2c387130d1e244c3d8453786820d440008839120e136a083c0f3020e03f417183ed07ee102a106c1ef03f608343e541f38be61f920c6c18d03162d0c0f945198fca1ec428c883904ea09a4421883d09ba141c1aa87990eb214dc42288df0a8a15b42a685f309e115b62b8855702861c4c34787071166119c20987f903da084c103877b0f9603f400a81b70432244c0d082208a9b07042cc85e307dd15164228577108e07042c0891705a213d229bc5a90bb200ec423452f877616da28cc5190a4314044234519907a210c3d8855705ba1c1c0bc87588a0b163423b44dd89ba210a280c5770fc9137e051847c89bb1404420435586aa210a19ac3e90669132610888d486ab0d5426f884485330d0414c435584220d542b285b9038216f42cc859b103e17741dd435589fe211446f821109a613742648841103e166c2dd83ad0bde210a14cc3550531140e1b5840687530ea42a845018be21f9227fc7e50bd2210a27ec34106a21a9c1b1883905c613e61f1840689ef0bb44e944f589a22c82278c8410b7216ec55984c1092d139e16f82e9009e207c27a84c10a2d0836106877a89bf17a43f242b589120ad226dc58107d217420a3c02d028d131e1f685cb0947012c28e449b87ee16ea24bc3ad103d125617d83ab0d8108fe167823e80430b2c0104493930a16e223fc8ab08450466023826b0a3500f601e811888fb00f4448447b807a185a110c03d044111e601e89de882b00f420a4477807a29a2232c03d1409118601e8a02845700f41154225807a089222fc03d11b5095601e825488bb00f44f54459807a17f2225c03d0c0d110e01e869e886700f43544431807a1892211c03d0c21106e01e841a87e700f430e433785be103a176c127113e0bb4183c00b0fe10bb644f854b0aee28442ed87ee859314dc0e28080858b1aec459857506ba1564178808f11860cbc22581cc85871d240038790807b1f84416803d0bd220c214dc70707910a661f4840682670bb420340d185f203441398132827b147409e82aa852f049c08a425785be0ed4203407d824e0c42033c40900ce101a02ac3b50c2500f641687e1058a01f41618829007a108c2bb8835008316041f489f0807b1f84162807d007a0fa4183403f84ae110426085b6807b0b14161882907e601f402a8409080e019c1718269066e038c01e891f021900f616282c310520fcc20382e3101201542b887e105360a6414b8041007e00f440e8359059227a42bb8a1287e71f84162807d06ce0fca211c2c507df0eec22b432b86ce184a162c7e10be620b203ec82d0886208403e87e1105a0b141f943078bbe20d2162c2c5060d0b1e1db82c7080d0c1e1db84070aca177c2f88835038220a448b82c785c6132c28789190a921732162c3b700aa159414d8299052e010401f803d06820db4404846f06561c1c2ef85f105ba20d44148557122e132c4f4407d905a01f422e883480fb20b41f283ed00aa20842bc82c7058a01f4404830708620cac38383ef0a461494211432b8af20b1c162832a88630d443aa43ef80aa15e42c3430780aa118c235846710521b4c02582b585c6147a03ec82100fa1afc32a82b510520b0e2f887e080fb01542378821069a01f438382c70546149416e42b580aa11bc2bc829b05320a5c020803f007a0c1c2198411009a27a203ec579058e1aec3738431054501563aa87e1105a01542f8882880ab01f415a87e1000e207422f88350596165c145805507ce17342da84d109820aa417d83ef07ca0dc448c42b5905a117c41a859700fa20242b282c505862acc2dc85bb09520e4c230881d06b2156415a882508e6092413f89b70d3614d451f42b580fa159422f88350b2e2acc2dc85bb08c20ad426288290bde1162230c3b7076217bc15484c11051117e416845d8bbe1f8222dc2f9076e) (ReplayFast.packedGroup 6 0x4de2c38909068205a43a940a18e9e15dc3b480a105960a2c15f82b3004227c42a585a1055204dc09d8aac85670afc16585c7098e0fa41f283e705660b8c19982a886570a541b582708163133405841b3836601fa194c56b02a90c7e392807e8423084403f42f5899e01fa0bcc5750c36023c13381790cf21c1c34e866705b9051e095814685b315c440342838ac60f0448b4227811e0d1c04c420985e2023c30d83470e39068e003875e833b1d6c0038838824b049403f4189883208220b4c2e3080d04c60db82271281034617184f9007d016e2b183b7146616041f488c900a70a1420340298742105200ec7110cae1c4c30c80270506016c04d401b869a15c42ab801b023e034200dc34d0ae2155c068801b0aae1b9c38382dc8037099c1a6855708e6006c4a186570e220b7200dc60f04ce11cc2b88413089a061c08e834d0be6155c2c387090036241425a84288037099c1a684130ae2155c23987070e121c4435d86e7120a195c00e844d085209fc53b84bb08ca11ec15180db065d005e2f984130aae11cc0d1819d0036047c08e816905ba1c244828429082611cc2b8855705ba1c1c373801d0c1e1c4432b86bb1166099c1a6823b048e04c400b828308f6014c16c80dd01b62d64356401788e6104c1a6855705ba1c1c35d86e70476183c09882670ae2113445980170052014c0c480d905920cba0c4c539065222ac0e5821f0845014e133834d0ae20cc44558091084500a600b82470476155c2328029067a0d82014c0171155006e0ce81a304ce0d3420985710aae11cc195823b048e093418f85df0b0e01cc10687070e121c4400d86bb120a195c22a8283095e0dec277805300521bd404683db0311023613382a306620bd4046845e86f712bc123823b0c3e18840c4833d05ea0a8a195c34d0ae2155c068431f833a068c1a685f3082615c42ab8473048e0b6435586910bbe161c106870909de24142578454861320ac15742c3840e0f1a12fc3671191062625784bb088504c62b88267089a061c098418583120612120c413003a261c226818707a213bc02986f507a6110a0fac2cb05160f7a0f9c1f50b2229b441b84de818709241ac830d0d721adc32788a91636191c08f811d097605b426f80c283e304240f941d183a2109426284d7124e220c0f885ef021d07c62da8085098a135c44182fb084a249c1768567064610d40f885510596176c3fa41f18ac623fc1a082fb0646090c3ef84750aea17bc1b387e70e9e023c1338551048205e434c870704fe0d5c28585230a4a2a1422641d1824e0bb42b185b7158a107c157843b0bde12143f741518b320f7203fc07f0f2104d617c8367063d043e1b6849481b3124424740b3843e072a03fc07f0f1e1e8c2f985e90be2177c3d2891d0f421e9c1618799076e140415784c1016501fe3d185f101b21e843d1878d00fe17a43d28219036e15d434488b3039204ac2f985df03821e9c165802107d20f9409a810f0a820dea06cc7a30f1a01fc2f487a50d1a234c2ba85f30be2177c0e087a10f4e03640a884670b0e0d040e8810f07ca0b1c0f841d186821e8c1578799068a0d643cd879507d2136c17182b50303241c00041518f421e7c2b08a13090a0eb41dd82970f2d03663d185570ab21364157879880ff1e8c1c087a30be603640cd832b07260eb41dd83b7077e1e5c2bb87a700fe05443d0810f09e60b8c28d41518be21e8a03fc79903a21c34245876b0f1a086403f812704be2bba03fc7a30f2a0d642ac878d036e15d43c987330f3e2c7423985870e0e1c24459867d114624140e4830b061a0604298807f0612075c089815086570cac3d385df0f450cae3d185f10655126e2b285ba8657165c3d082d1021e13041f282c30f3202ce05982c706da1e52168c5970aca16da06cc7a30bd21e942ef87a701b207c6161879881b31e3410c80d903e208e407e874881b3165c2b183050ed60364109849a81b317cc3d140d188ce295446040b38ac602cc3c782070ca502ce3c687a30e9215d4059879f0aae050c38388b305a21e6c06c80d085a31e3405e879081b315143d140d185f20caa05fc1790e0d02ce05982fd0ace223a059cadf01661e9c06880bf0f4903460598518817f1e8c2ed84f70f4102ce0598319017d02ce2b3874911fe034405982cb01b214cc38340d98f461e342ba83570aaa1e9427b87a10be21e42059c78d0e92159c47f83670f36023c2d082fb07ca0e443d185370aea02cc3c780d9036e0b4413986791166099c34e8707065e14941ab42d18f1a186c10b85d081a316842b3827506e21604168826901a115162f987908a6f1e8c1b287488a671e343d183670f3605e43a4452187460b7228cc7a70bae1e8a280c5970a020aba284c367146514061f2810e885f0edc1b6842e87630db446243818bd21e921bdc5b90b6e052c1d683bb0f2d0de61d8859b05f6246217bc3b112c1052e2da814a83b3023c17b416786f207641bd838102cd0de6340867d0ca21c641bc85b081d303a41c844ff89ae1baa156c3e5075a102a09ac13505160ae413782ac82231b2408881db888629220eac1d50a66076a27ec247097626da27ac41308d2189a19ac36705f2160419a433384de0cca1e3c563078d0326064810c89e314f4273c5cd0ba224a40cc863a89bb177c43c8b0903820b2c0d487570b99)) (q (ReplayFast.packedGroup 6 0x63414783410b2e009426d85d10ba601442a4840313a625c4020800704c20032028c4fb09d2152429e8597004209c44af818d0fe2077c14687eb0fce155c2058971122e104c23388830952143406580e10b0e083402787090fbe0184482852c804b165c0c685a90a0e031c0238283051a102c07981f1004a1f9415981e11139009601d80410fe2165c01081df0fd6119c20985570ae21f74028821706820c1403d81a30b0e1c1c38988b30dce186404b809d011e0c7c3f384e906d6113c3ef81c5004a0882141c31b05050a3e1f7840a85070634147828300190a3e0638597031a1344154889d001a07861e381e10599031e0c68597051e00341e383b7055e102c26880e5021a031c16682a8851f0a3c18dc00702950a3e49482170b2e00841a0818d0fe21f0c3d48559036e077c3f58467051a102c27385810fce01ac0a5428d875a0eec44141df831a165c4e9837b063506362cb84f309820a342e6853d122e077c200818c847b0e043ef41df898213cc2cb828d0b9a174c2498547094e077c54a863b00020b8c279859709820abc146800d063e008402081a3000e1fc411e87de851b1304279828e831b165c260851b031a17342e984930a8e129c0ef828c818707b43f887dd0e6e0ce406187ea863f0c142cb8183033b06743f3428f85a213041f683fd0625021e043803a850f23841474107820e06e20e7c8cd07760eb44e881cf0b71057e1d6815e82c30ee401d40bf8aca01fe1a3807e817b1d9c4298aff0fb1016e244816080771dc43c389110ee21e1c2f98787017a1e042ab803b0ee20e8c3bd85e90be21e243c2856307ee165c48b805b050e1df41f282c706da1d1c3ba80bf0ed9016e19a836700b609a2143c3a30ef6158c48b84c112fd04e618f832e817b1dc41d187870bd217cc2f885df0f121e141fb8a12807700ec05e86a307461dec042856b066502f64ce877080771dc41e883a30ef602143a3876d027200ec3c382870e0e22cc1d1877b0ad6081c3b780bd0efa17cc1ea413987a61d1c15f83a30ef602142b581c302720d2c1ed803b8f1200ec2ec878a87b70e8c3bd856b0f0e196c473895487a30f443b843d587ee04d21adc56b010a0d6a07bc56501ed0f4e3c382cb12a90f463c285f10f0d0e8e3b880070e8d0e3e0d882b4863f036c0ed407f837e08442b285b90b32166c18f82a9036201fa059c40f08160f8c1b740af85be02ba048c09101650a0e2e08a2305060aa21c6c767000e21121c0c753000e202a1bdc56109ae0eec48b406b8aea01aa0a8c5bb1566054418dc3ad1105068e3d487b1000e1d2a0bec83d03461faa0aec2b705760c6a080c15d020101fe0be807e86b726b403f41ab835601fa1a3ca2100fd0cf61ad807e81bf057406f403b82ba00ea031c06300fd0cce59b807e815b02b403f42fb881a01fa011c02300fd0bde56c807e825304a403f42d5950e01fa162c64d00fd0b0e49e807e806f00dc03f417782ee01fa0bac17500fd0ac60ae84e284470574272421582ba138201cc15d0071055e0ae815682f705ec03f417f82fe01fa107c15d04290826261807e83af135403f41bf89a601fa0d8c1b100fd048e091807e8353083c03f41838b020f52038c76300e221d40c188770b3a1fbc00385f3058621020c1c8750bd21fba098c1b7044607240c1813103ae17e429885930e5a1b24225417985e20d142ba855904120b1429d8707088e161a075c199056101c643a87ef0be621d43f7807101d6177c43c40eb90ea2c242cb83c71082001c3b1407190ea1fbc3ea81bd037e1d8c3dd80070aea210407583b7026a0b5443c884f06a202f403888b310ca1c1c2ab8587085e2b9a075c8a50fdd01c62b583b7122e1f543dd8219036e27141f2810f059a0bec40a807106ca0bdc4278179035203ac26e42f786ce23da16ac5df10e902fe05f82dc82a7054c03f42b38fe6165c4e782ae855b08644914299800e0c3c03d89c281a30edc2b182f901a107d616a84fc83df0f94154414b82961d8c3b285f10e9d06063b2814b0bb61d8a0afc3e30811052e0208769027715dc3a741378ac60bda050c8a30e122422020c72f0b82165c09b80a107760edc1f78759098201044b781f50eb60e3c17183fd0ea627c41a185470a7a1d94450846f0ab214843af40a18b2e126c3b282d10e9e141c050874a826f04dc09d84c105a104ee3b281370a0e04ec29e891711ce1d2c050874e8277165c09b813b0b9a1434168413b826e0f9415484d105a104de3b28463076e1d641f784c100821d6c24487530ae60d0c2cb85c10e5e04dc2b284c90b72052c1d184850ebd04de3ac85590ed2165c09d875305c604dc2318587134a0a6402083ee827724241f841378ed20b8c1c685590b2e25bc28f8137134a161c233875f07de284a09bc3e909b60dac0c040a18ec602842f9813a814317cc265875f0aae130426882a90b6a12a42bb87690b2e15d4397875107ca008423381370e12084c45189050e8e0df43a980a105c603cc15640a189961d7c269807f0982134415485b509521d3c2bb87690b2e17cc09d8213040e1d1c050874c8277130426882a90eb20bec26585b504c102862ab874f03de06dc10c85770ed215d439787510be602841f28467082604dc38387130e1222cc33e868f120a072411c8455085204b408f815f049e075c0ea859309bd) (q (ReplayFast.packedGroup 6 0x2a401d40ab815600ea0dcc5cd037107162e881b8837f173c0dc41bb8ba606e20dac3ed037106be16b81b8834308b40dc4197845e06e20c7c4fb0371063627981b883170a2c0dc41838b9206e20c0c2cb037105de2d081b882eb167c0dc41698b0206e20b3c5a3037102361b488ce80330064046403d88d20902001c00300790336066846082230ddc088416386b209f20afc58d02cd055e2af86e082a315741e2406b86a201aa0a7c2ed02a1005e0d08016828b15e410641438aba058a09ec2bf027903161ce80c4817706dc05d40918afa0242099c2fd04c104c62b98348823315c41ab400b801606ba02dc1b500b5045e131823e822b121414b40e38aba08d2007c1b5001d03862ae866281ab120c12c406186ca0182069c0d30fe501463f987e70fe21fac3ef82f101720d14124826700a209fc34d85ab147d034e010807081a307c401d40cb87ca06e2064c5e90be217cc434802110c9031e16f890e818b01ec07f80c4817708640e440a3840a00ea03ac5f100e101262b3810f06da096c241895d055201d42a7804880ff0fa40dc406d85ca06541554069876600ea032c021103101861b186a700d201841d582a90db20be403281b90b020cd42cf8269050215ac2a8406580ca175c40c40698db21a9c17c83410c2501961b186a70db20d0422d406186c61b641a086a705f20152024c567076a0c5a020c40705b60aa201fc38d0fe500d61f18502804b10ac00a80ba804300840dc8307004a0eb427b814b006a0eb41f1859b05fe0e4408a803b0aca15bc14f804102be0d041b3836b018e00342bb807b007d010601d85650ade0384130810d018e0034033857706ba01ec1b5803f84fa1f7a01ac14b004a166c1d68565022a00ec2dd802103720c1c2b78035001a15dc1ae807b06721f9c01f83cd094a03cc02481a2807f00d401283ad004206e400685770fce166c2b285bb0672032c0a5403985c6147201ac025075a13dc14f827a804b114c01f83b70ac60c2415785bd05be0104012806500d200d410980650b7a043407088e306320b0401c8176806b101c38080e70191009602080210372114c01f82af0b3a152c1db830912e20b7c0308025006a103c2058367079a065c0c0806d057e1452036c1b9060e144c152812b0bbe1fac3ef87c30fce1ea40ff82ad05c10106229803f06120b7c01a804080d3038c03681350129010615f851e807f00840dc8025018e00fc15483ef001a15dc0a585bd0426081c3e181ed00821f7c12481ff007601ec01081b9060e0d7439b87dd0aca01fc2ab80350ade16a428387a9028616fc03487070e12047c08e82f3116619f44518131083901062de8213007601ec10387c305be00d415c85150a3e0b94020836b0fce00840dc830706ba0b7c051840b079a032e3d482ad036e27ea051c1b90ade03cc3d48049811e0ab40db88dc80830b7c0998336807f159401a85990b720afc01a82cf0842145c0c58175040e055a012c03509ee1584265827304c60eec1db83ef004a228201ac03509ee08cc1f74035804201241718565006a0edc24b836d007e101c0688116806b012417180210372141c2bb89cf006a12240c74035804206e400685770e6e1f740638413060e119c2ab856500fe15bc24585990b6e16e41c983391386052c1ae80410fce0dac03d85b903da16dc1c982e3004206e415a84890096145406a84e907d60a1c000826501e6113437786e90d0a193c45180c505322c4401a8031006614e40f9822908bd010603d85910e6e1f7420985570ade0bc44c486b10d6e230c45481bb0082030c05180ca80830bc42c8824f04a2053c02040c38e6e1f7420984670aae034c214811f06a9018622082ae8093008406182a909a2018400682df031e0fbc2de8213028a146c1358047009205a41b3811882d3008408683f480c300840dc80c3055215dc06387df09a200840dc83ef0aca16f419c8591138601fc39b87dd060e15642b787a9036e018208cc2df09a200841f78337080e039c02581190219030e01081b90542122c2608599061200342bb87df0aca01fc2db85b90726270c061807b0295053e26f80cb87b20e0a063c5770fd50186209890915721c1c384811f1186228c48282f306aa0df2020c249049e094412a402585c60ae42224021804200941dd82d0804b00940c682a8804b0084012859707ca0eb4204806709e2245a010c025031a165c268802100c215c4065814f051a220c1f282c702d2101c20480670fca1f7c16980c70081018601084d1004a165c24083e5075a0b1c0b484070812019c0208843102e0b4c287892909ce060c18f895f068601820a7c4d1099600940c6814f05520de418d800c829f06340a740cb89a200940c680cb029f07bc22b8168819713440c681ef004a165c16386a70295027e233809e818f24a403084e6813f15c42ab8a56804313440c6859703de0082012c18d004a0f94224802507f60b42030c2170b2e274c010818d0a7a15242e4891711ce0c7c25481bf03da099c02888670f6e1cfc3ff87d1036e1564237826705520dd4065809f05ba1c1c38888b30cfa195c0e481d504fe04b40a7824b048a11f2028c41308d2157c12489b68083165c2e885d30a7a143c48b40258b2e008401282e304d2100416f818d0552078c01282df031a0aa42cb840113a6101413d84a4804b) (ReplayFast.packedGroup 6 0xe4c300807705e212a405d822305520e1408381b90826027c29e87ab0236056c16187c4828f051c4054139804201bc0028b0f02720d64006413980de12a41c981130b0e1c2409c8249001904e6254839306760032089c5290a560034124815681772c3c40c8869108a11cc1ac824906761c242c385290a56055a022c57305e223ac2c3401b80fe05a40dc400587560aec0028209055100160378021000a21a42f487ea800b008415d82230932127400d8005046609a40c187e6800b05840378021161e0aec111848b093a1264002801b046601bc2b983270402008415d8223161e0e4c05c80450826122c25487070e121aec482871b08522d242d885310b1a1f7c2b9834d04ce091c09c8360800b01bc25480210a0e1d0c4028819046609a4209818310a60d340398145013e044c0c384ef023e001200dc0210576088c24c849d091601bc58784a90a0e057c3a18805103208cc13484130306214c1a680730036051404f8113049a061c05d418380fe05a412f415f8bd201be15d80210a0e21ec401874103062c1454b8b030916127424c88670ab60c1c3de815f102e01bc0dc83cd00fe21440a88161046611a42098765002a291c51c812d025e02ee00284ee80df057c40b82bb03062a5c24e8499060e02ec3de802110f62c143f881fd1606219c24f848b0e8212a40c0816910a201bc10b839304ce104c234855b0eca0d3c5238641025a1b6c38c84290a0a16c2037c5490a7a06ec0f581e507f601bc05183210795057e15d8183152e126418380bb05c607240af81ba8393065c107415f836a083a05dc7d703920b8c2548393004221ec0c18b0310ce156c58287f103fa163c2d887210d1e1c64459830705762a5c24c849d0e82122411987bd0a3a104c2bd81b7043202ec0cd815b02be072c09782390eca08fc0ec8478839312a41c9802110f6060c58188670ab62c143f881fd0b1e16c438f86df060e0aec54b8499093a122c3a08803102e08cc3de8469082629ec2bd81b7043210a408e811f02be091c23e41838756054611f8842829b06dc0354147827620bc3b2413b8d4e0d643a94045961e1b642c3402f8a1e144424c850d05760e4c01082a9070a0e241c5838707560784006823f0276063c0c5803f0bd21d3c03d8045005e07b410081f905ea1f0c16281e903060ea2017c00d0e9e0d7401f8571095204ec0a681510ce618dc38489090fbe08d40d18147038a05a43f3808f005e089a0a3c571042e05e40e48147009d0546451871b02a104ee09d8007020509061d5800c847f1d9400387f0846b049c111812284670afc0c081b9037e0ff407884a2845f04dc08382a8826f05dc0ba82a881df0a14144813681d303bc074422d8ac6289a114c5e50fe1023617c836702d201fc04686c684271fc42f285d70fde062c102c2b9087105761d588fe81d7032c075413185f2057459540ed89d206ea075c1b901d60712072c26d14ea09941368abd0fcd031e1e6807f16821f9a028c109009d01162d485430a7e14f42a985e50bae179c3f7856b001a04c40dc81c5031e062c0638269008a0b4c174804f01da0cfc2b48050808b1d3c2eb85e50fde14f429f81310372062c0638269031a063c0e285e70a8601143f3833f01da013c072810b0322102c0f1888281cb175c2f287ef0a7a14fc09881b90316031c3ef856b001a0d641d2807b0ad21fac12480a181420c32022c0c70fbe175c2f287ef0a7a14fc09881b90316063c27481c50ad600342f3832704ce0dbc00080e50ad2013c3f5810b008a0b62063c5d70bca1fbc29e853f026206e40c5818d031e07142b5800d0bce0b8c3a7835d02f2013c063888303220e94007802d095208143f3827105e20b9c12184370fd6119c2098156840b1224171836b080e0a5421b8a368323042c0f0840a818f175c2f3856b001a04c429e853f038a17943f781b903160b8c0c7874f018e05e610b819701ca1ea43e18001036e163c1b581790fcd031e24482e3009e012c102802d018e0caa098c5e50fde179c2eb80cb036a04c444182df0322084c0c5820e842706442f385e50fde175c065813111060b7c0da820f0bce175c03f82710322032c0988883036a17943f7818f009e08160258489018e0b9a0c8c5e70bca1fbc2eb80cb0262220c16f856b001a01fc3f382f1068a06d41e687df03220a8c13386bd0d7e241432a804b040a13a416c87eb090a02ba102caad0a36121425482288323179c2eb807f04de17943f7853d0a82062c10241318ad600342f385d700fe17943f7853d0a82063409882130fbe09bc102818d00fe1f9c1788345036a0f3415186bd120a012c116851b07fe0642116c4a9097e08a632387ea8427175c2f287ef031a179c0da82e3041d04c62f287ef0bae06342b5800d0bce01fc3f381b5079a0e4c1fe85690fd604c43ef820f809629620d5c20903550836025896882630bc41a2853d0a82154c13a824904de0c2c35886bb0262081615f829c83e713a40c58413028907c60c7804e832314fc29e8541031a129c0df8191009e0ba4561840e821b0b8c24b8489080e039c065804b128a086a05bc0b7041d033e05b810c816b02dc05a403b819e00ea0d4c1a900750426084803a8217042c01d41ef877e00ea0f1c3bd007507861d7803a806f00dc01d41df878600ea0eac2130075020e041803a8153)))) (q (q (ReplayFast.packedGroup 6 0x1d92007c5e500e100060148001002202a400781c100420edc2b182af020200941b6802d00fe060c0298508805b0db43f8802100e211c40e082af078e0edc3d4874f0aae1f9c07b8339036e01ac10b802d03761264020402d836a025405a88f4804b1fc4054800f004201c423881c100020abc25483c70ac60edc01487a90aea1d3c00885570fba1cdc3ef8061013e08dc3f387070e12234c19c808f120a06dc0358217004a0f340dd81c509d211b40c040258d76023c19683310a6a0094214822504f209dc01881a501f60172007c02900021ea43a780a90fe608a43f7806700720db424482e30086125c20381b5019e00b408d800e808700441da83ab00a100a60008161005207040524029800205843d4874f015200a43f7856b010e04d41d880398fce023c3f883510aea1f7c137823702a61c1c45986bb007206ec10b8641038e099c095804280730f340da80cb0662012c1338044805308a43f94001801a00a4010807100720002014c0a900221d3c3f887a90aea003401487df06ba1fcc25c800100f6050c2f286bd0e121fbc1e4848905c6119c0c0821301ca062c06f83a7027a0a4415b888280bf042c055816e807302a43a7807b0fe211c43d4857507921c244518011096a0d744828a3d04a2093c389861901161c1c35d85650042070401487df0aae00e43f3808f05e218cc3008097079a04441c980f3091616dc073840a807307043d4816900fe0dac00d81c5033200e407b863b081100e603f816900f61fc41ae857508e20f24389861901161c2445187070dce155c39b8393051a2c440a5848b035e105407d84ed08b9000609c80a900221d3c3f887a90aea003401487df0fe600043f382290fde1224171803900be1294084810b03e2083a02fc01103c2078c028c0d91106063428a40398fe215d41e681b50c66012c35d8039053500063f8807f06d617943f7848905c60004203810903c20832014c7f10e6e00a43f981c10aca058c03d8120805308dc384890511460924239835d0aae12e407084ab067610a408f8028808b060415f818b074e2ab44414011802200de04687f28023014400880a90e9e08a43f788f100ce00e43d480370fbe0db4171838f008a017c203403784ea09bc3f887e702a6155c2b983510b0e1c1c35d88b3011e018c0db861b006e03b2031c12300c61f0a028c123002215ac04381a9038500e63f8846308ce07fc0c580390fbd00de10b812b0376067c0214011801a00441d287f1015208a43f788f1006e1f7c24482e3071e1474022820903ae1d3c0c5888300f6119c0658601080e0dac3f34037874a1fc4239824906b21d3c03d89b102ad004605482290fde23c400887df09120b8c1c7851d008a0142008c00d0fe2048c0d4874f06ba1f7423982490226055c3838709116619f4451801101c212a425684b7089605ec0bf8643029200dc04987c30b1e1ea42ba81b713ae029c0ee41578fe20f242ba87a8822700343f8874f0fba16b4239835d00221c241e485af0225004612484730aae228c482833b01c20e8400840518412075c0c7888301960644028840a81d30db40ae82a904360ed418e401380260b54065840681cf0b6c10a408d8aca08440e7405f892e0b8c07380cf0196017c0ab818d0552086c0eb82c080cf01fc04682f906ce095c0ac82a902ee0eac074840900ce033a0acc175031a006a0abc1ab03660aa20a9c55703e5052e38987090c32228c04b830f011224ea0a3c14b0ecd04e60e0812183de02962b281d50b7500461248473155210b421489f30022105c22c86590241024e0d480a50126013a098c1b50815046e086839a815302a43f540ed8aea0d44047858711720732064c217066228c41e680ec81530324433409382ce065c04940a582ce06840524093812602a40f340db88fa137c2ca8a6c81b301dc1eb40d78c1a1f6205ec0bd0fb208643f940bb853a006c13740b9831606fa052c15303c9027e1b381308103021c0b08158807702ac01d40778042004c022806f8aee1fca022c06f0bae004a017c0070019004e01782bb002604dc00d4013800a01bc009838507120eac083800d03760b8c010803f0bd21d3c0bc820e802701bc010801310a617a43f34013802610cc022849d04660014171851d00de15cc0108b0f05c6083c0da81bb120e065c000834106da00340be803f03460bc420984670b0e1c1c0ad8a28808b12240024013857619d2002c2bb000a12fc154806f00ee00bc00282f509520e4c010837507120784083801b0026080402285e90fbd01162b8855912120d643838709149e1aec373871b0476092c12285e90e7616c420d858b08fa1f9c3d4812d0101004e2b885590e86201440c87bf10a624241ac846f0c020bc402282670e0e004c1b082450d761b9c20d8983028a036c16480d903b501de15d8005097e09041544005800a01bc06487ea800b01bc15d80050172062c09b8232800b008400282bb013e0a9c1e58209091601bc5878139028e04dc017801b101a15cc2c387090e361c4438383931016011430084a9017601dc465821c80ef1aec127801300ee006c40682f10e721fdc08d8427023a055c1e6832d08fa18142c684b30c8616c406b81f70149055e0dc853d0f56070c0ad80a30f89027e0378021161e001409c8147057604dc017801b101a15cc2c387071016) (q (ReplayFast.packedGroup 6 0x1e4007406f8bae01ba03cc18b057e02041718079012a08ba040c0810a7e02140c580a5026d02060c08085031602ea001c003009b001c0a840038102021402680028103001c2f3803e80db00ec01e808c800f02f40038181014e00a4042803d011a0204031830300d902f618380070bba02e601080b78bb601c205ac063055102a605487a8808f011c038400181aa0002024c049000102c60a78000815f02bc00040ad82520002055c4ff000102a60e88000814f0bb400040a58162000204fc10f0001025608b800081270454000408d84060002042c273000102061cc800080fb082c000407982ca000203ac2fb0001008e011800080e7121c000406d95be0002035ca8d00010136026800080d313dc00040678d8a0002032c4bf0001018e262800080bb120c000405b899a000202cc4d70001015e21d800080a710f40004051883e0002027c2f50001011e24280008087132c000403d824e000201dc569000100b62b080008053159c0004007800e00a4037800104e6159c15e8127007a10fc188826f04ba04dc194402980021fcc43d833d1611001e0148307005a00041398567057a049c01e843f062209bc12e8007065100b618380428053175c0168043000201f401e826f005202dc042803a80870004092818104e6159c15e82f7015a0aa40bb8302805b000401680870ace179c0b0807d026a09bc01ec001030209cc2b382bd024e080c21f829d04ba062c0d782b0807700042b3893280530004139856702ce0552012c0651029007e041803a8003000400f85db00020c1c2eb8025000215dc06940258002177400fc3070001001e0bb8006803306dc1128220802b077c24640038bde01c2000c00100861fc42f7800100861fc40018015008201c40c582bf0302070400f81b901e2012c0128517155a0bac4e78047070a03dc1184015808602a4028802900061f7c3a780010fe211cc2ab8413002a179c3f981c1009e003401c8339003212ec257803d0fce099c3f8857108260d7c23985570e6e161c0a280730f521c1c3898187011e13ac35d8619020a033201ec071008602a4000805100521fc400187df08e6179c3f980190952155c3a7804f001a15940e085b707822b140c68039040e05a40df81b901e20c4c44e82ea8033010c05480510052000c3ef80010fe211cc1af85710bce1fcc0e085570e9e013c0068565082600543ee80530fce0dc4133837903ea273c2db8ac50916015c36d86e30d761b9c32b860f05b20c940c3803d0031015e3f8835f08e6155c20987e704ce07d439b84550852047423b8465079e0d82029c7f10ae21d3c02989050e1208da029c1c100721ea43f884730826155c21482470486115408e8339002a15c40db85870e0e19f417c8169067215940e087dd0e6e06f41918551158a128424581bf042e036a027c41306a6092435c86b70c9e22a427a842902da05ac062400380861fc400085ef00861fc4000874f00060104038818b030212240e0801f00b606e410b80f1079a012c027820f0a2e06840ca806d139e1ea43e1837301de06dc3f389fb0019000e02187f1000201040218051005209d43a7800100e20704001800d00720ce40f685650f52015c3f3808500a5015e3f885710152155c1b184670b0e1c1c45989d70e12241438986190dce06dc20980ff0fba1cdc047814d143603b404d818500f204b41f985fb0062015c02c869300ba0e5c1cf82530185017638886d70e12241438986690c9e03fc3f883630e6e02a406083f906fe074c06181710976298a029c1c1091205a417c88b50aa22b142da84a1037e06e428b80f10095000e02180a900a200a413a874f000201ec1ce87370fe20d8c2b8846701fe155c3ee8587110e240c3d487070e261c24388870f049e0944373861911461b5c04e808b061e0e5429c80530bfe110c08e812d0005014e30f86cd00560f8402c83f8808700042f9800a80530004021802900a617bc00b405380a600a602180010fe217d401440518086017402885f500010146021805100bb02fc03840518fe217bc00040438002010c02881a680a717cc0004051808617b4000404380021fc4020c5e70fe500e62b185b9045a273a014c1d50aca070405285b900d21204038401f830202e200bc9c30aca07043f780a5032616e2009c1110c65001e0ba8a968003000401c8007004201d2003c00700521efa003c0010072010c0548557000e15d4014801300a607ec07e8b0900ce214c1a8808f002e0db424482e300a2119c138858705261c4c00f8a4c802f214c04783510aea2c2440c826f046e054c383871311661aec34780bd02ce005c11c8217037e06ec0cf8180802f066c00b804080a7001c00080290ad600e40b080870be201c4029881906da03a424482e3063a0634086851480a702a400080070072010c01481610ad6021c09a85f100e2214c2ba823702a61c1c45980bd0146070c09f8141155a04ca009c001008600a401c80070152014c1b68b0905c6004c1c74053805a15d440c82370e0e22cc584806706b602f2014c02900710146171818b040a083c06c81b5080d01161b68080808700e400085e90ecd0106083818103160afc1d380f880730004005c00b0ec900b62b581a9010e0cca008c5e9028d001e000800d000e00440a340298bd20002012c18b057e1472008c5e9000e) (ReplayFast.packedGroup 5 0xc00087f10ae211ac3a78017001a0f24469802300320d7403d87090bca1fcc002806f007602c419c818911461c4c30c87070d7615640b487a9033a022c0094017800a1fc4000801b002d00a61b680728047001401b87f10bca000200dc7f1005202a40584019800a1fc4000803f002f17943f940058fe217bc000c0030fde1fc42b8874f0e6e1f740378023007200341ae8559002e034c002807b074a000411e826908de242430087070e261c240ce86e70c32228c0a1816900fe013418680e3061e12f425882ef0a6a110c19f80890132025c13c80f5089a11440c3843080030b8c3a7800d00f601bc3f8835d0076024c01e8001055205dc0658019095201dc0a18035081618dc0ce80f3012e023c3d4401980060b8c02e87f1056a01ac02581790389001600187ef00de005c01c800d0e9e1fc4023803b012600f400c823d04d2242438386bb018e00ac02d82a902ee001400d87a914860672002c06f000a063c28780d1016500ae001800d0fe2242438388b3007a00ec2ac857100de015c03584110a96153c0e280830372085c0e184e90f5205cc0a281b703960c040ce4019803200040f082a8803301bc171805f0a3e02bc28e80650552063c065803501a2129200bc0030fde01bc3a780230072003400b87f10bce1fcc02180a700f603fc1ae85710e6e1f74023803b007a16e402981ed0672090c18a89030d621ae423788b30c32193c04e80c5006600c401587a90c42006200bc7f1002e010201cc0030fde1fc43a7806f00721fcc2aa804f009209a403087df03061f9c02887a880bf06b402580d10261014600187f102321c1c35d826708de15c439b807900d900e63f880a7015200e2027c7ef00fa01a2011c00300be1fbc027874f0fe201d40118243001a0d7403d805101a60e3c1d280a1047901463f885e7017e1fca011c0030fde06c40918047009e1fc403780290046015c13487df082202343f9855500fa060c28b80510fcd023605f87ee80fb179c3f8401583aa029c00a406f860e023405b405f835201ba00fc08700fa028c02f801e811b15dc183808d0042040a046c5dd060d01a63f9803b01262b14034408580060a9c07540818006023c0db85710c36053433c85250e2d01e600186bb08de15c4133814d011e0322036c08f148e1904198801d025e0374115401f82c2007a02cc8530042213a028c4e9028900b600182690db2060c016404d81f6278a016c06102761d62009c2f10025001e02882a880070134003808500da000c0c080a7005a0c0c055403f814e0482001c007000602e2007c0a7005a01642974007801e001c01f406f810602b2007c00300de))) (q (ReplayFast.packedGroup 3 0x4dc03340038006000400685f1000e03f4002857100de00a41348183002614942938071004a0164010846f04ce1d0c40287bf011e291c197812d025e1b0c30c867b0136025c04880270011004e00180fd0be201c40128059004211bc08c82670e8620143df87070e26023c52386410c32026c04b801d025a04bc10f8009801211fa006c0030002001401d806f010e0584022801f002a04d401680071032214c23782670fb21efc06b8080800f17a400040058be6000600187f1000211ac28385710e9e01bc00280190076005c006835d0ab20f2403d8709114617943f980a7001e004c0428883000e018c55785b68027) (q (ReplayFast.packedGroup 1 0x2c00040038006000401780070be6051a001c001000a0044002800700060d040308351013e002442980a7001e02d4157400980de05a417c80550552) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460461 : (runProg 6 (evenMask 217) (s2460461,get4 s2460461 0) p2460461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h64 h73 h84 h90 h92
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2460461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1520,Z2472,Z3321⟩,⟨(R (R Z465 u9 9) u26 26),Z1842,(R u84 Z2683 84),Z3593⟩,⟨Z772,(R u121 (R u73 Z2106 73) 121),Z2850,Z3837⟩,⟨(R u7 Z1135 7),(R u37 Z2294 37),(R u121 Z3037 121),Z3974⟩⟩,⟨⟨⟨Z152,Z4116,Z152,Z152⟩,Z1560,(R u121 Z2525 121),Z3353⟩,⟨Z602,(R u101 Z1892 101),(R u101 Z2738 101),Z3661⟩,⟨(R (R Z885 u20 20) u26 26),Z2167,(R u57 Z2915 57),Z3879⟩,⟨Z1196,Z2346,(R u121 Z3143 121),Z4013⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2592,Z3443⟩,⟨Z676,Z1957,Z2781,Z3722⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2223,(R u121 Z2932 121),(R Z3933 u124 124)⟩,⟨(R u90 Z1331 90),Z2372,Z3211,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1761 u66 66) u97 97),Z2646,Z3505⟩,⟨(R u71 Z733 71),Z2053,Z2802,Z3780⟩,⟨Z1079,Z2241,(R u121 Z2977 121),(R Z3955 u76 76)⟩,⟨Z1476,Z2408,(R u64 Z3273 64),(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1534,(R Z2484 u128 128),Z3325⟩,⟨Z493,Z1849,(R u84 Z2692 84),Z3614⟩,⟨Z788,Z2126,Z2862,Z3859⟩,⟨(R u7 Z1149 7),(R u101 Z2310 101),Z3105,Z3978⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4124,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1568,Z2562,Z3386⟩,⟨Z628,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2753,Z3670⟩,⟨(R u90 Z908 90),Z2183,(R u57 Z2920 57),Z3886⟩,⟨(R Z1205 u20 20),Z2353,Z3158,(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1726,Z2604,Z3454⟩,⟨Z690,(R u37 (R u7 Z1974 7) 37),Z2788,Z3742⟩,⟨Z1023,Z2229,(R u121 Z2937 121),(R Z3941 u76 76)⟩,⟨(R Z1363 u28 28),Z2377,Z3255,Z4055⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4156,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1787,Z2650,Z3534⟩,⟨(R u71 Z742 71),Z2057,Z2806,Z3786⟩,⟨Z1089,Z2251,(R u121 (R u90 Z2981 90) 121),(R Z3959 u76 76)⟩,⟨(R Z1498 u89 89),Z2414,(R u64 Z3277 64),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1544 90),Z2488,Z3332⟩,⟨Z512,Z1867,(R u37 Z2714 37),Z3620⟩,⟨(R (R Z810 u76 76) u96 96),Z2141,Z2889,Z3863⟩,⟨(R u71 Z1169 71),Z2325,(R u57 Z3118 57),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z261,Z4128,Z261,Z261⟩,(R (R Z1600 u91 91) u96 96),Z2566,Z3417⟩,⟨Z641,(R u101 Z1933 101),Z2762,Z3707⟩,⟨(R Z938 u20 20),Z2195,(R u57 Z2924 57),Z3897⟩,⟨(R u84 Z1221 84),Z2361,Z3183,(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z334,(R Z4144 u124 124),Z334,Z334⟩,Z1732,Z2618,Z3465⟩,⟨Z703,(R u101 (R u71 Z2000 71) 101),Z2793,Z3756⟩,⟨(R Z1046 u5 5),Z2233,(R u121 (R Z2945 u89 89) 121),(R Z3946 u76 76)⟩,⟨Z1447,Z2385,(R Z3260 u128 128),Z4059⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4160,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R Z1814 u67 67) u97 97),Z2658,Z3572⟩,⟨(R u71 Z751 71),(R u57 Z2067 57),Z2833,Z3805⟩,⟨Z1100,(R (R Z2274 u76 76) u124 124),(R u57 Z3001 57),(R Z3965 u96 96)⟩,⟨Z1503,Z2427,(R u64 Z3282 64),(R (R Z4076 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4112,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1554,(R u57 Z2499 57),Z3339⟩,⟨(R Z570 u28 28),(R u37 Z1879 37),(R u101 Z2729 101),Z3652⟩,⟨Z833,Z2158,Z2908,Z3873⟩,⟨(R u71 Z1175 71),Z2335,(R u121 Z3136 121),Z4008⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4132,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R Z1627 u28 28),Z2588,Z3434⟩,⟨Z654,(R u101 Z1938 101),Z2771,Z3715⟩,⟨(R u92 (R u84 Z998 84) 92),Z2219,(R u57 Z2928 57),Z3915⟩,⟨(R u57 Z1250 57),Z2368,(R Z3206 u128 128),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1750,Z2642,Z3488⟩,⟨(R u7 Z720 7),Z2035,Z2797,Z3763⟩,⟨(R (R Z1072 u69 69) u81 81),Z2237,(R u57 Z2949 57),(R Z3951 u76 76)⟩,⟨Z1470,Z2394,(R u64 Z3268 64),Z4063⟩⟩,⟨⟨⟨Z451,Z4164,Z451,Z451⟩,Z1822,Z2676,Z3578⟩,⟨Z764,(R u121 Z2093 121),Z2839,Z3824⟩,⟨Z1123,(R u37 Z2281 37),(R u57 Z3013 57),Z3970⟩,⟨Z1510,Z2457,(R u64 Z3288 64),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4097 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u90 Z1531 90),Z2474,Z3322⟩,⟨(R u90 (R u73 Z472 73) 90),Z1843,Z2685,Z3595⟩,⟨Z775,(R u121 (R u73 Z2109 73) 121),Z2855,Z3841⟩,⟨(R u7 Z1141 7),Z2299,(R u121 Z3039 121),Z3975⟩⟩,⟨⟨⟨Z154,Z4118,Z154,Z154⟩,Z1564,(R (R Z2537 u81 81) u97 97),Z3382⟩,⟨Z609,(R u101 Z1895 101),(R u101 Z2742 101),Z3663⟩,⟨(R u90 (R u84 Z901 84) 90),Z2168,(R u57 Z2916 57),Z3880⟩,⟨Z1197,Z2347,(R u121 Z3144 121),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4137 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1712,Z2593,Z3446⟩,⟨Z677,(R u37 (R u7 Z1962 7) 37),Z2783,Z3724⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2225,(R u121 Z2933 121),Z3935⟩,⟨(R u90 (R Z1339 u89 89) 90),Z2374,Z3237,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1763 u66 66) u97 97),Z2647,Z3524⟩,⟨(R u71 Z736 71),Z2054,Z2803,Z3782⟩,⟨Z1080,Z2242,(R u121 Z2978 121),(R Z3956 u76 76)⟩,⟨Z1487,Z2409,(R u64 Z3274 64),(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1535,(R Z2485 u128 128),Z3327⟩,⟨Z499,Z1850,Z2700,Z3615⟩,⟨Z799,Z2138,(R u64 Z2867 64),Z3860⟩,⟨(R u71 Z1158 71),(R u101 Z2311 101),(R u57 Z3110 57),Z3979⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4125,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1577,Z2563,Z3388⟩,⟨(R u73 Z631 73),Z1905,Z2757,Z3689⟩,⟨Z917,Z2191,(R u57 Z2921 57),Z3889⟩,⟨Z1212,Z2356,(R u64 Z3172 64),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4141,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1727,Z2610,Z3455⟩,⟨Z699,(R u101 (R u71 Z1988 71) 101),Z2790,Z3746⟩,⟨Z1025,Z2230,(R u121 Z2939 121),(R (R Z3943 u76 76) u91 91)⟩,⟨(R Z1364 u28 28),Z2380,Z3257,Z4056⟩⟩,⟨⟨⟨Z386,Z4157,Z386,Z386⟩,Z1788,Z2652,Z3545⟩,⟨(R u71 Z745 71),Z2059,Z2807,Z3789⟩,⟨Z1094,Z2254,(R u121 (R u90 Z2982 90) 121),Z3961⟩,⟨(R Z1499 u89 89),Z2415,(R u64 Z3279 64),(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1545 90),(R u57 Z2490 57),Z3333⟩,⟨(R Z519 u9 9),Z1869,(R u37 Z2716 37),Z3632⟩,⟨(R u1 Z814 1),Z2142,Z2892,Z3864⟩,⟨(R u71 Z1171 71),Z2329,(R u57 Z3123 57),Z4003⟩⟩,⟨⟨⟨Z264,Z4129,Z264,Z264⟩,(R u64 Z1610 64),Z2567,Z3424⟩,⟨(R u73 Z644 73),(R u101 Z1934 101),Z2765,Z3708⟩,⟨(R Z940 u20 20),Z2201,(R u57 Z2925 57),Z3901⟩,⟨Z1224,Z2365,Z3193,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4145,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1734,Z2620,Z3467⟩,⟨Z704,Z2011,Z2794,Z3757⟩,⟨Z1051,Z2234,Z2946,(R Z3948 u76 76)⟩,⟨Z1461,Z2386,(R Z3261 u128 128),Z4060⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4161,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,(R (R Z1817 u67 67) u97 97),Z2661,Z3574⟩,⟨Z758,(R u57 Z2070 57),Z2834,Z3818⟩,⟨Z1102,(R (R Z2275 u76 76) u124 124),(R u57 Z3002 57),Z3966⟩,⟨Z1504,Z2430,(R u64 Z3283 64),(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1557,(R u57 Z2503 57),Z3341⟩,⟨(R Z571 u28 28),(R u37 Z1880 37),(R u101 Z2732 101),Z3653⟩,⟨Z864,Z2164,(R Z2909 u128 128),Z3874⟩,⟨Z1182,Z2336,(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4133,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2589,Z3436⟩,⟨Z659,(R u101 Z1939 101),Z2772,Z3716⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2220,(R u57 Z2929 57),Z3923⟩,⟨(R u57 Z1253 57),Z2369,(R Z3207 u128 128),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4149,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1752,Z2643,Z3495⟩,⟨(R u7 Z723 7),Z2048,Z2798,Z3775⟩,⟨(R (R Z1075 u69 69) u81 81),Z2238,(R u57 Z2951 57),(R Z3952 u76 76)⟩,⟨Z1471,Z2395,(R u64 Z3269 64),Z4064⟩⟩,⟨⟨⟨Z453,(R Z4165 u124 124),Z453,Z453⟩,Z1828,(R u84 Z2677 84),Z3579⟩,⟨Z769,(R u121 Z2096 121),Z2841,Z3830⟩,⟨Z1124,(R u37 Z2285 37),(R u57 Z3014 57),Z3971⟩,⟨Z1514,Z2462,Z3317,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4099,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u90 Z1532 90),Z2479,Z3323⟩,⟨(R u90 (R u73 Z476 73) 90),Z1845,(R u84 Z2686 84),Z3596⟩,⟨Z776,Z2117,Z2858,Z3854⟩,⟨(R u7 Z1146 7),(R u101 Z2304 101),(R (R Z3050 u91 91) u124 124),Z3976⟩⟩,⟨⟨⟨Z156,Z4120,Z156,Z156⟩,Z1565,Z2541,Z3384⟩,⟨(R (R Z620 u5 5) u9 9),(R u101 Z1896 101),(R u101 Z2745 101),Z3665⟩,⟨(R u84 Z903 84),Z2169,(R u57 Z2917 57),Z3881⟩,⟨Z1198,Z2348,(R u121 Z3149 121),Z4015⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1723,Z2594,Z3451⟩,⟨Z678,(R u37 (R u7 Z1971 7) 37),Z2784,Z3733⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2226,(R u121 Z2935 121),Z3937⟩,⟨Z1355,Z2375,Z3252,Z4053⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4154,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1765,Z2648,Z3530⟩,⟨(R u71 Z739 71),Z2055,Z2804,Z3783⟩,⟨Z1083,Z2243,(R u121 (R u90 Z2979 90) 121),(R (R Z3957 u76 76) u124 124)⟩,⟨(R Z1495 u89 89),Z2411,(R u64 Z3275 64),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1536,(R Z2486 u128 128),Z3328⟩,⟨Z500,Z1852,(R u37 Z2703 37),Z3616⟩,⟨(R (R Z805 u76 76) u96 96),Z2139,Z2886,Z3861⟩,⟨(R u71 Z1163 71),(R u101 Z2313 101),(R u57 Z3111 57),(R Z4000 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4126 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1594,Z2564,Z3390⟩,⟨Z635,(R u37 Z1910 37),Z2758,Z3690⟩,⟨Z932,Z2193,(R u57 Z2922 57),Z3890⟩,⟨(R u84 Z1215 84),Z2358,(R u64 Z3173 64),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1728,Z2615,Z3456⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),Z2791,Z3752⟩,⟨Z1028,Z2231,(R u121 Z2940 121),(R Z3944 u76 76)⟩,⟨(R Z1365 u28 28),Z2382,(R Z3258 u128 128),Z4057⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4158,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1799,Z2653,Z3546⟩,⟨(R u71 Z748 71),Z2060,Z2813,Z3791⟩,⟨Z1095,Z2260,Z2999,(R Z3963 u91 91)⟩,⟨Z1500,Z2418,(R u64 Z3280 64),(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4110,Z61,Z61⟩,(R Z1550 u96 96),(R u57 Z2493 57),Z3337⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z1870,(R u37 Z2719 37),Z3644⟩,⟨(R u1 Z823 1),Z2143,(R Z2906 u128 128),Z3866⟩,⟨(R u71 Z1172 71),Z2330,(R u57 Z3124 57),Z4005⟩⟩,⟨⟨⟨Z267,Z4130,Z267,Z267⟩,(R u64 Z1616 64),Z2573,Z3432⟩,⟨(R Z649 u69 69),(R u101 Z1936 101),Z2766,Z3710⟩,⟨(R u84 Z950 84),Z2217,(R u57 Z2926 57),Z3907⟩,⟨(R u84 Z1227 84),Z2366,Z3204,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1735,Z2639,Z3479⟩,⟨Z705,Z2022,Z2795,Z3758⟩,⟨Z1058,Z2235,(R u57 Z2947 57),(R Z3949 u76 76)⟩,⟨Z1468,Z2389,(R Z3262 u128 128),Z4061⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),(R Z4162 u124 124),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1818,Z2664,Z3575⟩,⟨Z759,(R u57 Z2076 57),Z2836,Z3820⟩,⟨Z1104,Z2276,(R u57 Z3003 57),Z3968⟩,⟨Z1508,Z2434,(R u64 Z3284 64),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1558,(R u121 Z2516 121),Z3351⟩,⟨(R Z572 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101),Z3656⟩,⟨Z871,Z2165,(R Z2910 u128 128),Z3875⟩,⟨Z1184,Z2342,(R u121 Z3138 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2590,Z3437⟩,⟨Z673,(R u101 Z1940 101),Z2773,Z3718⟩,⟨(R u84 Z1002 84),Z2221,(R u121 Z2930 121),Z3925⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2370,(R Z3208 u128 128),(R (R Z4047 u91 91) u124 124)⟩⟩,⟨⟨⟨Z360,(R Z4150 u124 124),Z360,Z360⟩,Z1755,Z2644,Z3500⟩,⟨(R u7 Z725 7),Z2049,Z2799,Z3776⟩,⟨Z1076,Z2239,(R u57 Z2952 57),(R Z3953 u76 76)⟩,⟨Z1472,Z2404,(R u64 Z3270 64),(R Z4065 u96 96)⟩⟩,⟨⟨⟨Z455,(R Z4166 u124 124),Z455,Z455⟩,Z1834,Z2679,Z3589⟩,⟨Z770,(R u121 (R u73 Z2100 73) 121),Z2843,Z3833⟩,⟨Z1126,(R u37 Z2287 37),(R u57 Z3015 57),Z3972⟩,⟨Z1515,Z2463,Z3318,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4101,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1533 90),(R Z2482 u128 128),Z3324⟩,⟨(R u90 Z485 90),Z1846,(R u84 Z2689 84),Z3610⟩,⟨Z777,Z2122,Z2859,Z3858⟩,⟨(R u7 Z1148 7),(R u101 Z2307 101),(R Z3076 u28 28),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1566,Z2551,Z3385⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1901 101),Z2748,Z3666⟩,⟨(R u90 (R u84 Z905 84) 90),Z2170,(R u57 Z2918 57),Z3882⟩,⟨Z1202,Z2351,(R u121 Z3150 121),Z4016⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1724,Z2597,Z3452⟩,⟨Z681,(R u37 (R u7 Z1973 7) 37),Z2786,Z3739⟩,⟨(R u84 Z1019 84),Z2227,(R u121 Z2936 121),(R Z3939 u76 76)⟩,⟨(R Z1362 u28 28),Z2376,Z3253,Z4054⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4155 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1773,Z2649,Z3531⟩,⟨(R u71 Z740 71),Z2056,Z2805,Z3784⟩,⟨Z1088,Z2250,(R u121 Z2980 121),(R Z3958 u76 76)⟩,⟨(R Z1496 u89 89),Z2412,(R u64 Z3276 64),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4107,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1543 90),(R Z2487 u128 128),Z3331⟩,⟨Z503,Z1865,(R u37 Z2712 37),Z3619⟩,⟨(R (R Z807 u76 76) u96 96),Z2140,Z2888,Z3862⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),(R u57 Z3112 57),Z4001⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R Z4127 u124 124),(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,Z1595,Z2565,Z3394⟩,⟨(R u73 Z638 73),(R u101 Z1932 101),Z2760,Z3701⟩,⟨Z935,Z2194,(R u57 Z2923 57),(R Z3895 u76 76)⟩,⟨(R u84 Z1220 84),Z2359,(R u64 Z3174 64),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4143,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1729,Z2616,Z3458⟩,⟨Z701,(R u101 (R u71 Z1999 71) 101),Z2792,Z3754⟩,⟨Z1032,Z2232,(R u121 Z2942 121),(R (R Z3945 u76 76) u96 96)⟩,⟨(R Z1366 u28 28),Z2383,(R Z3259 u128 128),Z4058⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),(R Z4159 u124 124),(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R Z1813 u67 67) u97 97),Z2655,Z3547⟩,⟨(R u71 Z749 71),Z2064,Z2830,Z3792⟩,⟨Z1097,(R (R Z2273 u76 76) u124 124),(R u57 Z3000 57),Z3964⟩,⟨Z1502,Z2420,(R u64 Z3281 64),(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4111 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1553,(R u57 Z2497 57),Z3338⟩,⟨(R Z569 u28 28),(R u37 Z1873 37),Z2722,Z3645⟩,⟨(R u1 Z830 1),Z2148,(R Z2907 u128 128),Z3868⟩,⟨(R u71 Z1174 71),Z2333,(R u121 Z3132 121),Z4007⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R u64 Z1622 64),Z2584,Z3433⟩,⟨Z652,(R u101 Z1937 101),Z2770,Z3712⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2218,(R u57 Z2927 57),(R Z3909 u96 96)⟩,⟨(R u57 Z1248 57),Z2367,(R Z3205 u128 128),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4147,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1749,Z2641,Z3483⟩,⟨(R u7 Z716 7),Z2029,Z2796,Z3762⟩,⟨(R (R Z1070 u69 69) u81 81),Z2236,(R u57 Z2948 57),(R Z3950 u76 76)⟩,⟨Z1469,Z2392,(R u64 Z3265 64),(R Z4062 u124 124)⟩⟩,⟨⟨⟨Z440,Z4163,Z440,Z440⟩,Z1819,Z2674,Z3577⟩,⟨Z761,(R Z2086 u9 9),Z2837,Z3823⟩,⟨Z1116,(R u37 Z2278 37),(R u57 Z3012 57),Z3969⟩,⟨Z1509,Z2435,(R u64 Z3285 64),Z4079⟩⟩⟩,⟨⟨⟨⟨Z141,Z4115,Z141,Z141⟩,Z1559,(R u121 Z2519 121),Z3352⟩,⟨Z599,(R u101 Z1891 101),(R u101 Z2736 101),Z3658⟩,⟨Z883,Z2166,(R Z2911 u128 128),Z3876⟩,⟨Z1191,Z2344,(R u121 Z3142 121),Z4011⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2591,Z3439⟩,⟨Z675,(R u101 Z1941 101),Z2780,Z3721⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2222,(R u121 Z2931 121),Z3927⟩,⟨(R u92 (R u90 Z1327 90) 92),Z2371,(R Z3210 u128 128),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1760 u66 66) u97 97),Z2645,Z3501⟩,⟨Z728,Z2051,Z2801,Z3778⟩,⟨Z1077,Z2240,(R u57 Z2954 57),(R Z3954 u76 76)⟩,⟨Z1475,Z2406,(R u64 Z3271 64),(R Z4067 u96 96)⟩⟩,⟨⟨⟨Z458,Z4167,Z458,Z458⟩,Z1839,(R u84 Z2680 84),Z3591⟩,⟨Z771,(R u121 Z2102 121),Z2847,Z3835⟩,⟨Z1128,(R u37 Z2291 37),(R u121 Z3036 121),Z3973⟩,⟨Z1516,Z2466,Z3319,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460461 ok2460461)
