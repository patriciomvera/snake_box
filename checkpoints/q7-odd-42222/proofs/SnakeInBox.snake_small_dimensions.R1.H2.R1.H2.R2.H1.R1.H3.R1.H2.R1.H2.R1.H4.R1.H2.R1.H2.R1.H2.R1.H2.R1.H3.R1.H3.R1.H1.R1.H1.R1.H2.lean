import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2465525 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 32438613270563) (lf 123709085556937) (lf 15906726115)) (node (node (lf 11879456905) (lf 3506535) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 48933972287513) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 2080894) (lf 120409073868947) (lf 120409073868947)) (lf 12953575599) (lf 69825498701915) (lf 14020102025499227553884)) (node (lf 88521223381137) (lf 44535120453701) (lf 59930162274341) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (lf 59926403964965) (lf 14430150867) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (lf 104465954029718) (lf 6376104027) (lf 132507057856721)) (node (lf 10478164982626875768844) (lf 70922862583841) (lf 140202699612375) (lf 115457101795695841518534718)) (node (lf 87650737709102135901454371) (lf 128106595131529) (lf 1062977070778040516) (lf 3277077))) (node (node (node (lf 109961364447364) (lf 3424597) (lf 109961364447364) (lf 109961364447364)) (lf 4228259887) (lf 119311307530437) (lf 139104396091565)) (node (node (lf 14429659287) (lf 3473789) (lf 14429659287) (lf 14429659287)) (lf 11585104751532957909034) (lf 68725718605853) (lf 1007735)) (node (lf 10805829783) (lf 9445602264933327044768) (lf 141302345490649) (lf 70926889525345)) (node (lf 15369281699) (lf 1679437) (lf 131407143526567) (lf 3490077))) (node (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 103367511432038389123694614) (lf 69826438324327)) (node (node (lf 119309428072601) (lf 1409068) (lf 119309428072601) (lf 119309428072601)) (lf 1417373) (lf 139103053766869) (lf 8523800679)) (node (lf 18143888220177) (lf 117111478853765) (lf 6913040483) (lf 3162371)) (node (lf 2617548809) (lf 15906611405) (lf 7047258185) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (lf 58827026554915) (lf 132505178579089) (lf 1071986469458690218)) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (lf 864788446912544912) (lf 119311441764505) (lf 1974385)) (node (lf 981886983952621714) (lf 140200686117023) (lf 69825498701855) (lf 17249050845)) (node (lf 123705863905425) (lf 99135754527527676485877828) (lf 107598678058756990325784612) (lf 3244301))) (node (node (node (lf 1677795333) (lf 3195211) (lf 1677795333) (lf 1677795333)) (lf 11068532859376786292748) (lf 14430134419) (lf 68726792233005)) (node (node (lf 46730922074117) (lf 3539313) (lf 46730922074117) (lf 46730922074117)) (lf 12752044182) (lf 14832853203) (lf 141303419314385)) (node (lf 14832378013) (lf 11806492703664705568800) (lf 1144037465621479582) (lf 140754603065566)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 1062977070777794724) (lf 3326231))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (lf 7449468971) (lf 118761551708356) (lf 130307497500845)) (node (node (lf 963857191877664914) (lf 3383707) (lf 963857191877664914) (lf 963857191877664914)) (lf 94905178124557991190806554) (lf 68725987057741) (lf 1007715)) (node (lf 12819095707) (lf 55531042054213) (lf 123709890961569) (lf 14167680482237615964224)) (node (lf 15369281669) (lf 5436448781) (lf 1044962122311188646) (lf 3359011))) (node (node (node (lf 2214731789) (lf 3490145) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 972895731106496662) (lf 13503584177088541573166)) (node (node (lf 972878684850667656) (lf 1638472) (lf 972878684850667656) (lf 972878684850667656)) (lf 1564735) (lf 123709890928797) (lf 8389615723)) (node (lf 53328528777233) (lf 954875284611965060) (lf 6913024035) (lf 3252619)) (node (lf 3825606693) (lf 1712209) (lf 128108608659657) (lf 3457325)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (lf 129204227498147) (lf 132506252353681) (lf 62129722712109)) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 123709622493385) (lf 111225344864161882050265136)) (node (lf 51129237069845) (lf 140200551866527) (lf 12913288357932669026334) (lf 70927023595583)) (node (lf 8264866511433774596240) (lf 114912455614661) (lf 128108474425541) (lf 3260687))) (node (node (node (lf 4899086345) (lf 3342667) (lf 4899086345) (lf 4899086345)) (lf 11879686309) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 17044108140563) (lf 3252619) (lf 17044108140563) (lf 17044108140563)) (lf 1581241) (lf 14698569883) (lf 9445818464107209818288)) (node (lf 6375612447) (lf 12953575609) (lf 106390194929471084095537232) (lf 140203706269886)) (node (lf 1351717) (lf 8560262142083443753096) (lf 108203214782563847118798886) (lf 3473689))) (node (node (node (lf 9887797121270329483268) (lf 3539287) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 91277957943850287122169894) (lf 52232641470487) (lf 9298226494919463764140)) (node (node (lf 84626873552489231146975240) (lf 3539327) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1532077) (lf 51132995575837) (lf 811059)) (node (lf 14966841503) (lf 46734412128261) (lf 141302345441441) (lf 141304358904033)) (node (lf 6912598055) (lf 6241755149) (lf 62129454243941) (lf 3309863))) (node (node (node (lf 5435957257) (lf 3391845) (lf 5435957257) (lf 5435957257)) (lf 7583703085) (lf 53332287348821) (lf 140203907735787)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956079) (lf 139103053717709) (lf 8523833435)) (node (lf 53330676293657) (lf 56630687899719) (lf 15772475619) (lf 3326211)) (node (lf 10920724719606016802824) (lf 62128917192781) (lf 128108541542600) (lf 3309881)))) (node (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430763) (lf 6107603027) (lf 68727060930661)) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (lf 12819308711) (lf 1008925627905638600) (lf 132507192107241)) (node (lf 51129505521677) (lf 1581121) (lf 123710025195679) (lf 115457138711704186634747966)) (node (lf 2617548835) (lf 119311039013063) (lf 125909316706469) (lf 3490065))) (node (node (node (lf 110511187370117) (lf 3244369) (lf 110511187370117) (lf 110511187370117)) (lf 8707655931444491223180) (lf 102762974708232082422267924) (lf 139104396091621)) (node (node (lf 1252047977422446610) (lf 3375485) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1531963) (lf 68725987057755) (lf 1007733)) (node (lf 4228112407) (lf 12953526449) (lf 106390194929469984315408416) (lf 70927023841345)) (node (lf 6778363941) (lf 1794253) (lf 128108608643239) (lf 3277083))) (node (node (node (lf 918828892453707908) (lf 3211615) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 103366625961301253300994070) (lf 62129856929839)) (node (node (lf 84628054252200188107210760) (lf 125354526933016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1581229) (lf 105181121531399715726917660) (lf 1851602)) (node (lf 35736342749213) (lf 117111747322053) (lf 9445746397716005126304) (lf 141304224686273)) (node (lf 15503515811) (lf 14832771277) (lf 7584161895) (lf 3457321))) (node (node (node (lf 10805715085) (lf 3539301) (lf 10805715085) (lf 10805715085)) (lf 7583834161) (lf 53332287348761) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 1884262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732696719620923834398) (lf 9298167940976811278492) (lf 2072701)) (node (lf 123705863954589) (lf 14362935495) (lf 1876069) (lf 3514795)) (node (lf 10920940896786848202760) (lf 62128917192721) (lf 7315742763) (lf 3506491))))) (node (node (node (node (node (lf 141839281831940) (lf 3375425) (lf 141839281831940) (lf 141839281831940)) (lf 58826892337187) (lf 132505178579145) (lf 15906726059)) (node (node (lf 14026940553) (lf 3539303) (lf 14026940553) (lf 14026940553)) (lf 132504104607917) (lf 53332287234073) (lf 1080995317913796782)) (node (lf 837756402579759250) (lf 12953575583) (lf 53332690034719) (lf 14020088513050675347548)) (node (lf 123705863938201) (lf 40136939708425) (lf 107598678076773038304280644) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (lf 59926672416781) (lf 14698586323) (lf 68726792429645)) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (lf 12752191654) (lf 6376087579) (lf 132507057856689)) (node (lf 10805813403) (lf 70922862534705) (lf 140202699612319) (lf 141304358887615)) (node (lf 11208532131) (lf 119311039013001) (lf 1062977070778040484) (lf 3211543))) (node (node (node (lf 109961364504713) (lf 3473749) (lf 109961364504713) (lf 109961364504713)) (lf 7449485359) (lf 121510330785989) (lf 132507057627309)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (lf 11585104751532957909018) (lf 53332555767885) (lf 974947)) (node (lf 12819112095) (lf 1613893) (lf 123710025179297) (lf 70926889525313)) (node (lf 11611185285) (lf 5436448837) (lf 131407143297191) (lf 3522845))) (node (node (node (lf 11678236816) (lf 3408225) (lf 11678236816) (lf 11678236816)) (lf 16040583343) (lf 122610110882003) (lf 69826438324271)) (node (node (lf 828750302635278472) (lf 1523770) (lf 828750302635278472) (lf 828750302635278472)) (lf 2072749) (lf 121510733455517) (lf 8523800663)) (node (lf 35736342732825) (lf 125907571875973) (lf 7181475939) (lf 3187075)) (node (lf 3288653833) (lf 14832738445) (lf 7584161865) (lf 3375405)))) (node (node (node (node (lf 10872832132) (lf 3506497) (lf 10872832132) (lf 10872832132)) (lf 58827831894059) (lf 132506252353737) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 3441003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080969475564880044) (lf 123709622509769) (lf 62129856946257)) (node (lf 1286173) (lf 12819325103) (lf 69825364451415) (lf 16980484317)) (node (lf 123708011454617) (lf 99135754527523827993837576) (lf 107598678076771388835266596) (lf 3162383))) (node (node (node (lf 4899020805) (lf 3244363) (lf 4899020805) (lf 4899020805)) (lf 11068532857727317475340) (lf 14698569875) (lf 110016382146554406048989228)) (node (node (lf 46731190509573) (lf 3359091) (lf 46731190509573) (lf 46731190509573)) (lf 1515577) (lf 14832853147) (lf 9445818464107210014928)) (node (lf 990879889489084556) (lf 11806492703664705503264) (lf 1144036915530088606) (lf 140754603065534)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 1892455) (lf 3375385))) (node (node (node (lf 24740957888517) (lf 3408215) (lf 24740957888517) (lf 24740957888517)) (lf 4228243495) (lf 120960574963908) (lf 139104127393965)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 12819325099) (lf 53332555702301) (lf 1007699)) (node (lf 14966579355) (lf 46734143692805) (lf 123709890896033) (lf 141304359002353)) (node (lf 1026915284114751620) (lf 6241755205) (lf 1071984270166769830) (lf 3178789))) (node (node (node (lf 5435957261) (lf 3514795) (lf 5435957261) (lf 5435957261)) (lf 4362477615) (lf 999917878962077846) (lf 13503584177088541540398)) (node (node (lf 7969822190145161576584) (lf 138551887888456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356244527) (lf 139103322218701) (lf 8389615707)) (node (lf 53330676293661) (lf 1026932878649892996) (lf 15504023779) (lf 3260675)) (node (lf 3288637449) (lf 53331750395977) (lf 132506789404873) (lf 3522861)))) (node (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (lf 129205167038635) (lf 1008921229187940496) (lf 68726792478821)) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 123709622493337) (lf 111225898279995991998988336)) (node (lf 51129237069837) (lf 17114325167) (lf 12913288357382577635358) (lf 69826975096895)) (node (lf 8265006124671624773784) (lf 119310502125765) (lf 128108474425509) (lf 3293455))) (node (node (node (lf 4899151881) (lf 3457357) (lf 4899151881) (lf 4899151881)) (lf 11879686285) (lf 102762974726248130400632900) (lf 139104127639781)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (lf 1515673) (lf 999920078253867162) (lf 9445818464106941382832)) (node (lf 2080595991) (lf 12953575601) (lf 106390194929471084095537184) (lf 2105473)) (node (lf 3020202019) (lf 745549) (lf 108202919607636519910162470) (lf 3522841))) (node (node (node (lf 86321394720901) (lf 3359067) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 52232641372183) (lf 1957999)) (node (node (lf 84628054144109948558278664) (lf 3211649) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1532061) (lf 68725718556701) (lf 679987)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 9445746397716005191888) (lf 141304358904001)) (node (lf 56628003266595) (lf 7315496973) (lf 57731273498697) (lf 3375401))) (node (node (node (lf 5436088337) (lf 3424613) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 48934106603593) (lf 132507192090799)) (node (node (lf 32437539397651) (lf 1835104) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956063) (lf 121510330736797) (lf 8523833403)) (node (lf 53330676293649) (lf 179226167279687) (lf 15504007331) (lf 3350935)) (node (lf 10920940896786848202788) (lf 62128917192777) (lf 131957033582792) (lf 3359035)))) (node (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (lf 1053944578930204834) (lf 5704933395) (lf 62129722662989)) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (lf 12819308695) (lf 977398781112287384) (lf 141303419363565)) (node (lf 51129237020685) (lf 35738356228145) (lf 140202833862871) (lf 115457138711704186634616894)) (node (lf 2885984291) (lf 128107668906183) (lf 130307766132901) (lf 3391763))) (node (node (node (lf 110511187435657) (lf 3342673) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 102762974726246480931749908) (lf 132507057823949)) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (lf 34638576115739) (lf 53332555816989) (lf 958563)) (node (lf 6375596055) (lf 12953526433) (lf 123710025212121) (lf 70927023743073)) (node (lf 6778298373) (lf 1925325) (lf 131407277777063) (lf 3326235))) (node (node (node (lf 148437157003280) (lf 3277151) (lf 148437157003280) (lf 148437157003280)) (lf 12819226795) (lf 103367511432038939215151126) (lf 69826572574823)) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1581213) (lf 123709890978005) (lf 8389566565)) (node (lf 35736342749209) (lf 125907840344261) (lf 9445746397715736690848) (lf 141303419248833)) (node (lf 15503581351) (lf 14832738501) (lf 7047274569) (lf 3522857))) (node (node (node (lf 11879456909) (lf 3359079) (lf 11879456909) (lf 11879456909)) (lf 7583703057) (lf 48934106505241) (lf 140203773485287)) (node (node (lf 10404369013426501148690) (lf 1966192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11732696719070832476190) (lf 9298154428528259072156) (lf 114852675792889672658419804)) (node (lf 106113677910169) (lf 15436677319) (lf 59930430971973) (lf 3547567)) (node (lf 10920940896786848186376) (lf 12396644407632368042000) (lf 7449960491) (lf 3522875))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 132506252353741) (lf 16040943843)) (node (node (lf 11879587985) (lf 3178857) (lf 11879587985) (lf 11879587985)) (lf 132503030833297) (lf 123709622509781) (lf 1144046262788374702)) (node (lf 981871590655615122) (lf 17114341567) (lf 69825498701911) (lf 14020102025498824900700)) (node (lf 123705863938193) (lf 44535120437257) (lf 107598678076773038304280612) (lf 3178765))) (node (node (node (lf 882795696314450053) (lf 3539273) (lf 882795696314450053) (lf 882795696314450053)) (lf 11068262641749675245580) (lf 14295916691) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (lf 12752191638) (lf 104576584825608357357961242) (lf 141303419347121)) (node (lf 10537361549) (lf 11806208975238511067168) (lf 140202699579551) (lf 141304358756543)) (node (lf 11476967587) (lf 128107668906121) (lf 1044961022799544484) (lf 3227927))) (node (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (lf 3154468903) (lf 990910679573217476) (lf 139104127590605)) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (lf 11585104751532957843482) (lf 68725987057749) (lf 974931)) (node (lf 14966595743) (lf 46734412161093) (lf 141302345490593) (lf 70926889394241)) (node (lf 15369347237) (lf 6241787981) (lf 1071984270166999238) (lf 3522847))) (node (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 999917878962176198) (lf 69826438291503)) (node (node (lf 972865490711134344) (lf 1572928) (lf 972865490711134344) (lf 972865490711134344)) (lf 2072733) (lf 123709890928845) (lf 7986798679)) (node (lf 53328528777241) (lf 125908377247941) (lf 6778806307) (lf 3195139)) (node (lf 7046832167) (lf 15906480269) (lf 13282160193960349040712) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 123709085524113) (lf 62129722712165)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 123709622509721) (lf 62129722695761)) (node (lf 18143888236557) (lf 17114325179) (lf 69825364418591) (lf 140754468831452)) (node (lf 123708011454609) (lf 99135754527527676485877768) (lf 107598678076773038304034852) (lf 3211535))) (node (node (node (lf 1677860873) (lf 3260747) (lf 1677860873) (lf 1677860873)) (lf 11068532859376786243596) (lf 981902380739747986) (lf 132507057873125)) (node (node (lf 10182981046450943836164) (lf 3391859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362543129) (lf 14967070931) (lf 9445818464107210014896)) (node (lf 2214846487) (lf 96718788228421268019740704) (lf 1843297) (lf 140754602934462)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 61029808136231) (lf 3408153))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (lf 7449468967) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (lf 104466155389082) (lf 68725987057693) (lf 1007667)) (node (lf 12819095703) (lf 55530236715013) (lf 141302345474209) (lf 141304359002337)) (node (lf 1368103) (lf 5167947789) (lf 1071983720075411622) (lf 3211559))) (node (node (node (lf 2214731785) (lf 3539297) (lf 2214731785) (lf 2214731785)) (lf 4362477613) (lf 999917328870719638) (lf 13503584176538450182190)) (node (node (lf 972878685320454280) (lf 1736788) (lf 972878685320454280) (lf 972878685320454280)) (lf 35738356244511) (lf 123709890863261) (lf 8389615675)) (node (lf 35736342700049) (lf 1026937276964839556) (lf 15772459235) (lf 3285391)) (node (lf 7046897701) (lf 62127843418185) (lf 132506789388489) (lf 3359023)))) (node (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (lf 837765199746654370) (lf 1728595) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 3244399) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1515685) (lf 119311307448473) (lf 111225898279995991730552880)) (node (lf 18143888187405) (lf 17114325151) (lf 123710025195735) (lf 69826438225983)) (node (lf 8265006124671490523280) (lf 128106595147973) (lf 130307497681093) (lf 3326223))) (node (node (node (lf 9740205143287027277828) (lf 3178833) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11611185293) (lf 102762089264516544363790356) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 12953526425) (lf 1810525) (lf 9445818463007429755056)) (node (lf 4228112411) (lf 12953575585) (lf 106390194929471084095471648) (lf 70927023841393)) (node (lf 6778298403) (lf 876635) (lf 108203214755541699262988326) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 65427317907479) (lf 62129856929895)) (node (node (lf 84628054252200188107210772) (lf 3244417) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 2072763) (lf 68725718491165) (lf 111830139851395718072385586)) (node (lf 1318945) (lf 11953868503918762827780) (lf 8302034753247350751392) (lf 141304358772929)) (node (lf 1324114368627269666) (lf 100344827939109294114897932) (lf 7047274597) (lf 3408169))) (node (node (node (lf 5436219409) (lf 3457381) (lf 5436219409) (lf 5436219409)) (lf 62126769446957) (lf 48934106603545) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 131956697071716) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705583) (lf 139103053717661) (lf 8255266875)) (node (lf 87046200935750735069642768) (lf 179227241021511) (lf 15772442787) (lf 3449251)) (node (lf 10920940892388130586632) (lf 53331750363153) (lf 1925227) (lf 3391803)))) (node (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 6107619411) (lf 62129722662957)) (node (node (lf 115459056910483) (lf 3375473) (lf 115459056910483) (lf 115459056910483)) (lf 12416508055) (lf 1008925627905540248) (lf 132507192107217)) (node (lf 10478164982626875818004) (lf 70922862583865) (lf 123710025162911) (lf 115457138711704186097745982)) (node (lf 2886000675) (lf 128106595147913) (lf 128108474179749) (lf 3490067))) (node (node (node (lf 83572548509828) (lf 3375445) (lf 83572548509828) (lf 83572548509828)) (lf 3288719403) (lf 102762974726248130400518164) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 34638576050203) (lf 68725718605909) (lf 958547)) (node (lf 6375858207) (lf 17248559289) (lf 123710025212113) (lf 70927023743041)) (node (lf 10773348923200854310916) (lf 1925339) (lf 128108608413863) (lf 3391773))) (node (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 103367511405016791359471638) (lf 62129856897071)) (node (node (lf 119307817394327) (lf 1245208) (lf 119307817394327) (lf 119307817394327)) (lf 2072769) (lf 139103322218715) (lf 8389566549)) (node (lf 53328528793625) (lf 112713432342661) (lf 9445746396616225063072) (lf 1157564759124213952)) (node (lf 126455515504802) (lf 15906480325) (lf 62129454227529) (lf 3162411))) (node (node (node (lf 14026940557) (lf 3408231) (lf 14026940557) (lf 14026940557)) (lf 62126769446929) (lf 53332287332425) (lf 131407411994799)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (lf 12953575611) (lf 1826911) (lf 14020102025499227619436)) (node (lf 123705863954585) (lf 15436792007) (lf 57731139018789) (lf 3178761)) (node (lf 1400875) (lf 12396716465226405969936) (lf 109412288176133265261609002) (lf 3277119))))) (node (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (lf 32438747488291) (lf 123709085556881) (lf 16040943787)) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (lf 132504104607889) (lf 119311441764553) (lf 1144045712696983726)) (node (lf 981886983952629915) (lf 140200686117039) (lf 53332690001951) (lf 17249050861)) (node (lf 106113677861009) (lf 48933703852041) (lf 107598382910851810972958756) (lf 3195149))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 14698602707) (lf 59930162339885)) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (lf 12349390998) (lf 14967087323) (lf 132507057660081)) (node (lf 14832345243) (lf 11806492703664705568816) (lf 1008928926708973726) (lf 140203773386943)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 1062975421309026468) (lf 3277079))) (node (node (node (lf 24740957921293) (lf 3539285) (lf 24740957921293) (lf 24740957921293)) (lf 4228243499) (lf 120960776315090) (lf 139104127590573)) (node (node (lf 14429708439) (lf 3359103) (lf 14429708439) (lf 14429708439)) (lf 11585104749883086422042) (lf 53332555767837) (lf 974899)) (node (lf 10671579287) (lf 55530505183301) (lf 141302345474265) (lf 70926084087873)) (node (lf 125905692565637) (lf 7315529805) (lf 1071984270166999206) (lf 3178785))) (node (node (node (lf 1140957193) (lf 3473761) (lf 1140957193) (lf 1140957193)) (lf 3288719405) (lf 999917878962176150) (lf 13503521126143666995246)) (node (node (lf 972878685320454294) (lf 131954818023496) (lf 972878685320454294) (lf 972878685320454294)) (lf 1135012671697289372) (lf 139103322218709) (lf 8523849851)) (node (lf 35736342732817) (lf 125908377182341) (lf 7181492323) (lf 3227907)) (node (lf 3825524745) (lf 8707854109071898083468) (lf 132506789404901) (lf 3440941)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 132505178546321) (lf 68727060930667)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 1080969475564863632) (lf 119311441666201) (lf 111225898279995991999184944)) (node (lf 15944730714125) (lf 140200551866543) (lf 12913153249393756520478) (lf 2089087)) (node (lf 7084274890716363292816) (lf 99135754527527676485861384) (lf 130307766132963) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 1744981) (lf 139104396091627)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 171528109367320) (lf 14967070875) (lf 8892402629997261095088)) (node (lf 4228128799) (lf 11806492703664302850080) (lf 53332690051153) (lf 1153061708313116862)) (node (lf 1017906985415508131) (lf 8560262142083443769480) (lf 108203214782563847118798918) (lf 3424537))) (node (node (node (lf 9887797112474236461060) (lf 3490135) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449600047) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (lf 1581243) (lf 68725718556749) (lf 811091)) (node (lf 14966579351) (lf 55531042086981) (lf 123709622460577) (lf 141304359002305)) (node (lf 6912532515) (lf 7315628109) (lf 1908841) (lf 3227943))) (node (node (node (lf 3288473609) (lf 3375461) (lf 3288473609) (lf 3288473609)) (lf 3288702993) (lf 1777753) (lf 132507192090855)) (node (node (lf 1269787) (lf 1753174) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 139103322218653) (lf 8523833451)) (node (lf 53328528744465) (lf 1630279) (lf 15369789603) (lf 3293443)) (node (lf 7046733833) (lf 44535388905489) (lf 131957033582820) (lf 3457327)))) (node (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (lf 1053937981860438178) (lf 5839167571) (lf 68726792478765)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 1507492) (lf 123709622395033) (lf 111225898279994892218925104)) (node (lf 51129505521685) (lf 9371810785588751483038) (lf 140202833862875) (lf 115457138711704186634747998)) (node (lf 1335331) (lf 110514274869385) (lf 130307497681061) (lf 3440913))) (node (node (node (lf 84122371432581) (lf 3211601) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 102762974726248130400632852) (lf 139104127639725)) (node (node (lf 1252017190694215698) (lf 3219847) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12953526425) (lf 53332555817045) (lf 974965)) (node (lf 6375596059) (lf 17248559295) (lf 106390194929471083827036192) (lf 70927023841377)) (node (lf 3020201989) (lf 181426532859980) (lf 108203214782563847118569510) (lf 3244315))) (node (node (node (lf 112710479126669) (lf 3277149) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 103367511432038939215151174) (lf 69826572574827)) (node (node (lf 84628054252196339615170568) (lf 117657945423896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12550774941) (lf 105180088500219139439820828) (lf 1859795)) (node (lf 18144022470681) (lf 11953940561512800755716) (lf 9445746397716005191840) (lf 141304224686305)) (node (lf 11745419427) (lf 14027432133) (lf 62129454243913) (lf 3424553))) (node (node (node (lf 82209907429036952849055752) (lf 3506533) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362477585) (lf 53332287348809) (lf 132507192058031)) (node (node (lf 50031738707987) (lf 1867876) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705567) (lf 8265136760400524181660) (lf 8255135803)) (node (lf 88521357631641) (lf 127008023060679) (lf 1053968771944571042) (lf 3482023)) (node (lf 10920940896786177097736) (lf 62127843385361) (lf 7449976939) (lf 3440955)))) (node (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 5839151123) (lf 68727060930637)) (node (node (lf 15944596496403) (lf 3408241) (lf 15944596496403) (lf 15944596496403)) (lf 12819161239) (lf 1794139) (lf 132507192107185)) (node (lf 10478164982626875817996) (lf 35738356162593) (lf 140202833862815) (lf 115457138711701987074490430)) (node (lf 3422904355) (lf 128107668906181) (lf 130307497435301) (lf 3522835))) (node (node (node (lf 109960827576452) (lf 3391829) (lf 109960827576452) (lf 109960827576452)) (lf 3288719399) (lf 121510599237843) (lf 139104396091597)) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (lf 67624193450027) (lf 51133398294557) (lf 958515)) (node (lf 86441664369572614550798358) (lf 141300197695665) (lf 123710025212065) (lf 70927023611969)) (node (lf 11611185315) (lf 15705260236) (lf 131407143526599) (lf 3440925))) (node (node (node (lf 1433745) (lf 3342687) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 103367511432038939215052822) (lf 69826572574767)) (node (node (lf 119307280507017) (lf 1277980) (lf 119307280507017) (lf 119307280507017)) (lf 16980123805) (lf 123709890977949) (lf 7852564565)) (node (lf 53330676293663) (lf 125908377215173) (lf 1859683) (lf 1157563658807279808)) (node (lf 3825524773) (lf 13758931085) (lf 7584161893) (lf 3195179))) (node (node (node (lf 10805715081) (lf 3424615) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 53332287332377) (lf 140203773485231)) (node (node (lf 120407060603027) (lf 2064508) (lf 120407060603027) (lf 120407060603027)) (lf 140200686117051) (lf 53332690034775) (lf 14020102025499227619420)) (node (lf 123708011454623) (lf 1646665) (lf 64328745918501) (lf 3211529)) (node (lf 32438747504683) (lf 12396716473473078755344) (lf 16040960235) (lf 3326271))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ca481c35f0889 0x14e2482c4bb09fe 0x10f2483c3f10996 0x18a21ac4350d7a) (w 0x1bf221ec18502f2 0xef427d49098dda 0x2436273870c9217 0xedc3b388b11055)) (q (w 0x24461a7890f8006 0x244e26e84eb077d 0x201448ac8bd107d 0x138427883be922f) (w 0x20363bd880c9233 0x229443a491b864a 0x1d9e3b48766923b 0x3cc3c487698006))) (q (q (w 0x247e090811d00a2 0x16c3b288b70f19 0x3cc07889218006 0x248e090811d0096) (w 0x15da492c8b3100d 0x240e54927834e 0x232443d4929800a 0x24b620885589257)) (q (w 0x2014497c8bd1175 0x24ce19486ff1263 0xca249ac8bd1009 0x5c449949379262) (w 0x24e63bc88449267 0x168a48bc917086d 0x22a49dc63d038a 0x1334299405580aa)))) (q (q (q (w 0x16c3b98794927b 0x1e5645586d48ee7 0x1bfa455c18900c5 0x1094223493f89a6) (w 0x250e45e87ac9283 0x200a4a2c42108c9 0x108c36c49479192 0x252e459884c9293)) (q (w 0x724005494d919a 0x58c197494f8382 0x254e282853292a3 0x23324aac65b0d1d) (w 0xcb24abc87f1166 0x23244634959855a 0x131c0b5853292b7 0x21fe459887e92bb))) (q (q (w 0x2272463c947118d 0x1a3c38b894792b6 0x2586497889e92bf 0x218a4b1c42108d1) (w 0x14cc45dc8bb117a 0x21a6435886892cb 0x24c419749679016 0x25ae273844692d3)) (q (w 0x111a4b6c0af0139 0x11042d2496f89d2 0xd0c22449718dae 0xa9c0a680c892e7) (w 0xef427c49758546 0x25e645b882892ef 0x25ee02d83b70f1a 0x22724bec65d0caa))))) (q (q (q (q (w 0x256c430497f9192 0x260e463832a9303 0x21ca4c2c48f11dd 0x261e3f388739166) (w 0x2724c4c22d0b16 0x1254476498b884a 0x1f7e45b87de931b 0x1f9249ac93510e1)) (q (w 0x22dc3da47e5917a 0x10e24c7c7a30f6b 0x1dd44324991882e 0x264e21184468eeb) (w 0x189411689870b19 0x21c645e8870930f 0x1a5c2c68995913e 0x230445287e8932f))) (q (q (w 0x1f0e3bd87c28fd3 0x9544ccc14300c5 0x267643588c29337 0x267e43a88a51085) (w 0x23024d0c35f0b49 0x1fa437e49a3914a 0x22cc3df47e9845a 0x170c39849a59082)) (q (w 0x26a636586fe934f 0x11224d5c6ed0dfd 0x189437e49ad884a 0xddc23449af8dce) (w 0x26ce33a872a9363 0x26d61ee83db0e19 0x1ef24dbc3150549 0x191c2d147bd917a)))) (q (q (q (w 0x15ac2d04647838a 0x21ee4bf887a9373 0x25fe183830900c5 0x15724ddc95b1171) (w 0x111a4dec40b092e 0xc3415249bf8dae 0x270e282871a9383 0x1cb24e2c421088d)) (q (w 0x27263a689c78a36 0xc3e187831100c5 0xeda188c7790f81 0x15bc2d147799052) (w 0x272e1af85a08f83 0x22fc420c8b31081 0x273e498832a939b 0x274636386cd0e35))) (q (q (w 0x1c724e9c6f30581 0xe2238ec71f0d82 0x116a38fc38b00e2 0x12bc29449d5882e) (w 0x1740ca49d78296 0x1b9c37e41938326 0x9f41fc8696832b 0x276e45b876493b3)) (q (w 0x1d8e3b18827076d 0xd5c41388b51021 0x277e207806293bb 0x2786143828100c5) (w 0x278e316856d0b41 0x11924f2c0bf00c5 0x17124f3c515084e 0x1aaa4f4c66f0ae2)))))) (q (q (q (q (q (w 0xefa4f5c6710c5e 0x17a42d249ed86ca 0x112a4f7c56b06be 0xd9422249f18846) (w 0x1e4444b87fc93e7 0x212217dc05b05f6 0x13844f847fd9192 0x209c45a87849093)) (q (w 0x1bf2413c3b7009e 0x27c63a2817112d2 0xb3421181470209 0x1b6c4d749f58db2) (w 0x161436486fc935f 0x27e6498832693ef 0x15ac1bb85e90b91 0x27f606082a693f7))) (q (q (w 0x27fe2f183f30719 0x1612455c17d1155 0x1eba500c7030d92 0xd8c2d24a03924a) (w 0x15b4489870c940b 0x28260a38108940f 0x20b2505c1cd0b69 0x215c3b6c3b70eda)) (q (w 0x28360db81fa905b 0x1204507c03301b5 0x284e1a184349423 0xa8a507c165141d) (w 0x3041524a1585d2 0x28661a48434942f 0x286250dc3491321 0x1b3c21c4a1988fa)))) (q (q (q (w 0x18742c24a1d8b12 0x25c5044a1f8ac2 0x11fc0b880d49413 0xd242ee858c9443) (w 0x28962b085829447 0x20fa513c8710fa9 0x22943d8483f9286 0x7ec06d89438fb2)) (q (w 0x28a613c82ad0066 0xeda515c1630651 0x314153482b9056 0x28be25a8434945b) (w 0x1f5a518c3f30a71 0x29c5074925924a 0x28d62f385a29467 0x1f5a51bc3df0b4d))) (q (q (w 0x24940fd47d79166 0x28ee100890e9473 0x16c41a88b50f15 0x1dde3bb87d8947b) (w 0x16ba3ecc14b0211 0x1e3402d4a3f8ac2 0x1dee3bd87b28f1b 0x1eba3d9c3dd0895)) (q (w 0x186437e47af9166 0x120c5074a418db6 0x21d64d18874941f 0x16d24d1c1650a71) (w 0x258434b4a4386e2 0x10da523c6fd148b 0x1b743818a49939a 0x28961a48a249497))))) (q (q (q (q (w 0x10da526c6cb086d 0x243a527c6dd098a 0x160a528c5670ad2 0x11cc1a48439133e) (w 0x21d42c24a53882e 0x1b6c36686d10e06 0x295e432853894ab 0xa9c152825f1331)) (q (w 0x29661fa838c9333 0x13a452dc4910899 0x297e27084b294bb 0xb32530c487088d) (w 0x280c1974a63842e 0x7341544a6581b2 0x20c641883b694cf 0x1bb4534c4cd0dfd))) (q (q (w 0x1134210849c94d7 0x1dd44264a6d8896 0x19d42e247758a66 0x1e064588780909b) (w 0xa409c8b11025 0x1c6a3b0c8b50ec2 0x1bea537c6e70e6e 0x13fc22b4a71917e)) (q (w 0x181c10b4a73883a 0x15ac2b6868694eb 0x21362b5884c94ef 0x168253cc6750e51) (w 0x15ac2e24a7b8bda 0x29fe1f9869694fb 0x23d6312862111e9 0xdbc540c41708b9)))) (q (q (q (w 0x1bfc36584329507 0x21144ce8704950b 0x242e1dd890a908b 0x18a4cec0c101d5) (w 0x18a543c313062a 0xe9a544c3030602 0x116a545c3db07b2 0x194c38c4a8d815e)) (q (w 0x17fc1df4a8f85d2 0x2a4635986b507c2 0x10da549c0bb01c5 0x10c42c44a95882e) (w 0xddc23244318d9e 0x2a6608584fa952f 0x2a6e2f586750d65 0x1ac254ec6e70e35))) (q (q (w 0x103c02a4a9f8c86 0x1e4644b879080ab 0x1bfa4eec9dd076d 0x19ec3954aa18dce) (w 0x1e2c45a87c69547 0x14c41c084568f8f 0x1f1e3e3805a8703 0x25ea552c4310865)) (q (w 0xb02553c50d0a16 0x2aa646481fd0fe6 0x1caa555c63d0b51 0x3042354aad8ce2) (w 0x2ac652486fe955f 0xa92559c51b0e61 0x102c2aa4ab5818e 0x22dc4494ab7892e))))))) (q (q (q (q (q (q (w 0x20a61db86671052 0x3e400187670f6d 0x1ede10881ae8ecf 0x27202ac03b00a9) (w 0x9fc0314ab98856 0x23243ca427f850a 0x102c24585528f2b 0xaa255ec51b1577)) (q (w 0x125c07349a7934e 0x2b0606282a4957f 0x266a561c56f035d 0x23243f94085810a) (w 0x1fee40787fa8fe7 0xa4cdc5e70b89 0x25e442c47658eca 0x1e8a4bcc50f076e))) (q (q (w 0x16a4edc00313b6 0xddc2e247918f22 0x2b1e52686fe958b 0x1cc253ac25d14e9) (w 0x1d2c4f54ac9861a 0x297e2118a5e93d7 0x288a4ecc74713b1 0x1af42184a238dbe)) (q (w 0x294e36f8a528863 0x261a519c47d1465 0x1b7c50e49878db6 0x28a62f18a28943b) (w 0x1a121c0c4770701 0x2b2e39185ff0d36 0xa3b8c7710005 0x1dbc001476b8ed6)))) (q (q (q (w 0x1dbe3c7805a8007 0x16a3c5c78b00b5 0x1e6403b405b8f26 0x1de3cb80768f1f) (w 0x2523c9c79b0129 0x1e7c04a47978f3a 0x4fe3e2813e812b 0x9420d0c7c90341)) (q (w 0x1fb412847998fde 0xede41783b684a3 0x12921eac83307a9 0x214c252479b90aa) (w 0x1e7644485fc894b 0x17f23cfc88d0bf9 0x222c2fe47c5910e 0x1f2645686d48bfb))) (q (q (w 0x68236ac8af0da9 0x232412841a19192 0x129646484a484a3 0x20823e2c8c90f89) (w 0x229445147ed914a 0x1e6645287988fdf 0x1e7a1eac8a507a9 0x21ac411479f914a)) (q (w 0x208e435884e9043 0x1e5a3c7c86b0f1d 0x21ac3cd479790d6 0x1fd645e87f48f37) (w 0x1e723c9c8bd0f25 0x22f43e4479d917a 0x207e459881e8f93 0x1faa36ac8b30da9))))) (q (q (q (q (w 0x203c3ed47eb901e 0x25640780948fb7 0x205209fc80f027d 0x22d43ee480f916a) (w 0x205645a88908fbb 0x1e1a3c5c8b50f15 0x22dc3b24787916e 0x1de645b87788ecb)) (q (w 0x1e9240cc8b11031 0x22c43e747a59162 0x1dae44b876a8f9f 0x16a001c85d0005) (w 0x21741db405b90ba 0x1e0e4008782876f 0x1eea3d4c8010f51 0x20043ff47bb9002))) (q (q (w 0x1dc640087708fff 0x2a400c2631595 0x15943ca41018202 0x1ece1f087b2905f) (w 0xd6420084e507cd 0xec207808a8803 0x213e2b686d89067 0x214e33d85710c11)) (q (w 0x157242ac77310bd 0x47242ec4110ea2 0x171242fc4cd02d6 0x6e40fd486b8cf6) (w 0x11c1fa878e910f 0x222e02e828c9113 0x16942d183dd06d1 0x224613a8696911b)))) (q (q (q (w 0x225e0dc86df143d 0x10d2451c2710d2d 0x7fc49048a58696 0xcc24189fe915b) (w 0x22c61368326915f 0xddc2e286d708c9 0xc3f0820c9167 0x1ec63f687b0916b)) (q (w 0x199e02d88990ccd 0x1a5a44cc61d1445 0x106c21b48b7928e 0x9bc023822c917b) (w 0x27fe26385329193 0x68250fc02903ed 0x7ea511c2010ad2 0x36a565c0330bc6))) (q (q (w 0x1b62566c02d02de 0xd2450e41a7834e 0x207c4504acf8bc2 0x1dbc40c837495a3) (w 0x1b8432d871895a7 0x270e37189c295ab 0x2b5256bc8690a71 0xbbc56cc327118e)) (q (w 0xfcc4cb4adb8de6 0x115a4cbc2710c3a 0xe2a4a6c717129a 0x98434241e783ce) (w 0x10d256ec5c50b92 0x1bcc56a4adf898e 0x2b8e37989c295c3 0x10da572c25f03b9)))))) (q (q (q (q (q (w 0x2b9e23f80a7098e 0x31e063852908c9 0x1eaa574c9950d1d 0x2bb622d8aeb8ffa) (w 0xa5a577c5ff0d05 0x2bce0fd8af18362 0x270a57ac1b90b09 0x20d257bc6f305de)) (q (w 0x1dba57cc3fd0ec6 0x171257dc2f105e6 0x11a257ec36f0ca6 0x2c43cb40c7818e) (w 0x2bc1544aff81e6 0x1d8c3c24b01839a 0x8b4113804f040a 0x2c1607982c69607))) (q (q (w 0x23ca583c2ef1455 0x2c2e4808b098e9a 0x22c419782ef02e2 0x131c4914b0d855a) (w 0x7fc4bd4b0f91e6 0xb425f84d11623 0x36c21a82c1016a 0x11d417485f501aa)) (q (w 0x10ac47782a5077e 0xd6c00584290132 0xa540e481c10686 0x29c2d185a10db2) (w 0x2c3a589c6bf0d72 0xb40e881cf0e9a 0x2b6c0fd81f31202 0x20143de82ad0bb2)))) (q (q (q (w 0x9e458688070fae 0x23ba587c0a702c6 0x2c21c842908ea 0x7240e08343082a) (w 0x168c2d086d91626 0x29c58788f90ad6 0x1c1c17288df02c6 0x201448a88030fe6)) (q (w 0x1f5c56588e90f5e 0xab413c8b0d100e 0x2c5617288de9627 0x2c4c2f488f9161e) (w 0x201c3eb8acb11d2 0x2c3e1568279161a 0x1d34479847f15bd 0x29c47c8adb1202))) (q (q (w 0x16a446f856b0686 0xab438382e50b46 0x9e45868805122a 0x23b446e8b0f0362) (w 0xbac32e825095bf 0x36c49181e103fe 0x23cc23f8acd098e 0x23e456d89010e9a)) (q (w 0x29c50888e90bd2 0x2b7c17288df02c6 0x1ef43d78b0f0366 0x2c344018805100e) (w 0x238c47682e311c2 0x78613c88dd055a 0x12ca4a3c9470d1d 0x14cc20a80ef09fa))))) (q (q (q (q (w 0x11fc2638ae7023a 0x1b8c4774adf814e 0x13c04f8afe961f 0x1f443c3876500b6) (w 0x15841a981d50f9a 0x8040ff86d10d9e 0x7cc34b83c900d6 0x8b411385850b1a)) (q (w 0x1f9443887d70fde 0x201440388091016 0x2384586861d0372 0x23dc36f85df05c6) (w 0x238c476827903c2 0x20ea0f0c8dd055a 0x1341fe80b90f52 0x48429c80f101e6))) (q (q (w 0x28cc5108acd023a 0x5c415680a7098e 0x21a457b8b1508fe 0x202c4ad87bd0f5e) (w 0x2c344018805100e 0x240417188e104da 0x23ec3ab874b11e6 0x238c46e88ed03c2)) (q (w 0x176432d895e83c3 0xd6c2f485a092bf 0x78416e88e49467 0x15641cc85c483c3) (w 0x1c6447986530aae 0xbbc3798af70dc6 0x8b4022808a959b 0x1a3c34981ef07d2)))) (q (q (q (w 0xc4c54386530516 0x2b34480872d0e52 0x23bc23a80db004e 0x17a436c8427095a) (w 0x256c47086890ad6 0x1fbc40287e51006 0x1ebc50888e91012 0xab413c832f100e)) (q (w 0x11d44ff41ef91ca 0x148428b88ef11e6 0x2404329872909fa 0x23e42ec8adb0d1e) (w 0x191431983bf03de 0x1fbc053870d0c16 0xcbc40588691012 0x239413c8163055a))) (q (q (w 0x1f3425f877883df 0x8142b081d51246 0x7cc126804d0402 0x232411682270b0a) (w 0x1b7c2ef81b90d1e 0x1f5c3f781ef11ee 0x20243de87e510e2 0x29c1978805100e)) (q (w 0x237c156827902c6 0xb9430588e511c2 0x23b438682dd05c6 0x7be0f088e311ba) (w 0x1dc43b980b101a9 0x102c2ae883108de 0x12c10081ff040a 0x89c46488f3009a)))))))) (q (q (q (q (q (q (q (w 0x6e424f8adf045a 0x18fc47b83bf0dbe 0x1c3430586390c5e 0x2c60538a1111d2) (w 0x23ca4ffc35b14f5 0x21a40584a7b8ab2 0x1ef43f289150f5e 0xcbc40288071016)) (q (w 0x237c156826d02c6 0xb8c17288e511c2 0x7840f788fb05ba 0x2c647188dd11da) (w 0x16120f0c2f70e35 0x1c5a0f7c60d0ac6 0x23fa566c65b0dc2 0xbbc57040b18162))) (q (q (w 0x16341a7877895bf 0x197c38c4aff83de 0x1e52586c6f305ea 0x2c4e0da85650862) (w 0x10dc21c83cb06ad 0x1e3440887650836 0x4ec0f04b178f16 0x276c05c41e18de6)) (q (w 0x1064250843693b7 0x56c09d80d49633 0x9ac17583269637 0x56c1768328963b) (w 0x12fc58c84a4963f 0x1362590c41901ea 0x10e226cc76d10ae 0xd5a1e5c4370796)))) (q (q (q (w 0x1dc44088291105e 0x10d2417c8310ec6 0x14ca42bc3c50786 0xbbc45844b7896e) (w 0x1e3432c882a9647 0x7e232cc7650ed2 0x1362008c1f30022 0x136658c84370796)) (q (w 0x36a592c16b0651 0x299a593c02d02da 0x6d42c24a6785d2 0x2cae20585589653) (w 0x36a596c645077d 0x15620b0c02d02c2 0x9bc0fd4b2f880a 0x2cce31c870c9663))) (q (q (w 0x1c6a59ac1710651 0x28f41fd4b3789fa 0x2cee14987689673 0x1dc420d80a10871) (w 0x186c30685811062 0x2bfc30d87788c1b 0x6dc027461b83de 0x7e257fc2270452)) (q (w 0x7540fc4b3d9602 0x7ec0cc81f8967f 0xa40dd81fa9683 0x2d1614887949687) (w 0x169a5a3c5ed06d1 0xdcc2da4b498ade 0x2cf659e80d89697 0x6f25a6c16d0edd))))) (q (q (q (q (w 0xa450641bd8f96 0x283621386d88f97 0x2d3e2b585e90b45 0x2ca2509ca130b4d) (w 0x4cc1614b298aca 0x135e41684d696a3 0x20b613b816d065d 0x10ca5a9c6630e31)) (q (w 0x2cec1604b558832 0x2d5e01983569677 0x2d662b981d90b8d 0x1f7c3c64b5b8bd6) (w 0x9ac178832696bb 0x20ac2b2876896bf 0x2d8e0e682a296c3 0x6f25b2c6710e51))) (q (q (w 0x1b3c2da41bd8ec2 0x2da6121882896cf 0x24fa5b5c12d01ad 0x90c0f94b6d8dda) (w 0x15943e44b6f849a 0x4ec29947c98522 0x19cc358412d825a 0x2dce2b18af496e3)) (q (w 0x27c25bac56b1275 0x21042194b7784da 0x210421a4b79917e 0x1344bd4b7b917e) (w 0x2dfe21586d896fb 0x24ce36e84c51265 0x22fa527c47f149d 0xfc44be4b81903e)))) (q (q (q (w 0x25f634b868f07f2 0x55e07881570239 0x254254ac4751529 0x11d44c8495184f2) (w 0x31421489b09323 0x18841388a469707 0x12f45bc86fe970b 0x28425c3c6dd0832)) (q (w 0x2e2615680a702c6 0x17e407c87bb1061 0xb0c04982c10586 0x160c36784329717) (w 0x2e3e1a485e1171b 0x2bd2555c1c51555 0x2dec5b64b918c4a 0x2e4e36e80a709a6))) (q (q (w 0x20c458981bb0ee1 0x1b4c362841b0862 0x2e1c21986230c26 0xd242f08a19171e) (w 0x22fc43988411172 0x11f426286dd0dfe 0x115c57e87168863 0x2bf637187fd12b6)) (q (w 0x2c4e37185050e2d 0x2e5648e88c10df9 0x16ba5cbcb910c4a 0x1684355855f0ca6) (w 0xe2c1c6834307d2 0x2e662ed83710dca 0x6545cdc9610d1d 0x2e7e33f872a973b)))))) (q (q (q (q (q (w 0x11224b4c9690e09 0xc345564ba18dae 0x2e842d24aad8ea2 0x102454f4ba386be) (w 0x2cc4904409850a 0x3044b14a9f816a 0x107420f890e974b 0x2ea615982a6974f)) (q (w 0x27925b9c61516e5 0x2eae15182a503b6 0x36a5d6c2b51512 0xec25d7c029014a) (w 0x1b145734bb18816 0x28560e68a149767 0x4d402887870f19 0x1a4209ac11d0242))) (q (q (w 0x1a2c1c44bb587f6 0x210c49587ed0b5e 0xdc45298991107a 0x1b7c2b084810dca) (w 0x1cfc59a4bb78692 0x9640d48216966b 0x97c130872a8353 0x2eee49886fc9773)) (q (w 0x29c2698a4916d9 0x1fbc4044a498dba 0x2efe0af8328977b 0xcba5e0c01300a1) (w 0x18cc5964a399472 0xab413c8aca965b 0x219e3f688669597 0xcc0fd894301b1)))) (q (q (q (w 0x201c19249438bc2 0x2f1641188809787 0x1b625e3c3db0b51 0x2bac06a4bc98842) (w 0x20fc06a4aeb88b6 0x10ca41fc163086e 0x212a5e5c583133e 0x105c21b8457122a)) (q (w 0x115c3658b12979b 0x220443f8823119a 0x21ec2d74bcf8b5e 0x25660b8895890f7) (w 0x1a3a5e8c915086d 0x178c34a4bd38c3a 0xdc42d74bd587e6 0x2f66011836897af))) (q (q (w 0x1ad4355825714ed 0x1aac12b868694ef 0x1b3c2c54bdb8d6a 0x2f7e270844697bb) (w 0x1b625f0c01d01d1 0x1bc44bd4be38ae2 0x111621084448de3 0x1bc25f2c41708ad)) (q (w 0x1e1402746f18dde 0x2f642d047858f16 0x2f9e1ed836c97b3 0xaa25f4c3f30a6d) (w 0x70c0054beb83b2 0x2fbe0e2829697db 0x1744370865b147d 0x1bec45d8530947f))))) (q (q (q (q (w 0x2b544ab85b697e3 0x255e32d82f103a2 0x24f25e8cbd110c5 0x280c06c4bf382ca) (w 0x256c5374bf58652 0x25964b286fe97ef 0x2fe632f865712f5 0x6525fdc0b508b5)) (q (w 0x29143824bfd8e6a 0x141c27f897a948b 0x9dc0b9832e97ff 0xf3c25c882a9803) (w 0x1bfa601c6ff0dfa 0x24bc3ea4c058dd6 0x2b5432d8946980f 0x1a5c568838e928f))) (q (q (w 0x284054876495a3 0x1c6c4c085329813 0x11fc26285329817 0x303e0d885a4981b) (w 0x362288c8590a21 0x5760ae850715da 0x25ea576c8c71669 0x26a45274c118cc2)) (q (w 0x24bc48a84c50e8a 0x5c43a2832e9353 0x1ba430b86fc949f 0x305636587029827) (w 0x305e49789150866 0x1caa60ccb6708ad 0x306e33a872902a2 0x307628d87510e51)))) (q (q (q (w 0x277a426c5e71099 0x2b124efca9b1836 0x2dd260fc66f0ae2 0x179c4dc4b758bce) (w 0x26ce3a589b29843 0x8fe121823f0b61 0x1dba611c7cf0edd 0x14e42998075027a)) (q (w 0x20441aa42418482 0x13fc1c04c258ec2 0x30162608c04984f 0x14ca5b0c56316c1) (w 0x160a614c4bb0a02 0x1bf2615c4390d9e 0x1bea616c6e90c26 0xf9451b4c2f949a))) (q (q (w 0xcc24180da946f 0x18fc31783be9863 0x2b6e39e8ada9867 0x25ae210848512d5) (w 0x2f3c36486cf1299 0xdc437184770a0a 0x24544388a1c979f 0x29a63738a68943b)) (q (w 0x13344b24c358db6 0x30e62698a94986f 0xa9a00ec01d06d9 0x145c3964c3b83b2) (w 0x20ac105876e987b 0x30fe0a380c88417 0x31060b882ad1861 0xb7447182ef11c9))))))) (q (q (q (q (q (q (w 0x30c1524c4385aa 0x2db2622ca8900c6 0x2f442994b6d8dba 0x15842e8858497a3) (w 0x312627e8a8c988f 0x312e18386790e55 0x2a321eec3dd06d9 0x1b745584a8d8ffa)) (q (w 0x313605384d31563 0x29c2698845086d 0x18645ce48458dba 0x1a2c5894c4f8db6) (w 0x219446686fb0a62 0x1b7428286e7117e 0x2f42628c471098a 0x1c625e8c16b098e))) (q (q (w 0x314e37082f10cca 0x131434789610df5 0x25c61f4c558c32 0x30fe3108194812f) (w 0x1c0638286b90e01 0x1172382cb6708b9 0x1b2436585b5178a 0x22ec3804b678dca)) (q (w 0x59426688bb8a72 0x111c1ed836a978b 0x138c1df4c578892 0x24bc5424c5989e6) (w 0x5ac45d4a85922a 0x1b7c51248bb899a 0x21044398b8c944b 0x21da5c6c703117e)))) (q (q (q (w 0x10b436c4c5b9046 0x134c0538a4a98bb 0x8142fe4c5f882e 0xc3439545fd8caa) (w 0x1b9c39b871698c3 0xa9c0a682a28e2f 0xd1c1a6890e98c7 0x1b6c6168c02869b)) (q (w 0x174c2b08a4298cb 0xfd40b985389487 0x10a4062846c98cf 0x5260a4831698d3) (w 0x218435e87fd08ad 0x8143e24c6b92ca 0x24bc3804c6d8cc2 0x200640085c498df))) (q (q (w 0x18a638c7db03e9 0xa92639ca89156a 0xe6c2334c75866e 0xd2421c439b88da) (w 0x23bc5d288ec98ef 0x120c23b847d11ba 0x10844774ba588de 0xab44a84c7991da)) (q (w 0x31ee50180d492a3 0xe2263ec8750e05 0x1c021c4c3f30bae 0xfa456b4c7f8e82) (w 0x32061af844895af 0x362641c07f007d 0x9c6384c858f62 0x321e3ed81f298e3))))) (q (q (q (q (w 0xe2c057802701d1 0x21dc3fe882108ba 0x174c1a4858910de 0xdc420b86df0ac2) (w 0x129c2954c8988e6 0x20fe269883e9917 0x32362ec827903e5 0xb22647c4971761)) (q (w 0x21aa164c6ed0402 0x18e4610486b8ae2 0x307e2f58c1e9843 0x2bda56fc73d15bd) (w 0x18ec4ff4af78e7e 0x28ce2b58a3293ff 0x312a51ac56b1469 0x174c5124c4b8ea6))) (q (q (w 0x30b636d8c2c944b 0x2c9a511c2911445 0xab44164b27855a 0x2e1e3758b86905b) (w 0xb225c8c6db1721 0x5a444442c98522 0x22262eb8bb682d3 0x305a4d4c6dd1351)) (q (w 0x1b745424bb78dba 0x305e39a8c4e950b 0x2c824a6c6e31299 0x1cd45ce4b218dee) (w 0x2e5e36d8b96973b 0x257a5c7c6df171d 0x1d14499495f8dc2 0x30be36e8c2e9267)))) (q (q (q (w 0x3222615c6df1855 0x178c4cb4c4f8dca 0x186e36f861a932f 0x2e324abc6e112ad) (w 0x10746134b8d8dba 0x31563a08c54984f 0x183241fc6dd107d 0x17c147457f8afe)) (q (w 0x196c1fe428b8516 0xdd41e1878b106a 0x14c4039876f1032 0x93c4ea81390a66) (w 0x230c43483811386 0x115c45f88410866 0x1ff420b86e30a0a 0x22e44ad8b1308e2))) (q (q (w 0x1b7439b86e70dfe 0x1d1445d4139898a 0x18360dc8996851f 0x315245dc73d12ad) (w 0x29c41f49578dbe 0x265e270870c907f 0x272c1af84951741 0x32265d085a098ab)) (q (w 0xb32648c6d70b41 0x19bc3044c938c06 0xefa109c2130c62 0x221a64ac6430c62) (w 0x6fc5f648878bc2 0x2f0e3eb8bc297db 0xa920bac7c702e9 0x11cc55847c7856a)))))) (q (q (q (q (q (w 0x302a64bc4d3082e 0x13340b5850508ee 0x2cd45fb88029933 0x1e443d380b897ef) (w 0x327631685a69937 0x169c2d183db168d 0x24544978c2e968f 0x327e1a48b8c985f)) (q (w 0x6e43f44ca18c4a 0x2a72651c6db0c4a 0x17b46484ca585d2 0x1832648c44b14da) (w 0x2ba2306c6df0692 0x28445e4ae98cb6 0x25de1dd8976917b 0x221c3128bb70fa9))) (q (q (w 0xc452c4ca78692 0x23cc3a888fa94b3 0x18642c64ca99202 0x18d432483be9957) (w 0x32be37389c2995b 0x23dc47d861911fd 0x24544388c2a9963 0x6ec1a98caa9967)) (q (w 0x311a65ac5df0db6 0x24c44d74ae995d2 0x13144b44cb7864e 0x24c40ca4cb98dba) (w 0x32f613b832a9977 0xa9a65fc26d149d 0xacc14b4cc18176 0x3316057845e9987)))) (q (q (q (w 0x10cc4e6c9cd0df5 0x331e36e83490c32 0x2552664c1b11471 0x109400549558b9e) (w 0x33360e081c91997 0x752570c98315c1 0x188437e4c239846 0x1dac3d080ac999f)) (q (w 0x187c26a8700815b 0x1e861b884568ed7 0x334613a86211739 0xdaa669c9cf0e01) (w 0x9f41974cd58046 0xdc41c4427d82e6 0x335e1a284328713 0x251406384a7137d))) (q (q (w 0x31e36b8377090e 0x2e240ac8151069 0xf1429b4cd98f4a 0xd7c22643c58a66) (w 0x23a44fd88f699b7 0x1b6266ec8f911de 0x31e447688e9018e 0x23a2063c8f911de)) (q (w 0x263c05c4cdf8902 0x2bd24c7c09301f2 0x338e30e8ce18bbe 0x338a672c5df0b09) (w 0x240a671c6c30d6e 0x15c41094ce7890e 0x33a61b083a68427 0x2a2c675c4a7077d))))) (q (q (q (q (w 0x307c2f58377128a 0x33be2b586d899db 0x171a673c42119cd 0x1d1c1974cf18cea) (w 0x33d613a8cf382e2 0x33de0e682e90541 0x12d40954cf9815e 0x28c63a38a3099f7)) (q (w 0x149467ec67900c5 0x1496543872d0e56 0x1aaa67fc3610899 0x25d2680c6750bd6) (w 0x19d460e4d0383b2 0x341e33883be9a0b 0x3426143840f1521 0x1c32685c56f0db1))) (q (q (w 0x26e2686c4eb0c8a 0x27b42224d0f8686 0x10a436c4445890a 0x344e18682a89a23) (w 0x345622383930895 0x345e47786e511f1 0x263a68cc74111f5 0x15c42e6498f8266)) (q (w 0x19ec1df4d1b8cf6 0x347e3a188fa9a3b 0x2a690cc3d077d 0x299c0f84d239582) (w 0x9e45ea4a67864e 0x34965cd86fc97ab 0x3b2687c60b1a1d 0xec0314d278302)))) (q (q (q (w 0x349e01d8d269a53 0xcba5d5ca871755 0x213c4f64d2b92ce 0x34be0ec85c89a5b) (w 0x1ab2698c4e5077d 0x34ce35580898112 0x156142818100a9 0x82a69ac3610891)) (q (w 0x3cc07a80f10ed2 0x1b0436382c30582 0x34e60c080e29a6f 0x2d3a69dc18100c5) (w 0x14843944d3d965a 0x18ec31683be9a7f 0x325664a88e09a83 0x18a51dc2051475))) (q (q (w 0x169a0bdc18702f6 0xa8a0e3c367038e 0x1ad26a1c00b03b2 0x12f45814d45850e) (w 0x352605f89b69a8f 0x24026a5c6350b4d 0x246814b0f961e 0x6c01183aa9a07)) (q (w 0x34be2b98d2e9a9b 0x295e42083e914ad 0x1314499871312c9 0x1d1436086b708fe) (w 0x2d445c5471382e2 0x2744eb8c6896a3 0x26624ebc429018a 0x3860708b8b8302))))))))) (q (q (q (q (q (q (q (q (w 0x353e0ed830b0551 0x2c946a8c8c715ed 0x2e2e06e8b8a9aa7 0x20a45af892516dd) (w 0x2dbe02e803e9053 0x7d26aac8750b19 0x1f6c0e680270bc6 0x23145d480e311d2)) (q (w 0x131437f80bb130a 0x1bcc00586dd0272 0x6c40e081c911fe 0xb4c14b82e511c6) (w 0x23826abc2b31716 0x23a43068d5985c2 0x356e47d88f711e6 0x2ca4047812d1241))) (q (q (w 0xfe421b89d5196a 0x21044a5887310d2 0x105c62888c317e2 0x261437d865f0a0a) (w 0x356c65885df12ae 0x355c36e84c511ee 0x1b9c479873f08de 0x23ec13c82e511fe)) (q (w 0x2bdc31088b687f3 0x23bc17088e311c2 0x12241f985e305a6 0xfe44c688ed11d2) (w 0x23cc39f88fb04f2 0x2dba1fcc2e511fe 0xb4c14b83170036 0xa9407181db116f)))) (q (q (q (w 0x2e2c24c80c11752 0xa924a5c42f0566 0x76c05d898b0292 0x7040e485c90016) (w 0x26bc47b856b0bce 0x238457b88cb125e 0x23bc1bc82e111c6 0x23b424482d3052e)) (q (w 0x240439f82b31296 0xb9447f88e511e6 0x261409c898c8293 0xb9447f83f90292) (w 0x52648088e511e6 0x38c1fcc01b007d 0x273a0a1c05d0286 0x1b9c36e86ff04da))) (q (q (w 0xb5416888ff11c2 0xba414b8143062e 0x3045d482a503b6 0xacc21784c70932) (w 0x23940b589010e7e 0x260c57b494b91e6 0xb5447088e304da 0x255e39f8c4305c6)) (q (w 0x21844c1ca8d0549 0x326449e86bd05d2 0x23fc37384cd12ca 0x1224477850512ae) (w 0x11bc474894b11da 0x5ac480873f0566 0x23cc472814911be 0x273e16a88fe9297))))) (q (q (q (q (w 0x238c15282e9195e 0x256c4ea8af7015e 0x2a3629988610ffa 0x26144c68505098e) (w 0x52446f816b1296 0x23cc47289010e7e 0x28d20a4c2b308de 0x308431c83690046)) (q (w 0x2dbe0af85329297 0x21c448a8aa51431 0xf6c4a54a198692 0x5640b3876e954b) (w 0x2fc613b8afa9717 0x83206ec0dd01c1 0xb1c2b182eb16ba 0x3863f987950586))) (q (q (w 0x30da628c143052d 0x8c2254c9982d6 0x18e42f685a29aaf 0x1b603681749ab7) (w 0xc9c194827702e9 0x97c62883169abb 0x30416a8ba9054a 0x357e15988ef130a)) (q (w 0x357a6b0c6df11ed 0xb9446f816b12ae 0x7740d182969abf 0x3045d482a504be) (w 0x358e159814911de 0x358c6b2c13911fd 0x12244764d5f9abe 0x5ac4ab4d6391de)))) (q (q (q (w 0x358c6b3c8df12af 0x357c6b14d6985ca 0x1af42648aa09ac7 0x29cc22b815f12f6) (w 0x2084411832b14b2 0x232c467880d125e 0xbbc57b826d11a2 0xb4c17088e311c2)) (q (w 0x24f2411c5050e7e 0x237c0b584cd18d6 0xdc433086651046 0x1b9c47485db179e) (w 0x141447c88ff131a 0x11bc6af8d691ac6 0x526479873f0292 0x2392411cae51751))) (q (q (w 0x34ea0a4c9010292 0x33dc2da48cf82ee 0x115c36586cf0e36 0x359252cc7fd1256) (w 0x310c47f4ae585ca 0x29664ad8a5898d7 0x23da0ccc1990b69 0x140425b4cf78ac2)) (q (w 0x14a40a280e4896f 0x111c22484a7072e 0x258c210837b08ce 0x14062f68c54872f) (w 0x26621cbc0c1072d 0x3a44b1c0e700fe 0x23ba69dc0c118ab 0x34ec46f895792ae)))))) (q (q (q (q (q (w 0x357e159814905ca 0x23b447f813911dd 0xacc0a48d5f1a76 0x182c28088e89abf) (w 0x2b34380837111f6 0x256c497845711ee 0x218c35e86db0ffa 0x141449e896510c2)) (q (w 0xe9a6b1c4cd0dce 0x2e426b2c35f0bda 0x23dc6b4c5610baa 0x23ec1f48d651ad7) (w 0x21cc4348acd0a6a 0x22e445f88c312b6 0x140447d4d6d8dce 0x1c0447b860b0c42))) (q (q (w 0x2e944748d6d135e 0x23840b584cd1ac6 0x23fc16982d111be 0xdf4477850505aa) (w 0xacc2d581491a76 0x359a280cd5f0e7e 0x2ec0054d6385ca 0x359e0e481c101ce)) (q (w 0x26bc19588f702aa 0x1b6c5354d6d84da 0xb840e288df11ee 0x358c47f8d6d11c2) (w 0x232c406892f052e 0xe5c4778af711a2 0xbbc39f85ab0292 0xacc6af850111c6)))) (q (q (q (w 0x2fc4197439791ca 0x14065af8b8b0652 0x10b21cbc39711e5 0x34ec4774bf18962) (w 0x2b961598ae51abf 0x2a326b7c2b31a75 0x237c0b584c708e2 0xacc39f88ed15ca)) (q (w 0x2a366b788ef0a0a 0xfa447d85e70d55 0x194c305862111ee 0x1c5c38089af0a6a) (w 0x202c4ad892f10d2 0x27d229ac803100a 0x11345d08977042e 0x76c0ec800b0046))) (q (q (w 0xba415282a30176 0x133413685350656 0xb4446f88e102d6 0xa5c282873f05a6) (w 0x23bc1598d6311fe 0x30d447b45359ade 0x23841708bef11be 0x232c406892f1ada)) (q (w 0x238c1778ae311a2 0x358c3ae88ff0a6a 0x35bc4778a8d052e 0x52439f88f90566) (w 0x52647988e5072e 0x29621cbc6f3166d 0x257229ac7fd198a 0x332c62b471788e2))))) (q (q (q (q (w 0x18220dfc1c3037e 0x1a40ba41c38ada 0x27d605d80e892ef 0x23a250dc6df1435) (w 0x11c44764a598ba6 0x2ec4cc80e6951b 0x5260a4890095c7 0x2b9662b80230891)) (q (w 0x162259bcd6111d9 0x7342e54c3586a6 0x358e03981749ac3 0x23e46b6c5db11d1) (w 0x35ce40688b09ae3 0x2a826bac02106d5 0x35e636e8d77926e 0x191e2f4856b0c8d))) (q (q (w 0x30d2038c0710a71 0x11f45184c358376 0x2fe437887189af7 0x35f61b185a88de3) (w 0x35da6bfc4e113d9 0x35de0b5873f099a 0x16326a9c73f1aa5 0x30622c3c5870d76)) (q (w 0x306623b85db06e2 0x22425b7c50916dd 0x22462ee861d07e6 0x10ca4a3c61d128d) (w 0x2f76439884117ba 0x108c5ef4d81917e 0x360e666844897bf 0x27426c2c35f13de)))) (q (q (q (w 0x15b42d14d878a12 0x362e2848bf89b13 0x130e26183f10a71 0x2a965998aa51841) (w 0xd5a6c6c02901b5 0x2e42828991078a 0x623f8b170002 0x1c6a1e2c4d31af1)) (q (w 0x20ea58bc7191b16 0x52446e47838f06 0xf3413681349af3 0xca45af882d002a) (w 0x201c0908435065e 0x1eb43d787bd122a 0x221a6c5c0a7055a 0x1bbc5a94d8f84da))) (q (q (w 0x20dc41a87790f16 0xf1c5ee46ef87fa 0x178450c4b538786 0x1ae635c8a4c9433) (w 0x11c1c28b170ddd 0x12dc5b78539079a 0x48421a86b901b6 0x1ef448a87af10d2)) (q (w 0x2014403880b12b6 0x1e12377cb251006 0x1c406d4a4d801e 0x201c40587af10d2) (w 0x11fc39f86ee80e3 0x1bbe26380a702e2 0x237c17188e11886 0x2c5e6bc82ad05ca))))))) (q (q (q (q (q (q (w 0x23ca5b7c8550a1d 0x31ec1964b17962e 0x31ee06781f097bb 0x23fc6c8c6e71265) (w 0x364e0a48b1711ba 0x1b743118b5314e1 0xd246c086fa94e3 0x25ec1fe861316a7)) (q (w 0x1b9c25b853914e2 0x1dcc41d86dd098a 0x237c16988e2896f 0x26c0c2ef14e3) (w 0x288440987a5096e 0x30044a88baf1712 0x1eb443188410a02 0x29a44d488bf100a))) (q (q (w 0x360405388ff0dba 0x5c423f82f105e6 0x2c5c6c988dd0e7e 0x26ec37d40018292) (w 0x26ee1568d78896f 0x2510c2ad11b9 0x31423340019376 0x2a46c649bb8852)) (q (w 0x286636f8a18962f 0x194c30584b70e31 0x12de37386b30d6a 0x638783190001) (w 0x35e618c870f1af1 0x362578caf10001 0x293c45e81eb1936 0x20343bd8841105a)))) (q (q (q (w 0x4e455088c5117e 0x5c426286dd0e7e 0xbcc17882ab08fe 0x66bc8af10002) (w 0x35e400082ab1b21 0x238c4e7800195e2 0x1bbc46f41eb85de 0x23fc17182e511c2)) (q (w 0x1c3c18c81491442 0x23cc6bc81eb0002 0x7ae0e087c08003 0x2382377c16d0f19) (w 0x2bc647187c185a2 0x2d741074d7985de 0x6e45b98b29044e 0x3636155829696bb))) (q (q (w 0x177c4748c8f11f5 0x11c5ae85cf0bc2 0x6c47b8ca30c4a 0x68c00581c90046) (w 0x2d7615282a30176 0x36462b085d515e9 0x21cc5ae4d938c4a 0x1bfc46288bf0fd6)) (q (w 0x238c16988df09a6 0xbbc17482ab0002 0x1b7418d82f305e2 0x28846bc8d8d0dce) (w 0x6e430e8ae88637 0xc6e18d8c6a95d3 0x2d76310865b1739 0x105c553847319ad))))) (q (q (q (q (w 0x335e25e86fe98d7 0x23846cac2e111bd 0x24fe36e893e9b2f 0x2aba6cccc3f1b2d) (w 0x290c4778d9b891a 0x15841a4858903be 0x21cc54e84fd11ee 0x22e445f892b12b6)) (q (w 0x16ac1bf837b0dba 0x24fc4d78d969b3b 0x1b9c0008d9d1b3f 0xdbc5054d9d91ee) (w 0x282e0608aaf1752 0x59c5578aa711dd 0x7a42da832b06de 0x160c2c2834f03be))) (q (q (w 0x32f20efc4fd0ac2 0x188c55341e982ce 0x365436e81df03d2 0x238424b8a0b11de) (w 0x13f43308d9311d2 0x21cc54e871918a6 0x22fc495895b101a 0x1b7400088b9118a)) (q (w 0x36746cf85610dce 0x23dc2ea88f70dce 0x134c0f48c6a83bf 0x19401f4a0b8dba) (w 0xa5c07181750392 0x237c13681830656 0x11740578a0b1b2e 0x105c23983710a1a)))) (q (q (q (w 0x13f43308d9b11de 0x210454e871918a6 0x22fc3fe895b101a 0x429688b9118a) (w 0x28840ef86e70556 0x16ac1bf837b0636 0x22dc0ee82a082eb 0x2ec071803f00be)) (q (w 0xa5c4a781c10392 0x24fc45bc8df0306 0x1c3c18c837f02ea 0x1b9c2d582ab0002) (w 0x5d618d8a2103be 0x55465ecd67052d 0x125c462880d0656 0x2fbc470826d0002))) (q (q (w 0x60c65e4bef91d2 0x125c5f7893f11be 0x5d4373800111d2 0xc6c51081df0556) (w 0xdc40f38a4282eb 0x77e237848d11de 0xb54557839711c5 0x20840ef8c4f11de)) (q (w 0x21bc43b892b12b6 0x15841a481b90b12 0x42178b3711ee 0x176c2d5837f06f6) (w 0x79e15582e311c2 0xc438f881f00ed 0x2e2c02483ef068a 0x1e9c3d287790f22)))))) (q (q (q (q (q (w 0x143405b86610f46 0x117438c8c530a16 0x105c3fe895b0a6a 0xa82024c37108e6) (w 0x17c02e81cd062e 0x38c013803f03ea 0x1f4c401832b02aa 0x1bcc02440778632)) (q (w 0x72404680bb00ee 0xa5c47181b1129e 0x176c1bf870f05aa 0x237c17188e104da) (w 0x34ea03bc8ef05ca 0x79c03b80b7891a 0xc6c155800111fe 0x7d20f3c1751442))) (q (q (w 0x54401382a1039a 0xd0c29583a9017e 0x5544de858909ba 0x20343ed88710656) (w 0x13f438d88d11196 0x102c3ab84970e1e 0x94c12a82a2872f 0xefc61986730d62)) (q (w 0x156c27584dd1156 0x238a29ac7570aa6 0x1e9e379871f85aa 0x1e9c69d837d072d) (w 0x2ba447d840b0a6a 0x23dc2b085d50372 0x9b424b85ab166e 0xe5e15582e311c2)))) (q (q (q (w 0x27d4073803b1331 0x125c14b894f0176 0x23a4155839711d2 0xd3c219439791fe) (w 0x19cc14449bd89a2 0xebc35a86ab0076 0x17b45038bdb1276 0x125c3ab86390816)) (q (w 0x5d40f383968ce7 0x288418d8001085e 0x18645ca8caa82eb 0x31aa0f3c6dd0692) (w 0x1c640f486570cbe 0x256c4068841153a 0x24fc45c88c5117e 0xe5e37386dd09a6))) (q (q (w 0x1b742698b79127d 0x18940dc8d549277 0x24ec6cb4ae9935e 0x35ba5cac41708e6) (w 0x2e544778c6b891a 0x23dc1a485e115d2 0x2e5637386dd0002 0x179c2d08801096d)) (q (w 0xe5c49d88fb0686 0x20c04088df09a6 0xc5c03180e305a6 0xa940a181db1156) (w 0xa5c4a780bb1752 0x23bc1bc841708e6 0xdfc000870f0632 0x31ac2b586e70dba))))) (q (q (q (q (w 0xe5e0008b9511f2 0xcac21c81170865 0x21e443b880d1272 0x50c0ed8316822f) (w 0x28c25f8b608287 0x162456784330156 0x2a9a25bc5e10692 0x1c6438d81e90492)) (q (w 0x1fcc4ad880d13a6 0x238c25b883d108e 0x1b44364862705aa 0x45c2c48b730b1a) (w 0xd24477841708e6 0x9b417288df0bc2 0x31ac17188e10372 0x10bc47b88ff166e))) (q (q (w 0xa9208bc3970002 0x253c05d8ba90286 0x23fc16a82970287 0xc641cb811711f2) (w 0xaac08bc37f0e1e 0x3b405f8d2883d3 0xe5e24b88ab01ce 0x2a74195850d12ed)) (q (w 0x22e4462895b101a 0x26bc1368ca30216 0x2ec5f688e105ce 0x76c15182a70616) (w 0x23dc47483970476 0x1b9c37c852d052e 0x23e400088ef0632 0x28840ba81e90556)))) (q (q (q (w 0xaac00080b70636 0xa4c161430b9442 0x2e2c086804b0ed2 0x1fec3f5832b045a) (w 0x23243c644b7901a 0x17ac47d861d0c36 0x33923fdc1b90b9e 0x323c2af88fb0c3a)) (q (w 0x142c28687fb0b8e 0x256c3f288710e36 0x5541958803100a 0x125c01c802301da) (w 0x20060dc826d0002 0x142c28687e50ff5 0x21e41958461100a 0x3b425b815510a2))) (q (q (w 0x23ec1b7839d0c3a 0x15cc5ad8b590b9a 0x2ec400800b032e 0xa8c1538263015e) (w 0x238c11d81db0de6 0xa5c16a839711be 0x238413681b905ca 0x23a447f849705c6)) (q (w 0x23bc20b8b3711ee 0xaac000842f11f2 0x41858c6b03d2 0xc2e18d8a2102ea) (w 0xa5c0ed8cc1129d 0x23e4474839d872e 0xaac000830b08c3 0xc6c510817503d2)))))))) (q (q (q (q (q (q (q (w 0x7a613a8bd282eb 0x88651282210b11 0x20840ef8c4f1abd 0x162443788771256) (w 0x15842178b370692 0x238447b81b90baa 0x243a0efc2ab05c6 0x8b4330804b009a)) (q (w 0x1fac39082910526 0x21bc43c895b0f2a 0x1374386860b15ea 0x18420b852b093e) (w 0x13f469d839711de 0x23a424b840b0a6a 0x77c2b085d50372 0x1c3c21788f7166e))) (q (q (w 0x238417288df0f4e 0xb5447182ab05c6 0x153c07141df91f2 0x94c130803f0d62) (w 0x2ea2185c1dd00be 0xfc4fa44b78176 0x12dc0ee830b00be 0xa5c0e481c10c72)) (q (w 0x34ec1be430b8176 0x253c18584970ce6 0x1c3c0ef8673852e 0x10b45f141df8556) (w 0x1fee27584dd077e 0x182c4ea8c5b0b19 0x1fec2ac870d09fa 0x2bc05f80630822)))) (q (q (q (w 0x72c002801b01c6 0xa5c0ed81d91156 0x23840dc842f166e 0x23dc2f0834905c6) (w 0x163624688ef08de 0x2624400c11b0865 0x21dc305893914a6 0x17342af85890e1a)) (q (w 0x2ec18b87fb0cee 0x1fee5d482a318c6 0xde447784170b1a 0xb9446f846f091a) (w 0x6e42178b3705aa 0xd241bf82e311c2 0x3b22c6c8f70bc2 0x22ac0e5893b8036))) (q (q (w 0x1fec455c1db03b2 0xde4477841708e6 0xd242f0858d1ade 0xb5417288df06fe) (w 0x6e42178b37052e 0x163617188e111ee 0x19dc15182550d65 0x17ac20583971156)) (q (w 0xb8c2c688e9092e 0xe740a1458d852e 0x77c0a1c2970b1a 0x237416a82ab0e1e) (w 0x1ccc000831911f6 0x1ce447f831d0646 0x1c320bac1750e7a 0x30cc1df81df89d6))))) (q (q (q (q (w 0x21c411082c08647 0x8861a485610fea 0x23f20f3c5dd03cd 0x2721cec7390e7a) (w 0x2b8207ec0c301fa 0xdb22c6c73d05de 0xab40ba47f5936a 0x1fee13c8ad882eb)) (q (w 0x25444bbc931127d 0x28962b08b9693ab 0x2992529c1630789 0x3572017c16d005e) (w 0x4c65af83290262 0x2b3e01680331671 0x2e3a56cc03303f1 0x7e434b8035070e))) (q (q (w 0x210443987ef0022 0x231445f88c10fb6 0x4630c86dd0df6 0x256c40681311539) (w 0x2e221c3c8b9118a 0x2b860b184d31b16 0x1f52579c7d715e5 0x12041a48acb143a)) (q (w 0x2d0459f4a1d8bbe 0x2cfe0ad8b4c9673 0x2b86240873915c1 0x2a725a6c1bb0ed1) (w 0x2094468838b08a6 0xde01b808a96bf 0x23144c88d0f0329 0x10ea5c5c6dd108e)))) (q (q (q (w 0x280c5834b95897e 0x1e0c1fd4a039712 0x1a5c02583c9006a 0x1fbc464822d03f6) (w 0x201c40487e50fae 0x177c30e88b1100a 0x6e413682ef0e7a 0x286e2398a1a8f07)) (q (w 0x15da377c15b0ddd 0xb444714c4f8c02 0x134c3c0801098b7 0xa8c6b18afb039a) (w 0xcbc17482f300e6 0x2314159880d064e 0x305c0ca8a470cbe 0x237413c86e70dba))) (q (q (w 0x14b447b8cb10bbe 0x461ce81750002 0x2ec039c94f052d 0x291e17482b3054a) (w 0x2014497893f1b31 0x1b9c36e8175064e 0x9e400888dd148e 0x27546c04011873a)) (q (w 0x30fc6ac4afb8dce 0x2bec1938805125e 0x9e436e817511be 0x36260bc6e713aa) (w 0xe7460b4b019602 0x4647f88fb0022 0xe7613a89f9187d 0x2c6658d8b1912f5)))))) (q (q (q (q (q (w 0x2c6e0b180a701a9 0x4260bc167065d 0xb8c4704c3f9886 0x323e16a801098d7) (w 0xde265ec6cf0875 0xf7c6ba4d0f8bd2 0x34363a68d0c9aab 0x26ba657c737195d)) (q (w 0xacc4fa4d5d8e72 0x290e3728a4293eb 0x9f2655c6db1955 0x1d1c5ea427d8e8e) (w 0x29a639b8a6897ab 0x354a61ac6df1869 0x1d145924d5385de 0x22ee2ec88ba9abf))) (q (q (w 0x32da2fec6f50bf9 0x1d1464c46f58e72 0x29360338a4c9933 0x572529c73914a5) (w 0x1b6c4fb415d816a 0x32de3a28cb893ef 0x3062038c16f00e1 0x5346284c198dca)) (q (w 0x8862e9822098a3 0x5722fec6110bf9 0x121c676415d88f2 0xf1639c83c49973) (w 0x6fa110c6df0441 0x1e0c47b41bf838a 0xacc08b8c6b08c2 0x2374000852d0022)))) (q (q (q (w 0x1bcc61f873d0ff6 0x5d43448c8f11c6 0x1a2458a801088c3 0x10643cd446188c2) (w 0x12fc26886f08f07 0x15ac688894e8de3 0xb445c288e08f37 0x23cc47483f30bc6)) (q (w 0x2c3c6b7848d130a 0x30fe36086b711fe 0x76c628cc51062d 0x285c06089851752) (w 0xc6458788f91ade 0xcac4b38d7a991f 0x323a676c4c702d6 0x1cf438782b3187e))) (q (q (w 0x237423086e30dc2 0x23cc67688e8987f 0x12344c2827505d2 0x35bc58a8c6b142e) (w 0x1cf438782b3161e 0x30fc46e84610dc6 0x118457d88fe88c3 0xe743e04afb8e7a)) (q (w 0x23fc15686b715f6 0x1a24008873d08c2 0xbbc1ce8d5895f7 0x275446f8afb11c6) (w 0x1adc230873d055a 0x1a2400888ff0d82 0x238c1cec2d50023 0x26c5f849d585de))))) (q (q (q (q (w 0x30ac20c857e8137 0x6ec48a88710872 0x2e2450e87ad036a 0x29c2ef84810692) (w 0x2ce43e78b3e8aff 0x238a50ec2ad167a 0x9e447c839d15b6 0x48256dc461055a)) (q (w 0x1bc45fc8435079a 0x1c6c38c81610a16 0x1ef448a87af161a 0x201440380b512b6) (w 0x28ac0538bdd1006 0xab413c873d02c6 0x1bc623084750de6 0x364019802d15a5))) (q (q (w 0x2ce257dc4751502 0x1f240668c090f9a 0x2cdc47b84d90bbe 0x171a066c915085e) (w 0x3342b585cd1a1e 0x1434329865715f6 0x1ebc3eb871b0e32 0x201440387fd12b6)) (q (w 0xcb411d81db1006 0x13bc0588155087a 0x11d420b86f111be 0x32c39e842f11de) (w 0xab413c80110df2 0x16ac000852d08c2 0x31aa058c8e30de6 0x17340e681f30372)))) (q (q (q (w 0x173c2f486d711ee 0x13f432988b308ca 0xddc245871b0e32 0x201c474895b0fae) (w 0x1cf45158a031006 0x118415682790022 0x2c447186f30002 0x2c544ea8adb073a)) (q (w 0x253c69e40b18022 0x23dc6718c6a819b 0x122c5c189e7019a 0x2014474887106ee) (w 0xab446f8a2b1406 0x23e44ea82d511c6 0x11840088b0f0dc2 0xb94058870f0e7a))) (q (q (w 0x2b9c58a40cd8022 0x23cc4ac8805122a 0x1adc36289d5019a 0x44230873d0162) (w 0x122c1bd401184f2 0x4cc0498c9a8163 0x237450b8b0e819b 0xc6c15582e90e1e)) (q (w 0x17b467b85ae8637 0x325c01a439d8b9e 0x2324025811503e2 0x6e40e68781065e) (w 0x140413686251946 0x1f6c52388f70546 0x24fc462880d0fd6 0x23bc62188ff0dce))))))) (q (q (q (q (q (q (w 0x23743e082b3142e 0x45617482ef11c6 0x454230c2d311bd 0x45618d82ef11c6) (w 0x454621873911fd 0x24fc6b988c4822b 0x1b9c0ba87c108c2 0x160a18dc9cf022a)) (q (w 0x15842ea834f0c46 0x282c5538bef11ee 0x1c6438d8c530cc2 0x256c406884110e6) (w 0x59c45c88c5117e 0xacc0ba83c5127e 0xf1647c86dd11ba 0x22dc6cb88711ad5))) (q (q (w 0x13f40988ab7100a 0xacc296870f0632 0x237446f818311f2 0x20344588d968263) (w 0x12d4098871b11a2 0x14b40ba83870dfe 0x1b7400888fb0002 0x238c37988ff078a)) (q (w 0x23ba098c31b022a 0xacc0008131016e 0x76c1cb413191ba 0x8c5d843878566) (w 0x2d640058039052e 0x318c05d831704c6 0x125c1c38ba90546 0x16ac08b88e90bd6)))) (q (q (q (w 0x23ec000870f0632 0x88208bc2b30022 0x176c47b80490526 0x1bcc46e82b300ee) (w 0x2014401826d11de 0x14d2024c1751162 0x124474840b092e 0x200c4ad871b09fa)) (q (w 0x23ec00081751162 0x1bcc46e82b30022 0x2c5463580b711f2 0xc6c47181170262) (w 0x237400081150566 0xd4431389888093 0x4343c6876512f6 0x80410280f301ea))) (q (q (w 0x1de4e982c303fe 0x185449c8b9512f5 0x30d44c488770c4e 0x1da405583530096) (w 0x94205bc1b90ede 0x4360ff81d10cca 0x253c05d8abf0615 0xa4c05b4117852e)) (q (w 0x6e403b86d30522 0x45c47b85610baa 0x1e9c0aa815902ce 0x1fcc2d582e511be) (w 0xb8c470826d021a 0x4447d82d511c6 0x162461a891080ef 0x2de2b085d50372))))) (q (q (q (q (w 0x6244a780bb1331 0x2dc47b8117052e 0x80410280f301ea 0x237c3d389d30586) (w 0x238416a88e305ca 0x246a08bc5ab05c6 0x9b4437887900ee 0x2da03bc2e311c2)) (q (w 0x7cc20c841b039e 0x45c3fb87d70daa 0x2dcc0dc85610f4e 0x16ac33988f70baa) (w 0x45e17188e10e1e 0xa4c295849f016d 0x14d469d80610522 0x102c24b8397022e))) (q (q (w 0x16245b9834911d2 0xb54471817500ee 0x6e42ea856104da 0x1c3c2d5867311ee) (w 0x23ec17188e10632 0x19cc59b80010022 0x4387842f0632 0x1ccc2d5801111f6)) (q (w 0xacc46e873911fe 0xb540a1407791ba 0x2374387831904da 0x4447d82e311c2) (w 0x23fc39988f90002 0x12415980770e72 0xa5a024c11511ba 0xb5462840778f36)))) (q (q (q (w 0x1dc47b843111fe 0x23cc47481db0e7e 0x123c1598ba9054a 0x23e40608d6f091a) (w 0x1b0437088dd161e 0x12638783190092 0xa5a03bca1503e5 0x17c57140b78392)) (q (w 0x124c0df8bed072e 0x17545124115852e 0x2ec4b189f4822f 0x45c47b8131929e) (w 0xa5c249811511c2 0x1b8446e814911da 0x1ce4024870f0632 0x2a9c65241438dce))) (q (q (w 0x1ac32f82a312b6 0x2c3c2b188b90792 0x33445c288ab11de 0x34ec5cb89af1946) (w 0x238436d85df052e 0x45447b82790926 0x1c3c47d88ed11f2 0x50c37387390092)) (q (w 0x4c414b416791ba 0x1240b388ed0926 0x12246b7416791ba 0x52447681bf961e) (w 0x124387831902ce 0x1a4333416791ba 0x89c12485fb0a1a 0x1fac38c8a9d0656)))))) (q (q (q (q (q (w 0x2314174895b101a 0x26bc65182a31172 0x1ce447b88ab0c4a 0x9b40d888f90dce) (w 0x23bc587813111c2 0x1c3c08a84931ade 0x6fc0a44069852e 0x59c34488ed00d2)) (q (w 0x1c3c18c814311ba 0x1cf44a340698092 0x4c6619870c822b 0x175408a88fb0eae) (w 0x2f7c4a0894f11ee 0x1b840a4849309ce 0x456136870f0632 0x12242498b0f0291))) (q (q (w 0xe541bc41438e1e 0xc5c13185cd0b8e 0x8c4558d4318c6 0x250422689bf129e) (w 0x35bc587814909ce 0x1bcc08a88f90286 0xa5c16a8c4311c6 0x23b447f82e318d6)) (q (w 0x1c3c18c806911ba 0x9b437a40498092 0x7ec1c2869680d3 0x21c43eb87ef0b0e) (w 0x6e440288071012 0x24d42c341158c3a 0x177c0dc861d1162 0x1d5c619890c8287)))) (q (q (q (w 0xacc46e416797be 0x18b44e540498092 0xfdc55341bf8ada 0x1a54566860f0c3e) (w 0x21fc44e88cd0d1e 0x88632d86e71256 0x16ba128cd2f0015 0x8c005430b8e2a)) (q (w 0x28d42d08d2f0637 0xdea1a8c56b0bce 0x9dc60b438599de 0xe5e3ab8b32870f) (w 0x2dda1e2c4db1a61 0xf2615686db0c4a 0x1076250841d08ad 0x1ce430c8cbb12a1))) (q (q (w 0x141464c44318db6 0x88451f44d98dce 0x1b9c39c82791176 0xe32110c3710baa) (w 0x1dd229ac53710ce 0x28e2307ca730972 0xc2c22b461f84da 0x199e2128c568617)) (q (w 0x10844f3884f0889 0x2c4c4c08bf2888b 0x16ba339c6e70a0a 0xfd460846958ace) (w 0x183c29a8bcf07d6 0x14d628283710bb6 0x2382307c63b0b41 0x2ba416bc8df05ae))))) (q (q (q (w 0x1c5466282a88dab 0x24ac52185af039a 0xba41b885610ffa 0x1e2c41a83fe8de3) (w 0x9dc0b68b3c87ff 0xe2c1c6834707fe 0x1bc43d587d31036 0x11ec01985e1055a)) (q (w 0xbc417982e906e2 0x884024870f161e 0x58c6ca46f191de 0x2d7a3bac8e10deb) (w 0x2fd440680b3069a 0x178415687390652 0x1dd43c0c47b0066 0x73c37381170092))) (q (w 0x24ac2d786611486 0x142c2b083710bc2 0x1c3c587895b153a 0x23dc29686f10e72) (w 0x16be47788e911fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008876143438897217),(1,222653386473476),(8,69826572361793),(14,1026937276964839561),(23,2596366328779622578118164180287505),(27,62870636594534725597626501),(36,8523358232),(42,8892235962171398496401),(45,222654191878160),(52,38388006913682204338356269),(54,29015916919841163728584713),(56,6510970424742088986349317094801425),(57,15369437330),(59,89467299521710683664547876),(66,12819243169),(68,77380144857966264442298513),(74,130869245464505973024653331),(75,117658147291287),(77,117661972979867),(86,3099206142165107490820),(88,1035951623917723847),(91,15369437317),(99,9371954851841848279112),(102,387334858533429264),(110,119307817427097),(112,309054435489329930121154529203459127963155193724616720),(126,115459392512147),(128,986391133604241540),(134,1022576859644805406342852763693),(138,6510970429578235045221745908121645),(139,4722929499900188860461),(150,106390194929469984315006999),(152,1153060609002799322),(154,386576056485756745253679241136164585996292),(156,572025878663061589),(159,130869688240410236721250326),(161,316946805938010047050640982061),(164,1144037463540572278),(171,85837127659277656353087508),(174,292183168932578194416992460808),(176,84628054252198538839752721),(179,1139543211977146581),(180,1062181872851422762905601449992),(186,572022029566877753),(189,106114550341785),(201,1008911880453062808),(202,14020102026598940573804),(204,886400735277397600362400358435),(208,124825206662251983023669283),(211,14094213283),(212,128654404575399),(222,3689546993468761587716),(223,8892389116999154442441),(225,1071986469458714794),(227,8707894651364685750405),(239,1153060608667295949),(240,115457138711701983651422231),(243,316950433490434823809950883876),(244,911162558709727164258098618413),(245,129757943210147),(247,107598678099292685909925924),(261,119686976898087566174306320),(265,1085496718316232877),(272,314474553079777633937241219137),(287,108203214755541699262816303),(288,8032705751522923705994622194294816),(296,1044962120431714436),(318,11806425167262682382353),(319,132503030833310),(325,131954281685164),(327,37782916796574630708518941),(356,94905288805022433112514586),(363,12549718044),(381,4648863265240255807504),(389,3992298917918817401094343473897363154892537919),(391,140200551866512),(392,3514653),(397,108312969625746),(401,9445872508951871627482),(422,32040260867454665727688722),(424,8892393620049025876114),(448,479174399717941774146602776945495844134981),(450,125908175880391),(451,11806492703664302694417),(452,812122821726079750340384202820),(459,1139543212245655772),(461,8597182655677521797270),(462,886437914506052084987870371910),(475,222658218901580),(482,128657961754837),(484,37783433323428039880974361),(485,102762974708232082422341652),(490,128452353245149422426816524),(494,1067478470241067140),(508,109962236919945),(511,33853465088905123471802384),(512,8707876629818814046348),(516,9445818464105129156753),(526,103367511427536988922372166),(536,38388006967745191277207577),(538,12544200349672429617172),(542,123706736386205),(546,69219305198681369257615558),(560,1531932),(594,124826092304153396034289690),(603,11141324947),(609,871548477452536439869004161056),(619,32040076413534074370097180),(620,314474553190431069634908659741),(640,119695462634586038063267869),(648,14462814860124271362078),(658,1153061708514386064),(666,11693429366128121702934401563974723416854662201352),(703,287236244995237486044974915609),(707,13134568226422339960868),(710,38387564200831634362466336),(727,8377259157005013433496076139946049),(766,126941380505638513257439277),(774,38689795646745686332481581),(775,8892375604550803497156),(781,973128469445687188618243383332),(783,316944084526696286635520425992),(803,1139537714687320237),(812,2292187135104995111894308496736260),(819,8412688192242478899332),(825,2596462903820382884405998558355481),(842,108203214782565496453390406),(860,12544339963460102823956),(874,3793127546920926407886152009285660),(887,1765446791144415257),(888,4340750129734168304467225851994175),(890,95112118149145),(896,1711438235534458972),(898,59489889687644719326815724927050891286),(905,314474553301111532426422059033),(907,871548476862227118161660485661),(910,14093889002892771967038),(911,2072634),(944,213857293451268),(945,213862125879372),(946,216056316706820),(947,27202085455049552476389380),(948,218255339962372),(949,14020102025498623320093),(950,220459195646028),(951,217706389553168),(952,224852409729028),(953,224853215133712),(954,35737080963097),(955,3481897),(956,216061149134924),(957,3547417),(960,11602063203519841583561424704826502431619686858777),(961,129661795582611912733138970),(962,22971287808256118655918084),(963,3219725),(965,213858098855952),(966,215507366297616),(967,129660245848911147956273160),(968,220455168622608),(969,126033542186047456325828627),(970,124826092412252981700476978),(971,129660319644891343849947155),(972,128452426897000134244384806),(973,127008962699429),(974,126035018195834416413818922),(975,128452869835063674763231274),(976,846786653983331405525146026057),(978,3252503),(979,16979583099),(980,3350807),(983,3449113),(984,2695449),(985,130306423800013),(986,3219739),(987,8670987623278172209315),(989,3350811),(990,3416349),(992,1531948),(993,3547421),(994,124826092376219787239112746),(995,106115624018070),(996,1032478869355459469938767912995),(997,89464347826477860946911237),(999,3252519),(1003,3449129),(1004,1004422576154566802),(1005,3547433),(1006,3186987),(1007,3219755),(1010,3416365),(1012,2596457951153752788620414445453324),(1013,3547437),(1014,3481929),(1015,3481969),(1017,3383611),(1018,9445872501803569422468),(1021,316951037953344632222707597368),(1022,3383639),(1023,3350847),(1024,6896306493930186499712769287430157),(1030,3547457),(1031,3187015),(1033,3252549),(1034,3006801),(1036,3252551),(1039,3449161),(1040,3514697),(1041,1035932928528556182),(1043,32039854976009906765799428),(1044,1427420574759799268727277083172182889624698916),(1045,217710416576588),(1046,1441222253865017361),(1047,37726371519693595086924356438105571789191977779204),(1048,224307486343244),(1049,72845197015620544632070284),(1055,2535519103596072255525511036608534),(1056,3449173),(1058,316950432973813390959104466969),(1060,139102919499972),(1062,1148550411634647238),(1063,15772459218),(1065,1148547663124029610),(1066,192967377928208),(1067,12544182333624384331796),(1070,77077913344507014825640081),(1071,85838345315541998721253396),(1075,2892105),(1076,3514721),(1077,1148547113166889158),(1080,3416421),(1081,3449189),(1082,3121509),(1085,111527760786504077349240902),(1091,89464237222579010602901512),(1092,279805582444985181619504750612),(1093,1080961229026328735),(1094,70126147164364328548991108),(1096,911162558709686628011282538541),(1099,107598567378293647781568557),(1100,107598567364772951415431204),(1105,111225898279994892218925101),(1106,102762089264516543759417349),(1110,146090526637718666236546646020),(1111,12101573072442572193817),(1112,11806492703664705568813),(1113,71939646596774211337511113),(1114,32038231518424479794610180),(1118,102762974726248130400165907),(1123,3137857),(1124,11068532857726914764817),(1127,95668317429913),(1146,1080989263283986477),(1153,8449599696438547857609),(1154,871548476862213607912668135453),(1155,871548477452536439868466921501),(1156,14020102025498824900667),(1157,1135036313546424476),(1158,1153060608667295957),(1159,3911115109376611991556),(1161,139103926231261),(1162,3416405),(1163,97020577083078641820778516),(1164,139103926198485),(1166,3481957),(1167,386576056485746841128533113405176614617092),(1168,1697253593662491852804),(1169,47189459978138878384724701075998933008),(1170,2629929),(1171,1053968771944571045),(1172,125355869642899),(1173,3383655),(1174,77380144799411771899379857),(1175,3416445),(1176,3121473),(1177,309521885637894506920878211097),(1179,14056995480657270865952),(1180,3514709),(1181,7969822192894410432645),(1182,871548477895258300936769241117),(1183,14020102025499227365405),(1184,120960776315027),(1185,2048741269480695399242868004691990),(1186,999917878962200774),(1188,15168397525),(1189,76473450461726245536760008),(1190,2596462902913688506184227795648582),(1191,15369281682),(1192,11806492730053185740825),(1193,871548477969045276132096270368),(1194,911194293565970936627158900784),(1195,9335016341442788859933),(1197,3383679),(1198,871548476862227118711416299549),(1199,316951037953344634974037065776),(1200,3121521),(1202,2596457951153752739106110466359328),(1203,2892097),(1204,2596457949340068839245043879772192),(1205,139103322169557),(1206,115459056885783),(1207,1013428677710069917),(1208,8560320693827207323812),(1209,118761551708229),(1210,963871486468358290),(1211,11843386224801500274717),(1212,32040076422541273759055902),(1213,3911115109377417396240),(1214,61147084234342491280401618561539637278),(1215,140200686117008),(1217,1022595903215089097516572663890),(1218,119310501748822),(1219,309516445619203623138613297164),(1221,117108324352147),(1222,119310501748820),(1223,405371247342608407),(1224,102762974703728481855021076),(1225,120960977666261),(1226,3023205),(1227,1153060608667246805),(1228,101165875511440),(1229,8892402627248280846534),(1230,7969961814928219381896),(1231,2924885),(1232,8560320698775009566884),(1233,871548476862218111511825719321),(1234,2793757),(1235,9408879931164940812438),(1236,126035128817739416312422420),(1237,14020102025498824769595),(1238,118761551593619),(1239,14020102026598940450861),(1240,8523368657784919367830),(1241,1148557009375518910),(1242,140754468577477),(1243,140200081875094),(1244,1062977070912282820),(1245,122060287959187),(1246,841834289289466077568756719645),(1247,124809335472341),(1248,140200283406486),(1249,115457138711704185225273406),(1250,120960776331477),(1251,1153061707440644286),(1252,1148557008301646014),(1253,8707908163813708046537),(1254,103065649051647038205034588),(1256,14093889002891697963059),(1257,11585127269531094761514),(1259,1144037465084444819),(1260,111225344855152483302383633),(1261,3172993119559591542788),(1262,32040223973968167777640452),(1263,77380661380308376332140718),(1264,132504104607902),(1265,1085496718383685828),(1266,95667780509840),(1267,1013430327178879174),(1268,1085496718383702214),(1269,9408979020804519690448),(1270,1053968221517553861),(1271,1040457422299799716),(1272,2535603292888878138209550868021273),(1273,8449599696438547857613),(1275,940942028977764203123557834788),(1276,14056995480657270865968),(1277,1040457422434017446),(1278,118209849376921),(1279,1085493419445952713),(1280,7708197100478817945883887130083364),(1281,2596462891729759485067119229640729),(1282,8560320698774203957381),(1283,9445872506202757030113),(1284,119859250946199),(1286,15168397527),(1287,84628386370167902952431636),(1288,84627943648310134124519444),(1289,6896603642159452483531577123053588),(1291,118210252177561),(1292,1032472521720035148502118506532),(1293,12544240881519320178708),(1294,402940849268158959849031227983864118059016),(1295,89464347826472362784792581),(1296,10201079865),(1297,124825391170226766032961571),(1299,2924841),(1300,279801047940044852499776217108),(1301,96718788228421268019585049),(1302,118209849376915),(1303,12544781314024360411156),(1304,871543943390394556651951104032),(1305,1062976521022054601),(1306,1085497268072390820),(1307,1031448573240443021),(1308,316944084526696288284787867656),(1309,27203635112165480195047428),(1310,185270796533776),(1312,14020102025499227594853),(1314,2596457949340253378764817906139184),(1316,316950432235930115561029345305),(1317,309521886043754414385807376404),(1318,2804112281281264459785),(1319,96718677692073663105728537),(1320,3800475185030400983044),(1321,314474552046588807581108772889),(1322,37782916828106975730884644),(1323,103068637437684032528384032),(1324,109958210052197),(1325,1013430876733251780),(1326,1013427027637207197),(1327,1139532766214004890),(1328,990910129817403593),(1329,70729171052472615723876506),(1330,2596366326361438861457985946959880),(1331,6491103979011232375582089715941384),(1332,14020097521899197440029),(1333,114852675792886372848066589),(1334,8265132254051312369816),(1335,115457101809206639528230974),(1336,475164),(1338,131403183644834),(1339,633902075796053850299727372496),(1340,1153061708514517214),(1341,9445732885816805687392),(1342,1071984270167023814),(1343,911162558709718157058575507504),(1344,103367511405016791560798230),(1345,103370499912665271219429398),(1346,126035239624308497970798660),(1347,17114325136),(1348,12953575568),(1349,8560284664479895593158),(1350,116554742833239),(1351,115461234177122225445879926),(1352,77380144830936419401334960),(1353,828750302635253896),(1354,102762974726247580644352020),(1355,8523395679932775022793),(1356,9298154428528259072029),(1357,77380661380308376802107568),(1358,115457138711705835902058558),(1359,26295833830209098598187012),(1360,14020102026598940573788),(1361,1153061708111863998),(1362,77380587593332083373277384),(1363,38387305910397901178519568),(1364,15237780787494740516914),(1365,1085495068914647213),(1366,1148550411903049915),(1367,999917878962077849),(1368,316950433490340241070950596628),(1369,1148548761964437694),(1370,118210252177567),(1372,120406859235475),(1373,77380144799411771899830473),(1374,77380661380305079072645321),(1376,118210252177555),(1377,1031417784297619619),(1378,8781695141208057897161),(1379,7708157487304587255841588087791636),(1380,140203706269883),(1381,10920981438530484207641),(1383,29017208385589903601377289),(1384,21269940112270350409158223820442959880),(1385,3763460089245669244944),(1386,115457138711704186299146302),(1387,129665005469205874371919904),(1388,89464347903043452860153881),(1390,76775645036654204836135110),(1391,14093884491596093202491),(1392,38388006841629008548044825),(1394,8412688192243150422181),(1395,102762974748764479068282905),(1397,19608019702233996458672799008914849812),(1398,115759333137980367848275993),(1399,1080995318115123374),(1400,475180),(1401,15532987229573241765896),(1402,107598678076773038304280621),(1403,14093884482798926438459),(1404,33853834064321745101848592),(1406,562185022451064310233414171851791975243858),(1407,6085386449600359341903236829511696),(1408,693303849223123828823946371080),(1409,408356786708674301568382375699105685045252),(1410,94905178111042243969392659),(1411,792320315454636805206386647065),(1412,141304359002208),(1413,141304223744096),(1414,115457138711701987275530287),(1415,17047404663),(1416,262470491963612783758809481232),(1417,115457138711704186097770583),(1418,2072604),(1419,84628054382817771910275077),(1420,254443782598804387826684152745179218808002090901864464),(1421,693273021504083733080027897878),(1422,11806492703664504242223),(1423,96718788228419618752159769),(1424,8377477000597060416286307802914836),(1425,96718788507646094385545261),(1426,96718788372538105765756957),(1427,10330573033780363296785),(1428,13134604257418583777315),(1429,77380144799411771899715744),(1430,139104127590618),(1431,77380144799411771899748512),(1432,89464347826476211075424264),(1433,1153060609002873052),(1434,96718751479049958346653721),(1435,15302557813),(1436,732949363142068963267748151304),(1437,983019296370716496260558503940),(1438,49187115389179560011793236223382986760),(1439,1783461189653897241),(1440,10920940896786848178184),(1441,89464348029144242426421253),(1442,1022575349041176426090307477539),(1443,596758434008537276407709204612),(1444,1062975419295498403),(1445,7261909810680061145035885890830374),(1446,1787984579886596114),(1447,1062976521022021796),(1448,52174673558427725714604732584797896727),(1449,174245343525695838983103707213150439415844),(1450,102762974726249779869425732),(1451,97926681079911211570634756),(1452,130857454854307),(1453,1085498367583789219),(1454,314474553190503136026113212461),(1455,39461971628511298728233278877864076500284022644744),(1456,3726688208735562776580),(1457,12752191527),(1458,1153061708514549982),(1459,304564685535939171768556896278),(1460,33854018603831622046941233),(1461,693273020434028447872634224648),(1462,14020102025496744124445),(1463,29017724957496353558347792),(1464,77380144848958513820860591),(1465,13134604256868827963437),(1466,132506655170733),(1468,115154464377298079441371204),(1469,14056833363716612849684),(1470,262470490856745080694176350221),(1471,15168397459),(1472,3121481),(1473,1040450275608436883),(1474,316950433490448341207177887789),(1475,4722929482856751865924),(1476,10330559527382212124697),(1477,588046482337063061096866367805206143639572),(1478,2535603290470878943056946906439748),(1479,881516070650809633275095195721),(1480,13134644787616005505069),(1481,316950432235930107864447950873),(1483,38690238463182896901144621),(1484,3992279883542566323808570193092847555458965512),(1485,115154907193743536816980016),(1486,314474553190503139324984098864),(1487,1153061708111528111),(1488,124809067012292),(1489,8560320693277451428004),(1490,108858161438793),(1491,3911101602428839280644),(1493,1148544910921769104),(1494,127006546272400),(1495,84628054252200188375670789),(1496,72846340934460285912645768),(1497,102763085514803911516725273),(1498,500951473975629049350865408352281589841936),(1499,126035128867282862048190532),(1500,140754602549415),(1501,11843386224801500528748),(1502,3023169),(1503,96718788372538105765756959),(1504,9887797121270665052173),(1505,10957658747847871692832),(1506,316950432973853925004884025369),(1507,8707908163813372436644),(1508,15168364757),(1509,19275996696640531701791573239889805380),(1510,2393611563733162676467502080901140),(1512,21270000932261458185364615987217014804),(1513,911162558709727164258098479149),(1514,13577312605487772540993),(1515,886400735498763035597200875593),(1516,584377824689863854081204355237),(1517,633902075796053851399440351440),(1520,7969880750134456926341),(1521,15772475602),(1522,103367511432038939215175750),(1523,1026942225304035460),(1524,871548477452536443167740338208),(1525,127006345027734),(1526,11611185298),(1529,871548477895258300936769216537),(1530,2596366326361660258415667480543240),(1531,2576175540340474259265989263163417),(1532,38387564236874176417480720),(1533,846786653651262990050518097945),(1534,14020097521899197571180),(1535,32040113316027771239383056),(1536,11806492721257092939793),(1537,980563363789814067392764788833),(1538,14020102025498824761373),(1539,3121449),(1540,1769961385082691605),(1541,21270224100671354205007912149505785888),(1542,871548477895258300936567914521),(1543,1044961022799544357),(1545,14020102025498824892461),(1546,14020088509751603462227),(1548,886468435086375507653118468134),(1549,1153061708514517151),(1550,1148550412104376535),(1551,1085496718316462281),(1552,1139543212379906244),(1553,3763342978062366261264),(1554,25390246441303525124358148),(1555,58492968715569064226871214046093844549),(1556,871548477969045275582340005917),(1558,1711438235534450789),(1559,1032480683002407275170045272084),(1560,84628386370167903153758228),(1561,139104396091610),(1562,13134550210374361849861),(1563,2596457951153752739106110197465117),(1564,841837009925958029092501790740),(1565,127005942374550),(1566,1153061707440677054),(1568,10330613570577740537876),(1569,16979583039),(1570,869295894830407824),(1571,107598678099293235598630948),(1572,103371385505016089722675282),(1573,140203907358895),(1574,316950433490322225022971912217),(1575,1067479570826682530),(1577,115457138711704185627746351),(1578,118759605084310),(1580,128657693253789),(1581,1417274),(1582,1017933376916193426),(1583,309521886043736399437541646361),(1584,140754603065531),(1585,12349391007),(1586,119697676243873787523407969),(1587,871548476862218111511356252177),(1588,122060220711059),(1589,2072620),(1590,8376949639954340848587941804990509),(1591,1878071421747167324),(1592,15975497418159247638564),(1593,968380035106193552),(1594,141300197687446),(1595,841834289289466077568756686868),(1596,14160674900),(1597,732877429989478315204108558359),(1598,13171538285660035973212),(1599,14020088508102336061532),(1600,1031443076219551945),(1601,109961968427140),(1602,99437395542479395497361416),(1603,15975348772983265345572),(1604,8707908163813036957892),(1605,1144036915731415198),(1606,89464680079549716792393764),(1608,596758434008528268658766020760),(1609,1067482317055287450),(1610,132507057733676),(1612,309521886338924840862033125405),(1613,3173047162755119988752),(1614,8892389115349685534884),(1615,2535603290470878943056946906439753),(1616,2535603289261842402443279603408941),(1617,38690238463181244076498956),(1619,20771236185316846065651582505511657480),(1620,141295700803680),(1621,107599010140684363212816420),(1622,130307497607341),(1623,14093884498192760496190),(1624,138554573095021),(1625,1032474637598514423531754258452),(1626,13134644792563807723525),(1627,309517654397525855718364020768),(1628,8892371096552391483593),(1630,102762974757775526815367188),(1631,96718677692073663105703961),(1632,101166211080339),(1633,1343641),(1635,21270183535850635891957489159732084809),(1636,408558902427618690947214475272),(1637,117112149655684),(1638,125908377297061),(1639,114852675792889672658460717),(1641,316950432973831394361155649568),(1642,1026932878649893029),(1643,114852675792889672658280533),(1644,1787976333079535634),(1645,1031445275444158665),(1646,747653619948109896),(1647,109957136162841),(1648,107598678099293235464388653),(1649,1603346895869878317),(1650,107598678099293235464388644),(1651,1031445275377049801),(1652,70125667490469417988964485),(1653,128657827537100),(1654,2596428233035879711153174564175901),(1655,15504023762),(1656,9408924972660920434854),(1657,96718234970215894076489753),(1658,96718234970215894076465177),(1660,101159297933335),(1661,720662262377971805),(1662,1148550412170936464),(1663,990910679573143685),(1664,77380661380311127124738249),(1665,1040449174016123032),(1666,1148550411634614487),(1667,1148550412171428044),(1668,633898146455031147735266369681),(1669,15369650339),(1670,1148557008570163405),(1672,15168364691),(1673,140200283259030),(1674,990909030104375495),(1675,15436791927),(1676,131950053400673),(1677,1148547113099509926),(1678,1148549312122929356),(1679,131950053400641),(1680,9445881512302231519422),(1681,968378385838653572),(1682,2596457951153752811172501671182384),(1683,7969898764533234868369),(1684,905319193217540233),(1685,13023977812529133256736),(1686,1031444175731179717),(1687,127558852591779),(1689,9445818464107210014865),(1690,972894631594893445),(1691,6368971268247852668299028858011652),(1692,6789108968389319205000),(1693,118761685713049),(1695,1153061708313092311),(1696,132507057823962),(1697,1040435979876450436),(1698,77380144848956864553558161),(1699,27404549643546774389754853488812977574676275527684),(1700,140200081875097),(1701,8671001163216125796516),(1702,8560226109437932511365),(1703,127006143799446),(1704,11843381705806361141307),(1705,38386973832963681618952221),(1706,125357748953229),(1707,990909030104080517),(1708,1286188),(1709,9335137994716479037604),(1710,14020097521898190544941),(1711,96718677692073663508447261),(1712,1071984270166769703),(1714,72846230213461798211363014),(1716,1603350193733673005),(1718,13422633063),(1719,14497276057),(1720,15436677225),(1723,314474553190431056988847144989),(1724,69823350956076),(1726,8707908163812029923461),(1727,9335106469518751998149),(1729,1031443076219437221),(1730,1040457422501224649),(1731,115457138711690438980821023),(1732,1062978720246833316),(1734,1343545),(1735,89464237222583958942097416),(1736,13134604257418516668461),(1738,1417244),(1739,360476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465525,get4 s2465525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4135827707fd 0x1dd415680d9065a 0x206c1c5838d068e 0x1bc42d787ab1006) (w 0x1ce4110811706e2 0x178429688ff0dce 0x124477847b0066 0x1bf2110c8e911ee)) (q (w 0xd1c311838b1702 0x10c423045af8db6 0x9b43e044318092 0x1ce43e6c32f0de3) (w 0x1f0243fc049055a 0x21fc402892f135e 0x301c443487f8e72 0xab418f87751aba))) (q (q (w 0x21fc18fc0490066 0x1604414487f91ee 0x2d7c2d78c2d032a 0x20144068453125e) (w 0x1b6c1948bf50862 0x11ec01985e1055a 0x142c37387190092 0x1ce43878b0f153a)) (q (w 0x1dd419488c711de 0x12415680690e72 0x23fc47b822110fe 0xf14223422191d2) (w 0x1ce408b87c088a7 0x1b522c0c8ff0dce 0x1ce4024834915c2 0x187a2d7c5e10db6)))) (q (q (q (w 0x84c229461f8372 0xc7c47d861f11c2 0x23b463c84850862 0x1ce42c088f90b5e) (w 0x23dc2f082ad11fe 0x113c47480490066 0x1a43e042218442 0x23fc1108049055a)) (q (w 0x280c6ca422191ee 0x1a447088e90e72 0x23dc47f8049055a 0xc7e11088e305de) (w 0x128422887c90f01 0x24bc54e8c2d1542 0x2fd4401880512b6 0x1b6c37387390652))) (q (q (w 0x11ec01982ad05de 0x12438788ef161e 0x114624284468863 0x2a8425a84310842) (w 0x1bd41948805125e 0x1b6c39c831f11da 0xab403488e111d2 0xbbc47b88ff0092)) (q (w 0x1f02110c22111c6 0x23cc02486e70792 0xc7e47f88f70442 0x114e5a88d870171) (w 0x1e9431184b9011e 0x31940ca8aa11882 0x1fcc4ad892f0f5e 0x113c4018805100e))))) (q (q (q (q (w 0x10c46bb8b3517ea 0x1ce418f88e305de 0x23fc47b86db0dce 0x884479848302e2) (w 0x23a40248033055a 0x12f420c8ab08443 0x23fc5708460863f 0x10c6474804911da)) (q (w 0x6cc0f8819d0449 0x18a408d88310ee2 0x6545508c13180a 0x35c41b8830a844b) (w 0x33ba185c8e911f2 0x19bc60789ed0846 0x7342e288fb03e2 0x287415485cf0bc6))) (q (q (w 0x1af418585ab0ad6 0x36c5d782250d76 0x1f9449787af0fae 0x201440387fd1256) (w 0xcbc05780b31006 0x23fc39c816314ca 0xbc41748033055a 0xde43878b0f0442)) (q (w 0x23a402488ef08f6 0xe14222430b84da 0xf121c2c4850842 0xe162108385109e) (w 0x238416988df0616 0x266a185c22105a2 0x23e432988fb0ad6 0x141429a8b1317d2)))) (q (q (q (w 0x1c3c4778b0f06f2 0x35c2222c6e711d2 0x11142108b3d19de 0x256c3d787d710d2) (w 0x293c40188071016 0xc2c47981710906 0x1ce416888e104da 0x12401982ad11fe)) (q (w 0xbc417982e911d2 0x6144cc430b8442 0xc2e1858430888b 0x7c42e78d611ae1) (w 0x20c229ac1b31682 0x8a22c0c6290c2e 0x135408d88310bf6 0x2cc3b885810e02))) (q (q (w 0x58c5d78a6501b6 0x11842d7c26d055a 0x1c6428586530a6a 0x24bc3d787d7153a) (w 0x2014403895b0fca 0x1ce413688b11006 0xcc15688ff0dce 0x11ec1bc870f161e)) (q (w 0x2bc4474804911de 0x160438046d58572 0x1ea447984cd1852 0x4ec23380b9090a) (w 0x89435b8a9d09fa 0x2fd406d80af011e 0x113c4748033175e 0x200c4ad826d0842)))))) (q (q (q (q (q (w 0x1ebc402892f0fca 0x202c43488070fae 0xab447f87391162 0x120c230804902c6) (w 0x88436a838511e6 0x10c43e0804911d2 0x2843b842258616 0xc2e2408a11162e)) (q (w 0x314c3548a7d11f1 0x55437785570aaa 0x12d429a87790616 0x142c32983cf0b02) (w 0x6545508c1309fa 0x1ebc3eb8a9d0e32 0x2014403895b125e 0x1ce41368b231006))) (q (q (w 0x1b7447480330442 0x24cc479801111f6 0x89447182ef055a 0x356402488ff0dce) (w 0x23bc58783790936 0x280c46f80cb0e1e 0x23a447f873911da 0x8944718049055a)) (q (w 0xc2c4c782c8870b 0x120401982ad17ea 0x7fc4e882c08617 0xc2c0ad86ef0a1e) (w 0x12f4418877910b2 0x6545508c13079e 0x1fcc4ad892f0f5e 0x2c8c4018805100e)))) (q (q (q (w 0x24cc39c8a030dba 0x356437382ef055a 0x280c46f8385089e 0xab439c88e911da) (w 0x23fc11288e30092 0x304c1e784d6870b 0x8b2218c1951542 0x1eec00b80130b02)) (q (w 0x36c05980f90ece 0x24406b401797ea 0x1bbc3da80f90166 0xb0c4e981ff002e) (w 0x14d42d784310d7e 0x1c64286850b0ca6 0x1ebc3eb8af7153a 0x1fcc4ad87e5125e))) (q (q (w 0x2c8c4018805100e 0xab4373873904da 0x67c3b8401785de 0x44441882c50586) (w 0x65455083cf0bee 0x173c55540918dce 0x2b2c0fb836711f6 0x65c0cd819d0016)) (q (w 0x9242fd898b116a 0x1afc16189d301de 0x2ebc06d850b0122 0x1ebc3eb8a9d0e32) (w 0x2cc3f9895b125e 0x200c4028807015e 0x1ce40b18a2b17ea 0xbbc01982ad0dce))))) (q (q (q (q (w 0x3654470804908f6 0xde423d801711c2 0x88438788ef161e 0x238c47480490066) (w 0xe1421788ff044a 0xc6408582e6802f 0x114a048c225043e 0x12e45fa808f0f4a)) (q (w 0x23cc0b88c411806 0x12d4223846f090a 0x304c0ca8aa1079e 0x113c17780330dce) (w 0x200c4ad87f30842 0x201c3d78805125e 0x12415687391646 0xbc0b88b6e833f))) (q (q (w 0x25bc479402f97ea 0x7fc017846f0906 0x274c251898f026e 0x1adc35f8a9d0586) (w 0x256c04888df033e 0x9b459188030fe6 0xcc15686e70e72 0x238c17788e90092)) (q (w 0x108422788ff044a 0x1142017c385002e 0x35dc55088f3096a 0x24621088ff0e72) (w 0x1e8c38083c70ef1 0x44408782770f1e 0x2fd406d8c9b0172 0x1e3a088c163055a)))) (q (q (q (w 0x1e4408783ef04ee 0x216442d80d10ef2 0x120c233850f015e 0x9242fd811108de) (w 0x13f407980f101ea 0x2a7438c82c313a6 0x1ebc04886b70d7e 0x202c3f9895b125e)) (q (w 0x28ac4018805100e 0xab4373873902c6 0xbbc47480490066 0x3654210844f11fe) (w 0xe1400b802f11c2 0x221a00bc22511c6 0x2bda017c26d1786 0xb5400b409195da))) (q (q (w 0x237c0b1802e8223 0xab417182e511c2 0x44447182ef0066 0x5c474804911ee) (w 0x8861568048833f 0x2b5458685e31671 0xe5c47d42258de6 0x139c00187d1044a)) (q (w 0x14d45fa88ed0166 0xcc1368b89175e 0x23a4477847b06f2 0x1f5c3d78017033e) (w 0x256c38c8653100e 0x58c11083291006 0x1bcc3878b0f0092 0x238408888e305de))))))) (q (q (q (q (q (q (w 0x5c17288df05c6 0x2e2448688ec844b 0x9b419288070f5e 0x1cf447d83858c72) (w 0x237c0b182250e66 0x12417182e511c2 0xbbc00b819f11d2 0x896110811111c6)) (q (w 0x8944798d531629 0x44447188ef002e 0xbbc04841118442 0x23a450188ec8123) (w 0x444110896b0092 0xb9446f82d511c6 0xcc0174225802e 0x67c1108384805f))) (q (q (w 0x894399873d11f6 0xb9447088df02c6 0x23a40248c4305c6 0xa443b2419f802e) (w 0x2e40ff87a30582 0x274416142259936 0xe1637980f10a12 0x5a4532809f0449)) (q (w 0xcc1368c31175e 0x202c379848302e2 0x256c1c288070f5e 0x1cfc59288030fe6) (w 0x238c47088df055a 0xb5462182e305ca 0x23cc00b8111089e 0x5e02488e9033e)))) (q (q (q (w 0x2cea088c26d11c1 0xd542c481b5041a 0x6d63738a40833f 0x20c01e801b1745) (w 0x8361af83ad074e 0x299a1d6c359077d 0x2b4c54080af019e 0x20343ed882d065e)) (q (w 0x6e445c88c50ffa 0xb5c1368117135e 0xbcc17888e3189a 0x1ce400b837f05de) (w 0x105c02484750dce 0x1c3c587817511de 0x237c0348d58819f 0x5d402482f394a6))) (q (q (w 0x23fc067870f161e 0x2c1ae801c819f 0x17ac69783a7075e 0x16d21e7c3771706) (w 0x3341b980d103c6 0xcbc280811d1032 0x20343bd87c3105a 0x134c45c88c51256)) (q (w 0xb5c0b1893f014e 0x12415685d5022e 0x1b9c39c801706fe 0xf3c47c85610dc2) (w 0x23dc17782f111c6 0x23b400888fb0816 0x78e00b848b089e 0x124370817505e5))))) (q (q (q (q (w 0x102c47b83cf11f2 0x122c476801111f6 0x23fc06781e3002e 0x1c4a067c8ed11ee) (w 0x5d64798001055a 0x23b447f8049019e 0x231440687cc819f 0xb4c46f8163127e)) (q (w 0x105c42241e3855a 0xbbc0f188e285af 0xbc637387390092 0x124373873903c5) (w 0x2c6408688f883c7 0x23ec2f68b8b164e 0x203413680170022 0x304c40387af122a))) (q (q (w 0x20144978aa1099e 0x12447784750dba 0x256c3878b0f153a 0x43639c88b11006) (w 0x2a407c82c90ee1 0x2a74286810d0142 0x294c38788ef161e 0x200c4ad87f30092)) (q (w 0x12f40ca85810f76 0x22c4402892f1542 0x2a086c7390dba 0xb260f5894f1afa) (w 0x23e427e86e11539 0x122c1648b831376 0x24bc0ca860b021a 0x22c4401880512b6)))) (q (q (q (w 0x23ec2f686dd0e72 0x88417880170022 0x237c6ac81e311c6 0xbc4024822114a6) (w 0x5d447f80cf11da 0x33e47f804911da 0xcbc086c16308c1 0x12417788e304da)) (q (w 0x26bc462880d0442 0x88403488ff0e72 0xbbc62d406991fe 0x78e03487c082eb) (w 0x1ce413c89f90369 0x1584629819e85e3 0x173c2f58b4311f2 0x10bc373801706fe))) (q (q (w 0x1fcc17888fb019e 0x1f5c438880312b6 0x1f844158813100e 0x13546168c05076e) (w 0x2c1c402892f1542 0x23fc39c86db0092 0xdce63c8a9685e7 0x1b8c58784fd11f2)) (q (w 0x1c3c38c871d0dc2 0x108c30483be87df 0x8cc20089bf088e 0x102c17986af045e) (w 0x2a8425a82f111f6 0x201449781950c16 0x256c1f786530db6 0xb8446f8b071006)))))) (q (q (q (q (q (w 0x8840f188e30092 0x124403488e102ea 0x1ce437380cf085e 0x3420cac01711fe) (w 0x67c0f08029014a 0x1b842b085d50ee6 0x6541218b6904ee 0x20c440987e107de)) (q (w 0x30b426a882b076e 0x24bc3d78aa1180a 0x201c3f9895b10e2 0x58c5838803100a) (w 0xdfc02482e111be 0x124421786e70e72 0x238c17886db002e 0x1a4470817503c6))) (q (q (w 0x23dc47f8221019e 0x26844aa88f8832b 0x1b5c212894f13de 0x188438084b51206) (w 0x7864a789ee833f 0x339c481837d084a 0x78c0df83c483c7 0x23ec20585ed1aca)) (q (w 0x202449787ef033e 0xab4136832f100a 0xb4c47088df02c6 0x124439c804902ea) (w 0x23fc0ca8017019e 0x240a0bac2ef11c6 0x124436b856d078a 0x78c31683c4837f)))) (q (q (q (w 0x102c2f68d651396 0x23e20dfc1bf0922 0x23ec3fd81e39b0a 0x1240ba82ad037e) (w 0x33c24886e70e72 0x5d647f8195002e 0x23e20cac47909b1 0x1a46bc41bf9972)) (q (w 0x8846bb8d94845f 0x1b6c0ba88f3045e 0x23dc03488e111fe 0x100c08083be80d3) (w 0x1aac0e4898b0ada 0x16a416481eb0b42 0x182c31088fb0bda 0x24bc22d8701015e))) (q (q (w 0x218443186530ffa 0x65449e86730d7a 0xc643ae8739099a 0xd7c47f804902e2) (w 0x1c3c587846f00d2 0x5c24388ef0a0a 0x11840ba88f3019e 0xbbc47182d111c2)) (q (w 0x4041568bf68203 0x121c4778b0f0a0a 0x5d447980170e1e 0x40606788ff0092) (w 0x1334380860b1911 0x23ec2f682d311be 0x202449787ef033e 0x23841368a4f100a))))) (q (q (q (q (w 0x1ce417788e305a2 0xd7c47f817511e6 0x33c0348101055a 0x11220cac049002e) (w 0x200c4ad8caf18f2 0x4041568195166a 0x5d4479842f0092 0x5c034835f11fe)) (q (w 0x29c5e84069819e 0x4066218068819f 0x1f24331802d153d 0xf2c25f8353105e) (w 0x2a544c880b311c6 0x2c3c38c82d5082e 0x1c3c24587a711de 0x256c053846f06fe))) (q (q (w 0x2ecc0004175922a 0x36c06a817511e6 0x201440389150f5e 0x58c05383291006) (w 0x88403480170092 0x1a40808b1508de 0x5d659b88f711da 0x7fc30a86630f39)) (q (w 0x2cc54f882f16c2 0x2c8458d8b27162e 0x1f243d784390796 0x200c4028807122a) (w 0x5c1bf826d064a 0x1240538163082e 0xb9447188e111be 0x1a43d382d505c6)))) (q (q (q (w 0x2c3c08081958442 0x1cfc479848b11de 0x5c387846f02ea 0x5d64768b3711ee) (w 0x3d402685f512f1 0x55c08e8121077e 0x12d427584dd152a 0x14b405384fd0aa6)) (q (w 0x23e20cfc9150f7a 0x1c3c3708b0f079e 0x20141368324845f 0x102c3ab8163033e) (w 0x154c28a8130833f 0x11c5be41318eae 0x55c5908665008f 0x1ef448a87210242))) (q (q (w 0xc94401880512b6 0x13741df85f504da 0x23e409884b509d6 0x23dc0ca88ef079e) (w 0x8bc3d380a702c6 0xb8c470819f0816 0x5d408082d511c6 0x4447d8b370442)) (q (w 0x12400b806911da 0x199407a8046832b 0x1c8408e812102ae 0x200c402895b0f7a) (w 0xefc13685f5064a 0x4c425a84eb09ba 0x11d447783cf11f2 0x2384117819f032a)))))))) (q (q (q (q (q (q (q (w 0x1e9c16a82e311c6 0x4447d80170816 0x4040ba8221166e 0x124053816300d2) (w 0x295c21b404791da 0x11fc26386c5045e 0x11c47980010e7e 0x5c0248163014e)) (q (w 0x2cdc476801111f6 0x11e0348b1502ea 0x23bc3868475145d 0x17448a83171a46) (w 0xa541928289100a 0xc6462181eb05aa 0x29c0b182210e1e 0x1aac12b82650092))) (q (q (w 0x8c20586b50462 0x281c2d083431ab6 0x23ec2f686390eae 0x11c00b88ed0022) (w 0xddc634413180d2 0x33c47c84fd0592 0x1adc36286e1161e 0x23cc000873f08fe)) (q (w 0x18e4024870f0262 0x23ec02385ed00d2 0x33e00b88ed0022 0x275a098c4ef072d) (w 0x2c3c47c82c906ee 0x237c09880010dc2 0x1a431c870f019e 0x4447d80470bda)))) (q (q (q (w 0x2b3a000c01711da 0x6e40a18a390786 0x20243f785cf0d2e 0x4630e81630652) (w 0x2a023c37311dd 0x14340088b5919fe 0x26fc36c8047084a 0x1c6c47c865309fa)) (q (w 0x1bcc5868adf07de 0x1244273852d085e 0x256c00b80690002 0x1cf4080832d1006) (w 0x1b62008c04902c6 0x4437189bf18f2 0x139c21782d511c6 0x5c03480010922))) (q (q (w 0xab40348c6b11ee 0x23ea008c04904f2 0x5c248801102ce 0x238a008c0690002) (w 0x310c16a832b1aa2 0x31a023c73f00d2 0xb5402388e30b1a 0x4217801706fe)) (q (w 0x1a413c804902c6 0x11e47988fb0e1e 0x400b848712ad 0x34d400540cf80d2) (w 0x111c48c86d90aea 0x1b8438d84fd1376 0x256c4778c79018e 0x238c40186f30122))))) (q (q (q (q (w 0x1c3c62182d50652 0x10bc00b837f0092 0x23cc39f80690002 0x31e23c89528123) (w 0x242080c3610015 0x1240b180cf0442 0x1a458a801111e6 0xd7c2738a5a8023)) (q (w 0x15b448c8c908123 0x11c31c85ed1396 0x2441af82e511be 0x5c03480010022) (w 0x285a000c0490196 0x12f45aa40118566 0x11e26e8396802f 0x274a024cbd90b45))) (q (q (w 0x335a034c2910402 0x25ea048c6dd0dd6 0x1e0a067c31f0796 0x3032098c6eb097a) (w 0x1c020a1c9a910c6 0x271c47741678c52 0x25a20cacca902eb 0x67e36e84cf0c52)) (q (w 0x8864798ab311dd 0x1ae421d848113b9 0x24449f804b0d96 0x1ef448a892f0242) (w 0x25a440286250c2e 0x1b74378832f033e 0x118426980a70f82 0x8be30381a8833f)))) (q (q (q (w 0x35a0cfc2ad033d 0x284059899116ae 0x13c3c488130ed2 0xf3421940a188ea) (w 0x6cc0508233899e 0x8a411381b9036e 0x22fc3bd87eb1082 0x11d420b86dd118a)) (q (w 0x436086819e8143 0x2a520b3c4cf02cd 0x134c0ca811d134a 0x1b7446f88f3014e) (w 0x344c55681a8833f 0x11d4166883f015e 0x67c0ca80ef082e 0x446f88f311f6))) (q (q (w 0x1d1417482d305a2 0x2404190831d0e86 0x33a086c10d0002 0x1b7410282011812) (w 0x8cc57f40cf8dda 0x1bbc3c380cf0452 0x210446287eb02da 0x1b7437686fd117e)) (q (w 0x2d3c1e0864e819f 0x23a41fd867b0f36 0x177c2f188f911ee 0x1a3c4168a3d0bb2) (w 0x230440687ef0d26 0x188413a86fd118a 0x8840ca87510ca6 0x14b437c844f138e)))))) (q (q (q (q (q (w 0xd6c1f3416d91c2 0x126c08b88f70c76 0x101427680570aba 0x23e421e83bf00c6) (w 0x19d433c86710a3e 0x23ec396872b187a 0xcba0cfc52d1952 0x33c462880d055a)) (q (w 0x67c31082750dfa 0x5b4477841708ea 0x421780cb11c2 0xb8408586ed0dba) (w 0xab465f40cf91c6 0x23144068d5902db 0x33c47984c50dfe 0x33e47186ed0dba))) (q (q (w 0x67e29689510329 0x14e4289806b10a9 0x67c479847f0286 0x48408e8a9501ea) (w 0x20343e1884110d2 0x134c46288bf1186 0x237c0b180a716da 0x238c36e8001019e)) (q (w 0x238c17682eb05d2 0x15c09540cf821a 0x20fc46f843d09da 0x18c06580af012e) (w 0x240d58c5c80af 0xefc02b82a903ba 0x147c33a86790ce2 0x1cb4395841708ea)))) (q (q (q (w 0x23ec4e38c3d032a 0xc74000842f11e6 0x33c39987450e86 0x33e000890105d2) (w 0x1cb4395851f19f9 0x19e421e410d8ea2 0x23820a1c72f0ab2 0x32b447041958c86)) (q (w 0x6e46438878833f 0x50a0d4c5d51ad2 0x1ac20a1c40509da 0xf044bd422184fe) (w 0x1945694233877e 0x147c5f280630706 0x33c47f424389fa 0xb4647182d504af))) (q (q (w 0x23ca177c4c70239 0x210457342f19392 0x1b6459b87bf082a 0x65c0d58b471246) (w 0xaa414a81dd000e 0x29c25a842f054a 0x6cc0e78a2285e7 0x1eb43de8923063b)) (q (w 0xbcc0578b1b0f56 0x12d446f88e1014e 0x30cc38682e505c6 0x23e4032805f0a42) (w 0x1d2c4d985250e5a 0x272447988fb02e2 0x13f44ae8b1485e7 0x6e40f943218e5a))))) (q (q (q (q (w 0x584066432d8bbe 0x29c2638b1b023a 0x1ef43d782e511be 0x33cc0b88805100e) (w 0x2724179827911e6 0x95c16882e905d6 0xbc447742d191de 0xb4423f88ff05e3)) (q (w 0x3172067c0cf05d2 0x29c57542d18012 0x12b421642f382c6 0x77400481ab0db2) (w 0x1cb41b9cbb90357 0xaa447d874b1366 0x237c27e82f28707 0x26cc172872d1a2e))) (q (q (w 0x11d420b844f0e96 0x10bc1c180af11f6 0x1a42179c44f05d2 0x1f5c1fd83979142) (w 0x182c19685df0afe 0x343438688f7166e 0x14b421783c109d6 0x181416881dc876f)) (q (w 0x23841db83bf1546 0x1943b9883b05c6 0x10bc61e851f00c6 0xb9446f86530e5a) (w 0xb465dc81cd0e56 0x1d1c67989670641 0x9e416882a8876f 0x15ac67188f685a3)))) (q (q (q (w 0x1eb468b86d910e2 0x32458d8aeb0132 0xb8c47082d1015e 0x29c1db88f30a3e) (w 0xbb417288df02c6 0x13f416a88e305d6 0x9e423a84170e5a 0xbcc06582e9089e)) (q (w 0x1aec0d981a0876f 0x4d449182bb057a 0x131c1778ae702c2 0xbac17288df014e) (w 0x73458b82d511c6 0x200c20b80af0552 0x1ebc40289150f7a 0x202c43484c3100e))) (q (q (w 0x5c423a827919e6 0xedc3a688f30e66 0x2c5209ac2e905e6 0x201c3d781351636) (w 0xedc3a688f319e6 0x4d623a82f304f2 0xaa20d5c1ab0551 0x95a15dc72d06e6)) (q (w 0x1b62067c0cf026a 0xab406741358aee 0x95e23f82f0819f 0xaf64da86451371) (w 0xbc6275864b0e19 0x47409080670199 0x58c3bd87c31636 0x44804067814e))))))) (q (q (q (q (q (q (w 0x36a067c0cf019b 0x19e053877b00ce 0xbce0b180a70239 0x23ca1b9c415122d) (w 0x2cba1dbc8ff1352 0x1ca433883bf09da 0xf2e23f88f2878b 0xf3e595849b0aad)) (q (w 0x10f449684df0789 0xfbe39989c6878b 0xfbc18983c5150d 0x1ccc46f88ef0a36) (w 0x1d0c47d874511e6 0x100649b86fc87df 0x14921e2c7510789 0x23a41858155125a))) (q (q (w 0x12d447d8ca91576 0x1bf437f88310c42 0x1ebc0488c1302ce 0x201440387f3125e) (w 0xfbc28d88b11006 0x23cc36e800111de 0xc2e06786ed1266 0x24cc479805f0219)) (q (w 0xfbe06788e30dda 0x19c415d8057077d 0x30f4217872b0cea 0x31ec22c40578ea2) (w 0x15a218c84b0faa 0x105c227851f07de 0xb84470830b08ea 0x238c376893311e6)))) (q (q (q (w 0x15e06788df05a6 0x15c39781431a0d 0x24cc4798751187a 0x237c16988e30dda) (w 0x17b43554057819e 0x351c38141438c76 0x1f9449787af162e 0x33c1928805100e)) (q (w 0xfbe13686ed0dba 0x8cc3c28353002d 0x210410281ff045a 0x231445f80a10fd6) (w 0x6e431284750dba 0x21cc6b4866a8873 0x2bfc3f187e70f8a 0x1e1c44d8563040a))) (q (q (w 0x1bb4377877312f6 0x11460ad862504da 0xa442c583530ecd 0xb0416286d10526) (w 0x1f8c3f387f310e6 0x12f422881ff044e 0xfbc0ad84390e06 0x50c47b86250372)) (q (w 0xf04276885d0936 0x421780cb0776 0x113c13688df0dba 0x1943a8868908ea) (w 0x1bb449988f30822 0x2410a4439819e 0x15b436c8609085a 0x133c1f744518c5a))))) (q (q (q (q (w 0xc94402892f0e06 0x9b437686dd019e 0xcc25a8ca687df 0x32c24d88e90aba) (w 0x7542184453885e 0x35a459f8ad30f9e 0x284439820103fe 0x105c13688bf125e)) (q (w 0x18940dc83ef02b6 0xa4c07c40a188ea 0x1f8c3f982c1058a 0x25ec3dc81ff044e) (w 0x1c0c25e84cf0eda 0x56c229837f0142 0x23dc31281b907de 0x10e41df85f508a2))) (q (q (w 0x104427e85170e4e 0x2a1c21e8065078a 0x10bc3a880570626 0x1bb449988f30dba) (w 0x11d4227826d019e 0x238c17088e10616 0x22c202bc8df05a6 0x23ec3a186211776)) (q (w 0x238c47086ed00ae 0x33c46f82d305c2 0xa8a02bc8ff0dba 0x32141c540a1861a) (w 0x56e2ec889681f3 0x2af2086ca870219 0x312415d41d58ea2 0x148c39642bb8e5a)))) (q (q (q (w 0x237c1728056858b 0xc2e18a852680af 0xca202bc2ad00ad 0x1c62743c592ee) (w 0x119a1eec59507ba 0x18fc0ef40b18162 0xfbe317885283bf 0x23dc1a485d31719)) (q (w 0x8e2218c60b0c76 0x10e65f6883d1552 0xf9c1a182e7086a 0x21403c8c690862) (w 0x75449688e906f6 0x29c08580cf0632 0x341447c851b09a6 0x238c37685250822))) (q (q (w 0x10c647f89c7061a 0x22f420c8cd90415 0x2c6c48a820b886e 0x1ef43d782c102ae) (w 0x200c40288070fe6 0x134c36e80a7019e 0xe6c1bd44198dda 0x6b410e439b88da)) (q (w 0xe6c0628bed0472 0x10e421b44538db2 0xb9c22984150852 0x106419282650d6a) (w 0xc6421883e107c6 0x29c0b1810b019e 0x113c02b84d30dba 0xc4c682851b16ca)))))) (q (q (q (q (q (w 0x1bb4292841100ca 0x23fc4e3830d11c6 0x3c48f43e38782 0xc9406d812104d2) (w 0x20343bd87c300ce 0x1b4c1488437108e 0x58c06783c107c6 0x23fc26986dd014e)) (q (w 0x1494032844f00ae 0xf8e4e3830d11c6 0x12cc1bd8c690205 0x109c682851b03aa) (w 0x4841e9870283ab 0x201420c87bd125e 0x134c36e80a702c6 0x8d414b44198dda))) (q (q (w 0xb9c1cd84530536 0x99408583190d6a 0x19c11e82c0846b 0x1c0c45c88c50fe6) (w 0x106419282350c16 0x134c36e8163019e 0x238c3768065089e 0x2c4236406791fe)) (q (w 0x19c369883f015e 0x15c1f183bf084e 0x341428d8b6511fe 0x10444e3830d0626) (w 0x184c11940678a4a 0xbcc381826b01ea 0x1f0c497832502ae 0xe74441887d101a)))) (q (q (q (w 0xea42f6836f11ee 0x33c1dc83db1522 0x134c36e80a702c6 0x2e4447040b18dda) (w 0x21f40d688710472 0xe7447b8577124e 0x23e435a85cf0bda 0xf745d841ad8abe)) (q (w 0x28340d682358d32 0x2c41df89e706de 0x23a4042807f00f2 0x11bc240855b0aa6) (w 0x19420888e300ce 0x1494186865311f2 0x10bc4e38c1d1a0a 0x146c5b288ff00ae))) (q (q (w 0xc4461a891e8163 0x65c3fb87f910e6 0x8e40fe821d0582 0xc6413682e717da) (w 0x29c0b1810b019e 0x6b647188ff09a6 0x17e407a82450465 0xb0c2d981570e06)) (q (w 0x24ac3de892f0582 0xc9440188050fe6 0x17b41b788f7035a 0xf6c54883a90b9e) (w 0x33c1dc83c107c2 0x134c36e80a702c6 0x26ec47188f911fe 0x1ad422982e6835b))))) (q (q (q (q (w 0xefc2138a0d046a 0x21403f8079035a 0x12042ad855311d2 0x194c032841108de) (w 0x14940338313061a 0xc644e38c1d1a0a 0x2d9402b810b085e 0x1b0c36086c70a36)) (q (w 0xc3415d40678162 0x1ff420b8475085e 0x1b744778a95107a 0x15c47f84d3014e) (w 0x2c647d80671a2e 0x88c3ca8291123d 0x1bb407a8a4b14a2 0x20f41e080b111c6))) (q (q (w 0xbcc20b883f0166 0x33c406832500de 0x11d43bd80db001e 0x2a5442387c30242) (w 0x134c05386dd11de 0x345c02b816311fe 0x2c647c88fb00ce 0x6b6556830d1a41)) (q (w 0xf4c48f8a511689 0x1bb407a8a4b0446 0x23e405881ad11c6 0x20fc059883d1a2e) (w 0xc9403782f3082e 0x36c00780cf101a 0x1f0c09084750ef6 0x19c4778a95108e)))) (q (q (q (w 0x134c05386dd11f6 0x1be02b816311fe 0x1bb4358860b1495 0xc3454388e30822) (w 0x105c03786750e56 0x2034192826508ea 0x19c4778a95108e 0x134c05386dd11f6)) (q (w 0x33c02b816311fe 0xc8c26e81d480cf 0x146c4e48b65062a 0x3642037c1df035a) (w 0xd0c4c88843123a 0x23842a9849b0756 0x190434c869d00fe 0x23dc3948a870c16))) (q (q (w 0x30f438683cf166e 0x32c26e80470a2e 0xdf447c88ef085e 0x2cdc54a404780de) (w 0xc94402891508a2 0x12d4358826504fe 0x19c402f805d0822 0x30cc191810d0e1a)) (q (w 0x29c0b180cf085e 0x1bc47781df035a 0x11a037c0570216 0x19c037851714f2) (w 0x15c053810b11f6 0x31a42df8a0c808f 0x19e21384b30206 0x238c54a830d02e9))))))))) (q (q (q (q (q (q (q (q (w 0xf1440286ed122a 0x1b7426987430652 0x29c0b180cf11fe 0xc941b986d880df) (w 0x284a058c8e104ea 0x201459b894f122a 0x1b6419280b10852 0x1c3425a827905c6)) (q (w 0xc4c34185ff0c0a 0x10bc28d89c90e52 0x1a240538163019e 0x5d602b804700de) (w 0x1a24341823b05a1 0x19fc0d541ad8e56 0x2bac05780b5035a 0x10bc395872d09fa))) (q (q (w 0x11c03780a702c6 0x23bc20b8d1700ae 0x21c40ad41ab82ea 0x238413a8325100a) (w 0x33c68682f111ee 0x15c023806f02c6 0x1fbc5da41ad91f2 0x1de4404865d106e)) (q (w 0x12fc268832512f6 0x222447080b104ea 0x17d431b86010ba2 0xefc05a8b3711ee) (w 0x13f428b8aeb165a 0x29c0b180cf085e 0x19420b852d00ae 0x1ca20eac60b150e)))) (q (q (q (w 0x1c340d681d515de 0x15c023806f0d12 0x5d468b88ef11f2 0x25ea0d6c1ab0626) (w 0xf3448782c1040e 0x3cc07a80150d7e 0x48454a86b9086a 0x1ef448a815705e6)) (q (w 0xc9440188050fe6 0x13741df85f504f2 0x1940d684b509d6 0x6ac1868a8711c6) (w 0x58c067817511de 0x15c023806f014e 0x7fc0e9879882eb 0x134025897b121e))) (q (q (w 0x3cc07a82e311c2 0x1ef40ab82f30242 0x9e419288051012 0x194c34184b50bea) (w 0x238c03287290aa6 0xc34543840d0a36 0x95c47488ef0626 0x5d4237848108ea)) (q (w 0x29c0b180cf11f2 0x15c023806f0d12 0x17741a48cb282eb 0x122c19288e9100a) (w 0x23dc470855304ea 0x146c68682f1080e 0xefa0d5c70d0c16 0xc3418a81ab00ce))))) (q (q (q (q (w 0x1ca433d89c9150e 0x1ca433d89130a36 0x2d8467040678a36 0x2c6c25f83530166) (w 0x21c43d78a951322 0xc944028807122a 0xf0417888e104ea 0x29c0ba806711de)) (q (w 0x182c067810b02c6 0x15c023806f0e1a 0x6ae47b842f166e 0x286c1ba8ce317c9) (w 0x20143fe891510e2 0x1de419288171006 0x238425f84d104ea 0x17d42b886370162))) (q (q (w 0x2cdc47b81ab077e 0x10bc27e8517165a 0x5d403388ef0b56 0x33c0858163014e) (w 0x15c023806f0e1a 0x1bc68681aa8163 0x9420d5c057008e 0x16942a983630726)) (q (w 0x10ac2f4840d129e 0x15ac5c486d911d2 0x201c3d782e30c9a 0x6ac1df8279064a) (w 0x1cb43948a870cf6 0x5d4344870d0162 0x15c0b1804700de 0x81c12140b1819e)))) (q (q (q (w 0x1afc16083cd121e 0x36c07a800f0d6e 0x55c21b86b9086a 0x24543d782f30242) (w 0x2343f987fd0f7a 0x10b44018805100e 0x238c13c8be3064a 0x2a8c3948313061a)) (q (w 0x13741df85f50cf6 0x105c05884b509d6 0x33c217806711de 0x1bc05381630216) (w 0x5d42d58057008e 0x1ca42758d1c80cf 0x103428d89e70aa6 0x23a44778a8706ee))) (q (q (w 0x11bc240847504ae 0x11c037817500ce 0x20146af404780ae 0x29c06788ff076e) (w 0xb8c088406791e6 0x1be02b804700ce 0x1e1c02882250e3d 0xf3400a80b90f46)) (q (w 0x10d458d81330126 0x1ebc17781210d72 0x201c3f987bd122a 0x1bc1928803100a) (w 0x33c227852500ca 0x131c1e580a702c6 0x15c023806711e6 0x28ec160405191f6)))))) (q (q (q (q (q (w 0xb8c47188e101ea 0x1afc0578383061a 0x2c6c04983cd002a 0x48454a86b9086a) (w 0x1ef448a87af05de 0x200c40288070fe6 0x144477806f064a 0x29c0b180cf085e)) (q (w 0x19c47984c70796 0xa2a028c057008e 0xfa4543808b05c6 0x14e40228321004e) (w 0x1ebc434812101b6 0x2014403880b0f7a 0x14434487470652 0x33c47984c700ce))) (q (q (w 0x64c1e580a702c6 0x15c08580cb008e 0xeda023c2ad0632 0x1f02028c74b0ea2) (w 0x2db438088e30c42 0x24bc3a688ff09a6 0xca4402805111f6 0x29c067873302c6)) (q (w 0x7740cb8d3680df 0x73413088e30b62 0x236154873105aa 0xa44646819b0581) (w 0xa2c10f891f039e 0xc3454388e30116 0x17644be868b011a 0x1fcc18c88f914a2)))) (q (q (q (w 0x201c3eb88031256 0x11401388090fde 0x20143de8121001e 0x23ec13c83e90652) (w 0x269c2dd83aa811b 0xb02058c2a90e62 0x2cdc1488a950416 0xa2c10f8647123e)) (q (w 0xc3454388e30116 0xfa41a1808d0162 0x128c022800f11d2 0x28c429c84350d72) (w 0x4ec01384fd0242 0x1c417780af0126 0x36c4ae8907098e 0x64c47980671636))) (q (q (w 0x21a447d806f0796 0x1ef448a80510f5e 0x2014403880b0fe6 0xc6406583291006) (w 0x58c08580cf085e 0x15c1568733014e 0x1b7461c400f808e 0x18644b44047814e)) (q (w 0x7e40e88a9e80a3 0x3c48040579682 0x24c463f400f8002 0x183a033c62119ea) (w 0x18d46c4406f93da 0x23631d86b480e3 0x24e210848512dd 0x522058c2b10545))))) (q (q (q (q (w 0xa8a067c18902f6 0x108c08440db8346 0xacc24e4111884a 0x166436c4133852e) (w 0x72a09dc3b906d6 0xb8414a82a70346 0x161a0a4c12b1412 0xef409a417590ea)) (q (w 0x355c0e541358a4e 0x64e14b82e10252 0xa6c36c86050e61 0x4d4259898b077e) (w 0xd641b0800b01fa 0x112c1598447093a 0x23740b688f281fb 0x162c43c880d11ca))) (q (q (w 0x23fc36d88f50372 0x172c33a88e111ee 0x157c005898b053a 0xd841cf80fd0db2) (w 0x112c24e83431a2a 0xb840918129088e 0x64c15982db05ca 0x23fc37683c881fb)) (q (w 0x23cc47b88e311c2 0x322091c8e511ba 0x1bb408b41358282 0x66e05d80e68327) (w 0x13cc271884f077d 0x23dc3a281928357 0x23cc47088ff11f2 0x238c1df8be311ca)))) (q (q (q (w 0x13a427a82db0356 0xb8416984f309c6 0x72407681228327 0x23da0d5c2970036) (w 0x19c1e488fb193a 0xaac159829511ba 0x23fc37681ab035b 0x2c47288f311c2)) (q (w 0x346c47c41ab91c6 0x23dc693811706f2 0x68c0e08123150e 0x1bb40d6829701b6) (w 0x23cc47088ff0e8a 0xefc0d588e311ca 0x1094221843f09c6 0x4a40c986d70842))) (q (q (w 0x13a427982d305c2 0x4a616d84b509ea 0x1d7c395830b0e51 0x64e2d3862d0bfe) (w 0x920d5ca090255 0x444092805d0086 0x2a8c2a08730824b 0x61402141ad8cf6)) (q (w 0x17ca0e9c12b004a 0x28dc08683bf035a 0x297409281d300a6 0x113421182d30566) (w 0xd9c0e485a50252 0x28dc01241ad8dae 0x12740c983a5077e 0x74a0eac3670b4a))))))) (q (q (q (q (q (q (w 0x6b40928a8700a6 0x72422681d514ba 0x1094211800b06ce 0x4a416d86d70842) (w 0x4ca092c2d30566 0x262c25980c50a2e 0x2c4f6813b01fe 0x111c427835f06ce)) (q (w 0x49609481250896 0x17cc3a886990e55 0x97410c413394da 0xde40d78d1b0b9a) (w 0x4ee2b789ef03b2 0x1cb457780610a4d 0x4cc52e875f0e56 0xefc2d385a50c76))) (q (q (w 0x108415982db13da 0x6b609486d90846 0x64e1af8a5d0325 0x4ce2d381330b49) (w 0x98439885450e55 0x61421e8a870552 0x238437683c911e6 0x4d416982e111c6)) (q (w 0x237447f82db11ca 0x4d617288f70566 0x15440e9ca870e59 0x111c07e8543030a) (w 0x4a409a8009084a 0x1bb41e48d5881fb 0xb4c479813591c6 0xb6c47280fd0126)))) (q (q (q (w 0x23dc15988dd11fe 0xb4c09a409385ca 0x237447f82db11ca 0xb9447988f70566) (w 0x2014438858a81fb 0x18941e4816d0d92 0x157209ac6db0372 0x1f43f484910e66)) (q (w 0x221a03ec0451aaa 0x162c01988790fb6 0x1b64248855f11d2 0x1f40958111088e) (w 0x189416988e30dda 0xb84470826d0372 0x2374155812900ba 0x1b6c15982db11ca))) (q (q (w 0xd0c17288ff11ee 0x238a03ec09301fa 0x22c41138a41057e 0x20343f588bf05a6) (w 0x6e4655887910e6 0x347c6ac85df04f2 0x1f40868cb111f6 0x23fc155834301fa)) (q (w 0xb9447b82db11ca 0x1cac14c85cc80fb 0x23e43998d1f0cea 0x21c44978d690dfa) (w 0xde401988870faa 0xf244798a5d11d2 0x189416988e30dda 0x108417088e104da))))) (q (q (q (q (w 0x1b6c03e844b0dae 0x2374155812911ee 0xb6c17288e511fe 0x180c10c407d8566) (w 0x24e1898299035e 0x24c09981930359 0x108c15982db0b4e 0x15bc36c84210276)) (q (w 0xb9409281c10252 0x24e03e82e105a6 0x7340328a870551 0x1f2c0fc80af00ae) (w 0x20943fe87db08ba 0x11ec1b8838b1036 0xd7c4748d710066 0x23e468b80930686))) (q (q (w 0x10542108c790276 0x15bc0e0826d0db2 0xb84169812511c2 0x2394155842f00fa) (w 0xacc17288dd05b6 0x221c513858680fb 0x178413681b90c4a 0x10f446781228127)) (q (w 0x5240e580db0626 0xb6c6aa836b0772 0xb8417282d30252 0x3f603e82970046) (w 0x10842208d270191 0x69c18a8a87054e 0xa5c00480db0346 0xb8407e81cb00fa)))) (q (q (q (w 0x3f603e82970046 0xc6c086c4250db1 0xa5c07e81c10b32 0x25c09540fd80fa) (w 0x4aa092c179136e 0x49408880c9088a 0x4962128421093a 0x4ce06e81ab01c5)) (q (w 0x72c00d801f024a 0xa5c212894f05c2 0x3f4226844b0846 0x496094807d05a6) (w 0x4cc0928a5d0245 0xb6c0e5801b003e 0x108c17082e505a6 0x112c212894f089a))) (q (q (w 0x1f414b812901fa 0x9b43a28ca28247 0x238447b88f30dda 0x11447288ff11c6) (w 0x25d406f84930266 0x253c09181a3054e 0x113421084250846 0xb9417080fd0896)) (q (w 0x4a403e829705a6 0x18944fb407d85b6 0x3f62f08b9081bf 0x286a091c2710659) (w 0xef43284125933e 0x99c11341298772 0x2324491813383fe 0x1c0c46287c30fd6)))))) (q (q (q (q (q (w 0x133436d86250dda 0xef4326413b82ca 0x92438c41498772 0x8520c9c2f50582) (w 0x31720d3c2cb04b6 0x6ae004857306ee 0xcba0d6c2930f25 0x195434a41d582d6)) (q (w 0x1b743128b5283bf 0xb0c09b871a83f3 0x103c359413785ee 0x24544978ac6840f) (w 0x204c41c420b8dba 0x88e3108700843b 0x2292112c5db15b1 0x19d463040a98152))) (q (q (w 0x29c49c84348467 0x8d626986fb1186 0x2e7434786bb10f5 0x7442db42398cb6) (w 0xf342c3423b8cba 0x112211ec627045a 0x189463e42438742 0x22b2128c0fd048b)) (q (w 0xb0c4e980f101e6 0x9146b442578de6 0x2ec3e342458db6 0x1d04111425b860a) (w 0xc14008425d899a 0x10a405e846884cf 0x841ef836c817b 0xa5625787d88043)))) (q (q (q (w 0xa760d981b7121d 0x304c0b380911055 0x21c44978a008123 0x18642ee8582854f) (w 0x6e406f42bb8db6 0x1b215fc92f10e2 0x7cc0fd812f0496 0x92e3ed880d064e)) (q (w 0xe12165c849077d 0x11f465042d185ee 0x2ec41182a485a7 0x161a170c2b30012) (w 0xdaa171c60b0686 0x4ea172c44b0f66 0x131c4d1413b8372 0xbc607882c285df))) (q (q (w 0x1f2a092c1251131 0x188445142f384e2 0xbde2f689ca85eb 0x2e8a185c74b0e19) (w 0x9e46794311892a 0xc7e375831e8643 0x26aa191c48f1339 0x34ac518432d898a)) (q (w 0x98c34343598e8e 0xdae3768cce86c3 0x29ba1b6c9310445 0x1d4c396437389fa) (w 0x5be0b785388707 0xe160e2856d1a95 0x17ca1cdc62d0d55 0x179c47c439d8b56))))) (q (q (q (q (w 0xdee2d5837a873f 0x1a1a1d2c5ab0bdd 0x16ac1be43b78b56 0xf162b588f886fb) (w 0x249a1e5c57111f1 0x16e447c43cd8b56 0xf4e2e088f8879f 0x23e21eec67511f1)) (q (w 0x172447c43df8b8a 0x101e2e388f887c7 0x23e220cc5cb11f1 0x16ac34144278b9a) (w 0x7762d581dc8863 0x23e221cc5eb11f1 0x16ac2f8443d8bd2 0x11162b988f88883))) (q (q (w 0x23e2228c67d11f1 0x19ec47c44538cde 0x128e34088f888db 0x23e225fc5bb11f1) (w 0xddc47c44c38cee 0x7660ec88f886ef 0x23e2268c5bd11f1 0x76c47c44d78b86)) (q (w 0x13664d888f883b7 0x23e2277c9fb11f1 0x2a6c47c44f393de 0x140643588f889eb) (w 0x23e2286cb5911f1 0x28cc47c450f96b6 0x14d65c188f88a4b 0x23e22a0cbad11f1)))) (q (q (q (w 0x213447c454595fa 0x156660d88f88aa3 0x23e22b1cc2111f1 0x307c47c456b946a) (w 0x15ce5f588f88ae3 0x23e22bbcadd11f1 0x277c47c457f958a 0x160e2d58bda8b03)) (q (w 0x23e22c4cb7511f1 0x34bc47c42138426 0x16366a188f88b17 0x23e22cccd0111f1) (w 0x16ac68b45af9372 0x16ce5d588f88b63 0x23e22dccd0311f1 0x30ec47c45bb97c6))) (q (q (w 0x16fe6a788f88b7b 0x23e22e0c94b11f1 0x2a9447c45c38c8e 0x171e2d58c4e8b8b) (w 0x23e21a8c35111f1 0x1e6c47c45c99166 0x17364f488f88b97 0x23e215ec2bd11f1)) (q (w 0x16ac57743ef87de 0x17a667888f88bcf 0x23e20f0c1e111f1 0x8cc47c41ab8356) (w 0xb862d582e08467 0x292a1b0c5ab06c1 0x1c0a2d5c6cd0da6 0x121c23245eb8d72)))))))) (q (q (q (w 0x1ff4495870488cb 0x143454782a28bdf 0x2a241a045f183b2 0x1cac6998a868be7) (w 0xbb40ac83288bef 0x17e61bc83e282b3 0xb164bf82c500c5 0x34ea301c3dd0e51)) (q (w 0xacc05b46058912 0x15ae31c856a816f 0x226205ec3770179 0x253c4b8460f8372) (w 0x134c6504615884a 0x134c4e680468c6f 0xc6c22446418dba 0x22fc60a843a8c87))) (q (q (w 0x161c43b88731272 0x10ee36e83490bc2 0x1caa323c3c50db1 0x15bc005464b87ba) (w 0x1f544388d688cbb 0x19960e681a88cc7 0x19ae2eb837116cd 0x312c2ac89e10b01)) (w 0x19be0ec81ae8b03 0xf0c1aa821d07f5 0x19d62f689a08ce7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,222653386473476),(7,5704785945),(8,14429962393),(11,102763306875729497698246724),(14,1026937276964839561),(16,125358554259597),(23,250085953230210766060545900569),(27,62870636594534725597626501),(35,12544348967910376710169),(36,71335183677961896250147016),(40,21270183520995355420532913214612439072),(42,8892235962171398496401),(43,402911604487639952316673469163917241548804),(45,222654191878160),(51,309519165554831899202223972377),(52,11585127269531094720547),(54,29015916919841163728584713),(55,596757829656321447083443396813),(56,1058473471150235812),(57,15369437330),(59,89467299521710683664547876),(62,17114505373),(66,12819243169),(68,77380144857966264442298513),(70,77380144830940816776732848),(72,119697676243873787120623661),(73,309515537891821253385584484360),(74,130869245464505973024653331),(75,117658147291287),(77,117661972979867),(80,140200283406502),(84,102762089264516543759458309),(86,3099206142165107490820),(88,12953567398),(91,15369183365),(94,7969961824273598406758),(99,871548477969045276132028710937),(102,2080833),(103,9371729704300569567350),(109,104465954021539),(110,119307817427097),(111,940942028977764200924332793892),(112,309054435489329930121154529203459127963155193724616720),(124,17281748978009432141264988485082857480),(126,13134644785966536532013),(128,959377234770280594),(134,15168348307),(136,959382731590189211),(138,6510970429578235045221745908121645),(139,4722929499900188860461),(145,10920981453923043090470),(146,279804977465557526442846486548),(148,1135037413527871660),(150,106390194929469984315006999),(152,15827869416879370706970),(153,11068532865424234487844),(154,37782658542146602651721753),(155,7748657933629921570927372143050783),(156,572025878663061589),(157,2535551293663022493945068123267092),(159,130869688240410236721250326),(161,77380144857962414540955849),(164,1080994217999425708),(171,85837127659277656353087508),(172,96718788228419618752159773),(173,13134590743870721138733),(174,292183168932578194416992460808),(176,84628054252198538839752721),(179,14020102025496744271917),(180,1062181872851422762905601449992),(182,11806479210458210738201),(183,871548476862218111511825686545),(186,14056905430107817541668),(189,106114550341785),(201,7748657933629921570927372143050799),(202,132507057627180),(204,886400735277397600362400358435),(205,972878685320454291),(207,130307497607212),(208,124825206662251983023669283),(211,105014904578210),(212,37782732347130697788792870),(213,8043735289772641640550),(214,126033542226579852972163091),(218,14020102026598940549221),(222,3689546993468761587716),(223,8892326057257448579174),(225,1071986469458714794),(227,8707894651364685750405),(233,140754602934416),(234,96718788372538105363038237),(236,11208515686),(237,11745419366),(238,95668720124007),(239,108203214796076295335501894),(240,1031441426146279526),(241,1031443076219478118),(243,316950433490434823809950883876),(244,911162558709727164258098618413),(245,129757943210147),(247,107598678099292685909925924),(252,21270183535847008782439235896853504036),(259,77380144857964063338397841),(261,126035239624308497970798612),(262,70126147119328882098487448),(265,1085496715363328102),(270,2761029),(272,77380144857966262831390878),(273,14020102025498623442989),(274,89464311009555305441050649),(279,131403183644839),(281,1153061708514156646),(282,21270183535851542844558601114628628505),(284,21270224108098995031079061150465835056),(285,108203214796074646000681007),(286,881503981245039526144649830436),(287,108203214755541699262816303),(288,8032705751522923705994622194294816),(289,8597155632980245946505),(290,4612235514213554683949),(293,589390329264606280286958618354636890013720),(296,309521886338942857459834363949),(299,52174774854100010145721826332565962756),(301,140200685805715),(302,14020088508101597437981),(307,140202162528409),(318,11806425167262682382353),(319,132503030833310),(325,131954281685164),(327,37782916796574630708518941),(330,122608030015634),(334,3911115109377350344722),(339,1032479775976001177469334552612),(349,107599010140682713744089156),(350,9445872504003733594214),(351,15385161086952526356525),(354,9445881504053746581648),(356,1062977070777835666),(357,1139539362881044676),(360,945881095413808771765740232733),(361,2535603289261842424963476763516973),(363,316950432973813392058817421337),(368,10268860519),(369,13135149241901763043364),(370,71637267518373420261245060),(375,871548476862200095464048795673),(376,94905178124557991190716445),(377,89464680084048367879135237),(378,111225898334040836526440493),(379,8892393618949313044681),(381,4648863265240255807504),(389,1148557009375559900),(391,140200551866512),(392,8560320691627378376857),(397,108312969625746),(398,1860043274912636963),(399,4722929482856751865876),(400,11806425167262682382361),(401,7933005276386017091720),(406,114852675792886372848279611),(422,32040260867454665727688722),(424,8892393618947433447526),(428,2292152473388800928571324409184288),(432,1144045712696664167),(437,114852675792886373921808429),(438,11843386224800896352301),(441,115460643593079840716890174),(443,118210990497894),(445,13423403111),(446,14362927207),(448,479174399717941774146602776945495844134981),(449,1148550411030372542),(450,129207985799341),(451,11806492703664302694417),(452,812122821726079750340384202820),(459,126941380519152061321445424),(461,77380144857965714686648528),(462,131957033336935),(463,132506789388390),(466,131957033566311),(470,1053962173867958469),(475,1144045712696524903),(482,15369789542),(484,37783433323428039880974361),(485,15772442726),(486,1053967672365326439),(487,128108339716198),(489,131406874599526),(490,128452353245149422426816524),(494,140203907735654),(495,1071984269831225446),(497,1044959371652808806),(503,9408979020804519182438),(508,109962236919945),(511,33853465088905123471802384),(512,2596457951153752788629761435303968),(515,1071984269830963302),(516,9445818464105129156753),(524,1071984267951915110),(526,103367511427536988922372166),(531,1071980969417031782),(536,1080995317913337959),(538,12544200349672429617172),(540,132506789159014),(541,309517654545131344501689057300),(542,128108474212454),(544,128108407095399),(546,15235047526),(552,131407411535974),(553,132507192090726),(560,1531932),(562,8191322759759008440518),(566,140203773485158),(593,140203772993638),(594,124826092304153396034289690),(603,11141324947),(607,131407277252710),(609,132507191599206),(616,128106460668006),(619,131404995551334),(620,7969961829224621981798),(631,1031442525658071142),(633,1031441426146426982),(634,77380661380295731948421222),(640,1148547113166618726),(646,130857454297190),(647,1085498365570211942),(648,14462814860124271362078),(658,1062975419899781222),(666,972895730502099046),(672,106113140916326),(674,562185022349409625665039872781788553863250),(680,1148550411500175462),(684,1153061708513927270),(689,1139543212245418086),(693,1139543212245155942),(696,1085496717242605670),(697,104464544612454),(699,76775645036654204500361318),(703,8781695138458540515430),(704,9445881516148911513702),(705,633902075796053851399440171111),(707,13134568226422339960868),(708,132506520494182),(709,127556637712486),(710,855785094069125222),(716,77380661380311125581176934),(725,37782916774056632907096084),(727,1062977070777794662),(728,14362271847),(729,1148519070318067814),(732,963871486267031654),(733,15772303462),(734,101166009729126),(735,102816082477158),(736,76473450452709699896279142),(737,1139536613296414822),(738,77380587593330982720700518),(739,1067478471247413351),(740,71939646556238516089069670),(741,125908511137894),(742,1085496718383431782),(755,1080995318114664551),(756,9408924972660584398950),(757,7708157486397560813708492415868948),(759,8376927351593282970459234346778646),(760,7748454928389768435766954015244390),(761,9445602261634255159440),(763,9445881516151394894056),(764,8560307181378184986726),(766,126941380505638513257439277),(769,1153061708514443366),(770,118211795681433),(774,38689795646745686332481581),(775,13134590742770135670829),(778,1044961022195704019),(781,973128469445687188618243383332),(783,316944085854902398387172409352),(795,2535603289261842384427231020949533),(800,316950433490412298115232276505),(801,7969952822022951420050),(803,15369650278),(805,1153061708514181222),(812,2292187135104995111894308496736260),(814,125909316288644),(817,1337637815718813741),(818,50477265118855486146740269),(819,8412688192242478899332),(821,304567405619033304684401311766),(823,1017906985281282150),(825,29017319088586640263872516),(826,8892362092101781495972),(896,1711438235534458972),(907,871548476862227118161660485661),(944,213857293451268),(945,213862125879372),(946,216056316706820),(948,218255339962372),(949,14020102025498623320093),(951,217706389553168),(952,224852409729028),(953,224853215133712),(955,3481897),(956,216061149134924),(957,3547417),(962,22971287808256118655918084),(963,3219725),(965,213858098855952),(966,215507366297616),(968,220455168622608),(969,126033542186047456325828627),(971,129660319644891343849947155),(975,128452869835063674763231274),(976,846786653983331405525146026057),(978,3252503),(983,3449113),(984,2695449),(985,130306423800013),(987,8670987623278172209315),(989,3350811),(990,3416349),(992,1531948),(993,3547421),(994,124826092376219787239112746),(995,106115624018070),(1003,3449129),(1005,3547433),(1006,3186987),(1007,3219755),(1010,3416365),(1013,3547437),(1014,3481929),(1015,3481969),(1017,3383611),(1018,9445872501803569422468),(1022,3383639),(1023,3350847),(1024,6896306493930186499712769287430157),(1030,3547457),(1031,3187015),(1033,3252549),(1034,3006801),(1036,3252551),(1039,3449161),(1040,3514697),(1043,32039854976009906765799428),(1045,217710416576588),(1046,1441222253865017361),(1048,224307486343244),(1049,72845197015620544632070284),(1056,3449173),(1058,316950432973813390959104466969),(1060,139102919499972),(1063,15772459218),(1067,12544182333624384331796),(1071,85838345315541998721253396),(1075,2892105),(1076,3514721),(1080,3416421),(1081,3449189),(1082,3121509),(1093,1080961229026328735),(1094,70126147164364328548991108),(1096,911162558709686628011282538541),(1105,111225898279994892218925101),(1111,12101573072442572193817),(1118,102762974726248130400165907),(1124,11068532857726914764817),(1153,8449599696438547857609),(1154,871548476862213607912668135453),(1156,14020102025498824900667),(1157,1135036313546424476),(1159,3911115109376611991556),(1162,3416405),(1164,139103926198485),(1166,3481957),(1168,1697253593662491852804),(1170,2629929),(1172,125355869642899),(1173,3383655),(1175,3416445),(1180,3514709),(1181,7969822192894410432645),(1183,14020102025499227365405),(1184,120960776315027),(1185,2048741269480695399242868004691990),(1186,999917878962200774),(1188,15168397525),(1190,2596462902913688506184227795648582),(1191,15369281682),(1192,11806492730053185740825),(1197,3383679),(1198,871548476862227118711416299549),(1199,316951037953344634974037065776),(1200,3121521),(1202,2596457951153752739106110466359328),(1204,2596457949340068839245043879772192),(1206,115459056885783),(1209,118761551708229),(1210,963871486468358290),(1213,3911115109377417396240),(1214,61147084234342491280401618561539637278),(1217,1022595903215089097516572663890),(1218,119310501748822),(1219,309516445619203623138613297164),(1221,117108324352147),(1222,119310501748820),(1225,120960977666261),(1226,3023205),(1227,1153060608667246805),(1228,101165875511440),(1232,8560320698775009566884),(1233,871548476862218111511825719321),(1238,118761551593619),(1239,14020102026598940450861),(1242,140754468577477),(1246,841834289289466077568756719645),(1247,124809335472341),(1248,140200283406486),(1249,115457138711704185225273406),(1250,120960776331477),(1253,8707908163813708046537),(1256,14093889002891697963059),(1260,111225344855152483302383633),(1261,3172993119559591542788),(1264,132504104607902),(1265,1085496718383685828),(1266,95667780509840),(1269,9408979020804519690448),(1270,1053968221517553861),(1272,2535603292888878138209550868021273),(1273,8449599696438547857613),(1278,118209849376921),(1279,1085493419445952713),(1282,8560320698774203957381),(1287,84628386370167902952431636),(1288,84627943648310134124519444),(1291,118210252177561),(1292,1032472521720035148502118506532),(1295,89464347826472362784792581),(1296,10201079865),(1300,279801047940044852499776217108),(1301,96718788228421268019585049),(1302,118209849376915),(1307,1031448573240443021),(1308,316944084526696288284787867656),(1309,27203635112165480195047428),(1310,185270796533776),(1312,14020102025499227594853),(1314,2596457949340253378764817906139184),(1316,316950432235930115561029345305),(1317,309521886043754414385807376404),(1318,2804112281281264459785),(1319,96718677692073663105728537),(1322,37782916828106975730884644),(1324,109958210052197),(1327,1139532766214004890),(1328,990910129817403593),(1329,70729171052472615723876506),(1330,2596366326361438861457985946959880),(1332,14020097521899197440029),(1333,114852675792886372848066589),(1336,475164),(1338,131403183644834),(1339,633902075796053850299727372496),(1341,9445732885816805687392),(1343,911162558709718157058575507504),(1345,103370499912665271219429398),(1346,126035239624308497970798660),(1347,17114325136),(1348,12953575568),(1349,8560284664479895593158),(1350,116554742833239),(1352,77380144830936419401334960),(1353,828750302635253896),(1356,9298154428528259072029),(1359,26295833830209098598187012),(1363,38387305910397901178519568),(1365,1085495068914647213),(1367,999917878962077849),(1370,118210252177567),(1372,120406859235475),(1376,118210252177555),(1377,1031417784297619619),(1380,140203706269883),(1381,10920981438530484207641),(1384,21269940112270350409158223820442959880),(1387,129665005469205874371919904),(1394,8412688192243150422181),(1395,102762974748764479068282905),(1400,475180),(1401,15532987229573241765896),(1402,107598678076773038304280621),(1404,33853834064321745101848592),(1407,6085386449600359341903236829511696),(1408,693303849223123828823946371080),(1409,408356786708674301568382375699105685045252),(1410,94905178111042243969392659),(1412,141304359002208),(1413,141304223744096),(1414,115457138711701987275530287),(1416,262470491963612783758809481232),(1418,2072604),(1422,11806492703664504242223),(1423,96718788228419618752159769),(1424,8377477000597060416286307802914836),(1428,13134604257418583777315),(1430,139104127590618),(1432,89464347826476211075424264),(1433,1153060609002873052),(1435,15302557813),(1441,89464348029144242426421253),(1444,1062975419295498403),(1445,7261909810680061145035885890830374),(1446,1787984579886596114),(1454,314474553190503136026113212461),(1456,3726688208735562776580),(1457,12752191527),(1458,1153061708514549982),(1461,693273020434028447872634224648),(1464,77380144848958513820860591),(1465,13134604256868827963437),(1468,115154464377298079441371204),(1469,14056833363716612849684),(1471,15168397459),(1474,316950433490448341207177887789),(1475,4722929482856751865924),(1478,2535603290470878943056946906439748),(1479,881516070650809633275095195721),(1481,316950432235930107864447950873),(1483,38690238463182896901144621),(1484,3992279883542566323808570193092847555458965512),(1485,115154907193743536816980016),(1486,314474553190503139324984098864),(1487,1153061708111528111),(1488,124809067012292),(1490,108858161438793),(1491,3911101602428839280644),(1495,84628054252200188375670789),(1499,126035128867282862048190532),(1502,3023169),(1503,96718788372538105765756959),(1504,9887797121270665052173),(1506,316950432973853925004884025369),(1507,8707908163813372436644),(1508,15168364757),(1509,19275996696640531701791573239889805380),(1510,2393611563733162676467502080901140),(1513,911162558709727164258098479149),(1514,13577312605487772540993),(1515,886400735498763035597200875593),(1520,7969880750134456926341),(1522,103367511432038939215175750),(1523,1026942225304035460),(1526,11611185298),(1529,871548477895258300936769216537),(1532,38387564236874176417480720),(1533,846786653651262990050518097945),(1534,14020097521899197571180),(1535,32040113316027771239383056),(1536,11806492721257092939793),(1538,14020102025498824761373),(1541,21270224100671354205007912149505785888),(1545,14020102025498824892461),(1548,886468435086375507653118468134),(1553,3763342978062366261264),(1554,25390246441303525124358148),(1555,58492968715569064226871214046093844549),(1559,1032480683002407275170045272084),(1560,84628386370167903153758228),(1561,139104396091610),(1562,13134550210374361849861),(1563,2596457951153752739106110197465117),(1568,10330613570577740537876),(1570,869295894830407824),(1571,107598678099293235598630948),(1573,140203907358895),(1574,316950433490322225022971912217),(1578,118759605084310),(1580,128657693253789),(1582,1017933376916193426),(1583,309521886043736399437541646361),(1585,12349391007),(1587,871548476862218111511356252177),(1588,122060220711059),(1589,2072620),(1590,8376949639954340848587941804990509),(1591,1878071421747167324),(1592,15975497418159247638564),(1593,968380035106193552),(1594,141300197687446),(1595,841834289289466077568756686868),(1596,14160674900),(1600,1031443076219551945),(1601,109961968427140),(1605,1144036915731415198),(1609,1067482317055287450),(1610,132507057733676),(1612,309521886338924840862033125405),(1613,3173047162755119988752),(1615,2535603290470878943056946906439753),(1616,2535603289261842402443279603408941),(1617,38690238463181244076498956),(1620,141295700803680),(1624,138554573095021),(1626,13134644792563807723525),(1627,309517654397525855718364020768),(1630,102762974757775526815367188),(1632,101166211080339),(1633,1343641),(1635,21270183535850635891957489159732084809),(1636,408558902427618690947214475272),(1637,117112149655684),(1638,125908377297061),(1641,316950432973831394361155649568),(1642,1026932878649893029),(1645,1031445275444158665),(1646,747653619948109896),(1647,109957136162841),(1649,1603346895869878317),(1650,107598678099293235464388644),(1652,70125667490469417988964485),(1653,128657827537100),(1654,2596428233035879711153174564175901),(1658,96718234970215894076465177),(1660,101159297933335),(1661,720662262377971805),(1663,990910679573143685),(1668,633898146455031147735266369681),(1669,15369650339),(1672,15168364691),(1676,131950053400673),(1679,131950053400641),(1681,968378385838653572),(1682,2596457951153752811172501671182384),(1684,905319193217540233),(1686,1031444175731179717),(1689,9445818464107210014865),(1690,972894631594893445),(1692,6789108968389319205000),(1693,118761685713049),(1695,1153061708313092311),(1696,132507057823962),(1698,77380144848956864553558161),(1700,140200081875097),(1702,8560226109437932511365),(1706,125357748953229),(1714,72846230213461798211363014),(1716,1603350193733673005),(1718,13422633063),(1719,14497276057),(1727,9335106469518751998149),(1729,1031443076219437221),(1734,1343545),(1735,89464237222583958942097416),(1736,13134604257418516668461),(1739,360476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2465525 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77233bc2b1052d 0x270233dca2d0602 0x247415d467d8176 0x14e215dc8430d92) (w 0x16ba340c3eb0992 0x1a0e1ef85770bfe 0x14e4299807517fd 0x1a1e1bb83e280eb)) (q (w 0x272a345c6450a49 0xf845e346938c66 0x124624888f28d2b 0x23ca354c75511e5) (w 0x139c47946b98eae 0x124e24988f289cf 0x23ca2a3c54711e5 0x14ec47946bb8eb6))) (q (q (w 0x6160c288f28a77 0x23ca0c1c18311e5 0x1d4447944e989d2 0x13ae27588f28d8f) (w 0x23ca276c4ed11e5 0x101447944e589ca 0x146e28d88f2880b 0x23ca28bc51711e5)) (q (w 0x147c47945198a32 0x147628e88f28a3f 0x23ca29ec53d11e5 0x102c479453f8a7e) (w 0x103620688f28817 0x23ca208c41111e5 0x152c479454f8a9e 0x125e24b88f28a97)))) (q (q (q (w 0x23ca245c48b11e5 0x1214479448d891a 0x150e2a188f2890b 0x23ca0c5c18b11e5) (w 0x136c47945498a92 0x15362a688f289b7 0x23ca26ec4dd11e5 0x145447944df89be)) (q (w 0x5fe0bf88f28a2b 0x23ca0bec17d11e5 0x634479417982f2 0x6260c488f2831b) (w 0x23ca2aec55d11e5 0x155c47945538aa6 0x15562aa88f28aaf 0x149a2adc55b11e5))) (q (q (w 0x14b429445278a5a 0x104e29684128a53 0x1272365c52d0ebd 0x14b427b449d8a5a) (w 0x13e629684f889ef 0x12620c8c52d0321 0x125467f44998a5a 0x33e02f80ce8a5b)) (q (w 0x50a0dac7350369 0x123c05e41438806 0x1b363a38890817b 0x1e8211dc5d90475) (w 0xab419046d58dca 0x1be1dc806e8643 0x33b2153c6db054d 0x177408a43b98e8e))))) (q (q (q (q (w 0xbe156802e822b 0x4da128c6db04a1 0x1bcc0c941378de6 0x8e639a82388327) (w 0x177624b818b0ab9 0x18c4f084c30d65 0x15740a2818d0ddf 0x146c55746f18aa6)) (q (w 0x1bf628d8b648deb 0x21e2ab80870aa5 0x1c1621e83c51395 0x154a389c49103c5) (w 0x2a4238dc40509ca 0x15740a784db13c2 0x102c15b818b01ce 0x15c41d683a68e3b))) (q (q (w 0x102c248851506ee 0x1c860d88d8c8e3f 0x18c694840d075d 0xe9a39cc48f0a3a) (w 0x156a39ec3770916 0x1b6239fc40d031a 0x12b436c44b18962 0x1d46030888a8e9b)) (q (w 0x1f1c3aac0bb0b19 0x1d6e202855c8eaf 0x20aa0d1c1a303b9 0xb2a3aec3551026) (w 0xe6a165c35f0d26 0x27c08e439b88a6 0x10e438f469381e6 0x1196210837708ca)))) (q (q (q (w 0x1c7e21184db1205 0x1aec0c6817f0ddd 0xebc545801c8ddf 0xddc377873d0aba) (w 0x1cf620584390916 0x1d7e15b8ae5052d 0x39a3b3c6ed0489 0x2a2450b476d856e)) (q (w 0x76c39c47758076 0x304277837708d6 0x1c8c357446b892e 0x153c2f944ef8d6a) (w 0x634031454f8822 0x122c2a9473982fe 0x1e0e1768bbe8f03 0xc5e26183dd062d))) (q (q (w 0x243a3c4c3db09f5 0xcaa3c7c0f301ea 0x1c542524795977a 0x1e1412b878f0982) (w 0x2c3400a813717f2 0x2e7436886cf00d6 0x2dcc594823d0b0e 0x2e145cb8ca319c6)) (q (w 0x18740dc82710bbe 0x256c3f986e70e6a 0x1e16275870c84af 0xf662ab83d90ab5) (w 0x156a3ccc255173d 0xefa28ec17f0a3a 0x149a3cdc4dd09d6 0x180a2acc6030ab2)))))) (q (q (q (q (q (w 0x30c150479d8a2e 0x249411240c38606 0x16841eb86aa8543 0x161c33986968f43) (w 0x1c32339c7ef123a 0x33c4cc47a389ce 0x1c02067c3230182 0x1aec2a747a78c4a)) (q (w 0x6ee0dd8a1e8a9f 0x30d23d4c17b01d9 0x1eae0558353197a 0xd023dac74114fd) (w 0x2c423dcc6bb0316 0xf142d147bf840a 0x1f2e20586aa8f93 0x15723e6c6ef14f5))) (q (q (w 0x1f4624887cf8816 0x29ec2ab840b0935 0x40621281008937 0x9a613982690edd) (w 0x1572139c2e30e19 0x10342ad42e3881a 0x5f403147d98312 0x1cd447f417d8312)) (q (w 0x134c10547e19202 0x1f8e25385268417 0x23a23f3c6bb11f5 0x124c07647e9930a) (w 0x123437a47f78316 0x1fee208808a8deb 0xb0a075c18901d5 0xcb240bc6d10d92)))) (q (q (q (w 0xcb636e874516f2 0x208e07a80f112f5 0x1874623899503d1 0xacc6a480cc9053) (w 0x20ee1598c54905f 0x97c0318d2901d5 0x123469d40eb853e 0xde4213425f8566)) (q (w 0x17a41ee8439107f 0x3b4041855c8bd3 0xe5e1f48396909b 0x2712429c4b10965) (w 0x51c2594855890a 0x21662ba86d8828f 0x217623a862518bd 0x151e2a385490681))) (q (q (w 0x152635d87390681 0x21ae1d8848706f9 0xb1c11581130e05 0x21cc3f987eb117e) (w 0x1b6c2c2886f10f2 0x21cc12b487b8dda 0x22e446288bf0fd6 0x15120dac6db036a)) (q (w 0x95e20b84710a0a 0x14422a2c1510fc5 0x117436a8779016a 0x107623d8371083a) (w 0x13644a2814f0a51 0x125c07544d986ee 0x1c4c1be8d6481d7 0x1a1a288c40b0922))))) (q (q (q (q (w 0x14a60ec84450872 0xb92080c1010899 0x112a003c0070ade 0x1e8c00385c70b2a) (w 0x1e36c84e71612 0x32404b806114c5 0xb9636384f4812f 0x136227ac5ad17a9)) (q (w 0x190a26cc421090e 0x18a2cac4211582 0x1bac41541418282 0xf7439845ad8dd2) (w 0x61c143808a8c87 0x1cac0a885268dd7 0x169c1cf864e90ff 0x109a443c3c50b4a))) (q (q (w 0x124438f46078c0e 0x1bf636386fc8e3f 0x52e257814b0a4d 0x12be15b803b0f51) (w 0x1a5a3d4c4cd1345 0x143c41f469787ee 0x2b0a444c44503b2 0xde41ce81d90c0e)) (q (w 0x27b41af83670016 0x108c4a785a30b4e 0x181e36b8421084a 0x3a60738c8301d1) (w 0x1e3a044c0890825 0x104e37982c300d2 0x21fe338887f16c9 0x5ce0af81730f19)))) (q (q (q (w 0x128629c84a10a6d 0x101a29bc4851289 0x85653a821504b2 0x1dc641881970ee1) (w 0x11f426281b903f1 0x10ca0fcc7370dce 0x954395488b88e2 0x25a212ac6790d66)) (q (w 0x331a448c4cd02d6 0x105c1a484330576 0x198c6c742bb88e6 0xa0e14188e08cc7) (w 0x9ac0e882a11639 0x131436e86fa8543 0x15dc2ff83de8df7 0x1a0e1e28682912f))) (q (q (w 0x156a187c30f0e61 0x159c2fe489982fa 0x5c413c83588acf 0x1c021acc483055a) (w 0x17f631082f512c2 0x2a44ec27116b9 0x6fc4df48a5888a 0x189438148ab890e)) (q (w 0xefa456c6db0dce 0x11e461b48b188a6 0x1b9c39b81650a0a 0x177620585dc9167) (w 0x1cdc28284711299 0x1aba45ac4170dce 0x35fc2e248b7850e 0x156a2b1c5631666))))))) (q (q (q (q (q (q (w 0x125c37785dd094e 0x1d4c2c045c58816 0x1234210875e8b03 0xe42de800a8ebf) (w 0x23bc19180c1017a 0x13c418540bd91d2 0x2266205889889e3 0x22ee207803b0761)) (q (w 0x238236ac7fd0da9 0xe14470463d8c7a 0x72421e8a04870b 0x7160e288e0918f) (w 0x1e82204c40911c1 0x1e861cf863b8c76 0x1bbe20584390ddd 0x228a466c3cd0e99))) (q (q (w 0x9c45e948a38c3a 0x1fd61ae87f4919f 0x1ad2039c2b700e5 0x2382468c40b0bda) (w 0x2f8407442d985b2 0x254428845c81d3 0xa4c079809f083e 0x11762ba87b6883f)) (q (w 0x10c23dbc42d10b1 0x2dec381443184c6 0x23d60168b3091e7 0x2382118c23111c1) (w 0x18c44704237846e 0xb9e10f82e68c63 0x238210dc21f0435 0x87c10c46498c92)))) (q (q (q (w 0x85e10f82168433 0xa22146c21f0519 0x87c0e54289843e 0x193610f864c8397) (w 0x2382328c21f0ca1 0x87c32746358c6a 0x84610888e08c9f 0x238202cc21f00b1)) (q (w 0x9fc4704285850a 0x23e655588e084ff 0x2382145c21f0515 0x2fb4470405580aa) (w 0x8be10f822e9207 0x2382038c07111c1 0x87c494445d88ba 0x4a610f8128920f))) (q (q (w 0x23820d3c21f034d 0x162447045c38b86 0x84e10988e08b13 0x23823a8c21f0ea1) (w 0x88447041c7838e 0x221e10f88868443 0x25a0a4c21f0291 0x87c10a4097843e)) (q (w 0x87e4838296842b 0xffe05a834707fd 0x142080c101088d 0x10da028c6db04f2) (w 0x1fc2470c41b0146 0x84430440038006 0xef443f42118aea 0x21fe2ed8bd68fe3))))) (q (q (q (q (w 0x13c64cb84f1077d 0x1ac1fe81931479 0x31423441938242 0x236202808c88d3) (w 0x1e3402682050ef1 0x8b411382ed05d6 0xc94486c8c9080b 0x352488c80d0fd6)) (q (w 0x2a2206ac0b3013e 0x189415349138116 0x21d467249178372 0x246e36d86191482) (w 0x27f22eec6bb0bb9 0xacc417801101d6 0x247e1598a92923b 0xc3a491c2e90a91))) (q (q (w 0x2c243d1430f80ca 0x12be02f84ae924b 0x1ca493cd830ced 0x1ce1af8495135a) (w 0x83a494c5e30f69 0x1e2c04f84bb02ae 0x2044612875d0fba 0xd54126819d0bf6)) (q (w 0x48c46782271192 0x1b345a1823d0b0e 0x3c0dc85df0c3a 0x201443887e50f7a) (w 0x20243f788070fae 0x9c4156874703aa 0x1d765de87b48977 0x1ed624886ef0f9d)))) (q (q (q (w 0xe261a184770711 0x24a23dec3f30bf9 0x237a3eec2710c42 0x152c35944e989d2) (w 0x1574645855a9253 0x60e0c188de925b 0x2402067c775019d 0x102c17247758f3a)) (q (w 0x2edc431895c85cb 0x24ce4f087b89263 0x72067c267019d 0x761d383af0fea) (w 0x99e21084871901 0xc466408ccd0621 0xe9e26182871889 0x1502261c3710bdd))) (q (q (w 0x447244af895e 0x18bc29e830a8bdf 0x24d6317830a8feb 0x1cac0d380090f6d) (w 0x88449286fd077a 0x1ae4338862f0fea 0x3c47241a78a3e 0x23b466187b791ba)) (q (w 0x11041d48be70046 0xfbc304837d0ada 0x20449a853b034e 0x1ac43cc89e100c6) (w 0x1ae428f87f513d6 0x18bc49286710dfa 0x69e35c86710e52 0x23b42488423000d)))))) (q (q (q (q (q (w 0x180c0d3863f077e 0x13c447640078d72 0x1e0d386b9000e 0x23740c4879b14f5) (w 0x1ae40d38007001e 0x1ae439688e5150e 0x1c20881d2800f 0x14ec18540078d72)) (q (w 0x1c28b8c33000e 0x137404381d2800f 0x1c35c8c330a2e 0x1c26e830a800f) (w 0x74c0d383be83a7 0x69c275830a834f 0x208a003c2dd000e 0x69e16082c303fe))) (q (q (w 0x74e39c854b16e1 0xa8c15281db0281 0xb0616e85ee8283 0x1e003830b9202) (w 0x1e021f7c205121d 0x17bc65444dd8a2a 0x15ca275c6890d76 0x662278c0090192)) (q (w 0x76c20341998ad2 0x15ce27289f28ad3 0xefa257c495095d 0xe6c1e289ff0b8a) (w 0x22da2e2c6bb0816 0x31446b463f881e 0x10ac258809d0176 0x1bf6062809c8d73)))) (q (q (q (w 0x1e0647d85e311d1 0x1e662ed85d911cd 0x1fd647485e111ed 0x208e6a083c51291) (w 0x8b4113804d0f7d 0x1fd46b688228f7f 0x7046658646916f 0x22dc2d783670f92)) (q (w 0x1fd445bcd6d0b9e 0x18d631a81c691af 0x2fca46bc8d70f01 0x22ac5e448e788f2) (w 0xf1466686d89157 0x23ec2ef88f709e6 0x208c382492591ae 0x22cc53088ee9047))) (q (q (w 0x24d646e82db11be 0x138c47788b311bd 0x108c46e8935037e 0x249441188f70db6) (w 0xc2c47f890111ae 0x237a0dfc0cd11ca 0x1b6c45984e385b6 0x24de16788e2926b)) (q (w 0x23bc47f893511ed 0x237441181bf09b2 0x235c06688e5124a 0x2394257830b1202) (w 0x23da0dfc8d7019a 0x78e47d85df03c6 0xc0c0a782b10549 0x1bbc496855b0617))))) (q (q (q (q (w 0x239449284650d76 0x235c0df8491019a 0x1ed635d87b489b3 0x124426c840b03c5) (w 0x26820dfc8d7037e 0x260a0f1c56f0382 0x1af443082e90562 0x5944598bf31816)) (q (w 0x1cdc23c85050dce 0x208e62c88de89b3 0x185422584b509b2 0xdf44778511041a) (w 0xb7446e88ff04ce 0xd7c4f186e100e6 0x144643583aa89b3 0x176447b84d911f5))) (q (q (w 0x235c47281bf0baa 0x6fe06689010b9e 0x237226cc40f1a89 0x156c4208497008e) (w 0x35043818519117e 0x134c20586dd0c16 0xd8413080b08a33 0x278446886b30c5a)) (q (w 0x102c35d817f0e72 0x122c28a855a86c3 0x237424b892c8a2b 0x145447780470a32) (w 0x350438188bf1082 0x240437386dd0c16 0xaa228cc4d30816 0x242c53d814f02a2)))) (q (q (q (w 0x160c4f082810346 0x14644688a770b46 0x1aec16e88ff0216 0x138c47683610816) (w 0xba415883408553 0xd8635686530e32 0xa040ee833918c5 0x22e44ad836113c2)) (q (w 0x1b9c36e86e114d2 0x7ac16e88ff0e6e 0x23ba19cc90109c6 0xcd41b0c1391582) (w 0xaa447683390676 0x239416e88ff037e 0x24042ec88fb019a 0xd8219cc5cf0592))) (q (q (w 0xb2419c8337067a 0x173c0df82a911da 0x33447282dd11fe 0xce648085d911f6) (w 0x1b3c0358c6d15f1 0x3134177812110ae 0x237c4718165014e 0x22e426282db059e)) (q (w 0x22fc42088c50f86 0x1b9c37d88c310d2 0x33a177c47f0e6e 0x23bc17788dd056e) (w 0x18f46a0849f0272 0x23fc15483390c16 0x173c47688fb05ba 0x2404370837f037e)))))))) (q (q (q (q (q (q (q (w 0x33e06685d911ca 0x22e4298868d0df5 0x11c4282825710c2 0x1314373873b0b9e) (w 0x169434e8d4c84af 0xddc1b186830b5e 0x2a154c3c50afe 0xddc2c582a91a22)) (q (w 0x2dfc1df42a9878a 0x173c1e289ff0b9a 0xce616d84fa85df 0xac463a433b94f6) (w 0x23fc12b87390676 0x23b406688e51202 0x1b6404c88fb037e 0x2a240a980628677))) (q (q (w 0x1b6404c833b081a 0x23b447f82570e72 0x239448088fb037e 0xac46224099819a) (w 0x26604c852b00ba 0xef436c809b05ba 0xbbc341857706b6 0x23941e283e303b6)) (q (w 0xaa447781bf019a 0x262177c5cf019e 0x23bc0df86d90136 0x173c15480cd11ca) (w 0x101a04cc0cf078a 0x26204dc1db08a2 0x26c06688e505ba 0x173c06783c5077e)))) (q (q (q (w 0x62c24b819a8133 0xb6c46f864111ba 0x182c37382570562 0x1a2c29288ff0fc2) (w 0x23941e289010132 0x23bc0df88ed019a 0x23ec2e780cf0552 0x26606783c516fe)) (q (w 0x18fc1cd833f1889 0x114c04d83910d5e 0x27fc6a083bf0b5e 0xbbc04c8b7f078a) (w 0x33c06688e5078a 0x222418d40998b9e 0xefc3e485af08a6 0x22d43e6409b9a82))) (q (q (w 0x2c28786530d36 0x18e447f83630722 0x95e4a785a48337 0x12a425682c90336) (w 0x23bc476809b0c8e 0x281204dc3c513fe 0xd4434e800b1a9a 0xdd404d83df0b16)) (q (w 0x1a242f28885101e 0xdfc2bc81bf1202 0xaa406688e5078a 0x26e04c85cf019e) (w 0x13c20cdcac30015 0xc04030805f0a82 0x1a1418080b085df 0x33447284d70bfe))))) (q (q (q (q (w 0x33c1e2809b112e 0x231c005433b8b9e 0x33c1e2833b0a1a 0x6aa19dc0990b9e) (w 0x14341778685077a 0x1f242d7831b0b16 0x26404d833b0552 0x33447281bf0b9e)) (q (w 0x253c0cd4099819e 0x35042588ab88137 0x20c3e383370d6a 0xa1c4a7891f0176) (w 0x2dc2a0888d030e 0x1bf447740cf878a 0x350462f84b10856 0xe9c35a419b8c16))) (q (q (w 0x16bc1eb83c50f42 0x1241a18b930e66 0x19dc4a7819b0b5e 0x23a424082b1078a) (w 0x238c06788dd11da 0x1b9c16d82cf11be 0x33447289010b9e 0x2646b681bf0f02)) (q (w 0x1d6415e85c0819f 0x6fc2e780cf11fe 0x1e0406688e51ada 0x104435a40998132) (w 0x236a067ca890666 0x237a0cdc8d90bbe 0x23bc16d82d910ba 0x1aec003873d11fe)))) (q (q (q (w 0x23b406688e50fea 0x177c47d85d5037e 0x238c379809911ee 0xb7c47f42a99202) (w 0xb6e26384c511be 0x64a16fc2dd11fd 0x256c3e18bc50a12 0x15ec1a789650fe6)) (q (w 0x22e446286d30d8a 0x29245c98165014e 0x1cdc23f86f314d6 0xaa416d82df09c6) (w 0x1fd41bf890111c6 0x2cdc47680cd11ca 0x26447b85df037e 0xaa616788e48327))) (q (q (w 0x64a16dc6bb0e79 0x35ba0c9c0cd0552 0xaa609c88ef0fd2 0xa1c41980210755) (w 0x150420781870076 0x17543fa81bf0b9e 0x177c47d819311ba 0x334472809911ee)) (q (w 0x24b40a780e68043 0x1bbc20584970ab6 0x841bb88ef0272 0x23b43fa890105be) (w 0x177c47d85d5037e 0x237415b809911ee 0x8606688e50326 0x1fd41bf82a91201)))))) (q (q (q (q (q (w 0x64c46e81bf11da 0x843ac88ff09d6 0x177c47d80cd11ca 0x2a010c09911ee) (w 0x23dc1e288c704b6 0xef40d585008133 0x7ac2d2835b0c9e 0x1cc16c80990382)) (q (w 0xf1437c80210b9e 0x26647d85df11ee 0xb9a066c1c1052d 0x2c14b81c50cfa) (w 0x42c37c8021019a 0x177c47b83c5118e 0x26615988fb0132 0x8404c83dd0a1d))) (q (q (w 0x16cc18d88ba8327 0x20ec1598cc30176 0x8404c8193131a 0x2ec41d41ab8b9e) (w 0x2be20dfc35d0016 0x59c27e82a9861e 0x22fc4ae85390426 0xcb4420886311c6)) (q (w 0x5ac2198a85170e 0x1c3c3998ca9151a 0x1b7421783dd0d12 0x84e20b85f509a6) (w 0x192c35980850ab9 0x23bc1c882130fe2 0x1e241df85710a02 0xf7408586f906fe)))) (q (q (q (w 0x16044728343085e 0x13f454689308427 0x180c3a288ef0c16 0xf743ce8d3f0bee) (w 0xbbe47284d3085e 0x13f437483c70551 0x257429c893f0e02 0x210443188e3117e)) (q (w 0x2a342198a85065a 0x134c36e842f082e 0x14842e442a982d6 0x1ccc65482a911de) (w 0x6fc109849f05de 0x1c3c1a1858111ca 0x6fe1ee868906fe 0xb341b782590831))) (q (q (w 0x1bb43fe88e317ca 0x259403188610d82 0x52c392852312ba 0x1ccc26986dd09fa) (w 0x2a1c321421382d6 0x32a4546821304b3 0xf74344870f0b9e 0x84e4778021085e)) (q (w 0x147c13f82550511 0xc642ac82e50816 0x9542a088e484ab 0x149c41788e484ab) (w 0x1c3c12a8ca90ea6 0xacc2d942558d12 0x6ac0df88bb05cb 0x8404c85cf0326))))) (q (q (q (q (w 0xa3c30585f68327 0x16041df88e50426 0xeac1f4840f0806 0x841ee85cf0a02) (w 0x5ac3a28cd2837f 0xa1c39588e505d2 0x1664132860b05ca 0xbea177c3dd0d66)) (q (w 0x241409e82470f7e 0x21a4195822712ba 0x230c0f6880d0fd6 0x1c3c3808969118a) (w 0x5ac26986dd0042 0x18942d788f683db 0x994352828503da 0x1d4c47287330b9e))) (q (q (w 0xcaa0f6c0650042 0x824135879f049e 0x1da43c583570aca 0x1ba441c88351026) (w 0x2ac2838af907fa 0x23844ae89050786 0x21044348433086e 0x22fc46088c3101a)) (q (w 0x182c380828f118a 0x173c03281ed0d5e 0x134c36e83dd0d12 0x23940b58733082e) (w 0xbbc17280210ea6 0xdfc2e783990726 0x6ac26980210132 0x64c24b898508de)))) (q (q (q (w 0x84c12a825883db 0x64c24781ab0b9e 0x8404c858111ca 0x1d145c382a88413) (w 0xec10482ee8427 0x84c1a181bf0746 0x125c0f6858111ca 0x64c2378985091e)) (q (w 0x1a241ee81ab09a6 0xdfc01085cf0132 0x2b2458188e28133 0xdbc22c84fd09fe) (w 0xeac13687fd0fd6 0x103c02a88b9118a 0xd3c47d870107ba 0x177c2bd83530afa))) (q (q (w 0x11bc46f80210b9e 0x26342628985082e 0x1941a184970e8a 0xf1412b40558076) (w 0x38c057805511ee 0x3742d9803b123e 0x237c01085cf0566 0xd5a02ac3430132)) (q (w 0x64e21984370156 0x48408f80a301f5 0x14e428383fd00d6 0x21043e1886512ba) (w 0x1eec41b8193108e 0x59c40988310ef2 0x301412e8c130122 0x1d1426286dd082e))))))) (q (q (q (q (q (q (w 0x1c84113409182d6 0x9a430b82031122 0x204440987630ec2 0x2ac28383c306ae) (w 0x23844ae8539120a 0x21044348433086e 0x231445f88c30fd6 0x105c3a2816b0122)) (q (w 0x24615c84c50dba 0x14c375805511c9 0xec207891f0016 0x237c15980dd0b66) (w 0x23ec1ee88890132 0x35a457a8ce50042 0x21cc312848f0372 0x125c26288410866))) (q (q (w 0x1b744c2841708de 0xec69c4055931a 0x96c05d85b305ce 0x2404661894f05c2) (w 0x1be402a813911ee 0x1561598497131a 0x2ae47b81c51985 0xc5c21c840f0d5d)) (q (w 0x246c15285b311f6 0x24043a2882f05c2 0x240c09c88e50176 0xb6411b81b10462) (w 0xacc47186ed1986 0x263424b80550156 0x330c170890280ab 0xec0c480ec81bb)))) (q (q (q (w 0xf74110403b892e 0x2e3430c8cb11952 0x23b4041834909a6 0x124c48f87f511d2) (w 0x2ac2bc81890076 0x239441782371b2e 0x23fc3e088e30dda 0x17bc48085b318d6)) (q (w 0x20ec23782b305b2 0x37466189030176 0x1b6421284988107 0x10e426883cf18d2) (w 0x9e41f488fb09de 0x2034434832b0a72 0x133446288c309fa 0x1d140b58a6b1932))) (q (q (w 0xa9423782e90106 0x330448086ed1076 0x17bc47288e30176 0x1f041188903046e) (w 0x3746cb8cc305b2 0x23fc15980ab0db6 0x3042f4408398d6 0x2ae22285bd03b2)) (q (w 0x37635a844107b9 0x240465484110442 0x1fd207dc8fb00ba 0x325204cc5d50132) (w 0x240447d8ca90f3a 0x124c26d844682cf 0x4540ea41938846 0x1aaa0d5c26d0e8e))))) (q (q (q (q (w 0x37435840898112 0xafc402832681bb 0x101419241bf84da 0xa9c40381630982) (w 0x1f543eb88df0fca 0xcc4768d8f00fa 0x9b42f78901001e 0xda0f6c8e50c4a)) (q (w 0x624055800b003e 0x238c0f688dd0566 0x23dc48181b10466 0x13ac2f78901129e) (w 0xf94045403780ca 0x19c446e83bf0312 0x198c35980270066 0x37409480370882))) (q (q (w 0x17bc48088e511d2 0x253c47b87f51206 0x13a01bc4eb0df2 0x46444983d10f0e) (w 0x8141928669048a 0x21fc113822d0dda 0x20343f588e305d2 0xa8c47785b11256)) (q (w 0x21e40e8802b0142 0x198c0d186f510de 0xdec6b485610352 0x240413688e90362) (w 0x19447286250bde 0x33ec46f404f80be 0x124c47686371942 0x42437680ed08de)))) (q (q (q (w 0x13c119879d11c6 0x104401b807b0102 0x1fd4474868909d6 0x17bc480894f11ee) (w 0x624159805d1206 0x13e3ea8076806f 0x347c15f8115064e 0x6fa03bc26d11f6)) (q (w 0xdc3a282bf009e 0x23a40d882b300ee 0x2394481826d0fea 0x347a01bc94f11ee) (w 0x1f5415f87330466 0x7b43318d8f11c6 0x19401b88dd0066 0x23dc3fa88e90362))) (q (q (w 0x240c2f78901129e 0x8cc471403791ca 0x23243998d1f03da 0x1f5446f87e5057e) (w 0x23b43318d8f00fa 0x17bc480800f0066 0x16ca027c8e50c4a 0x237415982a30cca)) (q (w 0x6c401b8a87009e 0x240c13687f511d2 0x24044a788f711ca 0x1fd416940378bde) (w 0x1314376857911d2 0x8141498b0480ef 0x1ee3b7897b0ed2 0x2ca40d081e5044d)))))) (q (q (q (q (q (w 0x6e42b282010522 0x28628d890080fb 0xefc03786d70ae5 0x12441af85ed13c6) (w 0xed4315406f8e3e 0x1b1c48040ab8766 0x3640478c9a81bb 0x2bfa084c0331862)) (q (w 0x5cc4bd8787040a 0xcbc0af8c01163a 0x9f43c1897b0c22 0x9d419382eb03aa) (w 0x23e41af8d6c822b 0xc4208cc5cf0b12 0x193a0b9c42f131a 0x332c3d982cb109e))) (q (q (w 0xf144638705038a 0x1e042ec84f303c6 0x253a0c4c5cf11f6 0xe0a0d0c67516fe) (w 0x19401e41a98662 0x16a46a683ab15f2 0x185c31483e909fe 0x1c0429c85330c16)) (q (w 0x2014405892f10d2 0x7460b8816d0e8a 0xf41df84030a21 0x7242cb84d9058a) (w 0x312c1af856d078a 0x129c0d441d58ea6 0x75434a8297077e 0x246447f81d111ca)))) (q (q (q (w 0xdf4225846f096a 0x1bc1af8c8111de 0x15b42ed8d6d04ce 0x842e786d7078a) (w 0x62408c868911ba 0xbdc0d08d408233 0x15445e483788343 0x62408c81a11ada)) (q (w 0x5cc45b40218042 0x862e781890042 0x46605381650241 0x177c5658b430ce5) (w 0x20b43bb82790642 0x5ce26d83be8243 0xefa0c4c5171201 0xbb417841a189ca))) (q (q (w 0x746249844c8353 0x20fa0e1c6330385 0x1c020eac3c50e26 0x15b431a41e5896a) (w 0x80e665844683db 0x2a200bc6dd002d 0xe7c1cd40a98902 0x84e24b87d88413)) (q (w 0x2542118c3c5118d 0x1b7c63b42338e86 0x93e21e846a846f 0x2262075c29901d5) (w 0x177c4674255892e 0x9662ef88a284af 0x21fa12dc6df1379 0x119416d42698dca))))) (q (q (q (q (w 0x466263811884fb 0x317a142c47d1431 0x2cc20f428f88ea 0xa9e36f82ba8523) (w 0x130a154c5d91139 0x1aec3e642b98dca 0x33e19b80ce8577 0x8d211cc6e10471)) (q (w 0x1b742f542358dba 0xb2e36f87aa858b 0xa82169c5d11051 0x1d0c02842a1855a) (w 0xb6e36f8bca80a3 0x21ea172c4950e39 0xad405e42ef8c4a 0xbc6372841c817b))) (q (q (w 0x2402084c4830211 0x1d2c48042f78e9e 0xc3e3a9890085f7 0x2402186c30d1201) (w 0x1c8c48043118e4e 0xc861ee8900862f 0x2402196c6711201 0x1c94480433b8cf2)) (q (w 0xc161828900867b 0x240217fc2ff1201 0x1484480433f8946 0xc5618a890086a3) (w 0x2402189c3131201 0xc244804307860e 0xd6e33f89008613 0x24021aec46d1201)))) (q (q (q (w 0x147c48043618d52 0xdd6397890086c7 0x24021c1c72b1201 0x1ca448043918e5a) (w 0xe6639889008727 0x1a121cdc70f0a55 0x1c3c1db43a38e1e 0x3fe07f88de874f)) (q (w 0x237a093c12711bd 0x14c46f41818302 0x5de0bb88de80a7 0x237a1d5c4df11bd) (w 0x61446f43b389da 0x5e60bc88de830b 0x40a095c12b11bd 0x42c08341038216))) (q (q (w 0x4160858104820f 0x63a02cc10b00b1 0x42c27c418f8216 0xede08584f6876b) (w 0xb9a0c8c10b0321 0x18c4110410b8216 0x24ac0ef82f08443 0xe420efc3710ffa)) (q (w 0xde2173c3930862 0xd741c984270142 0xe407642f18796 0xf1e20b888a8787) (w 0x12040198b6b1421 0xf4618683988797 0xb9a1ebc30d0705 0x136c4c943dd8312))))))))) (q (q (q (q (q (q (q (q (w 0xdc423d838a87c7 0x101621c87ca8807 0x108424280a108cd 0x81e21c82068833) (w 0x9ce27082731091 0xe7c15e84530111 0x22600385630c72 0x122406080e90891)) (q (w 0x30621788ef18f2 0x132c026834707a9 0x9bc0b440e98c4e 0x53c0a341698062) (w 0x2374373828e828f 0xec2137c8ff11de 0x69a15ec40b0872 0x161c1a386a31246))) (q (q (w 0x1fd447485cd14aa 0x232415e81db06f2 0x21cc14b801b12ea 0x110c21287f30fd6) (w 0x231445f843f1996 0x1b645e488891172 0x238c37682450e06 0x6e415688e5059e)) (q (w 0x23fc47b88dd0db6 0x182c25a800709d2 0x17fc31685f50556 0x23921d8c6010c62) (w 0x237415683d589c6 0x1c1df83b11532 0xc141c843b187c2 0x10441d386b2883b)))) (q (q (q (w 0x107e54483010666 0x278413089290681 0x107c0588ab503ba 0x342c36c83c50b1e) (w 0x107416c826f0252 0x13ac47682ad11ca 0x12a426d83ab11ba 0x1c1d883bd094e)) (q (w 0x2a621d8c2ab0c16 0x54c24981270956 0x9142a041278ab6 0xd8c6a086e711ee) (w 0x1a9c05f8127094e 0x1ee44998283050e 0x1c47f83e1096a 0xe6a093c4eb0316))) (q (q (w 0xc0c253853b1a76 0xaba215c127060a 0x1a41d580a30006 0x23dc00c863d1a82) (w 0x21044398b8f0866 0x292c45c88bf0fe6 0x23bc36e84170e06 0x11bc249848d11da)) (q (w 0x10ac12a855b11d2 0xc04373841111c6 0xba41828a8905fa 0xaac30584b5024e) (w 0x13ac00388ff0196 0xe1d8818b0632 0x661c1830d0215 0x17bc1f083bf0bfe))))) (q (q (q (q (w 0xb8400540a38106 0x4a43ba80b71a16 0xbc2093c0070952 0x1bb401d829f048a) (w 0x14ec471806301ce 0xe0c1c9830d0626 0x28c2ff88f70306 0x20c09383bf1a82)) (q (w 0xc47285ef105e 0x12d400388ff09d6 0xe1d882ab07c2 0x28e0c581531265) (w 0x1aec20f859b0ced 0x24cc05f80a282a7 0x4a4093864702a6 0x138c54c83bd0956))) (q (q (w 0x1aec1f0800705b2 0x156c0a7876c8147 0xcec1ba414f8316 0xc141a085490a7e) (w 0x3741c941538d76 0x3743ba83be853f 0xc241838062855f 0x1edc26d88ec8603)) (q (w 0xb641df8083060f 0x1eda184c5ff07c2 0x136c47685ef024e 0x107c13082a2824f) (w 0x191c0938153074e 0x12a4328869f0d32 0xf842ff83bf0d36 0x2a093c0070612)))) (q (q (q (w 0x24bc16240cd819a 0xc1c1df42c5922a 0x49c15985ff07c2 0xefa093c1270562) (w 0x1522183c4db07c2 0x1a8439c83099226 0x25d42e681db0d46 0x7c15e87f706f2)) (q (w 0x222414b800b0036 0x2f242218425087e 0x180409382b10db2 0xb9401e42bd860e) (w 0x1244684855b075e 0xf626d86bb0816 0x1a9c2a584110be5 0x2dfc06642e58d76))) (q (q (w 0x3502066c3c51532 0xf8400380cd0756 0x33633b82bd0392 0x334094c1290671) (w 0x1c17286b30506 0x1aec15e812707c2 0x194416c40cd8562 0xb9666f88dc8507)) (q (w 0xe7c1f080070505 0xef419c40cd819a 0xf8400382bd019a 0x23a43738c9e819b) (w 0x12d400388ff11ee 0x23da141c2e50c16 0xa0e066828314b2 0x2bca15ecd6d0199)))))) (q (q (q (q (q (w 0x58464d82b1047e 0x106c45f80d70796 0xa3c43e87ad0d9e 0x29c1628a4b0e06) (w 0x1b7437383ab0066 0x23fc6a088dd11d2 0x1c1728283057a 0x1b84001860b096a)) (q (w 0x158412840d7819a 0x350447b88e9192a 0x136c0b0c8ff0dce 0x12d400380d711da) (w 0x1c0b040d7819a 0x28a0b0c0cd096a 0x58425384a909b6 0x1fda051c0d7056e))) (q (q (w 0x2a6454884210486 0x53c253839b13c2 0x62c24b84e30ab6 0x102c35d8007056e) (w 0x11241d0891281af 0x102c28e89e10682 0x278435986bb0922 0x124420586bb0a3a)) (q (w 0x5443518548829f 0xdf41cd803d00c2 0x14fc16c8059029e 0x136c1f08127019a) (w 0x53e05184911a6a 0x23fc373824511ed 0x2a2435d800706ea 0x58431883be82c3)))) (q (q (q (w 0xf8425a853f031a 0x1bc26d8127019a 0x53c210839a82c3 0x5440a984e909b6) (w 0x1a8c0b0855b0682 0x53e248840b0d76 0x14741be8ce90079 0x1acc14089e10e72)) (q (w 0xf6248840b0d76 0x33401e82b1029d 0x4a416c403d824e 0xf4094c3e1000e) (w 0x17b419986b2829f 0x1aec2058127029e 0x54e1d583be829f 0x145412a826f06e9))) (q (q (w 0x1ce40a98a99094e 0x17b447686b30502 0x182c003840b007a 0x49c31686bb07c2) (w 0x28c675837482a7 0x1aec1f0812702a6 0xf40a781290c5a 0x129c093829e807b)) (q (w 0x17bc01e80a2824f 0x942093c1270253 0x158416788e30dda 0x12d401e80cd11d2) (w 0x23dc64a800711fe 0xbc2066c1271a82 0x6e413681f3039a 0x13ac00182450fea))))) (q (q (q (q (w 0x1f6c09483e1077e 0x23943768703118a 0x23dc36d8c95019a 0x1c47f81271a82) (w 0x23b20a7c60b096a 0x23743db816309d2 0xd8c174832501d6 0x10e41c98383080e)) (q (w 0x20340a7824504da 0x238c3768703118a 0x13ac001860b096a 0xf841df86010bfe) (w 0x4a46a088f70db6 0x49c64a80cd11ca 0x4a41eb800711fe 0x13ac09383bf0bfe))) (q (q (w 0x28429b400387c2 0x3ae0508392819b 0xe0a093c34905b5 0x3c47641298626) (w 0x129c1cd8310829f 0x54e001855b0d62 0x412002c0050ccd 0x2720b0c2cd00ba)) (q (w 0xd0204ec6b9020e 0xe0a0c6c30506c2 0x41a0f9c321061e 0xc3c1a041078962) (w 0x3ac1bc423f850e 0xc841c1424387be 0x9d43ae8cf484a3 0xaf605083908507)))) (q (q (q (w 0x23e2074c3eb01d1 0x7da162c5ed06be 0x1da41b881cf0332 0xc040f940b98172) (w 0x7de1828382839f 0xb960c586bb0ab5 0x422178c0d5121d 0xc4c06d4307963e)) (q (w 0xf0c07681cb1a52 0x18c18981408673 0x76c69443a18302 0xebe1598cc1123e) (w 0xa92117c22f0545 0x36c18d43b1861a 0xf2e66182b303a2 0x15721f0c4910899))) (q (q (w 0x2041fc415382a6 0xfe60c4841c87d7 0xe0a203c3010721 0x17fc2bf42ff85fe) (w 0xa54095441b8c02 0xc37842959aaa 0x10762058439080a 0x107e1878207039d)) (q (w 0x1a3c097824d00d9 0x227c197812303f6 0xafc0df88050faa 0x189447d8d1f0bbe) (w 0xcba036c26d0372 0x330a097c80d0496 0x24c013891f006e 0x23940c188e90692))))))) (q (q (q (q (q (q (w 0x238a01bc8f70106 0x101412286ed07ae 0xecc00183bf065a 0x102c2ae84b50756) (w 0x1b42758183092e 0x118414a40938196 0x124c0e880050aae 0x24c01b88ed09d2)) (q (w 0x20c472806d09d6 0x160c180cb11ee 0x4bc43c88c501bd 0x23fa01bc1b904da) (w 0x16002806d962a 0xda049c31306e9 0x3c47d819b0e86 0x48447d403791ee))) (q (q (w 0x242446288c1101a 0x29c431286db0372 0xdc46e8d1f11ee 0xde00288e51b2e) (w 0x614031833b0251 0x23a206fc7d102f2 0x23dc0dc87f5009e 0x237447684e901be)) (q (w 0x1401b84eb0f6e 0x1658a88ff1b2e 0xde47280831441 0xc4c2c6404f800a) (w 0x39c0318d690176 0x125c1e1803b10e6 0xa9c3d388e9117e 0x37e68f88fb0306)))) (q (q (q (w 0x261c00986e9104d 0xd2409283f703ce 0xcf45b181f481cf 0x3b42ae8555004e) (w 0x133c07388e9092e 0x6e406f84b5097a 0xfa43ea818304da 0x177c15f889f04b2)) (q (w 0xf2a06fcd1f11f6 0x25042ae8555067a 0x37c47684e90926 0xafc44f825907d2) (w 0x239447d8d1f0bbe 0x37e12f88ef0306 0x18c076808102a5 0xe4c094853b0a7a))) (q (q (w 0xecc1df832d0706 0x20627581830756 0x2c0c018806b071d 0x118400984cf11c6) (w 0x24e411b8433002e 0x21e443b87eb1042 0xd242398587130e 0x1b6c0dc87f511d2)) (q (w 0x4e20b88f70c4a 0x330a00bc4970f9d 0x124c0e8875b19aa 0x20400b801311da) (w 0x97c47780df09d6 0xaac47b8183105e 0x13c472800504da 0x1b447280051442))))) (q (q (q (q (w 0x4e1ad8128800b 0x5e1108409077d 0x63a018c32d01d5 0x136c0a38557010e) (w 0x121438d8031077e 0xc605084190842 0xefc1d6819507cd 0x62403c8017065a)) (q (w 0x1f442058145031e 0x328436482da809f 0x24a036c6250692 0x20612a80798676) (w 0xf5c186822f0599 0x105c239806c810f 0x24e04c88f680db 0x105c09284731001))) (q (q (w 0x156a04cc3490dbe 0x98c348817d07d2 0x123407583910ca6 0x8b404c88ef0142) (w 0x21cc3f589391142 0x6e4307887910ee 0x34a407640998c3a 0xacc24b812902fa)) (q (w 0x18c3cd82e281bf 0x125c19f835d02fa 0x21cc1cb801c81cf 0x39c0ad83a506fa) (w 0x9b441780df0ca6 0x23dc00388fb0c3a 0x26447484970106 0x20c136800711f6)))) (q (q (q (w 0x264474891d11ee 0xfec40a866c803b 0x2dcc307815b0492 0x21cc4648227047a) (w 0x1e9c46288bf0fd6 0x1d0c2fe889f03d2 0x6e436f84d3122e 0x26630e85df04da)) (q (w 0x26447f8b0b0039 0x9b447688f70bbe 0x7647280050106 0x26600380190105) (w 0xdf43ad83db0751 0xc841df817d1a52 0x62404c832d0676 0x23a424b840b0102))) (q (q (w 0x134c04188ef00da 0x24c12f800711fe 0x23ec654800711fe 0x1447b882f003a) (w 0x3c46e88ed11ca 0x3b200ec8e511da 0x7ec0aa80270566 0xafc40287d5065e)) (q (w 0x9e43a180830372 0x5ca036c4930bbe 0x414043408189ca 0x20bc41d80bb0216) (w 0x32a40c980998566 0x1447b806d0106 0x1be400e849311ca 0x2c2a6893a80db)))))) (q (q (q (q (q (w 0x42c18680db0796 0x87c0c98cc30132 0x1403682ab006e 0x1be400e849311ca) (w 0x39414d80ec80db 0xba4013832502aa 0x20343ed838303f6 0x161c1df88790bfe)) (q (w 0x1e8c0e88343136a 0x6e430e8b0b09ce 0x9e404188ff0326 0x124c47288f70bbe) (w 0x23ea013c01d00da 0x37e47f8099800e 0x18a013c06d004e 0xf2c189817d109a))) (q (q (w 0x23fc58584e7105e 0x9c1558037043e 0x1b400e849311ca 0x1b632983d6804f) (w 0x24bc15f890915e1 0x1d0c46e8233100a 0x39636d85df0c32 0xc4c13f80fb00c5)) (q (w 0xc842028383062a 0x39e65488fb02ce 0xefc1d684e50899 0x9a4474849107c6) (w 0x2c0411240eb91de 0x13a07dc03308f6 0xe44027c1890342 0x1dec3ed80fb11d2)))) (q (q (q (w 0x194c19680eb1106 0x23bc46e81630706 0x48665488fb0062 0x104400b8189053d) (w 0x5e189831500c6 0x49638d81730aa5 0xc4413488e90922 0x24ac00b8653065a)) (q (w 0xc9403188030822 0x48417483150626 0xc447788dd02c6 0xe0a090cca911f6) (w 0xffc1c64017802e 0x11ec1b8840301b2 0x13c092412f8066 0x4ba027c4910816))) (q (q (w 0x220c440877b1042 0x484134826b04ee 0xcb402785d511d2 0x39c2b080170ca6) (w 0x23dc47d803111de 0x9c46e8163003a 0x5e654800511ca 0x5c37c83210031)) (q (w 0x9c0728ca911f6 0x6600288e511ee 0xe0c329832d01d5 0x24ac406832505d2) (w 0x15846b4886f10f2 0x9b447d80310032 0x23740b18ca9002e 0x7447b802701ca))))) (q (q (q (q (w 0x9c510800511ca 0x19cc404401791ca 0xcbc01680330052 0x177c13681b90c3e) (w 0x11ec4a140198c3a 0x1ccc00c8ca88053 0xb663588fe8033 0x2e9c54f809f0359)) (q (w 0x7fc1028c250f1e 0x8f42c382f30402 0x1f9443887d7044e 0x18c402880700ca) (w 0xba418a8325005e 0x6e40b181290706 0xc630e85df04da 0x23241138201153d))) (q (q (w 0xbac51487e5014a 0xbc23d80290faa 0x9b40dc81631596 0xf8447440298c3a) (w 0x17fc32689b50052 0x23dc42a88ef0062 0x238c2738a21085e 0x26434487a305aa)) (q (w 0x6401688dd11fe 0x288447b842f005a 0x5c46e8163003a 0x1600288e5004e) (w 0x1200bc08311b9 0xec2a0401989c6 0x21cc2c3834911d2 0x1bb43818245117e)))) (q (q (q (w 0xadc04982cf11c6 0x5c46e81b90c4a 0x76269800511ee 0x31ca013c2d90009) (w 0x76c050848b0e7e 0x1bb442e824511de 0xc1416780b111c6 0x189421d88e90562)) (q (w 0x7405380270372 0x2cdc47f88ed09a6 0x64002836111ee 0xa605f87c6803b) (w 0x19dc0768d2907d5 0x2c43b68253017e 0x124c18282b50682 0x141b088dd0316))) (q (q (w 0x12142ca402d803a 0xd8c19083748063 0x241c01880c90ea2 0x76c39c86770682) (w 0xa94058836103b2 0xc600283050562 0x2543628ba71695 0xcc40c87690526)) (q (w 0x20ac025811b0226 0x9c42b3822d03ea 0x1da2027c7db0fd6 0xbbc11582930096) (w 0x23544698779040a 0xc743f5804f0e92 0x21cc26084d51256 0x9145cb886f10f2)))))))) (q (q (q (q (q (q (w 0xc42b08d690baa 0x238c0e680af0dda 0xac416780b1054a 0x189401680cb060a) (w 0x7447f80270372 0x1418c88f70032 0x76272875a8033 0x4fa013c35d0705)) (q (w 0xd24479402d81e2 0x1b6c05384d30902 0x13e20881528063 0x1600c82dd0009) (w 0x293200ccb29121d 0x7341e381f1069e 0x91c00882a311de 0xc9c116822705d2))) (q (q (w 0x20343f587db1082 0x231445f82b302be 0x1e9c46e8891196e 0x1b7c26287450c4a) (w 0x23fc00b81b904da 0x2394476800511ee 0xc8412b88fa812b 0x440a540998ca6)) (q (w 0x2fe18683d1059a 0x1dcc07b85030261 0x224c44d87690c36 0x276412b866d112a) (w 0x1fbc46185df196a 0x1b7c03e8d911182 0x81445f88731172 0x23143f5822703fe)))) (q (q (q (w 0x9b43a284c50f4e 0xf7a064c1b90c4a 0x1542af86c31506 0x3b405788ef08de) (w 0x2c01c80e30646 0x32447d84390a1e 0x2fc4718077075e 0x7f445c87fd105e)) (q (w 0x9b446287eb044e 0x21cc6c880990372 0x1fbc31286df117e 0x1d1426287a71182) (w 0x23b446e88f7000a 0x25447280370556 0x18c694808a806f 0xde01b88fe8073))) (q (q (w 0x23bc03d84711209 0x134376807d05da 0x2fc0c088e30096 0x21a445c87f30022) (w 0xba436f822d1186 0x1fac113824703fa 0x203419581b90c4a 0x2640aa826d118a)) (q (w 0x1fbc45f88731ad2 0x1d1426287a71182 0x237403288f7000a 0xcac6b482e90282) (w 0x231445f880d10e6 0x1426287450f4e 0xaac01b815511da 0x239404a801704da))))) (q (q (q (q (w 0x1b6201bc8ff11ee 0x12c408240558abe 0x7f405f82cd07a6 0x1fac43982271b22) (w 0x13343d388c5117e 0x1b6c18684610546 0x189413682b30e8a 0x11dc6338b0280ef)) (q (w 0x4aa03dc8ef184e 0xce204ac44b0222 0x12d403d4099892a 0xd0c00a809511d2) (w 0x2e5c11e85870d86 0x21cc43480990fea 0xe8402287fd0fd6 0x22e446288bf1186))) (q (q (w 0x1bb448481171946 0x87c03b88e30216 0x1b6c00b826d0c4a 0x20bc002874511ee) (w 0x6c4159860511ca 0x23fc46e80371986 0x158461181ba806f 0x21cc59485850ed2)) (q (w 0x22fc176876f0fb6 0x10041358277118a 0x5c436d89f11212 0x1163768745055a) (w 0x5c4406877b060d 0x541aa4077855a 0x16b411680fd1026 0x201426487e510e2)))) (q (q (q (w 0x5b409a86c912d2 0xf2413681b90c4a 0x3c47b86db1b2e 0x143a282ad02e2) (w 0x2ca200ac03711ca 0x27c03a87650c26 0x1a046188109175e 0x133436d85e10906)) (q (w 0x3cc07040758f1a 0x11452a86c30d9e 0x22e437684cd0b0a 0x23144068159105a) (w 0x22fc4398b29055a 0x2d3436d874514d6 0x1dbc45f88731652 0x203458e882d02b2))) (q (q (w 0x23143e18693055a 0x133436d874514d6 0x2f0442f404582e2 0x188c4bd80f5023e) (w 0x23143e184cd0c26 0x1e1c36d874514d6 0x239c477407b8f1a 0xc841cc88ab09fa)) (q (w 0x23a403d80450baa 0x56458e82e900ea 0x21a45158a4f105a 0x230c406877b10e6) (w 0x238c53588c5117e 0x1d1436d88fb0f82 0x13340b888f700a2 0x3c4768005055a)))))) (q (q (q (q (q (w 0x9b43128890808b 0xab43a28015008a 0x1447b86db11ca 0xf3200ac8ff006e) (w 0x10b41db86d90776 0x12a41e686d8806f 0x149a01bc037077a 0x222418a831b1092)) (q (w 0x11619083830726 0x23ea028c3cd1291 0xa24356407585f6 0xc8421c81291a66) (w 0x26658a801480f7 0x83c14986f70351 0x1f7c3b287790f16 0x67401a877f0efa))) (q (q (w 0x1a3c12485fb0096 0x89c116823d0246 0x21c43eb87ef1192 0x201c40487f30fca) (w 0x6ac51c8803100a 0x5ac0dc826d065e 0xd630e85df0e8e 0x95a05fc48f1add)) (q (w 0xe4432982e90f2a 0x1f8a064c26d0726 0x23a441780c9017e 0x183404c88dd02d6) (w 0x23dc472874711da 0x149a070c005002e 0x23a441780c9017e 0x5ac070870d0292)))) (q (q (q (w 0x5404c88dd0d12 0x23943a388ed0c1a 0x386002801711ee 0x7c43b8ad707cd) (w 0x339438382970046 0x16ec02a88a5077e 0x8e384842d0db2 0x20343f5890d0655)) (q (w 0x7bc00c40e584da 0x21e416588e104b6 0xb5447180e5108e 0x11c420b8023093e) (w 0x5ac0dc80bf11de 0x131c36f861d0bbe 0x23dc3a3860d11d2 0x1c5c4774019800a))) (q (q (w 0xba41cc801109fa 0x194c40688690656 0x56c169887910ee 0x23b436f80e10032) (w 0x1d1c0b581b904da 0xd446e82ab043e 0x23dc00280170132 0x1c3200cc01511ca)) (q (w 0x3243f185270292 0x143a3868911ee 0x39443484a08047 0xfcc5d288a9114e) (w 0x6e447483790d9a 0x32630e874702d6 0x694304831701b5 0x264c4df800b075a))))) (q (q (q (w 0x32424a852d089a 0x238c01187070e12 0xb54661882f0c0a 0xaac46e821f0032) (w 0x5ac00a88f7006a 0x239400b8099000a 0x9442a283928033 0xdc66140238642)) (q (w 0xfba011c0050046 0x89c470825b00fa 0x20143f2891510e2 0x2c192800d1006) (w 0xc84128888905d2 0x105c36f81b904da 0x244443c403591de 0x127c01a8d91006f))) (w 0x1c34471860b1866 0x23bc238802305aa 0x1b7c0b581b904da 0xd600284c711ee))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,132507057758304),(2,15301853280),(3,16980516960),(7,5704785945),(8,14429962393),(9,140753260372094),(10,138553767493758),(11,360472),(12,1026926276613382168),(14,77380144758874426444087392),(16,15369674857),(17,42540184490399246947322421623563206685),(19,1153050709974827110),(20,106115624067225),(22,1072084486065562256960513089558),(23,30528070462672211915571225),(24,309521886043794945132380528665),(26,191585055290426571699908595530194840685058078586282013),(27,485941166366621036557462669248427630788637),(28,515043811359191457726523973772),(29,905324690440069216),(30,8892398118149216018528),(34,42540427911498816131497909357361545313),(35,12544348967910376710169),(36,71335183677961896250147016),(39,42540184460686569535576616296799936608),(40,8634103167621929410663),(41,79724056453148),(42,1720419),(43,402911604487639952316673469163917241548804),(44,918811848412078109),(45,222654191878160),(51,309519165554831899202223972377),(52,11585127269531094720547),(54,140750038745199),(55,1085493418573504608),(56,1058473471150161964),(57,1031441426146664601),(58,141304223744112),(59,71947061660474201254735711419578392592),(60,1153054010657595518),(61,633898146602515014033710301229),(62,8377516670289827678012520729518115),(64,128657693253728),(65,1253420),(66,12819243169),(67,9445575240035014262829),(68,9445872508951535878246),(70,77380144830940816575168608),(72,254551981672777257313484882348557474308125),(73,1026904836069466141),(74,544757999817423234355537477660),(75,4746613743022181265606479449309229),(76,125357211500572),(77,1031417784297472132),(78,4584344561462657834355849246777368),(80,122609975935072),(81,72846525383877827868221536),(84,12544200348022356516869),(85,13429734148748914417708),(86,3099206142165107490820),(88,12953567398),(91,15369183365),(92,297103373210452632701319473268034109677335057851809796),(94,7121163872511751536712),(95,14430052505),(96,959376684141977686),(97,869295894293635219),(99,871548477969045276132028710937),(102,968391031161602144),(103,8892393620596365713504),(106,693273021577830163784080236563),(107,596753899614263912475019698272),(110,141303418437728),(111,8322416736),(116,128452095013248739093880861),(124,17281748978009432141264988485082857480),(125,49187115389179257743521410011455815705),(126,13134644785966536532013),(127,120406926319644),(128,990910679573143714),(129,837756402512576541),(130,981871590588432413),(131,1017915780971585565),(132,46524947459151361483200263690802896912),(133,1135012671696248861),(134,15168348307),(138,435611278305071400614417582382134164127789),(140,10478187529762070798348),(147,2190757759251544686370865824809033),(148,140753461698686),(150,106390194929469984315006999),(153,11068532865424234487844),(155,945881095413808783310612480031),(156,572025878663061589),(157,2535551293663022493945068123267092),(161,9445818464106740031689),(167,14227611673),(171,85837127659277656353087508),(172,96718788228419618752159773),(174,292183168932578194416992460808),(176,65893467774011898256826397),(180,15827743304541844774929),(182,11806479210458210738201),(183,871548476862218111511825686545),(186,14056905430107817541668),(187,88521357598748),(189,106114550341785),(190,95668317397088),(191,106113677910112),(192,88520954880028),(193,88520954478620),(196,122610244370528),(197,106113677860960),(198,7121271971551084789856),(200,5940563244048148340765),(204,108203214755541697383669795),(207,130307497607212),(209,95668720148583),(211,52174673550995853722001449922404261904),(212,94905178138068790072827933),(218,4686036006804832870445),(222,3689546993468761587716),(225,1139541563380900010),(226,15369281580),(227,8707894651364685422636),(229,1026911435622481965),(231,1085473622733078630),(233,5192893616969057504202394837459040),(234,71939535839743624256208992),(236,11208515686),(237,11745419366),(238,95668720124007),(239,37726416121183493647139591631675482708370872934425),(240,1031441426146279526),(241,1044961021927170211),(242,1711489363026616428),(245,129757943210147),(246,1058471820808724524),(247,107598678099292685909925924),(249,1085473625820086374),(251,140753461846142),(252,38388006913699798068043821),(257,990910679572824196),(259,77380144857947019230191718),(260,9445818462457472614502),(261,126035239624306298745757716),(262,70126147119328882098487448),(264,1071986469458173996),(265,9445732875367754113120),(266,70126036303733358657847341),(267,1053937981793255469),(268,1053944579064422445),(269,1053944578863022125),(270,2761029),(271,125356674801709),(273,14020102025498623442989),(274,89464311009555305441050649),(280,125907571351654),(281,11806479219254303629337),(282,2596457951153457550663585053777945),(284,314474553079800153585719230512),(285,13208400243661388431407),(287,72844901930778954671726718),(288,8032705751522923705994622194294816),(289,633897239760688944860883632224),(290,4612235514213554683949),(295,8449577170190046380128),(296,1153054008509710438),(299,13577380161132323184685),(302,14020088508101597437981),(307,125908511531209),(308,13208364209366475923529),(311,76170222526802155291713565),(313,881490688558684998715753406500),(318,72846193315463453087678560),(321,20771479613851007288829159903366324249),(322,126034243374027727887212580),(325,131954281685037),(326,1080961229026099245),(327,37783433354947741056475161),(328,292180448849430019954954149907),(334,3911115109377350344722),(335,1085498366979194976),(336,38689426585745828643987481),(340,4686036008454905978925),(343,8892384597999451160672),(348,1022569908321459731210250272790),(349,596757224824436216000735395936),(350,1153039714858549344),(351,15385161086952526356525),(352,2072703),(354,1085493418573504556),(356,1062977070777835666),(360,945881095413808771765740232733),(363,316950432973813392058817421337),(364,1581100),(365,2190757759251544686370865824809028),(367,1581180),(368,10268860519),(370,72845971959042016491544672),(371,9445813958307618996327),(376,3122248622473461737773472438586780490525777924),(378,111225898334040836526440493),(379,141304224292990),(381,141304224686206),(383,1153052359444095102),(384,106115691053182),(386,12953575550),(388,40047212592118622464572056023562518624),(389,14966857887),(390,12819325054),(391,141303418986622),(393,12819226750),(394,12819095678),(395,141303284752510),(397,108312969625746),(398,1860043274912636963),(399,4722929482856751865876),(400,132507191197798),(406,132507192090750),(413,132507191599230),(415,131403384602726),(422,32040260867454665727688722),(424,122610245099646),(428,4169401060404647960601),(430,131407411134566),(432,141300197212256),(433,122606217838688),(437,114852675792886373921808429),(438,11843386224800896352301),(441,115460643593079840716890174),(442,1153052361390276734),(443,118210990497894),(445,13423403111),(446,14362927207),(448,479174399717941774146602776945495844134981),(449,140753461821566),(450,129207985799212),(451,11806492703664302694417),(452,99139185734528023141212233),(456,140752388079742),(457,140753462083710),(460,130856783429758),(461,1004422578033639551),(462,131957033336935),(463,132506789388390),(465,1080995317913337983),(467,1076488965479981159),(471,7416311780443306483814),(472,102816686456958),(474,9298154428527721324573),(475,8154442781860312129565),(476,279803768465896887926399565853),(482,15369789542),(487,128108339716198),(488,130856783405182),(490,524316),(492,9445732883617581105248),(494,77380107946454365550469216),(495,1071984269831225446),(497,120411020501088),(501,109963042398345),(503,222852178838859613758902386692),(508,1153041914083131488),(513,812120101642940573180854738952),(515,1153043563350720638),(517,132505178546272),(518,114912455172192),(520,132505178087520),(521,52174774963043871980353569658660691972),(524,968391027940376672),(525,8744815164408538407014),(526,633898146676369549275257684064),(527,72846562187290133308358758),(531,1071980969417031782),(538,12544200349672429617172),(540,132506789159014),(542,128108474212454),(558,1058437182904361004),(560,1531932),(564,972895731106496659),(578,119311441764448),(581,119311441666144),(582,119311441272928),(584,119311307448416),(585,119311307055200),(587,119310501748832),(588,977398781112287329),(589,5192893612737263701714228334493792),(590,977398780306587745),(594,124826092304153396034289690),(599,959377234501771366),(603,11141324947),(605,34155881083301064517853209),(607,131407277252710),(621,121510733455456),(622,77379370009135229238321248),(625,1581084),(626,121510330736736),(628,121510329843740),(629,17248952416),(634,911158024868910164084903125031),(654,77379222417164391754752096),(660,1085485721186492518),(666,972895730502099046),(667,999917329072046176),(669,122610379333728),(671,122610378874976),(672,106113140916326),(673,122610110439520),(675,66801158289935445884534880),(679,72845787460067835063435360),(681,9445732885817342951520),(683,9445732885817342558304),(685,9445732883617782431840),(692,1071984269831037030),(693,1139543212245155942),(697,8449581680390569566304),(703,8781695138458540515430),(707,13134568226422339960868),(710,855785094069125222),(725,37782916774056632907096084),(728,14362271847),(732,963871486267031654),(735,102816082477158),(737,1139536613295833132),(738,596757225082605056390727516256),(739,1067478471247413351),(741,125908511137894),(750,8892321545959897243744),(755,1080995318114664551),(759,1572991),(760,7748454928389768435766954015244390),(764,8560307181378184986726),(766,38690238422650499650682925),(770,118211795681433),(771,1080993668310671571),(778,1044961022195704019),(797,77380144857964065217855693),(798,132507057823788),(803,15369650278),(804,130307497500716),(812,2292187135104995111894308496736260),(814,125909316288644),(821,304567405619033304684401311766),(823,1017906985281282150),(827,1581220),(829,64986884107787464797741159),(835,8560307181928007909478),(837,1139536613565079654),(841,85837127659278206108901395),(843,911162558709718157056964689937),(861,141303418986592),(869,1157563658807017569),(874,124825391327876395779637321),(887,8892235973166782791776),(896,1711438235534458972),(911,1031444725486919776),(924,106114550341728),(927,77379443782593027605930080),(934,15168430299),(938,7010591494463839830118),(939,7121298997546425811046),(943,68916704777362242811404384),(946,216056316706820),(947,4612149944720518766637),(948,218255339962372),(949,14020102025498623320093),(950,972883633122779286),(951,217706389553168),(952,6014115999072938770436),(956,216061149134924),(957,3547417),(962,1153060608667132000),(966,215507366297616),(967,32039338390617948640468996),(968,220455168622608),(969,126033542186047456325828627),(971,129660319644891343849947155),(972,131954817966183),(977,1153060608667197536),(978,3252503),(980,871548477895258297637697462297),(983,3449113),(984,2695449),(986,72845898158551074480111712),(988,72844901930778955745534048),(990,316950433158352895887979126829),(991,49848240565018580112596429178392518672),(992,1531948),(993,3547421),(994,124826092376219787239112746),(1000,77380144776888824685133920),(1003,3449129),(1005,3547433),(1006,13577366650332568428589),(1007,3219755),(1009,1004424227301081185),(1010,3416365),(1011,141300197097568),(1013,3547437),(1014,3481929),(1015,3481969),(1017,3383611),(1018,15302459497),(1021,72844274606351017906864224),(1022,3383639),(1023,3350847),(1030,3547457),(1035,1414184712981143578),(1039,3449161),(1040,3514697),(1041,128657693253660),(1045,217710416576588),(1047,10671562817),(1053,14496768150),(1056,3449173),(1058,316950432973813390959104466969),(1060,139102919499972),(1063,15772459218),(1065,1017935576342159570),(1066,120960709206112),(1067,12544182333624384331796),(1068,15772303523),(1075,2892105),(1076,3514721),(1081,3449189),(1082,3121509),(1091,623992510409806742201983352877),(1092,1085498366442627174),(1094,70126147164364328548991108),(1109,1085485721992110182),(1110,14020097521898190766125),(1111,12101573072442572193817),(1112,1085498916467212390),(1113,38388006981253792612458521),(1117,72846340893919642593206417),(1118,102762974726248130400165907),(1124,11068532857726914764817),(1126,8634103169821355319399),(1128,77380144848955214816215136),(1136,102762974726248130400198675),(1146,89464347826476211075489809),(1154,871548476862213607912668135453),(1155,125355399733293),(1163,15385147564608570753069),(1164,139103926198485),(1167,87971199082632),(1168,1697253593662491852804),(1169,72844901903752959800115263),(1171,1031443076219437249),(1173,3383655),(1175,3416445),(1179,1581114),(1180,3514709),(1188,15168397525),(1191,15369281682),(1192,11806492730053185740825),(1197,3383679),(1199,316951037953344634974037065776),(1200,3121521),(1206,115459056885783),(1209,118761551708229),(1210,963871486468358290),(1214,61147084234342491280401618561539637278),(1221,117108324352147),(1239,14020102026598940450861),(1247,124809335472341),(1249,115457138711704185225273406),(1250,120960776331477),(1256,14093889002891697963059),(1261,3172993119559591542788),(1264,132504104607902),(1265,1085496718383685828),(1266,95667780509840),(1270,1053968221517553861),(1278,118209849376921),(1279,1085493419445952713),(1287,84628386370167902952431636),(1296,10201079865),(1302,118209849376915),(1307,1031448573240443021),(1308,316944084526696288284787867656),(1309,27203635112165480195047428),(1314,2596457949340253378764817906139184),(1317,309521886043754414385807376404),(1322,37782916828106975730884644),(1327,1139532766214004890),(1330,2596366326361438861457985946959880),(1332,14020097521899197440029),(1333,114852675792886372848066589),(1336,475164),(1348,12953575568),(1349,8560284664479895593158),(1356,9298154428528259072029),(1363,38387305910397901178519568),(1376,118210252177555),(1384,21269940112270350409158223820442959880),(1395,102762974748764479068282905),(1402,107598678076773038304280621),(1404,33853834064321745101848592),(1413,141304223744096),(1418,2072604),(1424,8377477000597060416286307802914836),(1428,13134604257418583777315),(1430,139104127590618),(1433,1153060609002873052),(1444,1062975419295498403),(1456,3726688208735562776580),(1465,13134604256868827963437),(1471,15168397459),(1474,316950433490448341207177887789),(1483,38690238463182896901144621),(1484,3992279883542566323808570193092847555458965512),(1485,115154907193743536816980016),(1488,124809067012292),(1495,84628054252200188375670789),(1508,15168364757),(1510,2393611563733162676467502080901140),(1529,871548477895258300936769216537),(1532,38387564236874176417480720),(1533,846786653651262990050518097945),(1534,14020097521899197571180),(1541,21270224100671354205007912149505785888),(1548,886468435086375507653118468134),(1559,1032480683002407275170045272084),(1561,139104396091610),(1568,10330613570577740537876),(1570,869295894830407824),(1582,1017933376916193426),(1587,871548476862218111511356252177),(1588,122060220711059),(1589,2072620),(1591,1878071421747167324),(1592,15975497418159247638564),(1593,968380035106193552),(1600,1031443076219551945),(1609,1067482317055287450),(1612,309521886338924840862033125405),(1620,141295700803680),(1633,1343641),(1636,408558902427618690947214475272),(1637,117112149655684),(1645,1031445275444158665),(1646,747653619948109896),(1650,107598678099293235464388644),(1658,96718234970215894076465177),(1660,101159297933335),(1669,15369650339),(1676,131950053400673),(1679,131950053400641),(1681,968378385838653572),(1682,2596457951153752811172501671182384),(1686,1031444175731179717),(1689,9445818464107210014865),(1690,972894631594893445),(1696,132507057823962),(1702,8560226109437932511365),(1716,1603350193733673005),(1718,13422633063),(1719,14497276057),(1736,13134604257418516668461),(1739,360476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2465525 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x201414280bf11d1 0xd400882e9064a 0x23ec26382b3043e 0x23dc0dc826d11da) (w 0x5c04c800502d6 0x6403a88dd11ca 0xcb41c94035802a 0x297a064c9190fc6)) (q (w 0x1c34619862f119a 0x87c02281030192 0x20bc15986051986 0x5c01a88fb05aa) (w 0x237447280050132 0xd600a801900ea 0x23dc3fa812711d1 0x1fac01687be81b7))) (q (q (w 0xdbc057845910a2 0x103c0428d4d01c6 0x6c06d82070872 0x2c02a80651986) (w 0xba427e84ad00c6 0x9441c981291112 0x131c47b81b90642 0x23bc20b800508e2)) (q (w 0x23841f7402d893e 0xc743f58939044e 0x21e443b834f06a6 0x17546c882db10de) (w 0x30cc24f802d0ac2 0xb5438688e30c16 0x23bc23884170046 0x131c47b86df0372)))) (q (q (q (w 0xf3c6994023800a 0x118c1a886d91866 0xb61908d6f0726 0x18c01681a31985) (w 0x8c00889fd0626 0x9b447688fb105e 0x239404c800502d6 0xd4155821f00ea)) (q (w 0x6446e8017002a 0x30cc31780508047 0x330c06480450e1a 0x8c47d882f0c0a) (w 0x1d401a82ab043e 0x2394002801911ba 0x5200cc015002e 0x12ec58a402398d6))) (q (q (w 0x1400a88f70046 0xbc2011c01911ca 0x12c02682050402 0x8b4113849f08f2) (w 0x1ebc3058c3311de 0x201c03d88ab0fca 0xbc19288e9100a 0x9b4156825105d2)) (q (w 0x23ec16a88e30372 0x23b458a807518d6 0xb64728171001e 0x32419683150705) (w 0xdc13940359232 0x1c343058c33093e 0x6e41368005006a 0x175416a88e318d6))))) (q (q (q (q (w 0x11a4005403791ee 0x121c2248d35072a 0xbc03188e91a66 0xe0c1c982e902a2) (w 0x1c2c19680130aea 0x1d447d8c6b1232 0x40a009c4210db2 0x241c884b3062a)) (q (w 0x1c3461985c706a2 0xdc21086d90026 0x2c5447d82d5005a 0xab4476802300ea) (w 0x23dc472800f02e2 0x2600c8015000a 0x4e3a284cd0e01 0x560c0817700c5))) (q (q (w 0xb1a00cc06d0215 0x18a011c22b021e 0xc140bd823f0052 0x22014c33b056a) (w 0x13343b3402d89c6 0x23dc16788e305be 0xbe0168009000a 0xe0a01bc2dd0011)) (q (w 0xa618783050052 0x11620f8287039d 0xba40f940518642 0x14447480e9034e) (w 0x1fac43988c916e6 0x231445f88c10fe6 0x295437687031172 0xb3c266809311c6)))) (q (q (q (w 0xbc004800509c6 0x23dc31286db0372 0xde01b88ff11f6 0x1fd202ac2df0011) (w 0xbc1908009008a 0x1342528b60808b 0x3c4161811f027a 0x8c3b481ff0ede)) (q (w 0x2bd409d86cf014a 0x21cc34988c900fa 0x22fc3f987c30fd6 0x1c0c52a88b9118a) (w 0x11401684cd02ca 0xc8417f88e30dda 0xbc0048005061e 0x1b6c01b88dd0372))) (q (q (w 0x23ec47b80550c4a 0xde17b88fe8047 0xb0c252850305f1 0x1de43ff820f01ea) (w 0x19b4449889b0fbe 0x2ca412486c90d9e 0x95c1138ce503de 0xfc43f987eb10e6)) (q (w 0x22e446288bf113e 0x97415f8a55148a 0x1b6c3a0802d099a 0x2418c800500aa) (w 0x177c30e81b9005e 0x16011827111ee 0x1600282d90011 0xf52004c71108b5)))))) (q (q (q (q (q (w 0x12011c0050002 0x4e405e402d8582 0xbe00288f703f2 0x23a406085050701) (w 0x61c01788ed095e 0x15042c386c30d9e 0x6e40498b97048a 0x230c3fe887310d2)) (q (w 0x133437f88b9117e 0x1b6c31286e70e6e 0x23dc011802d11fe 0x1400088e5056e) (w 0x416f88e4805b 0x4cc3c6402f800a 0x1a4c09d80a50eca 0x59436d807d05a2))) (q (q (w 0x22e44ad87f3099a 0x232445f88730f86 0x23143f586250372 0x23dc0028737135e) (w 0x23940178023126e 0xb446e80050002 0x12022c0df005b 0x22ec2a040558bde)) (q (w 0xd2447484970872 0x22fc43985870686 0x189426988ad048a 0x23dc0dc80050dce) (w 0xb427180450126 0x1d606b85dc80db 0x1ee401f814d009d 0x1d7c14b83eb0036)))) (q (q (q (w 0x1db4076801d00ea 0xadc03688ed0926 0x1aec00288dd0316 0x9f201fc02d00aa) (w 0x8c269826f048a 0x1b9c47b86250df2 0xfc0658005008a 0x2712027c02d00aa)) (q (w 0xf8c1cd406d8922 0x1f442a9817f00da 0x1b9c47b8245096a 0x124420586bb000a) (w 0xb402a804f11da 0x136c458406d808a 0x1bbc3da841d003a 0x13c476849100da))) (q (q (w 0x7601680550d76 0x23dc31280310045 0xfc00280450dce 0xd32018c01d11d2) (w 0x100c13482910cc2 0x2154477847b06e2 0x24ac41088e3063a 0x21dc25a84c1059e)) (q (w 0xcc6b4824510de 0x23dc2b086e10ba6 0x15401f80050dce 0x23b400e88e9005a) (w 0x13e02280230062 0x22fc43989730b0d 0x108442a84b50e06 0x1b9c31286db090a))))) (q (q (q (q (w 0x23dc0dc8045000a 0xb401888ed0fea 0x5d4381406d803a 0x1d636d84d5068e) (w 0x7d420982651245 0x245c45c87d50fe6 0x6e403a80330e06 0x238c31280050dce)) (q (w 0x7340e5800d059e 0x19dc483897503b6 0x1b415880cb0b72 0x1b6c5b9803f0046) (w 0x11407e86d10fea 0x23a40168055009e 0x26ba03dc8f7003a 0x230c42584130012))) (q (q (w 0x2cc3cb87930ff2 0x1ec2608b61013e 0x2dcc59486d10f1e 0x11ec37186db01fa) (w 0x1437381b900ea 0xb3c47188f70c4a 0x16e433b81cb001a 0x1b447780cb0562)) (q (w 0x8c02a804f0fea 0x11401f801d11d2 0x9942a783088013 0x2443c87db03ea) (w 0x6e4226844b082a 0x6c18d803311ee 0x1ce40e681cb003e 0x19dc483897503b6)))) (q (q (q (w 0x1b415880cb0b72 0x23a401888ed0fea 0x154027803f003a 0x21d403d4009805a) (w 0x1b6c00484b50e06 0x11437388f70c4a 0xe8a004c8fb000a 0x15fc20d868704c2)) (q (w 0xbc0da8936801b 0x4472800911ee 0xba41b94001800a 0x1a5a004cac118d2) (w 0x416c401b84f6 0x16e2000c0050bde 0x75c05840058a52 0x2b200eca8918e6))) (q (q (w 0xac1c5401f811e 0xae2bc80008047 0xb600083c51791 0x62426d842310a5) (w 0xde421281e0805f 0xc841ef8bc90db2 0xc600083c5073e 0x20343f5811514e1)) (q (w 0x22a426684c90972 0xfe1f987dd0bfa 0x41a022c36107f1 0x348c062898b0606) (w 0x19dc16781c9129e 0x13e00084e30562 0x202ac35f0001 0x15b4000406d8c7a))))))) (q (q (q (q (q (q (w 0x1ee2b7800080eb 0x203ec5930001 0x169c00040858b52 0x2662d180008127) (w 0x204fc5a10001 0x167400040a586ce 0x2f62cf8000815b 0x2060c3650001)) (q (w 0x191400040c98b22 0x35e32480008197 0x206dc02b06ad 0x70400040df8bda) (w 0x38e0e4800081c3 0x2072c59b0001 0x213c00040e78c66 0x3ae4ff800081d3))) (q (q (w 0x2076cb330001 0x2cb400040f19732 0x3d651b800081e7 0x207bc02b19b9) (w 0x169400040fd93da 0x41e44680008207 0x2087c1eb0001 0x172c0004111929e)) (q (w 0x45616480008227 0x208bc20d0001 0x1c400040498092 0x47e5a4800080e3) (w 0x2090c1430001 0x350400041239a5a 0x49e1cf8000824b 0x2094ccdb0001)))) (q (q (q (w 0xf14000412b887a 0x4c62b58000825f 0x2099c68b0001 0x278c00040b7816e) (w 0x4ee30a8000826b 0x209ec2090001 0x1c7c000413f849e 0x50e31d80008283)) (q (w 0x20a2c6070001 0x221c00041478c8e 0x52e68580008293 0x6f20a6c2310001) (w 0x320400041518056 0x5561c2800082a7 0x20adc1c70001 0x714000415f91a2))) (q (q (w 0x5ae2e1800082cf 0x2039c0730001 0x249c000417384ce 0x236046800082eb) (w 0x2420bbc1e30001 0x171400040918056 0x5ee0ea800082f3 0x2010c0210001)) (q (w 0x70c000409b8136 0xae01580aa82ff 0x2055c19f0001 0x7b4000406f80de) (w 0x6162b980008303 0x20c7c2c50001 0x22400041938cba 0xb3c02f82188003))))) (q (q (q (q (w 0x7640d78859003a 0x4bc210804f01c2 0x51a00ec2b105b2 0x19dc071804f9996) (w 0x76158801d0b72 0x19dc044c0e1009d 0x13a00ec01d016e 0x28b42fc404f829a)) (q (w 0x5dc0274195825e 0x1094088404f8256 0xefc06b80928337 0x514074419d81fa) (w 0x1fc02e8094833f 0x1fe05280250086 0xa6403183630731 0x5241ae842703b6))) (q (q (w 0xa5c03f80f500a6 0x13a4027885506f2 0x332c08880a5025e 0x14e2308147084a) (w 0x9410b81610085 0xefc04b83e50b7e 0xf441b18104804b 0x294012835d1926)) (q (w 0x1b6421281451996 0x13c085802d061a 0x14c097802f0062 0xb62668358804b) (w 0xbc055819f0339 0x4bc0b38d97005a 0x58c66440438062 0x10c01f8053004a)))) (q (q (q (w 0x288413c8d1f0066 0x237401088fb11d2 0x17bc018804f11ca 0xfe0978948804b) (w 0x862021c45d0339 0x11840bd833f06ba 0x1062029c4e910aa 0x194c068817b015e)) (q (w 0x8a4380868f0236 0x1f9449787af0fde 0x8cc40288071012 0xcc141805302c6) (w 0x288413c8d1f0c42 0x237401088fb11d2 0x6bc0fe804311ca 0x4bc01280e103b2))) (q (q (w 0x17bc01f8031009e 0x2dc0448cc2804b 0x7600e88ff004a 0x4c2000c2fb0001) (w 0x51c21281450222 0x74097894901e6 0x9615a8756803b 0x36097812b0019)) (q (w 0x1241c983510249 0xc3c1ef814306f2 0x740978321024e 0xfe3de88fa8063) (w 0x23b426285cf024e 0x12a41db4043803a 0xc8406e82428093 0xd2c011404f825e)))))) (q (q (q (q (q (w 0x48409e82ae8047 0x49c06e804f0816 0x32c3c2404f8642 0x1fe5bf80f280a7) (w 0xd840c48213080d 0x4bc19f85688113 0xff410e80da812b 0x2544f2883a812f)) (q (w 0xacc09584970076 0x2ae00e88ec8077 0x22e44ad85f10015 0xebc05584d30dfe) (w 0x61c02e80b70256 0x17615986e70a82 0xacc05d83b10215 0xefc18b817e8157))) (q (q (w 0x2c05d8b7f054a 0x4bc383810f042a 0x534099816b0256 0x442065c2d50566) (w 0x27e04f810300fe 0x330c41d80bb0221 0x12fc29d839281a3 0x39425b80d10e1a)) (q (w 0xaea068cb0b0222 0x1b1400440db8e9a 0x76446e800b15ce 0x256c42080bf06ee) (w 0x22e445f88ef01ee 0x23b436e8a690272 0x138c0a6837f003a 0xb5c47740098562)))) (q (q (q (w 0x2b043a0862108fe 0x942c688fb11ba 0x138c004830500a2 0x7447682b105b2) (w 0xebc0884009829a 0x42a00ac0151986 0x23bc23880150122 0x237400b80bf105e)) (q (w 0x17bc4728095001e 0x23b41bf812b0012 0x34a004c8ff003a 0x59401980a913b6) (w 0x1a404e847d014e 0xbf418188e305a2 0x348c21480c505d2 0xa5c07080e30222))) (q (q (w 0x256c3bd884111c2 0x231445f88ef0fe6 0x1cdc53481391172 0x11f426286dd025e) (w 0xb64271801d11da 0x25843ee40158562 0x5401888fb04ba 0x5647484e305b2)) (q (w 0x2ec41d81130931 0x10c05b81070222 0x3c3a288dd002e 0x24474801511ca) (w 0x7447688ff025e 0xefc5bf800a8013 0x102c075813d000a 0x2409788fb0fce))))) (q (q (q (q (w 0x452002c14d0562 0x23bc245800d0a6a 0x143448621051e 0x2400e88ed11ba) (w 0x1b9c16c84e30256 0x1cd402e400591fe 0x23bc0bc86e311f6 0x23fc36e8005027e)) (q (w 0x4ac004801d11da 0xa3c477400589c6 0x23ec46e8ac10c42 0xc1402780250b1a) (w 0xb3c47180050dda 0x23b415884e305b2 0x53400488ff003a 0x3c01d88dc800b))) (q (q (w 0x23b400285ef11ca 0x162002c009003a 0x1044143808b011a 0x6540ed8739188a) (w 0x19dc07181110082 0x14004812709d6 0x3615882d909c6 0xfdc5fc87f3026d)) (q (w 0x22e436283451196 0x16ac5c28d25063e 0x2ff44228235185e 0x188413885e30e6a) (w 0x29c240800d11f6 0x1447486dd11ba 0x138c00e88ed09a6 0x1b9c16788e305b2)))) (q (q (q (w 0x36c092400d91fe 0x49c20880cf0006 0x2dc0128541025e 0x156c24688ee8007) (w 0x69c4e884fd154e 0x197c32b87f312b6 0x349445c83e907da 0x178c39a8bfd170a)) (q (w 0xc47d862104e2 0x9403282e9066e 0x3405b85410316 0x7447686dd0dce) (w 0x138c00288e90012 0xb3c47188ff05b2 0xa7432c87c48007 0x7d451d86cf0366))) (q (q (w 0x2a452588bd1642 0x29c240803302ae 0x1f0c45c85e304e2 0x22fc42088c50fb6) (w 0x1b7426986210e06 0x2dc012400d8dda 0xa34032800d11ba 0xefc39c83c1031a)) (q (w 0x9c47d81cd03b6 0x13c02283610162 0xb3c4718003060a 0x23b415884e305b2) (w 0x23a400488ff003a 0x7346384003800a 0xdac25b891f118a 0x330c47181b10222)))))))) (q (q (q (q (q (q (q (w 0x347c36e818308c2 0x178c00b827111fe 0x242f7804f11f6 0x3c46e800511d2) (w 0x74476800311ca 0x42c186858c800b 0xacc05b80050156 0x239400788dd002e)) (q (w 0x7447680030bde 0x2c10c866e8007 0x1c34073807f017a 0x32c04a809f0092) (w 0x51c097812b0266 0x2c5405b80170bde 0x239400788dd05aa 0xc00e88ed05ba))) (q (q (w 0xacc3aa82a4800b 0x239400788dd016e 0x74476800305ba 0x41dc88fa8013) (w 0x9b42f7800511d2 0x23940078017162a 0x74476800305ba 0xe2000c00905d2)) (q (w 0x160be8063081a 0xda404f80d11985 0xa2c0298059000a 0xc4c00080071616) (w 0x2dc58a882f0012 0x239400788dd002e 0x23b400182dd0bde 0xefa000c01d025e)))) (q (q (q (w 0x332c0ad818101ae 0xe22586d70846 0x1624884e90251 0x215c025806b012d) (w 0x21043d48119086a 0x231445f88630f86 0x1cdc1548a690416 0x29c23f86dd099a)) (q (w 0x44433b40098002 0x241828ac1001b 0x237415882d911da 0x23fc271837f02e6) (w 0x116c05782a48013 0x218460587fd05d2 0x1b9c06385050d7a 0x11e40b284cd1166))) (q (q (w 0x94c0c88340801f 0x5dc0ee805f00c2 0x5600080df061e 0x24145f9850712f9) (w 0x230446187ef10d2 0x23ec12e862104e2 0x3c18282a3002a 0xac423c81650042)) (q (w 0x3e00088dd05b2 0x23ec18280150545 0xac400787410e6e 0x242d884e311de) (w 0x185c147400f8002 0x238c376831d0f1e 0x134077830f010e 0x46408e88fb0096))))) (q (q (q (q (w 0xac416c88b304ba 0x211c42087c3117e 0x1b740538047107a 0x237447688ef02ca) (w 0x2427184cd001e 0x330a004c8ff0002 0x24007c2e10222 0x1cd447d40098002)) (q (w 0x88c1388b9a802b 0x962488128803b 0x188400e40278012 0x12d447d865b05b2) (w 0x173c0378015004e 0xdf40048491022e 0xe0a00ec00102e6 0x24c14b85ff0662))) (q (q (w 0x1540a984250222 0x9427283bf00ea 0x504248801d06c2 0x1374092401d8012) (w 0x14744f086b5007a 0x9606f840b0916 0xef454c830b0935 0x278439c83a70776)) (q (w 0x182c0af86ab0502 0x102c06f802504de 0x2427188fb0fce 0x9e000801d11da) (w 0xb64018c2a90001 0x7447686dd004e 0x43c14081dc804f 0x49400080df02be)))) (q (q (q (w 0xd8418280450162 0xe6004802711f6 0x28439f83010579 0x9c00483610916) (w 0xa3c31082d8804f 0x238c376802711de 0x23b446e8039059e 0x2a6200ec4e3003a)) (q (w 0x37c54582e5094e 0x125c27185dd0816 0x941be40278012 0x2447d87e7004e) (w 0x22454c40258002 0x138c050855707b2 0x241b0818b092e 0x9436e8030804f))) (q (q (w 0x74039808311da 0xb840c98c5c804b 0x9401380b7008a 0x4004801d00e6) (w 0x348a004c2dd11fe 0x5ba00ec0010cf6 0x3f4042402587ea 0x33e44e14027824a)) (q (w 0x24ac4ad8c1908be 0x41b885050ffa 0x41de83dc8073 0xf626d84b28077) (w 0x2182021c2dd11e1 0xe647780c70072 0x384071801d0221 0xe400ec6770562)))))) (q (q (q (q (q (w 0xac43738737099a 0x2447484830dc2 0x427188dd02ca 0x1b74154403985be) (w 0x416c88ed11f6 0x40078038808b 0x2416e88ea8073 0xd0c0ba88ec8093)) (q (w 0x206c41e8403008e 0x7424e88ef0572 0x23a46b684830066 0x73400484e311ba) (w 0xc1415280af0162 0xb7c00080390562 0x13600488e88097 0x1e640268d19007d))) (q (q (w 0x133401c80290012 0x416c804b09c6 0xde01c8037007f 0x68c2f38389023d) (w 0xb74130800b11fa 0xae440d80370706 0xfc024804308ee 0xa400882e10f32)) (q (w 0x734057804b016e 0xe418280b1054a 0x4600082b10012 0x23b4014c53711dd) (w 0x257c36e837109fa 0x9c431080310472 0x1ccc35d88fb0f32 0x4416c800906f6)))) (q (q (q (w 0xc6000804d0dce 0x2a2419983350ff5 0x262c00640378022 0x115c38a881701de) (w 0x16d42db80af0d9e 0x1fcc3fe892b0572 0xb3c47185db0dc2 0xda006c00106e2)) (q (w 0x112c272854700b2 0x3840fa8ccb04ca 0xb6433b81750362 0x100c1a180110562) (w 0x176c00687d31036 0x10447788dd0066 0x1ad2006c0010012 0x112c2a780ad017a))) (q (q (w 0x19dc00882b1088e 0xdc0e983408073 0x139426d8059077e 0x30c4f080390146) (w 0xb6400486770222 0x19dc0cd80110562 0x24020800d039a 0x340718676801b)) (q (w 0x1fb40118768801b 0x210c285882b063a 0x2f343148617107a 0x9bc05384d3008e) (w 0xa4400688ed0dba 0x238c00e88ef06e2 0xc437086f9059e 0x176c46e82d909c6))))) (q (q (q (q (w 0xa2006c001009a 0x8e44af837109fa 0x11447d862104e2 0xb64004837b002a) (w 0x42ed86e70022 0x11ec00e88ee802b 0x13446e8015001a 0xd8419d81f6801b)) (q (w 0x68c33b40158022 0xc1415882a3002a 0x150c22340158002 0x9840c683750a7e) (w 0x38c0d18ccb04a6 0x441b0867701c2 0x415883050546 0x19ac147401d801a))) (q (q (w 0x237447488ef0902 0x7447d88ed0c42 0x2bc27182d90012 0x5415e81cd054a) (w 0xc141b082b10546 0x260008011001a 0xb7c004800f0001 0x23d2006c5ef0013)) (q (w 0x15457c80850362 0x9a2008c37f01be 0x34049855f0032 0xa7a00ac0010012) (w 0x341734019865a 0x2e840ce401d8002 0x1540a0849102aa 0x24472402382ce)))) (q (q (q (w 0xc6411844a8053 0x2e201bc2fb01d9 0xba407d40398f4a 0x20343bd87db064a) (w 0x3a41df403f8002 0x72020c421030a 0x202c4348bf309fa 0x1b2c47d815512a2)) (q (w 0x365c3a2818f00aa 0x5c0a78c6b11fe 0x2004c0090052 0x1a4c12084550072) (w 0x5645d780d90212 0x21a41c3832f0652 0x20343bd87c30fb6 0x22e446288c31256))) (q (q (w 0x13340b18a6b1932 0x1d1415080330dda 0xac289401d8002 0x216c4478bf30e02) (w 0x1e4402d886d118a 0x341c3815900ee 0x365c01684cd1442 0x23a43e088e30542)) (q (w 0x31ac47f87450012 0xae0008029002e 0x21a40d480250211 0x201c40587f30f5e) (w 0x13340b1802b1006 0x1afc3a282a10dda 0x238c00488e9003a 0x365c0108a210f82))))))) (q (q (q (q (q (q (w 0x5c0a78c6b11fe 0x64a012c0010052 0x29425580f912da 0x9c36b89bf0686) (w 0x59c0388099010a 0x53c0108d9702c6 0x5c01980291442 0x2e840ad402780da)) (q (w 0x2dfc1da402b814a 0x80c22480c10192 0x365c6358ccb0016 0x2e0148017029e) (w 0xd0c5d787b10805 0xcc0cb811f0eca 0xac00540398002 0xb447d806d004e))) (q (q (w 0x53c6cb8c6b11fe 0x23a41b88029002e 0x24012844f093a 0x219c633400b8002) (w 0xe41a1878d0806 0x574148800b023e 0x1adc35e802506e2 0x23ec03682a1003a)) (q (w 0x24474802d0066 0x2884010816302ce 0x23fc6cb84cd0e8a 0x53c3e088e318d6) (w 0x260008029002e 0x11e4474817311dd 0x53c004800b8906 0xa7a004c029002e)))) (q (q (q (w 0x6242af82690ca6 0x206c09186d91256 0xd0c05284031996 0x33447780330042) (w 0x2401188e906f6 0x3400b8029029e 0x204001401d8002 0x5c0a7801d02aa)) (q (w 0x842001c0090052 0x1ec017819d065a 0x240b3806d0006 0x3400b8029029e) (w 0x6645d781508007 0x201c51c892b0f5e 0x23ec4a882791006 0x238c14880031a3e))) (q (q (w 0x23bc1b8847b0f82 0x23a406680330b62 0x2884004802306f6 0x23fc6cb81630042) (w 0x3400b814f18d6 0xc2001c0010052 0x4d41be81170276 0x402a817301be)) (q (w 0x6dc00f8c408013 0x28e453287af0366 0x28840b68033100e 0x2447485db04da) (w 0x1d140b8842f0006 0x40148b1511fe 0x10542978bfa8013 0x1fbc22582f512fa))))) (q (q (q (q (w 0x202425a84b90ffa 0x28840b680671006 0x5cc2d888ef0042 0x188413a874500aa) (w 0x23fc001800911f6 0x5e0008029162a 0xa0a00ec2ad0051 0x23ec47486210bae)) (q (w 0x2c54004801711fe 0x400e80290006 0x185c31480108013 0x4c3d489050c16) (w 0x202c49787d710d2 0x1d140b68805100e 0x4ec225891911fe 0xdf447781170042))) (q (q (w 0x1a2406f813502e6 0x7401481710006 0x4600080550012 0x51422580e91231) (w 0x97447f884901e6 0x23ec67a8805125e 0x2400e80550022 0x276a008c0290006)) (q (w 0x283c0968057011e 0x1ebc3eb886902d2 0x201c40581b3036e 0x13340b68a651472) (w 0xc13681710e8a 0x4e00080330052 0x246403a8bc90069 0x5e00682fb006e)))) (q (q (q (w 0x1fbc11284f5115d 0x201c40487d7103e 0x23fc00b88fb19ea 0x23a42ed826d0026) (w 0xa400e80090022 0x237400580010006 0x2e0a788dc8013 0x1dc2004c0290012)) (q (w 0x2ebc32a81010982 0x1a3c0f2876b0e02 0x24bc3d787ef01aa 0x201c40488ef0042) (w 0x1041368621100a 0x23ec68f816312a2 0x1bc00281410922 0x7401480030012))) (q (q (w 0x77404d40118002 0x1e410d80a501fe 0x6240a5844b007a 0x3400183bd0846) (w 0x4e000800909d2 0x1b5200bc1230895 0xe2c00c881b09fa 0x444049834301fa)) (q (w 0x5c36b8415084a 0x13a42308013024a 0x400683710012 0x108c26d844a8027) (w 0x1f408640198012 0x49407880150222 0x220c20183430032 0x4c0b1803f104a)))))) (q (q (q (q (w 0x8465488fb003a 0xcc014800304da 0xdec06688ef0df2 0x3400888e90012) (w 0x3fc0c940138002 0xbc00c803d014a 0x2400684230312 0xfb40ef8c6e802b)) (q (w 0xe2c568881b103a 0x105409d844d0686 0x16c42748015002e 0xa43a1827506e2) (w 0xcc2eb80030c42 0x23bc0098689073a 0x23a4004837b019a 0x56000800d0022))) (q (q (w 0x6dc11d801b1241 0x22a405a80b30366 0xfc5328a391106 0x74019801502c6) (w 0x33447783710b62 0x9d4006800906f6 0xc31080290e86 0x4447480130bae)) (q (w 0xdb2008c8dd0002 0x23ec68f8951096a 0x23a403780050252 0x10400188ef08f6) (w 0xa4008846f07c6 0x3ca001c8dd0012 0x2c2c00387a30076 0x24001800d11fe)))) (w 0x400780290016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h74 h84 h90 h91 h94 h122 h123 h124 h125
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2465525 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,Z2048,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z366 71),Z3791,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,Z2238,Z2850⟩,⟨⟨Z644,(R (R Z4166 u60 60) u124 124),Z644,Z644⟩,(R u91 Z1584 91),Z2385,(R Z3182 u30 30)⟩,⟨Z795,Z1819,Z2560,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1083,(R u121 Z2093 121),Z2768⟩,⟨⟨Z444,Z3828,Z444,Z444⟩,(R u91 (R Z1388 u89 89) 91),(R u37 Z2278 37),Z2897⟩,⟨(R Z678 u30 30),Z1616,Z2420,Z3237⟩,⟨Z833,Z1860,(R Z2588 u122 122),Z3417⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3710,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R u7 Z1137 7),Z2145,Z2794⟩,⟨⟨(R u91 Z529 91),Z3877,(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1469 u30 30),Z2339,(R u57 Z2919 57)⟩,⟨(R u71 Z736 71),Z1657,Z2467,Z3278⟩,⟨(R u90 Z899 90),Z1905,Z2633,Z3456⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3758,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),Z2196,Z2817⟩,⟨⟨Z591,(R (R Z4014 u60 60) u124 124),Z591,Z591⟩,(R u94 (R u90 Z1543 90) 94),Z2361,(R u57 Z3010 57)⟩,⟨Z769,Z1753,(R u57 Z2490 57),Z3317⟩,⟨(R u20 Z973 20),(R u101 Z1939 101),(R u20 Z2663 20),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,Z2053,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z370 71),Z3803,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1229 u84 84),Z2253,Z2859⟩,⟨(R Z651 u69 69),Z1589,Z2392,(R u94 Z3200 94)⟩,⟨Z802,Z1839,Z2565,Z3375⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3663,(R u20 Z155 20),(R u20 Z155 20)⟩,(R Z1100 u30 30),(R u121 Z2106 121),Z2773⟩,⟨⟨Z455,Z3832,Z455,Z455⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u101 Z2307 101),Z2902⟩,⟨(R u94 Z694 94),(R Z1629 u30 30),(R Z2432 u103 103),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z849 65),Z1866,(R Z2593 u122 122),Z3430⟩⟩,⟨⟨⟨Z262,Z3716,Z262,Z262⟩,(R u7 Z1145 7),(R (R Z2167 u74 74) u122 122),Z2798⟩,⟨⟨(R Z541 u67 67),Z3881,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1473,Z2343,(R u57 Z2923 57)⟩,⟨(R u71 Z745 71),Z1726,Z2474,(R Z3289 u60 60)⟩,⟨(R u90 Z910 90),(R u37 Z1909 37),(R Z2644 u123 123),Z3477⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3762,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1184,(R Z2220 u123 123),(R Z2830 u39 39)⟩,⟨⟨(R Z596 u74 74),(R (R Z4111 u60 60) u124 124),(R Z596 u74 74),(R Z596 u74 74)⟩,Z1553,Z2368,(R u57 Z3110 57)⟩,⟨Z773,(R Z1760 u97 97),(R u57 Z2503 57),Z3322⟩,⟨(R u20 Z981 20),Z2011,Z2676,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1056,Z2057,Z2757⟩,⟨⟨(R u1 Z392 1),Z3818,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),Z2260,Z2882⟩,⟨Z659,Z1595,(R Z2406 u39 39),Z3221⟩,⟨Z806,Z1845,Z2570,Z3386⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3670,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u94 Z1113 94),Z2126,Z2783⟩,⟨⟨Z494,Z3854,Z494,Z494⟩,(R u91 (R u90 Z1421 90) 91),(R u101 Z2320 101),Z2909⟩,⟨(R u7 Z714 7),(R u94 Z1633 94),Z2456,(R (R Z3263 u123 123) u125 125)⟩,⟨Z864,Z1870,Z2616,Z3436⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3724,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1151,Z2183,Z2804⟩,⟨⟨Z567,Z3886,Z567,Z567⟩,(R u94 (R u90 Z1531 90) 94),Z2347,(R u57 Z2927 57)⟩,⟨(R u71 Z751 71),Z1730,Z2480,Z3298⟩,⟨(R u20 Z924 20),(R u37 Z1914 37),Z2648,Z3505⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3776,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u20 Z1195 20),Z2224,Z2834⟩,⟨⟨Z602,Z4145,Z602,Z602⟩,Z1562,Z2372,(R u57 Z3117 57)⟩,⟨Z777,Z1773,(R u121 Z2525 121),Z3327⟩,⟨(R u20 Z991 20),Z2025,(R (R Z2697 u84 84) u124 124),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1073 u69 69),(R u57 Z2070 57),Z2764⟩,⟨⟨(R u65 Z428 65),Z3824,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u91 Z1372 91),(R Z2270 u124 124),Z2886⟩,⟨Z667,Z1606,Z2412,Z3233⟩,⟨(R u1 Z814 1),Z1849,Z2577,Z3397⟩⟩,⟨⟨⟨Z182,Z3691,Z182,Z182⟩,Z1125,Z2141,Z2790⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z3873,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1447,Z2332,(R u57 Z2915 57)⟩,⟨(R u7 Z722 7),(R u94 Z1643 94),Z2461,Z3268⟩,⟨(R u20 Z877 20),(R u101 Z1891 101),Z2624,Z3446⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3752,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2192,Z2810⟩,⟨⟨Z571,Z3954,Z571,Z571⟩,(R u94 (R u90 Z1537 90) 94),Z2353,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨Z761,Z1749,Z2485,Z3305⟩,⟨(R u91 Z958 91),(R u101 Z1933 101),(R u20 Z2654 20),Z3512⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3783,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u20 Z1200 20),Z2230,Z2841⟩,⟨⟨(R Z621 u5 5),(R (R Z4159 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1578 u27 27),Z2379,Z3158⟩,⟨Z788,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2541,Z3337⟩,⟨(R u20 Z995 20),Z2031,(R u37 Z2710 37),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3614,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1030,Z2049,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z3792,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1223,Z2241,(R Z2855 u103 103)⟩,⟨(R Z646 u69 69),(R u91 Z1585 91),Z2386,(R Z3183 u30 30)⟩,⟨Z797,Z1822,Z2562,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1092,(R u121 Z2096 121),Z2770⟩,⟨⟨Z447,Z3829,Z447,Z447⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u37 Z2291 37),Z2898⟩,⟨(R u94 Z681 94),Z1624,Z2424,Z3246⟩,⟨(R u65 Z840 65),Z1862,(R Z2589 u122 122),Z3424⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3712,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,(R u7 Z1139 7),Z2148,Z2795⟩,⟨⟨(R u91 Z531 91),Z3878,(R u91 Z531 91),(R u91 Z531 91)⟩,(R Z1470 u30 30),Z2340,(R u57 Z2920 57)⟩,⟨(R u71 Z739 71),Z1712,Z2468,Z3279⟩,⟨(R u90 Z907 90),(R u37 Z1906 37),Z2639,Z3458⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3759,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1175 71),Z2197,Z2821⟩,⟨⟨(R Z593 u74 74),(R (R Z4062 u60 60) u124 124),(R Z593 u74 74),(R Z593 u74 74)⟩,(R u94 (R u90 Z1544 90) 94),Z2362,(R u57 Z3011 57)⟩,⟨Z770,Z1754,(R u57 Z2493 57),Z3318⟩,⟨(R u20 Z976 20),(R u101 Z1940 101),(R u20 Z2666 20),Z3527⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3618,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1038,Z2054,Z2753⟩,⟨⟨Z386,Z3805,Z386,Z386⟩,(R Z1230 u84 84),Z2254,Z2862⟩,⟨Z652,(R u91 Z1590 91),Z2394,(R u94 Z3204 94)⟩,⟨Z803,Z1842,Z2566,Z3382⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3665,(R u20 Z157 20),(R u20 Z157 20)⟩,(R Z1101 u30 30),(R u121 Z2109 121),Z2776⟩,⟨⟨Z458,Z3833,Z458,Z458⟩,Z1394,(R u101 Z2311 101),Z2906⟩,⟨(R Z700 u74 74),(R Z1630 u30 30),(R Z2434 u103 103),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z853 65),Z1867,Z2594,Z3432⟩⟩,⟨⟨⟨Z264,Z3718,Z264,Z264⟩,(R u7 Z1146 7),(R (R Z2168 u74 74) u122 122),Z2799⟩,⟨⟨Z546,Z3882,Z546,Z546⟩,(R u94 Z1475 94),Z2344,(R u57 Z2924 57)⟩,⟨(R u71 Z746 71),Z1727,Z2476,Z3292⟩,⟨(R Z913 u84 84),(R u37 Z1910 37),(R Z2645 u123 123),Z3488⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3763,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u20 Z1187 20),(R Z2221 u123 123),(R Z2831 u39 39)⟩,⟨⟨Z597,Z4112,Z597,Z597⟩,Z1555,Z2369,(R u57 Z3111 57)⟩,⟨Z774,(R Z1761 u97 97),(R u121 Z2516 121),Z3323⟩,⟨(R u20 Z982 20),Z2022,Z2679,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1058,(R Z2059 u103 103),Z2758⟩,⟨⟨(R u1 Z398 1),Z3820,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1254 57),Z2262,Z2883⟩,⟨Z661,(R u91 Z1597 91),(R Z2408 u39 39),Z3230⟩,⟨Z807,Z1846,Z2571,Z3388⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3675,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u94 Z1116 94),Z2138,Z2784⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,(R u91 (R u90 Z1423 90) 91),(R Z2325 u125 125),Z2910⟩,⟨(R u7 Z716 7),(R u94 Z1634 94),Z2458,Z3264⟩,⟨(R u20 Z865 20),(R u37 Z1875 37),Z2617,Z3439⟩⟩,⟨⟨⟨Z284,Z3733,Z284,Z284⟩,(R u71 Z1161 71),Z2188,Z2806⟩,⟨⟨Z568,Z3888,Z568,Z568⟩,(R u94 (R u90 Z1532 90) 94),Z2348,(R u57 Z2928 57)⟩,⟨Z754,Z1732,Z2482,Z3299⟩,⟨Z930,(R u37 Z1915 37),Z2650,Z3508⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3778,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,Z2225,Z2836⟩,⟨⟨Z605,(R (R Z4150 u60 60) u124 124),Z605,Z605⟩,Z1563,Z2373,(R u57 Z3118 57)⟩,⟨Z778,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2529 121),Z3328⟩,⟨(R u20 Z992 20),Z2028,(R (R Z2698 u84 84) u124 124),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1074 u69 69),(R u57 Z2074 57),Z2765⟩,⟨⟨(R u65 Z431 65),Z3825,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u91 Z1373 91),(R Z2273 u124 124),Z2887⟩,⟨Z670,Z1611,Z2414,Z3234⟩,⟨(R u1 Z817 1),Z1852,Z2580,Z3403⟩⟩,⟨⟨⟨Z185,Z3696,Z185,Z185⟩,Z1129,Z2142,Z2791⟩,⟨⟨(R u91 Z522 91),Z3874,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1459,Z2333,(R u57 Z2916 57)⟩,⟨(R u7 Z723 7),(R u94 Z1644 94),Z2462,Z3272⟩,⟨(R u20 Z880 20),(R u101 Z1892 101),Z2627,Z3449⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3754,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1169 71),Z2193,Z2811⟩,⟨⟨Z572,Z3956,Z572,Z572⟩,(R u94 (R u90 Z1538 90) 94),Z2356,(R u57 Z2951 57)⟩,⟨Z764,Z1750,Z2486,Z3310⟩,⟨(R u91 Z961 91),(R u101 Z1936 101),(R u20 Z2657 20),Z3515⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3784,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u20 Z1201 20),Z2232,Z2843⟩,⟨⟨(R Z625 u5 5),(R (R Z4162 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1579 u27 27),Z2380,Z3179⟩,⟨Z790,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2553,Z3339⟩,⟨(R u20 Z996 20),(R Z2033 u39 39),(R u37 Z2716 37),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,Z2051,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z368 71),Z3793,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1224,Z2250,(R Z2856 u103 103)⟩,⟨(R Z647 u69 69),(R u91 Z1586 91),Z2388,(R Z3184 u30 30)⟩,⟨Z799,Z1831,Z2563,Z3372⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3660,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1097 u30 30),(R u121 Z2100 121),Z2771⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2299,Z2900⟩,⟨(R u94 Z686 94),(R Z1627 u30 30),Z2427,Z3247⟩,⟨(R u65 Z843 65),Z1864,(R Z2591 u122 122),Z3425⟩⟩,⟨⟨⟨Z247,Z3713,Z247,Z247⟩,(R u7 Z1141 7),(R Z2164 u122 122),Z2796⟩,⟨⟨(R u91 Z535 91),Z3879,(R u91 Z535 91),(R u91 Z535 91)⟩,(R Z1471 u30 30),Z2341,(R u57 Z2921 57)⟩,⟨(R u71 Z740 71),Z1723,Z2471,Z3280⟩,⟨(R u90 Z908 90),(R u37 Z1907 37),(R Z2641 u123 123),Z3467⟩⟩,⟨⟨⟨Z334,Z3760,Z334,Z334⟩,Z1182,(R Z2217 u123 123),Z2824⟩,⟨⟨(R Z594 u74 74),(R (R Z4076 u60 60) u124 124),(R Z594 u74 74),(R Z594 u74 74)⟩,(R u94 (R u90 Z1545 90) 94),Z2366,(R u57 Z3013 57)⟩,⟨Z771,Z1755,(R u57 Z2497 57),Z3319⟩,⟨(R u20 Z977 20),(R u101 Z1941 101),(R Z2668 u60 60),Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,(R Z1046 u5 5),Z2055,Z2754⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,(R Z1231 u84 84),Z2256,Z2871⟩,⟨Z654,(R u91 Z1592 91),Z2401,(R (R Z3205 u122 122) u125 125)⟩,⟨Z804,Z1843,Z2567,Z3384⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3666,(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1102 u30 30),(R Z2112 u97 97),Z2780⟩,⟨⟨(R Z465 u26 26),Z3835,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u20 Z1411 20),(R u101 Z2313 101),Z2907⟩,⟨(R u7 Z710 7),Z1631,Z2435,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z856 65),Z1868,Z2613,Z3433⟩⟩,⟨⟨⟨Z267,Z3719,Z267,Z267⟩,(R u7 Z1148 7),(R (R Z2169 u74 74) u122 122),Z2802⟩,⟨⟨Z548,Z3883,Z548,Z548⟩,(R (R Z1499 u89 89) u125 125),Z2345,(R u57 Z2925 57)⟩,⟨(R u71 Z748 71),Z1728,Z2477,Z3293⟩,⟨Z917,(R u37 Z1912 37),(R Z2646 u123 123),Z3500⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3764,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u20 Z1193 20),(R Z2222 u123 123),(R Z2832 u39 39)⟩,⟨⟨(R Z598 u74 74),(R (R Z4137 u60 60) u124 124),(R Z598 u74 74),(R Z598 u74 74)⟩,Z1556,Z2370,(R u57 Z3112 57)⟩,⟨Z775,(R Z1763 u97 97),(R u121 Z2519 121),Z3324⟩,⟨(R u20 Z985 20),Z2023,Z2685,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1070 u69 69),Z2064,Z2760⟩,⟨⟨Z410,Z3821,Z410,Z410⟩,(R u94 (R u90 Z1325 90) 94),Z2264,Z2884⟩,⟨Z663,(R u91 Z1598 91),Z2409,Z3231⟩,⟨Z810,Z1847,Z2573,Z3390⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3689,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u94 Z1119 94),Z2139,Z2786⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,(R u91 Z1426 91),Z2329,Z2911⟩,⟨(R u7 Z719 7),(R u94 Z1635 94),Z2459,Z3266⟩,⟨(R u20 Z868 20),(R u37 Z1885 37),Z2618,Z3443⟩⟩,⟨⟨⟨Z287,Z3739,Z287,Z287⟩,(R u71 Z1163 71),Z2189,Z2807⟩,⟨⟨Z569,Z3889,Z569,Z569⟩,(R u94 (R u90 Z1533 90) 94),Z2349,(R u57 Z2929 57)⟩,⟨Z758,(R Z1734 u33 33),Z2483,Z3300⟩,⟨(R (R Z943 u3 3) u27 27),Z1931,(R u20 Z2651 20),Z3509⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3780,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1197,Z2227,Z2837⟩,⟨⟨Z609,Z4154,Z609,Z609⟩,Z1568,Z2374,(R u57 Z3123 57)⟩,⟨Z780,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z2532 121),Z3333⟩,⟨(R u20 Z993 20),Z2029,Z2700,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R u57 Z2076 57),Z2766⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3826,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u91 Z1375 91),(R Z2274 u124 124),Z2888⟩,⟨(R Z675 u30 30),Z1613,Z2415,Z3235⟩,⟨(R u1 Z823 1),Z1854,Z2583,Z3408⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3707,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u7 Z1132 7),Z2143,Z2792⟩,⟨⟨Z523,Z3875,Z523,Z523⟩,Z1461,Z2335,(R u57 Z2917 57)⟩,⟨(R u7 Z725 7),(R u94 Z1645 94),Z2463,Z3273⟩,⟨(R Z889 u26 26),(R u101 Z1901 101),Z2630,Z3452⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3756,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2194,Z2813⟩,⟨⟨Z579,(R (R Z3957 u60 60) u124 124),Z579,Z579⟩,(R u94 (R u90 Z1539 90) 94),Z2358,(R u57 Z2952 57)⟩,⟨Z765,Z1751,Z2487,(R Z3313 u124 124)⟩,⟨(R (R Z966 u67 67) u84 84),(R u101 Z1937 101),Z2659,Z3517⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3786,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1202,Z2234,Z2845⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,(R u91 Z1580 91),Z2382,(R Z3180 u30 30)⟩,⟨Z791,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2557,Z3351⟩,⟨Z1023,(R Z2034 u39 39),Z2722,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z2052,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3801,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1228,Z2251,(R Z2858 u103 103)⟩,⟨(R Z649 u69 69),Z1588,Z2389,(R u94 Z3199 94)⟩,⟨Z801,Z1836,Z2564,Z3373⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,(R Z1098 u30 30),(R u121 Z2102 121),Z2772⟩,⟨⟨Z453,Z3831,Z453,Z453⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u101 Z2304 101),Z2901⟩,⟨(R u94 Z688 94),(R Z1628 u30 30),(R Z2430 u103 103),Z3257⟩,⟨(R u65 Z847 65),Z1865,(R Z2592 u122 122),Z3427⟩⟩,⟨⟨⟨Z261,Z3715,Z261,Z261⟩,(R u7 Z1143 7),(R (R Z2166 u74 74) u122 122),Z2797⟩,⟨⟨(R u91 Z538 91),Z3880,(R u91 Z538 91),(R u91 Z538 91)⟩,(R Z1472 u30 30),Z2342,(R u57 Z2922 57)⟩,⟨(R u71 Z742 71),Z1724,Z2473,Z3284⟩,⟨Z909,(R u37 Z1908 37),(R Z2642 u123 123),Z3469⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3761,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u20 Z1183 20),(R Z2219 u123 123),(R Z2829 u39 39)⟩,⟨⟨(R Z595 u74 74),Z4110,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u94 Z1550 94),Z2367,(R u57 Z3106 57)⟩,⟨Z772,Z1758,(R u57 Z2499 57),Z3321⟩,⟨(R u20 Z978 20),Z1957,Z2674,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),Z2056,Z2755⟩,⟨⟨(R u1 Z389 1),Z3816,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1234 u84 84),Z2258,Z2881⟩,⟨Z657,Z1594,(R Z2404 u39 39),Z3211⟩,⟨Z805,Z1844,Z2568,Z3385⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,(R u94 Z1104 94),Z2117,Z2781⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,(R (R (R Z1417 u26 26) u27 27) u60 60),(R u101 Z2317 101),Z2908⟩,⟨(R u7 Z713 7),(R Z1632 u30 30),Z2437,(R Z3262 u123 123)⟩,⟨(R Z859 u89 89),Z1869,Z2615,Z3434⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3722,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1149 7),Z2170,Z2803⟩,⟨⟨Z551,Z3885,Z551,Z551⟩,(R u94 (R u90 Z1527 90) 94),Z2346,(R u57 Z2926 57)⟩,⟨(R u71 Z749 71),Z1729,Z2479,Z3294⟩,⟨(R u20 Z921 20),(R u37 Z1913 37),Z2647,Z3501⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3775,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u20 Z1194 20),Z2223,Z2833⟩,⟨⟨Z599,(R (R Z4144 u60 60) u124 124),Z599,Z599⟩,Z1557,Z2371,(R u57 Z3116 57)⟩,⟨Z776,Z1765,(R u121 Z2523 121),Z3325⟩,⟨(R u20 Z986 20),Z2024,(R (R Z2695 u84 84) u124 124),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z2762⟩,⟨⟨(R u65 Z424 65),Z3823,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z2267,Z2885⟩,⟨Z665,Z1603,Z2411,Z3232⟩,⟨Z811,Z1848,Z2574,Z3394⟩⟩,⟨⟨⟨Z178,Z3690,Z178,Z178⟩,(R u94 Z1120 94),Z2140,Z2788⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z3868,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u90 Z1432 90),Z2330,(R u57 Z2914 57)⟩,⟨(R u7 Z720 7),(R u94 Z1636 94),Z2460,Z3267⟩,⟨(R u20 Z876 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2619,Z3445⟩⟩,⟨⟨⟨Z288,Z3746,Z288,Z288⟩,(R u71 Z1165 71),Z2191,Z2808⟩,⟨⟨Z570,Z3952,Z570,Z570⟩,(R u94 Z1534 94),Z2351,(R u121 Z2942 121)⟩,⟨Z759,(R Z1735 u33 33),Z2484,Z3304⟩,⟨(R u91 Z954 91),(R u101 Z1932 101),Z2653,Z3510⟩⟩,⟨⟨⟨Z360,Z3782,Z360,Z360⟩,(R u20 Z1199 20),Z2228,Z2839⟩,⟨⟨Z618,(R (R Z4155 u60 60) u124 124),Z618,Z618⟩,Z1569,Z2377,(R u57 Z3124 57)⟩,⟨Z785,Z1799,(R Z2537 u97 97),Z3335⟩,⟨(R u20 Z994 20),Z2030,(R u37 Z2703 37),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u57 Z2080 57),Z2767⟩,⟨⟨Z441,Z3827,Z441,Z441⟩,(R u91 Z1384 91),Z2276,Z2889⟩,⟨(R Z676 u30 30),Z1614,Z2418,Z3236⟩,⟨(R u1 Z828 1),Z1858,Z2586,Z3410⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3708,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u7 Z1135 7),Z2144,Z2793⟩,⟨⟨(R u91 Z525 91),Z3876,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1462,Z2336,(R u57 Z2918 57)⟩,⟨Z728,Z1650,Z2465,Z3274⟩,⟨(R u90 Z895 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2632,Z3454⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3757,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2195,Z2815⟩,⟨⟨Z581,(R (R Z3977 u60 60) u124 124),Z581,Z581⟩,(R u94 Z1542 94),Z2359,(R u57 Z2954 57)⟩,⟨Z768,Z1752,Z2488,(R Z3316 u124 124)⟩,⟨(R u20 Z972 20),(R u101 Z1938 101),(R u20 Z2660 20),Z3519⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3787,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2236,Z2847⟩,⟨⟨Z632,(R (R Z4165 u60 60) u124 124),Z632,Z632⟩,Z1583,Z2383,(R Z3181 u30 30)⟩,⟨Z794,Z1818,Z2559,Z3352⟩,⟨Z1025,(R Z2035 u39 39),(R u101 Z2729 101),Z3612⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
