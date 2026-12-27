import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2455598 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 59930162274341) (lf 3359091)) (node (lf 3288473609) (lf 7010609527555859234970) (lf 1957999) (lf 10469670940)) (node (lf 2214846487) (lf 17114325179) (lf 17114816699) (lf 13893107776)) (node (lf 8412526040113757855906) (lf 663631) (lf 3359011) (lf 139653412798566))) (node (node (lf 11074084997) (lf 106114751766673) (lf 15504007335) (lf 12080021511)) (node (lf 46732801122323) (lf 68723570860061) (lf 1974385) (lf 11275075624)) (node (lf 18143888220177) (lf 581699) (lf 140204511707326) (lf 15301640259)) (node (lf 26940786647049) (lf 46734814781461) (lf 3473717) (lf 26940786647049))) (node (node (lf 40134925950981) (lf 1466531) (lf 16040943787) (lf 15435874311)) (node (lf 1302679) (lf 103916399665309) (lf 974899) (lf 126455380754476)) (node (lf 11476983971) (lf 1630279) (lf 3252619) (lf 17046683720)) (node (lf 129205167038635) (lf 16846135515) (lf 3490121) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 12819259559) (lf 139104396091627) (lf 1695768)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 7852564533) (lf 139650057355316)) (node (lf 55528894341157) (lf 1794255) (lf 3358995) (lf 15301640276)) (node (lf 6936768500368374268044) (lf 17114587355) (lf 3490145) (lf 6936768500368374268044)))) (node (node (node (lf 1597573) (lf 35737416605737) (lf 13134604253569890156580) (lf 3187075)) (node (lf 11879587985) (lf 9224218816401005428890) (lf 140203907735787) (lf 131951865233436)) (node (lf 10805829787) (lf 1581121) (lf 114852565098911132447113276) (lf 126456722931776)) (node (lf 1368103) (lf 1712335) (lf 3408169) (lf 1368103))) (node (node (lf 13221666949) (lf 132504104607913) (lf 1974503) (lf 12886007872)) (node (lf 46732801155093) (lf 35738221912093) (lf 16175194349) (lf 138549740404776)) (node (lf 53330676293657) (lf 1630403) (lf 8523849841) (lf 16107044931)) (node (lf 10920724715757726105608) (lf 12544308438262509879316) (lf 3440955) (lf 10920724715757726105608))) (node (node (lf 92918464454789) (lf 1482805) (lf 68727060930667) (lf 16912539772)) (node (lf 10330428900450345598996) (lf 139100906021021) (lf 811091) (lf 102266661453876)) (node (lf 8338730055520019054755) (lf 1477224663142154308) (lf 3416479) (lf 1695840)) (node (lf 1417261) (lf 53332555817045) (lf 3260747) (lf 1417261))) (node (node (lf 9961593105864873607174) (lf 11946737814) (lf 139104127639725) (lf 15435874328)) (node (lf 85837127663781805736280084) (lf 69823350956091) (lf 2056315) (lf 13893058618)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 3277079) (lf 17046683732)) (node (lf 8707709974640019669132) (lf 12986944728738600452128) (lf 3391845) (lf 8707709974640019669132)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 15906676901) (lf 3473789)) (node (lf 10134659219) (lf 35738222026797) (lf 140203773485287) (lf 98967321215016)) (node (lf 10671579287) (lf 96716463925156082222497824) (lf 139105000063196) (lf 589891)) (node (lf 11342766243) (lf 1712209) (lf 3522857) (lf 11342766243))) (node (node (lf 319495) (lf 3557187619) (lf 1974441) (lf 1105999)) (node (lf 99516339626117) (lf 68723570810925) (lf 1085498367919390896) (lf 105564659515436)) (node (lf 105563922088092) (lf 46734412161093) (lf 8523751489) (lf 647240)) (node (lf 11879653543) (lf 1728663) (lf 3547567) (lf 11879653543))) (node (node (lf 24740957888517) (lf 93091568007182266614972436) (lf 62129722662989) (lf 11543085080)) (node (lf 32437673631771) (lf 106115557073053) (lf 2056419) (lf 12080242740)) (node (lf 55528088969251) (lf 647245) (lf 3547567) (lf 15436734566)) (node (lf 90673421238059478307602444) (lf 68725987057693) (lf 3424597) (lf 90673421238059478307602444))) (node (node (lf 1433735) (lf 35737953542169) (lf 139104396091565) (lf 92369446043676)) (node (lf 121506840682651) (lf 140200686117051) (lf 8255266875) (lf 126456320278586)) (node (lf 95119098552453) (lf 5167947789) (lf 3490073) (lf 16912449632)) (node (lf 11879702695) (lf 6913024035) (lf 3539301) (lf 11879702695)))) (node (node (node (lf 872488965) (lf 132504104607919) (lf 13208400242012121219110) (lf 10470088732)) (node (lf 7748434236364146507923) (lf 33539064504349) (lf 8855513644349823500462) (lf 11274879016)) (node (lf 14966841503) (lf 869299194305052832) (lf 139104060407996) (lf 688195)) (node (lf 15503515811) (lf 6107603027) (lf 3522861) (lf 15503515811))) (node (node (lf 1368199) (lf 12550840499) (lf 15906726115) (lf 786439)) (node (lf 1237015) (lf 106115557187757) (lf 958547) (lf 13892943916)) (node (lf 11208532131) (lf 55531042021381) (lf 8389402689) (lf 15301640264)) (node (lf 32438613270563) (lf 1794139) (lf 3260743) (lf 32438613270563))) (node (node (lf 95117487743109) (lf 103366241173652) (lf 62129722466349) (lf 548888)) (node (lf 102815008792731) (lf 139100905971885) (lf 8389566565) (lf 125356405981236)) (node (lf 55528357437477) (lf 1695949) (lf 3211535) (lf 16913129596)) (node (lf 103915460059301) (lf 139103053652125) (lf 3277149) (lf 103915460059301))) (node (node (lf 927837191354318982) (lf 94905178124558541550665754) (lf 130307497500845) (lf 105563585773596)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 16980599003) (lf 12885450816)) (node (lf 125906229502117) (lf 15906611405) (lf 3391773) (lf 138553766936676)) (node (lf 12819226795) (lf 15772442787) (lf 3162479) (lf 12819226795))))) (node (node (node (node (lf 1106053) (lf 8781505959783715651750) (lf 13134604257418382426180) (lf 3252619)) (node (lf 5435957257) (lf 9224227824150620029098) (lf 69826572574827) (lf 10469769244)) (node (lf 4228128799) (lf 17114325167) (lf 16846250171) (lf 12885590080)) (node (lf 8412490009117514285188) (lf 647239) (lf 3211559) (lf 138554572243056))) (node (node (lf 10000375941) (lf 132504104607917) (lf 16040911015) (lf 12080701492)) (node (lf 29139004497941) (lf 35738221977645) (lf 7584194641) (lf 125355600674856)) (node (lf 35736342732825) (lf 680003) (lf 140204511576254) (lf 15302418532)) (node (lf 89462576903014139050622984) (lf 51132995510293) (lf 3506485) (lf 89462576903014139050622984))) (node (node (lf 22541666230281) (lf 1466515) (lf 9224444023324234498218) (lf 15436144742)) (node (lf 31337759285257) (lf 139100906021045) (lf 1007715) (lf 131952938975276)) (node (lf 15235080355) (lf 12027628456416746422278) (lf 3285391) (lf 688207)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3539273) (lf 1053937981860438178))) (node (node (lf 647185) (lf 12819161239) (lf 132507057873069) (lf 688152)) (node (lf 981871590655615122) (lf 1564735) (lf 7852433461) (lf 105565599039546)) (node (lf 55528894275589) (lf 1925327) (lf 3490067) (lf 15435874388)) (node (lf 8707709976289488486564) (lf 17114587295) (lf 3514795) (lf 8707709976289488486564)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 13134604257418382180388) (lf 3219847)) (node (lf 7674638256168252833928) (lf 9224227823600260169882) (lf 140203907735783) (lf 138548935098396)) (node (lf 10805829783) (lf 4362592313) (lf 139105067180253) (lf 131954281152576)) (node (lf 56627600613411) (lf 1695943) (lf 3424553) (lf 56627600613411))) (node (node (lf 13221798021) (lf 132504104607889) (lf 1892521) (lf 1597575)) (node (lf 46731190509573) (lf 68723839311917) (lf 16175194321) (lf 139649252048936)) (node (lf 106113677910173) (lf 1728707) (lf 8523849825) (lf 16107724912)) (node (lf 10920724719606218145800) (lf 12544308434414017740820) (lf 3350935) (lf 10920724719606218145800))) (node (node (lf 92368171745412) (lf 93089501971846011145191444) (lf 68726792478821) (lf 17046757502)) (node (lf 10330428896601853558792) (lf 106115557138605) (lf 811059) (lf 105565196386356)) (node (lf 1351717) (lf 1477220814650114056) (lf 3449251) (lf 15301640271)) (node (lf 59926672416811) (lf 53332555767885) (lf 3342667) (lf 59926672416811))) (node (node (lf 1302673) (lf 12752044182) (lf 139104396091621) (lf 16107044888)) (node (lf 85837127663781805736230924) (lf 12953575611) (lf 8523849851) (lf 12482936890)) (node (lf 125905692565667) (lf 1679437) (lf 3408153) (lf 15301640288)) (node (lf 8707709976289488437388) (lf 6913040483) (lf 3424613) (lf 8707709976289488437388)))) (node (node (node (lf 1597603) (lf 106114751783085) (lf 1062975421309026468) (lf 3383707)) (node (lf 10403094675) (lf 35738222026781) (lf 140203773485231) (lf 102265856147496)) (node (lf 14966579355) (lf 869299194305052832) (lf 139105000063164) (lf 1597512)) (node (lf 127004935774371) (lf 62128917192777) (lf 3391789) (lf 127004935774371))) (node (node (lf 581639) (lf 3557187603) (lf 131956832239784) (lf 1695879)) (node (lf 85771907383428) (lf 68723570810909) (lf 974965) (lf 13087637548)) (node (lf 105563922071696) (lf 55531042054213) (lf 8523620417) (lf 1695816)) (node (lf 792726454291169416) (lf 1826967) (lf 3178821) (lf 792726454291169416))) (node (node (lf 42334217805837) (lf 93091568025196665124454420) (lf 62129722662957) (lf 12080021528)) (node (lf 32437539397651) (lf 139101174472877) (lf 2056403) (lf 13893009460)) (node (lf 55528894275619) (lf 745551) (lf 3178765) (lf 16107044943)) (node (lf 97318390292645) (lf 68725718556701) (lf 3473749) (lf 97318390292645))) (node (node (lf 1433759) (lf 31339638497305) (lf 132507057627309) (lf 94568469331996)) (node (lf 121506572230805) (lf 12953575599) (lf 8255135803) (lf 131953878499386)) (node (lf 99517145063557) (lf 14832771277) (lf 3522841) (lf 17046683744)) (node (lf 12819243183) (lf 15772459235) (lf 3359079) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 13208400238163494748198) (lf 11275395112)) (node (lf 1220629) (lf 68723570860085) (lf 9372026984762365821102) (lf 11274936360)) (node (lf 1318945) (lf 106115624206496) (lf 2089087) (lf 1597524)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 3375413) (lf 8486285992611741450374))) (node (node (lf 1630343) (lf 12148170915) (lf 15906726059) (lf 1106016)) (node (lf 17044108140563) (lf 106115557187741) (lf 958515) (lf 11543412780)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 7584096321) (lf 15435874376)) (node (lf 58827831877675) (lf 6241869851) (lf 3375433) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 99517749035156) (lf 68726792429645) (lf 1597464)) (node (lf 102814874558611) (lf 139100905971869) (lf 8389566549) (lf 126455917625396)) (node (lf 29139809902597) (lf 1679555) (lf 3244303) (lf 17046683727)) (node (lf 130303739125925) (lf 121510666272924) (lf 3244383) (lf 130303739125925))) (node (node (lf 1187857) (lf 105015911211163) (lf 139104127393965) (lf 13087506460)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 16980598971) (lf 13087801408)) (node (lf 125905692565637) (lf 14832738445) (lf 3440925) (lf 139653278580836)) (node (lf 16040452267) (lf 8634112179769926238370) (lf 3285391) (lf 16040452267))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 13134604257418382426148) (lf 3277175)) (node (lf 10805715085) (lf 9224227824150620029082) (lf 69826572574823) (lf 125354795368476)) (node (lf 2080595991) (lf 17114325151) (lf 16846119099) (lf 12885688384)) (node (lf 8412526037914533249156) (lf 778319) (lf 3227943) (lf 139654083887216))) (node (node (lf 11074117765) (lf 132503030833297) (lf 1071983720075411622) (lf 12483354682)) (node (lf 46731190542357) (lf 35738221977629) (lf 7584194609) (lf 126455112319016)) (node (lf 53328528777241) (lf 811075) (lf 140203706269886) (lf 15435874371)) (node (lf 10920724719606218145828) (lf 12544308438262509879364) (lf 3522869) (lf 10920724719606218145828))) (node (node (lf 40134926016521) (lf 12550824099) (lf 1941613) (lf 16107044871)) (node (lf 31338296188937) (lf 103916399599773) (lf 1007699) (lf 138550008840236)) (node (lf 12013887651) (lf 12027736546106338197510) (lf 3326211) (lf 1695828)) (node (lf 1053944579064430763) (lf 14967070875) (lf 3195211) (lf 1053944579064430763))) (node (node (lf 647199) (lf 12752142502) (lf 139104127639781) (lf 786456)) (node (lf 981886983952621714) (lf 35738356244527) (lf 8523800679) (lf 13087752250)) (node (lf 95119098552483) (lf 1794243) (lf 3211543) (lf 16107044948)) (node (lf 8707655931444491223180) (lf 1144036915530023070) (lf 3539297) (lf 8707655931444491223180)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 15906676963) (lf 3416479)) (node (lf 1812127763) (lf 1548349) (lf 132507192058031) (lf 139648446742556)) (node (lf 12819112095) (lf 4362592305) (lf 139105067180221) (lf 138551351017536)) (node (lf 56628003282983) (lf 1827023) (lf 3457321) (lf 56628003282983))) (node (node (lf 73735) (lf 8855234388183685070992) (lf 1974501) (lf 589831)) (node (lf 46732801187861) (lf 68723839311901) (lf 16175194289) (lf 98967589650476)) (node (lf 106113677893777) (lf 1859779) (lf 8523849793) (lf 16913031292)) (node (lf 10920724719606218129416) (lf 12544308438262509764628) (lf 3408193) (lf 10920724719606218129416))) (node (node (lf 1155085) (lf 93091568025198314593337380) (lf 59930565189677) (lf 10469212184)) (node (lf 10330428900450345598984) (lf 106115557138589) (lf 679987) (lf 13087703092)) (node (lf 24741763391523) (lf 1477224663142154248) (lf 3482023) (lf 15302516836)) (node (lf 59926403915789) (lf 68725987057749) (lf 3375445) (lf 59926403915789))) (node (node (lf 1433745) (lf 104465551376534) (lf 132507057823917) (lf 16912449560)) (node (lf 88521223397525) (lf 106115691405487) (lf 8389615675) (lf 12483035194)) (node (lf 125906229436579) (lf 6241755205) (lf 3424537) (lf 15435874400)) (node (lf 3288719399) (lf 7181475939) (lf 3457381) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 132503030849709) (lf 1892455) (lf 196615)) (node (lf 14161191059) (lf 68723839311931) (lf 140203773452463) (lf 105564391079976)) (node (lf 12819095703) (lf 106115624304816) (lf 139104999932092) (lf 1597519)) (node (lf 11745435815) (lf 132505178579089) (lf 3440941) (lf 11745435815))) (node (node (lf 1122439) (lf 3959840803) (lf 109412288176133265261609002) (lf 688135)) (node (lf 98966516703378) (lf 68723570745373) (lf 1007733) (lf 11543314476)) (node (lf 2617548835) (lf 46734143692805) (lf 8389533793) (lf 688200)) (node (lf 1400875) (lf 1630359) (lf 3162439) (lf 1400875))) (node (node (lf 9887797112474236461060) (lf 93091568025198314593222676) (lf 68727060930637) (lf 12482723864)) (node (lf 50031738724379) (lf 139101174472861) (lf 2056371) (lf 12080283700)) (node (lf 29140078370853) (lf 876623) (lf 3244301) (lf 16107823216)) (node (lf 97318390292621) (lf 105181121531399715726917660) (lf 3490133) (lf 97318390292621))) (node (node (lf 1695903) (lf 35737953443865) (lf 139104127590605) (lf 98966515908636)) (node (lf 103914654638229) (lf 12953575583) (lf 17114833147) (lf 138550948364346)) (node (lf 125906229469349) (lf 15906513101) (lf 3195163) (lf 126459138850916)) (node (lf 16040468655) (lf 15772475619) (lf 3408231) (lf 16040468655)))) (node (node (node (lf 4630618117) (lf 97318390276241) (lf 13208400242012120989734) (lf 11543085063)) (node (lf 46730922074131) (lf 33539064438813) (lf 9372026984762097385646) (lf 13892911144)) (node (lf 18144022470681) (lf 106115489988768) (lf 140204578824383) (lf 786499)) (node (lf 1384489) (lf 1794259) (lf 3391797) (lf 1384489))) (node (node (lf 22541666164741) (lf 12148170899) (lf 16040943843) (lf 15301640199)) (node (lf 1252017190627065862) (lf 139101174472891) (lf 974947) (lf 11543511084)) (node (lf 12013838499) (lf 125907840311429) (lf 3195139) (lf 16107044936)) (node (lf 102816082665643) (lf 14967087323) (lf 3408201) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 68726792429613) (lf 589848)) (node (lf 120409073885339) (lf 139100905906333) (lf 8389566517) (lf 131953475846196)) (node (lf 55528894308389) (lf 1794253) (lf 3260687) (lf 17047347326)) (node (lf 130304812884139) (lf 1826911) (lf 3408225) (lf 130304812884139))) (node (node (lf 1140957193) (lf 102816351084699) (lf 8855504637150434525356) (lf 10469572636)) (node (lf 8117414157133615939724) (lf 12819325103) (lf 17114816747) (lf 12885491776)) (node (lf 125906229436549) (lf 15906480269) (lf 3490077) (lf 131956831289446)) (node (lf 12819226791) (lf 1876069) (lf 3408241) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 35737416622121) (lf 13134568224772871192612) (lf 3449251)) (node (lf 11879456909) (lf 9224227824150619963546) (lf 110621361578709332567638062) (lf 126454307012636)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 2072701) (lf 125357211287616)) (node (lf 8412526040113757855876) (lf 909391) (lf 3375401) (lf 139654889193596))) (node (node (lf 11074183301) (lf 106114751733905) (lf 1892581) (lf 12885426183)) (node (lf 46730922074117) (lf 68723839311925) (lf 13577312605488510795824) (lf 131952670539816)) (node (lf 35736342700049) (lf 1614019) (lf 1148555359906676926) (lf 15436636262)) (node (lf 10920688686960707141640) (lf 12544200348022960848916) (lf 3359035) (lf 10920688686960707141640))) (node (node (lf 40134926082057) (lf 12550824083) (lf 62129722712165) (lf 16107233392)) (node (lf 10330320810210796666888) (lf 139100906021037) (lf 1007667) (lf 139649520484396)) (node (lf 15235113123) (lf 1035941177349128326) (lf 3350935) (lf 786511)) (node (lf 1053944579064422562) (lf 1810525) (lf 3244363) (lf 1053944579064422562))) (node (node (lf 647215) (lf 12752142486) (lf 130307900350637) (lf 15301640216)) (node (lf 1286173) (lf 35738356244511) (lf 205617131085926) (lf 12482838586)) (node (lf 99517145063587) (lf 1925339) (lf 3227927) (lf 16912449620)) (node (lf 8707709976289488486540) (lf 6510321697) (lf 3375461) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 15369789605) (lf 3441021)) (node (lf 82814444134824463330082835) (lf 35738222026805) (lf 140203907735727) (lf 94569274638376)) (node (lf 14966595743) (lf 4362592289) (lf 139104127525053) (lf 139650862661696)) (node (lf 10847144907794593103878) (lf 1958095) (lf 3506473) (lf 10847144907794593103878))) (node (node (lf 188423) (lf 3959857203) (lf 1876137) (lf 1105992)) (node (lf 99516339626131) (lf 33538661785629) (lf 16175177905) (lf 102266124582956)) (node (lf 88521290514576) (lf 1613893) (lf 8523751521) (lf 17047249022)) (node (lf 11342766245) (lf 1827027) (lf 3440961) (lf 11342766245))) (node (node (lf 24740957921293) (lf 93091568025198314593337364) (lf 68727060930661) (lf 11274616856)) (node (lf 10330428900450345582600) (lf 139101174472885) (lf 111830139851395718072385586) (lf 12080185396)) (node (lf 29139809902627) (lf 1477224663142137864) (lf 3514795) (lf 15435874383)) (node (lf 90673421238059478307651620) (lf 53332555767837) (lf 3391829) (lf 90673421238059478307651620))) (node (node (lf 1302663) (lf 35737953542185) (lf 139104396091597) (lf 17046683672)) (node (lf 88521223397517) (lf 106115691405471) (lf 8523833403) (lf 125356808634426)) (node (lf 99517413531813) (lf 7315497029) (lf 3473689) (lf 16107044960)) (node (lf 7449485359) (lf 6778806307) (lf 3506533) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 106114751783081) (lf 13208400242012121219142) (lf 1105944)) (node (lf 10403111059) (lf 33539064504365) (lf 9372026984762366017742) (lf 13087604776)) (node (lf 14966579351) (lf 106115624304800) (lf 1139548160517701820) (lf 1695939)) (node (lf 15503532199) (lf 1728595) (lf 3457325) (lf 15503532199))) (node (node (lf 1237127) (lf 1482931) (lf 16040960235) (lf 1106004)) (node (lf 98966516703364) (lf 106115557187765) (lf 958563) (lf 11543371820)) (node (lf 87650737709102135901454371) (lf 55530236715013) (lf 8389533761) (lf 786504)) (node (lf 32438747504683) (lf 122059885166742) (lf 3211591) (lf 32438747504683))) (node (node (lf 9887797121270329483268) (lf 103366241173668) (lf 68727060930605) (lf 12885426200)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 137454121795762) (lf 12080382004)) (node (lf 24741763391493) (lf 12175328519692063703106) (lf 3162383) (lf 16912449615)) (node (lf 130304007577771) (lf 139103053766813) (lf 3539285) (lf 130304007577771))) (node (node (lf 1695919) (lf 94905178124558541550665770) (lf 139104127590573) (lf 102265050841116)) (node (lf 121508719730837) (lf 17114341567) (lf 16980599019) (lf 139650460008506)) (node (lf 99517413499013) (lf 14832738501) (lf 3277083) (lf 131956697071716)) (node (lf 11745452199) (lf 15504007331) (lf 3457387) (lf 11745452199)))) (node (node (node (lf 10000343173) (lf 132503030833321) (lf 16040911075) (lf 11543830572)) (node (lf 29139004465171) (lf 68723570860077) (lf 9372022478413690945710) (lf 11274977320)) (node (lf 35736342749209) (lf 565315) (lf 140204511707358) (lf 1597536)) (node (lf 31338833174565) (lf 1728659) (lf 3424565) (lf 31338833174565))) (node (node (lf 40133852209157) (lf 1532083) (lf 16846282987) (lf 15301927012)) (node (lf 1237139) (lf 103916399665325) (lf 974931) (lf 125355869110316)) (node (lf 15235063971) (lf 112163408068740) (lf 3227907) (lf 16912449608)) (node (lf 102815948431523) (lf 14832853203) (lf 3457353) (lf 102815948431523))) (node (node (lf 95118293049477) (lf 103366241058964) (lf 59930162339885) (lf 647192)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 7852564565) (lf 138550545711156)) (node (lf 55528088969221) (lf 1925325) (lf 3326223) (lf 786516)) (node (lf 130304007577765) (lf 12913288357382577569822) (lf 3440993) (lf 130304007577765))) (node (node (lf 3288473613) (lf 138001260044443) (lf 9298226494919463764140) (lf 13892812828)) (node (lf 8117414157133615890572) (lf 12819325087) (lf 17114816731) (lf 12885549120)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 3522845) (lf 138553901154406)) (node (lf 16040452263) (lf 64328745918501) (lf 3482023) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e261eb83d906d1 0xe9e1d384b90759 0xeb60b381730029 0x9ee162827b03cd) (w 0x167a25cc60d0b39 0x180c2e3478b8a96 0x1e3600083570a7e 0x17b23c7c60d0b9d)) (q (w 0x1e4e2d087918bfe 0x150429f4795880a 0x182c2ac453f8002 0x150600080690a7a) (w 0xfea3cbc6070b5d 0x3c0c14799827e 0x2fc134479b800a 0x1e7e04882688f3b))) (q (q (w 0x17ca3d0c0150336 0x18342d645f38c26 0x79c09d81c68f47 0x8bc12747a583d6) (w 0x1ea62a785d48f4f 0x9323d5c1610499 0x151c2af47ad82aa 0x16c0f5454780d2)) (q (w 0x133e30084ce8abf 0x148a300c7a90b45 0x18342b547af85ee 0x15442d247b18b3a) (w 0x1ece0ff82648b4b 0x1ed60b6817d0029 0x17723dbc23704cd 0x178c2f047b98c1a)))) (q (q (q (w 0x1eee27a85128bc3 0xd5c2ac860b0b89 0x44c071455980d2 0x104c1bb85188b8b) (w 0x8dc12b47bd88ea 0x1b9431280148f7f 0x17ae30385ea8dcb 0x1d1403c47c18b2a)) (q (w 0x1c6c00a47c38c6e 0x1f1625c85ac8e37 0x1b0a3e3c4770a25 0x1c2a3e4c6b10452) (w 0x87e3e4821b043e 0x173a3d1c7a30bd1 0xb3c12c47b98f72 0x164e30685928f93))) (q (q (w 0x15d62b2860b0ae9 0x1f2e15983d30a11 0x95a3e6c4710a25 0xbc414247cf8476) (w 0x1f4e0b382568fa3 0x1e23eac60d0bd1 0x17fc2cb47d7842e 0x15fe2a8857e8b2f)) (q (w 0x1e23ecc54d0b41 0x1f760f987db821a 0x1f7e0ca82f304d5 0x1f862f685ff0ba5) (w 0x10223f1c2ef00f1 0xbdc29047e58f26 0x64412082688fcf 0x18462ff86108fd3))))) (q (q (q (q (w 0x16e23f5c5010515 0x138c3b045b98bf6 0x122c29047ed89c2 0x13d423b85108917) (w 0x1fc627a85108fdf 0x99a3f9c2d904ad 0x18342bc47f5860a 0x18360b487f28af3)) (q (w 0x1fb436a84df0db1 0xa8c15386c48fdb 0x138c26e87668fef 0x1fee30083aa8ff3) (w 0x1e23fec2eb04cd 0xda23ffc2f905f6 0xeb2400c4f709f2 0xeb612c8257015e))) (q (q (w 0x1452401c30104cd 0xbb43f148058592 0x13ec28087868fc7 0x20260df8288900f) (w 0xa0a2bec54f0af9 0x11140e842fd85fa 0xbf60de82fc9017 0x1e406c82ff0509)) (q (w 0x181c2e842fd85fa 0x932406c60f0ba3 0x2046204880f8f26 0xeaa409c4ef04ed) (w 0x2056054824f099a 0x4c6098806b0265 0x1012099c60b0a79 0xa3c126481787d6)))) (q (q (q (w 0x7d403c4819845e 0x86403c481b8112 0x13d4245481d8456 0x207e16785148917) (w 0x1e2410c2cf0f75 0x209608788238112 0xadc413c23904ad 0x20ae1e180e29053)) (q (w 0x1c0c3482d8126 0xbac14241818302 0x2a412a4187847e 0x10ac347482f89c6) (w 0xfac0b0815d0d82 0xd32418c4030816 0x8bc3d648338726 0x130c2024835852e))) (q (q (w 0x153430785ed0a12 0x152e2cf85a10a96 0xc442cfc7970ad9 0x99405c82e30192) (w 0x178c2b8479784d2 0x20e603081ea906f 0x150e1ab85430b91 0x14620abc1570359)) (q (w 0x1a34363878908f6 0x1cbc1468299052e 0xb4c36345c98eba 0x20f605483aa9077) (w 0x17243bd87ab0d8d 0x200427b847508f6 0x1bdc117872f0eba 0x146241fc4fb09ea)))))) (q (q (q (q (q (w 0x11c067484185a6 0x211629d87729087 0x55436388410e1e 0x10bc1bb87850d56) (w 0x13440a58413085a 0x1b84397875d1002 0x14ec3c2484789ea 0x210a425c42d1093)) (q (w 0x1aac337884d824a 0x15242b5842f0e82 0x93405687730b3a 0x13ec37b822f108e) (w 0x167627a86e109c6 0x1aaa423c2e304c9 0x212c387484f885e 0x1a343c4851905aa))) (q (q (w 0x1cbc27b875d0b3a 0xe9a2cec4f50ee6 0x21461e7884b8666 0xccc3a048538e82) (w 0x1dec429877290ab 0x168c2a785d50b3a 0x1724271822f049e 0x1cbc3ae88010dc2)) (q (w 0x13d427b84fb0dee 0x102426483aa90a7 0x15342f6885510af 0x168c2a785d50b42) (w 0x584271822f049e 0x1e2428c82dd0d8e 0x16743bd88530d1a 0x1d7440086e10b92)))) (q (q (q (w 0x13dc27d86f70e5e 0x10a43c045d589ea 0x102422983eb0f0a 0x20c636381611062) (w 0x15342f687410666 0x1b1c0b0824d0b42 0x1a343c4851905ba 0x138c11785d5015a)) (q (w 0x1b842e4859d0ef6 0x1bdc397875d1002 0x167627a84f709f6 0x3222eac0ad10a1) (w 0xccc20547898252 0x15342f6874110a7 0x1dec36385a102c2 0x111423a847b107e))) (q (q (w 0x1cbc3ae88010b3a 0x167627a86e109c6 0x52c420837b03d5 0x102423d82d30436) (w 0x10bc3bd83eb1062 0x2102418c42b0f02 0x5841e386c708f6 0x16842e982531096)) (q (w 0xccc41885ed0a9a 0x1aac387842f0ef6 0x19bc13982710152 0x138c2e4859d0e82) (w 0x1bdc27b86e1045e 0x1cbc3ae880109f6 0x11c355459d89ea 0xd3c346866f075a))))) (q (q (q (q (w 0xe9c3b98393079e 0x15242a685bd0ba6 0x102c3c285e90bda 0x192c397844508de) (w 0x19ba1d6c33309be 0x1e141c9834f008e 0x1e0421584290d56 0x16f42f6840907d6)) (q (w 0x173c2e985490a9a 0x14643b983c71096 0x95c04d814b075a 0x200426a82cf04b2) (w 0x167427a872f0eba 0x1e122a4c33309be 0x1e0421485c9908a 0xccc26f840907d6))) (q (q (w 0x152627a85490e1e 0x114c2e7c3eb0805 0x10c421587850f02 0x1fcc36381590d56) (w 0x13d426a85490296 0x152619984df0b3a 0x14641e782db0d19 0x17a61d383c70ee6)) (q (w 0xb6c34680a50cdd 0x174c2f4809b04b2 0x13542a485ed0a9a 0x1526199859d09ea) (w 0x95c04d814b0759 0x13542a4850d04b2 0x13d4397875d1002 0x1f542c443ad8b3a)))) (q (q (q (w 0x16342ff856e8a93 0x11c0d680cf0adf 0x17a6094821104ea 0x1dca2e3c5c706ad) (w 0x9640a5809b0bd2 0x17a627a84d504ae 0x15c40d5854f0b1d 0x2943cb80cf0312)) (q (w 0xa3416d868d0246 0x84426a80470bd2 0x10b43c2842f0d56 0x13d41d6877b0b3a) (w 0x19ba2a7c4f50cde 0x10bc355854f04ea 0x153e27a83ad0ef6 0x1cc08c822d0629))) (q (q (w 0x2441db83e500d6 0x95c12c87b502f2 0xd1c2a7870f059e 0x134c2178427085a) (w 0x1d7432584f909aa 0xeb43bd859d0e5e 0x29442643ad89ea 0x15c60ba82568a9f)) (q (w 0x95a2c5c6070b15 0x7f4133459d89aa 0x3c04887a104d2 0xeb43a045e989aa) (w 0x15342c643ad89ea 0x1e5e08980e48a9b 0x33a3d0c79304a5 0x9c438747b58f62))))))) (q (q (q (q (q (q (w 0x13d41d687689003 0x15462a885729063 0x95a2b6c6070ad9 0x18442f645738596) (w 0x88410980788bdb 0x1e14227877a8c0f 0xea2308c431085e 0x203626d8509101a)) (q (w 0x20bc2c6c7d90b19 0x20fe26683a88fb3 0xccc2e7484584a2 0x215613882548b9f) (w 0xea242cc29b0f4d 0xf341d4485b898a 0x1f84201485d89b6 0x14242f6840490bf))) (q (q (w 0x218626c84c70996 0x61a431c2cd04bd 0x7f43ed48658a06 0x20f23edc26904ce) (w 0xa3c127483d89c6 0x1ec41274867845e 0x5740d64869819e 0x21b6054886890d7)) (q (w 0x21a21abc5cb06ad 0xa9c38745cb8146 0x93c30083a890df 0x161e2f9858690e3) (w 0xc52436c4e310d9 0x6fc0a448738436 0x5940df81e090eb 0x21e622081c290ef)))) (q (q (q (w 0x21ee26084bf10e1 0x21f622e84570eed 0x21fe11f82bb0509 0x2206181830500f1) (w 0x10fc13281970931 0x1494291838f09aa 0x221611387d69107 0x1a8a443c0ad0c99)) (q (w 0x1e2444c16102aa 0x1022445c2f505e6 0x6921d0c4c90742 0xc62446c2510b1a) (w 0x223e15c831985e2 0x22461e083c30509 0xa02449c15d0d7d 0x1572140c28709aa))) (q (q (w 0x21e429042878bf6 0x3641408285048a 0xbc415d8219103a 0xe841d2455d8a02) (w 0xacc14d86768743 0xaec2ae83188bf7 0x157621b85208633 0x12c244ac15d0eed)) (q (w 0x199a44bc37306f2 0xa0a44cc64f02ba 0x8fc16285030382 0x65426a82649137) (w 0x79a44ec8830a46 0x93a44fc37906f6 0xef4291483f907e 0x135429143c18782))))) (q (q (q (q (w 0x228e06082669143 0xa0a452c5030505 0x85403c48a7837e 0x184c2674215844a) (w 0x22a605f8266899f 0x1f72455c4cb0809 0x184c2d347dd8112 0x12602481b28b4f)) (q (w 0x149a0d9c53d0001 0x4cc2b245278a02 0xa1c03441338002 0x14f61f58418850f) (w 0x20b22b2c2f70635 0x7ec43c40f381e6 0xd601a804a905b 0x127a025c329068d))) (q (q (w 0xcb41fd4329871e 0xfee1968798868f 0x126a24ec38f0939 0xe3c24b449b871e) (w 0xf961c683e4892f 0x66a24cc38f0931 0xc9c19f419b8072 0x127e11d860c867f)) (q (w 0x206a306c38d1049 0xc042934799871e 0x2f601780bc8a4f 0xd121a1c0330685) (w 0xc7c19d43458066 0xe161c283de8677 0x63a1efc387090d 0x137442c418f8062)))) (q (q (q (w 0x206e175887e890f 0x99a412c223111d 0x137c4294859847e 0x152e26c854a90a7) (w 0xbf243cc4b310f5 0x138c40a42fd847e 0x215e26f8856902b 0xc622f4c0110bd1)) (q (w 0x15140004319904a 0x15162ad80688003 0x23a034c55700d1 0x158404745578ac6) (w 0x4de2c08136811f 0x139a21ac5f70869 0x184c04744e78c0a 0x4de3098136811f))) (q (q (w 0x10d22adc5ff0b7d 0x178c2e044358bfe 0x155e2f185568ac3 0x16422b1c5b10b31) (w 0x18242da45818b62 0x166630485f88b23 0x6ca034c60900d1 0x180c2b341b38c16)) (q (w 0x161630185848acf 0x52000c5ab0001 0xc9c00a432d865a 0xd6e1ad8014864f) (w 0x52195c32b0029 0x1c5400a436586ca 0x16c638b80148b57 0x522dac7130029)))))) (q (q (q (q (q (w 0x1a5c00a45bf8d66 0x178e39780148b83 0x522fbc7230029 0x1c9c00a45f98cf6) (w 0x180e36680148bff 0x52302c6fb0029 0x1cb400a46098cb6 0x184e38f80148c17)) (q (w 0xda200ac72b0029 0x241b440118022 0x4e00983688013 0xd0a1b4c62b06d1) (w 0xc841a243438642 0xd0e1c183428643 0x16c2190c3830641 0xe2c02543458c66))) (q (q (w 0x16ae31885aa8097 0x16d21b4c63306d1 0x187c2df45b18c5e 0x16fe30d85c08b6b) (w 0x17da2e0c64b0bc5 0x18642fc45e38c7e 0x17e632185fe8bef 0x180a2ffc6370e35)) (q (w 0x18a430246038c46 0x182630b86088c0b 0x184a305c6490c15 0x191c00a46138c76) (w 0xbf616282fc802b 0x18122f4c00b0bd1 0x240c246198022 0x784231846d0026)))) (q (q (q (w 0x442ff418583ce 0x38607083648c3f 0xd9407082470511 0x57434240e18a0a) (w 0x91414446298ce2 0xf0c28280e10c57 0x1e406c828081c3 0x113c35346318fc6)) (q (w 0x88431846338d46 0x1f42109c2b90426 0x140414146378a02 0x19ee11f83010cb7) (w 0xbfe06c82ff0501 0x1a5e06e85051035 0xd96123824506c9 0x1ace11f83010fd5))) (q (q (w 0x1b360df88a50025 0x6b237dc2c50abd 0x1ac116471382b2 0xa4c15486ae8e2b) (w 0x19cc14886768e2f 0xcd41d347178e2e 0x15060db8540866b 0x20ca30fc0130c3d)) (q (w 0x442fb471b808e 0x4437245f78026 0x13e423d871f8026 0x1c8e28a851909ee) (w 0x1c9e00980110c11 0x16d22a4c5490359 0x22395c0110026 0x146427b84f908f6))))) (q (q (q (q (w 0x2bc12c472d8a2a 0x1f46309872f847a 0x95a391c72d0e45 0x214a3f5c23b02d2) (w 0x2a4127481b88a6 0x1ba4391482589c6 0x1cb400986188e47 0x146423d84690e02)) (q (w 0x181230cc51509f2 0x20ce00980110012 0x4c00880090c05 0x118423784f910f7) (w 0x21fe36985190a2a 0x6b2456c39b0751 0x442f148af841a 0x1cae004872a9163))) (q (q (w 0x22ce35c86c308de 0x13e105804f03a1 0x4de0dc83f1026d 0x146245ac0470359) (w 0x22e616988b788e2 0x215a38fc0090e3d 0xccc20448bb8666 0x22fe0fa8498917b)) (q (w 0x230600780070165 0x9a4461c1fd0335 0x2bc30248c584ce 0x181405f88c4918f) (w 0x231611b816d02fa 0x9a40fe81390335 0x4a409186829193 0x233621b84989197)))) (q (q (q (w 0x9a404d80b90195 0x6ac0a5818904b6 0x1012467c237035a 0x230412d48d182b2) (w 0x21ee369887a91a7 0x233e2c08551119d 0x23562b5878f1095 0x235e46785f10811)) (q (w 0x23662e987910811 0x1bf41e7884b0666 0x16f246dc4df0e0a 0x23542a748dd8faa) (w 0x22d246ac0a5079e 0x16340d648df82aa 0xbc01680ca91c3 0xb74238868891c7))) (q (q (w 0x224e0aa889291cb 0x210a2fbc0090bed 0x1d423d8c82f0f62 0x1c0441948e7884a) (w 0x34c05d85569067 0xd5c29f85470736 0x6e40db81bb0b8e 0x181a05dc0a9045e)) (q (w 0x151e18e831705ea 0x73c02980510175 0x165c2d1804f03a2 0x554139882f0b42) (w 0x944266883c8177 0x17c42f785a50f52 0xb6c28a45578812 0x187e004861e91d3)))))))) (q (q (q (q (q (q (q (w 0x23ae1cc83c90751 0x1cfa476c585031d 0x11c39f48ef8726 0x1efc16586c491e3) (w 0x182a479c14b02b2 0x1a2c0bb8169015e 0xa4c3df82590d8a 0x23d611b828d0522)) (q (w 0x23de054815d1175 0x16fa47cc2f51039 0x23ee00480130022 0x13e401380130305) (w 0x964238846108de 0x8dc28c87bf0a2a 0x1a7447d48fd885a 0xc8c19284ce91f7))) (q (q (w 0x4ce09980bc91ff 0x2a443349018736 0x240e23b851690cf 0x150e2a185d907a9) (w 0xdb61d4836d0755 0xcb6195832d09ad 0x241616c82db0ce5 0x19e2483c23704b1)) (q (w 0x1822484c2cf05b6 0x150a485c0af0162 0x13e4393454386da 0x1b92393c66109ee) (w 0x243e057890d8162 0x1ac2488c1510809 0x2092489c20d0422 0x18643584915845e)))) (q (q (q (w 0x13dc27c887a8c33 0x4c00488b0922f 0x22c63bb874d08de 0x4c00480110029) (w 0x11ac23a89198eaa 0x11c423d89189237 0x10c09080ce923b 0x20cc237870a8243)) (q (w 0x82e10581ac923f 0x1442458c91b1161 0x24393492188d6 0x1c9e27c84f70cc2) (w 0x182a30fc7450c3d 0x1d6400980090022 0xe6c04e83aa9247 0x111c20083570002))) (q (q (w 0xbdc132400188a2 0x4d40d54357846e 0x57c0d64135835a 0xd0c20d4401807a) (w 0xf601e81568837 0x55e18e88f9062d 0x11bc23084f911f5 0x111e167881f0a32)) (q (w 0x1d2c390863d0ab1 0x18f61f7891088a3 0x1a0c05780b10c25 0xb3416586728e43) (w 0x244617b826691f3 0x249634182d70d79 0x249e14a829b0d95 0x1e3c19c815f10ad))))) (q (q (q (q (w 0x5e42b9415f8faa 0x8f411d890c8ae7 0x14fa486c25704be 0x147a1f7c5c707de) (w 0x17fa494c48909fa 0x2342495c0b1015e 0x8842af492d87da 0x1a1c05785f88abf)) (q (w 0x24c64458316925f 0x231a499c2f7062d 0x1efc12c802702d2 0x47407448c7846e) (w 0xb5c463411d81a2 0x24d62ad85d2918f 0x16c249bc23704b5 0x2c449749398162))) (q (q (w 0x1cbc2da492f8d0e 0x17a426b493b8ce6 0x241c0be840f0166 0x103e11b84270f7e) (w 0x24f633a82d10d59 0x9d405281231085 0x9640b48720927f 0x8dc49286bd0f7e)) (q (w 0x100c26483a4924b 0x9624a1c3331283 0x11744684945859a 0x88c165831c928f) (w 0x252e16b87be9293 0x24dc0c4814b0345 0x33c05c809b04d2 0x243a0d1c237019a)))) (q (q (q (w 0x8dc3df825902d2 0x1b243578677129b 0xa3415382ab055a 0x1136226892c929f) (w 0x1262496c84b0e7d 0x10fc132842303fe 0xbdc291852509aa 0x14ec297870d0f0e)) (q (w 0x10fe3c183e907ba 0x17942a888430e7d 0x23be477843e92a3 0x1b7c38688f30811) (w 0x174c13982750f22 0x212c19984df11aa 0x1dfc39f877907d6 0x10c4214842d0d52))) (q (q (w 0x1e1a479c3cf014a 0x2e413382f70a5e 0x10fc2f28551018e 0x1cfc3c180470726) (w 0x9d436f870d046e 0xf3c09280a504e6 0x1ee421f45e591e6 0x1cfc3bc8393125a)) (q (w 0x1eda21fc783085e 0x254447747b99192 0x29421f86a90bca 0x23cc3c183cf024a) (w 0x5742ab443f8ee2 0x1054219455789be 0x13243fd82508bcb 0x9cc0ae85570996)))))) (q (q (q (q (q (w 0x8fc3fe455789be 0x1ff611b82648ff7 0x2052464c0270165 0x1efa40ac4b90f1e) (w 0x20542b548ef82de 0x48c13882a50192 0x5040e148f3814a 0x91c06d8284925b)) (q (w 0x229e12288a692a3 0x24b24a9c9510c16 0x1f84205492d83ee 0x255626f83331096) (w 0x7f44abc1ff0a41 0x19e446386b092b3 0x1b8c1508927053e 0x23d414786de92b7))) (q (q (w 0x4a4138886c91eb 0x253e14a894e92bb 0x257e15382950d91 0x24824b0c17d0dc9) (w 0x11d438f49639062 0x22d24b2c6e908ca 0x1b924b3c2750422 0x3324b4c17302ce)) (q (w 0x33602381ad0ade 0x24da2b7c5af0621 0x230c3db496b8296 0x8ec4b0825e9187) (w 0x25863e482cf047a 0x1bb4216853b0de5 0x137c37789610dc6 0x136c37a84e30d92)))) (q (q (q (w 0x494064496d8dd6 0x25c627a84d692df 0x10bc37784df0dd5 0x15c6167857092e7) (w 0x3c4b682db0165 0x1bac27186c9000e 0x1bbc11d816d04ae 0x1bac27184df0d92)) (q (w 0x1bd426d86ea92eb 0x10b4377497592ea 0x1c7a4bbc6eb09be 0x138c375497989ee) (w 0x14ec371497b8d92 0x25fe29d86ec92fb 0x103a4c0c9770de6 0x1b8c167881f077e))) (q (q (w 0x25d448789731302 0x13e426f86ef12da 0x25ec37584db0dea 0x1bbc26d86f512ca) (w 0x1bca4b6c6eb09be 0x25ce376897712fa 0x25d63dd852f0ded 0x1bcc3768973059e)) (q (w 0x1bac26d86f512ee 0x155a4b6c96d12f6 0x163445a49738152 0x25ee3f083a492ef) (w 0x22ba4bec20d1169 0x11842f886f30b02 0x5dc004840b0d5e 0x1b941eb83d9088a))))) (q (q (q (q (w 0x52c199881f0a26 0x1bbc26a823d0476 0x258412c825f0cee 0x25b4374809b014a) (w 0x1bba372c047059e 0x144c222841112aa 0xf5c1ec871f09ee 0x22be0a586e9078e)) (q (w 0xf7437b83ad0f5d 0x1bcc1c983e90a5e 0x15b437785df085a 0x49442688d5079e) (w 0x5b448749818dda 0x243e16a87bf12c2 0x259438f84f70a25 0x258637483d707b2))) (q (q (w 0x145428c84f912c9 0x14bc379496192c2 0x22bc40f88fd075a 0xccc2ab86c90f7e) (w 0x19dc16a89610dde 0x67437686e91302 0x2a437286c88aaf 0x155e37386eb0aae)) (q (w 0x1b24372c2cf120d 0x25a2457c09b0152 0x8dc48381af0f3e 0xc723cfc2cf0f7e) (w 0xc524b4c12d044e 0x24c4445812b0fae 0x1405b47d792d2 0x11144ba40b5816a)))) (q (q (q (w 0x212c2e987910806 0x18943eb8677079e 0x10c4379896d0dd2 0x10ac37883eb0dda) (w 0x10bc37786e70666 0x236442540b7915e 0x19dc35783cf02c2 0x1b2405b82d505a6)) (q (w 0x1bb44b688af0f3e 0xccc21586f107d6 0x2de21786ef0dce 0x144c1eb83d912f1) (w 0x1baa3cfc6e90a32 0x155e2ab8693016e 0x25a438f87ff0ab9 0x145421983d707b2))) (q (q (w 0x1ba431282d512c2 0x147c17c88cc8abb 0xf3c1f483dd0a46 0xeb42ae8677024a) (w 0x128420a852f0dee 0x177c37386ed0726 0x135c11b86c88abb 0x1a4c27c839d04e6)) (q (w 0xe762178965081a 0x23661a783930de5 0x17bc1e3856111fa 0x1efc0a5840b12aa) (w 0x11c36488af059e 0x25b4374869304e6 0x173a47ec3330dda 0x1bcc378855d0bd6))))))) (q (q (q (q (q (q (w 0x1bbc47e84310856 0x1b9c375896d073a 0x2dc47e439d8aae 0x103c26985128abb) (w 0x9cc36482cf121e 0x1bbc47ec42f0d26 0x1b9c375839d0aba 0x156c46c439d8aae)) (q (w 0x212c2f485d30852 0x1e7c01383c70166 0x1efc48385190a26 0x11c36488af059e) (w 0xccc376869304e6 0x2dc37588fd0dde 0x1bac373839d088a 0x126205bc6550aae))) (q (q (w 0x25fc371439d85f2 0x1c8c3574557816e 0x5bc16c87be8abb 0x22be0ae88168e47) (w 0x1ec246cc0a31099 0x10c434947b18152 0x235437348fd84ea 0x5e4487c6930dde)) (q (w 0x135433b82570862 0x1bb416c85130f3e 0x2dc371865511fa 0x155c37984710dd6) (w 0x10c4216890e9263 0x8242a48404921f 0x243435784450296 0x1b2416d89310f3e)))) (q (q (q (w 0xccc1f5804712e6 0x19dc37786e70de2 0x243c21684290d26 0x1bcc47e896d0862) (w 0x1bac05b86e30aae 0x135a05bc6ed0caa 0x52c3df43f587ea 0x105c2f985ba8a93)) (q (w 0x154c02a45578692 0x5bc3f9479f80d2 0x23f6303831482df 0x243649982f70256) (w 0x1efa450c8a104cd 0xb5c4a6490f8596 0x25363ec89669263 0x1aba49ac935069d))) (q (q (w 0x2512498c6771262 0x1b2433b8945846e 0x258604d80a9014a 0x1ea43c888f70dcd) (w 0x57441785a30b42 0x25961d9826691ef 0x9cc47b49698a46 0x10c421686930dde)) (q (w 0x25d6199897291ef 0x1bd41d383cd0dd9 0x4b44454979816e 0x1abc1118547062a) (w 0x253c2fd82b10dc6 0x1bd43748625051a 0x17ee32a88f7016e 0x1bcc312c5350dd9))))) (q (q (q (q (w 0x17ee05b86f50bf6 0x4b4095888b11f9 0x42c08788a091ef 0x17ee2fd86ea9143) (w 0x149426a81170fe9 0xbdc40e84ad0fce 0x22ae455824c8feb 0x28c09187b510a9)) (q (w 0x189437a48fd84e2 0x24c2312c6f3016e 0x1544467893f0412 0x1a4c13a86e7008e) (w 0x17ec36486250862 0x102404d896a8de7 0x1bcc2eb85f112f2 0x10a437883eb12da))) (q (q (w 0x10b437786e70666 0x19542fd86c90c4a 0x24c605c82688de7 0x243a379c6f30dd5) (w 0x251c20486af0296 0xf3442585d30f22 0x25b4375833312c2 0x10c434980b70dea)) (q (w 0x10a437883eb0dce 0x1b24312842d0dde 0x1bb437986e30bf6 0x1e3c1d240b78caa) (w 0x100c46e83488bf7 0xc5c30688828c4b 0x89c10b82290ffe 0xf041ce851e8d27)))) (q (q (q (w 0x22843cc439d877a 0x1b9e17b8317062a 0x1bce096812b00f1 0x7ac0f08463038d) (w 0xf6423785168deb 0x25860ae840a91bb 0x7b60f781ed0831 0x14820f7c5850a89)) (q (w 0xfba2c2c49505f2 0x132420143ed87da 0xbdc18a43ef8756 0x21c6271887092d7) (w 0x1f3a4b6c29d04f1 0x11dc3dd47cf82da 0x13ec282892292f3 0x208e084882292ff))) (q (q (w 0x1b822fbc67f0bed 0x1dec3a087690baa 0x1e76121879c8cff 0x260605680a30cc5) (w 0x260e29c853b0f05 0x1dcc3b885290edd 0x261e49f86ce930b 0x262613782730cad)) (q (w 0x262434a82710c9d 0x9040cc82689317 0x263e1e683a4931b 0x148a4c8c12f0635) (w 0xe3428f4993821e 0x20043704995871e 0x1c2c13886dc9003 0xb544438252932f)))))) (q (q (q (q (q (w 0x123c2904887851a 0xbac18a499985f2 0x267613887029337 0x80e18982030de5) (w 0x267e15d86f30625 0x97a4d0c3c70a29 0xb0c14249a382e6 0x1a124d2c4fb0472)) (q (w 0xf6a4d3c5e3015e 0x2c44d149a986ce 0x1f4e11d87d29347 0x26ae36c82710e0d) (w 0x18c408888650385 0x267c10d822700f2 0x99c13281950322 0x44611f82eb0576))) (q (q (w 0x18c636d82710e11 0x9a2432c99d0da9 0x9c4382499d832e 0x10f426b499f8dae) (w 0x1bf413886ce887b 0x26c0a5825a935b 0x17442f5884b0812 0x99212dc3eb0666)) (q (w 0x9a24d7c1950606 0x19924d8c0370072 0x26ce218866b0a6a 0x144c4dac2d30ca1) (w 0x94a4dbc44508a6 0x205c2f885a51302 0x2dc2708161045e 0xaf4329864d0ca2)))) (q (q (q (w 0x26e616782d505a6 0x26e44ddc69312d5 0x199429d8657136e 0x10bc33386610c2e) (w 0x10ac33484310cd6 0x137c2e749b789ea 0x26e62ea86628b9f 0x26ce4d989b70cd9)) (q (w 0x199429d89bb0cad 0x10c433589b3051a 0x25024d9c6610c2e 0x142430785d10bd6) (w 0x26de0f282e09283 0x9ac288823f035e 0xecc1ed87b704ce 0xd7c1b384370882))) (q (q (w 0x220c21587e70932 0x25924ddc2f7062a 0x1e404289bb09aa 0xbdc441831b1142) (w 0x1e408b826a9143 0x228408bc2270362 0x2642450c2f71106 0x25960368073042e)) (q (w 0x2594441838d1141 0xecc29148a185ee 0x1f7c4d784d512cb 0x45c18d499185ee) (w 0x220c1c688a10de6 0x9aa08bc2f71322 0x228601b88838072 0x1d9a08bc2f7022e))))) (q (q (q (q (w 0x1e8440b4991887e 0x45a3d0c45302c2 0x14ec3b849bb8942 0x1b2a4dec9bb0e1a) (w 0xf1c42580a90a76 0x1f5420184450a22 0x26fe19985bd0f1e 0xb744e0c35f1351)) (q (w 0x147c35883030932 0x114c1ee853b0a46 0x1e442ef840307d2 0xf1c42585d30ba2) (w 0x13d425085110a26 0x1ac22efc3330726 0x19e4129816105ba 0x14ec4e1c28d0d96))) (q (q (w 0x212c26683c70a2a 0x16943d488510756 0x11142e785f10bde 0xd3c06180c50bbe) (w 0x21941c98333137e 0x18c41f5899f0fda 0x1442061c4f5135a 0xd7c21c82db07b6)) (q (w 0x6440d783470f7e 0xf841d7826909ae 0x13d4215842f0766 0xb6c1ed40c5846e) (w 0xd9c21b85110a26 0x147c0c8c49906be 0x30c11b89af018a 0x10ac25089b3085e)))) (q (q (q (w 0x8040c840c389ea 0x64627a85230a3e 0xccc1c989351095 0x26ec06189bc8bbf) (w 0x31606281908187 0x10ac25089b31356 0x45c21780c30ef2 0xbe437940c38942)) (q (w 0x1c12318c31d062a 0x30c432c5350a6e 0x2c44d340c39376 0x10c408b49358d0a) (w 0x269e29c876e933f 0x30c4cf84310e16 0x26cc0628996933f 0x30c4cf87830856))) (q (q (w 0x992061c431022e 0x1022062c269022a 0xeda08ac33309be 0x214a08bc39f017e) (w 0x29442849978fc2 0x21ce1698872933f 0x205a4d5c2d50fad 0x26b6270816108a6)) (q (w 0x26be34c82730d9d 0xb544d9c3d90a31 0x222c45180789377 0x26f605c80c69147) (w 0x144a4dfc3c71095 0x1224e2c4f708ca 0x8fc132404982e2 0xccc1d549c785d6))))))))) (q (q (q (q (q (q (q (q (w 0x92c25d82548757 0x9a404d89bc8497 0x95611b82cf04b2 0x22c1bf80f101c5) (w 0x7640e981db050a 0x164002802b0042 0x1f4c4d185c08043 0x442e0402b8e5e)) (q (w 0x17020ecc75d0026 0x17b4284437f82d2 0x1426216877a8977 0x11a428945ed8f0a) (w 0x17ee2fd85bc9393 0xaa4e5c58d0499 0x5040cd402b859a 0x1d7400481d8939b))) (q (q (w 0x17c06d85c083b3 0x3ee16280ff01f6 0x25fa01dc03b0095 0x1ba438f404b8a06) (w 0x1cae35c872a8e3f 0x247248dc4651235 0x23e449e491d88d2 0x22ce48e88b291f3)) (q (w 0x157a47ac29511e9 0x253c4ad455f85a2 0x12610e8048927b 0x4da2f4c0050bd1) (w 0x138c4334137846a 0x251e26c894690cf 0x1b323edc9b10fb5 0xbc48046cd848a)))) (q (q (q (w 0x253e16289529203 0x23f2486c2d11219 0x9cc3d848fd854a 0x250e26f89428f63) (w 0x253247bc2d111ed 0xd9c1ce494d84e2 0xfbe26f83ee873b 0x221a422c4e31089)) (q (w 0x24244e1488789c6 0x250626d894092a7 0x96a207c42f081d 0xabc05d425b89be) (w 0x61ff80008177 0x140427e84ff0e3d 0x219e138886687ff 0x2402457c4e1115d))) (q (q (w 0x13fc1ce49018646 0x5d60ba88c4873b 0x231623984631245 0x9141fb816510e9) (w 0x256e21f868a90eb 0x1dc22b7c58b0add 0x53c29f497f9306 0x15a405e414f82b6)) (q (w 0x1184289415b850e 0x229621d88a49387 0x14144e7c0dd0509 0x274e0de81e093a3) (w 0x18aa4eac2e304ed 0x1e3c422462b8a06 0x11741998940908b 0xc5c11587fe93af))))) (q (q (q (q (w 0xf341d349d9863a 0x277601d83b693b7 0xa024efc5011331 0xbc432d42ed85da) (w 0x57e053815e8cb7 0x20224f0c0a90751 0xb1406e850506ca 0x11dc27c85169013)) (q (w 0xde428a49e385ba 0x279e27a89e58a26 0x4a4f4c52b1309 0x11cc0c2447988f2) (w 0x11a4009418583ce 0x140c17e49eb88f6 0x2024030805b0026 0x11e24f6c00d000e))) (q (q (w 0x844348446788ce 0x119c0f444798dba 0x225436e446782d6 0x64c43a48958d4e) (w 0x21d64f588c48327 0x1d024f7c9750e6d 0x144a4f8c66f12ea 0x1cf24f9c2c509f6)) (q (w 0x1bf24fac66b12ea 0x27e632b89f792ea 0x1d9c39f89750cd9 0x20244fdc4670ef2) (w 0x5a436f800d000e 0x6fc0f481650d52 0x5964f982c513da 0x126a0f4c1f50935)))) (q (q (q (w 0x12720fac5030a02 0x14c43c3449b8cf6 0x1e0c16281bf0cf6 0x5944f582130e1a) (w 0x1c0068809037e 0x21dc4fd86a8893b 0x12740f081690dbe 0x27ac0df82c513da)) (q (w 0x34003880902ca 0x127617f821482cb 0xb140b2887503ce 0x6fc00680071012) (w 0xb1424e416593da 0x1c3a24ec1bf001a 0x1b7243ac5370a52 0x19ec43a876513ea))) (q (q (w 0x5940f38213093a 0x340df89ed02d2 0x271c43a449d858a 0x21de0df82c50cf6) (w 0x14d44c249f382ca 0x27a44fdc7850a0e 0x196c0b289e98a0e 0x7840b48185048a)) (q (w 0x6fc109819313da 0xb1400680071012 0x1a5429b86a693fb 0x27f443a816493ff) (w 0x28060df82c50cf6 0x27d63bb89f50ec9 0x5944fe89ff1402 0x6640a48169030a)))))) (q (q (q (q (q (w 0x27b4233824507ee 0x340038809037e 0x1b72500c193058a 0x6640a4816910ee) (w 0x28040df824507ee 0x5240b4818502ca 0x27b40c9819907ee 0x340038809037e)) (q (w 0x199a0c2c245058a 0x1c1c39c82a7129a 0x27fc24e87770ec2 0x52c4fe819302ca) (w 0x1c40489ed08ce 0xfdc0cc814903be 0x340c28215048a 0x64e16281bf05fe))) (q (q (w 0x5a40c989f30db9 0x9141fb81990292 0xbfc0068185042a 0x5920a4c2c5037e) (w 0x14b43c241858a6e 0x6fc0b2867b0327 0x4c2318185058a 0x61600680071012)) (q (w 0xb1436682eb0e15 0x1c404801308c6 0x1b320c2c185001a 0x1c40482c505d6) (w 0x19ec43a4199801a 0xb140b281bf0332 0x52424d4185830a 0x79c221821503e6)))) (q (q (q (w 0x18ac28180d9030a 0x27b400986cd07f2 0x340038809037e 0x4e41014185858a) (w 0x27b4006821303c2 0x1c2a0ccc1bf058a 0x64e43a819310ea 0x125c0c982eb0331)) (q (w 0x19ec0c2835f02ca 0x79a0b2c2c5037e 0x5940c9c21508e6 0x6fc4f6818505fe) (w 0x199a0b2c2c5001a 0x3220c2c7610152 0x5240b24199820e 0x135c1d7851e8293))) (q (q (w 0x6fe27d880482cb 0x10920f9c52f0e91 0x1b4a101c38b071e 0x110e45782ff8f7e) (w 0x118e0ae880f115d 0x179c2d389d504c9 0x1114218869d115e 0xa6c117874d09da)) (q (w 0x95c36944678eb2 0x774473846d08ce 0x51409d8141028e 0xe3c37481c7038a) (w 0x6d41c5807706c6 0x14b44cd87008283 0xe341c785270eba 0x1d540ee81d70282))))) (q (q (q (q (w 0x5540e741418eb2 0x10b423f41458412 0x1d541b183590282 0x22bc3e081448283) (w 0xaf416187010da6 0xa8c17f4145851a 0x158c0ac8209039e 0x7744e3870083bb)) (q (w 0x1d440a284430be2 0x10c434e84450406 0x70c496813b028e 0x247445988b1038a) (w 0x1dc1b181b50282 0x9620a0c75506c2 0x13d44ca40f381e6 0x1a742188754828b))) (q (q (w 0x6d617b8524828f 0x1c020e1c52b0e91 0x8bc231826f05ee 0xb2c29c8700838b) (w 0x1d443a481c50da6 0x14944ca83ff0852 0xe3c14681c30eba 0x1364222838d06b2)) (q (w 0xd120eec361118a 0x5dc0b482590bd2 0x67420a84d50f7e 0x712101c75d132a) (w 0x1d4410186d30536 0x14944ca83ff0852 0xe341ac838f0eba 0x77422281c309b2)))) (q (q (q (w 0x1d541b0891d118a 0x9cc33041c3828e 0x66c13641c5906a 0xb240718097001e) (w 0x1dc03a82830516 0x25e11f84fb06c2 0xbac38085330e91 0x16940e280b7012e)) (q (w 0x1b4c27088af0be2 0xa2204bc751033a 0x13ec161851501e6 0x15ac3ea85ce81c7) (w 0x46c02382550e8a 0x994183831d0cc2 0x96401381830272 0x67403b80750f7e))) (q (q (w 0x135a079c23707fa 0x9940cd81430762 0xb3c28683070f6e 0x25c11b80e301e6) (w 0x1d4439981450eba 0x1ae423f84af0852 0xd8c1ac83fd0386 0x11143aa807700ea)) (q (w 0x1d60a3819d0282 0x1d5403a842d0e99 0xe341c781b480eb 0x232448340778eba) (w 0x96204bc2cf0f7e 0x55412540e38586 0x506216875481e7 0x1d720a3c5390e91))))))) (q (q (q (q (q (q (w 0x1d643a481450a66 0xf9c0634145828e 0x9a404d80b91096 0x6242fb8237128a) (w 0x16043d481a7133e 0x1b4c2f885ef0aa2 0x137c19989750812 0xd6433080470e8a)) (q (w 0x1ccc102836106c6 0x564214875107d6 0x1d3425882230d72 0x1c04218869d0282) (w 0xe3c1c48075028a 0x1c0203ac7490eaa 0x1d203bc14500ee 0xc5a03ac07703e6))) (q (q (w 0x6244e340778236 0x5060f7818e818f 0xc520a2c4830869 0xaf44e382eb0362) (w 0x69e15e8512828f 0x1df20d8c2370ae1 0xccc41e41c38862 0x77611f8268838b)) (q (w 0x130425989cb0359 0x7ce4ba876483df 0x2f2101c1230b95 0xa2604680d70aea) (w 0x12f4259845311a1 0x1ddc0f9873c8517 0xbfe213842903e7 0x10b43ba89750e75)))) (q (q (q (w 0xbfe17f87630efa 0x21721a2c60104a1 0x1cfc39b85a30f52 0x12cc054897504a2) (w 0x57413984bf0982 0xbfe27282fe86b3 0x1c2a1b0c6011049 0x27dc38343638852)) (q (w 0xe2e1ac87788713 0x1daa1c6c52f05fd 0x1e54128438f93de 0x1304259815d089e) (w 0xe341c743ff897a 0xbcc3e1438f884e 0xc7418a812d0256 0x28c14682050d02))) (q (q (w 0x1604128824d10d6 0x9cc26084b30b4a 0xe343af443582ba 0x14bc3b6438d871e) (w 0xbfe27282ff071a 0x1a8a1c6c42b0d31 0x217a1c7c42b084e 0x18cc221c1c50666)) (q (w 0x1a7c34c86a90d46 0x119e25f84bd0966 0xd1425f84b313c1 0xd1626084b30152) (w 0x1a8429784290d4d 0x70a236c42b05fe 0x1db417f86a50a5e 0x217a17fc4e508da))))) (q (q (q (q (w 0x18040e2446d888a 0x2a4138878888ff 0x125e14b82528907 0x2da24dc47f1049) (w 0xc0424ec6790532 0x2da257c3c107ae 0x10ec358867b052e 0x144c257883308d2)) (q (w 0x1c3c27a89e70a2a 0xda419644af851a 0x1d444880110012 0x158e43787868a4f) (w 0x2dc49e828f0e19 0x1c3415886b08ae3 0x9c07f45758fee 0x172e03081e1113e))) (q (q (w 0x18ae36382b10f0d 0x18ce1eb846903b1 0x2dc14789270e19 0x198612484f50a02) (w 0x1e234ec7950499 0x1d43f1407980ea 0xbf603a82fc8d73 0x1f6a366c0751039)) (q (w 0x1d410a46d380ea 0xc6603a8318842b 0x2202374c0750ffd 0x1d43ee470180ea) (w 0x1d1603a888a8e67 0x84a009c0750025 0x1d4303421380ea 0x1cb603a872c8c0f)))) (q (q (q (w 0x22008c0750021 0x1d40ab400980ea 0x151e03a854682af 0x2432379c0750de5) (w 0x1d43fa474980ea 0x1a4e03a86928e9b 0x1f5a3a8c07511ed 0x1d4451475580ea)) (q (w 0x44603a81108eb3 0x208a3aec0751355 0x1d44ec478980ea 0x18c603a86308f2b) (w 0x22123e0c07513d5 0x1d40c947c380ea 0x1d603a81488327 0x184a0a4c0110c25))) (q (q (w 0x224c34747d7848e 0x2419647db9112 0x1eea3eec01106d2 0x101435a844505a6) (w 0x1cfc37e87390516 0xa2e3c984bd0966 0x12cc39c815d049a 0x12cc10147e38982)) (q (w 0x1fbc35e42038982 0x1a8c0e286988fdf 0x155647685548feb 0x7be0aa820903dd) (w 0x1da23ffc4450fe1 0x1d04402c77b12ea 0x203e17f88098d56 0x109c29d81f30d4d)))))) (q (q (q (q (q (w 0x212240ec42b0852 0x217e216882385fe 0x21ae39f87c70d69 0xa3415187c70d85) (w 0x11c3c1886d09ea 0x1a9c3b289a70e7a 0x1304216885f0a76 0x147a42fc12904e2)) (q (w 0x12a423088b3077a 0x21be25085130a2a 0x21bc3b3838b0d51 0xa3415382a30cc2) (w 0xf1c3ff48758612 0x2a443884630fff 0x1cd439c873b0e7e 0x12fc26084b30d32))) (q (q (w 0x13d416e886e90ef 0x7bc3b386bb0d02 0x1304023886d0406 0x1a7a101c12904e2) (w 0x21dc10186a30936 0x10cc13884bf0982 0x203c21988750a72 0x208a101c81d10be)) (q (w 0x25a224dc2030862 0x198405b823f0602 0x207624d8309051e 0x187a411c53b0e79) (w 0x1454234885f87ae 0xb7428989e710eb 0x28c0b086810d76 0x2094127824d0ec2)))) (q (q (q (w 0x21de27a84c10966 0x1ea43bb81c50ec9 0x12fc43b85a30a76 0x208c24d842f04e2) (w 0x260c1018431103a 0x1cdc101c2030862 0xf5c00481488937 0x1f6c314807508d2)) (q (w 0x18a63e386bc8293 0x1f6e3b585cf0ed9 0x1e4431481490856 0x1d7c4f083450ba6) (w 0x145422283c70936 0x12fc259851313ca 0xa3c05b880704e2 0xa3415382a3054a))) (q (q (w 0xa9c3b882ff0406 0x7bc3f741498406 0x2a44388047078e 0x12fc260875f0d42) (w 0x1dcc24d814904e2 0x1daa0f7c20305fe 0x1ea4314c75f038a 0x7bc3f7c8770b46)) (q (w 0x126c0a48271097e 0x7be10182ff0ee6 0x1dcc0f7842f0fdd 0x9c417f84bf0936) (w 0x1dba0f7c1490406 0x10b424dc30910ca 0x7be10181ef0ee2 0x13043af83610c51))))) (q (q (q (q (w 0x1cdc0f78361897e 0x52613882030292 0x2a41ff828b04a1 0x1cf439c815d0e6a) (w 0x12cc4d7838d0e82 0x52417f82490982 0x7be21384290856 0x17c2101c8050d55)) (q (w 0x1d840ae8405086a 0xa2e25e84b30e06 0x1544421811b1265 0x25d44f087070bae) (w 0x12cc023828b0152 0x7bc1018149097e 0x144c222842b084e 0xbfc4188515078e))) (q (q (w 0x110c34f43ff851a 0x12fc25e84b3071e 0x9cc1ff44358856 0x20c42898445086a) (w 0xffe0f7828d05fe 0x1d843b3844f0515 0xbc403b88428517 0xa6c2eb80b70aa2)) (q (w 0xd641c5885d0e0e 0x11c0f9828b0152 0x119c139828d097e 0xbfc0f7820307fe) (w 0x109c214842b0292 0x1cf429a87e280ef 0x9244d7838d0e82 0x10a4215814905fe)))) (q (q (q (w 0x139a0f7c077084e 0x7cc38d83210b72 0x71434f435985fe 0x15843d48359071e) (w 0x105425f88770b46 0x7bc10180770852 0xd6617f842b084e 0x108c1c7c3b304d5)) (q (w 0x262c17b87e70a46 0x7bc101883106b2 0x80e17f842b084e 0x2a443883cd0715) (w 0x9cc02381f30516 0x1dc0f7820308ce 0x13042158429084e 0x149a03bc149097e))) (q (q (w 0x2dc009823f0602 0x1bf43a08297073a 0x141c216846510d6 0x20c428a89e50a26) (w 0x12a43f341ef851a 0x203c37e843303e7 0xbfc41885130292 0xf6c31787548407)) (q (w 0x10c437e8741073a 0x1dc0a481ef0406 0xbfc418851513ca 0x5541a241ef851a) (w 0x1aac3b486c70407 0x80c395428b85fe 0xa2c1ce861f11f6 0x10bc21687c708ca)))))))) (q (q (q (q (q (q (q (w 0x14541e389e50a26 0x203a101c2ff1062 0x20c4289843303e6 0x7120f9c20305fe) (w 0x1dec3b485cf0fc2 0x10dc1b4428b8f02 0xe741ed87e70eba 0x80c0f984310516)) (q (w 0x14544f284bf03de 0x20c41468513088a 0xbfc0a48077095e 0x1d04061869883df) (w 0x1aac217828a83e7 0x23ea101c2ff097e 0xbdc3f383c1086e 0x9cc0f982030186))) (q (q (w 0x145422284af03de 0xbfc418851313ca 0x7be14680770292 0x1a34145c7510a8d) (w 0x1c3c3c3862b0566 0x27321a2c28d0c96 0x19ec132852103f6 0x15c4330823f0602)) (q (w 0xecc4414359851a 0xbdc3f385230dce 0x9940f887588717 0x2241c584d51362) (w 0xffe17b8933062a 0x5241a2828d06b2 0x14d4386435985fe 0xffc221c70b086b)))) (q (q (q (w 0xd141ac828d0862 0x1dc0a482ff03de 0x21e41f3886c83df 0x1aac1398345808e) (w 0xbfc3b480a90982 0x114c41d851286b3 0x80c3c2877b088a 0xd640ce8431085e)) (q (w 0x1dc0a4870f0e82 0xd6617f883103de 0x1c0c37e80a90689 0x524260898b0d2a) (w 0xb5433e434583de 0x2a443c83cf07fe 0x25640cd43e78e6a 0xecc133826b0482))) (q (q (w 0x1dc233c2f70a46 0xd141ac82ff1062 0x5241f386fc868b 0xd641a280c303de) (w 0x1c0c23f887687cf 0x7bc0a484bf0e0e 0xd641a280c3085e 0x20c41c543e787ce)) (q (w 0xf6c3f8447f85fe 0x1f7c24c835f086e 0x1f9c29183b307c2 0x11fc257c2d505ee) (w 0xd641a2843107ce 0xd1603b82ff1062 0xd6605483cd10f1 0x1da21f3c73f0e6a))))) (q (q (q (q (w 0x11fe17f878706b2 0xd6638683590e05 0x15940968085136d 0x273411581390952) (w 0x7fc3ac819b0932 0x99c13283b30a4a 0x135428084fd1362 0x1d9a273c2f708ce)) (q (w 0x712314c7650a6a 0xf342d187790f52 0x18a40548879104a 0xffc2738431085e) (w 0x13041f3847f06b2 0x1dc0a48249097e 0x80a0f7c34503de 0xd143c386ab0c22))) (q (q (w 0x1dc0f7827303e6 0x139c1ff41f385fe 0x9cc0f980c30d2a 0x92403b834503de) (w 0x25d43b340778292 0x25d43af41ef8ef2 0x1a840f9c76b0e6e 0x80e03b842b084e)) (q (w 0xd1623384f509cd 0xd1421780c306c1 0x1cdc38283ff051a 0x52403b82030ee6) (w 0x1f9a03bc2ff0492 0x71439e41498dce 0x123c03c41c58eee 0x1c04291852107c6)))) (q (q (q (w 0x1c2c230891e8407 0xd6600985b085ff 0x17e21b0c23f1005 0xf9e00880130012) (w 0x184a0bfc00902fd 0x11fe00880090026 0x1452273c39f09ad 0x65403c461187ae)) (q (w 0xc0411f826c8c53 0x192e06e847e84db 0x271a330c4650825 0xa22088c1110072) (w 0x1b9e13c8289820a 0x19da0a4c4f50291 0x127624e82a5051e 0x1c6e33784e50cd1))) (q (q (w 0x144c1eb84690fb9 0x13ec11f851513ca 0x1934328865500ea 0xa3415282a3051e) (w 0x1d6629986648ea3 0x1f7603b866f0cae 0x144c34686330d8d 0x22f2319c51513ca)) (q (w 0xea3f0c4bd0966 0xf5c0ec47e38856 0x12cc19983a48fdf 0x12cc4084803897e) (w 0x19aa402c4bd0982 0x1dc332853b085a 0x19741998662901f 0x199c44c88051023)))))) (q (q (q (q (q (w 0x1dc4c58751101e 0x207629c866c901f 0x203c03b883b8cca 0x100a407c0770cae) (w 0x1ea43c883a50ffe 0x12f425985a30b42 0x2430444bd897e 0xf5c23487c10022)) (q (w 0xb7428a89e70a26 0x5844c086510c9a 0x1d4425e8805049e 0x199429c866d09ea) (w 0x199c331865d0666 0x130425986570186 0x1f74407842f00ee 0x1d4627a8520897b))) (q (q (w 0x11fa1d2c9a10749 0x144a3eec6bd08d2 0x4c2f147ff858e 0x18222f1c0090022) (w 0xf8428f48058022 0x14bc335480f89fe 0x1dc33786650852 0x13d444383a490bb)) (q (w 0x1dc25f84c10966 0x12cc4c78664874b 0xe943368663097e 0x17c42f785a50f52) (w 0x226432e87e10666 0x1dc33386630856 0x12ba1d2c42710ba 0x19ac29a866d09ea)))) (q (q (q (w 0x19941ff83450862 0x1dc1d2871b0492 0x14044a84077897a 0x116402981d0868b) (w 0xe961f1807880a7 0x50222cc3e30a49 0x4c40241418062 0xb4c3e344af8012)) (q (w 0x12f60b086bc8967 0xfd21d2c3a50a45 0xa9412543f589ee 0x257c2b886de897f) (w 0x1e3c1d0884a8983 0x1ab21d0c3330faa 0x15c63fb86df0556 0x76238dc1770c25))) (q (q (w 0x7dc4e647e187b2 0x8fc141826503ef 0x12e43c7883e8fef 0x13ec3ff480589c6) (w 0x1fbe23087ee8fff 0x11fa41fc42d0edd 0x13dc27c851907b2 0x217616e87cd08e2)) (q (w 0xfac199897b0811 0x2284314826a90d7 0x59c0b986048c53 0x59c0b9861290db) (w 0x5ce218878482cf 0x12743d348778a76 0xb0c12b47a78dc6 0x22061f5894690f3))))) (q (q (q (q (w 0x107240cc4e11031 0x130c34e441d8b0e 0xcfa261c4e1098e 0x774183433f8012) (w 0xe403780711142 0x5841254039806e 0x21c41cc838480df 0x1afc19986b480e3)) (q (w 0xe1623b87fe83bb 0x144c1eb846111f5 0x144a2c3c51513ca 0xf6448b469d8822) (w 0x22161e389429107 0x972071c23901c5 0xe6c438425d82ee 0xf5c230887a910f))) (q (q (w 0x222e46e85150a26 0x228e16d82dd0d59 0x1f3443fc88310fd 0x220e45186ad0dba) (w 0x144c1eb84610c3d 0x22b2451c51513ca 0xd22456c4e30142 0x19e22fdc3330bf6)) (q (w 0x258245ec3d7055e 0x12dc20548e789c2 0x1c6c12f4407880e 0x102e34187210e5e) (w 0xf92050c0a1110d 0xfcc33044b7821e 0x1c6441e865887e7 0x28218fc323063e)))) (q (q (q (w 0x12e442240a18466 0xf6423d85168467 0xf5c23084ae8647 0x198646e85150a26) (w 0x12be1ec83d7095d 0xf5238cc89107b5 0x1a821b6c36d0776 0x1dac21883bb93de)) (q (w 0x1a821eac76f0cca 0x279438c471b8862 0x20fc1ea47198a2a 0x35a1eac5330a62) (w 0x215206bc3990736 0x8240aa83110f8a 0x210c39b47c584e2 0x13ec16488a2908b))) (q (q (w 0xf54299875e90ab 0xbf411286fa87ab 0x1bee2968770844b 0x1a521c4c42d0711) (w 0x22f417f48878862 0x14543e685130d62 0x20ca448c28d0e16 0x13dc24e82ff1366)) (q (w 0xa3444884fb09f2 0x1c2c1c48886893b 0x1c0c382852f0cae 0x10b4383438987aa) (w 0x224623a851687ab 0x241a451c47b1065 0x10c432748bd85b6 0x23de3ce80b291db))))))) (q (q (q (q (q (q (w 0x230e04888c30f39 0x1b7243fc87f1115 0x14cc36b488b8a76 0x7ec194490d8712) (w 0x245e10487128653 0x157242dc4b510b5 0x1e7a2aec51509f6 0x2c400a40198032)) (q (w 0x4ec196491f815e 0x24c3df8039004e 0xe614189a5120e 0x24e35385870ce1) (w 0x216a205c49f0815 0x102c35e45438a86 0x235a205c68305b6 0x1cdc1f580470666))) (q (q (w 0x14c43b784290eda 0x1c840b6876b09be 0x1a0c16d89070f7e 0x22422c3c6a10412) (w 0x11c39b489187b2 0x1d642c3840a91af 0x1f42205c533121a 0x102a2c3c7d31346)) (q (w 0xb6c2c386a104ea 0x14cc48687590d06 0x14c6298876e8817 0x9a40fe819b0852) (w 0x9c05980910f6e 0xb643f9849f120e 0x21123e8c2370d7a 0x82418885af0ada)))) (q (q (q (w 0x48c07387d10552 0x1e923e8c6a1014a 0x227c1bd889703f6 0x13ec1618038908b) (w 0xb8c17480b7046e 0x14c621885308073 0x14c435047d18fa2 0xe43e882750a63)) (q (w 0x1d6448685330816 0x102e058860a8073 0xe823acc42d0db1 0xbc0ad43a189be) (w 0x9c0b4860a82b7 0xb5c12b82590e5e 0x162c47881a28fa3 0x1aa20d1c5af0ada))) (q (q (w 0x8e443c458b8862 0x102e205868a90f3 0x184a046c08d02b5 0x99401380910272) (w 0x23c63df87b7120e 0xba4376823905c6 0xc241c485330dae 0x243416186fa921b)) (q (w 0xe2436b82e90dda 0x1bea174c3090a66 0x146c18485330072 0xc241c486d70a92) (w 0xb6437d40398a66 0x15b449f87368a93 0x1a0c46583110b5e 0xa34296877105b6))))) (q (q (q (q (w 0xe42a486bd0412 0xe2436b827505d2 0xe629983090cca 0x14c2174c4310935) (w 0x105a01cc5330072 0xff421943438686 0x34c3c6452d882a 0xc420e81aa8a63)) (q (w 0x248a019c033005a 0x2542025c04b139e 0x2bc20541ab8a0a 0x241ac440b8d16) (w 0x10e41a343598022 0x152623887fe883b 0x3222a1c4c50a85 0x1e237dc123014a))) (q (q (w 0x231201bc0370182 0x13ec0d348c588e2 0x243616787d2834f 0x25e2260c3090981) (w 0xf5c4f1492385a6 0x24ce27a8514924f 0x2782191c2dd0645 0x8dc478493d89c6)) (q (w 0x3ee03a80fa91e3 0xfb2231c4e108c5 0x1f400c4325864a 0xfb626f886a8033) (w 0x1f122fdc4df0bf5 0x1ac01047c58546 0x1ae25a85428043 0x6225ac53310ed)))) (q (q (q (w 0x13d44374019805a 0x861ae8020805b 0x150e16482c70ce5 0x21ae00480130659) (w 0x21be13a82710d21 0x23243bc9870d21 0xb643e6408d820a 0x1ed63da824a9287)) (q (w 0xe629980390ebd 0x1ed2299c4310ec9 0x15bc38949478146 0xb6445b456f8412) (w 0x220e4418674916f 0x238440cc15d1031 0xa442b748e182ba 0x1d7c4ba86d6929b))) (q (q (w 0x1f4c2ff49598ed6 0x25324afc9a30e5e 0x8c40d9494d808e 0x230e00788c28463) (w 0x1b7a25fc0ad097d 0x13dc2f142a5854a 0xa9615682a492c3 0x204a4b4c4f90021)) (q (w 0x102211ac2350372 0x30c3474325864a 0x110449649798d8e 0x25ee01a808a925b) (w 0xfea12ec0b104b9 0xf142e2441f883e 0x261e05989368b8b 0xb8c4b2c9650f6d)))))) (q (q (q (q (q (w 0x265629c8772931f 0x22a4d0c039131e 0x24dc05980f500ba 0xe5425680350f7e) (w 0x126400381390026 0x7fc211819b006e 0x1edc05f83b30a4a 0x1dbc01ac43104ca)) (q (w 0x135417185390a6e 0x1764d084fd09fe 0x17602e80391329 0x66207ac0c310dd) (w 0x256439b41038206 0x10c40ccc6a1085a 0x174437c539134e 0x14dc437405d8a6e))) (q (q (w 0x19d446a875890df 0x25661e780e88eb3 0x1b7a4cac53b0dad 0x7924d0c05d131e) (w 0x8dc01a405980b2 0x17417187711306 0x1b7c4d084fd09fe 0x62c09b403580ba)) (q (w 0xeb44b24137829a 0x5640d2414d8072 0x21ae008886a89ff 0x5324d0c3990751) (w 0xf643ac414d85c6 0x10c43f886cf0d22 0xf84244887b08de 0x1b5c36e85230a42)))) (q (q (q (w 0x14ec1718039075a 0xd601a814d0dae 0x21aa0a6c2d90f8d 0x7ec24c436986d2) (w 0xb0c38c41fb8882 0x144c21b83688883 0x14541e0871993ca 0xf643f847598a42)) (q (w 0x30c354486b88de 0x269c1d6898e934f 0xe402e803504ea 0x20e201ac03501ea) (w 0x231410a83950042 0xa0c0de807913a2 0x7ba10ac28501b2 0x10c4354873f085a))) (q (q (w 0xd40f7c7711306 0x5543d848c580ba 0x1dac21786a08f63 0xd824c7c16102aa) (w 0x1a0c37d89ab8172 0x20bc2d188370592 0xa3401a8271131e 0xe41d6823f0eb2)) (q (w 0xb1c35e82e3118a 0x23141d6823f0eb2 0x20aa4d7c03905c6 0x24b40cd86b3001e) (w 0x15ac24180b904da 0x11bc28883c7100a 0x10c4247848906d2 0x1d4405482710916))))) (q (q (q (w 0x1d6416382c9051a 0x148c1f183e1047e 0x120a136c039075a 0xf3c402856b1356) (w 0xa3405482710d12 0xeb411f87590592 0x23144d7826d0072 0x26bc29d82e3006a)) (q (w 0x10c446b86a084db 0x144c21b847e858f 0x202c3f846b393ce 0x39c1b583d90032) (w 0x1ec050815a8033 0x124c2888079078e 0x6416f436b886e 0xc240e4898f041e))) (q (q (w 0x1d1c05b828f0492 0x3ac03e815a8927 0x1a0c28883c70142 0x124c35e82dd08f6) (w 0xb1c3b7836b08fe 0x2a413880c9019e 0x168c2be8837051e 0x2dc43385a10b2e)) (w 0x1acc31d874707c6 0xeb43a8852307c2 0x2c78072 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31058169933765299298639091808047630361364256571396),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(12,27405999389367062346682794466787496784950601170953),(16,340316931007193313763440874919893052563589),(21,9371815283689679724670),(22,1148557009375166508),(25,35667370426229327921487879),(26,9408222319298554003481),(27,11678179472),(28,1040449),(29,1884359),(30,89462576903016338275115013),(36,779215655408902277),(37,5111746637720833914677003883356284),(39,742796666782169733297973993489),(41,742798178566701107933872422941),(44,71333117390393272100331653),(46,68723839328281),(52,14351918195407746891782),(53,462804624541409830061243905413651257065492),(55,93091014622876103306747924),(56,476416250957304180279747413941679877767188),(58,102815948365981),(59,974901),(60,95668115996806),(70,351306061514465296),(71,124824616366432827151122451),(73,76473782309431246514880540),(75,1139516820744798354),(80,3394583748519991353363),(90,12080873621),(91,1523770),(93,9866139701226494640779349021149481066978768789510),(94,152834129715218),(97,17114144825),(98,11946737823),(99,12953542695),(102,180756172468212223397914157078),(107,10404346509172259651611),(112,66801232054392092378579076),(113,139100771754132),(121,93089501971846010809688084),(122,1148516865388519449),(125,628940037776913478527738871934),(129,10330460438842279403540),(136,106115422822557),(138,13134536697925339783204),(139,14899789971),(142,703177749821822150881258446868),(144,84626873593023827017891857),(152,12886220956),(153,19948530537359028045004804),(154,10920724719606218121224),(155,15237474508084322050083),(160,30830486299435568262791184),(162,1052287421288860518264385323050),(163,139101174456489),(164,1148557006153941126),(166,1139548160047620269),(167,119988322805682997972582406),(171,1085473625686147206),(173,2877899257575767162896),(175,15385039467768126316549),(178,1148555359906709682),(179,815244452360765536),(183,1139510223473844393),(185,139649319157872),(186,8486533703786325909568),(191,579421832369809290518511001762),(192,1026919682631073957),(194,125351036887061),(195,1126006022332702874),(199,1324114368627269666),(200,9408979020254428250293),(201,596749063320563530166000779398),(204,1085466477517864985),(205,1035923583082487970),(209,6511277459260454420065837109215257),(211,139104060186811),(213,8080529691580627656851),(216,1139536612759609513),(217,14499438098204019703812),(218,140203706269889),(223,139102986395805),(225,126455179509862),(226,841871770675455212186455416857),(236,1144042962843959422),(238,1026915278745280556),(244,1144046262788374705),(246,13208400238163494576175),(247,1134975280180797465),(249,1026873495155712025),(250,1130535463905878190),(251,126455314186407),(253,131957436235947),(257,1148555360107364486),(261,89462576889503340034138120),(265,58337570675921678262050950),(266,2787921216083361192705885158933281883011719292),(271,797230050293841964),(274,619042866131027389897327747206),(280,118779396986073865080848388),(281,126033911278571412229750804),(282,94905362591999278646140963),(293,11363464596172608667668),(298,693322893679162034484863508488),(301,1042400223539132569968949502025),(302,6936791021115491459205),(310,9408681697455796379673),(317,584365431650461100515561529484),(320,855787295844155546),(323,14794640053176776130566),(324,49479902519319),(325,869298093786636422),(338,1135006066506440733),(355,2843689410140916106059039821804928215841751065),(372,92917121941569),(374,7121289991997915218074),(382,9224214305103387164806),(383,9335119974268373172288),(396,77077913200373681049804934),(399,22817562677),(400,21878325319),(401,1139548158436941981),(402,484581366350101476004750321302406057476100),(403,887298196832829572),(404,1144045712696983723),(405,950348591616016516),(406,9224173766658688598148),(410,12544200348022356475909),(413,11953868503918762827780),(415,128657491853509),(417,108210888664130605846118472),(418,9408695264887715373203),(419,1053968771944571042),(427,140200686035110),(428,128657491853384),(429,923326993851793540),(432,17114292374),(433,127006478827584),(434,986391134744920196),(436,1126028564334477490),(438,473729549459073222025188354138179373326356),(447,76773468046097090494890110),(450,139103590375597),(452,12885942325),(453,140204511338684),(454,15502737448),(455,14966833318),(462,9408920467961110290625),(464,15385039471619370197028),(466,9408965481963996708998),(467,1531274456545656852),(469,102762974766778877578125332),(470,139105066270805),(477,6198560925111036583961),(480,140202565394622),(490,132504036868160),(495,13503584177088541573166),(498,139652943790238),(499,1053968771273293926),(502,31133566511757491043901476),(503,107606942218116409841975316),(505,1139539913710534820),(506,1139539913844867250),(509,1053968771944571045),(511,17114341564),(512,89464237146013418421166085),(515,1603340847750348836),(517,9297974253752610160668),(519,1031439776006709404),(525,108210888664126757219663910),(526,1067479570826682530),(527,1076488969104679077),(538,1135012666797727808),(542,1126031314254446770),(543,1134975281522778137),(544,76473782318448895761727644),(545,1135039060378394688),(547,76473450412166856345714728),(550,13134604256868626178089),(552,564532698138107373520033136656),(556,140203706007711),(561,267426182052009765736313929769),(563,1148555359369568424),(566,12581746875160054218820),(572,8855247895676850700337),(575,128657491853408),(577,84628386424216047893815318),(579,11363757331797856657428),(581,1148557009375518910),(587,762606125225517592552715616276),(588,1080995317913796782),(589,131949784727617),(590,9334917254002434875445),(591,139100369035427),(599,1139539363417530392),(601,1139548160047718573),(602,139649318920257),(603,139652943790241),(604,3416373),(605,107901241636127014692552764),(606,774674667687813157),(607,93090424349583742737874973),(608,1135009372758876221),(609,37178453904766319857147940),(615,124826092412252981700476978),(627,137454121533587),(639,89464237146013418689732646),(644,139654150996068),(659,5071181823651981825033096855437474),(662,131952670466149),(664,144294678971646624732295564830579313655812),(665,11342315604),(670,13208400242012121243686),(671,14647012050793696116740),(672,106179065807071620372715647736749119029252),(673,1139514622123278364),(674,14610172612439680614406),(675,869298093786660998),(676,139104395681965),(677,93394131737692822401679396),(678,3481897),(679,693275741587213894793495289881),(680,3547417),(682,1211524377943007266),(683,292187098531859823111512309828),(684,2150158270771006118235229424582662),(685,3481929),(686,1139531664620732460),(687,8707732492637753811089),(688,3514697),(689,9372081002112122069045),(690,140200685994144),(691,3252503),(694,3449113),(695,2048684320914489877796327516274696),(696,1135006073687121981),(697,1031430429688086701),(698,1135012670756855861),(700,3416349),(702,3514653),(703,3547421),(704,3547433),(706,1148555359436677295),(707,846776247090651232),(709,138554639351848),(710,2531625),(712,3187015),(713,3416365),(715,3481901),(716,3187055),(718,138001327235236),(719,2629913),(722,3547445),(723,3383611),(725,89070240825423),(728,89070240825416),(730,774708206148550700),(732,3285319),(735,756693807639068712),(736,1144003375592931454),(738,122606016749714),(739,14610298737421724516418),(740,139654083887169),(741,507612242114560930430376452229),(743,13134568225872584286281),(744,3449173),(746,102762421346442267177951261),(751,279804977834523939713377796104),(752,3514721),(753,1053967671761666148),(754,131956697530471),(756,1130529961582698643),(757,3449189),(758,139646433362020),(761,3383655),(763,1053962173263609884),(764,1035916984536039526),(765,30528771529030002891366470),(767,89070240825428),(768,2793781),(769,810737003167514676),(770,864780198695960640),(771,869292046472691846),(772,89070240825368),(773,1134996176338190460),(774,1004400035360940166),(776,1139548159376588957),(777,89070240825440),(780,9335043398780787884076),(783,128657491853396),(786,287234733838021518402490253380),(788,855776848537370768),(789,9372080991117005791285),(792,9408708775685859287174),(793,76776124724033519018672156),(795,9408708775686597656730),(798,13134604257418381959203),(805,8633995063634928296032),(813,9408708775686597656746),(816,9335178533707644641304),(829,140200350539946),(831,102768066640152603845730333),(841,9408708775685926494342),(843,120409476784285),(846,1139548160047677605),(860,869299743993495686),(870,1085473624947933318),(873,97867340628112),(882,139101174407316),(883,6368978700119328753749225296330775),(884,1148524020670529670),(889,869290396399935622),(890,4888526236156368524870305942093964),(893,84627943612281336904228886),(896,140200551514246),(905,89464237146013418689732616),(906,8855234388183685071007),(907,837764099160416317),(908,9335178532610146533554),(909,16174022696),(911,1053962173263855674),(912,815240602995916828),(913,139100369035433),(915,139105066909720),(917,1053962173263740972),(918,1139531664621674629),(919,103366241001619),(921,105015240040582),(930,106115691053190),(932,1148524019462676614),(934,1148550409084084358),(936,140204713033918),(938,869298093518200966),(940,9408979025749301756082),(942,1139516819939500166),(964,797232802361991302),(965,3449141),(966,2150158270771006118228631549427716),(967,3416405),(968,3481957),(969,2924853),(970,9408924951217557471366),(971,1004422576154566802),(972,1076457628526428294),(973,1026915284316102803),(974,1360019),(975,1582216129874555527191914881269764),(976,2353039319606038632744716985540628),(977,2924865),(978,584378427639960483573290868876),(979,6247457583120606595285313569333268),(980,3514709),(981,762606126775075623240781414445),(982,762606125262424593148619890729),(983,140204511576257),(984,210471871788570618082449686553),(985,131404391661743),(986,148569731631237256790002532360),(987,12752167062),(988,8486317523306758316182),(989,140204713017532),(990,9335083949870273757348),(991,12617949348),(992,1139541012483776675),(993,869292046204256390),(994,2352920464969006630196708823474196),(995,1139548160047677613),(996,1139516820744978580),(997,940872213290279997006282137629),(998,1139548160852983981),(999,125906699329699),(1000,9297974262550314066044),(1001,103366241099939),(1002,3416421),(1003,842271547481686112),(1004,89765878323125514370580505),(1005,107602884474855998054113353),(1006,9335119974269178347564),(1007,106114617516182),(1008,76776124651994073097543806),(1009,1630377),(1010,11400610310641192304676),(1011,140204511707329),(1012,11342733462),(1013,103366241132707),(1014,15302295669),(1015,628950013407461923093472321662),(1016,140204713017564),(1017,1139510223473844388),(1018,841868141684265480612632395801),(1019,9224407969235293659304),(1020,16912392245),(1021,12953542806),(1022,12752167078),(1023,139104060137645),(1024,9371810779537410039833),(1025,12544321954009664102473),(1026,126033911278573611454472212),(1027,138001259675772),(1028,9371972902526925578265),(1030,309521886043754412736338427924),(1031,17114710235),(1032,6778560536),(1033,94905362591999278646181930),(1034,126033652947595385855451161),(1035,13134604257418516668452),(1036,93091014645395750912434217),(1037,107598567364772951415431204),(1038,138544975192088),(1039,1139548159443738805),(1040,1148557009039663285),(1041,131947905482817),(1042,93090424327065744601137177),(1043,103366643851428),(1044,106115422920868),(1046,131403183644834),(1047,93090424327065744601022489),(1048,16980598910),(1049,1053962173263904832),(1050,93091568020694714965925929),(1051,3514649),(1052,71334187369106840803901597),(1053,16911966232),(1054,12544168821175362166809),(1055,15368847456),(1056,1139540462862344365),(1057,84627500849882925092773908),(1058,4888645092908910103338716476342445),(1059,11946737727),(1060,1144046255203950657),(1061,12544240884268099248148),(1062,693275741144415467583658205204),(1063,139653345689640),(1064,102762421346442267177754644),(1065,13134568224771998818340),(1066,1139543209426526292),(1067,107606942186582415216246804),(1068,12752216214),(1069,1531291499445788692),(1070,1139543208487002208),(1071,9335106465119564177492),(1072,37782916814591226898964516),(1073,869294244891959444),(1074,12885926001),(1075,11363577191111498047513),(1076,2352908083755225069485065934897160),(1077,1148557009375305885),(1078,7084364968756828586048),(1079,98964435640345),(1080,227806659927713056307292815380),(1081,1139516821348917417),(1082,626473226486803862050391171156),(1083,693300829860184462728724979737),(1084,139100771754148),(1085,1053962173263806516),(1086,1080989263283986477),(1087,9335137972173403299892),(1088,13134644787066249257001),(1089,9334863210806100983836),(1090,107606942727027017099419721),(1091,132504036573224),(1092,1026913077574344741),(1093,1080962873125511220),(1094,2352898179328105732265202023694356),(1095,9408708775136103604384),(1096,9335178527111715979421),(1097,1026915276597567525),(1098,8855464075062946955301),(1099,1085498366912733360),(1100,1026913077574279192),(1101,1058450378587480221),(1102,1148549861274534057),(1103,8154384221869138354346),(1104,1556615),(1105,76473302901278406086074432),(1106,8744815141316982169778),(1107,9224227824150619988131),(1108,12752142483),(1109,7221300425027028185615278119755812),(1110,1531274456545533971),(1111,13134568225872584024105),(1112,9335119983066211024996),(1113,9335119983066211024940),(1114,89463204128345290686365721),(1115,1139543211641315501),(1116,1139543211641413805),(1117,107606942186582415551791124),(1118,139100368904340),(1119,1080995317913796785),(1120,10940022933),(1121,1035927431373037715),(1122,9408974431431575461913),(1123,864790645868568640),(1124,90720179495058),(1125,85766269313049),(1126,1080995318115123374),(1127,130872897946866261183111176),(1128,107598678076771388835078185),(1129,815249400096120988),(1130,250093207523047756379608817689),(1132,693275741144415474181533311001),(1133,475399504078475974550111887380),(1134,9335178533708785746077),(1135,732882568219427143149739647001),(1136,250083535157183584670851604488),(1137,1261038683667202055),(1138,9335119958324179501084),(1139,13134568224770857803817),(1140,1139548159443640477),(1141,12544308441011691626516),(1142,16173563928),(1143,103366241132713),(1144,104466222588000),(1145,25692182716768009245106198),(1146,138542827675707),(1147,91269935308932),(1148,869298635421351964),(1149,1053962173263708200),(1150,35061247084264401714487304),(1151,15237560108917600051250),(1152,3136320309993406652420),(1153,9335178527112722612397),(1154,1139514621720625180),(1155,12617949332),(1156,1139514621720789020),(1157,815240603533221912),(1158,1139516820744904867),(1159,106115020202148),(1160,140200686010518),(1161,864785694038827049),(1162,93090424327067394069930009),(1163,89464237186550213382578184),(1164,1080992568060772464),(1165,1139541013222342768),(1166,1139541012483776624),(1167,8855252395984117997680),(1168,1139548160853319900),(1169,1148557008569901229),(1170,99512245125148),(1171,1139536614504374429),(1172,140203907703006),(1173,815240603533221972),(1175,8486317514509389709340),(1176,11946737687),(1177,140204712886460),(1178,8412530538214551486492),(1179,12148048020),(1180,6678451024144154902600),(1181,56826192017950459277180956),(1182,12544200348022960726041),(1183,84627943648315082530856985),(1184,309521886043794948981476851772),(1185,1139548160852926637),(1186,106115020071060),(1187,148569731631237256790271008776),(1188,1085473625216491680),(1189,99517413490845),(1190,16782984223636575101623001793100513305),(1191,623997344674162589130818617468),(1192,9224227824150619857043),(1193,51180409762775086090076171115845353492),(1194,32644723786275776908001300),(1195,1148555356685066407),(1196,703179261901438377002587602964),(1197,1134992876326527001),(1198,240186059693377558900690329608),(1199,846776247090651220),(1200,9335183030162460082276),(1201,1139543212245614718),(1202,140204511314101),(1203,89464679944441726964629529),(1204,1139548710139166867),(1205,140200686092464),(1206,777463219196379063835288641562),(1207,84628386293591865611698196),(1208,1148557008368713906),(1209,3726625146244608368665),(1210,3726625148993387438105),(1211,93392213042092835504160793),(1212,774688408965840936),(1213,62870636630567370907287684),(1214,732894658104826097096957657113),(1215,138554572243009),(1216,3557007381),(1217,138554572021825),(1218,139654890127456),(1219,815241702977716356),(1220,105556941905961),(1221,105564391022645),(1222,15503483030),(1223,52780115271717),(1224,138546786836505),(1225,1148555356684951711),(1226,98963630334004),(1227,12581165902560712269860),(1228,1148555360107765935),(1229,106115490078896),(1230,127005539770518),(1231,102762421346442267177754649),(1232,12544308438262912557076),(1233,846776247090651269),(1234,1139515171880214682),(1235,1148556451766542376),(1236,129207448993948),(1238,13134590743870720876589),(1240,1458311),(1242,1139516821280751640),(1244,102762421346435668765810712),(1245,1139540461855711389),(1246,10330856742414945779720),(1247,12544781321171186032660),(1248,15772393628),(1249,1139548160853369020),(1250,139103993372860),(1251,12953542822),(1252,1139548160450330797),(1256,8080529691580627828893),(1257,56826413396900891879309452),(1259,309521885785499995703800725549),(1261,12544348973407935168532),(1262,126458737082518),(1263,1148550409084166319),(1266,139104999809212),(1267,140204712763580),(1268,17047617661),(1272,9371513498528542793769),(1274,1080989262411112489),(1275,58032165966646245971009561),(1276,7084004634600371822633),(1277,139654083887229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455598,get4 s2455598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c40b0830d0031 0x21ac1ec87530fe2 0x92418481c905be 0x6617382e5051e) (w 0xfa41c0808302b5 0x6445940838142 0x17e423185be8033 0x4c23e848b0862)) (q (w 0x246c00c80090022 0x8bc14783e11162 0x1d4421b8445016e 0x1fc429d88e505c6) (w 0x20c1e383cf0a2a 0x9c4163895d0906 0x23141d6852307ba 0xb94147803905c6))) (q (q (w 0x178441b822f05ce 0x219c2d085970b46 0xc3c01a826d016e 0x144c45281d88033) (w 0xb0c22080dd13ca 0x23201ac239134a 0x1bec07480eb00fa 0x29409185510afe)) (q (w 0x1f60528551019e 0xa3414882930c65 0x214429d85ec82b7 0x1a34052807d0bae) (w 0x144c28882db078e 0xb943b981290eb6 0xd437b815b0e82 0x1743c383ad05c6)))) (q (q (q (w 0x107201ac0190072 0x10840a18035081a 0x1edc1d8826509ae 0x1e1c1d682e3046e) (w 0xc2c01c801900ba 0x11a411f8526806b 0x144c36386f7114e 0xa8c147851513ca)) (q (w 0x643b94143851a 0x1c4041426d8072 0x20142ee82e5045e 0x28405e85670bb6) (w 0x1c442c86f680e3 0x120c06781030172 0x14441e388050ad6 0x50c05483091002))) (q (q (w 0x1e1c1d680350dc2 0xe4171801900ba 0x2022038c26d0252 0x2124041c43108d6) (w 0xd4370826d00e2 0x6401c805d0f0e 0xd611b89b08033 0x17629c82e90d41)) (q (w 0x82444088cf0be1 0x1404180896480e3 0x11c03889248207 0x14e43b5876d0e6e) (w 0x126a038c42d0852 0x2c419641438a72 0x25443df89070276 0x140418082c10506))))) (q (q (q (q (w 0x50a136c2371362 0x25fa02ec05d00e2 0x1c602e86a90862 0x1dc409481a30621) (w 0x1f4436280710412 0x6402e868b046e 0x1b7a038c86f00bb 0x17602e807103de)) (q (w 0xda438c843902c9 0x1c628989e507ae 0xb6c01c83ad11d2 0x1dda0b2c05d046e) (w 0x68e48d88b108c2 0x11c2b789050059 0x19c421686850cfa 0x14ec344402d8862))) (q (q (w 0x232c02e802d03df 0xb60b280190d06 0x1b3c216894d0db1 0x21fc34882c90d92) (w 0x6436e84311106 0x1b5c094867500ba 0xb436b853b005a 0x13c4279806a805b)) (q (w 0x35c1b6887080d7 0x6dc14385770bb2 0x138c035827704f2 0xeec3b5406b845e) (w 0x7743e287f481af 0xa2413c84c5107a 0x35c094848311d6 0x6401c89630862)))) (q (q (q (w 0x169c11784e30152 0x168c3d488370b36 0x13140e2416590ce 0xa243538279085e) (w 0x4a424188eb0f8a 0x640b286c30ede 0x169c11784e30152 0x168c3d488370b36)) (q (w 0x6fc16e80b710ce 0x59601c83ad0a2a 0xb24180823f0eb1 0x47c093806a838b) (w 0x1dbc42e86bd00d7 0xa2424180c90e8e 0x21c442d839904f2 0x594471831f078e))) (q (q (w 0x8bc05485070032 0x1ea441b859b0b4e 0xb405b88670b46 0x17401c83ad038a) (w 0x83c03583108193 0x1ea42cd85a70152 0x18e43a3871d0b46 0x219c3c585af0a76)) (q (w 0xf5c3ee406b8032 0xb7419185130a2a 0x2dc29d806b0d7a 0xeb428381c50192) (w 0x1ae016803900ba 0xe642d386e70905 0x21c42cd856b098a 0xf1c433822f100a)))))) (q (q (q (q (q (w 0x11c42a185110cee 0x19c43e286730f9a 0x2a401c83ad0862 0x232c0f7801909c6) (w 0xb402e806b0d06 0x30c29c86a0805b 0x1c202ec02d04ea 0x19c411b88e905b6)) (q (w 0x269c1d680c301ea 0xb413a803900ba 0xc442cf893e805b 0x2dc08e806880bb) (w 0x176108805c80d3 0x3c0038139130d 0x1edc13483030336 0x1e8c2e7406b846e))) (q (q (w 0x172038c4530622 0x219a02ec1230032 0x129405b85cf0f26 0x16b405c831106c2) (w 0x326199881511e6 0x1f60f6807d0bad 0xb6428989e50fb9 0x83c038411d8d7a)) (q (w 0x1cdc3b5876f023a 0x1a8402e876e80e3 0x109c3bb405d8e6e 0x47629d86a711aa) (w 0x52c1e987f30ee1 0xccc45d86bd074e 0x1cdc350876b0412 0x1c4bd4165814a)))) (q (q (q (w 0x80c28f83470956 0x10fc02683ad12e2 0x5941e7853901d6 0x1f542d78311040a) (w 0x15ac2b685790f1e 0xecc1d886fb1252 0x1ac21689b10172 0x2940918019046e)) (q (w 0xb407381310072 0x2132026c4310612 0x1aa440281318ad6 0xf3c05286df0e7e) (w 0xfac03e885082cb 0x294091842d0d46 0x1a9403b869b079e 0x15ac2fa893f0d22))) (q (q (w 0x168c2be895883db 0x684103882f011a 0x7b436786990e62 0x15ac37d80cf0102) (w 0x1a2040c0a50246 0x1b643568553070a 0xccc104820700ae 0x1a4403f801d06e2)) (q (w 0xe9c31086d10d9e 0x15e43c7880501d6 0xf3c05281230102 0x20142b68876803b) (w 0x7418885ad0b5e 0x6641e7853902ca 0x48c00c8431009a 0x1c200ec02d014a))))) (q (q (q (q (w 0xeb40c8842f07c2 0x48c00c81430ee2 0x1db400e8039005a 0x13600e802d00ba) (w 0xd1c288835f07b5 0xebc3f48971083a 0xeb40c883e10766 0x8dc073842f087e)) (q (w 0xb400e81430072 0x260c1d9819080af 0x39c026805700d6 0x1daa026c01d005a) (w 0x6439b842f0192 0x1743b7802d0246 0x7401686d70eda 0x17d403e4057809a))) (q (q (w 0x1dc40283eb10a2 0x1d4c3be873d0eee 0x64188853b0dba 0x1a61e780a50246) (w 0x1c62d688051115 0x294038842f00d1 0x4c439e4069879e 0x11e429d88050d4e)) (q (w 0x48c00c80710622 0x15c03483cf014a 0x76016801d009a 0x10ac02e811d1045) (w 0x76016801d0852 0x25e416c8539134d 0x100c0a581cd0f7e 0x15ec3c880eb0812)))) (q (q (q (w 0x2144199825b0ba6 0x1a9435184df07d6 0x8dc214842d0d32 0x13606186a1079e) (w 0x1a84026853b0d4d 0xb405281230072 0x7407a80c304ea 0xb625a8772803b)) (q (w 0xdfa026c039003a 0xb5c3df825d0e5e 0x23542b7868d0d8e 0x10b43a0877b008e) (w 0x743b981290032 0x257202bc2370072 0x1ffc02386f7045e 0x1e1c36380830e82))) (q (q (w 0x2a427185390f8a 0x13435580570dc2 0x743b981290032 0x743b988490072) (w 0xb435540198072 0xe400e801904ea 0x23d408180b68033 0x84112401d8032)) (q (w 0x21ec301839508e6 0xbf444d89d112a2 0x1d411f83010cf6 0xa3415386230cea) (w 0x130428082a50ae2 0x12a016c019003a 0xc0444d894f042a 0xb4324868b047e))))))) (q (q (q (q (q (q (w 0x13042b882a50a02 0xb600c828d003a 0xb415389950db9 0xb44bf8019003a) (w 0xe41d681c4803b 0xf6c18083c0805b 0xb6016801c8097 0x247445984610d85)) (q (w 0xa443ee853b009b 0x144c4f3802d016e 0x64146851507ae 0xb600e8039075a) (w 0xa3428a89e70095 0xe400e83ad0032 0x7bc341404b805a 0x2dc38b82930f9a))) (q (q (w 0x741d68019051a 0x76025802d0072 0xf2c1e483a30649 0xaa41518674805b) (w 0x15e058893a8097 0x170202ec3d710f5 0x1b1c03a825d0e5e 0x6414687870556)) (q (w 0x1a600e80390472 0x237447487ef0a25 0x1a41d687731092 0xe400e8019051a) (w 0x2c405785c080d3 0x1e1c4a1884880e3 0xaa436382ad100e 0x1a434687730032)))) (q (q (q (w 0x56a034c01d0072 0x1bdc14a8787075a 0xe400e801900d2 0xa343e685c880d3) (w 0x1b1c1848563075a 0x6403486e10546 0x205a00cc039003a 0x1a622e801d82c2)) (q (w 0x14cc00c853b0ebd 0x6434f807d8032 0x1660b8805880ff 0x144a040c2431151) (w 0x20e16e832310ea 0x9c01282d101f1 0x4f413240258302 0x56434a408d8272))) (q (q (w 0x392064c7070d62 0x13fa067c4fb09f2 0x13e417f40e5841a 0x145207ac5190a2a) (w 0xd9c23e410389f6 0x20c428a411d86ba 0x145427c87c08263 0x64337413d8a32)) (q (w 0x56e01c81438ed2 0x596358891311bd 0x262a0b8c3891061 0x22bc44341818862) (w 0x26b438587f1088a 0x13844a985a10f22 0x1c2438386cb045e 0xbb20c8c6e30d62))))) (q (q (q (q (w 0x66616286f3037a 0x6860e0821303cd 0x8bc0b082970499 0x112c06a8530839b) (w 0x25044ac815108b6 0xccc276857b11b6 0x1bf4371825b07d6 0x1a5414682bf0e12)) (q (w 0x10c43df82370852 0x19e4092842d0e0e 0x1bfc37c80b10cae 0x5c04d870b0c4e) (w 0x1a5200bc3cd004e 0x5c365843113f2 0x5e385842d0e0e 0x25520a8c3890e1d))) (q (q (w 0x1c1c06486fd08ba 0x1ac41e68431085a 0x26c385801703db 0x57402387b4802f) (w 0x1c2c21886950dfa 0x5e00b870283df 0x1442101c3d50e15 0x3de0b8851301ee)) (q (w 0x195c0c0812503dd 0x1b2c24e809b0e16 0x10a40c841718cf2 0x11c41eb8933037e) (w 0x39c07b815105fe 0xff404d870b02e2 0x5c38686cb0406 0x3241f588da81ef)))) (q (q (q (w 0x10c421482d90e12 0x1c0c1fe870b0f7e 0x80c07b80b10cf2 0x9c04d80170e1a) (w 0x1f9412940178e0a 0x25d432b40f789c2 0x1b2c4ba888682a3 0x5c638586570e06)) (q (w 0x24243d489bf01e9 0x7b4204870d0bde 0x2cc07ac8c70192 0x1c2446188d507d6) (w 0x5c421884290d2a 0x5c04d870b0cae 0xccc26f83fd0e0a 0x5c638583d50e06))) (q (q (w 0x230c05980e701e9 0x1c241f581810d96 0x137c19984310852 0x5c421687070e06) (w 0x5c04d870b0e0a 0x29c19a40178dfa 0x22ec04e802c814f 0x137c3ea878f0742)) (q (w 0x11a4451402d82be 0x3d627087aa813b 0x1c0c34a81510d95 0xa344eb86b082a3) (w 0x267c33c8907118e 0xfb42f784c50f52 0xccc26f80170812 0xf3432b86fd07d6)))))) (q (q (q (q (q (w 0x544383415f8e06 0x1ee20a8c70b085a 0x1ea44cf4171846e 0x102438685ef1212) (w 0x24dc483814b02be 0x137c32b83eb002e 0x1c1437e87030666 0x1c2c216870702a2)) (q (w 0x10c437e83630e12 0x26243d340178e16 0x57e0aa81a482a3 0x28c37182c90cf1) (w 0xa34126824b045e 0x64602388e08303 0x16442cc83df0685 0xdbc0c6833b0b66))) (q (q (w 0x10242268401034a 0x1dc1f58463135a 0x17cc14b8161045e 0x16843c8854d0b36) (w 0x64400c84e1039a 0xdc4203418d8412 0x1ac20c8c45f03a2 0x10f4290409d813a)) (q (w 0xb4c3e641a589fa 0x7b622e84ba837f 0x204c06880d30a81 0x22020f7c4ef04f2) (w 0x1e5a0f6c4d903da 0x6ec0a24203878a 0x4944a3414589de 0xb140cc80fc840b)))) (q (q (q (w 0x84600c8668840f 0x84438442158ec6 0x1dd44eb873a8423 0x14d43be4225885a) (w 0x1b0427683cf044a 0xb2c37886870efe 0x84415b82cd059e 0x8963b6828d0ec6)) (q (w 0x1d1409681570865 0x24bc3aa808d0f9e 0x96412b86430d0e 0x5c212dc225046e) (w 0x2cc0488269035e 0x964013825b01ce 0x84411b822504ae 0x86418a42118ec6))) (q (q (w 0x96e2228954844b 0x97627c84f707cd 0xf9a138c997133d 0x11d412e427988c2) (w 0x8e432d42878a32 0x1b4039812e8513 0xa4e106803c851f 0x1dd214ac047128d)) (q (w 0x3bc0f342a3885a 0x79e3798199037a 0xe920e1c4a10385 0xf5c13c42a58dd2) (w 0x266c38442798a26 0x42c42c42a7842a 0x190c36682ef062e 0xa9e15382150e12))))) (q (q (q (q (w 0x1eb4154c2730cd1 0x57427088610a96 0x84436d81c30d4a 0x1b04151845d07a2) (w 0xa3415e82b90efe 0x8543848687054e 0x8ae11586b8854f 0xc72155c46f1375)) (q (w 0x892115c3170456 0x8ac09686f30d72 0x1c2415382258576 0x1b02115c643042a) (w 0x14ac4eb87810e92 0x85438486430e76 0x84436d829b0546 0xf3411586f109da))) (q (q (w 0x9e428a42a78ec6 0x1dfc16a82ab04ba 0x85610a8709054e 0x1b6c0e182a90d49) (w 0x236433442798422 0x9e412685a3106e 0x854343829909c2 0x57411586f1045e)) (q (w 0x1b6c15181c30d4a 0x9320e1c73b0422 0x145210ac22f0536 0x1a92115c4fb057a) (w 0x14bc13987810186 0x70c3be82110db6 0xa1c28a42798cd2 0xa5c360428785aa)))) (q (q (q (w 0x146412e86f108f6 0x1b6c14685150206 0x3b40cc41038422 0x976169890281db) (w 0xd3c00d81530001 0x1dd4199885707de 0x1d3c3928641085e 0x610886db0152)) (q (w 0x21343ba82870d0d 0xe4c00086a512ea 0x20dc0e1877d0e76 0x23ac2d087910ac2) (w 0x1bc448a85a30f52 0x40c00c87090456 0x138c33480a904f2 0x63b182110db6))) (q (q (w 0x53c09a858d0429 0x6e26e85c70f1a 0x1df400085350efd 0xf0c0c340018386) (w 0x4d616989c88207 0x84436d80a90ec5 0xbac11f8282829f 0x16dc1188824842b)) (q (w 0xd242eb83210b4a 0xe4c42585df007e 0x10bc3ba873b0666 0x16f405087250c82) (w 0x1df40a78763100a 0xf1c10886db0386 0x14ec38484670002 0x14d43bf88310f02)))))))) (q (q (q (q (q (q (q (w 0xfe0e1877d0a5e 0x1d4414b82f10de1 0xf9c09a84370d82 0xfc14687bb13ce) (w 0x1dfc3c08831073a 0x14ec29a852f0e12 0x70c3be82110db6 0x1eba000c6690002)) (q (w 0x9e4000403f89ea 0xf4c40240018eda 0x1714142414f8566 0x1712007c00f048a) (w 0x20b41418281048e 0x14042908523001e 0x71a0e1c301001f 0x6430b41c78026))) (q (q (w 0x25d430b42118c0a 0x10b430d863f0c5e 0x184c29786470862 0xc2ff80350c46) (w 0x228201ac00d0016 0x2c01a85c105ee 0x17fc108800d0006 0xe00680030016)) (q (w 0x2e07a87931359 0x3617885010a41 0x201ac4270001 0x105401d40f58852) (w 0x84620a83468077 0x2118c41507f5 0x109400042478842 0xa0e20a849884f3)))) (q (q (q (w 0x20cdc4150335 0x65c00042878856 0xa8e1fb8000832f 0x2153c4910001) (w 0x108c00042a9892a 0xab624680008557 0x5d215fc4150bd1 0x122c0004175882a)) (q (w 0xb1e20a839c8583 0x7da16fc5850001 0xe3400041f7882a 0xb9e20a846685cb) (w 0x2174c4150fb5 0x263400042ed87ea 0xbfe20a87f685df 0x1072000c99d0001))) (q (q (w 0x1054461430b882a 0x1ae20a806a861b 0x2332187c41513b9 0x10540b84311882a) (w 0x7ee20a81fa82e3 0x22fa18fc4150651 0x13344064321882a 0xbe42924325898e)) (q (w 0x28c4b74329891e 0xbe0178132865b 0x9fc13e802100f1 0x172c0f5827b037a) (w 0x17c06c80f10c0e 0xc162837306f2 0x3c615780f28043 0x1e2079c29d03dd))))) (q (q (q (q (w 0xc35c40798006 0x7be00182fc8267 0x1b3213dc0030c19 0xc3cc427d8006) (w 0xb16001831884ff 0x1cca17ec0030e01 0xc3a243198006 0xcee001835a866b)) (q (w 0x382109c0030425 0xc19540e18006 0xc9e00183268657 0xd921a1c0030c0d) (w 0xc0ab43478006 0xd6e001854682af 0x1d221aec0030de5 0xc3a643618006))) (q (q (w 0xd96001869286c7 0x1d721b4c0030ea9 0xc3c4436b8006 0xdbe001879486db) (w 0x1f0a1b8c0030c61 0xc0c943738006 0x52600181488327 0x6820ccc0030331)) (q (w 0xc10341a18006 0x79e00181e6840f 0x892152c0030549 0xc14542258006) (w 0xe00180ec8517 0x3b61bc83c31231 0x3f21bfc43b0429 0x22403c438586ba)))) (q (q (q (w 0xe2618b81f10216 0x721c6c2eb1336 0x8ec390401d89c2 0xe56341886304ae) (w 0x199413980c30d41 0xe8645a8736873b 0x15340d6820d107d 0x55407880470b42)) (q (w 0x28c21786a104e6 0x184c23d89688747 0x4f439688410a2a 0xe8c39b413d85a6) (w 0x1af434183a58cca 0x4f423a89bb0777 0x1c1427c84f708fe 0x83405d8664878b))) (q (q (w 0x11fc1dc842f0d42 0x11d43b786bd0d06 0x97416a844508ca 0xf1428a85111242) (w 0x1c743a3822b016e 0x11fa05dc7050c72 0x1f1c4dd892709ee 0xa6435e868308ee)) (q (w 0x1af212ec28d052e 0x21a41d2811b06b6 0xf6413980470d06 0x13dc217847f0d42) (w 0x1cdc11780bb09c6 0xe96382825d0152 0x144c4f2846508fd 0x8340e743a5874a)))))) (q (q (q (q (q (w 0x1e3421781b90d42 0xe9c2648331028a 0x165c1d488ad014e 0x94c2d185a10f52) (w 0x138c31c871d0e8e 0x1af44c780a9045e 0x13e428987c7088a 0xf1c41f83a50772)) (q (w 0x1c1412e87370176 0xb4c16a83ba828b 0x1d7c3828665028a 0x1194081847e828b) (w 0x13ec0d382bd13ca 0x1d7c05d8145016e 0xa6412940bb8e0a 0xb4c25e80f68207))) (q (q (w 0x58424b4145851a 0x4f42f886bd0b4a 0x145422284f70b9e 0x2dc11781450a32) (w 0xfac19984e30456 0xdec0fc81c6828b 0x7ac0f184f909ee 0xb4c10d88730a26)) (q (w 0x52c0b081a70d7a 0x1e441748409088a 0x5141e383a70ba6 0xccc06b828707d6) (w 0x2a43b5870509c6 0x2ec332873701af 0xe8c06b40bb8ebe 0xb5439b86bd0d06)))) (q (q (q (w 0x1994382838b05a6 0x2ec41887730ebe 0x6433240bb8ee2 0x2ee3af80bb01af) (w 0x57a0a2c2450fad 0xabc037415f841a 0x71e099828480df 0x91611782990499)) (q (w 0xab211ac23501e5 0x227c44b87a5063e 0x69c27c83db06f6 0x11c411188210a26) (w 0xbba126c9c1059e 0x135c39083b102e2 0xe542c38907046e 0x13dc289843901ce))) (q (q (w 0x11fc05d86d7059e 0x9763b883d907ae 0x31417980cf0709 0x1c841be813911e2) (w 0x13e427b87c908fe 0x974474851909aa 0xb3c073872f072a 0x97605d86d70ee2)) (q (w 0xb3c12b879b012d 0x6bc3ce8166850b 0x13dc09e825d050a 0x145426a82570822) (w 0x2ec36b82cf0a32 0x1b943b8413d8ee2 0xc5a0b3c0bb0dae 0xef425b83e50232))))) (q (q (q (q (w 0xd4208830f1042 0x128c42941af859e 0x174c2ad8791069e 0xccc12683a70ede) (w 0x2540d7876b0f36 0x52c01380b30122 0x1d7c052813d078e 0x59c023825d0d06)) (q (w 0x1dc405d86d70d42 0xb3c3df86650e6e 0x59e3b880bb0dae 0x11140a5859d0a25) (w 0x1e442e78409035f 0x137c19983a70ba6 0x10bc143876b07d6 0x1dc4167873702ce))) (q (q (w 0x4f41e380bb0dae 0x1a0c332875f014a 0x56440d40bb84ba 0x1c1406b875e827b) (w 0x184a05dc0bb01af 0x22720b3c23b047a 0x8dc17b82670766 0xc54166828e849b)) (q (w 0x69419082830636 0x6961d983b10a4a 0x6438284310499 0x27a2126c6a10ebe) (w 0x1a8412680bb0862 0x101c0a58826849b 0x250414682a1016e 0xe9c2e9879107a6)))) (q (q (q (w 0x2ec1e987370666 0x1dba12ec75f014a 0xffc4c2428f81ea 0xb3425080bb0a0e) (w 0xa3c227825d0d06 0x1d7c00c87050176 0xc541b6831684bb 0x8e415b82f10c6e)) (q (w 0x13b43b980b705be 0x2ec12e84e909d6 0x9763af80190e0a 0x148409d81d31059) (w 0x209c1788289062a 0x13a427680b7056e 0x1dcc17b88f08277 0xa263af80190e0a))) (q (q (w 0x1a0c35e83d303d9 0xa3e14682cd0596 0x2ec3b9813b0512 0x9343af80190e0a) (w 0xa3c05d428984ba 0x1a0c11280b6851f 0x7b415a829f130a 0x23c2150c0bb0a0e)) (q (w 0x26140ab812d066a 0x141c15083d30d06 0xa24275828f0a36 0x1c14126825d0176) (w 0xc32150c75f0032 0x9643f58613033a 0xa8435e817702ce 0x2ec14484eb051e))))))) (q (q (q (q (q (q (w 0x64382824d04ba 0x13ac14787bf0ebe 0x93412e80bb0512 0x59e3af80190e0a) (w 0x5c401380910c25 0x9340ce89070f7e 0x5c60b3876b0f9e 0x1dcc17b81a500d5)) (q (w 0x67425082370a52 0x6438282cd049a 0x1dac41f875f0176 0x1dac01a817102ce) (w 0x1f2a0b3c66502ce 0x364103417189ba 0x696109834303aa 0xb120eac20d0741))) (q (q (w 0x7cc38d424d86ba 0x1a820f9c42d0cca 0x74143839d03aa 0x16842a68791130a) (w 0x2ec22b86650a0e 0x1d7a00ec76f02c2 0x1dcc1ce81d5905e 0x2ec33282b10a52)) (q (w 0x763b7801d131e 0x22d42c484b903a9 0x10bc3508273041a 0x1994158801d0ed6) (w 0x1cdc4c780bb0ede 0x1a200ec6bd03e6 0x1634125406989ba 0x277c126800e83ab)))) (q (q (q (w 0x9360b386d6801f 0x1f4332401d803a 0x1c14168836884bb 0x266a144c01d04ba) (w 0x1c1400e82b90436 0x141c4c2425d84ba 0xb2c18a428f8176 0x1804243421b8436)) (q (w 0xf4c0568333074e 0xa2434180bb0ebe 0x59c36b825d0dda 0x97639b842f0ed6) (w 0x141c21880c31309 0x199212ec25d0176 0x1a840b386d704e6 0x7cc126428984ba))) (q (q (w 0x3e40d0864a83e7 0x28400d41a1803a 0x1cdc02380a71342 0x5c422a8449094a) (w 0x1d1c38e863907a6 0x13b426d825d0d42 0x1ea405481f30ede 0x24543c5860f0b46)) (q (w 0x2ec14d82890cca 0x6e3af81670dae 0x7400d83610d05 0x2ec0f9876f10ca) (w 0x2ea00dc1f3051e 0x9360f9876f0a52 0xc4a0e9c1d30425 0x682147c1d303ce))))) (q (q (q (q (w 0x79c07f80250042 0x5dc02f82b904ba 0x740bd802703a6 0x840ed867a8043) (w 0xbc445383450c26 0x1dcc280801d0572 0x8600d86ed049a 0x4ac1ae834313a5)) (q (w 0x84c0f040258572 0x75c44740ff8572 0x17c01080ff004a 0xbc445383450c26) (w 0x9343b985010572 0x9600d86ed003a 0x84012855f03dd 0x9343b98501003a))) (q (q (w 0xa92010c01b0dda 0x1bb412687730a02 0x740de82210036 0x264a012c01b0dda) (w 0xc9443440ff8a02 0x7ac2228737008e 0x136c144825d0d42 0x6c37683d30572)) (q (w 0x2ec1598025003a 0x84341875f015a 0x1dac227854a8343 0x6840a5817b105e) (w 0x199407f812f010a 0x1dbc144888f0236 0x9343b982f103e6 0x1bb400e875f07a6)))) (q (q (q (w 0x1b5c15980250036 0x59c05d80210d06 0xa042e28522804b 0xae42808005004a) (w 0x9343b982f1003a 0x16010801b0dda 0x18dc06f83430629 0x229c0028613028a)) (q (w 0x1dcc28082b905e2 0x7400d86ed049a 0x140c10a400581ae 0x22407e401b8382) (w 0x1200ec0cf00f2 0xe1c20b40218a72 0x643a140258706 0x1bfc00c865e8177))) (q (q (w 0xa341ad86b6819f 0x46c128882502aa 0x154401288430996 0x16ec2e185f30b4a) (w 0x197c0548047069a 0xe0403b8731019e 0x155a012c4e30706 0xe0c1c083eb0666)) (q (w 0x10bc3a540cf870e 0x1a6c03b8731019e 0x1d4a012c743004a 0x14bc00240d78a6a) (w 0x30c3a9875b01bf 0x197c139869b0862 0x3fe1438025804a 0x1d0a0a2c2ab04c9)))))) (q (q (q (q (q (w 0x1d2c32f873112ea 0x3fc34d8025006a 0x4400485aa81ff 0x9bc40c41678026) (w 0x73627081cc8343 0x3a0e9c27311b1 0x9d44a6400f85e2 0x636137818c83af)) (q (w 0xa520b2c27302c9 0xa7411a41ef84e6 0x84e01a845083e7 0x85607a80df0ea5) (w 0x1892110c2cf0f7d 0xe0c1c085fb0992 0x1d0c10984df0666 0x24cc1e38513088a))) (q (q (w 0xd44033806500c6 0x13d4398835506a6 0x1bfa031c2150eb6 0x1b4403182cf0176) (w 0x59a031c65f01fe 0xe2a032c465058e 0x9436886ff059e 0x20c4289406780c6)) (q (w 0x139422282cf0177 0x6406786250dfe 0x1d0c1f5833309be 0xe04216874b0cbe) (w 0x9436887310706 0x14ec3a940ff80c6 0x279c032416781fe 0x1d6c4188821103e)))) (q (q (q (w 0x1bfc16785e50a5e 0x1b4407f875302ce 0x19a012c063004a 0x1d4c297875b1062) (w 0x1401281670862 0x10b406b8004804b 0x3d2031c0250eae 0x14d44018753019e)) (q (w 0x16f4002878f079a 0x1d2c39883330692 0x1d5c1c1838100c6 0x1492012c743004a) (w 0x8a410b827b0622 0xb3c4108315062e 0x194400c86b080c7 0x19e0b4894a80cb))) (q (q (w 0x2c405780190c12 0x19c30240cf80ca 0x19406780af0162 0xb42de834e80cf) (w 0x77435a80470726 0x33e01286bf0c3a 0x35e48382bf012d 0x3c207fc01302fd)) (q (w 0x9cc106815512ee 0x104c0a5820482cf 0x1aec4208377000a 0x11c4c0829902ce) (w 0x1d944dd87350d02 0x1a7c23a8273085a 0x13ec268861f0dd6 0x5a633184f909ee))))) (q (q (q (q (w 0x1caa0bfc0730e29 0xc9c14b841308ee 0x4400980090e3e 0x13e427b84fb09a2) (w 0x1b7429786d68427 0x85e4188215885a 0x104c419833d0165 0x143416782db057e)) (q (w 0x13dc26887bf126e 0xd4418803909f2 0x12114c42f042e 0x8d605683a7079e) (w 0x54413981551369 0x175c2d2824f04a6 0x8bc07380ad046a 0x546271832f051a))) (q (q (w 0x55410685891169 0x19cc3448273102a 0xa3416a82d30c9a 0xb742c48164846b) (w 0x262432b8679102a 0x54414682350e16 0x13ec05b88310072 0x14342168413065e)) (q (w 0x1a9a0a8c22909a2 0x20c40a8823581be 0x7ca0a8c42d085e 0x6b401e8043108e) (w 0x22342d3854d0312 0x94c139859b0b42 0x2b40aa820d0cba 0xb54169867d0d6a)))) (q (q (q (w 0x1c4437e86990e7a 0x135427181510c5a 0x8a411788310072 0xa3421784fb016e) (w 0x1c0a0a8c025085a 0xe40a8816982d2 0x54621782291062 0x13dc26887bd0c3d)) (q (w 0xcfa0f9c15109f2 0x1344209851906ee 0x5460a884f909ee 0x2a4139897704a5) (w 0x16c4393824d89c6 0x23ec3958155041a 0x4400980090426 0x54423a88b108ee))) (q (q (w 0x8a4117842f03e6 0x13dc27d83fd016e 0x46208800989f2 0x1512009c1390335) (w 0x942ac4151804a 0x84e012879e83e7 0xb2114c0250f19 0x94079402d804a)) (q (w 0x96012814081e7 0x244c37e824d0cad 0x8bc004814b002e 0x20c401c84fb016e) (w 0x3ce17180f28283 0x1934022804104ca 0x22d42428033035a 0xce1178077041a))))))))) (q (q (q (q (q (q (q (q (w 0x1a2433581d30009 0x23fc2d3842d0066 0x20dc11780770b36 0x20d42d0854d0b46) (w 0x37c335403389c6 0x99401e80f28083 0x10b439e820d0242 0x32a01ec7110c5a)) (q (w 0x1ad432880471262 0x1942022c673015a 0x10b411a40f384e6 0x62c01980448243) (w 0x20dc02381a90312 0x9442d0854d0b46 0x2a4271822f04e6 0x6240c5803c8067))) (q (q (w 0x1ad433e873d02be 0x169c41b854d0066 0x9442cd85a30b42 0x138c11780a904e6) (w 0x13544dd81210082 0x44004814b09d2 0x10b441884fb016e 0xa5c0a04033806a)) (q (w 0xe401986950d62 0x3fc27d80b71062 0x85427b84f90012 0x62c48040339062) (w 0x6a41d480a70202 0xf602388430196 0x45c04c811307c9 0x16c415f8045817e)))) (q (q (q (w 0x20dc3d4854d007a 0x9cc12885a30b42 0x13e426984d50152 0x2dc11783c709ea) (w 0xf601d84e309f6 0x182425780b50089 0x135401a803b007a 0x13d427c84f709a6)) (q (w 0x240bd816b0296 0x85c01980111082 0x46418842d046a 0xe4019c0df002d) (w 0x1b52008c0111062 0x20c401c801102d2 0x5fc087831a8023 0x2441db83e50232))) (q (q (w 0x37c48c403d8676 0xd4216803b007a 0x13dc26984d50f92 0x5f441884f509f2) (w 0x24008816d02f2 0xe4004801102ea 0x2621780351062 0x542008c54f0cad)) (q (w 0x13d440f403b8a7e 0x11611b84d6807b 0x59a04cc2cd0e5d 0x25d428440a78146) (w 0x2d63c287410ed2 0x1c0c4e3838d0ff5 0x1aec04186808197 0x4060fc807881ff))))) (q (q (q (q (w 0x44e21882730d3d 0x159408d81ef0cc5 0xa3416586d502ba 0x88c4b541198d02) (w 0x48416881188243 0x1cd4218869f0446 0x244208cc42d0ec2 0x2664090c4d50766)) (q (w 0xd8c2b241418652 0x7b41e8868106ba 0x54627484f50ece 0xb9a0afc1ef0d01) (w 0x1d8408c86bb02a2 0x3d4218869f085a 0xdc20a0c141000a 0xa74340835d0432))) (q (q (w 0xa34007836f0dd6 0x46608c86bb0282 0x55c18c810b0f6d 0x23da085c6d504fa) (w 0x241c1ae80270026 0xc740a0c2f30f7e 0x1b5407a810b062a 0x14ac002410b8862)) (q (w 0x42c167876702a3 0x42e08c87690daa 0x1d84002815d0409 0x11c0858273085a) (w 0x1a43b041678cc6 0x20d42d0842d0f22 0x1bac3b387f90d76 0x1a0411282d505a2)))) (q (q (q (w 0x42c139828d02ce 0x72c38940698cc6 0x16842d3854d04ee 0xa5c41a84630b36) (w 0x9cc270828b0d76 0x59a0b4c22f008e 0x13bc0b486810532 0x10b43b080cb0dd6)) (q (w 0x1da4184873500d2 0x466331810b0232 0x1a7a0b3c2d10515 0x14ca08cc1190862) (w 0x32c37541698942 0x1cd40f780690532 0x5743318309024a 0x5a434f842d0ec2))) (q (q (w 0x9f2034c0050216 0xb5418a83170256 0xa5c231845d0ece 0x1bac11781670d76) (w 0x1d840348681044a 0x1a7c171810b085a 0x198c089811902d2 0x9040cd40698216)) (q (w 0x1a407a40cb84d6 0x44e418814c80d3 0x1c0a08cc2d70515 0x120a6c0690042) (w 0x5ae3b281698a6a 0x5dc3df414d829a 0x107c4b8416d85b2 0x91a0bdc7690a3e)))))) (q (q (q (q (q (w 0x1b413484d70026 0xc7418a810d025e 0x2440bd80390e06 0x1fcc0b7825903be) (w 0x127c0b685ff047a 0xefc1de808308ee 0x187c16c84f90a2a 0x5343b3847b08d2)) (q (w 0x21408681008107 0x1eea080c1eb03c6 0xb2c477410d85b2 0x5b6080831c829b) (w 0x1da408680210ecd 0x1d9a010c0390106 0x1da4086816f82d2 0x1c0c085876501be))) (q (q (w 0x8612480830042 0x2794041c9a908f9 0x1d9c418803d1042 0x8a201ec7690042) (w 0x70a069c0d301aa 0x9b4340410d81ce 0xe43b48021021a 0x5ee29b8766821b)) (q (w 0x4363b2810d0586 0x1d4411b85e50289 0x1da4331807d05c6 0x47c10941458072) (w 0x5140eb81270246 0x64420381b7066e 0x164c3ea81cf03a2 0x18d439a89670b12)))) (q (q (q (w 0x1bac148820f08a6 0x8435d8159021a 0x1f434f87610eca 0x4363b2817b0cc6) (w 0x1d9c167895f0079 0xf6086870302d6 0xf601e80df0ec9 0x22411681f10ff9)) (q (w 0xc54010803d062e 0x1d9c0868703059e 0xf42f2408982d6 0xbb40f4831c823f) (w 0xed41d8812d04f2 0x47c0a482ef066a 0x60c09c813f0166 0x95c3e4879b004e))) (q (q (w 0xb3c01e8089046e 0x434381816b0ece 0x22607a803d8042 0x26c05c88bd00d5) (w 0x9d40948843019a 0x198c01c8769000a 0x20dc44087670d3e 0x245c2c4858f0faa)) (q (w 0x9d40448735008e 0x8243b081590cc6 0x1a438184310d3e 0x8601086bb007a) (w 0x82007c2b7001d 0x14ec002403d885a 0x2e601e87650113 0xb344a287cf1255))))) (q (q (q (q (w 0x5f41cf80b2819b 0x4363df8907081e 0x1d9408682cf02dd 0x1c0c01080cd007a) (w 0xf5c47440218172 0x1429a8172807b 0x8c44e085168173 0x24400084d70616)) (q (w 0x25c48383ad012a 0x884167890d0ed2 0x33638782370362 0xac06680b90f0d) (w 0x643b4402b8e1e 0x1f82015c66f0056 0xdac38740b987ae 0x2d433740cd8286))) (q (q (w 0x20c447486e10942 0x33435540b58172 0x2d623080b5019b 0xb54086c15b0e1d) (w 0x2d605a88310a26 0x7042e081ab03b1 0x20e40f581e300be 0xae4147411f80ea)) (q (w 0x88c4fd412385d6 0x48c2af8133023e 0x47e05c87870572 0x47c1bc869703b1) (w 0x48e29a8786823f 0x7640c9847b0f0a 0xd7407780dd037a 0x664002810903ce)))) (q (q (q (w 0x47c0d282b901f6 0xdd4045807881df 0x172c00f81eb037a 0x36c06c85c1004e) (w 0x7e03a806101fa 0x16c02f8347038d 0x76428280dd040e 0x6940778003003e)) (q (w 0xae400d82b9023e 0x17040be88628007 0x6e3e7872f00e2 0x1a3200fc23d09cd) (w 0xacc31586f70006 0xc52001c5070536 0x88c37a81e103f2 0x17e100831080b7))) (q (q (w 0x1e82030c8510e79 0xfac08a4071852e 0x22e117810280eb 0x2038c22f00e1) (w 0x3440f94001846e 0x138403840d581aa 0x36619980f680e3 0x36e14b816101ed)) (q (w 0x224c27080f30489 0x12fc35d40dd8d7e 0x2dc11586b104de 0x1aea06ec89301ba) (w 0x19cc16a80ef80ca 0x239c0ee86ba81e7 0x16843c886bf088a 0x37628780f301ba))))))) (q (q (q (q (q (q (w 0x3ce21880df0d85 0x1ad43c885cf0d75 0x3cc4bc824f0b42 0x1abc339822f0146) (w 0x1f435882bd05aa 0x1384222828d0ca2 0x37434782870d7e 0x13f43d9828281bb)) (q (w 0xbdc291852509aa 0x69c1bc808281ef 0x20c3dd40fb8456 0x2512041c93313ce) (w 0x1ab433988f900ae 0x3f611b828480af 0x24167869d0441 0xb9c29786c68207))) (q (q (w 0x1421680350d86 0xfa2084c42f0012 0x168c28885e1078e 0x52412783dd01ba) (w 0x1b1c4bc8831007e 0x28c117829901e6 0x1abc35a8393024a 0xdac0a386c30ce6)) (q (w 0x14328819d0862 0x37608486bf09c2 0x1afc32889750d75 0x1ad406e868f0212) (w 0x24344d1893a81bb 0x132079c0e7059e 0x144c01e86bb019e 0x96443184d50296)))) (q (q (q (w 0x3cc34782cf0212 0x194400280dd0d5a 0x146427c804c807b 0x1ea442583c70a2a) (w 0x1b0c07a80750bde 0x8ec12b814b019e 0x26c05886bb0b6a 0x3cc34786b5007a)) (q (w 0x1afc00286510132 0x37435682cf0212 0x1ab408480fc807b 0x1360ce803d01ba) (w 0x2c61e780a50bbd 0x1e4403a81af0b9d 0x33e167899f0ba6 0x1a3c14386bb0d6a))) (q (q (w 0x1ab401e8673009a 0x194408486bf01ba 0x1b1201ec0ef000a 0x1b0a026c03d02d2) (w 0x23206ec04d0862 0x3ce0ab80ef8282 0x92402b88f904ae 0x19407a80dd046e)) (q (w 0x15e35d804d0d86 0x1b1c2a889bd00d5 0x2944cf852b0bae 0x11c02b80e7024a) (w 0x1b1421686b50d7e 0x1aec07a8005007a 0x1a3c02686c30ca2 0x7744b9403d81ba))))) (q (q (q (q (w 0x134361842d0d7e 0xf435686510d76 0xf4218868e807b 0x65a01ec04d0d86) (w 0xc52026c1890a7a 0x2428a40578712 0x3761b5870280cb 0x8436a82730cc5)) (q (w 0x198a084c0dd0d3e 0x8340aa854d116a 0x14bc0068768822b 0x2794002847d086e) (w 0x20d405b84fb034e 0x1b5416a81150b42 0x1a43b280210fda 0x271442f400d807a))) (q (q (w 0x3400480651122 0x1a7c084870305aa 0x118c39c400d81ba 0xe6411440dd8d32) (w 0xccc23641098736 0x20c43b4867f0a26 0x1dec1f584e10e82 0x1b841b5868d000a)) (q (w 0x45621781490056 0x144c08fc2d30079 0xf2093c44508a6 0x4ce14682d30016) (w 0x20c23482c70bed 0x4cc3dd851513ca 0x37c34688310186 0x8bc0b4868b050e)))) (q (q (q (w 0x20e34284a10cea 0xde41ed87230239 0x24cc297868c8287 0xc2448484a10286) (w 0x37c3464143800a 0x50e0a18821028b 0x20c0a185350d15 0xd941b84083800a)) (q (w 0x24442a889bc8287 0x494052899f0bae 0xb1c43d416b808e 0xb4c09a89e70a2a) (w 0x19d416a887e82df 0x1d42f787a9133e 0xf40ac80f502e7 0x1b5400c86cb037e))) (q (q (w 0x1b7c27a84310d22 0x5fe111803c82f7 0x62636a80190ca5 0xbdc36541938d96) (w 0x13540b541978312 0xc6c1ae867505ce 0x12b422c416b8d22 0x7b447c419984fa)) (q (w 0x266409784e901ce 0x5ac146806d00e6 0x1a440cc831b062a 0x1b640028431079a) (w 0x62436580f5085a 0x1b5432981970d9e 0x194c0bd800480db 0x10b436c86cf00da)))))) (q (q (q (q (q (w 0x1f9c09080f680db 0x13d40ce82e680e7 0x4be29a86de8243 0x1b436e81930242) (w 0x1f544424121806a 0xb542de85150f1e 0x2c41998675069e 0x1b7c27a81270daa)) (q (w 0x1b740c983930a6a 0x48436c804700da 0x1b7c27a81268243 0x1b540b5c5350b9e) (w 0x1b436e85fd0faa 0x64c21786d9050e 0x129c240807282f7 0x14d436f84f5024e))) (q (q (w 0x10bc14386d902f6 0x1b741c981210d22 0x50a039c19300da 0x83433a869105aa) (w 0x5bc3d4803d133e 0x5ac36f85ef09ea 0x64c03686dd0a6a 0x21ea090c0730daa)) (q (w 0x19d427a81350646 0x1b5429a80b10dbe 0x83401e8047101e 0x64c09082870d22) (w 0x49e03686dd00e6 0x13d4191805d0a29 0x2c436f867511f2 0xa9c36a803d0a6a)))) (q (q (q (w 0x1a44023820d024e 0x1b436e8121050e 0x4ba02ec0730326 0x1a44106803d1246) (w 0x1b640c98073085e 0x17603686dd00ba 0x1b3a036c0cb1221 0x176329800500ba)) (q (w 0x1b82039c1670079 0x32e002805d0a5e 0x486065842d0db9 0x23e4111816d0629) (w 0x52c0ac8445007a 0x1f54016899f0b9e 0x14ac36f402d8f1e 0xe4411184b108e2))) (q (q (w 0x1b2c01685bd069e 0x188402e86e10072 0x10c43488653008e 0x32c36e86d50666) (w 0x49e36781210db2 0x14ac0ac81730dbd 0x17437080390d96 0x1a4409086d90d9e)) (q (w 0x194c06586dd0862 0x174c3c88074825f 0x19d42a7899f033e 0x49c240841902ce) (w 0x17d42b5812f007a 0x1b2c31086d5005a 0x17437084e50072 0x48436c83eb0d9e))))) (q (q (q (q (w 0x32c36e84310d22 0x1b7407a86d70ca6 0x16e420d402d8196 0xbc2b483f10316) (w 0x1fc327402f817a 0x2f600487c680ff 0x5a065c0190ccd 0x1d92090c7850072)) (q (w 0x22dc01e412780d2 0x24cc4e184ae825f 0x5ae0bc803c8287 0x197206dc22f01b5) (w 0x6842d187a91372 0x10c416e864f0c9a 0x19544a187cd005a 0x13d417b86570602))) (q (q (w 0x19720b7c42d0cce 0x16843c8817380ea 0x5be0b7800482f3 0x5ee17b883b0cad) (w 0x6e406880ab0075 0x9dc4b683a7036e 0x1ea426684c50736 0x179c2f783ed0b4e)) (q (w 0x1934331833300ea 0xa440ac83c7095e 0x5ec0b7803d0fe2 0x10b421886670c9e) (w 0x195417186150cb2 0x195c17e807b0602 0x199a01dc48905ee 0x2a03dc42d02e6)))) (q (q (q (w 0xb6c0a1400b852e 0x88432940ab89ea 0x102068c14b1132 0x8bc09940418862) (w 0xbdc03186550ca6 0x195a031c1470292 0x199c03181338a76 0x19bc0618287085e)) (q (w 0x14218866b0082 0x18e16c803c8083 0x19ba0b7c0410a59 0x1417381738a5e) (w 0x7fc0cd417b8cd6 0x240bd81328313 0x19ac002816f0cce 0x5be21681338082))) (q (q (w 0x16843c888110811 0x193c1f586550342 0x199c27080411132 0x5e425f417b82de) (w 0x19bc0e2864d0cc6 0x22640bd80391062 0x199c020864f04de 0x12a401d416f82de)) (q (w 0x259403583b30a3e 0x5bc32980ab0cba 0x10401c866f1062 0x13d4173403b8266) (w 0x2ae16a866080d7 0x193407e85d50ca5 0x1ec2f787a90156 0x199c00281bf0cc6)))))))) (q (q (q (q (q (q (w 0x1974020842d01a2 0x1ee099803b0cae 0x11bc4dd82cf01ad 0x260406c40ab8e4e) (w 0x194c11782990cc6 0x11bc4dd864d0156 0x1ec27d87270caa 0x199c068865d07d6)) (q (w 0x4cc01d8657085a 0x22432b403b8082 0x10407a866a8083 0xaac1c740418076) (w 0x13d401f82f70fce 0x3d43358173007f 0xee002803b0082 0xb4c11188451171))) (q (q (w 0x3841ed404188f6 0x8ac0bb847b03b6 0x1ee41380fb034e 0x2ae40f89e507b5) (w 0x158a068c0210da9 0x2462001c5070006 0x26ec28984f709f2 0x267c39e40d785aa)) (q (w 0x38600484b281b3 0x10bc39e87b10d4d 0xf41578005024a 0x9cc12540fb81c2) (w 0x4ce12486a7112a 0x87c169816d10e5 0x52c0b08445007a 0x2dc39e808b0b9e)))) (q (q (q (w 0x28c0998147050e 0x1e442eb85a509c6 0x1c2c07d87770ba6 0x3b40c3408b8032) (w 0x2dc27d87ff026a 0xabc14c855d007a 0x64385808b051a 0x112c22d81088117)) (q (w 0x13b41178171099e 0x54c0b184e300ee 0x3b62e8860f0b9a 0x3b405b82b91335) (w 0x12076c161007a 0x1cf40a7856b0a9e 0x19aa084c0ad0cd6 0x1c2c084878301f6))) (q (q (w 0x6433540fb8d4e 0x1a9c13980fa8213 0x3ee335842f0212 0x5205ec0bd0079) (w 0xb3439787d31346 0x42627c8610802b 0xf41f5833301b5 0x10bc14381670eee)) (q (w 0x44405b873d024e 0x44609380a90d12 0x1bc417821f01d9 0x1e1414380c307d6) (w 0x19142eb85a50a56 0x49c05483090e52 0xacc2178777000a 0x44405480610222))))) (q (q (q (q (w 0x10bc3bb8005024e 0x1e0c04580d880c3 0x10bc3bb800500c2 0x1cf2030c1270222) (w 0x1a241438005019e 0x18436e8127002a 0x86c165816c8117 0x111443e803d043e)) (q (w 0x1e4403a85cf0296 0xc2439e899f0ba6 0x49c00a8689050e 0x1e0c1fe80610dba) (w 0x1dda00ac0050116 0x563358015085e 0x54385807d0cd5 0xb3c16380aa802b))) (q (q (w 0x8041414061903e 0x10e021820a8117 0x30e00289830e15 0x3da06cc9d70e79) (w 0x3643bb80350766 0x15c14682cb007a 0x8dc17b83571222 0x14061813b079a)) (q (w 0x1e12061c7650f06 0x1e0c00280c30a56 0x3b6165803c81b3 0xf2088c21d0079) (w 0x11dc01e413382ee 0x54e238803c829f 0xf20b1c1c905c1 0x79401e416788f6)))) (q (q (q (w 0x5be3d2803c82db 0xf20b8c1c90305 0x72423e417385ba 0x5e6234803c82ef) (w 0xf20bdc8410079 0x72448941838e5a 0x64e2b9803c8317 0xf20cbc9490079)) (q (w 0x243c01e419986b6 0x126024803c833f 0xf20d0c1c90ae9 0x250c01e41a58f9a) (w 0x6ae0df803c8353 0xf2064c1c90191 0x7240b2405980b2 0x6b60e4879a82cb))) (q (q (w 0xf209ac1350079 0x72407e41af8fd6 0x406080803c81fb 0x3a02dc05b0079) (w 0x152401e400f8392 0x46608c803c8363 0xf2089c1130079 0x724006414d829a)) (q (w 0x4760e4811c801b 0xf2020c0410079 0xefc207403d81c2 0xb3c03280090156) (w 0x2ae073851b0242 0xbb439e825b02dd 0x1b4c0fe80850336 0x66413482670632)))))) (q (q (q (w 0x230407e8091012a 0x241c0a5809b012e 0x1ddc03d82370f7e 0x5407383cf0156) (w 0x1ee28d8121059e 0x135c043850b0039 0x9a409683b1063a 0x4fc19a82f305ea)) (q (w 0x1efc48f808d0272 0x1cbc06b8237128a 0x48403d8689059e 0x1ee3c1801d8a36) (w 0xf0401a805f0a3d 0x144c1ed811d077a 0x52202fc93313ce 0x19ac00c870b059e))) (w 0x1ee3c1807b0f0a 0x2cc0b3817912d1 0x3b40c1817b103e 0x12b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,99517144940646),(1,1143983582973763637),(2,96),(4,16980599013),(5,279805582444859064885677801517),(6,9334759612622918123565),(7,9408924951217490534445),(8,5679550087317140705676040662753309),(9,783718705347731559),(10,16107511920),(11,12885819456),(12,5704785945),(13,76775239023612805891989630),(14,76473413343002034944352341),(15,137454121558163),(16,1482836),(18,3763342978062366261264),(21,139650124816510),(22,1474612),(23,59485346390745627402251673486162542596),(25,12885942336),(26,1876070),(27,11678179472),(28,1040449),(29,2072600),(30,139103590424620),(31,140204712665190),(32,76473450475223849004122156),(33,89462576889503340034203665),(34,137454121795765),(36,761199606222594092),(37,810733699196231725),(38,13208629956930205237349),(39,742796666782169733297973993489),(41,742798178566701107933872422941),(43,869299194304979095),(44,71333117376881922187239468),(45,596745436543163229775366029356),(46,17114234932),(47,77078356178965767776337965),(48,631425893818087572374218309735),(49,139100905971756),(50,139103590645948),(51,7084364962158684577836),(52,16174817364),(53,1148557006153777255),(54,77076142299424659761971303),(55,93091014604860054992822292),(56,34155954888288459867660308),(57,12953296940),(58,13134545706773861965860),(59,974901),(60,11678236816),(61,8855252375090376745045),(62,11341930521),(63,11274821672),(64,1556627),(65,68915892922440421361541148),(68,925761),(69,1080995317913477223),(70,12752036003),(71,124824616366432827151122451),(73,76473782309431246514880540),(74,76472675527311971857899564),(76,106115020071059),(78,9335119974268372779052),(80,3394583748519991353363),(83,34154847867463557793947673),(88,279804977834492407915963686920),(90,1144053409747542142),(91,1523770),(92,9372085528807869751422),(93,139104060145790),(94,139103590383660),(97,1148556459552186480),(98,11946737823),(99,12953542695),(100,8412580081103282741285),(101,125351037149249),(102,1144053404110143528),(103,42040750319916897040816655102923481113),(104,688180),(105,2150123604822501335320604474130436),(106,2150123604822501389363800002658310),(107,9335133494962927411312),(108,138554572710000),(109,30528992813385047544799252),(110,4624805370130578227598673561690162),(111,1040497),(113,139100771754132),(114,89464680070537568997154854),(118,106115557138476),(119,477901681356156723823178424423),(120,93089354384378223936118804),(121,596745436543140713976453947495),(122,1974374),(123,1148549861274558567),(125,8855468541273608462365),(126,76472970675217152016089133),(127,1139548150315712540),(128,71333670860272776332451884),(129,139103590424757),(132,139102919295133),(133,132504103845940),(134,17047224446),(136,97318121644076),(137,1139536611953852460),(138,9334921799390551064679),(139,14899789971),(140,106115020070956),(142,1080994217999425581),(143,139101174472748),(145,1144052852273848417),(147,12952928340),(151,1139543211641315372),(152,139102986403966),(153,99516876365868),(154,1139548160450371628),(155,15237474508084322050083),(157,1148524019999285371),(158,107598567364772951415431209),(160,58337718299418261751865447),(161,77078356178966317532160024),(162,139648446636060),(163,139101174456489),(164,140204712665276),(166,106115020169260),(167,139104127590444),(168,1040509),(169,139104396091436),(171,132504104698016),(173,2080833),(175,3164263894161370585991104493256729),(177,9298010295745849294893),(178,6004068645810827948521499654430745),(179,139104127393836),(180,1024113),(181,125906229436460),(182,8707655929794820931628),(184,8412471993069535789101),(185,139100905775148),(186,8449473576404305895488),(187,8855504637150434525229),(188,139104127639596),(191,132504104607788),(192,51180409762775086089909533531787526169),(194,125351036887061),(195,1126006022332702874),(196,1076452681126789223),(197,864753254150807593),(198,2555838656235978549494469877899289),(199,1324114368627269666),(200,881503981134250965965486792740),(201,1031430429688086572),(203,1085473625216385068),(204,106115489857580),(205,783718705347706983),(207,106115020128300),(208,1135012663307706413),(209,1139541012483276900),(210,1139548160852983852),(211,139104060186811),(212,1139548160852926508),(213,1139548160853024812),(214,1026913085091373101),(215,103366241050668),(216,139104395681836),(217,14499438098204019703812),(218,140203706269889),(230,11363649245406799765549),(233,84628386370166254490329113),(234,10957636226550998532116),(246,309521885859327508242703425577),(247,180757381578499278764184412185),(250,1130535463905878190),(251,94019519832167),(253,131957435752551),(257,122608030015634),(258,240178503574932039596926771208),(264,1053967672365301863),(272,139101174407332),(274,132504104689821),(277,139102986444987),(281,126033911278571412229750804),(290,93091568020694714965852189),(294,1724185573691970525853274863861785),(298,693322893679162034484863508488),(312,267425577441638605167442239513),(316,1071980969417031782),(317,122607426191521),(318,132504104607902),(319,131403519107230),(321,1080995317913337959),(323,1384550),(329,89464679867869538182963205),(337,15235047526),(340,140203772993638),(352,1148557009375182950),(370,6845693992),(371,1148555356886335591),(383,9224227824150619947111),(390,815243901531218023),(392,1080995318114664551),(405,116009349562500),(406,84628386293605060019691542),(427,140200686035110),(428,128657491853384),(430,106114550341789),(433,140203907358897),(441,106114751733918),(447,9224439519172032430267),(467,1531274456545656852),(469,102762974766778877578125332),(480,140202565394622),(505,1139539913710534820),(511,17114341564),(515,1603340847750348836),(517,9297974253752610160668),(538,1135012666797727808),(543,1134975281522778137),(545,1135039060378394688),(547,76473450412166856345714728),(550,13134604256868626178089),(561,267426182052009765736313929769),(604,3416373),(609,37178453904766319857147940),(678,3481897),(680,3547417),(682,1211524377943007266),(688,3514697),(690,140200685994144),(702,3514653),(704,3547433),(709,138554639351848),(710,2531625),(722,3547445),(743,13134568225872584286281),(751,279804977834523939713377796104),(753,1053967671761666148),(754,131956697530471),(757,3449189),(761,3383655),(770,864780198695960640),(772,89070240825368),(773,1134996176338190460),(780,9335043398780787884076),(788,855776848537370768),(798,13134604257418381959203),(846,1139548160047677605),(882,139101174407316),(965,3449141),(967,3416405),(968,3481957),(980,3514709),(987,12752167062),(991,12617949348),(996,1139516820744978580),(999,125906699329699),(1001,103366241099939),(1004,89765878323125514370580505),(1007,106114617516182),(1009,1630377),(1012,11342733462),(1014,15302295669),(1022,12752167078),(1026,126033911278573611454472212),(1038,138544975192088),(1039,1139548159443738805),(1044,106115422920868),(1048,16980598910),(1049,1053962173263904832),(1050,93091568020694714965925929),(1053,16911966232),(1061,12544240884268099248148),(1063,139653345689640),(1064,102762421346442267177754644),(1066,1139543209426526292),(1078,7084364968756828586048),(1084,139100771754148),(1092,1026913077574344741),(1106,8744815141316982169778),(1109,7221300425027028185615278119755812),(1114,89463204128345290686365721),(1124,90720179495058),(1128,107598678076771388835078185),(1129,815249400096120988),(1142,16173563928),(1149,1053962173263708200),(1150,35061247084264401714487304),(1151,15237560108917600051250),(1155,12617949332),(1156,1139514621720789020),(1157,815240603533221912),(1160,140200686010518),(1165,1139541013222342768),(1178,8412530538214551486492),(1179,12148048020),(1180,6678451024144154902600),(1182,12544200348022960726041),(1186,106115020071060),(1193,51180409762775086090076171115845353492),(1194,32644723786275776908001300),(1195,1148555356685066407),(1196,703179261901438377002587602964),(1197,1134992876326527001),(1200,9335183030162460082276),(1205,140200686092464),(1206,777463219196379063835288641562),(1209,3726625146244608368665),(1210,3726625148993387438105),(1214,732894658104826097096957657113),(1221,105564391022645),(1224,138546786836505),(1231,102762421346442267177754649),(1238,13134590743870720876589),(1245,1139540461855711389),(1250,139103993372860),(1251,12953542822),(1259,309521885785499995703800725549),(1261,12544348973407935168532),(1266,139104999809212),(1272,9371513498528542793769),(1274,1080989262411112489),(1275,58032165966646245971009561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x102a04bc4f70269 0x1c1a055c66d087e 0x113c06c40cb8196 0x486076825681c3) (w 0x241c09ac0630869 0x207209fc005002e 0x640b7c0050076 0x1d8209fc021027e)) (q (w 0x3b448340cb8196 0x64326413f827e 0x60e01d866c82f7 0x6f601080191075) (w 0x6f403188310349 0xe400c80890cd6 0x11c05840398042 0xa0c14386950dfa))) (q (q (w 0x1c3c1e0851f0402 0x2f438384a10cf2 0xf6c1de851302f2 0x186409f806713ca) (w 0x5c32b8021026a 0x5c2978039000a 0x20c2031c039000a 0xe400b80630a5e)) (q (w 0xe400b8435000a 0x50418a4039800a 0x18e0ab80f502fe 0xe2033c0991271) (w 0x20c40304089829a 0xf3409880aa80c3 0x3b41ff4099878e 0x11c2ef40b18072)))) (q (q (q (w 0x1ec05886ab0e82 0x26c05588310352 0x3b40d780990112 0xe4002813f0042) (w 0x14d403180d88133 0x3b404480990a0e 0x2aa044c0050072 0x10b408987850a6a)) (q (w 0x1404480b10ef6 0x3b40d78021027e 0x5ac0cf40898072 0x14bc04440998072) (w 0x26604c80050eee 0x264031c43100c5 0x2aa04cc03901da 0x212c4ed83c7025e))) (q (q (w 0x3d403a85ef0f52 0x3b40d7813f0136 0x841998039000a 0x46404a40b18132) (w 0x4fc1e383cd0156 0xe407681af0042 0x14bc00e4095800a 0x7407080aa803b)) (q (w 0x212c2e98791080e 0x140a580b1012a 0x3b40d7813f0136 0x8419980390112) (w 0x14a406c40958132 0x4fc00e80ab0163 0x1401080ed035e 0x2aa00ec0390112))))) (q (q (q (q (w 0x2ae1e383cd0a2a 0x173c18a84450201 0x3d40bf81970f22 0x2ac425801d0ba6) (w 0x1404a812109aa 0x6bc010813f0136 0x7601c809901da 0x18e01c80ed00c5)) (q (w 0x74031852f0e79 0x199a00ec089000a 0x8dc00e80390326 0x22629a866c80c7) (w 0x16c04ac66b0076 0x1409980231052 0xe407681af003a 0x3d404a4023827e))) (q (q (w 0x21442e9879100ea 0x8f4090814b0cba 0x1432680230c12 0x7448580210136) (w 0x4fc01c80ed035e 0x54353401d80c6 0x1b7401cc9f50047 0x244202dc5070186)) (q (w 0x3dc1d982e709aa 0x543c2805b006a 0x14ac29c8535002e 0x1bdc117846280b7) (w 0x1a34039822508ba 0xc1398047040a 0x3d43a0866f02ba 0x1b2001c6ab0ef6)))) (q (q (q (w 0x4c0b6406385ee 0x1404132816303ee 0x1b617b82e709aa 0x1b204ac3b30369) (w 0x12a401b835d010a 0x15944b58095091e 0x255a01bc0c104fa 0x2444135806309aa)) (q (w 0xde07a82f7006e 0x141c21684310006 0x12840028249002e 0xb02001c3090a36) (w 0xbdc001877900d6 0x4c46940038862 0x3d404a848f0336 0xb343db8357046e))) (q (q (w 0x10c4001805d062a 0x275c34c400385ee 0x4ec1e6829f03da 0x10c41734013803a) (w 0x13d401b406381ea 0xde218824900c6 0x1a44ad82cd07fd 0x1ae336803700ba)) (q (w 0x1a400983630005 0x3d4216843100d6 0x17400e800f016e 0x1403184f5006e) (w 0x3e21886a28007 0x4e32e80190e69 0xde33680190ecd 0x5740c688fd01fd)))))) (q (q (q (q (q (w 0x34401080cb0fda 0x1a7c023842d0032 0xec00c801301ea 0xc00b851b0862) (w 0x57a031c4f50942 0x1ae01d81290032 0x21e407181ad1191 0x584035807e80db)) (q (w 0x10c4036805d0096 0x18c05b81b1000a 0x32c25080170026 0x50a009c003085a) (w 0x13d416488550032 0x5c03180b70026 0xda009c4a10006 0xc00b80130a72))) (q (q (w 0x56c001c0050942 0x20c407e81aa8027 0x812025c003016a 0x12c0168273055e) (w 0x1a343a0804702b2 0x2d43bd86ab0356 0x1e1c21684311062 0x4c00b80030cde)) (q (w 0xabc0f7404b8942 0x25d4034405d824a 0x18e2508013002e 0x39c08580cf12b5) (w 0x5c03180f5005a 0x1eda035c4a10026 0x46c0a0825500ae 0x5c07a82cf02ae)))) (q (q (q (w 0x1efa036c4a10026 0x2514166840b01e6 0x17c42a8806d0d16 0x11c0ce810b00ea) (w 0x1284009801701ea 0x1ac016801d02b2 0x3f421f406380c6 0xd62035c0e7003a)) (q (w 0x6ac04b84f90082 0x4144ac406d8362 0x284196857d005e 0xce42fa856b0b46) (w 0x25cc119806f055e 0x1c440ae827300da 0xbe05283cf024a 0xbc01680fd0039))) (q (q (w 0x49c0ce83fd01ce 0x13942508013002e 0x3bc033402f81ea 0xb411086e502ae) (w 0x19f416a80f5033a 0x19e2508013002e 0x26ec28984f706b1 0x8bc14b80dd088a)) (q (w 0x2dc033827300da 0x19f411282d50212 0x18c39f80f5005e 0x12c2508013002e) (w 0xbe0c1819d07fa 0x267c338404b91da 0x17bc05b87a9044a 0x1a64199807501b6))))) (q (q (q (q (w 0x4c00b81610862 0x2a407a83eb0942 0x13e402088fa80c7 0x6c40d580970862) (w 0x1284009801700c6 0x9c4dd80b280c7 0x1f2412b88fb035a 0x135427b84f90a16)) (q (w 0x24a033c2cf003a 0xff4223806700d6 0x12c031802d059e 0x12840098017005e) (w 0x1a4017858b0862 0xbe2508013002e 0xb4025c15500b9 0x1760d58513059e))) (q (q (w 0x18e017842d0ef1 0x68c28989bb12c1 0x812033c2d50212 0x1ac016815504e6) (w 0x13e42f18041053a 0x69c02e80b709ee 0x67425080670d0a 0xb2020c667008e)) (q (w 0x1040a9804b00d6 0x199c093819d0e72 0x4c00b80670d0a 0xbc031842d0942) (w 0x14017842d001e 0xc3a08151001f 0x2944a2868c805f 0x11740ac89550136)))) (q (q (q (w 0x1aac4ba802d003a 0x1dec337802f0862 0x49c1e68003085a 0x3c2508013002e) (w 0x14007852b000a 0x19e403e864c8007 0xc29a8688801f 0x4c0a3868a8027)) (q (w 0xc34480830cee 0x3e0078005085e 0x4e001805b0009 0xbe00181690d11) (w 0x10600180df0d11 0x193400c803f0cf1 0xbc34580410d1a 0x934326403f8d02))) (q (q (w 0xa3415e80b7045e 0xb4106815500be 0x5ec33c8061007a 0x13d428d86890ce2) (w 0x1a2c007803f0bca 0x19f43408003005e 0x3e0018689028a 0xbe05b815d0489)) (q (w 0x1d0201fc945001d 0x26c09883c712aa 0xc3c281230083 0x564229803f0ed2) (w 0x3c166801b0ef6 0xac35580030f0a 0x14d43c2401b803a 0x104010403f8006))))))) (q (q (q (q (q (q (w 0x114c01f8787059e 0x7401586ab02b2 0x48a020c0030f0a 0x1dec00187850206) (w 0x1a7412f40418082 0xfc3c382cf1062 0xfc07e878680bb 0x6c073804100ba)) (q (w 0x14086801d0056 0x8340aa80528037 0x6c4f886e08057 0x29c3a0403f8ed2) (w 0xc3c2801b0dc2 0x14e01f877a8083 0x1dea020c0410cdd 0x145401f80b908ca))) (q (q (w 0x1e1c16a88310a26 0x1c3c00187850a6a 0x14020800f02b6 0x1c3c01e8052807f) (w 0x16c3c287870a76 0xf6002803f0006 0xfe38781470ded 0x332020c03d109d)) (q (w 0x1c401f4053807a 0x8c00286e10a76 0x6c35582870006 0xfe020877b007a) (w 0x56c387811f0229 0x14c00780a3007e 0x6c35582870dc2 0x8c091866f007a)))) (q (q (q (w 0x6e002803d0006 0x35c16a81090345 0x1cc007403d8006 0x1a5400c864e807f) (w 0x1aa2029c2cf0083 0xc029805d80b6 0x8a029c69f000a 0x8a02fc00301be)) (q (w 0x1aa2030c00302d2 0x17c00d80610292 0x10634f804100a6 0x1c2a029c0030045) (w 0x19aa02fc2090316 0x6dc06a40618006 0x1c32031c27712da 0xf5c0074037806e))) (q (q (w 0x1a615b88a480cf 0xff401e80fb001d 0x28c078403d8006 0x2a4006800e80d7) (w 0x14ec3b2400d8146 0x99a036c75f0006 0x15e11b87fd00ae 0x3a4075805101a5)) (q (w 0x1ce001872880df 0x191203ac1d30e71 0xc39e407d8006 0x20e00c806c80ff) (w 0x1b4381408582de 0x56001801480db 0x16a049c12700d9 0x44402c405b8006))))) (q (q (q (q (w 0x1ae139806a80b3 0xba04ac4df0755 0xabc015402f89c2 0x2e117800a8057) (w 0x60204cc08302c9 0x138445540838106 0x18e14e80628143 0x6a053c5010035)) (q (w 0x147400d40ab8602 0x2e617b801a816b 0x6a060c2f10035 0xf8c00d40c38552) (w 0x33e1f0801a819b 0x6a068c3050035 0xbe400d40d58606 0x36e17d801a81af))) (q (q (w 0x6a06ec5210035 0x147c00d40df8a46 0x38628d83068037 0x3a071c3d9001d) (w 0xb3400740af815e 0x3ae16a800e81d3 0x3a076c2bb001d 0x4ac00740ef825a)) (q (w 0x3ce0b9800e81e3 0x2ca007c0f9001d 0x39c1ed40b381ce 0x6840aa87d881cf) (w 0x21b207ac0991316 0x242412f8259047a 0x1a5400285350e1a 0x195c052809b002e)))) (q (q (q (w 0x3de0ce85e4814b 0x254c09840f98006 0x14d426683c70e1a 0x1404a83a710a2) (w 0x16943d480f9014a 0xccc2e785f10bde 0x5c383845309be 0x29601986fd003a)) (q (w 0x3e6052842f0d29 0x20ca07dc05b0e19 0x1944f289c500ce 0x1207ec0091212) (w 0x22c06f40fb81f6 0x3540cd408b8036 0x22c1d987b704d2 0x2cc003802907e6))) (q (q (w 0x8dc001800901fa 0x110c0ba8937061a 0xcc00180f9033a 0xd4003c005014a) (w 0x181404880008053 0x382000c02702e2 0x11410080b503ea 0x2541a0839704f2)) (q (w 0x17bc2b087a90696 0x1bf4023813d0666 0x23409c8695018a 0x1c1c00087d30546) (w 0x26c11b87bf0052 0x7400b8003120e 0x1c32000c0070cae 0x5c000890902d2)))))) (q (q (q (q (q (w 0x1bf413880048003 0x114c14380c90002 0x195c00e80170e0e 0x37a000c029000e) (w 0x1812003c2670766 0x12426b808b07f2 0x2fc13183b10766 0x1c06880d500f2)) (q (w 0xc4402c832a804f 0x6c1db811703f6 0x1161af80e68053 0x1444289821101e6) (w 0x33c1d7809d09ae 0x1e401387e90052 0x1c400380d101aa 0xc41882870fc6))) (q (q (w 0x1c1c00086cb002e 0x1c40794027885e 0x1b8c288851301ce 0x354188835f06ce) (w 0x37c00d808b0156 0x1b2c41880170006 0x12430240298002 0x9c03882610486)) (q (w 0x2ac06a86e300f2 0xa41d987e9019a 0x1429a870d050e 0x1b2c2178707002e) (w 0x1c402c40278002 0x18140fd83110dc6 0x374314823f032a 0x9c133826b0102)))) (q (q (q (w 0xa406683b30fd2 0x14d43868831050e 0x1b2c00b8003000a 0xcc21787070002) (w 0x195c00086cb0152 0x44fb86ca804f 0xa632b80270d2a 0x46402856b0021)) (q (w 0xa3407980ad079e 0x1c1c0138695017a 0x436580fb0052 0xf1c03240338dfa) (w 0x195c271893d0106 0x1b8c11f84d7072e 0x162425c878f106a 0xa4383800909c6))) (q (q (w 0x1b2c019815501f6 0x11e01386950002 0x55402388b50cad 0x1b2c001803300be) (w 0x1bf400080270d2a 0x436580271316 0x2642c680828067 0xcc002404782aa)) (q (w 0xf1c00880048067 0xa340798511015a 0x436580bd029e 0xcc26880270d2a) (w 0x4607d80290e0e 0x3d4023840d0a25 0x138c00b80110cae 0x9c34a80010d96))))) (q (q (q (q (w 0xcc26880290e0e 0x9c00086cb1316 0x372000c06d0dfa 0x120424280a70156) (w 0x5e11580008023 0x9e07580e30a31 0xa605b82970059 0x37a019c0b901b9)) (q (w 0x35c03c40478172 0x304034404981b6 0x17ac05040598472 0x19c2f1405f8f16) (w 0x144c28a89e502f2 0x1a618480ca80cb 0x135c007823b1269 0x7c1d780870406))) (q (q (w 0x37402480ef063a 0x16421c84370036 0x279408e85e301ce 0x14bc418881f0a26) (w 0xb3c0018777003a 0x3e00280690e0e 0x1dda00dc11d01cd 0x1400ec0030a6a)) (q (w 0x1de2007c00f0ef2 0x2e402b401d803a 0xc2978776803f 0x11a02cc00500af) (w 0x1a627c8059019e 0xa0c03cc3b30fbd 0x199a040c003050e 0x1b6404086a304e6)))) (q (q (q (w 0xe4c1f44081801e 0x17743338739024a 0xc3bb8081100a 0x14441ee83c7000a) (w 0x2b44188033008e 0x9c0d386ef0532 0x3c36c80690bc6 0x112013c76100b2)) (q (w 0x144428980eb06ce 0x2da013c02709ee 0x1941e18299030e 0x59c2f184f90a2a) (w 0x9c00786d9012e 0xdfc2f14045851a 0xabc00b84fb01c6 0x1b640228029023a))) (q (q (w 0xa340138309001e 0x15ac03a40178006 0x1403283c7100a 0x1d8427c80170a2a) (w 0x5e40b385e3030a 0x199c139811f004e 0x116351800f0db2 0x22d4006c00d03a9)) (q (w 0xc3bb820d0e72 0x11444480170612 0x3c36c866704e6 0x30406e400f8d46) (w 0x542978114802f 0x56002800f050e 0x11c01980790621 0x9c00a850d00ae)))))))) (q (q (q (q (q (q (w 0x1400782870006 0x5613d8314801f 0x1400e800f0195 0x7604f808e801f) (w 0x18a013c0e9003d 0x165413b802b0376 0x56402f84c30b52 0x10dc0bb404588a6)) (q (w 0x37202bc51313ca 0x14e401b40598186 0x36201bc001000a 0xc02e40638006) (w 0x196001878280bb 0x2794289801b0a29 0xde01d80368037 0xdc000801900d9))) (q (q (w 0xde167801e8033 0x1a600c80eb0229 0x1b60518071016d 0xc011803b028e) (w 0xb400c800f00d2 0xc54087827e80d3 0x3b400b80df062e 0x1d9a03ac0a70182)) (q (w 0x16c038866d0152 0xb40298075016e 0x271c008804c80f3 0x19b40518071016e) (w 0x26b42f385f30a6a 0x14034807900a6 0x3c01680770032 0x3ac15e806c8023)))) (q (q (q (w 0x193c418803300ae 0x4402980190006 0xbfa026c02d001e 0x13402e405381da) (w 0xca008c0050022 0x64075800300ae 0x4dc037404d9062 0x69c28880b7078e)) (q (w 0x1134468844508be 0x168c2d0857d0f22 0x1ac09280a30b36 0xfac335807300fa) (w 0xc01682af09c2 0x1694035803a80d3 0x13403489ad0be2 0x64002800f1062))) (q (q (w 0x1e0a034c011005a 0x2da035c00300b6 0x16c336406d80ea 0x39406380b680df) (w 0x160403782730016 0x1a403589ad0be2 0x14007802d0022 0x3bc024400b8032)) (q (w 0x2c01b80188023 0xc54008831c806f 0x3c418b401181d2 0x4411383730092) (w 0x2642008c04101d2 0x8c008808900b6 0x2c01b800301ee 0x1a7a005c0050032))))) (q (q (q (q (w 0xa1c32782e504e2 0xc0118453009a 0xb40b0800b000a 0x2c1434011801e) (w 0x46008800500ba 0x10c0db855500a9 0x73c0c880e50526 0x15343c8863d03a2)) (q (w 0x73402f85a10b2a 0x584270866d04e6 0x16c1068453052e 0xb4008804d00d6) (w 0x1b400780050016 0x15c00b40238032 0x640018831057a 0x184025807e802f))) (q (q (w 0x160c00e81b2806f 0x34c012818f020e 0x101401884c9008a 0x23fc2a6879101ca) (w 0x6ec0db859b0b42 0x2dc017822f0372 0x7440e78051002e 0x130c2ca802b009e)) (q (w 0xdc229820d00be 0x138403b800b000a 0xabc008800f02c2 0xea005c02d0046) (w 0x44016800b04e6 0x19b4025873e8017 0x8c005806b0a6a 0x2e002802d0022)))) (q (q (q (w 0xc007c07b0125 0x18a008c00b000a 0x4600580110a0e 0x5e00c80270015) (w 0x6441882cf0035 0x6e00884a10016 0x6c00ec43f0cd9 0x14d400b800b0042)) (q (w 0x62005c011000a 0x22a008c00b007e 0x5200bc0e7077a 0x2e40cc804700b2) (w 0x5e400b8514802b 0x20c400180bb02ce 0x540058019023e 0x2c00c811f1062))) (q (q (w 0x743b3400b8022 0x4c008800b002b 0xb400180388017 0x3c28380d88023) (w 0x3e00280110006 0x14007852f0015 0x2a007c17d0017 0x10bc00540119236)) (q (w 0x5e3e7800a8027 0x2a00cc0350015 0x271400540098012 0x76081800a8037) (w 0x25f2005c03d0015 0x14bc032402382aa 0x3c12f402580b6 0x8f40578258801f)))))) (q (q (q (q (w 0x144c0338010804f 0x4600480eb0a2a 0x6405c80a700a5 0x9ac12081888057) (w 0x24c0058024805f 0x19c1ac400b805a 0x3ac28a801b13ca 0x14bc00540258012)) (q (w 0x44032400b800a 0x23ea008c00500b6 0x145400d89e500ce 0x4c354800901d6) (w 0x96012873e8037 0x934011800d0ecd 0x60c0aa820d04e6 0xac05b8029045e))) (q (q (w 0x2c009802d0612 0x9400d803f0022 0xba006c00500b6 0x11c01980070766) (w 0x6400580b90026 0x1c0048014800f 0x1e002805b001a 0x9c305840b001d)) (q (w 0x2c40034009802e 0x22001c0030a0e 0x82004c00701d2 0x19b4004800b887e) (w 0xe0038003003a 0x3a402d800b0cd9 0xc003801f003a 0x428001000a)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h64 h91 h92 h100 h107 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2455598 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1175 71),Z2560,Z3833⟩,⟨(R u7 Z340 7),Z1494,Z2806,(R Z3971 u106 106)⟩,⟨(R u7 Z710 7),(R u91 Z1592 91),(R u121 Z3144 121),Z4069⟩,⟨Z912,(R u37 (R u7 Z1962 7) 37),Z3477,Z4161⟩⟩,⟨⟨(R u65 Z64 65),Z1222,(R u116 Z2624 116),Z3903⟩,⟨Z450,Z1510,Z2859,(R Z3992 u112 112)⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),(R (R Z3259 u123 123) u128 128),Z4091⟩,⟨Z982,Z2126,Z3568,Z982⟩⟩,⟨⟨Z157,(R u121 (R u91 Z1276 91) 121),(R u101 Z2742 101),Z3929⟩,⟨(R u107 (R u91 Z538 91) 107),Z1532,(R u57 Z2922 57),Z4012⟩,⟨(R u65 Z849 65),Z1765,Z3322,(R Z4113 u100 100)⟩,⟨Z1058,(R u101 Z2310 101),Z3658,Z1058⟩⟩,⟨⟨Z293,(R u91 Z1378 91),Z2781,(R Z3950 u76 76)⟩,⟨Z644,Z1551,(R u57 Z2955 57),Z4033⟩,⟨Z882,(R u101 Z1895 101),Z3401,(R Z4134 u106 106)⟩,⟨Z1123,(R u107 Z2420 107),Z3762,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1193,(R Z2565 u52 52),Z3866⟩,⟨(R u71 Z368 71),Z1498,Z2834,Z3976⟩,⟨(R u71 Z733 71),Z1606,Z3183,Z4074⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z3509,Z917⟩⟩,⟨⟨(R u65 Z70 65),Z1226,(R u124 (R u116 Z2678 116) 124),Z3910⟩,⟨Z456,Z1514,(R u116 Z2886 116),Z3997⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u64 Z3266 64),Z4095⟩,⟨(R Z994 u52 52),(R Z2140 u44 44),Z3593,(R Z994 u52 52)⟩⟩,⟨⟨Z179,Z1288,Z2755,Z3936⟩,⟨(R Z569 u44 44),Z1536,(R u57 Z2926 57),Z4018⟩,⟨Z859,(R (R Z1839 u44 44) u52 52),Z3331,(R Z4119 u112 112)⟩,⟨Z1076,Z2330,Z3666,Z1076⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2788,(R Z3955 u76 76)⟩,⟨Z675,Z1557,Z3105,Z4055⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z3427,(R Z4139 u106 106)⟩,⟨Z1127,(R Z2457 u44 44),Z3776,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,(R u116 Z2580 116),Z3877⟩,⟨(R u65 Z415 65),Z1502,Z2843,Z3981⟩,⟨(R u71 Z742 71),Z1627,(R (R Z3205 u122 122) u128 128),(R Z4079 u100 100)⟩,⟨(R u91 Z945 91),Z2011,Z3515,(R u91 Z945 91)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1244 57),(R u124 (R u116 Z2691 116) 124),Z3919⟩,⟨Z483,Z1518,(R Z2909 u128 128),Z4002⟩,⟨(R (R Z807 u76 76) u112 112),Z1723,(R u64 Z3273 64),(R Z4103 u100 100)⟩,⟨(R u116 Z1003 116),(R u108 (R u107 Z2200 107) 108),Z3620,(R u116 Z1003 116)⟩⟩,⟨⟨Z264,Z1312,Z2765,(R Z3941 u76 76)⟩,⟨Z602,Z1540,(R u121 Z2939 121),Z4023⟩,⟨Z868,(R u37 Z1873 37),Z3339,Z4123⟩,⟨Z1102,Z2345,Z3710,Z1102⟩⟩,⟨⟨(R u71 Z328 71),Z1406,Z2794,Z3960⟩,⟨Z682,Z1583,(R u57 Z3123 57),Z4060⟩,⟨Z902,(R u37 Z1912 37),Z3437,(R Z4151 u112 112)⟩,⟨(R u71 Z1161 71),(R u57 Z2503 57),Z3783,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1217,(R Z2616 u52 52),Z3898⟩,⟨Z436,Z1506,Z2855,(R Z3987 u100 100)⟩,⟨(R u71 Z751 71),(R Z1656 u128 128),(R (R Z3210 u122 122) u128 128),(R Z4085 u106 106)⟩,⟨(R u91 Z958 91),(R u57 Z2070 57),Z3534,(R u91 Z958 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1268 121),(R u101 Z2732 101),(R Z3925 u112 112)⟩,⟨Z493,Z1528,(R u57 Z2917 57),Z4007⟩,⟨(R u65 Z840 65),Z1732,(R u64 Z3280 64),(R Z4108 u100 100)⟩,⟨Z1028,Z2276,Z3647,Z1028⟩⟩,⟨⟨Z285,(R (R Z1337 u92 92) u122 122),Z2769,(R Z3946 u76 76)⟩,⟨Z628,Z1544,(R u57 Z2951 57),Z4028⟩,⟨Z877,(R u101 Z1889 101),Z3384,Z4129⟩,⟨Z1107,Z2375,Z3746,Z1107⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1470,Z2798,Z3965⟩,⟨Z699,Z1588,(R u121 Z3137 121),Z4065⟩,⟨Z908,(R u101 Z1939 101),Z3452,Z4156⟩,⟨(R u71 Z1169 71),(R u121 Z2532 121),Z3818,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1177,(R Z2562 u52 52),Z3854⟩,⟨(R u7 Z341 7),Z1495,Z2808,(R Z3973 u112 112)⟩,⟨(R u7 Z713 7),(R u91 Z1597 91),(R u121 Z3149 121),(R Z4070 u106 106)⟩,⟨Z913,(R u37 (R u7 Z1971 7) 37),Z3500,Z4163⟩⟩,⟨⟨(R u65 Z66 65),Z1223,(R u116 Z2627 116),Z3904⟩,⟨Z452,Z1511,(R u64 Z2873 64),Z3993⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R (R Z3260 u123 123) u128 128),Z4092⟩,⟨Z991,Z2135,Z3569,Z991⟩⟩,⟨⟨Z158,(R u121 (R u91 Z1277 91) 121),Z2748,Z3930⟩,⟨Z560,Z1533,(R u57 Z2923 57),Z4013⟩,⟨(R u65 Z853 65),(R Z1787 u43 43),Z3324,(R Z4114 u106 106)⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3660,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z306 7),(R u91 Z1384 91),Z2783,(R (R Z3951 u76 76) u106 106)⟩,⟨(R Z647 u69 69),Z1553,(R u57 Z2956 57),Z4050⟩,⟨Z884,(R u101 Z1896 101),Z3408,(R Z4135 u106 106)⟩,⟨Z1124,(R u107 Z2427 107),Z3763,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R Z2567 u52 52),Z3868⟩,⟨Z386,Z1499,Z2837,Z3978⟩,⟨(R u71 Z736 71),(R u64 Z1613 64),Z3192,Z4075⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),Z3510,Z921⟩⟩,⟨⟨(R u65 Z71 65),Z1228,(R u124 (R u116 Z2682 116) 124),Z3914⟩,⟨Z458,Z1515,(R u116 Z2891 116),Z3998⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u64 Z3267 64),Z4096⟩,⟨(R Z995 u52 52),(R Z2141 u44 44),Z3613,(R Z995 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1309,Z2758,Z3938⟩,⟨(R Z570 u44 44),Z1537,(R u57 Z2927 57),Z4019⟩,⟨Z864,(R (R Z1842 u44 44) u52 52),Z3333,Z4120⟩,⟨Z1080,Z2340,Z3670,Z1080⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2790,(R Z3956 u76 76)⟩,⟨Z678,(R u91 Z1580 91),(R u57 Z3106 57),(R Z4056 u106 106)⟩,⟨Z897,Z1905,Z3433,(R Z4147 u112 112)⟩,⟨Z1128,(R u57 Z2490 57),Z3778,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1210,(R Z2592 u122 122),Z3881⟩,⟨(R u65 Z418 65),Z1503,Z2847,Z3983⟩,⟨(R u71 Z746 71),(R Z1653 u92 92),(R (R Z3206 u122 122) u128 128),(R Z4080 u100 100)⟩,⟨Z947,Z2028,Z3528,Z947⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1245 57),(R u116 (R Z2696 u100 100) 116),Z3920⟩,⟨(R (R Z488 u76 76) u106 106),Z1519,(R u57 Z2914 57),Z4004⟩,⟨(R (R Z810 u76 76) u112 112),Z1726,(R u64 Z3274 64),(R Z4104 u100 100)⟩,⟨(R Z1017 u92 92),(R u108 (R u107 Z2203 107) 108),Z3632,(R Z1017 u92 92)⟩⟩,⟨⟨Z267,Z1313,Z2766,(R Z3942 u76 76)⟩,⟨Z605,Z1541,(R u121 Z2940 121),Z4024⟩,⟨Z873,(R u37 Z1879 37),Z3372,Z4124⟩,⟨Z1103,Z2348,Z3712,Z1103⟩⟩,⟨⟨(R u71 Z330 71),Z1408,Z2795,Z3961⟩,⟨Z685,(R u91 Z1584 91),(R u57 Z3124 57),Z4061⟩,⟨Z904,(R u101 Z1933 101),Z3439,(R Z4152 u112 112)⟩,⟨(R u71 Z1163 71),(R u121 Z2519 121),Z3784,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R Z2618 u52 52),Z3900⟩,⟨Z440,Z1507,Z2856,Z3988⟩,⟨Z758,(R (R Z1657 u92 92) u128 128),Z3211,(R Z4086 u106 106)⟩,⟨Z966,(R u57 Z2074 57),Z3563,Z966⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1270 121),(R u101 Z2736 101),(R Z3926 u112 112)⟩,⟨Z494,Z1529,(R u57 Z2918 57),(R Z4008 u106 106)⟩,⟨(R u65 Z843 65),Z1734,(R u64 Z3284 64),(R Z4109 u100 100)⟩,⟨Z1032,(R u37 Z2285 37),Z3652,Z1032⟩⟩,⟨⟨Z287,(R (R Z1338 u92 92) u122 122),Z2770,(R Z3947 u76 76)⟩,⟨Z631,Z1545,(R u57 Z2952 57),Z4029⟩,⟨Z878,(R u101 Z1890 101),Z3385,Z4130⟩,⟨Z1109,(R (R Z2377 u106 106) u112 112),Z3753,Z1109⟩⟩,⟨⟨Z334,Z1487,Z2799,Z3967⟩,⟨Z701,Z1589,(R u121 Z3138 121),Z4066⟩,⟨Z909,(R u101 Z1940 101),Z3454,Z4157⟩,⟨(R u71 Z1171 71),Z2537,Z3823,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1182,(R Z2563 u52 52),Z3855⟩,⟨(R u71 Z362 71),Z1496,Z2811,Z3974⟩,⟨(R u7 Z716 7),(R u91 Z1598 91),(R u121 Z3150 121),(R Z4072 u112 112)⟩,⟨Z914,(R u37 (R u7 Z1973 7) 37),Z3501,Z4164⟩⟩,⟨⟨(R u65 Z67 65),Z1224,(R Z2646 u123 123),Z3908⟩,⟨Z453,Z1512,(R u64 Z2874 64),Z3994⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),(R (R Z3262 u123 123) u128 128),Z4093⟩,⟨(R Z992 u52 52),(R Z2138 u44 44),Z3570,(R Z992 u52 52)⟩⟩,⟨⟨Z160,(R u121 Z1279 121),Z2753,Z3931⟩,⟨Z563,Z1534,(R u57 Z2924 57),Z4015⟩,⟨(R u65 Z854 65),(R Z1791 u43 43),Z3327,(R Z4115 u106 106)⟩,⟨(R Z1073 u69 69),(R u101 Z2317 101),Z3663,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2784,(R (R Z3953 u76 76) u112 112)⟩,⟨(R Z651 u69 69),Z1555,(R u57 Z3010 57),Z4052⟩,⟨Z891,(R u101 Z1898 101),Z3424,(R Z4136 u106 106)⟩,⟨Z1125,(R Z2432 u112 112),Z3764,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,(R u116 Z2568 116),Z3875⟩,⟨(R u1 Z398 1),Z1500,Z2839,Z3979⟩,⟨(R u71 Z739 71),(R u64 Z1615 64),Z3193,Z4077⟩,⟨Z924,(R u101 (R u71 Z1999 71) 101),Z3512,Z924⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1231,(R u124 (R u116 Z2684 116) 124),(R Z3915 u100 100)⟩,⟨Z459,Z1516,(R u116 Z2892 116),Z3999⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),(R u64 Z3268 64),Z4100⟩,⟨(R Z996 u52 52),(R Z2143 u44 44),Z3615,(R Z996 u52 52)⟩⟩,⟨⟨Z247,Z1310,Z2760,(R Z3939 u76 76)⟩,⟨(R Z571 u44 44),Z1538,(R u57 Z2928 57),Z4021⟩,⟨Z865,(R (R Z1843 u44 44) u52 52),Z3335,Z4121⟩,⟨Z1095,Z2341,Z3707,Z1095⟩⟩,⟨⟨(R u71 Z321 71),(R (R u91 Z1393 91) u123 123),Z2792,(R Z3958 u76 76)⟩,⟨Z679,Z1581,(R u57 Z3112 57),(R Z4058 u112 112)⟩,⟨Z899,(R u37 Z1910 37),Z3434,(R Z4148 u112 112)⟩,⟨(R u7 Z1135 7),(R u57 Z2493 57),Z3780,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1212,Z2594,(R Z3895 u76 76)⟩,⟨(R u65 Z422 65),Z1504,Z2850,Z3984⟩,⟨(R u71 Z748 71),(R (R Z1654 u92 92) u128 128),(R (R Z3207 u122 122) u128 128),Z4083⟩,⟨(R u91 Z948 91),Z2053,Z3530,(R u91 Z948 91)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1253 57),Z2722,(R Z3921 u106 106)⟩,⟨(R (R Z489 u76 76) u106 106),Z1520,(R u57 Z2915 57),(R Z4005 u100 100)⟩,⟨(R u1 Z814 1),Z1727,(R u64 Z3278 64),(R (R Z4105 u100 100) u106 106)⟩,⟨Z1023,(R u108 (R u107 Z2205 107) 108),Z3642,Z1023⟩⟩,⟨⟨(R Z269 u5 5),Z1314,Z2767,(R Z3944 u76 76)⟩,⟨Z609,Z1542,(R u121 Z2941 121),(R Z4025 u106 106)⟩,⟨Z875,(R u37 Z1880 37),Z3375,Z4125⟩,⟨Z1105,Z2353,Z3713,Z1105⟩⟩,⟨⟨(R u71 Z331 71),Z1411,Z2796,Z3962⟩,⟨Z690,(R u91 Z1585 91),(R u121 Z3132 121),Z4063⟩,⟨Z905,(R u101 Z1934 101),Z3443,Z4153⟩,⟨(R u71 Z1165 71),(R u121 Z2525 121),Z3786,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1220,(R Z2619 u52 52),Z3901⟩,⟨Z444,Z1508,Z2857,Z3989⟩,⟨Z759,(R (R Z1658 u92 92) u128 128),Z3252,(R Z4089 u112 112)⟩,⟨Z970,(R u121 (R u107 Z2102 107) 121),Z3564,Z970⟩⟩,⟨⟨Z155,(R u121 Z1271 121),(R u101 Z2738 101),Z3927⟩,⟨(R (R Z519 u27 27) u43 43),Z1530,(R u57 Z2920 57),(R Z4010 u112 112)⟩,⟨(R u65 Z845 65),Z1757,Z3319,(R Z4110 u100 100)⟩,⟨Z1051,(R u101 Z2304 101),Z3653,Z1051⟩⟩,⟨⟨Z288,(R Z1339 u122 122),Z2771,(R (R Z3948 u76 76) u100 100)⟩,⟨Z635,Z1546,(R u57 Z2953 57),Z4030⟩,⟨Z879,(R u101 Z1891 101),Z3386,Z4131⟩,⟨Z1111,Z2382,Z3759,Z1111⟩⟩,⟨⟨(R u7 Z335 7),Z1490,Z2802,(R Z3968 u100 100)⟩,⟨Z702,(R u91 Z1590 91),(R u121 Z3142 121),(R Z4067 u100 100)⟩,⟨Z910,(R u101 Z1941 101),Z3456,Z4158⟩,⟨(R u71 Z1172 71),Z2541,Z3827,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1187,(R Z2564 u52 52),Z3861⟩,⟨(R u71 Z363 71),Z1497,Z2830,Z3975⟩,⟨(R u7 Z722 7),Z1603,Z3158,Z4073⟩,⟨Z916,(R u37 (R u7 Z1974 7) 37),Z3508,Z4167⟩⟩,⟨⟨(R u65 Z69 65),Z1225,(R u124 (R u116 Z2675 116) 124),Z3909⟩,⟨Z455,Z1513,(R Z2882 u52 52),Z3995⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R Z3263 u123 123),Z4094⟩,⟨(R Z993 u52 52),(R Z2139 u44 44),Z3589,(R Z993 u52 52)⟩⟩,⟨⟨Z161,(R u121 Z1280 121),Z2754,Z3932⟩,⟨(R Z568 u44 44),Z1535,(R u57 Z2925 57),Z4016⟩,⟨(R u65 Z856 65),(R Z1814 u100 100),Z3328,(R Z4118 u112 112)⟩,⟨(R Z1075 u69 69),Z2329,Z3665,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R u91 Z1390 91) u92 92) u123 123),Z2786,(R Z3954 u76 76)⟩,⟨Z652,Z1556,(R (R (R Z3024 u27 27) u43 43) u60 60),(R Z4053 u100 100)⟩,⟨Z892,(R u101 Z1901 101),Z3425,(R Z4138 u106 106)⟩,⟨Z1126,(R u64 Z2451 64),Z3775,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,(R u116 Z2571 116),Z3876⟩,⟨Z410,Z1501,Z2841,Z3980⟩,⟨(R u71 Z740 71),(R u64 Z1616 64),Z3204,Z4078⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z2000 71) 101),Z3514,(R Z943 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1242 57),(R u124 (R u116 Z2688 116) 124),(R Z3916 u100 100)⟩,⟨Z472,Z1517,(R u116 Z2898 116),Z4001⟩,⟨(R (R Z806 u76 76) u112 112),Z1712,(R u64 Z3272 64),Z4102⟩,⟨(R u116 Z1000 116),(R u108 (R u107 Z2197 107) 108),Z3616,(R u116 Z1000 116)⟩⟩,⟨⟨Z261,Z1311,Z2764,(R Z3940 u76 76)⟩,⟨(R Z572 u44 44),Z1539,(R u57 Z2929 57),(R Z4022 u100 100)⟩,⟨Z866,(R (R Z1844 u44 44) u52 52),Z3337,Z4122⟩,⟨Z1098,Z2342,Z3708,Z1098⟩⟩,⟨⟨(R u71 Z327 71),Z1405,Z2793,(R Z3959 u76 76)⟩,⟨Z680,Z1582,(R u57 Z3118 57),Z4059⟩,⟨Z901,(R u37 Z1911 37),Z3436,(R Z4149 u112 112)⟩,⟨(R u7 Z1139 7),(R u57 Z2497 57),Z3782,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z35,Z1213,(R Z2615 u52 52),(R Z3896 u76 76)⟩,⟨(R u65 Z424 65),Z1505,Z2853,Z3986⟩,⟨(R u71 Z749 71),(R (R Z1655 u92 92) u128 128),(R Z3209 u122 122),Z4084⟩,⟨(R u91 Z952 91),Z2064,Z3531,(R u91 Z952 91)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u91 Z1265 91) 121),(R u101 Z2729 101),(R Z3922 u106 106)⟩,⟨(R (R Z492 u76 76) u106 106),Z1527,(R u57 Z2916 57),Z4006⟩,⟨Z833,Z1728,(R u64 Z3279 64),(R (R Z4107 u100 100) u112 112)⟩,⟨Z1025,(R (R u107 Z2222 107) u123 123),Z3644,Z1025⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1336 u92 92) u122 122),Z2768,(R Z3945 u76 76)⟩,⟨(R Z621 u5 5),Z1543,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4027 u112 112)⟩,⟨Z876,(R u37 (R Z1888 u5 5) 37),Z3382,Z4128⟩,⟨Z1106,Z2365,Z3715,Z1106⟩⟩,⟨⟨(R u71 Z332 71),Z1469,Z2797,Z3964⟩,⟨Z697,(R u91 Z1586 91),(R u121 Z3136 121),Z4064⟩,⟨Z907,(R u101 Z1936 101),Z3446,Z4154⟩,⟨(R u71 Z1167 71),(R u121 Z2529 121),Z3806,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1221,(R u116 Z2621 116),Z3902⟩,⟨Z446,Z1509,Z2858,(R Z3990 u106 106)⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R (R Z3258 u123 123) u128 128),(R Z4090 u112 112)⟩,⟨Z972,(R u121 (R u107 Z2106 107) 121),Z3566,Z972⟩⟩,⟨⟨Z156,(R u121 (R u91 Z1274 91) 121),(R u101 Z2740 101),Z3928⟩,⟨(R u107 (R u91 Z535 91) 107),Z1531,(R u57 Z2921 57),Z4011⟩,⟨(R u65 Z847 65),(R (R Z1760 u100 100) u106 106),Z3321,(R Z4112 u100 100)⟩,⟨Z1054,(R u101 Z2307 101),Z3656,Z1054⟩⟩,⟨⟨Z290,(R (R Z1340 u92 92) u122 122),Z2772,(R Z3949 u76 76)⟩,⟨Z637,Z1547,(R u57 Z2954 57),Z4032⟩,⟨Z880,(R u101 Z1892 101),Z3390,(R (R Z4133 u106 106) u112 112)⟩,⟨Z1115,(R Z2408 u43 43),Z3760,Z1115⟩⟩,⟨⟨(R u7 Z337 7),Z1493,Z2804,Z3970⟩,⟨Z704,(R u91 Z1591 91),(R u121 Z3143 121),Z4068⟩,⟨Z911,Z1957,Z3458,Z4160⟩,⟨(R u71 Z1174 71),Z2559,Z3830,(R u71 Z1174 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
