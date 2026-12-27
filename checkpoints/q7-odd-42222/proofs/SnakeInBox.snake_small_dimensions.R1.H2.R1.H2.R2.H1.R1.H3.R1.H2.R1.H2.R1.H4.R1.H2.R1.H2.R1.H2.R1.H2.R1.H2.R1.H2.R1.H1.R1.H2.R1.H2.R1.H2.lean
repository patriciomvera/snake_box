import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2189387 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963377180726) (lf 155653) (lf 155653)) (lf 11342749829) (lf 12175328519692063703106) (lf 70926084087873)) (node (node (lf 95117487743109) (lf 819279) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 48934106603545) (lf 3326271)) (node (lf 1237015) (lf 8120623145) (lf 6913040483) (lf 3162479)) (node (lf 1302559) (lf 140200551833775) (lf 59930162339885) (lf 100065759117336))) (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 100617059360931) (lf 663631) (lf 3227913)) (node (node (lf 1433735) (lf 126458199326806) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 119311441666201) (lf 3457353)) (node (lf 1253401) (lf 104466222637226) (lf 108203214755541699262988326) (lf 3375481)) (node (lf 53330676293663) (lf 106115489988768) (lf 70926084202577) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 12885884992) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 123709085524113) (lf 3195157)) (node (node (lf 14026940553) (lf 15436021862) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 68725718605909) (lf 3490133)) (node (lf 32437673631771) (lf 12953559227) (lf 66528037642341) (lf 3383707)) (node (lf 106113677893785) (lf 112163408068740) (lf 13651140118577370775602) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 1597564) (lf 92919001325701) (lf 92919001325701)) (lf 33538124898341) (lf 12544200349672429617172) (lf 3309863)) (node (lf 1220629) (lf 12617810068) (lf 53332690034775) (lf 3440993)) (node (lf 18143888236565) (lf 34638576148511) (lf 8255299691) (lf 1106004)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 14020088513050138345532) (lf 102266124582956)))) (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 5436448837) (lf 3227907)) (node (node (lf 918820095555379332) (lf 1695868) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 53332287332425) (lf 3506497)) (node (lf 84022336846697872777953286) (lf 8120705049) (lf 6913024035) (lf 3309935)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 62129856929895) (lf 13087473688))) (node (node (node (lf 2483200005) (lf 12483264570) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 1695943) (lf 3195149)) (node (node (lf 1187857) (lf 17047404630) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 6376104027) (lf 3244363)) (node (lf 88520954929301) (lf 1548349) (lf 130857454854310) (lf 3473785)) (node (lf 53330676293661) (lf 811075) (lf 111225898279995991730552880) (lf 10469531676))) (node (node (node (lf 581639) (lf 688195) (lf 581639) (lf 581639)) (lf 32438747504683) (lf 6107619411) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 2080880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 53332555767837) (lf 3424599)) (node (lf 10404369013426501148690) (lf 12685107357) (lf 66527500738601) (lf 11274616839)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 7986798679) (lf 13087604776))) (node (node (node (lf 110512261177481) (lf 13422461000) (lf 110512261177481) (lf 110512261177481)) (lf 59926403915789) (lf 103367511405016791359471638) (lf 3195179)) (node (lf 46731190542357) (lf 93696104730988573316399126) (lf 12913148743045081579550) (lf 3375461)) (node (lf 18143888187405) (lf 106115691405471) (lf 62129722712165) (lf 1106020)) (node (lf 1351717) (lf 128106595147913) (lf 2089150) (lf 11543412780)))) (node (node (node (node (lf 1204359) (lf 12214829110) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 5167947789) (lf 3326211)) (node (node (lf 647185) (lf 15033172052) (lf 647185) (lf 647185)) (lf 12819243183) (lf 48933972287513) (lf 3195205)) (node (lf 118207768879251) (lf 34638576115739) (lf 13134568226422340206660) (lf 3441009)) (node (lf 10671579287) (lf 96718788228421268288176160) (lf 13503516619794991923246) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 109964048269376) (lf 10000343173) (lf 10000343173)) (lf 57727649128487) (lf 62128917192777) (lf 3211535)) (node (node (lf 5436088337) (lf 15033401440) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 8255168603) (lf 3244369)) (node (lf 88520954912905) (lf 33539064438813) (lf 62129454243941) (lf 3219847)) (node (lf 87046201075363972919787536) (lf 55530505183301) (lf 974931) (lf 117658213859356))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 10994736881380318601250) (lf 48933972369477) (lf 3326235)) (node (lf 3422724115) (lf 3691405347) (lf 68725718556749) (lf 3195229)) (node (lf 120407060603027) (lf 106115557073053) (lf 62129453998121) (lf 12214255623)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 13872528070710259417176) (lf 117659019165736))) (node (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 90673421238057828838834188) (lf 14497276054) (lf 3457325)) (node (lf 86321931657363) (lf 12752183446) (lf 106390194929471084095537184) (lf 3506533)) (node (lf 85837127663781805736280076) (lf 140200686117047) (lf 68726792478765) (lf 1106040)) (node (lf 55528088969221) (lf 8560226109437932765320) (lf 70926889590881) (lf 11543642156)))) (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 15906480325) (lf 3514795)) (node (node (lf 1187975) (lf 1015892) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 66526963769369) (lf 3227975)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 13134568226422339960868) (lf 3359091)) (node (lf 18144022470681) (lf 869299194305052832) (lf 139654017433774) (lf 10201530392))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 101553310987325458780586000) (lf 3326223)) (node (node (lf 11879456909) (lf 983140) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 1810525) (lf 3375445)) (node (lf 972865490711134344) (lf 68723839311917) (lf 66528037642343) (lf 3441021)) (node (lf 106113677910169) (lf 55531042021381) (lf 1007667) (lf 10469965852))) (node (node (node (lf 79791760533807327459983364) (lf 1597552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95669055742114) (lf 12544200349672429731908) (lf 3309861)) (node (lf 82814444134824463330082835) (lf 12684927125) (lf 105181121517887267174711324) (lf 3293535)) (node (lf 981871590655615122) (lf 35738356244535) (lf 15638003880) (lf 12886007872)) (node (lf 2885984291) (lf 40136939708425) (lf 8255266875) (lf 11275272232))) (node (node (node (lf 42334217805837) (lf 17047289928) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486564) (lf 1777753) (lf 3277113)) (node (lf 10537345173) (lf 4362526761) (lf 123709823844512) (lf 3457383)) (node (lf 6936696433977169445004) (lf 105015911309471) (lf 68727060930637) (lf 2080903)) (node (lf 11342749859) (lf 647245) (lf 70926889394241) (lf 102266795671606))))) (node (node (node (node (node (lf 286725) (lf 13893025846) (lf 286725) (lf 286725)) (lf 11611185285) (lf 1794253) (lf 3162371)) (node (node (lf 95118293082253) (lf 917583) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 66526963769431) (lf 3350935)) (node (lf 30238247673875) (lf 8120623129) (lf 7181475939) (lf 3211631)) (node (lf 2214846487) (lf 140200551833759) (lf 68726792233005) (lf 102264782405656))) (node (node (node (lf 1409392645) (lf 12483067962) (lf 1409392645) (lf 1409392645)) (lf 127005338427555) (lf 647239) (lf 3293449)) (node (node (lf 1433759) (lf 14362214486) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 123709622395033) (lf 3490121)) (node (lf 2214797333) (lf 104466222637210) (lf 131407277777063) (lf 3408249)) (node (lf 53328528777241) (lf 565315) (lf 62129856716849) (lf 100066027552796))) (node (node (node (lf 73735) (lf 12885917760) (lf 73735) (lf 73735)) (lf 1044931881915957384) (lf 5839167571) (lf 3277077)) (node (node (lf 11879587985) (lf 17047535718) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 51133398294557) (lf 3539285)) (node (lf 32437539397651) (lf 106115557187757) (lf 62129454227529) (lf 10200743943)) (node (lf 123705863938201) (lf 1630279) (lf 8121147495) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 2080835) (lf 110511187370117) (lf 110511187370117)) (lf 26941055082509) (lf 1761367) (lf 3326247)) (node (lf 15944596496403) (lf 1499191) (lf 53332690034719) (lf 3490145)) (node (lf 18143888236557) (lf 11732417495893667069982) (lf 7449960491) (lf 14362001415)) (node (lf 11476967587) (lf 99135754527523827993837576) (lf 14020102025498287898684) (lf 105564659515436)))) (node (node (node (node (lf 1204357) (lf 12214632502) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 6241787981) (lf 3252619)) (node (node (lf 918828891648401540) (lf 2080847) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 66526963769429) (lf 3522881)) (node (lf 84023517438318590189256710) (lf 8120508441) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 10805829787) (lf 1581121) (lf 62129856929839) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 17047175226) (lf 4630683653) (lf 4630683653)) (lf 8486322024707362447494) (lf 1958095) (lf 3244301)) (node (node (lf 5435957261) (lf 15033204832) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 6241869907) (lf 3342667)) (node (lf 84122774184073) (lf 35738222026797) (lf 127558852591782) (lf 3506553)) (node (lf 35736342700049) (lf 1614019) (lf 111225898279994892218925104) (lf 13087506460))) (node (node (node (lf 1122439) (lf 1597524) (lf 1122439) (lf 1122439)) (lf 32438613270563) (lf 5839151123) (lf 3408153)) (node (node (lf 1204243) (lf 1015928) (lf 1204243) (lf 1204243)) (lf 864788446912544912) (lf 68725987057741) (lf 3473751)) (node (lf 102815008792731) (lf 103916399599773) (lf 57731139051561) (lf 11275395112)) (node (lf 106113677861009) (lf 127008023060679) (lf 7986798647) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 90671650296583557193433100) (lf 103367511432038389123694614) (lf 3309867)) (node (lf 46730922074117) (lf 105015642742935) (lf 1843297) (lf 3391845)) (node (lf 51129237020685) (lf 140200686117051) (lf 68727060930667) (lf 917511)) (node (lf 55528088969251) (lf 128107132035269) (lf 17114710206) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 17047142454) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 7315628109) (lf 3350935)) (node (node (lf 647199) (lf 819284) (lf 647199) (lf 647199)) (lf 16040468655) (lf 66526426865689) (lf 3227973)) (node (lf 100615985504407) (lf 34638576050203) (lf 13134568226422340206628) (lf 3457393)) (node (lf 12819095707) (lf 106115691421873) (lf 140203773452463) (lf 10201366552))) (node (node (node (lf 11074084997) (lf 12885549120) (lf 11074084997) (lf 11074084997)) (lf 3288670245) (lf 53331750363153) (lf 3244303)) (node (node (lf 82209907429036952849055752) (lf 17047486560) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672337) (lf 6376087579) (lf 3260753)) (node (lf 720660063086346376) (lf 68723570860077) (lf 66527500755045) (lf 3375485)) (node (lf 88521357631641) (lf 55531042054213) (lf 974899) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 819267) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 51132995624981) (lf 3522845)) (node (lf 5570207763) (lf 3691405331) (lf 51132995575837) (lf 3211615)) (node (lf 120409073885339) (lf 12684992669) (lf 128108608430249) (lf 12214919222)) (node (lf 8264866511433774596240) (lf 1646665) (lf 8389615723) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 13422690376) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 118761685827734) (lf 3522861)) (node (lf 10268876947) (lf 12282282134) (lf 106390194929471083827036192) (lf 3539301)) (node (lf 85837127663780156267462668) (lf 140200686117039) (lf 68727060930661) (lf 1015815)) (node (lf 55528357404677) (lf 8560262138234951729288) (lf 70926889590849) (lf 11543707692)))) (node (node (node (node (lf 873787397950718084) (lf 13893058618) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 15906611405) (lf 3547567)) (node (node (lf 1302673) (lf 2080852) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 66526426767385) (lf 3260743)) (node (lf 118209782210711) (lf 94905178124558541550600218) (lf 1892455) (lf 3391859)) (node (lf 35736342749213) (lf 106115624304816) (lf 62129856946257) (lf 10201563160))) (node (node (node (lf 13221666949) (lf 12885721152) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 101553901283135817486237712) (lf 3490065)) (node (node (lf 14026940557) (lf 1015908) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 53332555817045) (lf 3391829)) (node (lf 972865490711117960) (lf 68723839311901) (lf 62129454243913) (lf 3473789)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 811091) (lf 10469998620))) (node (node (node (lf 79791760605864921497911300) (lf 983107) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266259734699) (lf 12544200349672429731860) (lf 3162407)) (node (lf 10134659219) (lf 1548453) (lf 123709890977949) (lf 3318163)) (node (lf 981886983952629915) (lf 35738356244527) (lf 7449976939) (lf 13422878792)) (node (lf 2886000675) (lf 44535120453641) (lf 14020102025499227553884) (lf 11275305000))) (node (node (node (lf 9887797112474236461060) (lf 688207) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707655931444491223180) (lf 53332287348821) (lf 3359035)) (node (lf 10268876933) (lf 4362526745) (lf 123709823778976) (lf 3506535)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 68727060930605) (lf 85772107743256)) (node (lf 11611185315) (lf 745551) (lf 70926621089889) (lf 105565330604086))))) (node (node (node (node (node (lf 286739) (lf 12214501430) (lf 286739) (lf 286739)) (lf 774711505958748292) (lf 1794243) (lf 3187075)) (node (node (lf 112711552868493) (lf 983119) (lf 112711552868493) (lf 112711552868493)) (lf 7449468971) (lf 66526426882121) (lf 3375425)) (node (lf 47830433718291) (lf 4362412057) (lf 6778806307) (lf 3244399)) (node (lf 6375596059) (lf 7084410014100092207262) (lf 1941708) (lf 105563317338136))) (node (node (node (lf 2483134469) (lf 12483166266) (lf 2483134469) (lf 2483134469)) (lf 127005875298467) (lf 778319) (lf 3326217)) (node (node (lf 1695903) (lf 14362280022) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 123159866687688) (lf 3162443)) (node (lf 48930482233353) (lf 855787295844155546) (lf 131407143297191) (lf 3424633)) (node (lf 35736342732817) (lf 581699) (lf 111225898279995991999184976) (lf 102265050841116))) (node (node (node (lf 188423) (lf 17047224384) (lf 188423) (lf 188423)) (lf 1044931881915941000) (lf 6107603027) (lf 3211543)) (node (node (lf 14027071633) (lf 983152) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 68725718605853) (lf 3359063)) (node (lf 50031738724379) (lf 106115557187741) (lf 62129454227497) (lf 10201653272)) (node (lf 106113677893777) (lf 56630687899719) (lf 8121147479) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 2080963) (lf 92919001391241) (lf 92919001391241)) (lf 59926672416805) (lf 103367511432038939215151174) (lf 3408169)) (node (lf 46730922074131) (lf 4228309031) (lf 53332690001951) (lf 3514795)) (node (lf 51129505521691) (lf 106115691405495) (lf 109412288176133265261609002) (lf 14362402902)) (node (lf 11476983971) (lf 99135754527527676485861384) (lf 2089198) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 12214730806) (lf 1335429) (lf 1335429)) (lf 56628003266595) (lf 5436448781) (lf 3260675)) (node (node (lf 918828892453707908) (lf 2080975) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702699) (lf 53332287332377) (lf 3547567)) (node (lf 87421443301523) (lf 1405158271735889944) (lf 57731139264581) (lf 3375473)) (node (lf 10805829783) (lf 8657575997) (lf 62129856897071) (lf 10201235480))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1712209) (lf 3326221)) (node (node (lf 3288473609) (lf 15033303136) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 8255152219) (lf 3178833)) (node (lf 119307280507029) (lf 35738222026781) (lf 130857387475110) (lf 3539321)) (node (lf 53330676293657) (lf 1630403) (lf 1007735) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 6107586579) (lf 3490073)) (node (node (lf 1543675923) (lf 2080888) (lf 1543675923) (lf 1543675923)) (lf 864788446912512144) (lf 53332555702301) (lf 3359067)) (node (lf 120407194837147) (lf 12953559213) (lf 66528037642313) (lf 11543085063)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 7986667575) (lf 11274936360))) (node (node (node (lf 6198790635083801870468) (lf 123158724870216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238059478307651620) (lf 119311441649815) (lf 3391789)) (node (lf 46731190509573) (lf 104465886920854) (lf 53332555735073) (lf 3424613)) (node (lf 85835946946058649289785356) (lf 106115691372719) (lf 68726792478821) (lf 1106032)) (node (lf 55528357404707) (lf 128107668906181) (lf 17114710206) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 14027432133) (lf 3416479)) (node (node (lf 647215) (lf 917588) (lf 647215) (lf 647215)) (lf 11745452199) (lf 66526963769417) (lf 3162439)) (node (lf 118208171548823) (lf 94902964506261946789871642) (lf 13134550210374361710628) (lf 3482023)) (node (lf 12819095703) (lf 106115691421857) (lf 139654017630414) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 12885590080) (lf 13221568645) (lf 13221568645)) (lf 3288670217) (lf 62127843385361) (lf 3260687)) (node (node (lf 9731940489) (lf 15435874404) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3342673)) (node (lf 972865490711134356) (lf 68723570860061) (lf 57731273498697) (lf 3391869)) (node (lf 106113677910173) (lf 55530236715013) (lf 1007715) (lf 10469802012))) (node (node (node (lf 40134925950981) (lf 1597540) (lf 40134925950981) (lf 40134925950981)) (lf 102816082665643) (lf 46734814781461) (lf 3277089)) (node (lf 1812127763) (lf 3959840803) (lf 68725718556701) (lf 3244383)) (node (lf 120409073901723) (lf 864795044787617948) (lf 15638249672) (lf 12483354682)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 8389615707) (lf 11275108392))) (node (node (node (lf 24740957921293) (lf 13422755912) (lf 24740957921293) (lf 24740957921293)) (lf 97318390243469) (lf 118761685827734) (lf 3359031)) (node (lf 10537312403) (lf 104465886920854) (lf 106390194929469984315408416) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 140200686117023) (lf 62129722662989) (lf 1106044)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 70926889525345) (lf 11543740460)))) (node (node (node (node (lf 1089541) (lf 12482936890) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 14832738445) (lf 3178761)) (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 123709622509769) (lf 3342663)) (node (lf 7895918115861830975622) (lf 94905178115550791936065562) (lf 108203214782563847118798918) (lf 3424627)) (node (lf 53328528793629) (lf 106115624304800) (lf 62129856913489) (lf 17046896664))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 101553901350691461298487312) (lf 3358995)) (node (node (lf 10805715081) (lf 2080868) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 68725987057755) (lf 3424597)) (node (lf 1269787) (lf 68723570745373) (lf 62129454243881) (lf 3506557)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 811059) (lf 17046929436))) (node (node (node (lf 84122371432581) (lf 1597560) (lf 84122371432581) (lf 84122371432581)) (lf 102266259726498) (lf 12544182333624451366932) (lf 3211559)) (node (lf 10403111059) (lf 1548437) (lf 123709890863261) (lf 3342687)) (node (lf 981886983952621714) (lf 35738356211743) (lf 7315742763) (lf 1105999)) (node (lf 3422871587) (lf 48933703852101) (lf 14020102025499227553852) (lf 17047027752))) (node (node (node (lf 9887797121270329483268) (lf 1695828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488486540) (lf 48934106603593) (lf 3440955)) (node (lf 10537312389) (lf 8120705079) (lf 123709555343520) (lf 3359083)) (node (lf 8117414157133615939724) (lf 140200551866543) (lf 68726792429645) (lf 92369177608216)) (node (lf 11611218085) (lf 876623) (lf 70926621089857) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 119860593524930) (lf 3195139)) (node (node (lf 112711552966797) (lf 1015887) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 66526426882073) (lf 3408193)) (node (lf 47832447049751) (lf 8120705065) (lf 7181492323) (lf 3285391)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 1957999) (lf 10201096216))) (node (node (node (lf 4630618117) (lf 12483231802) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 909391) (lf 3178765)) (node (node (lf 927837191354318982) (lf 14362312790) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 1794139) (lf 3195211)) (node (lf 84628054144109948558278664) (lf 103366643761306) (lf 130857454854342) (lf 3449251)) (node (lf 53328528777233) (lf 680003) (lf 111225898279995991999184944) (lf 105563585773596))) (node (node (node (lf 319495) (lf 13423370312) (lf 319495) (lf 319495)) (lf 1400875) (lf 5704933395) (lf 3227927)) (node (node (lf 14027202705) (lf 1015920) (lf 14027202705) (lf 14027202705)) (lf 106114751733905) (lf 68725987057749) (lf 3408215)) (node (lf 50031738707987) (lf 12685107373) (lf 66527500738633) (lf 10470088732)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 8121147447) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 59927477723173) (lf 103367511432038939215151126) (lf 3522857)) (node (lf 46731190509587) (lf 4228309015) (lf 12913153249393756454942) (lf 3342691)) (node (lf 51129237069845) (lf 106115691405487) (lf 1941613) (lf 15033491552)) (node (lf 93469629776035) (lf 128107668906183) (lf 17114710206) (lf 109962706092076)))) (node (node (node (node (lf 1597573) (lf 12214796342) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 6241755205) (lf 3293443)) (node (node (lf 253969) (lf 14362001492) (lf 253969) (lf 253969)) (lf 11879702695) (lf 66526426865737) (lf 3178821)) (node (lf 100615582834835) (lf 1531963) (lf 59930162274341) (lf 3408241)) (node (lf 12819112095) (lf 8657575985) (lf 13503521126143666798638) (lf 117657945423896))) (node (node (node (lf 78582687194285503361908741) (lf 13087801408) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 62128917192781) (lf 3162383)) (node (node (lf 5435957257) (lf 15033368672) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 6376087635) (lf 3211601)) (node (lf 119307817394327) (lf 68723839311931) (lf 1908841) (lf 3187075)) (node (lf 53330676293649) (lf 1613893) (lf 974947) (lf 10469670940))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 3522841)) (node (node (lf 1812111379) (lf 2080892) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 68725987057693) (lf 3490139)) (node (lf 102814874558611) (lf 12953559197) (lf 66528037642281) (lf 11543830572)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 8121147497) (lf 11274977320))) (node (node (node (lf 7379382255801213173892) (lf 13422592072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651596) (lf 14497276102) (lf 3440941)) (node (lf 10182728842672787832836) (lf 12752183462) (lf 106390194929471084095537232) (lf 3457381)) (node (lf 85837127663781805736280084) (lf 106115691372703) (lf 59930565189677) (lf 983047)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 70926889590897) (lf 11543543852)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 15906513101) (lf 3490053)) (node (node (lf 9961593105864873607174) (lf 983124) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 53332287234073) (lf 3211591)) (node (lf 118209782161559) (lf 94905178124558541550665770) (lf 13134568224772871192612) (lf 3506545)) (node (lf 1318945) (lf 106115557105825) (lf 131407076245678) (lf 10201464856))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 89464347790445215167578120) (lf 62128917192721) (lf 3293455)) (node (node (lf 10805715085) (lf 917604) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 14765744282) (lf 3195219)) (node (lf 972861642219094152) (lf 35738221912093) (lf 57731273498665) (lf 3416479)) (node (lf 123705863954589) (lf 55531042086981) (lf 1007699) (lf 10469900316))) (node (node (node (lf 79790579942186610048679940) (lf 917571) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102815948431523) (lf 51132995510293) (lf 3359011)) (node (lf 3422740499) (lf 3959840787) (lf 68725718491165) (lf 3277151)) (node (lf 120409073868947) (lf 1564735) (lf 15638249640) (lf 12885426183)) (node (lf 1335331) (lf 48933166964805) (lf 8389615675) (lf 11275206696))) (node (node (node (lf 24740957888517) (lf 13422788680) (lf 24740957888517) (lf 24740957888517)) (lf 6936768500368374268044) (lf 14430027926) (lf 3408183)) (node (lf 86321931657349) (lf 104465886920854) (lf 123709823844560) (lf 3408231)) (node (lf 121506572181645) (lf 105015911309487) (lf 62129722662957) (lf 2080775)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 70926889525313) (lf 17047060524)))) (node (node (node (node (lf 872488965) (lf 117660227125306) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 15906480269) (lf 3211529)) (node (node (lf 1302663) (lf 14362116182) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 123709622509721) (lf 3408201)) (node (lf 7896026205551422750854) (lf 105016045559979) (lf 108203214782563847118798886) (lf 3252619)) (node (lf 35736342749209) (lf 106115624206496) (lf 62129856913457) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 12885819456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 123709085556881) (lf 3178773)) (node (node (lf 11879456905) (lf 15435956326) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 53332555816989) (lf 3473749)) (node (lf 17044376608787) (lf 11658630518499585654812) (lf 66527500755017) (lf 3539325)) (node (lf 88521223381137) (lf 112163609419970) (lf 679987) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 1015875) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 12544200348022960848916) (lf 3227943)) (node (lf 84672462880915) (lf 1351829) (lf 121510666272924) (lf 3408225)) (node (lf 1286173) (lf 34638576148527) (lf 7449960547) (lf 688135)) (node (lf 87650737709102135901454371) (lf 57729796874309) (lf 14020102025499227422780) (lf 100067101294636))) (node (node (node (lf 86321394720901) (lf 14362001487) (lf 86321394720901) (lf 86321394720901)) (lf 8707709974640019669132) (lf 66526426882133) (lf 3326269)) (node (lf 702645114753925252) (lf 3691323417) (lf 1013430876934635680) (lf 3441003)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 68726792429613) (lf 94568200896536)) (node (lf 95119098552453) (lf 876635) (lf 70926620958785) (lf 13087719478))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23463ac82fd0ee1 0x150440648d38ea6 0x14cc45f48d59016 0x14e445b48bf8a82) (w 0x203245ac8bf116a 0x120c44848bf8a72 0x12643c748d7911e 0x121443648d98906)) (q (w 0x125443548db913a 0x13c246dc8db0906 0x13d246ec4bf09c2 0x147a266c42f099a) (w 0x962107c20f0b1a 0x87c3e548df83c6 0x21c6299854910e2 0x1cd4470c7370e45))) (q (q (w 0x23962eb85dc91c7 0x1004304871f0d51 0x1cdc35d48e7800e 0x1a2e30d868a91d3) (w 0x1822475c7150ddd 0x18ac304c0070c16 0x5d40b7807d0286 0x181c39886308c17)) (q (w 0x504476c007012e 0x5d40b780770286 0x2c00a820491df 0x19d63a0867491e3) (w 0x1cd237ac7410de9 0x23d634388f38e6e 0xa0413e81e304b9 0x186630c86c091ef)))) (q (q (q (w 0x8b247cc3af08b9 0x133c278422d83ca 0x25c309863891f7 0x18e638c85c08c27) (w 0x177a47ec1cd014d 0x1d0439948ff89aa 0x17042ef87191203 0x240e1b885e88e33)) (q (w 0x136e26e84db080d 0x1c82364c7270d91 0x1c92482c51f0dea 0x6a427849078e4e) (w 0x43c17849098992 0x2436479870e9217 0x13c439a87370dbd 0x1b8e37286e2921f))) (q (q (w 0x472488c3570bd1 0x244e17782f3032a 0x100431887310d4d 0x16342c48915812e) (w 0x246625088a4922f 0x246e3e281cf0fa5 0x205e40b87550035 0x19bc376c7270dd9)) (q (w 0x1d8443e80a68cdf 0x212e425801a923b 0x19a248fc1fd0fdd 0x7f411e46698e62) (w 0x1cdc33649218582 0x132424584608cdb 0x24961e5852a9247 0x1172493c33b0bc5))))) (q (q (q (q (w 0x24ae23f89298886 0xfd41f984150781 0x24b61b585e8882b 0x15fc139866f0a31) (w 0xcf419888288cdf 0x24c639b86ea925f 0xafc05349338e1e 0x1bae47086ea926b)) (q (w 0x19c639d87150ce1 0xbca329c61b0ca5 0x63c05348e1842e 0x1cf249cc291126f) (w 0xdb417a493b8dca 0x1afa49fc21b127b 0x29a4a0c6ef0e2a 0x1b7c27a436986d2))) (q (q (w 0xeac1d683f29287 0x1cea4a3c01b128b 0x19c42ee49498e2a 0x175c2ef467184e6) (w 0x25361e584729297 0x18544a7c7230ba1 0x1a6e383869a92a3 0x9024a9c5e91165)) (q (w 0xe0c1784955843e 0x256614b80a692af 0x29a4adc25704f1 0xd94178495d8436) (w 0x17d426384f492bf 0xdcc1ba80a692c3 0xe424b2c39d12c7 0x18544a1496786ae)))) (q (q (q (w 0xce42bf85e28c2b 0x25a61bd82f09287 0x25624b5c2bb014d 0x62c1918327031e) (w 0x9541b3832092b3 0x25be15f839a92db 0xc9a1b4c36706d1 0x7dc11e497184ae)) (q (w 0x25d62f788ac92e7 0x25de1be837f014d 0x17b24bcc52f0ba1 0x63c4a9497b8526) (w 0x86c17949538376 0x22c419c87ec92fb 0x2606195882892ff 0xc624c1c3470645))) (q (q (w 0x10024c2c2cf06b2 0xf2c23b46a78d4e 0x262612b8320930f 0x1ce435ec7270d79) (w 0x177c47a83909317 0x90a4c6c5d706b2 0x20e24c7c29d0526 0xf824c8c1c10386)) (q (w 0x119a4c9c3e3015e 0x157c28849958886 0x154c1e6455b8ab6 0x10dc2d5499787a2) (w 0x144a15cc2b91333 0x1a94200499b8a02 0xa4c05346058c0a 0x240c3d346a58186)))))) (q (q (q (q (q (w 0x267e10f852a933b 0x29a480c9010cf5 0x45423849a18226 0x269606180a69347) (w 0x15cc2e888e30bb9 0xb1c1cf49a78a82 0xd9419149a98396 0x1b163a086c49357)) (q (w 0x144c4d6c5b50bb9 0x26c608b82f2935f 0x144a47ec1bb11f9 0x5724d9c5e10b6a) (w 0x79412e49b58322 0x21c14049b7852a 0x26ee10b82ee9373 0x230a4dec11705e1))) (q (q (w 0xecc23049bf8b86 0x270e1d989289383 0x144a4e0c4891381 0x271e28089c58aee) (w 0x26d24e4c4c91381 0x150c28c49b581ba 0x45c23949cb8766 0x273e2808510939b)) (q (w 0x204a354c6a90801 0x46417949d18b8e 0x275621884f493a7 0x275e2e886eb1335) (w 0x96a4ecc21f05dd 0x1a2c1c8425b851a 0x1ab4397862e93b7 0x18c404b462f812e)))) (q (q (q (w 0x186e30d864e8c63 0x1bba327c5730bb9 0x252628886ef9292 0x277616282bd014d) (w 0x244a4efc3c50a41 0x24342d54913842e 0x14424f1c5dd13c3 0x262c22d49e58dda)) (q (w 0x273a4f4c5e113cf 0x16dc22d49cf8766 0x27b6263845a93d7 0x14424f7c06b07e5) (w 0x11f41d9845d1282 0x1bbc28949f18886 0x27ce2dc85bd0bc2 0x21124fac34f05c1))) (q (q (w 0xcbc47249f78612 0x27b44c585de93f3 0x29c0c782f093f7 0x211449fc93f13fb) (w 0xc0c18481011026 0x384018812700da 0x14c3ce8779111a 0x24fa4ffc0bd032e)) (q (w 0x86c177493f817a 0x24fc0c680a706da 0xc0c1848813108a 0x2f4036879d111a) (w 0x25f44fe406d8ef2 0xc0c409493f817a 0xcc4fa89f692fb 0x204c49f87dc93ef))))) (q (q (q (q (w 0x49c181830b0202 0x226c4fb87bd01d2 0x1de444689ff00da 0x1b60cb80530f3a) (w 0xbcc178829b126d 0x1e7403587dc926f 0x204a49fc3030602 0x63449f89f785e2)) (q (w 0x153c464493f831e 0x24fe49f88cc93fb 0x22ca200c6ab0801 0x126c24a879d11fa) (w 0x1e72355c779111a 0x6ec42288fd8612 0x7f403841bb837a 0xb8419b80330fee))) (q (q (w 0x1de409881b30f7a 0x23f4194893f017a 0xc401982e091fb 0x23f442281b900de) (w 0x24fc05e87790652 0x175c26785de91fb 0x20ac39e85f113ff 0x19341a086e5119e)) (q (w 0xc4019806d05c2 0x6d40dc87bd00de 0x21e435580bd0ef2 0x6ec45980a3127e) (w 0xc1c3ee406d91fa 0x211417e89f680df 0x1b60c7818d00da 0x23320ddc6150e69)))) (q (q (q (w 0x1c7c310406d80da 0x1c9439387108c2b 0x193603582428c43 0x15042e846ab843e) (w 0x7a417048fd8b8a 0x1a4a4fbc513127f 0x180c00346938e3e 0x17c42e846038e5e)) (q (w 0x13842324a018b8a 0x1a412144498892 0x281612b81e69407 0x281e0fb825704ed) (w 0x20fa504c37b0bd1 0x1d540534a0b8bde 0x8742c985288eab 0x283e21885aa941b))) (q (q (w 0x22da508c8e30bc5 0x11a2509c57f0af6 0x16dc22c4a158886 0x1aec50cc5df142f) (w 0x1c8c39387370e72 0x24ec2f14a1b8e4a 0x16bc2e846c18d82 0xbca49dc5410a26)) (q (w 0x173c2894a1d843e 0x143422c45cf8b5e 0x32603280c8943f 0x4e2510c9630bd1) (w 0x45c2384a23822e 0xe041c180a6944b 0x28a608982f0944f 0x227a515c2c71269))))))) (q (q (q (q (q (q (w 0xdb40534a2d88fe 0x65449a436d86de 0x11ba517c39d0742 0x6540534a318796) (w 0x28d608781329467 0xbc4177811312b9 0x1cd64a8873492bb 0x11c24a8c44308b5)) (q (w 0x115428a4a378222 0x57c26f44558b76 0xf061d583c089bf 0x201a51cc08302f1) (w 0x227251dc5c50b8e 0x1e4251ec48b08fe 0x18d251fc48b0926 0x40409a46358e0e))) (q (q (w 0xdac44683689483 0x291647185de9487 0x136a523c11508e9 0x21b226dc7ff1006) (w 0x1d92524c48f0916 0x161c2f6447588ea 0x293622a84589497 0x17aa527c92d0f79)) (q (w 0x14e42e84a5186d6 0xdc44594a538b86 0x295e0e283a094ab 0x4ea52cc8e30bb5) (w 0x206c3aa4a5b80d6 0x1de4446836c8eab 0x13c176481b86e2 0x17a43ce42ed809a)))) (q (q (q (w 0x297e391897894bb 0x2322530c9e70bbd 0x46c1784a638bde 0x11fc249878e94cb) (w 0x29a62f787f094cf 0x142c30886830dcd 0x1d0431c450b800e 0x1b9e0a783228c73)) (q (w 0x144a535c11905e1 0x30c49c4a6d8b7a 0x19ee3a0867a9273 0x29be2a4854f116d) (w 0x1a538c05f0479 0x18d404b46078c0e 0x27be1e589ee8c6b 0x177a293c3cb0a4d))) (q (q (w 0x1ce435d8a7393d6 0x1c9439187270e6e 0x1c96280851e8d77 0xf3a53ac29904b1) (w 0xeb41e643cf875a 0xf461d683d0879b 0x16522ccc42b0b31 0xeac1df45958856)) (q (w 0x235e51e88d6877f 0x8a22cbc42b0b2d 0x13c1154229809e 0x8b614a822c8457) (w 0x47208fc04d023d 0x12c038411d809a 0x1a9621586a480e3 0x42a51ec37b0bd9))))) (q (q (q (q (w 0x108421e410b808a 0x10e62108438887b 0xf221e3c049078d 0x10c02b43c98092) (w 0x166021805880af 0xeea021c04300b5 0x1094273405b8746 0x139e21284e88777)) (q (w 0xef2274c4270b21 0x108421d43bd8746 0x163e213858e8877 0x84a227c3a7089d) (w 0x1140844213808e 0x4260238210808b 0x265a108c54710e1 0x14cc4cd4591875a))) (q (q (w 0x83e2e5820e90e3 0x280215cc6010571 0xe0c2f449978906 0x10564a284149337) (w 0x2632052c0a512b1 0x1345174945865e 0x23be19888ee92b3 0x1a308c611000d)) (q (w 0x183c003460d8c1a 0xbe30b802e800f 0x25a307c633012d 0x18ec05940978c6e) (w 0x36631e80d88167 0x113a0efc65703bd 0x1b3c25a444f8d6e 0x12d636684b48c2f)))) (q (q (q (w 0x1592319c6fd0ac9 0x1c6c2e045658dfe 0x170638e85c08c6f 0x77a06cc74101b1) (w 0x1d0425a41df8e82 0x18ce3a08632896b 0x1be231dc7150d41 0x1c54389463d8e2a)) (q (w 0x1a8637286a28caf 0x2ca017c6e5005d 0x1b9430b40b38dca 0x18de39b86368c2f) (w 0x19ca2e0c7270b81 0x1a3433346738d1a 0x1a3639786948ccf 0x1c0232dc72f0cb5))) (q (q (w 0x1cc431446958e5e 0x190639886408c53 0x1b42348c7310d21 0x1cc430346a38e62) (w 0x1a9e39886a68c0f 0x1a62227c731089d 0x1c7c32346998e3e 0x197e38f865e8c8f)) (q (w 0x1832359c7070d65 0x1b6c36c460d8e0e 0x188e36d86228d6f 0x25a003c6db000d) (w 0x1a0c31240978db6 0x18b6341862c8c4b 0x198a328c6830ca1 0x1a0c33f46638d06)))))) (q (q (q (q (q (w 0x1a0634186808cff 0x6a308c6830c21 0xeb400d43ab8756 0x1016202801a875b) (w 0x6a341c8470035 0x1f2400d46cd8fca 0x1b46432801a8d9f 0x6a36cc8550035)) (q (w 0x213c00d46db8f56 0x1be6417801a8dcb 0x6a37ec7ff0035 0x1e2400d46ff90ba) (w 0x1c1e430801a8e03 0x6a389c8510035 0x5c203401b90b2 0x3e0078406802f))) (q (q (w 0xf1a00cc019080d 0xe941e443c7874a 0xf1e21183c68793 0xf3a1e4c4230791) (w 0x10a41e643cf8852 0xf4621483d0879b 0xeb2116c04f0459 0x10a42c843ad80a2)) (q (w 0x10a63ad8682880f 0x1b3a2c8c74f0d99 0x1de436846838e96 0x1b3e3b486d88d9b) (w 0x1b92368c7470db5 0x1d8442546d98eca 0x1b963ac86f88db7 0x1bfa37cc7530df9)))) (q (q (q (w 0x1d1438046fd8ee2 0x1c063ba87068dff 0x6a383c7670e25 0x27c052401b8eda) (w 0x1c4e2f789a6814b 0x101238ac0170db5 0x174c354415782ae 0x178c2ee84c509ae)) (q (w 0x29c0a58324898b 0x15cc3eb471b86d2 0x141431c471d8faa 0x1c9e28186388e3f) (w 0xd0c15e82c50e35 0x1cc61bd83208e5f 0xc960a583790649 0xde64df82250d99))) (q (q (w 0x1cde24c84950f15 0x1cdc3c8849b10d9 0x227424387908e6f 0x1614140474191b2) (w 0x1d6616083988e8f 0xd0c1cc8a2913b9 0x37408f476186ca 0x1f1c47647678322)) (q (w 0x10cc05947898f9a 0x26c16440b380ea 0xcb419b87e08f57 0x1e8419587a48f93) (w 0xac42d547c98f92 0x1f960f789c68f9b 0x1c523ffc2ad0b55 0x19ac12747158032))))) (q (q (q (q (w 0x10bc48a424f800e 0x20be2bb89ca8cd7 0x211e07e80f50df9 0x9ca425c44708b5) (w 0x1fda155c2ab00ea 0x40c06c484f8bd2 0x14240ef40d9888e 0xb144b241038496)) (q (w 0xbfc3cc45098742 0x2156280852090a3 0x82e2e5820b0a6e 0x216630786990791) (w 0x165a42ec3b30a29 0xa6c11442938526 0x3a4264845a90c3 0x1b8c38b4865891a))) (q (q (w 0x23b649985a691b3 0x4724b2c5870bc9 0xbbc179819501b6 0x269e0f78512931b) (w 0x1a7a4dac9b502f9 0xf8c28a89bf9262 0x10ec30286ac938f 0xe741b789dc9403)) (q (w 0x17a444d4a298742 0x292e1ab8a4a945f 0x166238ac00f0e29 0x26c1664599853e) (w 0x12ec22d4a778146 0x140c2894a79888a 0x240c4664a7b8ad2 0x29fe10182e094fb)))) (q (q (q (w 0x1a9a540c3af007d 0x2a0e53d8519076e 0x7ac28284550c71 0x116a543c2d5150b) (w 0x13d2544c4450952 0x103c22e4a8b8812 0x1c7c1de440f88b6 0x1814308868f05aa)) (q (w 0x1a4c1de471f8802 0x102c2048460951b 0x108421385a88817 0x2a3e27184f08b53) (w 0x1824318858b0d51 0x69c27a458b8c0e 0x2a4e0f585129523 0x201238ac87d0e29))) (q (q (w 0x5c380487d9206 0x22264448019001e 0x16ac144862f0871 0xb5c304462f8b4e) (w 0x2a5e1b882f0952b 0x1a9a54cc37105dd 0x2a0e53d8a830aea 0x148254dc30b0f35)) (q (w 0x100c3a34a9d878e 0x2a7e1b8839c8e8f 0x2a52164c97b0591 0x162428e497b85aa) (w 0x23e607088f89543 0x1162549c5051525 0x13ba551c3a70746 0x1c1a552c421084a)))))))) (q (q (q (q (q (q (q (w 0x2a9e3d980f501fa 0x2aa61a7834d0f41 0x14a224dc49b10d1 0x14143044aab844a) (w 0x16ec2904aad8d52 0x2ac62818510955f 0x23fe2eb833511fd 0x18de16b84470c6d)) (q (w 0x60e0c1818709e1 0x269a559c08302fd 0x1af422c4ab58a06 0xd7c3074ab78e72) (w 0x12344f64ab986c2 0x2af61b6839c9577 0x169c21b842f122d 0x6640b749178b56))) (q (q (w 0x157c31c41998282 0x254624089508abf 0x2afe17f83050ff5 0x1422494c4811251) (w 0xab44f14509869a 0x2adc2ef4ac18af6 0x1162561c4450982 0x152c562c5110b76)) (q (w 0x15fc4d34ac78766 0x2a140f886109593 0x16c422384550802 0x11642be856d0b7e) (w 0x152c4e08ac71586 0x1bb435e87330766 0x122426385df0e72 0x23ac39d85dc8b7f)))) (q (q (q (w 0x2b2e564857f150b 0x169a566c5870a39 0xd3c3d24acf921a 0x16c348861e95a3) (w 0xb4416986068d23 0x2ad62b78ab485a3 0xbbc17882271341 0xebc1f749a186da)) (q (w 0x23b6476851095a7 0x2b5614a81e504b1 0x14843038697078d 0x2b5e2d88443088e) (w 0xa6c56cc29d0bcd 0xe4447a85dc95b7 0x1ce247ac2b10af6 0x175c4084add8b82))) (q (q (w 0x2b342f24adf8ff2 0x23642d54acd8dea 0x122430081a909ea 0x116246cc4c90862) (w 0x165a570c5111282 0x2b8e2f485e5053e 0x714572c2c70741 0x6d449a839a95cf)) (q (w 0x24d65738abd06da 0x169a55ec8e908b5 0x10dc3354ae98aee 0x24ce49985108cd7) (w 0x47a575c44308c9 0xe6a576c13b01b6 0x65c4b34aef93ba 0xfbc1d7851092cf))))) (q (q (q (q (w 0x296652c85d095e3 0x112579c5af0b6a 0x2af436f4045819a 0xd401e8240957b) (w 0x243e48785de806b 0x27ee22184c713f5 0x2bd62b585d30bb9 0x144457bc5b50bb5)) (q (w 0x27864f085e295f3 0x7140da836d15dd 0x2bee15689e095df 0x1afa57ec5b50a21) (w 0x138448a463d8c7a 0x12f43544aff89ca 0x104e2ef85dd0826 0x26fe28889bf07c1))) (q (q (w 0x181a580c0e30c11 0x23b2581c0e501d6 0x1b4c1dd48ed8ae6 0x1f842bf88228777) (w 0x28861638a20960b 0x2c1e2e985710bb9 0x12da0ddc1bb0bc5 0x2bf42ee414d829a)) (q (w 0x2bf60e083a0896f 0x2b605680af0b55 0x5ec0bc841d0115 0x7140da80a68117) (w 0x4ec0c68136815f 0x2c2e08981389613 0x16a586c6eb0a25 0xbd2587c6030d1e)))) (q (q (q (w 0xdb405382f58226 0x2ab21b6c2c7057e 0x81c11e4aad8a06 0x2c4e2dd85109623) (w 0x15b42ee4b1588ba 0x27ac2ed4b178ba6 0x2c6e19883189633 0x2c7614b829b03cd)) (q (w 0x2c7e41583350f79 0x243a0c5c18b1349 0x2fc12049a5899e 0x13544a84b21847e) (w 0x4d4018813892a3 0x2c9611282f29647 0x9120c8c1910239 0x1ac1224b2780d2))) (q (q (w 0x1404298851e9653 0x2cb61a982e09657 0x144a55ecabd09e1 0x15cc597c5010a62) (w 0xe6415080ae9663 0xd1405783988543 0x20d415887e89667 0x20dc15887ea966b)) (q (w 0x1354360845a966f 0x29d42f646c181d2 0x7e410086cc9673 0x6a42648abc9677) (w 0xb1c12c871a957b 0x86c10b8b330582 0x1c6e1b2834505de 0x11a20c8c0dd0321)))))) (q (q (q (q (q (w 0x7fc1224aaf955e 0x2cf6161805f1667 0x2cfe2b98a851661 0x2d0610d838105dd) (w 0x2d0e11f8b210595 0x2d160d184cf0375 0xbca5a3c3350f4d 0x28625a4c04d009e)) (q (w 0x6ea50cc8e911e6 0x14720ddc4cf0352 0x1ba44df86f50b42 0x16861d98501139e) (w 0x1ce435e86ed1589 0x17d45a249bf8bc2 0x179224bc4970862 0x3a44f44b458b2e))) (q (q (w 0x2ba5a5c44309aa 0x2d361d0839b06e6 0xbba5a7c3b3137d 0x239a5a8c2f3032a) (w 0x277a5a9c3b1076a 0x13d24efc5350a02 0x11da5aac433035e 0x23cc2f14b578232)) (q (w 0x244e00a891296b3 0x272242ac53510a9 0xafc05749c981d2 0xbba15fc39b073a) (w 0xf321bbc21b06ee 0x15ec45d43cd80a2 0x87c2a9892496b7 0x11dc1f38470924b)))) (q (q (q (w 0x29c60ff8a7087cf 0x11725aec36505dd 0xb1c5934b5f8766 0x19408f8138964f) (w 0x1bbc2f04b618136 0x2d962fa85e296c7 0x163a036c06d03a9 0x2f40384b678ade)) (q (w 0x148431e845c96d3 0x110c1e2847d0766 0xf1c550445d8a02 0x8a231ec69d0802) (w 0x184431e422983ca 0xf3a31ec445088e 0x1441e843cf80a2 0x101e028840687a3))) (q (q (w 0x2742052c09b0149 0x14d44e7437986f2 0x29c61618a70939f 0x40a06cc2d301b1) (w 0x1754561410385aa 0x27fe19a89fe85a7 0x1b2489c0131225 0x2d2449b406d817a)) (q (w 0x1e263a48788926f 0x2c3a059c1a70165 0x11ec4fd4aa18746 0x6ee19d81ba93f7) (w 0x2bfa47ac5f711e9 0x10843354ac3884a 0xd461a88aee8cd7 0x1682577c3a316a5))))) (q (q (q (q (w 0x109c2c5453b8a76 0x16862dd8ad68b17 0x18ba48bc5a9122d 0xe8c38f45a98b52) (w 0x36607280d88c5f 0x23d20ddc5f90375 0xe9c2d0471f8672 0x16a602385a88b43)) (q (w 0x281247ac0650265 0xa5c1c34ad783ee 0xa5e5a882ef03ce 0xe7414880bf1465) (w 0x2c621c3c04b0742 0x2d3a519c8e911e6 0x25c3844aff8afe 0x15fc0f786708e13))) (q (q (w 0x2c662638460961f 0x2d3e1d9848f1629 0x122c52c4b538a8e 0x14cc2e84a59898e) (w 0x136e26d84fa96d7 0x136a5b6c36b0641 0x2d341ce8963018e 0x136e3a988030392)) (q (w 0x384401c1e913e9 0x1bb44f68b4d8a26 0x176c2d887390d7a 0x131c2458af314b2) (w 0x24c45a68a3296df 0x2dbc2d685d10e46 0x2d3624584c715e6 0x2d3440484db1025)))) (q (q (q (w 0x235440685ef0ae6 0x201440788111016 0x2356519872289b7 0x25c2425c0e51095) (w 0x17720a9c34b02a6 0x15cc28c49718b5a 0x22dc2a58872969b 0x15142a8886e96df)) (q (w 0xd2c4c44b6f96de 0xa44397838896e3 0x2dd60a9801896e7 0x21e0a980870031) (w 0x232a5bbc2fd0f81 0x22e45bcc8c50ae6 0x2df60f4851296f7 0x2dfe13e82770ace))) (q (q (w 0x4c50382c312d5 0x2b5e10c8ad692d7 0x5f25c0c4790275 0xd9c4c44b838836) (w 0xd9e1a58013015e 0x95c1a5872f0741 0xbba1b3c3670026 0x7ec0f34b85844a)) (q (w 0x26225c3c257044a 0xd9c04e809b0712 0xb325c4c34b170e 0x7ec13b81e7051e) (w 0x21c12b834b1712 0x1e02166c36715ae 0x106c0bf80f9060a 0x2e2e0708a329713))))))) (q (q (q (q (q (q (w 0x9dc0618b890031 0x54c0438b8703f6 0x95c1a5832112ee 0xee45a641538026) (w 0x54a5c4c54503e2 0x7ec13f82cd05f2 0x54e1a58257010e 0x2c7411587310fb9)) (q (w 0xb360fd825703ce 0x2dca5c6c0f905c1 0x29dc1908291168a 0x95c04381fb04ee) (w 0x8bc53bc34b0026 0xb3650382cc968b 0x25ac13f814b1705 0xb3449c8a7703ee))) (q (q (w 0x95c0438b4516e2 0xb365ba834b0026 0x1cbc13b81e10541 0x95c1a580870026) (w 0xa8452b83688543 0xb343978b6d0b2a 0xb361a5801304ae 0x2332150c3650541)) (q (w 0x1cbe3ee8845060e 0x25ac39885950542 0x21c12b82cd064a 0x29bc46240878696) (w 0x54c3c242a18fae 0x2afc0fd82e101f2 0x21c5c383670696 0x1f0417e87d882a7)))) (q (q (q (w 0xd9c56b81530f8a 0x29a043c087170e 0xafa0a9cb5106ee 0xafe1a28ae706d2) (w 0xb3621585e51119 0xe7215ac2b50721 0x7f4170432586ca 0xd9e08b8476868b)) (q (w 0x184a1b4c0e1127d 0x43c1794377835e 0x165607c89f48857 0x1164398c98b0bb5) (w 0xe62446c3b30ae6 0x15ec2ee493f8382 0x281e1e2846492d7 0x1e003865903e9))) (q (q (w 0x17bc2b9854114b1 0x196621b8a9083eb 0x269a356c6950d59 0x144a52bc5770a8a) (w 0x16bc52b4a778a8a 0x304063824294af 0x1cc63988aba8183 0x29a548c8eb0a21)) (q (w 0xb3449b40a7859a 0x2576166895c926f 0x258a4acc2cd12b1 0xb344bb4963859a) (w 0x289e1668a2692ef 0x1d8249cc2cd1271 0xb3400c4761859a 0x277616689dc8033))))) (q (q (q (q (w 0x3a00bc2cd002d 0xb344d0400f859a 0x142616685089343 0x2ba514c2cd1451) (w 0xb3451040af859a 0xd4616683509443 0x1c6a49ac2cd1269 0xb341b6471b859a)) (q (w 0x62e166818a86db 0xe1a515c2cd1455 0xb340434387859a 0x54e1668152810f) (w 0x139a15fc2cd057d 0x75c00d42cd8dba 0xbc40c883229577 0x275630089d4957f))) (q (q (w 0x1cc21a8c3511451 0x1f5a398c4c70bea 0x2312514c7cb0a9a 0x28c25a2c5130a8a) (w 0x2dec2f04a31893a 0x15044374b718e72 0x151c4394b738a9a 0x28f25b9cb73116e)) (q (w 0x17244604b758b0e 0x17144504b83914a 0x2d72450cb830b86 0x233238dc71b009e) (w 0x17dc4624b8393a2 0x14b42038528970f 0x126e249849a971f 0x21721f3c3e7079d)))) (q (q (q (w 0x11625c8c5af0a96 0x2e4e2d883b30912 0x17725cac5431291 0x6fc09d4acf959e) (w 0x2e6603380a6972f 0x29a5cbc067172d 0xbbc17882270226 0x25725cdcb49144e)) (q (w 0x29925cecb49144e 0x14aa5cfc0a7144e 0x28244134ba1844a 0xb0c4b986fc9747) (w 0x164c5c7497394e2 0x3dc07886fc974b 0x29a5d3c1bf0266 0x1940534ba9837e))) (q (q (w 0x2eae09a813b022a 0x2e5200bc0170dfd 0x45c4af4b958ae6 0x72c0dc80a6975b) (w 0x2ec65c286fc975f 0x90a5d9c3711379 0x255a1b6c21f06da 0x89c49e49578226)) (q (w 0x17f4463493d975e 0x17fc4584bb58be6 0x6400b4bb78be6 0x264c02b400f801e) (w 0x26a45ce401787c6 0xf41f843e386e2 0x7e414b49a98066 0x4642384297843e)))))) (q (q (q (q (q (w 0x7e410086fc88e3 0x4bc0df89369773 0x3cc07d86fc9777 0xce0198070977b) (w 0x1c604d818f0266 0x24c44748a4d1381 0x108c42c4bbf8766 0x2f0619482e090b3)) (q (w 0x26960d4833b1349 0x2f0e07980fb0dc9 0x2e3a5e2c5490ba1 0xbcc17781170b32) (w 0x29a2ccc72f043e 0x28e6008814f1472 0x8a25ccc04b1731 0x8a619082ef052a))) (q (q (w 0x2ea214ac86105e5 0x6fc09941b38366 0x3ec36c486180ca 0x3ec36d4ba981e6) (w 0x80436c4bc781e6 0x80436d4bc983f2 0x23a452f4bcb83f2 0x1b9252fc45b0482)) (q (w 0x4225e6c1f90402 0x1c1a5e7c6070cba 0x8043834bd181f6 0xf3c23b4bd383f2) (w 0x29a5eac1170942 0x7dc11e82bb0586 0x2f5e381858e83ef 0x14bc5ecc7350bbd)))) (q (q (q (w 0x15cc5ac4bdb8bae 0x232445e872316b3 0x22f25eec52f0ba2 0xfc41d78a1b16d6) (w 0x314467833b17ba 0x13241e88479126e 0x226c0358bbb0f7a 0x2f5446685ff094a)) (q (w 0x1cbc2cc88c3108a 0x129403581331166 0x2dae397859917aa 0x17443918b591191) (w 0x233c45e84c70a66 0x43c59d82e10652 0x17fc44d847916d6 0x166446188451166))) (q (q (w 0x297a5acc72f119a 0x1ef436684c9042e 0x3cc07c80fb1676 0x226c2218b5901c2) (w 0x23342ff84a500d6 0x2f5445488b308f2 0x16662cc872f108a 0x4dc09a80bd126d)) (q (w 0x2b225acc11714bf 0x1fd25b5c5010a6e 0x3ec1d64bd5868e 0x2f86025813697bf) (w 0x2f8e079810f026d 0x2f7a5e8c8e117a1 0x45c5ac89cd11c2 0x120c23d889697bf))))) (q (q (q (q (w 0x2f9e08786cc97cb 0x86c11e893905dd 0x2c2459d81bf014e 0x3e43bc8be30276) (w 0x3bc320864497d3 0x61c066802b008a 0x11a4232845b08b2 0x1c8439186c511d2)) (q (w 0x110c29f83c50ba2 0xbcc14b8be6819b 0x54e461821f02a6 0x1940358879019a) (w 0x22a42638be900c2 0x57c07c8b59119e 0x17fc3bc82e30242 0x912066c48b108a))) (q (q (w 0xca406188cf17ba 0x4ec58482e103aa 0x132424588450bfe 0x22cc46680cd0f7a) (w 0x1cbc2cc8be31676 0x1c8c4bc8240852f 0x116c36688e9042e 0x110c14b80e101f6)) (q (w 0x21142ff8bdf1152 0x3343de84c90916 0x2f8c59d88b3119a 0x290214bc72f0b32) (w 0xf1422d8a1501c2 0x23a451288a90886 0x174439087230d8a 0x21e40a9848b0a7e)))) (q (q (q (w 0x184032806b00da 0x3343de84c9052e 0x166446685ff0e5e 0x226c42288b30ef2) (w 0x3361dc851480db 0x54e35f85b51521 0xa5e306864301dd 0x11640f581f1088e)) (q (w 0xecc4748bbf1382 0xbe4183880e83d7 0x1fec18088408b33 0x6841bb45998b32) (w 0x3360f880cc86ef 0x7c620a803d07e5 0x7aa306c1fb12b5 0x3ec53f41eb8a96))) (q (q (w 0x190e0c981588c83 0x1f82322c48913a9 0xc9a3bcc7f5065e 0x1be2321c3210c86) (w 0x1f3237cc1f90402 0x1f362a185770862 0x29a4adc1fd1719 0x25e607c8b971612)) (q (w 0x1b324e0c5470ab5 0x1fda520c0f301f6 0xcec19c87bd12b6 0x29fe2b988c892b7) (w 0x1b4548c2fd1025 0x3e4596406d908a 0x1b603688cc965b 0x2e3624c8a3f0f19))))))))) (q (q (q (q (q (q (q (q (w 0x147a312c6250d69 0x80437f4b97850e 0x19fc2004bbf83f2 0xe8c28b885297bb) (w 0x7e400d45178752 0x91c1364bdf8402 0x2fa607e870097cf 0x1e2a5f5c34905c1)) (q (w 0x14cc2a38795124a 0x2fb604388468f2b 0x1ee23cac7950f25 0x1ee25f6c7f317da) (w 0xc1c3cc4847908e 0xc244654bef860a 0x2fa43dd4bf18f36 0x2fce2b6851297d3))) (q (q (w 0x1bf25fac1ab0c61 0x1fcc10181fb1216 0x794202815897ef 0xbbc19183210226) (w 0xb8407c80fb05e2 0x1a0a0f2c90b05da 0xbb63df820303f6 0x7f40fc82010b21)) (q (w 0x11fc22d42ed85da 0x15ec3db44058886 0x140429b89a68b23 0x1f0c1a4879e97f3) (w 0x2ff65dc87d897f7 0x177a22ec53508b9 0x11f45034bff8982 0xea428e4c018886)))) (q (q (q (w 0x123c2e84c03874a 0x301e0fe8b2c980b 0xad2604c7b50fde 0x273443542b5834a) (w 0xabc1c84c0b879e 0x11620d2c337034a 0x1c02606c4d3076e 0x2a145a64c0f83f2)) (q (w 0x1bf2542c3b30ae6 0x1cb2101c20303f6 0xac457449db93b6 0x304e032813a9823) (w 0x2ddc60ac5990fb1 0xbf44084b778b32 0x306617e8806982f 0x306e40082fd10e9))) (q (q (w 0x117a60ec1150271 0xe2c5bb4b139626 0x1af43768b1496ef 0x15cc1d985dd0e72) (w 0x2a162a18a84983f 0x30861d183a90a21 0x2fa63dd80f517d1 0x2fd24e1c47d1385)) (q (w 0x3ac5564bf5833e 0x150c58a851101ca 0x176a072c4910766 0xbb2075c4d10afa) (w 0xb822bec1e51216 0x7f41a38ad7177a 0x1fcc5f683449847 0x28525f6c7b90692))))) (q (q (q (q (w 0xaec0534c258202 0x3ec0798700984f 0x7f45ea8ad705c2 0x1e40b94ad78fea) (w 0x46c053417389a6 0x16ec22f411b809a 0x30a6032823c97ab 0x14bc45a86ab16e5)) (q (w 0x30ae1a683448d57 0x23d25c6c4eb1719 0xd3c26d4c2d8396 0x18361a3860c89b7) (w 0x21624efc5c913bd 0x172460048598092 0x11762e4845c9803 0x7da4f7c4a113dd))) (q (q (w 0x65403841f78026 0x28e61a58a3880e3 0x2ab24d2c5f91349 0xca44ad43a98752) (w 0x29662f88a5892b7 0x27ba31ec5b10c79 0x110c31e49ef8aa6 0xedc2ba8b128c7b)) (q (w 0x185e22286168aeb 0x124444684d101c9 0x2fdc0f240e58ae6 0x1c2a556c7f3068e) (w 0x11c2904b138cc6 0x80460740498092 0xf601e83aa97ef 0x2e460f488eb1721)))) (q (q (q (w 0x2982607c5070a39 0x1002617c4c1088a 0x1e822b8c5830ae2 0x1fc2618c349068e) (w 0x1bf2619c01b03f6 0x2437f4c35842e 0x18fc0774c378022 0x151c24285d081df)) (q (w 0x5940b0845a8c7f 0x260619c898082cb 0xea428a47798ef2 0x30ee01083bc9873) (w 0x24525ffc5d517fd 0x185a61ecc2f081e 0x1f6230bc5d50982 0x260c4274bed97da))) (q (q (w 0x160e2c185e29307 0x30fe18482fb101d 0xbba620c3490f71 0x3106620832115aa) (w 0x9bc136802500f5 0x13442088458804b 0x160e26885829887 0x311642687631229)) (q (w 0x2ff4489884705c1 0x2c0c61e48478fb2 0x2c0e2eb824d0496 0x2c0c1378c430049) (w 0x19cc0d58bf50c52 0x177439c86bd0e7e 0xb820d5c5d7065e 0x1f6442381fd01ea)))))) (q (q (q (q (q (w 0x2332314c35302be 0x2bac43f48479222 0xc2442344238846 0x2bae43f8c44908f) (w 0x9ea581c4c902dd 0x111422d4bf58102 0xa6614c8596987b 0x310e39486571821)) (q (w 0x17cc5c34c458a82 0x124c24688ae970f 0x2fb612f8bec988f 0x1f92624c37b05dd) (w 0x63c1c247e58a7a 0xf9e1f38476831f 0x312e1d7852f07e1 0xc5a626c6eb139d))) (q (q (w 0x3a44a84c4f83b2 0x27c42da8c1e92a3 0x28524f8c5730a86 0x1aa408286990792) (w 0x146c2cb4c518752 0x26fc22980e48b2f 0x1bb435e8c1f05a6 0x150c1d9864f0e72)) (q (w 0x230451888750922 0xdec41385d70b2e 0x1dbc45c85e90bca 0x2dec5c3885b110a) (w 0x1f645a088c51196 0x229461f83050612 0x25ec31540e58612 0x9241dc8025062e)))) (q (q (q (w 0x1af40d58929081e 0x67c091867b0ce6 0x1c7c399873f0e72 0x209c05485d70c9e) (w 0xac42f4837b144e 0x1b043dc86290fe6 0x39423184430902 0x2d2418288470242)) (q (w 0x22143b788b9187e 0x232c5bd8b8710b6 0x2caa012c309118a 0xbac46083e71142) (w 0x8f41228207043e 0x17a40fe8a2700d2 0xac42d188750fe6 0xe444b089d50546))) (q (q (w 0x1cf437a868b0dc6 0x131c5b287330e7e 0x9462388af035a 0x1f645c38b7b118a) (w 0x30fc5a488cb1172 0x9642383050612 0x94072c3091199 0x17c0ff803e804b)) (q (w 0x176c2da8a7680bf 0x67e0f18b388247 0x231a0d5c2a70875 0x11dc3b241e38562) (w 0xcbc3d2440f80a2 0xe0417b44538676 0x20c05342f78436 0x2fb4620447791ee))))) (q (q (q (q (w 0xcbc5f8449186f6 0x2e8a248c491104e 0xc2461f8491065a 0x3940128121060a) (w 0x30445ad85a6804b 0xf6c21d44918562 0x1aa42ea841287b7 0x2c84613823e8827)) (q (w 0x18a60ff8bf48b47 0x209a315c5731125 0xe9c23448478bae 0x1c242c748c1874a) (w 0x14fc2904709884e 0x1b247bc5c5078a 0xbba494c1cd175e 0x291452941e183c2))) (q (q (w 0xc1c3be497b8bde 0xc2c3c249d58612 0x4724eac9d50f8a 0x175c59f411d831a) (w 0x178c2eb8b049463 0x17444718a458bbe 0x2c5c58387ee960b 0x1f8c1998814962f)) (q (w 0xc823bcc7791086 0xd4c559419f833e 0x1fec18087c49567 0x202417e88389673) (w 0x2e8e10e8ba496b7 0x2f825d2c5590a55 0x15fc4d74be1809a 0x20542bf88e497db)))) (q (q (q (w 0x2fd641d88430fc6 0x30b260fc2fd0f01 0x309e0058037023e 0x2f62616c21703ed) (w 0x2b22620c4cf0be2 0x41c42c4c538a96 0x270a083c46708ca 0x3cc09944659282)) (q (w 0x210262ac10d1283 0x1a542744c5793aa 0x2d3262cc05b0d1e 0x16246074b4d8a82) (w 0x316e31085d0981f 0x317619082990bcd 0x29ca62fc51b15c5 0xfc2539c8e911e6))) (q (q (w 0x49c02983f708da 0x1a4c35843f78202 0x14cc21d83bd08db 0xfdc50e883d12f6) (w 0x14bc1ef87fb1062 0x21042e8830313aa 0x10b4391864b0242 0x16c44a888370816)) (q (w 0x13d405583af10ca 0x5d40138a730dbe 0x27ac2ef873f0ca6 0x123426a84610346) (w 0x15ec1ed402781d2 0x35403e812708d2 0x1b4c0a484e70002 0x1a9c31686510d5e))))))) (q (q (q (q (q (q (w 0x16b42db85d30802 0x177c0c280ab081a 0x5d447f8bff0bc6 0x1af432987391606) (w 0x13d447d80270d86 0x29cc363864b0dbe 0x13540748833105a 0x176a000c1a3091a)) (q (w 0x178a013c5d30ada 0x176a03ec57b067a 0x1bbc5b540d59292 0x6161a487a68293) (w 0xef63d383350001 0x14621edc5d70c71 0xfde2c082730822 0x2d8a206c6eb0a21))) (q (q (w 0x177e62984118afe 0xe841cd81cb1485 0x10462088b6a8ca3 0x1f241ec3711215) (w 0x11ca4f5c4cf0bea 0x140462844738222 0x2c0e23f85c50a06 0x2c1c2c18bff0d51)) (q (w 0x1ac2a982408b07 0x2ffe579851296c7 0x210c41f85731075 0x1afc5c88b2c98a3) (w 0x7ac3918bc51726 0x122c2f8815f0242 0x8bc4ea41eb898e 0xedc5ee833e9723)))) (q (q (q (w 0x23cc22c8ac90bc6 0x2f1439188e91262 0x16b42db85d30baa 0x27da5c9c54915e6) (w 0x2e4c2ed87390dda 0x20cc416830f0692 0x2bcc5c880f902be 0x122c62885f10a92)) (q (w 0x20ce4218835098e 0x2b1c5ac84a11061 0x171435e86ed106e 0x176c52c87390b32) (w 0x152441988150bae 0x20d4263848b0be2 0x2e4407c8c511086 0x23cc4d948339076))) (q (q (w 0x150c28849b39262 0x7bc5f649f78ae6 0x193a563c8f31262 0x24042ee4b918bde) (w 0x21845ce49018632 0x30a45ce4861821e 0x2b8c4614b93842e 0x43c14a82f09187)) (q (w 0x3cc51a4295802a 0x12de2bf84b6946b 0x1d1c12c4ae38672 0x29ac4d5832102b2) (w 0x1d1e5328a2b1376 0x13c25eec4d50809 0x92c0ef419d833a 0xe6a104c5050412))))) (q (q (q (q (w 0x119441742bd857a 0x3660a180d888cb 0x1ffa4b5c33312d5 0x12f42ed4bed8af6) (w 0x15cc46a44bd8baa 0x30a61b289ba91ab 0x314e1b28ad50641 0x30ba57dc57b15f5)) (q (w 0xb145214c2f8baa 0x288a630c3a1073a 0x13240ce4a238942 0x252e263894a833b) (w 0x48e39e86f10245 0x27c2631c5d712d5 0x1bbc32749f188fa 0x6600c825c98cb))) (q (q (w 0x1d6c633c54d1809 0x2400884a10db6 0x17bc3b64c698026 0x1d4e5a4875298d7) (w 0x1db25a4c4d517b1 0x1c1a636c7690a82 0x4e40e786db0916 0x4418188d30e8a)) (q (w 0x12c0098009009a 0x31be23c875305c6 0x1d4a23ac40508e9 0x23a423a48d191a2) (w 0x11d6028804d0e46 0x1744297841516e5 0x38436884c908ea 0x234409c8be10382)))) (q (q (q (w 0x171c028804b009a 0x1b6c3838c6f0ea6 0x14600980110012 0x14423ac303186d) (w 0x1b42028c7530026 0xd3c40b877513fe 0x4c00480110682 0x245e2bb8916902f)) (q (w 0x15dc26683a90a25 0x1c8c498875d0082 0x1063b6872b0dc6 0x1d7600984750ea5) (w 0x12c02680f90265 0x1b443ae8be18382 0x234c00480110026 0x96261bc75305c6))) (q (q (w 0x1d2c40b8b6d1242 0x1d4c027804b0602 0x4c00480110e0e 0x27c04c80a10eaa) (w 0x1b6c61b88ff0d9a 0x1d5600980110012 0x110c3b28c690ed9 0x171c35e890708b2)) (q (w 0x1d740288c6f0ea6 0x1b6c3838c370992 0x1db600980110012 0x1db439c87550ee9) (w 0x1d563a982e311a6 0x12843ad83b30ed1 0x4c00480110db6 0x7a446e80408eb7)))))) (q (q (q (q (q (w 0x1da409982e1032e 0x101407080e70056 0x1b8c40b875b0eca 0x1cac3a788e911e6) (w 0x1d2c2e889210e46 0x1d54468830118da 0x1d7436d8c370992 0x134008870700a2)) (q (w 0x13c02580130012 0x10663787530b8e 0x1dd2027c3030ea5 0x13409980e117ba) (w 0x1d1402081cf0096 0x31b42e84041809e 0x12e63787530b8e 0x1043688be108e9))) (q (q (w 0x44025872311d2 0x23443a980130012 0x24026840e8013 0x264050809f123a) (w 0x462608c3c8013 0x1dc40048c6b0ee9 0x4e0a984588013 0x12242fa84c7111a)) (q (w 0x146c1e740418766 0x13628d85548097 0xf42027c51b0aad 0x146c45a40518a36) (w 0x27e29588c28133 0x230a050c5291185 0x146c11541538a5a 0x8b628d822c8457)))) (q (q (q (w 0x230a1e7c5531185 0x164c461421f843e 0x103e29188c287a3 0x230a1e5c3cb1185) (w 0x8644614225844a 0x11d629288c28433 0x230a10ec21d1185 0x88c4614227844e)) (q (w 0x12264a688c28447 0x230a291c99f1185 0x2aac4614525941a 0x14ae4d088c28a53) (w 0x230a296c9551185 0x261c46145278a4e 0x155649288c28aa7 0x230a2abcb851185))) (q (q (w 0x28744614593971e 0xdb61b688c28e8b 0x230a3a5c9ef1185 0x2ec4461474f9742) (w 0x1d5649e88c28ea7 0x230a3adc51b1141 0x2c94461475d9736 0x8a628d82288ecb)) (q (w 0x230a3b4c51b1815 0x308c461476d93b2 0x1dd656b88c28ee3 0x230a1f3c51b07cd) (w 0x2e94461481796c6 0x22d628d8c5c9143 0xa62461cba31185 0x146c14a42998a36))))) (q (q (q (q (w 0xa4e28d8292852b 0x35228dc5ef18cd 0x15cc02085b70b76 0x131c2fa85430766) (w 0x35631588948083 0x29a315c92d107d 0x2452140a78012 0x1a9600486a491a3)) (q (w 0x258a469c00912b9 0x244bb491d8012 0x24f60048a26924b 0x1d8249cc0091271) (w 0x244a347618012 0xeae00483aa928f 0x55a4a6c00913b9 0x2429541578012))) (q (q (w 0x142600485088a57 0x2882057c009015d 0x2449a49558012 0x62e004818a926b) (w 0xafa4aec0091455 0x241b642bf8012 0x1d56004875486db 0x2eba4b1c0091755)) (q (w 0x245cf49778012 0x25e60048978930f 0x11da2d1c0090b45 0x2432844778012) (w 0xf6004803c8ca3 0x24a20d9c0090365 0x243a349298012 0xd4600483508e8f)))) (q (q (q (w 0x190a004c00918c1 0x190e00a8257010e 0x25324cfc2c70191 0x2600486510372) (w 0xa3c0c680c3014d 0x1bd4557418d873a 0x240c46449a18d8a 0x29a4eec80d13b3)) (q (w 0x87c40b49ef843a 0xac44ed85d0941b 0x292444849db8bfa 0xc1c3e94a1d80d6) (w 0x289e1e584729443 0x20ba515c30b0f21 0x135457f4a4383de 0x2abe0ec80069557))) (q (q (w 0x163a164c2c9073d 0x15044564ad78516 0xdb6035836c964b 0x1c8a5b1ca971165) (w 0x22b25c2cbc5158e 0x175c1998b8f8e26 0x235c45583251042 0x1fb44588991069e)) (q (w 0x45c44e85c50716 0x22aa192c8af16c6 0x22742e288d7171e 0xcf44578b63022e) (w 0x1fb445883250f66 0x22bc4ba88b0864b 0xd046298c48971f 0xc942eb88211166)))))))) (q (q (q (q (q (q (q (w 0x282441043259162 0x22c42d685d700da 0xc1c4574b9b864a 0x2e7e3e983251072) (w 0xfbc46b80c51445 0xebc1eb847910da 0x148428885d10786 0x140445785c300ca)) (q (w 0x1bd437689070a66 0x15fc2ee87330e72 0x2e7c10f8b9d1156 0x2edc3f68339040e) (w 0x22bc45883251072 0x235c2e843d79736 0x14bc4b58739120e 0x1fb45e98b21115a))) (q (q (w 0x22c41928839176e 0x3124410810f1736 0x22742e282ef127a 0x22bc1eb82f3022e) (w 0x22bc19288391442 0xa3446f43259166 0x26442ca8b6d0732 0x20843d9883906d6)) (q (w 0xca4199833d12fe 0xa3645987ed1162 0x178c1ebc4d51121 0xc043e948df9162) (w 0x25fe45783251012 0x22c445789750bc5 0x2e6e1a086509443 0x2e7e457832516b5)))) (q (q (q (w 0x236a5d0c1cb1825 0x8f41e78bd30222 0x8744578a1d0486 0xf6e16783da8487) (w 0xd04448882108a2 0x21c428881e905c2 0x25dc4ae82430a02 0x287409b813b1612)) (q (w 0x22bc2e388b108f2 0x90e39c86ed0e66 0x241c12189750ba1 0x20242e388b10e72) (w 0x25fc5cf8b25064a 0x24c45be4243915e 0x1ecc39185b50b2a 0x2e3c46f85d10bba))) (q (q (w 0xc9440485c71162 0x22bc5cf8b25051a 0xf5c3d948db8486 0x11e450e813b1322) (w 0xe2c1218a2111b6 0xa3445788b1173e 0x238c28d424392fe 0xf5e2eb85ef12d6)) (q (w 0x22c4455857f0485 0x262c51042438fda 0x21b452483b308c2 0x1354070828d115e) (w 0x90c44880f90f66 0x236e45887ed0afe 0xdac5b682990bd9 0x175c2e048df8682))))) (q (q (q (q (w 0x114446f8821059e 0x174437685010a22 0xbf441c85c70a82 0x1ce41928809120e) (w 0x135445685ef0bc6 0x22bc14687ed0afe 0x90c07c87b31122 0x205a146c8b31162)) (q (w 0x2f4c14688df8432 0x202446d83010fa6 0x3cc38388af064a 0x90e455824301f6) (w 0x1f4a146c3411041 0x3fc17043258616 0xa3246dc00d002a 0x170c38988db0bae))) (q (q (w 0x20e418587d3079e 0x22c412187910612 0x2954177428d915e 0xc0c404821711c7) (w 0x25ae45782430f22 0x1e444b583091071 0x11ba4b5c8af0486 0x25ac02789758796)) (q (w 0x90c14684790e82 0xcf40af88af115a 0xa3645587ed1162 0x85c593881b05dd) (w 0xc0c18488091072 0x22bc146830b0fa6 0x24d2146c2430f22 0x202441c8741869e)))) (q (q (q (w 0x1e4445783030612 0xa344b5c7b30486 0x22bc1218a2a851b 0xa3614687d312ff) (w 0x1e441468bd30649 0xa3600a88af0486 0xc0c10c88e31011 0x177439c890714a6)) (q (w 0x236c1a088210bae 0x57c19e83091072 0x1fb42bd82430f22 0x2f4c45788b10bde) (w 0x25ac00a897f0fa6 0xa3439b897f0fa6 0xa3645788ad0486 0x1e4401289f51071))) (q (q (w 0x1ecc55388910486 0x2c8440d428d851a 0x14bc29c821f0eda 0x238e52a876c8e6f) (w 0x135436085b717b1 0x238c2e18891188e 0x1f4c40488390e6e 0xcf418583030612)) (q (w 0x15ec1218791051a 0x22bc45685ef0fda 0x2c342e8428d9162 0x173a39bc5ad0b6a) (w 0x177438987390dda 0x15ec45585410e6e 0x22bc45685ef0fda 0x311c14681e91162)))))) (q (q (q (q (q (w 0xc92146c2430f22 0xcf441087b3057e 0x9441c828d0666 0x22bc3f682430f22) (w 0x11b421c42439162 0x2242146c40900b6 0x26dc13d42438486 0xafe08b874484f7)) (q (w 0x17142e3889d1012 0x1945ce43258b86 0x173e087896888db 0x21b23f6c37b1169) (w 0x14bc299854706da 0xb041a6839a86db 0x117c2dd89f6913b 0x2f445ac48b58766))) (q (q (w 0x11e45f188d7022e 0xe8246bc8af143a 0x3cc383821512ee 0xd34615892101f6) (w 0x287446b8b5b0582 0x224246bc8af0486 0x235e45788d7147e 0x47413b874704b9)) (q (w 0xbac07f8399006e 0x3fe10d82c101b6 0x236c615892116c6 0x20e41a681fd02be) (w 0x47612187910612 0xc438380db16c5 0xd3461588db023a 0x90c184883903fa)))) (q (q (q (w 0x476457879102be 0x4744048303115d 0x23ac4fb411d8f22 0x22b2383c6bf0b6a) (w 0x118447487230a36 0x294a471c8b10766 0xf3c45685ef11aa 0x22ac471886d1652)) (q (w 0x7f4070889109aa 0xc945ad82c11856 0x235c12188b1115e 0x7f40f2486d823a) (w 0x22c419483351042 0x2356436811d0486 0x175c41083430ca1 0x22cc1b888d51722))) (q (q (w 0x17bc2e8872311e6 0x90c160836d115a 0xc94458886d11ae 0xd1c170436d823a) (w 0x29cc2eb80e11042 0x174426a872317b2 0x194122852f1122 0x2edc0fe8b9d0586)) (q (w 0x90c41c806d0676 0xc94458886d11ae 0xdb4455406d823a 0x2e72036c8af00da) (w 0xaec053411d8586 0x301c12142bb8586 0x24d2192c06d0f66 0xc24404883906a6))))) (q (q (q (q (w 0xc943c888af0606 0x1b6121806d0f66 0xe840e5881b0735 0xc9641c8243069a) (w 0x25340dc836f0739 0x20e4404834d064a 0xc2c18383010f22 0x1b43e98243115e)) (q (w 0x261a1800880db 0x281a121cb351129 0x12545294325890a 0x317c445436d8bf6) (w 0x131c2f88aa48ca3 0x27e1e5809e8f23 0x1b20e4c1c900d9 0x70c03641c7838e))) (q (q (w 0x137626e806c8387 0x1b2220c44100d9 0x128c036443f887e 0x127624e806c8947) (w 0x1b224fc49f00d9 0x6f403641cf839e 0x6de0db806c837b 0x1b20e8c1d100d9)) (q (w 0x13fc03641cd839a 0x13de27b806c89ff 0x1b227cc4f900d9 0x13f403644fb89f6) (w 0x75627581d480db 0x12920e9c4eb03a5 0x27449444a589d6 0x13f60e5899e89d7)))) (q (q (q (w 0x1f323d9c4a1144d 0x172450347cd8c02 0x11e0238bce8fa7 0x2fd2104c1ed0411) (w 0x175c48048098ef2 0x48e2b981229043 0x294a083c5cd020d 0x31427b48398bfa)) (q (w 0x404235486d89f2 0x15cc2a085a488d7 0x108644384270842 0x1082213c54118b6) (w 0x222e44385731266 0x11be1e5849d08dd 0x109443f85c50845 0x219a211c88510f6))) (q (q (w 0x11fc2478aeb12ea 0x254049809108f2 0x21ec1fe83fb07f2 0x11bc4334091910a) (w 0x1e442d7888b0766 0x1b8c04884270846 0x150438687170d8a 0x220444185ef0842)) (q (w 0x1944442887b110e 0x2574034823c8123 0x85c4dd8b511036 0x744036409383f2) (w 0x4544ae40958882 0x1ac0e78139073e 0x127c4e643f9893a 0xff60de80a687f7))))))) (q (q (q (q (q (q (w 0x122c2f884c71609 0x178c0f48bc08843 0x131c35d85d08847 0x1f7a212c48b0be2) (w 0x178c070857f1856 0x23cc40584c9084a 0x17c424585d10e46 0xe6a212c4db0f46)) (q (w 0x22fc212442792aa 0xcd43fc44258b86 0xdc41b584db0f46 0x240c212446f8bd2) (w 0xcd45ec442588de 0x1dfc01287e288df 0x640a684768ca3 0xa044dc825302ee))) (q (q (w 0x21c0fd835304f2 0x9407e80f50dfe 0x2fbc3be401981f2 0x5de01280f9029b) (w 0xbf43c083831375 0x640bb82bb0f32 0x3f407a86ff0f3a 0x1e2a00cc0f9004a)) (q (w 0x1e4c6168b4f00d2 0x244c5a8893d0f2a 0x307c3cc82171376 0x177439c86bd0dda) (w 0x943ce87990be6 0x3840a685d7065e 0x3d437f80870f06 0x159c07c802501fa)))) (q (q (q (w 0x1944012879b0032 0xb4003401981f2 0x24c44388b150c6e 0x53628085c311d2) (w 0x2c0c31b80070a25 0x20c41e7809f106e 0x2c545a780eb0772 0x23a449888f30022)) (q (w 0x174439087230d8a 0x124c117882d0eae 0x26d2008c0910bae 0x2f42c284030836) (w 0xaec61684770106 0x1fec3a28b51130e 0x17142e38845106e 0x8640f382530022))) (q (q (w 0x21c40a81fb03ae 0x20fc2a088430bde 0x1c8a008c3531082 0x15040088a53029a) (w 0x8bc0eb882d0eae 0x21c40a85d70926 0x210c420883f0bde 0x3f437280e11076)) (q (w 0x643c2865101ea 0x315c00c8c5101f2 0xfba008c0f90032 0xebc25180198882) (w 0x536202892b0992 0x23ba0bbc0a30f55 0x24426242538122 0x1316048860e88ef))))) (q (q (q (q (w 0x25a307c0910d51 0x24431840978122 0x18d604886348c63 0x1002309c0910c25) (w 0x24435344018122 0x181604886048c6f 0x18ba353c0911505 0x24448a462f8122)) (q (w 0x1aee0488ab88d53 0x2bba2dfc0910b7d 0x24431e470d8122 0xdde04883768c7b) (w 0x30e21d4c0910751 0x24447347178122 0x15c604885708f23 0x160a3cac0911401))) (q (q (w 0x24420945838122 0x110c23e845a8123 0x1a4634880428827 0x5be0a180e302dd) (w 0x12223d5c22705dd 0x274408b85c30942 0x2c8c07983788913 0x27444d8811716b2)) (q (w 0x2c7c2df88bc90cf 0x546431877702a2 0x27d410281eb1179 0x3cc06f815102b6) (w 0x218c3bb822f06f2 0x1d944d885ad0be2 0xdbc5d6848910f2 0x45c2e1889b137a)))) (q (q (q (w 0x5462e288a913a2 0x54407d805d0265 0xc1c422852b0eaa 0x17144e888a9022e) (w 0x546185879d0b86 0x204a0adc9fd0ba1 0x122c44d41eb8602 0x5462f8815102b6)) (q (w 0x226a0adc3071089 0x26f21bcc879091e 0x73c09c80671036 0x22a40ad8489822e) (w 0x11e41bc889b08fe 0x7ac0a8830b0f3a 0x22a424f886682b7 0x298c5e243798b8a))) (q (q (w 0xc1c42281cf06f2 0xc2c3ce88bd02b6 0xdfc2f6415182a2 0xdcc44d415b8576) (w 0xde61cd83a112ee 0x18fa2f6cb5112b9 0x2f2c40b88690b8a 0xbcc4d8810f111e)) (q (w 0x17b441a83090f1a 0xbf440245ed843e 0x219e1bd889a8eab 0x20d243dc9250bd1) (w 0x17a41b5837b0eaa 0x1e3243fc89b112e 0xd4c1a848818606 0x100e201858486a3)))))) (q (q (q (q (q (w 0x1f3c44782bf0f19 0x294c18388fd0612 0xafe17e88050bee 0x2e722c2c4030e29) (w 0x1e3427f87cf039a 0x11e42438997060e 0x220e2cb85e48e2b 0x3cc07d86db044a)) (q (w 0x26c45ac89bd0536 0x2e3427b488588f2 0x11e438a888f110a 0x150417e8805057e) (w 0x106c20b8897112a 0x1ce448388930b0a 0x175c44a85f70bba 0x226c43f881d065e))) (q (q (w 0x20d4181887c882f 0xaf220dc89b082e 0x1e34284897706e6 0x20d41a6889b0836) (w 0x1f3a15ec897082e 0xaf444c4417860e 0x106e2a08892857b 0x126c44789b10f19)) (q (w 0x224c43482bf090a 0x87c5a885a3079e 0x266c44d44f783fa 0x224c53683168b0b) (w 0xa0413e81e9048e 0x2dc48e889a84fb 0x1ce433d86ed04fa 0x20742eb85dd0e66)))) (q (q (q (w 0x22642f7834d10fe 0x9f61ab82bd0836 0x70420dc8811009 0x9f419a87af06a2) (w 0x21fc40e839b0742 0x201213ec899069a 0x25343e783010b0a 0x226a13ec27d0582)) (q (w 0xc0440245858bce 0x9f613e88948b47 0x4dc14c82eb0bcd 0x2f8c36d80fb0c52) (w 0xb0c0328b93047a 0x294c23c889b173a 0x1f3c3c681fd09ee 0xbf440283070612))) (q (q (w 0x1ce448385f3112a 0x20d419785f30bba 0x207444c85d704fa 0x9f644b82bd10fe) (w 0x7444a6891d0735 0x35413e42bd837a 0x9f649e85e881ab 0x226206ac0d51131)) (q (w 0x13de39188f318c6 0x3543f486298ba2 0x22542fd88930a82 0xe6c06181d28e2b) (w 0x201454f83711336 0x20d438a85c71136 0x2e343c6815f0612 0xdc43d580ae8187))))) (q (q (q (q (w 0x171c44d8805153e 0xc2441a86290b86 0x2e3406187af0f1a 0x22542fd88930a82) (w 0x109a061c0d50fd2 0x1f3c1bc895d06ea 0x2ecc44741d38602 0x241c0e98997100a)) (q (w 0x226c44c8c630e72 0x224c2a080d50fd2 0x74e06188950bf6 0x2f2c17e88611009) (w 0x1ebc20b80f905c2 0x2b3c525871e86f3 0xde40d488990bae 0x20d4121832b1136))) (q (q (w 0x15dc2fd80c303a6 0x224c2a080d50fd2 0x259456740c3912a 0x15dc44c889b0bae) (w 0xcac2fe88930a82 0x223a0e9c0d50fd2 0x90c0e94379937a 0x74e44a80d5106a)) (q (w 0xe6c1ce81bd12b9 0xe740e7878c882f 0x109e20b87cf0616 0x1c560a181450f21) (w 0x109c44d83710b45 0x1c7e1b8889a8b47 0x168e06185a303a5 0x24744ae81d10741)))) (q (q (q (w 0x168c3e7889b06ea 0x30e06181d3084e 0x195426b81b104a5 0x18d4318863701c2) (w 0x93412484791742 0x1e340a081450496 0xc0c41083170e26 0x201405482cf0b8e)) (q (w 0x1d7c4248371123a 0x175c1c583570aee 0x1cfc32987330cf6 0x226444d85ef18c6) (w 0x3543f4834f0f5e 0x310a0e9c329112a 0x8f42c985ed0b0e 0x87c08781171796))) (q (q (w 0x20142fe85410e8a 0x81c590442785fa 0xf541e98855009a 0x16ac0f481f3051a) (w 0x24c432b88710a22 0x1c8439187290dea 0x170c05485410aee 0xb7409d44d78a02)) (q (w 0x109c26b8a5308f2 0x201449e81cd00ca 0x226c184878d05fa 0x74c41a82430bfa) (w 0x225444980d50fd2 0x2e020e9c7cf0186 0x43c36d8a5301f6 0x26ec0e6806509ae)))))))))) (q (q (q (q (q (w 0x1db444d8b9d05e2 0xbf418488050f1a 0x90c44a85fd1126 0x1f3c06a87e9106a) (w 0x10b4036424383a6 0x73c1cf82a313c6 0xc0c389878d08f2 0x17bc2eb85410b8e)) (q (w 0x2b3c2c38584884f 0x226a26bc5ef0a82 0x6f40e880a71682 0x201426b82a3073e) (w 0x90c44c85d7084e 0x3543f4857703a6 0x30c19488951126 0x2f941bc41bd8f9e))) (q (q (w 0x170c31481d3971a 0x150406a87e90eda 0x23845e342438bf6 0x11e45c6811716b2) (w 0xafc38f883486f3 0x241c4cb888f06f2 0x90c44c8c630e72 0x224c2a080d50fd2)) (q (w 0x22540de85fb0f9e 0xb6458882e88487 0xe4c09c813b0202 0x8f215fc357072a) (w 0x4445e5889b15b6 0x4ec09b839712ee 0x21a4447806b05ba 0x11e45c6849517ca)))) (q (q (q (w 0x13dc17e85d1106a 0x17ec12188050b8e 0x3543f487cf037a 0x30c44a88930a82) (w 0xd5c0e9828c837b 0x1c5428c882107ba 0x140c28286ed178a 0x1dc39185bd0b5e)) (q (w 0x2b0439c807900ea 0x318c5878ac71596 0x1ebc44c85d70bde 0x15dc3af8849069e) (w 0xab40f783290a82 0x20d2121c301100a 0x30c0de8243060e 0x225444980d50fd2))) (q (q (w 0x20744338a2e8187 0xdac20b40d58186 0x24b441a41bd8682 0x2944ae42438eaa) (w 0x226a052c39b073a 0x30c40e80d50486 0xed428a40c3912e 0xccc47240d583e6)) (q (w 0xa360e1813a8487 0x29a16ccbe51881 0xa4c2f541c7838e 0x2aac24788cc8527) (w 0x29640e743798a86 0x23345c1852f0276 0x21e40358b290942 0x16543de88c906f2))))) (q (q (q (q (w 0xd0441585d70652 0x30ac3fb857f05c2 0x22f444d8b3b119e 0xe4e31b8bd686f3) (w 0xe5647489311589 0x11541eec1ed0f21 0x1184222844701da 0x109e474893108b2)) (q (w 0x274410f89b11151 0x115646685c30b8a 0x1fdc2eb8aab0f79 0x13de53188ce89af) (w 0x22f42a38455180a 0x20aa2c2c8cd1136 0xd041a7834d09ae 0x135423044d78652))) (q (q (w 0x301c61587bd01c2 0xda428c45a39136 0x168c3fb857f169e 0x22f42a383b309ae) (w 0x135e466889b091e 0x1ef460384b70fed 0x17cc4ad8a1b09aa 0x151c1d984d7108a)) (q (w 0x233444d848f117a 0x1c8c479893111d2 0x130c2698400896f 0xa407384590c22) (w 0x146455885bb0a0a 0x151c1d98511169e 0x12dc4674029891e 0x135446744b78b0a)))) (q (q (w 0xf7226bc89b09a7 0x233a1eec5810ade 0x22f460387f70afe 0x21144ae83788b0b) (w 0x45c088881305fa 0xde625081371612 0x118422180e11152 0x16143de84d708b2)) (w 0x135e03588cd1136 0xde603583791199 0x22a422184d308b1 0x2d1c89b06f2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3894539594333688692896864510648345),(3,163421384845592134983488684036),(4,106115422855321),(7,119860458881048),(8,864777450117832748),(9,2495003807733439070947687925432388),(11,54503702640835042062978554688285376516),(12,65289410742128094764662880),(13,89070240825456),(18,5704785945),(19,14020102025498220863580),(20,59157542131308132142980326755477463046),(23,129659803073003585993244677),(25,900812295524974729),(26,1044943426788049029),(30,108312969625746),(32,4612194980717128228937),(33,9740205152083120300036),(34,10256632915856673923093),(35,163424407381515613989675089924),(36,13208400238713586335751),(37,13423403111),(38,15638003815),(39,15637741671),(40,14362927207),(43,9740061028098951421956),(44,9740205143287027277828),(45,11953868503918762827780),(47,59243748495756043683463301),(54,118761215754336),(55,139649252008001),(56,60453338393663073563123860),(62,114852675792884723244965917),(67,102815948365981),(69,465517444485211665817465389188),(72,8032775076166156768013487738208316),(73,905329640255856803),(74,972888033383817312),(75,1823983139865886726),(76,8121032807),(79,1044953324540182630),(80,130857454321766),(82,869299194305142953),(83,11678236816),(86,111225898279994892218408969),(87,106114550341789),(89,1062181872851422762905601449992),(96,1044950023857815697),(97,84),(100,62870636635070971071570060),(102,107598235323386772274356229),(106,107598235323386771469082629),(108,124824727087445609443172371),(114,17046183961),(117,114852675792889671651598413),(119,14314799515183727394820),(127,2152277834407729357798315585362453725831159957),(129,124825391170226766032961571),(131,56826565858344053000806811550511120400),(132,10846928735012546469922),(133,10256777031044749778962),(141,968374536876777616),(142,9408663733642070401177),(143,963870386419851410),(145,1059715363866708164164033257508),(164,14056981990751726837801),(166,462817419882166361325127264967015151149076),(168,1693493106257633321),(169,130855172620390),(171,986391133604241540),(173,9408911437119402385577),(178,102761941677051503249170459),(183,703177749821822151431014260755),(185,703175634828831635082536239124),(187,97318323159199),(193,106390194929469984315006999),(194,864795044853841948),(197,97318457319579),(198,7121298999747059966103),(199,7084410014100092207265),(200,117658147291287),(204,703177749821822150881258446868),(206,871548476862227118711416021021),(207,9408695264887715496101),(210,96718788228421267281387537),(213,831920189951852135087438422032),(217,95668317429913),(219,88521357631584),(221,37782916796574630708518941),(222,1148524020402298976),(225,88521223381088),(227,783714856452989024),(228,106113677893728),(230,88520954880096),(231,106113677860960),(232,106113677795424),(233,7010586973268402184276),(234,7084274890716363227233),(239,124825206662251983023669283),(240,104465886912675),(241,68174083399725),(242,7010609527556194730137),(245,139650191532073),(248,8560262138234951475336),(250,309521886523486867637536563285),(251,6383334649110935617672),(257,95118829961336),(260,1022569000003632902621381337123),(261,13208332683067693391913),(263,108203030288100962167349295),(264,7379521880032971399269),(265,10847144907794660253730),(268,92919941062758),(270,96218610196582),(271,100616656707686),(273,96218475946086),(274,100616522457190),(275,100617059360870),(276,7010609527556194762855),(277,819750800968704103),(278,100067035111527),(289,14020102025498287628333),(295,2150098839976533167854894152990724),(297,3166831053069703132748883200831401373210902534),(301,102266461061291),(317,71333486338787194642399372),(318,17114259600),(326,7969700589106596216928),(329,140200484675687),(330,824251101054394471),(331,163418362088262686699541282820),(332,16040419431),(336,11275206761),(341,742796666782169733297973993489),(346,792320313167227029816269316113),(348,111225344855152483302383633),(349,97318390276254),(350,9408708775685657993312),(351,421986028052827891150912988506511146147890),(356,77076142299423560250425488),(358,1837520880809984030),(360,14499438109751106387972),(361,38690238323562511285649468),(364,2535603294400404379152103185547293),(374,90719507546152),(378,855784545655709849),(379,1148518522038853782),(402,846787561231138974403494821961),(418,103365704229012),(424,106115154419869),(435,118210789040281),(436,12616769557),(438,13872496541113814622281),(443,15089873537195483340806),(444,9371914373876598120596),(451,869298092914172041),(457,33854018603825024037568558),(458,1032474637598514425730978979908),(468,30529029805961730265759748),(469,108312768168068),(470,109412279795844),(477,1765463836863447070),(478,3894608919883616110626099146743833),(479,13691846853),(480,13691822212),(483,179226167279687),(484,179227241021511),(485,118210990497894),(486,14362935495),(487,128106594902118),(488,140203772993638),(491,309521584181328966144806576173),(493,124826203092707527279206455),(494,2211032737889233837254991509766148),(497,1148524020133863577),(499,128107534270567),(507,7221280614359363798183568682098724),(508,64987179264703142410002528),(509,968382783817982048),(510,869290396399829088),(512,1837526928123854914),(513,1941723),(514,12544330956260780974100),(515,128107467563177),(517,12544182333624384331796),(518,13909331477518141374532),(519,131407277252710),(520,309521885859327508242703425577),(521,12544200349122673844244),(522,8560262138234951237764),(523,869299194304995424),(525,100065759666260),(528,3772954075436121376173690603610172),(529,114853413676165068653035557),(530,5172492344868068224621356430041142),(531,38091568504006427437466809384741607941358917754886),(532,900808995714924616),(533,100616455266451),(540,12396644407632368042000),(541,12396716465226405969936),(542,12396716473473078755344),(543,114912723607648),(544,114912455172192),(548,103367511445551387431854150),(551,14499546213186808733714),(553,837755300987019325),(554,139649319379063),(558,31133566489239492302782484),(562,279804977465557526442846486548),(565,103368729025237493637333062),(566,1148518521636069513),(567,21270183535853054370840062318959091741),(568,118761685704851),(569,972895730300821651),(570,131404995551334),(571,980563363789814059692827574301),(580,65289927264471310797054048),(584,111225898279995991730429997),(587,309519165960682791220285775897),(589,109959283679257),(590,119311441666144),(591,119311441272928),(593,119310501748832),(594,119311374549089),(602,124826092304153396034289690),(603,139649319379017),(606,14020102025498287939675),(610,1783450743219552262),(614,871548477452536439868466921501),(617,139644218548253),(619,841876000919956425972218789956),(621,106115087179830),(622,121509793472608),(623,121510666272797),(627,1576312102422495262),(628,1648378493627318318),(629,1144002826306986102),(635,17046708345),(636,120960775880800),(637,120960239009888),(638,7674714822310257369228),(639,990910679237263456),(644,140200685969568),(645,2150187987981889525463080228667396),(651,195720318050340),(653,113643639274794003492151369),(657,1044943977483411558),(658,1148545460073734246),(659,1071984269093052518),(660,1071984266945257574),(661,869295343665283174),(662,8560113501852780265574),(669,21436195036172093023793642868339974214),(681,118210990096486),(682,968384433085554790),(683,104465886896230),(685,13134581738870691110980),(687,124826092412250233525387314),(690,126941712560545388294848554),(696,15053106174029839482925),(698,7221379652282700511306904238661652),(702,57430913249740346490191912),(705,980563363789814047048443854893),(706,1144007224621998189),(709,153826074712310752356334116195437035700228),(711,1648379043718709294),(712,702630268661768220),(713,1071974370401108070),(714,106113879220377),(715,16040444007),(716,12886392873),(720,59485062437015105915108400262820184068),(721,6896648199536283041585856804061213),(724,4103511359879034376755541690397597659153285136),(735,174245343525658697456788760473825303666694),(736,15532708014095745040434),(743,1148520721598849171),(751,2535603288355037357259617449910313),(769,14351864145614343290884),(770,1751958535203815490),(771,14499438098204019703812),(772,14647012050793696116740),(773,212522434562944746281378621978594027842483066687766532),(774,1062952328209211555),(775,1783483732595408962),(776,15089733908562725355524),(777,1841997538375368710),(778,3252489),(779,15827869416879370706970),(780,3514709),(781,3547417),(784,3088753),(785,3318025),(786,2760969),(789,140200282816576),(790,3350797),(791,37726371519691933227391262780672832271979590500356),(792,1765436344710070278),(793,124826092376219787239112746),(794,1805968741356404742),(795,1769972933713297474),(796,15237560108916392214578),(797,3481929),(798,32702359268957250212457692545293912996525304233988),(799,113643749955258444944171081),(800,103365704097925),(801,981888085410554019),(802,871543943390394555002683662368),(803,3252503),(806,8560194570494699421849),(807,114852675792889672457035836),(808,864785696656367660),(809,3547421),(811,3481969),(812,871548477452536442068228349969),(813,3186983),(815,3252519),(817,3350823),(819,3547433),(820,3219755),(821,2292174757820739162940200003551238),(822,3416365),(823,2535558722512516134796365530431500),(824,2596457951153457424542452978843660),(825,3547437),(826,3383607),(829,3383611),(831,3350845),(832,3350847),(833,756693807639068712),(837,3547457),(838,3187015),(840,207996898847158481117142654980),(841,3252549),(842,3187055),(844,3252551),(845,3285319),(848,3514697),(849,3219805),(850,131403519107230),(851,7971868421699069449160649796501540),(852,262470491963644309505084358662),(853,6752301057431114293353),(854,3006801),(857,3285329),(859,3318111),(861,14610105065593773359110),(862,3449173),(864,2596457946921479298736985873817625),(866,3383639),(868,3449175),(870,139648849559684),(871,89070240825444),(872,729668911339962396),(876,963859390498111574),(877,89070240825428),(881,3514721),(882,864780198695960640),(883,855787295844049043),(885,3088741),(886,3449189),(887,3121509),(890,3383655),(892,819748051988135990),(894,89070240825464),(895,729666712316706840),(896,89070240825468),(899,103065538362170447883739204),(900,33854018603800831694340102),(902,262473817026188621641226010630),(905,309521886523486867637536489532),(906,2150123604822501335320604474130436),(907,59152755433118627688743013153593409540),(908,2596457951153826530584904748990514),(909,869297544702009501),(910,92367366234152),(914,108203214782563847118823462),(915,124826092412248034099478578),(919,17047224488),(920,2535603291982183773509575847911444),(922,14056995511447354933336),(923,316949828990609012000148881444),(928,106115154387101),(930,100616656568422),(931,292674907031528736346559009304136255766668),(933,7933005282983690838118),(935,1044943977483362406),(937,7010586987014646595686),(938,100063678988353),(940,7121298999746791547040),(941,14362271847),(942,1148518520562253926),(944,7121285486199130292377),(946,100616253915238),(947,117659959255191),(948,65289373781062310616023112),(950,104465886945382),(952,6899861499221908586598),(954,6899843476025359777836),(956,105565599924285),(964,415961757322706005379592093700),(968,262470491963644302907209203716),(970,277330608654923735874344075280),(985,968384431072108646),(996,837764099160416317),(998,111225344823623436009480237),(1001,103366958029716727928602697),(1010,13134590743870720811049),(1014,1148521271623344231),(1023,911162558709718157057434427433),(1025,106113409384485),(1028,14020390289413839519808),(1035,7416352317238737576038),(1037,106115691372688),(1040,316950432973696283623354155034),(1047,107598567364772951415431204),(1049,7084256855972928553001),(1052,13872496541113814548545),(1054,1148524020133732499),(1059,102262970998904),(1061,12544200349672429264915),(1063,12752093228),(1064,83570937225257),(1066,108203214751036998446268454),(1068,3763460089245669244944),(1070,107598235323386772274618404),(1072,77075773269958246540673171),(1074,12544222866021097381913),(1078,120960775757920),(1080,13134626775416653520932),(1085,17114292368),(1089,17114185831),(1092,14631403644),(1094,21270183535850635891957489159732084809),(1102,106115624181929),(1104,900828788400898150),(1114,7221379655909810011544118534676500),(1120,12618104419557713666070),(1121,1148535564469084262),(1128,106115691405456),(1129,855784545856987280),(1132,2292179711696774761222180664901661),(1133,846766900839153816),(1134,871548476862213607912668135453),(1135,7416352316139158839398),(1136,100616656674966),(1138,14020102025498287636539),(1140,3416405),(1141,3481957),(1142,2596457948433448315573356393431088),(1144,94569275629715),(1145,3416445),(1146,6235720156976914792593),(1147,108203325431499792375685158),(1148,12544673261168609632338),(1149,871548477895258300936769241117),(1150,113643749955255696165109847),(1151,14020102025496744124445),(1153,17114341559),(1154,113945612425733335698653222),(1155,3449209),(1156,871548476862227118711416299549),(1157,104465886814355),(1158,3121521),(1159,2596457951153051749319410840993824),(1160,2089023),(1161,963870936913961112),(1163,33615965060128384980113481214066568332254124425222),(1164,977391630326628438),(1165,6198831172425498492968),(1166,140200686117008),(1167,92919806328876),(1168,869289847181066376),(1169,102763159216205215224274964),(1170,140200551866512),(1171,114852675792881974466060317),(1173,12544330953511867547668),(1174,17114341563),(1175,102258675392541),(1176,3416421),(1179,100616119697552),(1180,12819243169),(1181,7627067462971090118860004261560356),(1182,140200551833744),(1183,7121298999746992775321),(1184,720660063086338184),(1185,114852675792878126175363117),(1186,316950432383413983513506349088),(1187,70125667436400930001584260),(1188,14056905430107817787460),(1189,114852675792875926682304571),(1190,106114751766686),(1191,15348267596607023546456),(1192,12544348967910376710169),(1193,88521357598816),(1194,140200686002345),(1195,140200014766233),(1196,7121289982101303779472),(1198,106114751733918),(1199,106115422937238),(1200,871547570758171728897123156000),(1201,65289927142860925175013524),(1203,96721112950556404138606640),(1204,140200283398294),(1206,869298094726308013),(1207,869299194305044649),(1208,14020102025499026227260),(1209,52292277445507437858717816),(1210,118761685852262),(1211,106114550341785),(1212,7969898759035676729480),(1213,309521886523464344141237518396),(1214,139650191532057),(1216,102258943959085),(1217,104466155257900),(1218,94905178138069340432818202),(1220,855787295844180131),(1221,3121493),(1222,963870936712544405),(1223,1076487866035806344),(1225,99135754527523827993837585),(1226,103367511432038939215175702),(1227,13872514559910437724247),(1228,911162558709718157058575302673),(1230,1148518520762925084),(1232,8376927351593282970459234346778646),(1233,118761685508249),(1234,37783433305411993647718429),(1235,107598382910851810972770345),(1236,8560226109437932511365),(1237,869298094726373530),(1238,14020102025498287956028),(1239,7708197101385844351988185782779940),(1240,118209782268057),(1241,1032479775680835256241600561188),(1243,12483649703),(1245,104465886945443),(1246,118210252169369),(1247,20771662155537440301522509057554415676),(1248,107598862557726223549145156),(1249,12544240881519320178708),(1250,107598567378292548068286500),(1251,2109620692289638907222691686940680),(1252,102762421346442267177754649),(1253,107598567396306945705582628),(1254,972895730301067417),(1255,13134568225872584286281),(1257,118209782268051),(1258,105564391800953),(1259,2596448046424217520074248543731748),(1260,12953510000),(1261,20106967040385967671505755085683925024),(1262,12952928310),(1263,13208332683068834390054),(1264,2596457948433374528592112544874544),(1266,15532644956004581916740),(1267,14056833363716612964372),(1268,2535603290470436162648534027829268),(1269,14020088508101597437981),(1270,102763306790159455309414420),(1271,761200156850913382),(1272,2596457948433116197610038185394196),(1273,309517654655852345188011106340),(1274,106113879220372),(1275,107599010140682713744089156),(1276,14020102025498287677499),(1277,316950433490362758519331454996),(1279,14020102025497549430813),(1281,8560194570494699421841),(1282,842268249215500451),(1284,17114292407),(1285,864762055344726080),(1286,7416415369282788204646),(1287,911162558709718157058575507504),(1288,13909421561056030588988),(1289,8389500973),(1290,103367511405016791560798230),(1291,12544339963460102824004),(1292,1032480683002335215376782622780),(1293,933445479859504793384852684860),(1295,841830964743511680783120769106),(1297,7933005275836261277832),(1298,118761685704857),(1300,900812292571865128),(1302,963836847422382165),(1304,316950433158348394485227413540),(1305,1032480683002407275170045272084),(1306,824246703007883400),(1307,118761685459091),(1308,463042169349179571497212215443),(1309,117659958976631),(1310,140203705983159),(1312,139648849617045),(1313,107598567364772951415431209),(1314,114854815826874704591552572),(1315,972895730300870809),(1318,59157542089216054855065195877165727765),(1319,106115422715932),(1320,140203706032315),(1321,13872528070709923864664),(1323,13134617770966043172905),(1324,309521886523486864888958820437),(1325,7969898756287098986644),(1326,12751929368),(1327,972878135094853780),(1328,2596457951152867254853227287904276),(1329,139646634795129),(1330,118210252169375),(1331,963853891261898837),(1332,774690062797316140),(1333,118210252169363),(1335,8121032745),(1336,779215655408902277),(1337,1032480683002335215376782557204),(1338,131403183644834),(1339,107598567396306946577735716),(1340,12544222869320035377172),(1341,13134590746069945851940),(1342,12953510008),(1343,139646366228581),(1344,6051198665896525602885),(1346,2596457951153642076651117640908836),(1347,562205623273948927328412147479558953918485),(1348,12544213862120780636180),(1349,871548476862218111511624720416),(1350,14647165196274395291652),(1351,871548476862218113161630056479),(1352,139650191532097),(1353,13134568226422339739683),(1354,119988322832710093093519364),(1355,140200686051478),(1356,140200686051494),(1357,83571206201385),(1358,7261909810680061145035885890830374),(1359,1148524020469522592),(1360,207996898847158477818741964804),(1361,1531274456747122755),(1364,106115556016156),(1365,20771662145633012813227876524625338397),(1366,7010605021755530477612),(1367,163421384956286111873895546884),(1369,8117346603139205333137),(1370,13134563722822712401961),(1371,14056833363716612964420),(1373,80273208115235),(1374,2596388618048038948790389746933780),(1375,7896062250843532353688),(1377,2150175607069896720337866078683142),(1379,1032480683002389265717458739241),(1380,107599010100150317097525289),(1382,124830999246169991707115590),(1383,2596457951153642117196160751337520),(1384,869298644414054428),(1385,7969930299079226622021),(1386,11544125607),(1387,1648379043718709311),(1388,140200484659367),(1390,14056968488198980911154),(1391,102266796204086),(1392,2190757759251544686370865824809028),(1393,7708197101385844333972135791304749),(1394,869298093518225553),(1395,869298093518200977),(1396,911162558709727164258098479149),(1398,534854781217969167059612000392),(1400,59155027327946957275708018381730652258),(1401,316950433453518819314602049624),(1402,14020102025498623565884),(1403,14020102025498287956060),(1404,7708197101385844351988185783042116),(1405,2596457948433226900589728927948841),(1406,869298093987963033),(1407,20771662145633012960815346511126167597),(1408,982944339723124794798035222532),(1411,14020102025498220527661),(1412,972864940955304072),(1413,7969817686545936883848),(1414,13909331477518141374500),(1415,2596457951153199170125421045161996),(1417,3006759),(1418,7221379650771543236786418746949652),(1419,14020300185532300615740),(1420,102763306790159455309299732),(1421,777463219196379063835288641562),(1422,105015105847459),(1423,1144016570403495997),(1424,1044928033423917201),(1428,8560194570494699405465),(1429,108203214796077944535818278),(1430,95118762942617),(1431,13134590746619634556964),(1432,13134644792563942072356),(1433,8560081978854747472005),(1435,7896071249241727221809),(1436,864791195288543296),(1437,139649319477394),(1438,1044930232648343685),(1439,316950433490434824910536146980),(1440,140200014897321),(1441,70124781871093701105991844),(1442,107598825650723978511458340),(1443,7084252354570109820987),(1444,21270183535853054370840060119734517789),(1445,2535603290470288584192343247396889),(1446,107599010176718108034105380),(1447,7221379654700699738004498948890644),(1448,12282282143),(1449,881516071130456509336536031252),(1450,871548476862218111511356252177),(1451,118210789040275),(1452,972895729294188692),(1454,106115422937254),(1455,102762421305909871135760404),(1456,534854781218009700555769921681),(1458,114852565058374337016070204),(1459,110620845065370569225388077),(1460,900812295256481924),(1461,13134644787066249257001),(1463,13422633001),(1464,15495828038947707781180),(1465,13422764137),(1466,140200283398255),(1467,12215189569),(1468,8053956709),(1469,983149),(1471,7221003337553885376090680167538786),(1474,21270183533376267081382243733627838505),(1475,8658067521),(1476,107599010140682712871411717),(1477,1032487029973717286405496569941),(1478,83571004678233),(1480,114852565098913881561800764),(1481,77075773301490041740353689),(1482,115154796513274146086002756),(1483,886400735498763035597200678959),(1484,905319193217540233),(1485,106115422879897),(1486,1148518521636069520),(1491,48967288661164842466476152),(1492,963859390968012886),(1497,1148536115432972441),(1498,8658034753),(1500,92919806705784),(1501,977381735259152537),(1502,89070710726776),(1503,761199056936648728),(1505,864780199165861952),(1506,113643749955258444944179241),(1508,963863240063991894),(1510,864784048261840960),(1514,12544231877068844466196),(1516,2596457951153937301127937294794812),(1517,4726118388084292772628422617169979),(1518,102763306898245296610058260),(1519,92919806705776),(1521,972878135094829192),(1522,6510288983),(1523,90675745743992145096056868),(1524,89070442086428),(1525,102815344337044),(1526,911162559152462532824600518697),(1527,10201079849),(1528,10201563201),(1529,107599010113662765448839204),(1531,92919806705788),(1532,13134568225872583958569),(1533,851272692442398748),(1534,90719508168744),(1535,59153242270379607570387240501977481252),(1536,12618036868861838139465),(1537,13208400242012188368963),(1538,113643749955258445145481289),(1539,95119098486937),(1540,761192456376385564),(1542,102762421305909871135793181),(1543,108203214796076295335501894),(1544,911162558709727164258098618413),(1546,105565331456120),(1547,100063880618049),(1548,963870383936290881),(1549,109963377180737),(1550,7969961801734012739720),(1551,819738703185846296),(1552,1603340847951945795),(1554,103368729025234195102474310),(1555,4340913555048982131126227610738821),(1556,869297544702009507),(1557,106114483298452),(1558,6752287546632903573640),(1559,38690238323562511285583892),(1560,103916398542876),(1561,743174211724247084),(1562,6752269531133741400184),(1565,11953940561512800755721),(1566,12544200351321898524692),(1567,12214345753),(1568,2535603294400404379152103252656157),(1570,933445479712025428483052675117),(1572,140200283398310),(1573,7674750867049053757509),(1574,13909331476968385454153),(1575,777463219196383572383053946915),(1578,720663361822548104),(1579,105564391800896),(1580,2251609940124371713167009396408324),(1583,2089063),(1585,14020102025498623172653),(1586,107901352330105554702475324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189387,get4 s2189387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c07084d308c1 0x168e25b88791136 0x16542968a911089 0x146428081e9079e) (w 0x1ac46688bd0a22 0x2cec62a895c8bdb 0xd3c4fa81c115fa 0x17cc467462981f2)) (q (w 0x1c8c2e88629108a 0x168c3de85ed1262 0x1ac22a88cd09ae 0x232226bc4b710f2) (w 0x168e45e88cd0a82 0x7a45f544d789ae 0x29642eb87371056 0x3e42c288cf0be2))) (q (q (w 0x1154466889b117a 0x108e2118bfe8b0b 0x1c8c49888f314fe 0x22f42f889970bdb) (w 0x16143de84c9119a 0x13ac49b46299136 0x38431488ce8e3f 0x16143de84c9080a)) (q (w 0x128c25088a90b46 0x12dc43c88cd1136 0x288c08b871e8c53 0x75c22387908e3f) (w 0x3845208c3d08b6 0x1fda3afc8630eee 0x13ac2bf81d51856 0x1d7c584813b0846)))) (q (q (q (w 0x1c8c49888f3004e 0x132446785f10ba2 0x115446685850f7a 0x135c1dc83b700d6) (w 0x18a42d1889b117a 0x17420eac4b710f2 0x115446688bd0bda 0x1d2a275c5a3119e)) (q (w 0x75c28188a90c7a 0x29043af840508b6 0x1c8437a84eb01c2 0x233443187770ba2) (w 0x22f41dc83b708aa 0xebc46485a31136 0x135e25b887909ae 0xa32275c4f71199))) (q (q (w 0x134c26b428d81f2 0x754275828d0f7a 0x21e4035889b0c52 0x13ac2e841d5896e) (w 0x1c8c22a88cd0b46 0x2b4a0eac1d511d2 0x14441e184d38882 0x8542808521014e)) (q (w 0x2ca411e83cf040e 0x73c09c811512ba 0x1c7c40982fd108a 0xde40798a411676) (w 0x1ccc39c86f50dda 0x122c0358455117a 0x12dc43c84790b46 0x226c0ea847f1152))))) (q (q (q (q (w 0x100c3064379919a 0x30ac1608a410c86 0xcec19e88450fee 0x23fc2f1882b0652) (w 0xa343de84d506f2 0x75423c88cd0916 0x226c25b887900d6 0x13ac46788bd14fe)) (q (w 0x10b42cd8af083ab 0x156c2cd8708851b 0x264c1f081870512 0x28544ef851d139e) (w 0x1bd449886a11802 0x1c84391872b0d8a 0xde61e285010766 0x23a42a085731629))) (q (q (w 0x25f446644559262 0x27a225bc1d50f3a 0x124c2b987130b62 0x226c45e80e109aa) (w 0x135e0ea879d1856 0x50c126870d10f1 0xc5c2888555028a 0x16bc0f688a91636)) (q (w 0x1c4c49d88fd0b66 0x1db445e83570a82 0x15ec25b877714a6 0x241c37687330cf6) (w 0x135c3fb8c630e72 0x226a26bc5ef0bae 0x7543ce84d70926 0x1ef44158b1f1192)))) (q (q (q (w 0xb8226bc845119a 0x2cec3668747006e 0x86c4af819101ba 0x7544d58c2905de) (w 0x135c25b83650682 0x21143a08845119e 0x14cc3a24191896e 0x1e740728190896f)) (q (w 0x128c27f40e583aa 0x3341db87908323 0x2a4c2ed85b50a22 0x2f5406641d5804e) (w 0x2f1226bc0ed0772 0x14040f78577161a 0x283a27bc5c30a7a 0x181430e453d8bea))) (q (q (w 0x161624a85d08ab7 0x1eda26dc4db0f45 0xdc43b6459b8ae6 0x9722d1c5c30f7a) (w 0x9dc10d80ff12be 0xb040188037047a 0xde54b87bc8063 0x7f436880fb0061)) (q (w 0x7da018c34d1856 0x85c470812b0226 0xd3461581fd11b6 0xc406d803681ff) (w 0xc63cf8c2b01fe 0xde27880b109dd 0x612058cad11029 0x1e9a058c0b10682)))))) (q (q (q (q (q (w 0x128c52d40ff9066 0x27e10c809e830b 0xdf41bf81bf1471 0xd2c07886e7124a) (w 0x734220806c81e3 0x7344a980a683ef 0x87c4d888a284bb 0x27ea1a5c5c30b8a)) (q (w 0x209c45288cb0bae 0x1354539437f912e 0x268439085d08b67 0x12141e2853f0b86) (w 0x18a61f188cc8bdb 0x1b3603584a30271 0x1b462e885b51209 0x21d21f1c3e301c9))) (q (q (w 0x14d442e46e79232 0x25dc09945358a02 0x2f942fd88fc8e1b 0x14e429f88728e83) (w 0x1d7e0308b328e8f 0x1dde10b81f90481 0x11e43b4847f10d1 0x8040fc84288ed3)) (q (w 0x144407d8a808f57 0x1f9c16585770172 0x24c408e850110e6 0x86c3b485d10e46) (w 0x1344378241048a 0x11b42fe87470b86 0x20c443987ab10f2 0x96c0f3476987c6)))) (q (q (q (w 0x2e7462482c304b7 0x1da421482171726 0x1292214c8790f56 0x3cc09981cd16ae) (w 0x2e74087804b17c6 0x21e2214c42910f2 0x10a62148065173a 0x184c1bb84e309e5)) (q (w 0xf1c34b869d0d4e 0x1b8c28f85210b1a 0x1cac0f486f51262 0x91410387210e46) (w 0x3042fe8839111e 0x11e4251842d018e 0xfcc1f888a50eb6 0x1d8c02885010a62))) (q (q (w 0x2a403583d3109a 0x205c2158bc88ed3 0xf8c41b8769043e 0x22a45ce88a3113e) (w 0x148e1e685228ed3 0xdb61b686210f99 0x11e45298c4d111d 0x3ec1b681cd0276)) (q (w 0x18862bb88a50bfa 0x22a45ce80650eed 0x1b640e68a348f57 0xf8c41b862106da) (w 0x1fac451806510d6 0x22944548b9d113e 0x912291c5230f56 0x19429182c303fa))))) (q (q (q (q (w 0x18864548769173a 0x61202fc08100bd 0x207c2eb8a59039a 0x2e741a28347111e) (w 0x15cc5d488a71152 0x1ac4ab8c2d114e 0x227c45485c3009a 0x1da645286210a5e)) (q (w 0x2d445388c2d0db1 0x22a4215846d173a 0x1da63b4821f0f57 0x1c3c4798243114d) (w 0x17f42c985871822 0x312440f88138aee 0x14bc454821f1067 0x20dc452889f0c42))) (q (q (w 0x20d61f187690fd6 0x128c4478421114d 0x2f2411e80c707de 0x101c2978b9d1892) (w 0x13403585c30ed2 0x10ac31088a5106a 0x12ec54748459152 0x18dc3098377111e)) (q (w 0x1a5c34e84790946 0x16341e3828d0812 0x148428885ab0b12 0x24c437186571656) (w 0x1c8c39587290dea 0x140442687630e42 0x3ec01f476387a6 0x2f8c1f786d90176)))) (q (q (q (w 0x8e43b1883908f2 0x21140548207042e 0x170c026806b173a 0x1fac59b8577106a) (w 0xf8c41b85fd0ed2 0x1884203852f1152 0x17a05dc89f114a 0x2ec451405f81f6)) (q (w 0x175c63285108177 0x14c428085f70ae6 0x207c1f7c8a70473 0xebc44f83e3106e) (w 0x1fb2310c21f0176 0x228c10f8621068e 0xbd2310c7eb1152 0x8f453882bb127a))) (q (q (w 0x11b401e83ab0c42 0xbd63f580bb1152 0x9ee20c808504f5 0x9ea005c00b0781) (w 0x2e74161800b03fa 0x1fac17a85cf0856 0x228a005c0bb1152 0x1a6454e42f587de)) (q (w 0x229c2fb858312e2 0x1ba437686f50e72 0x228c29885770a22 0x20dc42683d3111e) (w 0x81c00583af07c6 0x2ec44f821f0a02 0xf0402685228783 0xf0610f800b04be))))))) (q (q (q (q (q (q (w 0xfb409d893905dd 0x11b401e8241047a 0xf0421583ab0076 0x90402680bb1152) (w 0x10ac23680bb007a 0x22921d5c8a90782 0x14bc45183ab1066 0x10ac236803d0482)) (q (w 0xf8c41b800b0782 0x2e05d889f1152 0x228c45285411025 0x207c44f83e3106e) (w 0x1eac3f588a91892 0xbd201ec00b042e 0x85c624881f075e 0x20dc45480bb0016))) (q (q (w 0x2e44f803d07c6 0xcac3d88c070fd5 0x8bc2be403d865a 0xf440f837b0652) (w 0x22a41f188370016 0xf419c88a6807b 0x2e1f188370016 0x273201ec27b077d)) (q (w 0x9ee10f80bb8096 0x4e217ac9bd0015 0xefe03283ab839a 0xefc49b86cd0175) (w 0x45c24f89b1043e 0x9ec4d843bf8016 0x2c08b813900d6 0xe41f3824484f7)))) (q (q (q (w 0x2d6409882f51272 0x26c410f827b022e 0x28dc1d640398016 0xe4005811711c2) (w 0x2a01cc00b139a 0x12c3a2413186ce 0x45c01c84a10262 0x15044ed400b8016)) (q (w 0xc542dc831a8073 0x16f42da83188263 0x17e455b894a84f7 0x1b8c5458790862b) (w 0x1cf401580e709c2 0x252c18a89fb134a 0x11ec22181a90bf2 0x504354431b8992))) (q (q (w 0x18dc1dd43ad828a 0xf06220804c8777 0x1ba13ec27d1199 0x1be4ab88cd12ae) (w 0xa6c0538b990755 0xf0c612429b85d6 0x2e640e680190272 0x127c5ac43ab814e)) (q (w 0x85c4b98b9c87cf 0xfac02f43ed802a 0xb0c0408b3d0192 0xf2040c8cd173a) (w 0xb0c320805f068e 0x1844668b9d12e6 0x1bf404086fd03fe 0x233423683ec807b))))) (q (q (q (q (w 0x2e7403289408103 0x204466803d021e 0x1c6416a8006807b 0xdfc2eb80ed167e) (w 0x22e430085011196 0x97c3b7885b118a 0x10ac10f875b0196 0x110c413832d08c6)) (q (w 0x73444b84c90016 0x43c17b81b30f72 0x23342e78b9d007a 0xf63ec86291082) (w 0x8f43af804d043d 0x233408e806103fe 0xebc11c8826823b 0x17c4658329068e))) (q (q (w 0x21044668b9d0c82 0x7fc08e8a0d0c52 0x231445c80810dfa 0x4ea01ec7d9007a) (w 0x220c466403b8076 0x161c5674081813a 0x164c4138b870bae 0xb8462488cb0652)) (q (w 0x23340058463177a 0x87c00686291082 0xac4030852d0a5e 0xf43f988b90aee) (w 0x1f6431488410102 0x30d4624408184fa 0xb8208ec8cd0b9e 0x1bf45de886106aa)))) (q (q (q (w 0x7fe08e8629119a 0x7fc5c9821704b5 0x1f64040811d119a 0x4765fe8081807a) (w 0x23742c480770f21 0x1b8c595827307ee 0x1bd4081866d1262 0xe4434286870d12)) (q (w 0x11e40cb81cd0c02 0x14c45de8be30266 0xac43b7885b0aee 0x32c3f9832b03d2) (w 0x2e9c3dc842b040e 0x118c3ad8015021e 0xbc410f83571172 0x19408e810f0856))) (q (q (w 0x204466800b173a 0x1f643148841104e 0x173c5fe403d807a 0x23144668081007a) (w 0x206c4ae8a02807b 0x9444b408186de 0xf43cc8a7d1082 0x4760e8839e8207)) (q (w 0x47608e83fd073d 0x1fc20ffc1a90c89 0x1bc14d425b8a82 0x1f9c13ec9bd1362) (w 0x11fc24787eb0016 0x19443f187f308f2 0x1fac005827c85ef 0xc1c3df427d8946)))))) (q (q (q (q (q (w 0x27dc3bc89ac8657 0x1db43f8837b0ae6 0x1f8c3f987f50be6 0xdbc2a3837886df) (w 0x24c447987ef0766 0x1714247874d0e46 0x19443fb87f30016 0x14fc48f852c86df)) (q (w 0xdbc602863f0a5e 0x17143fb8b9d00ca 0x1fd42f986510016 0xcac3f387e30fe6) (w 0x1fca1b7c7e30fe6 0x122c17b437f860e 0x23f43f842f78fe6 0x2c19543eb8fe6))) (q (q (w 0xcec2d9872307d6 0x1fd43f787a10be6 0x1fcc17080e10022 0xcae17b86510fc6) (w 0x247c08784b7132d 0xdfc3df82ed0016 0xfb63fa83eb8fe6 0x17cc0878bc505d9)) (q (w 0xb7c3fa8a5f0fde 0xfb4251827d0b8a 0x1de4522427d8fe6 0xdec25185f3098e) (w 0x242c5f187f70fea 0x23cc3df82ed00d6 0xbdc195827d0e46 0xc1c3f187f30ca2)))) (q (q (q (w 0x1efa13ec7e30fe6 0xdfc1f5852f1686 0x1ce42e2890717b2 0x131c4a587eb05d6) (w 0x6cc25184a10266 0x17cc2eb801112f2 0xbdc3f987f506aa 0xe045cc837b0fc2)) (q (w 0xca43fb8957109e 0x9f632887e304fa 0xa6a16fc4a303ed 0x9f41b742f78946) (w 0x27e1e7809e84fb 0x42213ec27d0fd1 0xcae28e85210512 0xdbe1038725043d))) (q (q (w 0x20213ec90304f9 0x1fda040c21f079e 0x29a43f9427d84fa 0x6360c6839a86ff) (w 0x19c1d588f90275 0xfae22184a3013a 0x1fba1f6cb991445 0x1efa1f7c7f10ae6)) (q (w 0x1fcc13e87df0602 0x106617e87e287fb 0x11b63f9827d0fbe 0x247c2a087370e25) (w 0x9f43ef85c703d2 0x1dfa25bc7f30bde 0x1f7c3d085950606 0x12dc23687f304fa))))) (q (q (q (q (w 0x12de1f783fd0fe2 0x1c8c2e885410fdd 0x1f7c2e384b70b66 0x1fcc3f885ef04fa) (w 0xcd457387a0896f 0x6f420b87e1123a 0x8ec62a41bd8652 0x1154391423b92ba)) (q (w 0x12dc0de87f6882f 0x1fba0dec3fd08da 0x1c8c2e887f304b6 0x6f42f884c71466) (w 0x9f43ef85c707de 0x200c3d041bd8fe6 0x108c22b84d5169a 0x1744391893111e6))) (q (q (w 0xdfc3f885730a82 0x9f43ef85c70fde 0x10640de80e10fe6 0x6f63f9827d0fbe) (w 0x1f7a12dc7f3091e 0x9f63f9827d05fa 0x41a1bfcc0f0f21 0x15842af41079586)) (q (w 0x1fcc24581bc87df 0x128c0e7813a87fb 0x24741fc82c88833 0x1fac0e787f7012a) (w 0x11e4249847f0efe 0x96c0de83fd0fce 0x9f43f187f30fea 0x25448e41bd8fd2)))) (q (q (q (w 0x9f624e825b8bd2 0x203a10ec21d0c99 0xacc4cc42c98206 0x4d45b481368567) (w 0x6de0db81c6826f 0x71e22284c308b1 0x151c1d98aa3084d 0xff62c0856f11d2)) (q (w 0x1c2438184e30c6d 0x215428e82890b1e 0xf72213c5010092 0x5c40ba84b3019e) (w 0xf5428a81f304d2 0x151c2e18049084e 0xf762c0856f0a02 0x9941c881890e11))) (q (q (w 0x300c42a85150512 0x13c41ee83a50746 0xdb40d4833709ea 0x24c439686530d16) (w 0x1c8437a80490e46 0x1b8c5aa856f0a02 0x170c2a385d10e56 0x215a1d2c5ff092a)) (q (w 0x188c33043dd86da 0x204222ac32b002e 0xbd63ed8bf105ea 0xbd21d2c4bf0749) (w 0x7b41848455078a 0x1bd439586a103e6 0x1a2c1c883570e42 0x99c13282fd0e5a)))))))) (q (q (q (q (q (q (q (w 0x14540f785110afe 0x174439189310a02 0x170c2a384950bfe 0xa1e143810884cb) (w 0x1f3a145c28b172d 0x11b63c684578016 0x116422384450f21 0x1e3400587da896f)) (q (w 0xbf425b84c39022 0x15c1e283e509da 0x1c8c474861f002e 0x1bd4024872b0d42) (w 0x12542ff85d10e42 0x15e0d681af0b86 0x11621f2c2fd0f45 0x181c22688990976))) (q (q (w 0xf7413280570c6e 0x7b42bf856f0b02 0x145428881ef03e6 0x124391893111d2) (w 0x17fc2e887210dea 0x14042a385c3092a 0xfbc06b846880af 0x7b417e80470896)) (q (w 0xdb41c9856f10e2 0xec41d187231262 0x1b142248057076a 0x14041e2851d0512) (w 0x174439086f513be 0x170c2a384950bfe 0x11a40c3832481af 0x11c330844b012e)))) (q (q (q (w 0x147414480490656 0xbf4132c5c3078a 0x174439086f50d8a 0xc962e184950bfe) (w 0x35a1eec2fd0211 0x24c41b68393156a 0x15c1d883a30e46 0x147414486c50892)) (q (w 0x1bd44ef8501078a 0x12542ff85d10e42 0xe4a06bc5c30a8e 0x15fc19c84bd162e) (w 0x184c166444984be 0xf54195444b8312 0xd760c4835d09e6 0x10cc226c4a909e5))) (q (q (w 0x1c142c7443396aa 0x18e40ee88548953 0x13cc25684ab07aa 0x1404271835d09e2) (w 0x1cac37187210dea 0x151c24a85ff0ba2 0x12a432f87090b86 0x140439086f50092)) (q (w 0x1cac371843307fe 0x17fc2e185470ba2 0xc24261435d892a 0x35c1d984a985fa) (w 0x15c1d183b10892 0x12542e8872311e6 0xdb42ff85c30a8e 0x12b427744b7860e))))) (q (q (q (q (w 0xb4408444ad8962 0x12ac27741dd83ba 0xddc16642d1895e 0x136427a84ef0342) (w 0x1a8c25686370ba6 0x113c00283dc859b 0xed40ee863905a2 0xf5416683070a3e)) (q (w 0xec406b84b70a3a 0x12402b83a30766 0x1b8c28087210dea 0x170c2a385d10e56) (w 0x12a2002c4950bfe 0x15944388261160e 0x24c448385010ade 0x17fc2e8872311e6))) (q (q (w 0x113427a41dd8b86 0x6840d784c484c3 0x198c0ee840104c2 0x1b8c16680050cbe) (w 0xecc1d180490e56 0xc1c1ea80d70762 0x1bd428084b70a3a 0x17fc2e880570e42)) (q (w 0x162e18547092a 0x26bc17e81ed0211 0x12a42ff857f0672 0x147c18380050cba) (w 0x1c8c4798931096e 0x17fc2e887210dea 0x14042a385c3092a 0x1606b80570766)))) (q (q (q (w 0xe4418383390951 0x6b4236875483bb 0x1c8437a828b03ba 0x35c00282a50a02) (w 0x1cb434580570766 0x170c2a384950ba2 0x1472002c3070bfe 0x62456b84f307aa)) (q (w 0x76c13580750d52 0x18dc32e8703050e 0xdb4438856f074a 0x1b8c39189310ce6) (w 0xec41d180490e56 0xa2c17e830700ae 0x6a4396868b0722 0x1c8437a8005066e))) (q (q (w 0x140424a85ff0ba2 0xbd206bc5470b86 0x23e1ab808f064a 0xf6420085630a39) (w 0x1d4059843304de 0x198c23b808f098a 0x143c0f681090cbe 0x1c8c479867301ae)) (q (w 0xe8c024872b0dc6 0xc1c02b83b50762 0x1a2c1c8828b05fa 0x1419b81a90e5a) (w 0x17fc2e887210dea 0x151c2e18501092a 0x13cc059844a811f 0x147c1ea83d906ba)))))) (q (q (q (q (q (w 0xa2c047885513be 0x1cac371836d0722 0x140439086f50092 0x1cb4345830700ae) (w 0x170c2a384950ba2 0x1419b85ff0352 0x34c1f78636811f 0x11c0b6865d01a2)) (q (w 0x2ce0f682630212 0x7b4059813f008d 0x21541c9856f10e2 0x24c432987210dea) (w 0xcdc0d48307076a 0xa94396800505fa 0x15c1d183b1011e 0x151c24a85d10e46))) (q (q (w 0x11e1b685ff0b86 0x2ce408845717e1 0x112402383c50951 0xe8c39188f306da) (w 0xc1c02b83b10766 0x17fc2e8808f054a 0x11e2e18547092a 0xf5427a84cf0165)) (q (w 0x1404023851d078a 0x1cac37187210dea 0x6a418380570766 0x17fc2e8800505fa) (w 0x11e2e18547092a 0x1b8c02384bf151d 0x12542ff85d10e56 0x140d485c30a8e)))) (q (q (q (w 0x15bc0f68870808f 0x12fc1ea86a90656 0x1c8c49884f109e6 0xec41d1872b0dc6) (w 0x1bd402484c50cbe 0x170c24a85d10e42 0x139a059c5010a8e 0x21c40f6810913be)) (q (w 0x184c36e86a90ade 0x170c02484c50cbe 0x109a068c5010a8e 0x3441ff826107aa) (w 0xabc17e80470166 0x6a4183808f054a 0x15c1d183b1000a 0x1cac37a89310dc6))) (q (q (w 0x17fc2e887210e46 0x170c2a3836d092a 0x11e2a380d4800b 0xde202bc57f0485) (w 0x140439086f50092 0xe3c391863e811f 0x170c2a385151262 0x61c3e940b38a02)) (q (w 0x19841d388c1012e 0x124242832b04ca 0xf142e1851d0512 0x14040f681ef05fa) (w 0xcaa068c9df0a8e 0x20e417e858f1626 0x1a84498872b1382 0xa2406889930d3e))))) (q (q (q (q (w 0x170c2a389df0a3a 0x7bc1e284850a02 0x189400b40d183da 0x20e42c08309087a) (w 0x1c8428883e11326 0x1bec37a89310d42 0x1428085470dee 0x1152069c3c5090a)) (q (w 0x1b2c31d82fd0612 0x7bc0f680d301a2 0x121428085c30a8e 0x1a545b340d1878a) (w 0x1874106838d04da 0x14742e8883903b6 0x1c8c22a801713be 0xc2437a86730d42))) (q (q (w 0x1bc449882fd060e 0x2cc28a86e90de6 0x14042e1854701a2 0x163a00bc3c5090a) (w 0x1c1413582730aba 0x20e432f8289071a 0xcac4ef851d0ba2 0xbf437a86730e46)) (q (w 0x1bcc4988055003e 0x11c05989c70dd2 0x151c00b800303e6 0xf1424285010b86) (w 0xe841ba895c8007 0x124c3d74017873a 0xf8c2d1877b0e26 0x1ac15f83f8803f)))) (q (q (q (w 0xf5c23f87ad0f62 0x1dec23c87af0842 0x171c16783030e26 0x2aa41a6801f0f46) (w 0xca432787330cea 0x17bc3da8541061e 0xe82023c7bb0bae 0x26c4ac405592ba)) (q (w 0x1560e786cd00aa 0x123c60283b3082d 0x150407080550f5a 0x1eb202ac5c70bde) (w 0x30ac0c281bd07ae 0x150452c81cf00aa 0x1ebc2e385d70ae6 0x26e181877a80ab))) (q (q (w 0xccc0de405580aa 0x1543d18031003e 0x1eec02385d7045e 0x74448e401f8f6a) (w 0xc64aa80170736 0x14041d983b70c79 0x7e00f87b8808f 0x5c4bb837312dd)) (q (w 0x212c25e81d480ab 0x131c474893111e6 0x176c2ea81d48167 0x34e1a1896c81a3) (w 0xea06ac37d0641 0xfd420a83f3018a 0x35e49e82ee8077 0x2232084c62d0801))))))) (q (q (q (q (q (q (w 0x110c1d984590e0e 0xd0c0de413f88fa 0x17241e28acc82db 0x75626385da835b) (w 0x2a5c38f80671035 0xe7a0edc11705e2 0x15342c241dd839e 0x9862e186d0841b)) (q (w 0x98e2f7857b0b4d 0x15ec132c33d0d81 0x1f6c3cf84430bde 0x1f643e887d70efa) (w 0x1f4486826284d7 0x9aa131c54f0bde 0x82a135c7d914ce 0x94447420b8786))) (q (q (w 0x943c942878f1e 0xa9650286fc8513 0x6c631a86550361 0x6ea157c33d158d) (w 0x3aa166c4310ae6 0x23cc47483b7142e 0x2c844d486fe81d7 0xf3c06b80c113a6)) (q (w 0x3061e5821f013e 0x1e74060890313a9 0x3062e185c50f1e 0x1e4c5c883b31729) (w 0x3043c585af0b5a 0x1e0c1b88785065e 0x29743c6879d06f6 0x252a060c7970f36)))) (q (q (q (w 0x17e42df42d18bf2 0x87c1e78b2085eb 0x61e0c383ba861f 0x150441786eb1809) (w 0xd0e2bb87fe864b 0x5621aec2ad15d1 0x5dc08e415782ae 0x4ea0acc0a306ea)) (q (w 0x231a06dc13901b6 0x139c01b417794c6 0xdde31a86d506db 0xe363fd800b0f89) (w 0x6f2004c0090379 0x1ac026427784ee 0x6f2026c23d047e 0x6b435c423f84aa))) (q (q (w 0x9563b881bc835b 0x2d041c7c2fd1019 0x7040d9883f1192 0x2bcc2064393918a) (w 0x17c4263857f0ba2 0x122c60381bd118e 0x23142e383a3918a 0xd2c1d143a58766)) (q (w 0x21cc1d983a5101a 0xe4c09d806b16e6 0x20321c9c895118a 0x20fc17e88c9173a) (w 0x2f7a1d1c8c5069e 0xe8c170808b01ba 0x1940308135180e 0x22dc1c981c30276))))) (q (q (q (q (w 0x37617e88c48117 0xd2450982431049 0x2f7c39182e111e6 0x23245b98861180a) (w 0x21cc2e280dd101a 0x127c0c288951146 0x301c0de808b0386 0x37646288c70be6)) (q (w 0x283445b85330841 0xb8444a84a50692 0x6f446383390116 0x23141a580dd180e) (w 0x2322045c00b08c6 0xe3c0458bdf10c2 0x8ec57e408b918a 0x7041a7859517be))) (q (q (w 0x1b32045c08b107e 0x3e404540dd822a 0x1e5c18488c48117 0xc0c406423b8116) (w 0x8ec41f80af1682 0x5c462808b0f2e 0x8ec41f4017869e 0x21ca00bc8c9002e)) (q (w 0x11fc31f825d07d6 0xd2c4ab8b41173a 0x241c17e880d0016 0x1ccc39c86c50d7a) (w 0x225401288ff0f2e 0x1edc4638bb5116e 0x209446488c5002e 0xa8c1c8408b907e)))) (q (q (q (w 0xd2c2e883570d56 0x203434589070bd2 0x1e5c17e873f0e72 0x2324012848b13fe) (w 0x17fc0d48895118e 0x231441f832d0116 0x22e41280170f6e 0x5c3db8335118d)) (q (w 0x231c0bb8b48815f 0x20344ec808a82ef 0x5c0bb87b68477 0xa4c0ee4177918a) (w 0xa4e2518095123a 0x20921a5cc5f1191 0xc0c3cb40af815e 0xebc3a58b728727))) (q (q (w 0x23145ee89231146 0x1c621d1c0170f6e 0x12844518443143e 0x2dcc4bb806b0276) (w 0xe8c0708525116e 0xc0c29786bd0f2e 0x17c447f8bd90e72 0x122c46488c70bae)) (q (w 0x225400b87b70992 0x8ec16788c50b8e 0x2bc045834b104a 0x22dc5b98aaa8747) (w 0x21cc24780170f6e 0x6140de83a5918a 0x231c0e788951856 0xd340188176874f)))))) (q (q (q (q (q (w 0xe9443981bd091e 0x6c10c881716e6 0xe9c07980fb17be 0x225441288c70bae) (w 0xd2c462823b0b8e 0xe4c1d180af0116 0x18ac018c8c50476 0x2be30681bc8117)) (q (w 0xd040bbc3650149 0xc24181883f101a 0x6a11dc8c50062 0xc42e7837b1376) (w 0x6f200dc23b0f2e 0x3ec02f84231426 0x6c49888f3075e 0x23243918a1b173a))) (q (q (w 0x11fc5da833b0ba2 0x170c1f1800b107e 0x13544628099116e 0x231c00b87b7112a) (w 0x22a00bc23b0f2e 0x231400b880d05fa 0xb1c46840179192 0x6e1a08b9b014a)) (q (w 0x286c602405f8062 0x22e24785470766 0xe3c1a5c37b0ed9 0x231402f883f1192) (w 0x1e5a00bc031002e 0x1f5a00bc0170476 0x1f5a018c0170602 0x8a202fc0170616)))) (q (q (q (w 0xd440de422986ca 0xc6018880c8477 0xd4600b83070fad 0x2c621c7c307107d) (w 0x131c4748931149a 0x20345d988c88727 0x29bc4cb83011146 0x2c621d1c0170fae)) (q (w 0x286c1c9832906d2 0xe4e39188e9098e 0xe964988b8b0845 0x20321d3c83d1191) (w 0x20321d3c3a70602 0x1ecc25084730416 0x82e00b87d703b6 0x38417083a71865))) (q (q (w 0x284c0de834d0c82 0x29bc1d18723074a 0x131c45b80170fae 0xe9e3cb85f10916) (w 0x111c304820b1575 0x116c451860f0b62 0x19041d3840514f2 0xe9450981bd069a)) (q (w 0x1bd442b876b004e 0x1c8c07588e90e42 0xecc43983b9098e 0x1f5c53783a30726) (w 0x17c42458797002e 0xe8c39188f3116e 0x231c1a8883f0f2e 0x1b1c25183aa8417))))) (q (q (q (q (w 0x26fc4d98873075e 0x29bc50981ef15fe 0x171400b87d7116e 0x1edc41284d50bae) (w 0xa3c194834f0682 0x2a6454f88a303ba 0x5640de8bb306e2 0xc400b81cf0a12)) (q (w 0x1e5c10588c71192 0x77600b87d7071e 0x26c441f806f05ed 0xc400b89bd0912) (w 0x123c439847f1146 0x225410581dd08f2 0x632018c05f0f2e 0xd945ae895f0682))) (q (q (w 0x77601888c480bf 0x6f21a6c34d0379 0xb140de435186a6 0x7f60fe81bc858b) (w 0x6f2161c2c30379 0xd1c0de41fb83f6 0xd4e12f8354868f 0x6f2140c2810379)) (q (w 0x2140de427984f2 0x9fe13f81bc810b 0xb2a12cc25f04b1 0x97c10242cb84be) (w 0xb0616081bc840b 0x23212bc2570379 0x9d40de408d84be 0x20e04181bc84eb)))) (q (q (q (w 0x29d21aac9210379 0x97c3e4438f84be 0xe9e3b081bc8747 0x6f21d8c94d0379) (w 0x14240de43b58eb2 0xf5612f8ad48777 0x6f21ecc25f1685 0x2dfc0de43dd9312)) (q (w 0xfbe61581bc87c3 0x6f2043c0870379 0x80c0de43f3965a 0xfe660381bc8407) (w 0x20221a2c3450379 0x97c3bc43ff84be 0x105e55981bc881b 0x2912210cc2d0379))) (q (q (w 0x97c478442784be 0x34e06981bc8867 0x6f221ec89d0379 0x190c0de42bb8576) (w 0x112e32081bc8893 0x6f2078c0f10379 0x56c0de42bd857a 0x67e12f819e82b7)) (q (w 0x6f2226c75f0379 0x97c0ac41bd854a 0x97e1978b4682b3 0x4647f80110f4d) (w 0x20ea152c2bd0775 0x2e413f42898512 0xee402340b9815e 0x9fe1448892808f))))))))) (q (q (q (q (q (q (q (q (w 0x1e02144c0250779 0xaf63fd8805004a 0xef61a3834d1029 0x111e22380e708b5) (w 0x21a2227c0170fad 0x201a22ac78b004a 0x184c2b844578016 0x15fc19e89b288db)) (q (w 0x1bbc53b447383de 0x2b1a23bc5730c9e 0x240c3d144a98672 0xf5c14987ac8957) (w 0x1ee42e1801b0f4a 0x1e7a149c7b70f76 0x73c1dd82930602 0x12ac3dc809b0f72))) (q (q (w 0xa4e18187b88137 0xa4c212830b0f3d 0x1ee43de809b0f76 0x10962b987b48527) (w 0x23cc21283a50f69 0x82c29c8a530e46 0x122c3dd85f1098e 0xa4c3dc87bd0136)) (q (w 0xcfc33f84008137 0xa4e2cd8c088417 0x1ee404d82fd0f4d 0x112c4ab8156867f) (w 0x30c44c1890b07ba 0x141c0c3415786f6 0x1eb447b8c010bda 0x1b1437a88e907d6)))) (q (q (q (w 0x81c2e887210e46 0x194122823d0a5e 0x255c12e80a70576 0x1e8c00581fd1682) (w 0x1ea418382fd0f3e 0x17cc012877b0b86 0x26c3d387bd0f72 0x164426084d1098e)) (q (w 0x1e945ed8244830f 0x2e740ab82c300ca 0xbf43cf87a303fa 0x16443dc85f3060e) (w 0x1ee4012877b0b86 0x61c04d87a70f7a 0xa4c183879e830f 0x1dec3dc81870672))) (q (q (w 0x61e04d87a7004a 0x1bc4de82f71361 0x1eb4149c3e50016 0x122c23f848f0f62) (w 0x1e9c012877b030e 0x1ee20c3c7b90136 0x943bd84630526 0x1e8a149c09b0f4e)) (q (w 0xa4c025833f07f6 0x26c3d380250ef6 0x81c5ba82608527 0x27e42ee87a51892) (w 0x170c2e8872311e6 0x1ee423f81870be6 0x98604d87a70f7a 0x1ee413085330f69))))) (q (q (q (q (w 0x55e0ab87bc84c3 0x1dec130833908a6 0x1ec404d87a7004a 0x26c3d383e50526) (w 0x20e43db42618f72 0x17cc2f18739120e 0x131c0c3809b0f4e 0x61e3dc82610916)) (q (w 0xce4229815707c9 0x1e9c012877b030e 0x29a04dc7b90136 0x23a439086c507d6) (w 0x26c3dd41578e46 0x61e2ec87268137 0x2bda130c1cf074d 0x23cc4988ac90afe))) (q (q (w 0x3ec030813a8527 0x174c2b58a588587 0x27c3d9894685ef 0x2d3a19fc3cf00d6) (w 0x24c447489cb06d2 0x293c3d343e58a82 0x73c1dd4401804a 0x171438987b488a7)) (q (w 0xc1c3cf83bf08fe 0x1ee448187a704be 0x1ef43dd85d70f6e 0x1dec012899c877f) (w 0x1e7a1dfc7bd077e 0xc043d3801f803e 0x1ee41df87a305fa 0x7d43da43bf8f6e)))) (q (q (q (w 0x175c3db87b90b8e 0x29620fac3bf0f76 0xefc3dd85d7084a 0x1e8c1f1879f0a9e) (w 0x10963dc87b703ea 0x17143de8bb30f61 0x7d43d187b9084a 0x241c3a087b4884b)) (q (w 0xb443cf87390016 0x10943d3825f060e 0xefc3db87bb0f72 0x7a0fac1f50f46) (w 0x7d43bd82890616 0x1ee43db85ef077e 0x10043d2401f8f76 0x9641d341f5803e))) (q (q (w 0x89c11283210396 0xd041b28b5d0a56 0xc0400d879e84bf 0x1ee404d825f0f46) (w 0x7c3d281f50ef6 0x1e7c1a587a28037 0x1e9c18382fd0f7a 0x26c00f87a50036)) (q (w 0x15a00dc7af0f72 0x7b4550401f8be6 0x15e289851103e6 0x15fc29987350485) (w 0x151c2c2409b8b86 0xa262a48b8483eb 0x113a1dfc33511c9 0x135406844018a82)))))) (q (q (q (q (q (w 0x2b421c40d18ae6 0x81c15185ab046e 0x2d741cc86af1192 0x20ac0e4863706ca) (w 0x130400d83290766 0x146412184c709a2 0x2ad414982af158e 0x199c43181ef0afe)) (q (w 0x1c8c47989310e5a 0x1e72056c7290cae 0x20ac245849304c2 0x6c26a83bf074a) (w 0x1c8c47985730476 0x233c0a88549015a 0x233c53188bd1192 0x5462a8853c815b))) (q (q (w 0x3420e4c1c90035 0xe1c09a40d1888e 0x7aa11dc4a30832 0x3943ee889b015a) (w 0x2b6072872f119a 0x396156857b02a1 0x55a0a8c67317cd 0x7ae251806b1616)) (q (w 0xcfa130c71b0035 0x21c00d43658942 0x15e42658b64810f 0x19406d8b60870f) (w 0x70e0e1801a877f 0x113a212c74b100d 0x55c2e884ab8bfa 0x1f442e287cf08fe)))) (q (q (q (w 0x73404e806f07da 0xe2c4ea8b770eba 0x4ac3b28682895b 0x15643a744af81e6) (w 0x2d6408783cd0d06 0x275402e84af14be 0x2b2257cb770716 0xe2c4ea84af0eba)) (q (w 0xf3445044af96ee 0x1a0c258c117044a 0x4ec51a813901f6 0x12c43b2413996ee) (w 0xcec04544b18d06 0x6c3ed87cf09aa 0x1d740e681bf0bfe 0x1f443ea85c5015a))) (q (q (w 0x2f8c25880fb16b2 0x27543e584af0272 0xe9209ccb770716 0x174439188f30e3a) (w 0x1f3c26a84010faa 0x17fc2e287d50fb6 0x2d643e881cd0906 0x2ddc3ae81bf0036)) (q (w 0x3ec09c80630276 0x12be056838b13aa 0x4e420084ad0159 0xe8c01c44ad8faa) (w 0x1d7462481bf089e 0xd5c2568483015a 0x1f442e2822505de 0x12bc3418765022e))))) (q (q (q (q (w 0x2f8c3ea813b032e 0xe65bb838b13aa 0x1f0c24185d70e25 0xc7c194825d089e) (w 0x1f6c0f382e1163a 0x4ec3ea803905da 0x1f442e2822505de 0x2f8c3418765022e)) (q (w 0x2ddc1c589d5095e 0xe4415388588073 0x1b0c362868b142a 0x2af420284e50d72) (w 0xcb40fb81a90992 0x2a422787c30bfa 0x110c056875d1892 0x3e43e7801b08fe))) (q (q (w 0xd5c2e2803901c2 0x40408b82ef0fa2 0x2f8c3418765044a 0xf4c5bb838b13aa) (w 0x54a01cc4af0272 0x1a0c14f852907d2 0x2e64113842b05de 0x1bc09c84af0072)) (q (w 0xe65bb838b13aa 0x2754033893d0159 0x1f3a09ccb770716 0x1f2c3ea874906f2) (w 0x7dc41c844e83ef 0x1f442e187cb090a 0xe2c4ea8b771362 0x4e401c87d50a66)))) (q (q (q (w 0x1a0a09ccb7705de 0x7de0318b990442 0x4043ed85f30bd9 0xe2c4ea8137054f) (w 0x1f5209bc7cb0072 0x4dc07087cf08ba 0x4e40fb87cb040e 0xe2c4ea8b7700de)) (q (w 0x297a09bc7d10072 0x1f4409b80fb054e 0x7dc3e582070072 0x27545bb806f0272) (w 0x4e40fb80bb0716 0x2ddc1c589d500de 0x13c0f840bb8072 0xa545ac80510176))) (q (q (w 0x2ddc1c589d50072 0x1f0c4a18346826f 0x2f6439185d711e6 0x17cc26a847f0ba2) (w 0xb8419487db0f9e 0x1f442e1801b026e 0x27543ea853316b2 0x4de01c8b770716)) (q (w 0x4e61c08ad901ad 0x4ec09b81b3037e 0xe2c4ea82950176 0x4de5bb80ad0072) (w 0xde42e885f30fb5 0x1f5429985c30e92 0x4dc3e584850072 0x27545bb8b590fa2))))))) (q (q (q (q (q (q (w 0x270a09bc7cf0716 0x140429980ad035a 0x29c11080d6835b 0x1f2c027841481af) (w 0x3ec07080bb035a 0x4dc3e78b77052a 0x118c028838b13aa 0x1f4201cc7d50072)) (q (w 0xe2c4ea8039144a 0xf7c230403996ee 0x1c8c2d884f50ba2 0x13242d98a610dbe) (w 0x1b8c0ff844e809f 0x1f0c3ed88ff0e7a 0x12c23a80ad147a 0x1f3c2ff84c90f96))) (q (q (w 0x275424f89b10942 0x2ee01c8b770716 0x1acc31a81ab0721 0x1024178864906ae) (w 0x285427a8101008a 0x1394362868b0dc6 0x2694399873f0e7a 0x175c47f831514c2)) (q (w 0xcec26484430352 0x312423a8a3c808b 0x1f0c02287da826f 0x2b43ae80a9026e) (w 0xf4c25185ff0f9e 0x1f4402883cd0b8a 0xbf43a483c30176 0x2ddc1c589d50612)))) (q (q (q (w 0x1f52022c03908f2 0x1b84483844f0e82 0x116462585d08177 0x1f5209bc6bd120e) (w 0x271417641ab8802 0x1c7421141ad83d2 0x6ce07087db0faa 0x1c8c4748931029a)) (q (w 0x4dc39c81ab0ba2 0x19c05d84f5085a 0x2ddc1c589d50eba 0x1714022803908f2) (w 0x13240d480ad0886 0x23cc0d984048177 0x174439188e91262 0x13242e2803908f2))) (q (q (w 0x53429c844e829b 0x1f4401c84a50176 0x116426a87da8177 0x23a43ea84430766) (w 0x1f2c51485d10e46 0xe2c4ea80bb0946 0x1f442e2803908f2 0x1141b387cf0956)) (q (w 0x1165bb838b13aa 0xc5205dc3d7089d 0x1f0c2d8814d865e 0x2b41c9896903ea) (w 0x131c10887cb0766 0x26c425081170f9e 0x17cc01c8479093e 0xe2c4ea8b770fb6))))) (q (q (q (q (w 0x7c20b41ab8faa 0xde425c88f30eba 0x151c31f808b0e46 0x2b42e285f301f2) (w 0xb5414b41b3865e 0xac28685c105ae 0x252c18a8bd90e72 0x1f2c25184c713f6)) (q (w 0x1f1c19785d70366 0x17cc23c83090e92 0x110c2e287d50fb6 0xe45dd81ab0fa2) (w 0x27545bb80450036 0x67c2be40398716 0x1f0c5fd837b05c2 0x3e45bb80ad0072))) (q (q (w 0xe2c4ea80450036 0x132400d40398f9e 0x11607080f9080a 0x2d920cfc3fd0051) (w 0xa3c05041ab898e 0xeac48e83d1073e 0x14bc1d784a307d6 0x174422c897b0f96)) (q (w 0x171423f84430a36 0x96c3e540a18bde 0x127c3e085c70a36 0x241c05087d11766) (w 0x1ccc39c86c50d7a 0x113c0ac85ef00fa 0x2863ed801b09aa 0x9240a2814108d9)))) (q (q (q (w 0x1ce418b83190bc2 0x2820acc5d70cfa 0xd3c1a687d90652 0x1f6c1a087c30bae) (w 0x1df43e2891b015a 0x11a434d83c88143 0x2a5c18681010cf2 0x14343ea41b385c6)) (q (w 0x6cc3e082cf0e32 0x1f7422c8a2907a6 0x1f142e2844305b2 0x1af439986c50bae) (w 0x13542f8894b0e72 0x5141bb41b38916 0xc6432486470492 0xb9c0c1810b062e))) (q (q (w 0xdb404b410b859e 0x50410986610d6e 0xba41258249028a 0x25e16783170632) (w 0x1aa40b9c0ed02e5 0x1f1c30b80370f12 0x7d637184d50e92 0x1b4c30481730c6d)) (q (w 0x142a0b9c4e70daa 0x2a2438c802b0a1a 0x7d40b9844505a6 0x1f1c1258313049a) (w 0x194c39e85d70e92 0x1ce435e84470e7e 0x113a0b9c4d51296 0x139c36b86350cb2)))))) (q (q (q (q (q (w 0x10ec2cf863283eb 0x15c41ef86a904de 0x16ec491840b0d6a 0x5940b081630c26) (w 0x7d447d84ef006e 0xd840b9831d028a 0x3104085809706be 0x2ecc3e085c7059e)) (q (w 0x1df42eb87490f8e 0x19cc399867b0cea 0x111c39e86e30e7e 0x17c44a587390d7a) (w 0x2b43e8848b09aa 0x113a01bc7c50366 0x284245803712f6 0x13541a687d90652))) (q (q (w 0x1f0c2eb834f0036 0xde3e287db0682 0x17bc2bd854d159d 0x161c08e82a3089e) (w 0xdc454c85eb053a 0x1f042e380ba812f 0x1f2c05685d7012e 0x252c4c5804e812f)) (q (w 0x1f2c04b85f10346 0x13e07484930bae 0x40430a8043024d 0x1d403b8a970daa) (w 0x6640ba87c109ce 0x1cfc32586530606 0x252c5398c2f121e 0x175c26a85f10346)))) (q (q (q (w 0xf4c05680e90926 0x2b4027827d009e 0x118c13540438fa2 0x1f0c01b81210086) (w 0xd3c1a087db0036 0x1f6419487c5069a 0xde3e787d90072 0x17bc631854d0e69)) (q (w 0x13e199894a8087 0x1d642080ff0f89 0x2b204bc87b0159 0x17a405640a18bce) (w 0x2c6c12483ac8177 0x15bc28940ff862e 0xee4317410b8a06 0xe8208ec3b3076e))) (q (q (w 0x127c4d14161839e 0x97424f896282cb 0x23a4498819e82e7 0x8640f3419f891e) (w 0x92c12687908367 0x3b4073816b04e2 0x18644958c0d08b2 0x146437986f10ce6)) (q (w 0x5ae22183b3091e 0xe720fac487100d 0x244405641f78682 0x8861e880ac8423) (w 0x17bc2eb84d508dd 0xb044db827684b7 0xccc413426b86aa 0x23142a288b884df))))) (q (q (q (q (w 0xa3e19782d084fb 0xa5e2e682cf0b81 0x15fc01e81ef1689 0xf8214ec8b90dda) (w 0x62c05b827d136e 0x64c0538b99146a 0x10ac06f890b044e 0x80c16d810f052a)) (q (w 0x62e45c803d045e 0xadc1198bf30f29 0x2a448881938722 0x216c1e9827d0eba) (w 0x21040d485f9007a 0x64c1ad84c4844f 0x2ac18881708327 0x1824055c193056a))) (q (q (w 0x1d6c29b85c1150e 0x194c37184f5044e 0x1cf427284e10d16 0xa3c4d287330e7e) (w 0x210405685f90352 0x6c194834d01ce 0xedc0c583f305c2 0xac01e829d1172)) (q (w 0x27b422c880f01c2 0x1dbc22184c7052e 0x11e444b84a310b6 0x175c23186ed0d7a) (w 0x6ea0b8c3d3104e 0x15b434586530156 0x6a4147831b0e7e 0x210427284e10bf2)))) (q (q (q (w 0x6c194834d132a 0xfcc17086090202 0xb5416b83b714be 0x11ec2e084590316) (w 0x1af422180cd098e 0x209c2eb86ed0d92 0x1dbc42d817107a6 0xf429b84630eb6)) (q (w 0x33614a82028157 0x62e03381cd0275 0x2ac0c58139014d 0x1bc45c850102e2) (w 0x80c17083471082 0xf411780ad052a 0x1162055c8cb112e 0x2ac43a83b308fa))) (q (q (w 0x6c26a88b90886 0x8bc14a820307e6 0x1af44658897007a 0xf9c17a86e68157) (w 0x1dbc42d88a516b2 0x2ac5b84139807a 0x135441385d70272 0xb8400d8329068e)) (q (w 0x210414a820307e6 0x22e401e88cb045e 0x33417040ab912e 0xf411780ab069a) (w 0xb140e583a08157 0x336055852b069a 0x13540bfc17f0035 0x2d45bc89bf0972)))))))) (q (q (q (q (q (w 0x152c25281cd146a 0x1d7401e83d30766 0x2ac0878a5f08f2 0x175c197813908c6) (w 0xb8410185cf104e 0x225c0668841015a 0x5c205ac8cb1172 0x1ccc39c867b04f6)) (q (w 0x2d443a84a305a2 0x209c2eb832f0272 0x173c52f813d06ae 0x80c08780df1216) (w 0x225c46588b905c2 0x2d606680ad1082 0x1b8c1d4822709e9 0xedc43a868b0dda))) (q (q (w 0x1cf407380ed09c2 0xc542df873f0e72 0xb444fd81a9134a 0x1dbc42d8be50bf2) (w 0x13540568841007a 0x64e44b84430bae 0x26fa0c5c4a30315 0x21d41d9847d16f6)) (q (w 0x4e40c9818b16de 0x6c41384d50bae 0x2d41948351068e 0x33442080ad0eba) (w 0x22e4465803d112e 0x10446240ab8156 0x2d644b88751196 0x2104413822904bd)))) (q (q (q (w 0x8bc194833b066a 0x2b2066c01b007a 0x64e556813986f6 0x182c2d083b708bd) (w 0x1bb44d884d7040e 0x229437a86530d7a 0x1ccc39f87390152 0x6a416880d713f6)) (q (w 0x2104056806f0bf2 0x384117876f10b6 0x6c44b84d503ae 0xf4c0c988270bae) (w 0x3e45de80cd016a 0xf429b88cb0156 0xec40948398816b 0xd344ab8a9706e2))) (q (q (w 0x2ac05a8227815a 0x2b41dd8840816b 0x4a445289fb0bf2 0x38405a8765022e) (w 0x3e45de80cd112e 0x64c41385d70156 0x5042c540b59196 0x135c2ba82d7028a)) (q (w 0x1af437683170262 0x2b3c39987390cf6 0x91c2a282b70c9e 0xd5c4628b8716f6) (w 0x216c112855703ce 0x75c070803d0ede 0x4a646585d709aa 0x270c22f84d310e9))))) (q (q (q (w 0x144095812d0886 0x3844d882f3114a 0xfec452412b912e 0x4b643a804b0826) (w 0x168402884d308bd 0xf4c251806707da 0x135c0958207025a 0x1ce437a86bd0dda)) (q (w 0x225c070876f0e66 0x27407c801b03ae 0x14dc5de80d7039a 0x2e1c47f4067807a) (w 0x35c054812900ce 0x8bc42080ad00de 0x6c44b84d5007a 0x3e45de81fb019a))) (w 0x232c0c988270156 0x22e40558227016a 0x7b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3894539594333688692896864510648345),(1,299612623073551259420485754925),(2,36573806527538610280341549),(3,163421384845592134983488684036),(4,106115422691372),(5,100616656592982),(7,119860458881048),(8,7707791063399930057250010116349996),(9,2495003807733439070947687925432388),(11,1384560),(12,65289410742128094764662880),(13,1277980),(15,114852565094399283596582957),(18,5704785945),(19,14020102025498220863580),(20,59157542131308132142980326755477463046),(23,129659803073003585993244677),(24,991344),(25,900812295524974729),(26,1044943426788049029),(27,12684951592),(28,92367097438248),(29,70125667436420721680720008),(30,100615582580780),(32,4612194980717128228937),(33,309521584181328967794074017837),(34,102764340042032906414776405),(35,487303126885849986572636982142785829486598),(36,13208400238713586335751),(37,13423403111),(38,6494015113553259995239),(39,114852675792875926682296365),(40,14362927207),(42,1148524020469407897),(43,484580037182980160625620989160150578380806),(44,9740205143287027277828),(45,11953868503918762827780),(47,12953542839),(54,118761215754336),(55,824251101457096769),(56,60453338393663073563123860),(58,864783493941952540),(62,114852675792884723244965917),(64,7416460417374965014630),(65,86321394720812),(66,112709673787436),(67,102815276302364),(69,2596457950851595089192046538858556),(70,918820095353978925),(71,7646760605861822893744479353348169),(72,8032775076166156768013487738208316),(73,905329640255856803),(74,972888033383817312),(75,1532048),(76,8121032807),(77,316950433453496299666459287597),(79,968384432145981542),(80,1949886),(82,869299194305142953),(83,11678236816),(86,254),(87,1062952328209129516),(88,103908144267292),(89,38091813840788493413597614322016587166146101452806),(92,584364524956069362998516523052),(93,190),(96,824242302813659160),(97,84),(100,62870636635070971071570060),(104,2329659644000927854175748190550043947271807687033681584134),(105,106115422871596),(106,1148521271623278762),(108,124824727087445609443172371),(109,972865490711109768),(110,64987179156600258007605344),(114,111225787599524400567001129),(117,1032480683002375749972653678669),(119,14314799515183727394820),(120,9408681737044121247788),(127,28683330122368432716989370272080975888405676294150),(129,12281905192),(131,255924466289007791127670959016845175773806136389664774),(132,1211526579919355970),(133,13134563722822712401956),(141,968374536876777616),(142,4605269960899894220033884055410376224876412934),(143,963870386419851410),(145,1059715363866708164164033257508),(152,11584834534455803985946),(155,4694590012620844040050785338012601356793847890),(156,12819325111),(159,316950433158339382339982499913),(164,14056981990751726837801),(166,2535541388632621027711233607344187),(168,130872529246178565155037220),(169,130855172620390),(171,513179209699704758520252701556231467884629),(172,4683326648162352073037307008824012457335980038),(173,9408911437119402352684),(176,869298093987930208),(178,118208171548768),(181,741808666474515009852708887067441803436170799817081200646),(182,106115557187628),(183,703177749821822151431014260755),(184,8539431769869788417071105511800919),(185,7932883670949271076960),(187,869298094726373545),(191,8117414157133011845148),(193,106390194929469984315006999),(194,7416352313939464454240),(195,124825944788752548711850034),(197,905307647674294368),(198,869299194304979095),(199,7084410014100092207265),(200,8117504251666353037408),(204,703177749821822150881258446868),(206,871548476862227118711416021021),(207,69288463701942478093005484225485578246),(210,96718788228421267281387537),(213,114852565058374337016012860),(214,881463181548208092644098457640),(216,237703832053155936910694285318),(217,765704856392720486),(219,95668317429856),(221,37782916796574630708518941),(222,56523407124686997585592364),(225,88520954478620),(227,12544195846072802246685),(228,106113677393948),(230,88520954880096),(231,106113677860960),(232,106113677795424),(233,7010586973268402184276),(234,114852675792889672121458773),(237,7933005281335362920566),(238,112),(239,124825206662251983023669283),(240,104465886912675),(241,68174083399725),(242,7010609527556194730137),(245,4203964087355646858027189387385226787665141845),(248,8560262138234951475336),(250,7896026185206296133657),(251,106115624296608),(253,11074297900),(254,11342749740),(255,871543943390394555002683662365),(257,90719508168748),(258,756695457980252205),(260,1022569000003632902621381337123),(261,2150158270166174264547489607942172),(262,113643749955258445749559369),(263,108203030288100962167349295),(264,63),(265,10847144907794660253730),(268,92919941062758),(270,70125113921495876399997030),(271,100616656707686),(272,16040452198),(273,96218475946086),(274,100616522457190),(277,819750800968704103),(278,100067035111527),(284,309519165776233362133256470587),(285,60755643725612269060653152),(287,102816082649132),(289,14020102025498287628333),(295,2150098839976533167854894152990724),(297,3166831053069703132748883200831401373210902534),(298,6899843476025091342380),(299,102815814148140),(300,95668988559405),(301,2535600817613446976234896474202141),(302,95668317397088),(304,869297544702009372),(305,2535600816102178967186979303006237),(306,2596457946921479298736984867184665),(309,477901681540628667608601788460),(311,837738258221211693),(314,97317853175852),(315,6936768498718703976492),(316,8707709976289287110700),(317,11585001168741595570202),(318,8053923881),(319,12886147172),(320,8707709976288884260908),(323,117657945423937),(324,2596457950851595089189845837652009),(325,108203214755541699262930991),(326,484597983728557160397603940590513384341585),(329,1032480683002389265719606222889),(332,16040419431),(333,534850852541200400581133541472),(336,11275206761),(338,1148524020468809772),(341,742796666782169733297973993489),(343,1032480683002389265716452073501),(345,911162558709718157058575278097),(348,111225344855152483302383633),(349,97318121750572),(350,105565331324982),(351,421986028052827891150912988506511146147890),(352,106114751733804),(353,972870438983245957),(354,106114751537196),(356,8053506088),(357,864788446912315437),(358,309519165702428382435561971741),(361,38690238323562511285649468),(367,110511187435616),(379,309521584181328978241515167829),(391,7416415369282788139110),(402,2596448046424401973994289273085988),(405,59488916131983744046680402108340305954),(415,65289927264458114644082790),(417,911162558709700141009657503785),(418,103365435621420),(419,12685107244),(421,1148520721598980198),(422,12953559084),(424,12684861484),(425,864795044787486765),(430,911162558709727164258098454569),(434,7933005268139209949286),(436,12616769557),(439,886420382720331309042683936869),(444,62642262883220053145554774862628200454),(447,32702415033070578003093229486564827089663913148420),(451,14020088508101597700156),(454,7084238822330750910504),(455,131403116462125),(458,1032474637598514425730978979908),(466,567654128950383091412097943857872195223637),(467,7121285486198257819692),(468,30529029805961730265759748),(472,106114751643692),(474,7121298999746523037740),(478,103908144267308),(479,65289890285401574774874257),(480,1049453621874057312),(483,179226167279687),(484,179227241021511),(485,118210990497894),(486,14362935495),(487,128106594902118),(490,11476983853),(491,309521584181328966144806576173),(492,70124781871092051637207085),(493,124826203092707527279206455),(494,855787295844098092),(497,106115154387097),(498,1032498816742150068813091741769),(499,968374535467466848),(503,106114214690860),(505,90170490822700),(507,7221280614359363798183568682098724),(508,92919269892140),(511,14020390289410886205485),(513,1941723),(514,12544330956260780974100),(515,128107467563177),(518,105565599014957),(519,131407277252710),(520,309521885859327508242703425577),(524,7416460396481895006304),(525,100065759666260),(528,6752269528935523483692),(530,497711139873260022625796276278),(531,114854815628714669504954413),(532,60453043250254894217355336),(533,100616455266451),(537,92370050900013),(540,12396644407632368042000),(542,106115624149036),(543,114912723607648),(544,114912455172192),(547,12544200349672429297683),(548,981888085410471980),(549,103364361756716),(550,8560081976654650449964),(551,917544),(553,1148524018119999532),(554,109961363914817),(555,963863239258193974),(562,279804977465557526442846486548),(565,103368729025237493637333062),(568,118761685704851),(569,1032479775533247787902085439517),(571,2596457951153642076658263593918500),(580,65289927264471310797054048),(584,111225898279995991730429997),(587,309519165960682791220285775897),(589,109959283679257),(590,119311441666144),(591,119311441272928),(593,119310501748832),(596,1032480683002389265717794283561),(602,124826092304153396034289690),(606,14020102025498287939675),(610,1783450743219552262),(614,871548477452536439868466921501),(619,7221379649562506696173298448048133),(621,106115086336028),(622,121509793472608),(623,121510666272797),(628,1648378493627318318),(629,2080897),(635,316949224232528779857931640873),(636,120960775880800),(637,120960239009888),(638,7674714822310257369228),(639,990910679237263456),(651,195720318050340),(653,113643639274794003492151369),(659,1071984269093052518),(661,869295343665283174),(666,13134545706773861965860),(669,21436195036172093023793642868339974214),(681,118210990096486),(682,968384433085554790),(685,1193512181409873986),(698,7221379652282700511306904238661652),(706,113643749955258445145579593),(715,16040444007),(716,12886392873),(724,4103511359879034376755541690397597659153285136),(735,174245343525658697456788760473825303666694),(736,15532708014095745040434),(751,2535603288355037357259617449910313),(758,38690090803652566576316438),(769,14351864145614343290884),(770,1751958535203815490),(771,14499438098204019703812),(772,14647012050793696116740),(776,15089733908562725355524),(777,1841997538375368710),(778,3252489),(779,15827869416879370706970),(780,3514709),(781,3547417),(792,1765436344710070278),(795,1769972933713297474),(798,32702359268957250212457692545293912996525304233988),(807,114852675792889672457035836),(809,3547421),(811,3481969),(812,871548477452536442068228349969),(813,3186983),(815,3252519),(819,3547433),(820,3219755),(821,2292174757820739162940200003551238),(823,2535558722512516134796365530431500),(824,2596457951153457424542452978843660),(825,3547437),(826,3383607),(829,3383611),(832,3350847),(837,3547457),(838,3187015),(840,207996898847158481117142654980),(841,3252549),(842,3187055),(850,131403519107230),(851,7971868421699069449160649796501540),(853,6752301057431114293353),(854,3006801),(861,14610105065593773359110),(862,3449173),(866,3383639),(870,7416352313939464470624),(871,89070240825444),(877,89070240825428),(881,3514721),(882,864780198695960640),(883,977365239832690760),(886,3449189),(887,3121509),(890,3383655),(892,819748051988135990),(894,89070240825464),(895,729666712316706840),(896,89070240825468),(902,7121226922909756457096),(905,309521886523486867637536489532),(906,2150123604822501335320604474130436),(907,59152755433118627688743013153593409540),(908,2596457951153826530584904748990514),(920,2535603291982183773509575847911444),(923,316949828990609012000148881444),(928,13872496541113680404567),(930,100616656568422),(931,109959283810407),(933,7933005282983690838118),(937,7010586987014646595686),(947,117659959255191),(950,104465886945382),(954,6899843476025359777836),(955,1044935730206630024),(968,262470491963644302907209203716),(985,968384431072108646),(998,111225344823623436009480237),(1010,13134590743870720811049),(1035,7416352317238737576038),(1040,316950432973696283623354155034),(1052,13872496541113814548545),(1059,102262970998904),(1061,12544200349672429264915),(1064,83570937225257),(1068,3763460089245669244944),(1074,12544222866021097381913),(1078,120960775757920),(1092,14631403644),(1114,7221379655909810011544118534676500),(1121,1148535564469084262),(1129,855784545856987280),(1132,2292179711696774761222180664901661),(1134,871548476862213607912668135453),(1135,7416352316139158839398),(1140,3416405),(1141,3481957),(1142,2596457948433448315573356393431088),(1145,3416445),(1146,6235720156976914792593),(1150,113643749955255696165109847),(1151,14020102025496744124445),(1153,17114341559),(1155,3449209),(1156,871548476862227118711416299549),(1157,104465886814355),(1161,963870936913961112),(1163,33615965060128384980113481214066568332254124425222),(1164,977391630326628438),(1171,114852675792881974466060317),(1174,17114341563),(1175,102258675392541),(1176,3416421),(1179,100616119697552),(1183,7121298999746992775321),(1185,114852675792878126175363117),(1186,316950432383413983513506349088),(1188,14056905430107817787460),(1191,15348267596607023546456),(1192,12544348967910376710169),(1193,88521357598816),(1195,140200014766233),(1198,106114751733918),(1200,871547570758171728897123156000),(1203,96721112950556404138606640),(1208,14020102025499026227260),(1210,118761685852262),(1211,106114550341785),(1213,309521886523464344141237518396),(1216,102258943959085),(1218,94905178138069340432818202),(1222,963870936712544405),(1223,1076487866035806344),(1226,103367511432038939215175702),(1227,13872514559910437724247),(1235,107598382910851810972770345),(1240,118209782268057),(1245,104465886945443),(1246,118210252169369),(1247,20771662155537440301522509057554415676),(1249,12544240881519320178708),(1252,102762421346442267177754649),(1254,972895730301067417),(1255,13134568225872584286281),(1257,118209782268051),(1258,105564391800953),(1259,2596448046424217520074248543731748),(1261,20106967040385967671505755085683925024),(1262,12952928310),(1264,2596457948433374528592112544874544),(1266,15532644956004581916740),(1267,14056833363716612964372),(1269,14020088508101597437981),(1270,102763306790159455309414420),(1271,761200156850913382),(1272,2596457948433116197610038185394196),(1273,309517654655852345188011106340),(1275,107599010140682713744089156),(1276,14020102025498287677499),(1277,316950433490362758519331454996),(1279,14020102025497549430813),(1284,17114292407),(1285,864762055344726080),(1286,7416415369282788204646),(1288,13909421561056030588988),(1289,8389500973),(1290,103367511405016791560798230),(1292,1032480683002335215376782622780),(1302,963836847422382165),(1304,316950433158348394485227413540),(1306,824246703007883400),(1307,118761685459091),(1309,117659958976631),(1313,107598567364772951415431209),(1315,972895730300870809),(1320,140203706032315),(1321,13872528070709923864664),(1323,13134617770966043172905),(1324,309521886523486864888958820437),(1327,972878135094853780),(1330,118210252169375),(1331,963853891261898837),(1333,118210252169363),(1335,8121032745),(1337,1032480683002335215376782557204),(1339,107598567396306946577735716),(1341,13134590746069945851940),(1346,2596457951153642076651117640908836),(1350,14647165196274395291652),(1353,13134568226422339739683),(1354,119988322832710093093519364),(1357,83571206201385),(1361,1531274456747122755),(1364,106115556016156),(1365,20771662145633012813227876524625338397),(1367,163421384956286111873895546884),(1370,13134563722822712401961),(1371,14056833363716612964420),(1375,7896062250843532353688),(1383,2596457951153642117196160751337520),(1390,14056968488198980911154),(1391,102266796204086),(1392,2190757759251544686370865824809028),(1393,7708197101385844333972135791304749),(1394,869298093518225553),(1398,534854781217969167059612000392),(1401,316950433453518819314602049624),(1402,14020102025498623565884),(1404,7708197101385844351988185783042116),(1405,2596457948433226900589728927948841),(1407,20771662145633012960815346511126167597),(1408,982944339723124794798035222532),(1412,972864940955304072),(1415,2596457951153199170125421045161996),(1422,105015105847459),(1428,8560194570494699405465),(1429,108203214796077944535818278),(1431,13134590746619634556964),(1432,13134644792563942072356),(1436,864791195288543296),(1439,316950433490434824910536146980),(1445,2535603290470288584192343247396889),(1448,12282282143),(1449,881516071130456509336536031252),(1452,972895729294188692),(1455,102762421305909871135760404),(1456,534854781218009700555769921681),(1458,114852565058374337016070204),(1461,13134644787066249257001),(1465,13422764137),(1467,12215189569),(1469,983149),(1475,8658067521),(1476,107599010140682712871411717),(1478,83571004678233),(1480,114852565098913881561800764),(1484,905319193217540233),(1497,1148536115432972441),(1498,8658034753),(1500,92919806705784),(1502,89070710726776),(1503,761199056936648728),(1505,864780199165861952),(1506,113643749955258444944179241),(1510,864784048261840960),(1516,2596457951153937301127937294794812),(1518,102763306898245296610058260),(1521,972878135094829192),(1522,6510288983),(1524,89070442086428),(1526,911162559152462532824600518697),(1527,10201079849),(1528,10201563201),(1531,92919806705788),(1532,13134568225872583958569),(1535,59153242270379607570387240501977481252),(1538,113643749955258445145481289),(1540,761192456376385564),(1542,102762421305909871135793181),(1544,911162558709727164258098618413),(1546,105565331456120),(1547,100063880618049),(1548,963870383936290881),(1549,109963377180737),(1550,7969961801734012739720),(1551,819738703185846296),(1552,1603340847951945795),(1555,4340913555048982131126227610738821),(1565,11953940561512800755721),(1567,12214345753),(1570,933445479712025428483052675117),(1575,777463219196383572383053946915),(1579,105564391800896),(1580,2251609940124371713167009396408324),(1585,14020102025498623172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2189387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf72033c0f10035 0xd5c1ac8827068e 0x34c11581e68157 0x2e405340b584ae) (w 0x112419381550806 0xd1c12b81bd0446 0x360fd800d002a 0x25d200ac4530159)) (q (w 0x17d44fd88a50dce 0x1bb445a8875002a 0x178439c86bd118a 0x175c44b84d516f6) (w 0x6c0068827066a 0x38445c88cb07e6 0x1f6205cc1fb05c2 0x2e442082f911be))) (q (q (w 0xb8407088b510ea 0x22e4462803d101e 0x178439c86ed0d7a 0x175c44b84d516f6) (w 0x232c0068827066a 0x2e60fd83f30036 0xc5c3ec82470365 0xd3442080ab05f2)) (q (w 0x1784399867b0172 0xb3c44b8b7b09aa 0xcd42eb803d101e 0x6c465800d104e) (w 0x128a006c1fb07e6 0xaec1c88b090352 0x1841e7844d0546 0x22e45578a8480c3)))) (q (q (q (w 0x50c3ec806110ea 0x1a2c4c2831705f2 0x23fc399873f0cf6 0x2ef4462876f10b6) (w 0x175c00e8b87001a 0x18601e880f06b2 0x912055c03d0b31 0x4fc0328875079e)) (q (w 0x229446182bb014e 0x4f406f8111021a 0xd6403088210dfa 0x6c41384d5059e) (w 0x1f641fc81fd04aa 0x22e444b8b7b0156 0x203c42080ad170e 0x345de88c5007a))) (q (q (w 0xc741af824e80c3 0x37a055c2cf04f6 0x2ac09e84b308d6 0x184408e869d0792) (w 0x1ecc5c48519114a 0x21d433d86c50dda 0x141428187330e72 0x193c54285af0b76)) (q (w 0x15143b7885b08ee 0x13aa055c5d70196 0x2e61a685f5054a 0x2e40558009104d) (w 0x22e45bd81e9112e 0x112c17087d90dfa 0x203c030834d07de 0x345de88c5007a))))) (q (q (q (q (w 0x2b419d806680c3 0xb8410180091082 0x3bc22d40678652 0x2a4c2218be50c06) (w 0x186437688a51712 0x21d409187390f66 0x48402084c703aa 0x1514065876f10b6)) (q (w 0x210405c8015112e 0x209c2eb8335065e 0x7f410187d900ce 0xb8445c8b7b03d2) (w 0x2ef446280610652 0x100c057400d801a 0x2d422482c100c3 0xcd4420882700cf))) (q (q (w 0x8aa055c8cb0676 0x165c1c480af02b6 0xc9c0aa8403163a 0x11241ee806703ce) (w 0x18f41ed882704ae 0x2cbc45a8511005a 0x1bd435e86ed0aea 0x2ac2f187330e72)) (q (w 0x2dec26a85310a02 0x75c00d80e11172 0x80c37e83f305c2 0x172c462876f10b6) (w 0x225c01e880f001a 0x752033c8cb0896 0x21042298009108e 0x1bb439c82f9015a)))) (q (q (q (w 0x7a40fe8b310fb2 0x3cc17088b916f6 0x231401e880f00ce 0x19e44b88cb001a) (w 0x23145c380b91081 0x19ec62780068157 0x208401687330286 0x15cc11c8b3f0c9e)) (q (w 0xb3c17c88b90bae 0x6c420882706b2 0xca41a8834d068e 0x232c00680ab00ce) (w 0x203c3b7885b118a 0x8c41364007807a 0x92c16a8a9303be 0xd2006c1ef0a0a))) (q (q (w 0x2c2401d833f13de 0x2ef403589190e96 0x229404f83cb079e 0xd61218006805b) (w 0x2b201dca510159 0x2ecc405403d925a 0x17142e380ad113e 0x224c02783b080cf)) (q (w 0x27fc00d834f127e 0x2b41b889571176 0xe5c122404f91e6 0x80407d82c305c2) (w 0x224a055c06b0942 0x3ec20c80af8916 0x1ac055852f0ba2 0x15405640ab80ce)))))) (q (q (q (q (q (w 0x2dcc04c88de80ab 0xd2c2eb8822816b 0xbf4405800b13f6 0x224c2fa88b914a6) (w 0x2e6056827f1076 0x1f54065c3071171 0x29cc39180b9019b 0x224c26788b70bea)) (q (w 0x32c41d40b99076 0x80421586ce8197 0x202c3bb8a0d043e 0x22e452982fd079e) (w 0x1c8c06587d500d6 0x9fc41d88b70bea 0x2440158a8c8197 0x23cc50c8af5070e))) (q (q (w 0x1772015c4c70bea 0x1794056409195ba 0x35611f80d481a7 0x2b206bc3490035) (w 0x163433540df9412 0x6e460e40ef8b12 0x1ac3738b2912ba 0x5d2078c46307a6)) (q (w 0x2b2086c0e90346 0x63417841119206 0x354056411d85de 0x4a62fe88b681ab) (w 0x169c095c5870141 0x50e0db801a825b 0x5563fd83031081 0x55201cc3070071)))) (q (q (q (w 0x5c1504155987e 0x5d6251848882b7 0x822052c3410149 0x122c0e9418d85aa) (w 0x8601086908327 0x7fa0d9c32f0471 0x17ec10641b78992 0x6f62a2835c8373)) (q (w 0x4320e9c5450685 0xf8c613410d8992 0x6012800083af 0x3aa0efc4811695) (w 0xab413140eb89a2 0x7fe19e8aaa83cf 0x23a104c5c906f1 0x1674146408f8b92))) (q (q (w 0x88e47983a4841b 0x5620abc25d02ad 0xcc407f41598666 0x89e1b880ac81ff) (w 0x2b2114c36b0159 0xe04056422b8706 0x8ce1b980ac8463 0x2b211cc3750159)) (q (w 0x53c00d40ad86fa 0x52e0a5801a829f 0x6a07cc0f90035 0xd3c00d40f581ea) (w 0x7060e0801a847f 0x6a0dfc1bf0035 0x3f400d41c5838a 0x3de07b801a81fb))))) (q (q (q (q (w 0x6a03fc07f0035 0x6d400d40838106 0x91e26e801a836b 0x6a127c3510035) (w 0x5f400d417b82f6 0x6e0bc801a82fb 0x232044c15f0111 0x57c1a9408d82be)) (q (w 0x16942c380d282bf 0x8ac05d41798cae 0x234c11880a684ab 0x1d04111872284af) (w 0x212fc4c70a82 0x3d43724001867a 0x2164234426381fa 0x3dc09d427b8886))) (q (q (w 0x4e4050406380c6 0x5f6041817c81ef 0x16d45c8832907c9 0x151c49888f30a22) (w 0xa361d988410ae6 0x27545e6821f13a5 0x38419483e705c2 0x186439c8b5f12e2)) (q (w 0x27dc3fd86f10dda 0x16bc2d885c7106e 0x1c8c2e888fd14a6 0x10424783b3051a) (w 0x15cc42085ef0a8e 0x1504608428d9076 0xa562b38b52851f 0x2f12137c26f1195)))) (q (q (q (w 0xa5e2a482930e46 0x210a111c223129d 0x28442e8429d97e2 0x1e0417e87988543) (w 0x47a0aac1550f0a 0x47e09d8133093e 0xa8e11c8233014d 0xe82152cc171085)) (q (w 0x1e2a153c1c9047e 0x2b8215ac49b091e 0x16bc2d880c30766 0xb46180880a856f) (w 0x204210ec21d12ed 0xc0c3cd42d58606 0x89c4de88a685af 0x13842ad42d98b8a))) (q (q (w 0x1024218846700b2 0x269c28c81d30b76 0x24c432b8237156a 0x1c8c39486c50cce) (w 0x15dc47e87210e5a 0x232c16c85490bf6 0x22ec09d81ef08f2 0x1c0400e80fb00ba)) (q (w 0x8944538101021e 0xbbc4de82f1040e 0xab4054812110be 0x14ac0e58227118e) (w 0x21d200ec3e30fb6 0x2dcc0ad88b90a86 0x72e17e880a80bb 0xd7c35d8b0104a5))))))) (q (q (q (q (q (q (w 0x204419987f885b3 0xbb61c780a085cf 0x22ea17ac0f905c1 0x226217cc877000a) (w 0x6fc49b430d8916 0x245c018412f825e 0x4044ca84e509c2 0xc6299800b0b86)) (q (w 0xc417889670265 0x1ca4362868b0cae 0x14cc2e887210e5a 0x1ac0f188991176) (w 0x217c3b98039054a 0xe2c18685ff0b86 0x127c523403185f2 0x171c005881083c7))) (q (q (w 0x107427f42f98b8a 0x29c22084fd011a 0x4544ae804d042a 0x127c0e786cd013e) (w 0x45607c827e813f 0x1b3a10ac2fd1171 0x4e422583dd1216 0x9fc1a382151016)) (q (w 0x1db401c42158716 0x112c12784d512f6 0x227c087847f0d9e 0x30c45c89bd05e2) (w 0x85441185d7065e 0xc361c5827f1176 0x171423f86ab04b5 0x30c01c800b0576)))) (q (q (q (w 0xc461c5822b04fe 0xc4460483070fa9 0x85441188b9061a 0xc361c5827f1176) (w 0xc4e127811505c1 0xc4c18889bb0071 0x22e445d830d03f6 0x72c10a88230716)) (q (w 0x4e40f242159172 0x85610a88b683cb 0x8145cc823103c1 0xbba0f0c0630276) (w 0x35c09c832107aa 0xc3611882ee840b 0x8ac09788f504ad 0x1b3a097c2f114be))) (q (q (w 0x21ba188c20103f2 0x17440218a5902ae 0x90429788b71426 0x4e417588230bae) (w 0x44c005847f0b8a 0x614263814c82af 0xfc2f683af10de 0x208c367820700fe)) (q (w 0x35c4dd876d05de 0x19418882e102ae 0x43c12b809d037e 0x110c09781010226) (w 0xbf4405800b08fe 0x22ec06182150252 0x22e41c58115019a 0xbc201fc38b04fe))))) (q (q (q (q (w 0x4e43b6407f8272 0x1d1c2648136813b 0x1d1412e80c500a2 0x1ddc367810f146a) (w 0x118c48385d10a5e 0x2c221847f0b8a 0xac05c405180ca 0x21bc0c588b70196)) (q (w 0x1b3c10380fb0bda 0xbbc080810f08fe 0x2c3b688d31376 0xcdc429813900fe) (w 0x30c0948215007e 0x9fc18387d51176 0xe2015c1cb0716 0x202c1c5827f0016))) (q (q (w 0x144053407f85fa 0x10ac485821b0456 0x38417082010622 0x202c03f8bdd0072) (w 0x109c39c86bd05fa 0x22ec26a802b02be 0xe2c09480c304fe 0x22e410a803f066e)) (q (w 0xfe0e88ae48057 0x222028c3010fa9 0xb14151407f883e 0x2e6113811c8113) (w 0x202c01581111075 0x31418188b8818b 0x32e1518398818b 0x2dcc3ea80810ed9)))) (q (q (q (w 0x14e02981268103 0x20ec04c8a6f0101 0x8ea040c8b90056 0x10c4114099839e) (w 0x22e403384850452 0x1c41d8886f116e 0x3e411f82e100aa 0xac41d80c50f26)) (q (w 0x4ec24f889e8087 0x1c405380bf0086 0x73c1ce82910132 0x20ec11f82e100aa) (w 0x3143c980f90056 0xce05f80328087 0xc0410382ef1015 0xb840f488b9046e))) (q (q (w 0x8fc02183a0817f 0x20ec0628793039e 0x15402840438056 0x3143c9802b1076) (w 0x1f41d340519172 0x96c391882311e6 0x224c23f84d50ba2 0x14440583e7113e)) (q (w 0x19c02a87d514de 0x73c45c88b70bde 0xac41d80c50f26 0x11fc44940518086) (w 0x2041f385d1113e 0x241c062879300ce 0xd044118c630e72 0xd3445b88b90bde)))))) (q (q (q (q (q (w 0x336015883b00a2 0x614437851b1125 0x33440583010faa 0x208c6318739120e) (w 0x19c028834d0682 0x73c45c88b70bde 0xac41d80c50f26 0x20ec188809e80a3)) (q (w 0x3ec07986cf0056 0x1ce435e8405113e 0x22e445b85ef00fa 0x14444984d501c2) (w 0xd3402180c50f26 0x21bc18087d500aa 0xac41d80670a36 0x1e4c44988b71172))) (q (q (w 0xec4030409f818a 0x208c1a681650892 0x101447f807d113e 0xac41d88e911e6) (w 0x38445c88b70bde 0x135407d80f30d9e 0x3143c980511126 0x28b42e840438086)) (q (w 0x21bc405808102ea 0x10c391851b013e 0x3143c980671126 0x22dc2f7802b1076) (w 0xd7c42c40439172 0x4cc0808a1505d2 0x25741cb82070302 0xb3c0358b29102e)))) (q (q (q (w 0x227c02282db00a3 0x208c437880b00ce 0x1ccc36286750682 0x1b8c32c87390d7a) (w 0x17bc1a6807d0e7a 0x3143c98055047e 0x122c263802b1076 0x18645b80431172)) (q (w 0x1f5403080ab06c9 0x294c2978a6f0102 0x21bc2f7848b0ba2 0x19c02188b70372) (w 0xac41d80c50f26 0x22e2030c8931172 0x2fa040c043015e 0x8a434784591876))) (q (q (w 0xbdc52c86050b6e 0x208c07c8893098e 0x318c4f584bd085e 0x284c07282ad17da) (w 0x22dc2f7806710a6 0x23a439686670086 0x1ca432b872311e6 0x1f54537808100c2)) (q (w 0x1e4c015883b00aa 0xb42033c8b9018a 0x17bc0048823009e 0x1843918043116e) (w 0x19c45c80550faa 0xac41d80c50f26 0xd344f5823e809f 0x18439188f3009e))))) (q (q (q (q (w 0xac41d88b70086 0xa8c05d402b9176 0xe84044839c8087 0x254021404f8382) (w 0x17542eb820a8087 0x2be42ed8027076e 0x1b9202ac8f31262 0x112c170810f03f6)) (q (w 0xc043fd406194be 0xa3441884a300c2 0x20fc12780c301f2 0x24c44798ae280c3) (w 0x1542f140678e46 0x30415e405591e6 0x2262e288368103 0x256420800717dd))) (q (q (w 0xe44ea80611085 0x8c43a94061812a 0x4d40538b6b021e 0x128c031818b0dda) (w 0x4fc4a188750e72 0x18e5c388c50386 0x8c2e9810900f5 0x119421a8a850cde)) (q (w 0x64443a40238766 0x12e426084d10046 0xce415481ef00c6 0x74c216885b0386) (w 0x23142a284a90e1e 0x229442080c3170e 0x305403780f907ce 0x2fbc03088410056)))) (q (q (q (w 0x782011c8cb1082 0x128c170817b0296 0x20c4194840d0972 0x11fc1468289052e) (w 0x17140e180610056 0x3e42cc83e7106e 0x8c2f7803913aa 0x8c01c883f0186)) (q (w 0x8e01180391086 0x1863e280390fb1 0xa6c02540238046 0x27345e1822b044a) (w 0x12e4d88b59137a 0x17bc031c5730445 0x2bfa037c47f0b8a 0x4e2bf83b30026))) (q (q (w 0x152441b806f107d 0x30c26a88410056 0x127c025409f8046 0x12c04f88428097) (w 0x12e2cc884113aa 0x4a04fc4d500dd 0x13a2055c44308fa 0x1f9414284390d5a)) (q (w 0x9b41fb8ab51486 0x1ce433986ed0556 0x1c3c60889430e7e 0x135423985f715f6) (w 0x151419b82a903de 0x30c01588cb0aee 0x12c0118307000e 0x2fbc0258307118a)))))))) (q (q (q (q (q (q (q (w 0x612011c0610096 0x2052025c1c301f2 0x461318011010e 0x1bb414082951061) (w 0x1ce404180690d7a 0x8c408d82bb0842 0xbcc4c68b510022 0x55410b8a0b05de)) (q (w 0xb8417a80e104c6 0x8c01581fd049e 0x23f2008c0c31082 0x1fc13b40618bde) (w 0x144203fc44b04f2 0x1ce438c86ed08a2 0xef42f185d7059e 0x8b4280807f0652))) (q (q (w 0x1354122823d079e 0x37203fc06b03fa 0x176a057c2bb12a6 0x88c2d685b113ce) (w 0x15cc26a80e90926 0x9e205fc5ef0a82 0x21426f840305ba 0x734064818b09fe)) (q (w 0x1fc1e783c1045a 0x7f40158245047a 0x88c057806b093a 0x1e14005838d0b8e) (w 0x1bc4188837017e 0xa342b985410bde 0x4426a8841045e 0x4601580230186)))) (q (q (q (w 0x21042e285c70719 0x46008883e80df 0x210a03fc21b0619 0xa3441f40118022) (w 0xe140ca86cc810b 0x34c05d829f031e 0x2160428830815f 0x16dc00940c58186)) (q (w 0x4e26a833d03fe 0x91416181e30d49 0xf3c1b283cb0a4e 0x2ba064c06b0946) (w 0x27a066c2df012e 0x3ce41f80dd8a82 0x31601180cd0189 0x2c04280f30095))) (q (q (w 0x30c0118841018a 0x14ec2e840858056 0x123c2a083c50412 0x2160428842818b) (w 0x1e42066c54102b5 0x176c1dc81ed0baa 0x212c1ca8bff004e 0x23cc49888e90afe)) (q (w 0x552013c49301d6 0xe3c19040eb810a 0xffc058813901ee 0x18439188f318c6) (w 0x17bc01588371226 0xf62058c8431082 0xf3c10f876d0462 0x8145e688150136))))) (q (q (q (q (w 0x20c4058849d08e2 0x8c01585ef051a 0x210424980eb0022 0x4642180850f0a) (w 0x20fa058c22b14c9 0x20fa008c0c30022 0x210c3c28841017e 0xac04280110186)) (q (w 0x13542d882a08023 0x21619e849304ca 0x7f4075c24f05e9 0x150404f8c1881e7) (w 0xa940798017013f 0x8bc0814109800e 0x15042b982a0821f 0xcec26a80170227))) (q (q (w 0x11fc2e285f301e6 0x20a208ac00b021e 0xca419681fd03ca 0x9740f5800a8237) (w 0x1c5c0ec8130823b 0x59c3c8882906ae 0x1dd43b680e701da 0x270c0e384590ad2)) (q (w 0x21dc1d98029011e 0x24c4606807f023a 0x1c84391867b11d2 0x110c2fe854111fa) (w 0x2c087847f0b8a 0x5c08d885f0ee6 0x30c084811501e6 0x23e01287988053)))) (q (q (q (w 0x30c0478025183d 0x27e406f878281db 0x1842b9872311e6 0x5c2f9847f004a) (w 0x1e6c14380ed021e 0xa606180250052 0x25c231800b015d 0x2c17e880105be)) (q (w 0xadc045409788c6 0x123c079833b09aa 0x30c2a08573012e 0xa400380170be6) (w 0x118c0058007054a 0xac01180110052 0x25e04780c28117 0xebc29083c30031))) (q (q (w 0x8f42808511040e 0x1a418786f50dda 0x11e415a87330e72 0xcec26a81130bc6) (w 0x3042b985410be6 0x5f200cc0250f36 0x3c043824702ba 0x3f407a84030dfe)) (q (w 0x50c04183450502 0xaec0538019049e 0x5540fe80b100fe 0xac0118029012e) (w 0x22c00880c3004a 0x2ee2007c023002e 0x35c170817b029e 0x33c0f983a88033)))))) (q (q (q (q (q (w 0xd644108a850122 0x6441382cf0bae 0x27c416984b909a2 0x1741d9847d0156) (w 0x70c07c818510ea 0x17dc19c802b0afe 0x662e684430ede 0x1ac2518aed0d99)) (q (w 0x2cac10689e08053 0x86429784070a02 0xb2c11e8245040e 0x2ef45b08bb90146) (w 0x15fc0c280db0052 0x128c452880f0b9a 0x4ac248405d80d6 0xac4a1873b0cae))) (q (q (w 0x263c05040878bee 0xe441ab80870a5e 0x1ac02e819704ba 0x21d437a868b0dda) (w 0x4fc399873f0e72 0x203c00c84d51286 0x8c15885f7114a 0x6600883390056)) (q (w 0x5a02ecab70bc1 0x40c46580230032 0xb8200cc023045e 0xbf43fc81e901ae) (w 0x306c2f983d7064a 0x27c0e180f9030a 0x19c60240879476 0x19e2f985470766)))) (q (q (q (w 0x2062043c087002d 0x4742eb8429013a 0x171423f88fd0e26 0x19c00b807f0016) (w 0x17cc043800b0b8a 0x44011802b0672 0x311447e40878032 0x54c00b8bb50b0e)) (q (w 0xecc1e68003043e 0x1742001c47f07a6 0x1c045fb80b5176a 0x1ac08e82c317c6) (w 0x97400188770946 0x229c23f82a500fe 0x8c00c808705f2 0x23b2001c02b0022))) (q (q (w 0x1bf200ccacf0b6a 0x21e1618173163a 0x2ee424f81c301f2 0x65c07080868117) (w 0x1af43768391116a 0x1f439f87390d16 0xce424f808b09aa 0xd5c2fb82b11772)) (q (w 0x21c0958018810f 0x28dc15885f70a86 0x127c1d983390afe 0x66c2d44019802e) (w 0xd5c2908391034a 0x161c10680a10786 0x195c2888491076e 0x1cec37a868b0dda))))) (q (q (q (q (w 0x2784399873f0e72 0xac42fb853100fa 0xac28083390afe 0x12c00b807d89aa) (w 0x21d4016806b0b96 0xac40788cb0032 0x8c231800b0022 0x30c0078003093e)) (q (w 0x16bc4a489708033 0x15fc2a383b300ce 0x2002033c5f30672 0x170c03e408785fa) (w 0x12c17e86f90192 0x118c005808700d6 0x8c001849f146e 0x5c015801100ce))) (q (q (w 0x2c00c82a50046 0x30c011800308c6 0x35c55f4003801e 0x3742eb87830272) (w 0x5c2e28a670e26 0x23c19c828702aa 0x3c012879b0046 0x44001802b0186)) (q (w 0x170454a86b08033 0xee4228843903da 0x278439c8b3f076e 0x7c2eb809b0366) (w 0x81427f87830972 0x15fc3a187870286 0x1e6c03385f30672 0x140429980250182)))) (q (q (q (w 0x1a400b807d0562 0x29c0548441061e 0x11c403f80b1177e 0x6424e81550182) (w 0x1e6c047806708aa 0x8c015800f0006 0xe00880c3004a 0x10a003c0070f31)) (q (w 0xec4153400f893a 0x4605d80030472 0x10cc0388033023d 0xb841538099073a) (w 0x6611f81c901f2 0xc17187d910a2 0x2e426d40118022 0xc008801f847e))) (q (q (w 0x8e08887c08023 0x7da019c1111021 0x39c12940438452 0x1aec1af81b10c12) (w 0x62a025c18d06c2 0xbbc2958225177a 0x21d41ab804b101e 0x14641db83b301fe)) (q (w 0x1bb415584d70216 0x19ec32986730d7a 0x1044399873f0e72 0x10c41385d70bc2) (w 0xcf40e7827d13e6 0x1c3cc81ef0afe 0x216c001838b0056 0x21d2025c4d50ede))))))) (q (q (q (q (q (q (w 0x231445288b5001e 0x178439c86bd0dda 0x225c07484d503be 0x209c5bd85d7066a) (w 0x12c001802b007a 0x443ec88cb112e 0x461a680b8801f 0x1df201ec3410641)) (q (w 0x3c00180150602 0x1a618087da8097 0x1b2038c301001d 0x31c227871308f2) (w 0xe741d085d70546 0x10c01b833d0f86 0x1c43be81cf0032 0x171c17180030056))) (q (q (w 0x3c034804b001e 0x175c0958ace8087 0x5600a80028097 0xc00a80110f01) (w 0x1c5441040158086 0x140c282807700f2 0xab423b8b0f0b7a 0x1ff400c880d0bde)) (q (w 0xb9c3fc8adf0ea2 0xc1ab8229044e 0x7bc007857f0086 0xe7200cc02b002a) (w 0x6400181cf047e 0xabc387812c80d3 0x15242bf85ef055a 0xac00c806913ba)))) (q (q (q (w 0xc00a8043001e 0x6602180030046 0x17c194804b0f05 0x15fc2f782ad0172) (w 0x1e043cb82270a92 0xc01580190efa 0xcc00a8043001e 0x3a00ac0030086)) (q (w 0x1f0200cc0150616 0x6400181110606 0x1e62007c015001e 0x560e88479077e) (w 0x1af437688b5112d 0x2dec25c85e10e72 0x5cc43680e1002e 0x209c2eb8233093e))) (q (q (w 0x25740b083290452 0xa8c16f88750472 0x660158003001e 0x8e11c895d054d) (w 0x15fc1a640338006 0xecc01984d500ba 0x229400a88970886 0xb7c19488750032)) (q (w 0xac081879902c2 0x3c11c895d045e 0x8a441385d70546 0x49401740158006) (w 0xedc303846103e6 0x94c07f863102c6 0x664125824d0492 0x36432983170632))))) (q (q (q (q (w 0x1ccc39f873d0cf6 0x13540ac85e10d7a 0x15fc16785d701d2 0xca4153834d112e) (w 0xb243b7885b007e 0x540548827045e 0x8a411c82a312ba 0x3c015800306ae)) (q (w 0x11e41df40158176 0x37426a878f0446 0x30c2a085ef1476 0x2b7a00cc57f03a2) (w 0xc0c0fa402f8606 0x28ec00c802f0e26 0x3a00cc03f0652 0xfa017c0030046))) (q (q (w 0x5e439d4033869a 0x1b425c842d0bc6 0xcc007404390da 0xaa019c0030546) (w 0x4c3c540198032 0x127c24e80c3010a 0x150400c804308f2 0x8a400a800f0bde)) (q (w 0xc15181d1044e 0xcc19e802b0afe 0x2ec0078017005e 0x562a080168027) (w 0x13ec0eb841d0119 0x91200cc1d109fa 0x5ac0f4823d081e 0x3140698889094e)))) (q (q (q (w 0x229c42f87730aee 0x226400c843f002e 0x1e6c032802910ee 0x20a40e885c70606) (w 0x257400a88110452 0x8c19488cb0472 0x56151803f069a 0x19dc25c819f1131)) (q (w 0xb7c15f84f910ee 0x1dcc0158065093e 0x74440885c710be 0x8c00a82d7069a) (w 0xa8c414803f059e 0x4c46588110452 0x2ec0158003001e 0xaa001c0030222))) (q (q (w 0x2ce4420400f819a 0x112c372401396ee 0x4e41a383dd1216 0x45c2508a5e802b) (w 0x20c44f6883701c2 0x16fc35e85b10b8a 0x23fc19a873917b2 0x135441687570bae)) (q (w 0x21042a4848b0be2 0x26f404482968033 0x6440a8139002a 0x1e1426a85f10916) (w 0x1d442087c51086 0x5606180030056 0x662c381bd03b9 0x184c0a384e30c2d)))))) (q (q (q (q (q (w 0x1c0c38586090d4e 0xae40de84e90e0a 0x195c39e85451712 0x1ccc0068bf90e76) (w 0x92412687390dda 0x250c39f867304da 0x15fc15485f9098e 0x1dbc0ee81ef0672)) (q (w 0x7bc28b80f7104e 0x15fc39c86ed0032 0x131c4a1873b0cae 0x30c01580030bf2) (w 0x4c00a8039012a 0x4c00a80391196 0x4c00a80390206 0x340908c56801b))) (q (q (w 0x1f62009c00d060a 0x3400987c50612 0x17c42a08062801b 0x122c263822f00de) (w 0x210c00b80139082 0x20da00ac7850186 0x8e52987fb0aaa 0x154391830300c2)) (q (w 0x15cc4208541105a 0xac1468831017e 0x131c42084990be2 0xc00680c3002e) (w 0xac001800d002a 0x12841fa40159086 0x10b41e5806b079e 0x1040dd88391836)))) (q (q (q (w 0x265c22b800b0916 0xcec5b28739120e 0xbf42a084cf0ae6 0x1e02014c0f30186) (w 0x131c111402f8182 0xce06080c3171a 0x1c2a0802902aa 0x17e4006802b0ae6)) (q (w 0x2792014c0150006 0x178c4df87390b6a 0x17e426789268073 0x340148016807f) (w 0x132021c8cb0053 0x3bc12a836f0576 0x2c50688dd09ca 0x13d443b82fd1022))) (q (q (w 0x1bd437181b71212 0x15042e887210e56 0x17fc015885f0ee6 0x13240d4848b05f2) (w 0x10c00a81fd01d6 0xc014879b001a 0xa600680170186 0xc2411782fb0591)) (q (w 0x5600a8029001a 0xa60c184e51329 0x10e1958105078d 0xc9a025c3391195) (w 0x6ac0a7873f02a2 0xb840f488cb0dfa 0x65c039801a809b 0x20844a28671027a))))) (q (q (q (q (w 0xb3c46584c70bae 0x7e4026882706b2 0x180417081e90402 0x30c15885770006) (w 0x3407c804b0056 0x84a00dc0151082 0x5c4174865f0a02 0x1b9c08084c50b9a)) (q (w 0x4ec09982490496 0x6bc0d0806b062e 0x21d433a867b032e 0x175c3998739128a) (w 0x1dbc01a84c70082 0x209c1ac82cf1196 0x3e4025801b01ae 0xc300800d045e))) (q (q (w 0x210400a82b10aee 0x943cc802b0186 0x8bc16488410186 0x2b412c401b801a) (w 0x7e40a78323064e 0x9607c82e11772 0x6e006801b002d 0x210c009c0130185)) (q (w 0x1d2c40040358056 0x201c2e1804b875e 0xbf411180390016 0xce403384c704be) (w 0x122c2a085fb0aee 0x87c215404d8186 0x1560f48bf7165e 0x260402a80311419)))) (q (q (q (w 0x161c17e881101ee 0x195c3e6828f10ee 0x174439187291262 0x30c245804d05f2) (w 0x3e42a085fb0aee 0x54015800d006a 0x8a018c0030036 0x9c39183030e82)) (q (w 0x30c14684c71062 0x1d5c01585410bf6 0x210c3c28499105a 0x6c0018015001a) (w 0xbf404040238062 0xc245c684c70542 0x15dc013c3390186 0x8c14e85410bf6))) (q (q (w 0x6c00a80030062 0x6e00680170056 0xe4200bc0170019 0xfc39f868b0422) (w 0x6c19b81a91196 0xc300802b0aee 0x8e00a80170562 0xc629985c313ad)) (q (w 0x13c430481890989 0xa2c55184470cb2 0x1bd447486e30092 0x1c8c39581ed03e6) (w 0x20e44ed80310e42 0xcdc0d484c90916 0x14042a085770bfe 0x4ac14740358b86))))))))) (q (q (q (q (q (q (q (w 0x17441ab87290cae 0xfe2a085ff13b6 0x2b841d7800b0849 0xfc2d785b10b8a) (w 0x6a4264848b05fa 0xfe2a08577066e 0x30c01f80350185 0x5400680030056)) (q (w 0xd600b80230036 0xc2401a80270f35 0x5400b85770a82 0xc01185ff0056) (w 0x142148c1a804f 0x17141ab89da800b 0x2e005876d0906 0x125446c82cd1131))) (q (q (w 0x1417e800b1002 0x15042bb83370352 0xb343cd40058562 0xc24002878b092a) (w 0xac0118027002e 0x6c00a800d0006 0x2e2458222800b 0x9c4080828304f5)) (q (w 0x69c0b4813304e6 0x133c1504023832e 0x9e2bf833d0be2 0x10a01ac04710c9) (w 0x49c346865b0606 0x16c01080e30d1e 0x1334159803500ae 0x24c437186570a22)))) (q (q (q (w 0x7cc37a861b11d2 0x1c8c395872903da 0x294c01887210e5a 0x17ec2bb84990346) (w 0x862e185010a82 0x144c01188dd0751 0x8e07084c90052 0x4c3c280010185)) (q (w 0xac00b85fb1086 0x6c00a800d0006 0x432000c0051082 0x14d4288826904ce) (w 0x1b0c35f865311d6 0x1628089c90766 0x28c2006c10100a5 0xbd4137882703d2))) (q (q (w 0x232c2fa823f004a 0xc2009c22f089e 0xbd409d81e908f2 0x4c2fd823f01f2) (w 0x8bc0e0844f0aee 0xa64050401380d6 0xf6c4138229007a 0x14440f68897008e)) (q (w 0x1ce437a86ed165e 0x172c46589eb0e66 0x1404407885b0ede 0xc000801307c6) (w 0x8bc22785310aee 0xf1c1bf40158056 0x18c40ce802909c6 0xedc32c86070d2e))))) (q (q (q (q (w 0xe54371820f088e 0x204436286f511d2 0x7b40f9877310be 0x9c39087230e56) (w 0x13242458a530062 0x170c29885770a02 0xf8c06180178bf6 0x4c117844f07a6)) (q (w 0x54001802b0002 0x209c2c3803a8027 0x1ce43888243037a 0x232c2fa8b310dda) (w 0x4c00187d903de 0xac0ee85770002 0x6e24587ce802b 0x15dc17a81e90062))) (q (q (w 0x77400a85fb0056 0x9600980370006 0x1f6c012801b004d 0x170c01585310026) (w 0x4e00181dd002a 0x6e26d82270325 0x27ac45381db1021 0x120c18087390036)) (q (w 0x4c5fc84f70dda 0x15dc00a85c30bf6 0x4001802b03ba 0x15fc2f880308027) (w 0x232c02080c2802b 0xc009844f10ea 0x122c43440258056 0xbd40f480298062)))) (q (q (q (w 0x4001802b047e 0xd400b8868806b 0x15dc00083e30026 0x9422785fb0056) (w 0x8fc17a40178006 0xd40138898806b 0x1c8c0f48931139e 0x5c24a81b90062)) (q (w 0xc22785770bf6 0x170c01585330002 0x7a417a4017804a 0x15fc2f880270062) (w 0x1f2c3ed8037092a 0x9429985c3002e 0x5e00980030056 0x1bb438880e51189))) (q (q (w 0x9643a88cb16d6 0x21dc2bf85f10051 0x17ec27b402983de 0xd400a88c6806b) (w 0x7bc0128029092a 0xac0018013002e 0xe840e282a28027 0x9611f80178736)) (q (w 0xa641382290149 0x257415181b50739 0x9611f8025058e 0x504318403f8fb2) (w 0xacc16c86071042 0x7b40f9820f02de 0x2cfc37a86530cae 0xb3c399873f0e76)))))) (q (q (q (q (q (w 0x17d44f584cf0bae 0x216c3b788cb0592 0x68c29885770a02 0xa401f87990662) (w 0x136a014c44f0fb2 0xa411f80b910a2 0xac00180010026 0x232c0a489ea8087)) (q (w 0x4c01488c50086 0xa601580030002 0xf9443b809305a9 0x7a41708be91132) (w 0x126452980310e46 0x17ec2bb879b0fb6 0x131c0054031847e 0xc0c021c78d0017))) (q (q (w 0xc22785fb0b86 0x2072023c02b0a66 0x12600584db04c2 0x11c024800b0f9d) (w 0xc402184990136 0x17ec2bb85c30a66 0xac0008013089e 0x2262018c0030052)) (q (w 0x1e6c42f8021000a 0x9a002c5330ee6 0x113c0188005171a 0xac29980130006) (w 0xd2002c0290b86 0x863cd88c70932 0x7bc0108b8d0029 0xac0098029000a)))) (q (q (q (w 0x7c407840058006 0xc23d88a50796 0x4e03584790002 0x56584895d0439) (w 0x863e783e31009 0x2013c2270ed9 0xd7c07f4029807e 0x19646068187020e)) (q (w 0xb400985cd0886 0x140208875079e 0x133c015876f10b6 0x1b1433d82cf0bae) (w 0x1b8c39c86bd0e66 0xc600189eb0e7a 0x28407082210e19 0x118c221876713da))) (q (q (w 0x8a41a083230026 0x209c1e7802d00d6 0xac020803110ea 0x1af400083e3000a) (w 0x4e00189eb0e72 0x225a016c5f51195 0xa416488cb0026 0xc3ec844f005a)) (q (w 0x154c00683f08027 0x10b445283af0796 0x12344b0895108c2 0x21d40d184cf01d2) (w 0x1b8c1e78897092e 0x1cf443a861b0d7a 0x27ac24b873f0e72 0x15dc4658799067a))))) (q (q (q (q (w 0x113c01480130fb2 0x3600280030056 0xb82009c0250001 0x20a401181e900a2) (w 0x1ac1e78773125e 0x7e4176402390ee 0x8a401e834105c2 0x229c02284050046)) (q (w 0xee41db86590e96 0x1b8c2238877075e 0x23a4498819f072a 0x1cac33a86c50ce6) (w 0x1744390872d0e46 0x1dcc2bb84c90916 0x9c40882f910be 0x12c51d40239132))) (q (q (w 0x10400580390b8e 0xd9444740258916 0x5409d402981f6 0x223c250806b079e) (w 0x171c2c240158052 0x9400a880510d2 0x27ac39c8907132e 0x15dc011833d099e)) (q (w 0x34001844f001e 0x400280270056 0xb543cd40158026 0x171c3c04023804e) (w 0x8c20d80850016 0x140138003002a 0x3400780130002 0x17ec015844f0aee)))) (q (q (q (w 0x4e0068003089e 0x1f0400ac2271379 0x2c12f85c70fa2 0x1f3c011c5f10916) (w 0x1f6c2bf800f089e 0xc000802b0026 0x29ac0d64025801a 0x38411386ed05c2)) (q (w 0x75439887c10e72 0x16b42d885c70fa2 0x131c005825f15e6 0x1f3c24c85f1006e) (w 0x113c00780250efa 0x3400987db0afe 0x3600080030056 0xcf42678af30bbd))) (q (q (w 0x15fc0f784950e6e 0x189a009c5f10a92 0x92403d84e90d2a 0x19cc376826d1712) (w 0x2c3c39f87390a06 0xccc2eb8c6308ee 0x64217803b104e 0x1c3c5f682b3037a)) (q (w 0x406184c70526 0x15142bb81ef000a 0x17d4015800d055a 0x660ee80031196) (w 0x138c11b82e506c5 0x219418c84b500b2 0x1a0402d8251028a 0x1a4c30a86690c6e))))))) (q (q (q (q (q (w 0x13a438287030e16 0xa1403b85b50b76 0x29dc53d85191526 0x6f413682731842) (w 0x186433d86730dda 0x1c3c2188437085e 0x1ccc39f87390cca 0xabc4f989e10246)) (q (w 0x6419e84cf13d6 0xe2c00188cb0bea 0x15dc0f780050002 0x774156802b0a8a) (w 0xc044084019801a 0x454d801d004b 0xc00c800d000a 0x4180801e803b))) (q (q (w 0x316200fc019001a 0x146414280770016 0x9b41398a5714f6 0x1ce421786730dda) (w 0x4c4f081e70e7e 0x7bc19e84cf13d6 0x17ec15685450aee 0x77400c801d003e)) (q (w 0xc0158005001a 0x361e78b28800b 0x9aa009c2271375 0x8a415180b7017a) (w 0xb041a6843d0742 0x43ed801983fa 0x44012401d800a 0x1400e80011196)))) (q (q (q (w 0x5c160877c8023 0xed200ecaa9009e 0x7e3e7881d0452 0x76002801d0001) (w 0x342012c0d512ed 0x133c2a485f10916 0x8e41d880168053 0xec41cd40179552)) (q (w 0x2aa400b839d036a 0x5da00bc0050002 0xc0400d402d82da 0x1400380030002) (w 0x9d4065401b803a 0x1bbc5ff40318106 0xc40bf84b90bb6 0x3ac0e081e90e6e))) (q (q (w 0x136a018c34d01f2 0x15242f883010066 0x15cc00d8031000e 0xac00e854903ba) (w 0x1400385f10002 0x207200dc0030022 0x761a6801f004a 0x1c001848b0185)) (q (w 0x34400401f800a 0x171c16081fd07c6 0x10400580230b86 0x44a006c5730be2) (w 0x7401083350b8e 0x3626785f1001a 0x10c00ec5c7005d 0x113c2b9801f001a))))) (q (q (q (q (w 0x17c40158001001e 0xc00d8005000e 0x54402400d8022 0x120c1808015911e) (w 0xda45ff401f8916 0x1ce435e86ed08b6 0x2c2d685b10bb6 0x171400a400b8be2)) (q (w 0x5619a81130602 0x2c00a80091039 0xd340ee8573003e 0x1c2a484cf0be2) (w 0x245c680068013 0x1e5c014878c802b 0x1c8c474893111e6 0x1d0c00e8015178a))) (q (q (w 0x6c00680090f0e 0x4400180070be2 0x1e00080050056 0x400280190fb1) (w 0x2e263800a8013 0x1b6c009830309b5 0x1f3c1f780f501fa 0x3c22785730016)) (q (w 0x1264002834d0056 0x400880070012 0xcd4089400b8006 0x9c01685c3103a) (w 0x17c43e78303100a 0x113c05f84cf0932 0xc01580090016 0x1c00080050022)))) (q (q (w 0x2e00382ff0013 0x1c3c09382350259 0x225c24680b30c96 0x15cc3b7885b01c2) (w 0xbc408085450bea 0x2544452400d844e 0x80c09181190c32 0x34170889703d2)) (q (w 0x2c407822705e2 0x17d400b84cf0346 0x44001802b118a 0x1c0008005069a) (w 0x1c004830b0012 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h63 h90 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2189387 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z904 90),(R u37 (R Z1888 u5 5) 37),Z3284⟩,⟨⟨Z285,(R Z4120 u114 114),Z285,Z285⟩,Z1128,Z2227,Z3612⟩,⟨Z493,(R u28 Z1403 28),(R u57 Z2490 57),Z3818⟩,⟨Z705,Z1597,Z2772,Z3943⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨⟨(R u71 Z328 71),Z4142,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2258,Z3656⟩,⟨Z546,(R (R Z1495 u89 89) u125 125),Z2618,Z3858⟩,⟨Z768,(R (R Z1658 u92 92) u128 128),Z2867,Z3961⟩⟩,⟨⟨⟨Z88,(R Z4076 u124 124),Z88,Z88⟩,(R Z1020 u92 92),Z2055,Z3413⟩,⟨⟨(R u71 Z367 71),(R Z4159 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2335,Z3713⟩,⟨Z602,(R u90 Z1527 90),Z2658,Z3881⟩,⟨Z796,(R (R Z1763 u106 106) u114 114),(R (R u57 Z2929 57) u58 58),Z3982⟩⟩,⟨⟨⟨Z181,(R Z4100 u126 126),Z181,Z181⟩,Z1081,(R Z2143 u58 58),Z3505⟩,⟨Z440,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2383,Z3760⟩,⟨Z653,Z1565,(R u37 Z2714 37),(R Z3922 u106 106)⟩,⟨(R u65 Z840 65),Z1839,(R Z3183 u58 58),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R u37 Z1906 37),Z3321⟩,⟨⟨(R Z295 u69 69),(R Z4129 u126 126),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2234,Z3618⟩,⟨Z514,(R u28 Z1413 28),(R u57 Z2503 57),Z3824⟩,⟨(R u7 Z725 7),Z1604,Z2807,Z3947⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4063 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z3373⟩,⟨⟨Z334,(R Z4146 u63 63),Z334,Z334⟩,Z1193,(R u37 Z2278 37),Z3665⟩,⟨Z573,Z1500,(R (R Z2642 u113 113) u123 123),Z3862⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),Z2884,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4085 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1025,(R u57 Z2076 57),Z3427⟩,⟨⟨Z386,(R (R Z4164 u63 63) u120 120),Z386,Z386⟩,(R Z1231 u120 120),Z2342,Z3719⟩,⟨(R Z625 u5 5),(R u90 Z1532 90),Z2662,Z3899⟩,⟨Z800,Z1788,(R u57 Z3013 57),Z3986⟩⟩,⟨⟨⟨Z186,(R Z4105 u106 106),Z186,Z186⟩,Z1095,Z2194,Z3519⟩,⟨Z453,Z1367,(R Z2408 u63 63),Z3775⟩,⟨Z663,Z1582,Z2754,(R Z3928 u114 114)⟩,⟨Z864,Z1854,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u37 Z1912 37),Z3327⟩,⟨⟨(R u7 Z306 7),(R Z4133 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2238,Z3633⟩,⟨Z523,Z1459,(R Z2562 u58 58),Z3828⟩,⟨(R u71 Z742 71),Z1630,(R Z2832 u63 63),Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4067,(R u65 Z63 65),(R u65 Z63 65)⟩,Z977,Z2028,Z3384⟩,⟨⟨(R u7 Z343 7),(R Z4151 u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,(R u37 Z2290 37),Z3691⟩,⟨Z583,Z1508,Z2648,Z3868⟩,⟨Z783,Z1724,(R u57 Z2921 57),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1049 u5 5),Z2119,Z3449⟩,⟨(R u1 Z395 1),(R u57 Z1250 57),Z2346,Z3743⟩,⟨Z632,Z1540,Z2666,Z3905⟩,⟨Z804,Z1817,(R Z3073 u58 58),Z3991⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,Z1101,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3531⟩,⟨Z467,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2458,Z3782⟩,⟨Z676,Z1586,Z2762,(R Z3934 u124 124)⟩,⟨Z880,Z1867,Z3276,(R Z4013 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 Z1937 101),Z3337⟩,⟨⟨(R u71 Z319 71),(R (R Z4138 u106 106) u126 126),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),Z2242,Z3645⟩,⟨Z535,Z1470,(R Z2567 u58 58),Z3833⟩,⟨Z759,(R Z1653 u92 92),(R (R Z2856 u117 117) u120 120),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1000,Z2033,Z3390⟩,⟨⟨(R u71 Z363 71),(R (R Z4155 u114 114) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,Z2329,Z3707⟩,⟨(R Z597 u92 92),Z1515,Z2652,Z3876⟩,⟨Z790,Z1732,(R u57 Z2925 57),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4096 u120 120),Z163,Z163⟩,(R (R Z1072 u69 69) u117 117),(R Z2138 u58 58),Z3495⟩,⟨Z410,(R u90 Z1331 90),Z2354,Z3755⟩,⟨(R Z647 u69 69),Z1554,(R (R (R Z2699 u114 114) u120 120) u124 124),Z3910⟩,⟨(R u1 Z817 1),Z1822,(R u57 Z3123 57),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z4113 u63 63),Z267,Z267⟩,Z1124,Z2223,Z3585⟩,⟨(R u90 Z478 90),(R u28 Z1399 28),(R (R Z2484 u111 111) u128 128),Z3789⟩,⟨Z699,Z1591,Z2767,(R Z3938 u63 63)⟩,⟨(R u90 Z892 90),(R u37 Z1873 37),Z3280,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z907 90),(R u101 Z1891 101),Z3317⟩,⟨⟨Z287,(R Z4124 u120 120),Z287,Z287⟩,(R u7 Z1132 7),Z2229,Z3613⟩,⟨Z496,(R u28 Z1404 28),(R u57 Z2493 57),Z3820⟩,⟨(R u7 Z710 7),Z1598,Z2773,Z3944⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4059 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,Z956,(R u37 (R u7 Z1971 7) 37),Z3357⟩,⟨⟨(R u71 Z330 71),(R Z4143 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2267,Z3658⟩,⟨(R u28 Z558 28),(R (R Z1496 u89 89) u125 125),Z2627,Z3859⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2869,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4077 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1021 u92 92),(R u57 Z2067 57),Z3417⟩,⟨⟨(R u71 Z368 71),(R Z4161 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2336,Z3715⟩,⟨Z605,Z1528,Z2659,Z3895⟩,⟨Z797,Z1765,(R u57 Z3001 57),Z3983⟩⟩,⟨⟨⟨Z182,(R Z4101 u63 63),Z182,Z182⟩,Z1088,Z2170,Z3506⟩,⟨Z441,Z1341,Z2386,Z3762⟩,⟨Z654,(R Z1578 u63 63),(R u37 Z2716 37),Z3923⟩,⟨(R u65 Z843 65),Z1842,(R Z3184 u58 58),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u37 Z1907 37),Z3322⟩,⟨⟨(R Z296 u69 69),(R Z4130 u63 63),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),Z2235,Z3619⟩,⟨Z515,(R u28 Z1414 28),Z2511,Z3825⟩,⟨(R u71 Z733 71),Z1606,Z2810,Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4064 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R u101 (R u71 Z2000 71) 101),Z3375⟩,⟨⟨(R u7 Z338 7),(R Z4147 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,(R u37 Z2281 37),Z3670⟩,⟨Z574,Z1502,(R (R Z2644 u113 113) u123 123),Z3863⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z2885,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1028,(R u57 Z2080 57),Z3433⟩,⟨⟨Z387,(R (R Z4165 u124 124) u126 126),Z387,Z387⟩,(R Z1232 u120 120),Z2343,Z3721⟩,⟨Z628,Z1534,Z2663,Z3900⟩,⟨Z801,Z1799,(R u57 Z3014 57),Z3987⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,Z1097,Z2196,Z3524⟩,⟨Z455,Z1384,Z2435,Z3776⟩,⟨Z670,Z1583,Z2755,(R Z3931 u120 120)⟩,⟨Z868,Z1856,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4049 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u37 Z1913 37),Z3328⟩,⟨⟨(R u7 Z315 7),(R (R Z4134 u106 106) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),Z2239,Z3635⟩,⟨Z525,Z1461,(R Z2563 u58 58),Z3829⟩,⟨(R u71 Z745 71),Z1634,Z2850,(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z981 28),Z2029,Z3385⟩,⟨⟨Z360,(R Z4152 u63 63),Z360,Z360⟩,Z1198,(R u37 Z2291 37),Z3692⟩,⟨(R Z593 u92 92),Z1509,Z2649,Z3873⟩,⟨Z785,Z1726,(R u57 Z2922 57),Z3973⟩⟩,⟨⟨⟨Z141,(R Z4091 u114 114),Z141,Z141⟩,Z1050,Z2124,Z3458⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),Z2347,Z3752⟩,⟨Z635,(R u90 Z1543 90),Z2683,Z3906⟩,⟨Z806,Z1818,(R u57 Z3110 57),Z3992⟩⟩,⟨⟨⟨Z247,(R Z4110 u120 120),Z247,Z247⟩,Z1102,(R (R Z2220 u105 105) u123 123),Z3534⟩,⟨(R u90 Z469 90),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2460,Z3783⟩,⟨Z677,Z1588,Z2764,(R Z3935 u126 126)⟩,⟨Z883,Z1868,Z3277,(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,(R u101 Z1939 101),Z3339⟩,⟨⟨(R u71 Z320 71),(R (R Z4139 u63 63) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2243,Z3647⟩,⟨Z538,Z1471,Z2594,Z3835⟩,⟨Z761,(R (R Z1654 u92 92) u128 128),Z2862,(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4073 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,Z2034,Z3397⟩,⟨⟨(R u71 Z364 71),(R (R Z4156 u114 114) u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,Z2330,Z3708⟩,⟨(R Z598 u92 92),Z1516,Z2653,Z3877⟩,⟨Z791,Z1734,(R u57 Z2926 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4097 u124 124),Z164,Z164⟩,(R (R Z1073 u69 69) u117 117),(R Z2140 u58 58),Z3498⟩,⟨(R u65 Z415 65),(R u122 (R u90 Z1332 90) 122),Z2359,Z3756⟩,⟨(R Z649 u69 69),Z1555,(R u37 Z2703 37),Z3916⟩,⟨(R u1 Z823 1),Z1825,(R Z3179 u58 58),(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4114 u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1125,Z2224,Z3589⟩,⟨(R u90 Z480 90),(R u28 Z1400 28),(R (R Z2485 u111 111) u128 128),Z3791⟩,⟨Z701,Z1592,Z2768,Z3939⟩,⟨(R u90 Z895 90),(R u37 Z1879 37),Z3281,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4041 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z913 u114 114),(R u101 Z1898 101),Z3318⟩,⟨⟨Z289,(R Z4126 u124 124),Z289,Z289⟩,(R u7 Z1145 7),Z2231,Z3614⟩,⟨Z497,(R u28 Z1411 28),(R u57 Z2497 57),Z3821⟩,⟨(R u7 Z720 7),Z1600,(R (R (R (R Z2800 u114 114) u117 117) u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4061 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z3359⟩,⟨⟨(R u71 Z331 71),(R Z4144 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,(R (R Z2270 u106 106) u124 124),Z3661⟩,⟨Z564,(R Z1497 u125 125),Z2639,Z3860⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2880,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4078 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1022 u92 92),(R u57 Z2070 57),Z3424⟩,⟨⟨(R u71 Z369 71),(R (R Z4162 u120 120) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,Z2339,Z3716⟩,⟨Z609,Z1529,Z2660,Z3896⟩,⟨Z798,Z1773,(R u57 Z3002 57),Z3984⟩⟩,⟨⟨⟨Z184,(R Z4102 u63 63),Z184,Z184⟩,Z1089,Z2191,Z3509⟩,⟨Z444,(R u28 Z1346 28),Z2389,Z3763⟩,⟨Z656,Z1580,Z2722,Z3924⟩,⟨(R u65 Z849 65),Z1844,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u37 Z1909 37),Z3323⟩,⟨⟨(R Z298 u69 69),(R Z4131 u63 63),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1158 71),Z2236,Z3620⟩,⟨Z520,(R u28 (R Z1415 u26 26) 28),Z2544,Z3826⟩,⟨(R u71 Z736 71),(R u28 Z1619 28),Z2813,(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,Z2011,Z3380⟩,⟨⟨(R u7 Z340 7),(R Z4149 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R u37 Z2284 37),Z3689⟩,⟨Z576,Z1503,(R (R Z2646 u113 113) u123 123),Z3864⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u57 Z2083 57),Z3437⟩,⟨⟨(R u1 Z389 1),(R (R Z4166 u63 63) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1233 u120 120),Z2344,Z3733⟩,⟨Z629,(R u90 Z1537 90),Z2664,Z3901⟩,⟨Z802,Z1813,(R u57 Z3015 57),Z3988⟩⟩,⟨⟨⟨Z188,Z4107,Z188,Z188⟩,Z1098,Z2205,Z3528⟩,⟨Z458,(R (R Z1388 u89 89) u92 92),Z2450,Z3778⟩,⟨Z673,Z1584,Z2758,(R Z3932 u120 120)⟩,⟨Z871,Z1858,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R u101 Z1932 101),Z3331⟩,⟨⟨(R u7 Z316 7),(R (R Z4136 u106 106) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),Z2240,Z3642⟩,⟨Z526,Z1468,(R Z2565 u58 58),Z3830⟩,⟨(R u71 Z748 71),Z1635,(R (R Z2853 u117 117) u120 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4070 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z987 28),Z2030,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z4153 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,Z2299,Z3696⟩,⟨(R Z595 u92 92),Z1510,Z2650,Z3874⟩,⟨Z787,Z1728,(R u57 Z2923 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z157,(R Z4092 u114 114),Z157,Z157⟩,Z1051,Z2126,Z3472⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),Z2348,Z3753⟩,⟨Z641,(R Z1550 u126 126),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3908⟩,⟨Z808,Z1819,(R u57 Z3111 57),(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z261,(R Z4111 u124 124),Z261,Z261⟩,Z1114,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨(R u90 Z472 90),(R (R Z1392 u92 92) u123 123),Z2461,Z3784⟩,⟨Z678,Z1589,Z2765,(R Z3936 u126 126)⟩,⟨(R Z885 u26 26),Z1869,Z3278,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4056 u106 106),Z35,Z35⟩,Z950,(R u101 Z1940 101),Z3351⟩,⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2254,Z3651⟩,⟨Z541,Z1472,Z2615,Z3837⟩,⟨Z762,(R (R Z1655 u92 92) u128 128),Z2865,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1017 u92 92),Z2035,Z3401⟩,⟨⟨(R u71 Z365 71),(R (R Z4157 u63 63) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2332,Z3710⟩,⟨Z599,Z1520,Z2654,Z3878⟩,⟨Z794,Z1735,(R u57 Z2927 57),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z178,(R Z4098 u124 124),Z178,Z178⟩,(R (R Z1075 u69 69) u117 117),(R Z2141 u58 58),Z3500⟩,⟨(R u65 Z424 65),(R u122 (R u90 Z1333 90) 122),Z2370,Z3757⟩,⟨(R Z651 u69 69),Z1559,(R u37 Z2710 37),Z3919⟩,⟨(R u1 Z825 1),Z1829,(R Z3180 u58 58),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4115 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1126,Z2225,Z3593⟩,⟨(R u90 Z483 90),(R u28 Z1401 28),(R (R Z2486 u111 111) u128 128),Z3801⟩,⟨Z702,Z1594,Z2770,Z3940⟩,⟨(R u90 Z901 90),(R u37 Z1880 37),Z3282,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3319⟩,⟨⟨Z293,(R Z4128 u126 126),Z293,Z293⟩,(R u7 Z1146 7),Z2233,Z3615⟩,⟨Z512,(R u28 Z1412 28),(R u57 Z2499 57),Z3823⟩,⟨(R u7 Z723 7),Z1603,Z2806,Z3946⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z3372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4145 u126 126),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1191,Z2276,Z3663⟩,⟨Z568,(R (R Z1498 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3861⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),Z2881,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R u57 Z2074 57),Z3425⟩,⟨⟨(R u71 Z370 71),(R (R Z4163 u120 120) u126 126),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1225,Z2341,Z3718⟩,⟨Z618,(R u90 Z1531 90),Z2661,Z3898⟩,⟨Z799,Z1787,(R u57 Z3003 57),Z3985⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1094,Z2193,Z3515⟩,⟨Z447,(R u28 Z1347 28),(R Z2406 u63 63),Z3774⟩,⟨Z659,Z1581,Z2753,Z3926⟩,⟨(R (R Z859 u89 89) u113 113),Z1852,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4047 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u37 Z1910 37),Z3325⟩,⟨⟨(R u7 Z304 7),(R Z4132 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),Z2237,Z3632⟩,⟨Z522,Z1447,Z2560,Z3827⟩,⟨(R u71 Z739 71),(R u28 Z1624 28),(R Z2830 u63 63),Z3952⟩⟩,⟨⟨⟨Z61,Z4066,Z61,Z61⟩,Z970,Z2025,Z3382⟩,⟨⟨(R u7 Z341 7),(R Z4150 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,(R u37 Z2287 37),Z3690⟩,⟨Z579,Z1504,Z2647,Z3866⟩,⟨Z778,Z1712,(R u57 Z2920 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),Z2086,Z3439⟩,⟨⟨(R u1 Z392 1),(R (R Z4167 u63 63) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1248 57),Z2345,Z3739⟩,⟨Z631,(R u90 Z1538 90),Z2665,Z3902⟩,⟨Z803,Z1814,(R u28 Z3061 28),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z189,(R Z4108 u114 114),Z189,Z189⟩,Z1100,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3530⟩,⟨(R Z461 u26 26),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2456,Z3780⟩,⟨Z675,Z1585,Z2760,(R Z3933 u124 124)⟩,⟨Z877,Z1866,Z3275,(R Z4011 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1934 101),Z3336⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4137 u106 106) u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2241,Z3644⟩,⟨Z529,Z1469,(R Z2566 u58 58),Z3831⟩,⟨Z758,Z1646,(R (R Z2855 u117 117) u120 120),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,Z993,Z2031,Z3388⟩,⟨⟨(R u71 Z362 71),(R (R Z4154 u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1200,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3699⟩,⟨(R Z596 u92 92),Z1514,Z2651,Z3875⟩,⟨Z788,Z1729,(R u57 Z2924 57),(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4095 u120 120),Z162,Z162⟩,Z1054,Z2135,Z3477⟩,⟨(R u1 Z401 1),(R u57 Z1254 57),Z2349,Z3754⟩,⟨Z644,Z1553,(R (R (R Z2695 u114 114) u120 120) u124 124),Z3909⟩,⟨Z811,Z1820,(R u57 Z3112 57),(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z264,(R Z4112 u126 126),Z264,Z264⟩,Z1123,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3574⟩,⟨Z477,(R (R Z1393 u89 89) u123 123),(R (R Z2482 u111 111) u128 128),Z3786⟩,⟨Z696,Z1590,Z2766,(R Z3937 u63 63)⟩,⟨Z891,Z1870,Z3279,(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4057,(R u1 Z36 1),(R u1 Z36 1)⟩,Z952,(R u101 Z1941 101),Z3352⟩,⟨⟨(R u71 Z327 71),(R Z4141 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2256,Z3653⟩,⟨Z545,Z1475,Z2616,Z3854⟩,⟨Z764,(R (R Z1657 u92 92) u128 128),Z2866,Z3960⟩⟩,⟨⟨⟨Z87,(R Z4075 u120 120),Z87,Z87⟩,(R Z1018 u92 92),Z2052,Z3412⟩,⟨⟨(R u71 Z366 71),(R Z4158 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2333,Z3712⟩,⟨Z600,(R Z1521 u26 26),Z2655,Z3879⟩,⟨Z795,(R (R Z1759 u106 106) u114 114),(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨Z179,(R Z4099 u126 126),Z179,Z179⟩,Z1076,(R Z2142 u58 58),Z3501⟩,⟨(R (R Z436 u89 89) u105 105),(R u122 (R u90 Z1334 90) 122),(R (R Z2380 u106 106) u126 126),Z3759⟩,⟨Z652,Z1564,(R u37 Z2712 37),(R Z3921 u106 106)⟩,⟨Z833,Z1830,(R Z3181 u58 58),Z4000⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1127,Z2226,Z3604⟩,⟨(R Z488 u106 106),(R u28 Z1402 28),(R Z2487 u128 128),Z3805⟩,⟨Z704,Z1595,Z2771,Z3941⟩,⟨Z902,(R u37 Z1885 37),Z3283,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
