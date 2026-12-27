import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 119311441764553) (lf 3211535)) (node (lf 927837191354318982) (lf 9076653869361651925158) (lf 1892579) (lf 3277151)) (node (lf 88520954929289) (lf 14295801989) (lf 9224444023324234498218) (lf 15435874311)) (node (lf 2617548835) (lf 1958095) (lf 16577650871) (lf 17046683692))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 14967087323) (lf 3211559)) (node (lf 10403094675) (lf 12416639145) (lf 129757942939812) (lf 3285391)) (node (lf 10604470418) (lf 99135754527527676485877768) (lf 69826572574823) (lf 117657945423896)) (node (lf 11342749859) (lf 8265082710607389065360) (lf 1941725) (lf 1597498))) (node (node (lf 22541666230281) (lf 62125695672337) (lf 15101305045) (lf 3522875)) (node (lf 14295441557) (lf 69823350956079) (lf 9076870067985174806694) (lf 3416479)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 9372026984762365821102) (lf 14362001436)) (node (lf 100616656707747) (lf 990910679573217476) (lf 2105473) (lf 14362001472))) (node (node (lf 42332338626565) (lf 1466517) (lf 140202699579551) (lf 3424585)) (node (lf 118209782161559) (lf 11806492703664302850080) (lf 132506789404873) (lf 12214919222)) (node (lf 53328528777241) (lf 1679437) (lf 2056439) (lf 126455112319016)) (node (lf 89464347826474012186542088) (lf 9076798002144061571222) (lf 3195139) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 16107044943) (lf 1597573) (lf 1597573)) (lf 26941055131685) (lf 119311441666201) (lf 3490065)) (node (lf 5435957257) (lf 9076653868811560468630) (lf 15504007331) (lf 3490145)) (node (lf 119307817394313) (lf 98530627489893313900199942) (lf 1639371844329750572) (lf 10200776728)) (node (lf 11476967587) (lf 62128917192781) (lf 2089211) (lf 13087719478))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 12819226791) (lf 16846151899) (lf 3457321)) (node (lf 12013756563) (lf 101717040758936) (lf 1612349146718330950) (lf 3457393)) (node (lf 51129237069845) (lf 128106595147973) (lf 69826438291503) (lf 139648178307096)) (node (lf 11342749829) (lf 14698602707) (lf 1720445434923434046) (lf 1736762))) (node (node (lf 79791760533807327459983364) (lf 62126769446929) (lf 1826911) (lf 3408193)) (node (lf 30238247673875) (lf 69823216705583) (lf 62129454243881) (lf 3441023)) (node (lf 14966579355) (lf 876623) (lf 62129722695761) (lf 17046683676)) (node (lf 127005875314855) (lf 990910679573102740) (lf 70927023743073) (lf 17046683712))) (node (node (lf 647199) (lf 12416491669) (lf 1843297) (lf 3195211)) (node (lf 6715326495144419672198) (lf 1630403) (lf 16175145129) (lf 1105984)) (node (lf 35736342700049) (lf 6241755205) (lf 2056419) (lf 475180)) (node (lf 128104447402121) (lf 1777753) (lf 3350935) (lf 13422420040)))) (node (node (node (node (lf 1597587) (lf 14363033686) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 123709622395033) (lf 3326231)) (node (lf 10805715081) (lf 4362543159) (lf 15235326117) (lf 3457383)) (node (lf 7969822190145161576596) (lf 8486430125394151096454) (lf 1941739) (lf 10201022488)) (node (lf 12013854883) (lf 62127843385361) (lf 17114816731) (lf 14228570166))) (node (node (lf 1122439) (lf 62125695688749) (lf 9224371956933029675162) (lf 3359031)) (node (lf 15944596496389) (lf 1414164371814563866) (lf 131407277777095) (lf 3375481)) (node (lf 2214846487) (lf 119311039013061) (lf 140203907735787) (lf 475164)) (node (lf 56627600613411) (lf 121510599237843) (lf 141304358756543) (lf 16107044922))) (node (node (lf 110512261111941) (lf 131953275027600) (lf 69825498701855) (lf 3522881)) (node (lf 47832447000599) (lf 140200551833759) (lf 7584161865) (lf 10200743943)) (node (lf 1318945) (lf 1794253) (lf 111225898279994892218925104) (lf 11274813480)) (node (lf 8486285992611741450374) (lf 1540282755513507862) (lf 8657969217) (lf 1695939))) (node (node (lf 1302673) (lf 1396149973103861798) (lf 106390194929471084095471648) (lf 3342673)) (node (lf 18143619768341) (lf 42336097181701) (lf 7315742763) (lf 1105999)) (node (lf 87046200935750735069642768) (lf 15906611405) (lf 1859763) (lf 13422362668)) (node (lf 8560118005452542083208) (lf 5973401673) (lf 3457285) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 17047388286) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 1008925627771322520) (lf 3522841)) (node (lf 14027071633) (lf 35737953443865) (lf 129757943185604) (lf 3441003)) (node (lf 1269787) (lf 44535120453641) (lf 1941709) (lf 109961363914776)) (node (lf 1351717) (lf 123709085556937) (lf 2056429) (lf 131953610063926))) (node (node (lf 1122313) (lf 26941055115281) (lf 1567303803656044572) (lf 3506487)) (node (lf 117108257235091) (lf 35738356244511) (lf 9076870068535266394278) (lf 3506553)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 140203773485231) (lf 13422362652)) (node (lf 56628540137507) (lf 117112149942421) (lf 9445881521099733975230) (lf 13422362688))) (node (node (lf 6198790635083801870468) (lf 12282388643) (lf 140202833862871) (lf 3211591)) (node (lf 84023517546408279781031942) (lf 11806492703664705568816) (lf 13282160193960348811304) (lf 11275395112)) (node (lf 35736342749209) (lf 1794243) (lf 9445818464107210014896) (lf 13892911144)) (node (lf 57727649128487) (lf 135804250415255) (lf 17249067233) (lf 14362894422))) (node (node (lf 1433735) (lf 105015777091735) (lf 8302034753247350751392) (lf 3490135)) (node (lf 84628054252200188107194376) (lf 14295834821) (lf 15906726059) (lf 14362001415)) (node (lf 123156108132504) (lf 909391) (lf 17114783959) (lf 14362001452)) (node (lf 32438747504683) (lf 53332287234073) (lf 3383707) (lf 1736783))))) (node (node (node (node (node (lf 1106053) (lf 15034081376) (lf 1106053) (lf 1106053)) (lf 10994736881380318601250) (lf 119311441764505) (lf 3244303)) (node (lf 1187857) (lf 9076653869361651925142) (lf 1925347) (lf 3342687)) (node (lf 119307280507017) (lf 7822338331541218279556) (lf 1941613) (lf 15436144742)) (node (lf 2886000675) (lf 1712209) (lf 1144050110474928310) (lf 12214288438))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 14832853203) (lf 3227943)) (node (lf 12013707411) (lf 12416639129) (lf 1892455) (lf 3342703)) (node (lf 14631026843) (lf 99135754527527676485861384) (lf 62129856897071) (lf 123155503644696)) (node (lf 1351843) (lf 14430150867) (lf 140754267504860) (lf 13422362682))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 15101305037) (lf 3277119)) (node (lf 14295408773) (lf 69823350956063) (lf 1908841) (lf 3359103)) (node (lf 14966595743) (lf 647245) (lf 9372022478413690945710) (lf 15033171996)) (node (lf 127004935774371) (lf 990910679573217428) (lf 8658083953) (lf 15033172032))) (node (node (lf 24740957921293) (lf 12013838485) (lf 8265145767599913156766) (lf 3457353)) (node (lf 100615985488019) (lf 565315) (lf 132506789404841) (lf 475143)) (node (lf 35736342732817) (lf 5436448837) (lf 2023651) (lf 131952670539816)) (node (lf 89464347826477860678582280) (lf 9076770979996205891734) (lf 3227907) (lf 16107044931)))) (node (node (node (node (lf 1204359) (lf 16107823216) (lf 1204359) (lf 1204359)) (lf 26941055131661) (lf 123709622493385) (lf 3178773)) (node (lf 3288604689) (lf 1515577) (lf 15772442787) (lf 3514795)) (node (lf 119309428072601) (lf 98531217785703672605851654) (lf 1639371844329504812) (lf 92369177608216)) (node (lf 12013838499) (lf 53331750395921) (lf 2056427) (lf 109963377180726))) (node (node (node (lf 188423) (lf 139653412798566) (lf 188423) (lf 188423)) (lf 16040452263) (lf 14967070875) (lf 3522857)) (node (lf 7748434236364146507923) (lf 172627486793770) (lf 1612349146718330918) (lf 3482023)) (node (lf 10478164982626875817996) (lf 110514274869385) (lf 110620845065368920025317422) (lf 11274616860)) (node (lf 1351813) (lf 14430134419) (lf 1720445434923302974) (lf 14362001466))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 53332690034775) (lf 3440961)) (node (lf 47830433718291) (lf 69823216705567) (lf 7047274569) (lf 3473791)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 111225898279995991999184976) (lf 11274649640)) (node (lf 127005875298467) (lf 1761367) (lf 70927023743041) (lf 13422362691))) (node (node (lf 647215) (lf 1351829) (lf 53332690018337) (lf 3244363)) (node (lf 7895918115861830975622) (lf 1728707) (lf 15638012073) (lf 1597575)) (node (lf 53328528744465) (lf 14027432133) (lf 2056403) (lf 524332)) (node (lf 6789194545579406164104) (lf 53332287348809) (lf 3375365) (lf 13893173320)))) (node (node (node (node (lf 1597603) (lf 15034122336) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 1008925627905638600) (lf 3375385)) (node (lf 11879456905) (lf 31339772715033) (lf 15906709701) (lf 3506535)) (node (lf 7969822186296669536392) (lf 8486466157489704943750) (lf 1974509) (lf 10201071640)) (node (lf 15235080355) (lf 62128917192721) (lf 17249034477) (lf 117659958689846))) (node (node (lf 1237127) (lf 35737416622121) (lf 1810525) (lf 3408183)) (node (lf 1243008891927830546) (lf 1564735) (lf 128108608413863) (lf 3424633)) (node (lf 4228128799) (lf 128107668906181) (lf 140203907735783) (lf 524316)) (node (lf 30239724216359) (lf 119311307530437) (lf 140203773386943) (lf 17046683706))) (node (node (lf 92919001391241) (lf 1499315) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 47832446984211) (lf 105015575691422) (lf 7584161833) (lf 10201653272)) (node (lf 18144022470681) (lf 1925325) (lf 141303419363565) (lf 13087604776)) (node (lf 8486322024707295297670) (lf 1540279456911376406) (lf 8657838145) (lf 1736771))) (node (node (lf 1433745) (lf 1396149973103861782) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 1459208065542299714) (lf 7449960491) (lf 1695879)) (node (lf 123705863954585) (lf 663631) (lf 1728691) (lf 647212)) (node (lf 8560118009301034123400) (lf 48934106505241) (lf 3482023) (lf 126457259802696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123159664394326) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702699) (lf 1794139) (lf 3391773)) (node (lf 14027202705) (lf 4362543145) (lf 129757943185572) (lf 3457387)) (node (lf 32437673631771) (lf 48933703852041) (lf 1957999) (lf 10201194520)) (node (lf 24741763391523) (lf 132505178579145) (lf 2056413) (lf 139650191573046))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 123709890978005) (lf 3522871)) (node (lf 14295408787) (lf 69823350956091) (lf 8781695141208057757862) (lf 3539321)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 140203773452463) (lf 647196)) (node (lf 56628540203047) (lf 121510599237829) (lf 9445881521099197104318) (lf 647232))) (node (node (lf 7379382255801213173892) (lf 12282388627) (lf 123710025162911) (lf 3227975)) (node (lf 100615582834835) (lf 11806492703664705568800) (lf 16175145191) (lf 360455)) (node (lf 53330676293663) (lf 1925315) (lf 8892402629997261095088) (lf 14228455464)) (node (lf 57727112241161) (lf 122609976631495) (lf 17248952545) (lf 15033172035))) (node (node (lf 1433759) (lf 105015642841255) (lf 9445746397716005191840) (lf 3539287)) (node (lf 88520954929301) (lf 117111478853765) (lf 16040943843) (lf 14362402902)) (node (lf 123156108132496) (lf 1712335) (lf 17114783927) (lf 15033172012)) (node (lf 32438613270563) (lf 6510288921) (lf 3227913) (lf 1736911))))) (node (node (node (node (node (lf 1204357) (lf 15435874383) (lf 1204357) (lf 1204357)) (lf 11678343330) (lf 123709622509769) (lf 3260687)) (node (lf 2214731789) (lf 9076626847213796245654) (lf 1859747) (lf 3375457)) (node (lf 88520954912905) (lf 1630279) (lf 62129722712109) (lf 16107233392)) (node (lf 1306066984232058915) (lf 53331750395977) (lf 1056825) (lf 12214337590))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 16846135515) (lf 3375401)) (node (lf 14161191059) (lf 101717107875993) (lf 61029942616103) (lf 3375473)) (node (lf 18143888236565) (lf 114912455614661) (lf 69826572574767) (lf 126454038577176)) (node (lf 11342749829) (lf 14698586323) (lf 2089087) (lf 647226))) (node (node (lf 40134926016521) (lf 62126769446953) (lf 14832804045) (lf 3350935)) (node (lf 954846693886673028) (lf 34638576148527) (lf 7584161895) (lf 3383707)) (node (lf 10671579287) (lf 876621) (lf 1974385) (lf 15435874332)) (node (lf 100617059377319) (lf 972894631594852500) (lf 8658083937) (lf 15435874368))) (node (node (lf 42334217707533) (lf 1515685) (lf 9371954918371161129118) (lf 3490121)) (node (lf 118209782145171) (lf 581699) (lf 128108608430249) (lf 1105978)) (node (lf 53328528777233) (lf 6241787981) (lf 2023635) (lf 139649252048936)) (node (lf 89464347826477860678565896) (lf 9076798002144061472918) (lf 3252619) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 17046683727) (lf 1335431) (lf 1335431)) (lf 11068262641749675245580) (lf 123709622493337) (lf 3195157)) (node (lf 5436088337) (lf 35737953558569) (lf 15638225093) (lf 3539297)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 16175177963) (lf 10200907800)) (node (lf 15235063971) (lf 62128917192777) (lf 2056411) (lf 12214460470))) (node (node (node (lf 319495) (lf 139654083887216) (lf 319495) (lf 319495)) (lf 16040583343) (lf 14698569883) (lf 3195179)) (node (lf 1220629) (lf 172627486793754) (lf 1612345848116068390) (lf 3539313)) (node (lf 1302559) (lf 119310502125705) (lf 110621361574202983892762670) (lf 360476)) (node (lf 1368103) (lf 14698569875) (lf 14093889002892771967038) (lf 15033172026))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 69825498701915) (lf 3473729)) (node (lf 30238650343447) (lf 96114251527134608856825886) (lf 7047274537) (lf 3506559)) (node (lf 14966579351) (lf 1695949) (lf 111225898279995991999184944) (lf 100066832859176)) (node (lf 127005875364007) (lf 52232775720983) (lf 70927023611969) (lf 13423370312))) (node (node (lf 9961593105864873607174) (lf 101167016476820) (lf 106390194929471084095537232) (lf 3260747)) (node (lf 7896026205551422750854) (lf 1859779) (lf 1080992019110232232) (lf 13422362631)) (node (lf 53330676293657) (lf 14832738501) (lf 2056371) (lf 548908)) (node (lf 8560118009301034123428) (lf 6510288983) (lf 3416479) (lf 14228717640)))) (node (node (node (node (lf 873787397950718084) (lf 15436775526) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154468903) (lf 1008925627905638552) (lf 3424537)) (node (lf 14026940553) (lf 3825655849) (lf 15637979301) (lf 3539303)) (node (lf 7969822190145161576584) (lf 1646665) (lf 16175177933) (lf 10201096216)) (node (lf 12013887651) (lf 101553310987325458780586000) (lf 17249034461) (lf 123157516910646))) (node (node (lf 1368199) (lf 62126769446959) (lf 53332555816989) (lf 3424567)) (node (lf 1243008891726479364) (lf 35738356244535) (lf 131407143297191) (lf 3449251)) (node (lf 6375612447) (lf 119310502109321) (lf 140203907735727) (lf 548892)) (node (lf 56628003282983) (lf 121510330785989) (lf 9445881521099734106334) (lf 548928))) (node (node (lf 110511187435657) (lf 1466531) (lf 123710025195735) (lf 3195205)) (node (lf 47832447049751) (lf 139650795946142) (lf 62129453998121) (lf 229383)) (node (lf 35736342749213) (lf 1794255) (lf 132507192074417) (lf 109962437656616)) (node (lf 1384489) (lf 12617996333166656798742) (lf 70926084087873) (lf 1736899))) (node (node (lf 1695889) (lf 1396146674501730326) (lf 106390194929469984315408416) (lf 3424599)) (node (lf 84628054252196339615170568) (lf 117111747322053) (lf 1630363545496281130) (lf 1736711)) (node (lf 123705863905425) (lf 647239) (lf 1126035161941164210) (lf 1695788)) (node (lf 8560118009301034107016) (lf 5973401625) (lf 3522821) (lf 131954818023496)))) (node (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 6376104027) (lf 3178785)) (node (lf 1204243) (lf 4362543129) (lf 127558517031076) (lf 3195245)) (node (lf 32437539397651) (lf 99135754527527676485877828) (lf 62129856929895) (lf 13892780056)) (node (lf 24741763391493) (lf 132506252353737) (lf 2105581) (lf 524346))) (node (node (lf 40133852209157) (lf 35737416605713) (lf 15101305051) (lf 3359035)) (node (lf 10268876933) (lf 35738356211759) (lf 9076843046387410583718) (lf 3187075)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 9372026984762366017742) (lf 1695772)) (node (lf 88859811084653856798556166) (lf 119311307415701) (lf 9445881518900173848766) (lf 1695808))) (node (node (lf 7379454313395251101828) (lf 1515699) (lf 140202833862815) (lf 3342663)) (node (lf 118207768879251) (lf 11806492703664705503264) (lf 15638257865) (lf 1105964)) (node (lf 18143888220177) (lf 1925339) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 89462576903014139050622984) (lf 9076798002144061571270) (lf 141304291786976) (lf 15033983072))) (node (node (lf 1695903) (lf 105015642742935) (lf 9445746397716005126304) (lf 3195229)) (node (lf 84122774184073) (lf 13490495621) (lf 16040943787) (lf 15033171975)) (node (lf 123156108083344) (lf 1695943) (lf 16577781975) (lf 15435874348)) (node (lf 58827831877675) (lf 5973286937) (lf 3326217) (lf 14362001487))))) (node (node (node (node (node (lf 1335429) (lf 15436734566) (lf 1335429) (lf 1335429)) (lf 15704899755) (lf 123709622509721) (lf 3326223)) (node (lf 5435957261) (lf 9076653869361651826838) (lf 15772475619) (lf 3440993)) (node (lf 101715094446217) (lf 56630687899719) (lf 62129722466349) (lf 17046757502)) (node (lf 11208532131) (lf 62127843418185) (lf 1693423835615526968) (lf 12214362166))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 14967070931) (lf 3424553)) (node (lf 10403111059) (lf 12416524441) (lf 57731273252903) (lf 3441009)) (node (lf 51129505521691) (lf 119310502125765) (lf 69826438324327) (lf 131951596797976)) (node (lf 1384613) (lf 14295916691) (lf 1720445434923434078) (lf 1695802))) (node (node (lf 40134926082057) (lf 62125695639569) (lf 1008927827197329612) (lf 3375425)) (node (lf 1237015) (lf 69823216705591) (lf 62129454243913) (lf 3408255)) (node (lf 12819095707) (lf 745551) (lf 70926084202577) (lf 16107044892)) (node (lf 127005338443943) (lf 990909030104334484) (lf 8658083905) (lf 16107044928))) (node (node (lf 647185) (lf 1515669) (lf 9371950412022486253726) (lf 3539273)) (node (lf 118209782210711) (lf 1614019) (lf 16175145161) (lf 524295)) (node (lf 53330676293661) (lf 7315529805) (lf 2023603) (lf 12214255660)) (node (lf 92919941079177) (lf 9076798001593970114710) (lf 3285391) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 17047347326) (lf 1335443) (lf 1335443)) (lf 11068532859376786243596) (lf 119311307448473) (lf 3277079)) (node (lf 82209907429036952849055752) (lf 35737953558553) (lf 15906660549) (lf 3359079)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 16175177963) (lf 100065759117336)) (node (lf 11476983971) (lf 53331750363153) (lf 17114816747) (lf 13893025846))) (node (node (lf 581639) (lf 1450033) (lf 16846119067) (lf 3522861)) (node (lf 15944596496403) (lf 172627285327898) (lf 13208364209916567142438) (lf 3252619)) (node (lf 2214846491) (lf 128106595147913) (lf 132507192090855) (lf 12214255644)) (node (lf 30239321546787) (lf 8043744303020015894674) (lf 141304358887615) (lf 15435874362))) (node (node (lf 110511187370117) (lf 97318457376912) (lf 69825498701911) (lf 3506497)) (node (lf 47830836387863) (lf 140200551833775) (lf 57731273269289) (lf 3539327)) (node (lf 14966841503) (lf 1679555) (lf 111225898279995991730552880) (lf 11274764328)) (node (lf 6715398561535624495238) (lf 1540282755513507910) (lf 8657969249) (lf 1597519))) (node (node (lf 1187975) (lf 1499191) (lf 106390194929471084095537184) (lf 3178833)) (node (lf 1253401) (lf 1613893) (lf 1925227) (lf 13422878792)) (node (lf 53330676293649) (lf 15906480325) (lf 1859795) (lf 1597484)) (node (lf 8560081976655523119240) (lf 53332287348761) (lf 3449251) (lf 117661166649416)))) (node (node (node (node (lf 1089541) (lf 16107864176) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 1008925627905540248) (lf 3490073)) (node (lf 11879587985) (lf 3825655833) (lf 15906414757) (lf 3178857)) (node (lf 7969822190145161560200) (lf 57729796874311) (lf 16175177933) (lf 13087473688)) (node (lf 8338730055520019054755) (lf 101553901350691461298487312) (lf 2105595) (lf 126456051843126))) (node (node (lf 1630343) (lf 35737416605737) (lf 53332555702301) (lf 3473719)) (node (lf 10268876947) (lf 35738356244527) (lf 9076870068535266394310) (lf 3473785)) (node (lf 6375596059) (lf 128107668906121) (lf 140203773485287) (lf 1597468)) (node (lf 56628540153895) (lf 121510330785941) (lf 9445881521099734106302) (lf 1597504))) (node (node (lf 110512261243017) (lf 1466515) (lf 140202833862875) (lf 3162439)) (node (lf 84023517438318590189256710) (lf 11806208975238511067168) (lf 7047028777) (lf 1105948)) (node (lf 53328528793629) (lf 1925327) (lf 9445818464107210014928) (lf 11274936360)) (node (lf 57727112241189) (lf 135804653084887) (lf 17249067249) (lf 14362001475))) (node (node (lf 1302663) (lf 11437260579666835849238) (lf 9445746397716005191888) (lf 3473751)) (node (lf 84628054252200188107210760) (lf 13758963909) (lf 16040960235) (lf 1736839)) (node (lf 88521290481808) (lf 778319) (lf 17114783975) (lf 1736748)) (node (lf 1400875) (lf 6510288969) (lf 3547567) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 6376087579) (lf 3359011)) (node (lf 10134659219) (lf 3825541145) (lf 129757540286628) (lf 3211631)) (node (lf 50031738724379) (lf 99135754527523827993837576) (lf 69826572574827) (lf 14228324376)) (node (lf 11342749859) (lf 123709085524113) (lf 2105565) (lf 548922))) (node (node (lf 40134925950981) (lf 62126769446957) (lf 14832853205) (lf 3391803)) (node (lf 117108257235077) (lf 69823350956087) (lf 9076870068535266164902) (lf 3219847)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 1736732)) (node (lf 88859811120685952352403462) (lf 121510330671253) (lf 9408965512754617893054) (lf 1736768))) (node (node (lf 15944059559941) (lf 1466533) (lf 140202699612375) (lf 3375433)) (node (lf 100615985504407) (lf 96718788228421268019740704) (lf 15638257833) (lf 12214255623)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 123156577386536)) (node (lf 89464347826477860678582308) (lf 8191327264458147414166) (lf 3162371) (lf 15435874371))) (node (node (lf 1695919) (lf 7010591510958326464662) (lf 9445746396616225063072) (lf 3211615)) (node (lf 119307280507029) (lf 14295867589) (lf 16846250155) (lf 15033491552)) (node (lf 1335331) (lf 1827023) (lf 16577781943) (lf 16107044908)) (node (lf 10994520702001000833058) (lf 123709622509781) (lf 3162383) (lf 14362992726))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103c05c81128c5b1afc31647d58faa0052453c6f70ff60202452c39d08fd228e05c801491430e9c05547a18f421b9400a489f8bb21f0a44ec0c1081e044a44dc2a70ea1226627582a7034e07c2432c86505b1225e36382dc90b30ad442c489591261a1243ac8550c4918c616385aa8c2703cc31886c50c251806036834b0c021afc334486d85020a140a580ea876715bc1d9849c90cf0b6c42b827290b711041e1468988de193e32785ed8d161a222cac3a307c50f6644986a484d31ee42f687190b820f643fb85d90bae1fc43fa816d07f60a7413481a70eaa134c2ca426987b21fdc3f685ed0e320a742ec87f107f605b42eb87f504d2170437787cd10b6130c2cac5870d6617bc32582e1047e1dc21ecc2690dde1f343f6859507b2216e2ce886c87b30f643fa87ed10b61bbc3e68879017621d21ecc7cd0fd61fb42ca88670bda1c6414e826910b6170437785db0a261fc40b6886d034e21e43aa877104ae02ec1d3823705be167c32383c7078617e424884170c7a15d41ec889890db21b42508571090a0c0413680bb002916562f68719053a216c2e084c30b2a1fd42ed87f102da0fec43fc8510b0d16562f687190b2a057c39c45958bda1c6414e885b0b82165426f87f310ef14842d4886f8d8617e432382da8b2b1fb42a284c30bda1c6414e885b0b821d54276824509020b7c323864b0bf217bc359858707d20fd43f783a30afa16543c582530b2e21fa432c6c70b51216e15d87a28d8f219436146518ca221bc2d545ed8bda1ee413486c701821fb2363c6c705661bbc3e6826d10f21e8c15d82b50fee1e2c2bd80db05051b1e129885b0f1517b63dc86c70fe209a437787cd0bda1fdc2eb87f50fda030443a826d0ae6095c12a859f10ed21d63f685c10dde1f340d388790eaa0e9c14d84d3048a167c16c83c30c960fa443946c784d21bbc3e687ed0182110420683c30ae60e9c44a45ed8bda1fb406083a30806226a31dc5f70c7517b63f788970b82113c2d586c90bde19d436385ed0c7e11a42d288749137167c1e148758fde09a437787cd0bba20ec28987ed07a2030406388990ae2095c12a887910e9226637787cd04da21e43d180ab02320ab244bc2690dde1f342b987ed074e030444ac87904d9224e36286c291230a6416f45958d8618c415f82730b56031c068844907c21fba134c5c10b3a09a42b185650b2a0a9c0d3871909361ee426184e90fea167c3f6828b04ce1dc439c83c3047e057c1f4888f91160b822cac2690aca158c3f6859d0b2a1e2c14585c10eaa167c13382650ee21ee43d183c3093608dc15a83e90986223616c888b909e161a443c6b50d6509a63e687eb0fda09a42ce85950f16170444382a70f721d5414586ef0f9a097413287710f4608dc15a82d90c8e17e4318863d04e20aac0d681b703ee1fcc240849f0aea065c18083a70029221e2ce85950f160a2c2e08719110e1fd42ed85d70fe21fdc3dc82a907f605b415f84e9034e126c24087f305b6191c32585f90bde18c436186b304e216a42528586910f1c642ce85950f160a2c2e087b90552221c0d385d90fe20fec0b687710f4608fc15a82d70c9617bc35985870986131424d84810fe522264248483093e0c041da81450ae921d643a849e910f1fdc38c85950f160a2c2e087b905520afc3b88739047e057c16b86470bf218c436182710b5206b428d85210fe6221624084df0971220e0db85210b0e2206255868f0d6121de1e38875860200520a2c25704aa0052053c145014e03a22cac28b0b821fac3e682a305421c643dc87550fda09a443b857b0afe16043fb87f30fde13341fa85870d6617bc35385950a06144c3fa82450a4215322cac5c105461c643dc87ed0f9a1fac13488770af61fdc2c087ef07ea0a2c15087550afe1fcc26685870d6617bc34385950aca21d413384ed0786176c20b4595886611043f8816d0b27113c23742698ad215ac2c5858d0b2616541af82ff093e09a41e3487790ee130c3f682a10eaa1ee4151871904a60a2c2e087eb0f9a21fc2b78483091a212413383c690ff1fb42ba83a30fde0fd42c386b30bde192c3b8873910fb08dc43dc15f05c121e60d181ab002921de3f682530b821fac3e688670b3a21d4424848309320ed42ba48758fda0a843aa87b905461c64145826704ca1dc439c849b046e057c2b7848105c20f0c3f9864b07d21334439c5ef0d66161a438c0bb01860052437c5f70d9d219e2b4858b0b1a219a436c59d093521ae36486358d6a18d2433c59310ce0d7a434c6c90d6a19d2433c2ff09312196362864690c70fd43f7486187460f7242fc0b9074e0f0a303c65d0bd301b42f4860690a7069c429485d90aa1ac242dc2b50f451a3e362868e90b30a3411b81b705ae09c442bc64710ab1b14318485389d209340fa80950abd214616d884f8d66213635a864a8bcb000403685e10d7e18022f1c0010bca178a425c5f70ca1212621f844506bd211e1f380c704e5211621e844306bd19ae000834b0bc61abc33548438882168a420c58f0b220d7a0f9c4e3039207ca1adc35b002920fe0db84aa837706ec29184aa907b0e2421b8474889710d4225846e907720ec1f683f70fdd20ee40d83f10fe120e61f683fb0e4120de40883ed102520d61f483ed07ee1fbc408883385f20f02418c79307da1e52417c2910dd1) (q (ReplayFast.packedGroup 6 0x16e018805a87430dec1d040eb806603aa076c03301d903a601980e883a300d40e8453f870214fa0e7c035039d074e01a81d288cb0dfc23243af85d60eba29ec3810a7915061c0854088cf0dfc233446386fe118a189c2e906250c3e174830e8a870e042a1431185d20c424a8c03112a123d61bf88f4814f00cc053498d8f5e132c3d1498b88b211ea4c4c57d061a12da302c60500d917860fb82aa800317840004987836e07824c2c2ad0c83194c320463d8d8a18f245dc0971175260e242819693030394141420d889208324bfc8930d6125f62c080e70505109621284210b7125ee07083de92bf1e9c4af4979809a043230ec06d0bfe1af430e46a18afa22121f2c5370b6d0f7e1ef856507c9190e0d68270859b0b34321806c8c0b1a8430249778f5a1ecc22787aa92eb03741f048df85060a0406f88de92e713a4250497181b604324b7c4c509a21fca4b6c51b0b5125ae211842107b925a64b484d709961d824b4c755099a1fca4b3c6d909ae1bba4b2c2cf05a202024b1c3d30b7b19cc35845bb8b7a15842dd453b838e14ec25c487189ce1262028c05110e1258606383e092af12044ab495f8dca02024aec0c708920f824adc4810906150a4acc5810ae9177e35e85df00011ace35986b50d4d17ee35785fa92af15dc29984b692ab15dc24485748ceb0c741e786730cbd17be2f7867492a70f8c1f283a908c92546048801d020a01624a7c93d10ae0b6a4a6c5650781252e1d184010785252621f843091730a1414182291171251e2b784c0928b08dc447494384da15cc1e248b38b9e0e342c388b30d65250614782b505ae215c49e40cd819a03242f2493f88920f9a436c1c110d924f6068827292530fe449446158d6a185230cc2b5126117de2fb8618927708fc14e893a91c70fec14e823f126921262c4880f0b161f9c40c884911c615ac2b4851905fe0f1c135849e9197077c2c38629919618a22f9c5f30c5124ee2e8888e9273086c103493783920a0249ac5d302ce223a426c84d03c9189e35a86269267136c24d484d909a189a498c15f05b524be2e88586925b03841f1492b81c20a0a494c161008e03e2493c4df093524960e082808cdb0bfc24f45e7833a07921a5c34b0bce19b2491c1ad09590b160d982c504e103d602383fd1222247c07a49218b0e03cc48fc6b90c2f1a2c30b48458ad2120c42285a2923b0bf424e491b850a0a0406382b301e60b5c4268614920b120426f8904923324340d481f1093612741b780210605245e1fb8586922b0384142491187fa161a487c4810afa0c3426e84bc916f06dc138488989be07b243cc2bf0b960b62420c43f108119ce36286728c871814350864290e306a40f841458e6e1b5c39f81450e8a21c40d388790e560e9c05d84cd111211043a189150b0e0fa41fb890f0789222639f86d70e6e21c443c80bb074e0f1c24b891090e305143a2873f0e7a1cdc43882f905fe1ce426589171222144c288874706be0e9444488b6922f05143a2873f10e20be439c84cb08821d0c1fb8587122b174c39949118e6e1cf439f82ff11c605143a282f90e72132c2d185c10b0e0fc444483a30e81222639f83e907fa0f0c060870890e31cfc39e87370dae244424f85630ad215bc242888910e20f1a488c1450e8a1cfc39e87370a26144428c874706be212426283a507820fa445bc9150b0d051639f873d0e6e12040a283010356030c24f85110a320d7c4248841874a0f1a0a2c4810e7e1cf439b86d7028a22dc43c83a7017621041e283c707d2110442487430b1614442ba84990aee130c3a485c50b0d210639f86d70e6e21e405d83a7034e1cac17c82ff092a1ce426b88410b0e0fa41fb83c308821d0a420c4810e7a1cdc36b85c1122a1d1c39985d30b8e1d0c4208748916f120448888b70b0e246424d8513122d246626d89178e8e24562e887329227120417c84dd093922de240873f0e7a1cdc45b844110921d0c28883f7121e127a488c73f0986127424d82f90a261ce42688746921f0be439c48b78dae1cdc0a2873f0e7a0fa4487874107ea0fc4384873909ba22da487c4810afa0e8c2ba83c10b16163417f835e921b06a4180849c908314cc2bb8841096e16d422c830e921714c4484c50f0aad241e2978487096d24160d0849a9207092c04049018a1a23fe241849891fb02fc1e248cd8b12233247dc31309ca0c3a47cc147024105f618688c70ade12f20bcc17900e205f247bc37b0702156a47ac14908561192479c31f01120c72478c8170bb6204a477c2c704e5232614888c891db0be424c48eb8a42152a474c485093519a6334834a8d87069c13645f98a261f1a278c2c70f91083e22785aa841b17e436185aa8407083410784f10405239e2b783c291cb0e6423f48e38b1616341af48e18ba6174441248df838a020246ec1a103e1236e24084988c371b0430d48d98a26126a46bc47708fe050c0bb48d58af60b4414148d386de0db42d148d1839207c2467c5890b45233629985b6919717cc35b48c9856a0b5a463c30d0afa0f8a462c84f05c1230e1d383c491830be424e48bf8382096414242878ace0a1a45ec1c104b209fa45dc21f1173050404048b785f2228c24e48b5874a0f0a459c4750bdf17bc34348a38ade121445183c4916315e41f048af909e0b7a456c30d097922ae05d88a09153) (ReplayFast.packedGroup 6 0x288e1b9837708d9288612b86b4943f120426e849a90fb21f43ad4a1d875215d250dc15f1275179e01d85e69433066c0d781de82d305a42fa4a15890a127a501c4e7060506060f2818103c522960b08920837f06fc0f1487d8f521c7c501887d09ae133426987ed102a205c50885130902162c2c689d90ded21f638f829f142a205c45286bb10961efc3bb887d0e7d22962c3891107d20fec3f688a51025285650a829f0f7e1ddc39f82bb13f2238c0af88af0c8e204c1f4889308f6285e22485aa942b20643df87770e7e238c0af881312760fa41fa847b08b22042501c29f0f52280c26184d7099a134c3f68815102e23c424085d70f7e206415d816d05b6191c44989cb0b52204428d898894070a7c3d48a031032285447883fb0f7e161c15d816d10a128565018819053e1efc4ff87770e7e0aec4dc89f902be205432388af11260ff41fa85a909021fb4408851b09ba2622501c5d90bae1efc409881707f6280a509c16d05b51bde3fd86f6933316342c5871d00122662508c5130b45283e14f879d0ed21cc4506c23702be223a11cc23903c9282e28985191413202c009800900220052503c5130efd281628987469407134c14f8245140305b444749ff847609143b549998e3a162c2c6899893fb06640ef49fb82ce0b6a00cc1df0032078a4fcc2bb133527de015802901ed227e44f87c893eb27cc41685db104d27ce2ec85d7104927c61b983790a9d22be2698245115e161a4f7c2eb05da15d24f6c37306ee11ca310c0010c4126f62be84dd137927ae0ac82b905b527a640085db1011279e11982b705b105ae3e485d70f8d023e0b5808e93cb0de41bb85a6811f01041238393011d277e3ac89de93c7146c25c49e1857616aa4efc0090026004434c49dd857626ca4edc5210b4d21c617b887093b30bdc26e849893af0464224843093ab14844d989d387b2153237bc0090ded274615d8930939f06b4063828893531ef44d4499580122652073c0e707c5273616082c30be9272e15d820e939313dc29f40eb813e03aa4e3c16d02be1d0a4e2c78f0026002400886b481cf039c23283dc938708a40e849c1841e1e4a4dfc4b7097a08ac2a049bd861a120448784b7045615040e784f7030e126a434c869079d26ee28d854c93730aec16c86c7136526de1c78385135d26d624086030c3e15442a785030a36126425b82ef060a0c724d9c5210b5126c62fa865b0615198633086a6932f00244cb49af889a114430049ad808e13540f24947928e0f9a0c2c1fb030926ae3ba877f0a2e268600489a09353004c00880090d5d269e0f2862b0ccd26961c3832293470e2430049a18022004c348499f861a12dc2b783dc933b140c2a8499b846e0b624c8c2c7052623bc4c882709333004c00886bc932f004c00887a0932b004c008869c8def004c37b499183662642340c68108a5264e0fc85e4932306bc066498f8c72252633283d29217127424d836f060522ce2bb8537096d22662b583c2820f07bc08381ec90c71f6c40086fd0bc91f9e29b84870a011f9640183fb0e391f3e3e788028fc31fac1fb88028fbb1af41fa86aa8fb31afc1fd86bc8fab20e440d83f50e451f4641383ed10411f3e1f687fe8f9b1ca41fe87f68f6f1edc43187188f6f0fc41fe87208f131dbc39183fd0fe11dbe1fd83f70e311d4e1ef83e10afa0c4239bc4830ae91c5e1b8836f078d12fe2b983c6897712ec2b184be8def004436b46f185ce0f1a375c3f7116503d626b80f4802b1c1400a46bf8dfe1afa35ec6d30d791ad637086b48d5f1ba435746d78dee1f52355c6fb0d551aa638186a88d3b1b5c34e469b8e0e1a6a34cc6d90d311a4636e86908d171bbc34546c58b1a242a360c37d11310d7e379835e8c8b1bc432242e9806e0ba22a9c22d0aa50c4e1be8312861f0df4187431186fa0c4233ec6f30cf90c2e1ba830a86130dd4184430b85ca0c2a184c2e506110d7e375835e8027004c1af400980120d7a008c01106bd00563f280148d7f1f7400a46bd8e2e005235ac78900291abe3db80148d571f6400a46a98fc2005234ec73700291a6e3f380148d331d4c00a46918ede0052345c7cd002919f63e880148c8b1f3c00a435986b20052174c2e900290bae1758014869f0d3c00a42e785ce0052176c2ed0029184632286108bfb19142fe46238d5e188a32dc6af0cb519a635f866880031afc00046798d7e1a7232bc6bf0cf9195635f86548c1b1afc306406d8d7a01b2329c6bd0cad006e329801a8c57194c315462f8ca618ba330c6b50cc118fe360863e811f1a2c04746658d1619e2331c68b0cc917fe35585fe8be31aac2f8461f8d561aa2304c6ab0d21180e3558662830b1b140c244f58d3213d22ffc69b09e9061630f8184811f1824047406d8bfe01b22fac60300d9006e2fa801a8be317c400d45eb8bd6006a2a9c5af09ee154c2a048df854a237a066c02b0199246600489189167134445940f5853e03d2451c2ed11452116176884482fb15f40be453b8aee14ea485c3a5129123ee2eb890a91330ba447d42f380ae22620dfc02d037d06f601681bc85c70b8c179452b86f214aa296c3790a59114e1bb8452809300a4024430b805e0c2a184c02f06110e561b98394872f0dcc1cb40d98056036206bc02b01ad256e1c0895a86070b9c181405d8062017202cc03100b1))) (q (ReplayFast.packedGroup 6 0x65a50ec5910af22872050c3ad014210c2548c29f036e29fa547c0e10b02100c2ca48d1854a2342546c2a501be0452545c117027e044a544c6230be9084e1098211095523362eb857711992a1e26d88da867b14bc24384b883cf079c19e495789b6255a542c5330aee2a0e2da814f0b6d198633085508a4f149c30040e9829a03a2540c8550d1e09d425680c7060a0f8a53fc0d107e6263a53ec25504ae1e8244ac5ab112a11ba4e9c9d30b5129ee2b283c494f30be425045258a4a147c3004a77803a008c0f84a758042009c0f846e3871a131c37145af8b5e08b416a4a73835a12ba538c3a31065181e21980ad0c0d16c6070892d07be15cc2d882828bdf17bc1e74a6f84520b52536c38d08e529ae1f183dd029a25f604f80e892a70f7c1f189530ae6053c4be48bd917a1262534c0c1078529461d183c0948f00e411781ea941f121c2ba49a3817e0f140108112931b10fc1e1497785f623f24adc3931345150e2af85570442150a475c55f0aae08844ad48bd804e0c0a448c38d09aa153a3cfc16d11211b9625486938d2619941e746e38b9223aa336c22d0a7d054e0a989770f52057605d80c30f41054e0a9874f12ee19b426186e30f521c4424281a302ba1b943d884e70a261e8c24f83fd077e28442e08a0e8dcb1e7c3d487310dc61c440d184850cda130c45e87a305f2127c2888a510ed220cc1f486e4917b151424282550f52068c0ae879f0aea1b8c388866d02a61d3c4bb80ad062a13b44aa87b30afe15f42e187830f56034407a479f834612143d48977074a0ee4523849e8cdb19b438886e392ee03043d4466d82a61d3c371866d0f4612140d184d709361da439885130f621b9650d879c8dc70ff43d1866d8f520b3624281a31181054e4bb87a9034e030405d80c30e621c443d08485149e1ec43ce815f053a17440a9849d0ed20be411f87a3131a0ff44474153834e25dc3d480bb01861e842428a4f0f621e742e880c10e220a74398815f02fe02b43cf87a5098613ac26f87a30f5e0ff40a989210b0e031c35886bb0d1e224c2fb80f9008600f41668783054222f42bd82b313661eca166c1bb0199054e3d481a712ee02ec06187a1090a057412a8153074615d20aec7a70b1a162c523866d132d054e3d4897701821c4427587a307fa137c3d784c3034e02ec06187a1090a293c3d88731015a1b9437187a50f560c1c534878301a20a5c1e9867b0cee17dc31d860901e624f425481bb02be05740a98521059929a612a82a110d929463d3843f14a1299e0b080f292ef25dc3d44a659126083a531c36d09412986332869294b706941ad4a45948a0b82523c7a70a2214644cb498f860e263a4a1c26d1286095c12a8a4694af120425e4a53818e11243a9484d909a0b824bbc9770f4e1cc43ce876914ae2104530874f14a6097c0d581a30f420e9c1e3859b088a1cdc4cb4a53846e0a6c4208a63078e0f242b783e914a6127438884c314b529864208769034e298413682a70e22057c53183c7079215bc1f48a4f093a1ec4261893a94c71e9c2d08445093e120c4cb4a618ae212fc52ec5a1093d295e17c82ff0f46295c3a781a7131a2974145829104da094c3c14a5d834e1e9c52e823f0f62293c2b48571090609b44cb82a7054210fc388878314220ff42e085db0bae161c3d687b30d760afc425895c94bb297452a87ac94bb069c2208a6114b926363d184d1131a1ec42408a4e94c30a9c206826d14bf15cc1e14a5b82be296a52bc2f90f460a6c11b84d714aa1eb42208a5714bb1c440af83fd14b7223c49d85c10b8e1ec452cc8491421295e17c87a30536135c52a87ad08820bfc18087a70dca294c1e188990ae60e8c1d283a70f56265c4f783f10a22068c2d1826d0b82176c2ec82a30b0e1ec43d9878310f31aec425887894ab0fdc49a4a5387d2103c20687a30f5a135c49a4a51888a265a526c2f908020f124bbc5650ace158c3b4879d0e62293413689770e9e0a9c3888a4f0f62294426284d10f5e244c3d14a5182be238c49d87ad07d2216a527c4e911b125de2b3879d149a09b414587310ed215940ea823712ee15ec2bc857705521ebc2668a5107d210345274a51878a0f0c17c84411076293e49a87ac949b1da42b28199034e1d3c14d823712ee15ec2bc85770f061eac3d784cd036e077c31288550d1e09d425680d1060e1c443d182f91493103c1e249778ed208dc14d87310aca1ecc2e389770f0616042bf87ab0f5e133452487ad14970fb449a4a4988820f0c1f4840d141e1c424bbc7b30aca0afc16c864710aa224c45b82730b561ebc2be87ab12ee03442208711081a0f0a523c30105cd291630f864c845708a411585b692070934481495d8b9a284a058c4ab095206d405846078c2e17b4079895d08dd02c63038308807700ec05880f89487094c15182848bcb096412d82e6819f033c06585e4948318e451fc66507a128f617c8a39093928ee22c8860947315bc1e24a378b4e0f642a54a358a7216da519c22b039d263e4c78274946306ac348487b84a609b234fc24510f51a0e45b886b136518461d682570ae90ae6192855681af035c22986110d0504be15c812f05b514ae316869f0a5504be09782ac945f14c42c785b4945b1b5439a8600945715fc24481cb097128a616385a885630b1c1584a2787fa1fb2512c51f0b51) (q (ReplayFast.packedGroup 6 0x69c58341e780ea200c2e7807d069a0fa40f3871d081e1fac26885870516069c06087bd04da0a4446441e780ea200c2e7807d03ce1ffc20087eb09a21cf20f3c0ef07d201d440185cf00fa0f2c20b81e70b7e161a3c7c07506f60dfc2208477081a102c38e87eb0eea17443de477580ea134403e873d922216fe14e87bc8703113c520407d8d76212c03a87bd00fa1e3c3d3877500ff174411f895080fb1e9c03a87bd069a0a843ba823f0d76212c358889300fa16fc40785891542176440181670e7901f63d387bd00ea01fc03e85a513ba0b54403857f0701254614882b505b12326129878e8b7f01d42e888c905ba16fc3c741e780ea13140f3880691ef01d42a2837d06fe0f7c1d183ff07ce15e42ee40898112153a2dfc2b3057616fc4074879852e24f213ac0d104e90e061a6837d07020724140857109811f962068b068f9f0d341be837b09d62c0a3acc6f3069a069c1ab837d00fa0dfc1ef897d12850d5e2018b0683cf0d3426f8ae906fa0dec17c81e712250d361a6875886ab0c1c1e7434d8f7a1f3c3c7834d0f9e1e3c14d80750ba2091426982d90c96221c2c38b090e3a0d540ea837d06f60dfc1f483570ffe0fc43f587fb088211e417c83c912a20cea1abc37d06fe25ea1aac29b00ea174412284d31616161c35d884b05b20d361aa8357069a0acc2df880f0576265a2dfc37f070216242bd85be8f9f23dc4078879057e1fec401807506aa0d5c1a6828702ce22bc1f487e10f9e1f944a3c2f9074603041e24879853601d41228879057e0a6c03a85d1048a134c1bd837f0b0e0fa43fd844108f2054416f864710aa224c13989470b560f343ff48f7853601d42e884d306f60dfc47b88550d62161c1f487fb141617645864a0b8f9e15e458b48f786aa0d5c1a688f7056a265a47bc29b06fa0e0445b8271100e06b42bb84810981225e44b89b290f7068c0d5880b874e0baa33ec18f039d01d63fd87bd00ea0a2c14e829b05221c743ac878f0182069c43d40759416202c03f807506f60e0433e85570aba13a4127467d9416202c33e8933100e0d341aa8357050e1e9c3de87fb0b82175c2ed880f10060aec4fd864b110e23dc27484a1159e0be458b87eb0996161a47bca0b101619f449988070eea0d341aa8357050e1ef403f80750eb2093c11b84cd163a23da33ec7fb1416202c03f807506f60e0413581a7034606ac127867d11ee15741d3859f16212c762738a550fd52c6e0d38a4e9633094c151826c962f0df41bf83e90f9e21843fd492b8b0224aa58ac2b513f52c2e58587e4962705bc2f44b11892a0f1a587c37d06fe15f42018860928f0df41bf8381116e09c41398807035a031c4a34b0986fa0dfc1f483f516112c2e1be837f07d22c2a586c44108ed2c2e4bd87ce96131ffc3fd858110c12c1e0608942960b0a7416c4b0385f20ce2550c57b15412c060af894094170d541ab8a0a928f15f44a34aff8ea22bf6148874c95f704e40794af995221fd257bc2210a812bd63af8245104927064e08794938b0b1c13849ad887e11144e2462989a6244431489ac95e725fc1074af1860212fa510c50d0a621572501c255144125d624f849b06da280a307c50d093518161d5897481b3181430780d8922f0a6c48b461d95820a040cb822505a905c630e817093c706b44f14aef91da0be42078a3895db2124575c43f0b4522be2e888ae90b70e8c42d4ae986fa0e0425d4acd8b9226ca4dbc377136d14961bc852492b70dcc4ad40cf8056033a4d7c377135d28b62b78acc915f0a6c45749198e7628b2073c58101cd22e655d88b880a3014448c46e589be1b92436c00d10d92aae2758aaa957315ec55c492d8b0224b2499c4811265276624089d890e3145443849cb8b9a272a4eec5cb13b92b0e2c08ac2950f144c5434ae78a22282a3f3c58f0fcd22ce24388b293431dd44d049978f4e265a360c0370d810c4e01b8312862300dc18842b785b20b8415b816f0be91a7e40780090d3d2b960fa821d03a52b8e05e8ae1834a09b256fc9a315bb2a2c0764adb8122017256cc09500b12b5e17c83c494cf03441f78a6695ab1e0442c87b28d3f203c00980110d350a6614c869e95a70c1c568c67307a52b3e2b1849a94af07242bf830e80a313ac02848ff85f213ac47f430f89be295a049c037061d016e049805b03e12b361e083c3004a027c1764acb8ae60f72564c4c70a420faa563c489038612e2436c00f10d92b1633983ce95870eac07283e6871f0e3c2394ac1850a052c14044f58a3a07f427a428f8f220a3c3df4abf874e2af42b9826c957b067c0d282ea957700cc01a828483db07b40498250957307141678280956f06641364ab594c20f4a559c4fb0ae921b612c886c924b09644924ab18ade0f1a557c1c9050916be0e484b905020a140a585ae8a530b0429485a8955b06a40fa4aab834e230246cc1a711b12aa63df823f0eed2a9e3e2823f0ef92a961e183c101760b9a551c7c9051e1e6a435c86b041d06460c882570d5d2a861c0837f0b692a7e2e6820e953b05b414c83f890b70ffc42d4a9b88ae16442dc4a9984b2072c1424a978222007408a499584b20ba2049c1ed012607c2372c4810352068417484bc850f1cf44ca427f850e09fa1f5c30707d6113c37249b98b9626e254ac1cf0afe07421fcc04707f203e2549c2250452) (ReplayFast.packedGroup 6 0xc440d68229025a11241f38ac3157a0bac109c0bd04d904b615985cd07d220543fc86f50fa61fb439f84cb02ce16ac44a86cf0d9a1b2c21b8435109617b430482dd05aa0e3c2558213025a149a434c30710d11bc617586f091eb096c47a48ad8ff622b413f4b4382062d1c41587650f92209c2668819081e1fdc14d874916861e025a3c103168e1f143e187510546094c1f487bf0806103c06087c10f7209b4491c4cd0b8a113c18388690546083c15981ab03460f3c357867701b61824491827e9387270c5214b47968e1d7c081882307d2171c14d84cd1696161a5a7c40310252d1e0818b470ec20fa43ad8403081e1d743aa844f060e21a45a74b4782062d1c1e585cd07d20a6c5a28b61081e25a42c389350d6208dc4498b4096c30a6c40a877716bf133452d4b45828a25fc5a24b47853617341f48b5f103a1d043d584cd168d2d7e14d83e90806102439f8969126a2d7611b877695eb209457a89b896b70e142364b5985ca1f5c22783ce961f1ac44498a9e94b708dc49a4a3f80622c3a360c587099a20520f9c51309ce126a081c57f04a60a8c55d8a3f0392290c1408ac101c2036c07f810303e62d64360822d0a822d6c0cf8a5a96b715fc0e48a4301fe2c625acc48915c20bb25a8c2ed045a1b0251fca3f0546094c5a880db01fe09b45abc1a303561aba5a8c2a304a615fc52182831532073416a8b510546094c2bf82830282290c0e68b3d021a0cb419b833511b6120454385110a8212da5aac0c707a12d4605b80bd0d5d28fe1f48a3f104e1d7c2e3829b16a2161c26b87f1081e204a5a8c29b104e171c5a5c6bb10962d265a4877a947f0fa42e98a3f0eca0a6c5a5858709ae1fdc5a6c40f10312d2e35d884b0e92059c2e98b530f0128fe5a68b5107d22d2c0638b550eba1d3c22789cb147e1b325aac15305762d525a5c5d30546094c2bf8a4305062a640e682b316aa1d743a789cb0d9e212c3ad840f16952d562e983e9053605142c3816709ae0b6c3238893153e1fbc207881096a32d3435d884b0d62224c2e98b41168a059c5a88b53853608dc1704b518eba2d3e4e5874e969b100c40c857f01c2290c0e682a31532102420188130b8e03845a68b4f0546094c1418b3d05a92d3e05b80bd0d16245c34c4b4d8b8e038435d884b16970a8c129828305660b5459e80b7017a2d2c14d8698967b2cf41364b4b816e02f44fd869c969327e43d6438f82ca0e3a4d8c37513612d1e15d8587109e27ea5a2c74113961cc25a1c23714a927362fa89cd04660b7a59fc36d167d0ec621f844507622cd42ba835f0012004c00882ec96831de44e58768953315fc54c4b3f950e144c181802712652cf60388141021a007c02e4b3b816e1b5a59cc9fb0d8e272a47ac3ab01ca02ac47a8ac28853096c1d580e5085202aa59bc2a10392094c244819f0c392cd62c58a0e964312245904b338176030c4f74a418ae207245858a409663111415ec00900260af2597c6bb0b0d2c962eb8b24965b144c596491789ae245a47ec30111f9235606f88d487cb163c1f24b2d8902136c54389890aae1564469809b81360e8215ec0110d7908d615e823505b107ce3ac81f29657155c594c09b0ab12c9e00b8048964b255c2898a8701260c9445d4b238b222592590c1cb09792c7e55d871d0de523760e088dc963b01cc0bd4b178e6e2592588cabb0e3a0a0414181cd01be0202587c05501012c3612288909617137c028473d809a2a5c089873d004607aa584c5890bb216d2360c4c10d8212e2583c537090e1302581c511093d2ba62c787369543137c240890d148215d2538c44512f929060e48995061d282e24082f911da21042888519141522b60e2808080fb01f4456469f888a10fc34f4a2d875615d24cac25b1329237e22188de9417002400880130d5525f6008800900261afa4b2c30105fe254e1af801100260b9a481c0110026002435448f7888a237e28c88ce86cb0be424084dd150e23b440f8ae7074610fc1b248c9890a15d2202c405088229c245dc53309c2155a45cc097049d200e1228802908b004c345480f89ae134c3fa48078bae2842401c4d3111d1ffe019803707c5118638e85b90b6e118429a80808ff700cc01a827e827304e407b47eb818e06b43f2c2b304fd073e0c381ce8fc308fc3e7c16d0baa0b823dec533097109e613c83de8f4f11144d4418d8776128424c818d0ae2120c008835f001227ba3c7c56f076a127a074c0e907b913fe27f81968eeb0e8c1b2407580ea254a3acc0751205002603a8008802301d4008401380ea004a39ec07511751c7603a89648de701d446f45bf80ea22e2285c0751089020603a80808a130e9434f442991ea0f821bfc6e511110df61e0802507850dee214857486cb1004419434d85f20f221a2c46f06ca11ca0f3c43f088a0a1a073c509068a142a03ec4890ade0c3420088c710c2039c0198421145901d63fd81e700ea1fac20587ce80eb079c3c7844100ea0dec1bf84d100fa0fa41fe83f108f21c743ff88f701f6216a03ec1e70f1e1ef42e0807d069a1bcc2c3828b053a1c740d387e483cf01d440185cf06fa1c740f387750fd5079e0f387ce86fb079c3e780750b7e1ffc5878807098a0df454781e71006173c03e87e10b0e0a2c3ac45bf83ce01d440185cf00fa0d3437983ed0f9e1fac26885870516)))) (q (q (ReplayFast.packedGroup 6 0x14a423789b708e9285e0b385cd10a1258621f8964906f05143a280c10d6215f441b88551126285c4b042fd85fa1282589c5250b5111ae23587be8d8306dc4e2446b8eb61cfc5a58075168e171423587f90dea0afc360446b82ce0f2c2358b510fda245c35d884b16a61dda360c811041e0fb422782bf0d9e1b34364884b0c76199444386c1122e161c25183cf04e20c2c0d981d90cba2c4c16f46c78ace2582328c651133511ae3fc86f5057e20540db84cd0a121b1c48b82710c6e215431a86090c8e1b2425685ab06121144235865b05be090c4e649618ae625841394049803201225bbc1a303561aa25a8c30d0afa137424089bd146607ca565c56715952c3e03a8b51081e2c3c3ca875f0fe2135c3e1828d0b8e0fa42c386bb10960afc5bac99b0ef529c621f8a70961f2d44201840f07d201d42e28b0f0f0a1d443e087b9168e135c2c38b678d6229945aec2c70f392c3e5a885c5081e100c03a8b0f02ce2d743a6875d057e0a444374b5d80ea2d44201840f0b8a2c3c5ae82bf168e059c5b3886f0fdd2d9e15f81670b8a214448b486f90de2a7a5aecb470f261e2c26b8b670f052c3e397872b0e821ce415f8b0f122d2d465a8881296af090c0b182de96a31efc5a8875a9627056c5894b5196960afc03a8b470b9a0fa45a8873f02ce2a7c36786c9109618ec44382df04e207642c34b5190222d2c15f8075168e173420487ed0e7e245c0b386bb10962d7416f4277805600b413b4b4b80ea1e423e8c1a30fa12bfe57f8b4785360a543c246c78d8e2052519c4bd096e061c5194509857e1422468c1ab03461a623e8c1ab0d691bce15f82bb0f051b1e36085098d62215445b41e98d62161a07fc1a30dad01d60f4810303d201d43e480ff0eca0a8c12980c116da209c2e9829b0fa21d240b38803105a1b1c26184d7099a1fdc4158aef09020be4438850d0a120f12363c29b126a08dc3c041e980ea2062081c253054a04b203ac2530d8e0a9407f807500620134029812d020615fc5a581c90de6290c56080db01022cdc5a841038d8e01d40f485810ac6015c12982a502062d5c40941e98d8e01d40298253054a03fc0f480b701b616fc08841e98d8e07a403a46038c061ada0f4c057009a00c412982a5034e09b407e8b7314860bb40f4890a80eb094c36382a501fe2a341268075054a2a34468424d8182044c1368ae30066067c55e82e7078901d63638b470d8e01d44098581049a2d5e40888150fda2b2440b424d8ac6094c1528103834e13a413680bd121501d640980ff0d8e0a94188807516ae2a341268253054a069c13680bd02062dce0e084850c390936152825309d209340d381f4951b02dc06d8112849b0a943ac824d01be16fc54641038d561a2c08186a8915322a405f82e891a307242bf84df0dca23425b8c05705f213ac19f4b5780ee01e416a87fa969f120c2804b498e8a1d1c56487388f5709144dc407581c201d2363c6c70f86204c1518253018209b42e3875f05362d2432387ad0c7a0aec1568119034606ac35f80db11411b1e3d580ff0d8e1f143df825305460304136857f169e0e9c5ab4b4f966a0f0c3d3c43f0f4d2d2e15182530afe03845b68075153202dc05e82e8924707dc0cb46c792461b1c5a0c0c10eb51b1e49187ab01fe02dc05e80c105460a6c40a86c70afe038403a8a9905d12c7642589fa92471eac07f89230ec2094c1518b6d0eba0fb412982a316da1d74227857f157617343a7826d0e560aec4e581670d9a225433284330eb60f241e18027074e0b9c1e880c71531248e3d580ff1246094c1518b6d0b9a245c14d8b450d8e054c15d89fb0c8e224c4e58af5903a1fbc505c4dd14151b1e2e687a910221ddc4e586c713f1248e07f86b10d76224c425825305462db414d85cd168a059c5a98b40906f0e8c59a8b4f07851eae07f87ab0f8620dc461c0c1102520de2e3875f0536133446187ad15ea248c2c3883716e220ea491c5c705362d2a461c4a305462c723d5c8c30f5603043df48c38f561d4415184a301fe2c743e083ed0f7e094c13689230f7206ac0d182f911861aba5b7c7c70bf22da25b1c3450896180258ec58101c201d45b6811316de0c423d5cb1d01822c742e684a301fe2d8c3d5874f0eba1cac15d89cb089e0fb40b3889510d210cc1a687548f571734266829b168a059c3d583ed16ce223c11b87688f570a6c26687ab0ef208dc52a89b90fde207c5b8c51316d12d8617c84e706712c765b082a316e2128c07f858101c201d41888253016e02f452182830dae064c0c38b1d022a0cbc195849c96e31d6c40887a9099a0a6c5b34b618546128c07f825316da20dc3ad8b610e7d2dbe027899496db16040708b6b8226044404885be96d3139c5774b6381c22d8a5b3c5cd07da272c4bfc97f0b0d2d8e2c0859507460c441f083c3078a108419584650286043a5a7c1e70e7d2d0e1c184748a4f15cc4ca892c81ff03fc5a18b4f054a094c5a68526969f100c40c4b1d82822c7416a41039592005207fc0ff16862d8c12982a5169e149a07fcb43054a094c07f812d0f7d03fe5a1810301fe094c15286c296cb17b435c41039686040c5b1c40f168f015c12982a509d6069c46e826d016e02f436b41038206094c5a182a50a4f104c096c0c10d85040e1298b43054a040c2c08403081222fc55d82850506) (q (ReplayFast.packedGroup 6 0x25da4c6c2a31519245e2e98916926f0a9c57149158ace2902214c581085123a62208a7091bf176446f43e58aee0f9246cc577160d19f62bf8b208447088c33e48d184a6280a44bc4d30e1521fe26981e290f715342a78367072921be0b182e0908b273c07b45cb8b022452284c519134106fe0088009108905a62e58508826b04d40b8415982b205a20c0c181037d219e0c181bc90a3011c0f143d993ca0f644f848378b960aec44b480194ee016a285c1a70a151ffe2be899e8a17176c28547db95ca29d23c1cb4715f908f60b1823c8dfb158c280423d847a0b72338c1a303560052172c2e50951142e289850b149d18d60d388d08bfb15fc49b455d90aa224c4e289e30b5114a60d188e881b30a74388402b80560362214c3ab01ca0f821abcb430ab90bc62c0842885bf17f4338420b94222cfc54342098906126a0dcc0f9148e0b7a093c44d0b5501d61fd871e8037006c03a879b0f92209c2e98291024e1d243d982b513f6191c3258855110e09c40d6881901820a9c38381a705e609b41ab883b012615c42b38587149e0c3c4b7882c824f006c3e488270ba601d43cd87070eca049c060874902ce2b54415878116a6192c44389170fee103c096c2f9122621ec1e2412780362062092c0bf114504062b8826c803701d4093879508d61f0c31a82a70036040409682a70dfe030455f825704aa1afc0268ade80370a442e382a701821dec3a187ad07d2100c207881b0fe2006c41189ad104a01fc268888a80370a442e382bf0dfa1f6c40084cb0b0e1ac435d88550c7a224c42589c511de0aac156812f0a5216a416c82db0372031c06984f30416082408f8125047a054408688630c0200e4178801a8d43224c4d94635824e204a1c2c257016e09b20a1c4831605049e23586a102860a9c06086e9157e01d43c287330f3a1dac1638127020217341e187c1086611144d484ef089e1b9c3da87bb0b8a083c1f686cf0d9a225432085ed02a2055c0b282ad055611b408b811f03f2015c30083850f71049e37387b50f760fa4201840f0b8a1f043dc844f041e1b3c36686410bda0ab4155838f0236047c0fc81fd16c618040938b5a8b9b0e944c6424d89be12720d2cb490e81050e350846b00ea21fc12682910d42030423582a710fe01d412682bf0b9a050c02b889d022e031c0a8886682871a84235887f020201d41268b450b9a0afc0b382db0c96221c323889310aa024c41d858710de130c3f785a904e2132c28d81ad09762072080c2a701820e8c1e283c3087e18d40a187831062159c12a8acb07c21ffc1738101034a25dc46c81eb062212cc0fa4831854e04b23c1c00b106d050e0a184648d070a4442881448c6b0a9c0608117022200c4026812d01ba18d2126c2a70b9a1bcc12687931062270422787830d9a015c44e866516a9093615383a30d06015c44e897701ba280c126468381820e8c1e18433054e1cbc0b386f30dc217343c583f7112a112441b868306ad21fe35085cd08d601d41f48403081e1e0c15f887f136e059c4e6486f82ce21ba4e6c29110dd26de03a846b0d420fa4201840f0f060a445a2486f857e1734437487f87d21fbc148874102ce0b6c32588870b0e130c26884cb103e21fc40e47838b9a1e4c3c5844f0e5e1e0c0b389cb0d9a21a42f6879714da1e644d6c4e310fd236608b8a8b012e05ea350cb4b08d617143df82bf05221a841fb87ed0e7e1ea44fd864710aa27140d682f28d431efc5a58291057e171423586a10e7e1b7c3d446a185220afc408873f0f5227ec323864b10aa224c44389c50b52161c0d6851b094a1a8440a487f89022362435c37906ee16b241bc2a7016e0eac06e811300ae1d4a341c19f034a1ad2235c46b0ef611ac41b88230f86171c34180c10ebe01d43ca828d057e2c3c11b84811336191c325886510aa224c443851b04e209cc2d581ad10d6209428984db16d212e425d857d012521ae22480c70dfe1d7c2a284d30b0e0f3440d83a3137a1d4a41bc46b0f86171c3af80750f2a0a3415f88b710aa191c5ba468388d6204a284c28d057e1a0a235c0750a121d445a385c50f0a11ac41b87c107da03045b3858709ae134c5b787b8906f11ac284875100ea1e145878b5d074603041e28075168e1714374878505f21ee41fb84d70b0e1ac442a889304e6196e52985aa8c6b095417345098c6a196c15f85090eba0a44395874f0dbf173459c45098cb618d42358075168e0afc2e680c10dbe14244fd86470c96224c4438a9f122e2bd2284c2bf0b9a22dc43585088dbf051457987408cb718d423580750e9a1e4c418865b13961e0a32dc0c10536173436786c91096221c48b85870f061e2c26184d313f2281c577409b8136156231ac46b0746173458780750c6a1d3439582bf052203040b383c3078a10cc21f844513be0be4288875507ee1bac44a87630892196c3b0857d12661814468465b8eaa132c43f463588d62c3c1e585cd00ea2d1c36f82bf0a1220dc1d185cd11fa285c48b80c107860f1421f896505f2162c3f9857d0ffe1cdc12b825506b5142615f85cd036e133428488b7122e051431b88550c6a059c30486470d9212b45ab89e50b5600bc18484510cb6273236fc3a30b9a1b7c3c3872f0182059c47e83c3078a280c21989ad05f213bc2c5878b0e6e0fdc48b857d0d621ae43cb88930bda) (ReplayFast.packedGroup 6 0x246a108c2a304a6003c06d89c3050504be41187610f8a20a42e08253054604bc0cc826d01822052097c74502ce0a8c269829b048a200c52a884d07da20543f98039103a038444e408b856a0a44425863b0c82254416d8271055604bc108808b03b22a2443342018a560802507c82300362d9a202c3fb07ea0ff4411881d080a1fca369c3070da5264e0db84ac931715dc50744e580ae13940f849278902249a454c05708060a942c080e1151e22fc454811285fb13ac17e4975833606743354945875603741f14101860206ac080849e91cb0ab4155811b023a264a03ec07d0e49235e00381a312e90ede1db8abe89f3163c55985b68967163c51a4399954213ac5b8890d03420ba2048c40b088202441a6415d847e17442c386b30aa102465c18a9b0882212406080c3017625142ec884304d609844c58b5509f2024400a815d14e21a7435786ab047e2c041fa815f0d6a200c2bd8abb13dd024620584410bb2262c4218b85032e02442888ab08123234c472839911ae02441a0833b09660c4a5c2c56f0916016227cc441081613e41038ab100e60e6446b4b558ed61cb436e870d0ef2057c1fa8b5516221d2a4a2c78101821ca43a4840b08821f240af80bb01861a6c54d882d170a1d9441983a31042134c14f83f5128a17443e44b8584aa1c1c5884b838882102c1d2883295630d7c009800900220b9c17583c0953721242208a9e933317341e189238aca2bf2428c2c70cb5202e26788508da7034456845fd843a156a2cdc2550d5d08361368111022606ac0ba805c80fb1c7c03e83e90da611042408a75085208343db44298afa0e8c2ba8255159508360968913034629c2075c481122620cc48681a1101501f6214871f0b4a08341458b5b0522139438782530bfa0724520814b00fa03ac361420d88521c8c2e3871f0e121c4436f82bb0e4227ec2be8401061a191c1068860885310a43c487190e46171c2cd870f0de61c2438889fb0dbe191c3258721110e15f42408587098615722cdc57f04a61c2424081670e3e171c38882bb0dbe0b6c390864b0746221c2ba85870b36134439344298e3e16945ad82910e1e1c444e78a7115c210a435e407d8afe01f2165c6410c7609c415581ad124504de16582ad026e16aa336cab10cda2a6a2cdc8490b361c444cc84c309d21c2c5c1871316b6171c15d85870d76212c4cd870c97070fa453a871e933326642b4858b0b1a2b5438f4b31887e2cc2584c16705c12ac622b8b0893972ac424f44298e46171c15d8b830c8e192c44988870b56272c224872108521b0c200870b122e1c625c1c2bb0b8e1c34361870b16ae266a361c25305421b0a5c0c25f0356068c4058ae896ff1f9c1f2818905930894102421785920aac10b85a896fb138c3dec5770f79299e53387c096f7008c05d81a30d5d2de622083c0933f0f441e780d5133d08ae125822b03d51f6e01087da95bb2b740894b758f2a0a443e14b73856a22da5b7c1ab16dd2c8e1e38ae9164615d25b7c1a305d52bbe11b8aee95c3094c1508ae096cf0fec3924b6382da2d4a5aec913034606ac1744b5b96ae1d4414f871296af0a7414d870a941f163c5074b558efe200c3b54b4b8b2210c20fac1a709d207d20c5c18703160a025a4c175003512b618384cb095904e6099813896270e1c1c88b12968b0c1c4b14b1f856a21e24c5c3ff08b20e8c458898b08ee04fc58f4b43887e277a59fc3a515f92cf617b8afc9303096c4c04b3988be1b1259bc4010621262e1ff898a964313ac2b888c095ab259456a493f927e29b258fc09902ed063647b85890b4a144c4038aed03192c4620582f4900f16244034a3b87fe28ea587c3e70df526ae4d5850f0efd0c9e458832707cd0f861d4845f07c12c3632f831e8d131a2416d4b0b845a0b4a337c3a908be19ba55dc2531575223612284d311192aee55d82a10db12c1e469851911b52c0e3d682b50f29089e27e82270a7d2bf61af8011140506160cd81b103092bee0998afa8df31ff437c4af58986126a37cc7d70df218024a9c1fb055522f645e849a872f0bdc1cb45938016000c35e43ef84a60a8c495438187de164a17ac2f909d6069c24e8a3d0ac615a42428b32812b03441f7838080b30df41e082f512a5007617c833f0672025402c801f003a28f2579c56f09122b2a577c23f0ec52b961df814295c708fc41b4381870224f253ac56b0b16163453a466f87ce029c21843978a2a1282036c06d0cde0e5a56fc2550d7d2b5628a8498805f030c05d86be805300bc01483208cb7224c42a865b11dd2b2e1be8aa4955f030c05d80148c1f120c3074aa185f213ac092c8c1024a28f254fc5db14212a361808a8c90df090c4374a8d817e0f2233ec48109b624cc24c867d14ef009c173448d878212342ba4a7592ca0f02538c0c301761af2529c0bd035609b2523c02f005a12b22dfc0ab0aca16fa520c2a10afe2aba50bc8551279280e004801313dd04d616d82d9011604d24f2c1a113c921a61f8886890070a6c40144f58a0a13d24e0c57b1381279612c8b7293c7052c59e461d84b218722d7c57f0b5d273e2bf8b3690071744401473d80061cf24e6c57f154111862bd84608c530a7c31445b18b0216c236fc2bb0dbd27061528b1e936f15fc58845d58baa2c324d8c48116150936240824c933f00bc4d84977881e))) (q (ReplayFast.packedGroup 6 0x4ba188c4b9025d0b5625e812e83df12dc097418d894614f2048c533025d01e6243812e80ef1204097406f89460c4a01bc4a3062100d626d812e8063128c276400d8946160a001c6e9000600d42c580310b821744382800b8a1e168a001c0030016003401b86ff08821b5a01bc7c5006100d6006800b000600d436b843f06bd00d601880350e0e171c37440358062201c38285d10dd100ce02389868063164c16a806f00f201dc45380350062002c0c68251076e00cc36c863503d607bc13382a7098613ac42d87b70b0d00ce037807900ee229c1db8441001a000c00587a10d5e024436e818d0e0a01fc3238855056a0b5401b8033111a22dc1f487030a161f742be85948a170fa4037807900ee229c06086a9069a1bec1f886ee876f01bc03c818d04a21c14048800d0016000c35787a1056a1a7403b88a7006200cc35f817b02ce0edc36c88af07d21f64060810e876f164c16a803500620034001800b034e07ac0f782a709861f642c3418d8122003400580030d5e1e8415a869d0dba01dc090859305aa01bc03c88a7006a00c428983b70d7e27ec0b386470a161b6431a8b1b135a13a42b185690ade15c409781f10942063413382a7162e0be434d85cd1672105a285c091122e2164377870305f22a1a1dbc5130b260b54037807900ee229c01b83b70a16176c22089671086161c1f48a748b270b54048800d0006002c35d884b0d5e1e8436e869d056a01fc4cd89fb0e0a1b6428586fe85ab20bc048418d912602442d5844910aa00dc0068033001622dc4d986d90c6a1c141538a4f0b26158c2b78879161d024603c8077001a000c00586e10efa02442bd87070d5e0b542e382bb0ff60a2c15182a10b261b640c686bb109624c434e418d8dc202442bf812f099a160400680030016164c3ee829f0b0d0246370807900ee00d401980910b4a0b54129828881231b8401a80330122094c1424091801a000c00586d70dc200d40198a430f5e00dc006800300161a6c0c686ff14761bec04886ef07e20a2c357879709ae161c35d884b0dc200d4019859311a20a2434e82b312611e5e55d86e0831b1b8455d800d0016000c34d818d0bae1c1437080350066134c52187de831b0034001800b0dae1b8455d800d0006002c34d803703aa1e5c3ef84c309a6259c00e818d0e091e5e3cb86e08fbf11a4145800d0006002c35787af0dc200d401987d911a2161c144869d0d760acc58e435f888a0d7a3d7c00d0006002c36b800d0006002c3d786bf0f8b174c37447af8b820034001800b08821abc2e385d114b21c123cbc033006a290a3bec07700de01e44af47618e4e1d8c40f8af90f311d162078b708e4b013455646a98746100c1e1412585f2103c09244058bae233a1b0c4e711d904be3d78361104620543e2812f0f2e0a44220877d0d521c9420287450b0e1d84205896912de142c414476188821c0c53a8a9f1052134c4b78761106615cc17a46a988821034060885f151a0f0c1e48a750b9a1aa42b982f9153e259441884ed0a2214a23a2c6bb10961f14097879705220ad449887448efb17042e385d114b220a21b0c36107d20fec1f683f70e4a20743f9894710291c061d18ad686c31f142e9812f0f2e1ebc14882b5100a1f7c380874513f6191c325881510aa18f4443827304e2161c06381ad09860aac15681f70306046408e811f0cda2ddc415877d03fa260c35480170602030c335814310820d84481482b8ae2095424e83010d5119b612b88aa8a5708ec2f343b7873a102c5b042f1814e0f7a106c855108d046e08d82ac825f04bc40a41b9816e25c2097c1b90af604bc41184410bb2162446f88070b461444336890283731f141068815037202ec3618761074e0a7441585c7025e208c22083c30efa102c3f9896912221aec42589f90f5d08360dc872501b602dc151812f1046094c36182110aca20542068ad7041906e640a87c51056171c097882304a61c0c1db80ad0186030435487450e4a057c17882a1033e07045888725053a1fcc02d83fd0986248448880c70d7609fc42585f7056606e2178c7c5076e0304392829d0e8a030c354882b0b8e2ddc24282f10c96221c27c84050b0d13e626188c112d10ede12983b70e4a0a8c5bb826c876f1f14415812f10460a7442d881d07ea0edc35d884b05e21d121dbc7c50b8e04bc411858709861b0c5bb8969081628f2178c29d0b8e27443d7412f8f8a04bc2d2846900361c9414e8815076e02ec3a282f1103a1b7c3d742f191ea2cdc17843b7876e1f1409785a508d2006c392816d053a2054507876116ee1df44018745046e20a449a8513098629e44b443b78f8a04bc2d2846900361c9414e881505421d1436180c301761aa43d786df103a16044f2412f8f8a20ac09783b7102a094c151857b018209b4081821116ed0ede424882b0af61c940b6881510ce1df41db8829047e14aa1dbc82b10921c944338815054205b41fd829d0af6174c1298513109220ac38185a315da10cc22283b7120628bc27c844905661a22433c8150e8a05b41fd829d0af6094c381876110061df44148237126a130c4b48513031a0be429488ed166628e2097c7c510ce1d843a2816708d2175c414812f0e4a0fec40148678f8a20543a281670af6175c2c48829154e14ae36182a104a61c0c05680c116661c940e0829d07f6) (q (ReplayFast.packedGroup 6 0xa8c3ca8b03036e22dc31b88550c12191c03f882503e612b43f8486383560c04420814311d225f41e385190ade127a41dc25504ba1afc080c1010602168425f45f38182100c1d188fd15be255a0b1c58900ee13043d7882511c2058c20183a311ea23f456f416380361d7c14d816304a6097c58184ed107622320b1c0770182006c3af829b0aea237c13684ed054620ec581888c8033204c2c4801b04ae0e9c00c8077098215d200cc09d0f5a1d7c11b829b099a257c3ca8b03036e216445b815502c618cc31b863f0be6286400c886303f20aaa4afc57b0421255e2c485790d52230e39b88e88f5f16242eb87ae8b2b144c37045558546094c529422b88062db2017c0910b69006e0d3802f054e006c461826c803700bc15383850ef61eb43e185710ace15b42b9825304aa1e545ba8b030d7e013400d822b0ba201fc40986470c9625dc42a88870fe209cc26880c70b0e0fa44d1422b904a27cc115859503a607ac0f887590aaa2a0a017c02f0f861c8c409895712ce23a43ba87f10f1213444af4969938e24ea4b3c7c30e46204c0d3802f0286144417c88a70f1213144af4957834e1f0c01787230faa255c261895f8ef6286c3a149578e46204c04d87d50ba20a7446087f10ef6134411f89c7111d026e2b185690ade15c42418485115e23a445d83c705f2105a017c813104a00bc0d38b1b0a2613a430789430ade128447482f9082e22ea017c825005e15a458d402f805e0a843ca87ad0f862c0c13287430e46204c1d18825053a026c2e389d10c8e144c274860f0c7a224c25088e9055a18c44eb89648137204c04d882492ab100426f402f904a00bc4a1c485163500be4128813005e069c13685711635165625d86dd0b2a14cc169405991d201620c9c56303260a02499c75f099a249e17c86d89237162c03c84db0a010dfe25b81c90e0e0e9c1bf48fb8a2223fa472c95311c90e6620783988c43122447d41bd938a23bc0de80c90c4123ee25b82590ae922a64548037151d026e2a289f5104e144c274880711ee23a447d853111fe026a48ac5b70b6a1564595814f043e1c7416947af81221ebc38249138a22233a487c13b0b550f8e3478521098a0c1c53983e2920f020c040490581821aa2481c097010123d61d184bd0ae90496222843f1411000e001812481d7000c07548df80062dba46dc003170110a6001842890a3000c42848d9800629da1ccc00307310bd600182f4919b000c501465b8006196a421c003108519f6001867c9177000c565412d800604b2459c003157d1bc600186f088c3000c23048af80062cca455c0031579228e0018aa48bcb000c2f2475980061d623f2c00312850b9e00182e685db000c176435980060d621adc00306b50bae00182ea869f000c1a7475380061d4a38ec0030e391f6600188a28103000c04047a183860c4a35ac40107b91a2600186b511a215ec4f7420d8006079c35e85a500360d3c1ac835b11561b5a0f3c0ef053a128c0f388bb115d079e34d87a10fb2000c1ad86d711d205b42e981e70866162407784a305d60ba43f286ab0af227bc46882b5162a1a24323844904191f96001835b0dae23a42e981e701de128c45987e50af61aec35a88c790962c5245dc5c70d76000c425834f06b20d6c34e89d1132d22ce001829d0f421f9435886bb10aa212c58f88d113de162434d85c713a21a723f2c0030dae0a741ad88af0d361f6447485d30fc922be2e387e4915711a420688e915611f6600187a10b120bac1a7835906b61abc36b8aa50de20fa4056869d02be1f641308a028fcb13e42c347d9853a15ec2bc86b50d56184e58f80d10c250f8e56980c70b861f9435040e981d20f8a27cc00309860b9c1ac82ed093a126457384d30c69128e00182e705d60fa43ec8b790dad089e25184f88423128c108412f8946089a075c0eb025d229e493812e885310a4097489d931604ba272c4e5025d22265ae812e910b2dfc097486796fa04ba3dec7bd025d1f6e25187da90b7128c4e44847960e04ba2aec55d025d210e579812e905f241c09747ff8ffe04ba33ec67d025d20ae563812e90532904097482394ae04ba096c12d025d0936126812e8417082c09741a58946069240ec9ad025d0ec61d8812e902b28cc097480596a204ba3fdca99025d1fce59a812e8fcf273c09747df936e04ba3eec885025d1f1648a812e8f5f2cb4097436586ca04ba1f2c3e5025d1e5e45d812e8efb23640974707939a04ba382cb25025d1c0e4d8812e8dff282c097437f86fe04ba2d7c5af025d0c3e187812e8dcb1b9409745438946150a37dc989025d1bbe4df812e8dd3236c097433d867a04ba370c933025d1b76466812e8db32a1c0974595950a04ba2c9c957025d160e4ec812e8aff287c097457d945604ba2bbc7e7025d14fe459812e8a7b26d4097453b937a04ba29bc4a312d114ce29d812e8a5f2554097450b920a04ba276c913025d138e444812e82fb05f409744e1921e04ba26fc8c7025d07360e6812e838f071c09744b5896a04ba0e1c1c3025d072e0e5812e861b0c3409744dd8a6e04ba26dc52f025d1226244812e8393072409744b1896204ba260c577025d12f62be812e8977138c09744b989be04ba25bc57f025d121e26e812e8903138409741d1894607421dbc4a30a7d074e25181d286bf130409743138976) (ReplayFast.packedGroup 6 0x161c32284c30996120c47087e886ef0f640f4801d06920d1c1a1806b00d2019c1bb837307f61fe438d80c11152117448c86a90f1a059c21987a508e2193c58a43d983d20f641f483f707f61fa43fc89470e350f663ab87bb0536174c00e83d90b0e1ac4347881a87b3133400e41e983d21eec2e987fd07da19dc34283d593da059c39d41e98ffa0f540f487ba86f311043fc41e98ff200741bc8373088213540f4847b08ba05442d683d90ee6203446785030a262024262823f148a152a2d6c4410b5907a626a8441003a0fa4205840d0fd21c6c265829d03d216b62e385d1101a202428988ce89ab110400e85c113d2131426a83e9081a07a414e871a89ab11740f483f107ea1fa42af871a83d319dc0f4445d85360a4414e84d487ab0f5440687fd0f760f662e3801d06920d1c1a1806b00d2019c1bb83790ff224643d28441057616b4367886910961fa4205834d01821c6c14e89d087ab115c22e85d9003a1ff41bb837507aa1fa41ec86730d2519de1bb8375158919ce1f483f50ff21c6c220855f81820d321ecc01d09861334262875710122b9c3ac839d0abd0f5600e84cb07aa19dc304881a87ab00743fe83f106ee0d5200ec349068e0d0c035806900ce00743f483d9101a162426087f31012175c04885b507aa0fdc1f884590df10f5600e87e907b220343f988090dba0acc2eb8589098202442da86d30e360d24033806b00d20d0c1a389190f761dcc413845902ce174c4f686850d1a19cc42589fb16a60a443ab83d50f19209e1ec880d0fe61c1440447f38da61c6c00e87e90f4a1eec3b9823f06920d1c1a1806b00d2019c26885d113e21a9435686a70ce6212c44389510f1a094c15183d50eae0a6c4cd858705660fc449586f887ab0a8c129837706ea072441485cb018e1ff41f883d48da70d24033806b00d20d0c1a3801d0fd224643dd877302be0ff4369880909a224ea369c6d3103a1d5a369c01d0fd20ff4369834900ce01ac0348343068e24643dd815f1006165440446d3803a1fa40cc87bb0ee61b4c0d387568da70a741fe837506e6135c0238237134e0c8226ac78d0eae040c38d43d9803a1fa403b86d30b1a1fcc3ab83d909ae06ac0d18359075a095c2ba84b70f1a0a5441387ba87b31fcc3ab801d0fd2165440484d507b21eea3f9c01d0fd2069c40e88a71012140c1bb837906e6170c2688a368da701dc36987570972069c24e88a706de144432246d38f76007441d8093097a1fa426b83d910121b642ca802703460834369825707561fca1ecc5c707b120ee3dd801d0fd2171c41d880909a20f661ec823f0ee5209e2e384bd096e1ff43c683f112fe209a41dc0770a262c6c36c80350da620bc26d891b096e088c18946d392ca1fe200ec487003917be22c897a81d7030435485cd08ca110200ec7f90f7617bc00e80c1025900763dd85ef0e361b4c22080eb02c60072369c7bb07f620ec342867306920d1c1a1806b00d2019c1bb8375079e1be403b88c30eea238446d45ef86ee0dd41f4840f0802102c38d87fd0bde20ea267c3f30da500ce267803286a30d4456a405988160162075c4b901d51776205886a88d3110439f441388d2104a20cc46908311056234841482f711a40bd444788d2111a20bc469082d11e623485dc874311a41d0417988d205e2232c46908c9118e2348462803311e400c447d88fa006223dc47b003111de23b801888ff11fc00c417582ea00620b9c1730031115622a8018887b10f400c443b887600621ffc3ff0031101e20380188823104400c439f873e00621cec39d0031116e22d801888bb117400c445788ae006222cc4590031110e2218018881b103400c4441888200622edc5db003117662ec80188817102c00c437186e2298a474c4db1211238628888ec91b710fc32248c38a32160a322c01300220024322486b8ad6162c2c6805890cf12f418682d490c7180c18e46938d26206a41dc3fb02da174c4f648278b8e0afc435482587e20d5240dc37506f212a2409caa9102d1576163855c8f2f0b1c165439b87361e5a3ecc2f9081e1f623f8c4c10b711f5625e830d14d51f0e03b83608f7b094c150826c8f5f16442ba47ad89ce23023cac4890386219a3c4c51b06bd1dee275891c8ebf103c09647438af2164422f83a90b72181447c84308e4708740e746bf943a25922f9c48505d9178601a80770f790ece17c8a3d07660f1a235c0770ae9058e44480bb0259006600c87c2803724f442e858680331dec00d875f0536006441385c708d61c8c40987ad057627e4323864b0c7a224c44385a90a36058c474809b0fe21dd43ea8587111a24cc41241638576162c288848301d31784280409b89ae244200cc8130b12006c3af80190e46026c129857b01d213340b189690f121f543ba83a31185058e2bd82530b122094289880711d2236c3c7873681d3026c12980190e46204c2c4801b0ebe01dc3d788f5104a1f5426989688137026c00c87230f5a204c00d875f05361e5458185f302c61ebc41288e1111a0fa43c487d511120e8c07445f38982058e4e388588137006439187ad00361d7c4e3809b0af6130442c87948137006c40983a704ae1c8c2c4875f0aea1cdc03b809b11d213344038775104a1e244b440199026030443187ad00361d7c14d87430032058c2f9881b10761afc0d1848504da))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c2e3871f12221aec42589f90f510dae3df820b0fda132c289839b0b8e16940d384e90942183c24d85430ae20dac18189370e3e244435d884b0df10e6e145829b05220a743ad87910e3e069c2748555070a14a436b420b87362064289820a873716540d581a30dae095c03b84c1073614341d687ae86db01dc0d382a70ef613941c281c30dad082e2d282b900ee21c43df820b006a126c3748529034e236432d868d00461ea439f84470dbe0eb4408859910090ae603b80350a261ba445e836d0d19082e105871f05720cfc3ad42b9851601440e4879105221efa105c81d0eee1d6c14f851300461efc10582370572206432d86450e750e6e0488077006a0e6c374855706d622f215cc0910b2600d415c86e88e7703bc03a85d3140119de22186768e3710f422186f68dfb094c46a44b3843e086c37e84b28c331cfc30c87a88df31cfc4e887a88da7110c2d146b580ea0fb435a46bf823a047c1ec46b587de20421cdc09109020e6c48a85910b1e1bda1eec45907b91a4e2b8825704aa1dec36b468d80462842328c29b0b8e0aec3284687924203444084045896e0112028c077034e12e41798051121519fe03983a0852706dc149803310ea09c233bca2f0ded19ce2da84570ded14562bc84590b71143628685150ded0dce25b83728a3f0fd440844538f52091414d85c7057627e4323864d111a18f4449861f07e216a42d5851f026e0ab420f8b1308a6154433f850706f519ae3df80770cb6205c12286450536171c37a87d30cd61fb445e85030a221bdc20d82d90c8e19343d4863d1126187c2a88137162519ae03b871f102e091414d85c708220b64323864b10aa224c31388870b0e16a42d5851b08921ffc40883cd04e61e4425b82a30aaa15f418886d7035a27f41c24669887a110c19c465b8cb6008c2ed820a8cb700d41ce80230bb6211c32d46458986133426984d7102e1fb403b88710c8a0e7432dc0230bb62844474864f887a1bda322c4cd00ee135c3f684c30f7e0a6c2e387770f520aec4fc86471126083c2d486019022146c37d45f583460ba22f4c42b08c916b61d2843b1065166612984b70ae900be260802e868f1dac1a3875089ab0be447088410021016625e83a300b111c626288e28853210c214445d848a1744170445b804623dc220842f92262bf2216c30712910bde2f183768217146c0f7402382160bdc0d1802285ef06ac085404581b6290a011c04500461efa022c58b0b1a212419c834f0216066401185610ad2171c01f81d50536002c26687a90eee08dc4fc89b90c8e192c40b88550c4e21c411881e50fda1e4402382110e3d00fe0d3875a80170bdc2c5858d10920ce42c185c702160664011829b0e7e1bd43e987a90fda1ddc15d84d7046e27e4323864b0c7a189c0f28045007e002c472408b8016022a213c00b12e90f66005866a80db002c03641598016056209ac00b026900ae005802a82e3002c0b842b780160ada067c00b019d02c600580b087ab002c300434b80160d2a1bdc00b0cd10de600585e886ef002c2fa437580162642066c00b019907460c381d086e707243ee434989a21d521a1c23b06850bde011858d0b16146437b4231852a1b02085c0230ada15a41188519093e126c17b84c3069209b40858a4f054e1efc38f87770e7e205c5138a1a821715b41a4826d046215a428c849f06da165c24d84c305ee0dac42480230b1216342b5810b0b8e1efa085c28b06e60a8c08587a90eb61fb43bb87bf0e7e1e444fc82370c8e2954449847d089218c2085c28b02161ea43ad87ed0eee1efc39f879113f208dc15d864714aa196c0b9846708ed0dce1b9875a8693099c1a485690462146424f8025004621242c485610f521d6c3df8a4f114e205c40989b9053a0a4438f8791016e279417343738f7e1cfc38f87770b8e289c5064349846215a428c849f06da2124011836b05ee126c261833f0b2e1ea43f687bf0eee1cfc2e382bb046e27e452a86470c96224c44385ab0b0e11241f48476867f0a6c3df4231804616342c586f6804716342c5856912ca08c42c5858d12ca15ac011833f088a0f1c0d180bb069d0cfe2c5858d12ca008c424801100260cfa1a3c23b0c510d0e2e18628804716342c5856b0046002422283c6867f08343574339935200440098009041908c62cc849e83d3109c1bd4163885a10bc2ba413f8a4608c42a7412d834e0e12075c077034e12e424d409b853e026a035c3a3113a01dc35f4069890e102c0b182f909da04b419f8339034e06ac0608ad880cf121c03b88ec80b30c3435a401d88f6026423b400b86ee0de43fc87bb06ee07a40358459101a171c22a845b00ce27a44048069003a0e8c528845d01d60bbc38d800b0fd2132c09f400b80b21774005413f86ea0dcc48883fd10c501ae1bb806713d2202403481e9003a11ec23b8099073a00dc1ef813f0ff20e8c1e180c102ed01a61bb81e907fe1fe2033c01d06ee07a42a28067101a16242bc85d908b216e42da822d10b60de446740678f760d24033806b00d20d0c1a3801d06ee07a43fc83ff123211041d183c301821c6c0af877315c61e921bbc7bb0ba60f640f4801d06ee0a4414e878d0e3622a43fc437786ee11c435c85ed07a911c62388377003a07a42c384cb0ff21dd43f4447186ee00742198a230d0e1fe44438445087e) (q (ReplayFast.packedGroup 6 0xaa202ac28b0106205c3df85d1003a1ddc011873f0f52008438f8051854e0a8c3ad80e90f21008604188130f7e205c00e87a9137220642e884c50eee1cec50d815f07ea0b84408864d08b215e430f89bb0b69007604188170eee1cfc00e87ed09a2008438f83fd14361efa010c01d00aa024c02888190982020c40b801d0fda13440108023013e1ea43df88130ba21c6c46785030a321bdc22b85b50b72146c159854d0d5a212c4a882d90f220cfc411875a813f14442bb83e50efa063c16440558042101c04f82a300a9027e010840700a2206426084590046027c2da84dd0dee029628c86d280ab094c2aa85cb16da072c59d4051803a1fb401080510eb6020c40b84d10eee1bd43e984530f7d014604188170b8600743f684d100ee069c25c824d1216009436187910f7e204c14882bf05b21ea4323864b0aba221c2b384bd0b0e24dc3db401d8e7e01dc041848700aa00743ad836d0e3e014440c87bf10260a740af82e10c8e1ea444982bb0b52146c1b986fb0f222c04408405180aa00743ad81a7114e01dc243849d06de0db438f877b0d261cfc041853300a220441fa84c1034e229c03b88170eee008c28885750f7e1bdc0af83ad1276081c27c81c31305015604188170ba21efa00ec083102e134c3bb823b090e008400e85030b0615fc0cc8023067e168c3d4843d0dee1efc052881900aa0aec325866b111a189c1fa81df102206b4270401d8106205c26987770476008401188c3003a1aec35b884b0c3e153428d805510321304052867280ab0cfc3bb87a913f21efa00ec33f0106205c26981d50b0e007440c88c30106205c26987770476121c01080770f7e1ea415d866b13a60fd4300401d87d2230c01180210982015405286f7087a115c04f887d0b7200740a08176814b1444442857e813f008c21e845708f616e42da8173161501561f488c30046121c010807704a61664028881107ea1c7c15187df00aa0e7c0ba898d08fe10f41d74051861a287429f86f680430144041881700421d6c26987770476046c03b87bf0e7e0a6c39d8a4b14aa1c7c40887ed097a0c3424388c30dde1bdc4b5874280a30d4c1ae80230a22111c2d140218236020c40b8777004213443f68051034e1a4c136836d0e3e01dc3bd80230f7e1ea4062829d0fc2029404f86470b32137c42a8791163e2042028c083102e046c01084d10fda0db438f84b90b9e0a2c15087910f7e204c39f8b090c8e21543d482b5163e09c41398811035a031c0be4021902e1ddc01087ed06da1c7c028828b0f7e204c39d4051834e01dc3bd869306da12e424e88a7102e173c136805103e20cac1878313098213dc57b84e280a302b403a871f0392070c3c886d7052e029439f87d502c21a1a010c1a7114e140c03b84b9093a0c541c683f712160094361879100421c7c14b815d0f7d008603b84b9034e12740108025054e1c94028811715160874481411b8106205c2e7807707d2052c18281c7061a1fb420c84d1071a046c3ad81a709720a9c453849d1216140c1778725063a08bc33041c7812610541b6811b0eb5052e105875b029610541b684128297082c3ad81a7114e01dc25c849d06de208c04184bd061e07bc0e384f70dde1bdc01183a908be0f9c2dc814b05a5082e041811b8f7e205c269877704760fa42e7829b0662161a074c28d056a2dcc42b899a8107144c3df821f10321ddc04184c309d2139c3ad87ed073608dc40380e90e7e295422140e98eee1efc04184e90eb608dc1cd84e70fda130c08d821f103203a43c8857b0e7e295421e86f7090614c428088d7059216da041c11b0106204410f881901d21e442bd87bf04161ddc48a85310736201c39f824f0eb608dc2668a4b0e35093e10f8819100e046c07487910af6245429881a706d60dc438e84250ded046e10f85891031020e193821f1032020c22f850d0a5203a43c882530af60a3c57486f70046201c48a83710b6606ac13289810dad020e10580e90f220f2c10f88190af61efc37a85130046201c127839b08c216d42dc87a90ba61cfc041851b056627ec323864b0c7a1a3c443836b0eb6133448b811b01610dae1508852864f0c9c3bb87bf09d21d6c11b829b09ce1fb42e9891706631aec4258b090e7d0c9e10f8819049e201a147c56f07520eac28688df093503a610f881901d220442bc826f0f7e082c3bb85130046201c39f87a9049e059c42c875b034e13a4527828f09420dc448a856f088e14d4210842505a6052c1f083270831093e2bc843d08b219da074c26f0f7e087c40c820b0eee093c38f82910a26008c346873f0f520ad4147875b16e6216431981670c7e10f422186f7090614c4074428f8a26069c2748943054e0e1425087db0dad093e137828f0f7e082c3bb868d0e7e1ea40af8b1f10b221543ad8647034e13a430c860f06e2174c327421f8b4a1efc289839b06d6139c3d4868d0e7e087c3ad803f149e183c2508acf06e223ac33486f7064a0cc436f896b1021087e3df87a905760dac27385130736171c105877703aa19144fc86470c96215444988870d8216a42c387910a36155c2ac8b2b073a093c10f86b486d71efc289839b04161ddc3f6803706d61d6c27287a90996171c32889f90892191c3258855110e1b042c3879107d20fc44bd881089cb1ddc3df836b0eb6082c3f684cb0a26) (ReplayFast.packedGroup 6 0x15e15282030b02038445f81c500ae24b44a282ea80af071410182a5022a015c2c080e116da041445f898d05d107161528203022a02f45b64115843e080c07082a504f61cf42934057843e080c07082a5022a2a5c02b80530a4e172c0e281c90102053c01b897a82eb05d408a421f87de080a10ec0e1075602ac56181470856048a10ac0b91141080e36180c1102107fe20385ee83d302f4570401988ce00620d2c1a50e91076e210846283b306a437841d787fe0e8c2bc83dc836713ac1d941a983520c044e541af874e0baa030c4c300462b9c030849b09422b3c265857109062cf43fa41358b8e20b42e08849098204a458585b4825317042e388490fe220b2073c3a705f60baa06ac1ad0986146c25284bd03d1034e206847a816702cc38480d1052e0514358885511de1cc2059c0010e66171c14881450d621aec42a889310960afc07786d50e6227143188a29043204d204ac40d0882217a046c077097224343d083588117103c41940878b7a161a042c7c70bf21b82041c89b0e25018603b849a80bf12e43a8400180020b1c15f879c8003113c2e283cb00020a4414a8297005a01bc10788690ea21efc38987450f7100b60008291052a0a5c14587510e261efc03b84b900aa069c060890d01061aba000c44f07da171401686850d62161c10786cf0d9a18ec3328271079e00042538061028a05941c7847306160e4c329805e80c300b43588061010a10d40a240858b8a00b435883ed041e1b3c31d82710b0e113c3668665079e129c320868508da0c5c4cf82150556054a030c5c507da00b4358820f0d9e18ec13881ad0b0e130c22786cd0cca0f3c25383050626146c00083cb16b21b2c342806108da0c5c4cf830b042a1964329869709b215241c485ff06f501862e2802d0d620fb410786cf0c7609c42c3844f0d9a19941e784a704e603541e58b5900c218ec13b85c50c82054c04582ab0ed607f40fc83d480c310dc0a2405f8d2e1362016c5c514c900060d781b3036e06b401685c5052a025422783ed0796130c26984d703b2075c0ed820f0d9e1b3436588930c8218bc33285ed16b20f44069899f079e0c1418583130cb2146c32a860d00020184171808d00be10d405985f1010a021c239405f8cae18b433c805f06f5023644a808d08d9017e21c805f0bd604a4156820303fe039c2ff406187160d14030846d02ca0da405985ea84171c24081872a841323140a241fb8176030c1a741f586961a020f8c257145907b620188fc83d301dc18841d389d6230202dc4b703921c1c1b984b906fe1f1456083a704421d6437281ec809b0134394805b05421f2440c87810e921b0c06180bb03ce250c3f389e5105a160441084c507ea286a0e3c2b5129d05f613383c280b701343948aa30f92016c2e0879b0b3e16743d98749056a24c4323864b10aa221c3cd804d0e5224f4410805b0b8220640d388a70eea1fdc0bbc4cb122104b60d3860e80b71e6c02687c900b604b43d98729052e206415a88490b461d24133825d02fa05dc2e989fb0c8e192c42a8887163e161c34685190a2220844168999080213443fb4177909205dc15a82971262191c42a8b1f0a32144441083ff133105f61f483f507860e8c410412d8f921e6c0268729052e20643d982b5009a1ca434f84410e920fec2e989fb0c96221c2c381a70a22120c57a405b8f922064026872900b61ecc3a4815f02fa04b434f81a715ca1f920bec79b009a1ca414b8819074622cc41080ad07ea184a096c7c900b6212440c87490f661e6c02683c3015a09ac09681778ba22844416412d8e52057c15a82971262191c32588550c2a221c58f8271104206b409680f90b0e00e40a5c4c303e104b63ba87cc80b71ecc02687290f36206402d83ff104203441f48297056a2c7c31c88550c2e191c3a4815f12622c0407b85d1045e00e40fa882c80b70fa43cd804d0e520a5c40c85d30f660ad409686470c9621544438b1f04e2161c41081ad098610043fb81a709961c0c02d412d962a1d22041c25504d9013615381a700aa2064060826d04aa040434d4007834e0a9c003804d0e4a15540f8824b03a50156153812c80a311042d140218a421a3c56886a10fd612ba00ec0550eb61efc028871f053a008c04188170ba2204c00e84c50eee1bd43e987a913721cec40c873f0042286c14c85050a0e0fd4323864b102218f431385150bce0acc15582ad03f61afa02ac7bf00a21c7c14e80230106204c40b801d098a1ddc0d3873b0e7e008450d8503144e168c27582090e3501460288083102e1efc2e88813003a131439f87a900aa052c3c8829112a20ad44dc86470c96206442a888704e209cc2c381ad018e0fa417987ed006e0fc452a881108b20f7a0a5c1a7070a094c36185550dae07041798983013e046e1a983030285027e49c820703d601cc03d822501fa22b202ac7a90046020c40b87bf0ba200743bb875b067e03a43d587911032094c2bd895f0aaa1b5c24280550a22146437b81e90b7216d4167885a80ab008c129857b090a15d40d1895f0b4614a450a842300620ccc19488d3088e17bc1d740518106205c3df85d1003a1ddc3d480510516020c40987bf00aa140c40b8777004600743d489b910321cfc13285a3098a1c7c39d8a1b0e360fa451383f50906050c408849b0a2a1164275832904f2))) (q (ReplayFast.packedGroup 6 0xac1d1877907e20e941d3856f0ed6237c0a7872d093e126c3c783b90b461b0c00580310bae0772015c76b0eee01e43b8802b0f02171c09c84b7099601cc386829d03a2244209cc76b0eee04e4039870c82731ddc3b5807900561e0409c876b053a01e43b883fd0b8e132c0e885868273094c235402b84a615ec235802b0e1a03040ad402b8ee2132c015877907e2094c2bd85750e5a03bc14e815f01ce174c20b85870d7217b4242857b04a622bc45d85cd0866111423789a1089207ca073c2530af615d422085d900a21214457848f078d00ae2bd877101ce00dc547870d00560ffc1ee402b8e5a057c1fe829d099615ec12985d30b0e1aec2fb802b015a22bc1fc89210e96031c15088be80570a741fe84cb0ba6161c35d83cb0e5a00ac09c86c30e9504e60cc862b0bee1cb40af83fd053a15ec129804701ee078406381ad04ca0a12015c29d07fa174c2c386bb0bee212c0af826f0f7a1d2c494804710de24d416d80af01ee04e4119802a81cf094c2bd846a80f31dac3bb80730326099403c40cf8882102c45d80e7079101e63b5877700e606543a5870d053a1cb40af80cf02fa01e420584010ef21da436f88030f021dfc3a5807903b6201a0eec2030f01076e222843f0776050c4d0407982fa094c396815f053a076c45d84330882111421f85d31342162c03c84cd0b0e1aec35c884b0bda11bc22481f303ba1e020f9c58b04a615ec2ba84fb0b3e16d20edc56f0aca15ac1d382eb115e0bec52e83c882fb0fa41fd83f508821de41d188ba819f1dac3bb807303261c3406783e907f60fd42208779074605f2067c76b0eee01cc38682530e5a057c0ca874b019e0e8c2c088030efe07cc0ed8849119107ce0e584890902219a0edc5c7053a13340f940cf82fe1ddc3bc84ed0eee1cb43b58073032a1d2c386829d099a080c3c08589019e076c30b86b90b0e17042e985d1140e0142067c7770ed601cc0ca872d04061e043a584cd03261c342c4815f053a1db436d826710061da43bf85d70412174c49a85870466090c35d80cf109624844f580af05ed0826220840b00a222d44d542038e961334386876b053a171c0f9c5870d76212c0eec9d10ed1076e0af803a83a31aec42587690b8e0a744e8872c83271ddc0ca874b0e1a094c396815f03a2076c13680c303ce064c0af88030efe12140f9419387d20fec1fa84410bba1de41d185810aea064c5c288f908aa1b120edc777032a1c34396815f03a2074e0d18a3083a31d2c1d380bb05f221041e283c707d2111440189a10efe120c27388e0832b1b0c38680bb0186079c135818f890a074a039c10300171d2c14d825301820a8c115877904da1cb400587690f021b7c04a8072810310440404079831e111421f89a100f216620c7c6211175053e2888508801f168c007843d08862682007c5a10b160d7426083e509ba15dc2da814f05920654007852f031e1df41ed81db08820eba010c4c7060e008458641c5891613fc2ba417b87fe10a20b1c163086105d62ce85c102ea05ec3a5872d0efe059c401417b85222bbc0b784c302f6134c26284d100ee1d54476875a82f7130c3d8876301d2203c03b88ed102d05d62ce82910b82069c453817502f61d1c3d88b150c96205c44385870986132c53c826882f70a44262823f02dd05d6148872d0ed21dfc58a84c5111505be2c386bb1096254449a873082b716242bd8253054609b413781a70aaa068c344895f01b601dc14180ab0b3207c416483a7075a056c0b785770bb20044461841282df056c46788850022230c209844282b71464288801080df115c21e847c801715ec02782a304a60304136806f00e6257c1d3800b08d501ce2aa81a30d2101be12982a3018209b40d1823704a60a8c060826d03320a6c2bd80ef028201bc2e986d50e6208240a2816f02b61aec425862b13360adc15985fb05020a0c0d680db03be077434e84d7164d01be11b825305460304136829b0af616240a085d31612192c443891700de134c26687df00e608140ba840f0762201c3fa41758b12094c15180c104da15ec2e680ab15ce036c2bb88d9119a11141e4409981821d7c3f7406f8182094c151826d0282059c2e98589033208ac14d857b126a21341f483ed007217343f78117131a118c0bd88d901320f241a0833b0b3e01bc25885b4821b0a8c129876505362064060822b04da2084086813d0e921e0411b8a4b0283103404a844111b20f2209ec0c109ae13343af87f6821b0a8c12980c1034609b207fc29b0ba22232040c27d0452020451f817481bf2d240bd40ab8546094c5b5404f81be01ec1518253027a013c14181050ac612dc13680c10eb60a6c00e80ff0f51013e09e80ab01be0a8c02780bd018209ac36b801d0eb61ea43fd8485053603fe3d5881705361cfc3228777046e23c40f98a550fd9013e0a080ab01be0a8c129826d13c60434088804f081e03fa09ec2a30dfa037c03d82531032030413681050282278c5a68110820b09fc14181d1096d02ae15180df00e2094c00280b7020a0434088805d066a0cb419b840f022a0a0c1088147015615bc0f784990aa6007208ac00f00f6159454a80ab028e09fa082c071027a16fa02bc20301c2160402b8409020a00dc0e48a42820b080c10f810504b602dc10e4105840603842c0805708060a9445f81e90dad) (q (ReplayFast.packedGroup 6 0x1f044a583a30d521ee41e3871306020394082c25504ae1bc2072c297074602a42b18077162e132c48886b10c7a224c0c140a9852e2c6c47a87510d82217404d408784a61b0c054856f07460e9c46f83610f82024c33e826d0f72113c1f682270516021c1aa40a98d861d4412983c3078e0fa417782f906021ee426b80a90b3215d42c087c1082e0c1c22783eb054621a42d5851b04da0acc24a81a30de219d406d838304fe17f408240a984a6158c242807705da00dc108841701ca2b0c05488a0821717043da86e7001615140d481d509a627fc085878504a605241e183c707d20bbc17c83010f7205042b18485092201dc1768b1704da0274108841b05161c4c2c38347008e1ae4443819d0336198c27a89a507b105063dc854503aa052412985c10b3215d4018857b0a522b3c23c8199028218a4389414984a615bc2b283a3074e0e9446f849b093e259417c830106b6024c01881cb0292260a085c1a909a617041378295036615bc2b983a3074e0e9446f849f0f82259417c830106b61ee404983f10b0e1aec35c86b70cc6187c3cb87c9113e0e3408541b3852a09bc26985c107860fa42c386b10d721adc42a86630c3e06cc44f840d07fe0b1c38988790f8106ce1e382f90f720c0417783c307d215142e08479071a224418e851b060a08243e0830700ee13041af8191164506a62e087510d86069c0d487850366229c3dc803703e61f2444f82010786082420b82a700aa09b412a81d884130f1c2bc86a90cde2c5c4b2825504ae0d6a100c3f7098a1d441d188b30f820a2c041858701a22d120f9c4c50a8a17042d282c708f226cc36786c9110e076c1e18a5f11ce1f941d382eb05160b2a0edc3e9081a161c14b871283a7008c25b848700ee1bbc4ca8b3f08d507460d0818e8377160403c4193814e0f9a0c1c2c7055a275c3184175852e058437540ed874e0e8c076414f85f6030c1e2400b80161daa035c3a307fe0f0a024c40b0b5900ae34781ba801f012443f400b8ed205d4005876700560ad4148864710aa09cc063863d00d6002c3b3802b001e05d414882b50c8e215413980c70c7a0ab43bb811901d619b43a581d301fe13b40e8877080d7053c28882ad0eee0464336843f00d6074c2768770801f05d4005876700560ad4148864710aa09c40d688930c7a1dfc00781830bc21e020c1ca29042e0aac27981830401003e3bf85c10ba6171c4248781005e115c4d5800e82eb05d42e085d30ba2171c4248a0700a21dda0bac00b0ece0ad4148802b0c8e215445b874b04e6031c32588870c7a0ab43bb8119034e19b40ba84c50b0e0fa40e8877116420bd20bac77f140e064c4a183010d2100ae0058767052200ac051872c805700ac2208776805700ac3bf80d38bb61a32015c777005609143a585d100161d9c15a82910e5a24c438680c1081a297c418402b81a6171c3c0802b0eed034e00589510ecd00ae0058767056a0a4439680a312a20b5c22085d90ba205440af802b01a61c320a4c4fd06bd02a60a485e88147174c58a406b80161d9c0ba870d00d61da40ed8781058e028c3bc80730b8a002c3b3829701521aec425872d13a21daa0edc00b0ece1da40ba870d052e201c3bf876b0ba20ad405486bb109624c439641958bb223da035c965032a01ac3c081db0ed107861d28315001a1b8c1ff84550d8a0776053875283b705d438681db01521aec0ba870d00161d9c16380a30ef212f41d28297062a1904156811903c21b1435883d708aa1714428419580d61e041d282ef02ea1c340e880230ed206540edc5c10b861a343bf419580161d9c16380a30ef20a5c3b680a90d621ae442a863d1126198c13989c50b5216ac06380d50432112421883e702320c1415888f3063e060c01e80cc8153002c3b382971222026c26884cb0e9620743bf40a380161d9c14b893d10aa1ac40ed877f09a2170c488406b874a0c040ba870d03a2164403583bd015206542ba80a303b906561d28485117502a60058767098215e43bc80d1060e258c0f0406b860205d438688b500d602a426081e1032a1ac20f0c4cb00161d9c14b89110b821a343bf85d10ed502a6005876702ea1c3445a83ff0ef203442c883a508ae10c40e881f30d2202a43b48b2303c201dc101c42d0c7107ce2428255164507860058767163e1daa035c591074a0c040058175062a105c22f8579086219bc01b806b0152077612a869082170bbc18e83070efa14fc260810b0972088c2bb417582ea030442083c7029e15bc1d381d3093d05d60ee877f120a1de40e8800b0ece03040ba8781000210341e185730ed60afc07f88310e9505d606081e103ba07440058767074a053c46781750bb1078617781dd0efe134418a890501261de40e8800b0ece0f0c206838d0b9e078435c86b70cc6187c18e83070982042c467817582ea1daa085c5030926123c085854a83c3002c3b3858705221daa0eec9050ef2076e00587670d1a201c2ed80010f0107461fb844107e21de41fe89050e190656005876707fe10343bc84cf0e19064e0d3897282fb008c235407984b22322015c58900560142039c3ff14a100ae22b89aa8017008c03c87710eee1dac01583a30ef20fc409c874b00161c3403983a711be1cb42ca815f10061dfa09cc3a3074e159412982a1115609b4060886d115d01ce03c87710eee) (ReplayFast.packedGroup 6 0x140c288851900160ce411f841b074a012438c84d1023e01dc2cc870f05220afc2c3815d13a61ac41c3839110aa224c292890f04e5047e2e3815713a903ae38f8441025e1c9c03e85c70da21c54388800b0e120aec11f80ff01d61c2c36786cb034e212c320861f114e0b7411e82ad055614842628155023e07f40fc854f13a60d9c1ea412f8bb6284203ec07d0e4e1c7c09780d307d220e41fb8a5105f21c62097c3e908822cc441c83f707461c64097814194e22b5a097c50f09160d8203ec07d0a8a171c38f8711057626cc367884b01b2008c22081410f561c2c097870f00fe002a097c25307d21b0c17a8139025e29c206cc18302de146c393871f0046036403b84b90016243411f818d03221c3c38384b70392208c0c9c3a3074e06bc04986e5031d06462e382bf10c9063638f828b0522016c38740d98322008c0c1816f0e3e169423c87270b8e063428885a311fe10cc38c8709071a059c23a86eb0d0a224c4ee80d88323060c0b7871f0b4a01f41fb818d11f61c620c1c5a50e4e1c2c5ab811300fa1eac388416f8e3e05bc1f4883907ee0e8c38c88331662168447f416f8e121c9c0b385c70e3e069c0058711047e20dc1b984ed0e1e1c6414884d102dd05d6219859f06ad059628985c70e3e069c58d894300161c442b88a7105761ef413680eb0e1e0a2c46386ce82271c2c0b285130016044c38441658e521c9c07f815785761c420a0cb5b07d21c7c148870f027220cc45d812f83761eda075c5c70b52008c38f812f00a2176c393852101fe03ac385412f8b8e16ac224871f041e1c841d18113034e229c4d98727163613a44a1856309061284538896505f21ef436280370325044e38f870b16ae08dc49a84cd09ae019c38c4111927a0344101410f888a1012058c5210b921a3c44985a7099214841c68393089e1144058410b80ee12f416a80230b2a1b6401381f10be9041634686d912c20ae207ac33d09b612f4049831281cb004c004801105d1037624482ec81531104528857908b21764430832508ed022e347883e810f08d4015864680430e8c010408387fe218203dc44d0b4d017e2608091122900861ff8850801b003402f807b0b3e008203dc00d0046009202fc00d05f2017c2b783a711be127a02fc2f9001a017c3e384e7120212843d38b7b078d017e006806705f2008c262802508821e9c2e788ff02861d440cc8b7b036e0f141f4840f13fe2d6c46540258032168a006c5a10a2214642fc89a90e660e9403d800d05f21dd42768049011621043e08839098a173c38980ad01a20a5c452400d8b42144428c89a9074a00941e0807b010602b43dc85f90a26167428180230f3a030405d80c304c21c4c3578297090a12742ba800d097a2874054400d8e260a5c3dc826f0f82105c06880870f9200342e180f500bd021e260845714fe2d2c0d688f9130604bc2dd40258b42144428c89a9074a01ec04185f90f72140c01183bd004a124c24780870f3a228c13380c104c21c4c2ba8297015215e43e08a9114fe1d440d68800815309bc3e481e10f2e1ab2043c3a50f7213443ce88a308520304130852f0e261edc3e482970b861e5c59740838a2214644d483a50bf2008c1e388b50602124c24780830152021c25e88f503e2166a043c7c10126000404384c10f9102a63dc84d107fe024c2068713052e0ffc3e080d10f3a021c26087c90b8623bc42e81da810f15d40c882d4810722d41f483a5078e0bbc3dc84d101060ffc20687c10e26034418384cf0cbe1ac418e81db0a8e2ad4254408389a2173c1c688b507d20e941e382ef0f3a041413685750516161c35886b90c7a224c3318183063a1f24183808280f72dec24b83c6804309bc3dc80230e6601442d183f7087e1e9c2418021093e12645bd879d034e068c12f81ab0ea20d6c5a383a7078a15d40438031036e01ec3e0857908061f2438985c5015101ee13783cb131e0034063853111421404091807b0409021e44288f50f9200043e040218046168c3d38483087e1ee402883f707760ed41df8021010e22143e480010f82097c47a408783320c0413780230f3a069c0d1826504be1d441ad8b17168e021a04bcb290741021e3a887b9010e1c4c54882930f820b1c2bc87c8810f1d440db87b9010a031c06e898f0f8102160888adb0225008601185a3077e0ed41dd82ef0f4e120c277843f08661ee402883f704de126c261879d0fca0a2c12e8b170042173c2e287c7010a1f2427485790ea20aa43e081b7060e263c06380870cbe1a3c25640878a620c7c18e80390706043c51084b31171008614584c30f720fdc2c386b110aa1a3c01087c7010a13a43a8823113261f24041c5790f81008614587b907ee130c2c386b70c3e1ae433186b110aa1b9c2a2838d02ea1bac1918713010605440ab816500720a9c4ff82c5021e0de4018854f018e1a8c477852c80331ccc2ce85970b3e17043ce8087015a099c06080bb01862dec13087130d5e14a42428a1509860bbc1de82f907721ee424683fd01ca1e142cc857b0b021f243e083070216176c3e3803107c600840e0865f0072260c0f5831d0436094404b8939070601c41ae801882170c1c3e483fd0b8211e422789430ea20f3c2de809a81cb170414b89110d7617dc3cb87c9113e15e453340878b82042c3e3816b0bb6175c04387850002)))) (q (q (ReplayFast.packedGroup 6 0x212c35888550e7e1cc415a8b1f0e8205a42e98a1282b3016c39987470e5a1cc414581450d76212c03f81590e5e0a84395416988d201aa0acc24509a6174414581450d7618ac425873f0daa11744a889e70e5e0a8c38487cf02b2188c0c0804700d21ce202dc72d00b61cac399873103361d1c01782b305760ad43a4872f0982094c0d48280805f08dc14d81450d76212c39f82d90b82174c2e3884900a21d2428b850f02d200ba0d4c2530e66016c395819b0e8e08dc14d81450d7618ac39f81ad03960674136819903be135c50287c30e71067606080bb0186079c538419b8e6208dc14d81450d7618ac425873f0ba2134c03f89f913361cbc3a482b3096e094c2c48281035a072c0ef88af156d016e02d881d0e8d05de1d1895480b71ccc2e8873f0e5a008c11f873100b61cbc1488951109e0512059c4c1097a1d24059874082e30eac23541318ba20a440a286bb10961ac442a86d5056a25441398683049204c40b84081854606e202bc2530546015c02783ef0102172a0b4c457050d053e33f855a8197002c0b483fb009a1d9414f87c90a261d2440c8237126a133426b80670fed02be06580af01e5004e2d28aed021e0022008c0610ec5002600980110012052e0f386bc826b0a743c581c70fdd04a622189de8083010411c4109834e1f92053c22d076d018640b87c7034e029c2e987b10e8e04a40bb879905220ad458a86470c962154443827304e2031c0d680610e4e0a9c02a82f301821fd413687e507ee04d4084814b0b0d01863a381770f32174c1488b150c96221c323863d056a069c0b383fb038e161c40f8061055a117c0a3c1190d8904a63e381a7014e1ec43a3882d02521e6415087bd155e03040e084850c3a1c9c2c0829d0dbe207a094c2bb0ba61d1c1488001162a207c323864b10aa224c44382710b5616a422480d50b0e0fa41fd86c710621c9a053c7c70e8e1ec409482a705421c9c3cc815f102e110405341298252205a09ac25504c225e400a4129826a04a43934135881a03044598441078504a63e3874702be1ec4220814f0f32029e0cd882d13ea110446787b10f320ad414e80ef15ce115c02486c5074a1fd405383fd033a207c0e381110252051c09a419d87fe22c20cdc2b50e8e057c14e85c71262071c323881f0eea00820a7c14f105a05de2c4857b02721b0c03c8aae829f1f1c3a3829d0f6216942e382bb1262192c44386c3155e09ac3f3818f02ee1fd2045c2e70789003e290800e8113022c04487be8227176447885211031022e006808981d2002a019c2b509e1003e007814f0ba20672007c14f036e133414a808b001e27fc0f1400f8116053c089803301de06dc26682950352066c35886b70d1e187c25780890a9e0c6400782df10f5066e0458113006603bc0db84cd052a161c41f868f0d4a02242a6854f06ce0c6c0cd41a9829e09140cec00d0f7d066e1ca82df001d02261238088830715bc4bb87d8829f044c01981830f8e205c2068441018222642e6819b13ea0afc0a7419b95ce168a0c1c11302eb176c00e84410d1905a62ed8849003a144c028411382d2044c1f683f707d200cc3e087bf0746030456b87b8829f053c14a88b682d30a540a788b7056a054a0a7c4cd0c6e182441f411f8a0627fc2a6411382ea133414a814e8067133414a8113023e00cc1fd8175029f06342c385d30019047e0db84cd052a053c25540338226060c1fe8033023e064440c81690f7d06462ec801c823f008c1f4844103361edc0c882f90092047c410894d0ae617640ca842e833711043ba803703ae1f340b487b8830700cc14a84cd0226022c0c18175031b161c2e0801c830711040c1818d05f2012420588330eea25342b981911042176422d419182d21f020c6c4cd052a00dc3f781d70fee170c4414183836e0a544ff880a8067044c14a81d504de022c0c68183062a00cc01b81990882008c097881f00620e8c1ff806b14d62b3c573845505e21b120c6c8170bb60072045c4cd011618920c1c441004604bc40f87750fe905d60db84cd1101053e34a863b04e9044e26682950e2601f439480eb02ea16242e9872702261c640c18587107e1c7c1f488390d2a15e41d187750c76053c5988b7314fa1cda0c1c6b110aa2dcc388416f90aa224c4e285a9035a1e220aec07d0e250506389816f00fa1ca42c480eb02ba1c2c0ba8727112e09143848a55126a1c6438f83e910720e8c03c814082eb1c2400580eb00fa1ca42eb85d3046e2c243258887122e1c6438f85130d1a2cc4241836082df2d6c0aec07d0e5216240c140eb82ca05bc387825301d62124394815d0e4e002c3898711031a05d42dc845708b61c7a0b7c7130e220a4415a816e831b08fc2e885670af213042bd84c50e1e0a444a880e90c961c7c38588870b0e0fa417a87b682eb0acc0b78b5b0e260a44387871f01d621240ba41838e3e05d609c86c300f229c20b7c15d0e4e002c0b28713047e174438880eb10921ca416c86470c7a1c7c2208051055a046428c8511057a115c1d28b4a82cb17640b2415d82ba059639480eb81d61c4a0aec5db0b122844220871e82af1aec35c884b0bda0b84117817482ab120437d4113922e1acc2ea40d98356121c48e407d80fa03ac2d2870901b20594089411f881620ca075c0230e3e1104097872700fa171c368871501d6) (q (ReplayFast.packedGroup 6 0x1154050403987f6289c07787b7052e00ac011844102ea1fd40bd80390066170c3dc815f057e21da02fc0bb01861aaa02bc81101a21e42025c2c710f100f6220840d1561007e11b89ff0f8d004e3a880130e9d000e0608ad7007a000a009c75b00261104069801f0e9a002c009804b00561d6c008805f0eaa015c262806880af1d6c015804b0026002c00f874d00ae017c3aa80110ba22bbc22080051436161c38586bb01820a8c42583c31632033c16c85650566062a02fc01104a6134450d870b0182025415180a880af002c009804b00561d6c206840b0e161d5402b801109a2286a022c0450eb5007e009875b0882002c015801f07fe10343ae870b1602034c577401f80261d6c220800b009600ac00f80c10e16057c02b801115de286c4a084d10eba1dd43aa40578eb6004c022c44101a5007e2208a5f11320f2400f85db00a2234c037401f800a004403f864b110e0d343aa84d1125d004e00580570066012c015875b00260f2c02284c3003e0be402f8011098a13b4461807704d6135431a405f900e144c0878901168501160b385d3000a24d42c38aef100e144c087843f02ae14c44ef401380ae00cc2c4875b0eba0e8c2bc8043033a01743aa801309a2130c29b80110bae144c02f40138016015c019802b02ce174c02580050eb624d42c38aef008a175c403851302ae14c4009405d8746293202bc5d300960014015875b0dbe0aec3ae89fb0746191c32588550c7a224c44389e10b52161c22482ad0232008c06a86c5138a1d3412985810e6e010c2358339033a14dc222894a80971d6c1f4804b07f60fdc1f6870b0eaa251c3ae404b87d21d6c220804b0eba0fc41fa87550abe1c2a025c75b07d211041d189050e160ff44198754808b1d742bc80050d621aec42a884b008a1d3415a80a300fe09cc16d840708b2176400880c702a228bc23d83e1025101163ae800504a60a8c02283ef01c22db415980bd016e27ec34c81ff00ae00dc3fd401f8126007a022c75b04a60fa400280c1081e103420180930ba61d7402280330af6007c015858702ce1aec42582db05660a0c06d809c808b00ac36f874e800b00143c1825316b60a2c2c2875b01821034201874f0152056c3ae80db042a00cc08c844f13c20aec040401f8eaa14dc2688593002100165ad8b4116b61e0c00f800504a60a2c05440058516001410880b701b615940428ad70eb5007e3c18b5b009e094c14584b7003e012c02e8a3f039a011414080dd0d3208b42be832f06bd01765ad8b410f062d6c145898d0139012e145878304a600140568b5a803f1e0c5ad82530516007c025898d00ba02b605e80a8813b094c054405d84a61a643fd80fb0151012e1458b41022d007e3c1825316b60a2c025805d003e084a025c783096e2d6c129828b0096027405580db015318d4136409d816e03f43fd8698810f00043ae4081930a1b3a038c2f9073202e41d38a48809b208c25c81c900ee12dc383890d032500ce026876500e21f2414d8819027a002c0608237005600cc49a8a5507d20fb43fb8701104100ce3e4881900e20304026810d0f361d9414d8023081a11040978905069a20b441087f70ba20fc43d98033111901c6038804d0eca1ca4065882d09a61f2423c881900161104015815f12761f341fa8775104101c602687650e52032c41684d30046002c3e488190056238c0af80511276146428887cd00920022037c50f1331016e02e807101d9010e12a88c8807b0e9c46f403983ae0ffc0548036805f0e341fb832280571cb43998087028a1aec42580390e5e00ac01e8709005e1cac0d382a704da1cc42b8807f16361d1a017c0390e5e1ccc04381450d6221540178b730e6100f601580390e5e1ccc0438168805700e43978733010e051435d85f70d6201bc017873f0e6a02b4060819d00b61c240bf81a30e5605b41fd818f01f203cc39c8943099600f402187470056033201cc733010e051435d85f700de00bc39f8081015a03040ce8709034605b41fd80f901e600e4063805b0e560a840c788dd117e13a42bd85810349016e037873f01821c241fd8733033a068c2428179015a021c0a286b70c3e1aec2fb884b016600bc11b879f153a2bec39c82f90f5a127c02d874681031ccc04381450d76212c03780b30d861cac0408b1916c61c22040c7330e5608dc01784cd010e051435d862b0bee212c03780b30e6a1b540cc81a30356077c0f2869d036a06c401c809d01021c241fd80410f3e179c2f185df06ee182c05a8afa8103257c040804f01bd021e39f829d05360a44384872b02061cba037c733016600bc0118469025e1d1c0378749010e1cbc07381450d62224c4ee873081cf1cfc14e829b0415021e017873305220afc0a286a10d6101be017802308d204bc3a384c50e6602cc39f806f032a144414383a500921cc439c803703ae1d041f880e70e5e0a4415a8087022204c2073c02301cd02ce2e085d30ba2171c3a3846914b101be2ec805080b7131439a86d50a06144428c854d0aa20a1c29085230a3a0e0c20d874912b61764037402f8e66016c14581450d62224c0ac8181005e1cac15084bb0f2a1cbc3a480b3057e171c4b6882a805f00bc396418180161ccc02d81810e5600be0ac8733005e0acc36e873105761d220c0c73f033a0a2c15382a10e121cbc0b4c1450d76) (ReplayFast.packedGroup 6 0x184402182e6823b0844357411b82ea1fd208cc785004300843ce404b833a1aba010c855009600843e040f1818e03c449f406380c604aa08bc25505cd045614e81110219044e42084bf12460f1a088c0d30281028606c843b074a029c0508121086103b602383f3108a202a05ac0ed0169040e2c68aea816302c42a740f3876a0c042f28b1681df17141f6829f02c2040c2c3403b8076247c2c340d78016035c077825504ae052c03f8571060206ac24f849d0986110421f802b11c62b9a06bc0ef04aa095c0a5807f033a2bc2017c0470b9e00bc301809a8147037407980d701460d7a07cc9fb05b205d411f8010816b034c07380f8810702d406a8082821f094c4ac410d80ea1c4c148870e801300244d4410b80ee1662082c295052e1c2a072c0dd0ad2036406b80e503dd0166200805882072d941c0409782ea008c0828513006a211c04b40ff82ea1f1a07dc30707e60c7a053c43b116900ce01f803280b30e8c0bb80590faa05342e680fe806700cc05380fa81ff169423240fd8b4a1502019c5b5006503ee2dc803281f316dc01940f389ba00ca076c5390065039e167803281c70b4401940e18a6200ca048c0910065037e2eb803281bb130401940d98b2200ca06bc58f006503562bc803281a715ec01940d187e20f8a067c0e3022903362e38864807b008c01e402f89a200ba003c4e9000d032e0308760818b017437f4003881e000a05ec07701b102e6274812c80af162c02b40b781862b8204fc56b02710206287891a80eb0a7403a403987fa00e2002c29b000901fe00e87be80fb0a2c2b685610ad615a45bd80c10176030c38986af00ea070449281c5032e2a4c1034075852e1e12038c1fb0e2d015e2888b4e80a71594534404f830601c201fc457006500b62ec8032804f0d4c1a8401d807e1e4402b85d3005a1ea4044875b056a007414880270066175c0058817005608fc03f84c511c62954323871f0fda215432182f2807f002c016803f0eb6133414d8057004e00cc11b873b0e3e0074151855512be1b5c0d1802b126a292c52a859d07d220443f68529142a0ca42d8403f80ae00b40138033003a00fc38f807502da002c2eb8817098a24ea01fc253004e00cc0f4803f00aa1b5a01fc9c100a60a9455c81c1034223744c184eb0236081a016c01d0b8200b40278023004e00cc03e881711861764409808110220fb401f864b110e161c269875b034e1674453403f804e00cc00e85d90b8200fa040c07701b2121c260830d03e214fc36b86f70752010a03ec02d00ee009c019809102aa1c12016c04f005a015e01381910065013e03b828b05360a443ad801d0f2212e412985ae805b1fb41fb85d3004e00cc260802d0eb612e40278817071a13442c386b7017a14f2027c02d103a1d6a016c02d0fd900fe584802a805b135c1fb802d046e002a016c9350055009e3d4801d0576171c2d2805708f2009c077829d016e25741fd875b0c8e192c42a8893110e27842d4820f0b0e112440884c301aa008c289803f103a04b413884cb0f2209a436182fd072e031419c859f0141009e00e85a500ae11e403e80270eb600fc58d8055054e250c2b882130dad009e03e801d0b4a015c23c82bb0b8e075414d8081004e1e44151804f04a6002c0158237149624d440886b514de172a013c023011200b436c859500ee204401381a3097a07c436b4057803a0aec2e388f100ae027c14d80ff048a1eac16c864710aa18f444989e10b52146c09b82ab055a07dc20f844900ee008c00e81650b3a00ac280811d01721e4447783cd01ad02e603b83e900460a8c2aa84b70b3202e440883f104d2160c2bf83390c22237a05cc4b701c218143fd820c813f00740b2875b01720a2c148803f0f2201542aa82530d8608342ce8485142a14a40e0819709d6027c1a983028173007447882bb0b8e02e4367884b05b202f611f800a81731d6c00e816511e20aec2e385a913ba146c00584b900ee0dcc11f879105b2191c42a855d138a12f40d6831305e6024a02bc0b70eb60a742e380570d9e212c4e8802a80af0a7400e88f10576171c2d489dd0a36002c25c807706e608fc3c882d90c8e21542ae88ef097a015a05bc29d0f520aec2d2801d0b82020405b86470c96224c44389e10b5224440c684490a3609a41f483fb0a3e044c24387fe816f0a742e08b0512ba091447840b588b200ca059c3a5081a10ec1e140ad92be00ca051c2230a01025e26d809711d102761d2858d0b310206051803309a6133426b84c300ee191404087f501b2230c47081d2810300cc04e80a30c8a133425b83cb124e133426b84c3012620bc36c80810209028e01980a309a61e6426b878b099a1b6417c8644814702740198001014613340348644814705d4407409d8066028c04e84d3099a135c0ea80ad0a761fd2056c033099a01dc051809d097a130c0ea8645015a0c3440a84ec815b01dc25e81d502ea042c36c85130b2a0bfc40a8723039e12d40a7409d89a6133404e40a38066133405184d3013b135c04e87ee814700cc26684b70986008c051880f02161b642ca8187004e23642f2817081471334269809d86ca1912040c2f904d100f602885190a2200f2037c5650ade05ba035c45503ba10c201cc0ef0f6e289c1d183fb07d21104035837d0782008c01c878b0b0217940dd8b170946))) (q (q (ReplayFast.packedGroup 6 0xc241b385050cba07d41bc841d083e018a00ec001053a0074008801f099a223c1fd803907ea11043ba803e8037002c015804502ba1f1c00d8b5b0ea2007c012807f000213142e185210032047c01a86a70092221c04d87b88033008c00c8050803701fc000815d008a069c3e384c50a42013414580750036094c361809f00721ee4025807d090a07040dd81970f8207dc5648307004e12a4224869500321e743208051055e051c01a404d800201143e384c50b86057402680390b0e000402287c7009a1ee401186b102620a84361809f01a2012c0dd87c0809b006c1508130808b01fc0ba800102ba0fec022829d009a002c0158b5f00250136000829d07f617142a281a7025a02e4289802b1286128402582f912ca1b0c08186f313f609a432584cb10e501160ae80430ea200ac09880410002133401184330f4e03bc24187c10746043a021c0b90f4e010600c868c806700041ae8032804f00041838027095100fe0ba881e807b0114008402f92ca1282014c0010a4201ec1c686e30052153c09f85070a0a090456683d5135e04cc536402794c20d52012c001098a14842e2816107f6161c35886bb0d6e17dc30f89f7016100861d1877500ba035420086068037069c0e88aab0ac615a42b888af04d9005658c80ab01b6237a001c0230149000603f8003000212dc1298015002f008c00b4001896e008c00083a5087e18840be825b004e0d62001c0010042000c206802d007a006c01f81730141000e01080dd0016000401280910252000c04980c3005e0104021844500561e9c0df878315de2952021c001025200bc06e804112ca030401183c702260e9c46f851901c9010600080c1004601dc1d2843f0c2205f40218af106b100be03b85110145009e05f8af0804b008406e8023000201dc20183a311fa03040f8804301150086005800100421104206809502ea01a40138093004a030c06080b3078600bc01e828b0032004c2e086f31336191c32588870b0e09a40a983f100de1e4a017ca8d07862b7402d8084804b0004220840d151a05d404a80770972009401a88a70a16236424c402589720004206835d014e0d6404681c3033e0092013c00108822412010c00b000200bc048812900422d1c01380c3003e00ac098893514aa0fb404c40358a32144419c4027805e00040948021168e024400580770db2144c01a8097004e0c0429481af009a10fc0208338809b20d400c802b14b6135c13440418102088c07a402f8046000403b8403097a0e8c47a88fd018207c412a808a804b03f411081068043021c3a6401b807e10ec23d40178a32144457e4001800212dc0118077002e14642888253013a2bf200bc001002b008c026810b074e052446f85948003005438a8001002e0082000c0150e2a1e1c14b8023000211040ba806902f61f8c3e580390fae1ed42e184d1057e006a000c0150e2a1e1c011807700021f5c47a80d70f69005600a801701d600860058069007205d401080c3004a00ac50d8130804b008c016805101ba01dc57380ff01ae0362010c0dd00bd005e00b812b01ba0164005805f0042030c389810d004a1c2a00bc0170b9e1514005812b01ba01dc02c805f018601d42c3802f0332068c0d58013035e08ec0be862901ae1ee2017c545018601042e786b70c3e1d4401787b880bf008c03b84b9121a069c453824d0a2204844b2405980ee121c27680bd059a069c0d7881502fa095c444401781ba005c010806101860044005812b021a1f1c012ca5b0055008606f8096802f0be403384ed15ce0e94420826302f9005600a80eb00d200e40ba800b002e1e2c3cc878509a2010200bc015021a002c034801701d600e40ba8021018600942e180410b0e046435840258022207c3e387b1003e2c040154021852e01a401c817503aa01842e1802509a2244435880210083286c01540258fde1ee415f8a170c8e03e4015401781d61104011807711ea01cc00b80d712ca14440124017874a0ffc0354015825e00540ae80170256002c020874d0f160a7c26b872f14b61e12020c1ab0346008c0828001008201643ae84d70056296c3e040598356068c0cc802300ee12f447a81f104c618d446c835b0de20d0c36c8124808301dc34587ef04ae23d200bc077090e230c02c81a3002e00043e880bb09a9005e02f80c4802b057409784ed0b2a030c09585c5001601dc00a874d0f161e6404d86b3005d005627685950186171403b81050002161c35886bb0d721adc42a863d112618ac331861f002a01041c68029002e00be1c6802f04760bbc09a4017804601dc3ae84bd074607c4021874f0d320b1c10b8953002e06f2020c6ed0eaa14ac3d182c711de0dd40938a25019201040478065084d00562ca802300ee207c25e83a311ea07c40218015155e0c045788143024904d64ce849e825f069c0ae859500c213b409585c50016008c0158161025e04c60068784825f01dc50d80d709a223d409a8152825b13a4030412b87d220e43b783a30faa0172061c80f0022203c1a4404b818602ec02540e580ee127c0518964812303043af400381ba01dc01a809101ca000c0f7857304ae095404981ed05d104a606080770972243415381a700aa127408b826c81cb037403b80350122009c07281ef11ea15d404983a71111036606c803f08760e940b14121874a) (ReplayFast.packedGroup 5 0xe8c547878b001e06dc06a8a80801b000c060801115ae16841d388df0f1d0016001800901820034145800505220154054810111a100360008003001a00640058009047e00ac26280c114aa24d43aa83e900270a9c084400d8006013c00940098002000c00c80c10036005401b87b900122bfc2aa8b19151e068c3e086af159202b2004c0010006006400a87b9071a151400d80310012002c3a8823b0f6a173c26285870d621ae435b88930cc617b430f80290aa2140c294800d0f0a1554069811c802b000c06082f9081e2b5c53d80150261006e00180c10d8604c200cc0030002002c01580c10032174c00384cd053608dc52d8a5507d20fb42e68ae7003600dc3f78a8f0f4602243c5401b80062da402e881e800f000c060800700250066000800301821f1c0218041087e00343c282a304a6155458c81a30d5e084406d8215019e048a008c003081e0d32003c0010006004402a8007034e04b415385f30152045c24e400987ee1ee2001c0030032006c08a400380fe0074075801d0036007c01c8049004600b400180510a22002200fc001003200ac005815f01ae007400d8021004a00f42668237111e009c01b811b0106011c01f8307005e034c00f86670cf61a5407d8321104a0f4c52384ad06c604ec06381ad036a0a2403680e701c6241a017c00102ea032a013c5c100922b9c0118050804b0064015800b004200740ea81750021008600084c51435007e00080d7109617dc31582d7056603b200ec0010032006c2e9802100160444387801d0e1603a40a9401d8002008400c802b0016006c00e87190996295411f872701722cc400f401d834e008c00c82f91556074400e88fb0ade06740388b3102250086015801900360fec0058021004a004400981a7025a02e406f851315da00ba012c471000100865af8000803f037c346401d85f213ac250401980361c4c00c8b5b003e01d200cc07f0042006c44f8003004600742a280190262144406980330011008603f80010e260fec00e84c50b9e161c35c85ed0d7617dc00d873302c200943a8800b0262034c01383a3004200dc3dc8929008e03c407b402780020fec26285cf0b0e058401d86b90bda20f435d85f70dce1ed43e0844b015e1e7400088870d6213d40c283d8804b008c09880d30d86094c05b809f017617cc2ba401f81a601fc361809f009601f403c401d80fe006c3e3802302d6144c346810302621e9c06980f301c202d40a180570312081200dc00102ba0114015800b00360a742e3815f003a1484262823f1276238c17083fd07ea033432386490c9a0b04161868f1126186c30f82e5148e12a44ed854f0a9a)) (q (ReplayFast.packedGroup 2 0x1420680c10166001c2a28009012a110400880530786297c473803111be005c24d400980060304002840d0025001e0018001000a0304059840d000e07540ba809508822b9c338801111ce00c424d400580060004005802b003213142e7800902ce08fc002829b16a6296c52a864707d20fb400680370fde) (ReplayFast.packedGroup 0 0x3f80030002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h90 h94 h114 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1046 u5 5),Z2251,Z3384⟩,⟨(R u71 (R Z333 u69 69) 71),Z1389,(R u121 (R u114 Z2516 114) 121),Z3754⟩,⟨Z577,(R u114 Z1758 114),Z2748,Z3929⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3500⟩,⟨(R u65 Z418 65),(R u90 Z1422 90),(R (R u114 Z2593 114) u122 122),Z3823⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z1843,Z2811,Z3952⟩,⟨(R u114 Z894 114),Z2059,(R u126 (R u94 Z3204 94) 126),(R Z4052 u93 93)⟩⟩,⟨⟨Z158,Z1198,(R u126 Z2367 126),Z3596⟩,⟨(R u90 Z482 90),Z1562,Z2646,Z3875⟩,⟨(R u71 Z739 71),Z1870,Z2856,(R Z3972 u78 78)⟩,⟨Z945,(R Z2164 u122 122),Z3264,(R Z4071 u96 96)⟩⟩,⟨⟨Z260,(R u94 (R u90 Z1320 90) 94),Z2427,Z3654⟩,⟨Z529,(R Z1632 u30 30),Z2679,Z3906⟩,⟨Z771,Z1905,(R u121 Z2935 121),Z3994⟩,⟨Z994,Z2219,Z3319,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1077,Z2258,Z3397⟩,⟨(R u7 Z341 7),Z1393,(R u121 Z2529 121),Z3762⟩,⟨Z590,Z1787,(R (R Z2775 u50 50) u62 62),(R Z3939 u78 78)⟩,⟨(R u65 Z843 65),Z2025,(R u126 (R u121 Z3132 121) 126),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),(R u101 Z2316 101),Z3512⟩,⟨(R u65 Z430 65),(R (R Z1445 u96 96) u124 124),(R (R Z2615 u49 49) u59 59),Z3829⟩,⟨Z659,Z1847,Z2824,Z3959⟩,⟨(R u114 Z906 114),(R u121 Z2102 121),(R (R Z3233 u59 59) u61 61),(R (R Z4056 u42 42) u93 93)⟩⟩,⟨⟨Z163,Z1202,Z2382,Z3615⟩,⟨Z496,Z1568,Z2654,Z3883⟩,⟨(R u71 Z746 71),(R u37 Z1880 37),Z2871,(R Z3979 u78 78)⟩,⟨Z952,(R Z2169 u122 122),Z3272,(R Z4078 u96 96)⟩⟩,⟨⟨(R u7 Z315 7),(R u90 Z1328 90),Z2435,Z3663⟩,⟨Z540,(R u101 (R u65 Z1698 65) 101),(R u114 Z2686 114),(R Z3910 u96 96)⟩,⟨Z775,(R u37 Z1910 37),(R u121 Z2939 121),(R (R Z4001 u86 86) u93 93)⟩,⟨Z1006,Z2223,Z3328,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4132 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2267,Z3430⟩,⟨(R u71 Z365 71),(R u60 Z1401 60),(R u114 Z2577 114),Z3789⟩,⟨Z595,Z1814,(R u126 (R u114 Z2784 114) 126),(R Z3944 u93 93)⟩,⟨(R u65 Z851 65),Z2030,(R u121 Z3143 121),(R Z4041 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1186,Z2325,Z3572⟩,⟨Z451,(R (R Z1473 u25 25) u61 61),Z2626,Z3858⟩,⟨(R u7 Z710 7),Z1855,Z2834,(R (R Z3964 u78 78) u93 93)⟩,⟨Z921,Z2144,Z3247,(R Z4061 u93 93)⟩⟩,⟨⟨Z183,(R (R Z1232 u86 86) u96 96),Z2392,Z3619⟩,⟨Z503,Z1598,(R u60 Z2664 60),Z3895⟩,⟨Z758,(R u101 Z1891 101),Z2885,(R Z3984 u96 96)⟩,⟨Z966,(R (R Z2193 u41 41) u59 59),(R u60 Z3282 60),Z4084⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1363 u25 25) u59 59),Z2459,Z3696⟩,⟨Z547,Z1725,(R u37 Z2710 37),Z3919⟩,⟨Z780,(R u101 Z1939 101),(R u121 Z2943 121),(R Z4005 u86 86)⟩,⟨Z1020,(R u60 Z2231 60),Z3334,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4139 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),(R Z2275 u124 124),Z3439⟩,⟨(R u71 Z369 71),Z1411,(R (R u114 Z2588 114) u122 122),Z3805⟩,⟨Z599,Z1825,(R u126 (R u114 Z2796 114) 126),Z3948⟩,⟨Z864,Z2048,(R u126 (R u94 Z3193 94) 126),Z4046⟩⟩,⟨⟨Z141,Z1194,(R (R Z2354 u42 42) u62 62),Z3578⟩,⟨Z470,Z1556,Z2642,Z3863⟩,⟨(R u7 Z722 7),Z1865,Z2847,(R Z3968 u78 78)⟩,⟨Z932,Z2152,Z3260,(R Z4067 u96 96)⟩⟩,⟨⟨Z188,(R u121 Z1276 121),Z2414,Z3644⟩,⟨Z519,(R Z1628 u30 30),(R Z2670 u50 50),Z3900⟩,⟨Z764,(R u101 Z1898 101),Z2907,Z3989⟩,⟨Z977,Z2206,(R u126 Z3293 126),Z4088⟩⟩,⟨⟨(R u71 Z328 71),Z1373,Z2483,Z3722⟩,⟨Z572,(R u114 Z1752 114),(R u101 Z2736 101),Z3923⟩,⟨(R (R Z807 u78 78) u96 96),(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121),(R Z4009 u86 86)⟩,⟨Z1025,Z2241,Z3341,(R Z4114 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1049 u5 5),Z2253,Z3385⟩,⟨Z334,Z1390,(R u121 (R u114 Z2519 114) 121),Z3757⟩,⟨Z581,Z1760,Z2753,Z3930⟩,⟨(R u1 Z823 1),Z2011,(R Z3050 u124 124),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),(R u101 Z2307 101),Z3501⟩,⟨(R u65 Z421 65),(R u90 Z1423 90),Z2594,Z3825⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z1844,Z2813,Z3953⟩,⟨(R u114 (R u90 Z899 90) 114),(R u121 Z2093 121),(R u126 (R Z3205 u122 122) 126),(R Z4053 u93 93)⟩⟩,⟨⟨Z159,Z1199,(R u126 Z2369 126),Z3610⟩,⟨(R u90 Z486 90),Z1563,Z2647,Z3880⟩,⟨(R u71 Z740 71),(R u37 Z1873 37),Z2858,(R Z3973 u78 78)⟩,⟨Z947,(R Z2166 u122 122),(R u60 Z3269 60),(R Z4072 u96 96)⟩⟩,⟨⟨Z261,(R u90 Z1322 90),Z2430,Z3656⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2680,(R Z3907 u93 93)⟩,⟨Z772,(R u37 Z1906 37),(R u121 Z2936 121),Z3995⟩,⟨Z995,Z2220,Z3321,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,Z2260,Z3412⟩,⟨(R u7 Z342 7),Z1394,(R u121 Z2532 121),Z3763⟩,⟨Z591,Z1788,(R (R Z2779 u50 50) u62 62),Z3940⟩,⟨(R u65 Z845 65),Z2026,(R u126 (R u121 Z3136 121) 126),Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R u101 Z2317 101),Z3515⟩,⟨Z436,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2616 u49 49) u59 59),Z3830⟩,⟨(R Z676 u30 30),Z1848,Z2829,(R Z3960 u78 78)⟩,⟨(R u114 (R u90 Z910 90) 114),(R u121 Z2106 121),(R (R Z3234 u59 59) u61 61),(R Z4057 u93 93)⟩⟩,⟨⟨Z178,Z1215,Z2383,Z3616⟩,⟨Z497,Z1569,(R u60 Z2655 60),Z3884⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),Z2880,(R Z3980 u86 86)⟩,⟨Z958,Z2170,Z3273,Z4079⟩⟩,⟨⟨(R u7 Z316 7),(R u94 (R u90 Z1331 90) 94),Z2442,Z3665⟩,⟨Z541,(R u101 (R u65 Z1703 65) 101),(R u114 Z2689 114),Z3914⟩,⟨Z776,(R u101 Z1932 101),(R u121 Z2940 121),(R (R Z4002 u86 86) u96 96)⟩,⟨Z1017,Z2228,Z3329,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4133 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),(R Z2270 u124 124),Z3432⟩,⟨(R u71 Z366 71),Z1402,(R u114 Z2579 114),Z3791⟩,⟨Z596,Z1817,(R u126 (R u114 Z2790 114) 126),(R Z3945 u96 96)⟩,⟨(R u65 Z853 65),Z2031,(R u126 Z3186 126),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1187,Z2329,Z3574⟩,⟨(R (R Z463 u26 26) u42 42),Z1553,Z2630,Z3860⟩,⟨(R u7 Z713 7),Z1858,Z2837,(R (R Z3965 u78 78) u96 96)⟩,⟨Z922,Z2145,Z3257,(R Z4064 u93 93)⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1265 90) 121),Z2404,Z3620⟩,⟨Z509,(R (R Z1600 u93 93) u96 96),(R u60 Z2665 60),Z3896⟩,⟨Z759,(R u101 Z1892 101),Z2887,Z3986⟩,⟨Z969,(R (R Z2194 u41 41) u59 59),(R u60 Z3283 60),(R Z4085 u42 42)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1364 u25 25) u59 59),Z2460,Z3716⟩,⟨Z569,(R (R Z1733 u42 42) u50 50),(R u37 Z2716 37),Z3920⟩,⟨Z791,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121),(R Z4006 u86 86)⟩,⟨Z1021,Z2232,Z3335,Z4109⟩⟩⟩,⟨⟨⟨⟨Z61,Z4140,Z61,Z61⟩,(R u71 Z1158 71),Z2276,Z3452⟩,⟨(R u71 Z370 71),(R u60 Z1412 60),(R (R u114 Z2589 114) u122 122),Z3806⟩,⟨Z602,Z1836,Z2806,Z3949⟩,⟨Z865,Z2049,(R u126 (R u94 Z3194 94) 126),Z4049⟩⟩,⟨⟨Z155,Z1195,Z2356,Z3579⟩,⟨(R u90 Z476 90),Z1557,Z2643,Z3864⟩,⟨(R u7 Z723 7),Z1866,Z2850,(R Z3969 u78 78)⟩,⟨Z935,Z2154,Z3261,(R Z4068 u96 96)⟩⟩,⟨⟨Z189,(R u121 Z1277 121),Z2415,Z3645⟩,⟨Z522,(R Z1629 u30 30),(R u114 Z2674 114),(R Z3901 u86 86)⟩,⟨Z768,(R u101 Z1899 101),Z2908,(R Z3990 u42 42)⟩,⟨Z980,Z2207,(R u126 Z3304 126),Z4089⟩⟩,⟨⟨(R u71 Z330 71),Z1378,Z2484,Z3724⟩,⟨Z573,Z1753,(R u101 Z2738 101),Z3924⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121),(R Z4010 u86 86)⟩,⟨Z1028,(R u60 Z2242 60),Z3353,(R Z4115 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1070 u69 69) u86 86) u93 93),Z2254,Z3386⟩,⟨(R u7 Z336 7),Z1391,(R u121 (R u114 Z2523 114) 121),Z3758⟩,⟨Z583,Z1765,Z2757,Z3932⟩,⟨(R (R Z833 u25 25) u49 49),Z2022,(R u60 (R u58 Z3065 58) 60),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4149,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),(R u101 Z2310 101),Z3508⟩,⟨(R u65 Z422 65),Z1428,Z2601,Z3826⟩,⟨Z653,Z1845,Z2815,Z3955⟩,⟨(R u90 Z904 90),(R u121 Z2096 121),Z3211,(R Z4054 u93 93)⟩⟩,⟨⟨Z160,Z1200,(R u126 Z2372 126),Z3613⟩,⟨(R Z488 u78 78),Z1564,(R u60 Z2652 60),Z3881⟩,⟨(R u71 Z742 71),(R u37 Z1876 37),Z2859,(R Z3975 u78 78)⟩,⟨Z948,(R Z2167 u122 122),(R u60 Z3270 60),(R Z4074 u96 96)⟩⟩,⟨⟨Z263,(R u94 (R u90 Z1325 90) 94),Z2432,Z3658⟩,⟨Z535,(R u37 (R u1 Z1672 1) 37),Z2683,(R Z3908 u93 93)⟩,⟨Z773,(R u37 Z1907 37),(R u121 Z2937 121),Z3998⟩,⟨Z996,Z2221,Z3322,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1097 u30 30),Z2262,Z3413⟩,⟨(R u7 Z343 7),Z1399,(R u114 Z2570 114),Z3764⟩,⟨Z593,Z1799,(R u114 Z2780 114),(R Z3941 u86 86)⟩,⟨(R u65 Z847 65),Z2028,(R u126 (R u121 Z3137 121) 126),Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4164,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R u101 Z2320 101),Z3519⟩,⟨Z440,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2618 u49 49) u59 59),Z3832⟩,⟨Z705,Z1853,Z2832,(R (R Z3961 u78 78) u86 86)⟩,⟨Z917,(R u121 Z2109 121),(R Z3236 u59 59),(R Z4058 u93 93)⟩⟩,⟨⟨Z181,Z1227,Z2385,Z3617⟩,⟨Z499,Z1577,(R u60 Z2656 60),Z3885⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),Z2881,Z3982⟩,⟨Z961,Z2177,Z3274,Z4080⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u90 Z1338 90) u122 122),Z2456,Z3666⟩,⟨Z545,(R u101 (R u65 Z1704 65) 101),(R Z2698 u124 124),Z3915⟩,⟨Z777,(R u101 Z1936 101),(R u121 Z2941 121),(R Z4003 u86 86)⟩,⟨Z1018,(R u60 Z2229 60),Z3331,(R Z4105 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4135 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1141 7),(R Z2272 u124 124),Z3434⟩,⟨(R u71 Z367 71),(R u60 Z1403 60),(R u114 Z2583 114),Z3792⟩,⟨Z597,Z1818,(R u114 Z2791 114),Z3946⟩,⟨(R u65 Z854 65),Z2033,(R u126 Z3187 126),Z4043⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1191,Z2333,Z3575⟩,⟨(R (R Z465 u26 26) u42 42),Z1554,Z2639,Z3861⟩,⟨(R u7 Z714 7),Z1859,Z2841,(R Z3966 u78 78)⟩,⟨Z924,Z2148,Z3258,(R Z4065 u96 96)⟩⟩,⟨⟨Z185,(R u121 (R u90 Z1270 90) 121),Z2409,Z3633⟩,⟨Z512,(R (R Z1603 u93 93) u96 96),Z2666,(R Z3897 u78 78)⟩,⟨Z761,(R u101 Z1895 101),Z2892,Z3987⟩,⟨Z970,(R Z2195 u59 59),Z3284,(R Z4086 u42 42)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1365 u25 25) u59 59),Z2461,Z3719⟩,⟨Z570,Z1749,(R (R Z2722 u49 49) u61 61),(R Z3921 u42 42)⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),(R (R u121 Z2945 121) u122 122),(R Z4007 u86 86)⟩,⟨Z1022,(R u60 Z2233 60),Z3338,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3469⟩,⟨Z387,(R u60 Z1413 60),(R (R u114 Z2591 114) u122 122),Z3811⟩,⟨Z605,Z1839,Z2807,Z3950⟩,⟨Z876,Z2054,(R u126 (R u94 Z3199 94) 126),(R (R Z4050 u93 93) u96 96)⟩⟩,⟨⟨Z156,Z1196,(R u126 Z2358 126),Z3589⟩,⟨(R u90 Z480 90),Z1558,Z2644,Z3866⟩,⟨(R u71 Z733 71),Z1867,Z2853,(R Z3970 u78 78)⟩,⟨Z940,Z2158,Z3262,(R Z4069 u96 96)⟩⟩,⟨⟨Z190,(R u94 (R u90 Z1315 90) 94),Z2418,Z3651⟩,⟨Z523,(R Z1630 u30 30),(R u114 Z2676 114),(R Z3902 u86 86)⟩,⟨Z769,(R u101 Z1901 101),Z2909,Z3991⟩,⟨Z991,Z2217,(R (R Z3315 u96 96) u124 124),Z4090⟩⟩,⟨⟨(R u71 Z331 71),Z1384,Z2485,Z3743⟩,⟨Z574,(R u114 Z1754 114),(R u101 Z2742 101),Z3925⟩,⟨(R (R Z810 u78 78) u96 96),(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121),(R Z4012 u86 86)⟩,⟨Z1032,(R u60 Z2243 60),Z3359,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1073 u69 69) u86 86) u93 93),Z2256,Z3390⟩,⟨(R u7 Z338 7),Z1392,(R u121 Z2525 121),Z3760⟩,⟨Z586,Z1773,Z2769,Z3938⟩,⟨(R u65 Z840 65),Z2023,(R u60 (R Z3077 u59 59) 60),Z4036⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),(R u101 Z2313 101),Z3510⟩,⟨(R u65 Z424 65),(R u90 Z1434 90),Z2604,Z3828⟩,⟨Z656,Z1846,Z2817,Z3956⟩,⟨(R u114 (R u90 Z905 90) 114),(R u121 Z2100 121),(R (R Z3232 u59 59) u61 61),(R Z4055 u93 93)⟩⟩,⟨⟨Z161,Z1201,(R Z2377 u78 78),Z3614⟩,⟨Z493,Z1566,Z2653,Z3882⟩,⟨(R u71 Z745 71),(R u37 Z1879 37),Z2867,(R Z3976 u78 78)⟩,⟨Z950,(R Z2168 u122 122),(R u60 Z3271 60),(R Z4075 u96 96)⟩⟩,⟨⟨(R u7 Z306 7),(R u94 (R u90 Z1326 90) 94),Z2434,Z3660⟩,⟨Z538,(R u101 (R u65 Z1692 65) 101),(R u114 Z2685 114),(R Z3909 u96 96)⟩,⟨Z774,(R u37 Z1908 37),(R u121 Z2938 121),(R Z4000 u86 86)⟩,⟨Z999,Z2222,Z3324,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1102 u30 30),Z2264,Z3427⟩,⟨Z360,Z1400,(R u114 Z2573 114),Z3784⟩,⟨Z594,Z1813,(R u126 Z2781 126),Z3943⟩,⟨(R u65 Z849 65),Z2029,(R u121 Z3142 121),Z4040⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,(R u101 Z2322 101),Z3534⟩,⟨Z441,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2619 u59 59),Z3854⟩,⟨(R u7 Z707 7),Z1854,Z2833,(R Z3963 u78 78)⟩,⟨Z919,Z2112,Z3246,(R Z4060 u93 93)⟩⟩,⟨⟨Z182,(R (R Z1229 u86 86) u96 96),Z2388,Z3618⟩,⟨Z500,Z1597,Z2657,Z3886⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),Z2884,(R Z3983 u93 93)⟩,⟨Z964,(R (R Z2191 u41 41) u59 59),(R u60 Z3281 60),Z4083⟩⟩,⟨⟨(R u71 Z319 71),Z1341,Z2458,Z3689⟩,⟨Z546,Z1712,Z2700,Z3916⟩,⟨Z778,(R u101 Z1937 101),(R u121 Z2942 121),(R Z4004 u86 86)⟩,⟨Z1019,Z2230,Z3333,Z4106⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4136 u42 42),Z35,Z35⟩,(R u7 Z1145 7),(R Z2274 u124 124),Z3437⟩,⟨(R u71 Z368 71),(R u60 Z1404 60),(R u114 Z2586 114),Z3793⟩,⟨Z598,Z1824,(R u126 Z2793 126),Z3947⟩,⟨Z859,Z2035,(R u126 (R u94 Z3188 94) 126),Z4045⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1193,Z2344,Z3577⟩,⟨(R u90 Z469 90),Z1555,Z2641,Z3862⟩,⟨(R u7 Z720 7),Z1864,Z2843,(R Z3967 u78 78)⟩,⟨Z926,Z2150,Z3259,(R Z4066 u96 96)⟩⟩,⟨⟨Z187,(R u121 (R u90 Z1271 90) 121),Z2411,Z3642⟩,⟨Z515,(R Z1627 u30 30),(R u60 Z2667 60),(R Z3898 u78 78)⟩,⟨Z762,(R u101 Z1896 101),Z2906,Z3988⟩,⟨Z974,Z2202,(R u126 Z3292 126),Z4087⟩⟩,⟨⟨(R u71 Z327 71),(R Z1366 u59 59),Z2482,Z3721⟩,⟨Z571,(R u114 Z1750 114),(R u101 Z2729 101),(R Z3922 u42 42)⟩,⟨(R (R Z805 u78 78) u96 96),(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121),(R (R Z4008 u42 42) u86 86)⟩,⟨Z1023,(R u60 Z2240 60),Z3339,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1163 71),(R u37 Z2291 37),Z3477⟩,⟨(R u65 Z415 65),(R u60 Z1414 60),(R (R u114 Z2592 114) u122 122),Z3820⟩,⟨Z609,Z1842,Z2808,(R Z3951 u42 42)⟩,⟨(R u90 Z892 90),Z2055,(R u126 (R u94 Z3200 94) 126),(R Z4051 u93 93)⟩⟩,⟨⟨Z157,Z1197,(R u126 Z2361 126),Z3591⟩,⟨Z481,Z1560,Z2645,Z3868⟩,⟨(R u71 Z736 71),Z1868,Z2855,(R (R Z3971 u42 42) u78 78)⟩,⟨Z943,Z2161,Z3263,(R (R Z4070 u42 42) u96 96)⟩⟩,⟨⟨Z258,(R u94 (R u90 Z1319 90) 94),Z2420,Z3652⟩,⟨Z525,Z1631,(R u114 Z2677 114),Z3905⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z2911,Z3992⟩,⟨Z992,Z2218,Z3317,Z4093⟩⟩,⟨⟨(R u71 Z332 71),Z1388,Z2487,Z3752⟩,⟨Z576,(R u114 Z1755 114),(R u101 Z2746 101),Z3926⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121),(R Z4013 u86 86)⟩,⟨(R Z1044 u5 5),Z2250,Z3382,Z4117⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
